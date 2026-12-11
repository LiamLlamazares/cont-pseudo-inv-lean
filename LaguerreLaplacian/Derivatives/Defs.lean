/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Inference.GaussianInference
public import LaguerreLaplacian.Transport.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Phase 3 Definitions: Transport Derivatives and Averaged Observations

Sorry-free, axiom-free definitions for Phase 3 (`sections/setting.tex:315-345`,
`sections/applications.tex:1-88`), built directly on top of `LaguerreLaplacian.Transport.Defs`
(reusing `SourceData`, `IsOutwardUnitNormal`, `quadCost`, `cTransform`, `kantorovichDual`,
`IsKantorovichPotential`, `brenierFromKantorovich`, `IsBrenierPotential`, `DiscreteTarget`) and
compatible with `LaguerreLaplacian.Inference.GaussianInference` with zero type adaptation.

Unbundled `*OfSeeds` helpers keep seed positions `z : Fin N → ℝ^d` fixed while masses `m(θ)` vary
smoothly in `lem_review_discrete_derivative`, with definitional bridge lemmas to `Transport.Defs`'s
`DiscreteTarget`-bundled counterparts.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace
open LaguerreLaplacian LaguerreLaplacian.Framework

namespace LaguerreLaplacian.Derivatives

/-! ## Section 1: Continuous `L²(μ)` Embedding and Boundary-Flux Divergence -/

section CalculusHelpers

lemma memLp_of_continuousOn {d : ℕ} (S : SourceData d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f S.Ω) :
    MemLp f 2 S.μ := by
  have h_ae : ∀ᵐ x ∂S.μ, x ∈ S.Ω := by
    rw [ae_iff]
    exact S.μ_compl_Ω
  obtain ⟨C, hC⟩ := S.isCompact_Ω.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f S.μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
    exact hf.aestronglyMeasurable S.measurableSet_Ω
  refine MemLp.of_bound hmeas (max C 0) ?_
  filter_upwards [h_ae] with x hx
  exact (hC x hx).trans (le_max_left C 0)

/-- Canonical `L²(μ)` representative of a function continuous on `S.Ω`. -/
noncomputable def toLpOfContinuousOn {d : ℕ} (S : SourceData d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f S.Ω) : Lp ℝ 2 S.μ :=
  (memLp_of_continuousOn S hf).toLp f

/-- Divergence of a vector field `F : ℝ^d → ℝ^d` computed within `Ω` via `fderivWithin`:
`div_Ω F(x) = ∑_i (D_Ω F(x) e_i)_i`. On `interior Ω` this coincides with `vecDiv`. -/
noncomputable def vecDivOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (fderivWithin ℝ F Ω x (EuclideanSpace.single i 1)) i

/-- Integration-by-parts weight `h_g(x) = -ρ(x)⁻¹ div(ρ g)(x)`
(`sections/applications.tex:39`). -/
noncomputable def obsWeight {d : ℕ} (S : SourceData d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(S.ρ x)⁻¹ * vecDivOn S.Ω (fun y ↦ S.ρ y • g y) x

lemma continuousOn_obsWeight {d : ℕ} (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 1 g S.Ω) :
    ContinuousOn (obsWeight S g) S.Ω := by
  have huniq : UniqueDiffOn ℝ S.Ω := uniqueDiffOn_convex S.convex_Ω S.nonempty_interior_Ω
  have hprod : ContDiffOn ℝ 1 (fun y ↦ S.ρ y • g y) S.Ω := hρ.smul hg
  have hfderiv : ContinuousOn (fderivWithin ℝ (fun y ↦ S.ρ y • g y) S.Ω) S.Ω :=
    hprod.continuousOn_fderivWithin huniq le_rfl
  have hdiv : ContinuousOn (vecDivOn S.Ω (fun y ↦ S.ρ y • g y)) S.Ω := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have h1 : ContinuousOn (fun x ↦ fderivWithin ℝ (fun y ↦ S.ρ y • g y) S.Ω x
        (EuclideanSpace.single i 1)) S.Ω :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfderiv
    exact (PiLp.continuous_apply 2 _ i).comp_continuousOn h1
  have hinv : ContinuousOn (fun x ↦ -(S.ρ x)⁻¹) S.Ω :=
    (S.continuousOn_ρ.inv₀ fun x hx ↦ (S.pos_ρ x hx).ne').neg
  exact hinv.mul hdiv

/-- Canonical `L²(μ)` representative of `h_g = -ρ⁻¹ div(ρ g) ∈ C(Ω)`. -/
noncomputable def obsWeightLp {d : ℕ} (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 1 g S.Ω) : Lp ℝ 2 S.μ :=
  toLpOfContinuousOn S (continuousOn_obsWeight S hρ hg)

end CalculusHelpers

/-! ## Section 2: Unbundled Seed-Indexed Semi-Discrete OT Helpers & Bridges to `Transport.Defs` -/

section SemiDiscreteOfSeeds

/-- Discrete `c`-transform `w^c(x) = min_i (c(x, z^i) - w^i)` for unbundled seeds `z`
(`sections/setting.tex:64`). -/
noncomputable def discreteCTransformOfSeeds {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ quadCost x (z i) - w i)

lemma discreteCTransformOfSeeds_eq_discreteCTransform {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteCTransformOfSeeds T.z w x = discreteCTransform T w x := rfl

/-- Semi-discrete Kantorovich functional `K(w) = ∫_Ω w^c dμ + ∑_i m^i w^i` for unbundled `(z, m)`
(`sections/setting.tex:64`). -/
noncomputable def kantorovichFunctionalOfSeeds {d N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N → ℝ)
    (w : Fin N → ℝ) : ℝ :=
  (∫ x, discreteCTransformOfSeeds z w x ∂S.μ) + ∑ i : Fin N, m i * w i

lemma kantorovichFunctionalOfSeeds_eq_kantorovichFunctional {d : ℕ}
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    kantorovichFunctionalOfSeeds S T.z T.m w = kantorovichFunctional S T w := rfl

/-- The `i`-th Laguerre cell `L^i(w) = {x ∈ Ω | ∀ j, c(x, z^i) - w^i ≤ c(x, z^j) - w^j}` for
unbundled seeds `z` (`sections/setting.tex:55`). -/
def laguerreCellOfSeeds {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (i : Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Ω | ∀ j : Fin N, quadCost x (z i) - w i ≤ quadCost x (z j) - w j}

lemma laguerreCellOfSeeds_eq_laguerreCell {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (i : Fin T.n) :
    laguerreCellOfSeeds Ω T.z w i = laguerreCell Ω T w i := rfl

lemma isClosed_laguerreCellOfSeeds {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsClosed Ω) (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (i : Fin N) :
    IsClosed (laguerreCellOfSeeds Ω z w i) := by
  have h : laguerreCellOfSeeds Ω z w i =
      Ω ∩ ⋂ j : Fin N, {x | quadCost x (z i) - w i ≤ quadCost x (z j) - w j} := by
    ext x; simp [laguerreCellOfSeeds]
  rw [h]
  refine hΩ.inter (isClosed_iInter fun j ↦ isClosed_le ?_ ?_) <;>
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
      continuous_const

/-- Cell-mass map `G(w) = (μ(L^i(w)))_{i=1}^N` (`sections/applications.tex:7`). -/
noncomputable def cellMassMap {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (S.μ (laguerreCellOfSeeds S.Ω z w i)).toReal

lemma cellMassMap_eq_iff_isDiscreteKantorovichPotential {d : ℕ}
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    cellMassMap S T.z w = T.m ↔ IsDiscreteKantorovichPotential S T w := by
  constructor
  · intro h i
    have hi : (S.μ (laguerreCell S.Ω T w i)).toReal = T.m i := congrFun h i
    rw [← hi, ENNReal.ofReal_toReal (measure_ne_top S.μ _)]
  · intro h
    ext i
    rw [cellMassMap, laguerreCellOfSeeds_eq_laguerreCell, h i,
      ENNReal.toReal_ofReal (T.m_pos i).le]

/-- Linear functional `h ↦ ∑_i (m^i - μ(L^i(w))) h^i` giving `DK(w)` in `eq:gradient-K`
(`sections/setting.tex:72`). -/
noncomputable def kantorovichGradCLM {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (m w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ ∑ i : Fin N, (m i - cellMassMap S z w i) * h i
      map_add' := fun h₁ h₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }

/-- Facet mass `m^{ij} = ∫_{L^i ∩ L^j} ρ dH^{d-1}` for unbundled seeds `z`
(`sections/setting.tex:183`). -/
noncomputable def facetMassOfSeeds {d N : ℕ} [NeZero d] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∫ x in laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j, S.ρ x
    ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))

lemma facetMassOfSeeds_eq_facetMass {d : ℕ} [NeZero d]
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    facetMassOfSeeds S T.z w i j = facetMass S T w i j := rfl

/-- Edge transmissibility `τ^{ij} = m^{ij} / ‖z^j - z^i‖` for unbundled seeds `z`
(`sections/setting.tex:181`). -/
noncomputable def transmissibilityOfSeeds {d N : ℕ} [NeZero d] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then 0 else facetMassOfSeeds S z w i j / ‖z j - z i‖

lemma transmissibilityOfSeeds_eq_transmissibility {d : ℕ} [NeZero d]
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    transmissibilityOfSeeds S T.z w i j = transmissibility S T w i j := rfl

/-- Symmetric weighted Laguerre graph Laplacian `L_N` for unbundled seeds `z`
(`sections/setting.tex:190-196`). -/
noncomputable def graphLaplacianOfSeeds {d N : ℕ} [NeZero d] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k : Fin N, transmissibilityOfSeeds S z w i k
    else -transmissibilityOfSeeds S z w i j

lemma graphLaplacianOfSeeds_eq_graphLaplacian {d : ℕ} [NeZero d]
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    graphLaplacianOfSeeds S T.z w = graphLaplacian S T w := rfl

/-- Unnormalised discrete Brenier potential `φ̂_N(x) = max_i (⟪x, z^i⟫ - ½ ‖z^i‖² + w^i)`
(`sections/setting.tex:91`, `sections/applications.tex:33`). -/
noncomputable def rawDiscretePotential {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i)

lemma rawDiscretePotential_eq_discreteBrenierPotential {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rawDiscretePotential T.z w x = discreteBrenierPotential T w x := rfl

/-- Mean-zero normalisation `φ(x) - ∫ φ dμ` (`sections/setting.tex:324`). -/
noncomputable def meanZeroPotential {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x - ∫ y, φ y ∂μ

lemma continuous_rawDiscretePotential {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    Continuous (rawDiscretePotential z w) := by
  have hcont : ∀ i : Fin N,
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i) :=
    fun i ↦ ((continuous_id.inner continuous_const).sub continuous_const).add continuous_const
  have h_ind : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
      Continuous (fun x ↦ s.sup' hs (fun i ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs (by simp)
    | cons a s has ih =>
      intro _
      by_cases hs : s.Nonempty
      · simp_rw [Finset.sup'_cons hs]
        exact (hcont a).sup (ih hs)
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        simpa using hcont a
  exact h_ind Finset.univ Finset.univ_nonempty

/-- Canonical `L²(μ)` representative of the mean-zero discrete Brenier potential
`φ_N(x) = φ̂_N(x) - ∫ φ̂_N dμ` (`sections/setting.tex:324`, `sections/applications.tex:26`). -/
noncomputable def meanZeroDiscretePotentialLp {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : Lp ℝ 2 S.μ :=
  toLpOfContinuousOn S (f := meanZeroPotential S.μ (rawDiscretePotential z w))
    (((continuous_rawDiscretePotential z w).sub continuous_const).continuousOn)

/-- Piecewise-constant cell reconstruction `I_N u = ∑_i u^i 1_{L^i(w)}` into `Lp ℝ 2 S.μ` for
unbundled seeds `z` (`sections/setting.tex:218`, `sections/applications.tex:26`). -/
noncomputable def cellReconstructionOfSeeds {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] Lp ℝ 2 S.μ where
  toFun u := ∑ i : Fin N,
    indicatorConstLp 2 (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet
      (measure_ne_top S.μ _) (u i)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ indicatorConstLp_add.symm
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (smul_indicatorConstLp_real _ _ c (u i)).symm

lemma cellReconstructionOfSeeds_eq_cellReconstructionLin {d : ℕ}
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : WeightedVec T.m T.m_pos) :
    cellReconstructionOfSeeds S T.z w u.toFun = cellReconstructionLin S T w u := rfl

/-- Discrete target measure `ν_N = ∑_i m^i δ_{z^i}` (`sections/setting.tex:11, 323`). -/
noncomputable def discreteTargetMeasure {d N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin N, ENNReal.ofReal (m i) • Measure.dirac (z i)

lemma discreteTargetMeasure_eq_measure {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) :
    discreteTargetMeasure T.z T.m = T.measure := rfl

lemma isProbabilityMeasure_discreteTargetMeasure {d N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin d)) {m : Fin N → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) :
    IsProbabilityMeasure (discreteTargetMeasure z m) := by
  constructor
  simp [discreteTargetMeasure, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hm_nonneg i), hm_sum]

/-- Package unbundled distinct seeds `z` and positive probability masses `m` into a
`DiscreteTarget d (Set.range z)` to reuse `Transport.Defs` lemmas and `Phase2External`. -/
def discreteTargetOfSeeds {d N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) :
    DiscreteTarget d (Set.range z) where
  n := N
  z := z
  z_mem := Set.mem_range_self
  z_inj := hz
  m := m
  m_pos := hm_pos
  m_sum := hm_sum

end SemiDiscreteOfSeeds

/-! ## Section 3: Parametric Target Densities, Partitions, Scores, and Averaged Observations -/

section ParametricTargets

/-- Density function `f · 1_Y` on `ℝ^d` for `f ∈ C(closure Y)` (`sections/setting.tex:319`). -/
noncomputable def densityOn {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (f : C(closure Y, ℝ)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  letI := Classical.dec (y ∈ Y)
  if hy : y ∈ Y then f ⟨y, subset_closure hy⟩ else 0

/-- Target measure `ν_θ = p_θ 1_Y dy` (`sections/setting.tex:319`). -/
noncomputable def targetMeasure {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (f : C(closure Y, ℝ)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (densityOn Y f y))

lemma measurable_densityOn {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : MeasurableSet Y) (f : C(closure Y, ℝ)) :
    Measurable (densityOn Y f) := by
  classical
  let g : closure Y → ℝ := fun y ↦ f y
  have hg : Measurable g := f.continuous.measurable
  let gExt : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    if hy : y ∈ closure Y then g ⟨y, hy⟩ else 0
  have hgExt : Measurable gExt := by
    intro s hs
    have hpre : gExt ⁻¹' s =
        (Subtype.val '' (g ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (closure Y)ᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ closure Y
      · simp only [Set.mem_preimage, gExt, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun h ↦ Or.inl ⟨trivial, h⟩, by
          rintro (⟨_, h⟩ | h2)
          · exact h
          · split_ifs at h2 with h0
            · exact absurd hy h2
            · exact h2.elim⟩
      · simp only [Set.mem_preimage, gExt, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun h0 ↦ Or.inr (by simp [h0, hy]), by
          rintro (⟨hfalse, _⟩ | h2)
          · exact hfalse.elim
          · split_ifs at h2 with h0
            · exact h0
            · exact h2.elim⟩
    rw [hpre]
    have h1 : MeasurableSet (Subtype.val '' (g ⁻¹' s)) :=
      (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image.mpr
        (hg hs)
    have h2 : MeasurableSet (if (0 : ℝ) ∈ s then (closure Y)ᶜ else ∅) := by
      split_ifs <;> [exact isClosed_closure.measurableSet.compl; exact MeasurableSet.empty]
    exact h1.union h2
  have heq : densityOn Y f = Y.indicator gExt := by
    ext y
    by_cases hy : y ∈ Y
    · simp [densityOn, gExt, g, hy, subset_closure hy]
    · simp [densityOn, hy]
  rw [heq]
  exact hgExt.indicator hY

lemma integrable_densityOn {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Y)] (hY : MeasurableSet Y) (f : C(closure Y, ℝ)) :
    Integrable (densityOn Y f) volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  have hint_dom : Integrable ((closure Y).indicator (fun _ ↦ max C 0)) volume :=
    (integrableOn_const hcomp.measure_lt_top.ne).integrable_indicator
      isClosed_closure.measurableSet
  refine hint_dom.mono' (measurable_densityOn hY f).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Y
  · simp only [densityOn, hy, ↓reduceDIte, Set.indicator_of_mem (subset_closure hy)]
    exact (hC ⟨y, subset_closure hy⟩ (Set.mem_univ _)).trans (le_max_left C 0)
  · simp only [densityOn, hy, ↓reduceDIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ le_max_right C 0) y

lemma isProbabilityMeasure_targetMeasure {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Y)] (hY : MeasurableSet Y) {f : C(closure Y, ℝ)}
    (hf_nonneg : ∀ y : closure Y, 0 ≤ f y)
    (hf_int : ∫ y, densityOn Y f y ∂volume = 1) :
    IsProbabilityMeasure (targetMeasure Y f) := by
  constructor
  rw [targetMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume] densityOn Y f := ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ Y
    · simp only [Pi.zero_apply, densityOn, hy, ↓reduceDIte]; exact hf_nonneg ⟨y, subset_closure hy⟩
    · simp only [Pi.zero_apply, densityOn, hy, ↓reduceDIte, le_refl]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_densityOn hY f) hnn,
    hf_int, ENNReal.ofReal_one]

/-- Sequence of target partitions `(P_k^i)_{i=1}^{n_k}` and fixed seeds `z_k^i ∈ P_k^i`
independent of `θ` with vanishing mesh size `δ_k = max_i diam(P_k^i) → 0`
(`sections/setting.tex:320-321`, indexed by `k : ℕ` with arbitrary cell counts `n k`). -/
structure TargetPartitionSeq (d : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Number of partition cells at resolution `k`. -/
  n : ℕ → ℕ
  /-- Each resolution has at least one cell. -/
  neZero_n : ∀ k, NeZero (n k)
  /-- Measurable cells `P_k^i ⊆ Y`. -/
  P : ∀ k, Fin (n k) → Set (EuclideanSpace ℝ (Fin d))
  /-- Each cell is measurable. -/
  measurableSet_P : ∀ k i, MeasurableSet (P k i)
  /-- Each cell is contained in `Y`. -/
  subset_Y : ∀ k i, P k i ⊆ Y
  /-- Cells at each resolution are pairwise disjoint. -/
  pairwise_disjoint : ∀ k, Pairwise (Function.onFun Disjoint (P k))
  /-- Cells partition `Y`. -/
  iUnion_eq : ∀ k, ⋃ i, P k i = Y
  /-- Each cell has positive Lebesgue volume. -/
  volume_pos : ∀ k i, 0 < volume (P k i)
  /-- Fixed seed `z_k^i ∈ P_k^i` in each cell. -/
  z : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin d)
  /-- Each seed lies in its cell. -/
  z_mem : ∀ k i, z k i ∈ P k i
  /-- Mesh size `δ_k = max_i diam(P_k^i) → 0`. -/
  diam_tendsto :
    Tendsto (fun k ↦
      haveI := neZero_n k
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.diam (P k i))) atTop (𝓝 0)

attribute [instance] TargetPartitionSeq.neZero_n

lemma TargetPartitionSeq.measurableSet_Y {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (P : TargetPartitionSeq d Y) : MeasurableSet Y := by
  rw [← P.iUnion_eq 0]
  exact MeasurableSet.iUnion (P.measurableSet_P 0)

lemma TargetPartitionSeq.injective_z {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (P : TargetPartitionSeq d Y) (k : ℕ) : Function.Injective (P.z k) := by
  intro i j hij
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwise_disjoint k hne) (P.z_mem k i) (hij ▸ P.z_mem k j)

/-- Partition cell mass `m_k^i(θ) = ∫_{P_k^i} p_θ dy` (`sections/applications.tex`,
`rmk:review-quadrature` (a)). -/
noncomputable def partitionMass {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin r)) (i : Fin (P.n k)) : ℝ :=
  ∫ y in P.P k i, densityOn Y (p θ) y ∂volume

/-- Sequence of fixed-seed discrete targets `ν_{k,θ} = ∑_{i=1}^{n_k} m_k^i(θ) δ_{z_k^i}` on
`closure Y` with distinct seeds `z_k^i` independent of `θ` and `C¹` positive probability
weights `m_k : D → (Fin (n k) → ℝ)` (`sections/setting.tex`, `thm:derivatives`). -/
structure FixedSeedTargetSeq (d r : ℕ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin r))) where
  /-- Number of seeds at resolution `k`. -/
  n : ℕ → ℕ
  /-- Each resolution has at least one seed. -/
  neZero_n : ∀ k, NeZero (n k)
  /-- Fixed seeds `z_k^i ∈ closure Y` independent of `θ`. -/
  z : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin d)
  /-- Seeds are pairwise distinct at each resolution. -/
  z_inj : ∀ k, Function.Injective (z k)
  /-- Seeds lie in `closure Y`. -/
  z_mem : ∀ k i, z k i ∈ closure Y
  /-- Parameter-dependent target masses `m_k(θ)`. -/
  m : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (n k) → ℝ
  /-- Mass map `θ ↦ m_k(θ)` is `C¹` on `D`. -/
  m_contDiff : ∀ k, ContDiffOn ℝ 1 (m k) D
  /-- Masses are strictly positive on `D`. -/
  m_pos : ∀ k, ∀ θ ∈ D, ∀ i, 0 < m k θ i
  /-- Masses sum to `1` on `D`. -/
  m_sum : ∀ k, ∀ θ ∈ D, ∑ i, m k θ i = 1

attribute [instance] FixedSeedTargetSeq.neZero_n

/-- Sequence of fixed distinct seeds `z_k^i ∈ closure Y` with positive quadrature weights
`a_k^i > 0` satisfying `∑_i a_k^i δ_{z_k^i} ⇀ 1_Y dy` narrowly on `closure Y`
(`sections/applications.tex`, `rmk:review-quadrature` (b)). -/
structure QuadratureSeq (d : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Number of quadrature nodes at resolution `k`. -/
  n : ℕ → ℕ
  /-- Each resolution has at least one node. -/
  neZero_n : ∀ k, NeZero (n k)
  /-- Fixed nodes `z_k^i ∈ closure Y`. -/
  z : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin d)
  /-- Nodes are pairwise distinct at each resolution. -/
  z_inj : ∀ k, Function.Injective (z k)
  /-- Nodes lie in `closure Y`. -/
  z_mem : ∀ k i, z k i ∈ closure Y
  /-- Positive quadrature weights `a_k^i > 0`. -/
  a : ∀ k, Fin (n k) → ℝ
  /-- Weights are strictly positive. -/
  a_pos : ∀ k i, 0 < a k i
  /-- Narrow convergence `∑_i a_k^i f(z_k^i) → ∫_Y f dy` for every `f ∈ C(closure Y, ℝ)`. -/
  narrow_tendsto : ∀ f : C(closure Y, ℝ),
    Tendsto (fun k ↦ ∑ i : Fin (n k), a k i * f ⟨z k i, z_mem k i⟩)
      atTop (𝓝 (∫ y, densityOn Y f y ∂volume))

attribute [instance] QuadratureSeq.neZero_n

/-- Renormalised quadrature masses `m_k^i(θ) = a_k^i p_θ(z_k^i) / ∑_j a_k^j p_θ(z_k^j)`
(`sections/applications.tex`, `rmk:review-quadrature` (b)). -/
noncomputable def quadratureMass {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (Qseq : QuadratureSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin r)) (i : Fin (Qseq.n k)) : ℝ :=
  Qseq.a k i * p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ /
    ∑ j : Fin (Qseq.n k), Qseq.a k j * p θ ⟨Qseq.z k j, Qseq.z_mem k j⟩

/-- Score function `s_{θ,a}(y) = (∂_{θ_a} p_θ)(y) / p_θ(y)` on `closure Y` (extended by `0`
outside `closure Y`, `sections/setting.tex:335`, `sections/applications.tex:55`). -/
noncomputable def scoreMap {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Y)]
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (θ : EuclideanSpace ℝ (Fin r)) (a : Fin r)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  letI := Classical.dec (y ∈ closure Y)
  if hy : y ∈ closure Y then
    (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨y, hy⟩ / p θ ⟨y, hy⟩
  else 0

lemma measurable_scoreMap {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Y)]
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (θ : EuclideanSpace ℝ (Fin r)) (a : Fin r) :
    Measurable (scoreMap p θ a) := by
  classical
  have hcl : IsClosed (closure Y) := isClosed_closure
  let g : closure Y → ℝ := fun y ↦ (fderiv ℝ p θ (EuclideanSpace.single a 1)) y / p θ y
  have hg_meas : Measurable g :=
    (fderiv ℝ p θ (EuclideanSpace.single a 1)).continuous.measurable.div (p θ).continuous.measurable
  intro s hs
  have hpre : scoreMap p θ a ⁻¹' s =
      (Subtype.val '' (g ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (closure Y)ᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ closure Y
    · simp only [Set.mem_preimage, scoreMap, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · intro h; exact Or.inl ⟨trivial, h⟩
      · rintro (⟨_, h⟩ | h2)
        · exact h
        · split_ifs at h2 with h0
          · exact absurd hy h2
          · exact h2.elim
    · simp only [Set.mem_preimage, scoreMap, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · intro h0
        right
        simp [h0, hy]
      · rintro (⟨hfalse, _⟩ | h2)
        · exact hfalse.elim
        · split_ifs at h2 with h0
          · exact h0
          · exact h2.elim
  rw [hpre]
  have h1 : MeasurableSet (Subtype.val '' (g ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hcl.measurableSet).measurableSet_image.mpr (hg_meas hs)
  have h2 : MeasurableSet (if (0 : ℝ) ∈ s then (closure Y)ᶜ else ∅) := by
    split_ifs <;> [exact hcl.measurableSet.compl; exact MeasurableSet.empty]
  exact h1.union h2

lemma memLp_scorePullback {d r : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (θ : EuclideanSpace ℝ (Fin r)) (hp_pos : ∀ y : closure Y, 0 < p θ y)
    (a : Fin r) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemLp (fun x ↦ scoreMap p θ a (gradient φ x)) 2 S.μ := by
  have hgrad_meas : Measurable (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ φ)
  have hmeas : Measurable (fun x ↦ scoreMap p θ a (gradient φ x)) :=
    (measurable_scoreMap p θ a).comp hgrad_meas
  let g : closure Y → ℝ := fun y ↦ (fderiv ℝ p θ (EuclideanSpace.single a 1)) y / p θ y
  have hg_cont : Continuous g :=
    (fderiv ℝ p θ (EuclideanSpace.single a 1)).continuous.div (p θ).continuous
      fun y ↦ (hp_pos y).ne'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max C 0) (ae_of_all _ fun x ↦ ?_)
  by_cases hy : gradient φ x ∈ closure Y
  · simp only [scoreMap, hy, ↓reduceDIte]
    exact (hC ⟨gradient φ x, hy⟩ (Set.mem_univ _)).trans (le_max_left C 0)
  · simp only [scoreMap, hy, ↓reduceDIte, norm_zero, le_max_right]

/-- Canonical `L²(μ)` representative of `s_{θ,a} ∘ ∇φ_θ`
(`sections/setting.tex:335`, `sections/applications.tex:55`). -/
noncomputable def scorePullbackLp {d r : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (θ : EuclideanSpace ℝ (Fin r)) (hp_pos : ∀ y : closure Y, 0 < p θ y)
    (a : Fin r) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Lp ℝ 2 S.μ :=
  (memLp_scorePullback S p θ hp_pos a φ).toLp _

/-- Scalar averaged observation `S(θ) = ∫_Ω ⟪g, ∇φ_θ⟫ dμ` (`sections/applications.tex:41`). -/
noncomputable def avgObservation {d r : ℕ} (S : SourceData d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∫ x, ⟪g x, gradient (φ θ) x⟫ ∂S.μ

/-- Vector of averaged observations `S(θ) = (∫_Ω ⟪g_ℓ, ∇φ_θ⟫ dμ)_{ℓ=1}^q ∈ ℝ^q`
(`sections/setting.tex:339`), directly compatible with `LaguerreLaplacian.gaussian_inference`. -/
noncomputable def obsVec {d r q : ℕ} (S : SourceData d)
    (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun ℓ ↦ avgObservation S (g ℓ) φ θ)

end ParametricTargets

end LaguerreLaplacian.Derivatives

end
