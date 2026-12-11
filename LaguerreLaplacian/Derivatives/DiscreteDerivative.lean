/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase3External

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Discrete Weight Derivatives and Additive Constant (`lem:review-discrete-derivative`)

Complete, sorry-free proof of **Lemma 4.1 (`lem:review-discrete-derivative`,
`sections/applications.tex:9-34`)** on top of `LaguerreLaplacian.External.Phase3External`
(using `EXT-OT-1b`, `EXT-OT-4`, and Mathlib's `ContDiffAt.localInverse` Inverse Function Theorem).

Also exports reusable shift-invariance, mass-conservation, concavity, and zero-sum uniqueness
lemmas for `TransportDerivatives.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace
open LaguerreLaplacian LaguerreLaplacian.Framework

namespace LaguerreLaplacian.Derivatives

/-! ## Section 1: Shift Invariance, Cell Partition Mass Sum, and Graph Laplacian Properties -/

section GeometryAndAlgebra

lemma laguerreCellOfSeeds_add_const {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    laguerreCellOfSeeds Ω z (fun j ↦ w j + c) i = laguerreCellOfSeeds Ω z w i := by
  ext x
  simp only [laguerreCellOfSeeds, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  constructor <;> intro h <;> linarith

lemma cellMassMap_add_const {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ) :
    cellMassMap S z (fun j ↦ w j + c) = cellMassMap S z w := by
  ext i
  simp [cellMassMap, laguerreCellOfSeeds_add_const]

lemma rawDiscretePotential_add_const {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rawDiscretePotential z (fun j ↦ w j + c) x = rawDiscretePotential z w x + c := by
  unfold rawDiscretePotential
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hi : ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j) :=
      Finset.le_sup' (f := fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j) (Finset.mem_univ i)
    linarith
  · rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
    intro i _
    have hi : ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + (w i + c) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + (w j + c)) :=
      Finset.le_sup' (f := fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + (w j + c))
        (Finset.mem_univ i)
    linarith

lemma meanZeroDiscretePotentialLp_add_const {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ) :
    meanZeroDiscretePotentialLp S z (fun j ↦ w j + c) = meanZeroDiscretePotentialLp S z w := by
  have hfun : meanZeroPotential S.μ (rawDiscretePotential z (fun j ↦ w j + c)) =
      meanZeroPotential S.μ (rawDiscretePotential z w) := by
    ext x
    unfold meanZeroPotential
    have hshift : (fun y ↦ rawDiscretePotential z (fun j ↦ w j + c) y) =
        fun y ↦ rawDiscretePotential z w y + c :=
      funext (rawDiscretePotential_add_const z w c)
    have hint : Integrable (rawDiscretePotential z w) S.μ :=
      (memLp_of_continuousOn S (continuous_rawDiscretePotential z w).continuousOn).integrable
        one_le_two
    rw [rawDiscretePotential_add_const, hshift, integral_add hint (integrable_const c),
      integral_const, probReal_univ, one_smul]
    ring
  apply Lp.ext
  unfold meanZeroDiscretePotentialLp toLpOfContinuousOn
  filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn S
      (f := meanZeroPotential S.μ (rawDiscretePotential z (fun j ↦ w j + c)))
      (((continuous_rawDiscretePotential z (fun j ↦ w j + c)).sub continuous_const).continuousOn)),
    MemLp.coeFn_toLp (memLp_of_continuousOn S
      (f := meanZeroPotential S.μ (rawDiscretePotential z w))
      (((continuous_rawDiscretePotential z w).sub continuous_const).continuousOn))] with x hx1 hx2
  rw [hx1, hx2, hfun]

private noncomputable def uniformDiscreteTarget {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z) :
    DiscreteTarget d (Set.range z) :=
  discreteTargetOfSeeds z hz (fun _ ↦ (N : ℝ)⁻¹)
    (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    (by simp [NeZero.ne N])

lemma iUnion_laguerreCellOfSeeds {d N : ℕ} [NeZero N] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    ⋃ i : Fin N, laguerreCellOfSeeds Ω z w i = Ω := by
  ext x
  simp only [Set.mem_iUnion, laguerreCellOfSeeds, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩; exact hx
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin N ↦ quadCost x (z j) - w j) Finset.univ_nonempty
    exact ⟨i, hx, fun j ↦ hi j (Finset.mem_univ j)⟩

lemma μ_inter_laguerreCellOfSeeds_eq_zero {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (w : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    S.μ (laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j) = 0 := by
  let T := uniformDiscreteTarget z hz
  exact μ_laguerreFacet_eq_zero S T w hij

lemma sum_cellMassMap_eq_one {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (w : Fin N → ℝ) :
    ∑ i : Fin N, cellMassMap S z w i = 1 := by
  have hfin : ∀ s : Finset (Fin N),
      S.μ (⋃ i ∈ s, laguerreCellOfSeeds S.Ω z w i) =
        ∑ i ∈ s, S.μ (laguerreCellOfSeeds S.Ω z w i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      have hmeas : MeasurableSet (⋃ i ∈ s, laguerreCellOfSeeds S.Ω z w i) :=
        Finset.measurableSet_biUnion s fun i _ ↦
          (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet
      have hinter :
          S.μ (laguerreCellOfSeeds S.Ω z w a ∩ ⋃ i ∈ s, laguerreCellOfSeeds S.Ω z w i) = 0 := by
        rw [Set.inter_iUnion₂]
        refine le_antisymm ?_ zero_le
        calc
          S.μ (⋃ i ∈ s, laguerreCellOfSeeds S.Ω z w a ∩ laguerreCellOfSeeds S.Ω z w i)
            ≤ ∑ i ∈ s, S.μ (laguerreCellOfSeeds S.Ω z w a ∩ laguerreCellOfSeeds S.Ω z w i) :=
              measure_biUnion_finset_le _ _
          _ = 0 := Finset.sum_eq_zero fun i hi ↦
              μ_inter_laguerreCellOfSeeds_eq_zero S z hz w (fun h ↦ has (h ▸ hi))
      have hadd := measure_union_add_inter (μ := S.μ)
        (s := laguerreCellOfSeeds S.Ω z w a) hmeas
      rw [hinter, add_zero, ih] at hadd
      exact hadd
  have huniv : S.μ S.Ω = 1 := by
    have h1 : S.μ S.Ω + S.μ S.Ωᶜ = S.μ Set.univ := by
      rw [← measure_union disjoint_compl_right S.measurableSet_Ω.compl, Set.union_compl_self]
    rw [S.μ_compl_Ω, add_zero, measure_univ] at h1
    exact h1
  have hsum_enn : ∑ i : Fin N, S.μ (laguerreCellOfSeeds S.Ω z w i) = 1 := by
    rw [← hfin Finset.univ]
    have hEq : (⋃ i ∈ (Finset.univ : Finset (Fin N)), laguerreCellOfSeeds S.Ω z w i) = S.Ω := by
      simpa using iUnion_laguerreCellOfSeeds S.Ω z w
    rw [hEq, huniv]
  unfold cellMassMap
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top S.μ _), hsum_enn, ENNReal.toReal_one]

lemma graphLaplacianOfSeeds_mulVec_const {d N : ℕ} [NeZero d] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ) :
    graphLaplacianOfSeeds S z w *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, graphLaplacianOfSeeds, Matrix.of_apply, Pi.zero_apply]
  have hsplit : ∀ j : Fin N,
      (if i = j then ∑ k : Fin N, transmissibilityOfSeeds S z w i k
       else -transmissibilityOfSeeds S z w i j) * c =
      (if i = j then (∑ k : Fin N, transmissibilityOfSeeds S z w i k) * c else 0) +
      (-(if i = j then 0 else transmissibilityOfSeeds S z w i j * c)) := by
    intro j
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ j : Fin N,
      (if i = j then (∑ k : Fin N, transmissibilityOfSeeds S z w i k) * c else 0) =
      (∑ k : Fin N, transmissibilityOfSeeds S z w i k) * c := by
    simp
  have h2 : ∑ j : Fin N, (if i = j then 0 else transmissibilityOfSeeds S z w i j * c) =
      (∑ k : Fin N, transmissibilityOfSeeds S z w i k) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [transmissibilityOfSeeds]
    · simp [hij]
  rw [h1, h2, add_neg_cancel]

lemma graphLaplacianOfSeeds_isHermitian {d N : ℕ} [NeZero d] [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z) (w : Fin N → ℝ) :
    (graphLaplacianOfSeeds S z w).IsHermitian := by
  let T := uniformDiscreteTarget z hz
  exact graphLaplacian_isHermitian S T w

lemma sum_graphLaplacianOfSeeds_mulVec {d N : ℕ} [NeZero d] [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (w u : Fin N → ℝ) :
    ∑ i : Fin N, (graphLaplacianOfSeeds S z w *ᵥ u) i = 0 := by
  have hsym : (graphLaplacianOfSeeds S z w)ᵀ = graphLaplacianOfSeeds S z w := by
    have hh := graphLaplacianOfSeeds_isHermitian S z hz w
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  have hdot : ∑ i : Fin N, (graphLaplacianOfSeeds S z w *ᵥ u) i =
      (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (graphLaplacianOfSeeds S z w *ᵥ u) := by
    simp [dotProduct]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
    graphLaplacianOfSeeds_mulVec_const S z w 1, zero_dotProduct]

lemma rawDiscretePotential_sub_abs_le {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w₁ w₂ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |rawDiscretePotential z w₁ x - rawDiscretePotential z w₂ x| ≤ ‖w₁ - w₂‖ := by
  have hstep : ∀ a b : Fin N → ℝ,
      rawDiscretePotential z a x - rawDiscretePotential z b x ≤ ‖a - b‖ := by
    intro a b
    unfold rawDiscretePotential
    rw [sub_le_iff_le_add', Finset.sup'_le_iff]
    intro i _
    have hi : ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + b i ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + b j) :=
      Finset.le_sup' (f := fun j ↦ ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + b j) (Finset.mem_univ i)
    have hnorm : a i - b i ≤ ‖a - b‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) i)
    linarith
  rw [abs_le]
  refine ⟨?_, hstep w₁ w₂⟩
  have h2 := hstep w₂ w₁
  rw [norm_sub_rev] at h2
  linarith

end GeometryAndAlgebra

/-! ## Section 2: Concavity of `K` and Uniqueness of Zero-Sum Optimal Weights -/

section Uniqueness

lemma continuous_discreteCTransformOfSeeds {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    Continuous (discreteCTransformOfSeeds z w) := by
  have heq : discreteCTransformOfSeeds z w =
      fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - rawDiscretePotential z w x := by
    ext x
    unfold discreteCTransformOfSeeds rawDiscretePotential quadCost
    apply le_antisymm
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, Finset.sup'_le_iff]
      intro i _
      have hinf : Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ (1 / 2 : ℝ) * ‖x - z j‖ ^ 2 - w j) ≤
          (1 / 2 : ℝ) * ‖x - z i‖ ^ 2 - w i :=
        Finset.inf'_le (f := fun j ↦ (1 / 2 : ℝ) * ‖x - z j‖ ^ 2 - w j) (Finset.mem_univ i)
      rw [norm_sub_sq_real] at hinf
      linarith
    · rw [Finset.le_inf'_iff]
      intro j _
      have hsup : ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i) :=
        Finset.le_sup' (f := fun i ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i) (Finset.mem_univ j)
      rw [norm_sub_sq_real]
      linarith
  rw [heq]
  exact (continuous_const.mul (continuous_norm.pow 2)).sub (continuous_rawDiscretePotential z w)

lemma concaveOn_kantorovichFunctionalOfSeeds {d N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N → ℝ) :
    ConcaveOn ℝ Set.univ (kantorovichFunctionalOfSeeds S z m) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [kantorovichFunctionalOfSeeds, smul_eq_mul]
  have hint : ∀ w : Fin N → ℝ, Integrable (discreteCTransformOfSeeds z w) S.μ := fun w ↦
    (memLp_of_continuousOn S (continuous_discreteCTransformOfSeeds z w).continuousOn).integrable
      one_le_two
  have hpt : ∀ x,
      a * discreteCTransformOfSeeds z w₁ x + b * discreteCTransformOfSeeds z w₂ x ≤
        discreteCTransformOfSeeds z (a • w₁ + b • w₂) x := by
    intro x
    unfold discreteCTransformOfSeeds
    rw [Finset.le_inf'_iff]
    intro i _
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ quadCost x (z j) - w₁ j) ≤
        quadCost x (z i) - w₁ i :=
      Finset.inf'_le (f := fun j ↦ quadCost x (z j) - w₁ j) (Finset.mem_univ i)
    have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ quadCost x (z j) - w₂ j) ≤
        quadCost x (z i) - w₂ i :=
      Finset.inf'_le (f := fun j ↦ quadCost x (z j) - w₂ j) (Finset.mem_univ i)
    have hlin : a * (quadCost x (z i) - w₁ i) + b * (quadCost x (z i) - w₂ i) =
        quadCost x (z i) - (a • w₁ + b • w₂) i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * (quadCost x (z i) - w₁ i) + b * (quadCost x (z i) - w₂ i)
          = (a + b) * quadCost x (z i) - (a * w₁ i + b * w₂ i) := by ring
        _ = quadCost x (z i) - (a * w₁ i + b * w₂ i) := by rw [hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hint_le :
      a * (∫ x, discreteCTransformOfSeeds z w₁ x ∂S.μ) +
        b * (∫ x, discreteCTransformOfSeeds z w₂ x ∂S.μ) ≤
      ∫ x, discreteCTransformOfSeeds z (a • w₁ + b • w₂) x ∂S.μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint w₁).const_mul a) ((hint w₂).const_mul b)]
    exact integral_mono (((hint w₁).const_mul a).add ((hint w₂).const_mul b))
      (hint (a • w₁ + b • w₂)) hpt
  have hsum_eq :
      a * (∑ i : Fin N, m i * w₁ i) + b * (∑ i : Fin N, m i * w₂ i) =
      ∑ i : Fin N, m i * (a • w₁ + b • w₂) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  linarith

private lemma concaveOn_le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {x : E} {L : E →L[ℝ] ℝ} (hL : HasFDerivAt f L x) (y : E) :
    f y ≤ f x + L (y - x) := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ (y - x) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    rwa [one_smul] at h1
  have hg : HasDerivAt g (L (y - x)) 0 := by
    have hL' : HasFDerivAt f L (γ 0) := by rwa [hγ0]
    exact hL'.comp_hasDerivAt (0 : ℝ) hγ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 (L (y - x))) := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left hle
    have hslope_eq : slope g 0 = fun t : ℝ ↦ t⁻¹ * (g t - g 0) := by
      ext t; simp [slope_def_field, div_eq_inv_mul]
    rwa [hslope_eq] at h1
  have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, f y - f x ≤ t⁻¹ * (g t - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hcomb : (1 - t) • x + t • y = γ t := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    have hc := hf.2 (Set.mem_univ x) (Set.mem_univ y) ht1 ht0.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hdiff : t * (f y - f x) ≤ g t - g 0 := by
      dsimp only [g]
      rw [hγ0]
      linarith
    calc
      f y - f x = t⁻¹ * (t * (f y - f x)) := by field_simp [ht0.ne']
      _ ≤ t⁻¹ * (g t - g 0) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
  have hlim : f y - f x ≤ L (y - x) := ge_of_tendsto hslope hge
  linarith

/-- Uniqueness of zero-sum balanced weights for fixed `(z, m)` under the discrete Poincaré
kernel condition (`sections/applications.tex:29`). -/
lemma existsUnique_zeroSum_balanced_weights {d N : ℕ} [NeZero d] [NeZero N]
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (hker : ∀ w : Fin N → ℝ, (∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z w i)) →
      ∀ u : Fin N → ℝ, graphLaplacianOfSeeds S z w *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c) :
    ∃! w : Fin N → ℝ, cellMassMap S z w = m ∧ ∑ i, w i = 0 := by
  obtain ⟨w₀, hw₀⟩ := semiDiscrete_balanced_exists_ofSeeds S z hz m hm_pos hm_sum
  let c₀ : ℝ := -(∑ j : Fin N, w₀ j) / (N : ℝ)
  refine ⟨fun i ↦ w₀ i + c₀, ⟨?_, ?_⟩, ?_⟩
  · rw [cellMassMap_add_const, hw₀]
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c₀]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
    ring
  · rintro w' ⟨hw'_mass, hw'_sum⟩
    set w₁ : Fin N → ℝ := fun i ↦ w₀ i + c₀
    have hw₁_mass : cellMassMap S z w₁ = m := by rw [cellMassMap_add_const, hw₀]
    have hw₁_sum : ∑ i, w₁ i = 0 := by
      simp only [w₁, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c₀]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp [hN]
      ring
    have hK_conc := concaveOn_kantorovichFunctionalOfSeeds S z m
    have hgrad_zero : ∀ w, cellMassMap S z w = m → kantorovichGradCLM S z m w = 0 := by
      intro w hw
      ext h
      simp [kantorovichGradCLM, hw]
    have hmax₁ : ∀ w, kantorovichFunctionalOfSeeds S z m w ≤
        kantorovichFunctionalOfSeeds S z m w₁ := by
      intro w
      have h1 := concaveOn_le_add_fderiv hK_conc
        (ext_semiDiscrete_kantorovich_hasFDerivAt S z hz m hm_pos hm_sum w₁) w
      rw [hgrad_zero w₁ hw₁_mass, zero_apply, add_zero] at h1
      exact h1
    have hmax' : ∀ w, kantorovichFunctionalOfSeeds S z m w ≤
        kantorovichFunctionalOfSeeds S z m w' := by
      intro w
      have h1 := concaveOn_le_add_fderiv hK_conc
        (ext_semiDiscrete_kantorovich_hasFDerivAt S z hz m hm_pos hm_sum w') w
      rw [hgrad_zero w' hw'_mass, zero_apply, add_zero] at h1
      exact h1
    have hK_eq : kantorovichFunctionalOfSeeds S z m w' =
        kantorovichFunctionalOfSeeds S z m w₁ :=
      le_antisymm (hmax₁ w') (hmax' w₁)
    let γ : ℝ → Fin N → ℝ := fun t ↦ (1 - t) • w₁ + t • w'
    have hG_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, cellMassMap S z (γ t) = m := by
      intro t ht
      have hK_ge : kantorovichFunctionalOfSeeds S z m w₁ ≤
          kantorovichFunctionalOfSeeds S z m (γ t) := by
        have hc := hK_conc.2 (Set.mem_univ w₁) (Set.mem_univ w')
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
        simp only [smul_eq_mul] at hc
        rw [hK_eq] at hc
        linarith
      have hloc : IsLocalMax (kantorovichFunctionalOfSeeds S z m) (γ t) :=
        Filter.Eventually.of_forall fun w ↦ (hmax₁ w).trans hK_ge
      have hfd0 : fderiv ℝ (kantorovichFunctionalOfSeeds S z m) (γ t) = 0 := hloc.fderiv_eq_zero
      have hfd := ext_semiDiscrete_kantorovich_hasFDerivAt S z hz m hm_pos hm_sum (γ t)
      rw [hfd.fderiv] at hfd0
      ext i
      have hi := congrArg
        (fun L : (Fin N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single (M := fun _ : Fin N ↦ ℝ) i (1 : ℝ))) hfd0
      simp only [kantorovichGradCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, zero_apply] at hi
      have hsum_single :
          ∑ j : Fin N, (m j - cellMassMap S z (γ t) j) *
            Pi.single (M := fun _ : Fin N ↦ ℝ) i (1 : ℝ) j =
            m i - cellMassMap S z (γ t) i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum_single] at hi
      linarith
    have hw₁_pos : ∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z w₁ i) := by
      intro i
      have hpos : 0 < (S.μ (laguerreCellOfSeeds S.Ω z w₁ i)).toReal := by
        change 0 < cellMassMap S z w₁ i
        rw [hw₁_mass]
        exact hm_pos i
      exact (ENNReal.toReal_pos_iff.mp hpos).1
    have hγ0 : γ 0 = w₁ := by simp [γ]
    have hγ_deriv : HasDerivAt γ (w' - w₁) (0 : ℝ) := by
      have h1 : γ = fun t ↦ w₁ + t • (w' - w₁) := by
        ext t i; simp [γ]; ring
      rw [h1]
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (w' - w₁)).const_add w₁
      rwa [one_smul] at h2
    have hG_deriv : HasDerivAt (cellMassMap S z ∘ γ)
        (graphLaplacianOfSeeds S z w₁ *ᵥ (w' - w₁)) (0 : ℝ) := by
      have hfd := (ext_semiDiscrete_cellMass_contDiff S z hz hw₁_pos).2
      have hfd' : HasFDerivAt (cellMassMap S z)
          (Matrix.toLin' (graphLaplacianOfSeeds S z w₁)).toContinuousLinearMap (γ 0) := by
        rwa [hγ0]
      exact hfd'.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hG_deriv0 : HasDerivWithinAt (cellMassMap S z ∘ γ) 0 (Set.Icc 0 1) (0 : ℝ) := by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ m) 0 (Set.Icc 0 1) (0 : ℝ) :=
        hasDerivWithinAt_const (0 : ℝ) _ m
      exact hc.congr (fun t ht ↦ hG_const t ht) (hG_const 0 ⟨le_rfl, zero_le_one⟩)
    have hL_zero : graphLaplacianOfSeeds S z w₁ *ᵥ (w' - w₁) = 0 := by
      have huniq := (uniqueDiffOn_Icc zero_lt_one (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one)).eq
        hG_deriv.hasDerivWithinAt hG_deriv0
      simpa using congrArg (fun L : ℝ →L[ℝ] (Fin N → ℝ) ↦ L (1 : ℝ)) huniq
    obtain ⟨c, hc⟩ := hker w₁ hw₁_pos (w' - w₁) hL_zero
    have hsum_diff : ∑ i : Fin N, (w' - w₁) i = 0 := by
      simp [Pi.sub_apply, Finset.sum_sub_distrib, hw'_sum, hw₁_sum]
    have hc0 : c = 0 := by
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hNc : (N : ℝ) * c = 0 := by
        simpa [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          hsum_diff
      exact (mul_eq_zero.mp hNc).resolve_left hN
    ext i
    have hi := hc i
    rw [Pi.sub_apply, hc0] at hi
    linarith

end Uniqueness

/-! ## Section 3: `C¹` Regularity of `θ ↦ w(θ)` via the Inverse Function Theorem -/

section WeightRegularity

/-- Augmented map `Φ(w)_i = μ(L^i(w)) + (∑_j w_j) / N` used to invert the constrained cell-mass
equation `G(w) = m, ∑ w = 0` directly in `ℝ^N` via `ContDiffAt.localInverse`. -/
private noncomputable def augmentedCellMassMap {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ cellMassMap S z w i + (∑ j : Fin N, w j) / (N : ℝ)

private noncomputable def meanBroadcastCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u _ ↦ (∑ j : Fin N, u j) / (N : ℝ)
      map_add' := fun u v ↦ by
        ext _; simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c u ↦ by
        ext _
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc] }

private lemma augmentedCellMassMap_eq {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    augmentedCellMassMap S z = fun w ↦ cellMassMap S z w + meanBroadcastCLM N w := by
  ext w i
  rfl

private lemma augmentedCellMassMap_eq_iff {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (w m : Fin N → ℝ) (hm_sum : ∑ i, m i = 1) :
    augmentedCellMassMap S z w = m ↔ cellMassMap S z w = m ∧ ∑ i, w i = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin N, augmentedCellMassMap S z w i = ∑ i : Fin N, m i := by rw [h]
    simp only [augmentedCellMassMap, Finset.sum_add_distrib, sum_cellMassMap_eq_one S z hz w,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_sum] at hsum
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hw_sum : ∑ j : Fin N, w j = 0 := by
      have : (N : ℝ) * ((∑ j : Fin N, w j) / (N : ℝ)) = ∑ j : Fin N, w j := by
        field_simp [hN]
      linarith
    refine ⟨?_, hw_sum⟩
    ext i
    have hi := congrFun h i
    simpa [augmentedCellMassMap, hw_sum] using hi
  · rintro ⟨hm, hsum⟩
    ext i
    simp [augmentedCellMassMap, hm, hsum]

private noncomputable def augmentedDerivCLE {d N : ℕ} [NeZero d] [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (w : Fin N → ℝ)
    (hker : ∀ u : Fin N → ℝ, graphLaplacianOfSeeds S z w *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c) :
    (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) := by
  let Llin : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    Matrix.toLin' (graphLaplacianOfSeeds S z w) + (meanBroadcastCLM N).toLinearMap
  have hinj : Function.Injective Llin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hsum : ∑ i : Fin N, Llin u i = 0 := by rw [hu]; simp
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hsum_u : ∑ j : Fin N, u j = 0 := by
      simp only [Llin, LinearMap.add_apply, Matrix.toLin'_apply, ContinuousLinearMap.coe_coe,
        meanBroadcastCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, Finset.sum_add_distrib, sum_graphLaplacianOfSeeds_mulVec S z hz w u,
        zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have : (N : ℝ) * ((∑ j : Fin N, u j) / (N : ℝ)) = ∑ j : Fin N, u j := by
        field_simp [hN]
      linarith
    have hLu : graphLaplacianOfSeeds S z w *ᵥ u = 0 := by
      ext i
      have hi := congrFun hu i
      simpa [Llin, Matrix.toLin'_apply, meanBroadcastCLM, hsum_u] using hi
    obtain ⟨c, hc⟩ := hker u hLu
    have hc0 : c = 0 := by
      have hNc : (N : ℝ) * c = 0 := by
        simpa [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum_u
      exact (mul_eq_zero.mp hNc).resolve_left hN
    ext i
    rw [hc i, hc0, Pi.zero_apply]
  exact (LinearEquiv.ofInjectiveEndo Llin hinj).toContinuousLinearEquiv

private lemma contDiffAt_weight_of_unique {d r N : ℕ} [NeZero d] [NeZero N]
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (m : EuclideanSpace ℝ (Fin r) → Fin N → ℝ)
    (hm_diff : ContDiffOn ℝ 1 m D)
    (hm_pos : ∀ θ ∈ D, ∀ i, 0 < m θ i)
    (hm_sum : ∀ θ ∈ D, ∑ i, m θ i = 1)
    (hker : ∀ w : Fin N → ℝ, (∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z w i)) →
      ∀ u : Fin N → ℝ, graphLaplacianOfSeeds S z w *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c)
    (w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ)
    (hw_spec : ∀ θ ∈ D, cellMassMap S z (w θ) = m θ ∧ ∑ i, w θ i = 0)
    (hw_uniq : ∀ θ ∈ D, ∀ w', cellMassMap S z w' = m θ → ∑ i, w' i = 0 → w' = w θ)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) :
    ContDiffAt ℝ 1 w θ := by
  have hw_pos : ∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z (w θ) i) := by
    intro i
    have hpos : 0 < (S.μ (laguerreCellOfSeeds S.Ω z (w θ) i)).toReal := by
      change 0 < cellMassMap S z (w θ) i
      rw [(hw_spec θ hθ).1]
      exact hm_pos θ hθ i
    exact (ENNReal.toReal_pos_iff.mp hpos).1
  obtain ⟨hG_cd, hG_fd⟩ := ext_semiDiscrete_cellMass_contDiff S z hz hw_pos
  let E := augmentedDerivCLE S z hz (w θ) (hker (w θ) hw_pos)
  have hΦ_cd : ContDiffAt ℝ 1 (augmentedCellMassMap S z) (w θ) := by
    rw [augmentedCellMassMap_eq]
    exact hG_cd.add (meanBroadcastCLM N).contDiff.contDiffAt
  have hΦ_fd : HasFDerivAt (augmentedCellMassMap S z)
      (E : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (w θ) := by
    have hE : (E : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) =
        (Matrix.toLin' (graphLaplacianOfSeeds S z (w θ))).toContinuousLinearMap +
          meanBroadcastCLM N := by
      ext u i
      rfl
    rw [augmentedCellMassMap_eq, hE]
    exact hG_fd.add (meanBroadcastCLM N).hasFDerivAt
  let g : (Fin N → ℝ) → (Fin N → ℝ) := hΦ_cd.localInverse hΦ_fd one_ne_zero
  have hΦw : augmentedCellMassMap S z (w θ) = m θ :=
    (augmentedCellMassMap_eq_iff S z hz (w θ) (m θ) (hm_sum θ hθ)).mpr (hw_spec θ hθ)
  have hg_cd : ContDiffAt ℝ 1 g (m θ) := by
    simpa [g, hΦw] using hΦ_cd.to_localInverse hΦ_fd one_ne_zero
  have hright : ∀ᶠ y in 𝓝 (m θ), augmentedCellMassMap S z (g y) = y := by
    have hr := (hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero).eventually_right_inverse
    rw [hΦw] at hr
    exact hr
  have hm_at : ContDiffAt ℝ 1 m θ := hm_diff.contDiffAt (hD.mem_nhds hθ)
  have hev_eq : w =ᶠ[𝓝 θ] fun θ' ↦ g (m θ') := by
    filter_upwards [hD.mem_nhds hθ, hm_at.continuousAt.eventually hright] with θ' hθ' hinv
    have hpair := (augmentedCellMassMap_eq_iff S z hz (g (m θ')) (m θ') (hm_sum θ' hθ')).mp hinv
    exact (hw_uniq θ' hθ' (g (m θ')) hpair.1 hpair.2).symm
  exact (hg_cd.comp θ hm_at).congr_of_eventuallyEq hev_eq

end WeightRegularity

/-! ## Section 4: `L²(μ)` Differentiability and `C¹` Regularity of `θ ↦ φ_{N,θ}` -/

section PotentialRegularity

/-- Full-`μ`-measure set of points in `Ω` lying in a unique Laguerre cell (avoiding all
pairwise cell boundaries `L^i ∩ L^j`, `i ≠ j`). -/
private def uniqueCellSet {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω \ ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j),
    laguerreCellOfSeeds Ω z w i ∩ laguerreCellOfSeeds Ω z w j

private lemma ae_mem_uniqueCellSet {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z) (w : Fin N → ℝ) :
    ∀ᵐ x ∂S.μ, x ∈ uniqueCellSet S.Ω z w := by
  have hbad : S.μ (⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j),
      laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j) = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simpa [hij] using μ_inter_laguerreCellOfSeeds_eq_zero S z hz w hij
  have hcompl : S.μ (uniqueCellSet S.Ω z w)ᶜ = 0 := by
    rw [uniqueCellSet, Set.compl_sdiff]
    refine le_antisymm ?_ zero_le
    calc
      S.μ ((⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j),
            laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j) ∪ S.Ωᶜ)
        ≤ S.μ (⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j),
            laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j) + S.μ S.Ωᶜ :=
          measure_union_le _ _
      _ = 0 := by rw [hbad, S.μ_compl_Ω, add_zero]
  rw [ae_iff]
  exact hcompl

private lemma uniqueCellSet_exists_strict {d N : ℕ} [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ uniqueCellSet Ω z w) :
    ∃ i₀ : Fin N, x ∈ laguerreCellOfSeeds Ω z w i₀ ∧
      ∀ j : Fin N, j ≠ i₀ →
        ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j <
          ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w i₀ := by
  have hxΩ : x ∈ Ω := hx.1
  have hnot_inter : ∀ i j : Fin N, i ≠ j →
      ¬ (x ∈ laguerreCellOfSeeds Ω z w i ∧ x ∈ laguerreCellOfSeeds Ω z w j) := by
    intro i j hij h
    exact hx.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, h⟩⟩⟩)
  have hmemU : x ∈ ⋃ i : Fin N, laguerreCellOfSeeds Ω z w i := by
    rwa [iUnion_laguerreCellOfSeeds]
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmemU
  refine ⟨i₀, hi₀, fun j hji ↦ ?_⟩
  have hle : ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j ≤
      ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w i₀ := by
    have h1 := hi₀.2 j
    unfold quadCost at h1
    rw [norm_sub_sq_real, norm_sub_sq_real] at h1
    linarith
  refine lt_of_le_of_ne hle fun heq ↦ hnot_inter i₀ j hji.symm ⟨hi₀, ⟨hxΩ, fun k ↦ ?_⟩⟩
  have h1 := hi₀.2 k
  unfold quadCost at h1 ⊢
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1 ⊢
  linarith

private lemma rawDiscretePotential_eq_of_strict {d N : ℕ} [NeZero N]
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {i₀ : Fin N}
    (hstrict : ∀ j : Fin N, j ≠ i₀ →
      ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j <
        ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w i₀) :
    rawDiscretePotential z w x = ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w i₀ := by
  unfold rawDiscretePotential
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j _
    by_cases hji : j = i₀
    · subst hji; exact le_rfl
    · exact (hstrict j hji).le
  · exact Finset.le_sup' (f := fun i ↦ ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i)
      (Finset.mem_univ i₀)

private lemma mem_laguerreCellOfSeeds_iff_strict {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hxΩ : x ∈ Ω) {i₀ : Fin N}
    (hstrict : ∀ j : Fin N, j ≠ i₀ →
      ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j <
        ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w i₀) (i : Fin N) :
    x ∈ laguerreCellOfSeeds Ω z w i ↔ i = i₀ := by
  constructor
  · intro hi
    by_contra hne
    have h1 := hi.2 i₀
    have h2 := hstrict i hne
    unfold quadCost at h1
    rw [norm_sub_sq_real, norm_sub_sq_real] at h1
    linarith
  · rintro rfl
    refine ⟨hxΩ, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · have h2 := hstrict j hji
      unfold quadCost
      rw [norm_sub_sq_real, norm_sub_sq_real]
      linarith

private lemma L2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [sq]

/-- Canonical `L²(μ)` representative of the unnormalised discrete potential `φ̂_N`. -/
private noncomputable def rawDiscretePotentialLp {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) : Lp ℝ 2 S.μ :=
  toLpOfContinuousOn S (continuous_rawDiscretePotential z w).continuousOn

/-- Orthogonal projection onto mean-zero functions in `L²(μ)`:
`f ↦ f - (∫ f dμ) · 1`. -/
private noncomputable def meanZeroProj {d : ℕ} (S : SourceData d) :
    Lp ℝ 2 S.μ →L[ℝ] Lp ℝ 2 S.μ :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 S.μ) -
    (innerSL ℝ (Lp.const 2 S.μ (1 : ℝ))).smulRight (Lp.const 2 S.μ (1 : ℝ))

private lemma inner_const_one_eq_integral {d : ℕ} (S : SourceData d) (f : Lp ℝ 2 S.μ) :
    ⟪Lp.const 2 S.μ (1 : ℝ), f⟫ = ∫ x, f x ∂S.μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := S.μ) (1 : ℝ)] with x hx
  simp

private lemma meanZeroProj_rawDiscretePotentialLp {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    meanZeroProj S (rawDiscretePotentialLp S z w) = meanZeroDiscretePotentialLp S z w := by
  have hint_eq : ∫ x, (rawDiscretePotentialLp S z w) x ∂S.μ =
      ∫ x, rawDiscretePotential z w x ∂S.μ :=
    integral_congr_ae (MemLp.coeFn_toLp
      (memLp_of_continuousOn S (continuous_rawDiscretePotential z w).continuousOn))
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (rawDiscretePotentialLp S z w)
      ((⟪Lp.const 2 S.μ (1 : ℝ), rawDiscretePotentialLp S z w⟫) • Lp.const 2 S.μ (1 : ℝ)),
    Lp.coeFn_smul (⟪Lp.const 2 S.μ (1 : ℝ), rawDiscretePotentialLp S z w⟫) (Lp.const 2 S.μ (1 : ℝ)),
    Lp.coeFn_const (p := 2) (μ := S.μ) (1 : ℝ),
    MemLp.coeFn_toLp (memLp_of_continuousOn S (continuous_rawDiscretePotential z w).continuousOn),
    MemLp.coeFn_toLp (memLp_of_continuousOn S
      (f := meanZeroPotential S.μ (rawDiscretePotential z w))
      (((continuous_rawDiscretePotential z w).sub continuous_const).continuousOn))] with
      x hsub hsmul hconst hraw hmz
  change (rawDiscretePotentialLp S z w -
      ⟪Lp.const 2 S.μ (1 : ℝ), rawDiscretePotentialLp S z w⟫ • Lp.const 2 S.μ (1 : ℝ)) x = _
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul, mul_one,
    inner_const_one_eq_integral, hint_eq]
  unfold rawDiscretePotentialLp meanZeroDiscretePotentialLp toLpOfContinuousOn
  rw [hraw, hmz]
  rfl

private lemma cellReconstructionOfSeeds_coeFn_ae {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w u : Fin N → ℝ) :
    ∀ᵐ x ∂S.μ, (cellReconstructionOfSeeds S z w u) x =
      ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z w i).indicator (fun _ ↦ u i) x := by
  let term : Fin N → Lp ℝ 2 S.μ := fun i ↦
    indicatorConstLp 2 (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet
      (measure_ne_top S.μ _) (u i)
  have hsum : ∀ (s : Finset (Fin N)),
      ∀ᵐ x ∂S.μ, (∑ i ∈ s, term i) x =
        ∑ i ∈ s, (laguerreCellOfSeeds S.Ω z w i).indicator (fun _ ↦ u i) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 S.μ] with x _
      simp
    | @insert a s has ih =>
      filter_upwards [Lp.coeFn_add (term a) (∑ i ∈ s, term i),
        indicatorConstLp_coeFn (p := 2)
          (hs := (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w a).measurableSet)
          (hμs := measure_ne_top S.μ _) (c := u a),
        ih] with x hadd ha hs
      rw [Finset.sum_insert has, hadd, Pi.add_apply, Finset.sum_insert has]
      exact congrArg₂ (· + ·) ha hs
  exact hsum Finset.univ

private lemma integral_cellReconstructionOfSeeds {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w u : Fin N → ℝ) :
    ∫ x, (cellReconstructionOfSeeds S z w u) x ∂S.μ = ∑ i : Fin N, cellMassMap S z w i * u i := by
  rw [integral_congr_ae (cellReconstructionOfSeeds_coeFn_ae S z w u)]
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _
      (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet]
    rfl
  · intro i _
    exact (integrable_const (u i)).indicator
      (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet

private lemma cellReconstructionOfSeeds_ones {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z) (w : Fin N → ℝ) :
    cellReconstructionOfSeeds S z w (fun _ ↦ 1) = Lp.const 2 S.μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [cellReconstructionOfSeeds_coeFn_ae S z w (fun _ ↦ 1),
    Lp.coeFn_const (p := 2) (μ := S.μ) (1 : ℝ),
    ae_mem_uniqueCellSet S z hz w] with x hcoe hconst hx
  rw [hcoe, hconst]
  obtain ⟨i₀, _, hstrict⟩ := uniqueCellSet_exists_strict hx
  rw [Finset.sum_eq_single i₀]
  · have hi₀ : x ∈ laguerreCellOfSeeds S.Ω z w i₀ :=
      (mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict i₀).mpr rfl
    simp [hi₀]
  · intro j _ hji
    have hj : x ∉ laguerreCellOfSeeds S.Ω z w j := by
      rw [mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict j]; exact hji
    simp [hj]
  · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'

private lemma meanZeroProj_cellReconstructionOfSeeds {d N : ℕ} [NeZero N] (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z) (w u : Fin N → ℝ) :
    meanZeroProj S (cellReconstructionOfSeeds S z w u) =
      cellReconstructionOfSeeds S z w (fun i ↦ u i - ∑ j, cellMassMap S z w j * u j) := by
  have hsub : (fun i ↦ u i - ∑ j, cellMassMap S z w j * u j) =
      u - (∑ j, cellMassMap S z w j * u j) • (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext _; simp
  rw [hsub, map_sub, map_smul, cellReconstructionOfSeeds_ones S z hz w]
  change cellReconstructionOfSeeds S z w u -
      ⟪Lp.const 2 S.μ (1 : ℝ), cellReconstructionOfSeeds S z w u⟫ • Lp.const 2 S.μ (1 : ℝ) = _
  rw [inner_const_one_eq_integral, integral_cellReconstructionOfSeeds]

private lemma hasFDerivAt_rawDiscretePotentialLp {d r N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ}
    {θ : EuclideanSpace ℝ (Fin r)} {dw : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin N → ℝ)}
    (hw : HasFDerivAt w dw θ) :
    HasFDerivAt (fun θ' ↦ rawDiscretePotentialLp S z (w θ'))
      ((cellReconstructionOfSeeds S z (w θ)).toContinuousLinearMap.comp dw) θ := by
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] Lp ℝ 2 S.μ :=
    (cellReconstructionOfSeeds S z (w θ)).toContinuousLinearMap.comp dw
  rw [hasFDerivAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_contra hnot
  have hfreq : ∃ᶠ θ' in 𝓝 θ,
      ε ≤ ‖θ' - θ‖⁻¹ * ‖rawDiscretePotentialLp S z (w θ') - rawDiscretePotentialLp S z (w θ) -
        L (θ' - θ)‖ := by
    intro hsmall
    apply hnot
    filter_upwards [hsmall] with y hy
    have hnn : 0 ≤ ‖y - θ‖⁻¹ *
        ‖rawDiscretePotentialLp S z (w y) - rawDiscretePotentialLp S z (w θ) - L (y - θ)‖ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_not_ge hy
  have hex : ∀ n : ℕ, ∃ θ' : EuclideanSpace ℝ (Fin r),
      dist θ' θ < ((n : ℝ) + 1)⁻¹ ∧
      ε ≤ ‖θ' - θ‖⁻¹ * ‖rawDiscretePotentialLp S z (w θ') - rawDiscretePotentialLp S z (w θ) -
        L (θ' - θ)‖ := by
    intro n
    have hmem : Metric.ball θ ((n : ℝ) + 1)⁻¹ ∈ 𝓝 θ :=
      Metric.ball_mem_nhds θ (by positivity)
    exact (hfreq.and_eventually hmem).exists.imp fun y hy ↦ ⟨hy.2, hy.1⟩
  choose θs hθs_dist hθs_ge using hex
  have hθs_tendsto : Tendsto θs atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
    refine ⟨N₀, fun n hn ↦ (hθs_dist n).trans ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : δ⁻¹ < (n : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    exact (inv_lt_comm₀ hpos hδ).mpr hlt
  have hw_tendsto : Tendsto (fun n ↦ w (θs n)) atTop (𝓝 (w θ)) :=
    hw.continuousAt.tendsto.comp hθs_tendsto
  have hθs_ne : ∀ n, θs n ≠ θ := by
    intro n heq
    have hge := hθs_ge n
    rw [heq, sub_self, norm_zero, inv_zero, zero_mul] at hge
    linarith
  have hw_o : Tendsto (fun n ↦ ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ - dw (θs n - θ)‖)
      atTop (𝓝 0) :=
    (hasFDerivAt_iff_tendsto.mp hw).comp hθs_tendsto
  have hratio_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ‖ ≤ M := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hw_o 1 zero_lt_one
    have hne : (Finset.range (N₁ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩
    let finMax : ℝ := (Finset.range (N₁ + 1)).sup' hne
      (fun n ↦ ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ‖)
    refine ⟨max (1 + ‖dw‖) (max finMax 0), le_max_of_le_right (le_max_right _ _), fun n ↦ ?_⟩
    by_cases hn : N₁ ≤ n
    · refine le_trans ?_ (le_max_left _ _)
      have hsmall : ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ - dw (θs n - θ)‖ < 1 := by
        have hnn : 0 ≤ ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ - dw (θs n - θ)‖ := by positivity
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₁ n hn
      have htri : ‖w (θs n) - w θ‖ ≤ ‖w (θs n) - w θ - dw (θs n - θ)‖ + ‖dw (θs n - θ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (w (θs n) - w θ - dw (θs n - θ)) (dw (θs n - θ))
      have hdw : ‖dw (θs n - θ)‖ ≤ ‖dw‖ * ‖θs n - θ‖ := dw.le_opNorm _
      have hpos : 0 < ‖θs n - θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hθs_ne n))
      calc
        ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ‖
          ≤ ‖θs n - θ‖⁻¹ * (‖w (θs n) - w θ - dw (θs n - θ)‖ + ‖dw‖ * ‖θs n - θ‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ - dw (θs n - θ)‖ + ‖dw‖ := by
            rw [mul_add]; congr 1; field_simp [hpos.ne']
        _ ≤ 1 + ‖dw‖ := by linarith
    · refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
      exact Finset.le_sup' (f := fun k ↦ ‖θs k - θ‖⁻¹ * ‖w (θs k) - w θ‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hn)))
  obtain ⟨M, _, hM⟩ := hratio_bd
  let F : ℕ → Lp ℝ 2 S.μ := fun n ↦
    ‖θs n - θ‖⁻¹ • (rawDiscretePotentialLp S z (w (θs n)) - rawDiscretePotentialLp S z (w θ) -
      L (θs n - θ))
  have hF_ae : ∀ n, ∀ᵐ x ∂S.μ,
      F n x = ‖θs n - θ‖⁻¹ * (rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x -
        ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z (w θ) i).indicator
          (fun _ ↦ dw (θs n - θ) i) x) := by
    intro n
    filter_upwards [Lp.coeFn_smul (‖θs n - θ‖⁻¹)
        (rawDiscretePotentialLp S z (w (θs n)) - rawDiscretePotentialLp S z (w θ) - L (θs n - θ)),
      Lp.coeFn_sub (rawDiscretePotentialLp S z (w (θs n)) - rawDiscretePotentialLp S z (w θ))
        (L (θs n - θ)),
      Lp.coeFn_sub (rawDiscretePotentialLp S z (w (θs n))) (rawDiscretePotentialLp S z (w θ)),
      MemLp.coeFn_toLp (memLp_of_continuousOn S
        (continuous_rawDiscretePotential z (w (θs n))).continuousOn),
      MemLp.coeFn_toLp (memLp_of_continuousOn S
        (continuous_rawDiscretePotential z (w θ)).continuousOn),
      cellReconstructionOfSeeds_coeFn_ae S z (w θ) (dw (θs n - θ))] with
      x hsmul hsub1 hsub2 hraw1 hraw2 hcell
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
    unfold rawDiscretePotentialLp toLpOfContinuousOn
    rw [hraw1, hraw2]
    exact congrArg (fun t ↦ ‖θs n - θ‖⁻¹ * (rawDiscretePotential z (w (θs n)) x -
      rawDiscretePotential z (w θ) x - t)) hcell
  have h_all_ae : ∀ᵐ x ∂S.μ, x ∈ uniqueCellSet S.Ω z (w θ) ∧
      ∀ n, F n x = ‖θs n - θ‖⁻¹ *
        (rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x -
          ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z (w θ) i).indicator
            (fun _ ↦ dw (θs n - θ) i) x) :=
    (ae_mem_uniqueCellSet S z hz (w θ)).and (ae_all_iff.mpr hF_ae)
  have hsq_tendsto : Tendsto (fun n ↦ ∫ x, (F n x) ^ 2 ∂S.μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂S.μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M + ‖dw‖) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((Lp.aestronglyMeasurable (F n)).pow 2)
    · intro n
      filter_upwards [h_all_ae] with x ⟨hx, hFx⟩
      rw [hFx n, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      obtain ⟨i₀, _, hstrict⟩ := uniqueCellSet_exists_strict hx
      have hcell_val : ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z (w θ) i).indicator
          (fun _ ↦ dw (θs n - θ) i) x = dw (θs n - θ) i₀ := by
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : x ∈ laguerreCellOfSeeds S.Ω z (w θ) i₀ :=
            (mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict i₀).mpr rfl
          simp [hi₀]
        · intro j _ hji
          have hj : x ∉ laguerreCellOfSeeds S.Ω z (w θ) j := by
            rw [mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict j]; exact hji
          simp [hj]
        · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'
      rw [hcell_val]
      have hpos : 0 < ‖θs n - θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hθs_ne n))
      have habs : |‖θs n - θ‖⁻¹ * (rawDiscretePotential z (w (θs n)) x -
          rawDiscretePotential z (w θ) x - dw (θs n - θ) i₀)| ≤ M + ‖dw‖ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        have h1 : |rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x -
            dw (θs n - θ) i₀| ≤
            |rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x| +
              |dw (θs n - θ) i₀| := abs_sub _ _
        have h2 : |rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x| ≤
            ‖w (θs n) - w θ‖ := rawDiscretePotential_sub_abs_le z (w (θs n)) (w θ) x
        have h3 : |dw (θs n - θ) i₀| ≤ ‖dw‖ * ‖θs n - θ‖ := by
          calc
            |dw (θs n - θ) i₀| = ‖dw (θs n - θ) i₀‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖dw (θs n - θ)‖ := norm_le_pi_norm (dw (θs n - θ)) i₀
            _ ≤ ‖dw‖ * ‖θs n - θ‖ := dw.le_opNorm _
        calc
          ‖θs n - θ‖⁻¹ * |rawDiscretePotential z (w (θs n)) x - rawDiscretePotential z (w θ) x -
              dw (θs n - θ) i₀|
            ≤ ‖θs n - θ‖⁻¹ * (‖w (θs n) - w θ‖ + ‖dw‖ * ‖θs n - θ‖) :=
              mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) (inv_nonneg.mpr hpos.le)
          _ = ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ‖ + ‖dw‖ := by
              rw [mul_add]; congr 1; field_simp [hpos.ne']
          _ ≤ M + ‖dw‖ := by linarith [hM n]
      nlinarith [abs_nonneg (‖θs n - θ‖⁻¹ * (rawDiscretePotential z (w (θs n)) x -
        rawDiscretePotential z (w θ) x - dw (θs n - θ) i₀)),
        sq_abs (‖θs n - θ‖⁻¹ * (rawDiscretePotential z (w (θs n)) x -
        rawDiscretePotential z (w θ) x - dw (θs n - θ) i₀)),
        norm_nonneg dw]
    · filter_upwards [h_all_ae] with x ⟨hx, hFx⟩
      obtain ⟨i₀, _, hstrict⟩ := uniqueCellSet_exists_strict hx
      have hcell_val : ∀ n, ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z (w θ) i).indicator
          (fun _ ↦ dw (θs n - θ) i) x = dw (θs n - θ) i₀ := by
        intro n
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : x ∈ laguerreCellOfSeeds S.Ω z (w θ) i₀ :=
            (mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict i₀).mpr rfl
          simp [hi₀]
        · intro j _ hji
          have hj : x ∉ laguerreCellOfSeeds S.Ω z (w θ) j := by
            rw [mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict j]; exact hji
          simp [hj]
        · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'
      have hev_strict : ∀ᶠ n in atTop, ∀ j : Fin N, j ≠ i₀ →
          ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w (θs n) j <
            ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w (θs n) i₀ := by
        rw [eventually_all]
        intro j
        by_cases hji : j = i₀
        · exact Eventually.of_forall fun _ h ↦ absurd hji h
        · have hlim : Tendsto (fun n ↦
              (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w (θs n) i₀) -
              (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w (θs n) j)) atTop
              (𝓝 ((⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w θ i₀) -
                (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w θ j))) := by
            have hi₀_t : Tendsto (fun n ↦ w (θs n) i₀) atTop (𝓝 (w θ i₀)) :=
              (continuous_apply i₀).continuousAt.tendsto.comp hw_tendsto
            have hj_t : Tendsto (fun n ↦ w (θs n) j) atTop (𝓝 (w θ j)) :=
              (continuous_apply j).continuousAt.tendsto.comp hw_tendsto
            exact (tendsto_const_nhds.add hi₀_t).sub (tendsto_const_nhds.add hj_t)
          have hpos : 0 < (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w θ i₀) -
              (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w θ j) := sub_pos.mpr (hstrict j hji)
          exact (hlim.eventually (Ioi_mem_nhds hpos)).mono fun n hn _ ↦ sub_pos.mp hn
      have hFn_abs : ∀ᶠ n in atTop,
          |F n x| ≤ ‖θs n - θ‖⁻¹ * ‖w (θs n) - w θ - dw (θs n - θ)‖ := by
        filter_upwards [hev_strict] with n hn
        rw [hFx n, hcell_val n, rawDiscretePotential_eq_of_strict hn,
          rawDiscretePotential_eq_of_strict hstrict]
        have hcancel : (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w (θs n) i₀) -
            (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w θ i₀) - dw (θs n - θ) i₀ =
            (w (θs n) - w θ - dw (θs n - θ)) i₀ := by
          simp [Pi.sub_apply]
        rw [hcancel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (w (θs n) - w θ - dw (θs n - θ)) i₀
      have hFn_zero : Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hFn_abs.mono fun n hn ↦ by simpa [Real.norm_eq_abs] using hn) hw_o
      simpa using hFn_zero.pow 2
  have hnorm_sq_tendsto : Tendsto (fun n ↦ ‖F n‖ ^ 2) atTop (𝓝 0) := by
    simpa [L2_norm_sq_eq_integral] using hsq_tendsto
  have hnorm_sq_ge : ∀ n, ε ^ 2 ≤ ‖F n‖ ^ 2 := by
    intro n
    have hnormF : ‖F n‖ = ‖θs n - θ‖⁻¹ *
        ‖rawDiscretePotentialLp S z (w (θs n)) - rawDiscretePotentialLp S z (w θ) -
          L (θs n - θ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [hnormF]
    exact sq_le_sq' (by linarith [hθs_ge n]) (hθs_ge n)
  have hle0 : ε ^ 2 ≤ 0 := ge_of_tendsto hnorm_sq_tendsto (Eventually.of_forall hnorm_sq_ge)
  nlinarith

private lemma continuousAt_indicatorConstLp_laguerreCell {d r N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ} {θ : EuclideanSpace ℝ (Fin r)}
    (hw_cont : ContinuousAt w θ) (i : Fin N) :
    ContinuousAt
      (fun θ' ↦ indicatorConstLp 2
        (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
        (measure_ne_top S.μ _) (1 : ℝ)) θ := by
  let f : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 S.μ := fun θ' ↦
    indicatorConstLp 2
      (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
      (measure_ne_top S.μ _) (1 : ℝ)
  change ContinuousAt f θ
  rw [Metric.continuousAt_iff']
  intro ε hε
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ θ' : EuclideanSpace ℝ (Fin r),
      dist θ' θ < ((n : ℝ) + 1)⁻¹ ∧ ε ≤ dist (f θ') (f θ) := by
    intro n
    by_contra hall
    push Not at hall
    exact hnot (Metric.eventually_nhds_iff.mpr
      ⟨((n : ℝ) + 1)⁻¹, by positivity, fun y hy ↦ hall y hy⟩)
  choose θs hθs_dist hθs_ge using hex
  have hθs_tendsto : Tendsto θs atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
    refine ⟨N₀, fun n hn ↦ (hθs_dist n).trans ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : δ⁻¹ < (n : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    exact (inv_lt_comm₀ hpos hδ).mpr hlt
  have hw_tendsto : Tendsto (fun n ↦ w (θs n)) atTop (𝓝 (w θ)) :=
    hw_cont.tendsto.comp hθs_tendsto
  have hdiff_ae : ∀ n, ∀ᵐ x ∂S.μ,
      (f (θs n) - f θ) x =
        (laguerreCellOfSeeds S.Ω z (w (θs n)) i).indicator (fun _ ↦ (1 : ℝ)) x -
        (laguerreCellOfSeeds S.Ω z (w θ) i).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro n
    filter_upwards [Lp.coeFn_sub (f (θs n)) (f θ),
      indicatorConstLp_coeFn (p := 2)
        (hs := (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w (θs n)) i).measurableSet)
        (hμs := measure_ne_top S.μ _) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2)
        (hs := (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ) i).measurableSet)
        (hμs := measure_ne_top S.μ _) (c := (1 : ℝ))] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have h_all : ∀ᵐ x ∂S.μ, x ∈ uniqueCellSet S.Ω z (w θ) ∧
      ∀ n, (f (θs n) - f θ) x =
        (laguerreCellOfSeeds S.Ω z (w (θs n)) i).indicator (fun _ ↦ (1 : ℝ)) x -
        (laguerreCellOfSeeds S.Ω z (w θ) i).indicator (fun _ ↦ (1 : ℝ)) x :=
    (ae_mem_uniqueCellSet S z hz (w θ)).and (ae_all_iff.mpr hdiff_ae)
  have hsq_tendsto : Tendsto (fun n ↦ ∫ x, ((f (θs n) - f θ) x) ^ 2 ∂S.μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂S.μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro n; exact (Lp.aestronglyMeasurable (f (θs n) - f θ)).pow 2
    · intro n
      filter_upwards [h_all] with x ⟨_, hFx⟩
      rw [hFx n, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases h1 : x ∈ laguerreCellOfSeeds S.Ω z (w (θs n)) i <;>
        by_cases h2 : x ∈ laguerreCellOfSeeds S.Ω z (w θ) i <;> simp [h1, h2]
    · filter_upwards [h_all] with x ⟨hx, hFx⟩
      obtain ⟨i₀, _, hstrict⟩ := uniqueCellSet_exists_strict hx
      have hev_strict : ∀ᶠ n in atTop, ∀ j : Fin N, j ≠ i₀ →
          ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w (θs n) j <
            ⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w (θs n) i₀ := by
        rw [eventually_all]
        intro j
        by_cases hji : j = i₀
        · exact Eventually.of_forall fun _ h ↦ absurd hji h
        · have hlim : Tendsto (fun n ↦
              (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w (θs n) i₀) -
              (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w (θs n) j)) atTop
              (𝓝 ((⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w θ i₀) -
                (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w θ j))) := by
            have hi₀_t : Tendsto (fun n ↦ w (θs n) i₀) atTop (𝓝 (w θ i₀)) :=
              (continuous_apply i₀).continuousAt.tendsto.comp hw_tendsto
            have hj_t : Tendsto (fun n ↦ w (θs n) j) atTop (𝓝 (w θ j)) :=
              (continuous_apply j).continuousAt.tendsto.comp hw_tendsto
            exact (tendsto_const_nhds.add hi₀_t).sub (tendsto_const_nhds.add hj_t)
          have hpos : 0 < (⟪x, z i₀⟫ - (1 / 2 : ℝ) * ‖z i₀‖ ^ 2 + w θ i₀) -
              (⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w θ j) := sub_pos.mpr (hstrict j hji)
          exact (hlim.eventually (Ioi_mem_nhds hpos)).mono fun n hn _ ↦ sub_pos.mp hn
      have hev0 : ∀ᶠ n in atTop, ((f (θs n) - f θ) x) ^ 2 = 0 := by
        filter_upwards [hev_strict] with n hn
        rw [hFx n]
        have hmem_iff : x ∈ laguerreCellOfSeeds S.Ω z (w (θs n)) i ↔
            x ∈ laguerreCellOfSeeds S.Ω z (w θ) i := by
          rw [mem_laguerreCellOfSeeds_iff_strict hx.1 hn i,
            mem_laguerreCellOfSeeds_iff_strict hx.1 hstrict i]
        by_cases hi : x ∈ laguerreCellOfSeeds S.Ω z (w θ) i
        · simp [hi, hmem_iff.mpr hi]
        · simp [hi, mt hmem_iff.mp hi]
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  have hnorm_sq_tendsto : Tendsto (fun n ↦ dist (f (θs n)) (f θ) ^ 2) atTop (𝓝 0) := by
    simpa [dist_eq_norm, L2_norm_sq_eq_integral] using hsq_tendsto
  have hle0 : ε ^ 2 ≤ 0 := ge_of_tendsto hnorm_sq_tendsto
    (Eventually.of_forall fun n ↦ sq_le_sq' (by linarith [hθs_ge n]) (hθs_ge n))
  nlinarith

private lemma continuousAt_cellReconstructionOfSeeds_clm {d r N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ} {θ : EuclideanSpace ℝ (Fin r)}
    (hw_cont : ContinuousAt w θ) :
    ContinuousAt
      (fun θ' ↦ (cellReconstructionOfSeeds S z (w θ')).toContinuousLinearMap) θ := by
  have heq : (fun θ' ↦ (cellReconstructionOfSeeds S z (w θ')).toContinuousLinearMap) =
      fun θ' ↦ ∑ i : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).smulRight
          (indicatorConstLp 2
            (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
            (measure_ne_top S.μ _) (1 : ℝ)) := by
    funext θ'
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change ∑ i : Fin N,
        indicatorConstLp 2
          (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
          (measure_ne_top S.μ _) (u i) =
      (∑ i : Fin N,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).smulRight
          (indicatorConstLp 2
            (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
            (measure_ne_top S.μ _) (1 : ℝ))) u
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs := (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z (w θ') i).measurableSet
    simpa [mul_one] using (smul_indicatorConstLp_real hs (measure_ne_top S.μ _) (u i) (1 : ℝ)).symm
  rw [heq]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.smulRightL ℝ (Fin N → ℝ) (Lp ℝ 2 S.μ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)).continuous.continuousAt.comp
      (continuousAt_indicatorConstLp_laguerreCell S z hz hw_cont i)

end PotentialRegularity

/-! ## Section 5: Main Theorem (`lem:review-discrete-derivative`) -/

/-- **Lemma 4.1 (`lem:review-discrete-derivative`, `sections/applications.tex:9-27`):**
Weight derivatives and the additive constant at fixed resolution `N`.

Parameterized cleanly by the discrete Poincaré kernel condition `hker` (`ker L_N = span{1}`
from Phase 2 `lem:poincare`) so it composes directly with Phase 2. -/
theorem lem_review_discrete_derivative {d r N : ℕ} [NeZero d] [NeZero N]
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (m : EuclideanSpace ℝ (Fin r) → Fin N → ℝ)
    (hm_diff : ContDiffOn ℝ 1 m D)
    (hm_pos : ∀ θ ∈ D, ∀ i, 0 < m θ i)
    (hm_sum : ∀ θ ∈ D, ∑ i, m θ i = 1)
    (hker : ∀ w : Fin N → ℝ, (∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z w i)) →
      ∀ u : Fin N → ℝ, graphLaplacianOfSeeds S z w *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c) :
    ∃ w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ,
      (∀ θ ∈ D,
        (cellMassMap S z (w θ) = m θ ∧ ∑ i, w θ i = 0) ∧
        ∀ w', cellMassMap S z w' = m θ → ∑ i, w' i = 0 → w' = w θ) ∧
      ContDiffOn ℝ 1 w D ∧
      (∀ θ ∈ D,
        HasFDerivAt (cellMassMap S z)
          (Matrix.toLin' (graphLaplacianOfSeeds S z (w θ))).toContinuousLinearMap (w θ)) ∧
      ContDiffOn ℝ 1 (fun θ ↦ meanZeroDiscretePotentialLp S z (w θ)) D ∧
      (∀ θ ∈ D, ∀ a : Fin r,
        let dw : Fin N → ℝ := fderiv ℝ w θ (EuclideanSpace.single a 1)
        let dm : Fin N → ℝ := fderiv ℝ m θ (EuclideanSpace.single a 1)
        let u : Fin N → ℝ := fun i ↦ dw i - ∑ j, m θ j * dw j
        let b : Fin N → ℝ := fun i ↦ dm i / m θ i
        ((graphLaplacianOfSeeds S z (w θ) *ᵥ u = Matrix.diagonal (m θ) *ᵥ b ∧
            ∑ i, m θ i * u i = 0) ∧
          ∀ u', graphLaplacianOfSeeds S z (w θ) *ᵥ u' = Matrix.diagonal (m θ) *ᵥ b →
            ∑ i, m θ i * u' i = 0 → u' = u) ∧
        fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp S z (w θ')) θ
          (EuclideanSpace.single a 1) =
          cellReconstructionOfSeeds S z (w θ) u) := by
  classical
  -- Step 1: Choose the unique zero-sum balanced weight `w θ` for each `θ ∈ D`.
  have hex : ∀ θ ∈ D, ∃! w : Fin N → ℝ, cellMassMap S z w = m θ ∧ ∑ i, w i = 0 :=
    fun θ hθ ↦ existsUnique_zeroSum_balanced_weights S z hz (m θ) (hm_pos θ hθ) (hm_sum θ hθ) hker
  let w : EuclideanSpace ℝ (Fin r) → Fin N → ℝ := fun θ ↦
    if hθ : θ ∈ D then (hex θ hθ).choose else 0
  have hw_spec : ∀ θ ∈ D, cellMassMap S z (w θ) = m θ ∧ ∑ i, w θ i = 0 := by
    intro θ hθ; simp only [w, hθ, ↓reduceDIte]; exact (hex θ hθ).choose_spec.1
  have hw_uniq : ∀ θ ∈ D, ∀ w', cellMassMap S z w' = m θ → ∑ i, w' i = 0 → w' = w θ := by
    intro θ hθ w' hm hsum
    simp only [w, hθ, ↓reduceDIte]
    exact (hex θ hθ).choose_spec.2 w' ⟨hm, hsum⟩
  -- Step 2: `w` is `C¹` on `D`.
  have hw_cdAt : ∀ θ ∈ D, ContDiffAt ℝ 1 w θ := fun θ hθ ↦
    contDiffAt_weight_of_unique S z hz hD m hm_diff hm_pos hm_sum hker w hw_spec hw_uniq hθ
  have hw_cd : ContDiffOn ℝ 1 w D := fun θ hθ ↦ (hw_cdAt θ hθ).contDiffWithinAt
  -- Step 3: Jacobian of `cellMassMap S z` at `w θ` is `L_N(w θ)`.
  have hw_pos : ∀ θ ∈ D, ∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z (w θ) i) := by
    intro θ hθ i
    have hpos : 0 < (S.μ (laguerreCellOfSeeds S.Ω z (w θ) i)).toReal := by
      change 0 < cellMassMap S z (w θ) i
      rw [(hw_spec θ hθ).1]
      exact hm_pos θ hθ i
    exact (ENNReal.toReal_pos_iff.mp hpos).1
  have hG_fd : ∀ θ ∈ D,
      HasFDerivAt (cellMassMap S z)
        (Matrix.toLin' (graphLaplacianOfSeeds S z (w θ))).toContinuousLinearMap (w θ) :=
    fun θ hθ ↦ (ext_semiDiscrete_cellMass_contDiff S z hz (hw_pos θ hθ)).2
  -- Step 4: `θ ↦ meanZeroDiscretePotentialLp S z (w θ)` has explicit Fréchet derivative on `D`
  -- and is `C¹` on `D`.
  let dΦ : EuclideanSpace ℝ (Fin r) →
      (EuclideanSpace ℝ (Fin r) →L[ℝ] Lp ℝ 2 S.μ) := fun θ ↦
    (meanZeroProj S).comp ((cellReconstructionOfSeeds S z (w θ)).toContinuousLinearMap.comp
      (fderiv ℝ w θ))
  have hΦ_fd : ∀ θ ∈ D,
      HasFDerivAt (fun θ' ↦ meanZeroDiscretePotentialLp S z (w θ')) (dΦ θ) θ := by
    intro θ hθ
    have hraw := hasFDerivAt_rawDiscretePotentialLp S z hz
      ((hw_cdAt θ hθ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (meanZeroProj S).hasFDerivAt.comp θ hraw
    simpa only [Function.comp_def, meanZeroProj_rawDiscretePotentialLp] using hcomp
  have hdΦ_cont : ContinuousOn dΦ D := by
    intro θ hθ
    have hrec := continuousAt_cellReconstructionOfSeeds_clm S z hz (hw_cdAt θ hθ).continuousAt
    have hfw : ContinuousAt (fderiv ℝ w) θ := by
      obtain ⟨f', u, hu, hcont, hfd⟩ := contDiffAt_one_iff.mp (hw_cdAt θ hθ)
      exact (hcont.continuousAt hu).congr
        (Filter.mem_of_superset hu fun y hy ↦ (hfd y hy).fderiv.symm)
    have hcomp1 : ContinuousAt
        (fun θ' ↦ (cellReconstructionOfSeeds S z (w θ')).toContinuousLinearMap.comp
          (fderiv ℝ w θ')) θ :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin r)) (Fin N → ℝ) (Lp ℝ 2 S.μ)).continuous₂
        |>.continuousAt.comp (hrec.prodMk hfw)
    have hcomp2 : ContinuousAt dΦ θ :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin r)) (Lp ℝ 2 S.μ) (Lp ℝ 2 S.μ))
        (meanZeroProj S)).continuous.continuousAt.comp hcomp1
    exact hcomp2.continuousWithinAt
  have hΦ_cd : ContDiffOn ℝ 1 (fun θ ↦ meanZeroDiscretePotentialLp S z (w θ)) D := by
    intro θ hθ
    exact (contDiffAt_one_iff.mpr ⟨dΦ, D, hD.mem_nhds hθ, hdΦ_cont, hΦ_fd⟩).contDiffWithinAt
  -- Step 5: Assemble the coordinate derivative equations and `∂_{θ_a} φ_N = I_N u`.
  refine ⟨w, fun θ hθ ↦ ⟨hw_spec θ hθ, hw_uniq θ hθ⟩, hw_cd, hG_fd, hΦ_cd, fun θ hθ a ↦ ?_⟩
  dsimp only
  set dw : Fin N → ℝ := fderiv ℝ w θ (EuclideanSpace.single a 1)
  set dm : Fin N → ℝ := fderiv ℝ m θ (EuclideanSpace.single a 1)
  set u : Fin N → ℝ := fun i ↦ dw i - ∑ j, m θ j * dw j
  set b : Fin N → ℝ := fun i ↦ dm i / m θ i
  -- Differentiate `G(w(θ')) = m(θ')` at `θ` along `e_a`.
  have hGw_eq : (fun θ' ↦ cellMassMap S z (w θ')) =ᶠ[𝓝 θ] m :=
    Filter.mem_of_superset (hD.mem_nhds hθ) fun θ' hθ' ↦ (hw_spec θ' hθ').1
  have hGw_fd : HasFDerivAt (fun θ' ↦ cellMassMap S z (w θ'))
      ((Matrix.toLin' (graphLaplacianOfSeeds S z (w θ))).toContinuousLinearMap.comp
        (fderiv ℝ w θ)) θ :=
    (hG_fd θ hθ).comp θ ((hw_cdAt θ hθ).differentiableAt one_ne_zero).hasFDerivAt
  have hm_fd : HasFDerivAt m (fderiv ℝ m θ) θ :=
    ((hm_diff.contDiffAt (hD.mem_nhds hθ)).differentiableAt one_ne_zero).hasFDerivAt
  have hfd_eq :
      ((Matrix.toLin' (graphLaplacianOfSeeds S z (w θ))).toContinuousLinearMap.comp
        (fderiv ℝ w θ)) = fderiv ℝ m θ :=
    (hGw_fd.congr_of_eventuallyEq hGw_eq.symm).unique hm_fd
  have hLdw : graphLaplacianOfSeeds S z (w θ) *ᵥ dw = dm := by
    have h1 := congrArg (fun L ↦ L (EuclideanSpace.single a 1)) hfd_eq
    simpa [dw, dm, Matrix.toLin'_apply] using h1
  have hMb : Matrix.diagonal (m θ) *ᵥ b = dm := by
    ext i
    simp [Matrix.mulVec_diagonal, b, mul_div_cancel₀ _ (hm_pos θ hθ i).ne']
  have hLu : graphLaplacianOfSeeds S z (w θ) *ᵥ u = Matrix.diagonal (m θ) *ᵥ b := by
    have hu_sub : u = dw - fun _ ↦ ∑ j, m θ j * dw j := rfl
    rw [hu_sub, Matrix.mulVec_sub, graphLaplacianOfSeeds_mulVec_const, sub_zero, hLdw, hMb]
  have hu_mean : ∑ i, m θ i * u i = 0 := by
    simp only [u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum θ hθ, one_mul, sub_self]
  refine ⟨⟨⟨hLu, hu_mean⟩, fun u' hu'_eq hu'_mean ↦ ?_⟩, ?_⟩
  · have hdiff : graphLaplacianOfSeeds S z (w θ) *ᵥ (u' - u) = 0 := by
      rw [Matrix.mulVec_sub, hu'_eq, hLu, sub_self]
    obtain ⟨c, hc⟩ := hker (w θ) (hw_pos θ hθ) (u' - u) hdiff
    have hc0 : c = 0 := by
      have h1 : ∑ i, m θ i * (u' - u) i = 0 := by
        simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hu'_mean, hu_mean]
      have h2 : ∑ i, m θ i * (u' - u) i = c := by
        simp [hc, ← Finset.sum_mul, hm_sum θ hθ]
      linarith
    ext i
    have hi := hc i
    rw [Pi.sub_apply, hc0] at hi
    linarith
  · rw [(hΦ_fd θ hθ).fderiv]
    change meanZeroProj S (cellReconstructionOfSeeds S z (w θ) dw) =
      cellReconstructionOfSeeds S z (w θ) u
    rw [meanZeroProj_cellReconstructionOfSeeds S z hz (w θ) dw, (hw_spec θ hθ).1]

end LaguerreLaplacian.Derivatives

end
