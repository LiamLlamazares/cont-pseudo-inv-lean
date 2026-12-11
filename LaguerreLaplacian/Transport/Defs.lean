/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.StronglyConvexConjugate
public import LaguerreLaplacian.Framework.Defs
public import LaguerreLaplacian.Spectra.EuclideanSpectrum
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ExtendFrom

/-!
# Phase 2 Standing Setup, Laguerre Graphs, and Sobolev Space `H¹(Ω)`

Definitions and pure-Mathlib characterizations for regular transport in
*"Limits of Laguerre graph Laplacians and transport derivatives"* (Lavier & Llamazares):

- Differential operators (`vecDiv`, `secondDirDeriv`, `hessianMatrix`), distributional Hessian
  bounds (`HasDistHessianLowerBound`, `HasDistHessianUpperBound`, `RegularTransportBounds`),
  weak gradients (`HasWeakGradientOn`), and outward unit normals (`IsOutwardUnitNormal`);
- Standing assumptions `(H1)` (`SourceData`, `DiscreteTarget`), semi-discrete optimal transport
  (`quadCost`, `cTransform`, `discreteCTransform`, `kantorovichDual`, `IsKantorovichPotential`,
  `brenierFromKantorovich`, `IsBrenierPotential`, `kantorovichFunctional`,
  `discreteBrenierPotential`), Laguerre cells/facets/transmissibilities, positive semidefinite
  graph Laplacian `graphLaplacian`, mass-normalized operator `graphOp`, discrete energy
  `graphEnergy`, linear isometry `cellReconstruction`, and `pulledBackSeed` / `transportMapExt` /
  `potentialError` / `boundaryStrip` / `boundaryLayerEnergy` / `poincareConst`;
- Sobolev space `sobolevH1` / `SobolevH1`, proved uniqueness `existsUnique_weakGrad` and linear
  map `weakGrad`, proved density `dense_sobolevH1` in `Lp ℝ 2 S.μ`, and pure-Mathlib elliptic
  quadratic form `ellipticQuadraticForm`.

Zero custom axioms; depends only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/


@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Differential Operators, Distributional Hessian Bounds, and Weak Gradients -/

section CalculusOps

/-- Divergence `∇ · ψ(x) = tr(Dψ(x))` of a vector field `ψ : ℝ^d → ℝ^d`. -/
noncomputable def vecDiv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x).toLinearMap

/-- Second directional derivative `∂_{vv} χ(x) = D(y ↦ Dχ(y) v)(x) v` of a scalar function. -/
noncomputable def secondDirDeriv {d : ℕ}
    (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ χ y v) x v

/-- Pointwise Hessian matrix `D²φ(x) ∈ ℝ^{d × d}` defined as the Jacobian matrix of `gradient φ`
in the standard Euclidean basis. -/
noncomputable def hessianMatrix {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (gradient φ) x).toLinearMap

/-- Distributional lower Hessian bound `D²φ ≥ λ I` on `int Ω`
(`sections/setting.tex:168,267`, `sections/fourestimates.tex:238`). -/
def HasDistHessianLowerBound {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : Prop :=
  ∀ (χ : 𝓓(Opens.interior Ω, ℝ)), (∀ x, 0 ≤ χ x) →
    ∀ v : EuclideanSpace ℝ (Fin d),
      lam * ‖v‖ ^ 2 * ∫ x, χ x ∂volume ≤ ∫ x, φ x * secondDirDeriv χ v x ∂volume

/-- Distributional upper Hessian bound `D²φ ≤ Λ I` on `int Ω`
(`sections/setting.tex:267`). -/
def HasDistHessianUpperBound {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lam : ℝ) : Prop :=
  ∀ (χ : 𝓓(Opens.interior Ω, ℝ)), (∀ x, 0 ≤ χ x) →
    ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume ≤ Lam * ‖v‖ ^ 2 * ∫ x, χ x ∂volume

/-- Standing **Assumption `(R)`** (`sections/setting.tex:266-268`):
there exist `0 < λ ≤ Λ < ∞` with `λ I ≤ D²φ ≤ Λ I` in the sense of distributions on `int Ω`. -/
structure RegularTransportBounds {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam Lam : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  lower : HasDistHessianLowerBound Ω φ lam
  upper : HasDistHessianUpperBound Ω φ Lam

/-- `g : ℝ^d → ℝ^d` is the weak (distributional) gradient of `f : ℝ^d → ℝ` on an open set `U`,
with `f ∈ L²(U)` and `g ∈ L²(U; ℝ^d)`:
`∫ x in U, ⟪g x, ψ x⟫ = - ∫ x in U, f x * (∇ · ψ)(x)` for all `ψ ∈ C_c^∞(U; ℝ^d)`. -/
def HasWeakGradientOn {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp f 2 (volume.restrict (U : Set _)) ∧
  MemLp g 2 (volume.restrict (U : Set _)) ∧
  ∀ ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)),
    ∫ x in (U : Set _), ⟪g x, ψ x⟫ ∂volume = - ∫ x in (U : Set _), f x * vecDiv ψ x ∂volume

/-- `u` is a unit outward normal to a set `K ⊂ ℝ^d` at `x`: `‖u‖ = 1` and `K` lies in the
supporting half-space `{ y | ⟪y - x, u⟫ ≤ 0 }`. -/
def IsOutwardUnitNormal {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (x u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖u‖ = 1 ∧ ∀ y ∈ K, ⟪y - x, u⟫ ≤ 0

lemma vecDiv_eq_sum_fderiv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv ψ x = ∑ i : Fin d, (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp i := by
  unfold vecDiv
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]

lemma fderiv_eq_zero_of_notMem_tsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    exact Filter.mem_of_superset (hopen.mem_nhds hx) fun y hy => image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : F)

lemma vecDiv_eq_zero_of_notMem_tsupport {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport ψ) :
    vecDiv ψ x = 0 := by
  simp [vecDiv, fderiv_eq_zero_of_notMem_tsupport hx]

lemma continuous_vecDiv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (vecDiv ψ) := by
  have hfun : vecDiv ψ = fun x => ∑ i : Fin d, (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp i :=
    funext (vecDiv_eq_sum_fderiv ψ)
  rw [hfun]
  have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  fun_prop

lemma hasCompactSupport_vecDiv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (vecDiv ψ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
    by_contra hnot
    exact hx (vecDiv_eq_zero_of_notMem_tsupport hnot)

lemma memLp_integrable_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f x) (g x)

lemma measurable_hessianMatrix {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (hessianMatrix φ) := by
  unfold hessianMatrix
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  exact L.continuous_of_finiteDimensional.measurable.comp (measurable_fderiv ℝ (gradient φ))

lemma measurable_matrix_inv {d : ℕ} :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) := by
  have h : (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) =
      fun A => (Matrix.det A)⁻¹ • Matrix.adjugate A := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  have hdet : Measurable (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
    (Continuous.matrix_det continuous_id).measurable
  have hadj :
      Measurable (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.measurable_iff]
    intro i j
    have hfun : (fun A : Matrix (Fin d) (Fin d) ℝ => Matrix.adjugate A i j) =
        fun A => Matrix.det (A.updateRow j (Pi.single i 1)) := by
      ext A
      exact Matrix.adjugate_apply A i j
    rw [hfun]
    refine hdet.comp ?_
    rw [Matrix.measurable_iff]
    intro k l
    by_cases hkj : k = j
    · subst hkj
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne hkj]
      exact Matrix.measurable_apply
  exact (measurable_inv.comp hdet).smul hadj

end CalculusOps

/-! ## Section 2: Standing Setup `(H1)`, `(H2)`, Semi-Discrete OT, and Laguerre Graphs -/

section Setting

/-- Source part of **Assumption `(H1)`** (`sections/setting.tex:7-12`):
compact convex `Ω ⊂ ℝ^d` with nonempty interior and continuous positive probability density `ρ`. -/
structure SourceData (d : ℕ) where
  Ω : Set (EuclideanSpace ℝ (Fin d))
  isCompact_Ω : IsCompact Ω
  convex_Ω : Convex ℝ Ω
  nonempty_interior_Ω : (interior Ω).Nonempty
  ρ : EuclideanSpace ℝ (Fin d) → ℝ
  continuousOn_ρ : ContinuousOn ρ Ω
  pos_ρ : ∀ x ∈ Ω, 0 < ρ x
  integral_ρ : ∫ x in Ω, ρ x ∂volume = 1

namespace SourceData

variable {d : ℕ} (S : SourceData d)

/-- The source probability measure `dμ(x) = ρ(x) dx` supported on `Ω`
(`sections/setting.tex:9`). -/
noncomputable def μ : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))

lemma nonempty_Ω : S.Ω.Nonempty :=
  S.nonempty_interior_Ω.mono interior_subset

lemma measurableSet_Ω : MeasurableSet S.Ω :=
  S.isCompact_Ω.isClosed.measurableSet

lemma volume_Ω_pos : 0 < volume S.Ω :=
  (isOpen_interior.measure_pos volume S.nonempty_interior_Ω).trans_le
    (measure_mono interior_subset)

lemma volume_Ω_ne_top : volume S.Ω ≠ ⊤ :=
  S.isCompact_Ω.measure_lt_top.ne

lemma volume_Ω_toReal_pos : 0 < (volume S.Ω).toReal :=
  ENNReal.toReal_pos S.volume_Ω_pos.ne' S.volume_Ω_ne_top

lemma integrableOn_ρ : IntegrableOn S.ρ S.Ω volume :=
  S.continuousOn_ρ.integrableOn_compact S.isCompact_Ω

instance instIsProbabilityMeasure_μ : IsProbabilityMeasure S.μ := by
  constructor
  rw [SourceData.μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict S.Ω] S.ρ :=
    (ae_restrict_mem S.measurableSet_Ω).mono fun x hx => (S.pos_ρ x hx).le
  rw [← ofReal_integral_eq_lintegral_ofReal S.integrableOn_ρ hnn, S.integral_ρ, ENNReal.ofReal_one]

/-- Minimum `ρ_- = min_Ω ρ > 0` of the density on `Ω` (`sections/fourestimates.tex:3`). -/
noncomputable def rhoMin : ℝ := sInf (S.ρ '' S.Ω)

/-- Maximum `ρ_+ = max_Ω ρ` of the density on `Ω` (`sections/fourestimates.tex:3`). -/
noncomputable def rhoMax : ℝ := sSup (S.ρ '' S.Ω)

lemma exists_isMinOn_ρ : ∃ x ∈ S.Ω, IsMinOn S.ρ S.Ω x :=
  S.isCompact_Ω.exists_isMinOn S.nonempty_Ω S.continuousOn_ρ

lemma exists_isMaxOn_ρ : ∃ x ∈ S.Ω, IsMaxOn S.ρ S.Ω x :=
  S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω S.continuousOn_ρ

lemma rhoMin_le {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) : S.rhoMin ≤ S.ρ x := by
  obtain ⟨x₀, hx₀, hmin⟩ := S.exists_isMinOn_ρ
  exact csInf_le ⟨S.ρ x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hx, rfl⟩

lemma le_rhoMax {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) : S.ρ x ≤ S.rhoMax := by
  obtain ⟨x₀, hx₀, hmax⟩ := S.exists_isMaxOn_ρ
  exact le_csSup ⟨S.ρ x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩ ⟨x, hx, rfl⟩

lemma rhoMin_pos : 0 < S.rhoMin := by
  obtain ⟨x₀, hx₀, hmin⟩ := S.exists_isMinOn_ρ
  refine (S.pos_ρ x₀ hx₀).trans_le (le_csInf (S.nonempty_Ω.image S.ρ) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

lemma rhoMax_pos : 0 < S.rhoMax := by
  obtain ⟨x₀, hx₀⟩ := S.nonempty_Ω
  exact (S.pos_ρ x₀ hx₀).trans_le (S.le_rhoMax hx₀)

lemma rhoMin_le_rhoMax : S.rhoMin ≤ S.rhoMax := by
  obtain ⟨x₀, hx₀⟩ := S.nonempty_Ω
  exact (S.rhoMin_le hx₀).trans (S.le_rhoMax hx₀)

lemma μ_le_rhoMax_mul_volume :
    S.μ ≤ ENNReal.ofReal S.rhoMax • volume.restrict S.Ω := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [SourceData.μ, withDensity_apply _ hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ∫⁻ x in s, ENNReal.ofReal (S.ρ x) ∂volume.restrict S.Ω
      ≤ ∫⁻ _ in s, ENNReal.ofReal S.rhoMax ∂volume.restrict S.Ω := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem S.measurableSet_Ω)] with x hx
        exact ENNReal.ofReal_le_ofReal (S.le_rhoMax hx)
    _ = ENNReal.ofReal S.rhoMax * volume.restrict S.Ω s := by
        rw [setLIntegral_const]

lemma rhoMin_mul_volume_le_μ :
    ENNReal.ofReal S.rhoMin • volume.restrict S.Ω ≤ S.μ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [SourceData.μ, withDensity_apply _ hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ENNReal.ofReal S.rhoMin * volume.restrict S.Ω s
      = ∫⁻ _ in s, ENNReal.ofReal S.rhoMin ∂volume.restrict S.Ω := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (S.ρ x) ∂volume.restrict S.Ω := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem S.measurableSet_Ω)] with x hx
        exact ENNReal.ofReal_le_ofReal (S.rhoMin_le hx)

lemma volume_le_inv_rhoMin_mul_μ :
    volume.restrict S.Ω ≤ (ENNReal.ofReal S.rhoMin)⁻¹ • S.μ := by
  have h0 : ENNReal.ofReal S.rhoMin ≠ 0 := (ENNReal.ofReal_pos.mpr S.rhoMin_pos).ne'
  have htop : ENNReal.ofReal S.rhoMin ≠ ⊤ := ENNReal.ofReal_ne_top
  refine Measure.le_iff.mpr fun s hs => ?_
  have h := Measure.le_iff.mp S.rhoMin_mul_volume_le_μ s hs
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
  calc
    volume.restrict S.Ω s =
        (ENNReal.ofReal S.rhoMin)⁻¹ * (ENNReal.ofReal S.rhoMin * volume.restrict S.Ω s) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ (ENNReal.ofReal S.rhoMin)⁻¹ * S.μ s := by gcongr

lemma volume_frontier_eq_zero : volume (frontier S.Ω) = 0 :=
  S.convex_Ω.addHaar_frontier volume

lemma volume_restrict_interior_eq :
    volume.restrict (interior S.Ω) = volume.restrict S.Ω :=
  Measure.restrict_congr_set (interior_ae_eq_of_null_frontier S.volume_frontier_eq_zero)

instance instIsFiniteMeasure_volume_restrict_Ω :
    IsFiniteMeasure (volume.restrict S.Ω) :=
  ⟨by simp [S.isCompact_Ω.measure_lt_top]⟩

instance instIsFiniteMeasure_volume_restrict_interior :
    IsFiniteMeasure (volume.restrict (interior S.Ω)) := by
  rw [S.volume_restrict_interior_eq]
  exact S.instIsFiniteMeasure_volume_restrict_Ω

lemma ae_μ_iff_ae_volume_Ω {p : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂S.μ, p x) ↔ (∀ᵐ x ∂volume.restrict S.Ω, p x) := by
  constructor
  · intro hp
    have h0 : S.μ {x | ¬ p x} = 0 := hp
    have hle := Measure.le_iff'.mp S.rhoMin_mul_volume_le_μ {x | ¬ p x}
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr S.rhoMin_pos).ne'
  · intro hp
    have h0 : volume.restrict S.Ω {x | ¬ p x} = 0 := hp
    have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume {x | ¬ p x}
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h0, mul_zero, nonpos_iff_eq_zero] at hle
    exact hle

lemma memLp_volume_of_memLp_μ {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f p S.μ) :
    MemLp f p (volume.restrict S.Ω) := by
  have h1 : MemLp f p ((ENNReal.ofReal S.rhoMin)⁻¹ • S.μ) := by
    change eLpNorm f p ((ENNReal.ofReal S.rhoMin)⁻¹ • S.μ) < ⊤
    calc
      eLpNorm f p ((ENNReal.ofReal S.rhoMin)⁻¹ • S.μ)
        ≤ (ENNReal.ofReal S.rhoMin)⁻¹ ^ (1 / p).toReal • eLpNorm f p S.μ :=
          eLpNorm_smul_measure_le _ f p S.μ
      _ = (ENNReal.ofReal S.rhoMin)⁻¹ ^ (1 / p).toReal * eLpNorm f p S.μ := rfl
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr S.rhoMin_pos).ne')) hf
  exact h1.mono_measure S.volume_le_inv_rhoMin_mul_μ

lemma memLp_μ_of_memLp_volume {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f p (volume.restrict S.Ω)) :
    MemLp f p S.μ := by
  have h1 : MemLp f p (ENNReal.ofReal S.rhoMax • volume.restrict S.Ω) := by
    change eLpNorm f p (ENNReal.ofReal S.rhoMax • volume.restrict S.Ω) < ⊤
    calc
      eLpNorm f p (ENNReal.ofReal S.rhoMax • volume.restrict S.Ω)
        ≤ ENNReal.ofReal S.rhoMax ^ (1 / p).toReal • eLpNorm f p (volume.restrict S.Ω) :=
          eLpNorm_smul_measure_le _ f p (volume.restrict S.Ω)
      _ = ENNReal.ofReal S.rhoMax ^ (1 / p).toReal * eLpNorm f p (volume.restrict S.Ω) := rfl
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hf
  exact h1.mono_measure S.μ_le_rhoMax_mul_volume

lemma μ_compl_Ω : S.μ S.Ωᶜ = 0 := by
  rw [SourceData.μ, withDensity_apply _ S.measurableSet_Ω.compl]
  have h : (volume.restrict S.Ω).restrict S.Ωᶜ = 0 := by
    rw [Measure.restrict_restrict S.measurableSet_Ω.compl, Set.compl_inter_self,
      Measure.restrict_empty]
  rw [h, lintegral_zero_measure]

end SourceData

/-- Discrete target measure part of **Assumption `(H1)`** (`sections/setting.tex:10-15`):
`n` distinct seeds `z i ∈ Y` with positive masses `m i > 0` summing to `1`
(decoupling the seed count `n` from any outer sequence index `k : ℕ`). -/
structure DiscreteTarget (d : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d))) where
  n : ℕ
  z : Fin n → EuclideanSpace ℝ (Fin d)
  z_mem : ∀ i, z i ∈ Y
  z_inj : Function.Injective z
  m : Fin n → ℝ
  m_pos : ∀ i, 0 < m i
  m_sum : ∑ i, m i = 1

namespace DiscreteTarget

variable {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)

instance instNeZero_n : NeZero T.n := by
  rcases T with ⟨n, z, hz, hinj, m, hm, hsum⟩
  refine ⟨fun h => ?_⟩
  subst h
  simp at hsum

/-- The discrete target probability measure `ν_N = ∑ i, m^i δ_{z^i}` (`sections/setting.tex:11`). -/
noncomputable def measure : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin T.n, ENNReal.ofReal (T.m i) • Measure.dirac (T.z i)

lemma measure_apply (s : Set (EuclideanSpace ℝ (Fin d))) :
    T.measure s = ∑ i : Fin T.n, ENNReal.ofReal (T.m i) * Measure.dirac (T.z i) s := by
  unfold DiscreteTarget.measure
  have hsum : ∀ (S : Finset (Fin T.n)),
      (∑ i ∈ S, ENNReal.ofReal (T.m i) • Measure.dirac (T.z i)) s =
        ∑ i ∈ S, ENNReal.ofReal (T.m i) * Measure.dirac (T.z i) s := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact hsum Finset.univ

instance instIsProbabilityMeasure_measure : IsProbabilityMeasure T.measure := by
  constructor
  rw [T.measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (T.m_pos i).le), T.m_sum, ENNReal.ofReal_one]

lemma measure_compl_eq_zero (hY : MeasurableSet Y) : T.measure Yᶜ = 0 := by
  rw [T.measure_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ hY.compl]
  have hi : T.z i ∉ Yᶜ := by simp [T.z_mem i]
  simp [Set.indicator_of_notMem hi]

end DiscreteTarget

/-- Quadratic optimal transport cost `c(x, y) = ½ ‖x - y‖²` (`sections/setting.tex:18`). -/
noncomputable def quadCost {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - y‖ ^ 2

/-- The `c`-transform `w^c(x) = inf_{y ∈ Y} (c(x, y) - w(y))` (`sections/setting.tex:37`). -/
noncomputable def cTransform {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun y => quadCost x y - w y) '' Y)

/-- Discrete `c`-transform `w^c(x) = min_i (c(x, z^i) - w^i)` (`sections/setting.tex:52`). -/
noncomputable def discreteCTransform {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => quadCost x (T.z i) - w i)

/-- The continuous Kantorovich dual objective `∫_Ω w^c dμ + ∫_Y w dν`
(`sections/setting.tex:42`). -/
noncomputable def kantorovichDual {d : ℕ} (S : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x, cTransform Y w x ∂S.μ) + ∫ y, w y ∂ν

/-- `w` is a continuous Kantorovich potential for `(S.μ, ν)` on `Ω × Y`
(`sections/setting.tex:45-46`). -/
def IsKantorovichPotential {d : ℕ} (S : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn w Y ∧ ∀ w', ContinuousOn w' Y →
    kantorovichDual S Y ν w' ≤ kantorovichDual S Y ν w

/-- Brenier potential associated with a Kantorovich potential `w` on `Y`:
`φ(x) = ½ ‖x‖² - w^c(x)` (`sections/setting.tex:85,119`). -/
noncomputable def brenierFromKantorovich {d : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - cTransform Y w x

/-- `φ : ℝ^d → ℝ` is a Brenier potential from `S.μ` to `ν` on `Y`
(`sections/setting.tex:118-122`). -/
def IsBrenierPotential {d : ℕ} (S : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ w, IsKantorovichPotential S Y ν w ∧ ∀ x, φ x = brenierFromKantorovich Y w x

lemma nonempty_of_isProbabilityMeasure_compl_eq_zero {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0) : Y.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, Set.compl_empty, measure_univ] at hν
  exact one_ne_zero hν

lemma brenierFromKantorovich_eq_sSup {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (hYne : Y.Nonempty)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    brenierFromKantorovich Y w x =
      sSup ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y) := by
  unfold brenierFromKantorovich cTransform quadCost
  have hcont_f : ContinuousOn (fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) Y := by
    fun_prop
  obtain ⟨y_max, _, hmax⟩ := hY.exists_isMaxOn hYne hcont_f
  have hbdd_sup : BddAbove ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y) :=
    ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  have hne_sup : ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y).Nonempty :=
    hYne.image _
  have hident : ∀ y, (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - (⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) := by
    intro y
    rw [norm_sub_sq_real]
    ring
  have hbdd_inf : BddBelow ((fun y => (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y) '' Y) := by
    refine ⟨(1 / 2 : ℝ) * ‖x‖ ^ 2 - (⟪x, y_max⟫ - (1 / 2 : ℝ) * ‖y_max‖ ^ 2 + w y_max), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hident y]
    have hle : ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y ≤
        ⟪x, y_max⟫ - (1 / 2 : ℝ) * ‖y_max‖ ^ 2 + w y_max := hmax hy
    linarith
  have hne_inf : ((fun y => (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y) '' Y).Nonempty :=
    hYne.image _
  have hinf_eq : sInf ((fun y => (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y) '' Y) =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - sSup ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y) := by
    apply le_antisymm
    · refine le_sub_iff_add_le.mpr ?_
      have h1 : sSup ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y) ≤
          (1 / 2 : ℝ) * ‖x‖ ^ 2 - sInf ((fun y => (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y) '' Y) := by
        refine csSup_le hne_sup ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_le : sInf ((fun y => (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y) '' Y) ≤
            (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - w y := csInf_le hbdd_inf ⟨y, hy, rfl⟩
        rw [hident y] at hy_le
        linarith
      linarith
    · refine le_csInf hne_inf ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [hident y]
      have hy_le : ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y ≤
          sSup ((fun y => ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Y) :=
        le_csSup hbdd_sup ⟨y, hy, rfl⟩
      linarith
  linarith

lemma brenierFromKantorovich_convexOn {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (hYne : Y.Nonempty)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Y) :
    ConvexOn ℝ Set.univ (brenierFromKantorovich Y w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [brenierFromKantorovich_eq_sSup hY hYne hw (a • x + b • y),
      brenierFromKantorovich_eq_sSup hY hYne hw x,
      brenierFromKantorovich_eq_sSup hY hYne hw y]
  refine csSup_le (hYne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hbdd : ∀ p : EuclideanSpace ℝ (Fin d),
      BddAbove ((fun q => ⟪p, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) '' Y) := fun p => by
    have hcont : ContinuousOn (fun q => ⟪p, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) Y := by fun_prop
    obtain ⟨_, _, hmax⟩ := hY.exists_isMaxOn hYne hcont
    exact ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  have hx : ⟪x, z⟫ - (1 / 2 : ℝ) * ‖z‖ ^ 2 + w z ≤
      sSup ((fun q => ⟪x, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) '' Y) :=
    le_csSup (hbdd x) ⟨z, hz, rfl⟩
  have hy : ⟪y, z⟫ - (1 / 2 : ℝ) * ‖z‖ ^ 2 + w z ≤
      sSup ((fun q => ⟪y, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) '' Y) :=
    le_csSup (hbdd y) ⟨z, hz, rfl⟩
  have hlin : ⟪a • x + b • y, z⟫ - (1 / 2 : ℝ) * ‖z‖ ^ 2 + w z =
      a * (⟪x, z⟫ - (1 / 2 : ℝ) * ‖z‖ ^ 2 + w z) +
      b * (⟪y, z⟫ - (1 / 2 : ℝ) * ‖z‖ ^ 2 + w z) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : (a + b) * (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + w z) = -(1 / 2 : ℝ) * ‖z‖ ^ 2 + w z := by
      rw [hab, one_mul]
    linarith
  dsimp only
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma brenierFromKantorovich_lipschitzWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (hYne : Y.Nonempty)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Y) :
    ∃ K : ℝ≥0, LipschitzWith K (brenierFromKantorovich Y w) := by
  obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨Real.toNNReal (max R 0), LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
  have hR' : ∀ y ∈ Y, ‖y‖ ≤ max R 0 := fun y hy =>
    (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
      brenierFromKantorovich Y w u - brenierFromKantorovich Y w v ≤ max R 0 * dist u v := by
    intro u v
    rw [brenierFromKantorovich_eq_sSup hY hYne hw u,
        brenierFromKantorovich_eq_sSup hY hYne hw v, sub_le_iff_le_add]
    refine csSup_le (hYne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hbdd : BddAbove ((fun q => ⟪v, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) '' Y) := by
      have hcont : ContinuousOn (fun q => ⟪v, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) Y := by fun_prop
      obtain ⟨_, _, hmax⟩ := hY.exists_isMaxOn hYne hcont
      exact ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
    have hv : ⟪v, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y ≤
        sSup ((fun q => ⟪v, q⟫ - (1 / 2 : ℝ) * ‖q‖ ^ 2 + w q) '' Y) :=
      le_csSup hbdd ⟨y, hy, rfl⟩
    have hcs : ⟪u, y⟫ - ⟪v, y⟫ ≤ max R 0 * dist u v := by
      rw [← inner_sub_left, dist_eq_norm]
      calc
        ⟪u - v, y⟫ ≤ |⟪u - v, y⟫| := le_abs_self _
        _ ≤ ‖u - v‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u - v‖ * max R 0 := mul_le_mul_of_nonneg_left (hR' y hy) (norm_nonneg _)
        _ = max R 0 * ‖u - v‖ := mul_comm _ _
    dsimp only
    linarith
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (le_max_right R 0)]
  have h2 := hstep x₂ x₁
  rw [dist_comm] at h2
  exact ⟨by linarith, hstep x₁ x₂⟩

lemma IsBrenierPotential.convexOn {d : ℕ} {S : SourceData d}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsProbabilityMeasure ν] (hY : IsCompact Y) (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ) : ConvexOn ℝ Set.univ φ := by
  obtain ⟨w, ⟨hw_cont, _⟩, hφ_eq⟩ := hφ
  have hfun : φ = brenierFromKantorovich Y w := funext hφ_eq
  rw [hfun]
  exact brenierFromKantorovich_convexOn hY
    (nonempty_of_isProbabilityMeasure_compl_eq_zero hν) hw_cont

lemma IsBrenierPotential.convexOn_interior {d : ℕ} {S : SourceData d}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsProbabilityMeasure ν] (hY : IsCompact Y) (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ) : ConvexOn ℝ (interior S.Ω) φ :=
  (hφ.convexOn hY hν).subset (subset_univ _) S.convex_Ω.interior

lemma IsBrenierPotential.continuous {d : ℕ} {S : SourceData d}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsProbabilityMeasure ν] (hY : IsCompact Y) (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ) : Continuous φ := by
  obtain ⟨w, ⟨hw_cont, _⟩, hφ_eq⟩ := hφ
  have hfun : φ = brenierFromKantorovich Y w := funext hφ_eq
  rw [hfun]
  obtain ⟨_, hK⟩ := brenierFromKantorovich_lipschitzWith hY
    (nonempty_of_isProbabilityMeasure_compl_eq_zero hν) hw_cont
  exact hK.continuous

/-- Semi-discrete Kantorovich functional `K(w) = ∫_Ω w^c dμ + m · w`
(`sections/setting.tex:64`). -/
noncomputable def kantorovichFunctional {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : ℝ :=
  (∫ x, discreteCTransform T w x ∂S.μ) + ∑ i : Fin T.n, T.m i * w i

/-- Discrete Brenier potential `φ_N(x) = max_i (⟪x, z^i⟫ - ½ ‖z^i‖² + w^i)`
(`sections/setting.tex:91`). -/
noncomputable def discreteBrenierPotential {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)

lemma discreteBrenierPotential_eq_sub {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteBrenierPotential T w x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - discreteCTransform T w x := by
  unfold discreteBrenierPotential discreteCTransform quadCost
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun j => (1 / 2 : ℝ) * ‖x - T.z j‖ ^ 2 - w j) ≤
        (1 / 2 : ℝ) * ‖x - T.z i‖ ^ 2 - w i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    rw [norm_sub_sq_real] at hinf
    linarith
  · rw [sub_le_iff_le_add]
    have h1 : (1 / 2 : ℝ) * ‖x‖ ^ 2 -
        Finset.univ.sup' Finset.univ_nonempty
          (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun j => (1 / 2 : ℝ) * ‖x - T.z j‖ ^ 2 - w j) := by
      rw [Finset.le_inf'_iff]
      intro j _
      have hsup : ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) :=
        Finset.le_sup' (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) (Finset.mem_univ j)
      rw [norm_sub_sq_real]
      linarith
    linarith

/-- The `i`-th Laguerre cell `L^i(w) = { x ∈ Ω | ∀ j, c(x, z^i) - w^i ≤ c(x, z^j) - w^j }`
(`sections/setting.tex:55`). -/
def laguerreCell {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ Ω | ∀ j : Fin T.n, quadCost x (T.z i) - w i ≤ quadCost x (T.z j) - w j }

/-- Separating hyperplane `f^{ij}` between cells `i` and `j` (`sections/setting.tex:159`). -/
def laguerreHyperplane {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ⟪x, T.z j - T.z i⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j }

/-- Facet `F^{ij} = L^i(w) ∩ L^j(w)` (`sections/setting.tex:157`). -/
def laguerreFacet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : Set (EuclideanSpace ℝ (Fin d)) :=
  laguerreCell Ω T w i ∩ laguerreCell Ω T w j

/-- Outward unit normal `n^{ij} = (z^j - z^i) / ‖z^j - z^i‖` to `L^i` along `F^{ij}`
(`sections/setting.tex:163`). -/
noncomputable def facetNormal {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (i j : Fin T.n) : EuclideanSpace ℝ (Fin d) :=
  ‖T.z j - T.z i‖⁻¹ • (T.z j - T.z i)

/-- Adjacency `i ~ j` in the Laguerre cell graph: `i ≠ j` and `μHE[d - 1](F^{ij}) > 0`
(`sections/setting.tex:157`). -/
def laguerreAdj {d : ℕ} [NeZero d] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : Prop :=
  i ≠ j ∧ 0 < (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (laguerreFacet Ω T w i j)

/-- A discrete Kantorovich potential `w` for `(S.μ, T.measure)`: each Laguerre cell carries
its exact target mass `μ(L^i(w)) = m^i` (`sections/setting.tex:77-78`). -/
def IsDiscreteKantorovichPotential {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : Prop :=
  ∀ i : Fin T.n, S.μ (laguerreCell S.Ω T w i) = ENNReal.ofReal (T.m i)

lemma isClosed_laguerreCell {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsClosed Ω)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) : IsClosed (laguerreCell Ω T w i) := by
  have h : laguerreCell Ω T w i =
      Ω ∩ ⋂ j : Fin T.n, { x | quadCost x (T.z i) - w i ≤ quadCost x (T.z j) - w j } := by
    ext x; simp [laguerreCell]
  rw [h]
  refine hΩ.inter (isClosed_iInter fun j => isClosed_le ?_ ?_) <;>
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
      continuous_const

lemma isCompact_laguerreCell {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) : IsCompact (laguerreCell S.Ω T w i) :=
  S.isCompact_Ω.of_isClosed_subset (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i)
    (fun _ hx => hx.1)

lemma convex_laguerreCell {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) : Convex ℝ (laguerreCell Ω T w i) := by
  refine fun x hx y hy a b ha hb hab => ⟨hΩ hx.1 hy.1 ha hb hab, fun j => ?_⟩
  have hle : ∀ u, quadCost u (T.z i) - w i ≤ quadCost u (T.z j) - w j ↔
      ⟪u, T.z j - T.z i⟫ ≤ (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j := by
    intro u
    unfold quadCost
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    constructor <;> intro h <;> linarith
  rw [hle]
  have hx' := (hle x).mp (hx.2 j)
  have hy' := (hle y).mp (hy.2 j)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * ⟪x, T.z j - T.z i⟫ + b * ⟪y, T.z j - T.z i⟫
      ≤ a * ((1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j) +
        b * ((1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j) :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j := by
        rw [← add_mul, hab, one_mul]

lemma iUnion_laguerreCell {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    (⋃ i : Fin T.n, laguerreCell Ω T w i) = Ω := by
  ext x
  simp only [mem_iUnion, laguerreCell, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩; exact hx
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j => quadCost x (T.z j) - w j) Finset.univ_nonempty
    exact ⟨i, hx, fun j => hi j (Finset.mem_univ j)⟩

lemma laguerreFacet_subset_hyperplane {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    (i j : Fin T.n) :
    laguerreFacet Ω T w i j ⊆ laguerreHyperplane T w i j := by
  rintro x ⟨hxi, hxj⟩
  have heq : quadCost x (T.z i) - w i = quadCost x (T.z j) - w j :=
    le_antisymm (hxi.2 j) (hxj.2 i)
  unfold quadCost at heq
  rw [norm_sub_sq_real, norm_sub_sq_real] at heq
  change ⟪x, T.z j - T.z i⟫ = _
  rw [inner_sub_right]
  linarith

lemma volume_laguerreHyperplane_eq_zero {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {i j : Fin T.n} (hij : i ≠ j) :
    volume (laguerreHyperplane T w i j) = 0 := by
  set v := T.z j - T.z i
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  set c := (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := laguerreHyperplane T w i j
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        change ⟪r • (p₁ - p₂) + p₃, v⟫ = c
        rw [inner_add_left, real_inner_smul_left, inner_sub_left]
        change ⟪p₁, v⟫ = c at hp₁
        change ⟪p₂, v⟫ = c at hp₂
        change ⟪p₃, v⟫ = c at hp₃
        rw [hp₁, hp₂, hp₃]
        ring }
  have hne_top : (A : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ := by
    intro huniv
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (A : Set _) := by rw [huniv]; trivial
    have hv_mem : v ∈ (A : Set _) := by rw [huniv]; trivial
    change ⟪(0 : EuclideanSpace ℝ (Fin d)), v⟫ = c at h0
    change ⟪v, v⟫ = c at hv_mem
    rw [inner_zero_left] at h0
    exact hv (inner_self_eq_zero.mp (hv_mem.trans h0.symm))
  have hA_ne_top : A ≠ ⊤ := fun h => hne_top (by rw [h]; rfl)
  exact Measure.addHaar_affineSubspace volume A hA_ne_top

lemma μ_laguerreFacet_eq_zero {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {i j : Fin T.n} (hij : i ≠ j) :
    S.μ (laguerreFacet S.Ω T w i j) = 0 := by
  have hvol : volume (laguerreFacet S.Ω T w i j) = 0 :=
    measure_mono_null (laguerreFacet_subset_hyperplane S.Ω T w i j)
      (volume_laguerreHyperplane_eq_zero T w hij)
  have hres : volume.restrict S.Ω (laguerreFacet S.Ω T w i j) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol.le)
  have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreFacet S.Ω T w i j)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Facet mass `m^{ij} = ∫_{F^{ij}} ρ dH^{d-1}` using Mathlib's Euclidean-normalized
Hausdorff measure `μHE[d - 1]` (`sections/setting.tex:183`). -/
noncomputable def facetMass {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : ℝ :=
  ∫ x in laguerreFacet S.Ω T w i j, S.ρ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))

/-- Facet transmissibility `τ^{ij} = m^{ij} / ‖z^j - z^i‖` for `i ≠ j` and `0` on the diagonal
(`sections/setting.tex:181`). -/
noncomputable def transmissibility {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : ℝ :=
  if i = j then 0 else facetMass S T w i j / ‖T.z j - T.z i‖

lemma facetMass_symm {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    facetMass S T w i j = facetMass S T w j i := by
  simp only [facetMass, laguerreFacet, Set.inter_comm]

lemma facetMass_nonneg {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    0 ≤ facetMass S T w i j :=
  setIntegral_nonneg
    (((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet)
    fun x hx => (S.pos_ρ x hx.1.1).le

lemma transmissibility_self {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) :
    transmissibility S T w i i = 0 := by
  simp [transmissibility]

lemma transmissibility_symm {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    transmissibility S T w i j = transmissibility S T w j i := by
  unfold transmissibility
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, facetMass_symm, norm_sub_rev]

lemma transmissibility_nonneg {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) :
    0 ≤ transmissibility S T w i j := by
  unfold transmissibility
  split_ifs
  · exact le_rfl
  · exact div_nonneg (facetMass_nonneg S T w i j) (norm_nonneg _)

/-- Symmetric weighted Laguerre graph Laplacian `L_N` (`sections/setting.tex:190-196`). -/
noncomputable def graphLaplacian {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : Matrix (Fin T.n) (Fin T.n) ℝ :=
  Matrix.of fun i j =>
    if i = j then ∑ k : Fin T.n, transmissibility S T w i k
    else -transmissibility S T w i j

lemma graphLaplacian_isHermitian {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : (graphLaplacian S T w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, graphLaplacian, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', transmissibility_symm]

lemma graphLaplacian_dotProduct_mulVec {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : Fin T.n → ℝ) :
    u ⬝ᵥ (graphLaplacian S T w *ᵥ u) =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
        transmissibility S T w i j * (u j - u i) ^ 2 := by
  have hrow : ∀ i : Fin T.n,
      (graphLaplacian S T w *ᵥ u) i =
        ∑ j : Fin T.n, transmissibility S T w i j * (u i - u j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, graphLaplacian, Matrix.of_apply]
    have hsplit : ∑ j : Fin T.n,
        (if i = j then ∑ k : Fin T.n, transmissibility S T w i k
         else -transmissibility S T w i j) * u j =
      (∑ k : Fin T.n, transmissibility S T w i k) * u i -
        ∑ j : Fin T.n, transmissibility S T w i j * u j := by
      have h1 : ∀ j : Fin T.n,
          (if i = j then ∑ k : Fin T.n, transmissibility S T w i k
           else -transmissibility S T w i j) * u j =
          (if i = j then (∑ k : Fin T.n, transmissibility S T w i k) * u i else 0) -
          transmissibility S T w i j * u j := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [transmissibility_self]
        · simp [hij]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    rw [hsplit, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hA : u ⬝ᵥ (graphLaplacian S T w *ᵥ u) =
      ∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u i * (u i - u j)) := by
    simp only [dotProduct, hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : ∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u i * (u i - u j)) =
      ∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u j * (u j - u i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [transmissibility_symm]
  have hsum :
      (∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u i * (u i - u j))) +
      (∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u j * (u j - u i))) =
      ∑ i : Fin T.n, ∑ j : Fin T.n, transmissibility S T w i j * (u j - u i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

lemma graphLaplacian_posSemidef {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : (graphLaplacian S T w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨graphLaplacian_isHermitian S T w, fun u => ?_⟩
  simp only [star_trivial]
  rw [graphLaplacian_dotProduct_mulVec]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (transmissibility_nonneg S T w i j) (sq_nonneg _)

/-- Mass-normalized graph Laplacian operator `A_N = M_N⁻¹ L_N` on `WeightedVec T.m T.m_pos`
(`sections/setting.tex:211`). -/
noncomputable def graphOp {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    WeightedVec T.m T.m_pos →ₗ[ℝ] WeightedVec T.m T.m_pos :=
  massNormalizedOp T.m_pos (graphLaplacian S T w)

lemma graphOp_isPositive {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) : (graphOp S T w).IsPositive :=
  massNormalizedOp_isPositive T.m_pos (graphLaplacian_posSemidef S T w)

lemma graphOp_eq_iff_mulVec {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u b : WeightedVec T.m T.m_pos) :
    graphOp S T w u = b ↔
      graphLaplacian S T w *ᵥ u.toFun = Matrix.diagonal T.m *ᵥ b.toFun := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun v => v.toFun i) h
    change (T.m i)⁻¹ * (graphLaplacian S T w *ᵥ u.toFun) i = b.toFun i at hi
    rw [Matrix.mulVec_diagonal]
    calc
      (graphLaplacian S T w *ᵥ u.toFun) i
        = T.m i * ((T.m i)⁻¹ * (graphLaplacian S T w *ᵥ u.toFun) i) := by
          rw [← mul_assoc, mul_inv_cancel₀ (T.m_pos i).ne', one_mul]
      _ = T.m i * b.toFun i := by rw [hi]
  · intro h
    ext i
    have hi := congrFun h i
    rw [Matrix.mulVec_diagonal] at hi
    change (T.m i)⁻¹ * (graphLaplacian S T w *ᵥ u.toFun) i = b.toFun i
    rw [hi, ← mul_assoc, inv_mul_cancel₀ (T.m_pos i).ne', one_mul]

/-- Discrete graph energy `Q_N(u) = ⟪A_N u, u⟫_m = u · L_N u` (`sections/setting.tex:199`). -/
noncomputable def graphEnergy {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : WeightedVec T.m T.m_pos) : ℝ :=
  ⟪graphOp S T w u, u⟫

lemma graphEnergy_eq_dotProduct {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : WeightedVec T.m T.m_pos) :
    graphEnergy S T w u = u.toFun ⬝ᵥ (graphLaplacian S T w *ᵥ u.toFun) := by
  rw [graphEnergy, graphOp, massNormalizedOp_inner, dotProduct_comm]

lemma graphEnergy_eq_half_sum {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : WeightedVec T.m T.m_pos) :
    graphEnergy S T w u =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
        transmissibility S T w i j * (u.toFun j - u.toFun i) ^ 2 := by
  rw [graphEnergy_eq_dotProduct, graphLaplacian_dotProduct_mulVec]

lemma graphEnergy_add_const {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (u : WeightedVec T.m T.m_pos) (c : ℝ) :
    graphEnergy S T w (u + c • WeightedVec.ones) = graphEnergy S T w u := by
  rw [graphEnergy_eq_half_sum, graphEnergy_eq_half_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change transmissibility S T w i j *
      ((u.toFun j + c * 1) - (u.toFun i + c * 1)) ^ 2 =
    transmissibility S T w i j * (u.toFun j - u.toFun i) ^ 2
  ring

lemma smul_indicatorConstLp_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) (c a : ℝ) :
    c • indicatorConstLp 2 hs hμs a = indicatorConstLp 2 hs hμs (c * a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hs hμs a),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := a),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c * a)] with x h1 h2 h3
  rw [h1]
  change c * (indicatorConstLp 2 hs hμs a) x = (indicatorConstLp 2 hs hμs (c * a)) x
  rw [h2, h3]
  by_cases hx : x ∈ s <;> simp [hx]

/-- Piecewise-constant reconstruction linear map `I_N u = ∑ i, u^i 1_{L^i}` into `Lp ℝ 2 S.μ`
(`sections/setting.tex:218`). -/
noncomputable def cellReconstructionLin {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    WeightedVec T.m T.m_pos →ₗ[ℝ] Lp ℝ 2 S.μ where
  toFun u := ∑ i : Fin T.n,
    indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
      (measure_ne_top S.μ _) (u.toFun i)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => indicatorConstLp_add.symm
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (smul_indicatorConstLp_real _ _ c (u.toFun i)).symm

/-- Piecewise-constant reconstruction linear isometry
`I_N : WeightedVec T.m T.m_pos →ₗᵢ[ℝ] Lp ℝ 2 S.μ` for balanced weights `μ(L^i(w)) = m^i`
(`sections/setting.tex:218-223`, eq. `eq:isometry`). -/
noncomputable def cellReconstruction {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w) :
    WeightedVec T.m T.m_pos →ₗᵢ[ℝ] Lp ℝ 2 S.μ where
  toLinearMap := cellReconstructionLin S T w
  norm_map' u := by
    have hinner : ⟪cellReconstructionLin S T w u, cellReconstructionLin S T w u⟫ =
        ⟪u, u⟫ := by
      simp only [cellReconstructionLin, LinearMap.coe_mk, AddHom.coe_mk,
        sum_inner, inner_sum, WeightedVec.inner_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [L2.inner_indicatorConstLp_indicatorConstLp, Set.inter_self, Measure.real, hw i,
          ENNReal.toReal_ofReal (T.m_pos i).le]
        simp only [smul_eq_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        ring
      · intro j _ hji
        rw [L2.inner_indicatorConstLp_indicatorConstLp, Set.inter_comm, Measure.real]
        have h0 : S.μ (laguerreCell S.Ω T w i ∩ laguerreCell S.Ω T w j) = 0 :=
          μ_laguerreFacet_eq_zero S T w hji.symm
        rw [h0]
        simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsq : ‖cellReconstructionLin S T w u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
    nlinarith [norm_nonneg (cellReconstructionLin S T w u), norm_nonneg u]

lemma cellReconstruction_ones {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w) :
    cellReconstruction S T w hw WeightedVec.ones = Lp.const 2 S.μ (1 : ℝ) := by
  have hsub : ‖cellReconstruction S T w hw WeightedVec.ones - Lp.const 2 S.μ (1 : ℝ)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, (cellReconstruction S T w hw).norm_map, WeightedVec.norm_ones_sq, T.m_sum]
    have hconst_norm : ‖Lp.const 2 S.μ (1 : ℝ)‖ ^ 2 = 1 := by
      rw [Lp.norm_const (p := 2) (μ := S.μ) (c := (1 : ℝ)) (by norm_num)]
      simp
    have hcross : ⟪cellReconstruction S T w hw WeightedVec.ones, Lp.const 2 S.μ (1 : ℝ)⟫ = 1 := by
      change ⟪∑ i : Fin T.n,
          indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (measure_ne_top S.μ _) (1 : ℝ),
        Lp.const 2 S.μ (1 : ℝ)⟫ = 1
      rw [sum_inner]
      calc
        ∑ i : Fin T.n, ⟪indicatorConstLp 2
            (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (measure_ne_top S.μ _) (1 : ℝ), Lp.const 2 S.μ (1 : ℝ)⟫
          = ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i, (Lp.const 2 S.μ (1 : ℝ)) x ∂S.μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [L2.inner_indicatorConstLp_one]
        _ = ∑ i : Fin T.n, ∫ _ in laguerreCell S.Ω T w i, (1 : ℝ) ∂S.μ := by
            refine Finset.sum_congr rfl fun i _ => setIntegral_congr_ae
              (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet ?_
            filter_upwards [Lp.coeFn_const 2 S.μ (1 : ℝ)] with x hx _
            exact hx
        _ = ∑ i : Fin T.n, T.m i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hw i,
              ENNReal.toReal_ofReal (T.m_pos i).le]
        _ = 1 := T.m_sum
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

/-- Pulled-back seed `x^i = ∇φ*(z^i)` (`sections/setting.tex:174`), reusing
`LaguerreLaplacian.Analysis.legendreConj` (which equals `Analysis.legendreGrad` under strong
convexity by `Analysis.gradient_legendreConj`). -/
noncomputable def pulledBackSeed {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (Analysis.legendreConj Ω φ) z

/-- Continuous extension `T` of `∇φ` from `int Ω` to `Ω` (`sections/setting.tex:270`,
`sections/fourestimates.tex:225,233`), defined canonically via Mathlib's `extendFrom`. -/
noncomputable def transportMapExt {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  extendFrom (interior Ω) (gradient φ)

/-- Uniform potential error `ε_N = ‖φ_N - φ‖_{L^∞(Ω)}` (`sections/setting.tex:144`). -/
noncomputable def potentialError {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x => |φ₁ x - φ₂ x|) '' Ω)

/-- Boundary strip `K_t = { x ∈ Ω | dist(x, ∂Ω) ≤ t }` (`sections/fourestimates.tex:243`). -/
noncomputable def boundaryStrip {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ Ω | Metric.infDist x (frontier Ω) ≤ t }

/-- Discrete energy restricted to facets within distance `< η` of `∂Ω`:
`∑_{dist(F^{ij}, ∂Ω) < η} τ^{ij} (v^j - v^i)^2` (`sections/fourestimates.tex:247`). -/
noncomputable def boundaryLayerEnergy {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (v : Fin T.n → ℝ) (η : ℝ) : ℝ :=
  by
    classical
    exact (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
      if ∃ x ∈ laguerreFacet S.Ω T w i j, Metric.infDist x (frontier S.Ω) < η
      then transmissibility S T w i j * (v j - v i) ^ 2
      else 0

/-- Uniform discrete Poincaré constant `C_P` (`sections/fourestimates.tex:17`):
`C_P = (ρ_+ / (2 ρ_- |Ω|)) * diam Y * ∫_{Ω - Ω} ‖δ‖ dδ`. -/
noncomputable def poincareConst {d : ℕ} (S : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  S.rhoMax / (2 * S.rhoMin * (volume S.Ω).toReal) * Metric.diam Y *
    ∫ δ in S.Ω - S.Ω, ‖δ‖ ∂volume

end Setting

/-! ## Section 3: Sobolev Space `H¹(Ω)`, Weak Gradients, Density, and Elliptic Forms -/

section SobolevSpace

lemma testFunction_memLp_restrict {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓓(U, EuclideanSpace ℝ (Fin d))) :
    MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set _)) :=
  (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure
    Measure.restrict_le_self

lemma testFunction_vecDiv_memLp_restrict {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓓(U, EuclideanSpace ℝ (Fin d))) :
    MemLp (vecDiv ψ) 2 (volume.restrict (U : Set _)) :=
  ((continuous_vecDiv (ψ.contDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (hasCompactSupport_vecDiv ψ.hasCompactSupport)).mono_measure Measure.restrict_le_self

lemma hasWeakGradientOn_interior_add {d : ℕ} (S : SourceData d)
    {u₁ u₂ : Lp ℝ 2 S.μ}
    {g₁ g₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)}
    (h₁ : HasWeakGradientOn (Opens.interior S.Ω) u₁ g₁)
    (h₂ : HasWeakGradientOn (Opens.interior S.Ω) u₂ g₂) :
    HasWeakGradientOn (Opens.interior S.Ω)
      ((u₁ + u₂ : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
      ((g₁ + g₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
    S.volume_restrict_interior_eq
  refine ⟨?_, ?_, fun ψ => ?_⟩
  · rw [hres]; exact S.memLp_volume_of_memLp_μ (Lp.memLp (u₁ + u₂))
  · rw [hres]; exact Lp.memLp (g₁ + g₂)
  · have hadd_u :
        ((u₁ + u₂ : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
        fun x => u₁ x + u₂ x := by
      rw [hres]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_add u₁ u₂)
    have hadd_g :
        ((g₁ + g₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
        fun x => g₁ x + g₂ x := by
      rw [hres]; exact Lp.coeFn_add g₁ g₂
    have hψ := testFunction_memLp_restrict (Opens.interior S.Ω) ψ
    have hdiv := testFunction_vecDiv_memLp_restrict (Opens.interior S.Ω) ψ
    have hl : ∫ x in (Opens.interior S.Ω : Set _),
        ⟪(g₁ + g₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) x, ψ x⟫ ∂volume =
        (∫ x in (Opens.interior S.Ω : Set _), ⟪g₁ x, ψ x⟫ ∂volume) +
        (∫ x in (Opens.interior S.Ω : Set _), ⟪g₂ x, ψ x⟫ ∂volume) := by
      calc
        _ = ∫ x in (Opens.interior S.Ω : Set _), (⟪g₁ x, ψ x⟫ + ⟪g₂ x, ψ x⟫) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hadd_g] with x hx
          rw [hx, inner_add_left]
        _ = _ := integral_add (memLp_integrable_inner h₁.2.1 hψ) (memLp_integrable_inner h₂.2.1 hψ)
    have hr : ∫ x in (Opens.interior S.Ω : Set _), (u₁ + u₂ : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume =
        (∫ x in (Opens.interior S.Ω : Set _), u₁ x * vecDiv ψ x ∂volume) +
        (∫ x in (Opens.interior S.Ω : Set _), u₂ x * vecDiv ψ x ∂volume) := by
      calc
        _ = ∫ x in (Opens.interior S.Ω : Set _),
              (u₁ x * vecDiv ψ x + u₂ x * vecDiv ψ x) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hadd_u] with x hx
          rw [hx, add_mul]
        _ = _ := integral_add (h₁.1.integrable_mul hdiv) (h₂.1.integrable_mul hdiv)
    rw [hl, hr, h₁.2.2 ψ, h₂.2.2 ψ]
    ring

lemma hasWeakGradientOn_interior_smul {d : ℕ} (S : SourceData d) (c : ℝ)
    {u : Lp ℝ 2 S.μ} {g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)}
    (h : HasWeakGradientOn (Opens.interior S.Ω) u g) :
    HasWeakGradientOn (Opens.interior S.Ω)
      ((c • u : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
      ((c • g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
    S.volume_restrict_interior_eq
  refine ⟨?_, ?_, fun ψ => ?_⟩
  · rw [hres]; exact S.memLp_volume_of_memLp_μ (Lp.memLp (c • u))
  · rw [hres]; exact Lp.memLp (c • g)
  · have hsmul_u :
        ((c • u : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
        fun x => c * u x := by
      rw [hres]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_smul c u)
    have hsmul_g :
        ((c • g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
        fun x => c • g x := by
      rw [hres]; exact Lp.coeFn_smul c g
    have hl : ∫ x in (Opens.interior S.Ω : Set _),
        ⟪(c • g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) x, ψ x⟫ ∂volume =
        c * ∫ x in (Opens.interior S.Ω : Set _), ⟪g x, ψ x⟫ ∂volume := by
      calc
        _ = ∫ x in (Opens.interior S.Ω : Set _), c * ⟪g x, ψ x⟫ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hsmul_g] with x hx
          rw [hx, real_inner_smul_left]
        _ = _ := integral_const_mul c _
    have hr : ∫ x in (Opens.interior S.Ω : Set _), (c • u : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume =
        c * ∫ x in (Opens.interior S.Ω : Set _), u x * vecDiv ψ x ∂volume := by
      calc
        _ = ∫ x in (Opens.interior S.Ω : Set _), c * (u x * vecDiv ψ x) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hsmul_u] with x hx
          rw [hx, mul_assoc]
        _ = _ := integral_const_mul c _
    rw [hl, hr, h.2.2 ψ]
    ring

/-- The Sobolev space `H¹(Ω)` realized as a linear subspace of `Lp ℝ 2 S.μ`:
elements `u ∈ L²(μ)` admitting a weak gradient `g ∈ L²(Ω; ℝ^d)` on `int Ω`
(`sections/fourestimates.tex:167`). -/
def sobolevH1 {d : ℕ} (S : SourceData d) : Submodule ℝ (Lp ℝ 2 S.μ) where
  carrier := { u : Lp ℝ 2 S.μ |
    ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω),
      HasWeakGradientOn (Opens.interior S.Ω) u g }
  zero_mem' := by
    have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
      S.volume_restrict_interior_eq
    refine ⟨0, ?_, ?_, fun ψ => ?_⟩
    · rw [hres]; exact S.memLp_volume_of_memLp_μ (Lp.memLp (0 : Lp ℝ 2 S.μ))
    · rw [hres]; exact Lp.memLp (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω))
    · have h0u :
          ((0 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)] 0 := by
        rw [hres]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_zero ℝ 2 S.μ)
      have h0g :
          ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)] 0 := by
        rw [hres]; exact Lp.coeFn_zero _ 2 _
      have hl : ∫ x in (Opens.interior S.Ω : Set _),
          ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) x, ψ x⟫ ∂volume = 0 := by
        calc
          _ = ∫ (_ : EuclideanSpace ℝ (Fin d)) in (Opens.interior S.Ω : Set _),
                (0 : ℝ) ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [h0g] with x hx
            rw [hx]
            simp
          _ = 0 := integral_zero _ _
      have hr :
          ∫ x in (Opens.interior S.Ω : Set _),
            (0 : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume = 0 := by
        calc
          _ = ∫ (_ : EuclideanSpace ℝ (Fin d)) in (Opens.interior S.Ω : Set _),
                (0 : ℝ) ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [h0u] with x hx
            rw [hx]
            simp
          _ = 0 := integral_zero _ _
      rw [hl, hr, neg_zero]
  add_mem' := by
    rintro u₁ u₂ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    exact ⟨g₁ + g₂, hasWeakGradientOn_interior_add S h₁ h₂⟩
  smul_mem' := by
    rintro c u ⟨g, h⟩
    exact ⟨c • g, hasWeakGradientOn_interior_smul S c h⟩

/-- Every `u ∈ sobolevH1 S` has a **unique** weak gradient in `Lp (ℝ^d) 2 (volume.restrict S.Ω)`
(proved directly via `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
`Convex.addHaar_frontier`, zero external axioms). -/
lemma existsUnique_weakGrad {d : ℕ} (S : SourceData d) (u : sobolevH1 S) :
    ∃! g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω),
      HasWeakGradientOn (Opens.interior S.Ω) (u : Lp ℝ 2 S.μ) g := by
  obtain ⟨g, hg⟩ := u.2
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have hdiff_mem : MemLp (fun x => g' x - g x) 2 (volume.restrict (interior S.Ω)) :=
    hg'.2.1.sub hg.2.1
  have hdiff_int : IntegrableOn (fun x => g' x - g x) (interior S.Ω) volume :=
    hdiff_mem.integrable one_le_two
  have hloc : LocallyIntegrableOn (fun x => g' x - g x) (interior S.Ω) volume :=
    hdiff_int.locallyIntegrableOn
  have hae : ∀ᵐ x ∂volume, x ∈ interior S.Ω → g' x - g x = 0 := by
    refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun χ hχ_diff hχ_supp hχ_sub => ?_
    ext i
    rw [PiLp.zero_apply]
    have hcomp : (∫ x, χ x • (g' x - g x) ∂volume).ofLp i =
        ∫ x, ⟪g' x - g x, χ x • EuclideanSpace.single i (1 : ℝ)⟫ ∂volume := by
      have hint_in : IntegrableOn (fun x => χ x • (g' x - g x)) (interior S.Ω) volume := by
        have hχ_mem : MemLp χ 2 (volume.restrict (interior S.Ω)) :=
          (hχ_diff.continuous.memLp_of_hasCompactSupport hχ_supp).mono_measure
            Measure.restrict_le_self
        refine (hχ_mem.norm.integrable_mul hdiff_mem.norm).mono'
          (hχ_mem.aestronglyMeasurable.smul hdiff_mem.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_smul]
        exact le_rfl
      have hint : Integrable (fun x => χ x • (g' x - g x)) volume := by
        have hsupp_sub : Function.support (fun x => χ x • (g' x - g x)) ⊆ interior S.Ω := by
          intro x hx
          apply hχ_sub
          apply subset_tsupport χ
          intro h0
          exact hx (by simp [h0])
        exact (integrableOn_iff_integrable_of_support_subset hsupp_sub).mp hint_in
      have hproj := (EuclideanSpace.proj i).integral_comp_comm hint
      change (EuclideanSpace.proj i) (∫ x, χ x • (g' x - g x) ∂volume) = _
      rw [← hproj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (χ x • (g' x - g x)).ofLp i = _
      dsimp only
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    rw [hcomp]
    let ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun x => χ x • EuclideanSpace.single i (1 : ℝ)
        contDiff' := hχ_diff.smul contDiff_const
        hasCompactSupport' := hχ_supp.smul_right
        tsupport_subset' := (tsupport_smul_subset_left χ _).trans hχ_sub }
    have hset : ∫ x, ⟪g' x - g x, ψ x⟫ ∂volume =
        ∫ x in (Opens.interior S.Ω : Set _), ⟪g' x - g x, ψ x⟫ ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ_sub h))
      simp [ψ, h0]
    change ∫ x, ⟪g' x - g x, ψ x⟫ ∂volume = 0
    rw [hset]
    have hψ := testFunction_memLp_restrict (Opens.interior S.Ω) ψ
    have hsub : ∫ x in (Opens.interior S.Ω : Set _), ⟪g' x - g x, ψ x⟫ ∂volume =
        (∫ x in (Opens.interior S.Ω : Set _), ⟪g' x, ψ x⟫ ∂volume) -
        (∫ x in (Opens.interior S.Ω : Set _), ⟪g x, ψ x⟫ ∂volume) := by
      simp_rw [inner_sub_left]
      exact integral_sub (memLp_integrable_inner hg'.2.1 hψ) (memLp_integrable_inner hg.2.1 hψ)
    rw [hsub, hg'.2.2 ψ, hg.2.2 ψ, sub_self]
  apply Lp.ext
  have hae' : ∀ᵐ x ∂volume.restrict (interior S.Ω), g' x = g x :=
    (ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (hae.mono fun x hx hmem => sub_eq_zero.mp (hx hmem))
  rwa [S.volume_restrict_interior_eq] at hae'

/-- The canonical weak gradient linear map `∇ : sobolevH1 S →ₗ[ℝ] L²(Ω; ℝ^d)`,
defined from the proved uniqueness theorem `existsUnique_weakGrad`. -/
noncomputable def weakGrad {d : ℕ} (S : SourceData d) :
    sobolevH1 S →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω) where
  toFun u := (existsUnique_weakGrad S u).choose
  map_add' u₁ u₂ :=
    (existsUnique_weakGrad S (u₁ + u₂)).unique
      (existsUnique_weakGrad S (u₁ + u₂)).choose_spec.1
      (hasWeakGradientOn_interior_add S
        (existsUnique_weakGrad S u₁).choose_spec.1
        (existsUnique_weakGrad S u₂).choose_spec.1)
  map_smul' c u := by
    rw [RingHom.id_apply]
    exact (existsUnique_weakGrad S (c • u)).unique
      (existsUnique_weakGrad S (c • u)).choose_spec.1
      (hasWeakGradientOn_interior_smul S c (existsUnique_weakGrad S u).choose_spec.1)

lemma hasWeakGradientOn_weakGrad {d : ℕ} (S : SourceData d) (u : sobolevH1 S) :
    HasWeakGradientOn (Opens.interior S.Ω) (u : Lp ℝ 2 S.μ) (weakGrad S u) :=
  (existsUnique_weakGrad S u).choose_spec.1

lemma weakGrad_unique {d : ℕ} (S : SourceData d) (u : sobolevH1 S)
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)}
    (hg : HasWeakGradientOn (Opens.interior S.Ω) (u : Lp ℝ 2 S.μ) g) :
    weakGrad S u = g :=
  (existsUnique_weakGrad S u).unique (hasWeakGradientOn_weakGrad S u) hg

/-- `SobolevH1 S` is `sobolevH1 S` equipped with the standard `H¹(Ω)` inner product
`⟪u, v⟫_{H¹(Ω)} = ∫_Ω u v dx + ∫_Ω ⟪∇u, ∇v⟫ dx`. -/
structure SobolevH1 {d : ℕ} (S : SourceData d) where
  val : sobolevH1 S

namespace SobolevH1

variable {d : ℕ} {S : SourceData d}

@[ext]
lemma ext {u v : SobolevH1 S} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

noncomputable instance : AddCommGroup (SobolevH1 S) where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero := ⟨0⟩
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := ext (zero_nsmul u.val)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := ext (zero_zsmul u.val)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := ext (neg_add_cancel u.val)
  add_comm u v := ext (add_comm u.val v.val)

noncomputable instance : Module ℝ (SobolevH1 S) where
  smul c u := ⟨c • u.val⟩
  one_smul u := ext (one_smul ℝ u.val)
  mul_smul c d u := ext (mul_smul c d u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul c d u := ext (add_smul c d u.val)
  zero_smul u := ext (zero_smul ℝ u.val)

@[instance_reducible]
noncomputable def innerCore (S : SourceData d) : InnerProductSpace.Core ℝ (SobolevH1 S) where
  inner u v :=
    (∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (v.val : Lp ℝ 2 S.μ) x ∂volume) +
      ⟪weakGrad S u.val, weakGrad S v.val⟫
  conj_inner_symm u v := by
    simp only [conj_trivial, real_inner_comm]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine add_nonneg (setIntegral_nonneg S.measurableSet_Ω fun x _ => mul_self_nonneg _)
      real_inner_self_nonneg
  definite u hu := by
    have h1 : 0 ≤ ∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (u.val : Lp ℝ 2 S.μ) x ∂volume :=
      setIntegral_nonneg S.measurableSet_Ω fun x _ => mul_self_nonneg _
    have h2 : 0 ≤ ⟪weakGrad S u.val, weakGrad S u.val⟫ := real_inner_self_nonneg
    have h0 : ∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (u.val : Lp ℝ 2 S.μ) x ∂volume = 0 := by
      linarith
    have hu_mem : MemLp (u.val : Lp ℝ 2 S.μ) 2 (volume.restrict S.Ω) :=
      S.memLp_volume_of_memLp_μ (Lp.memLp _)
    have hsq_int : Integrable (fun x => (u.val : Lp ℝ 2 S.μ) x * (u.val : Lp ℝ 2 S.μ) x)
        (volume.restrict S.Ω) := hu_mem.integrable_mul hu_mem
    have hae_sq :
        (fun x => (u.val : Lp ℝ 2 S.μ) x * (u.val : Lp ℝ 2 S.μ) x) =ᵐ[volume.restrict S.Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) hsq_int).mp h0
    have hae_u : (u.val : Lp ℝ 2 S.μ) =ᵐ[S.μ] (0 : Lp ℝ 2 S.μ) := by
      have hvol : ((u.val : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] 0 :=
        hae_sq.mono fun x hx => mul_self_eq_zero.mp hx
      have hμ : ((u.val : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] 0 :=
        S.ae_μ_iff_ae_volume_Ω.mpr hvol
      exact hμ.trans (Lp.coeFn_zero ℝ 2 S.μ).symm
    exact ext (Subtype.ext (Lp.ext hae_u))
  add_left u v w := by
    have hu := S.memLp_volume_of_memLp_μ (Lp.memLp (u.val : Lp ℝ 2 S.μ))
    have hv := S.memLp_volume_of_memLp_μ (Lp.memLp (v.val : Lp ℝ 2 S.μ))
    have hw := S.memLp_volume_of_memLp_μ (Lp.memLp (w.val : Lp ℝ 2 S.μ))
    have hadd : ((u.val + v.val : sobolevH1 S) : Lp ℝ 2 S.μ) =ᵐ[volume.restrict S.Ω]
        fun x => (u.val : Lp ℝ 2 S.μ) x + (v.val : Lp ℝ 2 S.μ) x :=
      S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_add (u.val : Lp ℝ 2 S.μ) (v.val : Lp ℝ 2 S.μ))
    change (∫ x in S.Ω, ((u.val + v.val : sobolevH1 S) : Lp ℝ 2 S.μ) x *
        (w.val : Lp ℝ 2 S.μ) x ∂volume) + ⟪weakGrad S (u.val + v.val), weakGrad S w.val⟫ = _
    have hint : ∫ x in S.Ω, ((u.val + v.val : sobolevH1 S) : Lp ℝ 2 S.μ) x *
        (w.val : Lp ℝ 2 S.μ) x ∂volume =
      (∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (w.val : Lp ℝ 2 S.μ) x ∂volume) +
      (∫ x in S.Ω, (v.val : Lp ℝ 2 S.μ) x * (w.val : Lp ℝ 2 S.μ) x ∂volume) := by
      calc
        _ = ∫ x in S.Ω, ((u.val : Lp ℝ 2 S.μ) x * (w.val : Lp ℝ 2 S.μ) x +
              (v.val : Lp ℝ 2 S.μ) x * (w.val : Lp ℝ 2 S.μ) x) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hadd] with x hx; rw [hx, add_mul]
        _ = _ := integral_add (hu.integrable_mul hw) (hv.integrable_mul hw)
    rw [hint, map_add, inner_add_left]
    ring
  smul_left u v c := by
    have hsmul : ((c • u.val : sobolevH1 S) : Lp ℝ 2 S.μ) =ᵐ[volume.restrict S.Ω]
        fun x => c * (u.val : Lp ℝ 2 S.μ) x :=
      S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_smul c (u.val : Lp ℝ 2 S.μ))
    change (∫ x in S.Ω, ((c • u.val : sobolevH1 S) : Lp ℝ 2 S.μ) x *
        (v.val : Lp ℝ 2 S.μ) x ∂volume) + ⟪weakGrad S (c • u.val), weakGrad S v.val⟫ = _
    have hint : ∫ x in S.Ω, ((c • u.val : sobolevH1 S) : Lp ℝ 2 S.μ) x *
        (v.val : Lp ℝ 2 S.μ) x ∂volume =
      c * ∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (v.val : Lp ℝ 2 S.μ) x ∂volume := by
      calc
        _ = ∫ x in S.Ω, c * ((u.val : Lp ℝ 2 S.μ) x * (v.val : Lp ℝ 2 S.μ) x) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hsmul] with x hx; rw [hx, mul_assoc]
        _ = _ := integral_const_mul c _
    rw [hint, map_smul, real_inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring

noncomputable instance : NormedAddCommGroup (SobolevH1 S) :=
  (innerCore S).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (SobolevH1 S) :=
  InnerProductSpace.ofCore (innerCore S).toCore

lemma norm_sq (u : SobolevH1 S) :
    ‖u‖ ^ 2 = (∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x ^ 2 ∂volume) + ‖weakGrad S u.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change (∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x * (u.val : Lp ℝ 2 S.μ) x ∂volume) + _ = _
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => (sq _).symm)

end SobolevH1

/-- Smooth compactly supported vector fields have zero divergence integral on `ℝ^d`
(proved directly via Mathlib's `integral_divergence_of_hasFDerivAt_off_countable` on a
bounding rectangular box; zero external axioms). -/
lemma integral_vecDiv_eq_zero_of_hasCompactSupport {d : ℕ} [NeZero d]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_diff : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) :
    ∫ x, vecDiv F x ∂volume = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  set M := max R 0 + 1
  have hM : 0 < M := by positivity
  let a : Fin (n + 1) → ℝ := fun _ => -M
  let b : Fin (n + 1) → ℝ := fun _ => M
  have hab : a ≤ b := fun _ => by simp only [a, b]; linarith
  let e := (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => (F (e.symm x)).ofLp
  let f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun x => e.toContinuousLinearMap.comp
      ((fderiv ℝ F (e.symm x)).comp e.symm.toContinuousLinearMap)
  have hf_diff : ∀ x, HasFDerivAt f (f' x) x := fun x => by
    have h1 := (hF_diff.differentiable one_ne_zero (e.symm x)).hasFDerivAt
    exact e.hasFDerivAt.comp x (h1.comp x e.symm.hasFDerivAt)
  have hf_div : ∀ x, (∑ i : Fin (n + 1), f' x (Pi.single i 1) i) = vecDiv F (e.symm x) := by
    intro x
    rw [vecDiv_eq_sum_fderiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle : e.symm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [e, EuclideanSpace.single]
    simp [f', e, hsingle]
  have hdiv_cont : Continuous (vecDiv F) := continuous_vecDiv hF_diff
  have hdiv_supp : ∀ x, x ∉ e.symm '' Icc a b → vecDiv F x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport F := by
      intro hx'
      apply hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hx')
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hle : |x.ofLp i| ≤ ‖x‖ := PiLp.norm_apply_le x i
        have := neg_le_of_abs_le hle
        change -M ≤ x.ofLp i
        linarith [le_max_left R 0]
      · have hle : |x.ofLp i| ≤ ‖x‖ := PiLp.norm_apply_le x i
        have := le_of_abs_le hle
        change x.ofLp i ≤ M
        linarith [le_max_left R 0]
    exact vecDiv_eq_zero_of_notMem_tsupport hnot
  have hbox_eq : ∫ x, vecDiv F x ∂volume =
      ∫ x in Icc a b, ∑ i : Fin (n + 1), f' x (Pi.single i 1) i ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_supp]
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1))
    have himg : e.symm '' Icc a b = (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) '' Icc a b := rfl
    rw [himg, hmp.setIntegral_image_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding (vecDiv F) (Icc a b)]
    refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun x _ => (hf_div x).symm)
  rw [hbox_eq]
  have hint_box :
      IntegrableOn (fun x => ∑ i : Fin (n + 1), f' x (Pi.single i 1) i) (Icc a b) volume := by
    have hcont : Continuous (fun x => ∑ i : Fin (n + 1), f' x (Pi.single i 1) i) := by
      have : (fun x => ∑ i : Fin (n + 1), f' x (Pi.single i 1) i) = fun x => vecDiv F (e.symm x) :=
        funext hf_div
      rw [this]
      exact hdiv_cont.comp e.symm.continuous
    exact hcont.integrableOn_Icc
  rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab f f' ∅ countable_empty
    (fun x _ => (hf_diff x).continuousAt.continuousWithinAt)
    (fun x _ => hf_diff x) hint_box]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero_face : ∀ (c : ℝ), |c| = M → ∀ x : Fin n → ℝ, f (Fin.insertNth i c x) i = 0 := by
    intro c hc x
    have hnot : e.symm (Fin.insertNth i c x) ∉ tsupport F := by
      intro hmem
      have hnorm : ‖e.symm (Fin.insertNth i c x)‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have hle : |c| ≤ ‖e.symm (Fin.insertNth i c x)‖ := by
        simpa [e] using PiLp.norm_apply_le (e.symm (Fin.insertNth i c x)) i
      linarith [le_max_left R 0]
    have h0 : F (e.symm (Fin.insertNth i c x)) = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [f, h0]
  have h1 : ∀ x, f (Fin.insertNth i (b i) x) i = 0 :=
    hzero_face M (abs_of_pos hM)
  have h2 : ∀ x, f (Fin.insertNth i (a i) x) i = 0 :=
    hzero_face (-M) (by rw [abs_neg, abs_of_pos hM])
  simp [h1, h2]

lemma vecDiv_smul {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg1 : ContDiff ℝ 1 g) (hF1 : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y => g y • F y) x = ⟪gradient g x, F x⟫ + g x * vecDiv F x := by
  rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv]
  have hfg := (hg1.differentiable one_ne_zero x).hasFDerivAt
  have hfF := (hF1.differentiable one_ne_zero x).hasFDerivAt
  have hfd : fderiv ℝ (fun y => g y • F y) x =
      g x • fderiv ℝ F x + (fderiv ℝ g x).smulRight (F x) :=
    (hfg.smul hfF).fderiv
  rw [hfd]
  have hgrad : ⟪gradient g x, F x⟫ = fderiv ℝ g x (F x) := inner_gradient_left
  have hsum : ∑ i : Fin d, (fderiv ℝ g x (EuclideanSpace.single i 1)) * (F x).ofLp i =
      fderiv ℝ g x (F x) := by
    have hrepr : F x = ∑ i : Fin d, (F x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [hrepr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hgrad, ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma HasWeakGradientOn.congr_ae {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasWeakGradientOn U f₁ g₁)
    (hf : f₁ =ᵐ[volume.restrict (U : Set _)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (U : Set _)] g₂) :
    HasWeakGradientOn U f₂ g₂ := by
  refine ⟨h.1.ae_eq hf, h.2.1.ae_eq hg, fun ψ => ?_⟩
  have h1 : ∫ x in (U : Set _), ⟪g₂ x, ψ x⟫ ∂volume =
      ∫ x in (U : Set _), ⟪g₁ x, ψ x⟫ ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx; rw [hx]
  have h2 : ∫ x in (U : Set _), f₂ x * vecDiv ψ x ∂volume =
      ∫ x in (U : Set _), f₁ x * vecDiv ψ x ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx; rw [hx]
  rw [h1, h2, h.2.2 ψ]

lemma hasWeakGradientOn_of_contDiff {d : ℕ} [NeZero d] (S : SourceData d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_diff : ContDiff ℝ ∞ g)
    (hg_mem : MemLp g 2 (volume.restrict S.Ω))
    (hgrad_mem : MemLp (gradient g) 2 (volume.restrict S.Ω)) :
    HasWeakGradientOn (Opens.interior S.Ω) g (gradient g) := by
  have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
    S.volume_restrict_interior_eq
  have hg_int : MemLp g 2 (volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)) := by
    rw [hres]; exact hg_mem
  have hgrad_int : MemLp (gradient g) 2
      (volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)) := by
    rw [hres]; exact hgrad_mem
  constructor
  · exact hg_int
  constructor
  · exact hgrad_int
  intro ψ
  have hg1 : ContDiff ℝ 1 g := hg_diff.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ψ.contDiff.of_le (by simp)
  have hF_diff : ContDiff ℝ 1 (fun y => g y • ψ y) := hg1.smul hψ1
  have hF_supp : HasCompactSupport (fun y => g y • ψ y) :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx => by
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hzero := integral_vecDiv_eq_zero_of_hasCompactSupport hF_diff hF_supp
  have hcompl : ∀ x, x ∉ (Opens.interior S.Ω : Set _) → vecDiv (fun y => g y • ψ y) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (fun y => g y • ψ y) := by
      intro hmem
      have hsub : tsupport (fun y => g y • ψ y) ⊆ tsupport (ψ : _ → _) :=
        closure_minimal (fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0]))
          (isClosed_tsupport _)
      exact hx (ψ.tsupport_subset (hsub hmem))
    exact vecDiv_eq_zero_of_notMem_tsupport hnot
  have hset : ∫ x in (Opens.interior S.Ω : Set _), vecDiv (fun y => g y • ψ y) x ∂volume = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).trans hzero
  have hψ := testFunction_memLp_restrict (Opens.interior S.Ω) ψ
  have hdiv := testFunction_vecDiv_memLp_restrict (Opens.interior S.Ω) ψ
  have hint1 : IntegrableOn (fun x => ⟪gradient g x, ψ x⟫) (Opens.interior S.Ω : Set _) volume :=
    memLp_integrable_inner hgrad_int hψ
  have hint2 : IntegrableOn (fun x => g x * vecDiv ψ x) (Opens.interior S.Ω : Set _) volume :=
    hg_int.integrable_mul hdiv
  have hadd : (∫ x in (Opens.interior S.Ω : Set _), ⟪gradient g x, ψ x⟫ ∂volume) +
      (∫ x in (Opens.interior S.Ω : Set _), g x * vecDiv ψ x ∂volume) = 0 := by
    rw [← integral_add hint1 hint2]
    have heq : (fun x => ⟪gradient g x, ψ x⟫ + g x * vecDiv ψ x) =
        fun x => vecDiv (fun y => g y • ψ y) x := funext fun x => (vecDiv_smul hg1 hψ1 x).symm
    rw [heq, hset]
  exact eq_neg_of_add_eq_zero_left hadd

lemma hasWeakGradientOn_of_contDiff_hasCompactSupport {d : ℕ} [NeZero d] (S : SourceData d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_diff : ContDiff ℝ ∞ g)
    (hg_mem : MemLp g 2 S.μ) (hgrad_mem : MemLp (gradient g) 2 (volume.restrict S.Ω)) :
    HasWeakGradientOn (Opens.interior S.Ω) hg_mem.toLp hgrad_mem.toLp := by
  have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
    S.volume_restrict_interior_eq
  have hbase := hasWeakGradientOn_of_contDiff S hg_diff (S.memLp_volume_of_memLp_μ hg_mem) hgrad_mem
  have hf : g =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)] hg_mem.toLp := by
    rw [hres]
    exact S.ae_μ_iff_ae_volume_Ω.mp hg_mem.coeFn_toLp.symm
  have hg : gradient g =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
      hgrad_mem.toLp := by
    rw [hres]
    exact hgrad_mem.coeFn_toLp.symm
  exact hbase.congr_ae hf hg

/-- Every `g ∈ C_c^∞(ℝ^d)` belongs to `sobolevH1 S` with weak gradient `gradient g`
(proved completely sorry-free using pure Mathlib). -/
lemma contDiff_hasCompactSupport_mem_sobolevH1 {d : ℕ} [NeZero d] (S : SourceData d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ hg_mem : MemLp g 2 S.μ,
      hg_mem.toLp ∈ sobolevH1 S ∧
      ∀ hmem : MemLp (gradient g) 2 (volume.restrict S.Ω),
        weakGrad S ⟨hg_mem.toLp,
          ⟨hmem.toLp,
            hasWeakGradientOn_of_contDiff_hasCompactSupport S hg_diff hg_mem hmem⟩⟩ =
          hmem.toLp := by
  have hg_mem : MemLp g 2 S.μ := hg_diff.continuous.memLp_of_hasCompactSupport hg_supp
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hg_diff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (gradient g) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx => by
      by_contra hnot
      exact hx (by simp [gradient, fderiv_eq_zero_of_notMem_tsupport hnot])
  have hgrad_mem : MemLp (gradient g) 2 (volume.restrict S.Ω) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_supp).mono_measure Measure.restrict_le_self
  refine ⟨hg_mem, ⟨hgrad_mem.toLp,
    hasWeakGradientOn_of_contDiff_hasCompactSupport S hg_diff hg_mem hgrad_mem⟩,
    fun hmem => weakGrad_unique S _
      (hasWeakGradientOn_of_contDiff_hasCompactSupport S hg_diff hg_mem hmem)⟩

/-- `H¹(Ω)` is dense in `L²(μ)` (proved completely sorry-free using Mathlib's
`MeasureTheory.Lp.dense_hasCompactSupport_contDiff` and `DivergenceTheorem.lean`,
zero external axioms). -/
lemma dense_sobolevH1 {d : ℕ} [NeZero d] (S : SourceData d) :
    Dense (sobolevH1 S : Set (Lp ℝ 2 S.μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := EuclideanSpace ℝ (Fin d))
    (F := ℝ) (μ := S.μ) (p := 2) (by norm_num)
  refine hdense.mono ?_
  rintro f ⟨g, hfg, hsupp, hdiff⟩
  obtain ⟨hg_mem, hmem, _⟩ := contDiff_hasCompactSupport_mem_sobolevH1 S hdiff hsupp
  have heq : f = hg_mem.toLp := Lp.ext (hfg.trans hg_mem.coeFn_toLp.symm)
  rw [heq]
  exact hmem

lemma hasWeakGradientOn_const {d : ℕ} [NeZero d] (S : SourceData d) (c : ℝ) :
    HasWeakGradientOn (Opens.interior S.Ω)
      ((Lp.const 2 S.μ c : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
      ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have hres : volume.restrict ((Opens.interior S.Ω : Opens _) : Set _) = volume.restrict S.Ω :=
    S.volume_restrict_interior_eq
  refine ⟨by rw [hres]; exact S.memLp_volume_of_memLp_μ (Lp.memLp (Lp.const 2 S.μ c)),
    by rw [hres]; exact Lp.memLp (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)),
    fun ψ => ?_⟩
  have h0g :
      ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)] 0 := by
    rw [hres]; exact Lp.coeFn_zero _ 2 _
  have hcu :
      ((Lp.const 2 S.μ c : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((Opens.interior S.Ω : Opens _) : Set _)]
      fun _ => c := by
    rw [hres]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_const 2 S.μ c)
  have hl : ∫ x in (Opens.interior S.Ω : Set _),
      ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) x, ψ x⟫ ∂volume = 0 := by
    calc
      _ = ∫ (_ : EuclideanSpace ℝ (Fin d)) in (Opens.interior S.Ω : Set _), (0 : ℝ) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [h0g] with x hx
        rw [hx]
        simp
      _ = 0 := integral_zero _ _
  have hr : ∫ x in (Opens.interior S.Ω : Set _), (Lp.const 2 S.μ c) x * vecDiv ψ x ∂volume = 0 := by
    calc
      _ = ∫ x in (Opens.interior S.Ω : Set _), c * vecDiv ψ x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hcu] with x hx; rw [hx]
      _ = c * ∫ x in (Opens.interior S.Ω : Set _), vecDiv ψ x ∂volume := integral_const_mul c _
      _ = c * ∫ x, vecDiv ψ x ∂volume := by
        congr 1
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          vecDiv_eq_zero_of_notMem_tsupport (fun h => hx (ψ.tsupport_subset h))
      _ = 0 := by
        rw [integral_vecDiv_eq_zero_of_hasCompactSupport
          (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport, mul_zero]
  rw [hl, hr, neg_zero]

/-- Constant functions belong to `sobolevH1 S` with zero weak gradient (sorry-free). -/
lemma const_mem_sobolevH1 {d : ℕ} [NeZero d] (S : SourceData d) (c : ℝ) :
    Lp.const 2 S.μ c ∈ sobolevH1 S :=
  ⟨0, hasWeakGradientOn_const S c⟩

lemma weakGrad_const {d : ℕ} [NeZero d] (S : SourceData d) (c : ℝ) :
    weakGrad S ⟨Lp.const 2 S.μ c, const_mem_sobolevH1 S c⟩ = 0 :=
  weakGrad_unique S ⟨Lp.const 2 S.μ c, const_mem_sobolevH1 S c⟩ (hasWeakGradientOn_const S c)

lemma ellipticIntegrable {d : ℕ} (S : SourceData d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x => A x i j) S.μ)
    (hA_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (A x) v‖ ≤ C * ‖v‖)
    (u v : sobolevH1 S) :
    Integrable (fun x => ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫) S.μ := by
  obtain ⟨C, _, hAb⟩ := hA_bdd
  have hu : MemLp (weakGrad S u) 2 S.μ := S.memLp_μ_of_memLp_volume (Lp.memLp _)
  have hv : MemLp (weakGrad S v) 2 S.μ := S.memLp_μ_of_memLp_volume (Lp.memLp _)
  have hAv_meas :
      AEStronglyMeasurable (fun x => Matrix.toEuclideanLin (A x) (weakGrad S v x)) S.μ := by
    have hfun : (fun x => Matrix.toEuclideanLin (A x) (weakGrad S v x)) =
        fun x => ∑ i : Fin d,
          (∑ j : Fin d, A x i j * (weakGrad S v x).ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
      ext x k
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        Pi.single_apply]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ => ?_
    have hi : AEStronglyMeasurable
        (fun x => ∑ j : Fin d, A x i j * (weakGrad S v x).ofLp j) S.μ :=
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ =>
        (hA_meas i j).mul
          ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    exact hi.smul aestronglyMeasurable_const
  have hmeas : AEStronglyMeasurable
      (fun x => ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫) S.μ :=
    continuous_inner.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hAv_meas)
  refine Integrable.mono' ((hu.norm.integrable_mul hv.norm).const_mul C) hmeas ?_
  filter_upwards [hAb] with x hx
  rw [Real.norm_eq_abs]
  calc
    |⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫|
      ≤ ‖weakGrad S u x‖ * ‖Matrix.toEuclideanLin (A x) (weakGrad S v x)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖weakGrad S u x‖ * (C * ‖weakGrad S v x‖) :=
        mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
    _ = C * (‖weakGrad S u x‖ * ‖weakGrad S v x‖) := by ring

noncomputable def ellipticBilinForm {d : ℕ} (S : SourceData d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x => A x i j) S.μ)
    (hA_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (A x) v‖ ≤ C * ‖v‖) :
    sobolevH1 S →ₗ[ℝ] sobolevH1 S →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v =>
        ∫ x, ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ ∂S.μ
      map_add' := fun v₁ v₂ => by
        have hadd : (weakGrad S (v₁ + v₂) : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
            fun x => weakGrad S v₁ x + weakGrad S v₂ x := by
          rw [map_add]
          exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_add _ _)
        calc
          _ = ∫ x, (⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v₁ x)⟫ +
                ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v₂ x)⟫) ∂S.μ := by
            refine integral_congr_ae ?_
            filter_upwards [hadd] with x hx
            rw [hx, map_add, inner_add_right]
          _ = _ := integral_add (ellipticIntegrable S A hA_meas hA_bdd u v₁)
              (ellipticIntegrable S A hA_meas hA_bdd u v₂)
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        have hsmul : (weakGrad S (c • v) : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
            fun x => c • weakGrad S v x := by
          rw [map_smul]
          exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_smul c _)
        calc
          _ = ∫ x, c * ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ ∂S.μ := by
            refine integral_congr_ae ?_
            filter_upwards [hsmul] with x hx
            rw [hx, map_smul, real_inner_smul_right]
          _ = _ := integral_const_mul c _ }
  map_add' u₁ u₂ := by
    ext v
    have hadd : (weakGrad S (u₁ + u₂) : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
        fun x => weakGrad S u₁ x + weakGrad S u₂ x := by
      rw [map_add]
      exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_add _ _)
    change ∫ x, ⟪weakGrad S (u₁ + u₂) x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ ∂S.μ = _
    calc
      _ = ∫ x, (⟪weakGrad S u₁ x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ +
            ⟪weakGrad S u₂ x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫) ∂S.μ := by
        refine integral_congr_ae ?_
        filter_upwards [hadd] with x hx
        rw [hx, inner_add_left]
      _ = _ := integral_add (ellipticIntegrable S A hA_meas hA_bdd u₁ v)
          (ellipticIntegrable S A hA_meas hA_bdd u₂ v)
  map_smul' c u := by
    ext v
    have hsmul : (weakGrad S (c • u) : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
        fun x => c • weakGrad S u x := by
      rw [map_smul]
      exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_smul c _)
    change ∫ x, ⟪weakGrad S (c • u) x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ ∂S.μ = c * _
    calc
      _ = ∫ x, c * ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S v x)⟫ ∂S.μ := by
        refine integral_congr_ae ?_
        filter_upwards [hsmul] with x hx
        rw [hx, real_inner_smul_left]
      _ = _ := integral_const_mul c _

lemma ellipticBilinForm_symm {d : ℕ} (S : SourceData d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x => A x i j) S.μ)
    (hA_symm : ∀ᵐ x ∂S.μ, (A x).IsHermitian)
    (hA_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (A x) v‖ ≤ C * ‖v‖)
    (u v : sobolevH1 S) :
    ellipticBilinForm S A hA_meas hA_bdd u v = ellipticBilinForm S A hA_meas hA_bdd v u := by
  refine integral_congr_ae ?_
  filter_upwards [hA_symm] with x hx
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := A x)).mpr hx
  rw [real_inner_comm, ← hsym]

/-- General elliptic nonnegative quadratic form on `H¹(Ω)` with bounded measurable symmetric
positive semidefinite matrix coefficient `A`:
`Q_A(u) = ∫_Ω ⟪∇u(x), A(x) ∇u(x)⟫ dμ(x)` (`NonnegQuadraticForm (Lp ℝ 2 S.μ)`, sorry-free,
pure Mathlib). -/
noncomputable def ellipticQuadraticForm {d : ℕ} (S : SourceData d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun x => A x i j) S.μ)
    (hA_symm : ∀ᵐ x ∂S.μ, (A x).IsHermitian)
    (hA_psd : ∀ᵐ x ∂S.μ, (A x).PosSemidef)
    (hA_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (A x) v‖ ≤ C * ‖v‖) :
    NonnegQuadraticForm (Lp ℝ 2 S.μ) where
  domain := sobolevH1 S
  form :=
    { toFun := fun u => ellipticBilinForm S A hA_meas hA_bdd u u
      toFun_smul := fun c u => by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      exists_companion' := ⟨(2 : ℝ) • ellipticBilinForm S A hA_meas hA_bdd, fun u v => by
        simp only [LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
          ellipticBilinForm_symm S A hA_meas hA_symm hA_bdd v u]
        ring⟩ }
  nonneg := fun u => by
    change 0 ≤ ∫ x, ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S u x)⟫ ∂S.μ
    refine integral_nonneg_of_ae ?_
    filter_upwards [hA_psd] with x hx
    have hnn := hx.dotProduct_mulVec_nonneg (weakGrad S u x).ofLp
    have heq : ⟪weakGrad S u x, Matrix.toEuclideanLin (A x) (weakGrad S u x)⟫ =
        (weakGrad S u x).ofLp ⬝ᵥ (A x *ᵥ (weakGrad S u x).ofLp) := by
      simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]
    simpa using hnn

end SobolevSpace

end LaguerreLaplacian
