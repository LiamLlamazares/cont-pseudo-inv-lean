/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Transport.DiscreteHessian
public import LaguerreLaplacian.Transport.Forms
public import Mathlib.Analysis.LocallyConvex.WeakSpace
import LaguerreLaplacian.Framework.WeakCompactness
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Phase 2 Lower Bound (`lem:lower-bound`)

Proves Lemma 3.3 (`lem:lower-bound` (a) and (b), `sections/fourestimates.tex:114-177`):
- Part (a) (`lem_lower_bound_a`): under `(H1)` and `(H2)`, without assuming `(R)`, if
  `I_k u_k ⇀ u` weakly in `L²(μ)`, then
  `Q̃(u) ≤ liminf_k Q_k(u_k)` in `ℝ≥0∞`, via the discrete lower bound (`eq:discrete-lower-bound`),
  facet weighted Cauchy--Schwarz, the cell divergence identity, and weak-$*$ convergence
  `D²φ_k ⇀* D²φ` from `LaguerreLaplacian.Transport.DiscreteHessian`;
- Part (b) (`lem_lower_bound_b`): under `(R)` (`RegularTransportBounds S.Ω φ lam Lam`),
  `Q̃(u) = Q(u)` for `u ∈ H¹(Ω)` and `Q̃(u) = +∞` otherwise, via density of
  `𝓓(Opens.interior S.Ω, ℝ^d)` in `L²(Ω; ℝ^d)`, continuous linear extension, and Riesz
  representation;
- Combined theorem `lem_lower_bound`.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

section Helpers

/-- Coordinate formula for `Matrix.toEuclideanLin`. -/
private lemma toEuclideanLin_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (Matrix.toEuclideanLin A v).ofLp a = ∑ b : Fin d, A a b * v.ofLp b := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Elementary real quadratic discriminant lemma: if `0 ≤ a * t^2 - 2 * b * t + c` for all
`t : ℝ` and `0 ≤ a`, then `b^2 ≤ a * c`, and `a = 0 → b = 0`. -/
private lemma quad_discriminant {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ^ 2 ≤ a * c ∧ (a = 0 → b = 0) := by
  have ha0 : a = 0 → b = 0 := by
    intro h0
    by_contra hb
    have h1 := h ((|c| + 1) / (2 * b))
    rw [h0, zero_mul, zero_sub] at h1
    have hmul : 2 * b * ((|c| + 1) / (2 * b)) = |c| + 1 :=
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb)
    rw [hmul] at h1
    linarith [le_abs_self c]
  refine ⟨?_, ha0⟩
  by_cases h0 : a = 0
  · rw [h0, ha0 h0]; simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have ht := h (b / a)
    have hsimp : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']
      ring
    rw [hsimp] at ht
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg ht ha_pos.le
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    linarith

/-- For a symmetric matrix `M` with `0 ≤ M ≤ Lam • 1` (`0 ≤ Lam`), its Euclidean operator norm is
bounded by `Lam`. -/
private lemma norm_toEuclideanLin_le_of_loewner {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hM_symm : M.IsHermitian)
    (hM_psd : M.PosSemidef) (hM_hi : M ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ Lam * ‖v‖ := by
  have hinner_eq : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, Matrix.toEuclideanLin M w⟫ = u.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
    intro u w
    simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hquad_bounds : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪u, Matrix.toEuclideanLin M u⟫ ∧ ⟪u, Matrix.toEuclideanLin M u⟫ ≤ Lam * ‖u‖ ^ 2 := by
    intro u
    refine ⟨?_, ?_⟩
    · rw [hinner_eq]
      simpa using hM_psd.dotProduct_mulVec_nonneg u.ofLp
    · have hhi : (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef := hM_hi
      have hnn := hhi.dotProduct_mulVec_nonneg u.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq, ← hinner_eq] at hnn
      linarith
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM_symm
  have hcs : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, Matrix.toEuclideanLin M w⟫ ^ 2 ≤
        ⟪u, Matrix.toEuclideanLin M u⟫ * ⟪w, Matrix.toEuclideanLin M w⟫ := by
    intro u w
    rw [mul_comm]
    refine (quad_discriminant (hquad_bounds w).1 fun t => ?_).1
    have hnn := (hquad_bounds (u - t • w)).1
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (Matrix.toEuclideanLin M u) w, hsym u w] at hnn
    linarith
  set u := Matrix.toEuclideanLin M v
  have h1 : ‖u‖ ^ 4 ≤ (Lam * ‖u‖ * ‖v‖) ^ 2 := by
    calc
      ‖u‖ ^ 4 = ⟪u, u⟫ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
      _ = ⟪u, Matrix.toEuclideanLin M v⟫ ^ 2 := rfl
      _ ≤ ⟪u, Matrix.toEuclideanLin M u⟫ * ⟪v, Matrix.toEuclideanLin M v⟫ := hcs u v
      _ ≤ (Lam * ‖u‖ ^ 2) * (Lam * ‖v‖ ^ 2) :=
        mul_le_mul (hquad_bounds u).2 (hquad_bounds v).2 (hquad_bounds v).1 (by positivity)
      _ = (Lam * ‖u‖ * ‖v‖) ^ 2 := by ring
  have hsq : ‖u‖ ^ 2 ≤ Lam * ‖u‖ * ‖v‖ := by
    nlinarith [sq_nonneg (‖u‖ ^ 2), mul_nonneg (mul_nonneg hLam (norm_nonneg u)) (norm_nonneg v)]
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

/-- For a symmetric matrix `M` with `lam • 1 ≤ M` (`lam > 0`), `M (M⁻¹ v) = v`. -/
private lemma toEuclideanLin_mul_inv_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hM_symm : M.IsHermitian)
    (hM_lo : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ v) = v := by
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun x hx => ?_⟩
    have hpsd : (M - lam • 1).PosSemidef := hM_lo
    have hnn := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hnn
    have hpos : 0 < x ⬝ᵥ x := by
      have hne : ∃ i, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨i, hi⟩ := hne
      calc
        0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    simp only [star_trivial]
    nlinarith
  have htoEuc : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
      (Matrix.toEuclideanLin A u).ofLp = A *ᵥ u.ofLp := by
    intro A u
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  apply WithLp.ofLp_injective 2
  rw [htoEuc M, htoEuc M⁻¹, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'), Matrix.one_mulVec]

/-- For a test vector field `ψ ∈ 𝓓(Opens.interior S.Ω, ℝ^d)`, the matrix field
`x ↦ (S.ρ x)⁻¹ • (ψ x ⊗ ψ x)` is continuous on all of `ℝ^d`, has compact support, and satisfies
`tsupport ⊆ interior S.Ω`. -/
private lemma testFun_inv_rho_outer_props {d : ℕ} (S : SourceData d)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b
    Continuous A ∧ HasCompactSupport A ∧ tsupport A ⊆ interior S.Ω := by
  intro A
  have hsupp_sub : Function.support A ⊆ tsupport (ψ : _ → _) := by
    intro x hx
    by_contra hnot
    have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    ext a b
    simp [A, hψ0]
  have htsupp_sub : tsupport A ⊆ tsupport (ψ : _ → _) :=
    closure_minimal hsupp_sub (isClosed_tsupport _)
  have hcont : Continuous A := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ interior S.Ω
    · have hρ_at : ContinuousAt S.ρ x :=
        S.continuousOn_ρ.continuousAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x (interior_subset hx)).ne'
      have hmat : Continuous (fun y => Matrix.of fun a b => (ψ y).ofLp a * (ψ y).ofLp b) := by
        change Continuous (fun y (a b : Fin d) => (ψ y).ofLp a * (ψ y).ofLp b)
        rw [continuous_pi_iff]
        intro a
        rw [continuous_pi_iff]
        intro b
        exact ((EuclideanSpace.proj a).continuous.comp ψ.contDiff.continuous).mul
          ((EuclideanSpace.proj b).continuous.comp ψ.contDiff.continuous)
      exact (hρ_at.inv₀ hρ_ne).smul hmat.continuousAt
    · have hnot : x ∉ tsupport (ψ : _ → _) := fun h => hx (ψ.tsupport_subset h)
      have hU : (tsupport (ψ : _ → _))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have heq : A =ᶠ[𝓝 x] fun _ => (0 : Matrix (Fin d) (Fin d) ℝ) := by
        filter_upwards [hU] with y hy
        have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        ext a b
        simp [A, hψ0]
      exact continuousAt_const.congr heq.symm
  refine ⟨hcont,
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hsupp_sub,
    htsupp_sub.trans ψ.tsupport_subset⟩

/-- Quadratic form identity for the outer-product matrix `(S.ρ x)⁻¹ • (ψ x ⊗ ψ x)`. -/
private lemma inner_inv_rho_outer_self {d : ℕ} (S : SourceData d)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)))
    (x n : EuclideanSpace ℝ (Fin d)) :
    ⟪n, Matrix.toEuclideanLin
        ((S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) n⟫ =
      (S.ρ x)⁻¹ * ⟪ψ x, n⟫ ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Integral against `S.μ = (volume.restrict S.Ω).withDensity (ENNReal.ofReal ∘ S.ρ)`. -/
private lemma integral_μ_eq_setIntegral_rho_mul {d : ℕ} (S : SourceData d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂S.μ = ∫ x in S.Ω, S.ρ x * f x ∂volume := by
  change ∫ x, f x ∂((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) = _
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (S.ρ x)) (volume.restrict S.Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun S.measurableSet_Ω fun x hx => ?_
  rw [ENNReal.toReal_ofReal (S.pos_ρ x hx).le, smul_eq_mul]

/-- The function `x ↦ (S.ρ x)⁻¹ * vecDiv ψ x` belongs to `L²(S.μ)` and realizes
`v ↦ ∫_Ω v * vecDiv ψ dx` via the `L²(S.μ)` inner product. -/
private lemma exists_Lp_inner_eq_integral_mul_vecDiv {d : ℕ} (S : SourceData d)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    ∃ h : Lp ℝ 2 S.μ, ∀ v : Lp ℝ 2 S.μ,
      ⟪h, v⟫ = ∫ x in S.Ω, v x * vecDiv ψ x ∂volume := by
  let hfun : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (S.ρ x)⁻¹ * vecDiv ψ x
  have hsupp_sub : Function.support hfun ⊆ tsupport (ψ : _ → _) := by
    intro x hx
    by_contra hnot
    have h0 : vecDiv ψ x = 0 := vecDiv_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [hfun, h0])
  have hdiv_cont : Continuous (vecDiv (ψ : _ → _)) :=
    continuous_vecDiv (ψ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  have hcont : Continuous hfun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ interior S.Ω
    · have hρ_at : ContinuousAt S.ρ x :=
        S.continuousOn_ρ.continuousAt (Filter.mem_of_superset
          (isOpen_interior.mem_nhds hx) interior_subset)
      exact (hρ_at.inv₀ (S.pos_ρ x (interior_subset hx)).ne').mul hdiv_cont.continuousAt
    · have hnot : x ∉ tsupport (ψ : _ → _) := fun h => hx (ψ.tsupport_subset h)
      have hU : (tsupport (ψ : _ → _))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have heq : hfun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hU] with y hy
        simp [hfun, vecDiv_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr heq.symm
  have hcsupp : HasCompactSupport hfun :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hsupp_sub
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcsupp
  have hmem : MemLp hfun 2 S.μ :=
    MemLp.of_bound hcont.aestronglyMeasurable M (ae_of_all _ hM)
  refine ⟨hmem.toLp hfun, fun v => ?_⟩
  rw [L2.inner_def]
  have hae : ∀ᵐ x ∂S.μ, ⟪hmem.toLp hfun x, v x⟫ = hfun x * v x := by
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_μ_eq_setIntegral_rho_mul]
  refine setIntegral_congr_fun S.measurableSet_Ω fun x hx => ?_
  dsimp only [hfun]
  have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x hx).ne'
  field_simp [hρ_ne]

end Helpers

section PartA

/-- **Discrete lower bound (`eq:discrete-lower-bound`, `sections/fourestimates.tex:128`):**
for any discrete target `T`, balanced potential `w`, discrete vector `u`, and test field
`ψ ∈ 𝓓(Opens.interior S.Ω, ℝ^d)`,
`-2 ∫_Ω (I_N u) (∇ · ψ) dx - ∫_{int Ω} ρ⁻¹ (ψ ⊗ ψ) : d D²φ_N ≤ Q_N(u)`. -/
lemma discrete_lower_bound {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (u : WeightedVec T.m T.m_pos)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    -2 * (∫ x in S.Ω, cellReconstruction S T w hw u x * vecDiv ψ x ∂volume) -
      distHessianPairing (Opens.interior S.Ω) (discreteBrenierPotential T w)
        (discreteBrenierPotential_convexOn_interior S T w)
        (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) ≤
      graphEnergy S T w u := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b
  have hA := testFun_inv_rho_outer_props S ψ
  -- Step 1: Identify the integral `∫_Ω (I_N u) (∇ · ψ) dx` as a cell sum
  have hI_int : ∫ x in S.Ω, cellReconstruction S T w hw u x * vecDiv ψ x ∂volume =
      ∑ i : Fin T.n, u.toFun i * ∫ x in laguerreCell S.Ω T w i, vecDiv ψ x ∂volume := by
    have hae_sum : ∀ᵐ x ∂S.μ,
        cellReconstruction S T w hw u x =
          ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x := by
      have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin T.n)) (fun i : Fin T.n =>
        indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
          (measure_ne_top S.μ _) (u.toFun i))
      have h2 : ∀ i : Fin T.n, ∀ᵐ x ∂S.μ,
          (indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (measure_ne_top S.μ _) (u.toFun i)) x =
            (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x :=
        fun i => indicatorConstLp_coeFn
      have h2_all : ∀ᵐ x ∂S.μ, ∀ i : Fin T.n,
          (indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (measure_ne_top S.μ _) (u.toFun i)) x =
            (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x :=
        ae_all_iff.mpr h2
      filter_upwards [h1, h2_all] with x hx1 hx2
      change (∑ i : Fin T.n,
        indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
          (measure_ne_top S.μ _) (u.toFun i)) x = _
      rw [hx1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hx2 i
    have hae_vol := S.ae_μ_iff_ae_volume_Ω.mp hae_sum
    have hcongr : ∫ x in S.Ω, cellReconstruction S T w hw u x * vecDiv ψ x ∂volume =
        ∫ x in S.Ω, (∑ i : Fin T.n,
          (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x * vecDiv ψ x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hae_vol] with x hx
      rw [hx, Finset.sum_mul]
    rw [hcongr]
    have hdiv_cont : Continuous (vecDiv (ψ : _ → _)) :=
      continuous_vecDiv (ψ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    have hint_term : ∀ i : Fin T.n,
        IntegrableOn (fun x =>
          (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x * vecDiv ψ x) S.Ω volume := by
      intro i
      have h1 : (fun x => (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x *
          vecDiv ψ x) =
          (laguerreCell S.Ω T w i).indicator (fun x => u.toFun i * vecDiv ψ x) :=
        funext fun x => (Set.indicator_mul_left _ _ _).symm
      rw [h1]
      exact ((hdiv_cont.const_mul (u.toFun i)).continuousOn.integrableOn_compact
        S.isCompact_Ω).indicator (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
    rw [integral_finsetSum _ fun i _ => hint_term i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun x => (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x *
        vecDiv ψ x) =
        (laguerreCell S.Ω T w i).indicator (fun x => u.toFun i * vecDiv ψ x) :=
      funext fun x => (Set.indicator_mul_left _ _ _).symm
    have hsub : laguerreCell S.Ω T w i ⊆ S.Ω := fun _ hx => hx.1
    rw [h1, integral_indicator (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet,
      Measure.restrict_restrict (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet,
      Set.inter_eq_left.mpr hsub, integral_const_mul]
  -- Step 2: Fluxes `g i j` and the divergence summation identity
  let g : Fin T.n → Fin T.n → ℝ := fun i j =>
    ∫ x in laguerreFacet S.Ω T w i j, ⟪ψ x, facetNormal T i j⟫ ∂μH
  let I : Fin T.n → Fin T.n → ℝ := fun i j =>
    ∫ x in laguerreFacet S.Ω T w i j, (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2 ∂μH
  have hg_anti : ∀ i j, i ≠ j → g j i = -g i j := by
    intro i j hij
    dsimp only [g]
    rw [laguerreFacet, Set.inter_comm, facetNormal_symm T i j]
    simp_rw [inner_neg_right]
    rw [integral_neg]
    rfl
  have hflux_sum : (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      2 * (u.toFun j - u.toFun i) * g i j =
      -2 * ∫ x in S.Ω, cellReconstruction S T w hw u x * vecDiv ψ x ∂volume := by
    rw [hI_int]
    simp_rw [cell_divergence_eq_sum_facets S T w hw _ ψ]
    let term : Fin T.n → Fin T.n → ℝ := fun i j =>
      if i = j then 0 else u.toFun i * g i j
    let term2 : Fin T.n → Fin T.n → ℝ := fun i j =>
      if i = j then 0 else (u.toFun j - u.toFun i) * g i j
    have hL : (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        2 * (u.toFun j - u.toFun i) * g i j = ∑ i : Fin T.n, ∑ j : Fin T.n, term2 i j := by
      have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i, 2 * (u.toFun j - u.toFun i) * g i j =
          2 * ∑ j : Fin T.n, term2 i j := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [term2, ↓reduceIte, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [hij, ↓reduceIte]
        ring
      simp_rw [h2, ← Finset.mul_sum]
      ring
    have hR : ∑ i : Fin T.n, u.toFun i * ∑ j ∈ Finset.univ.erase i, g i j =
        ∑ i : Fin T.n, ∑ j : Fin T.n, term i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [term, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte]
    rw [hL, hR]
    have hsplit : ∑ i : Fin T.n, ∑ j : Fin T.n, term2 i j =
        (∑ i : Fin T.n, ∑ j : Fin T.n, (if i = j then 0 else u.toFun j * g i j)) -
        (∑ i : Fin T.n, ∑ j : Fin T.n, term i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [term, term2, hij]
      · simp only [term, term2, hij, ↓reduceIte]; ring
    have hswap : ∑ i : Fin T.n, ∑ j : Fin T.n, (if i = j then 0 else u.toFun j * g i j) =
        -(∑ i : Fin T.n, ∑ j : Fin T.n, term i j) := by
      calc
        ∑ i : Fin T.n, ∑ j : Fin T.n, (if i = j then 0 else u.toFun j * g i j)
          = ∑ j : Fin T.n, ∑ i : Fin T.n, (if i = j then 0 else u.toFun j * g i j) :=
            Finset.sum_comm
        _ = ∑ j : Fin T.n, ∑ i : Fin T.n, -(term j i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i = j
            · subst hij; simp [term]
            · have hji : j ≠ i := Ne.symm hij
              simp only [term, hij, hji, ↓reduceIte, hg_anti j i hji, mul_neg]
        _ = -(∑ j : Fin T.n, ∑ i : Fin T.n, term j i) := by
            simp [Finset.sum_neg_distrib]
    rw [hsplit, hswap]
    ring
  -- Step 3: Edgewise weighted Cauchy--Schwarz & square-completion inequality
  have hedge : ∀ i : Fin T.n, ∀ j ∈ Finset.univ.erase i,
      2 * (u.toFun j - u.toFun i) * g i j - ‖T.z j - T.z i‖ * I i j ≤
        transmissibility S T w i j * (u.toFun j - u.toFun i) ^ 2 := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hfac_fin : μH (laguerreFacet S.Ω T w i j) < ⊤ :=
      lt_of_le_of_lt (measure_mono (laguerreFacet_subset_frontier S T w hij))
        (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
          (convex_laguerreCell S.convex_Ω T w i) (nonempty_interior_laguerreCell S T w hw i)).1
    have : Fact (μH (laguerreFacet S.Ω T w i j) < ⊤) := ⟨hfac_fin⟩
    have hF_sub : laguerreFacet S.Ω T w i j ⊆ S.Ω := fun _ hx => hx.1.1
    have hF_meas : MeasurableSet (laguerreFacet S.Ω T w i j) :=
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet
    have hρ_int : IntegrableOn S.ρ (laguerreFacet S.Ω T w i j) μH :=
      Integrable.mono' (integrable_const S.rhoMax)
        ((S.continuousOn_ρ.mono hF_sub).aestronglyMeasurable hF_meas)
        ((ae_restrict_mem hF_meas).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (S.pos_ρ x (hF_sub hx))]
          exact S.le_rhoMax (hF_sub hx))
    obtain ⟨Mψ, hMψ⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    have hg_int : IntegrableOn (fun x => ⟪ψ x, facetNormal T i j⟫)
        (laguerreFacet S.Ω T w i j) μH :=
      Integrable.mono' (integrable_const Mψ)
        (continuous_inner.comp_aestronglyMeasurable
          (ψ.contDiff.continuous.aestronglyMeasurable.prodMk aestronglyMeasurable_const))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          calc
            |⟪ψ x, facetNormal T i j⟫| ≤ ‖ψ x‖ * ‖facetNormal T i j‖ := abs_real_inner_le_norm _ _
            _ = ‖ψ x‖ := by rw [norm_facetNormal T hij, mul_one]
            _ ≤ Mψ := hMψ x)
    have hI_int_fac : IntegrableOn (fun x => (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2)
        (laguerreFacet S.Ω T w i j) μH := by
      have hmeas : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2)
          (μH.restrict (laguerreFacet S.Ω T w i j)) := by
        have hcont_inv : ContinuousOn (fun x => (S.ρ x)⁻¹) (laguerreFacet S.Ω T w i j) :=
          (S.continuousOn_ρ.mono hF_sub).inv₀ fun x hx => (S.pos_ρ x (hF_sub hx)).ne'
        exact (hcont_inv.aestronglyMeasurable hF_meas).mul
          ((continuous_inner.comp (ψ.contDiff.continuous.prodMk continuous_const)).pow 2
            |>.aestronglyMeasurable)
      refine Integrable.mono' (integrable_const (S.rhoMin⁻¹ * Mψ ^ 2)) hmeas ?_
      filter_upwards [ae_restrict_mem hF_meas] with x hx
      have hnn : 0 ≤ (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (S.pos_ρ x (hF_sub hx)).le) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : (S.ρ x)⁻¹ ≤ S.rhoMin⁻¹ :=
        inv_anti₀ S.rhoMin_pos (S.rhoMin_le (hF_sub hx))
      have h2 : ⟪ψ x, facetNormal T i j⟫ ^ 2 ≤ Mψ ^ 2 := by
        have habs : |⟪ψ x, facetNormal T i j⟫| ≤ Mψ := by
          calc
            |⟪ψ x, facetNormal T i j⟫| ≤ ‖ψ x‖ * ‖facetNormal T i j‖ := abs_real_inner_le_norm _ _
            _ = ‖ψ x‖ := by rw [norm_facetNormal T hij, mul_one]
            _ ≤ Mψ := hMψ x
        rw [← sq_abs ⟪ψ x, facetNormal T i j⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
    have hI_nonneg : 0 ≤ I i j :=
      setIntegral_nonneg hF_meas fun x hx =>
        mul_nonneg (inv_nonneg.mpr (S.pos_ρ x (hF_sub hx)).le) (sq_nonneg _)
    -- Nonnegativity of `∫ (t * ρ - ⟪ψ, n⟫)² / ρ dμH` gives the quadratic discriminant
    have hquad : ∀ t : ℝ, 0 ≤ facetMass S T w i j * t ^ 2 - 2 * g i j * t + I i j := by
      intro t
      have hpt : 0 ≤ ∫ x in laguerreFacet S.Ω T w i j,
          (t ^ 2 * S.ρ x - 2 * t * ⟪ψ x, facetNormal T i j⟫ +
            (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2) ∂μH := by
        refine setIntegral_nonneg hF_meas fun x hx => ?_
        have hρ_pos : 0 < S.ρ x := S.pos_ρ x (hF_sub hx)
        have heq : t ^ 2 * S.ρ x - 2 * t * ⟪ψ x, facetNormal T i j⟫ +
            (S.ρ x)⁻¹ * ⟪ψ x, facetNormal T i j⟫ ^ 2 =
            (t * S.ρ x - ⟪ψ x, facetNormal T i j⟫) ^ 2 / S.ρ x := by
          field_simp [hρ_pos.ne']
          ring
        rw [heq]
        exact div_nonneg (sq_nonneg _) hρ_pos.le
      have hsub_int : IntegrableOn
          (fun x => t ^ 2 * S.ρ x - 2 * t * ⟪ψ x, facetNormal T i j⟫)
          (laguerreFacet S.Ω T w i j) μH :=
        (hρ_int.const_mul (t ^ 2)).sub (hg_int.const_mul (2 * t))
      rw [integral_add hsub_int hI_int_fac,
        integral_sub (hρ_int.const_mul (t ^ 2)) (hg_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hpt
      change 0 ≤ t ^ 2 * facetMass S T w i j - 2 * t * g i j + I i j at hpt
      linarith
    have hdisc := quad_discriminant (facetMass_nonneg S T w i j) hquad
    have hdist_pos : 0 < ‖T.z j - T.z i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (T.z_inj h.symm))
    have hτ_eq : transmissibility S T w i j = facetMass S T w i j / ‖T.z j - T.z i‖ := by
      simp [transmissibility, hij]
    rw [hτ_eq]
    by_cases hm0 : facetMass S T w i j = 0
    · rw [hm0, zero_div, zero_mul, hdisc.2 hm0, mul_zero, zero_sub]
      nlinarith [mul_nonneg hdist_pos.le hI_nonneg]
    · have hm_pos : 0 < facetMass S T w i j :=
        lt_of_le_of_ne (facetMass_nonneg S T w i j) (Ne.symm hm0)
      have hτ_pos : 0 < facetMass S T w i j / ‖T.z j - T.z i‖ := div_pos hm_pos hdist_pos
      have hcs : g i j ^ 2 / (facetMass S T w i j / ‖T.z j - T.z i‖) ≤
          ‖T.z j - T.z i‖ * I i j := by
        rw [div_le_iff₀ hτ_pos]
        have hmul : ‖T.z j - T.z i‖ * I i j * (facetMass S T w i j / ‖T.z j - T.z i‖) =
            facetMass S T w i j * I i j := by
          field_simp [hdist_pos.ne']
        rw [hmul]
        exact hdisc.1
      have hsq : 0 ≤ (facetMass S T w i j / ‖T.z j - T.z i‖) *
          ((u.toFun j - u.toFun i) - g i j / (facetMass S T w i j / ‖T.z j - T.z i‖)) ^ 2 :=
        mul_nonneg hτ_pos.le (sq_nonneg _)
      have hexp : (facetMass S T w i j / ‖T.z j - T.z i‖) *
          ((u.toFun j - u.toFun i) - g i j / (facetMass S T w i j / ‖T.z j - T.z i‖)) ^ 2 =
          (facetMass S T w i j / ‖T.z j - T.z i‖) * (u.toFun j - u.toFun i) ^ 2 -
          2 * (u.toFun j - u.toFun i) * g i j +
          g i j ^ 2 / (facetMass S T w i j / ‖T.z j - T.z i‖) := by
        field_simp [hτ_pos.ne']
        ring
      linarith
  -- Step 4: Sum over all ordered pairs `(i, j)` with `j ≠ i`
  have hhess : distHessianPairing (Opens.interior S.Ω) (discreteBrenierPotential T w)
      (discreteBrenierPotential_convexOn_interior S T w) A =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i, ‖T.z j - T.z i‖ * I i j := by
    rw [distHessianPairing_discrete S T w hw A hA.1 hA.2.1 hA.2.2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine setIntegral_congr_fun
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet fun x _ => ?_
    exact inner_inv_rho_outer_self S ψ x (facetNormal T i j)
  have hQ_eq : graphEnergy S T w u =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        transmissibility S T w i j * (u.toFun j - u.toFun i) ^ 2 := by
    rw [graphEnergy_eq_half_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), transmissibility_self, zero_mul, zero_add]
  have hsum_le :
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        (2 * (u.toFun j - u.toFun i) * g i j - ‖T.z j - T.z i‖ * I i j) ≤
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        transmissibility S T w i j * (u.toFun j - u.toFun i) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hedge i j hj
  have hsplit_lhs :
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        (2 * (u.toFun j - u.toFun i) * g i j - ‖T.z j - T.z i‖ * I i j) =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        2 * (u.toFun j - u.toFun i) * g i j -
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ * I i j := by
    simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hsplit_lhs, hflux_sum, ← hhess, ← hQ_eq] at hsum_le
  exact hsum_le

/-- **Part (a) of Lemma 3.3 (`lem:lower-bound` (a), `sections/fourestimates.tex:118-119`):**
under `(H1)` and `(H2)`, without regularity `(R)`, weak convergence `I_k u_k ⇀ u` in `L²(μ)`
implies `Q̃(u) ≤ liminf_k Q_k(u_k)` in `ℝ≥0∞`. -/
theorem lem_lower_bound_a {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    (u_disc : ∀ k, WeightedVec (T k).m (T k).m_pos)
    (u : Lp ℝ 2 S.μ)
    (hweak : Tendsto
      (fun k => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T k) (w k) (hw k) (u_disc k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) u))) :
    dualLowerForm S φ (hφ.convexOn_interior hY hν) u ≤
      liminf (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (u_disc k))) atTop := by
  unfold dualLowerForm
  refine iSup_le fun ψ => ?_
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b
  have hA := testFun_inv_rho_outer_props S ψ
  -- Linear term converges via weak convergence in `L²(S.μ)`
  obtain ⟨hψ, hhψ⟩ := exists_Lp_inner_eq_integral_mul_vecDiv S ψ
  have hlin_tend : Tendsto
      (fun k => ∫ x in S.Ω, cellReconstruction S (T k) (w k) (hw k) (u_disc k) x *
        vecDiv ψ x ∂volume)
      atTop (𝓝 (∫ x in S.Ω, u x * vecDiv ψ x ∂volume)) := by
    have h1 := (tendsto_weakSpace_iff_inner.mp hweak) hψ
    simpa only [hhψ] using h1
  -- Quadratic term converges via weak-$*$ Hessian convergence `D²φ_k ⇀* D²φ`
  have hquad_tend : Tendsto
      (fun k => distHessianPairing (Opens.interior S.Ω)
        (discreteBrenierPotential (T k) (w k))
        (discreteBrenierPotential_convexOn_interior S (T k) (w k)) A)
      atTop
      (𝓝 (distHessianPairing (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) A)) :=
    tendsto_distHessianPairing_discrete S hY T w hw hν hH2 hφ hA.1 hA.2.1 hA.2.2
  have hlhs_tend : Tendsto
      (fun k => ENNReal.ofReal
        (-2 * (∫ x in S.Ω, cellReconstruction S (T k) (w k) (hw k) (u_disc k) x *
            vecDiv ψ x ∂volume) -
          distHessianPairing (Opens.interior S.Ω)
            (discreteBrenierPotential (T k) (w k))
            (discreteBrenierPotential_convexOn_interior S (T k) (w k)) A))
      atTop
      (𝓝 (ENNReal.ofReal
        (-2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
          distHessianPairing (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) A))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hlin_tend.const_mul (-2 : ℝ)).sub hquad_tend)
  rw [← hlhs_tend.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun k => ?_)
  exact ENNReal.ofReal_le_ofReal (discrete_lower_bound S (T k) (w k) (hw k) (u_disc k) ψ)

end PartA

section PartB

/-- Under `(R)`, `distSecondDerivMeasure` on `int Ω` is the absolutely continuous measure with
density `x ↦ ⟪v, H(x) v⟫`. -/
private lemma distSecondDerivMeasure_eq_withDensity_of_regular {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (v : EuclideanSpace ℝ (Fin d)) :
    distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv v =
      (volume.restrict (interior S.Ω)).withDensity
        (fun x => ENNReal.ofReal ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) := by
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
  have hmeas_q : Measurable (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) := by
    have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
        fun x => ∑ a : Fin d, ∑ b : Fin d,
          v.ofLp a * hessianMatrix φ x a b * v.ofLp b := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfun]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    exact (measurable_const.mul
      ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) a b)).mul measurable_const
  have hae_bounds : ∀ᵐ x ∂volume.restrict (interior S.Ω),
      0 ≤ ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∧
      ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ≤ Lam * ‖v‖ ^ 2 := by
    filter_upwards [hreg.2.2.1] with x hx
    have hinner_eq : ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ =
        v.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ v.ofLp) := by
      simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    have hlo : (hessianMatrix φ x - lam • 1).PosSemidef := hx.2.1
    have hhi : (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - hessianMatrix φ x).PosSemidef := hx.2.2
    have h1 := hlo.dotProduct_mulVec_nonneg v.ofLp
    have h2 := hhi.dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq, ← hinner_eq] at h1 h2
    exact ⟨by nlinarith [hR.lam_pos, sq_nonneg ‖v‖], by linarith⟩
  symm
  refine distSecondDerivMeasure_unique (Opens.interior S.Ω) φ hφ_conv v _ ?_ ?_ ?_
  · simp only [Opens.coe_interior]
    rw [withDensity_apply _ isOpen_interior.measurableSet.compl,
      Measure.restrict_restrict isOpen_interior.measurableSet.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  · intro K hK _
    rw [withDensity_apply _ hK.measurableSet]
    calc
      ∫⁻ x in K, ENNReal.ofReal ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫
          ∂volume.restrict (interior S.Ω)
        ≤ ∫⁻ _ in K, ENNReal.ofReal (Lam * ‖v‖ ^ 2) ∂volume.restrict (interior S.Ω) := by
          refine lintegral_mono_ae ?_
          have hae_K : ∀ᵐ x ∂(volume.restrict (interior S.Ω)).restrict K,
              ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ≤ Lam * ‖v‖ ^ 2 :=
            ae_restrict_of_ae (hae_bounds.mono fun _ h => h.2)
          exact hae_K.mono fun _ hx => ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (Lam * ‖v‖ ^ 2) * (volume.restrict (interior S.Ω)) K :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK.measure_lt_top)
  · intro χ
    have hmeas_enn : Measurable
        (fun x => ENNReal.ofReal ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) :=
      ENNReal.continuous_ofReal.measurable.comp hmeas_q
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_enn
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hreg.2.2.2 v χ]
    refine integral_congr_ae ?_
    filter_upwards [hae_bounds] with x hx
    rw [ENNReal.toReal_ofReal hx.1, smul_eq_mul, mul_comm]

/-- Under `(R)`, `distHessianPairing` applied to `(S.ρ)⁻¹ • (ψ ⊗ ψ)` equals the weighted
quadratic integral `∫_Ω (S.ρ x)⁻¹ * ⟪ψ x, H(x) (ψ x)⟫ dx`. -/
private lemma distHessianPairing_outer_eq_integral {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    distHessianPairing (Opens.interior S.Ω) φ hφ_conv
        (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) =
      ∫ x in S.Ω, (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume := by
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  have hA := testFun_inv_rho_outer_props S ψ
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b
  have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
  have hterm : ∀ (v : EuclideanSpace ℝ (Fin d)) (a b : Fin d),
      IntegrableOn (fun x => A x a b * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (interior S.Ω) volume ∧
      ∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv v) =
        ∫ x in interior S.Ω, A x a b * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫
          ∂volume := by
    intro v a b
    have hmeas_q : Measurable (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) := by
      have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
          fun x => ∑ p : Fin d, ∑ q : Fin d,
            v.ofLp p * hessianMatrix φ x p q * v.ofLp q := by
        ext x
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hfun]
      refine Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ => ?_
      exact (measurable_const.mul
        ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) p q)).mul measurable_const
    have hae_q : ∀ᵐ x ∂volume.restrict (interior S.Ω),
        0 ≤ ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∧
        ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ≤ Lam * ‖v‖ ^ 2 := by
      filter_upwards [hreg.2.2.1] with x hx
      have hinner_eq : ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ =
          v.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ v.ofLp) := by
        simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]
      have h1 := hx.2.1.dotProduct_mulVec_nonneg v.ofLp
      have h2 := hx.2.2.dotProduct_mulVec_nonneg v.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq, ← hinner_eq] at h1 h2
      exact ⟨by nlinarith [hR.lam_pos, sq_nonneg ‖v‖], by linarith⟩
    have hAab_cont : Continuous (fun x => A x a b) :=
      ((continuous_apply b).comp ((continuous_apply a).comp hA.1))
    obtain ⟨MA, hMA⟩ := hAab_cont.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hA.2.1 fun x hx =>
        subset_tsupport A fun hA0 => hx (by simp [hA0]))
    have : Fact (volume (interior S.Ω) < ⊤) :=
      ⟨lt_of_le_of_lt (measure_mono interior_subset) S.volume_Ω_ne_top.lt_top⟩
    have hint : IntegrableOn (fun x => A x a b * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (interior S.Ω) volume := by
      refine Integrable.mono' (integrable_const (MA * (Lam * ‖v‖ ^ 2)))
        (hAab_cont.aestronglyMeasurable.mul hmeas_q.aestronglyMeasurable) ?_
      filter_upwards [hae_q] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMA x) hx.2 hx.1
        ((norm_nonneg (A 0 a b)).trans (hMA 0))
    refine ⟨hint, ?_⟩
    have hmeas_enn : Measurable
        (fun x => ENNReal.ofReal ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) :=
      ENNReal.continuous_ofReal.measurable.comp hmeas_q
    rw [distSecondDerivMeasure_eq_withDensity_of_regular S hφ_cont hφ_conv hR v,
      integral_withDensity_eq_integral_toReal_smul hmeas_enn
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hae_q] with x hx
    rw [ENNReal.toReal_ofReal hx.1, smul_eq_mul, mul_comm]
  unfold distHessianPairing
  have hsum_eq :
      ∑ a : Fin d, ∑ b : Fin d,
        ((∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
            (EuclideanSpace.single a 1 + EuclideanSpace.single b 1))) -
         (∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
            (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)))) =
      ∑ a : Fin d, ∑ b : Fin d,
        ∫ x in interior S.Ω,
          (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(hterm _ a b).2, (hterm _ a b).2, ← integral_sub (hterm _ a b).1 (hterm _ a b).1]
  change (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
      ((∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
          (EuclideanSpace.single a 1 + EuclideanSpace.single b 1))) -
       (∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
          (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)))) = _
  rw [hsum_eq]
  have hint_diff : ∀ a b : Fin d, IntegrableOn (fun x =>
      A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
      A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) (interior S.Ω) volume :=
    fun a b => (hterm _ a b).1.sub (hterm _ a b).1
  have hinner_sum : ∀ a : Fin d,
      ∑ b : Fin d, ∫ x in interior S.Ω,
        (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
         A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume =
      ∫ x in interior S.Ω, ∑ b : Fin d,
        (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
         A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume := fun a =>
    (integral_finsetSum _ fun b _ => hint_diff a b).symm
  simp_rw [hinner_sum]
  rw [← integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => hint_diff a b]
  rw [← integral_const_mul, ← S.volume_restrict_interior_eq]
  refine integral_congr_ae ?_
  filter_upwards [hreg.2.2.1] with x hx
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hx.1
  have hpol_pt : ∀ a b : Fin d,
      (1 / 4 : ℝ) *
        (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
         ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
        hessianMatrix φ x a b := by
    intro a b
    have h4 :
        (1 / 4 : ℝ) *
          (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
          ⟪EuclideanSpace.single a (1 : ℝ),
            Matrix.toEuclideanLin (hessianMatrix φ x) (EuclideanSpace.single b 1)⟫ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (Matrix.toEuclideanLin (hessianMatrix φ x)
          (EuclideanSpace.single a (1 : ℝ))) (EuclideanSpace.single b 1),
        hsym (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)]
      ring
    rw [h4, EuclideanSpace.inner_single_left, toEuclideanLin_ofLp]
    simp [EuclideanSpace.single]
  rw [Finset.mul_sum]
  have hlhs : ∑ a : Fin d, (1 / 4 : ℝ) * ∑ b : Fin d,
      (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
       A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
      ∑ a : Fin d, ∑ b : Fin d, A x a b * hessianMatrix φ x a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_sub, ← mul_left_comm, hpol_pt a b]
  rw [hlhs]
  simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Canonical inclusion of `𝓓(Opens.interior S.Ω, ℝ^d)` into `Lp (ℝ^d) 2 (volume.restrict S.Ω)`. -/
private noncomputable def testFunToLp {d : ℕ} (S : SourceData d)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω) :=
  have hmem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict S.Ω) := by
    rw [← S.volume_restrict_interior_eq]
    exact testFunction_memLp_restrict (Opens.interior S.Ω) ψ
  hmem.toLp ψ

private lemma testFunToLp_coeFn {d : ℕ} (S : SourceData d)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    (testFunToLp S ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict S.Ω] ψ := by
  unfold testFunToLp
  exact MemLp.coeFn_toLp _

private lemma testFunToLp_add {d : ℕ} (S : SourceData d)
    (ψ₁ ψ₂ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    testFunToLp S (ψ₁ + ψ₂) = testFunToLp S ψ₁ + testFunToLp S ψ₂ := by
  apply Lp.ext
  filter_upwards [testFunToLp_coeFn S (ψ₁ + ψ₂), Lp.coeFn_add (testFunToLp S ψ₁) (testFunToLp S ψ₂),
    testFunToLp_coeFn S ψ₁, testFunToLp_coeFn S ψ₂] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  rfl

private lemma testFunToLp_smul {d : ℕ} (S : SourceData d) (c : ℝ)
    (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    testFunToLp S (c • ψ) = c • testFunToLp S ψ := by
  apply Lp.ext
  filter_upwards [testFunToLp_coeFn S (c • ψ), Lp.coeFn_smul c (testFunToLp S ψ),
    testFunToLp_coeFn S ψ] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  rfl

/-- Compact exhaustion approximation in `Lp (ℝ^d) 2 (volume.restrict S.Ω)`: every `f` is
approximated by `K.indicator f` for some compact `K ⊆ interior S.Ω`. -/
private lemma exists_compact_indicator_Lp_approx {d : ℕ} [NeZero d] (S : SourceData d)
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin d))) (_ : IsCompact K) (_ : K ⊆ interior S.Ω)
      (hfK : MemLp (K.indicator f) 2 (volume.restrict S.Ω)),
      MemLp (K.indicator f) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ‖hfK.toLp (K.indicator f) - f‖ < ε := by
  have hcompl_ne : ((interior S.Ω)ᶜ : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let p : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    refine ⟨p, fun hp => ?_⟩
    have hp_norm : ‖p‖ ≤ R := mem_closedBall_zero_iff.mp (hR (interior_subset hp))
    have hnorm_p : ‖p‖ = max R 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max R 0 + 1)]
    linarith [le_max_left R 0]
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    { x ∈ S.Ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist x (interior S.Ω)ᶜ }
  have hK_closed : ∀ n, IsClosed (K n) := fun n =>
    S.isCompact_Ω.isClosed.inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt (interior S.Ω)ᶜ))
  have hK_comp : ∀ n, IsCompact (K n) := fun n =>
    S.isCompact_Ω.of_isClosed_subset (hK_closed n) fun _ hx => hx.1
  have hK_sub : ∀ n, K n ⊆ interior S.Ω := by
    intro n x hx
    by_contra hnot
    have h0 : Metric.infDist x (interior S.Ω)ᶜ = 0 := Metric.infDist_zero_of_mem hnot
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hx.2]
  have hK_tend : Tendsto
      (fun n => ∫ x in interior S.Ω, ‖f x - (K n).indicator f x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have hf_mem : MemLp (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (interior S.Ω)) := by
      rw [S.volume_restrict_interior_eq]
      exact Lp.memLp f
    have hbound_int : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (interior S.Ω)) :=
      hf_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
        (ae_of_all _ fun x => by simp)
    have hzero : ∫ _ in interior S.Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) ?_ hbound_int ?_ ?_
    · intro n
      have hind_meas : AEStronglyMeasurable ((K n).indicator f) (volume.restrict (interior S.Ω)) :=
        hf_mem.aestronglyMeasurable.indicator (hK_closed n).measurableSet
      exact ((hf_mem.aestronglyMeasurable.sub hind_meas).norm).pow 2
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have hpos : 0 < Metric.infDist x (interior S.Ω)ᶜ := by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        refine hr_pos.trans_le ((Metric.le_infDist hcompl_ne).mpr fun y hy => ?_)
        by_contra hlt
        push Not at hlt
        exact hy (hr_sub (by rwa [Metric.mem_ball, dist_comm]))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hxK : x ∈ K n := by
        refine ⟨interior_subset hx, ?_⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact hle.trans hN.le
      simp [Set.indicator_of_mem hxK]
  rw [Metric.tendsto_atTop] at hK_tend
  obtain ⟨N, hN⟩ := hK_tend (ε ^ 2) (by positivity)
  have hN_sq : ∫ x in interior S.Ω, ‖f x - (K N).indicator f x‖ ^ 2 ∂volume < ε ^ 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h
  have hfN_mem : MemLp ((K N).indicator f) 2 (volume.restrict S.Ω) :=
    (Lp.memLp f).indicator (hK_closed N).measurableSet.nullMeasurableSet
  have hfN_vol : MemLp ((K N).indicator f) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hK_sub_Ω : K N ⊆ S.Ω := fun _ hx => hx.1
    exact (memLp_indicator_iff_restrict (hK_closed N).measurableSet.nullMeasurableSet).mpr
      ((Lp.memLp f).mono_measure (Measure.restrict_mono hK_sub_Ω le_rfl))
  refine ⟨K N, hK_comp N, hK_sub N, hfN_mem, hfN_vol, ?_⟩
  have hsq : ‖hfN_mem.toLp ((K N).indicator f) - f‖ ^ 2 =
      ∫ x in interior S.Ω, ‖f x - (K N).indicator f x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x in S.Ω, ⟪(hfN_mem.toLp ((K N).indicator f) - f) x,
        (hfN_mem.toLp ((K N).indicator f) - f) x⟫ ∂volume =
        ∫ x in S.Ω, ‖f x - (K N).indicator f x‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hfN_mem.toLp ((K N).indicator f)) f,
        hfN_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, real_inner_self_eq_norm_sq, norm_sub_rev]
    rw [hcongr]
    exact congrArg (fun m => ∫ x, ‖f x - (K N).indicator f x‖ ^ 2 ∂m)
      S.volume_restrict_interior_eq.symm
  nlinarith [norm_nonneg (hfN_mem.toLp ((K N).indicator f) - f)]

/-- Density of `𝓓(Opens.interior S.Ω, ℝ^d)` in `Lp (ℝ^d) 2 (volume.restrict S.Ω)` (pure Mathlib,
zero external axioms). -/
private lemma dense_testFun_Lp_volume {d : ℕ} [NeZero d] (S : SourceData d)
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)), ‖testFunToLp S ψ - f‖ < ε := by
  -- Step 1: Compact exhaustion `K ⊆ interior S.Ω` with `‖K.indicator f - f‖_{L²} < ε / 3`
  obtain ⟨KN, hKN_comp, hKN_sub, hfN_mem, hfN_vol, hfN_norm⟩ :=
    exists_compact_indicator_Lp_approx S f (by positivity : 0 < ε / 3)
  -- Step 2: Smooth cutoff `η ∈ 𝓓(Opens.interior S.Ω, ℝ)` with `0 ≤ η ≤ 1`, `η = 1` on `KN`
  obtain ⟨η, hη_bounds, hη_one⟩ :=
    exists_testFun_eq_one_on_compact (Opens.interior S.Ω) hKN_comp hKN_sub
  -- Step 3: Approximate `KN.indicator f` on all of `ℝ^d` by compactly supported continuous `g`
  obtain ⟨g, _, hg_dist, hg_cont, _⟩ :=
    hfN_vol.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε / 3)).ne'
  -- Multiply by `η`: pointwise error does not increase!
  let ηg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => η x • g x
  have hηg_cont : Continuous ηg := η.contDiff.continuous.smul hg_cont
  have hηg_supp : HasCompactSupport ηg := η.hasCompactSupport.smul_right
  have hηg_tsupp : tsupport ηg ⊆ interior S.Ω :=
    (tsupport_smul_subset_left (η : _ → ℝ) g).trans η.tsupport_subset
  have hηg_mem : MemLp ηg 2 (volume.restrict S.Ω) := by
    obtain ⟨M, hM⟩ := hηg_cont.bounded_above_of_compact_support hηg_supp
    have : Fact (volume S.Ω < ⊤) := ⟨S.volume_Ω_ne_top.lt_top⟩
    exact MemLp.of_bound hηg_cont.aestronglyMeasurable M (ae_of_all _ hM)
  have hηg_dist : ‖hηg_mem.toLp ηg - hfN_mem.toLp (KN.indicator f)‖ ≤ ε / 3 := by
    have hpt : ∀ x, ‖ηg x - KN.indicator f x‖ ≤ ‖KN.indicator f x - g x‖ := by
      intro x
      by_cases hx : x ∈ KN
      · rw [Set.indicator_of_mem hx, norm_sub_rev]
        simp [ηg, hη_one x hx]
      · rw [Set.indicator_of_notMem hx, sub_zero, zero_sub, norm_neg]
        dsimp only [ηg]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_bounds x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_bounds x).2
    have hnorm : ‖hηg_mem.toLp ηg - hfN_mem.toLp (KN.indicator f)‖ =
        (eLpNorm (fun x => ηg x - KN.indicator f x) 2 (volume.restrict S.Ω)).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hηg_mem.toLp ηg) (hfN_mem.toLp (KN.indicator f)),
        hηg_mem.coeFn_toLp, hfN_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hnorm]
    have hle1 : eLpNorm (fun x => ηg x - KN.indicator f x) 2 (volume.restrict S.Ω) ≤
        eLpNorm (KN.indicator f - g) 2 volume :=
      (eLpNorm_mono_ae (hηg_mem.aestronglyMeasurable.sub hfN_mem.aestronglyMeasurable)
        (ae_of_all _ hpt)).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hle2 : eLpNorm (fun x => ηg x - KN.indicator f x) 2 (volume.restrict S.Ω) ≤
        ENNReal.ofReal (ε / 3) := hle1.trans hg_dist
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  -- Step 4: Approximate each coordinate of `ηg` uniformly by `χ_a ∈ 𝓓(Opens.interior S.Ω, ℝ)`
  have hcoord : ∀ a : Fin d, ∃ χ : 𝓓(Opens.interior S.Ω, ℝ),
      ∀ x, |χ x - (ηg x).ofLp a| ≤
        ε / (6 * (d : ℝ) * (Real.sqrt (volume S.Ω).toReal + 1)) := by
    intro a
    let fa : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (ηg x).ofLp a
    have hfa_cont : Continuous fa := (EuclideanSpace.proj a).continuous.comp hηg_cont
    have hfa_supp : HasCompactSupport fa :=
      HasCompactSupport.of_support_subset_isCompact hηg_supp fun x hx => by
        apply subset_tsupport ηg
        intro h0
        exact hx (by simp [fa, h0])
    have hfa_sub : tsupport fa ⊆ interior S.Ω :=
      (closure_minimal (fun x hx => by
        apply subset_tsupport ηg
        intro h0
        exact hx (by simp [fa, h0])) (isClosed_tsupport ηg)).trans hηg_tsupp
    obtain ⟨_, _, _, _, happrox⟩ :=
      exists_testFun_approx_of_continuous (Opens.interior S.Ω) hfa_cont hfa_supp hfa_sub
    have hδ : 0 < ε / (6 * (d : ℝ) * (Real.sqrt (volume S.Ω).toReal + 1)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
      positivity
    obtain ⟨χ, _, hχ⟩ := happrox _ hδ
    exact ⟨χ, hχ⟩
  choose χ hχ using hcoord
  let ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x => ∑ a : Fin d, χ a x • EuclideanSpace.single a (1 : ℝ)
      contDiff' := ContDiff.sum fun a _ => (χ a).contDiff.smul contDiff_const
      hasCompactSupport' := by
        have hcomp : IsCompact (⋃ a : Fin d, tsupport (χ a : _ → ℝ)) :=
          isCompact_iUnion fun a => (χ a).hasCompactSupport
        refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
        by_contra hnot
        apply hx
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 : χ a x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hnot (mem_iUnion.mpr ⟨a, h⟩)
        simp [h0]
      tsupport_subset' := by
        have hcl : IsClosed (⋃ a : Fin d, tsupport (χ a : _ → ℝ)) :=
          isClosed_iUnion_of_finite fun a => isClosed_tsupport _
        refine (closure_minimal (fun x hx => ?_) hcl).trans
          (iUnion_subset fun a => (χ a).tsupport_subset)
        by_contra hnot
        apply hx
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 : χ a x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hnot (mem_iUnion.mpr ⟨a, h⟩)
        simp [h0] }
  set δ := ε / (6 * (d : ℝ) * (Real.sqrt (volume S.Ω).toReal + 1))
  have hδ_pos : 0 < δ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    positivity
  have hψ_pt : ∀ x, ‖ψ x - ηg x‖ ≤ (d : ℝ) * δ := by
    intro x
    have hηg_exp : ηg x = ∑ a : Fin d, (ηg x).ofLp a • EuclideanSpace.single a (1 : ℝ) := by
      ext b
      simp [EuclideanSpace.single, Pi.single_apply]
    have hdiff : ψ x - ηg x =
        ∑ a : Fin d, (χ a x - (ηg x).ofLp a) • EuclideanSpace.single a (1 : ℝ) := by
      change (∑ a : Fin d, χ a x • EuclideanSpace.single a (1 : ℝ)) - ηg x = _
      conv_lhs => rw [hηg_exp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => (sub_smul _ _ _).symm
    rw [hdiff]
    calc
      ‖∑ a : Fin d, (χ a x - (ηg x).ofLp a) • EuclideanSpace.single a (1 : ℝ)‖
        ≤ ∑ a : Fin d, ‖(χ a x - (ηg x).ofLp a) • EuclideanSpace.single a (1 : ℝ)‖ :=
          norm_sum_le _ _
      _ = ∑ a : Fin d, |χ a x - (ηg x).ofLp a| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      _ ≤ ∑ _a : Fin d, δ := Finset.sum_le_sum fun a _ => hχ a x
      _ = (d : ℝ) * δ := by simp
  have hψ_dist : ‖testFunToLp S ψ - hηg_mem.toLp ηg‖ < ε / 3 := by
    have hsq : ‖testFunToLp S ψ - hηg_mem.toLp ηg‖ ^ 2 ≤
        ((d : ℝ) * δ) ^ 2 * (volume S.Ω).toReal := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ x in S.Ω, ⟪(testFunToLp S ψ - hηg_mem.toLp ηg) x,
          (testFunToLp S ψ - hηg_mem.toLp ηg) x⟫ ∂volume =
          ∫ x in S.Ω, ‖ψ x - ηg x‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (testFunToLp S ψ) (hηg_mem.toLp ηg),
          testFunToLp_coeFn S ψ, hηg_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
      rw [hcongr]
      have : Fact (volume S.Ω < ⊤) := ⟨S.volume_Ω_ne_top.lt_top⟩
      have hint_sq : IntegrableOn (fun x => ‖ψ x - ηg x‖ ^ 2) S.Ω volume :=
        ((ψ.contDiff.continuous.sub hηg_cont).norm.pow 2).continuousOn.integrableOn_compact
          S.isCompact_Ω
      have hle := integral_mono_ae hint_sq (integrable_const (((d : ℝ) * δ) ^ 2))
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hψ_pt x) 2)
      refine hle.trans_eq ?_
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    have hbound : (d : ℝ) * δ * Real.sqrt (volume S.Ω).toReal < ε / 3 := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hs_pos : 0 < Real.sqrt (volume S.Ω).toReal + 1 := by positivity
      have hsimp : (d : ℝ) * δ * Real.sqrt (volume S.Ω).toReal =
          (ε / 6) * (Real.sqrt (volume S.Ω).toReal / (Real.sqrt (volume S.Ω).toReal + 1)) := by
        dsimp only [δ]
        field_simp [hd_ne, hs_pos.ne']
      rw [hsimp]
      have hfrac : Real.sqrt (volume S.Ω).toReal / (Real.sqrt (volume S.Ω).toReal + 1) < 1 := by
        rw [div_lt_one hs_pos]
        linarith
      nlinarith
    have hle_rt : ‖testFunToLp S ψ - hηg_mem.toLp ηg‖ ≤
        (d : ℝ) * δ * Real.sqrt (volume S.Ω).toReal := by
      have hr : ((d : ℝ) * δ * Real.sqrt (volume S.Ω).toReal) ^ 2 =
          ((d : ℝ) * δ) ^ 2 * (volume S.Ω).toReal := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      nlinarith [norm_nonneg (testFunToLp S ψ - hηg_mem.toLp ηg),
        mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hδ_pos.le)
          (Real.sqrt_nonneg (volume S.Ω).toReal)]
    exact hle_rt.trans_lt hbound
  refine ⟨ψ, ?_⟩
  calc
    ‖testFunToLp S ψ - f‖
      = ‖(testFunToLp S ψ - hηg_mem.toLp ηg) +
          (hηg_mem.toLp ηg - hfN_mem.toLp (KN.indicator f)) +
          (hfN_mem.toLp (KN.indicator f) - f)‖ := by abel_nf
    _ ≤ ‖testFunToLp S ψ - hηg_mem.toLp ηg‖ +
        ‖hηg_mem.toLp ηg - hfN_mem.toLp (KN.indicator f)‖ +
        ‖hfN_mem.toLp (KN.indicator f) - f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Part (b) of Lemma 3.3 (`lem:lower-bound` (b), `sections/fourestimates.tex:120,149-176`):**
under `(R)` (`RegularTransportBounds S.Ω φ lam Lam`), `dualLowerForm` equals
`(regularQuadraticForm).toENNReal` on all of `L²(S.μ)`. -/
theorem lem_lower_bound_b {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (u : Lp ℝ 2 S.μ) :
    dualLowerForm S φ hφ_conv u =
      (regularQuadraticForm S hφ_cont hR).toENNReal u := by
  classical
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
  have hae_H : ∀ᵐ x ∂volume.restrict S.Ω,
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have := hreg.2.2.1
    rwa [S.volume_restrict_interior_eq] at this
  have hH_psd : ∀ᵐ x ∂volume.restrict S.Ω, (hessianMatrix φ x).PosSemidef := by
    filter_upwards [hae_H] with x hx
    have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hx.2.1
    have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosSemidef.one hR.lam_pos.le
    simpa [sub_add_cancel] using h1.add h2
  -- Weighted bilinear form `Bstar ϕ ψ = ∫_Ω (S.ρ x)⁻¹ * ⟪ϕ x, H(x) (ψ x)⟫ dx`
  let E := Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)
  let Bstar : E → E → ℝ := fun ϕ ψ =>
    ∫ x in S.Ω, (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume
  have hBstar_int : ∀ ϕ ψ : E, Integrable
      (fun x => (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫)
      (volume.restrict S.Ω) := by
    intro ϕ ψ
    have hHψ_meas : AEStronglyMeasurable
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)) (volume.restrict S.Ω) := by
      have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)) =
          fun x => ∑ a : Fin d, (∑ b : Fin d, hessianMatrix φ x a b * (ψ x).ofLp b) •
            EuclideanSpace.single a (1 : ℝ) := by
        ext x a
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          Pi.single_apply]
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => ?_
      have ha : AEStronglyMeasurable
          (fun x => ∑ b : Fin d, hessianMatrix φ x a b * (ψ x).ofLp b) (volume.restrict S.Ω) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ =>
          ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) a b).aestronglyMeasurable.mul
            ((EuclideanSpace.proj b).continuous.comp_aestronglyMeasurable
              (Lp.memLp ψ).aestronglyMeasurable)
      exact ha.smul aestronglyMeasurable_const
    have hinv_meas : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹) (volume.restrict S.Ω) :=
      (S.continuousOn_ρ.inv₀ fun x hx => (S.pos_ρ x hx).ne').aestronglyMeasurable S.measurableSet_Ω
    have hmeas : AEStronglyMeasurable
        (fun x => (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫)
        (volume.restrict S.Ω) :=
      hinv_meas.mul (continuous_inner.comp_aestronglyMeasurable
        ((Lp.memLp ϕ).aestronglyMeasurable.prodMk hHψ_meas))
    refine Integrable.mono'
      (((Lp.memLp ϕ).norm.integrable_mul (Lp.memLp ψ).norm).const_mul (S.rhoMin⁻¹ * Lam)) hmeas ?_
    filter_upwards [ae_restrict_mem S.measurableSet_Ω, hae_H, hH_psd] with x hx hH hpsd
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (S.pos_ρ x hx))]
    have hinv : (S.ρ x)⁻¹ ≤ S.rhoMin⁻¹ := inv_anti₀ S.rhoMin_pos (S.rhoMin_le hx)
    have hnorm : ‖Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)‖ ≤ Lam * ‖ψ x‖ :=
      norm_toEuclideanLin_le_of_loewner hLam_pos.le hH.1 hpsd hH.2.2 (ψ x)
    calc
      (S.ρ x)⁻¹ * |⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫|
        ≤ S.rhoMin⁻¹ * (‖ϕ x‖ * (Lam * ‖ψ x‖)) :=
          mul_le_mul hinv
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
            (abs_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
      _ = S.rhoMin⁻¹ * Lam * (‖ϕ x‖ * ‖ψ x‖) := by ring
  have hBstar_symm : ∀ ϕ ψ : E, Bstar ϕ ψ = Bstar ψ ϕ := by
    intro ϕ ψ
    refine integral_congr_ae ?_
    filter_upwards [hae_H] with x hx
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hx.1
    rw [real_inner_comm, ← hsym]
  have hBstar_sub_self : ∀ ϕ ψ : E,
      Bstar (ϕ - ψ) (ϕ - ψ) = Bstar ϕ ϕ - 2 * Bstar ϕ ψ + Bstar ψ ψ := by
    intro ϕ ψ
    have h1 : Bstar (ϕ - ψ) (ϕ - ψ) = ∫ x in S.Ω,
        ((S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ -
         (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ -
         (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ +
         (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ϕ ψ] with x hx
      rw [hx, Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have h12 : Integrable
        (fun x => (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫)
        (volume.restrict S.Ω) :=
      (hBstar_int ϕ ϕ).sub (hBstar_int ϕ ψ)
    have h123 : Integrable
        (fun x => (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫)
        (volume.restrict S.Ω) :=
      h12.sub (hBstar_int ψ ϕ)
    rw [h1, integral_add h123 (hBstar_int ψ ψ), integral_sub h12 (hBstar_int ψ ϕ),
      integral_sub (hBstar_int ϕ ϕ) (hBstar_int ϕ ψ)]
    change Bstar ϕ ϕ - Bstar ϕ ψ - Bstar ψ ϕ + Bstar ψ ψ = _
    rw [hBstar_symm ψ ϕ]
    ring
  have hBstar_bounds : ∀ ϕ : E,
      0 ≤ Bstar ϕ ϕ ∧ Bstar ϕ ϕ ≤ (Lam / S.rhoMin) * ‖ϕ‖ ^ 2 := by
    intro ϕ
    have hnorm_sq : ‖ϕ‖ ^ 2 = ∫ x in S.Ω, ‖ϕ x‖ ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq (ϕ x))
    refine ⟨?_, ?_⟩
    · refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem S.measurableSet_Ω, hH_psd] with x hx hpsd
      have hnn := hpsd.dotProduct_mulVec_nonneg (ϕ x).ofLp
      have heq : ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ =
          (ϕ x).ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ (ϕ x).ofLp) := by
        simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [heq]
      exact mul_nonneg (inv_nonneg.mpr (S.pos_ρ x hx).le) (by simpa using hnn)
    · rw [hnorm_sq, ← integral_const_mul]
      refine integral_mono_ae (hBstar_int ϕ ϕ)
        (((Lp.memLp ϕ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (ae_of_all _ fun x => by simp) |>.const_mul (Lam / S.rhoMin)) ?_
      filter_upwards [ae_restrict_mem S.measurableSet_Ω, hae_H, hH_psd] with x hx hH hpsd
      have hinv : (S.ρ x)⁻¹ ≤ S.rhoMin⁻¹ := inv_anti₀ S.rhoMin_pos (S.rhoMin_le hx)
      have hhi : ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ ≤ Lam * ‖ϕ x‖ ^ 2 := by
        have h := norm_toEuclideanLin_le_of_loewner hLam_pos.le hH.1 hpsd hH.2.2 (ϕ x)
        calc
          ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫
            ≤ |⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫| := le_abs_self _
          _ ≤ ‖ϕ x‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)‖ :=
            abs_real_inner_le_norm _ _
          _ ≤ ‖ϕ x‖ * (Lam * ‖ϕ x‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = Lam * ‖ϕ x‖ ^ 2 := by ring
      have hnn : 0 ≤ ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ := by
        have hnn' := hpsd.dotProduct_mulVec_nonneg (ϕ x).ofLp
        have heq : ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫ =
            (ϕ x).ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ (ϕ x).ofLp) := by
          simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [heq]; simpa using hnn'
      calc
        (S.ρ x)⁻¹ * ⟪ϕ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ϕ x)⟫
          ≤ S.rhoMin⁻¹ * (Lam * ‖ϕ x‖ ^ 2) :=
            mul_le_mul hinv hhi hnn (inv_nonneg.mpr S.rhoMin_pos.le)
        _ = Lam / S.rhoMin * ‖ϕ x‖ ^ 2 := by ring
  -- Rewrite `dualLowerForm` in terms of `ℓ_u` and `Bstar`
  let ell : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun ψ => -∫ x in S.Ω, u x * vecDiv ψ x ∂volume
  have hdual_eq : dualLowerForm S φ hφ_conv u =
      ⨆ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        ENNReal.ofReal (2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ)) := by
    unfold dualLowerForm
    refine iSup_congr fun ψ => ?_
    congr 1
    rw [distHessianPairing_outer_eq_integral S hφ_cont hφ_conv hR ψ]
    have hB : Bstar (testFunToLp S ψ) (testFunToLp S ψ) =
        ∫ x in S.Ω, (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫
          ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [testFunToLp_coeFn S ψ] with x hx
      rw [hx]
    rw [hB]
    dsimp only [ell]
    ring
  rw [hdual_eq]
  unfold NonnegQuadraticForm.toENNReal
  change _ = if hu : u ∈ sobolevH1 S then
      ENNReal.ofReal ((regularQuadraticForm S hφ_cont hR).form ⟨u, hu⟩) else ⊤
  by_cases hu : u ∈ sobolevH1 S
  · -- Case 1: `u ∈ sobolevH1 S`
    simp only [hu, ↓reduceDIte]
    let g : E := weakGrad S ⟨u, hu⟩
    let wfun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => S.ρ x • Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (g x)
    have hw_mem : MemLp wfun 2 (volume.restrict S.Ω) := by
      have hHinv_meas : AEStronglyMeasurable
          (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (g x)) (volume.restrict S.Ω) := by
        have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (g x)) =
            fun x => ∑ a : Fin d, (∑ b : Fin d, (hessianMatrix φ x)⁻¹ a b * (g x).ofLp b) •
              EuclideanSpace.single a (1 : ℝ) := by
          ext x a
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
            Pi.single_apply]
        rw [hfun]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => ?_
        have ha : AEStronglyMeasurable
            (fun x => ∑ b : Fin d, (hessianMatrix φ x)⁻¹ a b * (g x).ofLp b)
            (volume.restrict S.Ω) :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ =>
            ((Matrix.measurable_iff.mp
              (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) a b
              |>.aestronglyMeasurable).mul
              ((EuclideanSpace.proj b).continuous.comp_aestronglyMeasurable
                (Lp.memLp g).aestronglyMeasurable)
        exact ha.smul aestronglyMeasurable_const
      have hmeas : AEStronglyMeasurable wfun (volume.restrict S.Ω) :=
        (S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).smul hHinv_meas
      refine ((Lp.memLp g).norm.const_mul (S.rhoMax * lam⁻¹)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem S.measurableSet_Ω, hae_H] with x hx hH
      dsimp only [wfun]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (S.pos_ρ x hx)]
      have hinv_bd := (matrix_inv_props_of_loewner_ge hR.lam_pos hH.1 hH.2.1).2.2 (g x)
      calc
        S.ρ x * ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (g x)‖
          ≤ S.rhoMax * (lam⁻¹ * ‖g x‖) :=
            mul_le_mul (S.le_rhoMax hx) hinv_bd (norm_nonneg _) S.rhoMax_pos.le
        _ = (S.rhoMax * lam⁻¹) * ‖g x‖ := by ring
    let w : E := hw_mem.toLp wfun
    have hell_eq : ∀ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        ell ψ = Bstar w (testFunToLp S ψ) := by
      intro ψ
      have hwg := (hasWeakGradientOn_weakGrad S ⟨u, hu⟩).2.2 ψ
      change ∫ x in interior S.Ω, ⟪g x, ψ x⟫ ∂volume =
        -∫ x in interior S.Ω, u x * vecDiv ψ x ∂volume at hwg
      rw [S.volume_restrict_interior_eq] at hwg
      change -∫ x in S.Ω, u x * vecDiv ψ x ∂volume = _
      rw [← hwg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem S.measurableSet_Ω, hae_H, hw_mem.coeFn_toLp,
        testFunToLp_coeFn S ψ] with x hx hH hwx hψx
      rw [hwx, hψx]
      dsimp only [wfun]
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x hx).ne'
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hH.1
      rw [real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hρ_ne, one_mul,
        ← hsym, toEuclideanLin_mul_inv_apply hR.lam_pos hH.1 hH.2.1]
    have hQ_eq : Bstar w w = (regularQuadraticForm S hφ_cont hR).form ⟨u, hu⟩ := by
      change ∫ x in S.Ω, (S.ρ x)⁻¹ * ⟪w x, Matrix.toEuclideanLin (hessianMatrix φ x) (w x)⟫
          ∂volume =
        ∫ x, ⟪g x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (g x)⟫ ∂S.μ
      rw [integral_μ_eq_setIntegral_rho_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem S.measurableSet_Ω, hae_H, hw_mem.coeFn_toLp] with x hx hH hwx
      rw [hwx]
      dsimp only [wfun]
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x hx).ne'
      rw [map_smul, toEuclideanLin_mul_inv_apply hR.lam_pos hH.1 hH.2.1,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      field_simp [hρ_ne]
    apply le_antisymm
    · refine iSup_le fun ψ => ?_
      rw [hell_eq ψ, ← hQ_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := (hBstar_bounds (w - testFunToLp S ψ)).1
      rw [hBstar_sub_self] at hsq
      linarith
    · rw [← hQ_eq]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      set εr : ℝ := (ε : ℝ)
      have hεr : 0 < εr := NNReal.coe_pos.mpr hε
      set δ := Real.sqrt (εr * S.rhoMin / Lam)
      have hδ : 0 < δ := Real.sqrt_pos.mpr (by have := S.rhoMin_pos; positivity)
      obtain ⟨ψ, hψ_near⟩ := dense_testFun_Lp_volume S w hδ
      have hdiff_le : Bstar (w - testFunToLp S ψ) (w - testFunToLp S ψ) ≤ εr := by
        calc
          Bstar (w - testFunToLp S ψ) (w - testFunToLp S ψ)
            ≤ (Lam / S.rhoMin) * ‖w - testFunToLp S ψ‖ ^ 2 := (hBstar_bounds _).2
          _ ≤ (Lam / S.rhoMin) * δ ^ 2 := by
            have h1 : ‖w - testFunToLp S ψ‖ ≤ δ := by
              rw [norm_sub_rev]; exact hψ_near.le
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) h1 2)
              (div_nonneg hLam_pos.le S.rhoMin_pos.le)
          _ = (Lam / S.rhoMin) * (εr * S.rhoMin / Lam) := by
            rw [Real.sq_sqrt (by have := S.rhoMin_pos; positivity)]
          _ = εr := by field_simp [hLam_pos.ne', S.rhoMin_pos.ne']
      have hineq : Bstar w w ≤ (2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ)) + εr := by
        rw [hell_eq ψ]
        have hsub := hBstar_sub_self w (testFunToLp S ψ)
        linarith
      calc
        ENNReal.ofReal (Bstar w w)
          ≤ ENNReal.ofReal ((2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ)) + εr) :=
            ENNReal.ofReal_le_ofReal hineq
        _ ≤ ENNReal.ofReal (2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ)) +
            ENNReal.ofReal εr := ENNReal.ofReal_add_le
        _ ≤ (⨆ ψ' : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
              ENNReal.ofReal (2 * ell ψ' - Bstar (testFunToLp S ψ') (testFunToLp S ψ'))) +
            (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact add_le_add (le_iSup (fun ψ' => ENNReal.ofReal
            (2 * ell ψ' - Bstar (testFunToLp S ψ') (testFunToLp S ψ'))) ψ) le_rfl
  · -- Case 2: `u ∉ sobolevH1 S` → show the supremum equals `⊤`
    simp only [hu, ↓reduceDIte]
    by_contra hne_top
    set S_sup : ℝ≥0∞ := ⨆ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ))
    have hlt_top : S_sup < ⊤ := lt_top_iff_ne_top.mpr hne_top
    set M : ℝ := S_sup.toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hle_M : ∀ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ) ≤ M := by
      intro ψ
      have h1 : ENNReal.ofReal (2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ)) ≤ S_sup :=
        le_iSup (fun ψ' => ENNReal.ofReal
          (2 * ell ψ' - Bstar (testFunToLp S ψ') (testFunToLp S ψ'))) ψ
      by_cases hneg : 2 * ell ψ - Bstar (testFunToLp S ψ) (testFunToLp S ψ) ≤ 0
      · exact hneg.trans hM_nn
      · push Not at hneg
        have h2 := ENNReal.toReal_mono hlt_top.ne h1
        rwa [ENNReal.toReal_ofReal hneg.le] at h2
    -- Linearity of `ell`
    have hu_mem : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict S.Ω) :=
      S.memLp_volume_of_memLp_μ (Lp.memLp u)
    have hvecDiv_add : ∀ (ψ₁ ψ₂ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) x,
        vecDiv (⇑(ψ₁ + ψ₂)) x = vecDiv ψ₁ x + vecDiv ψ₂ x := by
      intro ψ₁ ψ₂ x
      have h1 : ContDiff ℝ 1 (ψ₁ : _ → _) :=
        ψ₁.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have h2 : ContDiff ℝ 1 (ψ₂ : _ → _) :=
        ψ₂.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hfd : fderiv ℝ (fun y => ψ₁ y + ψ₂ y) x =
          fderiv ℝ (ψ₁ : _ → _) x + fderiv ℝ (ψ₂ : _ → _) x :=
        ((h1.differentiable one_ne_zero x).hasFDerivAt.add
          (h2.differentiable one_ne_zero x).hasFDerivAt).fderiv
      change vecDiv (fun y => ψ₁ y + ψ₂ y) x = _
      rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfd, add_apply, PiLp.add_apply]
    have hvecDiv_smul : ∀ (c : ℝ) (ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) x,
        vecDiv (⇑(c • ψ)) x = c * vecDiv ψ x := by
      intro c ψ x
      have h1 : ContDiff ℝ 1 (ψ : _ → _) :=
        ψ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hfd : fderiv ℝ (fun y => c • ψ y) x = c • fderiv ℝ (ψ : _ → _) x :=
        ((h1.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv
      change vecDiv (fun y => c • ψ y) x = _
      rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfd, smul_apply, PiLp.smul_apply, smul_eq_mul]
    have hell_add : ∀ ψ₁ ψ₂, ell (ψ₁ + ψ₂) = ell ψ₁ + ell ψ₂ := by
      intro ψ₁ ψ₂
      dsimp only [ell]
      have hint1 : IntegrableOn (fun x => u x * vecDiv ψ₁ x) S.Ω volume := by
        have h1 : MemLp (vecDiv (ψ₁ : _ → _)) 2 (volume.restrict S.Ω) := by
          rw [← S.volume_restrict_interior_eq]
          exact testFunction_vecDiv_memLp_restrict (Opens.interior S.Ω) ψ₁
        exact hu_mem.integrable_mul h1
      have hint2 : IntegrableOn (fun x => u x * vecDiv ψ₂ x) S.Ω volume := by
        have h2 : MemLp (vecDiv (ψ₂ : _ → _)) 2 (volume.restrict S.Ω) := by
          rw [← S.volume_restrict_interior_eq]
          exact testFunction_vecDiv_memLp_restrict (Opens.interior S.Ω) ψ₂
        exact hu_mem.integrable_mul h2
      have hcongr : ∫ x in S.Ω, u x * vecDiv (⇑(ψ₁ + ψ₂)) x ∂volume =
          ∫ x in S.Ω, (u x * vecDiv ψ₁ x + u x * vecDiv ψ₂ x) ∂volume := by
        refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
        rw [hvecDiv_add ψ₁ ψ₂ x, mul_add]
      rw [hcongr, integral_add hint1 hint2]
      ring
    have hell_smul : ∀ (c : ℝ) ψ, ell (c • ψ) = c * ell ψ := by
      intro c ψ
      dsimp only [ell]
      have hcongr : ∫ x in S.Ω, u x * vecDiv (⇑(c • ψ)) x ∂volume =
          ∫ x in S.Ω, c * (u x * vecDiv ψ x) ∂volume := by
        refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
        rw [hvecDiv_smul c ψ x]; ring
      rw [hcongr, integral_const_mul]
      ring
    -- Boundedness of `ell` in `L²(Ω; ℝ^d)` norm via scaling `t • ψ`
    set C := Real.sqrt (M * (Lam / S.rhoMin))
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hell_bound : ∀ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        |ell ψ| ≤ C * ‖testFunToLp S ψ‖ := by
      intro ψ
      have hquad : ∀ t : ℝ,
          0 ≤ ((Lam / S.rhoMin) * ‖testFunToLp S ψ‖ ^ 2) * t ^ 2 - 2 * (ell ψ) * t + M := by
        intro t
        have ht := hle_M (t • ψ)
        rw [hell_smul t ψ, testFunToLp_smul S t ψ] at ht
        have hB : Bstar (t • testFunToLp S ψ) (t • testFunToLp S ψ) ≤
            (Lam / S.rhoMin) * (t ^ 2 * ‖testFunToLp S ψ‖ ^ 2) := by
          calc
            Bstar (t • testFunToLp S ψ) (t • testFunToLp S ψ)
              ≤ (Lam / S.rhoMin) * ‖t • testFunToLp S ψ‖ ^ 2 := (hBstar_bounds _).2
            _ = (Lam / S.rhoMin) * (t ^ 2 * ‖testFunToLp S ψ‖ ^ 2) := by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        linarith
      have hdisc := (quad_discriminant
        (mul_nonneg (div_nonneg hLam_pos.le S.rhoMin_pos.le) (sq_nonneg _)) hquad).1
      have hsq : (ell ψ) ^ 2 ≤ (C * ‖testFunToLp S ψ‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_nn (div_nonneg hLam_pos.le S.rhoMin_pos.le))]
        linarith
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (mul_nonneg hC_nn (norm_nonneg _))] at habs
    -- Extend `ell` from the dense range `V ≤ E` to a `StrongDual ℝ E`
    let ψLin : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] E :=
      { toFun := testFunToLp S
        map_add' := testFunToLp_add S
        map_smul' := fun c ψ => by rw [RingHom.id_apply]; exact testFunToLp_smul S c ψ }
    let V : Submodule ℝ E := LinearMap.range ψLin
    have hell_eq_of_eq : ∀ {ψ₁ ψ₂}, testFunToLp S ψ₁ = testFunToLp S ψ₂ → ell ψ₁ = ell ψ₂ := by
      intro ψ₁ ψ₂ heq
      have hdiff : testFunToLp S (ψ₁ - ψ₂) = 0 := by
        rw [sub_eq_add_neg, testFunToLp_add, show -ψ₂ = (-1 : ℝ) • ψ₂ by simp,
          testFunToLp_smul, heq, neg_one_smul, add_neg_cancel]
      have hbd := hell_bound (ψ₁ - ψ₂)
      rw [hdiff, norm_zero, mul_zero] at hbd
      have h0 : ell (ψ₁ - ψ₂) = 0 := abs_nonpos_iff.mp hbd
      have hsub : ell (ψ₁ - ψ₂) = ell ψ₁ - ell ψ₂ := by
        rw [sub_eq_add_neg, hell_add, show -ψ₂ = (-1 : ℝ) • ψ₂ by simp, hell_smul]
        ring
      linarith
    have hspec : ∀ v : V, testFunToLp S v.2.choose = v.1 := fun v => v.2.choose_spec
    let LV_lin : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => ell v.2.choose
        map_add' := fun v₁ v₂ => by
          have heq : testFunToLp S ((v₁ + v₂).2.choose) =
              testFunToLp S (v₁.2.choose + v₂.2.choose) := by
            rw [hspec (v₁ + v₂), testFunToLp_add, hspec v₁, hspec v₂]
            rfl
          rw [hell_eq_of_eq heq, hell_add]
        map_smul' := fun c v => by
          rw [RingHom.id_apply]
          have heq : testFunToLp S ((c • v).2.choose) =
              testFunToLp S (c • v.2.choose) := by
            rw [hspec (c • v), testFunToLp_smul, hspec v]
            rfl
          rw [hell_eq_of_eq heq, hell_smul, smul_eq_mul] }
    have hLV_apply : ∀ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        LV_lin ⟨testFunToLp S ψ, ⟨ψ, rfl⟩⟩ = ell ψ := fun ψ =>
      hell_eq_of_eq (hspec ⟨testFunToLp S ψ, ⟨ψ, rfl⟩⟩)
    let LV : V →L[ℝ] ℝ := LV_lin.mkContinuous C fun v => by
      change |ell v.2.choose| ≤ C * ‖(v : E)‖
      have h := hell_bound v.2.choose
      rwa [hspec v] at h
    have hV_dense : DenseRange V.subtypeL := by
      rw [Metric.denseRange_iff]
      intro f r hr
      obtain ⟨ψ, hψ⟩ := dense_testFun_Lp_volume S f hr
      refine ⟨⟨testFunToLp S ψ, ⟨ψ, rfl⟩⟩, ?_⟩
      change dist f (testFunToLp S ψ) < r
      rw [dist_comm, dist_eq_norm]
      exact hψ
    have hV_unif : IsUniformInducing V.subtypeL :=
      Isometry.isUniformInducing fun _ _ => rfl
    let L : StrongDual ℝ E := LV.extend V.subtypeL
    have hL_apply : ∀ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
        L (testFunToLp S ψ) = ell ψ := by
      intro ψ
      have h1 := ContinuousLinearMap.extend_eq LV hV_dense hV_unif ⟨testFunToLp S ψ, ⟨ψ, rfl⟩⟩
      simpa only [Submodule.subtypeL_apply, LV, LinearMap.mkContinuous_apply, hLV_apply] using h1
    -- Apply Riesz representation on `E = Lp (ℝ^d) 2 (volume.restrict S.Ω)`
    let g : E := (InnerProductSpace.toDual ℝ E).symm L
    have hwg : HasWeakGradientOn (Opens.interior S.Ω) u g := by
      refine ⟨?_, ?_, fun ψ => ?_⟩
      · simp only [Opens.coe_interior]; rw [S.volume_restrict_interior_eq]; exact hu_mem
      · simp only [Opens.coe_interior]; rw [S.volume_restrict_interior_eq]; exact Lp.memLp g
      · simp only [Opens.coe_interior]; rw [S.volume_restrict_interior_eq]
        have hinner : ⟪g, testFunToLp S ψ⟫ = ell ψ := by
          have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := testFunToLp S ψ)
            (y := L)
          change ⟪(InnerProductSpace.toDual ℝ E).symm L, testFunToLp S ψ⟫ = ell ψ
          rw [h1, hL_apply ψ]
        rw [L2.inner_def] at hinner
        have hcongr : ∫ x in S.Ω, ⟪g x, (testFunToLp S ψ) x⟫ ∂volume =
            ∫ x in S.Ω, ⟪g x, ψ x⟫ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [testFunToLp_coeFn S ψ] with x hx
          rw [hx]
        rw [hcongr] at hinner
        exact hinner
    exact hu ⟨g, hwg⟩

end PartB

section MainTheorem

/-- **Lemma 3.3 (`lem:lower-bound` (a) and (b), `sections/fourestimates.tex:114-122`).**
Under `(H1)` and `(H2)`, suppose `I_k u_k ⇀ u` weakly in `L²(μ)`.
- (a) `Q̃(u) ≤ liminf_k Q_k(u_k)` in `ℝ≥0∞` (holding without `(R)`, hence reusable in Phase 4);
- (b) if `(R)` holds (`RegularTransportBounds S.Ω φ lam Lam`), then `Q̃(u) = Q(u)` for
  `u ∈ H¹(Ω)` and `Q̃(u) = +∞` otherwise (i.e. `dualLowerForm = regularQuadraticForm.toENNReal`). -/
theorem lem_lower_bound {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    (u_disc : ∀ k, WeightedVec (T k).m (T k).m_pos)
    (u : Lp ℝ 2 S.μ)
    (hweak : Tendsto
      (fun k => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T k) (w k) (hw k) (u_disc k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) u))) :
    dualLowerForm S φ (hφ.convexOn_interior hY hν) u ≤
      liminf (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (u_disc k))) atTop ∧
    ∀ {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam),
      dualLowerForm S φ (hφ.convexOn_interior hY hν) u =
        (regularQuadraticForm S (hφ.continuous hY hν).continuousOn hR).toENNReal u :=
  ⟨lem_lower_bound_a S hY T w hw hν hH2 hφ u_disc u hweak,
   fun hR => lem_lower_bound_b S (hφ.continuous hY hν).continuousOn
     (hφ.convexOn_interior hY hν) hR u⟩

end MainTheorem

end LaguerreLaplacian
