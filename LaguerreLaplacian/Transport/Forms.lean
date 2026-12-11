/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase2External

/-!
# Phase 2 Continuum Quadratic Forms and Distributional Hessian Pairings

Continuum quadratic forms built on `LaguerreLaplacian.Transport.Defs` and
`LaguerreLaplacian.External.Phase2External`:

- `distSecondDerivMeasure` (unique nonnegative Borel measure `D²_{vv} φ` from `EXT-CVX-3a`) with
  proved specification (`distSecondDerivMeasure_spec`) and uniqueness
  (`distSecondDerivMeasure_unique`);
- `distHessianPairing` (polarized pairing `∫ A : d D²φ`) and `dualLowerForm` (`Q̃ : Lp → ℝ≥0∞`);
- `matrix_inv_props_of_loewner_ge` (pure Mathlib Loewner inverse bounds);
- `regularQuadraticForm` (`Q(u) = ∫_Ω ∇u · H⁻¹ ∇u dμ` as `Framework.NonnegQuadraticForm`) and
  `regularQuadraticForm_add_const`;
- `memLp_comp_transportMapExt` (`ψ ∘ T ∈ L²(μ)` for `ψ ∈ C_c^∞(ℝ^d)` under `(R)`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

section ContinuousForms

/-- The unique nonnegative Borel measure `μ_v = D²_{vv} φ` on `U` associated with a convex
function `φ` on `U` and direction `v`, defined via `Classical.choose` from
`ext_convex_distSecondDerivMeasure_existsUnique`. -/
noncomputable def distSecondDerivMeasure {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ConvexOn ℝ (U : Set _) φ)
    (v : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ext_convex_distSecondDerivMeasure_existsUnique U hφ v).choose

lemma distSecondDerivMeasure_spec {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ConvexOn ℝ (U : Set _) φ)
    (v : EuclideanSpace ℝ (Fin d)) :
    distSecondDerivMeasure U φ hφ v (U : Set _)ᶜ = 0 ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U →
      distSecondDerivMeasure U φ hφ v K < ⊤) ∧
    ∀ χ : 𝓓(U, ℝ), ∫ x, χ x ∂(distSecondDerivMeasure U φ hφ v) =
      ∫ x, φ x * secondDirDeriv χ v x ∂volume :=
  (ext_convex_distSecondDerivMeasure_existsUnique U hφ v).choose_spec.1

lemma distSecondDerivMeasure_unique {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ConvexOn ℝ (U : Set _) φ)
    (v : EuclideanSpace ℝ (Fin d))
    (μv : Measure (EuclideanSpace ℝ (Fin d)))
    (hsupp : μv (U : Set _)ᶜ = 0)
    (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U → μv K < ⊤)
    (hdist : ∀ χ : 𝓓(U, ℝ), ∫ x, χ x ∂μv = ∫ x, φ x * secondDirDeriv χ v x ∂volume) :
    μv = distSecondDerivMeasure U φ hφ v :=
  (ext_convex_distSecondDerivMeasure_existsUnique U hφ v).choose_spec.2 μv ⟨hsupp, hfin, hdist⟩

/-- Polarized pairing `∫_U A : d D²φ` of a compactly supported matrix field `A : ℝ^d → ℝ^{d × d}`
against the symmetric matrix-valued distributional Hessian measure `D²φ` on `U`
(`sections/fourestimates.tex:119`):
`(1/4) ∑_{a,b} (∫ A_{ab} d(D²_{e_a + e_b} φ) - ∫ A_{ab} d(D²_{e_a - e_b} φ))`. -/
noncomputable def distHessianPairing {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ConvexOn ℝ (U : Set _) φ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
    ((∫ x, A x a b ∂(distSecondDerivMeasure U φ hφ
        (EuclideanSpace.single a 1 + EuclideanSpace.single b 1))) -
     (∫ x, A x a b ∂(distSecondDerivMeasure U φ hφ
        (EuclideanSpace.single a 1 - EuclideanSpace.single b 1))))

/-- Dual lower-bound energy `Q̃(u) : ℝ≥0∞` (`sections/fourestimates.tex:119`):
`Q̃(u) = sup_{ψ ∈ C_c^∞(int Ω; ℝ^d)} { -2 ∫_Ω u (∇ · ψ) dx - ∫_{int Ω} (1/ρ) (ψ ⊗ ψ) : d D²φ }`. -/
noncomputable def dualLowerForm {d : ℕ} (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ConvexOn ℝ (interior S.Ω) φ)
    (u : Lp ℝ 2 S.μ) : ℝ≥0∞ :=
  ⨆ ψ : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)),
    ENNReal.ofReal
      (-2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
        distHessianPairing (Opens.interior S.Ω) φ hφ
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b))

/-- Helper: if a symmetric matrix `M` satisfies `lam • 1 ≤ M` with `lam > 0`, then `M⁻¹` is
symmetric, positive semidefinite, and has operator norm at most `lam⁻¹`. -/
lemma matrix_inv_props_of_loewner_ge {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hM_symm : M.IsHermitian) (hM_lo : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) :
    M⁻¹.IsHermitian ∧ M⁻¹.PosSemidef ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖Matrix.toEuclideanLin M⁻¹ v‖ ≤ lam⁻¹ * ‖v‖ := by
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
  have hMinv_pd : M⁻¹.PosDef := hM_pd.inv
  refine ⟨hMinv_pd.isHermitian, hMinv_pd.posSemidef, fun v => ?_⟩
  set w := Matrix.toEuclideanLin M⁻¹ v
  have htoEuc : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
      (Matrix.toEuclideanLin A u).ofLp = A *ᵥ u.ofLp := by
    intro A u
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hMw : Matrix.toEuclideanLin M w = v := by
    apply WithLp.ofLp_injective 2
    rw [htoEuc M w]
    change M *ᵥ (Matrix.toEuclideanLin M⁻¹ v).ofLp = v.ofLp
    rw [htoEuc M⁻¹ v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'),
      Matrix.one_mulVec]
  have hlo_w : lam * ‖w‖ ^ 2 ≤ ⟪w, v⟫ := by
    have hpsd : (M - lam • 1).PosSemidef := hM_lo
    have hnn := hpsd.dotProduct_mulVec_nonneg w.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hnn
    have h1 : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ⟪w, v⟫ := by
      rw [← htoEuc M w, hMw, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    have h2 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    rw [h1, h2] at hnn
    linarith
  have hcs : ⟪w, v⟫ ≤ ‖w‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm w v)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h1 : lam * ‖w‖ ≤ ‖v‖ := by nlinarith
    calc
      ‖w‖ = lam⁻¹ * (lam * ‖w‖) := by rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      _ ≤ lam⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)

/-- The continuum quadratic form `Q(u) = ∫_Ω ∇u · H⁻¹ ∇u dμ` on `D(Q) = H¹(Ω)`
(`sections/setting.tex:244`) as a `Framework.NonnegQuadraticForm (Lp ℝ 2 S.μ)`,
directly matching `Framework.prop_convergence_L2`. -/
noncomputable def regularQuadraticForm {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    NonnegQuadraticForm (Lp ℝ 2 S.μ) := by
  have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.2.1
  have hae : ∀ᵐ x ∂S.μ,
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [S.volume_restrict_interior_eq] at hreg
    exact S.ae_μ_iff_ae_volume_Ω.mpr hreg
  refine ellipticQuadraticForm S (fun x => (hessianMatrix φ x)⁻¹)
    (fun i j => ((Matrix.measurable_iff.mp
      (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) i j).aestronglyMeasurable)
    (hae.mono fun x hx => (matrix_inv_props_of_loewner_ge hR.lam_pos hx.1 hx.2.1).1)
    (hae.mono fun x hx => (matrix_inv_props_of_loewner_ge hR.lam_pos hx.1 hx.2.1).2.1)
    ⟨lam⁻¹, inv_nonneg.mpr hR.lam_pos.le,
      hae.mono fun x hx => (matrix_inv_props_of_loewner_ge hR.lam_pos hx.1 hx.2.1).2.2⟩

lemma regularQuadraticForm_add_const {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (v : (regularQuadraticForm S hφ_cont hR).domain) (c : ℝ) :
    (regularQuadraticForm S hφ_cont hR).form
        (v + c • (⟨Lp.const 2 S.μ (1 : ℝ), const_mem_sobolevH1 S 1⟩ :
          (regularQuadraticForm S hφ_cont hR).domain)) =
      (regularQuadraticForm S hφ_cont hR).form v := by
  let c1 : sobolevH1 S := ⟨Lp.const 2 S.μ (1 : ℝ), const_mem_sobolevH1 S 1⟩
  let v' : sobolevH1 S := v
  have hwg : weakGrad S (v' + c • c1) = weakGrad S v' := by
    rw [map_add, map_smul, weakGrad_const, smul_zero, add_zero]
  change ∫ x, ⟪weakGrad S (v' + c • c1) x,
      Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S (v' + c • c1) x)⟫ ∂S.μ =
    ∫ x, ⟪weakGrad S v' x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S v' x)⟫ ∂S.μ
  rw [hwg]

/-- For `ψ ∈ C_c^∞(ℝ^d)` and `φ` satisfying `(R)`, the pulled-back function `ψ ∘ T` belongs to
`L²(μ)` (sorry-free; used in the statement of `lem_recovery`). -/
lemma memLp_comp_transportMapExt {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    MemLp (ψ ∘ transportMapExt S.Ω φ) 2 S.μ := by
  have hlip := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.1
  have hclos : closure (interior S.Ω) = S.Ω := by
    rw [S.convex_Ω.closure_interior_eq_closure_of_nonempty_interior S.nonempty_interior_Ω,
      S.isCompact_Ω.isClosed.closure_eq]
  have hT_cont : ContinuousOn (transportMapExt S.Ω φ) S.Ω := by
    refine continuousOn_extendFrom hclos.symm.subset fun x hx => ?_
    have : (𝓝[interior S.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclos.symm ▸ hx)
    rw [← cauchy_map_iff_exists_tendsto]
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
    set δ := ε / (2 * Lam)
    have hδ : 0 < δ := by positivity
    refine ⟨gradient φ '' (Metric.ball x δ ∩ interior S.Ω), ?_, ?_⟩
    · exact Filter.image_mem_map
        (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin)
    · rintro _ ⟨y₁, ⟨hy₁b, hy₁i⟩, rfl⟩ _ ⟨y₂, ⟨hy₂b, hy₂i⟩, rfl⟩
      have hdist : dist (gradient φ y₁) (gradient φ y₂) ≤ Lam * dist y₁ y₂ := by
        simpa [Real.coe_toNNReal Lam hLam_pos.le] using hlip.dist_le_mul y₁ hy₁i y₂ hy₂i
      have hy12 : dist y₁ y₂ < 2 * δ := by
        calc
          dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
          _ < δ + δ :=
            add_lt_add (Metric.mem_ball.mp hy₁b) (by rw [dist_comm]; exact Metric.mem_ball.mp hy₂b)
          _ = 2 * δ := by ring
      calc
        dist (gradient φ y₁) (gradient φ y₂) ≤ Lam * dist y₁ y₂ := hdist
        _ < Lam * (2 * δ) := mul_lt_mul_of_pos_left hy12 hLam_pos
        _ = ε := by dsimp only [δ]; field_simp
  have hcomp_cont : ContinuousOn (ψ ∘ transportMapExt S.Ω φ) S.Ω :=
    hψ_diff.continuous.comp_continuousOn hT_cont
  have hvol : MemLp (ψ ∘ transportMapExt S.Ω φ) 2 (volume.restrict S.Ω) := by
    obtain ⟨C, hC⟩ := hψ_diff.continuous.bounded_above_of_compact_support hψ_supp
    exact MemLp.of_bound (hcomp_cont.aestronglyMeasurable S.measurableSet_Ω) C
      (ae_of_all _ fun x => hC (transportMapExt S.Ω φ x))
  exact S.memLp_μ_of_memLp_volume hvol

end ContinuousForms

end LaguerreLaplacian
