/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.MoreauProximal
public import LaguerreLaplacian.Jumps.Forms
import LaguerreLaplacian.Transport.DiscreteHessian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Phase 4 Lifted Hessians (`lem:lifted-hessian`, `lem:lifted-hessian-phi` (a))

Proves:
- Shared lifted-Hessian measurability, entry-bound, integrability, Lipschitz null-set,
  isometry Hausdorff integral, segment arclength integral, and orthogonal-product Fubini helpers;
- `lem_lifted_hessian_a`: discrete lifted Hessian `Γ_{φ_N}` and its first marginal `D²φ_N`
  (`appendices/liftedHessians.tex:286-293`);
- `lem_lifted_hessian_b`: weak-$*$ continuity of `Γ_{f_n} ⇀* Γ_f` under uniform convergence
  (`appendices/liftedHessians.tex:294`, using `MoreauProximal` and Dacorogna's weak continuity
  of minors `ext_dacorogna_weak_continuity_minors`);
- `lem_lifted_hessian_phi_a`: target-space representation
  `∫ ψ : dΓ_φ = ∫_{ℝ^d} ψ(∇φ*(p), p) : adj(D²φ*(p)) dp` for strongly convex `φ`
  (`appendices/liftedHessians.tex:312-316`, using `det_one_add_smul_liftedHessian` and
  `ext_area_formula`).
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section SharedHelpers

/-- Entry formula for `fderivMatrix`:
`fderivMatrix F x a b = ((fderiv ℝ F x) (EuclideanSpace.single b 1)).ofLp a`. -/
lemma fderivMatrix_apply {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    fderivMatrix F x a b = ((fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))).ofLp a := by
  have h1 : Matrix.toEuclideanLin (fderivMatrix F x) (EuclideanSpace.single b (1 : ℝ)) =
      (fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ)) := by
    unfold fderivMatrix
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp a) h1
  rw [← h2]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]

/-- Action of `Matrix.toEuclideanLin (fderivMatrix F x)` equals `fderiv ℝ F x`. -/
lemma toEuclideanLin_fderivMatrix {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (fderivMatrix F x) v = (fderiv ℝ F x) v := by
  unfold fderivMatrix
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Coordinate formula for `Matrix.toEuclideanLin`. -/
lemma toEuclideanLin_apply_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (Matrix.toEuclideanLin A v).ofLp a = ∑ b : Fin d, A a b * v.ofLp b := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Each entry of `fderivMatrix F` is Borel measurable. -/
lemma measurable_fderivMatrix_entry {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    Measurable (fun x => fderivMatrix F x a b) := by
  have hfun : (fun x => fderivMatrix F x a b) =
      fun x => (EuclideanSpace.proj a) ((fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))) :=
    funext fun x => fderivMatrix_apply F x a b
  rw [hfun]
  exact (EuclideanSpace.proj a).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ F (EuclideanSpace.single b (1 : ℝ)))

/-- The determinant of `fderivMatrix F` is Borel measurable. -/
lemma measurable_fderivMatrix_det {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x => (fderivMatrix F x).det) := by
  have hfun : (fun x => (fderivMatrix F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, fderivMatrix F x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ => measurable_fderivMatrix_entry F (σ i) i

/-- Each entry of `(fderivMatrix F).adjugate` is Borel measurable. -/
lemma measurable_fderivMatrix_adjugate_entry {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    Measurable (fun x => (fderivMatrix F x).adjugate a b) := by
  have hfun : (fun x => (fderivMatrix F x).adjugate a b) =
      fun x => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, (if σ i = b then Pi.single a (1 : ℝ) i else fderivMatrix F x (σ i) i) := by
    ext x
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : σ i = b
    · subst h; simp [Matrix.updateRow_self]
    · simp [h]
  rw [hfun]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases h : σ i = b
  · simp [h, measurable_const]
  · simp [h, measurable_fderivMatrix_entry F (σ i) i]

/-- Each entry of `liftedHessianMatrix F` is Borel measurable. -/
lemma measurable_liftedHessianMatrix_entry {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    Measurable (fun x => liftedHessianMatrix F x a b) := by
  have hfun : (fun x => liftedHessianMatrix F x a b) =
      fun x => (fderivMatrix F x).adjugate a b -
        (fderivMatrix F x).det * (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
    ext x
    simp [liftedHessianMatrix]
  rw [hfun]
  exact (measurable_fderivMatrix_adjugate_entry F a b).sub
    ((measurable_fderivMatrix_det F).mul measurable_const)

/-- If every entry of a `d × d` real matrix `M` has `|M a b| ≤ C` (`0 ≤ C`), then
`|M.det| ≤ d.factorial * C ^ d`. -/
lemma abs_det_le_factorial_mul_pow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ a b : Fin d, |M a b| ≤ C) :
    |M.det| ≤ (d.factorial : ℝ) * C ^ d := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), C ^ d := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        have hprod : ∀ s : Finset (Fin d), ∏ i ∈ s, |M (σ i) i| ≤ ∏ _i ∈ s, C := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (hM (σ a) a) ih
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
        calc
          ∏ i : Fin d, |M (σ i) i| ≤ ∏ _i : Fin d, C := hprod Finset.univ
          _ = C ^ d := by simp
    _ = (d.factorial : ℝ) * C ^ d := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Entry bound on `fderivMatrix F x` for a globally `L`-Lipschitz map `F`. -/
lemma abs_fderivMatrix_le_of_lipschitzWith {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hF : LipschitzWith L F) (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    |fderivMatrix F x a b| ≤ (L : ℝ) := by
  rw [fderivMatrix_apply]
  by_cases hdiff : DifferentiableAt ℝ F x
  · have hnorm_le : ‖fderiv ℝ F x‖ ≤ (L : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun v => ?_
      have hderiv : HasDerivAt (fun t : ℝ => F (x + t • v)) ((fderiv ℝ F x) v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
          simpa using hdiff.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (F (x + t • v) - F x)‖)
          (𝓝[≠] 0) (𝓝 ‖(fderiv ℝ F x) v‖) := by
        have h := hderiv.tendsto_slope_zero
        have hnorm := h.norm
        simpa [slope_def_module] using hnorm
      refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← dist_eq_norm]
      have hdist := hF.dist_le_mul (x + t • v) x
      rw [dist_eq_norm (x + t • v) x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
      calc
        |t|⁻¹ * dist (F (x + t • v)) (F x)
          ≤ |t|⁻¹ * ((L : ℝ) * (|t| * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg t))
        _ = (L : ℝ) * ‖v‖ := by
            have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
            field_simp [ht0]
    have h1 : |((fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))).ofLp a| ≤
        ‖(fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le ((fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))) a
    have h2 : ‖(fderiv ℝ F x) (EuclideanSpace.single b (1 : ℝ))‖ ≤
        ‖fderiv ℝ F x‖ * ‖EuclideanSpace.single b (1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    rw [h3, mul_one] at h2
    exact (h1.trans h2).trans hnorm_le
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp [L.coe_nonneg]

/-- Entry bound on `adjugate (fderivMatrix F x)` for a globally `L`-Lipschitz map `F`. -/
lemma abs_fderivMatrix_adjugate_le_of_lipschitzWith {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hF : LipschitzWith L F) (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    |(fderivMatrix F x).adjugate a b| ≤ (d.factorial : ℝ) * (max (L : ℝ) 1) ^ d := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_factorial_mul_pow (by positivity) fun i j => ?_
  by_cases hi : i = b
  · subst hi
    rw [Matrix.updateRow_self]
    by_cases hj : j = a
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, le_trans zero_le_one (le_max_right _ _)]
  · rw [Matrix.updateRow_ne hi]
    exact (abs_fderivMatrix_le_of_lipschitzWith hF x i j).trans (le_max_left _ _)

/-- Uniform entry bound on `liftedHessianMatrix R w` for any `1`-Lipschitz map `R`. -/
lemma abs_liftedHessianMatrix_le_of_lipschitzWith_one {d : ℕ}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hR : LipschitzWith 1 R) (w : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    |liftedHessianMatrix R w a b| ≤ 2 * (d.factorial : ℝ) := by
  have h1 : |(fderivMatrix R w).adjugate a b| ≤ (d.factorial : ℝ) := by
    simpa using abs_fderivMatrix_adjugate_le_of_lipschitzWith hR w a b
  have h2 : |(fderivMatrix R w).det| ≤ (d.factorial : ℝ) := by
    simpa using abs_det_le_factorial_mul_pow zero_le_one
      (fun i j => by simpa using abs_fderivMatrix_le_of_lipschitzWith hR w i j)
  have h3 : |(1 : Matrix (Fin d) (Fin d) ℝ) a b| ≤ 1 := by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  change |(fderivMatrix R w).adjugate a b -
      (fderivMatrix R w).det * (1 : Matrix (Fin d) (Fin d) ℝ) a b| ≤ _
  calc
    |(fderivMatrix R w).adjugate a b -
        (fderivMatrix R w).det * (1 : Matrix (Fin d) (Fin d) ℝ) a b|
      ≤ |(fderivMatrix R w).adjugate a b| +
        |(fderivMatrix R w).det * (1 : Matrix (Fin d) (Fin d) ℝ) a b| := abs_sub _ _
    _ = |(fderivMatrix R w).adjugate a b| +
        |(fderivMatrix R w).det| * |(1 : Matrix (Fin d) (Fin d) ℝ) a b| := by rw [abs_mul]
    _ ≤ (d.factorial : ℝ) + (d.factorial : ℝ) * 1 :=
        add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
    _ = 2 * (d.factorial : ℝ) := by ring

/-- Common support ball for `w ↦ ψ (R w, w - R w)` independent of `R`: if `tsupport ψ` is
compact, then there is `r > 0` such that `ψ (x, w - x) = 0` for all `x` whenever
`w ∉ Metric.ball 0 r`. -/
lemma exists_ball_support_lifted {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hψ_supp : HasCompactSupport ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x w : EuclideanSpace ℝ (Fin d)),
      w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r → ψ (x, w - x) = 0 := by
  obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_closedBall (0 : _ × _)
  refine ⟨2 * max R₀ 0 + 1, by positivity, fun x w hw => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hle : dist (x, w - x) (0 : _ × _) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
  rw [Prod.dist_eq] at hle
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right] at hle
  have hx : ‖x‖ ≤ max R₀ 0 := ((le_max_left _ _).trans hle).trans (le_max_left _ _)
  have hwx : ‖w - x‖ ≤ max R₀ 0 := ((le_max_right _ _).trans hle).trans (le_max_left _ _)
  have hw_norm : ‖w‖ ≤ 2 * max R₀ 0 := by
    calc
      ‖w‖ = ‖x + (w - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖w - x‖ := norm_add_le _ _
      _ ≤ 2 * max R₀ 0 := by linarith
  apply hw
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- Uniform entrywise bound for a continuous compactly supported matrix-valued test function. -/
lemma exists_entry_bound_of_compact_support {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z a b, |ψ z a b| ≤ M := by
  have hbound : ∀ a b : Fin d, ∃ C : ℝ, ∀ z, |ψ z a b| ≤ C := by
    intro a b
    have hc : Continuous (fun z => ψ z a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hψ_cont)
    have hs : HasCompactSupport (fun z => ψ z a b) :=
      hψ_supp.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ => M a b) rfl
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z⟩
  choose C hC using hbound
  refine ⟨∑ a : Fin d, ∑ b : Fin d, max (C a b) 0,
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => le_max_right _ _,
    fun z a b => ?_⟩
  have h1 : |ψ z a b| ≤ max (C a b) 0 := (hC a b z).trans (le_max_left _ _)
  have h2 : max (C a b) 0 ≤ ∑ b' : Fin d, max (C a b') 0 :=
    Finset.single_le_sum (fun b' _ => le_max_right _ _) (Finset.mem_univ b)
  have h3 : ∑ b' : Fin d, max (C a b') 0 ≤ ∑ a' : Fin d, ∑ b' : Fin d, max (C a' b') 0 :=
    Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => le_max_right _ _)
      (Finset.mem_univ a)
  exact (h1.trans h2).trans h3

/-- Integrability of the lifted Hessian integrand `w ↦ frobInner (ψ (R w, w - R w)) (A_R w)` for
any `1`-Lipschitz map `R` and continuous compactly supported `ψ`. -/
lemma integrable_liftedHessian_of_lipschitzWith_one {d : ℕ}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hR : LipschitzWith 1 R)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun w => frobInner (ψ (R w, w - R w)) (liftedHessianMatrix R w)) volume := by
  obtain ⟨r, _hr_pos, hr_zero⟩ := exists_ball_support_lifted hψ_supp
  have hsupp : Function.support (fun w => frobInner (ψ (R w, w - R w)) (liftedHessianMatrix R w)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    intro w hw
    by_contra hnot
    exact hw (by simp [frobInner, hr_zero (R w) w hnot])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hcomp_cont : Continuous (fun w => ψ (R w, w - R w)) :=
    hψ_cont.comp (hR.continuous.prodMk (continuous_id.sub hR.continuous))
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
  have hball_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have : Fact (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤) := ⟨hball_fin⟩
  unfold frobInner
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have hψ_ab : Continuous (fun w => ψ (R w, w - R w) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hcomp_cont)
  refine Integrable.mono' (integrable_const (Mψ * (2 * (d.factorial : ℝ))))
    (hψ_ab.aestronglyMeasurable.mul
      (measurable_liftedHessianMatrix_entry R a b).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hMψ (R w, w - R w) a b)
    (abs_liftedHessianMatrix_le_of_lipschitzWith_one hR w a b) (abs_nonneg _) hMψ_nn

/-- Globally Lipschitz maps on `ℝ^d` send Lebesgue-null sets to Lebesgue-null sets (pure Mathlib,
zero external axioms). -/
lemma lipschitzWith_volume_image_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {N : Set (EuclideanSpace ℝ (Fin d))}
    (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    Measure.euclideanHausdorffMeasure_def] at hN ⊢
  simp only [FunLike.coe_smul, Pi.smul_apply] at hN ⊢
  have hzero : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) N = 0 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hN
    rcases hN with hc0 | hH0
    · exfalso
      have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
        Measure.euclideanHausdorffMeasure_def] at hvol_pos
      simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, hc0,
        zero_mul] at hvol_pos
      exact lt_irrefl (0 : ℝ≥0∞) hvol_pos
    · exact hH0
  have hle := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) N
  rw [hzero, mul_zero] at hle
  rw [nonpos_iff_eq_zero.mp hle, smul_zero]

/-- Set-integral change of variables along an isometry `γ : V → ℝ^d` from a finite-dimensional real
inner product space `V` of dimension `m` into `ℝ^d` with respect to `μHE[m]`. -/
lemma isometry_setIntegral_euclideanHausdorffMeasure {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {γ : V → EuclideanSpace ℝ (Fin d)} (hγ : Isometry γ)
    {m : ℕ} (hm : Module.finrank ℝ V = m)
    (s : Set V) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in γ '' s, F x ∂(μHE[m] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ u in s, F (γ u) ∂volume := by
  subst hm
  have hsub : γ '' s ⊆ Set.range γ := Set.image_subset_range γ s
  have hres : ((μHE[Module.finrank ℝ V] : Measure (EuclideanSpace ℝ (Fin d))).restrict (γ '' s)) =
      ((μHE[Module.finrank ℝ V] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Set.range γ)).restrict (γ '' s) := by
    rw [Measure.restrict_restrict_of_subset hsub]
  change ∫ x, F x ∂((μHE[Module.finrank ℝ V] : Measure _).restrict (γ '' s)) = _
  rw [hres, ← hγ.map_euclideanHausdorffMeasure (d := Module.finrank ℝ V),
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  change ∫ x in γ '' s, F x ∂(volume.map γ) = _
  rw [hγ.isClosedEmbedding.setIntegral_map (γ '' s), hγ.injective.preimage_image s]

/-- **Segment arclength integral identity (`μHE[1]`):**
for any `p q : ℝ^d` and `F : ℝ^d → ℝ`,
`∫ x in segment ℝ p q, F x ∂μHE[1] = ‖q - p‖ * ∫ t in Icc (0 : ℝ) 1, F ((1 - t) • p + t • q)`. -/
lemma setIntegral_segment_euclideanHausdorffMeasure_one {d : ℕ}
    (p q : EuclideanSpace ℝ (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in segment ℝ p q, F x ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ‖q - p‖ * ∫ t in Icc (0 : ℝ) 1, F ((1 - t) • p + t • q) ∂volume := by
  by_cases hpq : p = q
  · subst hpq
    rw [sub_self, norm_zero, zero_mul, segment_same]
    have h0 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) {p} = 0 := by
      have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin d))
        (by norm_num : (0 : ℝ) < (1 : ℕ))
      rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply,
        measure_singleton, smul_zero]
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · set L : ℝ := ‖q - p‖
    have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
    let u : EuclideanSpace ℝ (Fin d) := L⁻¹ • (q - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL_pos, inv_mul_cancel₀ hL_pos.ne']
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => p + s • u
    have hγ_iso : Isometry γ := by
      refine Isometry.of_dist_eq fun s₁ s₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : γ s₁ - γ s₂ = (s₁ - s₂) • u := by dsimp [γ]; module
      rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    have hseg_eq : segment ℝ p q = γ '' Icc (0 : ℝ) L := by
      ext x
      rw [segment_eq_image']
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨L * t, ⟨mul_nonneg hL_pos.le ht0, by nlinarith⟩, ?_⟩
        dsimp only [γ, u]
        rw [smul_smul, mul_assoc, mul_comm t L⁻¹, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
      · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
        refine ⟨s / L, ⟨div_nonneg hs0 hL_pos.le, (div_le_one hL_pos).mpr hsL⟩, ?_⟩
        dsimp only [γ, u]
        rw [smul_smul, div_eq_mul_inv]
    rw [hseg_eq, isometry_setIntegral_euclideanHausdorffMeasure hγ_iso
      (by simp : Module.finrank ℝ ℝ = 1) (Icc 0 L) F]
    have hscale : ∫ s in Icc (0 : ℝ) L, F (γ s) ∂volume =
        L * ∫ t in Icc (0 : ℝ) 1, F (γ (L * t)) ∂volume := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hL_pos.le, ← intervalIntegral.integral_of_le zero_le_one]
      have h1 := intervalIntegral.integral_comp_mul_left (f := fun s => F (γ s)) (a := (0 : ℝ))
        (b := 1) hL_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      rw [h1, mul_inv_cancel_left₀ hL_pos.ne']
    rw [hscale]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    congr 1
    dsimp only [γ, u]
    rw [smul_smul, mul_assoc, mul_comm t L⁻¹, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    module

/-- Orthogonal decomposition linear isometry equivalence `WithLp 2 (Uᗮ × U) ≃ₗᵢ[ℝ] ℝ^d` for any
submodule `U ≤ ℝ^d`. -/
noncomputable def orthogonalProdLinearIsometryEquiv {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (Uᗮ × U) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := fun uv => uv.ofLp.1.1 + uv.ofLp.2.1
    invFun := fun x => WithLp.toLp 2 (Uᗮ.orthogonalProjectionOnto x, U.orthogonalProjectionOnto x)
    map_add' := fun uv₁ uv₂ => by
      change (uv₁.ofLp.1.1 + uv₂.ofLp.1.1) + (uv₁.ofLp.2.1 + uv₂.ofLp.2.1) =
        (uv₁.ofLp.1.1 + uv₁.ofLp.2.1) + (uv₂.ofLp.1.1 + uv₂.ofLp.2.1)
      abel
    map_smul' := fun c uv => by
      change c • uv.ofLp.1.1 + c • uv.ofLp.2.1 = c • (uv.ofLp.1.1 + uv.ofLp.2.1)
      rw [smul_add]
    left_inv := fun uv => by
      apply (WithLp.equiv 2 (Uᗮ × U)).injective
      apply Prod.ext
      · apply Subtype.ext
        change (Uᗮ.orthogonalProjectionOnto (uv.ofLp.1.1 + uv.ofLp.2.1) :
            EuclideanSpace ℝ (Fin d)) = uv.ofLp.1.1
        have h2 : Uᗮ.orthogonalProjectionOnto uv.ofLp.2.1 = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
            (by simp [Submodule.orthogonal_orthogonal])
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uv.ofLp.1, h2,
          add_zero]
      · apply Subtype.ext
        change (U.orthogonalProjectionOnto (uv.ofLp.1.1 + uv.ofLp.2.1) :
            EuclideanSpace ℝ (Fin d)) = uv.ofLp.2.1
        have h1 : U.orthogonalProjectionOnto uv.ofLp.1.1 = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr uv.ofLp.1.2
        rw [map_add, h1, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uv.ofLp.2,
          zero_add]
    right_inv := fun x => by
      change (Uᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) +
          (U.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) = x
      rw [Submodule.orthogonalProjectionOnto_orthogonal]
      exact sub_add_cancel x _
    norm_map' := fun uv => by
      let u1 : EuclideanSpace ℝ (Fin d) := uv.ofLp.1.1
      let u2 : EuclideanSpace ℝ (Fin d) := uv.ofLp.2.1
      change ‖u1 + u2‖ = ‖uv‖
      have horth : ⟪u1, u2⟫ = 0 :=
        (real_inner_comm u2 u1).trans
          (Submodule.inner_right_of_mem_orthogonal uv.ofLp.2.2 uv.ofLp.1.2)
      have hsq : ‖u1 + u2‖ ^ 2 = ‖uv‖ ^ 2 := by
        have h1 : ‖u1 + u2‖ ^ 2 = ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            horth, real_inner_comm u1 u2, horth, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq]
          ring
        rw [h1, WithLp.prod_norm_sq_eq_of_L2]
        rfl
      nlinarith [norm_nonneg (u1 + u2), norm_nonneg uv] }

/-- Translated orthogonal product `(u, v) ↦ p₀ + u + v` is volume-preserving from
`Uᗮ × U` onto `ℝ^d`. -/
lemma orthogonal_prod_measurePreserving {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (p₀ : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun uv : Uᗮ × U => p₀ + uv.1.1 + uv.2.1)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving (@WithLp.toLp 2 (Uᗮ × U)) (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp Uᗮ U
  have h2 : MeasurePreserving (orthogonalProdLinearIsometryEquiv U) volume volume :=
    (orthogonalProdLinearIsometryEquiv U).measurePreserving
  have h3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => p₀ + x) volume volume :=
    measurePreserving_add_left volume p₀
  have hcomp : (fun uv : Uᗮ × U => p₀ + uv.1.1 + uv.2.1) =
      (fun x => p₀ + x) ∘ (orthogonalProdLinearIsometryEquiv U) ∘ (@WithLp.toLp 2 (Uᗮ × U)) := by
    ext uv
    simp [orthogonalProdLinearIsometryEquiv, add_assoc]
  rw [hcomp]
  exact h3.comp (h2.comp h1)

/-- Translated orthogonal product as a homeomorphism `(Uᗮ × U) ≃ₜ ℝ^d`. -/
noncomputable def orthogonalProdHomeomorph {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (p₀ : EuclideanSpace ℝ (Fin d)) :
    (Uᗮ × U) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun uv := p₀ + uv.1.1 + uv.2.1
  invFun x := (Uᗮ.orthogonalProjectionOnto (x - p₀), U.orthogonalProjectionOnto (x - p₀))
  left_inv uv := by
    apply Prod.ext
    · apply Subtype.ext
      have hsub : p₀ + uv.1.1 + uv.2.1 - p₀ = uv.1.1 + uv.2.1 := by abel
      change (Uᗮ.orthogonalProjectionOnto (p₀ + uv.1.1 + uv.2.1 - p₀) :
          EuclideanSpace ℝ (Fin d)) = uv.1.1
      rw [hsub, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uv.1,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (by simp [Submodule.orthogonal_orthogonal]), add_zero]
    · apply Subtype.ext
      have hsub : p₀ + uv.1.1 + uv.2.1 - p₀ = uv.1.1 + uv.2.1 := by abel
      change (U.orthogonalProjectionOnto (p₀ + uv.1.1 + uv.2.1 - p₀) :
          EuclideanSpace ℝ (Fin d)) = uv.2.1
      rw [hsub, map_add, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr uv.1.2,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uv.2, zero_add]
  right_inv x := by
    change p₀ + (Uᗮ.orthogonalProjectionOnto (x - p₀) : EuclideanSpace ℝ (Fin d)) +
      (U.orthogonalProjectionOnto (x - p₀) : EuclideanSpace ℝ (Fin d)) = x
    rw [Submodule.orthogonalProjectionOnto_orthogonal]
    change p₀ + (x - p₀ - (U.orthogonalProjectionOnto (x - p₀) : EuclideanSpace ℝ (Fin d))) +
      (U.orthogonalProjectionOnto (x - p₀) : EuclideanSpace ℝ (Fin d)) = x
    abel
  continuous_toFun :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    (Uᗮ.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)).prodMk
      (U.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))

lemma orthogonalProdHomeomorph_apply {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (p₀ : EuclideanSpace ℝ (Fin d))
    (uv : Uᗮ × U) :
    orthogonalProdHomeomorph U p₀ uv = p₀ + uv.1.1 + uv.2.1 := by rfl

lemma orthogonalProdHomeomorph_measurePreserving {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (p₀ : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (orthogonalProdHomeomorph U p₀) (volume.prod volume) volume := by
  have hfun : (orthogonalProdHomeomorph U p₀ : Uᗮ × U → EuclideanSpace ℝ (Fin d)) =
      fun uv => p₀ + uv.1.1 + uv.2.1 :=
    funext (orthogonalProdHomeomorph_apply U p₀)
  rw [hfun]
  exact orthogonal_prod_measurePreserving U p₀

end SharedHelpers

section LiftedHessianA

private lemma adjugate_conj_unitary' {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ) * D * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ) * D.adjugate * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdet_sq :
      (U : Matrix (Fin d) (Fin d) ℝ).det * (U : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    have h := congrArg Matrix.det hU_mul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h
    exact h
  have hadj_U : (U : Matrix (Fin d) (Fin d) ℝ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h1 := Matrix.mul_adjugate (U : Matrix (Fin d) (Fin d) ℝ)
    have h2 : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ).adjugate) =
        (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ).det • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      congrArg ((U : Matrix (Fin d) (Fin d) ℝ)ᴴ * ·) h1
    rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  have hadj_UH : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ.adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← Matrix.adjugate_conjTranspose, hadj_U, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_UH, hadj_U,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet_sq, one_smul,
    Matrix.mul_assoc]

/-- For a unit vector `u ∈ ℝ^d`, the rank-`(d-1)` orthogonal projector `P = I - u ⊗ u` has
`adj(P) = u ⊗ u` and `det(P) = 0`. -/
lemma adjugate_one_sub_outerProd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (1 - outerProd u u).adjugate = outerProd u u ∧
      (1 - outerProd u u).det = 0 := by
  let P : Matrix (Fin d) (Fin d) ℝ := 1 - outerProd u u
  have hP_mulVec : ∀ v : EuclideanSpace ℝ (Fin d),
      P *ᵥ v.ofLp = (v - ⟪u, v⟫ • u).ofLp := by
    intro v
    dsimp only [P]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext a
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hPu : P *ᵥ u.ofLp = 0 := by
    rw [hP_mulVec u, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]
    rfl
  have hdet0 : P.det = 0 := by
    by_contra hdet
    have hinv := congrArg (P⁻¹ *ᵥ ·) hPu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hu0 : u = 0 := by
      ext a
      exact congrFun hinv a
    rw [hu0, norm_zero] at hu
    norm_num at hu
  refine ⟨?_, hdet0⟩
  have hP_herm : P.IsHermitian := by
    ext a b
    simp [P, Matrix.conjTranspose_apply, Matrix.one_apply, outerProd, eq_comm, mul_comm]
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hP_herm, fun x => ?_⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : x ⬝ᵥ (P *ᵥ x) = ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
      have h1 : x ⬝ᵥ (P *ᵥ x) = ⟪v, v - ⟪u, v⟫ • u⟫ := by
        have hmv := hP_mulVec v
        simp only [v] at hmv
        rw [hmv]
        simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm u v]
      ring
    simp only [star_trivial]
    rw [hv]
    have hcs : |⟪u, v⟫| ≤ ‖v‖ := by
      simpa [hu] using abs_real_inner_le_norm u v
    nlinarith [sq_abs ⟪u, v⟫, norm_nonneg v, abs_nonneg ⟪u, v⟫]
  have hP_idem : Pᵀ * P = P := by
    have hPT : Pᵀ = P := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP_herm.eq
    rw [hPT]
    apply Matrix.toEuclideanLin.injective
    ext v a
    have h1 : Matrix.toEuclideanLin (P * P) v =
        WithLp.toLp 2 (P *ᵥ (P *ᵥ v.ofLp)) := by
      ext j; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have h2 : Matrix.toEuclideanLin P v = WithLp.toLp 2 (P *ᵥ v.ofLp) := rfl
    rw [h1, h2, hP_mulVec v, hP_mulVec (v - ⟪u, v⟫ • u)]
    have horth : ⟪u, v - ⟪u, v⟫ • u⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one, sub_self]
    rw [horth, zero_smul, sub_zero]
  have hadj := adjugate_posSemidef_rank_one_ker hP_psd hu hPu
  suffices hjac : jacobianCodimOne P = 1 by rw [hadj, hjac, one_smul]
  -- Compute `jacobianCodimOne P = √(tr(adj(Pᵀ P))) = √(tr(adj P)) = 1` via spectral theorem
  set U := hP_herm.eigenvectorUnitary
  set ev := hP_herm.eigenvalues
  set b := hP_herm.eigenvectorBasis
  have hspec : P = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h := hP_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have heig_eq : ∀ i : Fin d, ev i • b i = b i - ⟪u, b i⟫ • u := by
    intro i
    ext a
    have h1 := congrFun (hP_herm.mulVec_eigenvectorBasis i) a
    have h2 := congrFun (hP_mulVec (b i)) a
    rw [h2] at h1
    exact h1.symm
  have hev_mul_inner : ∀ i : Fin d, ev i * ⟪u, b i⟫ = 0 := by
    intro i
    have h := congrArg (fun v => ⟪u, v⟫) (heig_eq i)
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self] at h
    exact h
  have hev_zero_or_one : ∀ i : Fin d, ev i = 0 ∨ ev i = 1 := by
    intro i
    by_cases h0 : ev i = 0
    · exact Or.inl h0
    · right
      have hinner0 : ⟪u, b i⟫ = 0 := (mul_eq_zero.mp (hev_mul_inner i)).resolve_left h0
      have hbi := heig_eq i
      rw [hinner0, zero_smul, sub_zero] at hbi
      have hnorm : ‖ev i • b i‖ = ‖b i‖ := congrArg norm hbi
      have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [norm_smul, hb_norm, mul_one, Real.norm_eq_abs] at hnorm
      have hnn : 0 ≤ ev i := hP_psd.eigenvalues_nonneg i
      rwa [abs_of_nonneg hnn] at hnorm
  have hexists_zero : ∃ i₀ : Fin d, ev i₀ = 0 := by
    by_contra hall
    push Not at hall
    have hinner_all : ∀ i : Fin d, ⟪u, b i⟫ = 0 := fun i =>
      (mul_eq_zero.mp (hev_mul_inner i)).resolve_left (hall i)
    have hu0 : u = 0 := by
      have hrep := b.sum_repr' u
      rw [← hrep]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_comm u (b i), hinner_all i, zero_smul]
    rw [hu0, norm_zero] at hu
    norm_num at hu
  obtain ⟨i₀, hi₀⟩ := hexists_zero
  have hunique_zero : ∀ j : Fin d, j ≠ i₀ → ev j = 1 := by
    intro j hj
    rcases hev_zero_or_one j with hj0 | hj1
    · exfalso
      have hbi₀ : b i₀ = ⟪u, b i₀⟫ • u := by
        have h := heig_eq i₀
        rw [hi₀, zero_smul] at h
        exact (sub_eq_zero.mp h.symm)
      have hbj : b j = ⟪u, b j⟫ • u := by
        have h := heig_eq j
        rw [hj0, zero_smul] at h
        exact (sub_eq_zero.mp h.symm)
      have hni₀ : |⟪u, b i₀⟫| = 1 := by
        have h := congrArg norm hbi₀
        rw [b.orthonormal.1 i₀, norm_smul, hu, mul_one, Real.norm_eq_abs] at h
        exact h.symm
      have hnj : |⟪u, b j⟫| = 1 := by
        have h := congrArg norm hbj
        rw [b.orthonormal.1 j, norm_smul, hu, mul_one, Real.norm_eq_abs] at h
        exact h.symm
      have horth : ⟪b i₀, b j⟫ = 0 := b.orthonormal.2 hj.symm
      rw [hbi₀, hbj, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at horth
      have habs : |⟪u, b i₀⟫ * ⟪u, b j⟫| = 0 := by rw [horth, abs_zero]
      rw [abs_mul, hni₀, hnj, mul_one] at habs
      norm_num at habs
    · exact hj1
  unfold jacobianCodimOne
  rw [hP_idem, hspec, adjugate_conj_unitary' U (Matrix.diagonal ev),
    Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.adjugate_diagonal,
    Matrix.trace_diagonal]
  have hsum : ∑ k : Fin d, ∏ l ∈ Finset.univ.erase k, ev l = 1 := by
    rw [Finset.sum_eq_single i₀]
    · refine Finset.prod_eq_one fun l hl => hunique_zero l (Finset.ne_of_mem_erase hl)
    · intro k _ hki₀
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki₀.symm, Finset.mem_univ i₀⟩) hi₀
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum, Real.sqrt_one]

/-- Under positive cell masses (`hw`), three distinct Laguerre cells whose seeds are collinear
have empty triple intersection. -/
lemma collinear_triple_inter_empty {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    {i j k : Fin T.n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdep : ∃ α : ℝ, T.z j - T.z i = α • (T.z k - T.z i)) :
    laguerreCell S.Ω T w i ∩ laguerreCell S.Ω T w j ∩ laguerreCell S.Ω T w k = ∅ := by
  by_contra hne
  obtain ⟨p₀, ⟨hp₀i, hp₀j⟩, hp₀k⟩ := Set.nonempty_iff_ne_empty.mpr hne
  set v₁ := T.z j - T.z i
  set v₂ := T.z k - T.z i
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  have hv₁₂ : v₁ ≠ v₂ := fun h => hjk (T.z_inj (sub_left_inj.mp h))
  obtain ⟨α, hα⟩ := hdep
  have hα0 : α ≠ 0 := fun h0 => hv₁ (by rw [hα, h0, zero_smul])
  have hα1 : α ≠ 1 := fun h1 => hv₁₂ (by rw [hα, h1, one_smul])
  have hp₀_j : ⟪p₀, v₁⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
    laguerreFacet_subset_hyperplane S.Ω T w i j ⟨hp₀i, hp₀j⟩
  have hp₀_k : ⟪p₀, v₂⟫ = (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w k :=
    laguerreFacet_subset_hyperplane S.Ω T w i k ⟨hp₀i, hp₀k⟩
  have hp₀_jk : ⟪p₀, T.z k - T.z j⟫ = (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z j‖ ^ 2) + w j - w k :=
    laguerreFacet_subset_hyperplane S.Ω T w j k ⟨hp₀j, hp₀k⟩
  have hcell_null :
      ∀ m : Fin T.n, laguerreCell S.Ω T w m ⊆ laguerreHyperplane T w i k → False := by
    intro m hsub
    have hvol0 : volume (laguerreCell S.Ω T w m) = 0 :=
      measure_mono_null hsub (volume_laguerreHyperplane_eq_zero T w hik)
    have hμ0 : S.μ (laguerreCell S.Ω T w m) = 0 := by
      have hres : volume.restrict S.Ω (laguerreCell S.Ω T w m) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol0.le)
      have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w m)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    rw [hw m] at hμ0
    exact (ENNReal.ofReal_pos.mpr (T.m_pos m)).ne' hμ0
  rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos
  · refine hcell_null i fun x hxi => ?_
    have h1 : ⟪x - p₀, v₂⟫ ≤ 0 := by
      rw [inner_sub_left, hp₀_k]
      linarith [(laguerreCell_ineq_iff T w i k x).mp (hxi.2 k)]
    have h2 : ⟪x - p₀, v₁⟫ ≤ 0 := by
      rw [inner_sub_left, hp₀_j]
      linarith [(laguerreCell_ineq_iff T w i j x).mp (hxi.2 j)]
    rw [hα, real_inner_smul_right] at h2
    have h3 : 0 ≤ ⟪x - p₀, v₂⟫ := nonneg_of_mul_nonpos_right h2 hα_neg
    have heq : ⟪x - p₀, v₂⟫ = 0 := le_antisymm h1 h3
    rw [inner_sub_left] at heq
    change ⟪x, v₂⟫ = _
    linarith
  · rcases lt_or_gt_of_ne hα1 with hα_lt1 | hα_gt1
    · refine hcell_null j fun x hxj => ?_
      have h1 : 0 ≤ ⟪x - p₀, v₁⟫ := by
        have hle := (laguerreCell_ineq_iff T w j i x).mp (hxj.2 i)
        rw [show T.z i - T.z j = -v₁ by simp [v₁], inner_neg_right] at hle
        rw [inner_sub_left, hp₀_j]
        linarith
      rw [hα, real_inner_smul_right] at h1
      have h1' : 0 ≤ ⟪x - p₀, v₂⟫ := nonneg_of_mul_nonneg_right h1 hα_pos
      have h2 : ⟪x - p₀, T.z k - T.z j⟫ ≤ 0 := by
        rw [inner_sub_left, hp₀_jk]
        linarith [(laguerreCell_ineq_iff T w j k x).mp (hxj.2 k)]
      have hkj : T.z k - T.z j = (1 - α) • v₂ := by
        have : T.z k - T.z j = v₂ - v₁ := by simp [v₁, v₂]
        rw [this, hα, sub_smul, one_smul]
      rw [hkj, real_inner_smul_right] at h2
      have h2' : ⟪x - p₀, v₂⟫ ≤ 0 := nonpos_of_mul_nonpos_right h2 (by linarith)
      have heq : ⟪x - p₀, v₂⟫ = 0 := le_antisymm h2' h1'
      rw [inner_sub_left] at heq
      change ⟪x, v₂⟫ = _
      linarith
    · refine hcell_null k fun x hxk => ?_
      have h1 : 0 ≤ ⟪x - p₀, v₂⟫ := by
        have hle := (laguerreCell_ineq_iff T w k i x).mp (hxk.2 i)
        rw [show T.z i - T.z k = -v₂ by simp [v₂], inner_neg_right] at hle
        rw [inner_sub_left, hp₀_k]
        linarith
      have h2 : ⟪x - p₀, T.z j - T.z k⟫ ≤ 0 := by
        have hle := (laguerreCell_ineq_iff T w k j x).mp (hxk.2 j)
        rw [show T.z j - T.z k = -(T.z k - T.z j) by simp, inner_neg_right] at hle ⊢
        rw [inner_sub_left, hp₀_jk]
        linarith
      have hjk_eq : T.z j - T.z k = (α - 1) • v₂ := by
        have : T.z j - T.z k = v₁ - v₂ := by simp [v₁, v₂]
        rw [this, hα, sub_smul, one_smul]
      rw [hjk_eq, real_inner_smul_right] at h2
      have h2' : ⟪x - p₀, v₂⟫ ≤ 0 := nonpos_of_mul_nonpos_right h2 (by linarith)
      have heq : ⟪x - p₀, v₂⟫ = 0 := le_antisymm h2' h1
      rw [inner_sub_left] at heq
      change ⟪x, v₂⟫ = _
      linarith

/-- Characterization of the subdifferential of `discreteBrenierPotential T w` at an interior point
`x ∈ interior S.Ω`: it equals the convex hull of the active seeds `{T.z i | x ∈ laguerreCell i}`. -/
lemma convexSubdiffOn_discreteBrenierPotential {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    convexSubdiffOn S.Ω (discreteBrenierPotential T w) x =
      convexHull ℝ (T.z '' { i : Fin T.n | x ∈ laguerreCell S.Ω T w i }) := by
  let φN := discreteBrenierPotential T w
  let α : Fin T.n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i y => ⟪y, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i
  let A : Set (Fin T.n) := { i : Fin T.n | x ∈ laguerreCell S.Ω T w i }
  have hxΩ : x ∈ S.Ω := interior_subset hx
  have hα_le : ∀ i y, α i y ≤ φN y := fun i y =>
    Finset.le_sup' (fun j => α j y) (Finset.mem_univ i)
  have hmemA_iff : ∀ i : Fin T.n, i ∈ A ↔ α i x = φN x := by
    intro i
    constructor
    · intro hi
      exact (discreteBrenierPotential_eq_on_cell S.Ω T w i hi).symm
    · intro heq
      refine ⟨hxΩ, fun j => ?_⟩
      rw [laguerreCell_ineq_iff]
      have hle : α j x ≤ α i x := heq ▸ hα_le j x
      dsimp only [α] at hle
      rw [inner_sub_right]
      linarith
  ext p
  constructor
  · intro hp
    by_contra hnot
    have hK_fin : (T.z '' A).Finite := (Set.toFinite A).image T.z
    have hK_closed : IsClosed (convexHull ℝ (T.z '' A)) :=
      (hK_fin.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hK_closed hnot
    let v₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    have hf_eq : ∀ q, f q = ⟪v₀, q⟫ := fun q => by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
        (y := f) (x := q)
      exact h.symm
    let d₀ : EuclideanSpace ℝ (Fin d) := -v₀
    have hd₀_act : ∀ i ∈ A, ⟪d₀, T.z i⟫ < ⟪d₀, p⟫ := by
      intro i hi
      have h1 : f p < f (T.z i) := hfp.trans (hfu (T.z i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))
      rw [hf_eq, hf_eq] at h1
      simp only [d₀, inner_neg_left]
      linarith
    have hcont_ray : Continuous (fun t : ℝ => x + t • d₀) := by fun_prop
    have hev_Ω : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d₀ ∈ S.Ω := by
      have hmem : interior S.Ω ∈ 𝓝 (x + (0 : ℝ) • d₀) := by
        simpa using isOpen_interior.mem_nhds hx
      filter_upwards [nhdsWithin_le_nhds (hcont_ray.continuousAt.preimage_mem_nhds hmem)] with t ht
      exact interior_subset ht
    have hev_inact : ∀ j : Fin T.n, j ∉ A →
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), α j (x + t • d₀) < φN x + t * ⟪p, d₀⟫ := by
      intro j hj
      have hlt : α j x < φN x := lt_of_le_of_ne (hα_le j x) (mt (hmemA_iff j).mpr hj)
      have hcont : Continuous (fun t : ℝ => φN x + t * ⟪p, d₀⟫ - α j (x + t • d₀)) := by
        unfold α; fun_prop
      have hpos : 0 < φN x + (0 : ℝ) * ⟪p, d₀⟫ - α j (x + (0 : ℝ) • d₀) := by
        simpa using sub_pos.mpr hlt
      have hopen := hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
      filter_upwards [nhdsWithin_le_nhds hopen] with t ht
      exact sub_pos.mp ht
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        x + t • d₀ ∈ S.Ω ∧ ∀ j : Fin T.n, α j (x + t • d₀) < φN x + t * ⟪p, d₀⟫ := by
      have hfin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ∀ j ∈ (Finset.univ : Finset (Fin T.n)),
            α j (x + t • d₀) < φN x + t * ⟪p, d₀⟫ := by
        rw [Filter.eventually_all_finset]
        intro j _
        by_cases hj : j ∈ A
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_pos : 0 < t := ht
          have hαj : α j (x + t • d₀) = φN x + t * ⟪d₀, T.z j⟫ := by
            have h1 := (hmemA_iff j).mp hj
            dsimp only [α] at h1 ⊢
            rw [inner_add_left, real_inner_smul_left]
            linarith
          rw [hαj, real_inner_comm d₀ p]
          nlinarith [hd₀_act j hj]
        · exact hev_inact j hj
      filter_upwards [hev_Ω, hfin] with t htΩ htj
      exact ⟨htΩ, fun j => htj j (Finset.mem_univ j)⟩
    obtain ⟨t, htΩ, htj⟩ := hev_all.exists
    have hsup_lt : φN (x + t • d₀) < φN x + t * ⟪p, d₀⟫ := by
      change Finset.univ.sup' Finset.univ_nonempty (fun j => α j (x + t • d₀)) < _
      rw [Finset.sup'_lt_iff]
      intro j _
      exact htj j
    have hsubg := hp.2 (x + t • d₀) htΩ
    rw [add_sub_cancel_left, real_inner_smul_right] at hsubg
    linarith
  · intro hp
    have hconv_sub : Convex ℝ (convexSubdiffOn S.Ω φN x) := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      refine ⟨hxΩ, fun y hy => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hp₁.2 y hy) ha
      have h2 := mul_le_mul_of_nonneg_left (hp₂.2 y hy) hb
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h3 : (a + b) * φN x = φN x := by rw [hab, one_mul]
      have h4 : (a + b) * φN y = φN y := by rw [hab, one_mul]
      linarith
    have hsub : T.z '' A ⊆ convexSubdiffOn S.Ω φN x := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨hxΩ, fun y _ => ?_⟩
      have h1 : φN x = α i x := ((hmemA_iff i).mp hi).symm
      have h2 : α i y = α i x + ⟪T.z i, y - x⟫ := by
        dsimp only [α]
        rw [inner_sub_right, real_inner_comm (T.z i) y, real_inner_comm (T.z i) x]
        ring
      linarith [hα_le i y]
    exact convexHull_min hsub hconv_sub hp

/-- Active Laguerre cell indices at `x`. -/
private noncomputable def activeFinset {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i => x ∈ laguerreCell S.Ω T w i

private lemma mem_activeFinset_iff {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin T.n) :
    i ∈ activeFinset S T w x ↔ x ∈ laguerreCell S.Ω T w i := by
  classical
  simp [activeFinset]

private lemma activeFinset_nonempty {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    (activeFinset S T w x).Nonempty := by
  let f : Fin T.n → ℝ := fun i => quadCost x (T.z i) - w i
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, (mem_activeFinset_iff S T w x i).mpr ⟨hx, fun j => hi j (Finset.mem_univ j)⟩⟩

private lemma fderiv_starProjection_matrix {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ p₀ : EuclideanSpace ℝ (Fin d)} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_open : IsOpen W)
    (hR_eq : ∀ w ∈ W, R w = x₀ + Uᗮ.starProjection (w - p₀))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    fderiv ℝ R w = Uᗮ.starProjection := by
  have h1 : HasFDerivAt (fun y => x₀ + Uᗮ.starProjection (y - p₀)) Uᗮ.starProjection w := by
    have hsub : HasFDerivAt (fun y => y - p₀) (ContinuousLinearMap.id ℝ _) w :=
      (hasFDerivAt_id w).sub_const p₀
    have hcomp := (Uᗮ.starProjection.hasFDerivAt (x := w - p₀)).comp w hsub
    simpa [ContinuousLinearMap.comp_id] using hcomp.const_add x₀
  have hev : R =ᶠ[𝓝 w] fun y => x₀ + Uᗮ.starProjection (y - p₀) :=
    Filter.eventually_of_mem (hW_open.mem_nhds hw) hR_eq
  exact (h1.congr_of_eventuallyEq hev).fderiv

/-- Core orthogonal-product decomposition of the lifted-Hessian piece `RN ⁻¹' F_A` for any nonempty
active index set `A : Finset (Fin T.n)`. -/
private lemma liftedHessian_piece_setup {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (A : Finset (Fin T.n))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior S.Ω ∧ activeFinset S T w x₀ = A)
    {i₀ : Fin T.n} (hi₀ : i₀ ∈ A) :
    let φN := discreteBrenierPotential T w
    let RN := moreauProx S.Ω φN S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
    let F : Set (EuclideanSpace ℝ (Fin d)) := { x ∈ interior S.Ω | activeFinset S T w x = A }
    let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (T.z '' (A : Set (Fin T.n)))
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ((fun j => T.z j - T.z i₀) '' (A : Set (Fin T.n)))
    let Φ := orthogonalProdHomeomorph U (x₀ + T.z i₀)
    let F' : Set Uᗮ := { u : Uᗮ | x₀ + u.1 ∈ F }
    let P' : Set U := { v : U | T.z i₀ + v.1 ∈ P }
    (RN ⁻¹' F = Φ '' (F' ×ˢ P')) ∧
    IsOpen F' ∧
    Convex ℝ P' ∧
    (∀ u ∈ F', ∀ v ∈ P', RN (Φ (u, v)) = x₀ + u.1) ∧
    (∀ y ∈ Φ '' (F' ×ˢ interior P'), RN y = x₀ + Uᗮ.starProjection (y - (x₀ + T.z i₀))) ∧
    ((fun u : Uᗮ => x₀ + u.1) '' F' = F) ∧
    ((fun v : U => T.z i₀ + v.1) '' P' = P) := by
  intro φN RN F P U Φ F' P'
  have hx₀_cell : ∀ j ∈ A, x₀ ∈ laguerreCell S.Ω T w j := fun j hj =>
    (mem_activeFinset_iff S T w x₀ j).mp (hx₀.2 ▸ hj)
  have hsub_F : ∀ x ∈ F, x - x₀ ∈ Uᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, hjA, rfl⟩
      have hj_x : x ∈ laguerreCell S.Ω T w j := (mem_activeFinset_iff S T w x j).mp (hx.2 ▸ hjA)
      have hi₀_x : x ∈ laguerreCell S.Ω T w i₀ := (mem_activeFinset_iff S T w x i₀).mp (hx.2 ▸ hi₀)
      have h1 := laguerreFacet_subset_hyperplane S.Ω T w i₀ j ⟨hi₀_x, hj_x⟩
      have h2 := laguerreFacet_subset_hyperplane S.Ω T w i₀ j ⟨hx₀_cell i₀ hi₀, hx₀_cell j hjA⟩
      rw [real_inner_comm, inner_sub_left, h1, h2, sub_self]
    | zero => rw [inner_zero_left]
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  have hsub_P : ∀ p ∈ P, p - T.z i₀ ∈ U := by
    intro p hp
    have hconv : Convex ℝ { q : EuclideanSpace ℝ (Fin d) | q - T.z i₀ ∈ U } := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      change a • q₁ + b • q₂ - T.z i₀ ∈ U
      have hrew : a • q₁ + b • q₂ - T.z i₀ = a • (q₁ - T.z i₀) + b • (q₂ - T.z i₀) := by
        calc
          a • q₁ + b • q₂ - T.z i₀
            = a • q₁ + b • q₂ - (a + b) • T.z i₀ := by rw [hab, one_smul]
          _ = a • (q₁ - T.z i₀) + b • (q₂ - T.z i₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      rw [hrew]
      exact U.add_mem (U.smul_mem a hq₁) (U.smul_mem b hq₂)
    have hgen : T.z '' (A : Set (Fin T.n)) ⊆ { q | q - T.z i₀ ∈ U } := by
      rintro _ ⟨j, hjA, rfl⟩
      exact Submodule.subset_span ⟨j, hjA, rfl⟩
    exact convexHull_min hgen hconv hp
  have hRN_Phi : ∀ u ∈ F', ∀ v ∈ P', RN (Φ (u, v)) = x₀ + u.1 := by
    intro u hu v hv
    have hx_mem : x₀ + u.1 ∈ interior S.Ω := hu.1
    have hsubg : T.z i₀ + v.1 ∈ convexSubdiffOn S.Ω φN (x₀ + u.1) := by
      rw [convexSubdiffOn_discreteBrenierPotential S T w hx_mem]
      have hset : { i : Fin T.n | x₀ + u.1 ∈ laguerreCell S.Ω T w i } = (A : Set (Fin T.n)) := by
        ext i
        rw [Set.mem_ofPred_eq, ← mem_activeFinset_iff S T w (x₀ + u.1) i, hu.2, Finset.mem_coe]
      rw [hset]
      exact hv
    have hdiff : Φ (u, v) - (x₀ + u.1) = T.z i₀ + v.1 := by
      rw [orthogonalProdHomeomorph_apply]
      abel
    have hsubg' : ∀ y ∈ S.Ω, φN (x₀ + u.1) + ⟪Φ (u, v) - (x₀ + u.1), y - (x₀ + u.1)⟫ ≤ φN y := by
      rw [hdiff]
      exact hsubg.2
    exact (subgradient_iff_moreauProx_eq S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
      (interior_subset hx_mem) (Φ (u, v))).mp hsubg'
  have hpre_eq : RN ⁻¹' F = Φ '' (F' ×ˢ P') := by
    ext y
    constructor
    · intro hy
      have hx_in : RN y ∈ interior S.Ω := hy.1
      have hsubg : y - RN y ∈ convexSubdiffOn S.Ω φN (RN y) := by
        refine ⟨interior_subset hx_in, ?_⟩
        exact (subgradient_iff_moreauProx_eq S.isCompact_Ω S.nonempty_Ω
          (discreteBrenierPotential_continuous T w).continuousOn
          (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
          (interior_subset hx_in) y).mpr rfl
      rw [convexSubdiffOn_discreteBrenierPotential S T w hx_in] at hsubg
      have hset : { i : Fin T.n | RN y ∈ laguerreCell S.Ω T w i } = (A : Set (Fin T.n)) := by
        ext i
        rw [Set.mem_ofPred_eq, ← mem_activeFinset_iff S T w (RN y) i, hy.2, Finset.mem_coe]
      rw [hset] at hsubg
      let u : Uᗮ := ⟨RN y - x₀, hsub_F (RN y) hy⟩
      let v : U := ⟨(y - RN y) - T.z i₀, hsub_P (y - RN y) hsubg⟩
      refine ⟨(u, v), ⟨?_, ?_⟩, ?_⟩
      · change x₀ + (RN y - x₀) ∈ F
        simpa using hy
      · change T.z i₀ + ((y - RN y) - T.z i₀) ∈ P
        simpa using hsubg
      · rw [orthogonalProdHomeomorph_apply]
        change (x₀ + T.z i₀) + (RN y - x₀) + ((y - RN y) - T.z i₀) = y
        abel
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      change RN (Φ (u, v)) ∈ F
      rw [hRN_Phi u hu v hv]
      exact hu
  have hF'_open : IsOpen F' := by
    let O : Set (EuclideanSpace ℝ (Fin d)) :=
      interior S.Ω ∩ ⋂ j ∈ (Aᶜ : Finset (Fin T.n)), (laguerreCell S.Ω T w j)ᶜ
    have hO_open : IsOpen O :=
      isOpen_interior.inter (Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun j _ =>
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j).isOpen_compl)
    have hF'_eq : F' = (fun u : Uᗮ => x₀ + u.1) ⁻¹' O := by
      ext u
      constructor
      · intro hu
        refine ⟨hu.1, Set.mem_iInter₂.mpr fun j hj hcell => ?_⟩
        have hjA : j ∈ A := hu.2 ▸ (mem_activeFinset_iff S T w (x₀ + u.1) j).mpr hcell
        exact (Finset.mem_compl.mp hj) hjA
      · intro hu
        rcases hu with ⟨hint, hcompl⟩
        refine ⟨hint, ?_⟩
        obtain ⟨m, hm⟩ := activeFinset_nonempty S T w (interior_subset hint)
        have hm_cell : x₀ + u.1 ∈ laguerreCell S.Ω T w m :=
          (mem_activeFinset_iff S T w (x₀ + u.1) m).mp hm
        have hmA : m ∈ A := by
          by_contra hm_not
          exact (Set.mem_iInter₂.mp hcompl m (Finset.mem_compl.mpr hm_not)) hm_cell
        ext j
        rw [mem_activeFinset_iff]
        constructor
        · intro hj_cell
          by_contra hj_not
          exact (Set.mem_iInter₂.mp hcompl j (Finset.mem_compl.mpr hj_not)) hj_cell
        · intro hjA
          refine ⟨interior_subset hint, fun l => ?_⟩
          have hdiff_U : T.z j - T.z m ∈ U := by
            have h1 : T.z j - T.z i₀ ∈ U := Submodule.subset_span ⟨j, hjA, rfl⟩
            have h2 : T.z m - T.z i₀ ∈ U := Submodule.subset_span ⟨m, hmA, rfl⟩
            have hsub : T.z j - T.z m = (T.z j - T.z i₀) - (T.z m - T.z i₀) := by abel
            rw [hsub]
            exact U.sub_mem h1 h2
          have horth : ⟪u.1, T.z j - T.z m⟫ = 0 :=
            (real_inner_comm (T.z j - T.z m) u.1).trans
              (Submodule.inner_right_of_mem_orthogonal hdiff_U u.2)
          have hhyper : ⟪x₀, T.z j - T.z m⟫ =
              (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z m‖ ^ 2) + w m - w j :=
            laguerreFacet_subset_hyperplane S.Ω T w m j ⟨hx₀_cell m hmA, hx₀_cell j hjA⟩
          have hcost_eq : quadCost (x₀ + u.1) (T.z j) - w j =
              quadCost (x₀ + u.1) (T.z m) - w m := by
            unfold quadCost
            rw [norm_sub_sq_real, norm_sub_sq_real, inner_add_left, inner_add_left]
            rw [inner_sub_right] at horth hhyper
            linarith
          rw [hcost_eq]
          exact hm_cell.2 l
    rw [hF'_eq]
    exact hO_open.preimage (continuous_const.add continuous_subtype_val)
  have hP'_conv : Convex ℝ P' := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change T.z i₀ + (a • v₁ + b • v₂).1 ∈ P
    have hrew : T.z i₀ + (a • v₁ + b • v₂).1 = a • (T.z i₀ + v₁.1) + b • (T.z i₀ + v₂.1) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      have h1 : (a + b) • T.z i₀ = T.z i₀ := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc
        T.z i₀ + (a • v₁.1 + b • v₂.1)
          = (a • T.z i₀ + b • T.z i₀) + (a • v₁.1 + b • v₂.1) := by rw [h1]
        _ = a • T.z i₀ + a • v₁.1 + (b • T.z i₀ + b • v₂.1) := by abel
    rw [hrew]
    exact (convex_convexHull ℝ _) hv₁ hv₂ ha hb hab
  have hRN_proj : ∀ y ∈ Φ '' (F' ×ˢ interior P'),
      RN y = x₀ + Uᗮ.starProjection (y - (x₀ + T.z i₀)) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [hRN_Phi u hu v (interior_subset hv), orthogonalProdHomeomorph_apply]
    have hsub : (x₀ + T.z i₀) + u.1 + v.1 - (x₀ + T.z i₀) = u.1 + v.1 := by abel
    rw [hsub, map_add]
    have h1 : Uᗮ.starProjection u.1 = u.1 := by
      change (Uᗮ.orthogonalProjectionOnto u.1 : EuclideanSpace ℝ (Fin d)) = u.1
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
    have h2 : Uᗮ.starProjection v.1 = 0 := by
      change (Uᗮ.orthogonalProjectionOnto v.1 : EuclideanSpace ℝ (Fin d)) = 0
      have hv0 : Uᗮ.orthogonalProjectionOnto v.1 = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (by simp [Submodule.orthogonal_orthogonal])
      rw [hv0]; rfl
    rw [h1, h2, add_zero]
  have himg_F : (fun u : Uᗮ => x₀ + u.1) '' F' = F := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      exact ⟨⟨x - x₀, hsub_F x hx⟩, by simpa [F'] using hx, by simp⟩
  have himg_P : (fun v : U => T.z i₀ + v.1) '' P' = P := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hp
      exact ⟨⟨p - T.z i₀, hsub_P p hp⟩, by simpa [P'] using hp, by simp⟩
  exact ⟨hpre_eq, hF'_open, hP'_conv, hRN_Phi, hRN_proj, himg_F, himg_P⟩

/-- For any `A : Finset (Fin T.n)` with `A.card ≠ 2`, the lifted-Hessian integral of `RN` over
`RN ⁻¹' {x ∈ int Ω | active x = A}` vanishes. -/
private lemma liftedHessian_discrete_piece_zero {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (A : Finset (Fin T.n)) (hcard : A.card ≠ 2)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    let φN := discreteBrenierPotential T w
    let RN := moreauProx S.Ω φN S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
    ∫ y in RN ⁻¹' { x ∈ interior S.Ω | activeFinset S T w x = A },
      frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume = 0 := by
  intro φN RN
  set F : Set (EuclideanSpace ℝ (Fin d)) := { x ∈ interior S.Ω | activeFinset S T w x = A }
  rcases Set.eq_empty_or_nonempty F with hF_emp | ⟨x₀, hx₀⟩
  · simp [hF_emp]
  have hA_ne : A.Nonempty := by
    rw [← hx₀.2]
    exact activeFinset_nonempty S T w (interior_subset hx₀.1)
  obtain ⟨i₀, hi₀⟩ := hA_ne
  obtain ⟨hpre_eq, hF'_open, hP'_conv, _, hRN_proj, _, _⟩ :=
    liftedHessian_piece_setup S T w A hx₀ hi₀
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun j => T.z j - T.z i₀) '' (A : Set (Fin T.n)))
  set Φ := orthogonalProdHomeomorph U (x₀ + T.z i₀)
  set F' : Set Uᗮ := { u : Uᗮ | x₀ + u.1 ∈ F }
  set P' : Set U := { v : U | T.z i₀ + v.1 ∈ convexHull ℝ (T.z '' (A : Set (Fin T.n))) }
  set W₀ : Set (EuclideanSpace ℝ (Fin d)) := Φ '' (F' ×ˢ interior P')
  have hW₀_open : IsOpen W₀ := Φ.isOpenMap _ (hF'_open.prod isOpen_interior)
  -- Show `volume (RN ⁻¹' F \ W₀) = 0` via `Convex.addHaar_frontier`
  have hdiff_null : volume (RN ⁻¹' F \ W₀) = 0 := by
    have hsub : RN ⁻¹' F \ W₀ ⊆ Φ '' (F' ×ˢ frontier P') := by
      intro y ⟨hy1, hy2⟩
      rw [hpre_eq] at hy1
      rcases hy1 with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      refine ⟨(u, v), ⟨hu, subset_closure hv, fun hv_int => hy2 ⟨(u, v), ⟨hu, hv_int⟩, rfl⟩⟩, rfl⟩
    have hmp := orthogonalProdHomeomorph_measurePreserving U (x₀ + T.z i₀)
    have hvol_img : volume (Φ '' (F' ×ˢ frontier P')) = 0 := by
      have hpre_img : Φ ⁻¹' (Φ '' (F' ×ˢ frontier P')) = F' ×ˢ frontier P' :=
        Φ.injective.preimage_image _
      have hm : MeasurableSet (Φ '' (F' ×ˢ frontier P')) :=
        Φ.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
          (hF'_open.measurableSet.prod isClosed_frontier.measurableSet)
      rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre_img, Measure.prod_prod,
        hP'_conv.addHaar_frontier volume, mul_zero]
    exact measure_mono_null hsub hvol_img
  -- Show `liftedHessianMatrix RN y = 0` everywhere on `W₀`
  have hmat_zero : ∀ y ∈ W₀, liftedHessianMatrix RN y = 0 := by
    intro y hy
    have hfd : fderiv ℝ RN y = Uᗮ.starProjection :=
      fderiv_starProjection_matrix U hW₀_open hRN_proj hy
    have hmat_lin : ∀ v : EuclideanSpace ℝ (Fin d),
        Matrix.toEuclideanLin (fderivMatrix RN y) v = Uᗮ.starProjection v := fun v => by
      rw [toEuclideanLin_fderivMatrix, hfd]
    have hcard_cases : A.card = 1 ∨ 3 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      omega
    rcases hcard_cases with h1 | h3
    · -- `A = {i₀}`, so `U = ⊥`, `Uᗮ = ⊤`, `fderivMatrix RN y = 1`, `liftedHessianMatrix = 0`
      have hA_eq : A = {i₀} := Finset.card_eq_one.mp h1 |>.imp (fun a ha => by
        have : i₀ ∈ ({a} : Finset (Fin T.n)) := ha ▸ hi₀
        rw [Finset.mem_singleton] at this
        subst this; exact ha) |>.elim fun _ h => h
      have hU_bot : U = ⊥ := by
        rw [eq_bot_iff]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hjA, rfl⟩
        have hji : j = i₀ := Finset.mem_singleton.mp (hA_eq ▸ hjA)
        subst hji
        simp
      have hmat_one : fderivMatrix RN y = 1 := by
        apply Matrix.toEuclideanLin.injective
        ext v a
        rw [hmat_lin v]
        have hv_mem : v ∈ Uᗮ := by rw [hU_bot]; simp
        have hproj : Uᗮ.starProjection v = v := by
          change (Uᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) = v
          exact congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v, hv_mem⟩ : Uᗮ))
        rw [hproj]
        simp [Matrix.toEuclideanLin]
      dsimp only [liftedHessianMatrix]
      rw [hmat_one, Matrix.adjugate_one, Matrix.det_one, one_smul, sub_self]
    · -- `3 ≤ A.card`: pick distinct `i₀, j, k ∈ A`; collinearity is impossible, so `2 ≤ finrank U`
      have h2_erase : 2 ≤ (A.erase i₀).card := by
        rw [Finset.card_erase_of_mem hi₀]; omega
      obtain ⟨j, hj_er, k, hk_er, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.erase i₀).card)
      have hjA : j ∈ A := Finset.mem_of_mem_erase hj_er
      have hkA : k ∈ A := Finset.mem_of_mem_erase hk_er
      have hij : i₀ ≠ j := (Finset.ne_of_mem_erase hj_er).symm
      have hik : i₀ ≠ k := (Finset.ne_of_mem_erase hk_er).symm
      set v₁ : EuclideanSpace ℝ (Fin d) := T.z j - T.z i₀
      set v₂ : EuclideanSpace ℝ (Fin d) := T.z k - T.z i₀
      have hv₁_U : v₁ ∈ U := Submodule.subset_span ⟨j, hjA, rfl⟩
      have hv₂_U : v₂ ∈ U := Submodule.subset_span ⟨k, hkA, rfl⟩
      have hnot_dep : ¬ ∃ α : ℝ, v₁ = α • v₂ := by
        intro hdep
        have hemp := collinear_triple_inter_empty S T w hw hij hik hjk hdep
        have hx_i : x₀ ∈ laguerreCell S.Ω T w i₀ :=
          (mem_activeFinset_iff S T w x₀ i₀).mp (hx₀.2 ▸ hi₀)
        have hx_j : x₀ ∈ laguerreCell S.Ω T w j :=
          (mem_activeFinset_iff S T w x₀ j).mp (hx₀.2 ▸ hjA)
        have hx_k : x₀ ∈ laguerreCell S.Ω T w k :=
          (mem_activeFinset_iff S T w x₀ k).mp (hx₀.2 ▸ hkA)
        have hx_in : x₀ ∈ (∅ : Set _) := hemp ▸ ⟨⟨hx_i, hx_j⟩, hx_k⟩
        exact hx_in
      have hv₂_ne : v₂ ≠ 0 := sub_ne_zero.mpr (fun h => hik (T.z_inj h.symm))
      have hli : LinearIndependent ℝ ![v₁, v₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg0 : g 0 = 0 := by
          by_contra h0
          apply hnot_dep
          refine ⟨-(g 1 / g 0), ?_⟩
          have h1 : g 0 • v₁ = -(g 1 • v₂) := eq_neg_of_add_eq_zero_left hg
          calc
            v₁ = (g 0)⁻¹ • (g 0 • v₁) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = (g 0)⁻¹ • (-(g 1 • v₂)) := by rw [h1]
            _ = -(g 1 / g 0) • v₂ := by
                rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_right hv₂_ne
        intro a
        fin_cases a
        · exact hg0
        · exact hg1
      -- `fderivMatrix RN y` is symmetric with `U ≤ ker` and `2 ≤ finrank U`
      let M : Matrix (Fin d) (Fin d) ℝ := fderivMatrix RN y
      have hM_herm : M.IsHermitian := by
        rw [← Matrix.isSymmetric_toEuclideanLin_iff]
        intro u v
        rw [hmat_lin u, hmat_lin v]
        have hu_dec : u = Uᗮ.starProjection u + U.starProjection u := by
          have h := Submodule.orthogonalProjectionOnto_orthogonal (K := U) u
          have h1 : (Uᗮ.orthogonalProjectionOnto u : EuclideanSpace ℝ (Fin d)) =
              u - U.starProjection u := congrArg Subtype.val h
          change u = (Uᗮ.orthogonalProjectionOnto u : EuclideanSpace ℝ (Fin d)) +
            U.starProjection u
          rw [h1]; abel
        have hv_dec : v = Uᗮ.starProjection v + U.starProjection v := by
          have h := Submodule.orthogonalProjectionOnto_orthogonal (K := U) v
          have h1 : (Uᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) =
              v - U.starProjection v := congrArg Subtype.val h
          change v = (Uᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) +
            U.starProjection v
          rw [h1]; abel
        have horth1 : ⟪Uᗮ.starProjection u, U.starProjection v⟫ = 0 :=
          (real_inner_comm _ _).trans
            (Submodule.inner_right_of_mem_orthogonal (U.orthogonalProjectionOnto v).2
              (Uᗮ.orthogonalProjectionOnto u).2)
        have horth2 : ⟪U.starProjection u, Uᗮ.starProjection v⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (U.orthogonalProjectionOnto u).2
            (Uᗮ.orthogonalProjectionOnto v).2
        conv_lhs => rw [hv_dec]
        conv_rhs => rw [hu_dec]
        rw [inner_add_right, inner_add_left, horth1, horth2, add_zero]
      have hker_U : ∀ u ∈ U, M *ᵥ u.ofLp = 0 := by
        intro u hu
        have h1 : Matrix.toEuclideanLin M u = 0 := by
          rw [hmat_lin u]
          change (Uᗮ.orthogonalProjectionOnto u : EuclideanSpace ℝ (Fin d)) = 0
          have h0 : Uᗮ.orthogonalProjectionOnto u = 0 :=
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
              (by simp [Submodule.orthogonal_orthogonal, hu])
          rw [h0]; rfl
        ext a
        exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp a) h1
      have hli_ker : LinearIndependent ℝ
          (![ (⟨v₁.ofLp, hker_U v₁ hv₁_U⟩ : M.mulVecLin.ker),
              (⟨v₂.ofLp, hker_U v₂ hv₂_U⟩ : M.mulVecLin.ker) ]) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hvec : g 0 • v₁ + g 1 • v₂ = 0 := by
          ext a
          have h := congrFun (congrArg Subtype.val hg) a
          simpa [Fin.sum_univ_two] using h
        have := Fintype.linearIndependent_iff.mp hli g (by simpa [Fin.sum_univ_two] using hvec)
        exact this
      have hfin_ker : 2 ≤ Module.finrank ℝ M.mulVecLin.ker := by
        have h := hli_ker.fintype_card_le_finrank
        simpa using h
      have hadj0 : M.adjugate = 0 := adjugate_eq_zero_of_two_le_finrank_ker hM_herm hfin_ker
      have hdet0 : M.det = 0 := by
        by_contra hdet
        have hinv := congrArg (M⁻¹ *ᵥ ·) (hker_U v₂ hv₂_U)
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
        exact hv₂_ne (by ext a; exact congrFun hinv a)
      dsimp only [liftedHessianMatrix]
      change M.adjugate - M.det • (1 : Matrix (Fin d) (Fin d) ℝ) = 0
      rw [hadj0, hdet0, zero_smul, sub_zero]
  -- Conclude integral over `RN ⁻¹' F` is `0` since integrand vanishes a.e. on `RN ⁻¹' F`
  refine integral_eq_zero_of_ae ?_
  have hae_W₀ : ∀ᵐ y ∂(volume.restrict (RN ⁻¹' F)), y ∈ W₀ := by
    rw [ae_restrict_iff' (by
      have hF_meas : MeasurableSet F := by
        have hF_eq : F = interior S.Ω ∩ (⋂ i ∈ A, laguerreCell S.Ω T w i) ∩
            (⋂ j ∈ (Aᶜ : Finset (Fin T.n)), (laguerreCell S.Ω T w j)ᶜ) := by
          ext x
          simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_compl,
            Set.mem_ofPred_eq, Finset.ext_iff, mem_activeFinset_iff]
          constructor
          · rintro ⟨hint, heq⟩
            exact ⟨⟨hint, fun i hi => (heq i).mpr hi⟩, fun j hj hcell => hj ((heq j).mp hcell)⟩
          · rintro ⟨⟨hint, hin⟩, hout⟩
            refine ⟨hint, fun i => ⟨fun hi => ?_, fun hi => hin i hi⟩⟩
            by_contra hnot
            exact hout i hnot hi
        rw [hF_eq]
        exact (isOpen_interior.measurableSet.inter (Finset.measurableSet_biInter _ fun i _ =>
          (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)).inter
          (Finset.measurableSet_biInter _ fun j _ =>
            (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j).measurableSet.compl)
      exact (moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω
        (discreteBrenierPotential_continuous T w).continuousOn
        (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)).continuous.measurable hF_meas)]
    rw [ae_iff]
    have hsub : { y | ¬ (y ∈ RN ⁻¹' F → y ∈ W₀) } = RN ⁻¹' F \ W₀ := by
      ext y; simp [not_imp]
    rw [hsub]
    exact hdiff_null
  filter_upwards [hae_W₀] with y hy
  simp [hmat_zero y hy, frobInner]

/-- For distinct seeds `i ≠ j`, the lifted-Hessian integral of `RN` over
`RN ⁻¹' {x ∈ int Ω | active x = {i, j}}` equals the facet-times-segment surface integral
`∫_{F^{ij}} ∫_{[z^i, z^j]} ψ(x, p) : (n^{ij} ⊗ n^{ij}) dμHE[1] dμHE[d-1]`. -/
private lemma liftedHessian_discrete_piece_pair {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    {i j : Fin T.n} (hij : i ≠ j)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ)
    (hψ_sub : tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ) :
    let φN := discreteBrenierPotential T w
    let RN := moreauProx S.Ω φN S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
    ∫ y in RN ⁻¹' { x ∈ interior S.Ω | activeFinset S T w x = ({i, j} : Finset (Fin T.n)) },
      frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume =
      ∫ x in laguerreFacet S.Ω T w i j,
        (∫ p in segment ℝ (T.z i) (T.z j),
          frobInner (ψ (x, p)) (outerProd (facetNormal T i j) (facetNormal T i j))
          ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  intro φN RN
  set A : Finset (Fin T.n) := {i, j}
  set F : Set (EuclideanSpace ℝ (Fin d)) := { x ∈ interior S.Ω | activeFinset S T w x = A }
  set n : EuclideanSpace ℝ (Fin d) := facetNormal T i j
  have hn_norm : ‖n‖ = 1 := norm_facetNormal T hij
  -- First prove the RHS integral over `laguerreFacet S.Ω T w i j` equals the integral over `F`
  have hrhs_eq_F :
      ∫ x in laguerreFacet S.Ω T w i j,
        (∫ p in segment ℝ (T.z i) (T.z j),
          frobInner (ψ (x, p)) (outerProd n n)
          ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ x in F,
        (∫ p in segment ℝ (T.z i) (T.z j),
          frobInner (ψ (x, p)) (outerProd n n)
          ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h1 :
        ∫ x in laguerreFacet S.Ω T w i j,
          (∫ p in segment ℝ (T.z i) (T.z j),
            frobInner (ψ (x, p)) (outerProd n n)
            ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ x in laguerreFacet S.Ω T w i j ∩ interior S.Ω,
          (∫ p in segment ℝ (T.z i) (T.z j),
            frobInner (ψ (x, p)) (outerProd n n)
            ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      symm
      have hfac_meas : MeasurableSet (laguerreFacet S.Ω T w i j) :=
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
          (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet
      rw [← integral_indicator (hfac_meas.inter isOpen_interior.measurableSet),
        ← integral_indicator hfac_meas]
      congr 1
      ext x
      by_cases hxF : x ∈ laguerreFacet S.Ω T w i j
      · by_cases hxI : x ∈ interior S.Ω
        · simp [hxF, hxI]
        · have hψ0 : ∀ p, ψ (x, p) = 0 := fun p =>
            image_eq_zero_of_notMem_tsupport fun hmem => hxI (hψ_sub hmem).1
          simp [hxF, hxI, hψ0, frobInner]
      · simp [hxF]
    rw [h1]
    refine setIntegral_congr_set ?_
    have hF_sub : F ⊆ laguerreFacet S.Ω T w i j ∩ interior S.Ω := by
      intro x ⟨hint, heq⟩
      have hi_in : x ∈ laguerreCell S.Ω T w i :=
        (mem_activeFinset_iff S T w x i).mp (heq.symm ▸ (Finset.mem_insert_self i {j} : i ∈ A))
      have hj_in : x ∈ laguerreCell S.Ω T w j :=
        (mem_activeFinset_iff S T w x j).mp
          (heq.symm ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j) : j ∈ A))
      exact ⟨⟨hi_in, hj_in⟩, hint⟩
    have hdiff_sub : (laguerreFacet S.Ω T w i j ∩ interior S.Ω) \ F ⊆
        ⋃ k ∈ (Finset.univ.erase i).erase j,
          (laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) := by
      intro x ⟨⟨⟨hxi, hxj⟩, hint⟩, hx_not⟩
      have hne_A : activeFinset S T w x ≠ A := fun heq => hx_not ⟨hint, heq⟩
      have hA_sub : A ⊆ activeFinset S T w x := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact (mem_activeFinset_iff S T w x m).mpr hxi
        · rcases Finset.mem_singleton.mp hm' with rfl
          exact (mem_activeFinset_iff S T w x m).mpr hxj
      have hstrict : A ⊂ activeFinset S T w x :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hne_A.symm⟩
      obtain ⟨k, hk_act, hk_notA⟩ := Finset.exists_of_ssubset hstrict
      have hki : k ≠ i := fun h => hk_notA (h ▸ Finset.mem_insert_self i {j})
      have hkj : k ≠ j := fun h =>
        hk_notA (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hxk : x ∈ laguerreCell S.Ω T w k := (mem_activeFinset_iff S T w x k).mp hk_act
      have hk_mem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
      exact Set.mem_biUnion hk_mem ⟨⟨hxi, hxj⟩, ⟨hxi, hxk⟩⟩
    have hdiff_null :
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          ((laguerreFacet S.Ω T w i j ∩ interior S.Ω) \ F) = 0 := by
      refine measure_mono_null hdiff_sub ?_
      rw [← nonpos_iff_eq_zero]
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hzero : ∀ k ∈ (Finset.univ.erase i).erase j,
          (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) = 0 := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        exact facet_triple_inter_hausdorff_zero S T w hw hij hki.symm hkj.symm
      rw [Finset.sum_eq_zero hzero]
    exact ae_eq_set.mpr ⟨hdiff_null, by
      rw [Set.sdiff_eq_empty.mpr hF_sub, measure_empty]⟩
  rw [hrhs_eq_F]
  rcases Set.eq_empty_or_nonempty F with hF_emp | ⟨x₀, hx₀⟩
  · simp [hF_emp]
  have hiA : i ∈ A := Finset.mem_insert_self i {j}
  obtain ⟨hpre_eq, hF'_open, hP'_conv, hRN_Phi, hRN_proj, himg_F, himg_P⟩ :=
    liftedHessian_piece_setup S T w A hx₀ hiA
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun m => T.z m - T.z i) '' (A : Set (Fin T.n)))
  set Φ := orthogonalProdHomeomorph U (x₀ + T.z i)
  set F' : Set Uᗮ := { u : Uᗮ | x₀ + u.1 ∈ F }
  set P' : Set U := { v : U | T.z i + v.1 ∈ convexHull ℝ (T.z '' (A : Set (Fin T.n))) }
  set W₀ : Set (EuclideanSpace ℝ (Fin d)) := Φ '' (F' ×ˢ interior P')
  have hW₀_open : IsOpen W₀ := Φ.isOpenMap _ (hF'_open.prod isOpen_interior)
  -- Identify `U = ℝ ∙ n` (1-dimensional) and `P = segment ℝ (T.z i) (T.z j)`
  have hU_eq : U = Submodule.span ℝ ({n} : Set (EuclideanSpace ℝ (Fin d))) := by
    have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
    have hnorm_pos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hkA, rfl⟩
      dsimp only
      rcases Finset.mem_insert.mp hkA with hki | hk'
      · rw [hki, sub_self]; exact Submodule.zero_mem _
      · have hkj : k = j := Finset.mem_singleton.mp hk'
        rw [hkj]
        have hrew : T.z j - T.z i = ‖T.z j - T.z i‖ • n := by
          simp [n, facetNormal, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
        rw [hrew]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton n))
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      have hmem : T.z j - T.z i ∈ U :=
        Submodule.subset_span ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j), rfl⟩
      exact U.smul_mem (‖T.z j - T.z i‖⁻¹) hmem
  have hP_eq : convexHull ℝ (T.z '' (A : Set (Fin T.n))) = segment ℝ (T.z i) (T.z j) := by
    have himg : T.z '' (A : Set (Fin T.n)) = {T.z i, T.z j} := by
      ext p; simp [A]
    rw [himg, convexHull_pair]
  have hseg_comp : IsCompact (segment ℝ (T.z i) (T.z j)) := by
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({T.z i, T.z j} : Set _))
  have hfin_U : Module.finrank ℝ U = 1 := by
    rw [hU_eq]
    exact finrank_span_singleton (by
      intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm)
  have hfin_Uorth : Module.finrank ℝ Uᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    rw [hfin_U, finrank_euclideanSpace_fin] at hsum
    omega
  -- On `W₀`, `liftedHessianMatrix RN y = outerProd n n`
  have hmat_on_W₀ : ∀ y ∈ W₀, liftedHessianMatrix RN y = outerProd n n := by
    intro y hy
    have hfd : fderiv ℝ RN y = Uᗮ.starProjection :=
      fderiv_starProjection_matrix U hW₀_open hRN_proj hy
    have hmat_eq : fderivMatrix RN y = 1 - outerProd n n := by
      apply Matrix.toEuclideanLin.injective
      ext v a
      rw [toEuclideanLin_fderivMatrix, hfd]
      have hproj : Uᗮ.starProjection v = v - ⟪n, v⟫ • n := by
        have hdecomp := Submodule.orthogonalProjectionOnto_orthogonal (K := U) v
        change (Uᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) = _
        rw [hdecomp]
        change v - (U.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) = v - ⟪n, v⟫ • n
        suffices hU_proj : (U.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) = ⟪n, v⟫ • n by
          rw [hU_proj]
        have hmem_U : ⟪n, v⟫ • n ∈ U := by
          rw [hU_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton n))
        have horth : v - ⟪n, v⟫ • n ∈ Uᗮ := by
          rw [hU_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm, one_pow,
            mul_one, real_inner_comm n v, sub_self]
        have h1 : U.orthogonalProjectionOnto v =
            U.orthogonalProjectionOnto (⟪n, v⟫ • n + (v - ⟪n, v⟫ • n)) := by
          rw [add_sub_cancel]
        rw [h1, map_add,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨⟪n, v⟫ • n, hmem_U⟩ : U),
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth, add_zero]
      rw [hproj]
      have hrhs : (Matrix.toEuclideanLin (1 - outerProd n n) v).ofLp a =
          ((1 - outerProd n n) *ᵥ v.ofLp) a := rfl
      rw [hrhs, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    dsimp only [liftedHessianMatrix]
    rw [hmat_eq, (adjugate_one_sub_outerProd hn_norm).1, (adjugate_one_sub_outerProd hn_norm).2,
      zero_smul, sub_zero]
  -- Null complement `RN ⁻¹' F \ W₀`
  have hmp := orthogonalProdHomeomorph_measurePreserving U (x₀ + T.z i)
  have hdiff_null : volume (RN ⁻¹' F \ W₀) = 0 := by
    have hsub : RN ⁻¹' F \ W₀ ⊆ Φ '' (F' ×ˢ frontier P') := by
      intro y ⟨hy1, hy2⟩
      rw [hpre_eq] at hy1
      rcases hy1 with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      refine ⟨(u, v), ⟨hu, subset_closure hv, fun hv_int => hy2 ⟨(u, v), ⟨hu, hv_int⟩, rfl⟩⟩, rfl⟩
    have hpre_img : Φ ⁻¹' (Φ '' (F' ×ˢ frontier P')) = F' ×ˢ frontier P' :=
      Φ.injective.preimage_image _
    have hm : MeasurableSet (Φ '' (F' ×ˢ frontier P')) :=
      Φ.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
        (hF'_open.measurableSet.prod isClosed_frontier.measurableSet)
    have hvol_img : volume (Φ '' (F' ×ˢ frontier P')) = 0 := by
      rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre_img, Measure.prod_prod,
        hP'_conv.addHaar_frontier volume, mul_zero]
    exact measure_mono_null hsub hvol_img
  -- Replace `liftedHessianMatrix RN y` by `outerProd n n` a.e. on `RN ⁻¹' F`
  have hF_meas : MeasurableSet F := by
    have hF_eq : F = interior S.Ω ∩ (⋂ m ∈ A, laguerreCell S.Ω T w m) ∩
        (⋂ m ∈ (Aᶜ : Finset (Fin T.n)), (laguerreCell S.Ω T w m)ᶜ) := by
      ext x
      simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_compl,
        Set.mem_ofPred_eq, Finset.ext_iff, mem_activeFinset_iff]
      constructor
      · rintro ⟨hint, heq⟩
        exact ⟨⟨hint, fun m hm => (heq m).mpr hm⟩, fun m hm hcell => hm ((heq m).mp hcell)⟩
      · rintro ⟨⟨hint, hin⟩, hout⟩
        refine ⟨hint, fun m => ⟨fun hm => ?_, fun hm => hin m hm⟩⟩
        by_contra hnot
        exact hout m hnot hm
    rw [hF_eq]
    exact (isOpen_interior.measurableSet.inter (Finset.measurableSet_biInter _ fun m _ =>
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w m).measurableSet)).inter
      (Finset.measurableSet_biInter _ fun m _ =>
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w m).measurableSet.compl)
  have hRN_meas : Measurable RN :=
    (moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)).continuous.measurable
  have hcongr_ae :
      ∫ y in RN ⁻¹' F, frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume =
      ∫ y in RN ⁻¹' F, frobInner (ψ (RN y, y - RN y)) (outerProd n n) ∂volume := by
    refine setIntegral_congr_ae (hRN_meas hF_meas) ?_
    rw [ae_iff]
    have hsub : { y | ¬ (y ∈ RN ⁻¹' F →
        frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) =
          frobInner (ψ (RN y, y - RN y)) (outerProd n n)) } ⊆ RN ⁻¹' F \ W₀ := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_imp] at hy
      exact ⟨hy.1, fun hyW => hy.2 (by rw [hmat_on_W₀ y hyW])⟩
    exact measure_mono_null hsub hdiff_null
  rw [hcongr_ae, hpre_eq]
  -- Pull back along `Φ : Uᗮ × U ≃ₜ ℝ^d` and apply Fubini (`setIntegral_prod`)
  have hpull := hmp.setIntegral_preimage_emb Φ.toMeasurableEquiv.measurableEmbedding
    (fun y => frobInner (ψ (RN y, y - RN y)) (outerProd n n)) (Φ '' (F' ×ˢ P'))
  rw [Φ.injective.preimage_image] at hpull
  rw [← hpull]
  have hcongr_prod :
      ∫ uv in F' ×ˢ P', frobInner (ψ (RN (Φ uv), Φ uv - RN (Φ uv))) (outerProd n n)
        ∂(volume.prod volume) =
      ∫ uv in F' ×ˢ P', frobInner (ψ (x₀ + uv.1.1, T.z i + uv.2.1)) (outerProd n n)
        ∂(volume.prod volume) := by
    have hP'_meas : MeasurableSet P' := by
      have hP'_closed : IsClosed P' := by
        change IsClosed ((fun v : U => T.z i + v.1) ⁻¹' convexHull ℝ (T.z '' (A : Set (Fin T.n))))
        rw [hP_eq]
        exact hseg_comp.isClosed.preimage (continuous_const.add continuous_subtype_val)
      exact hP'_closed.measurableSet
    refine setIntegral_congr_fun (hF'_open.measurableSet.prod hP'_meas) fun uv huv => ?_
    have hRN_uv : RN (Φ uv) = x₀ + uv.1.1 := hRN_Phi uv.1 huv.1 uv.2 huv.2
    rw [hRN_uv]
    have hdiff : Φ uv - (x₀ + uv.1.1) = T.z i + uv.2.1 := by
      rw [orthogonalProdHomeomorph_apply]
      abel
    rw [hdiff]
  rw [hcongr_prod]
  have hint_prod :
      IntegrableOn (fun uv : Uᗮ × U => frobInner (ψ (x₀ + uv.1.1, T.z i + uv.2.1)) (outerProd n n))
        (F' ×ˢ P') (volume.prod volume) := by
    have hF_bd : Bornology.IsBounded F' := by
      have hF_sub_Ω : (fun u : Uᗮ => x₀ + u.1) '' F' ⊆ S.Ω := by
        rw [himg_F]
        exact fun x hx => interior_subset hx.1
      obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall x₀
      rw [Metric.isBounded_iff_subset_closedBall (0 : Uᗮ)]
      refine ⟨R, fun u hu => ?_⟩
      have hmem : x₀ + u.1 ∈ Metric.closedBall x₀ R := hR (hF_sub_Ω ⟨u, hu, rfl⟩)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have hP_comp : IsCompact P' := by
      have hclosed_P' : IsClosed P' := by
        change IsClosed ((fun v : U => T.z i + v.1) ⁻¹' convexHull ℝ (T.z '' (A : Set (Fin T.n))))
        rw [hP_eq]
        exact hseg_comp.isClosed.preimage (continuous_const.add continuous_subtype_val)
      have hbd_P' : Bornology.IsBounded P' := by
        obtain ⟨R, hR⟩ := hseg_comp.isBounded.subset_closedBall (T.z i)
        rw [Metric.isBounded_iff_subset_closedBall (0 : U)]
        refine ⟨R, fun v hv => ?_⟩
        have hmem : T.z i + v.1 ∈ Metric.closedBall (T.z i) R := hR (hP_eq ▸ hv)
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
      exact Metric.isCompact_of_isClosed_isBounded hclosed_P' hbd_P'
    have hcomp_cl : IsCompact (closure F' ×ˢ P') :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hF_bd.closure).prod hP_comp
    have hcont_f : Continuous (fun uv : Uᗮ × U =>
        frobInner (ψ (x₀ + uv.1.1, T.z i + uv.2.1)) (outerProd n n)) := by
      unfold frobInner
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      have h1 : Continuous (fun uv : Uᗮ × U => ψ (x₀ + uv.1.1, T.z i + uv.2.1) a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp
          (hψ_cont.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
            (continuous_const.add (continuous_subtype_val.comp continuous_snd)))))
      exact h1.mul continuous_const
    exact (hcont_f.continuousOn.integrableOn_compact hcomp_cl).mono_set
      (Set.prod_mono subset_closure Set.Subset.rfl)
  rw [setIntegral_prod _ hint_prod]
  -- Convert outer `Uᗮ` integral to `μHE[d - 1]` on `F` and inner `U` integral to `μHE[1]`
  let γ₁ : Uᗮ → EuclideanSpace ℝ (Fin d) := fun u => x₀ + u.1
  let γ₂ : U → EuclideanSpace ℝ (Fin d) := fun v => T.z i + v.1
  have hγ₁_iso : Isometry γ₁ := by
    refine Isometry.of_dist_eq fun u₁ u₂ => ?_
    simp [γ₁, dist_eq_norm]
  have hγ₂_iso : Isometry γ₂ := by
    refine Isometry.of_dist_eq fun v₁ v₂ => ?_
    simp [γ₂, dist_eq_norm]
  have hinner : ∀ u : Uᗮ,
      ∫ v in P', frobInner (ψ (x₀ + u.1, T.z i + v.1)) (outerProd n n) ∂volume =
      ∫ p in segment ℝ (T.z i) (T.z j),
        frobInner (ψ (γ₁ u, p)) (outerProd n n)
        ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) := fun u => by
    have h := isometry_setIntegral_euclideanHausdorffMeasure hγ₂_iso hfin_U P'
      (fun p => frobInner (ψ (γ₁ u, p)) (outerProd n n))
    rw [show γ₂ '' P' = segment ℝ (T.z i) (T.z j) by rw [← hP_eq]; exact himg_P] at h
    exact h.symm
  simp_rw [hinner]
  have houter := isometry_setIntegral_euclideanHausdorffMeasure hγ₁_iso hfin_Uorth F'
    (fun x => ∫ p in segment ℝ (T.z i) (T.z j),
      frobInner (ψ (x, p)) (outerProd n n)
      ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
  rw [show γ₁ '' F' = F from himg_F] at houter
  exact houter.symm

/-- **Lemma B.1 (a) (`lem:lifted-hessian:a`, `appendices/liftedHessians.tex:286-293`):**
Under `(H1)` and balanced discrete Kantorovich weights `hw` (`sections/setting.tex:77-91`), the
lifted Hessian `Γ_{φ_N}` of the discrete Brenier potential `φ_N` equals
`∑_{{i,j} ∈ E} (n^{ij} ⊗ n^{ij}) μHE[d-1]|_{F^{ij}} ⊗ μHE[1]|_{[z^i, z^j]}`, and its first
marginal recovers the discrete Hessian `D²φ_N` (`eq:discrete-hessian`). -/
theorem lem_lifted_hessian_a {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w) :
    let φN := discreteBrenierPotential T w
    let RN := moreauProx S.Ω φN S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous T w).continuousOn
      (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
    (∀ ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      liftedHessianPairing RN ψ =
        (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
          ∫ x in laguerreFacet S.Ω T w i j,
            (∫ p in segment ℝ (T.z i) (T.z j),
              frobInner (ψ (x, p)) (outerProd (facetNormal T i j) (facetNormal T i j))
              ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior S.Ω, ℝ)),
      ∫ x, φN x * secondDirDeriv χ v x ∂volume =
        (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
          ‖T.z j - T.z i‖ *
            ∫ x in laguerreFacet S.Ω T w i j,
              χ x * ⟪v, facetNormal T i j⟫ ^ 2
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro φN RN
  constructor
  · intro ψ hψ_cont hψ_supp hψ_sub
    have hRN_lip : LipschitzWith 1 RN :=
      moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω
        (discreteBrenierPotential_continuous T w).continuousOn
        (discreteBrenierPotential_convexOn T w S.Ω S.convex_Ω)
    have hint_all : Integrable
        (fun y => frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y)) volume :=
      integrable_liftedHessian_of_lipschitzWith_one hRN_lip hψ_cont hψ_supp
    -- Restrict `liftedHessianPairing RN ψ` to `RN ⁻¹' (interior S.Ω)`
    have hres_int : liftedHessianPairing RN ψ =
        ∫ y in RN ⁻¹' (interior S.Ω),
          frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume := by
      unfold liftedHessianPairing
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have hψ0 : ψ (RN y, y - RN y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hy (hψ_sub hmem).1
      simp [hψ0, frobInner]
    rw [hres_int]
    -- Partition `RN ⁻¹' (interior S.Ω)` by `A : Finset (Fin T.n)`
    let W : Finset (Fin T.n) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun A => RN ⁻¹' { x ∈ interior S.Ω | activeFinset S T w x = A }
    have hcov : RN ⁻¹' (interior S.Ω) = ⋃ A ∈ (Finset.univ : Finset (Finset (Fin T.n))), W A := by
      ext y
      simp only [W, Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
        Set.mem_ofPred_eq]
      exact ⟨fun hy => ⟨activeFinset S T w (RN y), hy, rfl⟩, fun ⟨_, hy, _⟩ => hy⟩
    have hW_meas : ∀ A ∈ (Finset.univ : Finset (Finset (Fin T.n))), MeasurableSet (W A) := by
      intro A _
      have hF_eq : { x ∈ interior S.Ω | activeFinset S T w x = A } =
          interior S.Ω ∩ (⋂ m ∈ A, laguerreCell S.Ω T w m) ∩
            (⋂ m ∈ (Aᶜ : Finset (Fin T.n)), (laguerreCell S.Ω T w m)ᶜ) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_compl,
          Set.mem_ofPred_eq, Finset.ext_iff, mem_activeFinset_iff]
        constructor
        · rintro ⟨hint, heq⟩
          exact ⟨⟨hint, fun m hm => (heq m).mpr hm⟩, fun m hm hcell => hm ((heq m).mp hcell)⟩
        · rintro ⟨⟨hint, hin⟩, hout⟩
          refine ⟨hint, fun m => ⟨fun hm => ?_, fun hm => hin m hm⟩⟩
          by_contra hnot
          exact hout m hnot hm
      refine hRN_lip.continuous.measurable ?_
      rw [hF_eq]
      exact (isOpen_interior.measurableSet.inter (Finset.measurableSet_biInter _ fun m _ =>
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w m).measurableSet)).inter
        (Finset.measurableSet_biInter _ fun m _ =>
          (isClosed_laguerreCell S.isCompact_Ω.isClosed T w m).measurableSet.compl)
    have hW_disj : ((Finset.univ : Finset (Finset (Fin T.n))) : Set (Finset (Fin T.n))).Pairwise
        (Function.onFun Disjoint W) := by
      intro A _ B _ hAB
      rw [Function.onFun, Set.disjoint_left]
      intro y hyA hyB
      exact hAB (hyA.2.symm.trans hyB.2)
    rw [hcov, integral_biUnion_finset Finset.univ hW_meas hW_disj
      (fun A _ => hint_all.integrableOn)]
    -- Keep only pairs `A.card = 2`, and relate sum over 2-element sets to `(1/2) ∑_i ∑_j`
    let I : Fin T.n → Fin T.n → ℝ := fun i j =>
      ∫ x in laguerreFacet S.Ω T w i j,
        (∫ p in segment ℝ (T.z i) (T.z j),
          frobInner (ψ (x, p)) (outerProd (facetNormal T i j) (facetNormal T i j))
          ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
    have hI_diag : ∀ i : Fin T.n, I i i = 0 := by
      intro i
      dsimp only [I]
      have h0 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) {T.z i} = 0 := by
        have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin d))
          (by norm_num : (0 : ℝ) < (1 : ℕ))
        rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply,
          measure_singleton, smul_zero]
      simp [segment_same, Measure.restrict_eq_zero.mpr h0]
    have hI_symm : ∀ i j : Fin T.n, I j i = I i j := by
      intro i j
      dsimp only [I]
      have hfac : laguerreFacet S.Ω T w j i = laguerreFacet S.Ω T w i j := Set.inter_comm _ _
      have hseg : segment ℝ (T.z j) (T.z i) = segment ℝ (T.z i) (T.z j) :=
        segment_symm ℝ (T.z j) (T.z i)
      have houter : outerProd (facetNormal T j i) (facetNormal T j i) =
          outerProd (facetNormal T i j) (facetNormal T i j) := by
        rw [facetNormal_symm]
        ext a b
        simp [outerProd]
      rw [hfac, hseg, houter]
    -- Double count: `2 * ∑_{A.card = 2} piece A = ∑_i ∑_j I i j`
    have hdouble :
        2 * ∑ A : Finset (Fin T.n),
          ∫ y in W A, frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume =
        ∑ i : Fin T.n, ∑ j : Fin T.n, I i j := by
      have hkeep :
          ∑ A : Finset (Fin T.n),
            ∫ y in W A, frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin T.n) => A.card = 2),
            ∫ y in W A, frobInner (ψ (RN y, y - RN y)) (liftedHessianMatrix RN y) ∂volume := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hc : A.card = 2
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
          exact liftedHessian_discrete_piece_zero S T w hw A hc ψ
      rw [hkeep]
      -- Fiber over unordered pairs `{i, j}` from ordered off-diagonal pairs `(i, j)`
      let offDiag : Finset (Fin T.n × Fin T.n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hrhs_off : ∑ i : Fin T.n, ∑ j : Fin T.n, I i j =
          ∑ p ∈ offDiag, I p.1 p.2 := by
        rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.1 = p.2
        · simp [h, hI_diag]
        · simp [h]
      rw [hrhs_off]
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := offDiag)
        (t := Finset.univ.filter (fun A : Finset (Fin T.n) => A.card = 2))
        (g := fun p : Fin T.n × Fin T.n => ({p.1, p.2} : Finset (Fin T.n)))
        (f := fun p : Fin T.n × Fin T.n => I p.1 p.2)
        (fun p hp => by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2⟩)
      rw [← hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA_card : A.card = 2 := (Finset.mem_filter.mp hA).2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA_card
      have hfib_eq : offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin T.n)) = {i, j}) =
          {(i, j), (j, i)} := by
        ext ⟨a, b⟩
        simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have ha : a ∈ ({i, j} : Finset (Fin T.n)) := heq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({i, j} : Finset (Fin T.n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hb'⟩
          · rcases Finset.mem_singleton.mp ha' with rfl
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_singleton.mp hb').symm hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hij, rfl⟩
          · exact ⟨hij.symm, Finset.pair_comm a b⟩
      rw [hfib_eq, Finset.sum_pair (by intro h; exact hij (Prod.mk.inj h).1), hI_symm i j,
        ← two_mul]
      congr 1
      exact liftedHessian_discrete_piece_pair S T w hw hij ψ hψ_cont hψ_sub
    linarith
  · intro v χ
    rw [discreteBrenierPotential_distSecondDeriv S T w hw v χ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← integral_const_mul]
    congr 2
    ext x
    ring

end LiftedHessianA

section LiftedHessianB

/-- **Lemma B.1 (b) (`lem:lifted-hessian:b`, `appendices/liftedHessians.tex:294`):**
Weak-$*$ continuity of lifted Hessians: if convex continuous functions `f_n : Ω → ℝ` converge
uniformly on `Ω` to `f`, then `Γ_{f_n} ⇀* Γ_f` in the dual of `C_c(int Ω × ℝ^d; ℝ^{d × d})`. -/
theorem lem_lifted_hessian_b {d : ℕ}
    (S : SourceData d)
    (f_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_n_conv : ∀ n, ConvexOn ℝ S.Ω (f_n n))
    (hf_n_cont : ∀ n, ContinuousOn (f_n n) S.Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_conv : ConvexOn ℝ S.Ω f)
    (hf_cont : ContinuousOn f S.Ω)
    (hunif : TendstoUniformlyOn f_n f atTop S.Ω)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ) :
    Tendsto
      (fun n => liftedHessianPairing
        (moreauProx S.Ω (f_n n) S.isCompact_Ω S.nonempty_Ω (hf_n_cont n) (hf_n_conv n)) ψ)
      atTop
      (𝓝 (liftedHessianPairing
        (moreauProx S.Ω f S.isCompact_Ω S.nonempty_Ω hf_cont hf_conv) ψ)) := by
  let _ := hψ_sub
  let Rn : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n =>
    moreauProx S.Ω (f_n n) S.isCompact_Ω S.nonempty_Ω (hf_n_cont n) (hf_n_conv n)
  let R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    moreauProx S.Ω f S.isCompact_Ω S.nonempty_Ω hf_cont hf_conv
  have hRn_lip : ∀ n, LipschitzWith 1 (Rn n) := fun n =>
    moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω (hf_n_cont n) (hf_n_conv n)
  have hR_lip : LipschitzWith 1 R :=
    moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω hf_cont hf_conv
  -- Step 1: Uniform convergence `Rn n → R` on all of `ℝ^d`
  have hR_unif : TendstoUniformly Rn R atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε ^ 2 / 4) (by positivity)] with n hn w
    have hM : ∀ x ∈ S.Ω, |f_n n x - f x| ≤ ε ^ 2 / 4 := fun x hx => by
      have h := hn x hx
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
    have hsq := moreauProx_sub_norm_sq_le_two_mul S.isCompact_Ω S.nonempty_Ω
      (hf_n_cont n) (hf_n_conv n) hf_cont hf_conv hM w
    rw [dist_comm, dist_eq_norm]
    have hlt : ‖Rn n w - R w‖ ^ 2 < ε ^ 2 := by
      calc
        ‖Rn n w - R w‖ ^ 2 ≤ 2 * (ε ^ 2 / 4) := hsq
        _ < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (Rn n w - R w)]
  -- Step 2: Common compact support ball `B = Metric.ball 0 r`
  obtain ⟨r, hr_pos, hr_zero⟩ := exists_ball_support_lifted hψ_supp
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  have hB_fin : volume B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have hpair_eq_ball : ∀ (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      liftedHessianPairing Q ψ =
        ∫ w in B, frobInner (ψ (Q w, w - Q w)) (liftedHessianMatrix Q w) ∂volume := by
    intro Q
    unfold liftedHessianPairing
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    simp [frobInner, hr_zero (Q w) w hw]
  -- Step 3: Entrywise uniform convergence `gn n w a b → g w a b`
  let gn : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun n w => ψ (Rn n w, w - Rn n w)
  let g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun w => ψ (R w, w - R w)
  have hg_unif_ab : ∀ a b : Fin d,
      TendstoUniformly (fun n w => gn n w a b) (fun w => g w a b) atTop := by
    intro a b
    have hcont_ab : Continuous (fun z => ψ z a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hψ_cont)
    have hsupp_ab : HasCompactSupport (fun z => ψ z a b) :=
      hψ_supp.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ => M a b) rfl
    have huc : UniformContinuous (fun z => ψ z a b) :=
      hsupp_ab.uniformContinuous_of_continuous hcont_ab
    rw [Metric.uniformContinuous_iff] at huc
    rw [Metric.tendstoUniformly_iff] at hR_unif ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    filter_upwards [hR_unif δ hδ_pos] with n hn w
    refine hδ ?_
    rw [Prod.dist_eq]
    have h1 : dist (R w) (Rn n w) < δ := hn w
    have h2 : dist (w - R w) (w - Rn n w) = dist (R w) (Rn n w) := by
      rw [dist_eq_norm, dist_eq_norm]
      have : (w - R w) - (w - Rn n w) = -(R w - Rn n w) := by abel
      rw [this, norm_neg]
    rw [h2, max_self]
    exact h1
  -- Step 4: Weak convergence of `∫_B g w : A_{Rn n} w → ∫_B g w : A_R w` via Dacorogna
  obtain ⟨M, hM_nn, hM⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
  have hg_cont : Continuous g :=
    hψ_cont.comp (hR_lip.continuous.prodMk (continuous_id.sub hR_lip.continuous))
  have hweak_g : Tendsto
      (fun n => ∫ w in B, frobInner (g w) (liftedHessianMatrix (Rn n) w) ∂volume)
      atTop
      (𝓝 (∫ w in B, frobInner (g w) (liftedHessianMatrix R w) ∂volume)) := by
    have hmem_ab : ∀ a b : Fin d, MemLp (fun w => g w a b) 2 (volume.restrict B) := by
      intro a b
      have : Fact (volume B < ⊤) := ⟨hB_fin⟩
      have hcont_ab : Continuous (fun w => g w a b) :=
        ((continuous_apply b).comp ((continuous_apply a).comp hg_cont))
      refine MemLp.of_bound hcont_ab.aestronglyMeasurable M (ae_of_all _ fun w => ?_)
      simpa [Real.norm_eq_abs] using hM (R w, w - R w) a b
    have hdac : ∀ a b : Fin d,
        Tendsto (fun n => ∫ w in B, g w a b * liftedHessianMatrix (Rn n) w a b ∂volume)
          atTop (𝓝 (∫ w in B, g w a b * liftedHessianMatrix R w a b ∂volume)) := by
      intro a b
      have hconv_B : TendstoUniformlyOn Rn R atTop B := hR_unif.tendstoUniformlyOn
      have hminors := ext_dacorogna_weak_continuity_minors hr_pos hRn_lip hR_lip hconv_B
        (hmem_ab a b)
      have hterm_eq : ∀ (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          LipschitzWith 1 Q →
          ∫ w in B, g w a b * liftedHessianMatrix Q w a b ∂volume =
            (∫ w in B, g w a b * (fderivMatrix Q w).adjugate a b ∂volume) -
            (if a = b then ∫ w in B, g w a b * (fderivMatrix Q w).det ∂volume else 0) := by
        intro Q hQ
        have hcont_ab : Continuous (fun w => g w a b) :=
          ((continuous_apply b).comp ((continuous_apply a).comp hg_cont))
        have : Fact (volume B < ⊤) := ⟨hB_fin⟩
        have hint_adj :
            IntegrableOn (fun w => g w a b * (fderivMatrix Q w).adjugate a b) B volume := by
          refine Integrable.mono' (integrable_const (M * (d.factorial : ℝ)))
            (hcont_ab.aestronglyMeasurable.mul
              (measurable_fderivMatrix_adjugate_entry Q a b).aestronglyMeasurable)
            (ae_of_all _ fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM (R w, w - R w) a b)
            (by simpa using abs_fderivMatrix_adjugate_le_of_lipschitzWith hQ w a b)
            (abs_nonneg _) hM_nn
        have hint_det : IntegrableOn (fun w => g w a b * (fderivMatrix Q w).det) B volume := by
          refine Integrable.mono' (integrable_const (M * (d.factorial : ℝ)))
            (hcont_ab.aestronglyMeasurable.mul
              (measurable_fderivMatrix_det Q).aestronglyMeasurable)
            (ae_of_all _ fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have hdet_le : |(fderivMatrix Q w).det| ≤ (d.factorial : ℝ) := by
            simpa using abs_det_le_factorial_mul_pow zero_le_one
              (fun i j => by simpa using abs_fderivMatrix_le_of_lipschitzWith hQ w i j)
          exact mul_le_mul (hM (R w, w - R w) a b) hdet_le (abs_nonneg _) hM_nn
        by_cases hab : a = b
        · subst hab
          have hfun : (fun w => g w a a * liftedHessianMatrix Q w a a) =
              fun w => g w a a * (fderivMatrix Q w).adjugate a a -
                g w a a * (fderivMatrix Q w).det := by
            ext w; simp [liftedHessianMatrix, mul_sub]
          rw [hfun, integral_sub hint_adj hint_det]
          simp
        · have hfun : (fun w => g w a b * liftedHessianMatrix Q w a b) =
              fun w => g w a b * (fderivMatrix Q w).adjugate a b := by
            ext w; simp [liftedHessianMatrix, hab]
          rw [hfun]
          simp [hab]
      simp_rw [hterm_eq (Rn _) (hRn_lip _), hterm_eq R hR_lip]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        exact (hminors.2 a a).sub hminors.1
      · simp only [hab, ↓reduceIte, sub_zero]
        exact hminors.2 a b
    have hsplit : ∀ (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        LipschitzWith 1 Q →
        ∫ w in B, frobInner (g w) (liftedHessianMatrix Q w) ∂volume =
          ∑ a : Fin d, ∑ b : Fin d, ∫ w in B, g w a b * liftedHessianMatrix Q w a b ∂volume := by
      intro Q hQ
      have : Fact (volume B < ⊤) := ⟨hB_fin⟩
      have hint_ab : ∀ a b : Fin d,
          IntegrableOn (fun w => g w a b * liftedHessianMatrix Q w a b) B volume := by
        intro a b
        have hcont_ab : Continuous (fun w => g w a b) :=
          ((continuous_apply b).comp ((continuous_apply a).comp hg_cont))
        refine Integrable.mono' (integrable_const (M * (2 * (d.factorial : ℝ))))
          (hcont_ab.aestronglyMeasurable.mul
            (measurable_liftedHessianMatrix_entry Q a b).aestronglyMeasurable)
          (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM (R w, w - R w) a b)
          (abs_liftedHessianMatrix_le_of_lipschitzWith_one hQ w a b) (abs_nonneg _) hM_nn
      unfold frobInner
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hint_ab a b
    simp_rw [hsplit (Rn _) (hRn_lip _), hsplit R hR_lip]
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => hdac a b
  -- Step 5: Combine uniform error `(gn - g) : A_{Rn}` with `hweak_g`
  have hdiff_zero : Tendsto
      (fun n => (∫ w in B, frobInner (gn n w) (liftedHessianMatrix (Rn n) w) ∂volume) -
        (∫ w in B, frobInner (g w) (liftedHessianMatrix (Rn n) w) ∂volume))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := (d : ℝ) ^ 2 * (2 * (d.factorial : ℝ)) * (volume B).toReal + 1
    have hC_pos : 0 < C := by positivity
    have hev_all : ∀ᶠ n in atTop, ∀ a b : Fin d, ∀ w, |gn n w a b - g w a b| < ε / C := by
      have hev_ab : ∀ p : Fin d × Fin d,
          ∀ᶠ n in atTop, ∀ w, |gn n w p.1 p.2 - g w p.1 p.2| < ε / C := by
        rintro ⟨a, b⟩
        have h := (Metric.tendstoUniformly_iff.mp (hg_unif_ab a b)) (ε / C) (by positivity)
        filter_upwards [h] with n hn w
        have h' := hn w
        rw [Real.dist_eq, abs_sub_comm] at h'
        exact h'
      have hfin : ∀ᶠ n in atTop, ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
          ∀ w, |gn n w p.1 p.2 - g w p.1 p.2| < ε / C :=
        Filter.eventually_all_finset Finset.univ |>.mpr (fun p _ => hev_ab p)
      filter_upwards [hfin] with n hn a b w
      exact hn (a, b) (Finset.mem_univ _) w
    filter_upwards [hev_all] with n hn
    rw [Real.dist_eq, sub_zero]
    have hint1 : IntegrableOn (fun w => frobInner (gn n w) (liftedHessianMatrix (Rn n) w)) B
        volume :=
      (integrable_liftedHessian_of_lipschitzWith_one (hRn_lip n) hψ_cont hψ_supp).integrableOn
    have hint2 :
        IntegrableOn (fun w => frobInner (g w) (liftedHessianMatrix (Rn n) w)) B volume := by
      have : Fact (volume B < ⊤) := ⟨hB_fin⟩
      unfold frobInner
      refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
      have hcont_ab : Continuous (fun w => g w a b) :=
        ((continuous_apply b).comp ((continuous_apply a).comp hg_cont))
      refine Integrable.mono' (integrable_const (M * (2 * (d.factorial : ℝ))))
        (hcont_ab.aestronglyMeasurable.mul
          (measurable_liftedHessianMatrix_entry (Rn n) a b).aestronglyMeasurable)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM (R w, w - R w) a b)
        (abs_liftedHessianMatrix_le_of_lipschitzWith_one (hRn_lip n) w a b) (abs_nonneg _) hM_nn
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    have hpt : ∀ w, ‖frobInner (gn n w) (liftedHessianMatrix (Rn n) w) -
        frobInner (g w) (liftedHessianMatrix (Rn n) w)‖ ≤
        (d : ℝ) ^ 2 * ((ε / C) * (2 * (d.factorial : ℝ))) := by
      intro w
      rw [Real.norm_eq_abs]
      have hsub : frobInner (gn n w) (liftedHessianMatrix (Rn n) w) -
          frobInner (g w) (liftedHessianMatrix (Rn n) w) =
          ∑ a : Fin d, ∑ b : Fin d,
            (gn n w a b - g w a b) * liftedHessianMatrix (Rn n) w a b := by
        unfold frobInner
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsub]
      calc
        |∑ a : Fin d, ∑ b : Fin d, (gn n w a b - g w a b) * liftedHessianMatrix (Rn n) w a b|
          ≤ ∑ a : Fin d, |∑ b : Fin d, (gn n w a b - g w a b) * liftedHessianMatrix (Rn n) w a b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |(gn n w a b - g w a b) * liftedHessianMatrix (Rn n) w a b| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, ((ε / C) * (2 * (d.factorial : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hn a b w).le
              (abs_liftedHessianMatrix_le_of_lipschitzWith_one (hRn_lip n) w a b)
              (abs_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 2 * ((ε / C) * (2 * (d.factorial : ℝ))) := by simp [sq, mul_assoc]
    have : Fact (volume B < ⊤) := ⟨hB_fin⟩
    calc
      ‖∫ w in B, (frobInner (gn n w) (liftedHessianMatrix (Rn n) w) -
          frobInner (g w) (liftedHessianMatrix (Rn n) w)) ∂volume‖
        ≤ ∫ w in B, ‖frobInner (gn n w) (liftedHessianMatrix (Rn n) w) -
          frobInner (g w) (liftedHessianMatrix (Rn n) w)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _w in B, ((d : ℝ) ^ 2 * ((ε / C) * (2 * (d.factorial : ℝ)))) ∂volume :=
          integral_mono_ae (hint1.sub hint2).norm (integrable_const _) (ae_of_all _ hpt)
      _ = (ε / C) * ((d : ℝ) ^ 2 * (2 * (d.factorial : ℝ)) * (volume B).toReal) := by
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
          ring
      _ < (ε / C) * C := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          dsimp only [C]; linarith
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  have hsum := hdiff_zero.add hweak_g
  rw [zero_add, ← hpair_eq_ball R] at hsum
  refine hsum.congr fun n => ?_
  dsimp only [gn]
  rw [sub_add_cancel]
  exact (hpair_eq_ball (Rn n)).symm

end LiftedHessianB

section LiftedHessianPhiA

/-- **Lemma B.2 (a) (`lem:lifted-hessian-phi:a`, `appendices/liftedHessians.tex:312-316`):**
Target-space representation of `Γ_φ` for a strongly convex continuous potential `φ` on `Ω`:
`∫ ψ : dΓ_φ = ∫_{ℝ^d} ψ(∇φ*(p), p) : adj(D²φ*(p)) dp`. -/
theorem lem_lifted_hessian_phi_a {d : ℕ}
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ) :
    let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont
      (hφ_sc.convexOn (fun _ => by positivity))
    let G := gradient (legendreConj S.Ω φ)
    liftedHessianPairing R ψ =
      ∫ p : EuclideanSpace ℝ (Fin d),
        frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume := by
  let _ := hψ_sub
  have hφ_conv : ConvexOn ℝ S.Ω φ := hφ_sc.convexOn (fun _ => by positivity)
  let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv
  let G := gradient (legendreConj S.Ω φ)
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun p => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p
  have hR_lip : LipschitzWith 1 R :=
    moreauProx_lipschitzWith S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv
  have hG_lip : LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ G := by
    rw [hG_eq]
    exact legendreGrad_lipschitzWith S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  -- Bi-Lipschitz change of variables `Smap p = p + G p` with inverse `Sinv w = w - R w`
  let Smap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p => p + G p
  let Sinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w => w - R w
  have hR_Smap : ∀ p, R (Smap p) = G p := by
    intro p
    have hGx_mem : G p ∈ S.Ω := by
      rw [hG_eq]; exact legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p
    have hsubg : ∀ y ∈ S.Ω, φ (G p) + ⟪p, y - G p⟫ ≤ φ y := by
      rw [hG_eq]
      exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
        (legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p) p).mpr rfl
    have hsubg' : ∀ y ∈ S.Ω, φ (G p) + ⟪Smap p - G p, y - G p⟫ ≤ φ y := by
      simpa [Smap] using hsubg
    exact (subgradient_iff_moreauProx_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv
      hGx_mem (Smap p)).mp hsubg'
  have hSmap_Sinv : ∀ w, Smap (Sinv w) = w := by
    intro w
    have hRx_mem : R w ∈ S.Ω := moreauProx_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv w
    have hsubg : ∀ y ∈ S.Ω, φ (R w) + ⟪w - R w, y - R w⟫ ≤ φ y :=
      (subgradient_iff_moreauProx_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv hRx_mem w).mpr rfl
    have hG_eq_R : G (w - R w) = R w := by
      rw [hG_eq]
      exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
        hRx_mem (w - R w)).mp hsubg
    dsimp only [Smap, Sinv]
    rw [hG_eq_R, sub_add_cancel]
  have hSinv_Smap : ∀ p, Sinv (Smap p) = p := fun p => by
    dsimp only [Smap, Sinv]; rw [hR_Smap p, add_sub_cancel_right]
  have hSmap_lip : LipschitzWith (1 + ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) Smap :=
    LipschitzWith.id.add hG_lip
  have hSinv_lip : LipschitzWith (1 + 1) Sinv := LipschitzWith.id.sub hR_lip
  have hSmap_inj : Set.InjOn Smap Set.univ := fun p₁ _ p₂ _ h => by
    have := congrArg Sinv h
    rwa [hSinv_Smap, hSinv_Smap] at this
  have hSmap_img : Smap '' Set.univ = Set.univ := by
    ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨Sinv w, hSmap_Sinv w⟩
  -- Pull back a.e. differentiability of `R` through `Sinv`
  have hae_R_Smap : ∀ᵐ p ∂volume, DifferentiableAt ℝ R (Smap p) := by
    have hnull_R : volume { w | ¬ DifferentiableAt ℝ R w } = 0 :=
      ae_iff.mp (moreauProx_ae_differentiableAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv)
    have hpre : { p | ¬ DifferentiableAt ℝ R (Smap p) } =
        Sinv '' { w | ¬ DifferentiableAt ℝ R w } := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro h; exact ⟨Smap p, h, hSinv_Smap p⟩
      · rintro ⟨w, hw, rfl⟩; rwa [hSmap_Sinv w]
    rw [ae_iff, hpre]
    exact lipschitzWith_volume_image_eq_zero hSinv_lip hnull_R
  have hae_G : ∀ᵐ p ∂volume, DifferentiableAt ℝ G p := by
    rw [hG_eq]
    exact legendreGrad_ae_differentiableAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  -- Apply `ext_area_formula` to `Smap` on `Set.univ`
  let integrand : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w => frobInner (ψ (R w, w - R w)) (liftedHessianMatrix R w)
  have hint : IntegrableOn integrand (Smap '' Set.univ) volume := by
    rw [hSmap_img, integrableOn_univ]
    exact integrable_liftedHessian_of_lipschitzWith_one hR_lip hψ_cont hψ_supp
  have harea := ext_area_formula hSmap_lip MeasurableSet.univ hSmap_inj hint
  rw [hSmap_img, Measure.restrict_univ] at harea
  change ∫ w, integrand w ∂volume = _
  rw [← harea]
  refine integral_congr_ae ?_
  filter_upwards [hae_G, hae_R_Smap] with p hGp hRp
  -- At `p`, `M := fderivMatrix G p` is symmetric PSD, `fderivMatrix Smap p = 1 + M`,
  -- and `fderivMatrix R (Smap p) = M * (1 + M)⁻¹`
  let M : Matrix (Fin d) (Fin d) ℝ := fderivMatrix G p
  have hG_diff' : DifferentiableAt ℝ
      (legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam) p := hG_eq ▸ hGp
  have hM_symm : M.IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff]
    intro u v
    rw [toEuclideanLin_fderivMatrix, toEuclideanLin_fderivMatrix]
    have hsym := isSymmetric_fderiv_legendreGrad S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hG_diff'
    simpa [hG_eq] using hsym u v
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun x => ?_⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hinner : ⟪v, Matrix.toEuclideanLin M v⟫ = x ⬝ᵥ (M *ᵥ x) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
        dotProduct, Matrix.mulVec, v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn := (fderiv_legendreGrad_inner_bounds S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hG_diff' v).1
    rw [toEuclideanLin_fderivMatrix] at hinner
    simp only [star_trivial]
    rw [← hinner, real_inner_comm]
    simpa [hG_eq] using hnn
  have h1M_pd : (1 + M).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.add hM_symm, fun x hx => ?_⟩
    have hpos : 0 < x ⬝ᵥ x := by
      have hne : ∃ i, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i, hi⟩ := hne
      calc
        0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hnn := hM_psd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at hnn ⊢
    linarith
  have hdet_pos : 0 < (1 + M).det := h1M_pd.det_pos
  have hSmap_fderiv : fderiv ℝ Smap p = ContinuousLinearMap.id ℝ _ + fderiv ℝ G p :=
    ((hasFDerivAt_id p).add hGp.hasFDerivAt).fderiv
  have hSmap_mat : fderivMatrix Smap p = 1 + M := by
    ext a b
    rw [fderivMatrix_apply, hSmap_fderiv, add_apply, ContinuousLinearMap.id_apply,
      PiLp.add_apply, Matrix.add_apply]
    dsimp only [M]
    rw [fderivMatrix_apply]
    by_cases hab : a = b <;> simp [EuclideanSpace.single, Matrix.one_apply, hab]
  have hcomp_fderiv : (fderiv ℝ R (Smap p)).comp (fderiv ℝ Smap p) = fderiv ℝ G p := by
    have h1 : HasFDerivAt (R ∘ Smap) ((fderiv ℝ R (Smap p)).comp (fderiv ℝ Smap p)) p :=
      hRp.hasFDerivAt.comp p (hSmap_fderiv ▸ (hasFDerivAt_id p).add hGp.hasFDerivAt)
    have h2 : R ∘ Smap = G := funext hR_Smap
    rw [h2] at h1
    exact h1.fderiv.symm
  have hR_mat : fderivMatrix R (Smap p) = M * (1 + M)⁻¹ := by
    have hmul : fderivMatrix R (Smap p) * (1 + M) = M := by
      apply Matrix.toEuclideanLin.injective
      ext v i
      have h1 : Matrix.toEuclideanLin (fderivMatrix R (Smap p) * (1 + M)) v =
          Matrix.toEuclideanLin (fderivMatrix R (Smap p)) (Matrix.toEuclideanLin (1 + M) v) := by
        ext j
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [h1, ← hSmap_mat, toEuclideanLin_fderivMatrix, toEuclideanLin_fderivMatrix,
        toEuclideanLin_fderivMatrix]
      have h2 := congrArg (fun L => L v) hcomp_fderiv
      exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u.ofLp i) h2
    calc
      fderivMatrix R (Smap p)
        = fderivMatrix R (Smap p) * ((1 + M) * (1 + M)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (1 + M) (isUnit_iff_ne_zero.mpr hdet_pos.ne'), Matrix.mul_one]
      _ = (fderivMatrix R (Smap p) * (1 + M)) * (1 + M)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = M * (1 + M)⁻¹ := by rw [hmul]
  have hgem : (1 + M).det • liftedHessianMatrix R (Smap p) = M.adjugate := by
    unfold liftedHessianMatrix
    rw [hR_mat]
    exact det_one_add_smul_liftedHessian M hdet_pos.ne'
  dsimp only [integrand]
  rw [hR_Smap p, show Smap p - G p = p by simp [Smap], hSmap_mat, abs_of_pos hdet_pos]
  have hfrob_smul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
      frobInner A B * c = frobInner A (c • B) := fun A B c => by
    unfold frobInner
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [smul_eq_mul]; ring
  rw [hfrob_smul, hgem]

end LiftedHessianPhiA

end LaguerreLaplacian
