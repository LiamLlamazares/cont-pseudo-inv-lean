/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Convergence
public import LaguerreLaplacian.Spectra.EuclideanSpectrum
public import LaguerreLaplacian.Transport.PoincareCompactness
public import LaguerreLaplacian.Transport.LowerBound
public import LaguerreLaplacian.Transport.Recovery
public import LaguerreLaplacian.Derivatives.TransportDerivatives

import LaguerreLaplacian.Framework.CompactSpectrum
import LaguerreLaplacian.Framework.Resolvent
import LaguerreLaplacian.Framework.Spectral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Main Theorem 1 (Regular Transport) and End-to-End Integration (`thm:main`)

This file proves **Main Theorem 1** (`thm_main`, `sections/setting.tex:274-286`,
`sections/fourestimates.tex:340-348`) by assembling Phase 1's abstract convergence framework
(`Framework.prop_convergence_L2`) with the four Phase 2 estimates (`lem_poincare`,
`lem_compactness`, `lem_lower_bound`, and `lem_recovery`), together with the continuum spectral
properties `λ_m < ∞`, `0 < λ_1`, and `λ_m → ∞`.

It also proves three zero-adapter end-to-end composition corollaries connecting Phases 1–3:
- `thm_main_euclidean_spectrum`: composes `thm_main` directly into Phase 1's
  `Framework.cor_euclidean_spectrum` (`cor:euclidean-spectrum`, `sections/setting.tex:288-298`).
- `thm_derivatives_unconditional`: discharges both Phase 2 hypotheses `hker` (via `lem_poincare`)
  and `hMain` (via `thm_main`) in Phase 3's `Derivatives.thm_derivatives` (`thm:derivatives`,
  `sections/setting.tex:332-342`).
- `thm_derivatives_gaussian_inference_unconditional`: unconditional end-to-end Bayesian Gaussian
  inference (`cor:gaussian-inference`) directly from `(H1)` and `(R)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Spectral and Variational Helpers -/

section Helpers

private lemma sqrt_form_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : NonnegQuadraticForm H) (a b : Q.domain) :
    Real.sqrt (Q.form (a + b)) ≤ Real.sqrt (Q.form a) + Real.sqrt (Q.form b) := by
  have h1 : Q.form (a + b) = Q.form a + 2 * Q.polar a b + Q.form b := by
    rw [← Q.polar_self, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Q.polar_self, Q.polar_self, Q.polar_symm b a]
    ring
  have hcs := abs_polar_le_sqrt_mul_sqrt Q a b
  have hsq : Q.form (a + b) ≤ (Real.sqrt (Q.form a) + Real.sqrt (Q.form b)) ^ 2 := by
    rw [h1, add_sq, Real.sq_sqrt (Q.nonneg a), Real.sq_sqrt (Q.nonneg b)]
    linarith [(abs_le.mp hcs).2]
  have hnn : 0 ≤ Real.sqrt (Q.form a) + Real.sqrt (Q.form b) := by positivity
  calc
    Real.sqrt (Q.form (a + b))
      ≤ Real.sqrt ((Real.sqrt (Q.form a) + Real.sqrt (Q.form b)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Q.form a) + Real.sqrt (Q.form b) := Real.sqrt_sq hnn

private lemma sqrt_form_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : NonnegQuadraticForm H) (c : ℝ) (a : Q.domain) :
    Real.sqrt (Q.form (c • a)) = |c| * Real.sqrt (Q.form a) := by
  rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_form_finset_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : NonnegQuadraticForm H) {ι : Type*} (s : Finset ι) (f : ι → Q.domain) :
    Real.sqrt (Q.form (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (Q.form (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_form_add_le Q (f a) (∑ i ∈ t, f i)).trans (add_le_add le_rfl ih)

/-- Every min-max eigenvalue `Q.minMaxEigenvalue m` of `regularQuadraticForm` is finite,
witnessed by `m + 1` smooth bump functions supported on pairwise disjoint balls in `int Ω`. -/
private lemma minMaxEigenvalue_lt_top_of_regular {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) (m : ℕ) :
    (regularQuadraticForm S hφ_cont hR).minMaxEigenvalue m < ⊤ := by
  let Q := regularQuadraticForm S hφ_cont hR
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set ρ : ℝ := r / (4 * ((m : ℝ) + 1))
  have hρ_pos : 0 < ρ := by positivity
  let ctr : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    fun j => x₀ + (2 * (j : ℝ) * ρ) • e₀
  have hball_sub : ∀ j : Fin (m + 1), Metric.ball (ctr j) ρ ⊆ S.Ω := by
    intro j y hy
    refine interior_subset (hr_sub ?_)
    rw [Metric.mem_ball] at hy ⊢
    have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hdist_c : dist (ctr j) x₀ = 2 * (j : ℝ) * ρ := by
      rw [dist_eq_norm, show ctr j - x₀ = (2 * (j : ℝ) * ρ) • e₀ by simp [ctr],
        norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 : 4 * ((m : ℝ) + 1) * ρ = r := by
      dsimp [ρ]; field_simp [(show (4 : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity)]
    calc
      dist y x₀ ≤ dist y (ctr j) + dist (ctr j) x₀ := dist_triangle _ _ _
      _ < ρ + 2 * (j : ℝ) * ρ := by linarith
      _ ≤ (2 * (m : ℝ) + 1) * ρ := by nlinarith
      _ < 4 * ((m : ℝ) + 1) * ρ := by nlinarith
      _ = r := h4
  have hdisj : ∀ i j : Fin (m + 1), i ≠ j →
      Disjoint (Metric.ball (ctr i) ρ) (Metric.ball (ctr j) ρ) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rw [Metric.mem_ball] at hyi hyj
    have hdiff_ge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdist_ij : 2 * ρ ≤ dist (ctr i) (ctr j) := by
      have hsub : ctr i - ctr j = (2 * ((i : ℝ) - (j : ℝ)) * ρ) • e₀ := by
        simp only [ctr, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [dist_eq_norm, hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hρ_pos]
      nlinarith
    have htri := dist_triangle (ctr i) y (ctr j)
    rw [dist_comm (ctr i) y] at htri
    linarith
  let b : ∀ j : Fin (m + 1), ContDiffBump (ctr j) :=
    fun j => ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hmem_h1 : ∀ j : Fin (m + 1),
      ∃ hLp : MemLp (b j : EuclideanSpace ℝ (Fin d) → ℝ) 2 S.μ,
        hLp.toLp ∈ sobolevH1 S :=
    fun j => let ⟨hLp, hH1, _⟩ :=
      contDiff_hasCompactSupport_mem_sobolevH1 S (b j).contDiff (b j).hasCompactSupport
      ⟨hLp, hH1⟩
  let u : Fin (m + 1) → Lp ℝ 2 S.μ := fun j => (hmem_h1 j).choose.toLp
  have hu_mem : ∀ j, u j ∈ Q.domain := fun j => (hmem_h1 j).choose_spec
  have hu_ae : ∀ j, (u j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] b j :=
    fun j => (hmem_h1 j).choose.coeFn_toLp
  have hu_norm_pos : ∀ j, 0 < ‖u j‖ := by
    intro j
    have hsub_half : Metric.ball (ctr j) (ρ / 2) ⊆ S.Ω :=
      (Metric.ball_subset_ball (by linarith)).trans (hball_sub j)
    have hvol_pos : 0 < volume (Metric.ball (ctr j) (ρ / 2)) :=
      Metric.measure_ball_pos volume (ctr j) (by positivity)
    have hμ_pos : 0 < S.μ (Metric.ball (ctr j) (ρ / 2)) := by
      have h1 := S.rhoMin_mul_volume_le_μ (Metric.ball (ctr j) (ρ / 2))
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hsub_half] at h1
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr S.rhoMin_pos).ne' hvol_pos.ne').trans_le h1
    have hsq_pos : 0 < ‖u j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hge : (S.μ (Metric.ball (ctr j) (ρ / 2))).toReal ≤
          ∫ x, ⟪u j x, u j x⟫ ∂S.μ := by
        have hconst : (S.μ (Metric.ball (ctr j) (ρ / 2))).toReal =
            ∫ _ in Metric.ball (ctr j) (ρ / 2), (1 : ℝ) ∂S.μ := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
        rw [hconst]
        have hint : Integrable (fun x => ⟪u j x, u j x⟫) S.μ :=
          memLp_integrable_inner (Lp.memLp _) (Lp.memLp _)
        calc
          ∫ _ in Metric.ball (ctr j) (ρ / 2), (1 : ℝ) ∂S.μ
            ≤ ∫ x in Metric.ball (ctr j) (ρ / 2), ⟪u j x, u j x⟫ ∂S.μ := by
              refine integral_mono_ae (integrable_const _) hint.integrableOn ?_
              filter_upwards [ae_restrict_of_ae (hu_ae j),
                ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxb
              rw [hx, (b j).one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)]
              simp
          _ ≤ ∫ x, ⟪u j x, u j x⟫ ∂S.μ :=
              setIntegral_le_integral hint (ae_of_all _ fun x => real_inner_self_nonneg)
      have htr : 0 < (S.μ (Metric.ball (ctr j) (ρ / 2))).toReal :=
        ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top S.μ _)
      exact htr.trans_le hge
    exact norm_pos_iff.mpr fun h0 => by simp [h0] at hsq_pos
  have hu_orth : ∀ i j : Fin (m + 1), i ≠ j → ⟪u i, u j⟫ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_ae i, hu_ae j] with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply, conj_trivial]
    by_cases hmi : x ∈ Metric.ball (ctr i) ρ
    · have hnj : x ∉ Metric.ball (ctr j) ρ := Set.disjoint_left.mp (hdisj i j hij) hmi
      have h0 : (b j : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        by_contra hne
        have hsupp : x ∈ Function.support (b j) := hne
        rw [(b j).support_eq] at hsupp
        exact hnj hsupp
      simp [h0]
    · have h0 : (b i : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        by_contra hne
        have hsupp : x ∈ Function.support (b i) := hne
        rw [(b i).support_eq] at hsupp
        exact hmi hsupp
      simp [h0]
  let e : Fin (m + 1) → Lp ℝ 2 S.μ := fun j => ‖u j‖⁻¹ • u j
  have he_mem : ∀ j, e j ∈ Q.domain := fun j => Q.domain.smul_mem _ (hu_mem j)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, e, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm]
      field_simp [(hu_norm_pos i).ne']
    · simp only [hij, ↓reduceIte, e, real_inner_smul_left, real_inner_smul_right,
        hu_orth i j hij, mul_zero]
  let V : Submodule ℝ (Lp ℝ 2 S.μ) := Submodule.span ℝ (Set.range e)
  have hV_le : V ≤ Q.domain := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact he_mem j)
  have hV_dim : Module.finrank ℝ V = m + 1 := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  let M : ℝ := ∑ j : Fin (m + 1), Q.form ⟨e j, he_mem j⟩
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ => Q.nonneg ⟨e j, he_mem j⟩
  have hsup_le :
      (⨆ v : { v : Lp ℝ 2 S.μ // v ∈ V ∧ v ≠ 0 },
        Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2)) ≤ ENNReal.ofReal M := by
    refine iSup_le fun ⟨v, hvV, hvne⟩ => ?_
    obtain ⟨α, hα_fs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvV
    have hα : ∑ j : Fin (m + 1), α j • e j = v := by
      rwa [Finsupp.sum_fintype α (fun i a => a • e i) (fun _ => zero_smul _ _)] at hα_fs
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ j : Fin (m + 1), α j ^ 2 := by
      rw [← hα, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · simp only [real_inner_smul_left, real_inner_smul_right,
          (orthonormal_iff_ite.mp he_orth) i i, ↓reduceIte]
        ring
      · intro j _ hji
        simp only [real_inner_smul_left, real_inner_smul_right,
          (orthonormal_iff_ite.mp he_orth) i j, Ne.symm hji, ↓reduceIte, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hv_dom : (⟨v, hV_le hvV⟩ : Q.domain) = ∑ j : Fin (m + 1), α j • ⟨e j, he_mem j⟩ := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hα.symm
    have hQv_le : Q.form ⟨v, hV_le hvV⟩ ≤ M * ‖v‖ ^ 2 := by
      have hrt : Real.sqrt (Q.form ⟨v, hV_le hvV⟩) ≤
          ∑ j : Fin (m + 1), |α j| * Real.sqrt (Q.form ⟨e j, he_mem j⟩) := by
        rw [hv_dom]
        calc
          Real.sqrt (Q.form (∑ j : Fin (m + 1), α j • ⟨e j, he_mem j⟩))
            ≤ ∑ j : Fin (m + 1), Real.sqrt (Q.form (α j • ⟨e j, he_mem j⟩)) :=
              sqrt_form_finset_sum_le Q Finset.univ _
          _ = ∑ j : Fin (m + 1), |α j| * Real.sqrt (Q.form ⟨e j, he_mem j⟩) :=
              Finset.sum_congr rfl fun j _ => sqrt_form_smul Q (α j) ⟨e j, he_mem j⟩
      have hsq1 : Q.form ⟨v, hV_le hvV⟩ ≤
          (∑ j : Fin (m + 1), |α j| * Real.sqrt (Q.form ⟨e j, he_mem j⟩)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
        rwa [Real.sq_sqrt (Q.nonneg _)] at this
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin (m + 1) => |α j|) (fun j : Fin (m + 1) => Real.sqrt (Q.form ⟨e j, he_mem j⟩))
      have hcs' : (∑ j : Fin (m + 1), |α j| * Real.sqrt (Q.form ⟨e j, he_mem j⟩)) ^ 2 ≤
          ‖v‖ ^ 2 * M := by
        rw [hv_norm_sq]
        refine hcs.trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ => sq_abs (α j)
        · exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Q.nonneg _)
      exact hsq1.trans (hcs'.trans_eq (mul_comm _ _))
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
    have htoENN : Q.toENNReal v = ENNReal.ofReal (Q.form ⟨v, hV_le hvV⟩) := by
      unfold NonnegQuadraticForm.toENNReal
      split_ifs with h
      · rfl
      · exact absurd (hV_le hvV) h
    rw [htoENN]
    calc
      ENNReal.ofReal (Q.form ⟨v, hV_le hvV⟩) / ENNReal.ofReal (‖v‖ ^ 2)
        ≤ ENNReal.ofReal (M * ‖v‖ ^ 2) / ENNReal.ofReal (‖v‖ ^ 2) :=
          ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hQv_le) _
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_mul hM_nn,
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hv_pos).ne' ENNReal.ofReal_ne_top]
  have hmem : (⨆ v : { v : Lp ℝ 2 S.μ // v ∈ V ∧ v ≠ 0 },
      Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2)) ∈
      { r : ℝ≥0∞ | ∃ W : Submodule ℝ (Lp ℝ 2 S.μ),
        W ≤ Q.domain ∧ Module.finrank ℝ W = m + 1 ∧
        r = ⨆ v : { v : Lp ℝ 2 S.μ // v ∈ W ∧ v ≠ 0 },
          Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2) } :=
    ⟨V, hV_le, hV_dim, rfl⟩
  exact (sInf_le hmem).trans_lt (hsup_le.trans_lt ENNReal.ofReal_lt_top)

/-- Any weak operator solution `L u' = b` is a variational minimizer of `½ Q(v) - ∫ b v dμ`. -/
private lemma isMin_of_associatedOperator_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : NonnegQuadraticForm (Lp ℝ 2 μ)) (hDense : Dense (Q.domain : Set (Lp ℝ 2 μ)))
    (b : Lp ℝ 2 μ) (u' : Q.domain) (hu' : (u' : Lp ℝ 2 μ) ∈ (Q.associatedOperator hDense).domain)
    (hLu' : Q.associatedOperator hDense ⟨u', hu'⟩ = b) :
    ∀ v : Q.domain,
      (1 / 2 : ℝ) * Q.form u' - ∫ x, b x * (u' : Lp ℝ 2 μ) x ∂μ ≤
      (1 / 2 : ℝ) * Q.form v - ∫ x, b x * (v : Lp ℝ 2 μ) x ∂μ := by
  have hinner_eq : ∀ f g : Lp ℝ 2 μ, ⟪f, g⟫ = ∫ x, f x * g x ∂μ := fun f g => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  have hpolar : ∀ w : Q.domain, Q.polar u' w = ∫ x, b x * (w : Lp ℝ 2 μ) x ∂μ := fun w => by
    have h := (Q.associatedOperator_apply_iff hDense ⟨u', hu'⟩ b).mp hLu' w
    rw [hinner_eq] at h
    exact h
  intro v
  have hexpand : Q.form v = Q.form u' + 2 * Q.polar u' (v - u') + Q.form (v - u') := by
    have hv_eq : v = u' + (v - u') := (add_sub_cancel u' v).symm
    conv_lhs => rw [hv_eq]
    rw [← Q.polar_self, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Q.polar_self, Q.polar_self, Q.polar_symm (v - u') u']
    ring
  have hsub_int : ∫ x, b x * ((v - u' : Q.domain) : Lp ℝ 2 μ) x ∂μ =
      (∫ x, b x * (v : Lp ℝ 2 μ) x ∂μ) - (∫ x, b x * (u' : Lp ℝ 2 μ) x ∂μ) := by
    rw [← hinner_eq, ← hinner_eq, ← hinner_eq]
    have hcoe : ((v - u' : Q.domain) : Lp ℝ 2 μ) = (v : Lp ℝ 2 μ) - (u' : Lp ℝ 2 μ) :=
      Submodule.coe_sub Q.domain v u'
    rw [hcoe, inner_sub_right]
  have hpol_sub := hpolar (v - u')
  rw [hsub_int] at hpol_sub
  linarith [Q.nonneg (v - u')]

end Helpers

/-! ## Section 2: Main Theorem 1 (`thm_main`) -/

section MainTheorem

/-- **Main Theorem 1 (`thm:main`, Regular transport — `sections/setting.tex:274-286`,
`sections/fourestimates.tex:340-348`).**
Assume `(H1)`, `(H2)`, and `(R)`, and let `Q_k`, `A_k`, `I_k` and `Q`, `L` be the discrete and
continuum objects:
- `Q` is closed and `L` is self-adjoint with compact shifted resolvent and strictly finite
  eigenvalues `λ_m` diverging to `+∞` (`0 < λ_1`, 0-indexed);
- **(i) Solutions:** for any mean-zero data `b_disc k` with `I_k b_disc k ⇀ b` weakly in `L²(μ)`,
  `∫ b dμ = 0`, the discrete equation `L_k u_k = M_k b_k` (`A_k u_k = b_k`) and weak continuum
  equation `L u = b` admit unique mean-zero solutions `u_k` and `u ∈ D(L)`, satisfying
  `I_k u_k → u` in `L²(μ)`, `Q_k(u_k) → Q(u) = ∫ b u dμ`, and
  `‖u_k - s_k‖_m + √Q_k(u_k - s_k) → 0` for every recovery sequence `s_k` of `u`;
- **(ii) Spectra:** all min-max eigenvalues `λ_m` of `L` are finite (`λ_m < ⊤`),
  `λ_{k,m} → λ_m` for every `m : ℕ`, and `‖Π_{k,m} - Π_m‖ → 0` whenever `λ_m < λ_{m+1}`. -/
theorem thm_main {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    let hφ_cont := (hφ.continuous hY hν).continuousOn
    let Q := regularQuadraticForm S hφ_cont hR
    let L := Q.associatedOperator (dense_sobolevH1 S)
    let I := fun k => cellReconstruction S (T k) (w k) (hw k)
    let A := fun k => graphOp S (T k) (w k)
    let hA_pos := fun k => graphOp_isPositive S (T k) (w k)
    Q.IsClosed ∧
    (∀ (b_disc : ∀ k, WeightedVec (T k).m (T k).m_pos) (b : Lp ℝ 2 S.μ),
      (∀ k, ⟪b_disc k, WeightedVec.ones⟫ = 0) →
      Tendsto (fun k => toWeakSpace ℝ (Lp ℝ 2 S.μ) (I k (b_disc k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) b)) →
      (∫ x, b x ∂S.μ = 0) ∧
      (∀ k, ∃! u_k : WeightedVec (T k).m (T k).m_pos,
        ⟪u_k, WeightedVec.ones⟫ = 0 ∧ A k u_k = b_disc k) ∧
      ∃ u : Q.domain,
        ((∫ x, (u : Lp ℝ 2 S.μ) x ∂S.μ = 0) ∧
          ∃ hu : (u : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
        (∀ u' : Q.domain, (∫ x, (u' : Lp ℝ 2 S.μ) x ∂S.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
        Q.form u = ∫ x, b x * (u : Lp ℝ 2 S.μ) x ∂S.μ ∧
        ∀ u_disc : ∀ k, WeightedVec (T k).m (T k).m_pos,
          (∀ k, ⟪u_disc k, WeightedVec.ones⟫ = 0 ∧ A k (u_disc k) = b_disc k) →
          Tendsto (fun k => I k (u_disc k)) atTop (𝓝 (u : Lp ℝ 2 S.μ)) ∧
          Tendsto (fun k => graphEnergy S (T k) (w k) (u_disc k)) atTop (𝓝 (Q.form u)) ∧
          ∀ s : ∀ k, WeightedVec (T k).m (T k).m_pos, IsRecoverySeq I A Q u s →
            Tendsto (fun k => ‖u_disc k - s k‖ +
              Real.sqrt (graphEnergy S (T k) (w k) (u_disc k - s k))) atTop (𝓝 0)) ∧
    IsSelfAdjoint L ∧
    HasCompactShiftedResolvent L ∧
    (∀ m : ℕ, Q.minMaxEigenvalue m < ⊤) ∧
    (0 < (Q.minMaxEigenvalue 1).toReal) ∧
    Tendsto (fun m => (Q.minMaxEigenvalue m).toReal) atTop atTop ∧
    (∀ m : ℕ, Tendsto (fun k => discreteEigenvalue (hA_pos k) m)
      atTop (𝓝 (Q.minMaxEigenvalue m))) ∧
    (∀ m : ℕ, Q.minMaxEigenvalue m < Q.minMaxEigenvalue (m + 1) →
      Module.finrank ℝ (spectralSubspace L (Q.minMaxEigenvalue m)) = m + 1 ∧
      (∀ᶠ k in atTop,
        discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) ∧
        Module.finrank ℝ (discreteSpectralSubspace (A k) (I k)
          (discreteEigenvalue (hA_pos k) m)) = m + 1) ∧
      Tendsto (fun k => ‖discreteSpectralProjection (A k) (I k)
          (discreteEigenvalue (hA_pos k) m) -
        spectralProjection L (Q.minMaxEigenvalue m)‖) atTop (𝓝 0)) := by
  dsimp only
  let hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  let Q := regularQuadraticForm S hφ_cont hR
  let L := Q.associatedOperator (dense_sobolevH1 S)
  let I := fun k => cellReconstruction S (T k) (w k) (hw k)
  let A := fun k => graphOp S (T k) (w k)
  let hA_pos := fun k => graphOp_isPositive S (T k) (w k)
  -- Verify the four estimates required by `prop_convergence_L2`
  have hPoincare : ∃ C : ℝ, ∀ (k : ℕ) (v : WeightedVec (T k).m (T k).m_pos),
      ‖v - ⟪v, WeightedVec.ones⟫ • WeightedVec.ones‖ ^ 2 ≤ C * ⟪A k v, v⟫ :=
    ⟨poincareConst S Y, fun k v => lem_poincare S hY (T k) (w k) (hw k) v⟩
  have hCompact : ∀ (φ_idx : ℕ → ℕ), Tendsto φ_idx atTop atTop →
      ∀ (v : ∀ j, WeightedVec (T (φ_idx j)).m (T (φ_idx j)).m_pos),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ_idx j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : Lp ℝ 2 S.μ), StrictMono ψ ∧
          Tendsto (fun j => I (φ_idx (ψ j)) (v (ψ j))) atTop (𝓝 u) := by
    intro φ_idx _ v ⟨M, hM⟩
    refine lem_compactness S hY (fun j => T (φ_idx j)) (fun j => w (φ_idx j))
      (fun j => hw (φ_idx j)) v ⟨(max M 0) ^ 2 + max M 0, fun j => ?_⟩
    have hQ_nn : 0 ≤ ⟪A (φ_idx j) (v j), v j⟫ :=
      (hA_pos (φ_idx j)).inner_nonneg_left (v j)
    have hnorm_le : ‖v j‖ ≤ max M 0 := by linarith [hM j, le_max_left M 0]
    have hQ_le : ⟪A (φ_idx j) (v j), v j⟫ ≤ max M 0 := by
      linarith [hM j, norm_nonneg (v j), le_max_left M 0]
    change ‖v j‖ ^ 2 + ⟪A (φ_idx j) (v j), v j⟫ ≤ (max M 0) ^ 2 + max M 0
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hQ_le
  have hLower : ∀ (φ_idx : ℕ → ℕ), Tendsto φ_idx atTop atTop →
      ∀ (v : ∀ j, WeightedVec (T (φ_idx j)).m (T (φ_idx j)).m_pos) (u : Lp ℝ 2 S.μ),
        Tendsto (fun j => I (φ_idx j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ_idx j) (v j), v j⟫) atTop := by
    intro φ_idx hφ_top v u hstrong
    have hweak : Tendsto
        (fun j => toWeakSpace ℝ (Lp ℝ 2 S.μ) (I (φ_idx j) (v j)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) u)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 2 S.μ)).continuous.tendsto u).comp hstrong
    obtain ⟨hlb_a, hlb_b⟩ := lem_lower_bound S hY (fun j => T (φ_idx j)) (fun j => w (φ_idx j))
      (fun j => hw (φ_idx j)) hν (hH2.comp hφ_top) hφ v u hweak
    rwa [hlb_b hR] at hlb_a
  have hRecovery : ∀ v : Q.domain,
      ∃ s : ∀ k, WeightedVec (T k).m (T k).m_pos, IsRecoverySeq I A Q v s :=
    (lem_recovery S hY T w hw hν hH2 hφ hR).2.2
  have hconv := prop_convergence_L2 S.μ Q (dense_sobolevH1 S) (const_mem_sobolevH1 S 1)
    (regularQuadraticForm_add_const S hφ_cont hR) (fun _ => WeightedVec.ones) I
    (fun k => cellReconstruction_ones S (T k) (w k) (hw k)) A hA_pos
    (fun k v c => graphEnergy_add_const S (T k) (w k) v c)
    hPoincare hCompact hLower hRecovery
  rcases hconv with ⟨hClosed, hSol, hSelfAdj, hCompRes, _, hMult, _, hEigConv, hProjConv⟩
  -- Part (i): Solution convergence (upgrading uniqueness from variational to weak-operator)
  have hSol' : ∀ (b_disc : ∀ k, WeightedVec (T k).m (T k).m_pos) (b : Lp ℝ 2 S.μ),
      (∀ k, ⟪b_disc k, WeightedVec.ones⟫ = 0) →
      Tendsto (fun k => toWeakSpace ℝ (Lp ℝ 2 S.μ) (I k (b_disc k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) b)) →
      (∫ x, b x ∂S.μ = 0) ∧
      (∀ k, ∃! u_k : WeightedVec (T k).m (T k).m_pos,
        ⟪u_k, WeightedVec.ones⟫ = 0 ∧ A k u_k = b_disc k) ∧
      ∃ u : Q.domain,
        ((∫ x, (u : Lp ℝ 2 S.μ) x ∂S.μ = 0) ∧
          ∃ hu : (u : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
        (∀ u' : Q.domain, (∫ x, (u' : Lp ℝ 2 S.μ) x ∂S.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
        Q.form u = ∫ x, b x * (u : Lp ℝ 2 S.μ) x ∂S.μ ∧
        ∀ u_disc : ∀ k, WeightedVec (T k).m (T k).m_pos,
          (∀ k, ⟪u_disc k, WeightedVec.ones⟫ = 0 ∧ A k (u_disc k) = b_disc k) →
          Tendsto (fun k => I k (u_disc k)) atTop (𝓝 (u : Lp ℝ 2 S.μ)) ∧
          Tendsto (fun k => graphEnergy S (T k) (w k) (u_disc k)) atTop (𝓝 (Q.form u)) ∧
          ∀ s : ∀ k, WeightedVec (T k).m (T k).m_pos, IsRecoverySeq I A Q u s →
            Tendsto (fun k => ‖u_disc k - s k‖ +
              Real.sqrt (graphEnergy S (T k) (w k) (u_disc k - s k))) atTop (𝓝 0) := by
    intro b_disc b hb_disc hb_weak
    obtain ⟨hb_zero, hdisc_uniq, u, ⟨hu_zero, _⟩, hu_uniq_var, hu_op, hu_energy, hu_conv⟩ :=
      hSol b_disc b hb_disc hb_weak
    refine ⟨hb_zero, hdisc_uniq, u, ⟨hu_zero, hu_op⟩, ?_, hu_energy, hu_conv⟩
    intro u' hu'_zero ⟨hu'_dom, hLu'⟩
    exact hu_uniq_var u' hu'_zero
      (isMin_of_associatedOperator_eq S.μ Q (dense_sobolevH1 S) b u' hu'_dom hLu')
  -- Spectral properties: `λ_m < ⊤`, `0 < λ_1.toReal`, and `λ_m.toReal → ∞`
  have hEigFin : ∀ m : ℕ, Q.minMaxEigenvalue m < ⊤ :=
    fun m => minMaxEigenvalue_lt_top_of_regular S hφ_cont hR m
  have hEig1_pos : 0 < (Q.minMaxEigenvalue 1).toReal := by
    let oneLp : Lp ℝ 2 S.μ := Lp.const 2 S.μ (1 : ℝ)
    have hone_norm : ‖oneLp‖ = 1 := by
      rw [Lp.norm_const' (p := 2) (μ := S.μ) (c := (1 : ℝ)) (by norm_num) (by norm_num)]
      simp [probReal_univ]
    have hone_ne : oneLp ≠ 0 := fun h0 => by simp [h0] at hone_norm
    have hone_int : ∫ x, oneLp x ∂S.μ = 1 := by
      have h1 : ∫ x, oneLp x ∂S.μ = ∫ _, (1 : ℝ) ∂S.μ :=
        integral_congr_ae (Lp.coeFn_const (p := 2) (μ := S.μ) (c := (1 : ℝ)))
      rw [h1, integral_const, probReal_univ, one_smul]
    have hQ_one_zero : Q.form ⟨oneLp, const_mem_sobolevH1 S 1⟩ = 0 := by
      have h := regularQuadraticForm_add_const S hφ_cont hR 0 1
      simpa only [zero_add, one_smul, map_zero] using h
    have hpolar_one : ∀ v : Q.domain, Q.polar ⟨oneLp, const_mem_sobolevH1 S 1⟩ v = 0 := by
      intro v
      have h := regularQuadraticForm_add_const S hφ_cont hR v 1
      rw [one_smul, ← Q.polar_self, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, Q.polar_self, Q.polar_self,
        Q.polar_symm ⟨oneLp, const_mem_sobolevH1 S 1⟩ v, hQ_one_zero] at h
      have h' : Q.polar v ⟨oneLp, const_mem_sobolevH1 S 1⟩ = 0 := by linarith
      rwa [Q.polar_symm]
    have hone_mem_L : oneLp ∈ L.domain :=
      ⟨const_mem_sobolevH1 S 1, 0, fun v => by rw [hpolar_one v, inner_zero_left]⟩
    have hL_one : L ⟨oneLp, hone_mem_L⟩ = 0 :=
      (Q.associatedOperator_apply_iff (dense_sobolevH1 S) ⟨oneLp, hone_mem_L⟩ 0).mpr fun v => by
        rw [hpolar_one v, inner_zero_left]
    have hker_eq : pmapEigenspace L 0 = Submodule.span ℝ {oneLp} := by
      apply le_antisymm
      · intro u ⟨hu_dom, hLu⟩
        rw [zero_smul] at hLu
        let c : ℝ := ∫ x, u x ∂S.μ
        let w_dom : Q.domain :=
          ⟨u, Q.opDomain_le_domain hu_dom⟩ - c • ⟨oneLp, const_mem_sobolevH1 S 1⟩
        have hw_mean : ∫ x, (w_dom : Lp ℝ 2 S.μ) x ∂S.μ = 0 := by
          have hsub_ae : ((w_dom : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
              fun x => u x - c * oneLp x := by
            have hcoe : (w_dom : Lp ℝ 2 S.μ) = u - c • oneLp := rfl
            rw [hcoe]
            filter_upwards [Lp.coeFn_sub u (c • oneLp), Lp.coeFn_smul c oneLp] with x hx1 hx2
            rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul]
          rw [integral_congr_ae hsub_ae,
            integral_sub ((Lp.memLp u).integrable one_le_two)
              (((Lp.memLp oneLp).integrable one_le_two).const_mul c),
            integral_const_mul, hone_int, mul_one, sub_self]
        have hw_Ldom : (w_dom : Lp ℝ 2 S.μ) ∈ L.domain :=
          L.domain.sub_mem hu_dom (L.domain.smul_mem c hone_mem_L)
        have hLw : L ⟨w_dom, hw_Ldom⟩ = 0 := by
          have hsub : (⟨w_dom, hw_Ldom⟩ : L.domain) =
              ⟨u, hu_dom⟩ - c • ⟨oneLp, hone_mem_L⟩ := rfl
          change L.toFun ⟨w_dom, hw_Ldom⟩ = 0
          rw [hsub, map_sub, map_smul]
          change L ⟨u, hu_dom⟩ - c • L ⟨oneLp, hone_mem_L⟩ = 0
          rw [hLu, hL_one, smul_zero, sub_zero]
        have h0_conv := hSol' (fun _ => 0) 0 (fun _ => inner_zero_left _) (by
          simp only [map_zero]; exact tendsto_const_nhds)
        obtain ⟨_, _, u₀, _, hu₀_uniq, _, _⟩ := h0_conv
        have h0_eq : (0 : Q.domain) = u₀ :=
          hu₀_uniq 0 (by
            have h0_ae := Lp.coeFn_zero ℝ 2 S.μ
            change ∫ x, (0 : Lp ℝ 2 S.μ) x ∂S.μ = 0
            rw [integral_congr_ae h0_ae]; simp)
            ⟨L.domain.zero_mem, L.map_zero⟩
        have hw_eq : w_dom = 0 := (hu₀_uniq w_dom hw_mean ⟨hw_Ldom, hLw⟩).trans h0_eq.symm
        have hu_eq : u = c • oneLp := sub_eq_zero.mp (congrArg Subtype.val hw_eq)
        rw [hu_eq]
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨hone_mem_L, by rw [zero_smul]; exact hL_one⟩
    have hfinrank_ker : Module.finrank ℝ (pmapEigenspace L 0) = 1 := by
      rw [hker_eq, finrank_span_singleton hone_ne]
    have hmult0 := hMult 0
    have hncard0 : { m : ℕ | Q.minMaxEigenvalue m = 0 }.ncard = 1 := by
      have h := hmult0.2.2
      simp only [NNReal.coe_zero, ENNReal.coe_zero] at h
      exact h.trans hfinrank_ker
    have hlam0 : Q.minMaxEigenvalue 0 = 0 := by
      apply le_antisymm _ bot_le
      let V0 : Submodule ℝ (Lp ℝ 2 S.μ) := Submodule.span ℝ {oneLp}
      have hV0_le : V0 ≤ Q.domain :=
        (Submodule.span_singleton_le_iff_mem oneLp Q.domain).mpr (const_mem_sobolevH1 S 1)
      have hV0_dim : Module.finrank ℝ V0 = 0 + 1 := finrank_span_singleton hone_ne
      have hsup0 : (⨆ v : { v : Lp ℝ 2 S.μ // v ∈ V0 ∧ v ≠ 0 },
          Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2)) ≤ 0 := by
        refine iSup_le fun ⟨v, hvV, _⟩ => ?_
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvV
        have hQc : Q.form ⟨c • oneLp, hV0_le hvV⟩ = 0 := by
          have hsub : (⟨c • oneLp, hV0_le hvV⟩ : Q.domain) =
              c • ⟨oneLp, const_mem_sobolevH1 S 1⟩ := rfl
          rw [hsub, QuadraticMap.map_smul, smul_eq_mul, hQ_one_zero, mul_zero]
        have htoENN : Q.toENNReal (c • oneLp) = 0 := by
          unfold NonnegQuadraticForm.toENNReal
          split_ifs with h
          · rw [hQc, ENNReal.ofReal_zero]
          · exact absurd (hV0_le hvV) h
        simp [htoENN]
      have hmem0 : (⨆ v : { v : Lp ℝ 2 S.μ // v ∈ V0 ∧ v ≠ 0 },
          Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2)) ∈
          { r : ℝ≥0∞ | ∃ W : Submodule ℝ (Lp ℝ 2 S.μ),
            W ≤ Q.domain ∧ Module.finrank ℝ W = 0 + 1 ∧
            r = ⨆ v : { v : Lp ℝ 2 S.μ // v ∈ W ∧ v ≠ 0 },
              Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2) } :=
        ⟨V0, hV0_le, hV0_dim, rfl⟩
      exact (sInf_le hmem0).trans hsup0
    have hlam1_ne0 : Q.minMaxEigenvalue 1 ≠ 0 := by
      intro hlam1
      have hsub : ({0, 1} : Set ℕ) ⊆ { m : ℕ | Q.minMaxEigenvalue m = 0 } := by
        rintro m (rfl | rfl)
        · exact hlam0
        · exact hlam1
      have hle := Set.ncard_le_ncard hsub hmult0.2.1
      have hpair : ({0, 1} : Set ℕ).ncard = 2 := by
        rw [Set.ncard_pair (by decide : (0 : ℕ) ≠ 1)]
      omega
    exact ENNReal.toReal_pos hlam1_ne0 (hEigFin 1).ne
  have hEigTop : Tendsto (fun m => (Q.minMaxEigenvalue m).toReal) atTop atTop := by
    have hR_compact : IsCompactOperator (shiftedResolvent Q hClosed) :=
      shiftedResolvent_isCompact hClosed hCompact hRecovery
    have hRp : (shiftedResolvent Q hClosed).IsPositive := shiftedResolvent_isPositive Q hClosed
    have hRnorm : ‖shiftedResolvent Q hClosed‖ ≤ 1 := shiftedResolvent_opNorm_le_one Q hClosed
    rw [tendsto_atTop]
    intro M
    let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    let t : ℝ := (1 + M')⁻¹
    have ht_pos : 0 < t := by positivity
    refine eventually_atTop.mpr
      ⟨Module.finrank ℝ (weakAbove (shiftedResolvent Q hClosed) t), fun m hm => ?_⟩
    have hnot : ¬ (m + 1 ≤ Module.finrank ℝ (weakAbove (shiftedResolvent Q hClosed) t)) := by omega
    have hlt_t : compactMaxMin (shiftedResolvent Q hClosed) m < t :=
      lt_of_not_ge fun hge => hnot ((le_compactMaxMin_iff hR_compact hRp ht_pos m).mp hge)
    have hη_nn : 0 ≤ compactMaxMin (shiftedResolvent Q hClosed) m := compactMaxMin_nonneg hRp m
    have hη_le1 : compactMaxMin (shiftedResolvent Q hClosed) m ≤ 1 :=
      (compactMaxMin_le_opNorm _ m).trans hRnorm
    have hinv_eq := minMaxEigenvalue_eq_inv_sub_one Q hClosed (dense_sobolevH1 S) hR_compact m
    have hη_pos : 0 < compactMaxMin (shiftedResolvent Q hClosed) m := by
      refine lt_of_le_of_ne hη_nn fun h0 => ?_
      have htop : Q.minMaxEigenvalue m = ⊤ := by
        rw [hinv_eq, ← h0, ENNReal.ofReal_zero, ENNReal.inv_zero,
          ENNReal.top_sub ENNReal.one_ne_top]
      exact (hEigFin m).ne htop
    have hinv_ge : 1 + M' ≤ (compactMaxMin (shiftedResolvent Q hClosed) m)⁻¹ := by
      have h := (inv_lt_inv₀ ht_pos hη_pos).mpr hlt_t
      rw [inv_inv] at h
      exact h.le
    have htoReal : (Q.minMaxEigenvalue m).toReal =
        (compactMaxMin (shiftedResolvent Q hClosed) m)⁻¹ - 1 := by
      rw [hinv_eq, ← ENNReal.ofReal_inv_of_pos hη_pos,
        ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.toReal_ofReal (by
          have h1 : (1 : ℝ) ≤ (compactMaxMin (shiftedResolvent Q hClosed) m)⁻¹ :=
            one_le_inv₀ hη_pos |>.mpr hη_le1
          linarith)]
    rw [htoReal]
    linarith [le_max_left M 0]
  exact ⟨hClosed, hSol', hSelfAdj, hCompRes, hEigFin, hEig1_pos, hEigTop, hEigConv, hProjConv⟩

end MainTheorem

/-! ## Section 3: End-to-End Composition with Phase 1 (`cor_euclidean_spectrum`) -/

section EuclideanSpectrumBridge

/-- **End-to-end Corollary 2.1 (`cor:euclidean-spectrum`, `sections/setting.tex:288-298`):**
Direct zero-adapter composition of `thm_main` (ii) into Phase 1's `Framework.cor_euclidean_spectrum`
for the Laguerre graph Laplacians `L_k = graphLaplacian S (T k) (w k)` and mass-normalized
operators `A_k = graphOp S (T k) (w k)`. -/
theorem thm_main_euclidean_spectrum {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y) [∀ k, NeZero (T k).n]
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    let hφ_cont := (hφ.continuous hY hν).continuousOn
    let Q := regularQuadraticForm S hφ_cont hR
    let hL := fun k => graphLaplacian_posSemidef S (T k) (w k)
    let eigA := fun k =>
      ascendingEigenvalues (massNormalizedOp_isPositive (T k).m_pos (hL k)).isSymmetric
        (WeightedVec.finrank_weightedVec (T k).m (T k).m_pos)
    let eigEuc := fun k => ascendingMatrixEigenvalues (hL k).isHermitian
    (∀ (k : ℕ) (j : Fin (T k).n),
      (Finset.univ.inf' Finset.univ_nonempty (T k).m) * eigA k j ≤ eigEuc k j ∧
      eigEuc k j ≤ (Finset.univ.sup' Finset.univ_nonempty (T k).m) * eigA k j) ∧
    ((∀ (k : ℕ) (i : Fin (T k).n), (T k).m i = ((T k).n : ℝ)⁻¹) →
      Tendsto (fun k => ((T k).n : ℝ≥0∞) * discreteMatrixEigenvalue (hL k) 1)
        atTop (𝓝 (ENNReal.ofReal (Q.minMaxEigenvalue 1).toReal)) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∃ hk : 1 < (T k).n,
        |((T k).n : ℝ) * eigEuc k ⟨1, hk⟩ - (Q.minMaxEigenvalue 1).toReal| < ε) ∧
    Tendsto (fun k => eigA k ⟨(T k).n - 1, Nat.sub_lt (NeZero.pos (T k).n) one_pos⟩)
      atTop atTop ∧
    (∀ M : ℝ, ∀ᶠ k in atTop, ∃ hk : 1 < (T k).n,
      M ≤ eigA k ⟨(T k).n - 1, Nat.sub_lt (NeZero.pos (T k).n) one_pos⟩ /
        eigA k ⟨1, hk⟩) := by
  have hm := thm_main S hY T w hw hν hH2 hφ hR
  refine cor_euclidean_spectrum (fun k => (T k).m_pos)
    (fun k => graphLaplacian_posSemidef S (T k) (w k)) hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 ?_
  intro j
  rw [ENNReal.ofReal_toReal (hm.2.2.2.2.1 j).ne]
  exact hm.2.2.2.2.2.2.2.1 j

end EuclideanSpectrumBridge

/-! ## Section 4: Unconditional Main Theorem 2 & Gaussian Inference (Phase 2 → Phase 3 → Phase 1) -/

section DerivativesBridge

open LaguerreLaplacian.Derivatives

lemma targetMeasure_compl_closure_eq_zero {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (f : C(closure Y, ℝ)) :
    targetMeasure Y f (closure Y)ᶜ = 0 := by
  rw [targetMeasure, withDensity_apply _ isClosed_closure.measurableSet.compl]
  refine setLIntegral_eq_zero isClosed_closure.measurableSet.compl fun y hy => ?_
  have hyY : y ∉ Y := fun h => hy (subset_closure h)
  simp [densityOn, hyY]

/-- Discharge Phase 3's discrete Poincaré kernel condition `hker` directly from `lem_poincare`. -/
private lemma kernel_graphLaplacianOfSeeds_const {d N : ℕ} [NeZero d] [NeZero N]
    (src : SourceData d) (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz_inj : Function.Injective z)
    (hz_mem : ∀ i, z i ∈ closure Y) (w' : Fin N → ℝ)
    (hm_pos : ∀ i, 0 < src.μ (laguerreCellOfSeeds src.Ω z w' i))
    (u : Fin N → ℝ) (hLu : graphLaplacianOfSeeds src z w' *ᵥ u = 0) :
    ∃ c : ℝ, ∀ i, u i = c := by
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  let m : Fin N → ℝ := fun i => (src.μ (laguerreCellOfSeeds src.Ω z w' i)).toReal
  have hm_pos' : ∀ i, 0 < m i := fun i =>
    ENNReal.toReal_pos (hm_pos i).ne' (measure_ne_top src.μ _)
  have hm_sum : ∑ i : Fin N, m i = 1 := by
    let m₀ : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    let T₀ : DiscreteTarget d (closure Y) :=
      { n := N, z := z, z_mem := hz_mem, z_inj := hz_inj, m := m₀,
        m_pos := fun _ => inv_pos.mpr hN_pos,
        m_sum := by simp [m₀, hN_pos.ne'] }
    have hint := integral_eq_sum_setIntegral_laguerreCell src T₀ w' (integrable_const (1 : ℝ))
    have hlhs : ∫ _, (1 : ℝ) ∂src.μ = 1 := by simp [probReal_univ]
    rw [hlhs] at hint
    rw [hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    rfl
  let T : DiscreteTarget d (closure Y) :=
    { n := N, z := z, z_mem := hz_mem, z_inj := hz_inj, m := m,
      m_pos := hm_pos', m_sum := hm_sum }
  have hw' : IsDiscreteKantorovichPotential src T w' :=
    (cellMassMap_eq_iff_isDiscreteKantorovichPotential src T w').mp rfl
  have hpoin := lem_poincare src hcomp T w' hw' ⟨u⟩
  have hge0 : graphEnergy src T w' ⟨u⟩ = 0 := by
    rw [graphEnergy_eq_dotProduct]
    change u ⬝ᵥ (graphLaplacianOfSeeds src z w' *ᵥ u) = 0
    rw [hLu, dotProduct_zero]
  rw [hge0, mul_zero] at hpoin
  have hnorm0 : ‖(⟨u⟩ : WeightedVec T.m T.m_pos) -
      ⟪(⟨u⟩ : WeightedVec T.m T.m_pos), WeightedVec.ones⟫ • WeightedVec.ones‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hpoin (sq_nonneg _))
  have heq : (⟨u⟩ : WeightedVec T.m T.m_pos) =
      ⟪(⟨u⟩ : WeightedVec T.m T.m_pos), WeightedVec.ones⟫ • WeightedVec.ones :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine ⟨⟪(⟨u⟩ : WeightedVec T.m T.m_pos), WeightedVec.ones⟫, fun i => ?_⟩
  have hi := congrArg (fun v : WeightedVec T.m T.m_pos => v.toFun i) heq
  change u i = ⟪(⟨u⟩ : WeightedVec T.m T.m_pos), WeightedVec.ones⟫ * 1 at hi
  linarith

open scoped Classical in
/-- **Unconditional Main Theorem 2 (`thm:derivatives`, `sections/setting.tex`):**
Direct end-to-end composition of Phase 2 (`lem_poincare`, `thm_main`) into Phase 3's
`Derivatives.thm_derivatives`, discharging both `hker` and `hMain` from `(H1)` and `(R)`
for an arbitrary sequence of fixed-seed discrete targets satisfying compact-uniform narrow
and score convergence (`eq:discrete-target-uniform`--`eq:discrete-score-uniform`). -/
theorem thm_derivatives_unconditional {d r : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget_unif : ∀ K, IsCompact K → K ⊆ D → ∀ η : C(closure Y, ℝ),
      TendstoUniformlyOn
        (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) atTop K)
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (lam Lam : EuclideanSpace ℝ (Fin r) → ℝ)
    (hR : ∀ θ ∈ D, RegularTransportBounds src.Ω (φ θ) (lam θ) (Lam θ)) :
    let hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
    let Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ) := fun θ =>
      if hθ : θ ∈ D then
        letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
          isProbabilityMeasure_targetMeasure hY_meas
            (fun y => (hp_pos θ hθ y).le) (hp_prob θ hθ)
        regularQuadraticForm src
          ((hφ θ hθ).continuous hcomp (targetMeasure_compl_closure_eq_zero (p θ))).continuousOn
          (hR θ hθ)
      else
        { domain := sobolevH1 src
          form := 0
          nonneg := fun _ => le_rfl }
    let hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)) := fun θ hθ => by
      dsimp only [Q]; simp only [hθ, ↓reduceDIte]; exact dense_sobolevH1 src
    (∃ φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ,
      (∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] φ θ) ∧
      ContDiffOn ℝ 1 φLp D ∧
      (∀ θ (hθ : θ ∈ D), ∀ a : Fin r,
        let L := (Q θ).associatedOperator (hDense θ hθ)
        let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
        let dφ := fderiv ℝ φLp θ (EuclideanSpace.single a 1)
        (dφ ∈ (Q θ).domain ∧
          (∫ x, dφ x ∂src.μ = 0) ∧
          ∃ hu : dφ ∈ L.domain, L ⟨dφ, hu⟩ = rhs) ∧
        (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) →
          (u' : Lp ℝ 2 src.μ) = dφ)) ∧
      (∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
        TendstoUniformlyOn
          (fun k θ ↦ fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (T.z k) (w k θ')) θ
            (EuclideanSpace.single a 1))
          (fun θ ↦ fderiv ℝ φLp θ (EuclideanSpace.single a 1)) atTop K)) ∧
    (ContDiffOn ℝ 1 src.ρ src.Ω →
      ∀ {q : ℕ} (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        (∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω) →
        (∀ ℓ, ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
          ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0) →
        ContDiffOn ℝ 1 (obsVec src g φ) D ∧
        (∀ k, ContDiffOn ℝ 1
          (fun θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ) D) ∧
        (∀ K, IsCompact K → K ⊆ D →
          TendstoUniformlyOn
            (fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ)
            (obsVec src g φ) atTop K ∧
          TendstoUniformlyOn
            (fun k θ ↦ fderiv ℝ
              (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (T.z k) (w k θ'')) θ') θ)
            (fderiv ℝ (obsVec src g φ)) atTop K)) := by
  classical
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  let Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ) := fun θ =>
    if hθ : θ ∈ D then
      letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
        isProbabilityMeasure_targetMeasure hY_meas
          (fun y => (hp_pos θ hθ y).le) (hp_prob θ hθ)
      regularQuadraticForm src
        ((hφ θ hθ).continuous hcomp (targetMeasure_compl_closure_eq_zero (p θ))).continuousOn
        (hR θ hθ)
    else
      { domain := sobolevH1 src
        form := 0
        nonneg := fun _ => le_rfl }
  have hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)) := fun θ hθ => by
    dsimp only [Q]; simp only [hθ, ↓reduceDIte]; exact dense_sobolevH1 src
  refine thm_derivatives src Y hY_meas hD p hp_diff hp_pos hp_prob T hTarget_unif hScore_unif
    w hw φ hφ hφ_mean Q hDense ?_ ?_
  · intro k w' hm_pos u hLu
    have : NeZero (T.n k) := T.neZero_n k
    exact kernel_graphLaplacianOfSeeds_const src Y (T.z k) (T.z_inj k) (T.z_mem k) w' hm_pos u hLu
  · intro θ hθ n_seq _ z_seq hz_inj hz_mem m_seq hm_pos hm_sum w_seq hw_seq hH2_seq b_seq b
      hb_zero hb_tend
    let _ : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
      isProbabilityMeasure_targetMeasure hY_meas
        (fun y => (hp_pos θ hθ y).le) (hp_prob θ hθ)
    let T_seq : ℕ → DiscreteTarget d (closure Y) := fun j =>
      { n := n_seq j, z := z_seq j, z_mem := hz_mem j, z_inj := hz_inj j,
        m := m_seq j, m_pos := hm_pos j, m_sum := hm_sum j }
    have hw_seq' : ∀ j, IsDiscreteKantorovichPotential src (T_seq j) (w_seq j) := fun j =>
      (cellMassMap_eq_iff_isDiscreteKantorovichPotential src (T_seq j) (w_seq j)).mp (hw_seq j)
    have hH2_seq' : Tendsto (fun j => (T_seq j).measure.toProbabilityMeasure) atTop
        (𝓝 (targetMeasure Y (p θ)).toProbabilityMeasure) := hH2_seq
    have hweak : Tendsto (fun j => toWeakSpace ℝ (Lp ℝ 2 src.μ)
          (cellReconstruction src (T_seq j) (w_seq j) (hw_seq' j) ⟨b_seq j⟩))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 src.μ) b)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 2 src.μ)).continuous.tendsto b).comp hb_tend
    have hb_orth : ∀ j, ⟪(⟨b_seq j⟩ : WeightedVec (T_seq j).m (T_seq j).m_pos),
        WeightedVec.ones⟫ = 0 := fun j => by
      change ∑ i, m_seq j i * b_seq j i * 1 = 0
      simpa only [mul_one] using hb_zero j
    have hmain := (thm_main src hcomp T_seq w_seq hw_seq'
      (targetMeasure_compl_closure_eq_zero (p θ)) hH2_seq' (hφ θ hθ) (hR θ hθ)).2.1
      (fun j => ⟨b_seq j⟩) b hb_orth hweak
    obtain ⟨_, _, u, hu_sol, hu_uniq, _, hu_conv⟩ := hmain
    have hQ_eq : Q θ = regularQuadraticForm src
        ((hφ θ hθ).continuous hcomp (targetMeasure_compl_closure_eq_zero (p θ))).continuousOn
        (hR θ hθ) := by
      dsimp only [Q]; simp only [hθ, ↓reduceDIte]
    have hcast : ∀ (Q₁ Q₂ : NonnegQuadraticForm (Lp ℝ 2 src.μ)) (hQ : Q₁ = Q₂)
        (hD₁ : Dense (Q₁.domain : Set (Lp ℝ 2 src.μ)))
        (hD₂ : Dense (Q₂.domain : Set (Lp ℝ 2 src.μ))),
        (∃ u : Q₂.domain,
          ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
            ∃ hu : (u : Lp ℝ 2 src.μ) ∈ (Q₂.associatedOperator hD₂).domain,
              Q₂.associatedOperator hD₂ ⟨u, hu⟩ = b) ∧
          (∀ u' : Q₂.domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
            (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ (Q₂.associatedOperator hD₂).domain,
              Q₂.associatedOperator hD₂ ⟨u', hu'⟩ = b) → u' = u) ∧
          ∀ (u_seq : ∀ j, Fin (n_seq j) → ℝ),
            (∀ j, (∑ i, m_seq j i * u_seq j i = 0) ∧
              graphLaplacianOfSeeds src (z_seq j) (w_seq j) *ᵥ u_seq j =
                Matrix.diagonal (m_seq j) *ᵥ b_seq j) →
            Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (u_seq j))
              atTop (𝓝 (u : Lp ℝ 2 src.μ))) →
        (∃ u : Q₁.domain,
          ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
            ∃ hu : (u : Lp ℝ 2 src.μ) ∈ (Q₁.associatedOperator hD₁).domain,
              Q₁.associatedOperator hD₁ ⟨u, hu⟩ = b) ∧
          (∀ u' : Q₁.domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
            (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ (Q₁.associatedOperator hD₁).domain,
              Q₁.associatedOperator hD₁ ⟨u', hu'⟩ = b) → u' = u) ∧
          ∀ (u_seq : ∀ j, Fin (n_seq j) → ℝ),
            (∀ j, (∑ i, m_seq j i * u_seq j i = 0) ∧
              graphLaplacianOfSeeds src (z_seq j) (w_seq j) *ᵥ u_seq j =
                Matrix.diagonal (m_seq j) *ᵥ b_seq j) →
            Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (u_seq j))
              atTop (𝓝 (u : Lp ℝ 2 src.μ))) := by
      rintro _ _ rfl _ _ h; exact h
    refine hcast (Q θ) _ hQ_eq (hDense θ hθ) (dense_sobolevH1 src) ⟨u, hu_sol, hu_uniq, ?_⟩
    intro u_seq hu_seq
    refine (hu_conv (fun j => ⟨u_seq j⟩) fun j => ⟨?_, ?_⟩).1
    · change ∑ i, m_seq j i * u_seq j i * 1 = 0
      simpa only [mul_one] using (hu_seq j).1
    · exact (graphOp_eq_iff_mulVec src (T_seq j) (w_seq j) ⟨u_seq j⟩ ⟨b_seq j⟩).mpr (hu_seq j).2

/-- **Unconditional Corollary 4.5 (`cor:gaussian-inference`):**
End-to-end Phase 2 → Phase 3 → Phase 1 Bayesian Gaussian inference directly from `(H1)` and `(R)`
for an arbitrary fixed-seed target sequence satisfying `eq:discrete-target-uniform`--
`eq:discrete-score-uniform`. -/
theorem thm_derivatives_gaussian_inference_unconditional {d r q : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget_unif : ∀ K, IsCompact K → K ⊆ D → ∀ η : C(closure Y, ℝ),
      TendstoUniformlyOn
        (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) atTop K)
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (lam Lam : EuclideanSpace ℝ (Fin r) → ℝ)
    (hR : ∀ θ ∈ D, RegularTransportBounds src.Ω (φ θ) (lam θ) (Lam θ))
    (hρ : ContDiffOn ℝ 1 src.ρ src.Ω)
    (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : ∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω)
    (hg_bdry : ∀ ℓ,
      ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
      ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0)
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    let S := obsVec src g φ
    let S_N := fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ
    (∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn (fun N ↦ negLogLikelihood Γ y (S_N N))
        (negLogLikelihood Γ y S) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gradient (negLogLikelihood Γ y (S_N N)))
        (gradient (negLogLikelihood Γ y S)) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gaussNewtonMatrix Γ (S_N N))
        (gaussNewtonMatrix Γ S) atTop K) ∧
    (∀ (π₀ : Measure (EuclideanSpace ℝ (Fin r))),
      [IsProbabilityMeasure π₀] → π₀ Dᶜ = 0 →
      Tendsto (fun N ↦
        tvDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0)) ∧
    (∀ θbar ∈ D, ∀ (θbar_N : ℕ → EuclideanSpace ℝ (Fin r)),
      (∀ N, θbar_N N ∈ D) → Tendsto θbar_N atTop (𝓝 θbar) →
      ∀ (θ₀ : EuclideanSpace ℝ (Fin r)) {C₀ : Matrix (Fin r) (Fin r) ℝ},
      C₀.PosDef →
      (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel S θbar) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
          (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)) ∧
      (∀ N, (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel (S_N N) (θbar_N N)) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
            (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
          (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))) ∧
      Tendsto (fun N ↦
        affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
          (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        tvDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0)) := by
  have h := (thm_derivatives_unconditional src Y hY_meas hD p hp_diff hp_pos hp_prob T
    hTarget_unif hScore_unif w hw φ hφ hφ_mean lam Lam hR).2 hρ g hg hg_bdry
  exact LaguerreLaplacian.gaussian_inference hD h.1 h.2.1 h.2.2 y hΓ

open scoped Classical in
/-- **Specialization (`rmk:review-quadrature` (a)):** Unconditional Main Theorem 2 for shrinking
target partitions `P : TargetPartitionSeq d Y`. -/
theorem thm_derivatives_unconditional_ofPartition {d r : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (P.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (P.z k) (w k θ) = partitionMass P p k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (lam Lam : EuclideanSpace ℝ (Fin r) → ℝ)
    (hR : ∀ θ ∈ D, RegularTransportBounds src.Ω (φ θ) (lam θ) (Lam θ)) :
    let hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
    let Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ) := fun θ =>
      if hθ : θ ∈ D then
        letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
          isProbabilityMeasure_targetMeasure P.measurableSet_Y
            (fun y => (hp_pos θ hθ y).le) (hp_prob θ hθ)
        regularQuadraticForm src
          ((hφ θ hθ).continuous hcomp (targetMeasure_compl_closure_eq_zero (p θ))).continuousOn
          (hR θ hθ)
      else
        { domain := sobolevH1 src
          form := 0
          nonneg := fun _ => le_rfl }
    let hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)) := fun θ hθ => by
      dsimp only [Q]; simp only [hθ, ↓reduceDIte]; exact dense_sobolevH1 src
    (∃ φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ,
      (∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] φ θ) ∧
      ContDiffOn ℝ 1 φLp D ∧
      (∀ θ (hθ : θ ∈ D), ∀ a : Fin r,
        let L := (Q θ).associatedOperator (hDense θ hθ)
        let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
        let dφ := fderiv ℝ φLp θ (EuclideanSpace.single a 1)
        (dφ ∈ (Q θ).domain ∧
          (∫ x, dφ x ∂src.μ = 0) ∧
          ∃ hu : dφ ∈ L.domain, L ⟨dφ, hu⟩ = rhs) ∧
        (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) →
          (u' : Lp ℝ 2 src.μ) = dφ)) ∧
      (∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
        TendstoUniformlyOn
          (fun k θ ↦ fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (P.z k) (w k θ')) θ
            (EuclideanSpace.single a 1))
          (fun θ ↦ fderiv ℝ φLp θ (EuclideanSpace.single a 1)) atTop K)) ∧
    (ContDiffOn ℝ 1 src.ρ src.Ω →
      ∀ {q : ℕ} (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        (∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω) →
        (∀ ℓ, ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
          ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0) →
        ContDiffOn ℝ 1 (obsVec src g φ) D ∧
        (∀ k, ContDiffOn ℝ 1
          (fun θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (P.z k) (w k θ')) θ) D) ∧
        (∀ K, IsCompact K → K ⊆ D →
          TendstoUniformlyOn
            (fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (P.z k) (w k θ')) θ)
            (obsVec src g φ) atTop K ∧
          TendstoUniformlyOn
            (fun k θ ↦ fderiv ℝ
              (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (P.z k) (w k θ'')) θ') θ)
            (fderiv ℝ (obsVec src g φ)) atTop K)) :=
  thm_derivatives_unconditional src Y P.measurableSet_Y hD p hp_diff hp_pos hp_prob
    (FixedSeedTargetSeq.ofPartition p hp_diff hp_pos hp_prob P)
    (ofPartition_target_unif p hp_diff hp_pos hp_prob P)
    (ofPartition_score_unif hD p hp_diff hp_pos hp_prob P)
    w hw φ hφ hφ_mean lam Lam hR

open scoped Classical in
/-- **Specialization (`rmk:review-quadrature` (b)):** Unconditional Main Theorem 2 for positive
quadrature weights `Qseq : QuadratureSeq d Y`. -/
theorem thm_derivatives_unconditional_ofQuadrature {d r : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (Qseq : QuadratureSeq d Y)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (Qseq.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (Qseq.z k) (w k θ) = quadratureMass Qseq p k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (lam Lam : EuclideanSpace ℝ (Fin r) → ℝ)
    (hR : ∀ θ ∈ D, RegularTransportBounds src.Ω (φ θ) (lam θ) (Lam θ)) :
    let hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
    let Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ) := fun θ =>
      if hθ : θ ∈ D then
        letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
          isProbabilityMeasure_targetMeasure hY_meas
            (fun y => (hp_pos θ hθ y).le) (hp_prob θ hθ)
        regularQuadraticForm src
          ((hφ θ hθ).continuous hcomp (targetMeasure_compl_closure_eq_zero (p θ))).continuousOn
          (hR θ hθ)
      else
        { domain := sobolevH1 src
          form := 0
          nonneg := fun _ => le_rfl }
    let hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)) := fun θ hθ => by
      dsimp only [Q]; simp only [hθ, ↓reduceDIte]; exact dense_sobolevH1 src
    (∃ φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ,
      (∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] φ θ) ∧
      ContDiffOn ℝ 1 φLp D ∧
      (∀ θ (hθ : θ ∈ D), ∀ a : Fin r,
        let L := (Q θ).associatedOperator (hDense θ hθ)
        let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
        let dφ := fderiv ℝ φLp θ (EuclideanSpace.single a 1)
        (dφ ∈ (Q θ).domain ∧
          (∫ x, dφ x ∂src.μ = 0) ∧
          ∃ hu : dφ ∈ L.domain, L ⟨dφ, hu⟩ = rhs) ∧
        (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) →
          (u' : Lp ℝ 2 src.μ) = dφ)) ∧
      (∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
        TendstoUniformlyOn
          (fun k θ ↦ fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (Qseq.z k) (w k θ')) θ
            (EuclideanSpace.single a 1))
          (fun θ ↦ fderiv ℝ φLp θ (EuclideanSpace.single a 1)) atTop K)) ∧
    (ContDiffOn ℝ 1 src.ρ src.Ω →
      ∀ {q : ℕ} (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        (∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω) →
        (∀ ℓ, ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
          ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0) →
        ContDiffOn ℝ 1 (obsVec src g φ) D ∧
        (∀ k, ContDiffOn ℝ 1
          (fun θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (Qseq.z k) (w k θ')) θ) D) ∧
        (∀ K, IsCompact K → K ⊆ D →
          TendstoUniformlyOn
            (fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (Qseq.z k) (w k θ')) θ)
            (obsVec src g φ) atTop K ∧
          TendstoUniformlyOn
            (fun k θ ↦ fderiv ℝ
              (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (Qseq.z k) (w k θ'')) θ') θ)
            (fderiv ℝ (obsVec src g φ)) atTop K)) :=
  thm_derivatives_unconditional src Y hY_meas hD p hp_diff hp_pos hp_prob
    (FixedSeedTargetSeq.ofQuadrature p hp_diff hp_pos Qseq)
    (ofQuadrature_target_unif hD p hp_diff hp_pos hp_prob Qseq)
    (ofQuadrature_score_unif hY_meas hD p hp_diff hp_pos hp_prob Qseq)
    w hw φ hφ hφ_mean lam Lam hR

end DerivativesBridge

end LaguerreLaplacian
