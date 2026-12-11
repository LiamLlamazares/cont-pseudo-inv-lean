/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.StructureBasic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Tear Structure Part (d): Local `C^{1,1}` Charts and Hessian Jump Decomposition

Proves Part (d) of `lem:jump-structure`
(`sections/discontinuoustransport.tex:144-156`, `appendices/liftedHessians.tex:120-229`):

- **Section 1 (`LipschitzCylinderSubgraph`):** pure-Mathlib proof that the subgraph and supergraph
  of a Lipschitz graph inside a Euclidean cylinder (`|h| < s₀ / 2`) are `IsBoundedLipschitzDomain`.
- **Section 2 (`QuadraticSidesAndCharts`):** quadratic side separation (`eq:quadratic-sides`) and
  tangency (`eq:quadratic-tangency`) valid on all of `closure Ω_i ∩ closure Ω_j` (including `∂Ω`,
  reused in Part (e)), and existence of local `C^{1,1}` charts (`IsLocalC11Chart`) at every
  regular tear point `x₀ ∈ Σ \ J`.
- **Section 3 (`HessianJumpDecomp`):** measurability of `jumpGradPhi` and `tearNormal`, weak
  gradient of `⟪∇φ, v⟫` on `Ω_l`, local Gauss--Green jump identity on each chart via `EXT-PDE-2d`,
  patching on `int Ω \ J` via `SmoothPartitionOfUnity`, and extension across `J` via `EXT-GMT-3`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Manifold Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section LipschitzCylinderSubgraph

/-- Basic properties of orthogonal projection `projPerp u v = v - ⟪v, u⟫ • u` for unit `u`. -/
lemma inner_projPerp_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪projPerp u v, u⟫ = 0 := by
  unfold projPerp
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    sub_self]

lemma projPerp_add_inner_smul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    projPerp u v + ⟪v, u⟫ • u = v := by
  unfold projPerp
  abel

lemma norm_sq_eq_norm_sq_projPerp_add {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ‖projPerp u v‖ ^ 2 + ⟪v, u⟫ ^ 2 := by
  have hde : v = projPerp u v + ⟪v, u⟫ • u := (projPerp_add_inner_smul u v).symm
  conv_lhs => rw [hde]
  rw [norm_add_sq_real, real_inner_smul_right, inner_projPerp_self hu v, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]

lemma norm_projPerp_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖projPerp u v‖ ≤ ‖v‖ := by
  have hsq := norm_sq_eq_norm_sq_projPerp_add hu v
  nlinarith [norm_nonneg (projPerp u v), norm_nonneg v, sq_nonneg ⟪v, u⟫]

lemma projPerp_projPerp {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    projPerp u (projPerp u v) = projPerp u v := by
  unfold projPerp
  rw [show ⟪v - ⟪v, u⟫ • u, u⟫ = 0 from inner_projPerp_self hu v, zero_smul, sub_zero]

lemma projPerp_neg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    projPerp (-u) v = projPerp u v := by
  simp [projPerp, inner_neg_right, smul_neg, neg_smul]

lemma projPerp_sub {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    projPerp u (v - w) = projPerp u v - projPerp u w := by
  unfold projPerp
  rw [inner_sub_left, sub_smul]
  abel

lemma projPerp_add {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    projPerp u (v + w) = projPerp u v + projPerp u w := by
  unfold projPerp
  rw [inner_add_left, add_smul]
  abel

lemma projPerp_smul {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    projPerp u (c • v) = c • projPerp u v := by
  unfold projPerp
  rw [real_inner_smul_left, mul_smul, smul_sub]

lemma projPerp_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    projPerp u u = 0 := by
  unfold projPerp
  rw [real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]

lemma projPerp_of_inner_zero {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} (h : ⟪v, u⟫ = 0) :
    projPerp u v = v := by
  simp [projPerp, h]

lemma lipschitzWith_projPerp {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    LipschitzWith 1 (projPerp u) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← projPerp_sub]
  exact norm_projPerp_le hu (v - w)

lemma graphCylinder_neg_axis {d : ℕ} (x₀ u : EuclideanSpace ℝ (Fin d)) (r s₀ : ℝ) :
    graphCylinder x₀ (-u) r s₀ = graphCylinder x₀ u r s₀ := by
  ext x
  simp [graphCylinder, projPerp_neg, inner_neg_right, abs_neg]

/-- Radial retraction onto the closed ball of radius `r > 0` is 1-Lipschitz in any real inner
product space. -/
noncomputable def radialRetract {d : ℕ} (r : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ r then v else (r / ‖v‖) • v

lemma radialRetract_eq_self {d : ℕ} {r : ℝ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ r) :
    radialRetract r v = v := by
  simp [radialRetract, hv]

lemma norm_radialRetract_le {d : ℕ} {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin d)) :
    ‖radialRetract r v‖ ≤ r := by
  unfold radialRetract
  split_ifs with hv
  · exact hv
  · have hpos : 0 < ‖v‖ := hr.trans (not_le.mp hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le), div_mul_cancel₀ _ hpos.ne']

lemma lipschitzWith_radialRetract {d : ℕ} {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (radialRetract (d := d) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖radialRetract r x - radialRetract r y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    nlinarith [norm_nonneg (radialRetract r x - radialRetract r y), norm_nonneg (x - y)]
  by_cases hx : ‖x‖ ≤ r <;> by_cases hy : ‖y‖ ≤ r
  · simp [radialRetract, hx, hy]
  · simp only [radialRetract, hx, ↓reduceIte, hy]
    have hy_gt : r < ‖y‖ := not_le.mp hy
    have hy_pos : 0 < ‖y‖ := hr.trans hy_gt
    have hny : ‖(r / ‖y‖) • y‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
    rw [norm_sub_sq_real, norm_sub_sq_real, hny, real_inner_smul_right]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hcs2 : ⟪x, y⟫ ≤ r * ‖y‖ := hcs.trans (mul_le_mul_of_nonneg_right hx hy_pos.le)
    have hfrac : 1 - r / ‖y‖ > 0 := sub_pos.mpr ((div_lt_one hy_pos).mpr hy_gt)
    have hbound : 2 * (1 - r / ‖y‖) * ⟪x, y⟫ ≤ 2 * (1 - r / ‖y‖) * (r * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs2 (by linarith)
    have hid : 2 * (1 - r / ‖y‖) * (r * ‖y‖) = 2 * r * (‖y‖ - r) := by
      field_simp [hy_pos.ne']
    have hdiff_eq : (‖y‖ ^ 2 - r ^ 2) - 2 * r * (‖y‖ - r) = (‖y‖ - r) ^ 2 := by ring
    have h2 : 2 * (r / ‖y‖) * ⟪x, y⟫ - 2 * ⟪x, y⟫ = -(2 * (1 - r / ‖y‖) * ⟪x, y⟫) := by ring
    nlinarith [sq_nonneg (‖y‖ - r)]
  · simp only [radialRetract, hx, ↓reduceIte, hy]
    have hx_gt : r < ‖x‖ := not_le.mp hx
    have hx_pos : 0 < ‖x‖ := hr.trans hx_gt
    have hnx : ‖(r / ‖x‖) • x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
    rw [norm_sub_sq_real, norm_sub_sq_real, hnx, real_inner_smul_left]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hcs2 : ⟪x, y⟫ ≤ ‖x‖ * r := hcs.trans (mul_le_mul_of_nonneg_left hy hx_pos.le)
    have hfrac : 1 - r / ‖x‖ > 0 := sub_pos.mpr ((div_lt_one hx_pos).mpr hx_gt)
    have hbound : 2 * (1 - r / ‖x‖) * ⟪x, y⟫ ≤ 2 * (1 - r / ‖x‖) * (‖x‖ * r) :=
      mul_le_mul_of_nonneg_left hcs2 (by linarith)
    have hid : 2 * (1 - r / ‖x‖) * (‖x‖ * r) = 2 * r * (‖x‖ - r) := by
      field_simp [hx_pos.ne']
    nlinarith [sq_nonneg (‖x‖ - r)]
  · simp only [radialRetract, hx, ↓reduceIte, hy]
    have hx_gt : r < ‖x‖ := not_le.mp hx
    have hy_gt : r < ‖y‖ := not_le.mp hy
    have hx_pos : 0 < ‖x‖ := hr.trans hx_gt
    have hy_pos : 0 < ‖y‖ := hr.trans hy_gt
    have hnx : ‖(r / ‖x‖) • x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
    have hny : ‖(r / ‖y‖) • y‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
    rw [norm_sub_sq_real, norm_sub_sq_real, hnx, hny, real_inner_smul_left, real_inner_smul_right]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hprod_ge : r ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
    have h1 : 0 ≤ (‖x‖ * ‖y‖ - r ^ 2) * (‖x‖ * ‖y‖ - ⟪x, y⟫) :=
      mul_nonneg (sub_nonneg.mpr hprod_ge) (sub_nonneg.mpr hcs)
    have hkey : 2 * (r / ‖x‖) * (r / ‖y‖) * ⟪x, y⟫ - 2 * ⟪x, y⟫ =
        -2 * (‖x‖ * ‖y‖ - r ^ 2) * (⟪x, y⟫ / (‖x‖ * ‖y‖)) := by
      field_simp [hx_pos.ne', hy_pos.ne']
      ring
    have hdiv_le : ⟪x, y⟫ / (‖x‖ * ‖y‖) ≤ 1 := (div_le_one (mul_pos hx_pos hy_pos)).mpr hcs
    have hmul_le : (‖x‖ * ‖y‖ - r ^ 2) * (⟪x, y⟫ / (‖x‖ * ‖y‖)) ≤ ‖x‖ * ‖y‖ - r ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hdiv_le (sub_nonneg.mpr hprod_ge)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Implicit Lipschitz zero-level solver for strongly vertically increasing continuous functions. -/
lemma lipschitz_implicit_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hmono : ∀ η s₁ s₂, s₁ ≤ s₂ → c * (s₂ - s₁) ≤ F η s₂ - F η s₁)
    (hcont : ∀ η, Continuous (F η))
    (hlip : ∀ η₁ η₂ s, |F η₁ s - F η₂ s| ≤ M * ‖η₁ - η₂‖)
    (hzero : F 0 0 = 0) :
    ∃ g : E → ℝ, g 0 = 0 ∧ LipschitzWith (⟨M / c, div_nonneg hM hc.le⟩ : ℝ≥0) g ∧
      ∀ η s, F η s < 0 ↔ s < g η := by
  have hex : ∀ η, ∃ s : ℝ, F η s = 0 := by
    intro η
    set R : ℝ := (|F η 0| + 1) / c
    have hR_pos : 0 < R := div_pos (by positivity) hc
    have hneg : F η (-R) ≤ 0 := by
      have h1 := hmono η (-R) 0 (by linarith)
      have hcR : c * R = |F η 0| + 1 := mul_div_cancel₀ _ hc.ne'
      have : F η 0 ≤ |F η 0| := le_abs_self _
      linarith
    have hpos : 0 ≤ F η R := by
      have h1 := hmono η 0 R hR_pos.le
      have hcR : c * R = |F η 0| + 1 := mul_div_cancel₀ _ hc.ne'
      have : -|F η 0| ≤ F η 0 := neg_abs_le _
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (F η (-R)) (F η R) := ⟨hneg, hpos⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -R ≤ R) (hcont η).continuousOn h0_mem
    exact ⟨s, hs⟩
  choose g hg using hex
  have hstrict : ∀ η s₁ s₂, s₁ < s₂ → F η s₁ < F η s₂ := fun η s₁ s₂ hlt => by
    have h1 := hmono η s₁ s₂ hlt.le
    have h2 : 0 < c * (s₂ - s₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  have hg0 : g 0 = 0 := by
    rcases lt_trichotomy (g 0) 0 with hlt | heq | hgt
    · exact absurd (hg 0) (ne_of_lt ((hstrict 0 (g 0) 0 hlt).trans_eq hzero))
    · exact heq
    · exact absurd (hg 0) (ne_of_gt (hzero.symm.trans_lt (hstrict 0 0 (g 0) hgt)))
  have hiff : ∀ η s, F η s < 0 ↔ s < g η := by
    intro η s
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have : 0 ≤ F η s := by
        rw [← hg η]
        have := hmono η (g η) s hge
        nlinarith
      linarith
    · intro hlt
      rw [← hg η]
      exact hstrict η s (g η) hlt
  have hglip : LipschitzWith (⟨M / c, div_nonneg hM hc.le⟩ : ℝ≥0) g := by
    refine LipschitzWith.of_dist_le_mul fun η₁ η₂ => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hstep : c * |g η₁ - g η₂| ≤ M * ‖η₁ - η₂‖ := by
      rcases le_total (g η₁) (g η₂) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h1 := hmono η₁ (g η₁) (g η₂) hle
        rw [hg η₁, sub_zero] at h1
        have h2 := hlip η₁ η₂ (g η₂)
        rw [hg η₂, sub_zero] at h2
        exact h1.trans ((le_abs_self _).trans h2)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 := hmono η₁ (g η₂) (g η₁) hle
        rw [hg η₁, zero_sub] at h1
        have h2 := hlip η₁ η₂ (g η₂)
        rw [hg η₂, sub_zero] at h2
        exact h1.trans ((neg_le_abs _).trans h2)
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hdiv
    change |g η₁ - g η₂| ≤ M / c * ‖η₁ - η₂‖
    calc |g η₁ - g η₂| ≤ c⁻¹ * (M * ‖η₁ - η₂‖) := hdiv
      _ = M / c * ‖η₁ - η₂‖ := by ring
  exact ⟨g, hg0, hglip, hiff⟩

/-- 1-Lipschitzness of the clamped circle height `t ↦ √(r² - (min (r/2) |t|)²)` for `r > 0`. -/
private lemma abs_sqrt_sub_sq_le {r a b : ℝ} (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha : a ≤ r / 2) (hb0 : 0 ≤ b) (hb : b ≤ r / 2) :
    |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| ≤ |a - b| := by
  have ha_ge : r / 2 ≤ Real.sqrt (r ^ 2 - a ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hb_ge : r / 2 ≤ Real.sqrt (r ^ 2 - b ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsum_ge : r ≤ Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (r ^ 2 - b ^ 2) := by linarith
  have hsum_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (r ^ 2 - b ^ 2) := hr.trans_le hsum_ge
  have hprod : (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)) *
      (Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (r ^ 2 - b ^ 2)) = b ^ 2 - a ^ 2 := by
    have h1 : Real.sqrt (r ^ 2 - a ^ 2) ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
    have h2 : Real.sqrt (r ^ 2 - b ^ 2) ^ 2 = r ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have habs_eq : |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| *
      (Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (r ^ 2 - b ^ 2)) = (a + b) * |a - b| := by
    have h1 := congrArg abs hprod
    rw [abs_mul, abs_of_pos hsum_pos] at h1
    rw [h1, show b ^ 2 - a ^ 2 = (a + b) * (b - a) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha0 hb0), abs_sub_comm]
  have hmul : |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| * r ≤ r * |a - b| := by
    calc |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| * r
        ≤ |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| *
            (Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (r ^ 2 - b ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = (a + b) * |a - b| := habs_eq
      _ ≤ r * |a - b| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hmul' : r * |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| ≤ r * |a - b| := by
    linarith
  exact le_of_mul_le_mul_left hmul' hr

/-- Local Lipschitz graph characterization of the lateral cylinder inequality
`‖projPerp u₀ (x - x₀)‖ < r` near a lateral boundary point `y₀` along any tilted outward unit vector
`u = c₁ • er + c₂ • u₀` with `c₁ > 0` and `c₁² + c₂² = 1`. -/
private lemma cylinder_radial_graph {d : ℕ}
    {x₀ u₀ y₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1)
    {r : ℝ} (hr : 0 < r) (hξ₀_norm : ‖projPerp u₀ (y₀ - x₀)‖ = r)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1) :
    let er := r⁻¹ • projPerp u₀ (y₀ - x₀)
    let u := c₁ • er + c₂ • u₀
    ‖u‖ = 1 ∧
    ∃ (h_rad : EuclideanSpace ℝ (Fin d) → ℝ) (L_rad : ℝ≥0),
      LipschitzWith L_rad h_rad ∧ h_rad 0 = 0 ∧
      ∀ x ∈ Metric.ball y₀ (r / 4),
        ‖projPerp u₀ (x - x₀)‖ < r ↔ ⟪x - y₀, u⟫ < h_rad (projPerp u (x - y₀)) := by
  intro er u
  set ξ₀ := projPerp u₀ (y₀ - x₀)
  have her_norm : ‖er‖ = 1 := by
    dsimp only [er]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hξ₀_norm, inv_mul_cancel₀ hr.ne']
  have her_u₀ : ⟪er, u₀⟫ = 0 := by
    dsimp only [er]
    rw [real_inner_smul_left, inner_projPerp_self hu₀, mul_zero]
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖c₁ • er‖ = |c₁| := by rw [norm_smul, her_norm, mul_one, Real.norm_eq_abs]
    have h2 : ‖c₂ • u₀‖ = |c₂| := by rw [norm_smul, hu₀, mul_one, Real.norm_eq_abs]
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, her_u₀, mul_zero, mul_zero, mul_zero, add_zero]
      exact hc_sq
    nlinarith [norm_nonneg u]
  let h_rad : EuclideanSpace ℝ (Fin d) → ℝ := fun η =>
    c₁⁻¹ * (Real.sqrt (r ^ 2 - (min (r / 2) ‖projPerp er (projPerp u₀ η)‖) ^ 2) - r - ⟪η, er⟫)
  have h_rad0 : h_rad 0 = 0 := by
    simp [h_rad, projPerp, min_eq_right (by positivity : (0 : ℝ) ≤ r / 2), Real.sqrt_sq hr.le]
  have h_rad_lip : LipschitzWith (⟨2 * c₁⁻¹, by positivity⟩ : ℝ≥0) h_rad := by
    refine LipschitzWith.of_dist_le_mul fun η₁ η₂ => ?_
    rw [Real.dist_eq, dist_eq_norm]
    set a := min (r / 2) ‖projPerp er (projPerp u₀ η₁)‖
    set b := min (r / 2) ‖projPerp er (projPerp u₀ η₂)‖
    have ha0 : 0 ≤ a := le_min (by positivity) (norm_nonneg _)
    have hb0 : 0 ≤ b := le_min (by positivity) (norm_nonneg _)
    have h1 : |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| ≤ |a - b| :=
      abs_sqrt_sub_sq_le hr ha0 (min_le_left _ _) hb0 (min_le_left _ _)
    have h2 : |a - b| ≤ ‖η₁ - η₂‖ := by
      have hm : |min (r / 2) ‖projPerp er (projPerp u₀ η₁)‖ -
          min (r / 2) ‖projPerp er (projPerp u₀ η₂)‖| ≤
          |‖projPerp er (projPerp u₀ η₁)‖ - ‖projPerp er (projPerp u₀ η₂)‖| := by
        rcases le_total (r / 2) ‖projPerp er (projPerp u₀ η₁)‖ with h1' | h1' <;>
        rcases le_total (r / 2) ‖projPerp er (projPerp u₀ η₂)‖ with h2' | h2'
        · simp [min_eq_left h1', min_eq_left h2']
        · rw [min_eq_left h1', min_eq_right h2', abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right h1', min_eq_left h2', abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · simp [min_eq_right h1', min_eq_right h2']
      calc |a - b| ≤ |‖projPerp er (projPerp u₀ η₁)‖ - ‖projPerp er (projPerp u₀ η₂)‖| := hm
        _ ≤ ‖projPerp er (projPerp u₀ η₁) - projPerp er (projPerp u₀ η₂)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖projPerp er (projPerp u₀ (η₁ - η₂))‖ := by rw [← projPerp_sub, ← projPerp_sub]
        _ ≤ ‖projPerp u₀ (η₁ - η₂)‖ := norm_projPerp_le her_norm _
        _ ≤ ‖η₁ - η₂‖ := norm_projPerp_le hu₀ _
    have h3 : |⟪η₁, er⟫ - ⟪η₂, er⟫| ≤ ‖η₁ - η₂‖ := by
      rw [← inner_sub_left]
      simpa [her_norm] using abs_real_inner_le_norm (η₁ - η₂) er
    have hdiff : h_rad η₁ - h_rad η₂ =
        c₁⁻¹ * ((Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)) -
          (⟪η₁, er⟫ - ⟪η₂, er⟫)) := by
      dsimp only [h_rad, a, b]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hc₁)]
    have htri : |(Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)) -
        (⟪η₁, er⟫ - ⟪η₂, er⟫)| ≤ 2 * ‖η₁ - η₂‖ := by
      calc |(Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)) - (⟪η₁, er⟫ - ⟪η₂, er⟫)|
          ≤ |Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - b ^ 2)| + |⟪η₁, er⟫ - ⟪η₂, er⟫| :=
            abs_sub _ _
        _ ≤ ‖η₁ - η₂‖ + ‖η₁ - η₂‖ := add_le_add (h1.trans h2) h3
        _ = 2 * ‖η₁ - η₂‖ := by ring
    change c₁⁻¹ * _ ≤ (2 * c₁⁻¹) * ‖η₁ - η₂‖
    nlinarith [inv_pos.mpr hc₁]
  refine ⟨hu_norm, h_rad, ⟨2 * c₁⁻¹, by positivity⟩, h_rad_lip, h_rad0, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  set η := projPerp u (x - y₀)
  set s := ⟪x - y₀, u⟫
  set η_perp := projPerp er (projPerp u₀ η)
  have hxy : x - y₀ = η + s • u := (projPerp_add_inner_smul u (x - y₀)).symm
  have hξ₀_eq : ξ₀ = r • er := by
    dsimp only [er, ξ₀]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hproj_u : projPerp u₀ u = c₁ • er := by
    have hp1 : projPerp u₀ (c₁ • er) = c₁ • er := by
      rw [projPerp_smul, projPerp_of_inner_zero her_u₀]
    have hp2 : projPerp u₀ (c₂ • u₀) = 0 := by
      rw [projPerp_smul, projPerp_self hu₀, smul_zero]
    dsimp only [u]
    rw [projPerp_add, hp1, hp2, add_zero]
  have hproj_x : projPerp u₀ (x - x₀) = (r + ⟪η, er⟫ + c₁ * s) • er + η_perp := by
    have h1 : projPerp u₀ (x - x₀) = ξ₀ + projPerp u₀ η + s • projPerp u₀ u := by
      have hdecomp : x - x₀ = (y₀ - x₀) + (η + s • u) := by rw [← hxy]; abel
      rw [hdecomp, projPerp_add, projPerp_add, projPerp_smul, add_assoc]
    have h2 : projPerp u₀ η = ⟪η, er⟫ • er + η_perp := by
      have h3 : ⟪projPerp u₀ η, er⟫ = ⟪η, er⟫ := by
        unfold projPerp
        rw [inner_sub_left, real_inner_smul_left, real_inner_comm er u₀, her_u₀, mul_zero,
          sub_zero]
      have h4 := (projPerp_add_inner_smul er (projPerp u₀ η)).symm
      rw [h3] at h4
      dsimp only [η_perp]
      rw [add_comm] at h4
      exact h4
    rw [h1, hξ₀_eq, h2, hproj_u, smul_smul]
    module
  have hperp_orth : ⟪η_perp, er⟫ = 0 := inner_projPerp_self her_norm _
  have hnorm_sq : ‖projPerp u₀ (x - x₀)‖ ^ 2 = (r + ⟪η, er⟫ + c₁ * s) ^ 2 + ‖η_perp‖ ^ 2 := by
    have hn1 : ‖(r + ⟪η, er⟫ + c₁ * s) • er‖ = |r + ⟪η, er⟫ + c₁ * s| := by
      rw [norm_smul, her_norm, mul_one, Real.norm_eq_abs]
    rw [hproj_x, norm_add_sq_real, real_inner_smul_left, real_inner_comm η_perp er, hperp_orth,
      mul_zero, mul_zero, add_zero, hn1, sq_abs]
  have hη_le : ‖η‖ < r / 4 := (norm_projPerp_le hu_norm (x - y₀)).trans_lt hx
  have hη_perp_le : ‖η_perp‖ < r / 2 := by
    calc ‖η_perp‖ ≤ ‖projPerp u₀ η‖ := norm_projPerp_le her_norm _
      _ ≤ ‖η‖ := norm_projPerp_le hu₀ _
      _ < r / 4 := hη_le
      _ < r / 2 := by linarith
  have hs_abs : |s| < r / 4 := by
    have hcs : |s| ≤ ‖x - y₀‖ := by simpa [s, hu_norm] using abs_real_inner_le_norm (x - y₀) u
    exact hcs.trans_lt hx
  have hηr_abs : |⟪η, er⟫| < r / 4 := by
    have hcs : |⟪η, er⟫| ≤ ‖η‖ := by simpa [her_norm] using abs_real_inner_le_norm η er
    exact hcs.trans_lt hη_le
  have hc₁_le1 : c₁ ≤ 1 := by nlinarith [sq_nonneg c₂]
  have hpos_rad : 0 < r + ⟪η, er⟫ + c₁ * s := by
    have hcs1 : -(r / 4) < ⟪η, er⟫ := (abs_lt.mp hηr_abs).1
    have hcs2 : -(r / 4) < c₁ * s := by
      have : |c₁ * s| < r / 4 := by
        rw [abs_mul, abs_of_pos hc₁]
        calc c₁ * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right hc₁_le1 (abs_nonneg _)
          _ = |s| := one_mul _
          _ < r / 4 := hs_abs
      exact (abs_lt.mp this).1
    linarith
  have hmin_eq : min (r / 2) ‖η_perp‖ = ‖η_perp‖ := min_eq_right hη_perp_le.le
  have hrad_nn : 0 ≤ r ^ 2 - ‖η_perp‖ ^ 2 := by nlinarith [norm_nonneg η_perp]
  have hsq_iff : ‖projPerp u₀ (x - x₀)‖ < r ↔
      (r + ⟪η, er⟫ + c₁ * s) ^ 2 + ‖η_perp‖ ^ 2 < r ^ 2 := by
    rw [← hnorm_sq]
    constructor
    · intro hlt; exact sq_lt_sq' (by linarith [norm_nonneg (projPerp u₀ (x - x₀))]) hlt
    · intro hlt; nlinarith [norm_nonneg (projPerp u₀ (x - x₀))]
  rw [hsq_iff]
  have hlt_sqrt : (r + ⟪η, er⟫ + c₁ * s) ^ 2 + ‖η_perp‖ ^ 2 < r ^ 2 ↔
      r + ⟪η, er⟫ + c₁ * s < Real.sqrt (r ^ 2 - ‖η_perp‖ ^ 2) := by
    constructor
    · intro hlt
      have h1 : (r + ⟪η, er⟫ + c₁ * s) ^ 2 < r ^ 2 - ‖η_perp‖ ^ 2 := by linarith
      calc r + ⟪η, er⟫ + c₁ * s
          = Real.sqrt ((r + ⟪η, er⟫ + c₁ * s) ^ 2) := (Real.sqrt_sq hpos_rad.le).symm
        _ < Real.sqrt (r ^ 2 - ‖η_perp‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    · intro hlt
      have h1 : (r + ⟪η, er⟫ + c₁ * s) ^ 2 < Real.sqrt (r ^ 2 - ‖η_perp‖ ^ 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (r ^ 2 - ‖η_perp‖ ^ 2)]) hlt
      rw [Real.sq_sqrt hrad_nn] at h1
      linarith
  rw [hlt_sqrt]
  dsimp only [h_rad]
  rw [hmin_eq]
  constructor
  · intro hlt
    have h1 : c₁ * s < Real.sqrt (r ^ 2 - ‖η_perp‖ ^ 2) - r - ⟪η, er⟫ := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hc₁)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at h2
  · intro hlt
    have h1 := mul_lt_mul_of_pos_left hlt hc₁
    rw [← mul_assoc, mul_inv_cancel₀ hc₁.ne', one_mul] at h1
    linarith

/-- Pure-Mathlib theorem: the subgraph `{ x ∈ graphCylinder x₀ u₀ r s₀ | ⟪x - x₀, u₀⟫ < h (...) }`
of a globally Lipschitz, axis-invariant function `h` satisfying `|h ξ| < s₀ / 2` on
`‖projPerp u₀ ξ‖ ≤ r` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_cylinder_subgraph {d : ℕ}
    {x₀ u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1)
    {r s₀ : ℝ} (hr : 0 < r) (hs₀ : 0 < s₀)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (_h_inv : ∀ ξ, h (projPerp u₀ ξ) = h ξ)
    (h_lip : LipschitzWith L h)
    (h_abs : ∀ ξ, ‖projPerp u₀ ξ‖ ≤ r → |h ξ| < s₀ / 2) :
    IsBoundedLipschitzDomain
      { x ∈ graphCylinder x₀ u₀ r s₀ | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) } := by
  set U : Set (EuclideanSpace ℝ (Fin d)) :=
    { x ∈ graphCylinder x₀ u₀ r s₀ | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
  have hU_mem : ∀ x, x ∈ U ↔
      ‖projPerp u₀ (x - x₀)‖ < r ∧ -s₀ < ⟪x - x₀, u₀⟫ ∧
        ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := by
    intro x
    simp only [U, graphCylinder, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hlt := h_abs (projPerp u₀ (x - x₀)) (by rw [projPerp_projPerp hu₀]; exact h1.le)
      exact ⟨⟨h1, h2, h3.trans ((le_abs_self _).trans_lt (hlt.trans (by linarith)))⟩, h3⟩
  have hU_open : IsOpen U := by
    have hc1 : Continuous (fun x => ‖projPerp u₀ (x - x₀)‖) := by unfold projPerp; fun_prop
    have hc2 : Continuous (fun x => ⟪x - x₀, u₀⟫) := by fun_prop
    have hc3 : Continuous (fun x => h (projPerp u₀ (x - x₀))) :=
      h_lip.continuous.comp (by unfold projPerp; fun_prop)
    exact (isOpen_graphCylinder x₀ u₀ r s₀).inter (isOpen_lt hc2 hc3)
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_ball (x := x₀) (r := r + s₀)).subset ?_
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq := norm_sq_eq_norm_sq_projPerp_add hu₀ (x - x₀)
    have h1 : ‖projPerp u₀ (x - x₀)‖ < r := hx.1.1
    have h2 : |⟪x - x₀, u₀⟫| < s₀ := hx.1.2
    have h2' : ⟪x - x₀, u₀⟫ ^ 2 < s₀ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ⟪x - x₀, u₀⟫]) h2
    have h1' : ‖projPerp u₀ (x - x₀)‖ ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (projPerp u₀ (x - x₀))]) h1
    nlinarith [norm_nonneg (x - x₀)]
  refine ⟨hU_open, hU_bdd, fun y₀ hy₀ => ?_⟩
  -- Closure bounds on `y₀ ∈ frontier U = closure U \ U`.
  set ξ₀ := projPerp u₀ (y₀ - x₀)
  set t₀ := ⟪y₀ - x₀, u₀⟫
  have hy₀_cl : y₀ ∈ closure U := hy₀.1
  have hy₀_notU : y₀ ∉ U := fun h => hy₀.2 (by rwa [hU_open.interior_eq])
  have hcl_props : ‖ξ₀‖ ≤ r ∧ -s₀ ≤ t₀ ∧ t₀ ≤ h ξ₀ := by
    have hc1 : Continuous (fun x => ‖projPerp u₀ (x - x₀)‖) := by unfold projPerp; fun_prop
    have hc2 : Continuous (fun x => ⟪x - x₀, u₀⟫) := by fun_prop
    have hc3 : Continuous (fun x => h (projPerp u₀ (x - x₀))) :=
      h_lip.continuous.comp (by unfold projPerp; fun_prop)
    have hF_closed : IsClosed
        { x | ‖projPerp u₀ (x - x₀)‖ ≤ r ∧ -s₀ ≤ ⟪x - x₀, u₀⟫ ∧
          ⟪x - x₀, u₀⟫ ≤ h (projPerp u₀ (x - x₀)) } :=
      (isClosed_le hc1 continuous_const).inter
        ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 hc3))
    have hU_sub : U ⊆ { x | ‖projPerp u₀ (x - x₀)‖ ≤ r ∧ -s₀ ≤ ⟪x - x₀, u₀⟫ ∧
        ⟪x - x₀, u₀⟫ ≤ h (projPerp u₀ (x - x₀)) } := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := (hU_mem x).mp hx
      exact ⟨h1.le, h2.le, h3.le⟩
    exact closure_minimal hU_sub hF_closed hy₀_cl
  have hξ₀_abs : |h ξ₀| < s₀ / 2 := h_abs ξ₀ (by rw [projPerp_projPerp hu₀]; exact hcl_props.1)
  have ht_gap : -s₀ < h ξ₀ := by linarith [(abs_lt.mp hξ₀_abs).1]
  -- Helper: shrink a local cylinder radius so `|g ξ| < s_loc / 2` for globally Lipschitz `g` with
  -- `g 0 = 0`, and stay inside any ball `Metric.ball y₀ ρ`.
  have mk_chart : ∀ (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) (Lg : ℝ≥0)
      (ρ : ℝ), ‖u‖ = 1 → LipschitzWith Lg g → g 0 = 0 → 0 < ρ →
      (∀ x ∈ Metric.ball y₀ ρ, x ∈ U ↔ ⟪x - y₀, u⟫ < g (projPerp u (x - y₀))) →
      ∃ (u' : EuclideanSpace ℝ (Fin d)) (r' s' : ℝ)
        (h' : EuclideanSpace ℝ (Fin d) → ℝ) (L' : ℝ≥0),
        ‖u'‖ = 1 ∧ 0 < r' ∧ 0 < s' ∧ LipschitzWith L' h' ∧ h' 0 = 0 ∧
        (∀ ξ, ⟪ξ, u'⟫ = 0 → ‖ξ‖ < r' → |h' ξ| < s' / 2) ∧
        ∀ x ∈ graphCylinder y₀ u' r' s',
          x ∈ U ↔ ⟪x - y₀, u'⟫ < h' (projPerp u' (x - y₀)) := by
    intro u g Lg ρ hu hg_lip hg0 hρ hiff
    set s' : ℝ := ρ / 2
    have hs'_pos : 0 < s' := by positivity
    set r' : ℝ := min (ρ / 2) (s' / (4 * ((Lg : ℝ) + 1)))
    have hr'_pos : 0 < r' := lt_min (by positivity) (div_pos hs'_pos (by positivity))
    refine ⟨u, r', s', g, Lg, hu, hr'_pos, hs'_pos, hg_lip, hg0, ?_, ?_⟩
    · intro ξ _ hξ
      have hdist := hg_lip.dist_le_mul ξ 0
      rw [hg0, Real.dist_eq, sub_zero, dist_zero_right] at hdist
      have hr'_le : r' ≤ s' / (4 * ((Lg : ℝ) + 1)) := min_le_right _ _
      calc |g ξ| ≤ (Lg : ℝ) * ‖ξ‖ := hdist
        _ ≤ ((Lg : ℝ) + 1) * r' := by
            have : (Lg : ℝ) * ‖ξ‖ ≤ ((Lg : ℝ) + 1) * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact this.trans (mul_le_mul_of_nonneg_left hξ.le (by positivity))
        _ ≤ ((Lg : ℝ) + 1) * (s' / (4 * ((Lg : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hr'_le (by positivity)
        _ = s' / 4 := by field_simp [show (Lg : ℝ) + 1 ≠ 0 by positivity]
        _ < s' / 2 := by linarith
    · intro x hx
      apply hiff x
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq := norm_sq_eq_norm_sq_projPerp_add hu (x - y₀)
      have h1 : ‖projPerp u (x - y₀)‖ < ρ / 2 := hx.1.trans_le (min_le_left _ _)
      have h2 : |⟪x - y₀, u⟫| < ρ / 2 := hx.2
      have h1' : ‖projPerp u (x - y₀)‖ ^ 2 < (ρ / 2) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (projPerp u (x - y₀))]) h1
      have h2' : ⟪x - y₀, u⟫ ^ 2 < (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ⟪x - y₀, u⟫]) h2
      nlinarith [norm_nonneg (x - y₀)]
  -- Case split on whether `y₀` lies on the interior of the lateral wall/caps (`‖ξ₀‖ < r`) or
  -- on the lateral boundary (`‖ξ₀‖ = r`).
  by_cases hrad : ‖ξ₀‖ < r
  · -- Strictly inside lateral radius: either `t₀ = -s₀` (bottom cap) or `t₀ = h ξ₀` (top graph).
    have hor : t₀ = -s₀ ∨ t₀ = h ξ₀ := by
      rcases eq_or_lt_of_le hcl_props.2.1 with hbot | hbot_lt
      · exact Or.inl hbot.symm
      · rcases eq_or_lt_of_le hcl_props.2.2 with htop | htop_lt
        · exact Or.inr htop
        · exact absurd ((hU_mem y₀).mpr ⟨hrad, hbot_lt, htop_lt⟩) hy₀_notU
    rcases hor with hbot | htop
    · -- Bottom cap (`‖ξ₀‖ < r`, `t₀ = -s₀`): outward axis `-u₀`, flat graph `g = 0`.
      have hgap_top : 0 < h ξ₀ - t₀ := by linarith
      set ρ : ℝ := min (r - ‖ξ₀‖) (min (h ξ₀ - t₀) (s₀ / 2) / (2 * ((L : ℝ) + 1)))
      have hρ_pos : 0 < ρ := lt_min (sub_pos.mpr hrad)
        (div_pos (lt_min hgap_top (by positivity)) (by positivity))
      refine mk_chart (-u₀) (fun _ => 0) 0 ρ (by rw [norm_neg, hu₀]) (LipschitzWith.const 0) rfl
        hρ_pos ?_
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hξx : ‖projPerp u₀ (x - x₀)‖ < r := by
        have htri : ‖projPerp u₀ (x - x₀)‖ ≤ ‖ξ₀‖ + ‖x - y₀‖ := by
          have : projPerp u₀ (x - x₀) = ξ₀ + projPerp u₀ (x - y₀) := by
            dsimp only [ξ₀]; rw [← projPerp_add, show y₀ - x₀ + (x - y₀) = x - x₀ by abel]
          rw [this]
          linarith [norm_add_le ξ₀ (projPerp u₀ (x - y₀)), norm_projPerp_le hu₀ (x - y₀)]
        linarith [hx.trans_le (min_le_left _ _)]
      have htop_x : ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := by
        have h1 : ⟪x - x₀, u₀⟫ ≤ t₀ + ‖x - y₀‖ := by
          have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
            dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
          have hcs : ⟪x - y₀, u₀⟫ ≤ ‖x - y₀‖ := by
            simpa [hu₀] using real_inner_le_norm (x - y₀) u₀
          linarith
        have h2 : |h (projPerp u₀ (x - x₀)) - h ξ₀| ≤ (L : ℝ) * ‖x - y₀‖ := by
          have hl := h_lip.dist_le_mul (projPerp u₀ (x - x₀)) ξ₀
          rw [Real.dist_eq, dist_eq_norm, ← projPerp_sub,
            show x - x₀ - (y₀ - x₀) = x - y₀ by abel] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀ _) L.coe_nonneg)
        have hρ2 : ρ ≤ (h ξ₀ - t₀) / (2 * ((L : ℝ) + 1)) :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
        have hmul : ((L : ℝ) + 1) * ‖x - y₀‖ < (h ξ₀ - t₀) / 2 := by
          calc ((L : ℝ) + 1) * ‖x - y₀‖
              < ((L : ℝ) + 1) * ρ := mul_lt_mul_of_pos_left hx (by positivity)
            _ ≤ ((L : ℝ) + 1) * ((h ξ₀ - t₀) / (2 * ((L : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hρ2 (by positivity)
            _ = (h ξ₀ - t₀) / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
        linarith [(abs_le.mp h2).1]
      rw [hU_mem x]
      have hbot_iff : -s₀ < ⟪x - x₀, u₀⟫ ↔ ⟪x - y₀, -u₀⟫ < 0 := by
        rw [inner_neg_right, neg_lt_zero]
        have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
          dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
        rw [hbot] at this
        constructor <;> intro h <;> linarith
      exact ⟨fun ⟨_, h2, _⟩ => hbot_iff.mp h2, fun h2 => ⟨hξx, hbot_iff.mpr h2, htop_x⟩⟩
    · -- Top graph (`‖ξ₀‖ < r`, `t₀ = h ξ₀`): outward axis `u₀`, graph `ζ ↦ h (ξ₀ + ζ) - h ξ₀`.
      have hgap_bot : 0 < t₀ + s₀ := by linarith
      set ρ : ℝ := min (r - ‖ξ₀‖) (t₀ + s₀)
      have hρ_pos : 0 < ρ := lt_min (sub_pos.mpr hrad) hgap_bot
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ => h (ξ₀ + ζ) - h ξ₀
      have hg_lip : LipschitzWith L g := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        have hl := h_lip.dist_le_mul (ξ₀ + a) (ξ₀ + b)
        simpa [g, Real.dist_eq, dist_eq_norm] using hl
      refine mk_chart u₀ g L ρ hu₀ hg_lip (by simp [g]) hρ_pos ?_
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hξx : ‖projPerp u₀ (x - x₀)‖ < r := by
        have htri : ‖projPerp u₀ (x - x₀)‖ ≤ ‖ξ₀‖ + ‖x - y₀‖ := by
          have : projPerp u₀ (x - x₀) = ξ₀ + projPerp u₀ (x - y₀) := by
            dsimp only [ξ₀]; rw [← projPerp_add, show y₀ - x₀ + (x - y₀) = x - x₀ by abel]
          rw [this]
          linarith [norm_add_le ξ₀ (projPerp u₀ (x - y₀)), norm_projPerp_le hu₀ (x - y₀)]
        linarith [hx.trans_le (min_le_left _ _)]
      have hbot_x : -s₀ < ⟪x - x₀, u₀⟫ := by
        have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
          dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
        have hcs : -‖x - y₀‖ ≤ ⟪x - y₀, u₀⟫ := by
          have h1 := (abs_le.mp (abs_real_inner_le_norm (x - y₀) u₀)).1
          simpa [hu₀] using h1
        linarith [hx.trans_le (min_le_right _ _)]
      rw [hU_mem x]
      have htop_iff : ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) ↔
          ⟪x - y₀, u₀⟫ < g (projPerp u₀ (x - y₀)) := by
        have h1 : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
          dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
        have h2 : ξ₀ + projPerp u₀ (x - y₀) = projPerp u₀ (x - x₀) := by
          dsimp only [ξ₀]; rw [← projPerp_add, show y₀ - x₀ + (x - y₀) = x - x₀ by abel]
        dsimp only [g]
        rw [h2, htop] at *
        constructor <;> intro h <;> linarith
      exact ⟨fun ⟨_, _, h3⟩ => htop_iff.mp h3, fun h3 => ⟨hξx, hbot_x, htop_iff.mpr h3⟩⟩
  · -- Lateral wall or corner: `‖ξ₀‖ = r`.
    have hξ₀_norm : ‖ξ₀‖ = r := le_antisymm hcl_props.1 (not_lt.mp hrad)
    set er : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ₀
    have her_norm : ‖er‖ = 1 := by
      dsimp only [er]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hξ₀_norm, inv_mul_cancel₀ hr.ne']
    have her_u₀ : ⟪er, u₀⟫ = 0 := by
      dsimp only [er, ξ₀]
      rw [real_inner_smul_left, inner_projPerp_self hu₀, mul_zero]
    -- Now split on `t₀ = -s₀`, `t₀ = h ξ₀`, or `-s₀ < t₀ < h ξ₀`.
    rcases eq_or_lt_of_le hcl_props.2.1 with hbot | hbot_lt
    · -- Bottom corner (`‖ξ₀‖ = r`, `t₀ = -s₀`): tilted axis `(1/√2) • (er - u₀)`.
      have hbot' : t₀ = -s₀ := hbot.symm
      set c : ℝ := 1 / Real.sqrt 2
      have hc_pos : 0 < c := by positivity
      have hc_sq : c ^ 2 + (-c) ^ 2 = 1 := by
        dsimp only [c]
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [show Real.sqrt 2 ≠ 0 by positivity]
        nlinarith
      obtain ⟨hu_norm, h_rad, L_rad, h_rad_lip, h_rad0, h_rad_iff⟩ :=
        cylinder_radial_graph hu₀ hr hξ₀_norm hc_pos hc_sq
      set u := c • er + (-c) • u₀
      let h_bot : EuclideanSpace ℝ (Fin d) → ℝ := fun η => Real.sqrt 2 * ⟪η, u₀⟫
      have h_bot_lip : LipschitzWith (⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ : ℝ≥0) h_bot := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [Real.dist_eq, dist_eq_norm]
        dsimp only [h_bot]
        rw [← mul_sub, ← inner_sub_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact mul_le_mul_of_nonneg_left (by simpa [hu₀] using abs_real_inner_le_norm (a - b) u₀)
          (Real.sqrt_nonneg 2)
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun η => min (h_rad η) (h_bot η)
      have hg_lip : LipschitzWith (max L_rad ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩) g :=
        h_rad_lip.min h_bot_lip
      have hg0 : g 0 = 0 := by simp [g, h_rad0, h_bot]
      have hgap_top : 0 < h ξ₀ - t₀ := by linarith
      set ρ : ℝ := min (r / 4) ((h ξ₀ - t₀) / (2 * ((L : ℝ) + 1)))
      have hρ_pos : 0 < ρ := lt_min (by positivity) (div_pos hgap_top (by positivity))
      refine mk_chart u g (max L_rad ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩) ρ hu_norm hg_lip hg0
        hρ_pos ?_
      intro x hx
      have hx_rad : x ∈ Metric.ball y₀ (r / 4) := Metric.ball_subset_ball (min_le_left _ _) hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have htop_x : ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := by
        have h1 : ⟪x - x₀, u₀⟫ ≤ t₀ + ‖x - y₀‖ := by
          have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
            dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
          have hcs : ⟪x - y₀, u₀⟫ ≤ ‖x - y₀‖ := by
            simpa [hu₀] using real_inner_le_norm (x - y₀) u₀
          linarith
        have h2 : |h (projPerp u₀ (x - x₀)) - h ξ₀| ≤ (L : ℝ) * ‖x - y₀‖ := by
          have hl := h_lip.dist_le_mul (projPerp u₀ (x - x₀)) ξ₀
          rw [Real.dist_eq, dist_eq_norm, ← projPerp_sub,
            show x - x₀ - (y₀ - x₀) = x - y₀ by abel] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀ _) L.coe_nonneg)
        have hmul : ((L : ℝ) + 1) * ‖x - y₀‖ < (h ξ₀ - t₀) / 2 := by
          calc ((L : ℝ) + 1) * ‖x - y₀‖
              < ((L : ℝ) + 1) * ρ := mul_lt_mul_of_pos_left hx (by positivity)
            _ ≤ ((L : ℝ) + 1) * ((h ξ₀ - t₀) / (2 * ((L : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = (h ξ₀ - t₀) / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
        linarith [(abs_le.mp h2).1]
      have hbot_iff : -s₀ < ⟪x - x₀, u₀⟫ ↔ ⟪x - y₀, u⟫ < h_bot (projPerp u (x - y₀)) := by
        have hxy : x - y₀ = projPerp u (x - y₀) + ⟪x - y₀, u⟫ • u :=
          (projPerp_add_inner_smul u (x - y₀)).symm
        have hu_u₀ : ⟪u, u₀⟫ = -c := by
          dsimp only [u]
          rw [inner_add_left, real_inner_smul_left, her_u₀, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu₀]
          ring
        have hinner : ⟪x - x₀, u₀⟫ - t₀ = ⟪projPerp u (x - y₀), u₀⟫ - c * ⟪x - y₀, u⟫ := by
          have h1 : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
            dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
          rw [h1]
          conv_lhs => rw [hxy]
          rw [inner_add_left, real_inner_smul_left, hu_u₀]
          ring
        rw [hbot'] at hinner
        dsimp only [h_bot]
        have hsqrt2 : c * Real.sqrt 2 = 1 := by
          dsimp only [c]; exact one_div_mul_cancel (by positivity)
        constructor
        · intro hlt
          have h1 : c * ⟪x - y₀, u⟫ < ⟪projPerp u (x - y₀), u₀⟫ := by linarith
          have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
          rw [mul_right_comm, hsqrt2, one_mul, mul_comm] at h2
          exact h2
        · intro hlt
          have h1 := mul_lt_mul_of_pos_left hlt hc_pos
          rw [← mul_assoc, hsqrt2, one_mul] at h1
          linarith
      rw [hU_mem x]
      simp only [g, lt_min_iff, ← h_rad_iff x hx_rad, ← hbot_iff]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, htop_x⟩⟩
    · rcases eq_or_lt_of_le hcl_props.2.2 with htop | htop_lt
      · -- Top corner (`‖ξ₀‖ = r`, `t₀ = h ξ₀`): tilted axis `c₁ • er + c₂ • u₀` with `L c₁ ≤ c₂/2`.
        set a : ℝ := 1 / (2 * ((L : ℝ) + 1))
        have ha_pos : 0 < a := by positivity
        set denom : ℝ := Real.sqrt (1 + a ^ 2)
        have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
        set c₁ : ℝ := a / denom
        set c₂ : ℝ := 1 / denom
        have hc₁_pos : 0 < c₁ := div_pos ha_pos hdenom_pos
        have hc₂_pos : 0 < c₂ := div_pos one_pos hdenom_pos
        have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
          dsimp only [c₁, c₂, denom]
          have hsq : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hdenom_pos.ne']
          linarith
        have hLc₁ : (L : ℝ) * c₁ ≤ c₂ / 2 := by
          dsimp only [c₁, c₂, a]
          have h1 : (L : ℝ) / (2 * ((L : ℝ) + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
          convert h2 using 1 <;> ring
        obtain ⟨hu_norm, h_rad, L_rad, h_rad_lip, h_rad0, h_rad_iff⟩ :=
          cylinder_radial_graph hu₀ hr hξ₀_norm hc₁_pos hc_sq
        set u := c₁ • er + c₂ • u₀
        let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun η s =>
          ⟪y₀ + η + s • u - x₀, u₀⟫ - h (projPerp u₀ (y₀ + η + s • u - x₀))
        have hu_u₀ : ⟪u, u₀⟫ = c₂ := by
          have h1 : ⟪c₁ • er, u₀⟫ = 0 := by rw [real_inner_smul_left, her_u₀, mul_zero]
          have h2 : ⟪c₂ • u₀, u₀⟫ = c₂ := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
          dsimp only [u]
          rw [inner_add_left, h1, h2, zero_add]
        have hproj_u : projPerp u₀ u = c₁ • er := by
          have hp1 : projPerp u₀ (c₁ • er) = c₁ • er := by
            rw [projPerp_smul, projPerp_of_inner_zero her_u₀]
          have hp2 : projPerp u₀ (c₂ • u₀) = 0 := by
            rw [projPerp_smul, projPerp_self hu₀, smul_zero]
          dsimp only [u]
          rw [projPerp_add, hp1, hp2, add_zero]
        have hF_mono : ∀ η s₁ s₂, s₁ ≤ s₂ → (c₂ / 2) * (s₂ - s₁) ≤ F η s₂ - F η s₁ := by
          intro η s₁ s₂ hle
          have h1 : ⟪y₀ + η + s₂ • u - x₀, u₀⟫ - ⟪y₀ + η + s₁ • u - x₀, u₀⟫ = c₂ * (s₂ - s₁) := by
            rw [← inner_sub_left,
              show (y₀ + η + s₂ • u - x₀) - (y₀ + η + s₁ • u - x₀) = (s₂ - s₁) • u by module,
              real_inner_smul_left, hu_u₀]
            ring
          have h2 : |h (projPerp u₀ (y₀ + η + s₂ • u - x₀)) -
              h (projPerp u₀ (y₀ + η + s₁ • u - x₀))| ≤ (L : ℝ) * c₁ * (s₂ - s₁) := by
            have hl := h_lip.dist_le_mul (projPerp u₀ (y₀ + η + s₂ • u - x₀))
              (projPerp u₀ (y₀ + η + s₁ • u - x₀))
            rw [Real.dist_eq, dist_eq_norm, ← projPerp_sub,
              show (y₀ + η + s₂ • u - x₀) - (y₀ + η + s₁ • u - x₀) = (s₂ - s₁) • u by module,
              projPerp_smul, hproj_u, smul_smul, norm_smul, her_norm, mul_one,
              Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) hc₁_pos.le)] at hl
            linarith
          have hdiff : F η s₂ - F η s₁ = (c₂ * (s₂ - s₁)) -
              (h (projPerp u₀ (y₀ + η + s₂ • u - x₀)) -
                h (projPerp u₀ (y₀ + η + s₁ • u - x₀))) := by
            dsimp only [F]; linarith
          rw [hdiff]
          have h3 : (L : ℝ) * c₁ * (s₂ - s₁) ≤ (c₂ / 2) * (s₂ - s₁) :=
            mul_le_mul_of_nonneg_right hLc₁ (sub_nonneg.mpr hle)
          linarith [(abs_le.mp h2).2]
        have hF_cont : ∀ η, Continuous (F η) := fun η => by
          dsimp only [F]
          have hc1 : Continuous (fun s : ℝ => ⟪y₀ + η + s • u - x₀, u₀⟫) := by fun_prop
          have hc2 : Continuous (fun s : ℝ => projPerp u₀ (y₀ + η + s • u - x₀)) := by
            unfold projPerp; fun_prop
          exact hc1.sub (h_lip.continuous.comp hc2)
        have hF_lip : ∀ η₁ η₂ s, |F η₁ s - F η₂ s| ≤ ((L : ℝ) + 1) * ‖η₁ - η₂‖ := by
          intro η₁ η₂ s
          have h1 : |⟪y₀ + η₁ + s • u - x₀, u₀⟫ - ⟪y₀ + η₂ + s • u - x₀, u₀⟫| ≤ ‖η₁ - η₂‖ := by
            rw [← inner_sub_left,
              show (y₀ + η₁ + s • u - x₀) - (y₀ + η₂ + s • u - x₀) = η₁ - η₂ by abel]
            simpa [hu₀] using abs_real_inner_le_norm (η₁ - η₂) u₀
          have h2 : |h (projPerp u₀ (y₀ + η₁ + s • u - x₀)) -
              h (projPerp u₀ (y₀ + η₂ + s • u - x₀))| ≤ (L : ℝ) * ‖η₁ - η₂‖ := by
            have hl := h_lip.dist_le_mul (projPerp u₀ (y₀ + η₁ + s • u - x₀))
              (projPerp u₀ (y₀ + η₂ + s • u - x₀))
            rw [Real.dist_eq, dist_eq_norm, ← projPerp_sub,
              show (y₀ + η₁ + s • u - x₀) - (y₀ + η₂ + s • u - x₀) = η₁ - η₂ by abel] at hl
            exact hl.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀ _) L.coe_nonneg)
          have hsub : F η₁ s - F η₂ s =
              (⟪y₀ + η₁ + s • u - x₀, u₀⟫ - ⟪y₀ + η₂ + s • u - x₀, u₀⟫) -
              (h (projPerp u₀ (y₀ + η₁ + s • u - x₀)) -
                h (projPerp u₀ (y₀ + η₂ + s • u - x₀))) := by
            dsimp only [F]; ring
          rw [hsub]
          calc |(_ - _) - (_ - _)| ≤ |_| + |_| := abs_sub _ _
            _ ≤ ‖η₁ - η₂‖ + (L : ℝ) * ‖η₁ - η₂‖ := add_le_add h1 h2
            _ = ((L : ℝ) + 1) * ‖η₁ - η₂‖ := by ring
        have hF_zero : F 0 0 = 0 := by
          dsimp only [F]
          simp only [add_zero, zero_smul]
          change t₀ - h ξ₀ = 0
          linarith
        obtain ⟨h_top, h_top0, h_top_lip, h_top_iff⟩ :=
          lipschitz_implicit_zero (by positivity : 0 < c₂ / 2) (by positivity : 0 ≤ (L : ℝ) + 1)
            hF_mono hF_cont hF_lip hF_zero
        let g : EuclideanSpace ℝ (Fin d) → ℝ := fun η => min (h_rad η) (h_top η)
        set Lg : ℝ≥0 := max L_rad ⟨((L : ℝ) + 1) / (c₂ / 2), by positivity⟩
        have hg_lip : LipschitzWith Lg g := h_rad_lip.min h_top_lip
        have hg0 : g 0 = 0 := by simp [g, h_rad0, h_top0]
        set ρ : ℝ := min (r / 4) (t₀ + s₀)
        have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
        refine mk_chart u g Lg ρ hu_norm hg_lip hg0 hρ_pos ?_
        intro x hx
        have hx_rad : x ∈ Metric.ball y₀ (r / 4) := Metric.ball_subset_ball (min_le_left _ _) hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hbot_x : -s₀ < ⟪x - x₀, u₀⟫ := by
          have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
            dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
          have hcs : -‖x - y₀‖ ≤ ⟪x - y₀, u₀⟫ := by
            simpa [hu₀] using (abs_le.mp (abs_real_inner_le_norm (x - y₀) u₀)).1
          linarith [hx.trans_le (min_le_right _ _)]
        have htop_iff : ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) ↔
            ⟪x - y₀, u⟫ < h_top (projPerp u (x - y₀)) := by
          have hxy : y₀ + projPerp u (x - y₀) + ⟪x - y₀, u⟫ • u = x := by
            rw [add_assoc, projPerp_add_inner_smul, add_sub_cancel]
          have hF_eq : F (projPerp u (x - y₀)) ⟪x - y₀, u⟫ =
              ⟪x - x₀, u₀⟫ - h (projPerp u₀ (x - x₀)) := by
            dsimp only [F]; rw [hxy]
          rw [← sub_lt_zero, ← hF_eq, h_top_iff]
        rw [hU_mem x]
        simp only [g, lt_min_iff, ← h_rad_iff x hx_rad, ← htop_iff]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hbot_x, h3⟩⟩
      · -- Pure lateral wall (`‖ξ₀‖ = r`, `-s₀ < t₀ < h ξ₀`): outward axis `er`.
        obtain ⟨hu_norm, h_rad, L_rad, h_rad_lip, h_rad0, h_rad_iff⟩ :=
          cylinder_radial_graph hu₀ hr hξ₀_norm (c₁ := 1) (c₂ := 0) one_pos (by norm_num)
        have hu_eq : (1 : ℝ) • er + (0 : ℝ) • u₀ = er := by simp
        rw [hu_eq] at hu_norm h_rad_iff
        have hgap_top : 0 < h ξ₀ - t₀ := sub_pos.mpr htop_lt
        have hgap_bot : 0 < t₀ + s₀ := by linarith
        set ρ : ℝ := min (r / 4) (min (t₀ + s₀) ((h ξ₀ - t₀) / (2 * ((L : ℝ) + 1))))
        have hρ_pos : 0 < ρ :=
          lt_min (by positivity) (lt_min hgap_bot (div_pos hgap_top (by positivity)))
        refine mk_chart er h_rad L_rad ρ hu_norm h_rad_lip h_rad0 hρ_pos ?_
        intro x hx
        have hx_rad : x ∈ Metric.ball y₀ (r / 4) := Metric.ball_subset_ball (min_le_left _ _) hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hbot_x : -s₀ < ⟪x - x₀, u₀⟫ := by
          have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
            dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
          have hcs : -‖x - y₀‖ ≤ ⟪x - y₀, u₀⟫ := by
            simpa [hu₀] using (abs_le.mp (abs_real_inner_le_norm (x - y₀) u₀)).1
          linarith [hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
        have htop_x : ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := by
          have h1 : ⟪x - x₀, u₀⟫ ≤ t₀ + ‖x - y₀‖ := by
            have : ⟪x - x₀, u₀⟫ - t₀ = ⟪x - y₀, u₀⟫ := by
              dsimp only [t₀]; rw [← inner_sub_left, show x - x₀ - (y₀ - x₀) = x - y₀ by abel]
            have hcs : ⟪x - y₀, u₀⟫ ≤ ‖x - y₀‖ := by
              simpa [hu₀] using real_inner_le_norm (x - y₀) u₀
            linarith
          have h2 : |h (projPerp u₀ (x - x₀)) - h ξ₀| ≤ (L : ℝ) * ‖x - y₀‖ := by
            have hl := h_lip.dist_le_mul (projPerp u₀ (x - x₀)) ξ₀
            rw [Real.dist_eq, dist_eq_norm, ← projPerp_sub,
              show x - x₀ - (y₀ - x₀) = x - y₀ by abel] at hl
            exact hl.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀ _) L.coe_nonneg)
          have hρ_top : ρ ≤ (h ξ₀ - t₀) / (2 * ((L : ℝ) + 1)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hmul : ((L : ℝ) + 1) * ‖x - y₀‖ < (h ξ₀ - t₀) / 2 := by
            calc ((L : ℝ) + 1) * ‖x - y₀‖
                < ((L : ℝ) + 1) * ρ := mul_lt_mul_of_pos_left hx (by positivity)
              _ ≤ ((L : ℝ) + 1) * ((h ξ₀ - t₀) / (2 * ((L : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hρ_top (by positivity)
              _ = (h ξ₀ - t₀) / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
          linarith [(abs_le.mp h2).1]
        rw [hU_mem x, ← h_rad_iff x hx_rad]
        exact ⟨fun ⟨h1, _, _⟩ => h1, fun h1 => ⟨h1, hbot_x, htop_x⟩⟩

/-- Corollary: the supergraph inside a Euclidean cylinder is also a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_cylinder_supergraph {d : ℕ}
    {x₀ u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1)
    {r s₀ : ℝ} (hr : 0 < r) (hs₀ : 0 < s₀)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (h_inv : ∀ ξ, h (projPerp u₀ ξ) = h ξ)
    (h_lip : LipschitzWith L h)
    (h_abs : ∀ ξ, ‖projPerp u₀ ξ‖ ≤ r → |h ξ| < s₀ / 2) :
    IsBoundedLipschitzDomain
      { x ∈ graphCylinder x₀ u₀ r s₀ | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ } := by
  have heq : { x ∈ graphCylinder x₀ u₀ r s₀ | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ } =
      { x ∈ graphCylinder x₀ (-u₀) r s₀ |
        ⟪x - x₀, -u₀⟫ < (-h) (projPerp (-u₀) (x - x₀)) } := by
    ext x
    simp [graphCylinder_neg_axis, projPerp_neg, inner_neg_right]
  rw [heq]
  exact isBoundedLipschitzDomain_cylinder_subgraph (by rw [norm_neg, hu₀]) hr hs₀
    (fun ξ => by simp [projPerp_neg, h_inv ξ])
    (LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq, abs_sub_comm] using h_lip.dist_le_mul a b)
    (fun ξ hξ => by
      rw [projPerp_neg] at hξ
      simpa [abs_neg] using h_abs ξ hξ)

end LipschitzCylinderSubgraph

section QuadraticSidesAndCharts

variable {d k : ℕ}
variable {S : SourceData d}
variable {Y : Set (EuclideanSpace ℝ (Fin d))}
variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}
variable {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
variable {lam Lam : ℝ}

/-- Positive separation distance between two disjoint nonempty compact components
`Y_i` and `Y_j`. -/
lemma jump_exists_pos_dist_Y (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {i j : Fin k} (hij : i ≠ j)
    (hi_ne : (Y_comp i).Nonempty) (hj_ne : (Y_comp j).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Y_comp i, ∀ q ∈ Y_comp j, δ ≤ ‖p - q‖ := by
  have hcomp : IsCompact (Y_comp i ×ˢ Y_comp j) := (hJ.isCompact_Y i).prod (hJ.isCompact_Y j)
  have hcont : Continuous (fun pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ‖pq.1 - pq.2‖) := (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmin⟩ :=
    hcomp.exists_isMinOn (hi_ne.prod hj_ne) hcont.continuousOn
  have hne : p₀ ≠ q₀ := fun heq => Set.disjoint_left.mp (hJ.disjoint_Y hij) hp₀ (heq ▸ hq₀)
  refine ⟨‖p₀ - q₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun p hp q hq =>
    isMinOn_iff.mp hmin (p, q) ⟨hp, hq⟩⟩

/-- Lipschitz bound on normalized vector difference: if `δ ≤ ‖a‖` and `δ ≤ ‖b‖`, then
`‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ (2 / δ) * ‖a - b‖`. -/
lemma norm_unit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {a b : E} (ha : δ ≤ ‖a‖) (hb : δ ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ (2 / δ) * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := hδ.trans_le ha
  have hb_pos : 0 < ‖b‖ := hδ.trans_le hb
  have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a‖⁻¹ * ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by
      field_simp [ha_pos.ne', hb_pos.ne'], abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    field_simp [ha_pos.ne', hb_pos.ne']
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  have h4 : ‖a‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ha
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖b‖ - ‖a‖| / ‖a‖ := by rw [h1, h2]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ :=
        add_le_add_right (div_le_div_of_nonneg_right h3 ha_pos.le) _
    _ = 2 * ‖a‖⁻¹ * ‖a - b‖ := by ring
    _ ≤ 2 * δ⁻¹ * ‖a - b‖ := by gcongr
    _ = (2 / δ) * ‖a - b‖ := by ring

/-- Quadratic side separation (`eq:quadratic-sides`, `appendices/liftedHessians.tex:149-154`):
valid at every `z ∈ closure Ω_i ∩ closure Ω_j` (including `z ∈ ∂Ω`, used in Part (e)). -/
lemma jump_quadratic_sides (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {i j : Fin k} (hij : i ≠ j)
    {z : EuclideanSpace ℝ (Fin d)}
    (hzi : z ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp i))
    (hzj : z ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp j)) :
    let g := jumpTearGeometry hY hν hφ hJ
    let pi := g.gradPhiAt i hzi
    let pj := g.gradPhiAt j hzj
    let u := ‖pj - pi‖⁻¹ • (pj - pi)
    (∀ y ∈ closure (componentRegion g.G g.Y i),
      ⟪u, y - z⟫ ≤ (Lam / ‖pj - pi‖) * ‖y - z‖ ^ 2) ∧
    (∀ y ∈ closure (componentRegion g.G g.Y j),
      -(Lam / ‖pj - pi‖) * ‖y - z‖ ^ 2 ≤ ⟪u, y - z⟫) := by
  intro g pi pj u
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  have hpi_Y : pi ∈ Y_comp i := g.gradPhiAt_mem_Y i hzi
  have hpj_Y : pj ∈ Y_comp j := g.gradPhiAt_mem_Y j hzj
  have hpi_G : g.G pi = z := g.G_gradPhiAt i hzi
  have hpj_G : g.G pj = z := g.G_gradPhiAt j hzj
  have hne : pj - pi ≠ 0 := sub_ne_zero.mpr fun heq =>
    Set.disjoint_left.mp (hJ.disjoint_Y hij) hpi_Y (heq ▸ hpj_Y)
  have hnorm_pos : 0 < ‖pj - pi‖ := norm_pos_iff.mpr hne
  have hzΩ : z ∈ S.Ω := hpi_G ▸ g.mapsTo_G pi
  have hsub_of_gradPhi : ∀ (l : Fin k) (w : EuclideanSpace ℝ (Fin d))
      (hw : w ∈ closure (componentRegion g.G g.Y l)),
      g.gradPhiAt l hw ∈ convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) w := by
    intro l w hw
    have hwΩ : w ∈ S.Ω := g.G_gradPhiAt l hw ▸ g.mapsTo_G (g.gradPhiAt l hw)
    rw [jump_subdiff_convexExt_eq_convexHull hY hν hφ hJ hwΩ]
    exact subset_convexHull ℝ _ ⟨l, hw, g.gradPhiAt_mem_Y l hw, g.G_gradPhiAt l hw⟩
  have hstep : ∀ (a b : Fin k)
      (hza : z ∈ closure (componentRegion g.G g.Y a))
      (hzb : z ∈ closure (componentRegion g.G g.Y b))
      (y : EuclideanSpace ℝ (Fin d))
      (hya : y ∈ closure (componentRegion g.G g.Y a)),
      ⟪g.gradPhiAt b hzb - g.gradPhiAt a hza, y - z⟫ ≤ Lam * ‖y - z‖ ^ 2 := by
    intro a b hza hzb y hya
    set pa_z := g.gradPhiAt a hza
    set pb_z := g.gradPhiAt b hzb
    set pa_y := g.gradPhiAt a hya
    have h1 := (hsub_of_gradPhi b z hzb).2 y (Set.mem_univ y)
    have h2 := (hsub_of_gradPhi a y hya).2 z (Set.mem_univ z)
    have hmon : ⟪pb_z, y - z⟫ ≤ ⟪pa_y, y - z⟫ := by
      have : z - y = -(y - z) := by abel
      rw [this, inner_neg_right] at h2
      linarith
    have hdiff_le : ⟪pb_z - pa_z, y - z⟫ ≤ ⟪pa_y - pa_z, y - z⟫ := by
      rw [inner_sub_left, inner_sub_left]; linarith
    have hlo := jump_lower_lipschitz_G_on_Y hJ a (g.gradPhiAt_mem_Y a hya) (g.gradPhiAt_mem_Y a hza)
    change Lam⁻¹ * dist pa_y pa_z ≤ dist (g.G pa_y) (g.G pa_z) at hlo
    rw [g.G_gradPhiAt a hya, g.G_gradPhiAt a hza, dist_eq_norm, dist_eq_norm] at hlo
    have hlip_a : ‖pa_y - pa_z‖ ≤ Lam * ‖y - z‖ := by
      have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
    calc ⟪pb_z - pa_z, y - z⟫
        ≤ ⟪pa_y - pa_z, y - z⟫ := hdiff_le
      _ ≤ ‖pa_y - pa_z‖ * ‖y - z‖ := real_inner_le_norm _ _
      _ ≤ (Lam * ‖y - z‖) * ‖y - z‖ := mul_le_mul_of_nonneg_right hlip_a (norm_nonneg _)
      _ = Lam * ‖y - z‖ ^ 2 := by ring
  constructor
  · intro y hyi
    have h1 := hstep i j hzi hzj y hyi
    dsimp only [u]
    rw [real_inner_smul_left]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnorm_pos.le)
    calc ‖pj - pi‖⁻¹ * ⟪pj - pi, y - z⟫
        ≤ ‖pj - pi‖⁻¹ * (Lam * ‖y - z‖ ^ 2) := h2
      _ = Lam / ‖pj - pi‖ * ‖y - z‖ ^ 2 := by ring
  · intro y hyj
    have h1 := hstep j i hzj hzi y hyj
    have hneg : pi - pj = -(pj - pi) := by abel
    change ⟪pi - pj, y - z⟫ ≤ Lam * ‖y - z‖ ^ 2 at h1
    rw [hneg, inner_neg_left] at h1
    dsimp only [u]
    rw [real_inner_smul_left]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnorm_pos.le)
    have h3 : -(Lam / ‖pj - pi‖) * ‖y - z‖ ^ 2 = -(‖pj - pi‖⁻¹ * (Lam * ‖y - z‖ ^ 2)) := by ring
    linarith

/-- Helper: upgrade a local Lipschitz tear graph with quadratic tangency and Lipschitz tear normal
into a full `IsLocalC11Chart` structure. -/
private lemma jump_local_chart_C11_of_lipschitz
    {g : TearGeometry d k} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)
    {i j : Fin k} (hij : i < j) {r s₀ rB δ Lam : ℝ}
    (hr_pos : 0 < r) (hs₀_pos : 0 < s₀) (hrB_pos : 0 < rB)
    (hδ_pos : 0 < δ) (hLam_pos : 0 < Lam) (hrB_le_δ : rB ≤ δ / (16 * Lam))
    (hB_int : Metric.ball x₀ rB ⊆ interior g.Ω)
    (hB_regions : Metric.ball x₀ rB ⊆
      componentRegion g.G g.Y i ∪ componentRegion g.G g.Y j ∪ tear g.Ω g.G g.Y)
    (htear_B_sub : tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB ⊆
      (closure (componentRegion g.G g.Y i) ∩ closure (componentRegion g.G g.Y j)) ∩
        (junctions g.Ω g.G g.Y)ᶜ)
    (hquad_tang : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ y ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
        |⟪g.tearNormal z, y - z⟫| ≤ (Lam / δ) * ‖y - z‖ ^ 2)
    (hnormal_lip : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
        ‖g.tearNormal z - g.tearNormal z'‖ ≤ (4 * Lam / δ) * ‖z - z'‖)
    (hcone : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
        |⟪g.tearNormal x₀, z' - z⟫| ≤ (1 / 2) * ‖z' - z‖ ∧
        ‖z' - z‖ ≤ (2 / Real.sqrt 3) * ‖projPerp (g.tearNormal x₀) (z' - z)‖ ∧
        |⟪z' - z, g.tearNormal x₀⟫| ≤
          (1 / Real.sqrt 3) * ‖projPerp (g.tearNormal x₀) (z' - z)‖)
    (hclosed_cyl_in_B : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ⟪ξ, g.tearNormal x₀⟫ = 0 → ‖ξ‖ ≤ r → ∀ s : ℝ, |s| ≤ s₀ →
        x₀ + ξ + s • g.tearNormal x₀ ∈ Metric.ball x₀ rB)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_inv : ∀ ζ, h (projPerp (g.tearNormal x₀) ζ) = h ζ)
    (h_spec : ∀ ζ, ‖projPerp (g.tearNormal x₀) ζ‖ ≤ r →
      |h ζ| ≤ s₀ ∧
        x₀ + projPerp (g.tearNormal x₀) ζ + h ζ • g.tearNormal x₀ ∈ tear g.Ω g.G g.Y)
    (h_zero : h 0 = 0)
    (h_lip_global : LipschitzWith (⟨1 / Real.sqrt 3, by positivity⟩ : ℝ≥0) h)
    (h_abs_all : ∀ ζ, ‖projPerp (g.tearNormal x₀) ζ‖ ≤ r → |h ζ| < s₀ / 2)
    (hcyl_in_B : graphCylinder x₀ (g.tearNormal x₀) r s₀ ⊆ Metric.ball x₀ rB)
    (hmem_tear_iff : ∀ x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀,
      x ∈ tear g.Ω g.G g.Y ↔
        ⟪x - x₀, g.tearNormal x₀⟫ = h (projPerp (g.tearNormal x₀) (x - x₀)))
    (hsub_subset :
      { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
        ⟪x - x₀, g.tearNormal x₀⟫ < h (projPerp (g.tearNormal x₀) (x - x₀)) } ⊆
        componentRegion g.G g.Y i)
    (hsup_subset :
      { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
        h (projPerp (g.tearNormal x₀) (x - x₀)) < ⟪x - x₀, g.tearNormal x₀⟫ } ⊆
        componentRegion g.G g.Y j) :
    IsLocalC11Chart g x₀ i j r s₀ h ⟨32 * Lam / δ, by positivity⟩ := by
  set u₀ := g.tearNormal x₀
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  set T : Set (EuclideanSpace ℝ (Fin d)) := { ζ | ‖projPerp u₀ ζ‖ < r }
  have hT_open : IsOpen T :=
    isOpen_lt (lipschitzWith_projPerp hu₀_norm).continuous.norm continuous_const
  let graphPt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ζ => x₀ + projPerp u₀ ζ + h ζ • u₀
  have hgraphPt_mem : ∀ ζ ∈ T, graphPt ζ ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB := fun ζ hζ => by
    have hs := h_spec ζ hζ.le
    exact ⟨hs.2, hclosed_cyl_in_B _ (inner_projPerp_self hu₀_norm ζ) hζ.le (h ζ) hs.1⟩
  have hdot_ge : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      (3 / 4 : ℝ) ≤ ⟪g.tearNormal z, u₀⟫ := by
    intro z hz
    have hreg : z ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hz.1, (htear_B_sub hz).2⟩
    have hnz : ‖g.tearNormal z‖ = 1 := g.norm_tearNormal hreg
    have hdiff : ‖g.tearNormal z - u₀‖ ≤ 1 / 4 := by
      have h1 := hnormal_lip z hz x₀ ⟨hx₀.1, Metric.mem_ball_self hrB_pos⟩
      have hz_dist : ‖z - x₀‖ < rB := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
      calc ‖g.tearNormal z - u₀‖ ≤ (4 * Lam / δ) * ‖z - x₀‖ := h1
        _ ≤ (4 * Lam / δ) * (δ / (16 * Lam)) := by gcongr; linarith
        _ = 1 / 4 := by field_simp [hδ_pos.ne', hLam_pos.ne']; ring
    have hsq : ‖g.tearNormal z - u₀‖ ^ 2 = 2 - 2 * ⟪g.tearNormal z, u₀⟫ := by
      rw [norm_sub_sq_real, hnz, hu₀_norm]; ring
    have hdiff_sq : ‖g.tearNormal z - u₀‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g.tearNormal z - u₀)]) hdiff
    linarith
  have hhasGrad : ∀ ζ ∈ T,
      HasGradientAt h
        (-(⟪g.tearNormal (graphPt ζ), u₀⟫)⁻¹ • projPerp u₀ (g.tearNormal (graphPt ζ))) ζ := by
    intro ζ hζ
    set z := graphPt ζ
    set n := g.tearNormal z
    have hz_mem : z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB := hgraphPt_mem ζ hζ
    have hdot_pos : (3 / 4 : ℝ) ≤ ⟪n, u₀⟫ := hdot_ge z hz_mem
    set gv := -(⟪n, u₀⟫)⁻¹ • projPerp u₀ n
    rw [hasGradientAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hT_nhds : T ∈ 𝓝 ζ := hT_open.mem_nhds hζ
    set M_err : ℝ := 16 * Lam / (9 * δ)
    have hM_pos : 0 < M_err := by positivity
    filter_upwards [hT_nhds, Metric.ball_mem_nhds ζ (div_pos hc hM_pos)] with ζ' hζ' hball
    have hζ'_dist : ‖ζ' - ζ‖ < c / M_err := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    set z' := graphPt ζ'
    have hz'_mem : z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB := hgraphPt_mem ζ' hζ'
    have hdiff_z : z' - z = projPerp u₀ (ζ' - ζ) + (h ζ' - h ζ) • u₀ := by
      dsimp only [z', z, graphPt]
      rw [projPerp_sub]
      module
    have hinner_n : ⟪n, z' - z⟫ =
        ⟪projPerp u₀ n, ζ' - ζ⟫ + ⟪n, u₀⟫ * (h ζ' - h ζ) := by
      have h1 : ⟪n, projPerp u₀ (ζ' - ζ)⟫ = ⟪projPerp u₀ n, ζ' - ζ⟫ := by
        unfold projPerp
        simp only [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
          real_inner_comm u₀ (ζ' - ζ)]
        ring
      rw [hdiff_z, inner_add_right, h1, real_inner_smul_right]
      ring
    have hgv_in : ⟪gv, ζ' - ζ⟫ = -(⟪n, u₀⟫)⁻¹ * ⟪projPerp u₀ n, ζ' - ζ⟫ := by
      dsimp only [gv]
      rw [neg_smul, inner_neg_left, real_inner_smul_left]
      ring
    have hrem : h ζ' - h ζ - ⟪gv, ζ' - ζ⟫ = (⟪n, u₀⟫)⁻¹ * ⟪n, z' - z⟫ := by
      rw [hinner_n, hgv_in]
      field_simp [show ⟪n, u₀⟫ ≠ 0 by linarith]
      ring
    have hzz'_le : ‖z' - z‖ ≤ (2 / Real.sqrt 3) * ‖ζ' - ζ‖ := by
      have h1 := (hcone z hz_mem z' hz'_mem).2.1
      have h2 : projPerp u₀ (z' - z) = projPerp u₀ (ζ' - ζ) := by
        rw [hdiff_z, projPerp_add, projPerp_projPerp hu₀_norm, projPerp_smul,
          projPerp_self hu₀_norm, smul_zero, add_zero]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀_norm _) (by positivity))
    rw [Real.norm_eq_abs, hrem, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
    have hinv_le : (⟪n, u₀⟫)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsq_le : ‖z' - z‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖ζ' - ζ‖ ^ 2 := by
      have h3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc ‖z' - z‖ ^ 2 ≤ ((2 / Real.sqrt 3) * ‖ζ' - ζ‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (z' - z), norm_nonneg (ζ' - ζ)]) hzz'_le
        _ = (4 / 3 : ℝ) * ‖ζ' - ζ‖ ^ 2 := by rw [mul_pow, h3]
    calc (⟪n, u₀⟫)⁻¹ * |⟪n, z' - z⟫|
        ≤ (4 / 3 : ℝ) * ((Lam / δ) * ‖z' - z‖ ^ 2) :=
            mul_le_mul hinv_le (hquad_tang z hz_mem z' hz'_mem) (abs_nonneg _) (by norm_num)
      _ ≤ (4 / 3 : ℝ) * ((Lam / δ) * ((4 / 3 : ℝ) * ‖ζ' - ζ‖ ^ 2)) := by gcongr
      _ = M_err * ‖ζ' - ζ‖ * ‖ζ' - ζ‖ := by dsimp only [M_err]; ring
      _ ≤ c * ‖ζ' - ζ‖ := by
          have : M_err * ‖ζ' - ζ‖ ≤ c := by
            have := mul_le_mul_of_nonneg_left hζ'_dist.le hM_pos.le
            rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  set Lh_val : ℝ := 32 * Lam / δ
  have hLh_nn : 0 ≤ Lh_val := by positivity
  have hgrad_lip_T : LipschitzOnWith (⟨Lh_val, hLh_nn⟩ : ℝ≥0) (gradient h) T := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun ζ₁ hζ₁ ζ₂ hζ₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, (hhasGrad ζ₁ hζ₁).gradient, (hhasGrad ζ₂ hζ₂).gradient]
    set z₁ := graphPt ζ₁
    set z₂ := graphPt ζ₂
    have hz₁ : z₁ ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB := hgraphPt_mem ζ₁ hζ₁
    have hz₂ : z₂ ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB := hgraphPt_mem ζ₂ hζ₂
    set n₁ := g.tearNormal z₁
    set n₂ := g.tearNormal z₂
    have ha₁ : (3 / 4 : ℝ) ≤ ⟪n₁, u₀⟫ := hdot_ge z₁ hz₁
    have ha₂ : (3 / 4 : ℝ) ≤ ⟪n₂, u₀⟫ := hdot_ge z₂ hz₂
    have hn₁_norm : ‖n₁‖ = 1 := g.norm_tearNormal ⟨hz₁.1, (htear_B_sub hz₁).2⟩
    have hn_diff : ‖n₁ - n₂‖ ≤ (4 * Lam / δ) * ‖z₁ - z₂‖ := hnormal_lip z₁ hz₁ z₂ hz₂
    have hz_diff : ‖z₁ - z₂‖ ≤ (2 / Real.sqrt 3) * ‖ζ₁ - ζ₂‖ := by
      have h1 := (hcone z₂ hz₂ z₁ hz₁).2.1
      have h2 : projPerp u₀ (z₁ - z₂) = projPerp u₀ (ζ₁ - ζ₂) := by
        have hdiff : z₁ - z₂ = projPerp u₀ (ζ₁ - ζ₂) + (h ζ₁ - h ζ₂) • u₀ := by
          dsimp only [z₁, z₂, graphPt]; rw [projPerp_sub]; module
        rw [hdiff, projPerp_add, projPerp_projPerp hu₀_norm, projPerp_smul,
          projPerp_self hu₀_norm, smul_zero, add_zero]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_projPerp_le hu₀_norm _) (by positivity))
    have h_split :
        -(⟪n₁, u₀⟫)⁻¹ • projPerp u₀ n₁ - -(⟪n₂, u₀⟫)⁻¹ • projPerp u₀ n₂ =
        (⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹) • projPerp u₀ n₁ +
          ⟪n₂, u₀⟫⁻¹ • projPerp u₀ (n₂ - n₁) := by
      rw [projPerp_sub]
      module
    rw [h_split]
    have ha₁_pos : 0 < ⟪n₁, u₀⟫ := by linarith
    have ha₂_pos : 0 < ⟪n₂, u₀⟫ := by linarith
    have hterm1 : ‖(⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹) • projPerp u₀ n₁‖ ≤ (16 / 9 : ℝ) * ‖n₁ - n₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hp1 : ‖projPerp u₀ n₁‖ ≤ 1 := (norm_projPerp_le hu₀_norm n₁).trans_eq hn₁_norm
      have hsub_inv : |⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹| ≤ (16 / 9 : ℝ) * ‖n₁ - n₂‖ := by
        rw [show ⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹ = ⟪n₁ - n₂, u₀⟫ / (⟪n₁, u₀⟫ * ⟪n₂, u₀⟫) by
          rw [inner_sub_left]; field_simp [ha₁_pos.ne', ha₂_pos.ne'],
          abs_div, abs_of_pos (mul_pos ha₁_pos ha₂_pos)]
        have hnum : |⟪n₁ - n₂, u₀⟫| ≤ ‖n₁ - n₂‖ := by
          simpa [hu₀_norm] using abs_real_inner_le_norm (n₁ - n₂) u₀
        have hden : (9 / 16 : ℝ) ≤ ⟪n₁, u₀⟫ * ⟪n₂, u₀⟫ := by nlinarith
        calc |⟪n₁ - n₂, u₀⟫| / (⟪n₁, u₀⟫ * ⟪n₂, u₀⟫)
            ≤ ‖n₁ - n₂‖ / (9 / 16 : ℝ) :=
              div_le_div₀ (norm_nonneg _) hnum (by norm_num) hden
          _ = (16 / 9 : ℝ) * ‖n₁ - n₂‖ := by ring
      exact (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)).trans (by simpa using hsub_inv)
    have hterm2 : ‖⟪n₂, u₀⟫⁻¹ • projPerp u₀ (n₂ - n₁)‖ ≤ (4 / 3 : ℝ) * ‖n₁ - n₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hp2 : ‖projPerp u₀ (n₂ - n₁)‖ ≤ ‖n₁ - n₂‖ := by
        rw [norm_sub_rev n₁ n₂]; exact norm_projPerp_le hu₀_norm _
      have hinv2 : ⟪n₂, u₀⟫⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact mul_le_mul hinv2 hp2 (norm_nonneg _) (by norm_num)
    have h2s3 : 2 / Real.sqrt 3 ≤ 2 := by
      have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_self (by norm_num) hs3
    calc ‖(⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹) • projPerp u₀ n₁ + ⟪n₂, u₀⟫⁻¹ • projPerp u₀ (n₂ - n₁)‖
        ≤ ‖(⟪n₂, u₀⟫⁻¹ - ⟪n₁, u₀⟫⁻¹) • projPerp u₀ n₁‖ + ‖⟪n₂, u₀⟫⁻¹ • projPerp u₀ (n₂ - n₁)‖ :=
          norm_add_le _ _
      _ ≤ (16 / 9 : ℝ) * ‖n₁ - n₂‖ + (4 / 3 : ℝ) * ‖n₁ - n₂‖ := add_le_add hterm1 hterm2
      _ ≤ 4 * ‖n₁ - n₂‖ := by linarith [norm_nonneg (n₁ - n₂)]
      _ ≤ 4 * ((4 * Lam / δ) * ‖z₁ - z₂‖) := by gcongr
      _ ≤ 4 * ((4 * Lam / δ) * (2 * ‖ζ₁ - ζ₂‖)) := by
          have : ‖z₁ - z₂‖ ≤ 2 * ‖ζ₁ - ζ₂‖ :=
            hz_diff.trans (mul_le_mul_of_nonneg_right h2s3 (norm_nonneg _))
          gcongr
      _ = Lh_val * ‖ζ₁ - ζ₂‖ := by dsimp only [Lh_val]; ring
  have hcontDiff_h : ContDiffOn ℝ 1 h T := by
    have h1 : (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h1, contDiffOn_succ_iff_fderivWithin hT_open.uniqueDiffOn]
    refine ⟨fun ζ hζ => (hhasGrad ζ hζ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    have heq : Set.EqOn (fderivWithin ℝ h T)
        (fun ζ => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient h ζ)) T := by
      intro ζ hζ
      rw [fderivWithin_of_isOpen hT_open hζ]
      dsimp only
      rw [(hhasGrad ζ hζ).gradient, (hhasGrad ζ hζ).hasFDerivAt.fderiv]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
      hgrad_lip_T.continuousOn).congr heq
  exact
    { i_lt_j := hij
      r_pos := hr_pos
      s₀_pos := hs₀_pos
      cyl_subset_interior := hcyl_in_B.trans hB_int
      cyl_subset_regions := hcyl_in_B.trans hB_regions
      tear_inter_cyl_subset :=
        (Set.inter_subset_inter_right _ hcyl_in_B).trans htear_B_sub
      h_inv_axis := h_inv
      h_zero := h_zero
      h_abs_lt := fun ζ hζ => h_abs_all ζ hζ.le
      h_contDiffOn := hcontDiff_h
      h_grad_lipschitz := hgrad_lip_T
      mem_tear_iff := hmem_tear_iff
      subGraph_subset := hsub_subset
      superGraph_subset := hsup_subset
      isBoundedLipschitz_subGraph :=
        isBoundedLipschitzDomain_cylinder_subgraph hu₀_norm hr_pos hs₀_pos h_inv h_lip_global
          h_abs_all
      isBoundedLipschitz_superGraph :=
        isBoundedLipschitzDomain_cylinder_supergraph hu₀_norm hr_pos hs₀_pos h_inv h_lip_global
          h_abs_all
      tearNormal_eq := fun x ⟨hxt, hxc⟩ => by
        dsimp only
        set ξ := projPerp u₀ (x - x₀)
        have hξT : ξ ∈ T := by
          change ‖projPerp u₀ ξ‖ < r
          rw [projPerp_projPerp hu₀_norm]
          exact hxc.1
        have hgp : graphPt ξ = x := by
          have heq := (hmem_tear_iff x hxc).mp hxt
          dsimp only [graphPt]
          rw [projPerp_projPerp hu₀_norm, ← heq, add_assoc, projPerp_add_inner_smul,
            add_sub_cancel]
        rw [(hhasGrad ξ hξT).gradient, hgp]
        set n := g.tearNormal x
        have hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
          ⟨hxt, (htear_B_sub ⟨hxt, hcyl_in_B hxc⟩).2⟩
        have hn_norm : ‖n‖ = 1 := g.norm_tearNormal hreg
        have hdot_pos : 0 < ⟪n, u₀⟫ := by linarith [hdot_ge x ⟨hxt, hcyl_in_B hxc⟩]
        have hvec : u₀ - -(⟪n, u₀⟫)⁻¹ • projPerp u₀ n = (⟪n, u₀⟫)⁻¹ • n := by
          unfold projPerp
          rw [neg_smul, sub_neg_eq_add, smul_sub, smul_smul, inv_mul_cancel₀ hdot_pos.ne', one_smul]
          abel
        rw [hvec, norm_smul, hn_norm, mul_one,
          Real.norm_of_nonneg (inv_nonneg.mpr hdot_pos.le), inv_inv, smul_smul,
          mul_inv_cancel₀ hdot_pos.ne', one_smul] }

/-- Part (d.1): Existence of a local `C^{1,1}` graph chart at every regular tear point
`x₀ ∈ Σ \ J` (`appendices/liftedHessians.tex:120-214`). -/
theorem jump_local_C11_chart (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    let g := jumpTearGeometry hY hν hφ hJ
    ∀ x₀ ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
      ∃ (i j : Fin k) (r s₀ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (Lh : ℝ≥0),
        IsLocalC11Chart g x₀ i j r s₀ h Lh := by
  intro g x₀ hx₀
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  -- Identify the unique two active closures `i < j` at `x₀`.
  set S₀ := activeClosures g.G g.Y x₀
  have hcard2 : S₀.card = 2 := by
    have hge : 2 ≤ S₀.card := g.two_closures_of_mem_tear x₀ hx₀.1
    have hle : S₀.card ≤ 2 := by
      by_contra hgt
      exact hx₀.2 ⟨hx₀.1, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
    exact le_antisymm hle hge
  have hne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  set i := S₀.min' hne
  set j := S₀.max' hne
  have hi_mem : i ∈ S₀ := S₀.min'_mem hne
  have hj_mem : j ∈ S₀ := S₀.max'_mem hne
  have hi_cl : x₀ ∈ closure (componentRegion g.G g.Y i) := by
    simpa [S₀, activeClosures] using hi_mem
  have hj_cl : x₀ ∈ closure (componentRegion g.G g.Y j) := by
    simpa [S₀, activeClosures] using hj_mem
  have hij : i < j := by
    have hle : i ≤ j := Finset.min'_le S₀ j hj_mem
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsub : S₀ ⊆ {i} := fun m hm => by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' S₀ m hm).trans heq.symm.le) (Finset.min'_le S₀ m hm)
    have : S₀.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i)
    omega
  have hS₀_eq : S₀ = {i, j} :=
    g.activeClosures_eq_pair_of_mem_regular_tear hx₀ hij hi_cl hj_cl
  -- Separation distance `δ > 0` between `Y_comp i` and `Y_comp j`.
  obtain ⟨δ, hδ_pos, hδ_le⟩ := jump_exists_pos_dist_Y hJ hij.ne
    ⟨g.gradPhiAt i hi_cl, g.gradPhiAt_mem_Y i hi_cl⟩
    ⟨g.gradPhiAt j hj_cl, g.gradPhiAt_mem_Y j hj_cl⟩
  -- Choose ball `B = Metric.ball x₀ rB ⊆ int Ω` avoiding other closures and with `rB ≤ δ/(16 Λ)`.
  let F_other : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ l ∈ (Finset.univ.erase i).erase j, closure (componentRegion g.G g.Y l)
  have hF_closed : IsClosed F_other :=
    ((Finset.univ.erase i).erase j).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have hx₀_notF : x₀ ∉ F_other := by
    intro hmem
    simp only [F_other, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨l, hl_er, hxl⟩ := hmem
    have hlj : l ≠ j := (Finset.mem_erase.mp hl_er).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).1
    have hl_act : l ∈ S₀ := by simpa [S₀, activeClosures] using hxl
    rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hl_act
    rcases hl_act with h1 | h2
    · exact hli h1
    · exact hlj h2
  obtain ⟨rB₀, hrB₀_pos, hrB₀_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter hF_closed.isOpen_compl) x₀ ⟨hx₀.1.1, hx₀_notF⟩
  set rB : ℝ := min rB₀ (δ / (16 * Lam))
  have hrB_pos : 0 < rB := lt_min hrB₀_pos (div_pos hδ_pos (by positivity))
  have hrB_le_δ : rB ≤ δ / (16 * Lam) := min_le_right _ _
  have hB_int : Metric.ball x₀ rB ⊆ interior S.Ω :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hrB₀_sub.trans Set.inter_subset_left)
  have hB_no_other : ∀ y ∈ Metric.ball x₀ rB, ∀ l : Fin k, l ≠ i → l ≠ j →
      y ∉ closure (componentRegion g.G g.Y l) := by
    intro y hy l hli hlj hyl
    have hyF : y ∈ F_other :=
      Set.mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli,
        Finset.mem_univ l⟩⟩, hyl⟩
    exact (hrB₀_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).2 hyF
  have hB_regions : Metric.ball x₀ rB ⊆
      componentRegion g.G g.Y i ∪ componentRegion g.G g.Y j ∪ tear g.Ω g.G g.Y := by
    intro y hy
    by_cases hyt : y ∈ tear g.Ω g.G g.Y
    · exact Or.inr hyt
    · have hy_int : y ∈ interior S.Ω := hB_int hy
      have hunion : y ∈ ⋃ l, componentRegion g.G g.Y l := by
        by_contra hnot; exact hyt ⟨hy_int, hnot⟩
      obtain ⟨l, hyl⟩ := Set.mem_iUnion.mp hunion
      by_cases hli : l = i
      · exact Or.inl (Or.inl (hli ▸ hyl))
      · by_cases hlj : l = j
        · exact Or.inl (Or.inr (hlj ▸ hyl))
        · exact absurd (subset_closure hyl) (hB_no_other y hy l hli hlj)
  have htear_B_sub : tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB ⊆
      (closure (componentRegion g.G g.Y i) ∩ closure (componentRegion g.G g.Y j)) \
        junctions g.Ω g.G g.Y := by
    intro y ⟨hyt, hyB⟩
    have hact_sub : activeClosures g.G g.Y y ⊆ {i, j} := by
      intro l hl
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hB_no_other y hyB l hnot.1 hnot.2 (by simpa [activeClosures] using hl)
    have hcard_ge : 2 ≤ (activeClosures g.G g.Y y).card := g.two_closures_of_mem_tear y hyt
    have hcard_le : (activeClosures g.G g.Y y).card ≤ 2 :=
      (Finset.card_le_card hact_sub).trans_eq (Finset.card_pair hij.ne)
    have hact_eq : activeClosures g.G g.Y y = {i, j} :=
      Finset.eq_of_subset_of_card_le hact_sub (by rw [Finset.card_pair hij.ne]; exact hcard_ge)
    refine ⟨⟨?_, ?_⟩, fun hjunc => by have := hjunc.2; omega⟩
    · have : i ∈ activeClosures g.G g.Y y := by rw [hact_eq]; simp
      simpa [activeClosures] using this
    · have : j ∈ activeClosures g.G g.Y y := by rw [hact_eq]; simp
      simpa [activeClosures] using this
  -- Basic Lipschitz and tangency properties of `g.tearNormal` on `Σ ∩ B`.
  set u₀ := g.tearNormal x₀
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  have hnorm_jump_ge : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      δ ≤ ‖g.jumpGradPhi z‖ := by
    intro z hz
    have hreg : z ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hz.1, (htear_B_sub hz).2⟩
    have hzi := (htear_B_sub hz).1.1
    have hzj := (htear_B_sub hz).1.2
    rw [g.jumpGradPhi_eq hreg hij hzi hzj, norm_sub_rev]
    exact hδ_le _ (g.gradPhiAt_mem_Y i hzi) _ (g.gradPhiAt_mem_Y j hzj)
  have hgrad_lip : ∀ (l : Fin k) {z z' : EuclideanSpace ℝ (Fin d)}
      (hz : z ∈ closure (componentRegion g.G g.Y l))
      (hz' : z' ∈ closure (componentRegion g.G g.Y l)),
      ‖g.gradPhiAt l hz - g.gradPhiAt l hz'‖ ≤ Lam * ‖z - z'‖ := by
    intro l z z' hz hz'
    have hlo := jump_lower_lipschitz_G_on_Y hJ l (g.gradPhiAt_mem_Y l hz) (g.gradPhiAt_mem_Y l hz')
    change Lam⁻¹ * dist _ _ ≤ dist (g.G _) (g.G _) at hlo
    rw [g.G_gradPhiAt l hz, g.G_gradPhiAt l hz', dist_eq_norm, dist_eq_norm] at hlo
    have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
  have hnormal_lip : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ‖g.tearNormal z - g.tearNormal z'‖ ≤ (4 * Lam / δ) * ‖z - z'‖ := by
    intro z hz z' hz'
    have hreg : z ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hz.1, (htear_B_sub hz).2⟩
    have hreg' : z' ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hz'.1, (htear_B_sub hz').2⟩
    have h1 := norm_unit_sub_le hδ_pos (hnorm_jump_ge z hz) (hnorm_jump_ge z' hz')
    have h2 : ‖g.jumpGradPhi z - g.jumpGradPhi z'‖ ≤ 2 * Lam * ‖z - z'‖ := by
      have hzi := (htear_B_sub hz).1.1
      have hzj := (htear_B_sub hz).1.2
      have hz'i := (htear_B_sub hz').1.1
      have hz'j := (htear_B_sub hz').1.2
      rw [g.jumpGradPhi_eq hreg hij hzi hzj, g.jumpGradPhi_eq hreg' hij hz'i hz'j]
      have hrearr : (g.gradPhiAt j hzj - g.gradPhiAt i hzi) -
          (g.gradPhiAt j hz'j - g.gradPhiAt i hz'i) =
          (g.gradPhiAt j hzj - g.gradPhiAt j hz'j) -
          (g.gradPhiAt i hzi - g.gradPhiAt i hz'i) := by abel
      rw [hrearr]
      calc ‖(g.gradPhiAt j hzj - g.gradPhiAt j hz'j) - (g.gradPhiAt i hzi - g.gradPhiAt i hz'i)‖
          ≤ ‖g.gradPhiAt j hzj - g.gradPhiAt j hz'j‖ + ‖g.gradPhiAt i hzi - g.gradPhiAt i hz'i‖ :=
            norm_sub_le _ _
        _ ≤ Lam * ‖z - z'‖ + Lam * ‖z - z'‖ :=
            add_le_add (hgrad_lip j hzj hz'j) (hgrad_lip i hzi hz'i)
        _ = 2 * Lam * ‖z - z'‖ := by ring
    calc ‖g.tearNormal z - g.tearNormal z'‖
        ≤ (2 / δ) * ‖g.jumpGradPhi z - g.jumpGradPhi z'‖ := h1
      _ ≤ (2 / δ) * (2 * Lam * ‖z - z'‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 * Lam / δ) * ‖z - z'‖ := by ring
  have hquad_tang : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      |⟪g.tearNormal z, z' - z⟫| ≤ (Lam / δ) * ‖z' - z‖ ^ 2 := by
    intro z hz z' hz'
    have hreg : z ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hz.1, (htear_B_sub hz).2⟩
    have hzi := (htear_B_sub hz).1.1
    have hzj := (htear_B_sub hz).1.2
    have hqs := jump_quadratic_sides hY hν hφ hJ hij.ne hzi hzj
    have hn_eq : g.tearNormal z =
        ‖g.gradPhiAt j hzj - g.gradPhiAt i hzi‖⁻¹ • (g.gradPhiAt j hzj - g.gradPhiAt i hzi) := by
      rw [TearGeometry.tearNormal, g.jumpGradPhi_eq hreg hij hzi hzj]
    have hge_δ : δ ≤ ‖g.gradPhiAt j hzj - g.gradPhiAt i hzi‖ := by
      rw [norm_sub_rev]; exact hδ_le _ (g.gradPhiAt_mem_Y i hzi) _ (g.gradPhiAt_mem_Y j hzj)
    have hcoef : Lam / ‖g.gradPhiAt j hzj - g.gradPhiAt i hzi‖ ≤ Lam / δ :=
      div_le_div_of_nonneg_left hLam_pos.le hδ_pos hge_δ
    have hup := hqs.1 z' (htear_B_sub hz').1.1
    have hlo := hqs.2 z' (htear_B_sub hz').1.2
    rw [← hn_eq] at hup hlo
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg ‖z' - z‖]
    · nlinarith [sq_nonneg ‖z' - z‖]
  have hcone : ∀ z ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      ∀ z' ∈ tear g.Ω g.G g.Y ∩ Metric.ball x₀ rB,
      |⟪u₀, z' - z⟫| ≤ (1 / 2 : ℝ) * ‖z' - z‖ ∧
      ‖z' - z‖ ≤ (2 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ ∧
      |⟪z' - z, u₀⟫| ≤ (1 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ := by
    intro z hz z' hz'
    have hz_dist : ‖z - x₀‖ < rB := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
    have hz'_dist : ‖z' - x₀‖ < rB := by simpa [Metric.mem_ball, dist_eq_norm] using hz'.2
    have hzz'_dist : ‖z' - z‖ < 2 * rB := by
      calc ‖z' - z‖ = ‖(z' - x₀) - (z - x₀)‖ := by abel_nf
        _ ≤ ‖z' - x₀‖ + ‖z - x₀‖ := norm_sub_le _ _
        _ < rB + rB := add_lt_add hz'_dist hz_dist
        _ = 2 * rB := by ring
    have h1 : |⟪u₀, z' - z⟫| ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
      have hsplit : ⟪u₀, z' - z⟫ = ⟪g.tearNormal z, z' - z⟫ + ⟪u₀ - g.tearNormal z, z' - z⟫ := by
        rw [inner_sub_left]; ring
      have ha : |⟪g.tearNormal z, z' - z⟫| ≤ (1 / 8 : ℝ) * ‖z' - z‖ := by
        calc |⟪g.tearNormal z, z' - z⟫|
            ≤ (Lam / δ) * ‖z' - z‖ ^ 2 := hquad_tang z hz z' hz'
          _ = ((Lam / δ) * ‖z' - z‖) * ‖z' - z‖ := by ring
          _ ≤ ((Lam / δ) * (2 * (δ / (16 * Lam)))) * ‖z' - z‖ := by
              gcongr; linarith
          _ = (1 / 8 : ℝ) * ‖z' - z‖ := by field_simp [hδ_pos.ne', hLam_pos.ne']; ring
      have hb : |⟪u₀ - g.tearNormal z, z' - z⟫| ≤ (1 / 4 : ℝ) * ‖z' - z‖ := by
        have hnl := hnormal_lip x₀ ⟨hx₀.1, Metric.mem_ball_self hrB_pos⟩ z hz
        rw [norm_sub_rev x₀ z] at hnl
        calc |⟪u₀ - g.tearNormal z, z' - z⟫|
            ≤ ‖u₀ - g.tearNormal z‖ * ‖z' - z‖ := abs_real_inner_le_norm _ _
          _ ≤ ((4 * Lam / δ) * ‖z - x₀‖) * ‖z' - z‖ :=
              mul_le_mul_of_nonneg_right hnl (norm_nonneg _)
          _ ≤ ((4 * Lam / δ) * (δ / (16 * Lam))) * ‖z' - z‖ := by
              gcongr; linarith
          _ = (1 / 4 : ℝ) * ‖z' - z‖ := by field_simp [hδ_pos.ne', hLam_pos.ne']; ring
      rw [hsplit]
      calc |⟪g.tearNormal z, z' - z⟫ + ⟪u₀ - g.tearNormal z, z' - z⟫|
          ≤ |⟪g.tearNormal z, z' - z⟫| + |⟪u₀ - g.tearNormal z, z' - z⟫| := abs_add_le _ _
        _ ≤ (1 / 8 : ℝ) * ‖z' - z‖ + (1 / 4 : ℝ) * ‖z' - z‖ := add_le_add ha hb
        _ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by linarith [norm_nonneg (z' - z)]
    have hpyth := norm_sq_eq_norm_sq_projPerp_add hu₀_norm (z' - z)
    have hsq_in : ⟪z' - z, u₀⟫ ^ 2 ≤ (1 / 4 : ℝ) * ‖z' - z‖ ^ 2 := by
      rw [real_inner_comm, ← sq_abs]
      have := sq_le_sq' (by linarith [abs_nonneg ⟪u₀, z' - z⟫, norm_nonneg (z' - z)]) h1
      nlinarith
    have hsq_proj : (3 / 4 : ℝ) * ‖z' - z‖ ^ 2 ≤ ‖projPerp u₀ (z' - z)‖ ^ 2 := by linarith
    have h2 : ‖z' - z‖ ≤ (2 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hmul : (Real.sqrt 3 * ‖z' - z‖) ^ 2 ≤ (2 * ‖projPerp u₀ (z' - z)‖) ^ 2 := by
        nlinarith
      have hlin : Real.sqrt 3 * ‖z' - z‖ ≤ 2 * ‖projPerp u₀ (z' - z)‖ := by
        nlinarith [norm_nonneg (z' - z), norm_nonneg (projPerp u₀ (z' - z))]
      calc ‖z' - z‖ = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * ‖z' - z‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs3_pos.ne', one_mul]
        _ ≤ (Real.sqrt 3)⁻¹ * (2 * ‖projPerp u₀ (z' - z)‖) :=
            mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hs3_pos.le)
        _ = (2 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ := by ring
    have h3 : |⟪z' - z, u₀⟫| ≤ (1 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ := by
      rw [real_inner_comm]
      calc |⟪u₀, z' - z⟫| ≤ (1 / 2 : ℝ) * ‖z' - z‖ := h1
        _ ≤ (1 / 2 : ℝ) * ((2 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (1 / Real.sqrt 3) * ‖projPerp u₀ (z' - z)‖ := by ring
    exact ⟨h1, h2, h3⟩
  -- Choose `s₀ = rB / 2` and `r ≤ min (r₁ / 2) (s₀ / 4)`.
  set s₀ : ℝ := rB / 2
  have hs₀_eq : s₀ = rB / 2 := rfl
  have hs₀_pos : 0 < s₀ := by positivity
  have htop_mem_j : x₀ + s₀ • u₀ ∈ componentRegion g.G g.Y j := by
    have hinB : x₀ + s₀ • u₀ ∈ Metric.ball x₀ rB := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₀_norm, mul_one,
        Real.norm_of_nonneg hs₀_pos.le]
      linarith
    have hnot_cli : x₀ + s₀ • u₀ ∉ closure (componentRegion g.G g.Y i) := by
      intro hmem
      have hqs := (jump_quadratic_sides hY hν hφ hJ hij.ne hi_cl hj_cl).1 (x₀ + s₀ • u₀) hmem
      have hn_eq : u₀ = ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖⁻¹ •
          (g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl) := by
        dsimp only [u₀]
        rw [TearGeometry.tearNormal, g.jumpGradPhi_eq hx₀ hij hi_cl hj_cl]
      rw [← hn_eq, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀_norm, one_pow, mul_one, norm_smul, hu₀_norm, mul_one,
        Real.norm_of_nonneg hs₀_pos.le] at hqs
      have hge_δ : δ ≤ ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖ := by
        rw [norm_sub_rev]; exact hδ_le _ (g.gradPhiAt_mem_Y i hi_cl) _ (g.gradPhiAt_mem_Y j hj_cl)
      have hcoef : Lam / ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖ ≤ Lam / δ :=
        div_le_div_of_nonneg_left hLam_pos.le hδ_pos hge_δ
      have h1 : s₀ ≤ (Lam / δ) * s₀ ^ 2 :=
        hqs.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg s₀))
      have h2 : (Lam / δ) * s₀ ≤ 1 / 32 := by
        calc (Lam / δ) * s₀ = (Lam / δ) * (rB / 2) := rfl
          _ ≤ (Lam / δ) * ((δ / (16 * Lam)) / 2) := by gcongr
          _ = 1 / 32 := by field_simp [hδ_pos.ne', hLam_pos.ne']; ring
      nlinarith
    rcases hB_regions hinB with (hi | hj) | ht
    · exact absurd (subset_closure hi) hnot_cli
    · exact hj
    · exact absurd (htear_B_sub ⟨ht, hinB⟩).1.1 hnot_cli
  have hbot_mem_i : x₀ - s₀ • u₀ ∈ componentRegion g.G g.Y i := by
    have hinB : x₀ - s₀ • u₀ ∈ Metric.ball x₀ rB := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu₀_norm,
        mul_one, Real.norm_of_nonneg hs₀_pos.le]
      linarith
    have hnot_clj : x₀ - s₀ • u₀ ∉ closure (componentRegion g.G g.Y j) := by
      intro hmem
      have hqs := (jump_quadratic_sides hY hν hφ hJ hij.ne hi_cl hj_cl).2 (x₀ - s₀ • u₀) hmem
      have hn_eq : u₀ = ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖⁻¹ •
          (g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl) := by
        dsimp only [u₀]
        rw [TearGeometry.tearNormal, g.jumpGradPhi_eq hx₀ hij hi_cl hj_cl]
      rw [← hn_eq, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, norm_neg, norm_smul, hu₀_norm,
        mul_one, Real.norm_of_nonneg hs₀_pos.le] at hqs
      have hge_δ : δ ≤ ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖ := by
        rw [norm_sub_rev]; exact hδ_le _ (g.gradPhiAt_mem_Y i hi_cl) _ (g.gradPhiAt_mem_Y j hj_cl)
      have hcoef : Lam / ‖g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl‖ ≤ Lam / δ :=
        div_le_div_of_nonneg_left hLam_pos.le hδ_pos hge_δ
      have h1 : -(Lam / δ) * s₀ ^ 2 ≤ -s₀ := by nlinarith [sq_nonneg s₀]
      have h2 : (Lam / δ) * s₀ ≤ 1 / 32 := by
        calc (Lam / δ) * s₀ = (Lam / δ) * (rB / 2) := rfl
          _ ≤ (Lam / δ) * ((δ / (16 * Lam)) / 2) := by gcongr
          _ = 1 / 32 := by field_simp [hδ_pos.ne', hLam_pos.ne']; ring
      nlinarith
    rcases hB_regions hinB with (hi | hj) | ht
    · exact hi
    · exact absurd (subset_closure hj) hnot_clj
    · exact absurd (htear_B_sub ⟨ht, hinB⟩).1.2 hnot_clj
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp (jump_isOpen_componentRegion hY hν hφ hJ i) (x₀ - s₀ • u₀) hbot_mem_i
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.isOpen_iff.mp (jump_isOpen_componentRegion hY hν hφ hJ j) (x₀ + s₀ • u₀) htop_mem_j
  set r : ℝ := min (min r₁ r₂ / 2) (s₀ / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_r₁ : r < r₁ :=
    (min_le_left _ _).trans_lt (by linarith [min_le_left r₁ r₂])
  have hr_lt_r₂ : r < r₂ :=
    (min_le_left _ _).trans_lt (by linarith [min_le_right r₁ r₂])
  have hr_le_s₀ : r ≤ s₀ / 4 := min_le_right _ _
  -- Every point of the closed cylinder `‖ξ‖ ≤ r`, `|s| ≤ s₀` lies in `B`.
  have hclosed_cyl_in_B : ∀ ξ : EuclideanSpace ℝ (Fin d), ⟪ξ, u₀⟫ = 0 → ‖ξ‖ ≤ r →
      ∀ s : ℝ, |s| ≤ s₀ → x₀ + ξ + s • u₀ ∈ Metric.ball x₀ rB := by
    intro ξ hξ_orth hξ_le s hs_le
    rw [Metric.mem_ball, dist_eq_norm, show x₀ + ξ + s • u₀ - x₀ = ξ + s • u₀ by abel]
    have hsq : ‖ξ + s • u₀‖ ^ 2 = ‖ξ‖ ^ 2 + s ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hξ_orth, mul_zero, mul_zero, add_zero,
        norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have h1 : ‖ξ‖ ^ 2 ≤ (s₀ / 4) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ξ]) (hξ_le.trans hr_le_s₀)
    have h2 : s ^ 2 ≤ s₀ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg s]) hs_le
    nlinarith [norm_nonneg (ξ + s • u₀)]
  -- For every `ξ ⊥ u₀` with `‖ξ‖ ≤ r`, there exists a unique `s ∈ [-s₀, s₀]` with
  -- `x₀ + ξ + s • u₀ ∈ Σ`.
  have hex_unique_h : ∀ ξ : EuclideanSpace ℝ (Fin d), ⟪ξ, u₀⟫ = 0 → ‖ξ‖ ≤ r →
      ∃! s : ℝ, |s| ≤ s₀ ∧ x₀ + ξ + s • u₀ ∈ tear g.Ω g.G g.Y := by
    intro ξ hξ_orth hξ_le
    have hbot_in : x₀ + ξ + (-s₀) • u₀ ∈ componentRegion g.G g.Y i := by
      apply hr₁_sub
      rw [Metric.mem_ball, dist_eq_norm,
        show x₀ + ξ + (-s₀) • u₀ - (x₀ - s₀ • u₀) = ξ by module]
      exact hξ_le.trans_lt hr_lt_r₁
    have htop_in : x₀ + ξ + s₀ • u₀ ∈ componentRegion g.G g.Y j := by
      apply hr₂_sub
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + ξ + s₀ • u₀ - (x₀ + s₀ • u₀) = ξ by abel]
      exact hξ_le.trans_lt hr_lt_r₂
    have hex : ∃ s : ℝ, |s| ≤ s₀ ∧ x₀ + ξ + s • u₀ ∈ tear g.Ω g.G g.Y := by
      by_contra hno
      push Not at hno
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => x₀ + ξ + s • u₀
      have hγ_cont : Continuous γ := by fun_prop
      let V₁ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y i
      let V₂ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y j
      have hV₁_open : IsOpen V₁ :=
        (jump_isOpen_componentRegion hY hν hφ hJ i).preimage hγ_cont
      have hV₂_open : IsOpen V₂ :=
        (jump_isOpen_componentRegion hY hν hφ hJ j).preimage hγ_cont
      have hcov : Set.Icc (-s₀) s₀ ⊆ V₁ ∪ V₂ := by
        intro s hs
        have habs : |s| ≤ s₀ := abs_le.mpr hs
        have hB := hclosed_cyl_in_B ξ hξ_orth hξ_le s habs
        rcases hB_regions hB with (hi | hj) | ht
        · exact Or.inl hi
        · exact Or.inr hj
        · exact absurd ht (hno s habs)
      have hmeet := (isConnected_Icc (by linarith : -s₀ ≤ s₀)).isPreconnected
        V₁ V₂ hV₁_open hV₂_open hcov
        ⟨-s₀, ⟨le_rfl, by linarith⟩, hbot_in⟩
        ⟨s₀, ⟨by linarith, le_rfl⟩, htop_in⟩
      obtain ⟨s, _, hs1, hs2⟩ := hmeet
      exact Set.disjoint_left.mp (jump_pairwise_disjoint_componentRegion hY hν hφ hJ hij.ne) hs1 hs2
    obtain ⟨s, hs_abs, hs_tear⟩ := hex
    refine ⟨s, ⟨hs_abs, hs_tear⟩, ?_⟩
    rintro s' ⟨hs'_abs, hs'_tear⟩
    have hB1 := hclosed_cyl_in_B ξ hξ_orth hξ_le s hs_abs
    have hB2 := hclosed_cyl_in_B ξ hξ_orth hξ_le s' hs'_abs
    have hc := (hcone (x₀ + ξ + s • u₀) ⟨hs_tear, hB1⟩ (x₀ + ξ + s' • u₀) ⟨hs'_tear, hB2⟩).2.2
    have hdiff : (x₀ + ξ + s' • u₀) - (x₀ + ξ + s • u₀) = (s' - s) • u₀ := by module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one,
      projPerp_smul, projPerp_self hu₀_norm, smul_zero, norm_zero, mul_zero] at hc
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hc (abs_nonneg _)))
  -- Define `h` globally via radial retraction onto the closed disc `‖projPerp u₀ ζ‖ ≤ r`.
  classical
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ =>
    let ξ := radialRetract r (projPerp u₀ ζ)
    have hξ_orth : ⟪ξ, u₀⟫ = 0 := by
      dsimp only [ξ, radialRetract]
      split_ifs
      · exact inner_projPerp_self hu₀_norm ζ
      · rw [real_inner_smul_left, inner_projPerp_self hu₀_norm ζ, mul_zero]
    have hξ_le : ‖ξ‖ ≤ r := norm_radialRetract_le hr_pos _
    (hex_unique_h ξ hξ_orth hξ_le).exists.choose
  have h_inv : ∀ ζ, h (projPerp u₀ ζ) = h ζ := fun ζ => by
    simp only [h, projPerp_projPerp hu₀_norm]
  have h_spec : ∀ ζ, ‖projPerp u₀ ζ‖ ≤ r →
      |h ζ| ≤ s₀ ∧ x₀ + projPerp u₀ ζ + h ζ • u₀ ∈ tear g.Ω g.G g.Y := by
    intro ζ hζ
    have hret : radialRetract r (projPerp u₀ ζ) = projPerp u₀ ζ := radialRetract_eq_self hζ
    have hspec := (hex_unique_h (radialRetract r (projPerp u₀ ζ))
      (by rw [hret]; exact inner_projPerp_self hu₀_norm ζ)
      (norm_radialRetract_le hr_pos _)).exists.choose_spec
    simpa only [h, hret] using hspec
  have h_unique : ∀ ζ, ‖projPerp u₀ ζ‖ ≤ r → ∀ s : ℝ, |s| ≤ s₀ →
      x₀ + projPerp u₀ ζ + s • u₀ ∈ tear g.Ω g.G g.Y → s = h ζ := by
    intro ζ hζ s hs_abs hs_tear
    have hret : radialRetract r (projPerp u₀ ζ) = projPerp u₀ ζ := radialRetract_eq_self hζ
    exact (hex_unique_h (radialRetract r (projPerp u₀ ζ))
      (by rw [hret]; exact inner_projPerp_self hu₀_norm ζ)
      (norm_radialRetract_le hr_pos _)).unique
      (by simpa only [hret] using And.intro hs_abs hs_tear)
      (by simpa only [h, hret] using h_spec ζ hζ)
  have h_zero : h 0 = 0 := by
    symm
    refine h_unique 0 (by simp [projPerp, hr_pos.le]) 0 (by simp [hs₀_pos.le]) ?_
    simpa [projPerp] using hx₀.1
  have h_lip_global : LipschitzWith (⟨1 / Real.sqrt 3, by positivity⟩ : ℝ≥0) h := by
    refine LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ => ?_
    rw [Real.dist_eq, dist_eq_norm]
    set ξ₁ := radialRetract r (projPerp u₀ ζ₁)
    set ξ₂ := radialRetract r (projPerp u₀ ζ₂)
    have hξ₁_orth : ⟪ξ₁, u₀⟫ = 0 := by
      dsimp only [ξ₁, radialRetract]
      split_ifs
      · exact inner_projPerp_self hu₀_norm ζ₁
      · rw [real_inner_smul_left, inner_projPerp_self hu₀_norm ζ₁, mul_zero]
    have hξ₂_orth : ⟪ξ₂, u₀⟫ = 0 := by
      dsimp only [ξ₂, radialRetract]
      split_ifs
      · exact inner_projPerp_self hu₀_norm ζ₂
      · rw [real_inner_smul_left, inner_projPerp_self hu₀_norm ζ₂, mul_zero]
    have hξ₁_le : ‖ξ₁‖ ≤ r := norm_radialRetract_le hr_pos _
    have hξ₂_le : ‖ξ₂‖ ≤ r := norm_radialRetract_le hr_pos _
    have hs₁ := h_spec ξ₁ (by rw [projPerp_of_inner_zero hξ₁_orth]; exact hξ₁_le)
    have hs₂ := h_spec ξ₂ (by rw [projPerp_of_inner_zero hξ₂_orth]; exact hξ₂_le)
    have h1_eq : h ξ₁ = h ζ₁ := by
      have hret1 : radialRetract r (projPerp u₀ ξ₁) = ξ₁ := by
        rw [projPerp_of_inner_zero hξ₁_orth, radialRetract_eq_self hξ₁_le]
      simp only [h, hret1, ξ₁]
    have h2_eq : h ξ₂ = h ζ₂ := by
      have hret2 : radialRetract r (projPerp u₀ ξ₂) = ξ₂ := by
        rw [projPerp_of_inner_zero hξ₂_orth, radialRetract_eq_self hξ₂_le]
      simp only [h, hret2, ξ₂]
    rw [projPerp_of_inner_zero hξ₁_orth, h1_eq] at hs₁
    rw [projPerp_of_inner_zero hξ₂_orth, h2_eq] at hs₂
    have hB1 := hclosed_cyl_in_B ξ₁ hξ₁_orth hξ₁_le (h ζ₁) hs₁.1
    have hB2 := hclosed_cyl_in_B ξ₂ hξ₂_orth hξ₂_le (h ζ₂) hs₂.1
    have hc := (hcone (x₀ + ξ₂ + h ζ₂ • u₀) ⟨hs₂.2, hB2⟩ (x₀ + ξ₁ + h ζ₁ • u₀) ⟨hs₁.2, hB1⟩).2.2
    have hdiff : (x₀ + ξ₁ + h ζ₁ • u₀) - (x₀ + ξ₂ + h ζ₂ • u₀) =
        (ξ₁ - ξ₂) + (h ζ₁ - h ζ₂) • u₀ := by module
    have h_in : ⟪(ξ₁ - ξ₂) + (h ζ₁ - h ζ₂) • u₀, u₀⟫ = h ζ₁ - h ζ₂ := by
      rw [inner_add_left, inner_sub_left, hξ₁_orth, hξ₂_orth, sub_self, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
    have h_pr : projPerp u₀ ((ξ₁ - ξ₂) + (h ζ₁ - h ζ₂) • u₀) = ξ₁ - ξ₂ := by
      rw [projPerp_add, projPerp_sub, projPerp_of_inner_zero hξ₁_orth,
        projPerp_of_inner_zero hξ₂_orth, projPerp_smul, projPerp_self hu₀_norm, smul_zero, add_zero]
    rw [hdiff, h_in, h_pr] at hc
    have hret_lip : ‖ξ₁ - ξ₂‖ ≤ ‖ζ₁ - ζ₂‖ := by
      have h1 := (lipschitzWith_radialRetract hr_pos).dist_le_mul (projPerp u₀ ζ₁) (projPerp u₀ ζ₂)
      have h2 := (lipschitzWith_projPerp hu₀_norm).dist_le_mul ζ₁ ζ₂
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2
      exact h1.trans h2
    exact hc.trans (mul_le_mul_of_nonneg_left hret_lip (by positivity))
  have h_abs_all : ∀ ζ, ‖projPerp u₀ ζ‖ ≤ r → |h ζ| < s₀ / 2 := by
    intro ζ hζ
    have hl := h_lip_global.dist_le_mul (projPerp u₀ ζ) 0
    rw [h_inv ζ, h_zero, Real.dist_eq, sub_zero, dist_zero_right] at hl
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : 1 / Real.sqrt 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact hs3
    calc |h ζ| ≤ (1 / Real.sqrt 3) * ‖projPerp u₀ ζ‖ := hl
      _ ≤ 1 * r := mul_le_mul h1 hζ (norm_nonneg _) zero_le_one
      _ = r := one_mul r
      _ ≤ s₀ / 4 := hr_le_s₀
      _ < s₀ / 2 := by linarith
  -- Cylinder inclusions, `mem_tear_iff`, `subGraph_subset`, `superGraph_subset`.
  have hcyl_in_B : graphCylinder x₀ u₀ r s₀ ⊆ Metric.ball x₀ rB := fun x hx => by
    have hde : x = x₀ + projPerp u₀ (x - x₀) + ⟪x - x₀, u₀⟫ • u₀ := by
      rw [add_assoc, projPerp_add_inner_smul, add_sub_cancel]
    rw [hde]
    exact hclosed_cyl_in_B _ (inner_projPerp_self hu₀_norm _) hx.1.le _ hx.2.le
  have hmem_tear_iff : ∀ x ∈ graphCylinder x₀ u₀ r s₀,
      x ∈ tear g.Ω g.G g.Y ↔ ⟪x - x₀, u₀⟫ = h (projPerp u₀ (x - x₀)) := by
    intro x hx
    have hde : x = x₀ + projPerp u₀ (x - x₀) + ⟪x - x₀, u₀⟫ • u₀ := by
      rw [add_assoc, projPerp_add_inner_smul, add_sub_cancel]
    constructor
    · intro hxt
      have h1 := h_unique (x - x₀) hx.1.le ⟪x - x₀, u₀⟫ hx.2.le (hde ▸ hxt)
      rw [h1, h_inv]
    · intro heq
      rw [hde, heq, h_inv]
      exact (h_spec (x - x₀) hx.1.le).2
  have hsub_subset :
      { x ∈ graphCylinder x₀ u₀ r s₀ | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) } ⊆
        componentRegion g.G g.Y i := by
    intro x ⟨hx, hlt⟩
    set ξ := projPerp u₀ (x - x₀)
    have hξ_orth : ⟪ξ, u₀⟫ = 0 := inner_projPerp_self hu₀_norm _
    have hξ_le : ‖ξ‖ ≤ r := hx.1.le
    have hbot_in : x₀ + ξ + (-s₀) • u₀ ∈ componentRegion g.G g.Y i := by
      apply hr₁_sub
      rw [Metric.mem_ball, dist_eq_norm,
        show x₀ + ξ + (-s₀) • u₀ - (x₀ - s₀ • u₀) = ξ by module]
      exact hx.1.trans hr_lt_r₁
    set t := ⟪x - x₀, u₀⟫
    have ht_lo : -s₀ ≤ t := (abs_lt.mp hx.2).1.le
    have hx_eq : x = x₀ + ξ + t • u₀ := by
      dsimp only [ξ, t]; rw [add_assoc, projPerp_add_inner_smul, add_sub_cancel]
    by_contra hnot_i
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => x₀ + ξ + s • u₀
    have hγ_cont : Continuous γ := by fun_prop
    let V₁ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y i
    let V₂ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y j
    have hV₁_open : IsOpen V₁ := (jump_isOpen_componentRegion hY hν hφ hJ i).preimage hγ_cont
    have hV₂_open : IsOpen V₂ := (jump_isOpen_componentRegion hY hν hφ hJ j).preimage hγ_cont
    have hcov : Set.Icc (-s₀) t ⊆ V₁ ∪ V₂ := by
      intro s hs
      have hs_abs : |s| ≤ s₀ := abs_le.mpr ⟨hs.1, hs.2.trans (abs_lt.mp hx.2).2.le⟩
      have hB := hclosed_cyl_in_B ξ hξ_orth hξ_le s hs_abs
      rcases hB_regions hB with (hi | hj) | ht'
      · exact Or.inl hi
      · exact Or.inr hj
      · exfalso
        have hs_eq := h_unique (x - x₀) hξ_le s hs_abs ht'
        rw [h_inv] at hlt
        linarith [hs.2]
    have ht_in_j : x ∈ componentRegion g.G g.Y j := by
      rcases hB_regions (hcyl_in_B hx) with (hi | hj) | ht'
      · exact absurd hi hnot_i
      · exact hj
      · exfalso
        have := (hmem_tear_iff x hx).mp ht'
        linarith
    have ht_in_V₂ : t ∈ V₂ := by
      change γ t ∈ componentRegion g.G g.Y j
      dsimp only [γ]
      rwa [← hx_eq]
    have hmeet := (isConnected_Icc ht_lo).isPreconnected V₁ V₂ hV₁_open hV₂_open hcov
      ⟨-s₀, ⟨le_rfl, ht_lo⟩, hbot_in⟩ ⟨t, ⟨ht_lo, le_rfl⟩, ht_in_V₂⟩
    obtain ⟨s, _, hs1, hs2⟩ := hmeet
    exact Set.disjoint_left.mp (jump_pairwise_disjoint_componentRegion hY hν hφ hJ hij.ne) hs1 hs2
  have hsup_subset :
      { x ∈ graphCylinder x₀ u₀ r s₀ | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ } ⊆
        componentRegion g.G g.Y j := by
    intro x ⟨hx, hgt⟩
    set ξ := projPerp u₀ (x - x₀)
    have hξ_orth : ⟪ξ, u₀⟫ = 0 := inner_projPerp_self hu₀_norm _
    have hξ_le : ‖ξ‖ ≤ r := hx.1.le
    have htop_in : x₀ + ξ + s₀ • u₀ ∈ componentRegion g.G g.Y j := by
      apply hr₂_sub
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + ξ + s₀ • u₀ - (x₀ + s₀ • u₀) = ξ by abel]
      exact hx.1.trans hr_lt_r₂
    set t := ⟪x - x₀, u₀⟫
    have ht_hi : t ≤ s₀ := (abs_lt.mp hx.2).2.le
    have hx_eq : x = x₀ + ξ + t • u₀ := by
      dsimp only [ξ, t]; rw [add_assoc, projPerp_add_inner_smul, add_sub_cancel]
    by_contra hnot_j
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => x₀ + ξ + s • u₀
    have hγ_cont : Continuous γ := by fun_prop
    let V₁ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y i
    let V₂ : Set ℝ := γ ⁻¹' componentRegion g.G g.Y j
    have hV₁_open : IsOpen V₁ := (jump_isOpen_componentRegion hY hν hφ hJ i).preimage hγ_cont
    have hV₂_open : IsOpen V₂ := (jump_isOpen_componentRegion hY hν hφ hJ j).preimage hγ_cont
    have hcov : Set.Icc t s₀ ⊆ V₁ ∪ V₂ := by
      intro s hs
      have hs_abs : |s| ≤ s₀ := abs_le.mpr ⟨(abs_lt.mp hx.2).1.le.trans hs.1, hs.2⟩
      have hB := hclosed_cyl_in_B ξ hξ_orth hξ_le s hs_abs
      rcases hB_regions hB with (hi | hj) | ht'
      · exact Or.inl hi
      · exact Or.inr hj
      · exfalso
        have hs_eq := h_unique (x - x₀) hξ_le s hs_abs ht'
        rw [h_inv] at hgt
        linarith [hs.1]
    have ht_in_i : x ∈ componentRegion g.G g.Y i := by
      rcases hB_regions (hcyl_in_B hx) with (hi | hj) | ht'
      · exact hi
      · exact absurd hj hnot_j
      · exfalso
        have := (hmem_tear_iff x hx).mp ht'
        linarith
    have ht_in_V₁ : t ∈ V₁ := by
      change γ t ∈ componentRegion g.G g.Y i
      dsimp only [γ]
      rwa [← hx_eq]
    have hmeet := (isConnected_Icc ht_hi).isPreconnected V₁ V₂ hV₁_open hV₂_open hcov
      ⟨t, ⟨le_rfl, ht_hi⟩, ht_in_V₁⟩ ⟨s₀, ⟨ht_hi, le_rfl⟩, htop_in⟩
    obtain ⟨s, _, hs1, hs2⟩ := hmeet
    exact Set.disjoint_left.mp (jump_pairwise_disjoint_componentRegion hY hν hφ hJ hij.ne) hs1 hs2
  exact ⟨i, j, r, s₀, h, ⟨32 * Lam / δ, by positivity⟩,
    jump_local_chart_C11_of_lipschitz hx₀ hij hr_pos hs₀_pos hrB_pos hδ_pos hLam_pos hrB_le_δ
      hB_int hB_regions htear_B_sub hquad_tang hnormal_lip hcone hclosed_cyl_in_B h_inv h_spec
      h_zero h_lip_global h_abs_all hcyl_in_B hmem_tear_iff hsub_subset hsup_subset⟩

end QuadraticSidesAndCharts

section HessianJumpDecomp

variable {d k : ℕ}
variable {S : SourceData d}
variable {Y : Set (EuclideanSpace ℝ (Fin d))}
variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}
variable {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
variable {lam Lam : ℝ}

/-- Divergence of a rank-one smooth vector field `y ↦ g y • v` equals `fderiv ℝ g x v`. -/
private lemma vecDiv_smul_const' {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {v x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) :
    vecDiv (fun y => g y • v) x = fderiv ℝ g x v := by
  rw [vecDiv_eq_sum_fderiv]
  have hfd : fderiv ℝ (fun y => g y • v) x = (fderiv ℝ g x).smulRight v :=
    (hg.hasFDerivAt.smul_const v).fderiv
  rw [hfd]
  have hsum : ∑ i : Fin d, (((fderiv ℝ g x).smulRight v) (EuclideanSpace.single i 1)).ofLp i =
      fderiv ℝ g x (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  rw [hsum]
  congr 1
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

/-- First integration by parts for a globally Lipschitz function `Φ` against any test function
`χ ∈ 𝓓(U, ℝ)` and smooth vector field `y ↦ (fderiv ℝ χ y w) • v`. -/
lemma integral_lipschitz_mixed_second_deriv {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} (hΦ : LipschitzWith L Φ)
    (χ : 𝓓(U, ℝ)) (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in (U : Set _), ⟪gradient Φ x, v⟫ * fderiv ℝ χ x w ∂volume =
      - ∫ x, Φ x * fderiv ℝ (fun y => fderiv ℝ χ y w) x v ∂volume := by
  -- Cut off `Φ` smoothly outside a compact neighborhood of `tsupport χ`, equal to `1` on
  -- `Metric.cthickening (δ / 2) (tsupport χ)`.
  have hK : IsCompact (tsupport χ) := χ.hasCompactSupport
  obtain ⟨δ, hδ_pos, hKδ_comp⟩ := hK.exists_isCompact_cthickening
  have hKhalf_closed : IsClosed (Metric.cthickening (δ / 2) (tsupport χ)) :=
    Metric.isClosed_cthickening
  have hKhalf_sub : Metric.cthickening (δ / 2) (tsupport χ) ⊆
      Metric.thickening δ (tsupport χ) :=
    Metric.cthickening_subset_thickening' hδ_pos (by linarith) _
  obtain ⟨η, hη_sm, hη_rng, hη_supp, hη_eq1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      Metric.isOpen_thickening hKhalf_closed hKhalf_sub
  have hη_diff : ContDiff ℝ ∞ η := hη_sm.contDiff
  have hη_tsupp : tsupport η ⊆ Metric.cthickening δ (tsupport χ) :=
    closure_minimal (by rw [hη_supp]; exact Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have hη_comp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hKδ_comp (subset_closure.trans hη_tsupp)
  -- `f := η * Φ` is compactly supported and globally Lipschitz.
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η x * Φ x
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hη_comp (fun x hx => by
      by_contra hnot
      have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [f, h0]))
  have hf_lip : ∃ Lf : ℝ≥0, LipschitzWith Lf f := by
    obtain ⟨Mη, hMη⟩ := (hη_diff.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hη_comp fun x hx => by
        by_contra hnot; exact hx (fderiv_eq_zero_of_notMem_tsupport hnot))
    obtain ⟨MΦ, hMΦ⟩ := (hKδ_comp.image hΦ.continuous).isBounded.subset_closedBall (0 : ℝ)
    have hMΦ' : ∀ x ∈ Metric.cthickening δ (tsupport χ), |Φ x| ≤ max MΦ 0 := fun x hx => by
      have := Metric.mem_closedBall.mp (hMΦ ⟨x, hx, rfl⟩)
      rw [Real.dist_eq, sub_zero] at this
      exact this.trans (le_max_left _ _)
    have hη_lip : LipschitzWith (⟨max Mη 0, le_max_right _ _⟩ : ℝ≥0) η := by
      refine lipschitzWith_of_nnNorm_fderiv_le (fun x => hη_diff.differentiable (by simp) x)
        fun x => ?_
      change ‖fderiv ℝ η x‖ ≤ max Mη 0
      exact (hMη x).trans (le_max_left _ _)
    have hη_le1 : ∀ x, |η x| ≤ 1 := fun x => by
      have hr := hη_rng (Set.mem_range_self x)
      rw [abs_of_nonneg hr.1]; exact hr.2
    refine ⟨⟨(L : ℝ) + max Mη 0 * max MΦ 0, by positivity⟩,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    by_cases hx : x ∈ Metric.cthickening δ (tsupport χ)
    · have hsplit : f x - f y = η y * (Φ x - Φ y) + (η x - η y) * Φ x := by dsimp only [f]; ring
      rw [hsplit]
      have h1 : |η y * (Φ x - Φ y)| ≤ (L : ℝ) * ‖x - y‖ := by
        rw [abs_mul]
        have hl := hΦ.dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at hl
        calc |η y| * |Φ x - Φ y| ≤ 1 * ((L : ℝ) * ‖x - y‖) :=
              mul_le_mul (hη_le1 y) hl (abs_nonneg _) zero_le_one
          _ = (L : ℝ) * ‖x - y‖ := one_mul _
      have h2 : |(η x - η y) * Φ x| ≤ max Mη 0 * max MΦ 0 * ‖x - y‖ := by
        rw [abs_mul]
        have hl := hη_lip.dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at hl
        calc |η x - η y| * |Φ x| ≤ (max Mη 0 * ‖x - y‖) * max MΦ 0 :=
              mul_le_mul hl (hMΦ' x hx) (abs_nonneg _) (by positivity)
          _ = max Mη 0 * max MΦ 0 * ‖x - y‖ := by ring
      calc |η y * (Φ x - Φ y) + (η x - η y) * Φ x|
          ≤ |η y * (Φ x - Φ y)| + |(η x - η y) * Φ x| := abs_add_le _ _
        _ ≤ (L : ℝ) * ‖x - y‖ + max Mη 0 * max MΦ 0 * ‖x - y‖ := add_le_add h1 h2
        _ = ((L : ℝ) + max Mη 0 * max MΦ 0) * ‖x - y‖ := by ring
    · by_cases hy : y ∈ Metric.cthickening δ (tsupport χ)
      · have hsplit : f x - f y = η x * (Φ x - Φ y) + (η x - η y) * Φ y := by dsimp only [f]; ring
        rw [hsplit]
        have h1 : |η x * (Φ x - Φ y)| ≤ (L : ℝ) * ‖x - y‖ := by
          rw [abs_mul]
          have hl := hΦ.dist_le_mul x y
          rw [Real.dist_eq, dist_eq_norm] at hl
          calc |η x| * |Φ x - Φ y| ≤ 1 * ((L : ℝ) * ‖x - y‖) :=
                mul_le_mul (hη_le1 x) hl (abs_nonneg _) zero_le_one
            _ = (L : ℝ) * ‖x - y‖ := one_mul _
        have h2 : |(η x - η y) * Φ y| ≤ max Mη 0 * max MΦ 0 * ‖x - y‖ := by
          rw [abs_mul]
          have hl := hη_lip.dist_le_mul x y
          rw [Real.dist_eq, dist_eq_norm] at hl
          calc |η x - η y| * |Φ y| ≤ (max Mη 0 * ‖x - y‖) * max MΦ 0 :=
                mul_le_mul hl (hMΦ' y hy) (abs_nonneg _) (by positivity)
            _ = max Mη 0 * max MΦ 0 * ‖x - y‖ := by ring
        calc |η x * (Φ x - Φ y) + (η x - η y) * Φ y|
            ≤ |η x * (Φ x - Φ y)| + |(η x - η y) * Φ y| := abs_add_le _ _
          _ ≤ (L : ℝ) * ‖x - y‖ + max Mη 0 * max MΦ 0 * ‖x - y‖ := add_le_add h1 h2
          _ = ((L : ℝ) + max Mη 0 * max MΦ 0) * ‖x - y‖ := by ring
      · have hx0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hη_tsupp h)
        have hy0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hη_tsupp h)
        simp only [f, hx0, hy0, zero_mul, sub_self, abs_zero]
        exact mul_nonneg
          (add_nonneg L.coe_nonneg (mul_nonneg (le_max_right Mη 0) (le_max_right MΦ 0)))
          (norm_nonneg _)
  obtain ⟨Lf, hLf⟩ := hf_lip
  have hwg := (ext_sobolevH1_lipschitz_approx U hLf hf_supp).1
  -- Build smooth compactly supported test vector field `ψ(y) = fderiv ℝ χ y w • v` in `𝓓(U, ℝ^d)`.
  have hψ_cd : ContDiff ℝ ∞ (fun y => fderiv ℝ χ y w • v) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := χ.contDiff.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ (fun y => fderiv ℝ χ y w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp h1
    exact h2.smul contDiff_const
  have hψ_tsupp : tsupport (fun y => fderiv ℝ χ y w • v) ⊆ tsupport χ :=
    closure_minimal (fun y hy => by
      by_contra hnot
      have h0 : fderiv ℝ χ y = 0 := fderiv_eq_zero_of_notMem_tsupport hnot
      exact hy (by simp [h0])) (isClosed_tsupport χ)
  let ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun y => fderiv ℝ χ y w • v
      contDiff' := hψ_cd
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
        (subset_closure.trans hψ_tsupp)
      tsupport_subset' := hψ_tsupp.trans χ.tsupport_subset }
  have hwg_eq := hwg.2.2 ψ
  -- `f = Φ` on the open neighborhood `Metric.thickening (δ / 2) (tsupport χ)` of `tsupport χ`.
  have hf_eq_nhds : ∀ x ∈ tsupport χ, f =ᶠ[𝓝 x] Φ := by
    intro x hx
    have hopen : IsOpen (Metric.thickening (δ / 2) (tsupport χ)) := Metric.isOpen_thickening
    have hx_mem : x ∈ Metric.thickening (δ / 2) (tsupport χ) :=
      Metric.self_subset_thickening (by positivity) _ hx
    filter_upwards [hopen.mem_nhds hx_mem] with y hy
    have h1 : η y = 1 := (hη_eq1 y).1 (Metric.thickening_subset_cthickening _ _ hy)
    simp [f, h1]
  have hlhs : ∫ x in (U : Set _), ⟪gradient f x, ψ x⟫ ∂volume =
      ∫ x in (U : Set _), ⟪gradient Φ x, v⟫ * fderiv ℝ χ x w ∂volume := by
    refine setIntegral_congr_fun U.isOpen.measurableSet fun x _ => ?_
    by_cases hx : x ∈ tsupport χ
    · have hgrad_eq : gradient f x = gradient Φ x := by
        have hfd : fderiv ℝ f x = fderiv ℝ Φ x := (hf_eq_nhds x hx).fderiv_eq
        simp [gradient, hfd]
      change ⟪gradient f x, fderiv ℝ χ x w • v⟫ = _
      rw [hgrad_eq, real_inner_smul_right, mul_comm]
    · have h0 : fderiv ℝ χ x = 0 := fderiv_eq_zero_of_notMem_tsupport hx
      change ⟪gradient f x, fderiv ℝ χ x w • v⟫ = _
      simp [h0]
  have hrhs : ∫ x in (U : Set _), f x * vecDiv ψ x ∂volume =
      ∫ x, Φ x * fderiv ℝ (fun y => fderiv ℝ χ y w) x v ∂volume := by
    have hdiv_eq : ∀ x, vecDiv ψ x = fderiv ℝ (fun y => fderiv ℝ χ y w) x v := fun x => by
      have hdiff_g : DifferentiableAt ℝ (fun y => fderiv ℝ χ y w) x := by
        have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := χ.contDiff.fderiv_right (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp h1).differentiable (by simp) x
      exact vecDiv_smul_const' hdiff_g
    have hpt : ∀ x, f x * vecDiv ψ x = Φ x * fderiv ℝ (fun y => fderiv ℝ χ y w) x v := by
      intro x
      rw [hdiv_eq x]
      by_cases hx : x ∈ tsupport χ
      · rw [(hf_eq_nhds x hx).eq_of_nhds]
      · have h0 : fderiv ℝ (fun y => fderiv ℝ χ y w) x = 0 := by
          refine fderiv_eq_zero_of_notMem_tsupport fun hmem => hx ?_
          have hsub : tsupport (fun y => fderiv ℝ χ y w) ⊆ tsupport χ :=
            closure_minimal (fun y hy => by
              by_contra hnot; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
              (isClosed_tsupport χ)
          exact hsub hmem
        simp [h0]
    simp_rw [hpt]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU => by
      have hx : x ∉ tsupport χ := fun h => hxU (χ.tsupport_subset h)
      have h0 : fderiv ℝ (fun y => fderiv ℝ χ y w) x = 0 := by
        refine fderiv_eq_zero_of_notMem_tsupport fun hmem => hx ?_
        have hsub : tsupport (fun y => fderiv ℝ χ y w) ⊆ tsupport χ :=
          closure_minimal (fun y hy => by
            by_contra hnot; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
            (isClosed_tsupport χ)
        exact hsub hmem
      simp [h0]
  rw [← hlhs, hwg_eq, hrhs]

/-- Polarization of mixed smooth second directional derivatives via Schwarz symmetry. -/
lemma smooth_mixed_second_deriv_polarize {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (v w x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ g y w) x v =
      (1 / 4 : ℝ) * (secondDirDeriv g (v + w) x - secondDirDeriv g (v - w) x) := by
  have hfd_apply : ∀ a b : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y => fderiv ℝ g y a) x b = (fderiv ℝ (fderiv ℝ g) x b) a := by
    intro a b
    have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    have hclm := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hdiff.hasFDerivAt
    have heq := congrArg (fun L => L b) hclm.fderiv
    simpa [Function.comp_def] using heq
  have hsymm : (fderiv ℝ (fderiv ℝ g) x v) w = (fderiv ℝ (fderiv ℝ g) x w) v :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  unfold secondDirDeriv
  rw [hfd_apply w v, hfd_apply (v + w) (v + w), hfd_apply (v - w) (v - w)]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hsymm]
  ring

/-- On any open subset `W ⊆ Ω_l`, the scalar function `x ↦ ⟪gradient φ x, v⟫` has weak gradient
`x ↦ Matrix.toEuclideanLin (hessianMatrix φ x) v`. -/
lemma jump_hasWeakGradientOn_gradPhi_inner (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {l : Fin k} (W : Opens (EuclideanSpace ℝ (Fin d)))
    (hW_sub : (W : Set _) ⊆ componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasWeakGradientOn W
      (fun x => ⟪gradient φ x, v⟫)
      (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) v) := by
  set Ωl := componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  have hW_int : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior S.Ω :=
    hW_sub.trans (jump_componentRegion_subset_interior hY hν hφ hJ l)
  have hW_fin : volume (W : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    have hΩ_fin : volume S.Ω < ⊤ := S.isCompact_Ω.measure_lt_top
    exact (measure_mono (hW_int.trans interior_subset)).trans_lt hΩ_fin
  have : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simp [hW_fin]⟩
  have hlip_W : LipschitzOnWith (⟨Lam, hLam_pos.le⟩ : ℝ≥0) (gradient φ)
      (W : Set (EuclideanSpace ℝ (Fin d))) :=
    (jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ l).mono hW_sub
  have hc1_W : ContDiffOn ℝ 1 φ (W : Set (EuclideanSpace ℝ (Fin d))) :=
    (jump_contDiffOn_componentRegion hY hν hφ hJ l).mono hW_sub
  have h3d := ext_lipschitz_grad_distHessian W hc1_W hlip_W
  -- `MemLp` of `u(x) = ⟪gradient φ x, v⟫`.
  have hu_memLp : MemLp (fun x => ⟪gradient φ x, v⟫) 2 (volume.restrict (W : Set _)) := by
    obtain ⟨RY, hRY⟩ :=
      (hJ.isCompact_Y l).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hcont : ContinuousOn (fun x => ⟪gradient φ x, v⟫) (W : Set _) :=
      hlip_W.continuousOn.inner continuousOn_const
    refine MemLp.of_bound (hcont.aestronglyMeasurable W.isOpen.measurableSet) (max RY 0 * ‖v‖) ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    have hp := (jump_gradient_on_componentRegion hY hν hφ hJ l (hW_sub hx)).1
    have hp_le : ‖gradient φ x‖ ≤ max RY 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRY hp : ‖gradient φ x‖ ≤ RY).trans
        (le_max_left _ _)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp_le (norm_nonneg v))
  -- `MemLp` of `g(x) = H(x) v`.
  have hg_meas : Measurable (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) v) := by
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun A => Matrix.toEuclideanLin A v
        map_add' := fun A B => by simp [map_add]
        map_smul' := fun c A => by simp [map_smul] }
    exact L.continuous_of_finiteDimensional.measurable.comp (measurable_hessianMatrix φ)
  have hg_memLp : MemLp (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) v) 2
      (volume.restrict (W : Set _)) := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable (Lam * ‖v‖) ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    have hHv : Matrix.toEuclideanLin (hessianMatrix φ x) v = fderiv ℝ (gradient φ) x v := by
      simp [hessianMatrix]
    rw [hHv]
    have hop := norm_fderiv_le_of_lipschitzOnWith_open W.isOpen hlip_W hx
    exact ((fderiv ℝ (gradient φ) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
  refine ⟨hu_memLp, hg_memLp, fun ψ => ?_⟩
  -- Decompose `ψ` in the standard basis and apply `EXT-CVX-3d` + polarization.
  obtain ⟨LΦ, hLΦ⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
  have hΦ_eq_W : ∀ x ∈ (W : Set _), jumpConvexExt S.Ω ν φ x = φ x := fun x hx =>
    jump_convexExt_eq_on_Ω hY hν hφ hJ (interior_subset (hW_int hx))
  have hgrad_Φ_W : ∀ x ∈ (W : Set _), gradient (jumpConvexExt S.Ω ν φ) x = gradient φ x := by
    intro x hx
    have hev : jumpConvexExt S.Ω ν φ =ᶠ[𝓝 x] φ :=
      Filter.eventually_of_mem (W.isOpen.mem_nhds hx) hΦ_eq_W
    simp [gradient, hev.fderiv_eq]
  let ψCoord : Fin d → 𝓓(W, ℝ) := fun a =>
    { toFun := fun x => (ψ x).ofLp a
      contDiff' := by
        simpa [Function.comp_def] using (EuclideanSpace.proj a).contDiff.comp ψ.contDiff
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
        (fun x hx => by
          by_contra hnot
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by simp [h0]))
      tsupport_subset' :=
        (closure_minimal (fun x hx => by
          by_contra hnot
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by simp [h0])) (isClosed_tsupport ψ)).trans ψ.tsupport_subset }
  have hcoord_eq : ∀ a : Fin d,
      - ∫ x in (W : Set _), ⟪gradient φ x, v⟫ *
          fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1) ∂volume =
      ∫ x in (W : Set _), (ψ x).ofLp a *
        ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, EuclideanSpace.single a 1⟫ ∂volume := by
    intro a
    set ea : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1
    have hibp := integral_lipschitz_mixed_second_deriv W hLΦ (ψCoord a) v ea
    have hgrad_congr :
        ∫ x in (W : Set _), ⟪gradient (jumpConvexExt S.Ω ν φ) x, v⟫ *
            fderiv ℝ (ψCoord a) x ea ∂volume =
        ∫ x in (W : Set _), ⟪gradient φ x, v⟫ * fderiv ℝ (ψCoord a) x ea ∂volume :=
      setIntegral_congr_fun W.isOpen.measurableSet fun x hx => by rw [hgrad_Φ_W x hx]
    rw [hgrad_congr] at hibp
    have hφ_mix :
        ∫ x, jumpConvexExt S.Ω ν φ x * fderiv ℝ (fun y => fderiv ℝ (ψCoord a) y ea) x v ∂volume =
        ∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ (ψCoord a) y ea) x v ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport (ψCoord a)
      · dsimp only
        rw [hΦ_eq_W x ((ψCoord a).tsupport_subset hx)]
      · have h0 : fderiv ℝ (fun y => fderiv ℝ (ψCoord a) y ea) x = 0 := by
          refine fderiv_eq_zero_of_notMem_tsupport fun hmem => hx ?_
          have hsub : tsupport (fun y => fderiv ℝ (ψCoord a) y ea) ⊆ tsupport (ψCoord a) :=
            closure_minimal (fun y hy => by
              by_contra hnot; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
              (isClosed_tsupport (ψCoord a))
          exact hsub hmem
        simp [h0]
    have hpol_fun : (fun x => φ x * fderiv ℝ (fun y => fderiv ℝ (ψCoord a) y ea) x v) =
        fun x => (1 / 4 : ℝ) * (φ x * secondDirDeriv (ψCoord a) (v + ea) x -
          φ x * secondDirDeriv (ψCoord a) (v - ea) x) := by
      ext x
      rw [smooth_mixed_second_deriv_polarize (ψCoord a).contDiff v ea x]
      ring
    have hint_sd : ∀ w : EuclideanSpace ℝ (Fin d),
        Integrable (fun x => φ x * secondDirDeriv (ψCoord a) w x) volume := fun w => by
      have hcont : Continuous (fun x => φ x * secondDirDeriv (ψCoord a) w x) := by
        have h1 : Continuous (secondDirDeriv (ψCoord a) w) := by
          unfold secondDirDeriv
          have hc1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (ψCoord a) y w) :=
            (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
              ((ψCoord a).contDiff.fderiv_right (by simp))
          exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hc1.continuous_fderiv (by simp))
        exact (hφ.continuous hY hν).mul h1
      have hsupp : HasCompactSupport (fun x => φ x * secondDirDeriv (ψCoord a) w x) :=
        HasCompactSupport.of_support_subset_isCompact (ψCoord a).hasCompactSupport fun x hx => by
          by_contra hnot
          have h0 : secondDirDeriv (ψCoord a) w x = 0 := by
            unfold secondDirDeriv
            have hsub : tsupport (fun y => fderiv ℝ (ψCoord a) y w) ⊆ tsupport (ψCoord a) :=
              closure_minimal (fun y hy => by
                by_contra hnot'; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot']))
                (isClosed_tsupport (ψCoord a))
            have : fderiv ℝ (fun y => fderiv ℝ (ψCoord a) y w) x = 0 :=
              fderiv_eq_zero_of_notMem_tsupport (fun hm => hnot (hsub hm))
            simp [this]
          exact hx (by simp [h0])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hint_rhs : ∀ w : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun x => (ψCoord a) x *
          ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫) (W : Set _) volume := fun w => by
      obtain ⟨C, hC⟩ := (ψCoord a).continuous.bounded_above_of_compact_support
        (ψCoord a).hasCompactSupport
      have hmeas : Measurable (fun x => ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫) := by
        let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          { toFun := fun A => Matrix.toEuclideanLin A w
            map_add' := fun A B => by simp [map_add]
            map_smul' := fun c A => by simp [map_smul] }
        exact continuous_inner.measurable.comp
          (measurable_const.prodMk (L.continuous_of_finiteDimensional.measurable.comp
            (measurable_hessianMatrix φ)))
      refine (MemLp.of_bound ((ψCoord a).continuous.aestronglyMeasurable.mul
        hmeas.aestronglyMeasurable) (C * (Lam * ‖w‖ ^ 2)) ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
      have hop := norm_fderiv_le_of_lipschitzOnWith_open W.isOpen hlip_W hx
      have hHv : Matrix.toEuclideanLin (hessianMatrix φ x) w = fderiv ℝ (gradient φ) x w := by
        simp [hessianMatrix]
      have hle1 : |⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫| ≤ Lam * ‖w‖ ^ 2 := by
        rw [hHv]
        calc |⟪w, fderiv ℝ (gradient φ) x w⟫|
            ≤ ‖w‖ * ‖fderiv ℝ (gradient φ) x w‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖fderiv ℝ (gradient φ) x‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ (gradient φ) x).le_opNorm w) (norm_nonneg w)
          _ ≤ ‖w‖ * (Lam * ‖w‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hop (norm_nonneg w)) (norm_nonneg w)
          _ = Lam * ‖w‖ ^ 2 := by ring
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC x) hle1 (abs_nonneg _)
        ((norm_nonneg ((ψCoord a) 0)).trans (hC 0))
    have hneg_eq : - ∫ x in (W : Set _), ⟪gradient φ x, v⟫ * fderiv ℝ (ψCoord a) x ea ∂volume =
        (1 / 4 : ℝ) *
          ((∫ x in (W : Set _), (ψCoord a) x *
              ⟪v + ea, Matrix.toEuclideanLin (hessianMatrix φ x) (v + ea)⟫ ∂volume) -
           (∫ x in (W : Set _), (ψCoord a) x *
              ⟪v - ea, Matrix.toEuclideanLin (hessianMatrix φ x) (v - ea)⟫ ∂volume)) := by
      rw [hibp, neg_neg, hφ_mix, hpol_fun, integral_const_mul,
        integral_sub (hint_sd (v + ea)) (hint_sd (v - ea)), h3d.2 (v + ea) (ψCoord a),
        h3d.2 (v - ea) (ψCoord a)]
    rw [hneg_eq, ← integral_sub (hint_rhs (v + ea)) (hint_rhs (v - ea)), ← integral_const_mul]
    refine setIntegral_congr_ae W.isOpen.measurableSet ?_
    filter_upwards [ae_imp_of_ae_restrict h3d.1] with x hx hxm
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr (hx hxm).1
    have hsym_vea : ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) ea⟫ =
        ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, ea⟫ := (hsym v ea).symm
    have hsym_eav : ⟪ea, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ =
        ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, ea⟫ := real_inner_comm _ _
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hsym_vea, hsym_eav]
    change (1 / 4 : ℝ) * ((ψ x).ofLp a * _ - (ψ x).ofLp a * _) = _
    ring
  -- Sum over `a : Fin d`.
  have hdiv_sum : ∀ x, vecDiv ψ x =
      ∑ a : Fin d, fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1) := by
    intro x
    rw [vecDiv_eq_sum_fderiv]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcomp : HasFDerivAt (ψCoord a)
        ((EuclideanSpace.proj a).comp (fderiv ℝ ψ x)) x := by
      change HasFDerivAt (fun y => (ψ y).ofLp a) _ x
      exact (EuclideanSpace.proj a).hasFDerivAt.comp x
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have hinner_sum : ∀ x, ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, ψ x⟫ =
      ∑ a : Fin d, (ψ x).ofLp a *
        ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, EuclideanSpace.single a 1⟫ := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [EuclideanSpace.inner_single_right, mul_comm]
  have hint_lhs_a : ∀ a : Fin d,
      IntegrableOn (fun x => (ψ x).ofLp a *
        ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, EuclideanSpace.single a 1⟫)
        (W : Set _) volume := fun a => by
    have h1 : MemLp (fun x => (ψ x).ofLp a) 2 (volume.restrict (W : Set _)) := by
      obtain ⟨C, hC⟩ := (ψCoord a).continuous.bounded_above_of_compact_support
        (ψCoord a).hasCompactSupport
      exact MemLp.of_bound (ψCoord a).continuous.aestronglyMeasurable C (ae_of_all _ hC)
    have h2 : MemLp (fun x => ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v,
        EuclideanSpace.single a 1⟫) 2 (volume.restrict (W : Set _)) := by
      refine hg_memLp.norm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact continuous_inner.comp_aestronglyMeasurable
          (hg_memLp.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
      · rw [Real.norm_eq_abs]
        have hea_norm : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
          have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
            simp
          nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]
        have := abs_real_inner_le_norm (Matrix.toEuclideanLin (hessianMatrix φ x) v)
          (EuclideanSpace.single a (1 : ℝ))
        simpa [hea_norm] using this
    exact h1.integrable_mul h2
  have hint_rhs_a : ∀ a : Fin d,
      IntegrableOn (fun x => ⟪gradient φ x, v⟫ *
        fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1)) (W : Set _) volume := fun a => by
    have hcd : ContDiff ℝ ∞ (fun x => fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).contDiff.comp
        ((ψCoord a).contDiff.fderiv_right (by simp))
    have hsupp : HasCompactSupport
        (fun x => fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1)) :=
      HasCompactSupport.of_support_subset_isCompact (ψCoord a).hasCompactSupport fun x hx => by
        by_contra hnot; exact hx (by simp [fderiv_eq_zero_of_notMem_tsupport hnot])
    obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hsupp
    have h2 : MemLp (fun x => fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1)) 2
        (volume.restrict (W : Set _)) :=
      MemLp.of_bound hcd.continuous.aestronglyMeasurable C (ae_of_all _ hC)
    exact hu_memLp.integrable_mul h2
  calc ∫ x in (W : Set _), ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, ψ x⟫ ∂volume
      = ∫ x in (W : Set _), ∑ a : Fin d, (ψ x).ofLp a *
          ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, EuclideanSpace.single a 1⟫ ∂volume := by
          simp_rw [hinner_sum]
    _ = ∑ a : Fin d, ∫ x in (W : Set _), (ψ x).ofLp a *
          ⟪Matrix.toEuclideanLin (hessianMatrix φ x) v, EuclideanSpace.single a 1⟫ ∂volume :=
          integral_finsetSum _ fun a _ => hint_lhs_a a
    _ = ∑ a : Fin d, - ∫ x in (W : Set _), ⟪gradient φ x, v⟫ *
          fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1) ∂volume :=
          Finset.sum_congr rfl fun a _ => (hcoord_eq a).symm
    _ = - ∑ a : Fin d, ∫ x in (W : Set _), ⟪gradient φ x, v⟫ *
          fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1) ∂volume := by
          rw [Finset.sum_neg_distrib]
    _ = - ∫ x in (W : Set _), ∑ a : Fin d, ⟪gradient φ x, v⟫ *
          fderiv ℝ (ψCoord a) x (EuclideanSpace.single a 1) ∂volume := by
          rw [← integral_finsetSum _ fun a _ => hint_rhs_a a]
    _ = - ∫ x in (W : Set _), ⟪gradient φ x, v⟫ * vecDiv ψ x ∂volume := by
          congr 1
          refine setIntegral_congr_fun W.isOpen.measurableSet fun x _ => ?_
          rw [hdiv_sum x, Finset.mul_sum]

/-- If `u` is continuous on an open set `U` and tends to `L` at `x ∈ closure U` along `U`, then
`sideTrace U u x = L`. -/
lemma sideTrace_eq_of_tendsto {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure U) {L : ℝ}
    (htend : Tendsto u (𝓝[U] x) (𝓝 L)) :
    sideTrace U u x = L := by
  unfold sideTrace
  apply Tendsto.limUnder_eq
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : u ⁻¹' Metric.ball L (ε / 2) ∈ 𝓝[U] x :=
    htend (Metric.ball_mem_nhds L (by positivity))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hmem
  have hIoo : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
  filter_upwards [hIoo] with r hr
  have hopen_inter : IsOpen (Metric.ball x r ∩ U) := Metric.isOpen_ball.inter hU
  have hne : (Metric.ball x r ∩ U).Nonempty := by
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx r hr.1
    exact ⟨y, Metric.mem_ball'.mpr hyd, hyU⟩
  have hvol_pos : 0 < volume (Metric.ball x r ∩ U) := hopen_inter.measure_pos volume hne
  have hvol_lt : volume (Metric.ball x r ∩ U) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
  have hvol_real_pos : 0 < (volume (Metric.ball x r ∩ U)).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hsub_δ : Metric.ball x r ∩ U ⊆ u ⁻¹' Metric.ball L (ε / 2) :=
    (Set.inter_subset_inter_left U (Metric.ball_subset_ball hr.2.le)).trans hδ_sub
  have hu_bdd : ∀ y ∈ Metric.ball x r ∩ U, |u y - L| ≤ ε / 2 := fun y hy => by
    have h1 := Metric.mem_ball.mp (hsub_δ hy)
    rw [Real.dist_eq] at h1
    exact h1.le
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ U)) := ⟨by simp [hvol_lt]⟩
  have hu_int : IntegrableOn (fun y => u y - L) (Metric.ball x r ∩ U) volume := by
    refine (MemLp.of_bound
      ((hu_cont.mono Set.inter_subset_right).sub continuousOn_const |>.aestronglyMeasurable
        hopen_inter.measurableSet) (ε / 2) ?_).integrable one_le_two
    filter_upwards [ae_restrict_mem hopen_inter.measurableSet] with y hy
    simpa [Real.norm_eq_abs] using hu_bdd y hy
  have havg_eq : (⨍ y in Metric.ball x r ∩ U, u y ∂volume) - L =
      (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
        ∫ y in Metric.ball x r ∩ U, (u y - L) ∂volume := by
    rw [setAverage_eq, smul_eq_mul, Measure.real_def]
    have hsub_eq : ∫ y in Metric.ball x r ∩ U, (u y - L) ∂volume =
        (∫ y in Metric.ball x r ∩ U, u y ∂volume) -
          (volume (Metric.ball x r ∩ U)).toReal * L := by
      rw [integral_sub (hu_int.add (integrableOn_const (hs := hvol_lt.ne)) |>.congr_fun
        (fun y _ => by dsimp only [Pi.add_apply]; ring) hopen_inter.measurableSet)
        (integrableOn_const (hs := hvol_lt.ne)),
        setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [hsub_eq, mul_sub, ← mul_assoc, inv_mul_cancel₀ hvol_real_pos.ne', one_mul]
  rw [Real.dist_eq, havg_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_real_pos)]
  have hint_le : |∫ y in Metric.ball x r ∩ U, (u y - L) ∂volume| ≤
      (volume (Metric.ball x r ∩ U)).toReal * (ε / 2) := by
    have h1 : ‖∫ y in Metric.ball x r ∩ U, (u y - L) ∂volume‖ ≤
        ∫ y in Metric.ball x r ∩ U, (ε / 2) ∂volume :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hu_int.norm (integrableOn_const (hs := hvol_lt.ne))
          hopen_inter.measurableSet fun y hy => by simpa [Real.norm_eq_abs] using hu_bdd y hy)
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    exact h1
  calc (volume (Metric.ball x r ∩ U)).toReal⁻¹ * |∫ y in Metric.ball x r ∩ U, (u y - L) ∂volume|
      ≤ (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
          ((volume (Metric.ball x r ∩ U)).toReal * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_real_pos.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hvol_real_pos.ne', one_mul]
    _ < ε := by linarith

/-- Borel measurability of `tear`, `junctions`, `g.jumpGradPhi`, and `g.tearNormal`. -/
lemma jump_measurable_tear_and_fields (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    let g := jumpTearGeometry hY hν hφ hJ
    MeasurableSet (tear g.Ω g.G g.Y) ∧
    MeasurableSet (junctions g.Ω g.G g.Y) ∧
    Measurable g.jumpGradPhi ∧
    Measurable g.tearNormal := by
  intro g
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (isOpen_iUnion (jump_isOpen_componentRegion hY hν hφ hJ)).measurableSet
  have htriple_closed : IsClosed
      { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card } := by
    let Triples : Finset (Fin k × Fin k × Fin k) :=
      Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
    have heq : { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card } =
        ⋃ t ∈ Triples, (closure (componentRegion g.G g.Y t.1) ∩
          closure (componentRegion g.G g.Y t.2.1) ∩ closure (componentRegion g.G g.Y t.2.2)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Triples, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hcard
        obtain ⟨i, hi, j, hj, hij⟩ :=
          Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) hcard)
        have her : 0 < ((activeClosures g.G g.Y x).erase i |>.erase j).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
            Finset.card_erase_of_mem hi]
          omega
        obtain ⟨l, hl_er⟩ := Finset.card_pos.mp her
        have hlj : l ≠ j := (Finset.mem_erase.mp hl_er).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).1
        have hl : l ∈ activeClosures g.G g.Y x :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).2
        exact ⟨(i, j, l), ⟨hij, hlj.symm, hli.symm⟩,
          ⟨by simpa [activeClosures] using hi, by simpa [activeClosures] using hj⟩,
          by simpa [activeClosures] using hl⟩
      · rintro ⟨⟨i, j, l⟩, ⟨hij, hjl, hil⟩, ⟨hxi, hxj⟩, hxl⟩
        have hsub : ({i, j, l} : Finset (Fin k)) ⊆ activeClosures g.G g.Y x := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simpa [activeClosures]
        have hcard3 : ({i, j, l} : Finset (Fin k)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
            Finset.card_insert_of_notMem (by simp [hjl]), Finset.card_singleton]
        exact hcard3 ▸ Finset.card_le_card hsub
    rw [heq]
    exact Triples.finite_toSet.isClosed_biUnion fun _ _ =>
      (isClosed_closure.inter isClosed_closure).inter isClosed_closure
  have hjunc_meas : MeasurableSet (junctions g.Ω g.G g.Y) :=
    htear_meas.inter htriple_closed.measurableSet
  -- Global Borel-measurable extension of `g.gradPhiAt l` (continuous on closed `closure Ω_l`).
  classical
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  let gradExt : Fin k → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun l x =>
    if hx : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l hx else 0
  have hgradExt_meas : ∀ l, Measurable (gradExt l) := fun l => by
    have hcont : ContinuousOn (gradExt l) (closure (componentRegion g.G g.Y l)) := by
      refine (lipschitzOnWith_iff_dist_le_mul (K := (⟨Lam, hLam_pos.le⟩ : ℝ≥0)).mpr
        fun x hx y hy => ?_).continuousOn
      simp only [gradExt, hx, hy, ↓reduceDIte]
      have hlo := jump_lower_lipschitz_G_on_Y hJ l (g.gradPhiAt_mem_Y l hx) (g.gradPhiAt_mem_Y l hy)
      change Lam⁻¹ * dist _ _ ≤ dist (g.G _) (g.G _) at hlo
      rw [g.G_gradPhiAt l hx, g.G_gradPhiAt l hy] at hlo
      have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
    have heq : gradExt l =
        (closure (componentRegion g.G g.Y l)).piecewise (gradExt l) (fun _ => 0) := by
      ext x; by_cases hx : x ∈ closure (componentRegion g.G g.Y l) <;>
        simp [gradExt, Set.piecewise, hx]
    rw [heq]
    exact hcont.measurable_piecewise continuous_zero.continuousOn isClosed_closure.measurableSet
  -- Express `g.jumpGradPhi` as a finite sum of indicator functions over disjoint pairs `i < j`.
  let Pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let E_pair : Fin k × Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun p =>
    (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) ∩
      closure (componentRegion g.G g.Y p.1) ∩ closure (componentRegion g.G g.Y p.2)
  have hE_meas : ∀ p, MeasurableSet (E_pair p) := fun p =>
    ((htear_meas.diff hjunc_meas).inter isClosed_closure.measurableSet).inter
      isClosed_closure.measurableSet
  have hjump_eq : g.jumpGradPhi =
      fun x => ∑ p ∈ Pairs, (E_pair p).indicator (fun y => gradExt p.2 y - gradExt p.1 y) x := by
    funext x
    by_cases hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
    · set Sx := activeClosures g.G g.Y x
      have h2 : 2 ≤ Sx.card := g.two_closures_of_mem_tear x hx.1
      have hne : Sx.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
      set i := Sx.min' hne
      set j := Sx.max' hne
      have hi : x ∈ closure (componentRegion g.G g.Y i) := by
        have hm : i ∈ activeClosures g.G g.Y x := Sx.min'_mem hne
        simpa [activeClosures] using hm
      have hj : x ∈ closure (componentRegion g.G g.Y j) := by
        have hm : j ∈ activeClosures g.G g.Y x := Sx.max'_mem hne
        simpa [activeClosures] using hm
      have hij : i < j := by
        have hle : i ≤ j := Finset.min'_le Sx j (Sx.max'_mem hne)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hsub : Sx ⊆ {i} := fun m hm => by
          rw [Finset.mem_singleton]
          exact le_antisymm ((Finset.le_max' Sx m hm).trans heq.symm.le) (Finset.min'_le Sx m hm)
        have : Sx.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i)
        omega
      have hact := g.activeClosures_eq_pair_of_mem_regular_tear hx hij hi hj
      rw [g.jumpGradPhi_eq hx hij hi hj]
      symm
      rw [Finset.sum_eq_single (i, j)]
      · have hmem : x ∈ E_pair (i, j) := ⟨⟨hx, hi⟩, hj⟩
        simp [Set.indicator_of_mem hmem, gradExt, hi, hj]
      · intro p hp hpne
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hnot : x ∉ E_pair p := by
          intro hmem
          have h1 : p.1 ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hmem.1.2
          have h2 : p.2 ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hmem.2
          rw [hact, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1i | h1j <;> rcases h2 with h2i | h2j
          · exact hp_lt.ne (h1i.trans h2i.symm)
          · exact hpne (Prod.ext h1i h2j)
          · exact absurd (h1j ▸ h2i ▸ hp_lt) (not_lt.mpr hij.le)
          · exact hp_lt.ne (h1j.trans h2j.symm)
        simp [Set.indicator_of_notMem hnot]
      · intro hnot
        have hmem : (i, j) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
        exact absurd hmem hnot
    · have h0 : g.jumpGradPhi x = 0 := by simp [TearGeometry.jumpGradPhi, hx]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnot : x ∉ E_pair p := fun hm => hx hm.1.1
      simp [Set.indicator_of_notMem hnot]
  have hjump_meas : Measurable g.jumpGradPhi := by
    rw [hjump_eq]
    exact Finset.measurable_sum Pairs fun p _ =>
      ((hgradExt_meas p.2).sub (hgradExt_meas p.1)).indicator (hE_meas p)
  have hnorm_meas : Measurable g.tearNormal := by
    unfold TearGeometry.tearNormal
    exact (measurable_inv.comp (measurable_norm.comp hjump_meas)).smul hjump_meas
  exact ⟨htear_meas, hjunc_meas, hjump_meas, hnorm_meas⟩

/-- Local Hessian jump identity on a single `C^{1,1}` chart cylinder `C` around `x₀ ∈ Σ \ J`,
plus finite surface measure `μHE[d - 1] (tear ∩ C) < ⊤`. -/
lemma jump_chart_hessian_eq (hd : 2 ≤ d) (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp \
      junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp)
    {i j : Fin k} {r s₀ : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hchart : IsLocalC11Chart (jumpTearGeometry hY hν hφ hJ) x₀ i j r s₀ h Lh)
    (v : EuclideanSpace ℝ (Fin d)) :
    let g := jumpTearGeometry hY hν hφ hJ
    let C := graphCylinder x₀ (g.tearNormal x₀) r s₀
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ C) < ⊤ ∧
    ∀ χ : 𝓓(⟨C, isOpen_graphCylinder x₀ (g.tearNormal x₀) r s₀⟩, ℝ),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume =
        (∫ x in C \ tear g.Ω g.G g.Y,
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y ∩ C,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro g C
  set u₀ := g.tearNormal x₀
  have hu₀ : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  have hC_open : IsOpen C := isOpen_graphCylinder x₀ u₀ r s₀
  set Cminus : Set (EuclideanSpace ℝ (Fin d)) :=
    { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
  set Cplus : Set (EuclideanSpace ℝ (Fin d)) :=
    { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
  have hCm_open : IsOpen Cminus := hchart.isBoundedLipschitz_subGraph.1
  have hCp_open : IsOpen Cplus := hchart.isBoundedLipschitz_superGraph.1
  -- Identify `frontier Cminus ∩ C = tear ∩ C` and `frontier Cplus ∩ C = tear ∩ C`.
  have hT_open : IsOpen { ξ : EuclideanSpace ℝ (Fin d) | ‖projPerp u₀ ξ‖ < r } :=
    isOpen_lt (by unfold projPerp; fun_prop) continuous_const
  have hh_cont_C : ContinuousOn (fun x => h (projPerp u₀ (x - x₀))) C := by
    have h1 : ContinuousOn (fun x => projPerp u₀ (x - x₀)) C := by
      unfold projPerp; fun_prop
    refine hchart.h_contDiffOn.continuousOn.comp h1 fun x hx => ?_
    change ‖projPerp u₀ (projPerp u₀ (x - x₀))‖ < r
    rw [projPerp_projPerp hu₀]
    exact hx.1
  have hfr_m : frontier Cminus ∩ C = tear g.Ω g.G g.Y ∩ C := by
    ext x
    constructor
    · rintro ⟨⟨hx_cl, hx_nint⟩, hxC⟩
      refine ⟨(hchart.mem_tear_iff x hxC).mpr ?_, hxC⟩
      have hnot_lt : ¬ ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := fun hlt =>
        hx_nint (by rw [hCm_open.interior_eq]; exact ⟨hxC, hlt⟩)
      have hnot_gt : ¬ h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ := fun hgt => by
        have hopen_gt : IsOpen Cplus := hCp_open
        have hxCp : x ∈ Cplus := ⟨hxC, hgt⟩
        obtain ⟨y, hyCp, hyCm⟩ := mem_closure_iff.mp hx_cl Cplus hopen_gt hxCp
        linarith [hyCp.2, hyCm.2]
      linarith
    · rintro ⟨hxt, hxC⟩
      have heq := (hchart.mem_tear_iff x hxC).mp hxt
      refine ⟨⟨?_, fun hint => ?_⟩, hxC⟩
      · rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hC_open x hxC
        set t := min (ε / 2) (δ / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        refine ⟨x - t • u₀, ?_, ?_⟩
        · have hinC : x - t • u₀ ∈ C := by
            apply hδ_sub
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu₀,
              mul_one, Real.norm_of_nonneg ht_pos.le]
            exact (min_le_right _ _).trans_lt (by linarith)
          refine ⟨hinC, ?_⟩
          have hpr : projPerp u₀ (x - t • u₀ - x₀) = projPerp u₀ (x - x₀) := by
            rw [show x - t • u₀ - x₀ = (x - x₀) - t • u₀ by abel, projPerp_sub, projPerp_smul,
              projPerp_self hu₀, smul_zero, sub_zero]
          have hin : ⟪x - t • u₀ - x₀, u₀⟫ = ⟪x - x₀, u₀⟫ - t := by
            rw [show x - t • u₀ - x₀ = (x - x₀) - t • u₀ by abel, inner_sub_left,
              real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
          rw [hpr, hin, ← heq]
          linarith
        · rw [dist_eq_norm, show x - (x - t • u₀) = t • u₀ by abel, norm_smul, hu₀, mul_one,
            Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (by linarith)
      · rw [hCm_open.interior_eq] at hint
        linarith [hint.2]
  have hfr_p : frontier Cplus ∩ C = tear g.Ω g.G g.Y ∩ C := by
    ext x
    constructor
    · rintro ⟨⟨hx_cl, hx_nint⟩, hxC⟩
      refine ⟨(hchart.mem_tear_iff x hxC).mpr ?_, hxC⟩
      have hnot_gt : ¬ h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ := fun hgt =>
        hx_nint (by rw [hCp_open.interior_eq]; exact ⟨hxC, hgt⟩)
      have hnot_lt : ¬ ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) := fun hlt => by
        obtain ⟨y, hyCm, hyCp⟩ := mem_closure_iff.mp hx_cl Cminus hCm_open ⟨hxC, hlt⟩
        linarith [hyCm.2, hyCp.2]
      linarith
    · rintro ⟨hxt, hxC⟩
      have heq := (hchart.mem_tear_iff x hxC).mp hxt
      refine ⟨⟨?_, fun hint => ?_⟩, hxC⟩
      · rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hC_open x hxC
        set t := min (ε / 2) (δ / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        refine ⟨x + t • u₀, ?_, ?_⟩
        · have hinC : x + t • u₀ ∈ C := by
            apply hδ_sub
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₀, mul_one,
              Real.norm_of_nonneg ht_pos.le]
            exact (min_le_right _ _).trans_lt (by linarith)
          refine ⟨hinC, ?_⟩
          have hpr : projPerp u₀ (x + t • u₀ - x₀) = projPerp u₀ (x - x₀) := by
            rw [show x + t • u₀ - x₀ = (x - x₀) + t • u₀ by abel, projPerp_add, projPerp_smul,
              projPerp_self hu₀, smul_zero, add_zero]
          have hin : ⟪x + t • u₀ - x₀, u₀⟫ = ⟪x - x₀, u₀⟫ + t := by
            rw [show x + t • u₀ - x₀ = (x - x₀) + t • u₀ by abel, inner_add_left,
              real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
          rw [hpr, hin, ← heq]
          linarith
        · rw [dist_eq_norm, show x - (x + t • u₀) = -(t • u₀) by abel, norm_neg, norm_smul, hu₀,
            mul_one, Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (by linarith)
      · rw [hCp_open.interior_eq] at hint
        linarith [hint.2]
  -- Apply `EXT-PDE-2d` on `Cminus` and `Cplus`.
  obtain ⟨hfr_m_fin, _, νm, _, _, _, hνm_graph, hgg_m⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hchart.isBoundedLipschitz_subGraph
  obtain ⟨hfr_p_fin, _, νp, _, _, _, hνp_graph, hgg_p⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hchart.isBoundedLipschitz_superGraph
  have htear_C_fin : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (tear g.Ω g.G g.Y ∩ C) < ⊤ := by
    rw [← hfr_m]
    exact (measure_mono Set.inter_subset_left).trans_lt hfr_m_fin
  refine ⟨htear_C_fin, fun χ => ?_⟩
  -- Weak gradients of `u(x) = ⟪gradient φ x, v⟫` on `Cminus` and `Cplus`.
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ⟪gradient φ x, v⟫
  let gu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => Matrix.toEuclideanLin (hessianMatrix φ x) v
  have hwg_m : HasWeakGradientOn ⟨Cminus, hCm_open⟩ u gu :=
    jump_hasWeakGradientOn_gradPhi_inner hY hν hφ hJ ⟨Cminus, hCm_open⟩ hchart.subGraph_subset v
  have hwg_p : HasWeakGradientOn ⟨Cplus, hCp_open⟩ u gu :=
    jump_hasWeakGradientOn_gradPhi_inner hY hν hφ hJ ⟨Cplus, hCp_open⟩ hchart.superGraph_subset v
  -- Outward unit normals on `tear ∩ C`.
  have hνm_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (tear g.Ω g.G g.Y ∩ C)), νm x = g.tearNormal x := by
    have h1 := hνm_graph x₀ u₀ r s₀ h hu₀ hchart.r_pos hchart.s₀_pos hchart.h_inv_axis
      hchart.h_contDiffOn hchart.h_abs_lt (fun x hx => by
        change (x ∈ C ∧ ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀))) ↔ _
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    rw [hfr_m] at h1
    have hmeas_tc : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
      (jump_measurable_tear_and_fields hY hν hφ hJ).1.inter hC_open.measurableSet
    filter_upwards [h1, ae_restrict_mem hmeas_tc] with x hxm hxtc
    rw [hxm, hchart.tearNormal_eq x hxtc]
  have hνp_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (tear g.Ω g.G g.Y ∩ C)), νp x = -g.tearNormal x := by
    have h1 := hνp_graph x₀ (-u₀) r s₀ (-h) (by rw [norm_neg, hu₀]) hchart.r_pos hchart.s₀_pos
      (fun ξ => by
        change -h (projPerp (-u₀) ξ) = -h ξ
        rw [projPerp_neg, hchart.h_inv_axis ξ])
      (by
        have heq_T : { ξ : EuclideanSpace ℝ (Fin d) | ‖projPerp (-u₀) ξ‖ < r } =
            { ξ | ‖projPerp u₀ ξ‖ < r } := by ext ξ; simp [projPerp_neg]
        rw [heq_T]
        exact hchart.h_contDiffOn.neg)
      (fun ξ hξ => by
        rw [projPerp_neg] at hξ
        simpa [abs_neg] using hchart.h_abs_lt ξ hξ)
      (fun x hx => by
        rw [graphCylinder_neg_axis] at hx
        change (x ∈ C ∧ h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫) ↔
          ⟪x - x₀, -u₀⟫ < -h (projPerp (-u₀) (x - x₀))
        rw [projPerp_neg, inner_neg_right, neg_lt_neg_iff]
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    rw [graphCylinder_neg_axis, hfr_p] at h1
    have hmeas_tc : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
      (jump_measurable_tear_and_fields hY hν hφ hJ).1.inter hC_open.measurableSet
    filter_upwards [h1, ae_restrict_mem hmeas_tc] with x hxp hxtc
    dsimp only at hxp
    rw [projPerp_neg] at hxp
    have hξT : projPerp u₀ (x - x₀) ∈ { ξ | ‖projPerp u₀ ξ‖ < r } := by
      change ‖projPerp u₀ (projPerp u₀ (x - x₀))‖ < r
      rw [projPerp_projPerp hu₀]; exact hxtc.2.1
    have hgrad_neg : gradient (-h) (projPerp u₀ (x - x₀)) = -gradient h (projPerp u₀ (x - x₀)) := by
      have hfd : fderiv ℝ (-h) (projPerp u₀ (x - x₀)) = -fderiv ℝ h (projPerp u₀ (x - x₀)) := by
        exact fderiv_neg
      simp [gradient, hfd]
    rw [hgrad_neg] at hxp
    have hneg_vec : -u₀ - -gradient h (projPerp u₀ (x - x₀)) =
        -(u₀ - gradient h (projPerp u₀ (x - x₀))) := by abel
    rw [hneg_vec, norm_neg, smul_neg] at hxp
    rw [hxp, hchart.tearNormal_eq x hxtc]
  -- One-sided traces of `u` on `tear ∩ C`.
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  have htrace_m : ∀ (x : EuclideanSpace ℝ (Fin d)) (hxtc : x ∈ tear g.Ω g.G g.Y ∩ C),
      sideTrace Cminus u x = ⟪g.gradPhiAt i (hchart.tear_inter_cyl_subset hxtc).1.1, v⟫ := by
    intro x hxtc
    have hxi := (hchart.tear_inter_cyl_subset hxtc).1.1
    have hx_clm : x ∈ closure Cminus := ((hfr_m.symm ▸ hxtc).1).1
    have hu_cont : ContinuousOn u Cminus :=
      ((jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ i).mono
        hchart.subGraph_subset).continuousOn.inner continuousOn_const
    refine sideTrace_eq_of_tendsto hCm_open hu_cont hx_clm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ_pos : 0 < ε / (Lam * ‖v‖ + 1) := div_pos hε (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ_pos), self_mem_nhdsWithin] with
      y hyB hyCm
    have hy_in_i : y ∈ componentRegion g.G g.Y i := hchart.subGraph_subset hyCm
    have hpy := jump_gradient_on_componentRegion hY hν hφ hJ i hy_in_i
    have hlo := jump_lower_lipschitz_G_on_Y hJ i hpy.1 (g.gradPhiAt_mem_Y i hxi)
    change Lam⁻¹ * dist (gradient φ y) (g.gradPhiAt i hxi) ≤
      dist (g.G (gradient φ y)) (g.G (g.gradPhiAt i hxi)) at hlo
    have hGpy : g.G (gradient φ y) = y := hpy.2
    rw [hGpy, g.G_gradPhiAt i hxi, dist_eq_norm, dist_eq_norm] at hlo
    have hlip : ‖gradient φ y - g.gradPhiAt i hxi‖ ≤ Lam * ‖y - x‖ := by
      have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
    rw [Real.dist_eq]
    dsimp only [u]
    rw [← inner_sub_left]
    have hy_lt : ‖y - x‖ < ε / (Lam * ‖v‖ + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    calc |⟪gradient φ y - g.gradPhiAt i hxi, v⟫|
        ≤ ‖gradient φ y - g.gradPhiAt i hxi‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (Lam * ‖y - x‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ ≤ (Lam * ‖v‖ + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (Lam * ‖v‖ + 1) * (ε / (Lam * ‖v‖ + 1)) :=
          mul_lt_mul_of_pos_left hy_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have htrace_p : ∀ (x : EuclideanSpace ℝ (Fin d)) (hxtc : x ∈ tear g.Ω g.G g.Y ∩ C),
      sideTrace Cplus u x = ⟪g.gradPhiAt j (hchart.tear_inter_cyl_subset hxtc).1.2, v⟫ := by
    intro x hxtc
    have hxj := (hchart.tear_inter_cyl_subset hxtc).1.2
    have hx_clp : x ∈ closure Cplus := ((hfr_p.symm ▸ hxtc).1).1
    have hu_cont : ContinuousOn u Cplus :=
      ((jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ j).mono
        hchart.superGraph_subset).continuousOn.inner continuousOn_const
    refine sideTrace_eq_of_tendsto hCp_open hu_cont hx_clp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ_pos : 0 < ε / (Lam * ‖v‖ + 1) := div_pos hε (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ_pos), self_mem_nhdsWithin] with
      y hyB hyCp
    have hy_in_j : y ∈ componentRegion g.G g.Y j := hchart.superGraph_subset hyCp
    have hpy := jump_gradient_on_componentRegion hY hν hφ hJ j hy_in_j
    have hlo := jump_lower_lipschitz_G_on_Y hJ j hpy.1 (g.gradPhiAt_mem_Y j hxj)
    change Lam⁻¹ * dist (gradient φ y) (g.gradPhiAt j hxj) ≤
      dist (g.G (gradient φ y)) (g.G (g.gradPhiAt j hxj)) at hlo
    have hGpy : g.G (gradient φ y) = y := hpy.2
    rw [hGpy, g.G_gradPhiAt j hxj, dist_eq_norm, dist_eq_norm] at hlo
    have hlip : ‖gradient φ y - g.gradPhiAt j hxj‖ ≤ Lam * ‖y - x‖ := by
      have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
    rw [Real.dist_eq]
    dsimp only [u]
    rw [← inner_sub_left]
    have hy_lt : ‖y - x‖ < ε / (Lam * ‖v‖ + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    calc |⟪gradient φ y - g.gradPhiAt j hxj, v⟫|
        ≤ ‖gradient φ y - g.gradPhiAt j hxj‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (Lam * ‖y - x‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ ≤ (Lam * ‖v‖ + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (Lam * ‖v‖ + 1) * (ε / (Lam * ‖v‖ + 1)) :=
          mul_lt_mul_of_pos_left hy_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Apply Gauss--Green on `Cminus` and `Cplus` to `ψ(x) = χ x • v`.
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => χ x • v
  have hψ_cd : ContDiff ℝ ∞ ψ := χ.contDiff.smul contDiff_const
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
      by_contra hnot
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [ψ, h0])
  have hdiv_ψ : ∀ x, vecDiv ψ x = fderiv ℝ χ x v := fun x =>
    vecDiv_smul_const' (χ.contDiff.differentiable (by simp) x)
  have hgg_m_eq := (hgg_m hwg_m).2.2.2 ψ hψ_cd hψ_supp
  have hgg_p_eq := (hgg_p hwg_p).2.2.2 ψ hψ_cd hψ_supp
  -- First integration by parts on `C`.
  obtain ⟨LΦ, hLΦ⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
  have hibp := integral_lipschitz_mixed_second_deriv ⟨C, hC_open⟩ hLΦ χ v v
  have hΦ_eq_C : ∀ x ∈ C, jumpConvexExt S.Ω ν φ x = φ x := fun x hx =>
    jump_convexExt_eq_on_Ω hY hν hφ hJ (interior_subset (hchart.cyl_subset_interior hx))
  have hgrad_Φ_C : ∀ x ∈ C, gradient (jumpConvexExt S.Ω ν φ) x = gradient φ x := by
    intro x hx
    have hev : jumpConvexExt S.Ω ν φ =ᶠ[𝓝 x] φ :=
      Filter.eventually_of_mem (hC_open.mem_nhds hx) hΦ_eq_C
    simp [gradient, hev.fderiv_eq]
  have hφ_sd : ∫ x, φ x * secondDirDeriv χ v x ∂volume =
      - ∫ x in C, u x * vecDiv ψ x ∂volume := by
    have h1 : ∫ x, jumpConvexExt S.Ω ν φ x * fderiv ℝ (fun y => fderiv ℝ χ y v) x v ∂volume =
        ∫ x, φ x * secondDirDeriv χ v x ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport χ
      · dsimp only
        rw [hΦ_eq_C x (χ.tsupport_subset hx)]
        rfl
      · have h0 : fderiv ℝ (fun y => fderiv ℝ χ y v) x = 0 := by
          refine fderiv_eq_zero_of_notMem_tsupport fun hmem => hx ?_
          have hsub : tsupport (fun y => fderiv ℝ χ y v) ⊆ tsupport χ :=
            closure_minimal (fun y hy => by
              by_contra hnot; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
              (isClosed_tsupport χ)
          exact hsub hmem
        simp [secondDirDeriv, h0]
    have h2 : ∫ x in C, ⟪gradient (jumpConvexExt S.Ω ν φ) x, v⟫ * fderiv ℝ χ x v ∂volume =
        ∫ x in C, u x * vecDiv ψ x ∂volume :=
      setIntegral_congr_fun hC_open.measurableSet fun x hx => by
        dsimp only [u]
        rw [hgrad_Φ_C x hx, hdiv_ψ x]
    change ∫ x in C, ⟪gradient (jumpConvexExt S.Ω ν φ) x, v⟫ * fderiv ℝ χ x v ∂volume =
      - ∫ x, jumpConvexExt S.Ω ν φ x * fderiv ℝ (fun y => fderiv ℝ χ y v) x v ∂volume at hibp
    rw [h2, h1] at hibp
    linarith
  -- Split the volume integrals on `C` into `Cminus ∪ Cplus` (since `volume (tear ∩ C) = 0`).
  have hC_sdiff_eq : C \ tear g.Ω g.G g.Y = Cminus ∪ Cplus := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Cminus, Cplus, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxC, hnt⟩
      have hne : ⟪x - x₀, u₀⟫ ≠ h (projPerp u₀ (x - x₀)) :=
        fun heq => hnt ((hchart.mem_tear_iff x hxC).mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hxC, hlt⟩
      · exact Or.inr ⟨hxC, hgt⟩
    · rintro (⟨hxC, hlt⟩ | ⟨hxC, hgt⟩)
      · exact ⟨hxC, fun hxt => by have := (hchart.mem_tear_iff x hxC).mp hxt; linarith⟩
      · exact ⟨hxC, fun hxt => by have := (hchart.mem_tear_iff x hxC).mp hxt; linarith⟩
  have hdisj_mp : Disjoint Cminus Cplus := by
    rw [Set.disjoint_left]; intro x hm hp; linarith [hm.2, hp.2]
  have hae_C : (C : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] Cminus ∪ Cplus := by
    rw [← hC_sdiff_eq]
    exact (ae_eq_set.mpr ⟨by
      have : C \ (C \ tear g.Ω g.G g.Y) ⊆ tear g.Ω g.G g.Y := fun x hx => by
        by_contra hnt; exact hx.2 ⟨hx.1, hnt⟩
      exact measure_mono_null this (jump_volume_tear_eq_zero hY hν hφ hJ),
      by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]⟩)
  have hC_fin : volume C < ⊤ :=
    (measure_mono (hchart.cyl_subset_interior.trans interior_subset)).trans_lt
      S.isCompact_Ω.measure_lt_top
  have hdiv_memLp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), U ⊆ C →
      MemLp (vecDiv ψ) 2 (volume.restrict U) := fun U hUC => by
    obtain ⟨M, hM⟩ := (continuous_vecDiv (hψ_cd.of_le (by simp))).bounded_above_of_compact_support
      (hasCompactSupport_vecDiv hψ_supp)
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by simp [(measure_mono hUC).trans_lt hC_fin]⟩
    exact MemLp.of_bound (continuous_vecDiv (hψ_cd.of_le (by simp))).aestronglyMeasurable M
      (ae_of_all _ hM)
  have hψ_memLp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), U ⊆ C →
      MemLp ψ 2 (volume.restrict U) := fun U hUC => by
    obtain ⟨M, hM⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_supp
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by simp [(measure_mono hUC).trans_lt hC_fin]⟩
    exact MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable M (ae_of_all _ hM)
  have hint_lhs_m : IntegrableOn (fun x => u x * vecDiv ψ x) Cminus volume :=
    hwg_m.1.integrable_mul (hdiv_memLp Cminus fun _ hx => hx.1)
  have hint_lhs_p : IntegrableOn (fun x => u x * vecDiv ψ x) Cplus volume :=
    hwg_p.1.integrable_mul (hdiv_memLp Cplus fun _ hx => hx.1)
  have hint_vol_m : IntegrableOn (fun x => ⟪gu x, ψ x⟫) Cminus volume :=
    memLp_integrable_inner hwg_m.2.1 (hψ_memLp Cminus fun _ hx => hx.1)
  have hint_vol_p : IntegrableOn (fun x => ⟪gu x, ψ x⟫) Cplus volume :=
    memLp_integrable_inner hwg_p.2.1 (hψ_memLp Cplus fun _ hx => hx.1)
  have hlhs_split : - ∫ x in C, u x * vecDiv ψ x ∂volume =
      (- ∫ x in Cminus, u x * vecDiv ψ x ∂volume) + (- ∫ x in Cplus, u x * vecDiv ψ x ∂volume) := by
    rw [setIntegral_congr_set hae_C, setIntegral_union hdisj_mp hCp_open.measurableSet hint_lhs_m
      hint_lhs_p]
    ring
  have hvol_split :
      (∫ x in Cminus, ⟪gu x, ψ x⟫ ∂volume) + (∫ x in Cplus, ⟪gu x, ψ x⟫ ∂volume) =
      ∫ x in C \ tear g.Ω g.G g.Y,
        χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume := by
    rw [← setIntegral_union hdisj_mp hCp_open.measurableSet hint_vol_m hint_vol_p, ← hC_sdiff_eq]
    have hmeas_sdiff : MeasurableSet (C \ tear g.Ω g.G g.Y) :=
      hC_open.measurableSet.diff (jump_measurable_tear_and_fields hY hν hφ hJ).1
    refine setIntegral_congr_ae hmeas_sdiff ?_
    have hae_H := jump_hessian_bounds_ae hY hν hφ hJ
    have hsub_bulk : C \ tear g.Ω g.G g.Y ⊆ interior S.Ω \ tear g.Ω g.G g.Y :=
      Set.sdiff_subset_sdiff_left hchart.cyl_subset_interior
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_bulk hae_H
    filter_upwards [ae_imp_of_ae_restrict hae_sub] with x hx hxm
    dsimp only [gu, ψ]
    rw [real_inner_smul_right]
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr (hx hxm).1
    rw [← hsym v v]
  -- Combine the two boundary integrals into the single jump integral over `tear ∩ C`.
  have hmeas_tc : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
    (jump_measurable_tear_and_fields hY hν hφ hJ).1.inter hC_open.measurableSet
  have hsurf_combine :
      -(∫ x in frontier Cminus, sideTrace Cminus u x * ⟪ψ x, νm x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
      (∫ x in frontier Cplus, sideTrace Cplus u x * ⟪ψ x, νp x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in tear g.Ω g.G g.Y ∩ C,
        χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hfin_tc : IsFiniteMeasure
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) :=
      ⟨by simp [htear_C_fin]⟩
    have hint_m : IntegrableOn (fun x => sideTrace Cminus u x * ⟪ψ x, νm x⟫)
        (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      have h1 := (hgg_m hwg_m).2.1
      have h1' : MemLp (sideTrace Cminus u) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) :=
        h1.mono_measure (Measure.restrict_mono (hfr_m ▸ Set.inter_subset_left) le_rfl)
      have h2 : MemLp (fun x => ⟪ψ x, νm x⟫) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) := by
        obtain ⟨M, hM⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_supp
        have hνm_meas : AEStronglyMeasurable νm
            ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) :=
          (jump_measurable_tear_and_fields hY hν hφ hJ).2.2.2.aestronglyMeasurable.congr
            (Filter.EventuallyEq.symm hνm_ae)
        refine MemLp.of_bound
          (continuous_inner.comp_aestronglyMeasurable
            (hψ_cd.continuous.aestronglyMeasurable.prodMk hνm_meas)) M ?_
        filter_upwards [hνm_ae, ae_restrict_mem hmeas_tc] with x hνx hxtc
        have hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
          ⟨hxtc.1, (hchart.tear_inter_cyl_subset hxtc).2⟩
        rw [Real.norm_eq_abs, hνx]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [g.norm_tearNormal hreg, mul_one]; exact hM x)
      exact h1'.integrable_mul h2
    have hint_p : IntegrableOn (fun x => sideTrace Cplus u x * ⟪ψ x, νp x⟫)
        (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      have h1 := (hgg_p hwg_p).2.1
      have h1' : MemLp (sideTrace Cplus u) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) :=
        h1.mono_measure (Measure.restrict_mono (hfr_p ▸ Set.inter_subset_left) le_rfl)
      have h2 : MemLp (fun x => ⟪ψ x, νp x⟫) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) := by
        obtain ⟨M, hM⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_supp
        have hνp_meas : AEStronglyMeasurable νp
            ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) :=
          (jump_measurable_tear_and_fields hY hν hφ hJ).2.2.2.neg.aestronglyMeasurable.congr
            (Filter.EventuallyEq.symm hνp_ae)
        refine MemLp.of_bound
          (continuous_inner.comp_aestronglyMeasurable
            (hψ_cd.continuous.aestronglyMeasurable.prodMk hνp_meas)) M ?_
        filter_upwards [hνp_ae, ae_restrict_mem hmeas_tc] with x hνx hxtc
        have hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
          ⟨hxtc.1, (hchart.tear_inter_cyl_subset hxtc).2⟩
        rw [Real.norm_eq_abs, hνx]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [norm_neg, g.norm_tearNormal hreg, mul_one]; exact hM x)
      exact h1'.integrable_mul h2
    have hrm : ∫ x in frontier Cminus, sideTrace Cminus u x * ⟪ψ x, νm x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cminus u x * ⟪ψ x, νm x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [← hfr_m]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
        Set.inter_subset_left fun x hx => ?_
      have hxC : x ∉ C := fun hC => hx.2 ⟨hx.1, hC⟩
      simp [ψ, χ.zero_on_compl hxC]
    have hrp : ∫ x in frontier Cplus, sideTrace Cplus u x * ⟪ψ x, νp x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cplus u x * ⟪ψ x, νp x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [← hfr_p]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
        Set.inter_subset_left fun x hx => ?_
      have hxC : x ∉ C := fun hC => hx.2 ⟨hx.1, hC⟩
      simp [ψ, χ.zero_on_compl hxC]
    have hint_m' : IntegrableOn (fun x => -(sideTrace Cminus u x * ⟪ψ x, νm x⟫))
        (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hint_m.neg
    have hint_p' : IntegrableOn (fun x => -(sideTrace Cplus u x * ⟪ψ x, νp x⟫))
        (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hint_p.neg
    rw [hrm, hrp, sub_eq_add_neg, ← integral_neg, ← integral_neg, ← integral_add hint_m' hint_p']
    refine setIntegral_congr_ae hmeas_tc ?_
    filter_upwards [ae_imp_of_ae_restrict hνm_ae, ae_imp_of_ae_restrict hνp_ae] with
      x hνm' hνp' hxtc
    have hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
      ⟨hxtc.1, (hchart.tear_inter_cyl_subset hxtc).2⟩
    have hzi := (hchart.tear_inter_cyl_subset hxtc).1.1
    have hzj := (hchart.tear_inter_cyl_subset hxtc).1.2
    rw [htrace_m x hxtc, htrace_p x hxtc, hνm' hxtc, hνp' hxtc]
    simp only [ψ, inner_neg_right, real_inner_smul_left]
    have hjg : g.jumpGradPhi x = g.gradPhiAt j hzj - g.gradPhiAt i hzi :=
      g.jumpGradPhi_eq hreg hchart.i_lt_j hzi hzj
    have hdot_j : ⟪g.gradPhiAt j hzj - g.gradPhiAt i hzi, v⟫ =
        ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ := by
      conv_lhs => rw [← hjg, g.jumpGradPhi_eq_norm_smul_tearNormal hreg]
      rw [real_inner_smul_left, real_inner_comm (g.tearNormal x) v]
    rw [inner_sub_left] at hdot_j
    have halg : -(⟪g.gradPhiAt i hzi, v⟫ * (χ x * ⟪v, g.tearNormal x⟫)) +
        -(⟪g.gradPhiAt j hzj, v⟫ * -(χ x * ⟪v, g.tearNormal x⟫)) =
        χ x * (⟪g.gradPhiAt j hzj, v⟫ - ⟪g.gradPhiAt i hzi, v⟫) * ⟪v, g.tearNormal x⟫ := by
      ring
    rw [halg, hdot_j]
    ring
  linarith [hφ_sd, hlhs_split, hgg_m_eq, hgg_p_eq, hvol_split, hsurf_combine]

/-- Part (d.2): Distributional Hessian decomposition `D²_{vv} φ = ⟪v, H v⟫ dx +
‖[∇φ]‖ ⟪v, n⟫² μHE[d-1]|_Σ` on `int Ω` (`appendices/liftedHessians.tex:219-228`). -/
theorem jump_hessian_jump_decomp (hd : 2 ≤ d) (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    let g := jumpTearGeometry hY hν hφ hJ
    ∀ (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior S.Ω, ℝ)),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume =
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro g v
  -- Define `μ_LHS` (`distSecondDerivMeasure`) and candidate `μ_RHS = μ_vol + μ_surf`.
  set μ_LHS : Measure (EuclideanSpace ℝ (Fin d)) :=
    distSecondDerivMeasure (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) v
  have hLHS_spec :=
    distSecondDerivMeasure_spec (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) v
  have hmeas_all := jump_measurable_tear_and_fields hY hν hφ hJ
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) := hmeas_all.1
  have hjunc_meas : MeasurableSet (junctions g.Ω g.G g.Y) := hmeas_all.2.1
  have hbulk_meas : MeasurableSet (interior S.Ω \ tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff htear_meas
  let d_vol : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫
  let d_surf : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
  have hd_vol_meas : Measurable d_vol := by
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun A => Matrix.toEuclideanLin A v
        map_add' := fun A B => by simp [map_add]
        map_smul' := fun c A => by simp [map_smul] }
    exact continuous_inner.measurable.comp
      (measurable_const.prodMk (L.continuous_of_finiteDimensional.measurable.comp
        (measurable_hessianMatrix φ)))
  have hd_surf_meas : Measurable d_surf :=
    (measurable_norm.comp hmeas_all.2.2.1).mul
      ((continuous_inner.measurable.comp (measurable_const.prodMk hmeas_all.2.2.2)).pow_const 2)
  have hd_vol_nn : ∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y), 0 ≤ d_vol x := by
    filter_upwards [jump_hessian_bounds_ae hY hν hφ hJ] with x hx
    have hpsd : (hessianMatrix φ x - lam • 1).PosSemidef := Matrix.le_iff.mp hx.2.1
    have hnn := hpsd.dotProduct_mulVec_nonneg v.ofLp
    have hdot1 : v.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ v.ofLp) = d_vol x := by
      dsimp only [d_vol]
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
    have hdot2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by simp [sq]
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot1, hdot2] at hnn
    have hlam_pos := hJ.lam_pos
    nlinarith [sq_nonneg ‖v‖]
  have hd_surf_nn : ∀ x, 0 ≤ d_surf x := fun x =>
    mul_nonneg (norm_nonneg _) (sq_nonneg _)
  set μ_vol : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)).withDensity
      (fun x => ENNReal.ofReal (d_vol x))
  set μ_surf : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)).withDensity
      (fun x => ENNReal.ofReal (d_surf x))
  set μ_RHS : Measure (EuclideanSpace ℝ (Fin d)) := μ_vol + μ_surf
  -- Bound `μ_vol univ < ⊤`.
  have hμ_vol_fin : μ_vol Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hLam_nn : 0 ≤ Lam := (hJ.lam_pos.trans_le hJ.lam_le_Lam).le
    have hle : ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y, ENNReal.ofReal (d_vol x) ∂volume ≤
        ∫⁻ _ in interior S.Ω \ tear g.Ω g.G g.Y, ENNReal.ofReal (Lam * ‖v‖ ^ 2) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [jump_hessian_bounds_ae hY hν hφ hJ] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hpsd : (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - hessianMatrix φ x).PosSemidef :=
        Matrix.le_iff.mp hx.2.2
      have hnn := hpsd.dotProduct_mulVec_nonneg v.ofLp
      have hdot1 : v.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ v.ofLp) = d_vol x := by
        dsimp only [d_vol]
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
      have hdot2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ => by simp [sq]
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot1, hdot2] at hnn
      linarith
    calc ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y, ENNReal.ofReal (d_vol x) ∂volume
        ≤ ENNReal.ofReal (Lam * ‖v‖ ^ 2) * volume (interior S.Ω \ tear g.Ω g.G g.Y) :=
            hle.trans_eq (setLIntegral_const _ _)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((measure_mono (Set.sdiff_subset.trans interior_subset)).trans_lt
              S.isCompact_Ω.measure_lt_top)
  -- Uniform bound on `d_surf`.
  obtain ⟨RY, hRY⟩ := (jump_isCompact_support_ν hJ).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  have hd_surf_le : ∀ x, d_surf x ≤ 2 * max RY 0 * ‖v‖ ^ 2 := fun x => by
    dsimp only [d_surf]
    by_cases hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
    · have h1 : ‖g.tearNormal x‖ = 1 := g.norm_tearNormal hx
      have h2 : ⟪v, g.tearNormal x⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs]
        have hcs : |⟪v, g.tearNormal x⟫| ≤ ‖v‖ := by
          simpa [h1] using abs_real_inner_le_norm v (g.tearNormal x)
        exact sq_le_sq' (by linarith [abs_nonneg ⟪v, g.tearNormal x⟫, norm_nonneg v]) hcs
      have h3 : ‖g.jumpGradPhi x‖ ≤ 2 * max RY 0 := by
        have h2c := g.two_closures_of_mem_tear x hx.1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2c)
        have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
        have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
        have hnorm_Y : ∀ (l : Fin k) (hl : x ∈ closure (componentRegion g.G g.Y l)),
            ‖g.gradPhiAt l hl‖ ≤ max RY 0 := fun l hl => by
          have hp_supp : g.gradPhiAt l hl ∈ ν.support := by
            rw [hJ.supp_eq]; exact Set.mem_iUnion.mpr ⟨l, g.gradPhiAt_mem_Y l hl⟩
          have := Metric.mem_closedBall.mp (hRY hp_supp)
          rw [dist_zero_right] at this
          exact this.trans (le_max_left _ _)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [g.jumpGradPhi_eq hx hlt ha' hb']
          exact (norm_sub_le _ _).trans (by linarith [hnorm_Y a ha', hnorm_Y b hb'])
        · rw [g.jumpGradPhi_eq hx hgt hb' ha']
          exact (norm_sub_le _ _).trans (by linarith [hnorm_Y a ha', hnorm_Y b hb'])
      exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
    · have h0 : g.jumpGradPhi x = 0 := by simp [TearGeometry.jumpGradPhi, hx]
      rw [h0, norm_zero, zero_mul]
      positivity
  -- Helper: evaluate `∫ x, χ x ∂μ_RHS` whenever `μ_surf (tsupport χ) < ⊤`.
  have hint_RHS_eq : ∀ (χ : 𝓓(Opens.interior S.Ω, ℝ)),
      μ_surf (tsupport χ) < ⊤ →
      ∫ x, χ x ∂μ_RHS =
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y, χ x * d_vol x ∂volume) +
        (∫ x in tear g.Ω g.G g.Y, χ x * d_surf x
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
    intro χ hsurf_fin
    obtain ⟨Mχ, hMχ⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
    have hMχ_nn : 0 ≤ Mχ := (norm_nonneg (χ 0)).trans (hMχ 0)
    have hχ_int_vol : Integrable χ μ_vol := by
      have : IsFiniteMeasure μ_vol := ⟨hμ_vol_fin⟩
      exact (MemLp.of_bound χ.continuous.aestronglyMeasurable Mχ (ae_of_all _ hMχ)).integrable
        one_le_two
    have hχ_int_surf : Integrable χ μ_surf := by
      have h1 : IntegrableOn χ (tsupport χ) μ_surf := by
        have : IsFiniteMeasure (μ_surf.restrict (tsupport χ)) := ⟨by simp [hsurf_fin]⟩
        exact (MemLp.of_bound χ.continuous.aestronglyMeasurable Mχ (ae_of_all _ hMχ)).integrable
          one_le_two
      have h2 : (tsupport χ).indicator χ = χ := by
        ext x; by_cases hx : x ∈ tsupport χ
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      rw [← h2]
      exact (integrable_indicator_iff (isClosed_tsupport χ).measurableSet).mpr h1
    rw [integral_add_measure hχ_int_vol hχ_int_surf]
    have hvol_eval : ∫ x, χ x ∂μ_vol =
        ∫ x in interior S.Ω \ tear g.Ω g.G g.Y, χ x * d_vol x ∂volume := by
      dsimp only [μ_vol]
      rw [integral_withDensity_eq_integral_toReal_smul hd_vol_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_ae hbulk_meas ?_
      filter_upwards [ae_imp_of_ae_restrict hd_vol_nn] with x hx hxm
      rw [ENNReal.toReal_ofReal (hx hxm), smul_eq_mul, mul_comm]
    have hsurf_eval : ∫ x, χ x ∂μ_surf =
        ∫ x in tear g.Ω g.G g.Y, χ x * d_surf x
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [μ_surf]
      rw [integral_withDensity_eq_integral_toReal_smul hd_surf_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_ae htear_meas ?_
      filter_upwards with x _
      rw [ENNReal.toReal_ofReal (hd_surf_nn x), smul_eq_mul, mul_comm]
    rw [hvol_eval, hsurf_eval]
  -- Open regular set `U_reg := interior S.Ω \ junctions`.
  set U_reg : Set (EuclideanSpace ℝ (Fin d)) := interior S.Ω \ junctions g.Ω g.G g.Y
  have hU_reg_open : IsOpen U_reg := by
    have htriple_closed : IsClosed
        { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card } := by
      let Triples : Finset (Fin k × Fin k × Fin k) :=
        Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
      have heq : { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card } =
          ⋃ t ∈ Triples, (closure (componentRegion g.G g.Y t.1) ∩
            closure (componentRegion g.G g.Y t.2.1) ∩ closure (componentRegion g.G g.Y t.2.2)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Triples, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hcard
          obtain ⟨i, hi, j, hj, hij⟩ :=
            Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) hcard)
          have her : 0 < ((activeClosures g.G g.Y x).erase i |>.erase j).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
              Finset.card_erase_of_mem hi]
            omega
          obtain ⟨l, hl_er⟩ := Finset.card_pos.mp her
          have hlj : l ≠ j := (Finset.mem_erase.mp hl_er).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).1
          have hl : l ∈ activeClosures g.G g.Y x :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).2
          exact ⟨(i, j, l), ⟨hij, hlj.symm, hli.symm⟩,
            ⟨by simpa [activeClosures] using hi, by simpa [activeClosures] using hj⟩,
            by simpa [activeClosures] using hl⟩
        · rintro ⟨⟨i, j, l⟩, ⟨hij, hjl, hil⟩, ⟨hxi, hxj⟩, hxl⟩
          have hsub : ({i, j, l} : Finset (Fin k)) ⊆ activeClosures g.G g.Y x := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simpa [activeClosures]
          have hcard3 : ({i, j, l} : Finset (Fin k)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
              Finset.card_insert_of_notMem (by simp [hjl]), Finset.card_singleton]
          exact hcard3 ▸ Finset.card_le_card hsub
      rw [heq]
      exact Triples.finite_toSet.isClosed_biUnion fun _ _ =>
        (isClosed_closure.inter isClosed_closure).inter isClosed_closure
    have heq : U_reg = interior S.Ω ∩
        { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card }ᶜ := by
      ext x
      simp only [U_reg, junctions, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_int, hnj⟩
        refine ⟨hx_int, fun h3 => hnj ⟨?_, h3⟩⟩
        have h2 : 2 ≤ (activeClosures g.G g.Y x).card := by omega
        exact (jump_mem_tear_iff_two_closures hY hν hφ hJ hx_int).mpr h2
      · rintro ⟨hx_int, hn3⟩
        exact ⟨hx_int, fun hj => hn3 hj.2⟩
    rw [heq]
    exact isOpen_interior.inter htriple_closed.isOpen_compl
  -- Step 1: Every point `x ∈ U_reg` has an open neighborhood `W ⊆ U_reg` where `μ_RHS W < ⊤` and
  -- `∫ χ dμ_LHS = ∫ χ dμ_RHS` for all `χ ∈ 𝓓(W, ℝ)`.
  have hlocal : ∀ x ∈ U_reg, ∃ (W : Set (EuclideanSpace ℝ (Fin d))) (hW : IsOpen W),
      x ∈ W ∧ W ⊆ U_reg ∧ μ_surf W < ⊤ ∧
      ∀ χ : 𝓓(⟨W, hW⟩, ℝ), ∫ y, χ y ∂μ_LHS = ∫ y, χ y ∂μ_RHS := by
    intro x ⟨hx_int, hx_nj⟩
    by_cases hxt : x ∈ tear g.Ω g.G g.Y
    · -- Regular tear point: use local `C^{1,1}` chart cylinder `C`.
      obtain ⟨i, j, r, s₀, h, Lh, hchart⟩ := jump_local_C11_chart hY hν hφ hJ x ⟨hxt, hx_nj⟩
      set C := graphCylinder x (g.tearNormal x) r s₀
      have hC_open : IsOpen C := isOpen_graphCylinder x (g.tearNormal x) r s₀
      have hxC : x ∈ C := by
        simp [C, graphCylinder, projPerp, hchart.r_pos, hchart.s₀_pos]
      have hC_sub_reg : C ⊆ U_reg := fun y hy =>
        ⟨hchart.cyl_subset_interior hy, fun hj => (hchart.tear_inter_cyl_subset ⟨hj.1, hy⟩).2 hj⟩
      obtain ⟨htear_C_fin, hchart_eq⟩ := jump_chart_hessian_eq hd hY hν hφ hJ ⟨hxt, hx_nj⟩ hchart v
      have hsurf_C_fin : μ_surf C < ⊤ := by
        rw [withDensity_apply _ hC_open.measurableSet,
          Measure.restrict_restrict hC_open.measurableSet, Set.inter_comm]
        have hle : ∫⁻ y in tear g.Ω g.G g.Y ∩ C, ENNReal.ofReal (d_surf y)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
            ∫⁻ _ in tear g.Ω g.G g.Y ∩ C, ENNReal.ofReal (2 * max RY 0 * ‖v‖ ^ 2)
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hd_surf_le y)
        calc ∫⁻ y in tear g.Ω g.G g.Y ∩ C, ENNReal.ofReal (d_surf y)
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            ≤ ENNReal.ofReal (2 * max RY 0 * ‖v‖ ^ 2) *
                (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ C) :=
                hle.trans_eq (setLIntegral_const _ _)
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htear_C_fin
      refine ⟨C, hC_open, hxC, hC_sub_reg, hsurf_C_fin, fun χ => ?_⟩
      let χ' : 𝓓(Opens.interior S.Ω, ℝ) :=
        { toFun := χ
          contDiff' := χ.contDiff
          hasCompactSupport' := χ.hasCompactSupport
          tsupport_subset' := χ.tsupport_subset.trans hchart.cyl_subset_interior }
      have hsurf_χ : μ_surf (tsupport χ') < ⊤ :=
        (measure_mono χ.tsupport_subset).trans_lt hsurf_C_fin
      rw [show (∫ y, χ y ∂μ_LHS) = ∫ y, χ' y ∂μ_LHS from rfl, hLHS_spec.2.2 χ',
        show (∫ y, χ y ∂μ_RHS) = ∫ y, χ' y ∂μ_RHS from rfl, hint_RHS_eq χ' hsurf_χ]
      have h1 : ∫ y, φ y * secondDirDeriv χ' v y ∂volume =
          (∫ y in C \ tear g.Ω g.G g.Y, χ y * d_vol y ∂volume) +
          (∫ y in tear g.Ω g.G g.Y ∩ C, χ y * d_surf y
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
        change ∫ y, φ y * secondDirDeriv χ v y ∂volume = _
        simpa only [d_vol, d_surf, mul_assoc] using hchart_eq χ
      have hvol_ext : ∫ y in C \ tear g.Ω g.G g.Y, χ y * d_vol y ∂volume =
          ∫ y in interior S.Ω \ tear g.Ω g.G g.Y, χ' y * d_vol y ∂volume :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbulk_meas
          (Set.sdiff_subset_sdiff_left hchart.cyl_subset_interior) fun y hy => by
            have hyC : y ∉ C := fun hC => hy.2 ⟨hC, hy.1.2⟩
            simp [χ.zero_on_compl hyC]).symm
      have hsurf_ext : ∫ y in tear g.Ω g.G g.Y ∩ C, χ y * d_surf y
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
          ∫ y in tear g.Ω g.G g.Y, χ' y * d_surf y
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero htear_meas Set.inter_subset_left
          fun y hy => by
            have hyC : y ∉ C := fun hC => hy.2 ⟨hy.1, hC⟩
            simp [χ.zero_on_compl hyC]).symm
      rw [h1, hvol_ext, hsurf_ext]
    · -- Bulk point: `x ∈ Ω_l` for some `l`.
      have hunion : x ∈ ⋃ l, componentRegion g.G g.Y l := by
        by_contra hnot; exact hxt ⟨hx_int, hnot⟩
      obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hunion
      set Ωl := componentRegion g.G g.Y l
      have hΩl_open : IsOpen Ωl := jump_isOpen_componentRegion hY hν hφ hJ l
      have hΩl_int : Ωl ⊆ interior S.Ω := jump_componentRegion_subset_interior hY hν hφ hJ l
      have hΩl_disj : Disjoint Ωl (tear g.Ω g.G g.Y) := by
        rw [Set.disjoint_left]; intro y hyl hyt; exact hyt.2 (Set.mem_iUnion.mpr ⟨l, hyl⟩)
      have hΩl_reg : Ωl ⊆ U_reg := fun y hy =>
        ⟨hΩl_int hy, fun hj => Set.disjoint_left.mp hΩl_disj hy hj.1⟩
      have hsurf_Ωl_zero : μ_surf Ωl = 0 := by
        rw [withDensity_apply _ hΩl_open.measurableSet,
          Measure.restrict_restrict hΩl_open.measurableSet, hΩl_disj.inter_eq,
          Measure.restrict_empty, lintegral_zero_measure]
      refine ⟨Ωl, hΩl_open, hxl, hΩl_reg,
        by rw [hsurf_Ωl_zero]; exact ENNReal.zero_lt_top, fun χ => ?_⟩
      let χ' : 𝓓(Opens.interior S.Ω, ℝ) :=
        { toFun := χ
          contDiff' := χ.contDiff
          hasCompactSupport' := χ.hasCompactSupport
          tsupport_subset' := χ.tsupport_subset.trans hΩl_int }
      have hsub_Ωl : tsupport χ' ⊆ Ωl := χ.tsupport_subset
      have hsurf_χ : μ_surf (tsupport χ') < ⊤ :=
        (measure_mono hsub_Ωl).trans_lt (by rw [hsurf_Ωl_zero]; exact ENNReal.zero_lt_top)
      rw [show (∫ y, χ y ∂μ_LHS) = ∫ y, χ' y ∂μ_LHS from rfl, hLHS_spec.2.2 χ',
        show (∫ y, χ y ∂μ_RHS) = ∫ y, χ' y ∂μ_RHS from rfl, hint_RHS_eq χ' hsurf_χ]
      have h3d : ∫ y, φ y * secondDirDeriv χ v y ∂volume =
          ∫ y in Ωl, χ y * d_vol y ∂volume :=
        (ext_lipschitz_grad_distHessian ⟨Ωl, hΩl_open⟩
          (jump_contDiffOn_componentRegion hY hν hφ hJ l)
          (jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ l)).2 v χ
      have hvol_ext : ∫ y in Ωl, χ y * d_vol y ∂volume =
          ∫ y in interior S.Ω \ tear g.Ω g.G g.Y, χ' y * d_vol y ∂volume :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbulk_meas
          (fun y hy => ⟨hΩl_int hy, fun ht => Set.disjoint_left.mp hΩl_disj hy ht⟩) fun y hy => by
            simp [χ.zero_on_compl hy.2]).symm
      have hsurf_zero : ∫ y in tear g.Ω g.G g.Y, χ' y * d_surf y
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have hy_not : y ∉ Ωl := fun hyl => Set.disjoint_left.mp hΩl_disj hyl hy
        simp [χ', χ.zero_on_compl hy_not]
      rw [show (∫ y, φ y * secondDirDeriv χ' v y ∂volume) =
          ∫ y, φ y * secondDirDeriv χ v y ∂volume from rfl, h3d, hvol_ext, hsurf_zero, add_zero]
  -- Step 2: Patch onto every compact `K ⊆ U_reg` and every test function `χ ∈ 𝓓(U_reg, ℝ)`.
  have hRHS_compact_fin : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U_reg →
      μ_RHS K < ⊤ := by
    intro K hK hKU
    choose W hW_open hxW hW_sub hW_fin _ using hlocal
    have hcov : K ⊆ ⋃ x : { y // y ∈ K }, W x.1 (hKU x.2) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW y (hKU hy)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : { y // y ∈ K } => W x.1 (hKU x.2))
      (fun x => hW_open x.1 (hKU x.2)) hcov
    have hsurf_K : μ_surf K < ⊤ := by
      calc μ_surf K ≤ μ_surf (⋃ x ∈ t, W x.1 (hKU x.2)) := measure_mono ht
        _ ≤ ∑ x ∈ t, μ_surf (W x.1 (hKU x.2)) := measure_biUnion_finset_le _ _
        _ < ⊤ := ENNReal.sum_lt_top.mpr fun x _ => hW_fin x.1 (hKU x.2)
    have hvol_K : μ_vol K < ⊤ := (measure_mono (Set.subset_univ K)).trans_lt hμ_vol_fin
    exact ENNReal.add_lt_top.mpr ⟨hvol_K, hsurf_K⟩
  have hU_reg_eq : ∀ χ : 𝓓(⟨U_reg, hU_reg_open⟩, ℝ),
      ∫ y, χ y ∂μ_LHS = ∫ y, χ y ∂μ_RHS := by
    intro χ
    set K := tsupport χ
    have hK_comp : IsCompact K := χ.hasCompactSupport
    have hKU : K ⊆ U_reg := χ.tsupport_subset
    choose W hW_open hxW hW_sub hW_fin hW_eq using hlocal
    have hcov : K ⊆ ⋃ x : { y // y ∈ K }, W x.1 (hKU x.2) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW y (hKU hy)⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : { y // y ∈ K } => W x.1 (hKU x.2))
      (fun x => hW_open x.1 (hKU x.2)) hcov
    obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) hK_comp.isClosed
      (fun a : t => W a.1.1 (hKU a.1.2)) (fun a => hW_open a.1.1 (hKU a.1.2))
      (by simpa [Set.iUnion_subtype] using ht)
    let χ_a : t → 𝓓(⟨U_reg, hU_reg_open⟩, ℝ) := fun a =>
      { toFun := fun y => ρ a y * χ y
        contDiff' := ((ρ a).contMDiff.contDiff).mul χ.contDiff
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
        tsupport_subset' := (closure_minimal (fun y hy => by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))
          hK_comp.isClosed).trans hKU }
    have hχ_sum : ∀ y, χ y = ∑ a : t, χ_a a y := fun y => by
      by_cases hyK : y ∈ K
      · have hsum1 : ∑ a : t, ρ a y = 1 := by
          have := ρ.sum_eq_one hyK
          simpa [finsum_eq_sum_of_fintype] using this
        change χ y = ∑ a : t, ρ a y * χ y
        rw [← Finset.sum_mul, hsum1, one_mul]
      · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hyK
        change χ y = ∑ a : t, ρ a y * χ y
        simp [h0]
    have hpiece_eq : ∀ a : t, ∫ y, χ_a a y ∂μ_LHS = ∫ y, χ_a a y ∂μ_RHS := fun a => by
      have htsupp_a : tsupport (χ_a a) ⊆ W a.1.1 (hKU a.1.2) := by
        refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport (ρ a))).trans (hρ_sub a)
        by_contra hnot
        have h0 : ρ a y = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hy (by change ρ a y * χ y = 0; simp [h0])
      let χW : 𝓓(⟨W a.1.1 (hKU a.1.2), hW_open a.1.1 (hKU a.1.2)⟩, ℝ) :=
        { toFun := χ_a a
          contDiff' := (χ_a a).contDiff
          hasCompactSupport' := (χ_a a).hasCompactSupport
          tsupport_subset' := htsupp_a }
      exact hW_eq a.1.1 (hKU a.1.2) χW
    have hint_μ : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        μ K < ⊤ → ∀ a : t, Integrable (χ_a a) μ := fun μ hμK a => by
      obtain ⟨M, hM⟩ :=
        (χ_a a).continuous.bounded_above_of_compact_support (χ_a a).hasCompactSupport
      have hsub : tsupport (χ_a a) ⊆ K :=
        closure_minimal (fun y hy => by
          by_contra hnot
          exact hy (by change ρ a y * χ y = 0; simp [image_eq_zero_of_notMem_tsupport hnot]))
          hK_comp.isClosed
      have h1 : IntegrableOn (χ_a a) K μ := by
        have : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hμK]⟩
        exact (MemLp.of_bound (χ_a a).continuous.aestronglyMeasurable M (ae_of_all _ hM)).integrable
          one_le_two
      have hind : K.indicator (χ_a a) = χ_a a := by
        ext y; by_cases hy : y ∈ K
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy,
            image_eq_zero_of_notMem_tsupport (fun hm => hy (hsub hm))]
      rw [← hind]
      exact (integrable_indicator_iff hK_comp.measurableSet).mpr h1
    have hLHS_K : μ_LHS K < ⊤ := hLHS_spec.2.1 K hK_comp (hKU.trans Set.sdiff_subset)
    have hRHS_K : μ_RHS K < ⊤ := hRHS_compact_fin K hK_comp hKU
    calc ∫ y, χ y ∂μ_LHS
        = ∫ y, ∑ a : t, χ_a a y ∂μ_LHS := by simp_rw [hχ_sum]
      _ = ∑ a : t, ∫ y, χ_a a y ∂μ_LHS := integral_finsetSum _ fun a _ => hint_μ μ_LHS hLHS_K a
      _ = ∑ a : t, ∫ y, χ_a a y ∂μ_RHS := Finset.sum_congr rfl fun a _ => hpiece_eq a
      _ = ∫ y, ∑ a : t, χ_a a y ∂μ_RHS :=
          (integral_finsetSum _ fun a _ => hint_μ μ_RHS hRHS_K a).symm
      _ = ∫ y, χ y ∂μ_RHS := by simp_rw [← hχ_sum]
  -- Step 3: Equality on every compact `K ⊆ U_reg` via smooth bump approximation `g_n ↓ 1_K`.
  have hcompact_eq : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U_reg →
      μ_LHS K = μ_RHS K := by
    intro K hK hKU
    obtain ⟨δ₁, hδ₁_pos, hKδ₁⟩ := hK.exists_isCompact_cthickening
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hK.exists_cthickening_subset_open hU_reg_open hKU
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hδ_sub : Metric.cthickening δ K ⊆ U_reg :=
      (Metric.cthickening_mono (min_le_right δ₁ δ₂) K).trans hδ₂_sub
    have hKδ_comp : IsCompact (Metric.cthickening δ K) :=
      hKδ₁.of_isClosed_subset Metric.isClosed_cthickening
        (Metric.cthickening_mono (min_le_left δ₁ δ₂) K)
    obtain ⟨u, _, u_pos, u_lim⟩ := exists_seq_strictAnti_tendsto' hδ_pos
    have hex : ∀ n : ℕ, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Function.support f = Metric.thickening (u n) K ∧ ContDiff ℝ ∞ f ∧
        Set.range f ⊆ Set.Icc (0 : ℝ) 1 ∧ ∀ x ∈ K, f x = 1 := fun n => by
      obtain ⟨f, hf_sm, hf_rng, hf_supp, hf_eq1⟩ :=
        exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening (u_pos n).1 K)
      exact ⟨f, hf_supp, hf_sm.contDiff, hf_rng, fun x hx => (hf_eq1 x).1 hx⟩
    choose f f_supp f_diff f_range f_eq1 using hex
    have hf_tsupp : ∀ n, tsupport (f n) ⊆ Metric.cthickening δ K := fun n => by
      refine closure_minimal ?_ Metric.isClosed_cthickening
      rw [f_supp n]
      exact Metric.thickening_subset_cthickening_of_le (u_pos n).2.le K
    have htend_μ : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        μ (Metric.cthickening δ K) < ⊤ →
        Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ K).toReal) := fun μ hμ_fin => by
      have hK_int : ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ K).toReal := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      rw [← hK_int]
      refine tendsto_integral_of_dominated_convergence
        ((Metric.cthickening δ K).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
      · intro n; exact (f_diff n).continuous.aestronglyMeasurable
      · exact (integrable_indicator_iff hKδ_comp.measurableSet).mpr
          (integrableOn_const (hs := hμ_fin.ne))
      · intro n
        filter_upwards with x
        by_cases hx : x ∈ Metric.cthickening δ K
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
            abs_of_nonneg (f_range n (Set.mem_range_self x)).1]
          exact (f_range n (Set.mem_range_self x)).2
        · have h0 : f n x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hf_tsupp n hm)
          rw [Set.indicator_of_notMem hx, h0, norm_zero]
      · filter_upwards with x
        by_cases hxK : x ∈ K
        · simp only [Set.indicator_of_mem hxK]
          have h1 : ∀ n, f n x = 1 := fun n => f_eq1 n x hxK
          simp_rw [h1]; exact tendsto_const_nhds
        · simp only [Set.indicator_of_notMem hxK]
          apply tendsto_const_nhds.congr'
          obtain ⟨ε, hε_pos, hε⟩ : ∃ ε, 0 < ε ∧ x ∉ Metric.thickening ε K := by
            rw [← hK.isClosed.closure_eq, Metric.closure_eq_iInter_thickening K] at hxK
            simpa using hxK
          filter_upwards [(tendsto_order.1 u_lim).2 ε hε_pos] with n hn
          rw [eq_comm, ← Function.notMem_support, f_supp n]
          contrapose hε
          exact Metric.thickening_mono hn.le K hε
    have hLHS_Kδ : μ_LHS (Metric.cthickening δ K) < ⊤ :=
      hLHS_spec.2.1 _ hKδ_comp (hδ_sub.trans Set.sdiff_subset)
    have hRHS_Kδ : μ_RHS (Metric.cthickening δ K) < ⊤ := hRHS_compact_fin _ hKδ_comp hδ_sub
    have hseq_eq : ∀ n, ∫ x, f n x ∂μ_LHS = ∫ x, f n x ∂μ_RHS := fun n => by
      let χn : 𝓓(⟨U_reg, hU_reg_open⟩, ℝ) :=
        { toFun := f n
          contDiff' := f_diff n
          hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hKδ_comp
            (subset_closure.trans (hf_tsupp n))
          tsupport_subset' := (hf_tsupp n).trans hδ_sub }
      exact hU_reg_eq χn
    have htoReal : (μ_LHS K).toReal = (μ_RHS K).toReal :=
      tendsto_nhds_unique (htend_μ μ_LHS hLHS_Kδ)
        ((htend_μ μ_RHS hRHS_Kδ).congr fun n => (hseq_eq n).symm)
    have hLHS_K : μ_LHS K ≠ ⊤ := (hLHS_spec.2.1 K hK (hKU.trans Set.sdiff_subset)).ne
    have hRHS_K : μ_RHS K ≠ ⊤ := (hRHS_compact_fin K hK hKU).ne
    exact (ENNReal.toReal_eq_toReal_iff' hLHS_K hRHS_K).mp htoReal
  -- Step 4: Upgrade equality on compacts of `U_reg` to all measurable subsets of `U_reg`, then to
  -- all of `ℝ^d` using `EXT-GMT-3` on `junctions`.
  have hrestrict_K_eq : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d)), IsCompact K₀ → K₀ ⊆ U_reg →
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E → μ_LHS (E ∩ K₀) = μ_RHS (E ∩ K₀) := by
    intro K₀ hK₀ hK₀U E hE
    have : IsFiniteMeasure (μ_LHS.restrict K₀) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact hLHS_spec.2.1 K₀ hK₀ (hK₀U.trans Set.sdiff_subset)⟩
    have : IsFiniteMeasure (μ_RHS.restrict K₀) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact hRHS_compact_fin K₀ hK₀ hK₀U⟩
    have h1 := hE.measure_eq_iSup_isCompact_of_ne_top (μ := μ_LHS.restrict K₀)
      (measure_ne_top _ E)
    have h2 := hE.measure_eq_iSup_isCompact_of_ne_top (μ := μ_RHS.restrict K₀)
      (measure_ne_top _ E)
    rw [Measure.restrict_apply hE] at h1 h2
    rw [h1, h2]
    refine iSup_congr fun K => iSup_congr fun _ => iSup_congr fun hK => ?_
    rw [Measure.restrict_apply hK.measurableSet, Measure.restrict_apply hK.measurableSet]
    exact hcompact_eq (K ∩ K₀) (hK.inter hK₀) (Set.inter_subset_right.trans hK₀U)
  have hU_reg_compl_ne : U_regᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hne_0 : ∃ y : EuclideanSpace ℝ (Fin d), R + 1 < ‖y‖ := by
      have : NeZero d := ⟨by omega⟩
      let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single (0 : Fin d) (1 : ℝ))
      have he₀ : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e₀, Pi.single_apply]
      refine ⟨(max R 0 + 2) • e₀, ?_⟩
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith [le_max_left R 0]
    obtain ⟨y, hy⟩ := hne_0
    refine ⟨y, fun hyU => ?_⟩
    have hyΩ : y ∈ S.Ω := interior_subset hyU.1
    have hle : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyΩ
    linarith
  let K_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    { x | ‖x‖ ≤ (n : ℝ) ∧ (1 : ℝ) / (n + 1 : ℝ) ≤ Metric.infDist x U_regᶜ }
  have hK_seq_sub : ∀ n, K_seq n ⊆ U_reg := fun n x hx => by
    by_contra hnot
    have h0 : Metric.infDist x U_regᶜ = 0 := Metric.infDist_zero_of_mem hnot
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith [hx.2]
  have hK_seq_comp : ∀ n, IsCompact (K_seq n) := fun n => by
    have hcl : IsClosed (K_seq n) :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt U_regᶜ))
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) n).of_isClosed_subset hcl
      fun x hx => ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hK_seq_mono : Monotone K_seq := fun m n hmn x hx => by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    refine ⟨hx.1.trans hmn', (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith)).trans hx.2⟩
  have hK_seq_union : ⋃ n, K_seq n = U_reg := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact hK_seq_sub n hn
    · intro hx
      have hpos : 0 < Metric.infDist x U_regᶜ :=
        (hU_reg_open.isClosed_compl.notMem_iff_infDist_pos hU_reg_compl_ne).mp (not_not.mpr hx)
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Metric.infDist x U_regᶜ)⁻¹
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · exact hn₁.le.trans (Nat.cast_le.mpr (le_max_left _ _))
      · have h2 : (Metric.infDist x U_regᶜ)⁻¹ < ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
          have : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
          linarith
        rw [one_div]
        exact (inv_le_comm₀ (by positivity) hpos).mpr h2.le
  have hmeas_U_reg_eq : ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
      μ_LHS (E ∩ U_reg) = μ_RHS (E ∩ U_reg) := by
    intro E hE
    have hsplit : E ∩ U_reg = ⋃ n, (E ∩ K_seq n) := by
      rw [← Set.inter_iUnion, hK_seq_union]
    rw [hsplit, (Monotone.measure_iUnion (fun m n hmn => Set.inter_subset_inter_right E
      (hK_seq_mono hmn))), (Monotone.measure_iUnion (fun m n hmn => Set.inter_subset_inter_right E
      (hK_seq_mono hmn)))]
    exact iSup_congr fun n => hrestrict_K_eq (K_seq n) (hK_seq_comp n) (hK_seq_sub n) E hE
  -- Both measures vanish on `junctions` and on `(interior S.Ω)ᶜ`.
  have hjunc_H_zero : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (junctions g.Ω g.G g.Y) = 0 := by
    have hlt : d - 2 < d - 1 := by omega
    have hsub : junctions g.Ω g.G g.Y ⊆
        { x ∈ S.Ω | 3 ≤ (activeClosures g.G g.Y x).card } :=
      fun _ hx => ⟨interior_subset hx.1.1, hx.2⟩
    have hfin := (measure_mono hsub).trans_lt (jump_hausdorff_three_closures_lt_top hd hY hν hφ hJ)
    rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hlt
      (junctions g.Ω g.G g.Y) with h0 | htop
    · exact h0
    · exact absurd htop hfin.ne
  have hLHS_junc_zero : μ_LHS (junctions g.Ω g.G g.Y) = 0 :=
    ext_convex_distSecondDeriv_null_of_hausdorff_zero (Opens.interior S.Ω)
      (hφ.convexOn_interior hY hν) v hjunc_meas (fun _ hx => hx.1.1) hjunc_H_zero
  have hRHS_junc_zero : μ_RHS (junctions g.Ω g.G g.Y) = 0 := by
    have hvol0 : μ_vol (junctions g.Ω g.G g.Y) = 0 := by
      rw [withDensity_apply _ hjunc_meas, Measure.restrict_restrict hjunc_meas]
      have hemp : junctions g.Ω g.G g.Y ∩ (interior S.Ω \ tear g.Ω g.G g.Y) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false,
          not_and]; intro hj _ hnt; exact hnt hj.1
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    have hsurf0 : μ_surf (junctions g.Ω g.G g.Y) = 0 := by
      rw [withDensity_apply _ hjunc_meas, Measure.restrict_restrict hjunc_meas]
      have h0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (junctions g.Ω g.G g.Y ∩ tear g.Ω g.G g.Y) = 0 :=
        measure_mono_null Set.inter_subset_left hjunc_H_zero
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    simp [μ_RHS, hvol0, hsurf0]
  have hRHS_compl_zero : μ_RHS (interior S.Ω)ᶜ = 0 := by
    have hvol0 : μ_vol (interior S.Ω)ᶜ = 0 := by
      rw [withDensity_apply _ isOpen_interior.measurableSet.compl,
        Measure.restrict_restrict isOpen_interior.measurableSet.compl]
      have hemp : (interior S.Ω)ᶜ ∩ (interior S.Ω \ tear g.Ω g.G g.Y) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hni hx _; exact hni hx
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    have hsurf0 : μ_surf (interior S.Ω)ᶜ = 0 := by
      rw [withDensity_apply _ isOpen_interior.measurableSet.compl,
        Measure.restrict_restrict isOpen_interior.measurableSet.compl]
      have hemp : (interior S.Ω)ᶜ ∩ tear g.Ω g.G g.Y = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hni hxt; exact hni hxt.1
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    simp [μ_RHS, hvol0, hsurf0]
  -- Conclude `μ_LHS = μ_RHS` on ALL of `ℝ^d`!
  have hmeas_eq : μ_LHS = μ_RHS := by
    ext E hE
    exact le_antisymm
      (by
        have hsub : E \ (E ∩ U_reg) ⊆ junctions g.Ω g.G g.Y ∪ (interior S.Ω)ᶜ := fun x hx => by
          by_cases hint : x ∈ interior S.Ω
          · left; by_contra hnj; exact hx.2 ⟨hx.1, hint, hnj⟩
          · exact Or.inr hint
        have hdiff0 : μ_LHS (E \ (E ∩ U_reg)) = 0 :=
          measure_mono_null hsub (measure_union_null hLHS_junc_zero hLHS_spec.1)
        calc μ_LHS E ≤ μ_LHS (E ∩ U_reg) + μ_LHS (E \ (E ∩ U_reg)) := by
                conv_lhs =>
                  rw [← Set.union_sdiff_cancel (s := E ∩ U_reg) (t := E) Set.inter_subset_left]
                exact measure_union_le _ _
          _ = μ_LHS (E ∩ U_reg) := by rw [hdiff0, add_zero]
          _ = μ_RHS (E ∩ U_reg) := hmeas_U_reg_eq E hE
          _ ≤ μ_RHS E := measure_mono Set.inter_subset_left)
      (by
        have hsub : E \ (E ∩ U_reg) ⊆ junctions g.Ω g.G g.Y ∪ (interior S.Ω)ᶜ := fun x hx => by
          by_cases hint : x ∈ interior S.Ω
          · left; by_contra hnj; exact hx.2 ⟨hx.1, hint, hnj⟩
          · exact Or.inr hint
        have hdiff0 : μ_RHS (E \ (E ∩ U_reg)) = 0 :=
          measure_mono_null hsub (measure_union_null hRHS_junc_zero hRHS_compl_zero)
        calc μ_RHS E ≤ μ_RHS (E ∩ U_reg) + μ_RHS (E \ (E ∩ U_reg)) := by
                conv_lhs =>
                  rw [← Set.union_sdiff_cancel (s := E ∩ U_reg) (t := E) Set.inter_subset_left]
                exact measure_union_le _ _
          _ = μ_RHS (E ∩ U_reg) := by rw [hdiff0, add_zero]
          _ = μ_LHS (E ∩ U_reg) := (hmeas_U_reg_eq E hE).symm
          _ ≤ μ_LHS E := measure_mono Set.inter_subset_left)
  -- Finally evaluate `∫ χ dμ_LHS = ∫ χ dμ_RHS` for any `χ : 𝓓(Opens.interior S.Ω, ℝ)`!
  intro χ
  have hsurf_χ : μ_surf (tsupport χ) < ⊤ := by
    have h1 : μ_RHS (tsupport χ) < ⊤ := by
      rw [← hmeas_eq]
      exact hLHS_spec.2.1 (tsupport χ) χ.hasCompactSupport χ.tsupport_subset
    have hle : μ_surf (tsupport χ) ≤ μ_RHS (tsupport χ) := le_add_self
    exact hle.trans_lt h1
  calc ∫ x, φ x * secondDirDeriv χ v x ∂volume
      = ∫ x, χ x ∂μ_LHS := (hLHS_spec.2.2 χ).symm
    _ = ∫ x, χ x ∂μ_RHS := by rw [hmeas_eq]
    _ = (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
        simpa only [d_vol, d_surf, mul_assoc] using hint_RHS_eq χ hsurf_χ

end HessianJumpDecomp

end LaguerreLaplacian

end
