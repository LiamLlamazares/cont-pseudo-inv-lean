/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Legendre--Fenchel Conjugate of a Strongly Convex Function on a Compact Convex Set

Internal discharge of **`EXT-CVX-2`** (Rockafellar--Wets 1998, Propositions 11.3 and 12.60;
used at `sections/setting.tex:168-175`, `sections/fourestimates.tex:254-267`, and
`appendices/liftedHessians.tex:12-21`).

For a real inner product space `E`, a compact convex nonempty set `Ω : Set E`, and a continuous
`lam`-strongly convex function `φ : E → ℝ` on `Ω` (`lam > 0`):
- `legendreConj Ω φ p := sSup ((fun x => ⟪x, p⟫ - φ x) '' Ω)` is the Legendre--Fenchel conjugate
  `φ*(p)` of `φ` restricted to `Ω`;
- `existsUnique_isMaxOn_legendre` proves existence and uniqueness of the maximizer `x*(p) ∈ Ω`
  together with the quantitative quadratic growth bound (`quadratic_growth_of_isMaxOn`);
- `legendreGrad` defines `G(p) = x*(p)` from the unique maximizer, with characterizations
  `legendreGrad_mem`, `legendreGrad_isMaxOn`, `legendreGrad_unique`,
  `legendreConj_eq_apply_legendreGrad`, and `quadratic_growth_legendreGrad`;
- `legendreGrad_cocoercive` proves cocoercivity (`eq:cocoercive`):
  `lam * ‖G p - G p'‖ ^ 2 ≤ ⟪G p - G p', p - p'⟫`;
- `legendreGrad_lipschitz` and `legendreGrad_lipschitzWith` prove `lam⁻¹`-Lipschitzness of `G`;
- `hasGradientAt_legendreConj`, `gradient_legendreConj`, and `contDiff_one_legendreConj` prove
  Fréchet `C¹` differentiability of `φ*` with `∇φ*(p) = G(p)` (for `[CompleteSpace E]`);
- `subgradient_iff_legendreGrad_eq`, `legendreGrad_eq_of_hasGradientAt`, and
  `legendreGrad_eq_of_hasGradientWithinAt` prove the subgradient inverse characterization
  (`eq:subgradient-inverse`).
-/

@[expose] public section

open Filter Topology Set
open scoped Gradient NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Analysis

section GeneralInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre--Fenchel conjugate of `φ` restricted to `Ω`:
`φ*(p) = sup_{x ∈ Ω} (⟪x, p⟫ - φ x)` (`sections/setting.tex:167`). -/
noncomputable def legendreConj (Ω : Set E) (φ : E → ℝ) (p : E) : ℝ :=
  sSup ((fun x => ⟪x, p⟫ - φ x) '' Ω)

/-- Quantitative quadratic growth at any maximizer `x₀ ∈ Ω` of `x ↦ ⟪x, p⟫ - φ x` when `φ` is
`lam`-strongly convex on `Ω` (`sections/fourestimates.tex:257`). -/
lemma quadratic_growth_of_isMaxOn {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
    (hφ_sc : StrongConvexOn Ω lam φ) {p x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hmax : IsMaxOn (fun x => ⟪x, p⟫ - φ x) Ω x₀)
    {x : E} (hx : x ∈ Ω) :
    (lam / 2) * ‖x - x₀‖ ^ 2 ≤ (φ x - ⟪x, p⟫) - (φ x₀ - ⟪x₀, p⟫) := by
  have hB_nn : 0 ≤ (φ x - ⟪x, p⟫) - (φ x₀ - ⟪x₀, p⟫) := by
    have hle : ⟪x, p⟫ - φ x ≤ ⟪x₀, p⟫ - φ x₀ := hmax hx
    linarith
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * ((lam / 2) * ‖x - x₀‖ ^ 2) ≤ (φ x - ⟪x, p⟫) - (φ x₀ - ⟪x₀, p⟫) := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    let y : E := (1 - t) • x₀ + t • x
    have hy_mem : y ∈ Ω := hφ_sc.1 hx₀ hx h1t ht0.le hsum
    have hsc := hφ_sc.2 hx₀ hx h1t ht0.le hsum
    simp only [smul_eq_mul] at hsc
    have hmax_y : ⟪y, p⟫ - φ y ≤ ⟪x₀, p⟫ - φ x₀ := hmax hy_mem
    have hinner : ⟪y, p⟫ = (1 - t) * ⟪x₀, p⟫ + t * ⟪x, p⟫ := by
      dsimp [y]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hnorm_symm : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
    rw [hnorm_symm] at hsc
    have hmul : t * ((1 - t) * ((lam / 2) * ‖x - x₀‖ ^ 2)) ≤
        t * ((φ x - ⟪x, p⟫) - (φ x₀ - ⟪x₀, p⟫)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set A : ℝ := (lam / 2) * ‖x - x₀‖ ^ 2
  set B : ℝ := (φ x - ⟪x, p⟫) - (φ x₀ - ⟪x₀, p⟫)
  have hA_pos : 0 < A := hB_nn.trans_lt hlt
  let t : ℝ := (A - B) / (2 * A)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith
  have hle := hstep t ht0 ht1
  have hcalc : (1 - t) * A = (A + B) / 2 := by
    dsimp [t]
    field_simp [hA_pos.ne']
    ring
  linarith

/-- Existence and uniqueness of the maximizer of `x ↦ ⟪x, p⟫ - φ x` on a compact convex nonempty
set `Ω` for a continuous `lam`-strongly convex function `φ` (`lam > 0`). -/
theorem existsUnique_isMaxOn_legendre {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) (p : E) :
    ∃! x₀, x₀ ∈ Ω ∧ IsMaxOn (fun x => ⟪x, p⟫ - φ x) Ω x₀ := by
  have hcont : ContinuousOn (fun x => ⟪x, p⟫ - φ x) Ω :=
    (continuous_id.inner continuous_const).continuousOn.sub hφ_cont
  obtain ⟨x₀, hx₀, hmax⟩ := hΩ_comp.exists_isMaxOn hΩ_ne hcont
  refine ⟨x₀, ⟨hx₀, hmax⟩, ?_⟩
  rintro x ⟨hx, hmax_x⟩
  have hq := quadratic_growth_of_isMaxOn hφ_sc hx₀ hmax hx
  have hle : ⟪x₀, p⟫ - φ x₀ ≤ ⟪x, p⟫ - φ x := hmax_x hx₀
  have hnorm_sq : ‖x - x₀‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖x - x₀‖ = 0 := by
    have := le_antisymm hnorm_sq (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- The unique maximizer `x*(p) = argmax_{x ∈ Ω} (⟪x, p⟫ - φ x)`, which equals `∇φ*(p)`
(`sections/setting.tex:168`, Rockafellar--Wets Prop. 11.3). -/
noncomputable def legendreGrad (Ω : Set E) (φ : E → ℝ) {lam : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) (p : E) : E :=
  (existsUnique_isMaxOn_legendre hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).exists.choose

section LegendredProperties

variable {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
variable (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam)

lemma legendreGrad_mem (p : E) :
    legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p ∈ Ω :=
  (existsUnique_isMaxOn_legendre hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).exists.choose_spec.1

lemma legendreGrad_isMaxOn (p : E) :
    IsMaxOn (fun x => ⟪x, p⟫ - φ x) Ω
      (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) :=
  (existsUnique_isMaxOn_legendre hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).exists.choose_spec.2

lemma legendreGrad_unique {p x : E} (hx : x ∈ Ω)
    (hmax : IsMaxOn (fun y => ⟪y, p⟫ - φ y) Ω x) :
    x = legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p :=
  (existsUnique_isMaxOn_legendre hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).unique ⟨hx, hmax⟩
    ⟨legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p,
      legendreGrad_isMaxOn hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p⟩

/-- Evaluation of the Legendre--Fenchel conjugate at its unique maximizer `legendreGrad`. -/
lemma legendreConj_eq_apply_legendreGrad (p : E) :
    legendreConj Ω φ p =
      ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, p⟫ -
        φ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) := by
  let x₀ := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  have hgreatest : IsGreatest ((fun x => ⟪x, p⟫ - φ x) '' Ω) (⟪x₀, p⟫ - φ x₀) :=
    ⟨⟨x₀, legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, rfl⟩,
      fun _ ⟨x, hx, hEq⟩ => hEq ▸ legendreGrad_isMaxOn hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p hx⟩
  exact hgreatest.csSup_eq

/-- Fenchel--Young inequality on `Ω`: `⟪x, p⟫ - φ x ≤ φ*(p)` for every `x ∈ Ω`. -/
lemma sub_le_legendreConj (hΩ_comp : IsCompact Ω) (hφ_cont : ContinuousOn φ Ω)
    {x : E} (hx : x ∈ Ω) (p : E) :
    ⟪x, p⟫ - φ x ≤ legendreConj Ω φ p := by
  have hcont : ContinuousOn (fun y => ⟪y, p⟫ - φ y) Ω :=
    (continuous_id.inner continuous_const).continuousOn.sub hφ_cont
  exact le_csSup (hΩ_comp.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

/-- Quantitative quadratic growth around `legendreGrad`, matching `lem:sample-geometry`
(`sections/fourestimates.tex:257`):
`(lam / 2) * ‖x - x*(p)‖^2 ≤ (φ x - ⟪x, p⟫) - (φ (x*(p)) - ⟪x*(p), p⟫)`. -/
theorem quadratic_growth_legendreGrad (p : E) {x : E} (hx : x ∈ Ω) :
    (lam / 2) * ‖x - legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p‖ ^ 2 ≤
      (φ x - ⟪x, p⟫) -
        (φ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) -
          ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, p⟫) :=
  quadratic_growth_of_isMaxOn hφ_sc
    (legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p)
    (legendreGrad_isMaxOn hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) hx

/-- Equivalent form of quadratic growth in terms of `legendreConj Ω φ`:
`(lam / 2) * ‖x - x*(p)‖^2 ≤ φ*(p) - (⟪x, p⟫ - φ x)`. -/
lemma quadratic_growth_legendreConj (p : E) {x : E} (hx : x ∈ Ω) :
    (lam / 2) * ‖x - legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p‖ ^ 2 ≤
      legendreConj Ω φ p - (⟪x, p⟫ - φ x) := by
  rw [legendreConj_eq_apply_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p]
  linarith [quadratic_growth_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p hx]

/-- Convexity of the Legendre--Fenchel conjugate `φ*` on all of `E`. -/
theorem convexOn_legendreConj (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hφ_cont : ContinuousOn φ Ω) : ConvexOn ℝ Set.univ (legendreConj Ω φ) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  let r : E := a • p + b • q
  have hcont : ContinuousOn (fun y => ⟪y, r⟫ - φ y) Ω :=
    (continuous_id.inner continuous_const).continuousOn.sub hφ_cont
  obtain ⟨x, hx, hmax⟩ := hΩ_comp.exists_isMaxOn hΩ_ne hcont
  have hgreatest : IsGreatest ((fun y => ⟪y, r⟫ - φ y) '' Ω) (⟪x, r⟫ - φ x) :=
    ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, hEq⟩ => hEq ▸ hmax hy⟩
  have hr_eq : legendreConj Ω φ r = ⟪x, r⟫ - φ x := hgreatest.csSup_eq
  have hp := sub_le_legendreConj hΩ_comp hφ_cont hx p
  have hq := sub_le_legendreConj hΩ_comp hφ_cont hx q
  change legendreConj Ω φ r ≤ a * legendreConj Ω φ p + b * legendreConj Ω φ q
  rw [hr_eq]
  dsimp [r]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcomb : a * (⟪x, p⟫ - φ x) + b * (⟪x, q⟫ - φ x) =
      a * ⟪x, p⟫ + b * ⟪x, q⟫ - φ x := by
    have : (a + b) * φ x = φ x := by rw [hab, one_mul]
    linarith
  nlinarith

/-- **Cocoercivity (`eq:cocoercive`, `sections/setting.tex:170`, Rockafellar--Wets Prop. 12.60):**
`lam * ‖G p - G p'‖^2 ≤ ⟪G p - G p', p - p'⟫` for all `p, p' : E`. -/
theorem legendreGrad_cocoercive (p p' : E) :
    lam * ‖legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p -
        legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p'‖ ^ 2 ≤
      ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p -
          legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p',
        p - p'⟫ := by
  set x := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  set x' := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p'
  have hx : x ∈ Ω := legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  have hx' : x' ∈ Ω := legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p'
  have h1 := quadratic_growth_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p hx'
  have h2 := quadratic_growth_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p' hx
  rw [norm_sub_rev x' x] at h1
  have hinner : ⟪x - x', p - p'⟫ = ⟪x, p⟫ - ⟪x, p'⟫ - ⟪x', p⟫ + ⟪x', p'⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  linarith

/-- **`lam⁻¹`-Lipschitzness (`sections/setting.tex:168`, Rockafellar--Wets Prop. 12.60):**
`‖G p - G p'‖ ≤ lam⁻¹ * ‖p - p'‖` for all `p, p' : E`. -/
theorem legendreGrad_lipschitz (p p' : E) :
    ‖legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p -
        legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p'‖ ≤
      lam⁻¹ * ‖p - p'‖ := by
  set x := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  set x' := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p'
  by_cases h0 : ‖x - x'‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖x - x'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hco := legendreGrad_cocoercive hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p p'
    have hcs : ⟪x - x', p - p'⟫ ≤ ‖x - x'‖ * ‖p - p'‖ := real_inner_le_norm (x - x') (p - p')
    have hmul : lam * ‖x - x'‖ ≤ ‖p - p'‖ := by nlinarith
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this

/-- Mathlib `LipschitzWith` packaging of `legendreGrad_lipschitz` with constant `lam⁻¹`. -/
theorem legendreGrad_lipschitzWith :
    LipschitzWith (⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ : ℝ≥0)
      (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) := by
  refine LipschitzWith.of_dist_le_mul fun p p' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact legendreGrad_lipschitz hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p p'

/-- First-order quadratic sandwich for `legendreConj Ω φ` around `p`:
`0 ≤ φ*(p + h) - φ*(p) - ⟪G p, h⟫ ≤ lam⁻¹ * ‖h‖ ^ 2`. -/
lemma legendreConj_sub_linear_bounds (p h : E) :
    0 ≤ legendreConj Ω φ (p + h) - legendreConj Ω φ p -
        ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, h⟫ ∧
    legendreConj Ω φ (p + h) - legendreConj Ω φ p -
        ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, h⟫ ≤
      lam⁻¹ * ‖h‖ ^ 2 := by
  set x := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  set xh := legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam (p + h)
  have hx : x ∈ Ω := legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  have hxh : xh ∈ Ω := legendreGrad_mem hΩ_comp hΩ_ne hφ_cont hφ_sc hlam (p + h)
  have hlow_raw := sub_le_legendreConj hΩ_comp hφ_cont hx (p + h)
  rw [inner_add_right] at hlow_raw
  have hp_eq := legendreConj_eq_apply_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p
  have hph_eq := legendreConj_eq_apply_legendreGrad hΩ_comp hΩ_ne hφ_cont hφ_sc hlam (p + h)
  have hup_raw := sub_le_legendreConj hΩ_comp hφ_cont hxh p
  rw [inner_add_right] at hph_eq
  constructor
  · linarith
  · have hstep1 : legendreConj Ω φ (p + h) - legendreConj Ω φ p - ⟪x, h⟫ ≤ ⟪xh - x, h⟫ := by
      rw [inner_sub_left]
      linarith
    have hstep2 : ⟪xh - x, h⟫ ≤ ‖xh - x‖ * ‖h‖ := real_inner_le_norm (xh - x) h
    have hlip := legendreGrad_lipschitz hΩ_comp hΩ_ne hφ_cont hφ_sc hlam (p + h) p
    rw [add_sub_cancel_left] at hlip
    have hstep3 : ‖xh - x‖ * ‖h‖ ≤ lam⁻¹ * ‖h‖ ^ 2 := by
      calc
        ‖xh - x‖ * ‖h‖ ≤ (lam⁻¹ * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
        _ = lam⁻¹ * ‖h‖ ^ 2 := by ring
    linarith

/-- **Subgradient inverse characterization (`eq:subgradient-inverse`, `sections/setting.tex:168`,
`appendices/liftedHessians.tex:14-20`):** for `x ∈ Ω` and `p : E`, `p` is a subgradient of `φ` on
`Ω` at `x` (`∀ y ∈ Ω, φ x + ⟪p, y - x⟫ ≤ φ y`) if and only if `legendreGrad ... p = x`. -/
theorem subgradient_iff_legendreGrad_eq {x : E} (hx : x ∈ Ω) (p : E) :
    (∀ y ∈ Ω, φ x + ⟪p, y - x⟫ ≤ φ y) ↔
      legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p = x := by
  have hiff_max : (∀ y ∈ Ω, φ x + ⟪p, y - x⟫ ≤ φ y) ↔
      IsMaxOn (fun y => ⟪y, p⟫ - φ y) Ω x := by
    constructor <;> intro h y hy
    · have hsub := h y hy
      rw [inner_sub_right, real_inner_comm y p, real_inner_comm x p] at hsub
      change ⟪y, p⟫ - φ y ≤ ⟪x, p⟫ - φ x
      linarith
    · have hmax : ⟪y, p⟫ - φ y ≤ ⟪x, p⟫ - φ x := h hy
      rw [inner_sub_right, real_inner_comm y p, real_inner_comm x p]
      linarith
  rw [hiff_max]
  constructor
  · intro hmax
    exact (legendreGrad_unique hΩ_comp hΩ_ne hφ_cont hφ_sc hlam hx hmax).symm
  · intro heq
    rw [← heq]
    exact legendreGrad_isMaxOn hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p

end LegendredProperties

end GeneralInnerProductSpace

section CompleteInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
variable (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam)

/-- **Fréchet differentiability and gradient (`sections/setting.tex:168`, Rockafellar--Wets
Prop. 11.3):** `legendreConj Ω φ` is Fréchet differentiable everywhere with gradient
`∇φ*(p) = legendreGrad Ω φ ... p`. -/
theorem hasGradientAt_legendreConj (p : E) :
    HasGradientAt (legendreConj Ω φ)
      (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) p := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos hc hlam)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hb := legendreConj_sub_linear_bounds hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p h
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  have h1 : lam⁻¹ * ‖h‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hh.le (inv_nonneg.mpr hlam.le)
    rwa [← mul_assoc, mul_comm lam⁻¹ c, mul_assoc, inv_mul_cancel₀ hlam.ne', mul_one] at this
  calc
    legendreConj Ω φ (p + h) - legendreConj Ω φ p -
        ⟪legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p, h⟫
        ≤ lam⁻¹ * ‖h‖ ^ 2 := hb.2
    _ = (lam⁻¹ * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

/-- Explicit gradient identity `∇ (legendreConj Ω φ) p = legendreGrad Ω φ ... p`. -/
theorem gradient_legendreConj (p : E) :
    ∇ (legendreConj Ω φ) p = legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p :=
  (hasGradientAt_legendreConj hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).gradient

/-- `legendreConj Ω φ` is everywhere Fréchet differentiable. -/
theorem differentiable_legendreConj
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) :
    Differentiable ℝ (legendreConj Ω φ) := fun p =>
  (hasGradientAt_legendreConj hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).hasFDerivAt.differentiableAt

/-- `legendreConj Ω φ` is `C¹` on `E` (its gradient `legendreGrad` is `lam⁻¹`-Lipschitz, hence
continuous). -/
theorem contDiff_one_legendreConj
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) :
    ContDiff ℝ 1 (legendreConj Ω φ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_legendreConj hΩ_comp hΩ_ne hφ_cont hφ_sc hlam, ?_⟩
  have hfderiv : fderiv ℝ (legendreConj Ω φ) =
      fun p => InnerProductSpace.toDual ℝ E
        (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p) := by
    ext p v
    rw [(hasGradientAt_legendreConj hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p).hasFDerivAt.fderiv]
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp
    (legendreGrad_lipschitzWith hΩ_comp hΩ_ne hφ_cont hφ_sc hlam).continuous

/-- Every convex function `φ` on `Ω` that has Fréchet gradient `p` at `x ∈ Ω` satisfies the
subgradient inequality `φ x + ⟪p, y - x⟫ ≤ φ y` for all `y ∈ Ω`. -/
lemma subgradient_of_hasGradientAt {x p : E} (hconv : ConvexOn ℝ Ω φ)
    (hx : x ∈ Ω) (hgrad : HasGradientAt φ p x) :
    ∀ y ∈ Ω, φ x + ⟪p, y - x⟫ ≤ φ y := by
  intro y hy
  let γ : ℝ → E := fun t => x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (y - x)
    rw [one_smul] at h1
    simpa [γ] using h1.const_add x
  have hcomp : HasDerivAt (fun t : ℝ => φ (γ t)) ⟪p, y - x⟫ 0 := by
    have h0 : γ 0 = x := by simp [γ]
    have hf : HasFDerivAt φ (InnerProductSpace.toDual ℝ E p) (γ 0) := by
      rw [h0]; exact hgrad.hasFDerivAt
    convert hf.comp_hasDerivAt 0 hγ_deriv using 1
    · rfl
    · exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E)).symm
  have htend : Tendsto (fun t : ℝ => (φ (γ t) - φ x) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪p, y - x⟫) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
    have hmono : Tendsto (slope (fun t : ℝ => φ (γ t)) 0) (𝓝[>] (0 : ℝ)) (𝓝 ⟪p, y - x⟫) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : γ 0 = x := by simp [γ]
    simp [slope, h0, div_eq_inv_mul]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (φ (γ t) - φ x) / t ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hγ_eq : γ t = (1 - t) • x + t • y := by
      dsimp [γ]
      module
    have hconv_t := hconv.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_t
    rw [← hγ_eq] at hconv_t
    rw [div_le_iff₀ ht0]
    linarith
  have hlim : ⟪p, y - x⟫ ≤ φ y - φ x := le_of_tendsto htend hle
  linarith

/-- If `x ∈ Ω` and `HasGradientAt φ p x`, then `legendreGrad Ω φ ... p = x`
(`sections/setting.tex:168`, `appendices/liftedHessians.tex:14`). -/
theorem legendreGrad_eq_of_hasGradientAt {x p : E} (hx : x ∈ Ω) (hgrad : HasGradientAt φ p x) :
    legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p = x := by
  have hconv : ConvexOn ℝ Ω φ := hφ_sc.convexOn (fun r => by positivity)
  exact (subgradient_iff_legendreGrad_eq hΩ_comp hΩ_ne hφ_cont hφ_sc hlam hx p).mp
    (subgradient_of_hasGradientAt hconv hx hgrad)

/-- Interior specialization with `HasGradientWithinAt`: if `x ∈ interior Ω` and
`HasGradientWithinAt φ p Ω x`, then `legendreGrad Ω φ ... p = x`. -/
theorem legendreGrad_eq_of_hasGradientWithinAt {x p : E}
    (hx : x ∈ interior Ω) (hgrad : HasGradientWithinAt φ p Ω x) :
    legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam p = x := by
  have hgrad' : HasGradientAt φ p x :=
    hasGradientAt_iff_hasFDerivAt.mpr
      (hgrad.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx))
  exact legendreGrad_eq_of_hasGradientAt hΩ_comp hΩ_ne hφ_cont hφ_sc hlam
    (interior_subset hx) hgrad'

end CompleteInnerProductSpace

end LaguerreLaplacian.Analysis
