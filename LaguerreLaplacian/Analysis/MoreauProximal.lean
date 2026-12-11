/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.StronglyConvexConjugate
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Moreau Proximal Map / Resolvent (`EXT-CVX-4`)

Internal discharge of **`EXT-CVX-4`** (Moreau 1965, Sections 3.b, 5.b, 6.a; used at
`appendices/liftedHessians.tex:257-272, 305-308`) built directly on
`LaguerreLaplacian.Analysis.StronglyConvexConjugate` (`EXT-CVX-2`).

For a real inner product space `E`, a compact convex nonempty set `Ω : Set E`, and a continuous
convex function `f : E → ℝ` on `Ω`:
- `moreauQuad f x := f x + (1 / 2) * ‖x‖ ^ 2` is `1`-strongly convex and continuous on `Ω`;
- `moreauProx` defines the proximal map / resolvent
  `R_f(w) = argmin_{x ∈ Ω} { f x + (1 / 2) * ‖x - w‖ ^ 2 }` as `legendreGrad Ω (moreauQuad f) ...`,
  with `∃!` minimizer characterizations (`existsUnique_isMinOn_moreau`, `moreauProx_mem`,
  `moreauProx_isMinOn`, `moreauProx_unique`, `quadratic_growth_moreauProx`);
- `moreauEnvConj` is the `C¹` convex potential `w ↦ sup_{x ∈ Ω} (⟪x, w⟫ - f x - (1 / 2) * ‖x‖ ^ 2)`
  whose gradient is `moreauProx` (`hasGradientAt_moreauEnvConj`, `contDiff_one_moreauEnvConj`),
  and `moreauProx` is `1`-cocoercive and `1`-Lipschitz (`moreauProx_cocoercive`,
  `moreauProx_lipschitzWith`);
- `moreauProx_eq_iff` proves Moreau's optimality characterization (`eq:resolvent-optimality`,
  `liftedHessians.tex:265-270`): `x = R_f w ↔ x ∈ Ω ∧ ∀ y ∈ Ω, f x + ⟪w - x, y - x⟫ ≤ f y`;
- `moreauProx_sub_norm_sq_le` and `moreauProx_sub_norm_sq_le_two_mul_sSup` prove the uniform
  stability estimate (`liftedHessians.tex:305-308`):
  `‖R_{f₁} w - R_{f₂} w‖ ^ 2 ≤ (f₁ (R_{f₂} w) - f₂ (R_{f₂} w)) - (f₁ (R_{f₁} w) - f₂ (R_{f₁} w))
    ≤ 2 * sup_{x ∈ Ω} |f₁ x - f₂ x|`;
- `isSymmetric_fderiv_of_hasGradientAt` proves completely internally (via the 1D mean value
  theorem on symmetric second differences, without Alexandrov's theorem) that the Fréchet
  derivative of the gradient of any everywhere-differentiable function is symmetric at every
  differentiability point; combined with `1`-cocoercivity and Mathlib's Rademacher theorem
  (`LipschitzWith.ae_differentiableAt`), on `EuclideanSpace ℝ (Fin d)` `D R_f(w)` exists a.e.,
  is symmetric, satisfies `0 ≤ ⟪D R_f(w) v, v⟫ ≤ ‖v‖ ^ 2`, and has all eigenvalues in `[0, 1]`
  (`moreauProx_ae_fderiv_properties`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Gradient NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Analysis

section GeneralInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic regularization `x ↦ f x + (1 / 2) * ‖x‖ ^ 2`, turning a convex function `f` into
a `1`-strongly convex function. -/
noncomputable def moreauQuad (f : E → ℝ) (x : E) : ℝ :=
  f x + (1 / 2 : ℝ) * ‖x‖ ^ 2

omit [InnerProductSpace ℝ E] in
lemma continuousOn_moreauQuad {Ω : Set E} {f : E → ℝ} (hf_cont : ContinuousOn f Ω) :
    ContinuousOn (moreauQuad f) Ω :=
  hf_cont.add (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))

lemma strongConvexOn_moreauQuad {Ω : Set E} {f : E → ℝ} (hf_conv : ConvexOn ℝ Ω f) :
    StrongConvexOn Ω 1 (moreauQuad f) := by
  rw [strongConvexOn_iff_convex]
  simpa [moreauQuad] using hf_conv

private lemma moreau_obj_eq_sub_legendre (f : E → ℝ) (w x : E) :
    f x + (1 / 2 : ℝ) * ‖x - w‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - (⟪x, w⟫ - moreauQuad f x) := by
  rw [moreauQuad, norm_sub_sq_real]
  ring

private lemma isMinOn_moreau_iff_isMaxOn_legendre {Ω : Set E} {f : E → ℝ} {w x₀ : E} :
    IsMinOn (fun x => f x + (1 / 2 : ℝ) * ‖x - w‖ ^ 2) Ω x₀ ↔
      IsMaxOn (fun x => ⟪x, w⟫ - moreauQuad f x) Ω x₀ := by
  constructor <;> intro h y hy
  · have hle : f x₀ + (1 / 2 : ℝ) * ‖x₀ - w‖ ^ 2 ≤ f y + (1 / 2 : ℝ) * ‖y - w‖ ^ 2 := h hy
    rw [moreau_obj_eq_sub_legendre, moreau_obj_eq_sub_legendre] at hle
    change ⟪y, w⟫ - moreauQuad f y ≤ ⟪x₀, w⟫ - moreauQuad f x₀
    linarith
  · have hle : ⟪y, w⟫ - moreauQuad f y ≤ ⟪x₀, w⟫ - moreauQuad f x₀ := h hy
    change f x₀ + (1 / 2 : ℝ) * ‖x₀ - w‖ ^ 2 ≤ f y + (1 / 2 : ℝ) * ‖y - w‖ ^ 2
    rw [moreau_obj_eq_sub_legendre, moreau_obj_eq_sub_legendre]
    linarith

/-- Existence and uniqueness of the Moreau proximal minimizer
`argmin_{x ∈ Ω} { f x + (1 / 2) * ‖x - w‖ ^ 2 }` for continuous convex `f` on compact convex
nonempty `Ω` (`appendices/liftedHessians.tex:258-263`). -/
theorem existsUnique_isMinOn_moreau {Ω : Set E} {f : E → ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f) (w : E) :
    ∃! x₀, x₀ ∈ Ω ∧ IsMinOn (fun x => f x + (1 / 2 : ℝ) * ‖x - w‖ ^ 2) Ω x₀ := by
  simpa only [isMinOn_moreau_iff_isMaxOn_legendre] using
    existsUnique_isMaxOn_legendre hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w

/-- The Moreau proximal map / resolvent `R_f(w) = argmin_{x ∈ Ω} { f x + (1 / 2) * ‖x - w‖ ^ 2 }`
(`appendices/liftedHessians.tex:258-263`, Moreau 1965 Sec. 3.b), defined via
`legendreGrad Ω (moreauQuad f)`. -/
noncomputable def moreauProx (Ω : Set E) (f : E → ℝ)
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f) (w : E) : E :=
  legendreGrad Ω (moreauQuad f) hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w

/-- The convex potential `w ↦ sup_{x ∈ Ω} (⟪x, w⟫ - f x - (1 / 2) * ‖x‖ ^ 2)` whose gradient is
the Moreau proximal map `moreauProx` (Moreau 1965 Sec. 5.b). -/
noncomputable def moreauEnvConj (Ω : Set E) (f : E → ℝ) (w : E) : ℝ :=
  legendreConj Ω (moreauQuad f) w

section ProxProperties

variable {Ω : Set E} {f : E → ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
variable (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f)

lemma moreauProx_mem (w : E) :
    moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w ∈ Ω :=
  legendreGrad_mem hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w

lemma moreauProx_isMinOn (w : E) :
    IsMinOn (fun x => f x + (1 / 2 : ℝ) * ‖x - w‖ ^ 2) Ω
      (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w) :=
  isMinOn_moreau_iff_isMaxOn_legendre.mpr <|
    legendreGrad_isMaxOn hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w

lemma moreauProx_unique {w x : E} (hx : x ∈ Ω)
    (hmin : IsMinOn (fun y => f y + (1 / 2 : ℝ) * ‖y - w‖ ^ 2) Ω x) :
    x = moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w :=
  legendreGrad_unique hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one hx
    (isMinOn_moreau_iff_isMaxOn_legendre.mp hmin)

/-- Quantitative quadratic growth of the proximal objective around `R_f(w)`. -/
theorem quadratic_growth_moreauProx (w : E) {x : E} (hx : x ∈ Ω) :
    (1 / 2 : ℝ) * ‖x - moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w‖ ^ 2 ≤
      (f x + (1 / 2 : ℝ) * ‖x - w‖ ^ 2) -
        (f (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w) +
          (1 / 2 : ℝ) * ‖moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w - w‖ ^ 2) := by
  dsimp only [moreauProx]
  have hq := quadratic_growth_legendreGrad hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w hx
  rw [moreau_obj_eq_sub_legendre, moreau_obj_eq_sub_legendre]
  linarith

/-- Convexity of the Moreau conjugate potential `moreauEnvConj Ω f` on all of `E`. -/
theorem convexOn_moreauEnvConj (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf_cont : ContinuousOn f Ω) : ConvexOn ℝ Set.univ (moreauEnvConj Ω f) :=
  convexOn_legendreConj hΩ_comp hΩ_ne (continuousOn_moreauQuad hf_cont)

/-- **`1`-cocoercivity (firm nonexpansiveness) of `moreauProx`** (Moreau 1965 Sec. 5.b):
`‖R_f w - R_f w'‖ ^ 2 ≤ ⟪R_f w - R_f w', w - w'⟫`. -/
theorem moreauProx_cocoercive (w w' : E) :
    ‖moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w -
        moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w'‖ ^ 2 ≤
      ⟪moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w -
          moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w',
        w - w'⟫ := by
  dsimp only [moreauProx]
  simpa only [one_mul] using
    legendreGrad_cocoercive hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w w'

/-- **`1`-Lipschitzness (nonexpansiveness) of `moreauProx`** (`liftedHessians.tex:264`):
`‖R_f w - R_f w'‖ ≤ ‖w - w'‖`. -/
theorem moreauProx_lipschitz (w w' : E) :
    ‖moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w -
        moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w'‖ ≤
      ‖w - w'‖ := by
  dsimp only [moreauProx]
  simpa only [inv_one, one_mul] using
    legendreGrad_lipschitz hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w w'

/-- Mathlib `LipschitzWith 1` packaging of `moreauProx`. -/
theorem moreauProx_lipschitzWith :
    LipschitzWith 1 (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    moreauProx_lipschitz hΩ_comp hΩ_ne hf_cont hf_conv w w'

/-- **Optimality characterization (`eq:resolvent-optimality`, `liftedHessians.tex:265-270`,
Moreau 1965 Sec. 6.a):**
`x = R_f w ↔ x ∈ Ω ∧ ∀ y ∈ Ω, f x + ⟪w - x, y - x⟫ ≤ f y` (i.e. `w - x ∈ ∂(f + χ_Ω)(x)`). -/
theorem moreauProx_eq_iff {w x : E} :
    x = moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w ↔
      x ∈ Ω ∧ ∀ y ∈ Ω, f x + ⟪w - x, y - x⟫ ≤ f y := by
  constructor
  · rintro rfl
    refine ⟨moreauProx_mem hΩ_comp hΩ_ne hf_cont hf_conv w, fun y hy => ?_⟩
    set x₀ := moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w
    have hq := quadratic_growth_legendreGrad hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w hy
    have hnorm : ‖y - x₀‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x₀⟫ + ‖x₀‖ ^ 2 := norm_sub_sq_real y x₀
    have hinner : ⟪w - x₀, y - x₀⟫ = ⟪y, w⟫ - ⟪x₀, w⟫ - ⟪y, x₀⟫ + ‖x₀‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm w y,
        real_inner_comm w x₀, real_inner_comm x₀ y, real_inner_self_eq_norm_sq]
      ring
    change (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2 ≤
      (moreauQuad f y - ⟪y, w⟫) - (moreauQuad f x₀ - ⟪x₀, w⟫) at hq
    simp only [moreauQuad] at hq
    linarith
  · rintro ⟨hx, hsub⟩
    refine (subgradient_iff_legendreGrad_eq hΩ_comp hΩ_ne
      (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one hx w).mp
      (fun y hy => ?_) |>.symm
    have hy_sub := hsub y hy
    have hnorm_nn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real y x
    have hinner : ⟪w - x, y - x⟫ = ⟪w, y - x⟫ - ⟪y, x⟫ + ‖x‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right x y x, real_inner_comm x y, real_inner_self_eq_norm_sq]
      ring
    simp only [moreauQuad]
    linarith

/-- Subgradient equivalence on `Ω`: for `x ∈ Ω`, `w - x ∈ ∂(f + χ_Ω)(x)` iff `R_f w = x`. -/
theorem subgradient_iff_moreauProx_eq {x : E} (hx : x ∈ Ω) (w : E) :
    (∀ y ∈ Ω, f x + ⟪w - x, y - x⟫ ≤ f y) ↔
      moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w = x := by
  constructor
  · intro h
    exact ((moreauProx_eq_iff hΩ_comp hΩ_ne hf_cont hf_conv).mpr ⟨hx, h⟩).symm
  · intro h
    exact ((moreauProx_eq_iff hΩ_comp hΩ_ne hf_cont hf_conv).mp h.symm).2

end ProxProperties

section Stability

variable {Ω : Set E} {f₁ f₂ : E → ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
variable (hf₁_cont : ContinuousOn f₁ Ω) (hf₁_conv : ConvexOn ℝ Ω f₁)
variable (hf₂_cont : ContinuousOn f₂ Ω) (hf₂_conv : ConvexOn ℝ Ω f₂)

/-- **Uniform stability of `moreauProx`** (`appendices/liftedHessians.tex:305-308`):
`‖R_{f₁} w - R_{f₂} w‖ ^ 2 ≤ (f₁ (R_{f₂} w) - f₂ (R_{f₂} w)) - (f₁ (R_{f₁} w) - f₂ (R_{f₁} w))`. -/
theorem moreauProx_sub_norm_sq_le (w : E) :
    ‖moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w -
        moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w‖ ^ 2 ≤
      (f₁ (moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w) -
          f₂ (moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w)) -
        (f₁ (moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w) -
          f₂ (moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w)) := by
  set x₁ := moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w
  set x₂ := moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w
  have hx₁ : x₁ ∈ Ω := moreauProx_mem hΩ_comp hΩ_ne hf₁_cont hf₁_conv w
  have hx₂ : x₂ ∈ Ω := moreauProx_mem hΩ_comp hΩ_ne hf₂_cont hf₂_conv w
  have h1 := ((moreauProx_eq_iff hΩ_comp hΩ_ne hf₁_cont hf₁_conv (w := w)).mp rfl).2 x₂ hx₂
  have h2 := ((moreauProx_eq_iff hΩ_comp hΩ_ne hf₂_cont hf₂_conv (w := w)).mp rfl).2 x₁ hx₁
  have hinner : ⟪w - x₁, x₂ - x₁⟫ + ⟪w - x₂, x₁ - x₂⟫ = ‖x₁ - x₂‖ ^ 2 := by
    have hneg : x₂ - x₁ = -(x₁ - x₂) := (neg_sub x₁ x₂).symm
    rw [hneg, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left]
    have hsub : (w - x₂) - (w - x₁) = x₁ - x₂ := by abel
    rw [hsub, real_inner_self_eq_norm_sq]
  linarith

/-- Pointwise uniform bound form of `moreauProx_sub_norm_sq_le`: if `|f₁ x - f₂ x| ≤ M` on `Ω`,
then `‖R_{f₁} w - R_{f₂} w‖ ^ 2 ≤ 2 * M`. -/
theorem moreauProx_sub_norm_sq_le_two_mul {M : ℝ} (hM : ∀ x ∈ Ω, |f₁ x - f₂ x| ≤ M) (w : E) :
    ‖moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w -
        moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w‖ ^ 2 ≤
      2 * M := by
  have h := moreauProx_sub_norm_sq_le hΩ_comp hΩ_ne hf₁_cont hf₁_conv hf₂_cont hf₂_conv w
  have h1 := abs_le.mp (hM _ (moreauProx_mem hΩ_comp hΩ_ne hf₁_cont hf₁_conv w))
  have h2 := abs_le.mp (hM _ (moreauProx_mem hΩ_comp hΩ_ne hf₂_cont hf₂_conv w))
  linarith

/-- Supremum-norm stability (`appendices/liftedHessians.tex:308`):
`‖R_{f₁} w - R_{f₂} w‖ ^ 2 ≤ 2 * sup_{x ∈ Ω} |f₁ x - f₂ x|`. -/
theorem moreauProx_sub_norm_sq_le_two_mul_sSup (w : E) :
    ‖moreauProx Ω f₁ hΩ_comp hΩ_ne hf₁_cont hf₁_conv w -
        moreauProx Ω f₂ hΩ_comp hΩ_ne hf₂_cont hf₂_conv w‖ ^ 2 ≤
      2 * sSup ((fun x => |f₁ x - f₂ x|) '' Ω) := by
  have hcont : ContinuousOn (fun x => |f₁ x - f₂ x|) Ω :=
    continuous_abs.comp_continuousOn (hf₁_cont.sub hf₂_cont)
  have hbdd : BddAbove ((fun x => |f₁ x - f₂ x|) '' Ω) :=
    (hΩ_comp.image_of_continuousOn hcont).bddAbove
  exact moreauProx_sub_norm_sq_le_two_mul hΩ_comp hΩ_ne hf₁_cont hf₁_conv hf₂_cont hf₂_conv
    (fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩) w

end Stability

end GeneralInnerProductSpace

/-! ### Gradient regularity and derivative symmetry / spectral bounds -/

section CompleteInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Elementary symmetry of the Fréchet derivative of a gradient (no Alexandrov / `C²` needed):**
If `g : E → ℝ` has gradient `G x` at every `x : E`, and `G` has Fréchet derivative `A` at `w`,
then `A` is symmetric (`⟪A u, v⟫ = ⟪u, A v⟫`). -/
theorem isSymmetric_fderiv_of_hasGradientAt {g : E → ℝ} {G : E → E}
    (hgrad : ∀ x : E, HasGradientAt g (G x) x) {w : E} {A : E →L[ℝ] E}
    (hG : HasFDerivAt G A w) :
    (A : E →ₗ[ℝ] E).IsSymmetric := by
  have hlim : ∀ u v : E,
      Tendsto (fun t : ℝ =>
        (g (w + t • u + t • v) - g (w + t • u) - g (w + t • v) + g w) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪A v, u⟫) := by
    intro u v
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := ‖u‖ + ‖v‖ + 1
    have hC_pos : 0 < C := by positivity
    have hu_lt_C : ‖u‖ < C := by dsimp [C]; linarith [norm_nonneg v]
    let c : ℝ := ε / (2 * C ^ 2)
    have hc_pos : 0 < c := div_pos hε (by positivity)
    have hlo := (Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hG)) hc_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos hC_pos)] with t ⟨ht0, ht_lt⟩
    rw [Real.dist_eq]
    let φ : ℝ → ℝ := fun s => g (w + s • u + t • v) - g (w + s • u)
    have hφ_deriv : ∀ s : ℝ,
        HasDerivAt φ ⟪G (w + s • u + t • v) - G (w + s • u), u⟫ s := by
      intro s
      have hline1 : HasDerivAt (fun r : ℝ => w + r • u + t • v) u s := by
        have h1 : HasDerivAt (fun r : ℝ => r • u) ((1 : ℝ) • u) s :=
          (hasDerivAt_id s).smul_const u
        rw [one_smul] at h1
        exact (h1.const_add w).add_const (t • v)
      have hline2 : HasDerivAt (fun r : ℝ => w + r • u) u s := by
        have h1 : HasDerivAt (fun r : ℝ => r • u) ((1 : ℝ) • u) s :=
          (hasDerivAt_id s).smul_const u
        rw [one_smul] at h1
        exact h1.const_add w
      have hg1 : HasDerivAt (fun r : ℝ => g (w + r • u + t • v))
          ⟪G (w + s • u + t • v), u⟫ s := by
        convert (hgrad (w + s • u + t • v)).hasFDerivAt.comp_hasDerivAt s hline1 using 1
        · rfl
        · exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E)).symm
      have hg2 : HasDerivAt (fun r : ℝ => g (w + r • u))
          ⟪G (w + s • u), u⟫ s := by
        convert (hgrad (w + s • u)).hasFDerivAt.comp_hasDerivAt s hline2 using 1
        · rfl
        · exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E)).symm
      convert hg1.sub hg2 using 1
      rw [inner_sub_left]
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
    obtain ⟨s, ⟨hs0, hst⟩, hs_eq⟩ := exists_hasDerivAt_eq_slope φ
      (fun s => ⟪G (w + s • u + t • v) - G (w + s • u), u⟫) ht0 hφ_cont
      (fun s _ => hφ_deriv s)
    have hΔ_eq : (g (w + t • u + t • v) - g (w + t • u) - g (w + t • v) + g w) / t ^ 2 =
        ⟪G (w + s • u + t • v) - G (w + s • u), u⟫ / t := by
      have hφ_diff : φ t - φ 0 =
          g (w + t • u + t • v) - g (w + t • u) - g (w + t • v) + g w := by
        simp only [φ, zero_smul, add_zero]
        ring
      rw [sub_zero, hφ_diff] at hs_eq
      rw [hs_eq, div_div, sq]
    let h₁ : E := s • u + t • v
    let h₂ : E := s • u
    have hh₁_le : ‖h₁‖ ≤ t * C := by
      calc
        ‖s • u + t • v‖ ≤ ‖s • u‖ + ‖t • v‖ := norm_add_le _ _
        _ = s * ‖u‖ + t * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ht0.le]
        _ ≤ t * ‖u‖ + t * ‖v‖ := by
              gcongr
        _ ≤ t * C := by
              dsimp [C]; nlinarith [norm_nonneg u, norm_nonneg v]
    have hh₂_le : ‖h₂‖ ≤ t * C := by
      calc
        ‖s • u‖ = s * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
        _ ≤ t * ‖u‖ := by gcongr
        _ ≤ t * C := by dsimp [C]; nlinarith [norm_nonneg u, norm_nonneg v]
    have htC_lt : t * C < δ := (lt_div_iff₀ hC_pos).mp ht_lt
    have herr₁ : ‖G (w + h₁) - G w - A h₁‖ ≤ c * ‖h₁‖ :=
      hδ (by rw [dist_zero_right]; exact lt_of_le_of_lt hh₁_le htC_lt)
    have herr₂ : ‖G (w + h₂) - G w - A h₂‖ ≤ c * ‖h₂‖ :=
      hδ (by rw [dist_zero_right]; exact lt_of_le_of_lt hh₂_le htC_lt)
    have hAh : A h₁ - A h₂ = t • A v := by
      rw [← map_sub]
      have hdiff : h₁ - h₂ = t • v := by dsimp [h₁, h₂]; abel
      rw [hdiff, map_smul]
    have hG_diff : (G (w + s • u + t • v) - G (w + s • u)) - t • A v =
        (G (w + h₁) - G w - A h₁) - (G (w + h₂) - G w - A h₂) := by
      have hw₁ : w + s • u + t • v = w + h₁ := by dsimp [h₁]; abel
      have hw₂ : w + s • u = w + h₂ := rfl
      rw [hw₁, hw₂, ← hAh]
      abel
    have hnorm_diff : ‖(G (w + s • u + t • v) - G (w + s • u)) - t • A v‖ ≤ 2 * c * C * t := by
      rw [hG_diff]
      calc
        ‖(G (w + h₁) - G w - A h₁) - (G (w + h₂) - G w - A h₂)‖
            ≤ ‖G (w + h₁) - G w - A h₁‖ + ‖G (w + h₂) - G w - A h₂‖ := norm_sub_le _ _
        _ ≤ c * ‖h₁‖ + c * ‖h₂‖ := add_le_add herr₁ herr₂
        _ ≤ c * (t * C) + c * (t * C) := by
              exact add_le_add (mul_le_mul_of_nonneg_left hh₁_le hc_pos.le)
                (mul_le_mul_of_nonneg_left hh₂_le hc_pos.le)
        _ = 2 * c * C * t := by ring
    have hsub_eq : ⟪G (w + s • u + t • v) - G (w + s • u), u⟫ / t - ⟪A v, u⟫ =
        ⟪(G (w + s • u + t • v) - G (w + s • u)) - t • A v, u⟫ / t := by
      symm
      rw [inner_sub_left, real_inner_smul_left, sub_div, mul_div_cancel_left₀ _ ht0.ne']
    rw [hΔ_eq, hsub_eq, abs_div, abs_of_pos ht0]
    calc
      |⟪(G (w + s • u + t • v) - G (w + s • u)) - t • A v, u⟫| / t
          ≤ (‖(G (w + s • u + t • v) - G (w + s • u)) - t • A v‖ * ‖u‖) / t := by
            gcongr
            exact abs_real_inner_le_norm _ _
      _ ≤ (2 * c * C * t * ‖u‖) / t := by
            gcongr
      _ = 2 * c * C * ‖u‖ := by
            field_simp [ht0.ne']
      _ < 2 * c * C * C := by
            have h2cC : 0 < 2 * c * C := by positivity
            exact mul_lt_mul_of_pos_left hu_lt_C h2cC
      _ = ε := by
            dsimp [c]
            field_simp [hC_pos.ne']
  intro u v
  have h1 := hlim u v
  have h2 := hlim v u
  have hfun_eq :
      (fun t : ℝ => (g (w + t • v + t • u) - g (w + t • v) - g (w + t • u) + g w) / t ^ 2) =
      (fun t : ℝ => (g (w + t • u + t • v) - g (w + t • u) - g (w + t • v) + g w) / t ^ 2) := by
    funext t
    have hcomm : w + t • v + t • u = w + t • u + t • v := add_right_comm w (t • v) (t • u)
    rw [hcomm]
    ring
  rw [hfun_eq] at h2
  have heq : ⟪A v, u⟫ = ⟪A u, v⟫ := tendsto_nhds_unique h1 h2
  change ⟪A u, v⟫ = ⟪u, A v⟫
  rw [← heq, real_inner_comm]

omit [CompleteSpace E] in
/-- Differentiating `lam`-cocoercivity at a Fréchet differentiability point gives
`lam * ‖A v‖ ^ 2 ≤ ⟪A v, v⟫`. -/
theorem cocoercive_fderiv_norm_sq_le_inner {G : E → E} {lam : ℝ}
    (hco : ∀ x y : E, lam * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫)
    {w : E} {A : E →L[ℝ] E} (hG : HasFDerivAt G A w) (v : E) :
    lam * ‖A v‖ ^ 2 ≤ ⟪A v, v⟫ := by
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1
    exact h1.const_add w
  have hcomp : HasDerivAt (fun t : ℝ => G (w + t • v)) (A v) 0 := by
    have hG0 : HasFDerivAt G A (w + (0 : ℝ) • v) := by simpa using hG
    exact hG0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (G (w + t • v) - G w)) (𝓝[>] (0 : ℝ)) (𝓝 (A v)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
    have hmono : Tendsto (slope (fun t : ℝ => G (w + t • v)) 0) (𝓝[>] (0 : ℝ)) (𝓝 (A v)) :=
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun t ht => ne_of_gt ht)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope]
  have hlhs : Tendsto (fun t : ℝ => lam * ‖t⁻¹ • (G (w + t • v) - G w)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam * ‖A v‖ ^ 2)) :=
    tendsto_const_nhds.mul ((continuous_norm.tendsto _ |>.comp htend).pow 2)
  have hrhs : Tendsto (fun t : ℝ => ⟪t⁻¹ • (G (w + t • v) - G w), v⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪A v, v⟫) :=
    (htend.inner tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hct := hco (w + t • v) w
  rw [add_sub_cancel_left] at hct
  have hdiv := div_le_div_of_nonneg_right hct (sq_nonneg t)
  have ht_pos : 0 < t := ht
  have hl : lam * ‖t⁻¹ • (G (w + t • v) - G w)‖ ^ 2 =
      lam * ‖G (w + t • v) - G w‖ ^ 2 / t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow]
    ring
  have hr : ⟪t⁻¹ • (G (w + t • v) - G w), v⟫ =
      ⟪G (w + t • v) - G w, t • v⟫ / t ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [ht_pos.ne']
  rw [hl, hr]
  exact hdiv

omit [CompleteSpace E] in
/-- From `lam * ‖A v‖ ^ 2 ≤ ⟪A v, v⟫` (with `lam > 0`), deduce the quadratic-form bounds
`0 ≤ ⟪A v, v⟫ ≤ lam⁻¹ * ‖v‖ ^ 2`. -/
lemma inner_bounds_of_cocoercive_fderiv {lam : ℝ} (hlam : 0 < lam) {A : E →L[ℝ] E}
    (hco : ∀ v : E, lam * ‖A v‖ ^ 2 ≤ ⟪A v, v⟫) (v : E) :
    0 ≤ ⟪A v, v⟫ ∧ ⟪A v, v⟫ ≤ lam⁻¹ * ‖v‖ ^ 2 := by
  have hv := hco v
  have hnn : 0 ≤ ⟪A v, v⟫ := le_trans (mul_nonneg hlam.le (sq_nonneg _)) hv
  refine ⟨hnn, ?_⟩
  by_cases h0 : ‖A v‖ = 0
  · have hAv : A v = 0 := norm_eq_zero.mp h0
    rw [hAv, inner_zero_left]
    positivity
  · have hpos : 0 < ‖A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : ⟪A v, v⟫ ≤ ‖A v‖ * ‖v‖ := real_inner_le_norm (A v) v
    have hnorm : lam * ‖A v‖ ≤ ‖v‖ := by nlinarith
    have hnorm' : ‖A v‖ ≤ lam⁻¹ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlam.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
    calc
      ⟪A v, v⟫ ≤ ‖A v‖ * ‖v‖ := hcs
      _ ≤ (lam⁻¹ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm' (norm_nonneg v)
      _ = lam⁻¹ * ‖v‖ ^ 2 := by ring

section MoreauGradientAndDerivative

variable {Ω : Set E} {f : E → ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
variable (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f)

/-- Fréchet differentiability of `moreauEnvConj Ω f` with gradient `moreauProx`
(Moreau 1965 Sec. 5.b). -/
theorem hasGradientAt_moreauEnvConj (w : E) :
    HasGradientAt (moreauEnvConj Ω f)
      (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w) w :=
  hasGradientAt_legendreConj hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one w

theorem gradient_moreauEnvConj (w : E) :
    ∇ (moreauEnvConj Ω f) w = moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv w :=
  (hasGradientAt_moreauEnvConj hΩ_comp hΩ_ne hf_cont hf_conv w).gradient

theorem contDiff_one_moreauEnvConj
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f) :
    ContDiff ℝ 1 (moreauEnvConj Ω f) :=
  contDiff_one_legendreConj hΩ_comp hΩ_ne
    (continuousOn_moreauQuad hf_cont) (strongConvexOn_moreauQuad hf_conv) zero_lt_one

/-- Symmetry of `D R_f(w)` at every Fréchet differentiability point `w`
(`appendices/liftedHessians.tex:271`). -/
theorem isSymmetric_fderiv_moreauProx {w : E}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) :
    ((fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsSymmetric :=
  isSymmetric_fderiv_of_hasGradientAt
    (hasGradientAt_moreauEnvConj hΩ_comp hΩ_ne hf_cont hf_conv) hw.hasFDerivAt

omit [CompleteSpace E] in
/-- At every differentiability point `w`, `‖D R_f(w) v‖ ^ 2 ≤ ⟪D R_f(w) v, v⟫`. -/
theorem fderiv_moreauProx_norm_sq_le_inner {w : E}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) (v : E) :
    ‖fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v‖ ^ 2 ≤
      ⟪fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v, v⟫ := by
  simpa only [one_mul] using
    cocoercive_fderiv_norm_sq_le_inner (lam := 1)
      (fun x y => by
        simpa only [one_mul] using moreauProx_cocoercive hΩ_comp hΩ_ne hf_cont hf_conv x y)
      hw.hasFDerivAt v

omit [CompleteSpace E] in
/-- Quadratic-form `[0, 1]` bounds for `D R_f(w)` at every differentiability point `w`:
`0 ≤ ⟪D R_f(w) v, v⟫ ≤ ‖v‖ ^ 2`. -/
theorem fderiv_moreauProx_inner_bounds {w : E}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) (v : E) :
    0 ≤ ⟪fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v, v⟫ ∧
      ⟪fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v, v⟫ ≤ ‖v‖ ^ 2 := by
  simpa only [inv_one, one_mul] using
    inner_bounds_of_cocoercive_fderiv zero_lt_one
      (fun u => by
        simpa only [one_mul] using
          fderiv_moreauProx_norm_sq_le_inner hΩ_comp hΩ_ne hf_cont hf_conv hw u) v

/-- `0 ≤ D R_f(w)` as a positive symmetric operator at every differentiability point `w`. -/
theorem fderiv_moreauProx_isPositive {w : E}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) :
    ((fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsPositive :=
  ⟨isSymmetric_fderiv_moreauProx hΩ_comp hΩ_ne hf_cont hf_conv hw,
    fun v => (fderiv_moreauProx_inner_bounds hΩ_comp hΩ_ne hf_cont hf_conv hw v).1⟩

/-- `D R_f(w) ≤ I` as a symmetric operator at every differentiability point `w`. -/
theorem id_sub_fderiv_moreauProx_isPositive {w : E}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) :
    (LinearMap.id -
      ((fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w : E →L[ℝ] E) :
        E →ₗ[ℝ] E)).IsPositive := by
  refine ⟨LinearMap.IsSymmetric.id.sub
    (isSymmetric_fderiv_moreauProx hΩ_comp hΩ_ne hf_cont hf_conv hw), fun v => ?_⟩
  simp only [RCLike.re_to_real, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
    real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (fderiv_moreauProx_inner_bounds hΩ_comp hΩ_ne hf_cont hf_conv hw v).2

end MoreauGradientAndDerivative

/-- Companion symmetry and `[0, lam⁻¹]` quadratic-form bounds for `D(∇φ*)(p) = D(legendreGrad)(p)`
at every differentiability point `p` (`appendices/liftedHessians.tex:331`). -/
theorem isSymmetric_fderiv_legendreGrad {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) {p : E}
    (hp : DifferentiableAt ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p) :
    ((fderiv ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsSymmetric :=
  isSymmetric_fderiv_of_hasGradientAt
    (hasGradientAt_legendreConj hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) hp.hasFDerivAt

omit [CompleteSpace E] in
theorem fderiv_legendreGrad_inner_bounds {Ω : Set E} {φ : E → ℝ} {lam : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) {p : E}
    (hp : DifferentiableAt ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p) (v : E) :
    0 ≤ ⟪fderiv ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p v, v⟫ ∧
      ⟪fderiv ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p v, v⟫ ≤
        lam⁻¹ * ‖v‖ ^ 2 :=
  inner_bounds_of_cocoercive_fderiv hlam
    (cocoercive_fderiv_norm_sq_le_inner
      (legendreGrad_cocoercive hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) hp.hasFDerivAt) v

end CompleteInnerProductSpace

/-! ### Euclidean specialization (`EuclideanSpace ℝ (Fin d)`): Rademacher & `[0, 1]` eigenvalues -/

section EuclideanSpace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
variable (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
variable (hf_cont : ContinuousOn f Ω) (hf_conv : ConvexOn ℝ Ω f)

/-- **Rademacher a.e. differentiability of `moreauProx`** (`appendices/liftedHessians.tex:271`). -/
theorem moreauProx_ae_differentiableAt :
    ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w :=
  (moreauProx_lipschitzWith hΩ_comp hΩ_ne hf_cont hf_conv).ae_differentiableAt

/-- At every differentiability point `w`, all eigenvalues `κ₁, …, κ_d` of the symmetric operator
`D R_f(w)` lie in `[0, 1]` (`appendices/liftedHessians.tex:271`). -/
theorem fderiv_moreauProx_eigenvalues_mem_Icc {w : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w) (i : Fin d) :
    (isSymmetric_fderiv_moreauProx hΩ_comp hΩ_ne hf_cont hf_conv hw).eigenvalues
        finrank_euclideanSpace_fin i ∈ Set.Icc (0 : ℝ) 1 := by
  let hsymm := isSymmetric_fderiv_moreauProx hΩ_comp hΩ_ne hf_cont hf_conv hw
  let v := hsymm.eigenvectorBasis finrank_euclideanSpace_fin i
  have hv_norm : ‖v‖ = 1 := (hsymm.eigenvectorBasis finrank_euclideanSpace_fin).norm_eq_one i
  have hv_eig : fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v =
      hsymm.eigenvalues finrank_euclideanSpace_fin i • v :=
    hsymm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hbounds := fderiv_moreauProx_inner_bounds hΩ_comp hΩ_ne hf_cont hf_conv hw v
  rw [hv_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm] at hbounds
  rw [Set.mem_Icc]
  simpa only [one_pow, mul_one] using hbounds

/-- Combined a.e. differentiability, symmetry, quadratic-form bounds, and `[0, 1]` spectrum of
`D R_f` on `EuclideanSpace ℝ (Fin d)` (`appendices/liftedHessians.tex:271`). -/
theorem moreauProx_ae_fderiv_properties :
    ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∃ hw : DifferentiableAt ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w,
        let hsymm := isSymmetric_fderiv_moreauProx hΩ_comp hΩ_ne hf_cont hf_conv hw
        (∀ v, 0 ≤ ⟪fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v, v⟫ ∧
          ⟪fderiv ℝ (moreauProx Ω f hΩ_comp hΩ_ne hf_cont hf_conv) w v, v⟫ ≤ ‖v‖ ^ 2) ∧
        (∀ i : Fin d, hsymm.eigenvalues finrank_euclideanSpace_fin i ∈ Set.Icc (0 : ℝ) 1) := by
  filter_upwards [moreauProx_ae_differentiableAt hΩ_comp hΩ_ne hf_cont hf_conv] with w hw
  exact ⟨hw, fderiv_moreauProx_inner_bounds hΩ_comp hΩ_ne hf_cont hf_conv hw,
    fderiv_moreauProx_eigenvalues_mem_Icc hΩ_comp hΩ_ne hf_cont hf_conv hw⟩

/-- Companion Rademacher a.e. differentiability of `legendreGrad` on `EuclideanSpace ℝ (Fin d)`
(`appendices/liftedHessians.tex:331`). -/
theorem legendreGrad_ae_differentiableAt {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hφ_cont : ContinuousOn φ Ω)
    (hφ_sc : StrongConvexOn Ω lam φ) (hlam : 0 < lam) :
    ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (legendreGrad Ω φ hΩ_comp hΩ_ne hφ_cont hφ_sc hlam) p :=
  (legendreGrad_lipschitzWith hΩ_comp hΩ_ne hφ_cont hφ_sc hlam).ae_differentiableAt

end EuclideanSpace

end LaguerreLaplacian.Analysis
