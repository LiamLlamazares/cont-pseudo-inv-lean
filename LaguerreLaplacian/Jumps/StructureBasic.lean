/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase4External
public import LaguerreLaplacian.Jumps.Forms

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Tear Structure Parts (a)--(c) (`lem:jump-structure`)

Proves Parts (a), (b), and (c) of `lem:jump-structure`
(`sections/discontinuoustransport.tex:123-143`, `appendices/liftedHessians.tex:10-118`):

- **Helper (`ae_nonneg_of_forall_testFun_integral_nonneg`):** a bounded measurable function on an
  open set of finite measure whose integral against every nonnegative test function is nonnegative
  is nonnegative almost everywhere.
- **Part (a):** strong convexity of `φ`, `lam⁻¹`-Lipschitzness of `G = ∇φ*`, `Lam⁻¹`-expansivity
  on each `Y_l`, openness & disjointness of `Ω_l = G(int Y_l)`, `C^{1,1}` regularity of `φ` on
  each `Ω_l`, and a.e. Hessian bounds `lam I ≤ H ≤ Lam I` on `int Ω \ Σ`.
- **Part (b):** the global convex Lipschitz extension `Φ(x) = max_{p ∈ supp ν} (⟪x, p⟫ - φ*(p))`,
  agreement `Φ = φ` on `Ω`, finite-closure covering `Ω ⊆ ⋃_l closure Ω_l`, exact subdifferential
  formula `∂Φ(x) = conv { ∇φ_l(x) : x ∈ closure Ω_l }`, tear characterizations (`Σ = int Ω \ D`,
  `volume Σ = 0`, `x ∈ Σ ↔ 2 ≤ (activeClosures x).card`), `closure Ω_i ∩ closure Ω_j ⊆ closure Σ`,
  and segment characterization of preimages of `Σ \ J`.
- **Part (c):** `μHE[d - 2] { x ∈ Ω | 3 ≤ (activeClosures x).card } < ⊤` via an explicit
  2D isometric triangle area bound and `EXT-GMT-2` (`ext_alberti_ambrosio_cannarsa`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Manifold Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section AuxiliaryAnalysis

/-- On an open set `U ⊂ ℝ^d` of finite volume, a bounded measurable function `f` whose integral
against every nonnegative smooth test function `χ ∈ 𝓓(U, ℝ)` is nonnegative is nonnegative a.e. -/
lemma ae_nonneg_of_forall_testFun_integral_nonneg {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_fin : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : ∀ x ∈ (U : Set _), |f x| ≤ M)
    (hnonneg : ∀ χ : 𝓓(U, ℝ), (∀ x, 0 ≤ χ x) →
      0 ≤ ∫ x in (U : Set _), χ x * f x ∂volume) :
    ∀ᵐ x ∂volume.restrict (U : Set _), 0 ≤ f x := by
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ x ∈ (U : Set _), |f x| ≤ M' := fun x hx => (hM x hx).trans (le_max_left M 0)
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simp [hU_fin]⟩
  have hf_int : Integrable f (volume.restrict (U : Set _)) := by
    refine MemLp.integrable one_le_two ?_
    refine MemLp.of_bound hf_meas.aestronglyMeasurable M' ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simpa [Real.norm_eq_abs] using hM' x hx
  -- Step 1: For every compact `K ⊆ U`, `0 ≤ ∫ x in K, f x ∂volume`.
  have hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ (U : Set _) →
      0 ≤ ∫ x in K, f x ∂volume := by
    intro K hK hKU
    obtain ⟨δ₁, hδ₁_pos, hKδ₁⟩ := hK.exists_isCompact_cthickening
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hδ_sub : Metric.cthickening δ K ⊆ (U : Set _) :=
      (Metric.cthickening_mono (min_le_right δ₁ δ₂) K).trans hδ₂_sub
    have hKδ_comp : IsCompact (Metric.cthickening δ K) :=
      hKδ₁.of_isClosed_subset Metric.isClosed_cthickening
        (Metric.cthickening_mono (min_le_left δ₁ δ₂) K)
    obtain ⟨u, _, u_pos, u_lim⟩ := exists_seq_strictAnti_tendsto' hδ_pos
    have hex : ∀ n : ℕ, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Function.support g = Metric.thickening (u n) K ∧
        ContDiff ℝ ∞ g ∧
        Set.range g ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ K, g x = 1 := by
      intro n
      obtain ⟨g, hg_sm, hg_rng, hg_supp, hg_eq1⟩ :=
        exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening (u_pos n).1 K)
      exact ⟨g, hg_supp, hg_sm.contDiff, hg_rng, fun x hx => (hg_eq1 x).1 hx⟩
    choose g g_supp g_diff g_range g_eq1 using hex
    have hg_tsupp : ∀ n, tsupport (g n) ⊆ Metric.cthickening δ K := fun n => by
      refine closure_minimal ?_ Metric.isClosed_cthickening
      rw [g_supp n]
      exact Metric.thickening_subset_cthickening_of_le (u_pos n).2.le K
    have hg_nonneg : ∀ n x, 0 ≤ g n x := fun n x => (g_range n (Set.mem_range_self x)).1
    have hg_le_one : ∀ n x, g n x ≤ 1 := fun n x => (g_range n (Set.mem_range_self x)).2
    have hstep_nn : ∀ n, 0 ≤ ∫ x in (U : Set _), g n x * f x ∂volume := by
      intro n
      let χ : 𝓓(U, ℝ) :=
        { toFun := g n
          contDiff' := g_diff n
          hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hKδ_comp
            (subset_closure.trans (hg_tsupp n))
          tsupport_subset' := (hg_tsupp n).trans hδ_sub }
      exact hnonneg χ (hg_nonneg n)
    have htend : Tendsto (fun n => ∫ x in (U : Set _), g n x * f x ∂volume) atTop
        (𝓝 (∫ x in K, f x ∂volume)) := by
      have hK_eq : ∫ x in K, f x ∂volume =
          ∫ x in (U : Set _), K.indicator f x ∂volume := by
        rw [setIntegral_indicator hK.measurableSet, Set.inter_eq_self_of_subset_right hKU]
      rw [hK_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ => M') ?_ ?_ ?_ ?_
      · intro n
        exact ((g_diff n).continuous.aestronglyMeasurable).mul hf_meas.aestronglyMeasurable
      · exact integrable_const M'
      · intro n
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg n x)]
        calc g n x * |f x| ≤ 1 * M' :=
              mul_le_mul (hg_le_one n x) (hM' x hx) (abs_nonneg _) zero_le_one
          _ = M' := one_mul M'
      · filter_upwards with x
        by_cases hxK : x ∈ K
        · simp only [Set.indicator_of_mem hxK]
          have h1 : ∀ n, g n x * f x = f x := fun n => by rw [g_eq1 n x hxK, one_mul]
          simp_rw [h1]
          exact tendsto_const_nhds
        · simp only [Set.indicator_of_notMem hxK]
          apply tendsto_const_nhds.congr'
          obtain ⟨ε, hε_pos, hε⟩ : ∃ ε, 0 < ε ∧ x ∉ Metric.thickening ε K := by
            rw [← hK.isClosed.closure_eq, Metric.closure_eq_iInter_thickening K] at hxK
            simpa using hxK
          filter_upwards [(tendsto_order.1 u_lim).2 ε hε_pos] with n hn
          have h0 : g n x = 0 := by
            rw [← Function.notMem_support, g_supp n]
            contrapose hε
            exact Metric.thickening_mono hn.le K hε
          simp [h0]
    exact ge_of_tendsto htend (Eventually.of_forall hstep_nn)
  -- Step 2: Upgrade from compact `K ⊆ U` to arbitrary measurable sets via inner regularity.
  refine ae_nonneg_of_forall_setIntegral_nonneg hf_int fun s hs _ => ?_
  rw [Measure.restrict_restrict hs]
  have hsU_meas : MeasurableSet (s ∩ (U : Set _)) := hs.inter U.isOpen.measurableSet
  have hsU_fin : volume (s ∩ (U : Set _)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt hU_fin).ne
  by_contra hlt
  push Not at hlt
  set I := ∫ x in s ∩ (U : Set _), f x ∂volume
  have hI_neg : I < 0 := hlt
  set ε : ℝ := (-I) / (2 * (M' + 1))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hI_neg) (by positivity)
  obtain ⟨K, hK_sub, hK_comp, hK_diff⟩ :=
    hsU_meas.exists_isCompact_sdiff_lt hsU_fin (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hKU : K ⊆ (U : Set _) := hK_sub.trans Set.inter_subset_right
  have hK_nn : 0 ≤ ∫ x in K, f x ∂volume := hcompact K hK_comp hKU
  have hdiff_meas : MeasurableSet ((s ∩ (U : Set _)) \ K) := hsU_meas.diff hK_comp.measurableSet
  have hsplit : s ∩ (U : Set _) = K ∪ ((s ∩ (U : Set _)) \ K) :=
    (Set.union_sdiff_cancel hK_sub).symm
  have hdisj : Disjoint K ((s ∩ (U : Set _)) \ K) := disjoint_sdiff_self_right
  have hf_int_sU : IntegrableOn f (s ∩ (U : Set _)) volume :=
    IntegrableOn.mono_set hf_int Set.inter_subset_right
  have hadd : I = (∫ x in K, f x ∂volume) + ∫ x in (s ∩ (U : Set _)) \ K, f x ∂volume := by
    change ∫ x in s ∩ (U : Set _), f x ∂volume = _
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj hdiff_meas
      (hf_int_sU.mono_set hK_sub) (hf_int_sU.mono_set Set.sdiff_subset)
  have hdiff_le : |∫ x in (s ∩ (U : Set _)) \ K, f x ∂volume| ≤
      M' * (volume ((s ∩ (U : Set _)) \ K)).toReal := by
    have h1 : ‖∫ x in (s ∩ (U : Set _)) \ K, f x ∂volume‖ ≤
        ∫ x in (s ∩ (U : Set _)) \ K, M' ∂volume := by
      calc ‖∫ x in (s ∩ (U : Set _)) \ K, f x ∂volume‖
          ≤ ∫ x in (s ∩ (U : Set _)) \ K, ‖f x‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ x in (s ∩ (U : Set _)) \ K, M' ∂volume := by
            refine setIntegral_mono_on (hf_int_sU.mono_set Set.sdiff_subset).norm
              (integrableOn_const (hs := ((measure_mono Set.sdiff_subset).trans_lt
                (lt_top_iff_ne_top.mpr hsU_fin)).ne)) hdiff_meas fun x hx => ?_
            simpa [Real.norm_eq_abs] using hM' x hx.1.2
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at h1
    exact h1
  have hvol_lt : (volume ((s ∩ (U : Set _)) \ K)).toReal < ε := by
    have hfin : volume ((s ∩ (U : Set _)) \ K) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hsU_fin)).ne
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hK_diff
    rwa [ENNReal.toReal_ofReal hε_pos.le] at this
  have hbound : M' * (volume ((s ∩ (U : Set _)) \ K)).toReal ≤ -I / 2 := by
    have hle1 : M' * (volume ((s ∩ (U : Set _)) \ K)).toReal ≤ M' * ε :=
      mul_le_mul_of_nonneg_left hvol_lt.le hM'_nn
    have hle2 : M' * ε ≤ (M' + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
    have heq : (M' + 1) * ε = -I / 2 := by
      dsimp only [ε]
      field_simp [show M' + 1 ≠ 0 by positivity]
    linarith
  have hneg : -(∫ x in (s ∩ (U : Set _)) \ K, f x ∂volume) ≤ -I / 2 :=
    (neg_le_abs _).trans (hdiff_le.trans hbound)
  linarith

/-- If `g : ℝ^d → ℝ^d` is `L`-Lipschitz on an open set `U`, then `‖fderiv ℝ g x‖ ≤ L` for every
`x ∈ U`. -/
lemma norm_fderiv_le_of_lipschitzOnWith_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hg : LipschitzOnWith L g U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ‖fderiv ℝ g x‖ ≤ L := by
  by_cases hdiff : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun v => ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => x + t • v
    have hγ : HasDerivAt γ v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
      rw [one_smul] at h1
      simpa [γ] using h1.const_add x
    have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x v) 0 := by
      have h0 : γ 0 = x := by simp [γ]
      have hf : HasFDerivAt g (fderiv ℝ g x) (γ 0) := by rw [h0]; exact hdiff.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hγ
    have hslope : Tendsto (fun t : ℝ => ‖t⁻¹ • (g (x + t • v) - g x)‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖fderiv ℝ g x v‖) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht => ne_of_gt ht
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
      have h2 := h1.norm
      simpa [slope_def_module, γ] using h2
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (g (x + t • v) - g x)‖ ≤ (L : ℝ) * ‖v‖ := by
      have hcont : ContinuousAt γ 0 := hγ.continuousAt
      have hγ0 : γ 0 = x := by simp [γ]
      have hmem : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcont.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hx)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t htU htpos
      have htpos' : (0 : ℝ) < t := htpos
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos'.le)]
      have hlip := hg.dist_le_mul (x + t • v) htU x hx
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos'.le] at hlip
      calc t⁻¹ * ‖g (x + t • v) - g x‖
          ≤ t⁻¹ * ((L : ℝ) * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr htpos'.le)
        _ = (L : ℝ) * ‖v‖ := by field_simp [htpos'.ne']
    exact le_of_tendsto hslope hev
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    exact L.coe_nonneg

/-- Convexity of the subdifferential `convexSubdiffOn Ω f x`. -/
lemma convex_convexSubdiffOn {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (convexSubdiffOn Ω f x) := by
  intro p hp q hq a b ha hb hab
  refine ⟨hp.1, fun y hy => ?_⟩
  have h1 := hp.2 y hy
  have h2 := hq.2 y hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hfx : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
  have hfy : f y = a * f y + b * f y := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- For a globally convex function `Φ : ℝ^d → ℝ`, any subgradient on an open neighborhood `U` of
`x` is a global subgradient on `Set.univ`. -/
lemma convexSubdiffOn_univ_of_open {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x p : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hp : p ∈ convexSubdiffOn U Φ x) :
    p ∈ convexSubdiffOn Set.univ Φ x := by
  refine ⟨Set.mem_univ x, fun z _ => ?_⟩
  by_cases hzx : z = x
  · subst hzx; simp
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
    have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    set t : ℝ := min 1 (r / (2 * ‖z - x‖))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hr_pos (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    set y : EuclideanSpace ℝ (Fin d) := (1 - t) • x + t • z
    have hy_sub : y - x = t • (z - x) := by dsimp only [y]; module
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le2 : t ≤ r / (2 * ‖z - x‖) := min_le_right _ _
      calc t * ‖z - x‖ ≤ (r / (2 * ‖z - x‖)) * ‖z - x‖ :=
            mul_le_mul_of_nonneg_right ht_le2 hnorm_pos.le
        _ = r / 2 := by field_simp [hnorm_pos.ne']
        _ < r := by linarith
    have hloc := hp.2 y (hr_sub hy_ball)
    rw [hy_sub, real_inner_smul_right] at hloc
    have hconv := hΦ.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht_le1) ht_pos.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hmul : t * ⟪p, z - x⟫ ≤ t * (Φ z - Φ x) := by linarith
    have hle := le_of_mul_le_mul_left hmul ht_pos
    linarith

/-- Lower bound on the 2-dimensional Hausdorff measure of a non-collinear triangle
`convexHull ℝ {p, q, r}` in `ℝ^d` (`d ≥ 2`), together with `vectorSpan` finrank `≥ 2`. -/
lemma triangle_hausdorff_two_ge {d : ℕ} {p q r : EuclideanSpace ℝ (Fin d)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d)))) :
    let u := q - p
    let v := r - p
    let area2 := Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)
    0 < area2 ∧
    2 ≤ Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({p, q, r} : Set _))) ∧
    ENNReal.ofReal (area2 / 4) ≤
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin d))) (convexHull ℝ ({p, q, r} : Set _)) := by
  intro u v area2
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hnc
    have hqp : q = p := sub_eq_zero.mp hu0
    rw [hqp]
    have hpair : ({p, p, r} : Set (EuclideanSpace ℝ (Fin d))) = {p, r} := by
      ext z; simp
    rw [hpair]
    exact collinear_pair ℝ p r
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set α : ℝ := ⟪v, u⟫ / ‖u‖ ^ 2
  set w : EuclideanSpace ℝ (Fin d) := v - α • u
  have hwu : ⟪w, u⟫ = 0 := by
    dsimp only [w, α]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hnc
    have hv_eq : v = α • u := sub_eq_zero.mp hw0
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, u, fun z hz => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hzp | hzq | hzr
    · exact ⟨0, by simp [hzp]⟩
    · exact ⟨1, by simp [hzq, u]⟩
    · refine ⟨α, ?_⟩
      change z = α • u + p
      have : z - p = α • u := by rw [hzr]; exact hv_eq
      rw [← this, sub_add_cancel]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hnorm_w_sq : ‖u‖ ^ 2 * ‖w‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖v‖ ^ 2 - 2 * α * ⟪v, u⟫ + α ^ 2 * ‖u‖ ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hcomm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
    rw [h1, hcomm]
    dsimp only [α]
    rw [hcomm]
    field_simp [hu_pos.ne']
    ring
  have harea2_eq : area2 = ‖u‖ * ‖w‖ := by
    dsimp only [area2]
    rw [← hnorm_w_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg hu_pos.le hw_pos.le)]
  have harea2_pos : 0 < area2 := by rw [harea2_eq]; positivity
  -- Orthonormal pair `e₀, e₁` spanning the triangle plane.
  set e₀ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  set e₁ : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    rw [real_inner_smul_left, real_inner_smul_right, ← real_inner_comm u w, hwu, mul_zero, mul_zero]
  -- `vectorSpan` finrank ≥ 2: `u` and `w` lie in `vectorSpan ℝ (convexHull ℝ {p, q, r})` and are
  -- linearly independent.
  have hfinrank : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({p, q, r} : Set _))) := by
    set S := vectorSpan ℝ (convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d))))
    have hp_mem : p ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hq_mem : q ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hr_mem : r ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hu_S : u ∈ S := vsub_mem_vectorSpan ℝ hq_mem hp_mem
    have hv_S : v ∈ S := vsub_mem_vectorSpan ℝ hr_mem hp_mem
    have hw_S : w ∈ S := S.sub_mem hv_S (S.smul_mem α hu_S)
    let f : Fin 2 → S := ![⟨u, hu_S⟩, ⟨w, hw_S⟩]
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : c 0 • u + c 1 • w = 0 := by
        have hsum := congrArg Subtype.val hc
        simpa [f, Fin.sum_univ_two] using hsum
      have h0 : c 0 = 0 := by
        have hdot := congrArg (fun z => ⟪z, u⟫) hval
        simp only [inner_add_left, real_inner_smul_left, hwu, mul_zero, add_zero,
          inner_zero_left, real_inner_self_eq_norm_sq] at hdot
        exact (mul_eq_zero.mp hdot).resolve_right (pow_ne_zero 2 hu_pos.ne')
      have h1 : c 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hval
        exact (smul_eq_zero.mp hval).resolve_right hw_ne
      intro i
      fin_cases i <;> assumption
    have := hli.fintype_card_le_finrank
    simpa using this
  -- Isometric embedding `ι : ℝ² → ℝ^d` and upper-triangular linear map `L : ℝ² →ₗ[ℝ] ℝ²`.
  let ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
    fun t => p + t.ofLp 0 • e₀ + t.ofLp 1 • e₁
  have hι_iso : Isometry ι := by
    rw [isometry_iff_dist_eq]
    intro t s
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : ι t - ι s = (t.ofLp 0 - s.ofLp 0) • e₀ + (t.ofLp 1 - s.ofLp 1) • e₁ := by
      dsimp only [ι]; module
    have hsq : ‖ι t - ι s‖ ^ 2 = ‖t - s‖ ^ 2 := by
      have hn0 : ‖(t.ofLp 0 - s.ofLp 0) • e₀‖ = |t.ofLp 0 - s.ofLp 0| := by
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      have hn1 : ‖(t.ofLp 1 - s.ofLp 1) • e₁‖ = |t.ofLp 1 - s.ofLp 1| := by
        rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
      rw [hdiff, norm_add_sq_real, hn0, hn1, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, he₀₁, mul_zero, mul_zero, mul_zero, add_zero]
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (ι t - ι s), norm_nonneg (t - s)]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![‖u‖, ⟪v, u⟫ / ‖u‖; 0, ‖w‖]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin M
  have hL_apply : ∀ t : EuclideanSpace ℝ (Fin 2),
      (L t).ofLp 0 = ‖u‖ * t.ofLp 0 + (⟪v, u⟫ / ‖u‖) * t.ofLp 1 ∧
      (L t).ofLp 1 = ‖w‖ * t.ofLp 1 := by
    intro t
    constructor <;>
    · simp [L, M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hιL : ∀ t : EuclideanSpace ℝ (Fin 2),
      ι (L t) = (1 - t.ofLp 0 - t.ofLp 1) • p + t.ofLp 0 • q + t.ofLp 1 • r := by
    intro t
    obtain ⟨h0, h1⟩ := hL_apply t
    dsimp only [ι]
    rw [h0, h1]
    have hu_eq : ‖u‖ • e₀ = u := by
      dsimp only [e₀]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hw_eq : ‖w‖ • e₁ = w := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hα_eq : (⟪v, u⟫ / ‖u‖) • e₀ = α • u := by
      dsimp only [e₀, α]
      rw [smul_smul]
      congr 1
      field_simp [hu_pos.ne']
    have hv_decomp : α • u + w = v := by dsimp only [w]; abel
    have hmain : (‖u‖ * t.ofLp 0 + (⟪v, u⟫ / ‖u‖) * t.ofLp 1) • e₀ + (‖w‖ * t.ofLp 1) • e₁ =
        t.ofLp 0 • u + t.ofLp 1 • v := by
      calc (‖u‖ * t.ofLp 0 + (⟪v, u⟫ / ‖u‖) * t.ofLp 1) • e₀ + (‖w‖ * t.ofLp 1) • e₁
          = t.ofLp 0 • (‖u‖ • e₀) + t.ofLp 1 • ((⟪v, u⟫ / ‖u‖) • e₀ + ‖w‖ • e₁) := by
              rw [add_smul, mul_comm ‖u‖, mul_smul, mul_comm (⟪v, u⟫ / ‖u‖), mul_smul,
                mul_comm ‖w‖, mul_smul, smul_add, add_assoc]
        _ = t.ofLp 0 • u + t.ofLp 1 • v := by rw [hu_eq, hα_eq, hw_eq, hv_decomp]
    rw [add_assoc, hmain]
    dsimp only [u, v]
    module
  -- Quarter square `Q = [0, 1/2] × [0, 1/2]` in `ℝ²` maps into `convexHull ℝ {p, q, r}`.
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    { t | t.ofLp 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ t.ofLp 1 ∈ Set.Icc (0 : ℝ) (1 / 2) }
  have hQ_sub : ι '' (L '' Q) ⊆ convexHull ℝ ({p, q, r} : Set _) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [hιL t]
    have hp_mem : p ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hq_mem : q ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have hr_mem : r ∈ convexHull ℝ ({p, q, r} : Set _) := subset_convexHull ℝ _ (by simp)
    have h0 : 0 ≤ t.ofLp 0 := ht.1.1
    have h1 : 0 ≤ t.ofLp 1 := ht.2.1
    have h2 : 0 ≤ 1 - t.ofLp 0 - t.ofLp 1 := by linarith [ht.1.2, ht.2.2]
    have hconv := convex_convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d)))
    have h12 : t.ofLp 0 + t.ofLp 1 ≤ 1 := by linarith [ht.1.2, ht.2.2]
    by_cases hsum0 : t.ofLp 0 + t.ofLp 1 = 0
    · have ht0 : t.ofLp 0 = 0 := by linarith
      have ht1 : t.ofLp 1 = 0 := by linarith
      simpa [ht0, ht1] using hp_mem
    · have hsum_pos : 0 < t.ofLp 0 + t.ofLp 1 := lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hsum0)
      set s := t.ofLp 0 + t.ofLp 1
      have hqr : (t.ofLp 0 / s) • q + (t.ofLp 1 / s) • r ∈ convexHull ℝ ({p, q, r} : Set _) :=
        hconv hq_mem hr_mem (div_nonneg h0 hsum_pos.le) (div_nonneg h1 hsum_pos.le)
          (by rw [← add_div]; exact div_self hsum_pos.ne')
      have hall : (1 - s) • p + s • ((t.ofLp 0 / s) • q + (t.ofLp 1 / s) • r) ∈
          convexHull ℝ ({p, q, r} : Set _) :=
        hconv hp_mem hqr (sub_nonneg.mpr h12) hsum_pos.le (sub_add_cancel 1 s)
      convert hall using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
        mul_div_cancel₀ _ hsum_pos.ne']
      dsimp only [s]
      module
  have hdet_L : LinearMap.det L = area2 := by
    have h1 : LinearMap.det L = M.det := by
      let hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix hb]
      congr 1
      ext i j
      simp [L, hb, LinearMap.toMatrix_apply, Matrix.toEuclideanLin, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, Matrix.toLpLin_apply, Matrix.mulVec_single]
    rw [h1, Matrix.det_fin_two]
    simp [M, harea2_eq]
  have hvol_Q : volume Q = ENNReal.ofReal (1 / 4 : ℝ) := by
    have hpre : Q = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) (1 / 2)) := by
      ext t
      simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
      · intro h
        exact ⟨h 0, h 1⟩
    have hvol_eq : volume Q =
        volume (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) (1 / 2))) := by
      rw [hpre]
      exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
    rw [hvol_eq, volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero, Fin.prod_univ_two,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hmeas_ge : ENNReal.ofReal (area2 / 4) ≤
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin d))) (convexHull ℝ ({p, q, r} : Set _)) := by
    calc ENNReal.ofReal (area2 / 4)
        = ENNReal.ofReal |LinearMap.det L| * volume Q := by
            rw [hdet_L, abs_of_pos harea2_pos, hvol_Q, ← ENNReal.ofReal_mul harea2_pos.le]
            ring_nf
      _ = volume (L '' Q) := (Measure.addHaar_image_linearMap volume L Q).symm
      _ = (μHE[2] : Measure (EuclideanSpace ℝ (Fin 2))) (L '' Q) := by
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
      _ = (μHE[2] : Measure (EuclideanSpace ℝ (Fin d))) (ι '' (L '' Q)) :=
            (hι_iso.euclideanHausdorffMeasure_image (L '' Q)).symm
      _ ≤ (μHE[2] : Measure (EuclideanSpace ℝ (Fin d))) (convexHull ℝ ({p, q, r} : Set _)) :=
            measure_mono hQ_sub
  exact ⟨harea2_pos, hfinrank, hmeas_ge⟩

end AuxiliaryAnalysis

section JumpStructurePartsABC

variable {d k : ℕ}
variable {S : SourceData d}
variable {Y : Set (EuclideanSpace ℝ (Fin d))}
variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}
variable {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
variable {lam Lam : ℝ}

/-- Global convex Lipschitz extension `Φ(x) = max_{p ∈ supp ν} (⟪x, p⟫ - φ*(p))`
(`appendices/liftedHessians.tex:57`, eq. `eq:convex-extension`). -/
noncomputable def jumpConvexExt
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p => ⟪x, p⟫ - legendreConj Ω φ p) '' ν.support)

/-- Strong convexity of `φ` on `S.Ω` from `JumpTransportHypotheses` (`EXT-CVX-3b`). -/
lemma jump_strongConvexOn (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    StrongConvexOn S.Ω lam φ :=
  (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    (hφ.continuous hY hν).continuousOn lam).mp hJ.distHessian_lower

/-- `G = ∇φ*` agrees everywhere with `legendreGrad S.Ω φ ...`. -/
lemma jump_G_eq_legendreGrad (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (p : EuclideanSpace ℝ (Fin d)) :
    gradient (legendreConj S.Ω φ) p =
      legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos p :=
  gradient_legendreConj S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
    (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos p

/-- `∇φ*(p) ∈ S.Ω` for every `p ∈ ℝ^d`. -/
lemma jump_mapsTo_G (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (p : EuclideanSpace ℝ (Fin d)) :
    gradient (legendreConj S.Ω φ) p ∈ S.Ω := by
  rw [jump_G_eq_legendreGrad hY hν hφ hJ p]
  exact legendreGrad_mem S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
    (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos p

/-- `∇φ*` is globally `lam⁻¹`-Lipschitz on `ℝ^d`. -/
lemma jump_lipschitz_G (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr hJ.lam_pos.le⟩ (gradient (legendreConj S.Ω φ)) := by
  have heq : gradient (legendreConj S.Ω φ) =
      legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos :=
    funext (jump_G_eq_legendreGrad hY hν hφ hJ)
  rw [heq]
  exact legendreGrad_lipschitzWith S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
    (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos

/-- Lower bi-Lipschitz bound (`eq:bilipschitz-Y`): `Lam⁻¹ * dist p q ≤ dist (G p) (G q)`
on `Y_l`. -/
lemma jump_lower_lipschitz_G_on_Y
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (l : Fin k) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Y_comp l) (hq : q ∈ Y_comp l) :
    Lam⁻¹ * dist p q ≤
      dist (gradient (legendreConj S.Ω φ) p) (gradient (legendreConj S.Ω φ) q) := by
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hpq : ‖p - q‖ = 0
  · rw [hpq, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq)
    have hmon := hJ.piecewise_monotone l p hp q hq
    have hcs := real_inner_le_norm
      (gradient (legendreConj S.Ω φ) p - gradient (legendreConj S.Ω φ) q) (p - q)
    have hmul : ‖p - q‖ * (Lam⁻¹ * ‖p - q‖) ≤
        ‖p - q‖ * ‖gradient (legendreConj S.Ω φ) p - gradient (legendreConj S.Ω φ) q‖ := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Injectivity of `G = ∇φ*` on each `Y_l`. -/
lemma jump_injOn_G_on_Y (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    Set.InjOn (gradient (legendreConj S.Ω φ)) (Y_comp l) := by
  intro p hp q hq heq
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  have hle := jump_lower_lipschitz_G_on_Y hJ l hp hq
  rw [heq, dist_self] at hle
  exact dist_le_zero.mp (nonpos_of_mul_nonpos_right hle (inv_pos.mpr hLam_pos))

/-- Each component region `Ω_l = G(int Y_l)` is open (`EXT-GMT-1` Invariance of Domain). -/
lemma jump_isOpen_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    IsOpen (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) :=
  ext_invariance_of_domain isOpen_interior
    (jump_lipschitz_G hY hν hφ hJ).continuous.continuousOn
    ((jump_injOn_G_on_Y hJ l).mono interior_subset)

/-- Each component region `Ω_l` lies in `interior S.Ω`. -/
lemma jump_componentRegion_subset_interior (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l ⊆ interior S.Ω :=
  interior_maximal (by rintro _ ⟨p, _, rfl⟩; exact jump_mapsTo_G hY hν hφ hJ p)
    (jump_isOpen_componentRegion hY hν hφ hJ l)

/-- `G(Y_l) = closure Ω_l`. -/
lemma jump_image_Y_eq_closure_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    gradient (legendreConj S.Ω φ) '' Y_comp l =
      closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) := by
  have hcont := (jump_lipschitz_G hY hν hφ hJ).continuous
  apply Set.Subset.antisymm
  · rw [← hJ.closure_interior_Y l]
    exact image_closure_subset_closure_image hcont
  · exact closure_minimal (Set.image_mono interior_subset)
      ((hJ.isCompact_Y l).image hcont).isClosed

/-- Subgradient inverse characterization (`eq:subgradient-inverse`): for `x ∈ S.Ω`,
`p ∈ ∂(φ + χ_Ω)(x) ↔ G p = x`. -/
lemma jump_mem_convexSubdiffOn_Ω_iff (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ convexSubdiffOn S.Ω φ x ↔ gradient (legendreConj S.Ω φ) p = x := by
  simp only [convexSubdiffOn, Set.mem_ofPred_eq, hx, true_and]
  rw [jump_G_eq_legendreGrad hY hν hφ hJ p]
  exact subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω
    (hφ.continuous hY hν).continuousOn (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos hx p

/-- For `x ∈ interior S.Ω`, `convexSubdiffOn (interior S.Ω) φ x = convexSubdiffOn S.Ω φ x`. -/
lemma jump_convexSubdiffOn_interior_eq (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    convexSubdiffOn (interior S.Ω) φ x = convexSubdiffOn S.Ω φ x := by
  ext p
  simp only [convexSubdiffOn, Set.mem_ofPred_eq, hx, interior_subset hx, true_and]
  constructor
  · intro h y hy
    have hclos : closure (interior S.Ω) = S.Ω := by
      rw [S.convex_Ω.closure_interior_eq_closure_of_nonempty_interior S.nonempty_interior_Ω,
        S.isCompact_Ω.isClosed.closure_eq]
    have hcont : Continuous (fun z => φ z - (φ x + ⟪p, z - x⟫)) := by
      have hφc := hφ.continuous hY hν
      fun_prop
    have hclosed : IsClosed { z | 0 ≤ φ z - (φ x + ⟪p, z - x⟫) } :=
      isClosed_le continuous_const hcont
    have hsub : closure (interior S.Ω) ⊆ { z | 0 ≤ φ z - (φ x + ⟪p, z - x⟫) } :=
      closure_minimal (fun z hz => sub_nonneg.mpr (h z hz)) hclosed
    rw [hclos] at hsub
    exact sub_nonneg.mp (hsub hy)
  · intro h y hy
    exact h y (interior_subset hy)

/-- For `p ∈ interior (Y_comp l)`, the subdifferential of `φ` at `x = G p` is `{p}`. -/
lemma jump_convexSubdiffOn_eq_singleton_of_mem_interior_Y (hY : IsCompact Y)
    [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {l : Fin k} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior (Y_comp l)) :
    convexSubdiffOn S.Ω φ (gradient (legendreConj S.Ω φ) p) = {p} := by
  set G := gradient (legendreConj S.Ω φ)
  have hxΩ : G p ∈ S.Ω := jump_mapsTo_G hY hν hφ hJ p
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hq
    by_contra hqp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
    set t : ℝ := min 1 (r / (2 * ‖q - p‖))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hr_pos (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    set q' : EuclideanSpace ℝ (Fin d) := (1 - t) • p + t • q
    have hq'_sub : q' - p = t • (q - p) := by dsimp only [q']; module
    have hq'_in : q' ∈ interior (Y_comp l) := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, hq'_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le2 : t ≤ r / (2 * ‖q - p‖) := min_le_right _ _
      calc t * ‖q - p‖ ≤ (r / (2 * ‖q - p‖)) * ‖q - p‖ :=
            mul_le_mul_of_nonneg_right ht_le2 hnorm_pos.le
        _ = r / 2 := by field_simp [hnorm_pos.ne']
        _ < r := by linarith
    have hp_sub : p ∈ convexSubdiffOn S.Ω φ (G p) :=
      (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ hxΩ p).mpr rfl
    have hq'_subdiff : q' ∈ convexSubdiffOn S.Ω φ (G p) :=
      convex_convexSubdiffOn S.Ω φ (G p) hp_sub hq (sub_nonneg.mpr ht_le1) ht_pos.le
        (sub_add_cancel 1 t)
    have hGq' : G q' = G p := (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ hxΩ q').mp hq'_subdiff
    have hq'_eq : q' = p :=
      jump_injOn_G_on_Y hJ l (interior_subset hq'_in) (interior_subset hp) hGq'
    have hzero : t • (q - p) = 0 := by rw [← hq'_sub, hq'_eq, sub_self]
    exact hqp (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht_pos.ne'))
  · intro hqp
    rw [hqp]
    exact (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ hxΩ p).mpr rfl

/-- Any preimage of `Ω_l` under `G` lies in `interior (Y_comp l) ⊆ Y_comp l`. -/
lemma jump_preimage_componentRegion_subset (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (l : Fin k) (p : EuclideanSpace ℝ (Fin d))
    (hp : gradient (legendreConj S.Ω φ) p ∈
      componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) :
    p ∈ Y_comp l := by
  rcases hp with ⟨p₀, hp₀, hGp⟩
  have hxΩ : gradient (legendreConj S.Ω φ) p₀ ∈ S.Ω := jump_mapsTo_G hY hν hφ hJ p₀
  have hmem : p ∈ convexSubdiffOn S.Ω φ (gradient (legendreConj S.Ω φ) p₀) :=
    (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ hxΩ p).mpr hGp.symm
  rw [jump_convexSubdiffOn_eq_singleton_of_mem_interior_Y hY hν hφ hJ hp₀] at hmem
  rw [Set.mem_singleton_iff.mp hmem]
  exact interior_subset hp₀

/-- The open component regions `Ω_l` are pairwise disjoint. -/
lemma jump_pairwise_disjoint_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    Pairwise (Function.onFun Disjoint
      (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp)) := by
  intro i j hij
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ hxj
  have hpj : p ∈ Y_comp j := jump_preimage_componentRegion_subset hY hν hφ hJ j p hxj
  exact Set.disjoint_left.mp (hJ.disjoint_Y hij) (interior_subset hp) hpj

/-- At every `x ∈ Ω_l`, `φ` has Fréchet gradient `p ∈ interior (Y_comp l)` with `G p = x`. -/
lemma jump_hasGradientAt_of_mem_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {l : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) :
    ∃ p ∈ interior (Y_comp l), HasGradientAt φ p x ∧ gradient (legendreConj S.Ω φ) p = x := by
  rcases hx with ⟨p, hp, rfl⟩
  have hx_int : gradient (legendreConj S.Ω φ) p ∈ interior S.Ω :=
    jump_componentRegion_subset_interior hY hν hφ hJ l ⟨p, hp, rfl⟩
  have hsing : convexSubdiffOn (interior S.Ω) φ (gradient (legendreConj S.Ω φ) p) = {p} := by
    rw [jump_convexSubdiffOn_interior_eq hY hν hφ hx_int]
    exact jump_convexSubdiffOn_eq_singleton_of_mem_interior_Y hY hν hφ hJ hp
  have hgrad : HasGradientAt φ p (gradient (legendreConj S.Ω φ) p) :=
    (ext_convex_subdiff_singleton_iff_hasGradientAt isOpen_interior S.convex_Ω.interior
      (hφ.convexOn_interior hY hν) hx_int).mpr hsing
  exact ⟨p, hp, hgrad, rfl⟩

/-- `∇φ` maps `Ω_l` into `Y_comp l` and inverts `G = ∇φ*`. -/
lemma jump_gradient_on_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) :
    gradient φ x ∈ Y_comp l ∧ gradient (legendreConj S.Ω φ) (gradient φ x) = x := by
  obtain ⟨p, hp, hgrad, hGp⟩ := jump_hasGradientAt_of_mem_componentRegion hY hν hφ hJ hx
  rw [hgrad.gradient]
  exact ⟨interior_subset hp, hGp⟩

/-- `∇φ` is `Lam`-Lipschitz on each open component region `Ω_l`. -/
lemma jump_lipschitzOn_gradient_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    LipschitzOnWith (⟨Lam, (hJ.lam_pos.trans_le hJ.lam_le_Lam).le⟩ : ℝ≥0) (gradient φ)
      (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) := by
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  obtain ⟨hpx, hGpx⟩ := jump_gradient_on_componentRegion hY hν hφ hJ l hx
  obtain ⟨hpy, hGpy⟩ := jump_gradient_on_componentRegion hY hν hφ hJ l hy
  have hlo := jump_lower_lipschitz_G_on_Y hJ l hpx hpy
  rw [hGpx, hGpy] at hlo
  have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this

/-- `φ` is `C¹` on each open component region `Ω_l`. -/
lemma jump_contDiffOn_componentRegion (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    ContDiffOn ℝ 1 φ (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) := by
  set Ωl := componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l
  have hopen : IsOpen Ωl := jump_isOpen_componentRegion hY hν hφ hJ l
  have hdiff : ∀ x ∈ Ωl, DifferentiableAt ℝ φ x := fun x hx => by
    obtain ⟨_, _, hgrad, _⟩ := jump_hasGradientAt_of_mem_componentRegion hY hν hφ hJ hx
    exact hgrad.differentiableAt
  have h1 : (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
  refine ⟨fun x hx => (hdiff x hx).differentiableWithinAt, by simp, ?_⟩
  simp only [Nat.cast_zero, contDiffOn_zero]
  have hgrad_cont : ContinuousOn (gradient φ) Ωl :=
    (jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ l).continuousOn
  have heq : Set.EqOn (fderivWithin ℝ φ Ωl)
      (fun x => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x)) Ωl := by
    intro x hx
    rw [fderivWithin_of_isOpen hopen hx]
    obtain ⟨p, _, hgrad, _⟩ := jump_hasGradientAt_of_mem_componentRegion hY hν hφ hJ hx
    dsimp only
    rw [hgrad.gradient, hgrad.hasFDerivAt.fderiv]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
    hgrad_cont).congr heq

/-- Two-sided a.e. Hessian bounds `lam • 1 ≤ H ≤ Lam • 1` on `int Ω \ Σ`. -/
lemma jump_hessian_bounds_ae (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    ∀ᵐ x ∂volume.restrict
      (interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp),
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hbulk : interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp =
      ⋃ l, componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l := by
    ext x
    simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
    constructor
    · rintro ⟨hx, h⟩; exact h hx
    · rintro ⟨l, hl⟩
      exact ⟨jump_componentRegion_subset_interior hY hν hφ hJ l hl, fun _ => ⟨l, hl⟩⟩
  rw [hbulk, ae_restrict_iUnion_iff]
  intro l
  set Ωl := componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l
  have hopen : IsOpen Ωl := jump_isOpen_componentRegion hY hν hφ hJ l
  have hsub_int : Ωl ⊆ interior S.Ω := jump_componentRegion_subset_interior hY hν hφ hJ l
  have hfin : volume Ωl < ⊤ :=
    (measure_mono (hsub_int.trans interior_subset)).trans_lt S.isCompact_Ω.measure_lt_top
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ωl, hopen⟩
  have hLam_nn : 0 ≤ Lam := (hJ.lam_pos.trans_le hJ.lam_le_Lam).le
  have hlip := jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ l
  have h3d := ext_lipschitz_grad_distHessian U (jump_contDiffOn_componentRegion hY hν hφ hJ l) hlip
  -- For any fixed vector `v`, `lam * ‖v‖^2 ≤ ⟪v, H(x) v⟫` a.e. on `Ωl`.
  have hdir_ae : ∀ v : EuclideanSpace ℝ (Fin d),
      ∀ᵐ x ∂volume.restrict Ωl,
        lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ := by
    intro v
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ - lam * ‖v‖ ^ 2
    have hf_meas : Measurable f := by
      have h1 : Measurable (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) v) := by
        let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          { toFun := fun A => Matrix.toEuclideanLin A v
            map_add' := fun A B => by simp [map_add]
            map_smul' := fun c A => by simp [map_smul] }
        exact L.continuous_of_finiteDimensional.measurable.comp (measurable_hessianMatrix φ)
      exact (continuous_inner.measurable.comp (measurable_const.prodMk h1)).sub measurable_const
    have hM : ∀ x ∈ Ωl, |f x| ≤ (Lam + lam) * ‖v‖ ^ 2 := by
      intro x hx
      have hop : ‖fderiv ℝ (gradient φ) x‖ ≤ Lam :=
        norm_fderiv_le_of_lipschitzOnWith_open hopen hlip hx
      have hHv : Matrix.toEuclideanLin (hessianMatrix φ x) v = fderiv ℝ (gradient φ) x v := by
        simp [hessianMatrix]
      have hle1 : |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ≤ Lam * ‖v‖ ^ 2 := by
        rw [hHv]
        calc |⟪v, fderiv ℝ (gradient φ) x v⟫|
            ≤ ‖v‖ * ‖fderiv ℝ (gradient φ) x v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖fderiv ℝ (gradient φ) x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ (gradient φ) x).le_opNorm v) (norm_nonneg v)
          _ ≤ ‖v‖ * (Lam * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hop (norm_nonneg v)) (norm_nonneg v)
          _ = Lam * ‖v‖ ^ 2 := by ring
      have hle2 : |lam * ‖v‖ ^ 2| = lam * ‖v‖ ^ 2 :=
        abs_of_nonneg (mul_nonneg hJ.lam_pos.le (sq_nonneg _))
      calc |f x| ≤ |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| + |lam * ‖v‖ ^ 2| :=
            abs_sub _ _
        _ ≤ Lam * ‖v‖ ^ 2 + lam * ‖v‖ ^ 2 := by linarith
        _ = (Lam + lam) * ‖v‖ ^ 2 := by ring
    have hnn : ∀ χ : 𝓓(U, ℝ), (∀ x, 0 ≤ χ x) →
        0 ≤ ∫ x in Ωl, χ x * f x ∂volume := by
      intro χ hχ_nn
      let χ' : 𝓓(Opens.interior S.Ω, ℝ) :=
        { toFun := χ
          contDiff' := χ.contDiff
          hasCompactSupport' := χ.hasCompactSupport
          tsupport_subset' := χ.tsupport_subset.trans hsub_int }
      have hlo := hJ.distHessian_lower χ' hχ_nn v
      have h3d_eq : ∫ x, φ x * secondDirDeriv χ v x ∂volume =
          ∫ x in Ωl, χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume :=
        h3d.2 v χ
      have hχ_eq : ∫ x, χ x ∂volume = ∫ x in Ωl, χ x ∂volume := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          χ.zero_on_compl hx
      have hχ_int : IntegrableOn (fun x => χ x) Ωl volume := by
        obtain ⟨C, hC⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
        have : IsFiniteMeasure (volume.restrict Ωl) := ⟨by simp [hfin]⟩
        exact (MemLp.of_bound χ.continuous.aestronglyMeasurable C
          (ae_of_all _ fun x => hC x)).integrable one_le_two
      have hprod_int : IntegrableOn
          (fun x => χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) Ωl volume := by
        obtain ⟨C, hC⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
        have : IsFiniteMeasure (volume.restrict Ωl) := ⟨by simp [hfin]⟩
        have hq_meas : Measurable (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) := by
          have hadd : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
              fun x => f x + lam * ‖v‖ ^ 2 := by
            ext x; dsimp only [f]; ring
          rw [hadd]
          exact hf_meas.add measurable_const
        refine (MemLp.of_bound
          (χ.continuous.aestronglyMeasurable.mul hq_meas.aestronglyMeasurable)
          (C * (Lam * ‖v‖ ^ 2)) ?_).integrable one_le_two
        filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
        have hop : ‖fderiv ℝ (gradient φ) x‖ ≤ Lam :=
          norm_fderiv_le_of_lipschitzOnWith_open hopen hlip hx
        have hHv : Matrix.toEuclideanLin (hessianMatrix φ x) v = fderiv ℝ (gradient φ) x v := by
          simp [hessianMatrix]
        have hle1 : |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ≤ Lam * ‖v‖ ^ 2 := by
          rw [hHv]
          calc |⟪v, fderiv ℝ (gradient φ) x v⟫|
              ≤ ‖v‖ * ‖fderiv ℝ (gradient φ) x v‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v‖ * (‖fderiv ℝ (gradient φ) x‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ (gradient φ) x).le_opNorm v) (norm_nonneg v)
            _ ≤ ‖v‖ * (Lam * ‖v‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hop (norm_nonneg v)) (norm_nonneg v)
            _ = Lam * ‖v‖ ^ 2 := by ring
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC x) hle1 (abs_nonneg _)
          ((norm_nonneg (χ 0)).trans (hC 0))
      have hsplit : ∫ x in Ωl, χ x * f x ∂volume =
          (∫ x in Ωl, χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) -
          lam * ‖v‖ ^ 2 * ∫ x in Ωl, χ x ∂volume := by
        have hfun : (fun x => χ x * f x) =
            (fun x => χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
              (lam * ‖v‖ ^ 2) * χ x) := by
          ext x; dsimp only [f]; ring
        rw [hfun, integral_sub hprod_int (hχ_int.const_mul _), integral_const_mul]
      rw [hsplit, ← h3d_eq, ← hχ_eq]
      exact sub_nonneg.mpr hlo
    filter_upwards [ae_nonneg_of_forall_testFun_integral_nonneg U hfin hf_meas hM hnn] with x hx
    exact sub_nonneg.mp hx
  -- Pass from countable rational vectors to all vectors by density + continuity.
  let ratVec : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) :=
    fun q => WithLp.toLp 2 (fun i => (q i : ℝ))
  have hdense : DenseRange ratVec := by
    rw [denseRange_iff_closure_range]
    ext v
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < ε / (d + 1 : ℝ) := div_pos hε (by positivity)
    have hex_q : ∀ i : Fin d, ∃ q : ℚ, |(q : ℝ) - v.ofLp i| < ε / (d + 1 : ℝ) := fun i => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (v.ofLp i) hε')
      -- Better: `exists_rat_btwn` on `(v i - ε', v i + ε')`
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex_q
    refine ⟨ratVec q, ⟨q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖v - ratVec q‖ ^ 2 ≤ (d : ℝ) * (ε / (d + 1 : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖v.ofLp i - (q i : ℝ)‖ ^ 2
          ≤ ∑ _i : Fin d, (ε / (d + 1 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact sq_le_sq' (by linarith [abs_nonneg ((q i : ℝ) - v.ofLp i), hq i]) (hq i).le
        _ = (d : ℝ) * (ε / (d + 1 : ℝ)) ^ 2 := by simp
    have hlt_sq : ‖v - ratVec q‖ ^ 2 < ε ^ 2 := by
      have hd_lt : (d : ℝ) < (d + 1 : ℝ) ^ 2 := by nlinarith
      calc ‖v - ratVec q‖ ^ 2 ≤ (d : ℝ) * (ε / (d + 1 : ℝ)) ^ 2 := hsq
        _ < (d + 1 : ℝ) ^ 2 * (ε / (d + 1 : ℝ)) ^ 2 :=
            mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hε')
        _ = ε ^ 2 := by field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]
    nlinarith [norm_nonneg (v - ratVec q)]
  have hrat_ae : ∀ᵐ x ∂volume.restrict Ωl,
      ∀ q : Fin d → ℚ,
        lam * ‖ratVec q‖ ^ 2 ≤ ⟪ratVec q, Matrix.toEuclideanLin (hessianMatrix φ x) (ratVec q)⟫ :=
    ae_all_iff.mpr fun q => hdir_ae (ratVec q)
  filter_upwards [h3d.1, hrat_ae] with x hx3d hxrat
  refine ⟨hx3d.1, ?_, hx3d.2⟩
  -- Prove `lam • 1 ≤ hessianMatrix φ x`, i.e., `(hessianMatrix φ x - lam • 1).PosSemidef`.
  have h_all : ∀ v : EuclideanSpace ℝ (Fin d),
      lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ := by
    intro v
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) =>
        ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫ - lam * ‖w‖ ^ 2) := by
      have hL : Continuous (Matrix.toEuclideanLin (hessianMatrix φ x)) :=
        (Matrix.toEuclideanLin (hessianMatrix φ x)).continuous_of_finiteDimensional
      fun_prop
    have hclosed : IsClosed { w : EuclideanSpace ℝ (Fin d) |
        0 ≤ ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫ - lam * ‖w‖ ^ 2 } :=
      isClosed_le continuous_const hcont
    have hsub : Set.range ratVec ⊆ { w |
        0 ≤ ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫ - lam * ‖w‖ ^ 2 } := by
      rintro _ ⟨q, rfl⟩
      exact sub_nonneg.mpr (hxrat q)
    have hmem : v ∈ { w | 0 ≤ ⟪w, Matrix.toEuclideanLin (hessianMatrix φ x) w⟫ - lam * ‖w‖ ^ 2 } :=
      closure_minimal hsub hclosed (hdense v)
    exact sub_nonneg.mp hmem
  have hlam1_herm : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hx3d.1.sub hlam1_herm, fun y => ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hv := h_all v
  have hdot1 : y ⬝ᵥ (hessianMatrix φ x *ᵥ y) =
      ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  have hdot2 : y ⬝ᵥ y = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, sq]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot1, hdot2]
  linarith

/-! ### Part (b): Global convex Lipschitz extension `Φ` and tear characterizations -/

lemma jump_isCompact_support_ν (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    IsCompact ν.support := by
  rw [hJ.supp_eq]
  exact isCompact_iUnion hJ.isCompact_Y

lemma jump_nonempty_support_ν [IsProbabilityMeasure ν] :
    ν.support.Nonempty :=
  nonempty_of_isProbabilityMeasure_compl_eq_zero Measure.measure_compl_support

/-- At every `x ∈ ℝ^d`, the maximum defining `jumpConvexExt S.Ω ν φ x` is attained on
`ν.support`. -/
lemma jump_exists_isMaxOn_convexExt (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ ν.support,
      jumpConvexExt S.Ω ν φ x = ⟪x, p⟫ - legendreConj S.Ω φ p ∧
      ∀ q ∈ ν.support, ⟪x, q⟫ - legendreConj S.Ω φ q ≤ ⟪x, p⟫ - legendreConj S.Ω φ p := by
  have hcont_conj : Continuous (legendreConj S.Ω φ) :=
    (contDiff_one_legendreConj S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
      (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos).continuous
  have hcont : Continuous (fun p => ⟪x, p⟫ - legendreConj S.Ω φ p) := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (jump_isCompact_support_ν hJ).exists_isMaxOn
    jump_nonempty_support_ν hcont.continuousOn
  have hgreatest : IsGreatest ((fun q => ⟪x, q⟫ - legendreConj S.Ω φ q) '' ν.support)
      (⟪x, p⟫ - legendreConj S.Ω φ p) :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  exact ⟨p, hp, hgreatest.csSup_eq, fun q hq => hmax hq⟩

/-- Pointwise lower bound `⟪x, p⟫ - φ*(p) ≤ Φ(x)` for `p ∈ ν.support`. -/
lemma jump_le_convexExt (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (x : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ ν.support) :
    ⟪x, p⟫ - legendreConj S.Ω φ p ≤ jumpConvexExt S.Ω ν φ x := by
  obtain ⟨q, _, hq_eq, hq_max⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ x
  rw [hq_eq]
  exact hq_max p hp

/-- `jumpConvexExt S.Ω ν φ` is globally convex on `ℝ^d`. -/
lemma jump_convexOn_convexExt (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    ConvexOn ℝ Set.univ (jumpConvexExt S.Ω ν φ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨p, hp, hmax, _⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ (a • x + b • y)
  rw [hmax]
  have hx := jump_le_convexExt hY hν hφ hJ x hp
  have hy := jump_le_convexExt hY hν hφ hJ y hp
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconj : legendreConj S.Ω φ p = a * legendreConj S.Ω φ p + b * legendreConj S.Ω φ p := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- `jumpConvexExt S.Ω ν φ` is globally Lipschitz on `ℝ^d`. -/
lemma jump_lipschitzWith_convexExt (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    ∃ L : ℝ≥0, LipschitzWith L (jumpConvexExt S.Ω ν φ) := by
  obtain ⟨R, hR⟩ := (jump_isCompact_support_ν hJ).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨⟨max R 0, le_max_right R 0⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
      jumpConvexExt S.Ω ν φ u - jumpConvexExt S.Ω ν φ v ≤ max R 0 * dist u v := by
    intro u v
    obtain ⟨p, hp, hu_eq, _⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ u
    have hv_le := jump_le_convexExt hY hν hφ hJ v hp
    have hp_norm : ‖p‖ ≤ max R 0 := by
      have h1 : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
      exact h1.trans (le_max_left R 0)
    have hdiff : ⟪u, p⟫ - ⟪v, p⟫ = ⟪u - v, p⟫ := (inner_sub_left u v p).symm
    calc jumpConvexExt S.Ω ν φ u - jumpConvexExt S.Ω ν φ v
        ≤ (⟪u, p⟫ - legendreConj S.Ω φ p) - (⟪v, p⟫ - legendreConj S.Ω φ p) := by linarith
      _ = ⟪u - v, p⟫ := by linarith [hdiff]
      _ ≤ ‖u - v‖ * ‖p‖ := real_inner_le_norm (u - v) p
      _ ≤ ‖u - v‖ * max R 0 := mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _)
      _ = max R 0 * dist u v := by rw [dist_eq_norm, mul_comm]
  rw [Real.dist_eq, abs_sub_le_iff]
  change jumpConvexExt S.Ω ν φ x - jumpConvexExt S.Ω ν φ y ≤ max R 0 * dist x y ∧
    jumpConvexExt S.Ω ν φ y - jumpConvexExt S.Ω ν φ x ≤ max R 0 * dist x y
  exact ⟨hstep x y, by rw [dist_comm]; exact hstep y x⟩

/-- At every differentiability point `x ∈ interior S.Ω` of `φ`, `∇φ(x) ∈ ν.support`. -/
lemma jump_gradient_mem_support_of_differentiableAt (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx_int : x ∈ interior S.Ω)
    (hx_diff : DifferentiableAt ℝ φ x) :
    gradient φ x ∈ ν.support := by
  by_contra hnot
  set D : Set (EuclideanSpace ℝ (Fin d)) := { y ∈ interior S.Ω | DifferentiableAt ℝ φ y }
  have hcvx := ext_convex_ae_diff_and_continuous_gradient isOpen_interior S.convex_Ω.interior
    (hφ.convexOn_interior hY hν)
  have hpush : Measure.map (gradient φ) S.μ = ν := (ext_brenier_mccann S hY hν hφ hφ).1
  have hopen_compl : IsOpen ν.supportᶜ := Measure.isClosed_support.isOpen_compl
  have hcont_at : ContinuousWithinAt (gradient φ) D x := hcvx.2 x ⟨hx_int, hx_diff⟩
  have hnhds : gradient φ ⁻¹' ν.supportᶜ ∈ 𝓝[D] x :=
    hcont_at (hopen_compl.mem_nhds hnot)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
  obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
  obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV_nhds
  set U := W ∩ interior S.Ω
  have hU_open : IsOpen U := hW_open.inter isOpen_interior
  have hxU : x ∈ U := ⟨hxW, hx_int⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
  have hU_diff_zero : volume (U \ D) = 0 := by
    refine measure_mono_null ?_ hcvx.1
    intro y hy
    refine ⟨hy.1.2, fun hd => hy.2 ⟨hy.1.2, hd⟩⟩
  have hUD_pos : 0 < volume (U ∩ D) := by
    have hsplit : U ⊆ (U ∩ D) ∪ (U \ D) := fun y hy => by
      by_cases hyD : y ∈ D
      · exact Or.inl ⟨hy, hyD⟩
      · exact Or.inr ⟨hy, hyD⟩
    have hle : volume U ≤ volume (U ∩ D) + volume (U \ D) :=
      (measure_mono hsplit).trans (measure_union_le _ _)
    rw [hU_diff_zero, add_zero] at hle
    exact hU_pos.trans_le hle
  have hμ_pos : 0 < S.μ (U ∩ D) := by
    have hsub_Ω : U ∩ D ⊆ S.Ω := fun y hy => interior_subset hy.1.2
    have h1 := Measure.le_iff'.mp S.rhoMin_mul_volume_le_μ (U ∩ D)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply' S.measurableSet_Ω, Set.inter_eq_left.mpr hsub_Ω] at h1
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr S.rhoMin_pos).ne' hUD_pos.ne').trans_le h1
  have hgrad_meas : Measurable (gradient φ) := by
    have heq : gradient φ =
        (fun L => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L) ∘
          fderiv ℝ φ := by
      ext y; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ φ)
  have hUD_pre : U ∩ D ⊆ gradient φ ⁻¹' ν.supportᶜ := fun y hy =>
    hV_sub ⟨hWV hy.1.1, hy.2⟩
  have hμ_zero : S.μ (gradient φ ⁻¹' ν.supportᶜ) = 0 := by
    rw [← Measure.map_apply hgrad_meas hopen_compl.measurableSet, hpush]
    exact Measure.measure_compl_support
  exact hμ_pos.ne' (measure_mono_null hUD_pre hμ_zero)

/-- `jumpConvexExt S.Ω ν φ` coincides with `φ` on all of `S.Ω`. -/
lemma jump_convexExt_eq_on_Ω (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    jumpConvexExt S.Ω ν φ x = φ x := by
  have hle : ∀ y ∈ S.Ω, jumpConvexExt S.Ω ν φ y ≤ φ y := by
    intro y hy
    obtain ⟨p, _, hp_eq, _⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ y
    rw [hp_eq]
    have hfy := sub_le_legendreConj S.isCompact_Ω (hφ.continuous hY hν).continuousOn hy p
    linarith
  set D : Set (EuclideanSpace ℝ (Fin d)) := { y ∈ interior S.Ω | DifferentiableAt ℝ φ y }
  have heq_D : ∀ y ∈ D, jumpConvexExt S.Ω ν φ y = φ y := by
    intro y ⟨hy_int, hy_diff⟩
    apply le_antisymm (hle y (interior_subset hy_int))
    set p := gradient φ y
    have hp_supp : p ∈ ν.support :=
      jump_gradient_mem_support_of_differentiableAt hY hν hφ hy_int hy_diff
    have hgrad : HasGradientAt φ p y := hy_diff.hasGradientAt
    have hsub : p ∈ convexSubdiffOn S.Ω φ y :=
      ⟨interior_subset hy_int, subgradient_of_hasGradientAt
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω) (interior_subset hy_int) hgrad⟩
    have hGp : gradient (legendreConj S.Ω φ) p = y :=
      (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ (interior_subset hy_int) p).mp hsub
    have hconj : legendreConj S.Ω φ p = ⟪y, p⟫ - φ y := by
      have h1 := legendreConj_eq_apply_legendreGrad S.isCompact_Ω S.nonempty_Ω
        (hφ.continuous hY hν).continuousOn (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos p
      rw [← jump_G_eq_legendreGrad hY hν hφ hJ p, hGp] at h1
      exact h1
    have hge := jump_le_convexExt hY hν hφ hJ y hp_supp
    linarith
  have hcvx := ext_convex_ae_diff_and_continuous_gradient isOpen_interior S.convex_Ω.interior
    (hφ.convexOn_interior hY hν)
  have hD_dense_int : interior S.Ω ⊆ closure D := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    set ρ := min ε r
    have hρ_pos : 0 < ρ := lt_min hε hr_pos
    have hball_pos : 0 < volume (Metric.ball y ρ) := Metric.measure_ball_pos volume y hρ_pos
    have hdiff_zero : volume (Metric.ball y ρ \ D) = 0 := by
      refine measure_mono_null ?_ hcvx.1
      intro z hz
      have hz_int : z ∈ interior S.Ω :=
        hr_sub (Metric.ball_subset_ball (min_le_right ε r) hz.1)
      exact ⟨hz_int, fun hd => hz.2 ⟨hz_int, hd⟩⟩
    have hne : (Metric.ball y ρ ∩ D).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Metric.ball y ρ ⊆ Metric.ball y ρ \ D := fun z hz =>
        ⟨hz, fun hzD => by
          have : z ∈ (∅ : Set _) := hempty ▸ ⟨hz, hzD⟩
          exact this⟩
      have h0 : volume (Metric.ball y ρ) = 0 := measure_mono_null hsub hdiff_zero
      exact hball_pos.ne' h0
    obtain ⟨z, hzB, hzD⟩ := hne
    exact ⟨z, hzD, (Metric.mem_ball'.mp hzB).trans_le (min_le_left ε r)⟩
  have hclos_int : closure (interior S.Ω) = S.Ω := by
    rw [S.convex_Ω.closure_interior_eq_closure_of_nonempty_interior S.nonempty_interior_Ω,
      S.isCompact_Ω.isClosed.closure_eq]
  have hx_clD : x ∈ closure D := by
    have : S.Ω ⊆ closure D := by
      rw [← hclos_int]
      exact closure_minimal hD_dense_int isClosed_closure
    exact this hx
  obtain ⟨_, hΦ_lip⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
  have hclosed : IsClosed { y | jumpConvexExt S.Ω ν φ y = φ y } :=
    isClosed_eq hΦ_lip.continuous (hφ.continuous hY hν)
  exact closure_minimal (fun y hy => heq_D y hy) hclosed hx_clD

/-- For `x ∈ S.Ω` and `p ∈ ν.support`, `p` attains `Φ(x)` iff `G p = x`. -/
lemma jump_convexExt_attained_iff (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) {p : EuclideanSpace ℝ (Fin d)} :
    jumpConvexExt S.Ω ν φ x = ⟪x, p⟫ - legendreConj S.Ω φ p ↔
      gradient (legendreConj S.Ω φ) p = x := by
  rw [jump_convexExt_eq_on_Ω hY hν hφ hJ hx]
  constructor
  · intro heq
    have hconj : legendreConj S.Ω φ p = ⟪x, p⟫ - φ x := by linarith
    have hmax : IsMaxOn (fun y => ⟪y, p⟫ - φ y) S.Ω x := fun y hy => by
      have hle := sub_le_legendreConj S.isCompact_Ω (hφ.continuous hY hν).continuousOn hy p
      change ⟪y, p⟫ - φ y ≤ ⟪x, p⟫ - φ x
      linarith
    rw [jump_G_eq_legendreGrad hY hν hφ hJ p]
    exact (legendreGrad_unique S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
      (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos hx hmax).symm
  · intro hGp
    have h1 := legendreConj_eq_apply_legendreGrad S.isCompact_Ω S.nonempty_Ω
      (hφ.continuous hY hν).continuousOn (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos p
    rw [← jump_G_eq_legendreGrad hY hν hφ hJ p, hGp] at h1
    linarith

/-- The closures `closure Ω_l` cover `S.Ω`. -/
lemma jump_cover_Ω (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    S.Ω ⊆ ⋃ l, closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) := by
  intro x hx
  obtain ⟨p, hp_supp, hp_eq, _⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ x
  have hGp : gradient (legendreConj S.Ω φ) p = x :=
    (jump_convexExt_attained_iff hY hν hφ hJ hx).mp hp_eq
  rw [hJ.supp_eq, Set.mem_iUnion] at hp_supp
  obtain ⟨l, hpl⟩ := hp_supp
  refine Set.mem_iUnion.mpr ⟨l, ?_⟩
  rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ l]
  exact ⟨p, hpl, hGp⟩

/-- Exact subdifferential formula for `Φ` on all of `S.Ω` (`eq:extension-subgradient`,
`appendices/liftedHessians.tex:77`):
`∂Φ(x) = conv { p | ∃ l, x ∈ closure Ω_l ∧ p ∈ Y_l ∧ G p = x }`. -/
lemma jump_subdiff_convexExt_eq_convexHull (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x =
      convexHull ℝ { p | ∃ l,
        x ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) ∧
        p ∈ Y_comp l ∧ gradient (legendreConj S.Ω φ) p = x } := by
  set Φ := jumpConvexExt S.Ω ν φ
  set G := gradient (legendreConj S.Ω φ)
  set A : Set (EuclideanSpace ℝ (Fin d)) :=
    { p | ∃ l, x ∈ closure (componentRegion G Y_comp l) ∧ p ∈ Y_comp l ∧ G p = x }
  have hA_eq : A = { p ∈ ν.support | G p = x } := by
    ext p
    simp only [A, Set.mem_ofPred_eq, hJ.supp_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨l, _, hpl, hGp⟩; exact ⟨⟨l, hpl⟩, hGp⟩
    · rintro ⟨⟨l, hpl⟩, hGp⟩
      refine ⟨l, ?_, hpl, hGp⟩
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ l]
      exact ⟨p, hpl, hGp⟩
  have hA_finite : A.Finite := by
    have hsub : A ⊆ ⋃ l : Fin k, { p ∈ Y_comp l | G p = x } := by
      rintro p ⟨l, _, hpl, hGp⟩
      exact Set.mem_iUnion.mpr ⟨l, hpl, hGp⟩
    refine (Set.finite_iUnion fun l => ?_).subset hsub
    refine Set.Subsingleton.finite fun p hp q hq => ?_
    exact jump_injOn_G_on_Y hJ l hp.1 hq.1 (hp.2.trans hq.2.symm)
  apply Set.Subset.antisymm
  · rw [ext_convex_subdiff_eq_closure_convexHull_grad_limits
      (jump_convexOn_convexExt hY hν hφ hJ) x]
    have hlim_sub : { p : EuclideanSpace ℝ (Fin d) |
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          (∀ n, DifferentiableAt ℝ Φ (y n)) ∧
          Tendsto y atTop (𝓝 x) ∧
          Tendsto (fun n => gradient Φ (y n)) atTop (𝓝 p) } ⊆ A := by
      rintro p ⟨y, hy_diff, hy_tend, hg_tend⟩
      have hstep : ∀ n, gradient Φ (y n) ∈ ν.support ∧
          Φ (y n) = ⟪y n, gradient Φ (y n)⟫ - legendreConj S.Ω φ (gradient Φ (y n)) := by
        intro n
        obtain ⟨q, hq_supp, hq_eq, _⟩ := jump_exists_isMaxOn_convexExt hY hν hφ hJ (y n)
        have hq_sub : q ∈ convexSubdiffOn Set.univ Φ (y n) := by
          refine ⟨Set.mem_univ _, fun z _ => ?_⟩
          have hz := jump_le_convexExt hY hν hφ hJ z hq_supp
          dsimp only [Φ]
          rw [hq_eq, inner_sub_right, real_inner_comm z q, real_inner_comm (y n) q]
          linarith
        have hsing : convexSubdiffOn Set.univ Φ (y n) = {gradient Φ (y n)} :=
          (ext_convex_subdiff_singleton_iff_hasGradientAt isOpen_univ convex_univ
            (jump_convexOn_convexExt hY hν hφ hJ) (Set.mem_univ _)).mp (hy_diff n).hasGradientAt
        have hq_eq_g : q = gradient Φ (y n) := Set.mem_singleton_iff.mp (hsing ▸ hq_sub)
        rw [← hq_eq_g]
        exact ⟨hq_supp, hq_eq⟩
      have hp_supp : p ∈ ν.support :=
        Measure.isClosed_support.mem_of_tendsto hg_tend (Eventually.of_forall fun n => (hstep n).1)
      obtain ⟨_, hΦ_lip⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
      have hconj_cont : Continuous (legendreConj S.Ω φ) :=
        (contDiff_one_legendreConj S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
          (jump_strongConvexOn hY hν hφ hJ) hJ.lam_pos).continuous
      have hlhs : Tendsto (fun n => Φ (y n)) atTop (𝓝 (Φ x)) :=
        (hΦ_lip.continuous.tendsto x).comp hy_tend
      have hrhs : Tendsto (fun n => ⟪y n, gradient Φ (y n)⟫ -
          legendreConj S.Ω φ (gradient Φ (y n))) atTop (𝓝 (⟪x, p⟫ - legendreConj S.Ω φ p)) :=
        (hy_tend.inner hg_tend).sub ((hconj_cont.tendsto p).comp hg_tend)
      have hΦ_eq : Φ x = ⟪x, p⟫ - legendreConj S.Ω φ p :=
        tendsto_nhds_unique hlhs (hrhs.congr fun n => (hstep n).2.symm)
      have hGp : G p = x := (jump_convexExt_attained_iff hY hν hφ hJ hx).mp hΦ_eq
      rw [hA_eq]
      exact ⟨hp_supp, hGp⟩
    exact closure_minimal (convexHull_mono hlim_sub) (hA_finite.isCompact_convexHull ℝ).isClosed
  · refine convexHull_min ?_ (convex_convexSubdiffOn Set.univ Φ x)
    intro p hp
    rw [hA_eq] at hp
    have hΦ_eq : Φ x = ⟪x, p⟫ - legendreConj S.Ω φ p :=
      (jump_convexExt_attained_iff hY hν hφ hJ hx).mpr hp.2
    refine ⟨Set.mem_univ x, fun y _ => ?_⟩
    have hy := jump_le_convexExt hY hν hφ hJ y hp.1
    rw [hΦ_eq, inner_sub_right, real_inner_comm y p, real_inner_comm x p]
    linarith

/-- For `x ∈ interior S.Ω`, `convexSubdiffOn S.Ω φ x = convexSubdiffOn Set.univ Φ x`. -/
lemma jump_convexSubdiffOn_Ω_eq_convexExt (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    convexSubdiffOn S.Ω φ x = convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x := by
  ext p
  constructor
  · intro hp
    have hp_int : p ∈ convexSubdiffOn (interior S.Ω) (jumpConvexExt S.Ω ν φ) x := by
      refine ⟨hx, fun y hy => ?_⟩
      rw [jump_convexExt_eq_on_Ω hY hν hφ hJ (interior_subset hx),
        jump_convexExt_eq_on_Ω hY hν hφ hJ (interior_subset hy)]
      exact hp.2 y (interior_subset hy)
    exact convexSubdiffOn_univ_of_open (jump_convexOn_convexExt hY hν hφ hJ)
      isOpen_interior hx hp_int
  · intro hp
    refine ⟨interior_subset hx, fun y hy => ?_⟩
    rw [← jump_convexExt_eq_on_Ω hY hν hφ hJ (interior_subset hx),
      ← jump_convexExt_eq_on_Ω hY hν hφ hJ hy]
    exact hp.2 y (Set.mem_univ y)

/-- Subdifferential formula on `interior S.Ω` (`JumpStructureProps.subdiff_eq_convexHull`). -/
lemma jump_subdiff_eq_convexHull (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    convexSubdiffOn S.Ω φ x =
      convexHull ℝ { p | ∃ l,
        x ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) ∧
        p ∈ Y_comp l ∧ gradient (legendreConj S.Ω φ) p = x } := by
  rw [jump_convexSubdiffOn_Ω_eq_convexExt hY hν hφ hJ hx]
  exact jump_subdiff_convexExt_eq_convexHull hY hν hφ hJ (interior_subset hx)

/-- An interior point `x ∈ interior S.Ω` lies in `Ω_l` iff `activeClosures x = {l}`. -/
lemma jump_mem_componentRegion_iff_activeClosures_eq_singleton (hY : IsCompact Y)
    [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) (l : Fin k) :
    x ∈ componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l ↔
      activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x = {l} := by
  set G := gradient (legendreConj S.Ω φ)
  constructor
  · intro hxl
    ext m
    simp only [Finset.mem_singleton]
    constructor
    · intro hm
      have hxm : x ∈ closure (componentRegion G Y_comp m) := by simpa [activeClosures] using hm
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ m] at hxm
      rcases hxm with ⟨p, hpm, hGp⟩
      have hpl : p ∈ Y_comp l :=
        jump_preimage_componentRegion_subset hY hν hφ hJ l p (hGp.symm ▸ hxl)
      by_contra hml
      exact Set.disjoint_left.mp (hJ.disjoint_Y hml) hpm hpl
    · rintro rfl
      simpa [activeClosures] using subset_closure hxl
  · intro hsing
    -- Other closures are closed and avoid `x`, so a ball `B ⊆ int Ω` lies in `closure Ω_l`.
    let F : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ m ∈ Finset.univ.erase l, closure (componentRegion G Y_comp m)
    have hF_closed : IsClosed F :=
      (Finset.univ.erase l).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
    have hx_notF : x ∉ F := by
      simp only [F, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop,
        not_exists, not_and]
      intro m hml hxm
      have hm_act : m ∈ activeClosures G Y_comp x := by simpa [activeClosures] using hxm
      rw [hsing, Finset.mem_singleton] at hm_act
      exact hml hm_act
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.inter hF_closed.isOpen_compl) x ⟨hx, hx_notF⟩
    have hB_sub : Metric.ball x r ⊆ closure (componentRegion G Y_comp l) := by
      intro y hy
      have hy_int : y ∈ interior S.Ω := (hr_sub hy).1
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (jump_cover_Ω hY hν hφ hJ (interior_subset hy_int))
      by_cases hml : m = l
      · exact hml ▸ hm
      · exfalso
        exact (hr_sub hy).2
          (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hml, Finset.mem_univ m⟩, hm⟩)
    -- Construct the inverse `T : ℝ^d → ℝ^d` of `G` on `closure Ω_l` and apply Invariance of Domain.
    have hex_pre : ∀ y ∈ closure (componentRegion G Y_comp l), ∃ p ∈ Y_comp l, G p = y := by
      intro y hy
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ l] at hy
      exact hy
    classical
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y => if hy : y ∈ closure (componentRegion G Y_comp l) then (hex_pre y hy).choose else 0
    have hT_mem : ∀ y (hy : y ∈ closure (componentRegion G Y_comp l)), T y ∈ Y_comp l :=
      fun y hy => by simp only [T, hy, ↓reduceDIte]; exact (hex_pre y hy).choose_spec.1
    have hGT : ∀ y (hy : y ∈ closure (componentRegion G Y_comp l)), G (T y) = y :=
      fun y hy => by simp only [T, hy, ↓reduceDIte]; exact (hex_pre y hy).choose_spec.2
    have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
    have hT_lip : LipschitzOnWith (⟨Lam, hLam_pos.le⟩ : ℝ≥0) T (Metric.ball x r) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      have hlo : Lam⁻¹ * dist (T y₁) (T y₂) ≤ dist (G (T y₁)) (G (T y₂)) :=
        jump_lower_lipschitz_G_on_Y hJ l (hT_mem y₁ (hB_sub hy₁)) (hT_mem y₂ (hB_sub hy₂))
      rw [hGT y₁ (hB_sub hy₁), hGT y₂ (hB_sub hy₂)] at hlo
      have := mul_le_mul_of_nonneg_left hlo hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at this
    have hT_inj : Set.InjOn T (Metric.ball x r) := fun y₁ hy₁ y₂ hy₂ hEq => by
      rw [← hGT y₁ (hB_sub hy₁), ← hGT y₂ (hB_sub hy₂), hEq]
    have hTB_open : IsOpen (T '' Metric.ball x r) :=
      ext_invariance_of_domain Metric.isOpen_ball hT_lip.continuousOn hT_inj
    have hTB_sub : T '' Metric.ball x r ⊆ Y_comp l := by
      rintro _ ⟨y, hy, rfl⟩; exact hT_mem y (hB_sub hy)
    have hTx_int : T x ∈ interior (Y_comp l) :=
      interior_maximal hTB_sub hTB_open ⟨x, Metric.mem_ball_self hr_pos, rfl⟩
    exact ⟨T x, hTx_int, hGT x (hB_sub (Metric.mem_ball_self hr_pos))⟩

/-- `x ∈ Σ ↔ 2 ≤ (activeClosures x).card` for `x ∈ interior S.Ω`. -/
lemma jump_mem_tear_iff_two_closures (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    x ∈ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ↔
      2 ≤ (activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x).card := by
  set G := gradient (legendreConj S.Ω φ)
  have hne : (activeClosures G Y_comp x).Nonempty := by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (jump_cover_Ω hY hν hφ hJ (interior_subset hx))
    exact ⟨l, by simpa [activeClosures] using hl⟩
  constructor
  · intro htear
    by_contra hlt
    push Not at hlt
    have h1 : (activeClosures G Y_comp x).card = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.one_le_card.mpr hne)
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp h1
    have hxl : x ∈ componentRegion G Y_comp l :=
      (jump_mem_componentRegion_iff_activeClosures_eq_singleton hY hν hφ hJ hx l).mpr hl
    exact htear.2 (Set.mem_iUnion.mpr ⟨l, hxl⟩)
  · intro h2
    refine ⟨hx, fun hunion => ?_⟩
    obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hunion
    have hsing := (jump_mem_componentRegion_iff_activeClosures_eq_singleton hY hν hφ hJ hx l).mp hxl
    rw [hsing, Finset.card_singleton] at h2
    omega

/-- `Σ = { x ∈ interior S.Ω | ¬ DifferentiableAt ℝ φ x }`. -/
lemma jump_tear_eq_not_differentiable (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp =
      { x ∈ interior S.Ω | ¬ DifferentiableAt ℝ φ x } := by
  set G := gradient (legendreConj S.Ω φ)
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro htear
    refine ⟨htear.1, fun hdiff => ?_⟩
    have h2 := (jump_mem_tear_iff_two_closures hY hν hφ hJ htear.1).mp htear
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have hxi : x ∈ closure (componentRegion G Y_comp i) := by simpa [activeClosures] using hi
    have hxj : x ∈ closure (componentRegion G Y_comp j) := by simpa [activeClosures] using hj
    rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ i] at hxi
    rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ j] at hxj
    rcases hxi with ⟨pi, hpi, hGpi⟩
    rcases hxj with ⟨pj, hpj, hGpj⟩
    have hsing : convexSubdiffOn (interior S.Ω) φ x = {gradient φ x} :=
      (ext_convex_subdiff_singleton_iff_hasGradientAt isOpen_interior S.convex_Ω.interior
        (hφ.convexOn_interior hY hν) htear.1).mp hdiff.hasGradientAt
    rw [jump_convexSubdiffOn_interior_eq hY hν hφ htear.1] at hsing
    have hpi_mem : pi ∈ convexSubdiffOn S.Ω φ x :=
      (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ (interior_subset htear.1) pi).mpr hGpi
    have hpj_mem : pj ∈ convexSubdiffOn S.Ω φ x :=
      (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ (interior_subset htear.1) pj).mpr hGpj
    rw [hsing, Set.mem_singleton_iff] at hpi_mem hpj_mem
    exact Set.disjoint_left.mp (hJ.disjoint_Y hij) hpi (hpi_mem.trans hpj_mem.symm ▸ hpj)
  · rintro ⟨hx_int, hndiff⟩
    refine ⟨hx_int, fun hunion => ?_⟩
    obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hunion
    obtain ⟨_, _, hgrad, _⟩ := jump_hasGradientAt_of_mem_componentRegion hY hν hφ hJ hxl
    exact hndiff hgrad.differentiableAt

/-- `volume Σ = 0`. -/
lemma jump_volume_tear_eq_zero (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    volume (tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) = 0 := by
  rw [jump_tear_eq_not_differentiable hY hν hφ hJ]
  exact (ext_convex_ae_diff_and_continuous_gradient isOpen_interior S.convex_Ω.interior
    (hφ.convexOn_interior hY hν)).1

/-- Distinct closures `closure Ω_i ∩ closure Ω_j` meet only inside `closure Σ`. -/
lemma jump_inter_closure_subset_closure_tear (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (i j : Fin k) (hij : i ≠ j) :
    closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp i) ∩
      closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp j) ⊆
      closure (tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) := by
  set G := gradient (legendreConj S.Ω φ)
  rintro x ⟨hxi, hxj⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha_mem, ha_dist⟩ := Metric.mem_closure_iff.mp hxi ε hε
  obtain ⟨b, hb_mem, hb_dist⟩ := Metric.mem_closure_iff.mp hxj ε hε
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => (1 - t) • a + t • b
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ interior S.Ω := fun t ht =>
    S.convex_Ω.interior
      (jump_componentRegion_subset_interior hY hν hφ hJ i ha_mem)
      (jump_componentRegion_subset_interior hY hν hφ hJ j hb_mem)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x (γ t) < ε := fun t ht => by
    have hmem : γ t ∈ Metric.ball x ε :=
      (convex_ball x ε) (Metric.mem_ball'.mpr ha_dist) (Metric.mem_ball'.mpr hb_dist)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    exact Metric.mem_ball'.mp hmem
  by_contra hno
  push Not at hno
  have hno_tear : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ tear S.Ω G Y_comp := fun t ht hmem =>
    not_lt_of_ge (hno (γ t) hmem) (hγ_ball t ht)
  let U₁ : Set ℝ := γ ⁻¹' componentRegion G Y_comp i
  let U₂ : Set ℝ := γ ⁻¹' ⋃ l ∈ Finset.univ.erase i, componentRegion G Y_comp l
  have hU₁_open : IsOpen U₁ :=
    (jump_isOpen_componentRegion hY hν hφ hJ i).preimage hγ_cont
  have hU₂_open : IsOpen U₂ :=
    (isOpen_biUnion fun l _ => jump_isOpen_componentRegion hY hν hφ hJ l).preimage hγ_cont
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    have ht_not := hno_tear t ht
    have ht_int := hγ_int t ht
    have hunion : γ t ∈ ⋃ l, componentRegion G Y_comp l := by
      by_contra h
      exact ht_not ⟨ht_int, h⟩
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hunion
    by_cases hli : l = i
    · subst hli; exact Or.inl hl
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩, hl⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U₁ :=
    ⟨⟨le_rfl, zero_le_one⟩, by simpa [U₁, γ] using ha_mem⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U₂ := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [U₂, Set.mem_preimage, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      exists_prop, γ, sub_self, zero_smul, one_smul, zero_add]
    exact ⟨j, hij.symm, hb_mem⟩
  have hmeet := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
    U₁ U₂ hU₁_open hU₂_open hcov ⟨0, h0_mem⟩ ⟨1, h1_mem⟩
  obtain ⟨t, _, ht1, ht2⟩ := hmeet
  simp only [U₂, Set.mem_preimage, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
    exists_prop] at ht2
  obtain ⟨l, hli, htl⟩ := ht2
  exact Set.disjoint_left.mp (jump_pairwise_disjoint_componentRegion hY hν hφ hJ hli.symm) ht1 htl

/-- Preimages of regular tear points lie on the segment `[p_i, p_j]`. -/
lemma jump_preimage_regular_tear_subset_segment (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (p : EuclideanSpace ℝ (Fin d)) (i j : Fin k) (hij : i ≠ j)
    (hreg : gradient (legendreConj S.Ω φ) p ∈
      tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp \
        junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp)
    (p_i : EuclideanSpace ℝ (Fin d)) (hpi : p_i ∈ Y_comp i)
    (hGpi : gradient (legendreConj S.Ω φ) p_i = gradient (legendreConj S.Ω φ) p)
    (p_j : EuclideanSpace ℝ (Fin d)) (hpj : p_j ∈ Y_comp j)
    (hGpj : gradient (legendreConj S.Ω φ) p_j = gradient (legendreConj S.Ω φ) p) :
    p ∈ segment ℝ p_i p_j := by
  set G := gradient (legendreConj S.Ω φ)
  set x := G p
  have hx_int : x ∈ interior S.Ω := hreg.1.1
  have hxi : x ∈ closure (componentRegion G Y_comp i) := by
    rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ i]
    exact ⟨p_i, hpi, hGpi⟩
  have hxj : x ∈ closure (componentRegion G Y_comp j) := by
    rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ j]
    exact ⟨p_j, hpj, hGpj⟩
  have hcard_le : (activeClosures G Y_comp x).card ≤ 2 := by
    by_contra hgt
    exact hreg.2 ⟨hreg.1, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
  have hsub_act : ({i, j} : Finset (Fin k)) ⊆ activeClosures G Y_comp x := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simpa [activeClosures]
  have hact_eq : activeClosures G Y_comp x = {i, j} :=
    (Finset.eq_of_subset_of_card_le hsub_act (by rw [Finset.card_pair hij]; exact hcard_le)).symm
  have hp_sub : p ∈ convexSubdiffOn S.Ω φ x :=
    (jump_mem_convexSubdiffOn_Ω_iff hY hν hφ hJ (interior_subset hx_int) p).mpr rfl
  rw [jump_subdiff_eq_convexHull hY hν hφ hJ hx_int] at hp_sub
  have hset_eq : { q | ∃ l, x ∈ closure (componentRegion G Y_comp l) ∧ q ∈ Y_comp l ∧ G q = x } =
      ({p_i, p_j} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hxl, hql, hGq⟩
      have hl_act : l ∈ activeClosures G Y_comp x := by simpa [activeClosures] using hxl
      rw [hact_eq, Finset.mem_insert, Finset.mem_singleton] at hl_act
      rcases hl_act with hli | hlj
      · rw [hli] at hql
        exact Or.inl (jump_injOn_G_on_Y hJ i hql hpi (hGq.trans hGpi.symm))
      · rw [hlj] at hql
        exact Or.inr (jump_injOn_G_on_Y hJ j hql hpj (hGq.trans hGpj.symm))
    · rintro (rfl | rfl)
      · exact ⟨i, hxi, hpi, hGpi⟩
      · exact ⟨j, hxj, hpj, hGpj⟩
  rw [hset_eq, convexHull_pair] at hp_sub
  exact hp_sub

/-! ### Part (c): Finite `H^{d-2}`-measure of points in `≥ 3` closures -/

lemma jump_hausdorff_three_closures_lt_top (hd : 2 ≤ d)
    (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d)))
      { x ∈ S.Ω | 3 ≤ (activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x).card } < ⊤ := by
  set G := gradient (legendreConj S.Ω φ)
  set T : Set (EuclideanSpace ℝ (Fin d)) :=
    { x ∈ S.Ω | 3 ≤ (activeClosures G Y_comp x).card }
  by_cases hk : k < 3
  · have hT_empty : T = ∅ := by
      ext x
      simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      have hle : (activeClosures G Y_comp x).card ≤ k := by
        simpa using Finset.card_le_univ (activeClosures G Y_comp x)
      omega
    rw [hT_empty, measure_empty]
    exact ENNReal.zero_lt_top
  · -- Define the continuous doubled triangle area `area2` on `Y_i × Y_j × Y_l`.
    let area2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t => Real.sqrt (‖t.2.1 - t.1‖ ^ 2 * ‖t.2.2 - t.1‖ ^ 2 - ⟪t.2.1 - t.1, t.2.2 - t.1⟫ ^ 2)
    have harea2_cont : Continuous area2 := by
      unfold area2
      fun_prop
    -- For each triple of distinct indices `(i, j, l)`, find a positive lower bound on `area2`.
    let Triples : Finset (Fin k × Fin k × Fin k) :=
      Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
    have htriple_lb : ∀ t ∈ Triples,
        ∃ a : ℝ, 0 < a ∧ ∀ p ∈ Y_comp t.1, ∀ q ∈ Y_comp t.2.1, ∀ r ∈ Y_comp t.2.2,
          a ≤ area2 (p, q, r) := by
      intro ⟨i, j, l⟩ ht
      simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hij, hjl, hil⟩
      by_cases hne : (Y_comp i ×ˢ (Y_comp j ×ˢ Y_comp l)).Nonempty
      · have hcomp : IsCompact (Y_comp i ×ˢ (Y_comp j ×ˢ Y_comp l)) :=
          (hJ.isCompact_Y i).prod ((hJ.isCompact_Y j).prod (hJ.isCompact_Y l))
        obtain ⟨⟨p₀, q₀, r₀⟩, ⟨hp₀, hq₀, hr₀⟩, hmin⟩ :=
          hcomp.exists_isMinOn hne harea2_cont.continuousOn
        have hpos : 0 < area2 (p₀, q₀, r₀) :=
          (triangle_hausdorff_two_ge
            (hJ.no_three_collinear i j l hij hjl hil p₀ hp₀ q₀ hq₀ r₀ hr₀)).1
        exact ⟨area2 (p₀, q₀, r₀), hpos, fun p hp q hq r hr => hmin ⟨hp, hq, hr⟩⟩
      · refine ⟨1, one_pos, fun p hp q hq r hr => ?_⟩
        exact absurd ⟨(p, q, r), hp, hq, hr⟩ hne
    -- Take a uniform positive lower bound `a_min > 0` across all finitely many triples.
    have hex_uniform : ∃ a_min : ℝ, 0 < a_min ∧
        ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
          ∀ p ∈ Y_comp i, ∀ q ∈ Y_comp j, ∀ r ∈ Y_comp l, a_min ≤ area2 (p, q, r) := by
      classical
      let aFun : Fin k × Fin k × Fin k → ℝ :=
        fun t => if ht : t ∈ Triples then (htriple_lb t ht).choose else 1
      have haFun_pos : ∀ t, 0 < aFun t := fun t => by
        dsimp only [aFun]
        split_ifs with ht
        · exact (htriple_lb t ht).choose_spec.1
        · exact one_pos
      rcases Triples.eq_empty_or_nonempty with hTe | hTne
      · refine ⟨1, one_pos, fun i j l hij hjl hil => ?_⟩
        have hmem : (i, j, l) ∈ Triples := by simp [Triples, hij, hjl, hil]
        rw [hTe] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · refine ⟨Triples.inf' hTne aFun, ?_, fun i j l hij hjl hil p hp q hq r hr => ?_⟩
        · rw [Finset.lt_inf'_iff]
          exact fun t _ => haFun_pos t
        · have hmem : (i, j, l) ∈ Triples := by simp [Triples, hij, hjl, hil]
          calc Triples.inf' hTne aFun ≤ aFun (i, j, l) := Finset.inf'_le aFun hmem
            _ ≤ area2 (p, q, r) := by
                simp only [aFun, hmem, ↓reduceDIte]
                exact (htriple_lb (i, j, l) hmem).choose_spec.2 p hp q hq r hr
    obtain ⟨a_min, ha_min_pos, ha_min_le⟩ := hex_uniform
    -- Apply `EXT-GMT-2` (`ext_alberti_ambrosio_cannarsa`) to `Φ = jumpConvexExt S.Ω ν φ`
    -- on an open ball `U ⊇ S.Ω`.
    obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (max R 0 + 1)
    have hΩ_sub_U : S.Ω ⊆ U := fun x hx => by
      have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
      rw [Metric.mem_ball]
      linarith [le_max_left R 0]
    obtain ⟨LΦ, hLΦ⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
    have hAAC := (ext_alberti_ambrosio_cannarsa 2 (by omega) hd (U := U)
      Metric.isOpen_ball (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1))
      Metric.isBounded_ball (jump_convexOn_convexExt hY hν hφ hJ) hLΦ).2
    set Sm : Set (EuclideanSpace ℝ (Fin d)) :=
      { x ∈ U | 2 ≤ Module.finrank ℝ (vectorSpan ℝ
          (convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x)) }
    have hT_props : ∀ x ∈ T, x ∈ Sm ∧
        ENNReal.ofReal (a_min / 4) ≤
          (μHE[2] : Measure (EuclideanSpace ℝ (Fin d)))
            (convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x) := by
      intro x ⟨hxΩ, hcard⟩
      have h1 : 1 < (activeClosures G Y_comp x).card := lt_of_lt_of_le (by decide) hcard
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1
      have herase_pos : 0 < ((activeClosures G Y_comp x).erase i |>.erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
          Finset.card_erase_of_mem hi]
        omega
      obtain ⟨l, hl_er⟩ := Finset.card_pos.mp herase_pos
      have hlj : l ≠ j := (Finset.mem_erase.mp hl_er).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).1
      have hl : l ∈ activeClosures G Y_comp x :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).2
      have hxi : x ∈ closure (componentRegion G Y_comp i) := by simpa [activeClosures] using hi
      have hxj : x ∈ closure (componentRegion G Y_comp j) := by simpa [activeClosures] using hj
      have hxl : x ∈ closure (componentRegion G Y_comp l) := by simpa [activeClosures] using hl
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ i] at hxi
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ j] at hxj
      rw [← jump_image_Y_eq_closure_componentRegion hY hν hφ hJ l] at hxl
      rcases hxi with ⟨p, hp, hGp⟩
      rcases hxj with ⟨q, hq, hGq⟩
      rcases hxl with ⟨r, hr, hGr⟩
      have htri_sub : convexHull ℝ ({p, q, r} : Set _) ⊆
          convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x := by
        rw [jump_subdiff_convexExt_eq_convexHull hY hν hφ hJ hxΩ]
        refine convexHull_mono fun z hz => ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨i, by simpa [activeClosures] using hi, hp, hGp⟩
        · exact ⟨j, by simpa [activeClosures] using hj, hq, hGq⟩
        · exact ⟨l, by simpa [activeClosures] using hl, hr, hGr⟩
      have htri := triangle_hausdorff_two_ge
        (hJ.no_three_collinear i j l hij hlj.symm hli.symm p hp q hq r hr)
      refine ⟨⟨hΩ_sub_U hxΩ, htri.2.1.trans (Submodule.finrank_mono (vectorSpan_mono ℝ htri_sub))⟩,
        ?_⟩
      have ha_le : a_min ≤ area2 (p, q, r) :=
        ha_min_le i j l hij hlj.symm hli.symm p hp q hq r hr
      calc ENNReal.ofReal (a_min / 4)
          ≤ ENNReal.ofReal (area2 (p, q, r) / 4) := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ (μHE[2] : Measure (EuclideanSpace ℝ (Fin d))) (convexHull ℝ ({p, q, r} : Set _)) :=
              htri.2.2
        _ ≤ (μHE[2] : Measure (EuclideanSpace ℝ (Fin d)))
              (convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x) :=
              measure_mono htri_sub
    have hmul_lt : ENNReal.ofReal (a_min / 4) *
        (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) T < ⊤ := by
      calc ENNReal.ofReal (a_min / 4) * (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) T
          = ∫⁻ _ in T, ENNReal.ofReal (a_min / 4)
              ∂(μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in T, (μHE[2] : Measure (EuclideanSpace ℝ (Fin d)))
              (convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x)
              ∂(μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) := by
              refine setLIntegral_mono' (by
                -- Show `T` is closed hence measurable!
                have hT_eq : T = S.Ω ∩ ⋃ t ∈ Triples,
                    (closure (componentRegion G Y_comp t.1) ∩
                      closure (componentRegion G Y_comp t.2.1) ∩
                      closure (componentRegion G Y_comp t.2.2)) := by
                  ext x
                  simp only [T, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
                    Triples, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hxΩ, hcard⟩
                    refine ⟨hxΩ, ?_⟩
                    obtain ⟨i, hi, j, hj, hij⟩ :=
                      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) hcard)
                    have her : 0 < ((activeClosures G Y_comp x).erase i |>.erase j).card := by
                      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
                        Finset.card_erase_of_mem hi]
                      omega
                    obtain ⟨l, hl_er⟩ := Finset.card_pos.mp her
                    have hlj : l ≠ j := (Finset.mem_erase.mp hl_er).1
                    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).1
                    have hl : l ∈ activeClosures G Y_comp x :=
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hl_er).2).2
                    exact ⟨(i, j, l), ⟨hij, hlj.symm, hli.symm⟩,
                      ⟨by simpa [activeClosures] using hi, by simpa [activeClosures] using hj⟩,
                      by simpa [activeClosures] using hl⟩
                  · rintro ⟨hxΩ, ⟨i, j, l⟩, ⟨hij, hjl, hil⟩, ⟨hxi, hxj⟩, hxl⟩
                    refine ⟨hxΩ, ?_⟩
                    have hsub : ({i, j, l} : Finset (Fin k)) ⊆ activeClosures G Y_comp x := by
                      intro m hm
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      rcases hm with rfl | rfl | rfl <;> simpa [activeClosures]
                    have hcard3 : ({i, j, l} : Finset (Fin k)).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
                        Finset.card_insert_of_notMem (by simp [hjl]), Finset.card_singleton]
                    exact hcard3 ▸ Finset.card_le_card hsub
                have hT_closed : IsClosed T := by
                  rw [hT_eq]
                  exact S.isCompact_Ω.isClosed.inter
                    (Triples.finite_toSet.isClosed_biUnion fun _ _ =>
                      (isClosed_closure.inter isClosed_closure).inter isClosed_closure)
                exact hT_closed.measurableSet)
                fun x hx => (hT_props x hx).2
        _ ≤ ∫⁻ x in Sm, (μHE[2] : Measure (EuclideanSpace ℝ (Fin d)))
              (convexSubdiffOn Set.univ (jumpConvexExt S.Ω ν φ) x)
              ∂(μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) :=
              lintegral_mono_set fun x hx => (hT_props x hx).1
        _ < ⊤ := hAAC
    have hc_ne : ENNReal.ofReal (a_min / 4) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_ne] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt

/-- Assembles the `TearGeometry d k` structure from Parts (a) and (b). -/
noncomputable def jumpTearGeometry (hY : IsCompact Y) [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) : TearGeometry d k where
  Ω := S.Ω
  Y := Y_comp
  G := gradient (legendreConj S.Ω φ)
  isCompact_Ω := S.isCompact_Ω
  isCompact_Y := hJ.isCompact_Y
  closure_interior_Y := hJ.closure_interior_Y
  disjoint_Y := hJ.disjoint_Y
  mapsTo_G := jump_mapsTo_G hY hν hφ hJ
  lipschitz_G := ⟨⟨lam⁻¹, inv_nonneg.mpr hJ.lam_pos.le⟩, jump_lipschitz_G hY hν hφ hJ⟩
  lower_lipschitz_G_on_Y :=
    ⟨Lam⁻¹, inv_pos.mpr (hJ.lam_pos.trans_le hJ.lam_le_Lam),
      fun l _ hp _ hq => jump_lower_lipschitz_G_on_Y hJ l hp hq⟩
  preimage_componentRegion_subset := jump_preimage_componentRegion_subset hY hν hφ hJ
  cover_Ω := jump_cover_Ω hY hν hφ hJ
  inter_closure_subset_closure_tear := jump_inter_closure_subset_closure_tear hY hν hφ hJ
  two_closures_of_mem_tear := fun _ hx => (jump_mem_tear_iff_two_closures hY hν hφ hJ hx.1).mp hx
  preimage_regular_tear_subset_segment :=
    fun p i j hij hreg p_i hpi hGpi p_j hpj hGpj =>
      jump_preimage_regular_tear_subset_segment hY hν hφ hJ p i j hij hreg p_i hpi hGpi p_j hpj hGpj

end JumpStructurePartsABC

end LaguerreLaplacian

end
