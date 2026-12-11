/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.StructureCharts
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Structure of the Tear — Part (e): Boundary Tear `∂Σ`

Proves Part (e) of Lemma 5.2 (`lem:jump-structure`, `sections/discontinuoustransport.tex:123-159`,
`appendices/liftedHessians.tex:231-249`): the boundary tear `∂Σ = closure Σ ∩ ∂Ω` is `σ`-finite
for `μHE[d - 2]`.

## Main results

- `volume_image_le_of_lipschitzOnWith`: Lipschitz image volume bound via Mathlib's
  `LipschitzOnWith.hausdorffMeasure_image_le` and
  `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`.
- `convexOn_infDist_of_isCompact_convex`: convexity of the distance function `y ↦ infDist y Ω` to
  a nonempty compact convex set `Ω`.
- `exists_outward_unit_normal_of_frontier`: Hahn--Banach separating outward unit normal `η` at any
  boundary point `x ∈ ∂Ω`, satisfying `η ∈ ∂(infDist · Ω)(x)`.
- `volume_inter_ball_ge_of_isBoundedLipschitzDomain`: interior cone volume lower bound
  `volume (U ∩ B_s(p)) ≥ c₀ · s^d` at every boundary point `p ∈ ∂U` of a bounded Lipschitz domain.
- `volume_slab_le`: volume upper bound `volume {y | ‖P_η⊥ (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C r²} ≤
  C' · r^{d + 1}` via an explicit Householder reflection.
- `jump_sigmaFinite_tearBoundary`: Part (e) — every `x ∈ ∂Σ` belongs to the codimension-2 singular
  set of the globally convex Lipschitz function `u_ext(y) = Φ(y) + infDist y Ω`, whence `EXT-GMT-2`
  yields a countable cover with finite `μHE[d - 2]`-measure.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section BoundaryGeometryHelpers

/-- Lipschitz image volume bound on `ℝ^d`: if `f` is `K`-Lipschitz on `s`, then
`volume (f '' s) ≤ K ^ d * volume s`. -/
lemma volume_image_le_of_lipschitzOnWith {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ d * volume s := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    Measure.euclideanHausdorffMeasure_def, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  gcongr
  simpa [ENNReal.rpow_natCast] using
    hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)

/-- The distance function `y ↦ Metric.infDist y Ω` to a nonempty compact convex set `Ω ⊂ ℝ^d` is
globally convex. -/
lemma convexOn_infDist_of_isCompact_convex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω) :
    ConvexOn ℝ Set.univ (fun y => Metric.infDist y Ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨p, hp, hxp⟩ := hΩ_comp.exists_infDist_eq_dist hΩ_ne x
  obtain ⟨q, hq, hyq⟩ := hΩ_comp.exists_infDist_eq_dist hΩ_ne y
  have hpq : a • p + b • q ∈ Ω := hΩ_conv hp hq ha hb hab
  calc Metric.infDist (a • x + b • y) Ω
      ≤ dist (a • x + b • y) (a • p + b • q) := Metric.infDist_le_dist_of_mem hpq
    _ = ‖a • (x - p) + b • (y - q)‖ := by
        rw [dist_eq_norm, show a • x + b • y - (a • p + b • q) =
          a • (x - p) + b • (y - q) by module]
    _ ≤ ‖a • (x - p)‖ + ‖b • (y - q)‖ := norm_add_le _ _
    _ = a * ‖x - p‖ + b * ‖y - q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a • Metric.infDist x Ω + b • Metric.infDist y Ω := by
        rw [hxp, hyq, dist_eq_norm, dist_eq_norm, smul_eq_mul, smul_eq_mul]

/-- Every boundary point `x ∈ ∂Ω` of a compact convex set `Ω ⊂ ℝ^d` with nonempty interior admits a
supporting outward unit normal `η` (`‖η‖ = 1`, `∀ y ∈ Ω, ⟪η, y - x⟫ ≤ 0`), which moreover lies in
the global convex subdifferential of `y ↦ Metric.infDist y Ω` at `x`. -/
lemma exists_outward_unit_normal_of_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_int : (interior Ω).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    ∃ η : EuclideanSpace ℝ (Fin d),
      ‖η‖ = 1 ∧ (∀ y ∈ Ω, ⟪η, y - x⟫ ≤ 0) ∧
      η ∈ convexSubdiffOn Set.univ (fun y => Metric.infDist y Ω) x := by
  have hxΩ : x ∈ Ω := hΩ_comp.isClosed.closure_eq ▸ hx.1
  have hΩ_ne : Ω.Nonempty := ⟨x, hxΩ⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hΩ_conv.interior isOpen_interior hx.2
  set w : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (-f)
  have hw_inner : ∀ y, ⟪w, y⟫ = -f y := fun y => by
    simp [w]
  obtain ⟨y₀, hy₀⟩ := hΩ_int
  have hw_lt : ∀ y ∈ interior Ω, ⟪w, y - x⟫ < 0 := fun y hy => by
    rw [inner_sub_right, hw_inner, hw_inner]
    linarith [hf y hy]
  have hw_ne : w ≠ 0 := fun h0 => by
    have := hw_lt y₀ hy₀
    rw [h0, inner_zero_left] at this
    exact lt_irrefl 0 this
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set η : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  have hη_int : ∀ y ∈ interior Ω, ⟪η, y - x⟫ < 0 := fun y hy => by
    dsimp only [η]
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_norm_pos) (hw_lt y hy)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  have hη_Ω : ∀ y ∈ Ω, ⟪η, y - x⟫ ≤ 0 := by
    intro y hy
    have hseg : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • y + t • y₀ ∈ interior Ω := fun t ht0 ht1 => by
      have hball_sub : Metric.ball ((1 - t) • y + t • y₀) (t * r₀) ⊆ Ω := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        set z' : EuclideanSpace ℝ (Fin d) := y₀ + t⁻¹ • (z - ((1 - t) • y + t • y₀))
        have hz'_in : z' ∈ Ω := by
          apply interior_subset
          apply hr₀_sub
          rw [Metric.mem_ball, dist_eq_norm, show z' - y₀ = t⁻¹ • (z - ((1 - t) • y + t • y₀)) by
            dsimp only [z']; abel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
          have h1 := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
          rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at h1
        have hz_eq : z = (1 - t) • y + t • z' := by
          dsimp only [z']
          rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
          abel
        rw [hz_eq]
        exact hΩ_conv hy hz'_in (by linarith) ht0.le (by ring)
      exact mem_interior.mpr ⟨Metric.ball ((1 - t) • y + t • y₀) (t * r₀), hball_sub,
        Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht0 hr₀_pos)⟩
    by_contra hpos
    push Not at hpos
    have hlt_y0 : ⟪η, y₀ - x⟫ < 0 := hη_int y₀ hy₀
    set denom : ℝ := ⟪η, y - x⟫ - ⟪η, y₀ - x⟫
    have hdenom_pos : 0 < denom := by linarith
    set t : ℝ := ⟪η, y - x⟫ / (2 * denom)
    have ht0 : 0 < t := div_pos hpos (by positivity)
    have ht1 : t < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      linarith
    have hneg := hη_int _ (hseg t ht0 ht1)
    have hlin : ⟪η, ((1 - t) • y + t • y₀) - x⟫ = (1 - t) * ⟪η, y - x⟫ + t * ⟪η, y₀ - x⟫ := by
      rw [show ((1 - t) • y + t • y₀) - x = (1 - t) • (y - x) + t • (y₀ - x) by module,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hval : (1 - t) * ⟪η, y - x⟫ + t * ⟪η, y₀ - x⟫ = ⟪η, y - x⟫ / 2 := by
      dsimp only [t, denom]
      field_simp [show ⟪η, y - x⟫ - ⟪η, y₀ - x⟫ ≠ 0 by linarith]
      ring
    linarith
  refine ⟨η, hη_norm, hη_Ω, Set.mem_univ x, fun y _ => ?_⟩
  obtain ⟨p, hp, hyp⟩ := hΩ_comp.exists_infDist_eq_dist hΩ_ne y
  have hx0 : Metric.infDist x Ω = 0 := Metric.infDist_zero_of_mem hxΩ
  have h1 : ⟪η, y - x⟫ = ⟪η, y - p⟫ + ⟪η, p - x⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have h2 : ⟪η, y - p⟫ ≤ ‖y - p‖ := by
    simpa [hη_norm] using real_inner_le_norm η (y - p)
  have h3 : ⟪η, p - x⟫ ≤ 0 := hη_Ω p hp
  dsimp only
  rw [hx0, zero_add, hyp, dist_eq_norm]
  linarith

/-- Interior cone volume lower bound at any boundary point `p ∈ ∂U` of a bounded Lipschitz domain
`U ⊂ ℝ^d`: there exist `c₀ > 0` and `s_max > 0` such that
`ENNReal.ofReal (s ^ d) * c₀ ≤ volume (U ∩ Metric.ball p s)` for all `0 < s ≤ s_max`. -/
lemma volume_inter_ball_ge_of_isBoundedLipschitzDomain {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsBoundedLipschitzDomain U)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ frontier U) :
    ∃ (c₀ : ℝ≥0∞) (s_max : ℝ), 0 < c₀ ∧ 0 < s_max ∧
      ∀ s : ℝ, 0 < s → s ≤ s_max →
        ENNReal.ofReal (s ^ d) * c₀ ≤ volume (U ∩ Metric.ball p s) := by
  obtain ⟨u, r', s', h, L, hu, hr', hs', hlip, h0, _, hiff⟩ := hU.2.2 p hp
  set δ : ℝ := min (1 / 8 : ℝ) (1 / (4 * ((L : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((-(5 / 8 : ℝ)) • u) δ
  set c₀ : ℝ≥0∞ := volume B₁
  have hc₀_pos : 0 < c₀ := Metric.measure_ball_pos volume _ hδ_pos
  set s_max : ℝ := min r' (s' / 2)
  have hs_max_pos : 0 < s_max := lt_min hr' (by positivity)
  refine ⟨c₀, s_max, hc₀_pos, hs_max_pos, fun s hs_pos hs_le => ?_⟩
  have hsub : (fun w => p + s • w) '' B₁ ⊆ U ∩ Metric.ball p s := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_lt8 : ‖w - (-(5 / 8 : ℝ)) • u‖ < 1 / 8 := hw.trans_le (min_le_left _ _)
    have hw_ltL : ‖w - (-(5 / 8 : ℝ)) • u‖ < 1 / (4 * ((L : ℝ) + 1)) :=
      hw.trans_le (min_le_right _ _)
    have hw_norm : ‖w‖ < 3 / 4 := by
      have htri : ‖w‖ ≤ ‖w - (-(5 / 8 : ℝ)) • u‖ + ‖(-(5 / 8 : ℝ)) • u‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - (-(5 / 8 : ℝ)) • u) ((-(5 / 8 : ℝ)) • u)
      have h58 : ‖(-(5 / 8 : ℝ)) • u‖ = 5 / 8 := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; norm_num
      linarith
    have hpr_w : ‖projPerp u w‖ < δ := by
      have heq : projPerp u w = projPerp u (w - (-(5 / 8 : ℝ)) • u) := by
        rw [projPerp_sub, projPerp_smul, projPerp_self hu, smul_zero, sub_zero]
      rw [heq]
      exact (norm_projPerp_le hu _).trans_lt hw
    have hin_w : -(3 / 4 : ℝ) < ⟪w, u⟫ ∧ ⟪w, u⟫ < -(1 / 2 : ℝ) := by
      have hdiff : ⟪w, u⟫ - (-(5 / 8 : ℝ)) = ⟪w - (-(5 / 8 : ℝ)) • u, u⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hcs : |⟪w - (-(5 / 8 : ℝ)) • u, u⟫| ≤ ‖w - (-(5 / 8 : ℝ)) • u‖ := by
        simpa [hu] using abs_real_inner_le_norm (w - (-(5 / 8 : ℝ)) • u) u
      have habs := abs_lt.mp (hcs.trans_lt hw_lt8)
      rw [← hdiff] at habs
      constructor <;> linarith [habs.1, habs.2]
    have hball : p + s • w ∈ Metric.ball p s := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      nlinarith
    have hcyl : p + s • w ∈ graphCylinder p u r' s' := by
      refine ⟨?_, ?_⟩
      · rw [add_sub_cancel_left, projPerp_smul, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
        have hs_r' : s ≤ r' := hs_le.trans (min_le_left _ _)
        nlinarith [norm_nonneg (projPerp u w)]
      · rw [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hs_pos]
        have habs_in : |⟪w, u⟫| < 3 / 4 := abs_lt.mpr ⟨hin_w.1, by linarith [hin_w.2]⟩
        have hs_s' : s ≤ s' / 2 := hs_le.trans (min_le_right _ _)
        nlinarith
    refine ⟨(hiff (p + s • w) hcyl).mpr ?_, hball⟩
    rw [add_sub_cancel_left, real_inner_smul_left, projPerp_smul]
    have hlip_b : |h (s • projPerp u w)| ≤ (L : ℝ) * (s * ‖projPerp u w‖) := by
      have hl := hlip.dist_le_mul (s • projPerp u w) 0
      rw [h0, Real.dist_eq, sub_zero, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hs_pos.le] at hl
      exact hl
    have hL_bound : (L : ℝ) * ‖projPerp u w‖ < 1 / 4 := by
      have hpr_L : ‖projPerp u w‖ < 1 / (4 * ((L : ℝ) + 1)) := hpr_w.trans_le (min_le_right _ _)
      have h1 : (L : ℝ) * ‖projPerp u w‖ ≤ (L : ℝ) * (1 / (4 * ((L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpr_L.le L.coe_nonneg
      have h2 : (L : ℝ) * (1 / (4 * ((L : ℝ) + 1))) < 1 / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact h1.trans_lt h2
    have hneg_s4 : -(s / 4) < h (s • projPerp u w) := by
      have h1 : (L : ℝ) * (s * ‖projPerp u w‖) < s / 4 := by
        have := mul_lt_mul_of_pos_left hL_bound hs_pos
        linarith
      linarith [(abs_le.mp hlip_b).1]
    nlinarith [hin_w.2]
  have hvol_eq : volume ((fun w => p + s • w) '' B₁) = ENNReal.ofReal (s ^ d) * c₀ := by
    have himg : (fun w => p + s • w) '' B₁ = (fun y => -p + y) ⁻¹' (s • B₁) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by abel⟩
      · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; abel⟩
    rw [himg, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hs_pos.le, finrank_euclideanSpace_fin]
  exact hvol_eq ▸ measure_mono hsub

/-- Determinant of the rank-one anisotropic scaling `w ↦ a • projPerp η w + b • (⟪w, η⟫ • η)`
along a unit vector `η ∈ ℝ^d` (`d ≥ 1`) equals `b * a ^ (d - 1)`, proved via an explicit
Householder reflection mapping `e₀` to `η`. -/
private lemma det_anisotropic_scaling {d : ℕ} (hd : 1 ≤ d)
    {η : EuclideanSpace ℝ (Fin d)} (hη : ‖η‖ = 1) (a b : ℝ) :
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun w => a • projPerp η w + b • (⟪w, η⟫ • η)
        map_add' := fun x y => by
          rw [projPerp_add, inner_add_left, add_smul]
          module
        map_smul' := fun c x => by
          rw [projPerp_smul, real_inner_smul_left, RingHom.id_apply]
          module }
    LinearMap.det L = b * a ^ (d - 1) := by
  intro L
  have : NeZero d := ⟨by omega⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  let L₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun w => a • projPerp e₀ w + b • (⟪w, e₀⟫ • e₀)
      map_add' := fun x y => by
        rw [projPerp_add, inner_add_left, add_smul]
        module
      map_smul' := fun c x => by
        rw [projPerp_smul, real_inner_smul_left, RingHom.id_apply]
        module }
  have hdet_L₀ : LinearMap.det L₀ = b * a ^ (d - 1) := by
    let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    have hmat : LinearMap.toMatrix B B L₀ =
        Matrix.diagonal (fun j : Fin d => if j = 0 then b else a) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by
        simp [B, EuclideanSpace.basisFun_apply]
      have he₀_eq : e₀ = EuclideanSpace.basisFun (Fin d) ℝ 0 := by
        simp [e₀, EuclideanSpace.basisFun_apply]
      have hinner_j : ⟪B j, e₀⟫ = if j = 0 then 1 else 0 := by
        rw [he₀_eq]
        simpa [B] using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal j 0
      have hL₀_Bj : L₀ (B j) = (if j = 0 then b else a) • B j := by
        change a • projPerp e₀ (B j) + b • (⟪B j, e₀⟫ • e₀) = _
        unfold projPerp
        rw [hinner_j]
        by_cases hj : j = 0
        · subst hj
          simp [hBj, e₀]
        · simp [hj]
      rw [hL₀_Bj, map_smul, Finsupp.smul_apply, smul_eq_mul, B.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, eq_comm]
    rw [hmat, Matrix.det_diagonal,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d => if j = 0 then b else a)
        (Finset.mem_univ (0 : Fin d))]
    simp only [↓reduceIte]
    have hprod : ∏ j ∈ Finset.univ.erase (0 : Fin d), (if j = 0 then b else a) = a ^ (d - 1) := by
      have h1 : ∀ j ∈ Finset.univ.erase (0 : Fin d), (if j = 0 then b else a) = a := fun j hj => by
        simp [(Finset.mem_erase.mp hj).1]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
    rw [hprod]
  by_cases hη_eq : η = e₀
  · have hLeq : L = L₀ := by
      ext w : 1
      change a • projPerp η w + b • (⟪w, η⟫ • η) = a • projPerp e₀ w + b • (⟪w, e₀⟫ • e₀)
      rw [hη_eq]
    rw [hLeq, hdet_L₀]
  · set v : EuclideanSpace ℝ (Fin d) := ‖η - e₀‖⁻¹ • (η - e₀)
    have hne : ‖η - e₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hη_eq)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]
    have hv_inner : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    let H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun w => w - (2 * ⟪w, v⟫) • v
        map_add' := fun x y => by rw [inner_add_left]; module
        map_smul' := fun c x => by rw [real_inner_smul_left, RingHom.id_apply]; module }
    have hH_inv : ∀ w, H (H w) = w := fun w => by
      dsimp only [H]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left, hv_inner]
      module
    have hH_comp : H.comp H = LinearMap.id := LinearMap.ext hH_inv
    have hH_inner : ∀ w w', ⟪H w, H w'⟫ = ⟪w, w'⟫ := fun w w' => by
      dsimp only [H]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hv_inner, real_inner_comm v w']
      ring
    have hH_e₀ : H e₀ = η := by
      have hsq : ‖η - e₀‖ ^ 2 = 2 - 2 * ⟪e₀, η⟫ := by
        rw [norm_sub_sq_real, hη, he₀_norm, real_inner_comm η e₀]
        ring
      have hin : ⟪e₀, η - e₀⟫ = -(‖η - e₀‖ ^ 2 / 2) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm]
        linarith
      have h2v : (2 * ⟪e₀, v⟫) • v = e₀ - η := by
        dsimp only [v]
        rw [real_inner_smul_right, hin, smul_smul]
        have hcoeff : 2 * (‖η - e₀‖⁻¹ * -(‖η - e₀‖ ^ 2 / 2)) * ‖η - e₀‖⁻¹ = -1 := by
          field_simp [hne]
        rw [hcoeff, neg_one_smul, neg_sub]
      change e₀ - (2 * ⟪e₀, v⟫) • v = η
      rw [h2v]
      abel
    have hH_η : H η = e₀ := by rw [← hH_e₀, hH_inv]
    have hL_conj : L = H.comp (L₀.comp H) := by
      ext w : 1
      change a • projPerp η w + b • (⟪w, η⟫ • η) =
        H (a • projPerp e₀ (H w) + b • (⟪H w, e₀⟫ • e₀))
      have hin : ⟪H w, e₀⟫ = ⟪w, η⟫ := by rw [← hH_η, hH_inner]
      have hpr : H (projPerp e₀ (H w)) = projPerp η w := by
        unfold projPerp
        rw [map_sub, map_smul, hH_inv, hin, hH_e₀]
      rw [map_add, map_smul, map_smul, map_smul, hpr, hin, hH_e₀]
    have hdet_H_sq : LinearMap.det H * LinearMap.det H = 1 := by
      rw [← LinearMap.det_comp, hH_comp, LinearMap.det_id]
    rw [hL_conj, LinearMap.det_comp, LinearMap.det_comp]
    calc LinearMap.det H * (LinearMap.det L₀ * LinearMap.det H)
        = (LinearMap.det H * LinearMap.det H) * LinearMap.det L₀ := by ring
      _ = b * a ^ (d - 1) := by rw [hdet_H_sq, one_mul, hdet_L₀]

/-- Volume upper bound for a thin quadratic slab around `x` normal to a unit vector `η`:
`volume {y | ‖projPerp η (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C * r^2} ≤
ENNReal.ofReal (C * r^(d + 1)) * volume (Metric.closedBall 0 2)`. -/
lemma volume_slab_le {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {η : EuclideanSpace ℝ (Fin d)} (hη : ‖η‖ = 1)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    volume { y : EuclideanSpace ℝ (Fin d) |
        ‖projPerp η (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C * r ^ 2 } ≤
      ENNReal.ofReal (C * r ^ (d + 1)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun w => r • projPerp η w + (C * r ^ 2) • (⟪w, η⟫ • η)
      map_add' := fun x₁ x₂ => by rw [projPerp_add, inner_add_left, add_smul]; module
      map_smul' := fun c x₁ => by
        rw [projPerp_smul, real_inner_smul_left, RingHom.id_apply]; module }
  have hsub : { y : EuclideanSpace ℝ (Fin d) |
        ‖projPerp η (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C * r ^ 2 } ⊆
      (fun z => x + z) '' (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
    intro y ⟨hpr, hin⟩
    set w : EuclideanSpace ℝ (Fin d) :=
      r⁻¹ • projPerp η (y - x) + ((C * r ^ 2)⁻¹ * ⟪y - x, η⟫) • η
    have hw_mem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖r⁻¹ • projPerp η (y - x)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        calc r⁻¹ * ‖projPerp η (y - x)‖ ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hpr (inv_nonneg.mpr hr.le)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      have h2 : ‖((C * r ^ 2)⁻¹ * ⟪y - x, η⟫) • η‖ ≤ 1 := by
        have hCr_pos : 0 < C * r ^ 2 := by positivity
        rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hCr_pos)]
        calc (C * r ^ 2)⁻¹ * |⟪y - x, η⟫| ≤ (C * r ^ 2)⁻¹ * (C * r ^ 2) :=
              mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr hCr_pos.le)
          _ = 1 := inv_mul_cancel₀ hCr_pos.ne'
      exact (norm_add_le _ _).trans (by linarith)
    have hLw : L w = y - x := by
      have hpr_w : projPerp η w = r⁻¹ • projPerp η (y - x) := by
        dsimp only [w]
        rw [projPerp_add, projPerp_smul, projPerp_projPerp hη, projPerp_smul, projPerp_self hη,
          smul_zero, add_zero]
      have hin_w : ⟪w, η⟫ = (C * r ^ 2)⁻¹ * ⟪y - x, η⟫ := by
        dsimp only [w]
        rw [inner_add_left, real_inner_smul_left, inner_projPerp_self hη, mul_zero, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hη, one_pow, mul_one]
      have hCr_ne : C * r ^ 2 ≠ 0 := by positivity
      change r • projPerp η w + (C * r ^ 2) • (⟪w, η⟫ • η) = y - x
      rw [hpr_w, hin_w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_smul,
        ← mul_assoc, mul_inv_cancel₀ hCr_ne, one_mul, projPerp_add_inner_smul]
    exact ⟨y - x, ⟨w, hw_mem, hLw⟩, add_sub_cancel x y⟩
  have hdet : LinearMap.det L = C * r ^ (d + 1) := by
    have h1 := det_anisotropic_scaling hd hη r (C * r ^ 2)
    have hpow : C * r ^ 2 * r ^ (d - 1) = C * r ^ (d + 1) := by
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    exact h1.trans hpow
  have htr : (fun z => x + z) '' (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) =
      (fun y => -x + y) ⁻¹' (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa [neg_add_cancel_left] using hz
    · intro hy; exact ⟨-x + y, hy, add_neg_cancel_left x y⟩
  calc volume { y | ‖projPerp η (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C * r ^ 2 }
      ≤ volume ((fun z => x + z) '' (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)) :=
          measure_mono hsub
    _ = volume (L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
        rw [htr, measure_preimage_add]
    _ = ENNReal.ofReal |LinearMap.det L| *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) :=
        Measure.addHaar_image_linearMap volume L _
    _ = ENNReal.ofReal (C * r ^ (d + 1)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
        rw [hdet, abs_of_pos (by positivity)]

end BoundaryGeometryHelpers

section BoundaryTearSigmaFinite

variable {d k : ℕ}
variable {S : SourceData d}
variable {Y : Set (EuclideanSpace ℝ (Fin d))}
variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}
variable {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
variable {lam Lam : ℝ}

/-- Part (e) of Lemma 5.2 (`lem:jump-structure`, `appendices/liftedHessians.tex:231-249`):
the boundary tear `∂Σ = closure Σ ∩ ∂Ω` is `σ`-finite for `μHE[d - 2]`. -/
theorem jump_sigmaFinite_tearBoundary (hd : 2 ≤ d) (hY : IsCompact Y) [IsProbabilityMeasure ν]
    (hν : ν Yᶜ = 0) (hφ : IsBrenierPotential S Y ν φ)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    ∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ ⋃ n, E n ∧
      ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤ := by
  set g := jumpTearGeometry hY hν hφ hJ
  have hlam_pos : 0 < lam := hJ.lam_pos
  have hLam_pos : 0 < Lam := hJ.lam_pos.trans_le hJ.lam_le_Lam
  -- Global convex Lipschitz extension `u_ext(y) = Φ(y) + infDist y Ω`.
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := jumpConvexExt S.Ω ν φ
  let u_ext : EuclideanSpace ℝ (Fin d) → ℝ := fun y => Φ y + Metric.infDist y S.Ω
  have hu_conv : ConvexOn ℝ Set.univ u_ext :=
    (jump_convexOn_convexExt hY hν hφ hJ).add
      (convexOn_infDist_of_isCompact_convex S.isCompact_Ω S.nonempty_Ω S.convex_Ω)
  obtain ⟨LΦ, hLΦ⟩ := jump_lipschitzWith_convexExt hY hν hφ hJ
  have hu_lip : LipschitzWith (LΦ + 1) u_ext := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hLΦ.dist_le_mul x y
    have h2 := (Metric.lipschitz_infDist_pt S.Ω).dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_one, one_mul] at h1 h2 ⊢
    calc |Φ x + Metric.infDist x S.Ω - (Φ y + Metric.infDist y S.Ω)|
        = |(Φ x - Φ y) + (Metric.infDist x S.Ω - Metric.infDist y S.Ω)| := by ring_nf
      _ ≤ |Φ x - Φ y| + |Metric.infDist x S.Ω - Metric.infDist y S.Ω| := abs_add_le _ _
      _ ≤ (LΦ : ℝ) * dist x y + dist x y := add_le_add h1 h2
      _ = ((LΦ : ℝ) + 1) * dist x y := by ring
  -- Bounded open convex ball `U ⊇ S.Ω` for `EXT-GMT-2`.
  obtain ⟨RΩ, hRΩ⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set U : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max RΩ 0 + 1)
  have hΩ_sub_U : S.Ω ⊆ U := fun y hy => by
    have hle : ‖y‖ ≤ RΩ := by simpa [Metric.mem_closedBall, dist_zero_right] using hRΩ hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith [le_max_left RΩ 0]
  -- Apply `EXT-GMT-2` with `m = 2` to `u_ext` on `U`.
  obtain ⟨⟨E, hE_cov, hE_fin⟩, _⟩ :=
    ext_alberti_ambrosio_cannarsa 2 (by decide) hd Metric.isOpen_ball (convex_ball _ _)
      Metric.isBounded_ball hu_conv hu_lip
  refine ⟨E, fun x hx_tb => hE_cov ⟨hΩ_sub_U (S.isCompact_Ω.isClosed.closure_eq ▸ hx_tb.2.1), ?_⟩,
    hE_fin⟩
  -- Step 1: Every `x ∈ tearBoundary` lies in `closure Ω_i ∩ closure Ω_j` for some `i < j`.
  have hxΩ : x ∈ S.Ω := S.isCompact_Ω.isClosed.closure_eq ▸ hx_tb.2.1
  have hx_nint : x ∉ interior S.Ω := hx_tb.2.2
  have hex_pair : ∃ i j : Fin k, i < j ∧
      x ∈ closure (componentRegion g.G g.Y i) ∧ x ∈ closure (componentRegion g.G g.Y j) := by
    let Pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
    have htear_sub : tear g.Ω g.G g.Y ⊆
        ⋃ p ∈ Pairs, closure (componentRegion g.G g.Y p.1) ∩
          closure (componentRegion g.G g.Y p.2) := by
      intro y hy
      have h2 := g.two_closures_of_mem_tear y hy
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have ha' : y ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
      have hb' : y ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Set.mem_iUnion₂.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ha', hb'⟩
      · exact Set.mem_iUnion₂.mpr
          ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hb', ha'⟩
    have hclosed : IsClosed
        (⋃ p ∈ Pairs, closure (componentRegion g.G g.Y p.1) ∩
          closure (componentRegion g.G g.Y p.2)) :=
      Pairs.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure.inter isClosed_closure
    have hmem := closure_minimal htear_sub hclosed hx_tb.1
    obtain ⟨⟨i, j⟩, hp, hi, hj⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, hi, hj⟩
  obtain ⟨i, j, hij, hi_cl, hj_cl⟩ := hex_pair
  -- Step 2: Supporting outward unit normal `η` at `x ∈ frontier S.Ω`.
  obtain ⟨η, hη_norm, hη_Ω, hη_sub⟩ :=
    exists_outward_unit_normal_of_frontier S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω hx_tb.2
  -- Step 3: For any active component `l`, `volume (Ω_l ∩ B_r(x)) ≥ c_l * r^d` for small `r > 0`.
  have hcone_lower : ∀ (l : Fin k) (hl : x ∈ closure (componentRegion g.G g.Y l)),
      ∃ (c_l : ℝ) (r_max : ℝ), 0 < c_l ∧ 0 < r_max ∧
        ∀ r : ℝ, 0 < r → r ≤ r_max →
          ENNReal.ofReal (c_l * r ^ d) ≤ volume (componentRegion g.G g.Y l ∩ Metric.ball x r) := by
    intro l hl
    set pl := g.gradPhiAt l hl
    have hpl_Y : pl ∈ Y_comp l := g.gradPhiAt_mem_Y l hl
    have hpl_G : g.G pl = x := g.G_gradPhiAt l hl
    have hpl_fr : pl ∈ frontier (interior (Y_comp l)) := by
      refine ⟨(hJ.closure_interior_Y l).symm ▸ hpl_Y, fun hmem => hx_nint ?_⟩
      rw [interior_interior] at hmem
      have hx_in_l : x ∈ componentRegion g.G g.Y l := ⟨pl, hmem, hpl_G⟩
      exact jump_componentRegion_subset_interior hY hν hφ hJ l hx_in_l
    obtain ⟨c₀, s_max, hc₀_pos, hs_max_pos, hcone_Y⟩ :=
      volume_inter_ball_ge_of_isBoundedLipschitzDomain (hJ.isBoundedLipschitz_interior_Y l) hpl_fr
    have hc₀_fin : c₀ ≠ ⊤ := by
      have hle := hcone_Y s_max hs_max_pos le_rfl
      have hfin : volume (interior (Y_comp l) ∩ Metric.ball pl s_max) < ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hs_max_pos d)).ne'] at hle
      exact hfin.ne (top_unique hle)
    have hc₀_real_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_fin
    set c_l : ℝ := (lam / Lam) ^ d * c₀.toReal
    have hcl_pos : 0 < c_l := by positivity
    refine ⟨c_l, lam⁻¹ * s_max, hcl_pos, by positivity, fun r hr_pos hr_le => ?_⟩
    set s : ℝ := lam * r
    have hs_pos : 0 < s := mul_pos hlam_pos hr_pos
    have hs_le : s ≤ s_max := by
      have := mul_le_mul_of_nonneg_left hr_le hlam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at this
    have hY_sub : interior (Y_comp l) ∩ Metric.ball pl s ⊆
        gradient φ '' (componentRegion g.G g.Y l ∩ Metric.ball x r) := by
      intro q ⟨hq_int, hq_ball⟩
      refine ⟨g.G q, ⟨⟨q, hq_int, rfl⟩, ?_⟩, ?_⟩
      · rw [Metric.mem_ball] at hq_ball ⊢
        have hlip_G := (jump_lipschitz_G hY hν hφ hJ).dist_le_mul q pl
        change dist (g.G q) (g.G pl) ≤ lam⁻¹ * dist q pl at hlip_G
        rw [hpl_G] at hlip_G
        have hlt : lam⁻¹ * dist q pl < lam⁻¹ * s :=
          mul_lt_mul_of_pos_left hq_ball (inv_pos.mpr hlam_pos)
        have hmul : lam⁻¹ * s = r := by
          dsimp only [s]; rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        exact hlip_G.trans_lt (hmul ▸ hlt)
      · have hpg := jump_gradient_on_componentRegion hY hν hφ hJ l ⟨q, hq_int, rfl⟩
        exact jump_injOn_G_on_Y hJ l hpg.1 (interior_subset hq_int) hpg.2
    have hvol_lip := volume_image_le_of_lipschitzOnWith
      ((jump_lipschitzOn_gradient_componentRegion hY hν hφ hJ l).mono
        (Set.inter_subset_left (t := Metric.ball x r)))
    have hstep1 : ENNReal.ofReal (s ^ d) * c₀ ≤
        ENNReal.ofReal (Lam ^ d) * volume (componentRegion g.G g.Y l ∩ Metric.ball x r) := by
      let Lam_nn : ℝ≥0 := ⟨Lam, hLam_pos.le⟩
      have hcoe : (Lam_nn : ℝ≥0∞) = ENNReal.ofReal Lam :=
        (ENNReal.ofReal_eq_coe_nnreal hLam_pos.le).symm
      calc ENNReal.ofReal (s ^ d) * c₀
          ≤ volume (interior (Y_comp l) ∩ Metric.ball pl s) := hcone_Y s hs_pos hs_le
        _ ≤ volume (gradient φ '' (componentRegion g.G g.Y l ∩ Metric.ball x r)) :=
            measure_mono hY_sub
        _ ≤ (Lam_nn : ℝ≥0∞) ^ d *
              volume (componentRegion g.G g.Y l ∩ Metric.ball x r) := hvol_lip
        _ = ENNReal.ofReal (Lam ^ d) *
              volume (componentRegion g.G g.Y l ∩ Metric.ball x r) := by
            rw [hcoe, ← ENNReal.ofReal_pow hLam_pos.le]
    have hinv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Lam ^ d) :=
      ENNReal.ofReal_pos.mpr (pow_pos hLam_pos d)
    have hmul_inv : (ENNReal.ofReal (Lam ^ d))⁻¹ * (ENNReal.ofReal (s ^ d) * c₀) ≤
        (ENNReal.ofReal (Lam ^ d))⁻¹ *
          (ENNReal.ofReal (Lam ^ d) * volume (componentRegion g.G g.Y l ∩ Metric.ball x r)) := by
      gcongr
    rw [← mul_assoc (ENNReal.ofReal (Lam ^ d))⁻¹ (ENNReal.ofReal (Lam ^ d)),
      ENNReal.inv_mul_cancel hinv_pos.ne' ENNReal.ofReal_ne_top, one_mul] at hmul_inv
    refine le_trans ?_ hmul_inv
    rw [← ENNReal.ofReal_toReal hc₀_fin, ← mul_assoc,
      ← ENNReal.ofReal_inv_of_pos (pow_pos hLam_pos d),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp only [c_l, s]
    rw [div_pow, mul_pow]
    field_simp [hLam_pos.ne']
  -- Step 4: Rule out `η = u` and `η = -u`, where `u = ‖p_j - p_i‖⁻¹ • (p_j - p_i)`.
  set pi := g.gradPhiAt i hi_cl
  set pj := g.gradPhiAt j hj_cl
  have hpi_Y : pi ∈ Y_comp i := g.gradPhiAt_mem_Y i hi_cl
  have hpj_Y : pj ∈ Y_comp j := g.gradPhiAt_mem_Y j hj_cl
  have hdiff_ne : pj - pi ≠ 0 := sub_ne_zero.mpr fun heq =>
    Set.disjoint_left.mp (hJ.disjoint_Y hij.ne) hpi_Y (heq ▸ hpj_Y)
  have hdiff_pos : 0 < ‖pj - pi‖ := norm_pos_iff.mpr hdiff_ne
  set u : EuclideanSpace ℝ (Fin d) := ‖pj - pi‖⁻¹ • (pj - pi)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdiff_pos.le),
      inv_mul_cancel₀ hdiff_pos.ne']
  have hquad := jump_quadratic_sides hY hν hφ hJ hij.ne hi_cl hj_cl
  set C_q : ℝ := Lam / ‖pj - pi‖
  have hCq_pos : 0 < C_q := div_pos hLam_pos hdiff_pos
  have hball2_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≠ ⊤ :=
    isCompact_closedBall _ _ |>.measure_lt_top.ne
  have hslab_contra : ∀ (l : Fin k) (hl : x ∈ closure (componentRegion g.G g.Y l)),
      (∀ y ∈ componentRegion g.G g.Y l, -(C_q * ‖y - x‖ ^ 2) ≤ ⟪η, y - x⟫) → False := by
    intro l hl hlow
    obtain ⟨c_l, r_max, hcl_pos, hr_max_pos, hcl_bound⟩ := hcone_lower l hl
    set V₂ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)).toReal
    have hV₂_nn : 0 ≤ V₂ := ENNReal.toReal_nonneg
    set r : ℝ := min r_max (c_l / (2 * (C_q * V₂ + 1)))
    have hr_pos : 0 < r := lt_min hr_max_pos (div_pos hcl_pos (by positivity))
    have hr_le : r ≤ r_max := min_le_left _ _
    have hsub_slab : componentRegion g.G g.Y l ∩ Metric.ball x r ⊆
        { y | ‖projPerp η (y - x)‖ ≤ r ∧ |⟪y - x, η⟫| ≤ C_q * r ^ 2 } := by
      intro y ⟨hyl, hyB⟩
      have hy_norm : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      have hy_Ω : y ∈ S.Ω :=
        interior_subset (jump_componentRegion_subset_interior hY hν hφ hJ l hyl)
      have hup : ⟪η, y - x⟫ ≤ 0 := hη_Ω y hy_Ω
      have hlo : -(C_q * r ^ 2) ≤ ⟪η, y - x⟫ := by
        have hsq : ‖y - x‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (y - x)]) hy_norm.le
        have := hlow y hyl
        nlinarith
      refine ⟨(norm_projPerp_le hη_norm (y - x)).trans hy_norm.le, ?_⟩
      rw [← real_inner_comm (y - x) η, abs_le]
      exact ⟨hlo, hup.trans (by positivity)⟩
    have hcomb : ENNReal.ofReal (c_l * r ^ d) ≤
        ENNReal.ofReal (C_q * r ^ (d + 1)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) :=
      (hcl_bound r hr_pos hr_le).trans
        ((measure_mono hsub_slab).trans (volume_slab_le (by omega) x hη_norm hr_pos hCq_pos))
    rw [← ENNReal.ofReal_toReal hball2_fin, ← ENNReal.ofReal_mul (by positivity)] at hcomb
    have hreal : c_l * r ^ d ≤ C_q * r ^ (d + 1) * V₂ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hr_pow_pos : 0 < r ^ d := pow_pos hr_pos d
    have hdiv : c_l ≤ C_q * V₂ * r := by
      have h1 : c_l * r ^ d ≤ (C_q * V₂ * r) * r ^ d := by
        have heq : (C_q * V₂ * r) * r ^ d = C_q * r ^ (d + 1) * V₂ := by
          rw [pow_succ]; ring
        rw [heq]
        exact hreal
      exact le_of_mul_le_mul_right h1 hr_pow_pos
    have hr_small : r ≤ c_l / (2 * (C_q * V₂ + 1)) := min_le_right _ _
    have hlt : C_q * V₂ * r < c_l := by
      calc C_q * V₂ * r ≤ (C_q * V₂ + 1) * r := by nlinarith
        _ ≤ (C_q * V₂ + 1) * (c_l / (2 * (C_q * V₂ + 1))) :=
            mul_le_mul_of_nonneg_left hr_small (by positivity)
        _ = c_l / 2 := by field_simp [show C_q * V₂ + 1 ≠ 0 by positivity]
        _ < c_l := by linarith
    linarith
  have hη_ne_u : η ≠ u := fun heq => hslab_contra j hj_cl fun y hyj => by
    rw [heq]
    have h1 := hquad.2 y (subset_closure hyj)
    dsimp only [C_q]
    linarith
  have hη_ne_neg_u : η ≠ -u := fun heq => hslab_contra i hi_cl fun y hyi => by
    rw [heq, inner_neg_left]
    have h1 := hquad.1 y (subset_closure hyi)
    dsimp only [C_q]
    linarith
  -- Step 5: Show `pj - pi` and `η` are linearly independent vectors in `vectorSpan ℝ (∂u_ext(x))`.
  have hsub_add : ∀ {p q : EuclideanSpace ℝ (Fin d)},
      p ∈ convexSubdiffOn Set.univ Φ x →
      q ∈ convexSubdiffOn Set.univ (fun y => Metric.infDist y S.Ω) x →
      p + q ∈ convexSubdiffOn Set.univ u_ext x := by
    intro p q hp hq
    refine ⟨Set.mem_univ x, fun y _ => ?_⟩
    dsimp only [u_ext]
    rw [inner_add_left]
    linarith [hp.2 y (Set.mem_univ y), hq.2 y (Set.mem_univ y)]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin d)) ∈
      convexSubdiffOn Set.univ (fun y => Metric.infDist y S.Ω) x :=
    ⟨Set.mem_univ x, fun y _ => by
      dsimp only
      rw [Metric.infDist_zero_of_mem hxΩ, inner_zero_left, add_zero]
      exact Metric.infDist_nonneg⟩
  have hpi_sub : pi ∈ convexSubdiffOn Set.univ Φ x := by
    rw [jump_subdiff_convexExt_eq_convexHull hY hν hφ hJ hxΩ]
    exact subset_convexHull ℝ _ ⟨i, hi_cl, hpi_Y, g.G_gradPhiAt i hi_cl⟩
  have hpj_sub : pj ∈ convexSubdiffOn Set.univ Φ x := by
    rw [jump_subdiff_convexExt_eq_convexHull hY hν hφ hJ hxΩ]
    exact subset_convexHull ℝ _ ⟨j, hj_cl, hpj_Y, g.G_gradPhiAt j hj_cl⟩
  have hmem_pi : pi ∈ convexSubdiffOn Set.univ u_ext x := by
    simpa using hsub_add hpi_sub h0_sub
  have hmem_pj : pj ∈ convexSubdiffOn Set.univ u_ext x := by
    simpa using hsub_add hpj_sub h0_sub
  have hmem_piη : pi + η ∈ convexSubdiffOn Set.univ u_ext x := hsub_add hpi_sub hη_sub
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    vectorSpan ℝ (convexSubdiffOn Set.univ u_ext x)
  have hv1_W : pj - pi ∈ W := vsub_mem_vectorSpan ℝ hmem_pj hmem_pi
  have hv2_W : η ∈ W := by
    have := vsub_mem_vectorSpan ℝ hmem_piη hmem_pi
    simpa [vsub_eq_sub, add_sub_cancel_left] using this
  let T : (Fin 2 → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c => ⟨c 0 • (pj - pi) + c 1 • η, W.add_mem (W.smul_mem _ hv1_W)
        (W.smul_mem _ hv2_W)⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change (c₁ 0 + c₂ 0) • (pj - pi) + (c₁ 1 + c₂ 1) • η =
          (c₁ 0 • (pj - pi) + c₁ 1 • η) + (c₂ 0 • (pj - pi) + c₂ 1 • η)
        module
      map_smul' := fun r c => by
        apply Subtype.ext
        change (r * c 0) • (pj - pi) + (r * c 1) • η = r • (c 0 • (pj - pi) + c 1 • η)
        module }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hvec : c 0 • (pj - pi) + c 1 • η = 0 := congrArg Subtype.val hc
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      set α : ℝ := -(c 0 / c 1) * ‖pj - pi‖
      have hη_eq : η = α • u := by
        have h1 : c 1 • η = (-c 0) • (pj - pi) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hvec
        have h2 : η = ((c 1)⁻¹ * (-c 0)) • (pj - pi) := by
          have := congrArg (fun z => (c 1)⁻¹ • z) h1
          simpa [smul_smul, inv_mul_cancel₀ h1ne] using this
        rw [h2]
        dsimp only [α, u]
        rw [smul_smul]
        congr 1
        field_simp [h1ne, hdiff_pos.ne']
      have hα_abs : |α| = 1 := by
        have h1 := congrArg norm hη_eq
        rw [hη_norm, norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
        exact h1.symm
      rcases eq_or_eq_neg_of_abs_eq hα_abs with hα1 | hαm1
      · exact hη_ne_u (by rw [hη_eq, hα1, one_smul])
      · exact hη_ne_neg_u (by rw [hη_eq, hαm1, neg_one_smul])
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hvec
      exact hvec.resolve_right hdiff_ne
    ext m
    fin_cases m
    · exact hc0
    · exact hc1
  calc (2 : ℕ) = Module.finrank ℝ (Fin 2 → ℝ) := (Module.finrank_fin_fun ℝ).symm
    _ ≤ Module.finrank ℝ W := LinearMap.finrank_le_finrank_of_injective hT_inj

end BoundaryTearSigmaFinite

end LaguerreLaplacian

end
