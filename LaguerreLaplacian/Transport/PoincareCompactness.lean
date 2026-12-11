/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.HilbertSchmidtCompact
public import LaguerreLaplacian.Transport.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Translation Estimate, Discrete Poincaré Inequality, and Compactness

Proves the three pure-Mathlib Phase 2 estimates (`sections/fourestimates.tex:9-100`) completely
sorry-free with **zero external axioms**:

1. `LaguerreLaplacian.lem_translation_estimate` (`eq:translation`, `fourestimates.tex:25-26`):
   segment-walking + Cauchy--Schwarz + Cavalieri prism volume formula via Mathlib's
   `EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral`.
2. `LaguerreLaplacian.lem_poincare` (`lem:poincare`, `fourestimates.tex:9-19`):
   mass-vs-Lebesgue variance identity + Fubini change of variables + `lem_translation_estimate`,
   yielding the exact uniform constant `poincareConst S Y`.
3. `LaguerreLaplacian.lem_compactness` (`lem:compactness`, `fourestimates.tex:70-75`):
   ball-averaging integral operators via `LaguerreLaplacian.Analysis.restrictKernelOp` and
   `isCompactOperator_restrictKernelOp` + uniform `O(r)` energy approximation via
   `lem_translation_estimate` + total boundedness in `L²(μ)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Cavalieri Prism Volume and Facet Measure Bounds -/

section PrismVolume

/-- Closed swept prism `F^{ij} - [0, 1] · δ` for a facet `F^{ij}` and shift `δ`. -/
private def facetPrism {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin T.n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p : EuclideanSpace ℝ (Fin d) × ℝ => p.1 - p.2 • δ) ''
    (laguerreFacet Ω T w i j ×ˢ Icc (0 : ℝ) 1)

private lemma isCompact_laguerreFacet {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) : IsCompact (laguerreFacet S.Ω T w i j) :=
  (isCompact_laguerreCell S T w i).inter_right
    (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)

private lemma isCompact_facetPrism {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin T.n) :
    IsCompact (facetPrism S.Ω T w δ i j) :=
  ((isCompact_laguerreFacet S T w i j).prod isCompact_Icc).image (by fun_prop)

private lemma mem_facetPrism_of_mem_facet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {T : DiscreteTarget d Y}
    {w : Fin T.n → ℝ} {δ x : EuclideanSpace ℝ (Fin d)} {i j : Fin T.n}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hmem : x + t • δ ∈ laguerreFacet Ω T w i j) :
    x ∈ facetPrism Ω T w δ i j :=
  ⟨(x + t • δ, t), ⟨hmem, ht⟩, by simp⟩

private lemma facetNormal_norm {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) {i j : Fin T.n} (hij : i ≠ j) :
    ‖facetNormal T i j‖ = 1 := by
  have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr fun h => hij (T.z_inj h.symm)
  have hpos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
  simp only [facetNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

private lemma facetNormal_ne_zero {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) {i j : Fin T.n} (hij : i ≠ j) :
    facetNormal T i j ≠ 0 := by
  intro h0
  have := facetNormal_norm T hij
  rw [h0, norm_zero] at this
  exact zero_ne_one this

private lemma inner_facetNormal_eq_zero_of_mem_hyperplane {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} {p₀ y : EuclideanSpace ℝ (Fin d)}
    (hp₀ : p₀ ∈ laguerreHyperplane T w i j) (hy : y ∈ laguerreHyperplane T w i j) :
    ⟪y - p₀, facetNormal T i j⟫ = 0 := by
  change ⟪p₀, T.z j - T.z i⟫ = _ at hp₀
  change ⟪y, T.z j - T.z i⟫ = _ at hy
  simp only [facetNormal, real_inner_smul_right, inner_sub_left, hy, hp₀, sub_self]

private lemma mem_mk'_orth_iff_inner_eq {d : ℕ}
    {p₀ n q : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (s : ℝ) :
    q ∈ AffineSubspace.mk' (s • n +ᵥ p₀) (ℝ ∙ n)ᗮ ↔ ⟪q - p₀, n⟫ = s := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, vadd_eq_add, Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h n (Submodule.mem_span_singleton_self n)
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, real_inner_comm q n, real_inner_comm p₀ n] at h1
    rw [inner_sub_left]
    linarith
  · intro h x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm q n, real_inner_comm p₀ n]
    rw [inner_sub_left] at h
    have : ⟪q, n⟫ - (s + ⟪p₀, n⟫) = 0 := by linarith
    rw [this, mul_zero]

/-- **Cavalieri prism volume formula (pure Mathlib via `euclideanHausdorffMeasure_eq_lintegral`):**
for `i ≠ j` and any vector `δ` with `⟪n^{ij}, δ⟫ > 0`, the swept closed prism
`P = F^{ij} - [0, 1] · δ` satisfies `volume P = ENNReal.ofReal ⟪n^{ij}, δ⟫ * μHE[d - 1] F^{ij}`. -/
private lemma volume_facetPrism {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (δ : EuclideanSpace ℝ (Fin d)) {i j : Fin T.n}
    (hij : i ≠ j) (hα : 0 < ⟪facetNormal T i j, δ⟫) :
    volume (facetPrism S.Ω T w δ i j) =
      ENNReal.ofReal ⟪facetNormal T i j, δ⟫ *
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (laguerreFacet S.Ω T w i j) := by
  set F := laguerreFacet S.Ω T w i j
  set P := facetPrism S.Ω T w δ i j
  set n := facetNormal T i j
  set α := ⟪n, δ⟫
  rcases F.eq_empty_or_nonempty with hF_empty | ⟨p₀, hp₀⟩
  · have hP_empty : P = ∅ := by
      change (fun p : EuclideanSpace ℝ (Fin d) × ℝ => p.1 - p.2 • δ) '' (F ×ˢ Icc (0 : ℝ) 1) = ∅
      rw [hF_empty, Set.empty_prod, Set.image_empty]
    simp [hP_empty, hF_empty]
  · have hn_norm : ‖n‖ = 1 := facetNormal_norm T hij
    have hn_ne : n ≠ 0 := facetNormal_ne_zero T hij
    have hP_meas : MeasurableSet P := (isCompact_facetPrism S T w δ i j).isClosed.measurableSet
    have hcav := EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral p₀ hn_ne hP_meas
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hdim, EuclideanSpace.euclideanHausdorffMeasure_eq_volume d] at hcav
    have hn_enorm : ‖n‖ₑ = 1 := by
      rw [← ofReal_norm, hn_norm, ENNReal.ofReal_one]
    rw [hn_enorm, one_mul] at hcav
    have hslice : ∀ s : ℝ,
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (P ∩ (AffineSubspace.mk' (s • n +ᵥ p₀) (ℝ ∙ n)ᗮ : Set _)) =
          (Icc (-α) 0).indicator (fun _ =>
            (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) F) s := by
      intro s
      by_cases hs : s ∈ Icc (-α) 0
      · rw [indicator_of_mem hs]
        set t : ℝ := -s / α
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hs.2]) hα.le
        have ht1 : t ≤ 1 := (div_le_one hα).mpr (by linarith [hs.1])
        have heq : P ∩ (AffineSubspace.mk' (s • n +ᵥ p₀) (ℝ ∙ n)ᗮ : Set _) =
            ((-t • δ) +ᵥ ·) '' F := by
          ext q
          simp only [mem_inter_iff, SetLike.mem_coe, mem_mk'_orth_iff_inner_eq hn_norm s,
            mem_image]
          constructor
          · rintro ⟨⟨⟨y, t'⟩, ⟨hy, ht'⟩, rfl⟩, hinner⟩
            have hy_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hy
            have hp₀_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hp₀
            have hy0 := inner_facetNormal_eq_zero_of_mem_hyperplane T w hp₀_hp hy_hp
            have hcalc : ⟪y - t' • δ - p₀, n⟫ = -(t' * α) := by
              have hsub : y - t' • δ - p₀ = (y - p₀) - t' • δ := by abel
              rw [hsub, inner_sub_left, hy0, real_inner_smul_left, real_inner_comm n δ]
              change 0 - t' * α = -(t' * α)
              ring
            have ht'_eq : t' = t := by
              have hmul : t' * α = -s := by linarith [hinner, hcalc]
              dsimp only [t]
              rw [eq_div_iff hα.ne', hmul]
            refine ⟨y, hy, ?_⟩
            rw [ht'_eq, vadd_eq_add, neg_smul]
            abel_nf
          · rintro ⟨y, hy, rfl⟩
            have hy_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hy
            have hp₀_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hp₀
            have hy0 := inner_facetNormal_eq_zero_of_mem_hyperplane T w hp₀_hp hy_hp
            refine ⟨⟨(y, t), ⟨hy, ht0, ht1⟩, by rw [vadd_eq_add, neg_smul]; abel_nf⟩, ?_⟩
            have hsub : ((-t • δ) +ᵥ y) - p₀ = (y - p₀) - t • δ := by
              rw [vadd_eq_add, neg_smul]; abel_nf
            rw [hsub, inner_sub_left, hy0, real_inner_smul_left, real_inner_comm n δ]
            change 0 - t * α = s
            dsimp only [t]
            rw [div_mul_cancel₀ _ hα.ne']
            ring
        rw [heq]
        have hiso : Isometry (fun y : EuclideanSpace ℝ (Fin d) => (-t • δ) +ᵥ y) :=
          Isometry.of_dist_eq fun a b => by simp [dist_eq_norm, vadd_eq_add]
        exact hiso.euclideanHausdorffMeasure_image F
      · rw [indicator_of_notMem hs]
        have hempty : P ∩ (AffineSubspace.mk' (s • n +ᵥ p₀) (ℝ ∙ n)ᗮ : Set _) = ∅ := by
          ext q
          simp only [mem_inter_iff, SetLike.mem_coe, mem_mk'_orth_iff_inner_eq hn_norm s,
            mem_empty_iff_false, iff_false, not_and]
          rintro ⟨⟨y, t'⟩, ⟨hy, ht'⟩, rfl⟩ hinner
          have hy_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hy
          have hp₀_hp := laguerreFacet_subset_hyperplane S.Ω T w i j hp₀
          have hy0 := inner_facetNormal_eq_zero_of_mem_hyperplane T w hp₀_hp hy_hp
          have hcalc : ⟪y - t' • δ - p₀, n⟫ = -(t' * α) := by
            have hsub : y - t' • δ - p₀ = (y - p₀) - t' • δ := by abel
            rw [hsub, inner_sub_left, hy0, real_inner_smul_left, real_inner_comm n δ]
            change 0 - t' * α = -(t' * α)
            ring
          apply hs
          refine ⟨?_, ?_⟩ <;> nlinarith [ht'.1, ht'.2, hα, hinner, hcalc]
        rw [hempty, measure_empty]
    rw [hcav]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_neg_eq_add,
      zero_add, mul_comm]

/-- Every Laguerre facet has finite `(d - 1)`-dimensional Euclidean Hausdorff measure
(proved in 3 lines by applying `volume_facetPrism` to the unit normal `δ = n^{ij}`). -/
private lemma euclideanHausdorffMeasure_laguerreFacet_lt_top {d : ℕ} [NeZero d]
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (laguerreFacet S.Ω T w i j) < ⊤ := by
  have hα : ⟪facetNormal T i j, facetNormal T i j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, facetNormal_norm T hij, one_pow]
  have hv := volume_facetPrism S T w (facetNormal T i j) hij (by linarith)
  rw [hα, ENNReal.ofReal_one, one_mul] at hv
  rw [← hv]
  exact (isCompact_facetPrism S T w (facetNormal T i j) i j).measure_lt_top

/-- Facet mass lower bound `ρ_- · μHE[d - 1](F^{ij}) ≤ m^{ij}`. -/
private lemma rhoMin_mul_hausdorff_le_facetMass {d : ℕ} [NeZero d]
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j) :
    S.rhoMin * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        (laguerreFacet S.Ω T w i j)).toReal ≤ facetMass S T w i j := by
  set F := laguerreFacet S.Ω T w i j
  set νH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  have hF_comp : IsCompact F := isCompact_laguerreFacet S T w i j
  have hF_meas : MeasurableSet F := hF_comp.isClosed.measurableSet
  have hF_lt : νH F < ⊤ := euclideanHausdorffMeasure_laguerreFacet_lt_top S T w hij
  have hfin : IsFiniteMeasure (νH.restrict F) := isFiniteMeasure_restrict.mpr hF_lt.ne
  have hρ_cont : ContinuousOn S.ρ F := S.continuousOn_ρ.mono fun _ hx => hx.1.1
  have hρ_int : IntegrableOn S.ρ F νH := by
    refine Integrable.mono' (integrable_const S.rhoMax)
      (hρ_cont.aestronglyMeasurable hF_meas) ?_
    refine (ae_restrict_iff' hF_meas).mpr (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (S.pos_ρ x hx.1.1)]
    exact S.le_rhoMax hx.1.1
  have hconst_int : IntegrableOn (fun _ => S.rhoMin) F νH := integrable_const S.rhoMin
  have hle : ∫ _ in F, S.rhoMin ∂νH ≤ ∫ x in F, S.ρ x ∂νH := by
    refine setIntegral_mono_on hconst_int hρ_int hF_meas fun x hx => S.rhoMin_le hx.1.1
  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at hle
  exact hle

end PrismVolume

/-! ## Section 2: Segment-Walking and Translation Estimate (`eq:translation`) -/

section TranslationEstimate

/-- Affine score `g_i(x) = ⟪x, z^i⟫ - ½ ‖z^i‖² + w^i` defining the Laguerre partition. -/
private noncomputable def cellScore {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (i : Fin T.n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i

private lemma mem_laguerreCell_iff_cellScore {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ laguerreCell Ω T w i ↔ x ∈ Ω ∧ ∀ j : Fin T.n, cellScore T w j x ≤ cellScore T w i x := by
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  unfold quadCost cellScore
  rw [norm_sub_sq_real, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma cellScore_eq_iff_mem_hyperplane {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) (x : EuclideanSpace ℝ (Fin d)) :
    cellScore T w i x = cellScore T w j x ↔ x ∈ laguerreHyperplane T w i j := by
  unfold cellScore laguerreHyperplane
  change _ ↔ ⟪x, T.z j - T.z i⟫ = _
  rw [inner_sub_right]
  constructor <;> intro h <;> linarith

private lemma volume_affine_eq_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (c : ℝ) :
    volume { x : EuclideanSpace ℝ (Fin d) | ⟪x, v⟫ = c } = 0 := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := { x | ⟪x, v⟫ = c }
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        change ⟪r • (p₁ - p₂) + p₃, v⟫ = c
        rw [inner_add_left, real_inner_smul_left, inner_sub_left]
        change ⟪p₁, v⟫ = c at hp₁
        change ⟪p₂, v⟫ = c at hp₂
        change ⟪p₃, v⟫ = c at hp₃
        rw [hp₁, hp₂, hp₃]
        ring }
  have hne : A ≠ ⊤ := by
    intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (A : Set _) := by rw [htop]; trivial
    have hv' : v ∈ (A : Set _) := by rw [htop]; trivial
    change ⟪(0 : EuclideanSpace ℝ (Fin d)), v⟫ = c at h0
    change ⟪v, v⟫ = c at hv'
    rw [inner_zero_left] at h0
    exact hv (inner_self_eq_zero.mp (hv'.trans h0.symm))
  exact Measure.addHaar_affineSubspace volume A hne

/-- Sweep of a triple-cell intersection along `δ` has zero `d`-dimensional volume:
either the cross-multiplied normal is nonzero (a proper hyperplane), or the three seeds are
collinear with the middle cell trapped inside a hyperplane, contradicting `μ(L^j) = m^j > 0`. -/
private lemma volume_triple_sweep_eq_zero {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (δ : EuclideanSpace ℝ (Fin d)) {i j k : Fin T.n}
    (hij : ⟪T.z j - T.z i, δ⟫ ≠ 0) (hik : ⟪T.z k - T.z i, δ⟫ ≠ 0)
    (hjk : ⟪T.z k - T.z j, δ⟫ ≠ 0) :
    volume { x : EuclideanSpace ℝ (Fin d) |
      ∃ t : ℝ, x + t • δ ∈ laguerreCell S.Ω T w i ∧
        x + t • δ ∈ laguerreCell S.Ω T w j ∧
        x + t • δ ∈ laguerreCell S.Ω T w k } = 0 := by
  set aij := ⟪T.z j - T.z i, δ⟫
  set aik := ⟪T.z k - T.z i, δ⟫
  set cij := (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j
  set cik := (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w k
  set v : EuclideanSpace ℝ (Fin d) := aik • (T.z j - T.z i) - aij • (T.z k - T.z i)
  by_cases hv : v ≠ 0
  · refine measure_mono_null ?_ (volume_affine_eq_zero hv (aik * cij - aij * cik))
    rintro x ⟨t, hxi, hxj, hxk⟩
    have h1 : ⟪x + t • δ, T.z j - T.z i⟫ = cij :=
      laguerreFacet_subset_hyperplane S.Ω T w i j ⟨hxi, hxj⟩
    have h2 : ⟪x + t • δ, T.z k - T.z i⟫ = cik :=
      laguerreFacet_subset_hyperplane S.Ω T w i k ⟨hxi, hxk⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (T.z j - T.z i) δ] at h1
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (T.z k - T.z i) δ] at h2
    change ⟪x, T.z j - T.z i⟫ + t * aij = cij at h1
    change ⟪x, T.z k - T.z i⟫ + t * aik = cik at h2
    change ⟪x, aik • (T.z j - T.z i) - aij • (T.z k - T.z i)⟫ = aik * cij - aij * cik
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination aik * h1 - aij * h2
  · push Not at hv
    -- Collinear seeds: relabel so the middle seed is a strict convex combination of the outer two,
    -- which forces the middle cell into the separating hyperplane of the outer two (`μ = 0`).
    have hcol : ∀ (p q r : Fin T.n),
        ⟪T.z p, δ⟫ < ⟪T.z q, δ⟫ → ⟪T.z q, δ⟫ < ⟪T.z r, δ⟫ →
        (⟪T.z r - T.z p, δ⟫ • (T.z q - T.z p) - ⟪T.z q - T.z p, δ⟫ • (T.z r - T.z p) = 0) →
        ∀ y : EuclideanSpace ℝ (Fin d),
          ¬ (y ∈ laguerreCell S.Ω T w p ∧ y ∈ laguerreCell S.Ω T w q ∧
            y ∈ laguerreCell S.Ω T w r) := by
      intro p q r hpq hqr hlin y ⟨hyp, hyq, hyr⟩
      have hpr_pos : 0 < ⟪T.z r - T.z p, δ⟫ := by rw [inner_sub_left]; linarith
      have hpq_pos : 0 < ⟪T.z q - T.z p, δ⟫ := by rw [inner_sub_left]; linarith
      have hqr_pos : 0 < ⟪T.z r - T.z q, δ⟫ := by rw [inner_sub_left]; linarith
      have hpr_ne : p ≠ r := by
        intro h; subst h; rw [sub_self, inner_zero_left] at hpr_pos; exact lt_irrefl 0 hpr_pos
      set θ : ℝ := ⟪T.z q - T.z p, δ⟫ / ⟪T.z r - T.z p, δ⟫
      have hθ0 : 0 < θ := div_pos hpq_pos hpr_pos
      have hθ1 : θ < 1 := (div_lt_one hpr_pos).mpr (by
        rw [inner_sub_left, inner_sub_left] at *; linarith)
      have hz_conv : T.z q = (1 - θ) • T.z p + θ • T.z r := by
        have h1 : ⟪T.z r - T.z p, δ⟫ • (T.z q - T.z p) = ⟪T.z q - T.z p, δ⟫ • (T.z r - T.z p) :=
          sub_eq_zero.mp hlin
        have h2 : T.z q - T.z p = θ • (T.z r - T.z p) := by
          dsimp only [θ]
          rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hpr_pos.ne']
        calc
          T.z q = T.z p + (T.z q - T.z p) := by abel
          _ = T.z p + θ • (T.z r - T.z p) := by rw [h2]
          _ = (1 - θ) • T.z p + θ • T.z r := by rw [smul_sub, sub_smul, one_smul]; abel
      have hscore_diff : ∀ z : EuclideanSpace ℝ (Fin d),
          (1 - θ) * cellScore T w p z + θ * cellScore T w r z - cellScore T w q z =
          (1 - θ) * cellScore T w p y + θ * cellScore T w r y - cellScore T w q y := by
        intro z
        have hlin_z : (1 - θ) * ⟪z, T.z p⟫ + θ * ⟪z, T.z r⟫ - ⟪z, T.z q⟫ = 0 := by
          rw [hz_conv, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
        have hlin_y : (1 - θ) * ⟪y, T.z p⟫ + θ * ⟪y, T.z r⟫ - ⟪y, T.z q⟫ = 0 := by
          rw [hz_conv, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
        unfold cellScore
        linarith
      have hpy : cellScore T w p y = cellScore T w q y :=
        le_antisymm (((mem_laguerreCell_iff_cellScore T w q).mp hyq).2 p)
          (((mem_laguerreCell_iff_cellScore T w p).mp hyp).2 q)
      have hry : cellScore T w r y = cellScore T w q y :=
        le_antisymm (((mem_laguerreCell_iff_cellScore T w q).mp hyq).2 r)
          (((mem_laguerreCell_iff_cellScore T w r).mp hyr).2 q)
      have hconst0 :
          (1 - θ) * cellScore T w p y + θ * cellScore T w r y - cellScore T w q y = 0 := by
        rw [hpy, hry]; ring
      have hsub : laguerreCell S.Ω T w q ⊆ laguerreHyperplane T w p r := by
        intro z hz
        have hgp : cellScore T w p z ≤ cellScore T w q z :=
          ((mem_laguerreCell_iff_cellScore T w q).mp hz).2 p
        have hgr : cellScore T w r z ≤ cellScore T w q z :=
          ((mem_laguerreCell_iff_cellScore T w q).mp hz).2 r
        have heq0 : (1 - θ) * cellScore T w p z + θ * cellScore T w r z - cellScore T w q z = 0 :=
          (hscore_diff z).trans hconst0
        have hp_eq : cellScore T w p z = cellScore T w q z := by nlinarith
        have hr_eq : cellScore T w r z = cellScore T w q z := by nlinarith
        exact (cellScore_eq_iff_mem_hyperplane T w p r z).mp (hp_eq.trans hr_eq.symm)
      have hvol0 : volume (laguerreCell S.Ω T w q) = 0 :=
        measure_mono_null hsub (volume_laguerreHyperplane_eq_zero T w hpr_ne)
      have hμ0 : S.μ (laguerreCell S.Ω T w q) = 0 := by
        have hres : volume.restrict S.Ω (laguerreCell S.Ω T w q) = 0 :=
          nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol0.le)
        have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w q)
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero, nonpos_iff_eq_zero] at hle
        exact hle
      have hpos_m : (0 : ℝ≥0∞) < ENNReal.ofReal (T.m q) := ENNReal.ofReal_pos.mpr (T.m_pos q)
      rw [← hw q, hμ0] at hpos_m
      exact lt_irrefl 0 hpos_m
    -- Show the set is empty by ordering `⟪z^i, δ⟫`, `⟪z^j, δ⟫`, `⟪z^k, δ⟫`.
    have hempty : { x : EuclideanSpace ℝ (Fin d) |
        ∃ t : ℝ, x + t • δ ∈ laguerreCell S.Ω T w i ∧
          x + t • δ ∈ laguerreCell S.Ω T w j ∧
          x + t • δ ∈ laguerreCell S.Ω T w k } = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, hxi, hxj, hxk⟩
      set ai := ⟪T.z i, δ⟫
      set aj := ⟪T.z j, δ⟫
      set ak := ⟪T.z k, δ⟫
      have hij' : aj ≠ ai := by
        intro heq; apply hij; dsimp only [aij]; rw [inner_sub_left]; exact sub_eq_zero.mpr heq
      have hik' : ak ≠ ai := by
        intro heq; apply hik; dsimp only [aik]; rw [inner_sub_left]; exact sub_eq_zero.mpr heq
      have hjk' : ak ≠ aj := by
        intro heq; apply hjk; rw [inner_sub_left]; exact sub_eq_zero.mpr heq
      -- Permutation invariance of the collinearity identity `⟪z^r - z^p, δ⟫ • (z^q - z^p) = ...`.
      have hswap23 : ∀ a b c : Fin T.n,
          ⟪T.z c - T.z a, δ⟫ • (T.z b - T.z a) - ⟪T.z b - T.z a, δ⟫ • (T.z c - T.z a) = 0 →
          ⟪T.z b - T.z a, δ⟫ • (T.z c - T.z a) - ⟪T.z c - T.z a, δ⟫ • (T.z b - T.z a) = 0 := by
        intro a b c h
        rw [← neg_sub, h, neg_zero]
      have hswap12 : ∀ a b c : Fin T.n,
          ⟪T.z c - T.z a, δ⟫ • (T.z b - T.z a) - ⟪T.z b - T.z a, δ⟫ • (T.z c - T.z a) = 0 →
          ⟪T.z c - T.z b, δ⟫ • (T.z a - T.z b) - ⟪T.z a - T.z b, δ⟫ • (T.z c - T.z b) = 0 := by
        intro a b c h
        have h1 : ⟪T.z c - T.z b, δ⟫ = ⟪T.z c - T.z a, δ⟫ - ⟪T.z b - T.z a, δ⟫ := by
          simp only [inner_sub_left]; ring
        have h2 : ⟪T.z a - T.z b, δ⟫ = -⟪T.z b - T.z a, δ⟫ := by
          simp only [inner_sub_left]; ring
        have h3 : T.z a - T.z b = -(T.z b - T.z a) := by abel
        have h4 : T.z c - T.z b = (T.z c - T.z a) - (T.z b - T.z a) := by abel
        rw [h1, h2, h3, h4]
        calc
          (⟪T.z c - T.z a, δ⟫ - ⟪T.z b - T.z a, δ⟫) • -(T.z b - T.z a) -
              (-⟪T.z b - T.z a, δ⟫) • ((T.z c - T.z a) - (T.z b - T.z a))
            = -(⟪T.z c - T.z a, δ⟫ • (T.z b - T.z a) - ⟪T.z b - T.z a, δ⟫ • (T.z c - T.z a)) := by
              module
          _ = 0 := by rw [h, neg_zero]
      have hv_ijk : ⟪T.z k - T.z i, δ⟫ • (T.z j - T.z i) -
          ⟪T.z j - T.z i, δ⟫ • (T.z k - T.z i) = 0 := hv
      have hv_ikj := hswap23 i j k hv_ijk
      have hv_jik := hswap12 i j k hv_ijk
      have hv_jki := hswap23 j i k hv_jik
      have hv_kij := hswap12 i k j hv_ikj
      have hv_kji := hswap23 k i j hv_kij
      rcases lt_or_gt_of_ne hij' with h1 | h1 <;>
        rcases lt_or_gt_of_ne hik' with h2 | h2 <;>
        rcases lt_or_gt_of_ne hjk' with h3 | h3
      · exact hcol k j i h3 h1 hv_kji (x + t • δ) ⟨hxk, hxj, hxi⟩
      · exact hcol j k i h3 h2 hv_jki (x + t • δ) ⟨hxj, hxk, hxi⟩
      · exfalso; linarith
      · exact hcol j i k h1 h2 hv_jik (x + t • δ) ⟨hxj, hxi, hxk⟩
      · exact hcol k i j h2 h1 hv_kij (x + t • δ) ⟨hxk, hxi, hxj⟩
      · exfalso; linarith
      · exact hcol i k j h2 h3 hv_ikj (x + t • δ) ⟨hxi, hxk, hxj⟩
      · exact hcol i j k h1 h3 hv_ijk (x + t • δ) ⟨hxi, hxj, hxk⟩
    rw [hempty, measure_empty]

/-- Generic segment-walking step: along a segment `[x, x + δ] ⊆ Ω` avoiding parallel hyperplanes,
triple intersections, and hyperplanes at its endpoints, the unique starting cell `k₀` connects to
the unique ending cell `k_end` by a strictly slope-increasing chain of facets. -/
private lemma exists_strict_slope_chain {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (δ x : EuclideanSpace ℝ (Fin d))
    (hxΩ : x ∈ S.Ω) (hxδΩ : x + δ ∈ S.Ω)
    {k₀ k_end : Fin T.n}
    (hk₀ : x ∈ laguerreCell S.Ω T w k₀)
    (hk_end : x + δ ∈ laguerreCell S.Ω T w k_end)
    (hk_end_uniq : ∀ j : Fin T.n, x + δ ∈ laguerreCell S.Ω T w j → j = k_end)
    (hno_par : ∀ i j : Fin T.n, i ≠ j → ⟪T.z j - T.z i, δ⟫ = 0 →
      ∀ t ∈ Icc (0 : ℝ) 1, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
        x + t • δ ∈ laguerreCell S.Ω T w j))
    (hno_triple : ∀ i j k : Fin T.n, i ≠ j → i ≠ k → j ≠ k →
      ∀ t ∈ Icc (0 : ℝ) 1, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
        x + t • δ ∈ laguerreCell S.Ω T w j ∧ x + t • δ ∈ laguerreCell S.Ω T w k)) :
    ∃ L : List (Fin T.n × Fin T.n),
      L.Nodup ∧
      (∀ e ∈ L, 0 < ⟪T.z e.2 - T.z e.1, δ⟫ ∧ x ∈ facetPrism S.Ω T w δ e.1 e.2) ∧
      (∀ f : Fin T.n → ℝ, f k_end - f k₀ = (L.map fun e => f e.2 - f e.1).sum) ∧
      ((L.map fun e => ⟪T.z e.2 - T.z e.1, δ⟫).sum = ⟪T.z k_end - T.z k₀, δ⟫) := by
  have hseg_Ω : ∀ t ∈ Icc (0 : ℝ) 1, x + t • δ ∈ S.Ω := by
    intro t ht
    have hconv : (1 - t) • x + t • (x + δ) = x + t • δ := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [← hconv]
    exact S.convex_Ω hxΩ hxδΩ (by linarith [ht.2]) ht.1 (by ring)
  -- For any `i` active at some `t ∈ [0, 1]` with `i ≠ k_end`, there is a next cell `j` with
  -- strictly larger slope `⟪z^j, δ⟫ > ⟪z^i, δ⟫`, active at some `t_exit ∈ [t, 1]`, with
  -- `x + t_exit • δ ∈ F^{ij}`.
  have hstep : ∀ (i : Fin T.n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      x + t • δ ∈ laguerreCell S.Ω T w i → i ≠ k_end →
      ∃ (j : Fin T.n) (t' : ℝ), t' ∈ Icc (0 : ℝ) 1 ∧
        ⟪T.z i, δ⟫ < ⟪T.z j, δ⟫ ∧
        x + t' • δ ∈ laguerreCell S.Ω T w j ∧
        x + t' • δ ∈ laguerreFacet S.Ω T w i j := by
    intro i t ht hi hne_end
    set E : Set ℝ := { s ∈ Icc (0 : ℝ) 1 | x + s • δ ∈ laguerreCell S.Ω T w i }
    have hE_ne : E.Nonempty := ⟨t, ht, hi⟩
    have hE_bdd : BddAbove E := ⟨1, fun _ hs => hs.1.2⟩
    have hE_closed : IsClosed E :=
      isClosed_Icc.inter
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).preimage (by fun_prop))
    set s := sSup E
    have hs_mem : s ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
    have hs_lt1 : s < 1 := by
      rcases lt_or_eq_of_le hs_mem.1.2 with hlt | heq
      · exact hlt
      · exfalso
        have h1 : x + δ ∈ laguerreCell S.Ω T w i := by simpa [heq] using hs_mem.2
        exact hne_end (hk_end_uniq i h1)
    -- At `s`, there must exist some `j ≠ i` with `x + s • δ ∈ laguerreCell S.Ω T w j`.
    have hex_j : ∃ j : Fin T.n, j ≠ i ∧ x + s • δ ∈ laguerreCell S.Ω T w j := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ j : Fin T.n, j ≠ i →
          cellScore T w j (x + s • δ) < cellScore T w i (x + s • δ) := by
        intro j hji
        have hle : cellScore T w j (x + s • δ) ≤ cellScore T w i (x + s • δ) :=
          ((mem_laguerreCell_iff_cellScore T w i).mp hs_mem.2).2 j
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          apply hall j hji
          rw [mem_laguerreCell_iff_cellScore]
          refine ⟨hseg_Ω s hs_mem.1, fun r => ?_⟩
          rw [heq]
          exact ((mem_laguerreCell_iff_cellScore T w i).mp hs_mem.2).2 r
      -- By continuity of `cellScore` along `s' ↦ x + s' • δ`, `i` remains active slightly past `s`.
      have hopen : ∀ j : Fin T.n, j ≠ i →
          ∀ᶠ s' in 𝓝 s, cellScore T w j (x + s' • δ) < cellScore T w i (x + s' • δ) := by
        intro j hji
        have hcont_j : Continuous fun s' : ℝ => cellScore T w j (x + s' • δ) := by
          unfold cellScore; fun_prop
        have hcont_i : Continuous fun s' : ℝ => cellScore T w i (x + s' • δ) := by
          unfold cellScore; fun_prop
        exact (isOpen_lt hcont_j hcont_i).mem_nhds (hstrict j hji)
      have hball : ∀ᶠ s' in 𝓝 s, ∀ j : Fin T.n,
          cellScore T w j (x + s' • δ) ≤ cellScore T w i (x + s' • δ) := by
        have hfin : ∀ᶠ s' in 𝓝 s, ∀ j ∈ Finset.univ.erase i,
            cellScore T w j (x + s' • δ) < cellScore T w i (x + s' • δ) :=
          Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj =>
            hopen j (Finset.ne_of_mem_erase hj)
        refine hfin.mono fun s' hs' j => ?_
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · exact (hs' j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
      obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hball
      set s' := min 1 (s + η / 2)
      have hs'_gt : s < s' := lt_min hs_lt1 (by linarith)
      have hs'_Icc : s' ∈ Icc (0 : ℝ) 1 := ⟨hs_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩
      have hs'_dist : dist s' s < η := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
        have : s' ≤ s + η / 2 := min_le_right _ _
        linarith
      have hs'_mem : s' ∈ E := by
        refine ⟨hs'_Icc, (mem_laguerreCell_iff_cellScore T w i).mpr
          ⟨hseg_Ω s' hs'_Icc, hη hs'_dist⟩⟩
      exact not_lt_of_ge (le_csSup hE_bdd hs'_mem) hs'_gt
    obtain ⟨j, hji, hj_mem⟩ := hex_j
    -- Show `⟪T.z i, δ⟫ < ⟪T.z j, δ⟫`: equality is excluded by `hno_par`, and `>` would keep `i`
    -- uniquely maximal slightly past `s` since no third cell is active at `s` (`hno_triple`).
    have hslope_ne : ⟪T.z j - T.z i, δ⟫ ≠ 0 := fun h0 =>
      hno_par i j hji.symm h0 s hs_mem.1 ⟨hs_mem.2, hj_mem⟩
    have hslope_lt : ⟪T.z i, δ⟫ < ⟪T.z j, δ⟫ := by
      rcases lt_or_gt_of_ne (by rw [inner_sub_left] at hslope_ne; exact sub_ne_zero.mp hslope_ne)
        with hlt | hgt
      · exfalso
        have hstrict_other : ∀ r : Fin T.n, r ≠ i → r ≠ j →
            cellScore T w r (x + s • δ) < cellScore T w i (x + s • δ) := by
          intro r hri hrj
          have hle : cellScore T w r (x + s • δ) ≤ cellScore T w i (x + s • δ) :=
            ((mem_laguerreCell_iff_cellScore T w i).mp hs_mem.2).2 r
          rcases lt_or_eq_of_le hle with hr_lt | hr_eq
          · exact hr_lt
          · exfalso
            have hr_mem : x + s • δ ∈ laguerreCell S.Ω T w r := by
              rw [mem_laguerreCell_iff_cellScore]
              refine ⟨hseg_Ω s hs_mem.1, fun m => ?_⟩
              rw [hr_eq]
              exact ((mem_laguerreCell_iff_cellScore T w i).mp hs_mem.2).2 m
            exact hno_triple i j r hji.symm hri.symm hrj.symm s hs_mem.1
              ⟨hs_mem.2, hj_mem, hr_mem⟩
        have hfin : ∀ᶠ s' in 𝓝 s, ∀ r ∈ (Finset.univ.erase i).erase j,
            cellScore T w r (x + s' • δ) < cellScore T w i (x + s' • δ) :=
          Filter.eventually_all_finset ((Finset.univ.erase i).erase j) |>.mpr fun r hr => by
            have hcont_r : Continuous fun s' : ℝ => cellScore T w r (x + s' • δ) := by
              unfold cellScore; fun_prop
            have hcont_i : Continuous fun s' : ℝ => cellScore T w i (x + s' • δ) := by
              unfold cellScore; fun_prop
            have hrj : r ≠ j := Finset.ne_of_mem_erase hr
            have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            exact (isOpen_lt hcont_r hcont_i).mem_nhds (hstrict_other r hri hrj)
        obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hfin
        set s' := min 1 (s + η / 2)
        have hs'_gt : s < s' := lt_min hs_lt1 (by linarith)
        have hs'_Icc : s' ∈ Icc (0 : ℝ) 1 := ⟨hs_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩
        have hs'_dist : dist s' s < η := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
          have : s' ≤ s + η / 2 := min_le_right _ _
          linarith
        have hij_eq : cellScore T w j (x + s • δ) = cellScore T w i (x + s • δ) :=
          le_antisymm (((mem_laguerreCell_iff_cellScore T w i).mp hs_mem.2).2 j)
            (((mem_laguerreCell_iff_cellScore T w j).mp hj_mem).2 i)
        have hj_le_i : cellScore T w j (x + s' • δ) ≤ cellScore T w i (x + s' • δ) := by
          have hdiff : cellScore T w i (x + s' • δ) - cellScore T w j (x + s' • δ) =
              (s' - s) * (⟪T.z i, δ⟫ - ⟪T.z j, δ⟫) := by
            have h1 : cellScore T w i (x + s' • δ) - cellScore T w i (x + s • δ) =
                (s' - s) * ⟪T.z i, δ⟫ := by
              unfold cellScore
              rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_comm δ (T.z i)]
              ring
            have h2 : cellScore T w j (x + s' • δ) - cellScore T w j (x + s • δ) =
                (s' - s) * ⟪T.z j, δ⟫ := by
              unfold cellScore
              rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_comm δ (T.z j)]
              ring
            linarith
          nlinarith [sub_pos.mpr hs'_gt]
        have hs'_mem : s' ∈ E := by
          refine ⟨hs'_Icc, (mem_laguerreCell_iff_cellScore T w i).mpr
            ⟨hseg_Ω s' hs'_Icc, fun r => ?_⟩⟩
          by_cases hri : r = i
          · subst hri; exact le_rfl
          · by_cases hrj : r = j
            · subst hrj; exact hj_le_i
            · exact (hη hs'_dist r (Finset.mem_erase.mpr ⟨hrj,
                Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩)).le
        exact not_lt_of_ge (le_csSup hE_bdd hs'_mem) hs'_gt
      · exact hgt
    exact ⟨j, s, hs_mem.1, hslope_lt, hj_mem, hs_mem.2, hj_mem⟩
  -- Strong induction on the number of indices with strictly larger slope than `i`.
  have hwalk : ∀ (m : ℕ) (i : Fin T.n) (t : ℝ),
      (Finset.univ.filter fun r : Fin T.n => ⟪T.z i, δ⟫ < ⟪T.z r, δ⟫).card ≤ m →
      t ∈ Icc (0 : ℝ) 1 → x + t • δ ∈ laguerreCell S.Ω T w i →
      ∃ L : List (Fin T.n × Fin T.n),
        L.Nodup ∧
        (∀ e ∈ L, ⟪T.z i, δ⟫ ≤ ⟪T.z e.1, δ⟫ ∧ 0 < ⟪T.z e.2 - T.z e.1, δ⟫ ∧
          x ∈ facetPrism S.Ω T w δ e.1 e.2) ∧
        (∀ f : Fin T.n → ℝ, f k_end - f i = (L.map fun e => f e.2 - f e.1).sum) ∧
        ((L.map fun e => ⟪T.z e.2 - T.z e.1, δ⟫).sum = ⟪T.z k_end - T.z i, δ⟫) := by
    intro m
    induction m with
    | zero =>
      intro i t hcard ht hi
      by_cases heq : i = k_end
      · subst heq
        refine ⟨[], List.nodup_nil, by simp, fun f => by simp, by simp⟩
      · exfalso
        obtain ⟨j, _, _, hlt, _, _⟩ := hstep i t ht hi heq
        have hj_mem : j ∈ Finset.univ.filter fun r : Fin T.n => ⟪T.z i, δ⟫ < ⟪T.z r, δ⟫ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
        have hpos := Finset.card_pos.mpr ⟨j, hj_mem⟩
        omega
    | succ m ih =>
      intro i t hcard ht hi
      by_cases heq : i = k_end
      · subst heq
        refine ⟨[], List.nodup_nil, by simp, fun f => by simp, by simp⟩
      · obtain ⟨j, t', ht', hlt, hj, hfac⟩ := hstep i t ht hi heq
        have hsub : (Finset.univ.filter fun r : Fin T.n => ⟪T.z j, δ⟫ < ⟪T.z r, δ⟫) ⊂
            (Finset.univ.filter fun r : Fin T.n => ⟪T.z i, δ⟫ < ⟪T.z r, δ⟫) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, hlt.trans (Finset.mem_filter.mp hr).2⟩, fun hEq => ?_⟩
          have hj_in : j ∈ Finset.univ.filter fun r : Fin T.n => ⟪T.z i, δ⟫ < ⟪T.z r, δ⟫ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [← hEq] at hj_in
          exact lt_irrefl _ (Finset.mem_filter.mp hj_in).2
        have hcard' : (Finset.univ.filter fun r : Fin T.n => ⟪T.z j, δ⟫ < ⟪T.z r, δ⟫).card ≤ m := by
          have := Finset.card_lt_card hsub; omega
        obtain ⟨L, hL_nd, hL_prop, hL_tele, hL_slope⟩ := ih j t' hcard' ht' hj
        have hnot_mem : (i, j) ∉ L := by
          intro hmem
          exact not_le_of_gt hlt (hL_prop (i, j) hmem).1
        refine ⟨(i, j) :: L, List.nodup_cons.mpr ⟨hnot_mem, hL_nd⟩, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | heL
          · refine ⟨le_rfl, ?_, mem_facetPrism_of_mem_facet ht' hfac⟩
            rw [inner_sub_left]; linarith
          · have hp := hL_prop e heL
            exact ⟨hlt.le.trans hp.1, hp.2.1, hp.2.2⟩
        · intro f
          rw [List.map_cons, List.sum_cons, ← hL_tele f]
          ring
        · rw [List.map_cons, List.sum_cons, hL_slope, inner_sub_left, inner_sub_left,
            inner_sub_left]
          ring
  obtain ⟨L, hnd, hprop, htele, hslope⟩ := hwalk T.n k₀ 0 (by
    exact (Finset.card_le_univ _).trans (by simp)) ⟨le_rfl, zero_le_one⟩ (by simpa using hk₀)
  exact ⟨L, hnd, fun e he => (hprop e he).2, htele, hslope⟩

/-- Almost everywhere on `S.Ω`, the piecewise-constant reconstruction `I_N u` equals `u.toFun i`
on the interior (non-hyperplane points) of each Laguerre cell `L^i(w)`. -/
private lemma cellReconstruction_ae_eq_indicator_sum {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (u : WeightedVec T.m T.m_pos) :
    (cellReconstruction S T w hw u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
      fun x => ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x := by
  have hμ : (cellReconstruction S T w hw u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
      fun x => ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x := by
    let g : Fin T.n → Lp ℝ 2 S.μ := fun i =>
      indicatorConstLp 2 (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        (measure_ne_top S.μ _) (u.toFun i)
    have hsum : (cellReconstruction S T w hw u : Lp ℝ 2 S.μ) = ∑ i : Fin T.n, g i := rfl
    have h1 : ∀ (Fs : Finset (Fin T.n)),
        ((∑ i ∈ Fs, g i : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[S.μ] fun x => ∑ i ∈ Fs, (g i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro Fs
      classical
      induction Fs using Finset.induction_on with
      | empty =>
        refine (Lp.coeFn_zero ℝ 2 S.μ).mono fun x hx => ?_
        simp only [Finset.sum_empty, Pi.zero_apply] at hx ⊢
        exact hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx1 hx2
        rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
    have h2 : ∀ i : Fin T.n,
        ((g i : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[S.μ] (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) := fun i =>
      indicatorConstLp_coeFn
    have hall : ∀ᵐ x ∂S.μ, ∀ i : Fin T.n,
        ((g i : Lp ℝ 2 S.μ) x) =
          (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x :=
      ae_all_iff.mpr h2
    filter_upwards [h1 Finset.univ, hall] with x hx1 hx2
    rw [hsum, hx1]
    exact Finset.sum_congr rfl fun i _ => hx2 i
  exact S.ae_μ_iff_ae_volume_Ω.mp hμ

/-- **Translation estimate (`eq:translation`, `sections/fourestimates.tex:25-26`).**
Under `(H1)`, for every `u ∈ WeightedVec T.m T.m_pos` and every shift `δ ∈ ℝ^d`, writing
`Ω_δ = Ω ∩ (Ω - δ)` and `u_cell = I_N u`:
`∫_{Ω_δ} |u_cell(x + δ) - u_cell(x)|² dx`
`≤ diam Y * ‖δ‖ * (1/2 ∑_{i ≠ j} (H^{d-1}(F^{ij}) / ‖z^j - z^i‖) (u^j - u^i)²)`
`≤ (diam Y / ρ_-) * ‖δ‖ * Q_N(u)`. -/
theorem lem_translation_estimate {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (u : WeightedVec T.m T.m_pos) (δ : EuclideanSpace ℝ (Fin d)) :
    let u_cell := cellReconstruction S T w hw u
    let mid : ℝ :=
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n,
        if i = j then 0
        else (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) *
          (u.toFun j - u.toFun i) ^ 2
    (∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω), |u_cell (x + δ) - u_cell x| ^ 2 ∂volume) ≤
      Metric.diam Y * ‖δ‖ * mid ∧
    Metric.diam Y * ‖δ‖ * mid ≤
      (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u := by
  intro u_cell mid
  -- Second inequality holds for all `δ` by `ρ_- · μHE[d - 1](F^{ij}) ≤ m^{ij}`.
  have hmid_le : S.rhoMin * mid ≤ graphEnergy S T w u := by
    rw [graphEnergy_eq_half_sum]
    dsimp only [mid]
    rw [← mul_assoc, mul_comm S.rhoMin (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [transmissibility_self]
    · simp only [hij, ↓reduceIte, transmissibility]
      have hfac := rhoMin_mul_hausdorff_le_facetMass S T w hij
      have hle : S.rhoMin * (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) ≤
          facetMass S T w i j / ‖T.z j - T.z i‖ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hfac (norm_nonneg _)
      calc
        S.rhoMin * ((((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) * (u.toFun j - u.toFun i) ^ 2)
          = (S.rhoMin * (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖)) *
              (u.toFun j - u.toFun i) ^ 2 := by ring
        _ ≤ (facetMass S T w i j / ‖T.z j - T.z i‖) * (u.toFun j - u.toFun i) ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hsecond : Metric.diam Y * ‖δ‖ * mid ≤
      (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u := by
    have hdiam_nn : 0 ≤ Metric.diam Y := Metric.diam_nonneg
    have h1 : mid ≤ graphEnergy S T w u / S.rhoMin :=
      (le_div_iff₀ S.rhoMin_pos).mpr (by linarith)
    calc
      Metric.diam Y * ‖δ‖ * mid
        ≤ Metric.diam Y * ‖δ‖ * (graphEnergy S T w u / S.rhoMin) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hdiam_nn (norm_nonneg δ))
      _ = (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u := by ring
  refine ⟨?_, hsecond⟩
  -- Handle `δ = 0` immediately.
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp
  -- Nonzero `δ`: build the dominating integrable upper bound over `facetPrism`s.
  set Ωδ : Set (EuclideanSpace ℝ (Fin d)) := S.Ω ∩ ((· + δ) ⁻¹' S.Ω)
  have hΩδ_meas : MeasurableSet Ωδ :=
    S.measurableSet_Ω.inter (S.measurableSet_Ω.preimage (measurable_add_const δ))
  let F_dom : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    Metric.diam Y * ‖δ‖ * ∑ i : Fin T.n, ∑ j : Fin T.n,
      if 0 < ⟪T.z j - T.z i, δ⟫ then
        ((u.toFun j - u.toFun i) ^ 2 / ⟪T.z j - T.z i, δ⟫) *
          (facetPrism S.Ω T w δ i j).indicator (fun _ => (1 : ℝ)) x
      else 0
  -- 1. Pointwise a.e. bound on `Ωδ`.
  have hae_u1 : ∀ᵐ x ∂volume.restrict Ωδ,
      u_cell x = ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x :=
    ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
      (cellReconstruction_ae_eq_indicator_sum S T w hw u)
  have hae_u2 : ∀ᵐ x ∂volume.restrict Ωδ,
      u_cell (x + δ) =
        ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) (x + δ) := by
    have h1 : ∀ᵐ x ∂volume.restrict S.Ω,
        u_cell x = ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) x :=
      cellReconstruction_ae_eq_indicator_sum S T w hw u
    rw [ae_restrict_iff' S.measurableSet_Ω] at h1
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => x + δ) volume volume :=
      measurePreserving_add_right volume δ
    have h2 : ∀ᵐ x ∂volume, x + δ ∈ S.Ω →
        u_cell (x + δ) =
          ∑ i : Fin T.n, (laguerreCell S.Ω T w i).indicator (fun _ => u.toFun i) (x + δ) :=
      hmp.quasiMeasurePreserving.ae h1
    rw [ae_restrict_iff' hΩδ_meas]
    exact h2.mono fun x hx hxΩδ => hx hxΩδ.2
  have hae_hp1 : ∀ᵐ x ∂volume, ∀ i j : Fin T.n, i ≠ j → x ∉ laguerreHyperplane T w i j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => absurd hij h
    · have h0 := volume_laguerreHyperplane_eq_zero T w hij
      have hcompl : ∀ᵐ x ∂volume, x ∉ laguerreHyperplane T w i j := by
        rw [ae_iff]; simpa using h0
      exact hcompl.mono fun _ hx _ => hx
  have hae_hp2 : ∀ᵐ x ∂volume, ∀ i j : Fin T.n, i ≠ j → x + δ ∉ laguerreHyperplane T w i j :=
    (measurePreserving_add_right volume δ).quasiMeasurePreserving.ae hae_hp1
  have hae_triple : ∀ᵐ x ∂volume, ∀ i j k : Fin T.n,
      ⟪T.z j - T.z i, δ⟫ ≠ 0 → ⟪T.z k - T.z i, δ⟫ ≠ 0 → ⟪T.z k - T.z j, δ⟫ ≠ 0 →
      ∀ t : ℝ, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
        x + t • δ ∈ laguerreCell S.Ω T w j ∧ x + t • δ ∈ laguerreCell S.Ω T w k) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
    by_cases h1 : ⟪T.z j - T.z i, δ⟫ ≠ 0
    · by_cases h2 : ⟪T.z k - T.z i, δ⟫ ≠ 0
      · by_cases h3 : ⟪T.z k - T.z j, δ⟫ ≠ 0
        · have h0 := volume_triple_sweep_eq_zero S T w hw δ h1 h2 h3
          have hc : ∀ᵐ x ∂volume, ¬ ∃ t : ℝ,
              x + t • δ ∈ laguerreCell S.Ω T w i ∧
              x + t • δ ∈ laguerreCell S.Ω T w j ∧
              x + t • δ ∈ laguerreCell S.Ω T w k := by
            rw [ae_iff]; simpa using h0
          exact hc.mono fun x hx _ _ _ t ht => hx ⟨t, ht⟩
        · exact ae_of_all _ fun _ _ _ h => absurd h h3
      · exact ae_of_all _ fun _ _ h _ => absurd h h2
    · exact ae_of_all _ fun _ h _ _ => absurd h h1
  have hae_bound : ∀ᵐ x ∂volume.restrict Ωδ,
      |u_cell (x + δ) - u_cell x| ^ 2 ≤ F_dom x := by
    have hhp1 : ∀ᵐ x ∂volume.restrict Ωδ, ∀ i j : Fin T.n, i ≠ j → x ∉ laguerreHyperplane T w i j :=
      ae_restrict_of_ae hae_hp1
    have hhp2 : ∀ᵐ x ∂volume.restrict Ωδ, ∀ i j : Fin T.n, i ≠ j →
        x + δ ∉ laguerreHyperplane T w i j := ae_restrict_of_ae hae_hp2
    have htr : ∀ᵐ x ∂volume.restrict Ωδ, ∀ i j k : Fin T.n,
        ⟪T.z j - T.z i, δ⟫ ≠ 0 → ⟪T.z k - T.z i, δ⟫ ≠ 0 → ⟪T.z k - T.z j, δ⟫ ≠ 0 →
        ∀ t : ℝ, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
          x + t • δ ∈ laguerreCell S.Ω T w j ∧ x + t • δ ∈ laguerreCell S.Ω T w k) :=
      ae_restrict_of_ae hae_triple
    have hmemΩδ : ∀ᵐ x ∂volume.restrict Ωδ, x ∈ Ωδ := ae_restrict_mem hΩδ_meas
    filter_upwards [hae_u1, hae_u2, hhp1, hhp2, htr, hmemΩδ] with x hu1 hu2 hp1 hp2 htrip hxΩδ
    obtain ⟨k₀, hk₀⟩ : ∃ i, x ∈ laguerreCell S.Ω T w i := by
      have hxU : x ∈ ⋃ i, laguerreCell S.Ω T w i := by rw [iUnion_laguerreCell]; exact hxΩδ.1
      exact mem_iUnion.mp hxU
    obtain ⟨k_end, hk_end⟩ : ∃ i, x + δ ∈ laguerreCell S.Ω T w i := by
      have hxU : x + δ ∈ ⋃ i, laguerreCell S.Ω T w i := by rw [iUnion_laguerreCell]; exact hxΩδ.2
      exact mem_iUnion.mp hxU
    have hk₀_uniq : ∀ j, x ∈ laguerreCell S.Ω T w j → j = k₀ := by
      intro j hj
      by_contra hne
      exact hp1 j k₀ hne (laguerreFacet_subset_hyperplane S.Ω T w j k₀ ⟨hj, hk₀⟩)
    have hk_end_uniq : ∀ j, x + δ ∈ laguerreCell S.Ω T w j → j = k_end := by
      intro j hj
      by_contra hne
      exact hp2 j k_end hne (laguerreFacet_subset_hyperplane S.Ω T w j k_end ⟨hj, hk_end⟩)
    have hu_x : u_cell x = u.toFun k₀ := by
      rw [hu1, Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro j _ hjk
        have hnot : x ∉ laguerreCell S.Ω T w j := fun hj => hjk (hk₀_uniq j hj)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hu_xδ : u_cell (x + δ) = u.toFun k_end := by
      rw [hu2, Finset.sum_eq_single k_end]
      · simp [hk_end]
      · intro j _ hjk
        have hnot : x + δ ∉ laguerreCell S.Ω T w j := fun hj => hjk (hk_end_uniq j hj)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k_end) h
    have hno_par : ∀ i j : Fin T.n, i ≠ j → ⟪T.z j - T.z i, δ⟫ = 0 →
        ∀ t ∈ Icc (0 : ℝ) 1, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
          x + t • δ ∈ laguerreCell S.Ω T w j) := by
      intro i j hij hpar t _ ⟨hti, htj⟩
      have hhp : ⟪x + t • δ, T.z j - T.z i⟫ =
          (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
        laguerreFacet_subset_hyperplane S.Ω T w i j ⟨hti, htj⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_comm (T.z j - T.z i) δ, hpar,
        mul_zero, add_zero] at hhp
      exact hp1 i j hij hhp
    have hno_triple : ∀ i j k : Fin T.n, i ≠ j → i ≠ k → j ≠ k →
        ∀ t ∈ Icc (0 : ℝ) 1, ¬ (x + t • δ ∈ laguerreCell S.Ω T w i ∧
          x + t • δ ∈ laguerreCell S.Ω T w j ∧ x + t • δ ∈ laguerreCell S.Ω T w k) := by
      intro i j k hij hik hjk t ht ⟨hti, htj, htk⟩
      by_cases h1 : ⟪T.z j - T.z i, δ⟫ = 0
      · exact hno_par i j hij h1 t ht ⟨hti, htj⟩
      · by_cases h2 : ⟪T.z k - T.z i, δ⟫ = 0
        · exact hno_par i k hik h2 t ht ⟨hti, htk⟩
        · by_cases h3 : ⟪T.z k - T.z j, δ⟫ = 0
          · exact hno_par j k hjk h3 t ht ⟨htj, htk⟩
          · exact htrip i j k h1 h2 h3 t ⟨hti, htj, htk⟩
    obtain ⟨L, hnd, hprop, htele, hslope⟩ := exists_strict_slope_chain S T w δ x hxΩδ.1 hxΩδ.2
      hk₀ hk_end hk_end_uniq hno_par hno_triple
    -- Apply Cauchy--Schwarz to the telescoping sum along `L`.
    let S_L : Finset (Fin T.n × Fin T.n) := L.toFinset
    have htele_fin : u.toFun k_end - u.toFun k₀ =
        ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) := by
      rw [htele u.toFun, List.sum_toFinset _ hnd]
    have hslope_fin : ∑ e ∈ S_L, ⟪T.z e.2 - T.z e.1, δ⟫ = ⟪T.z k_end - T.z k₀, δ⟫ := by
      rw [← hslope, List.sum_toFinset _ hnd]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_L
      (fun e => Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫)
      (fun e => (u.toFun e.2 - u.toFun e.1) / Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫)
    have hprod_eq : ∑ e ∈ S_L, Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫ *
        ((u.toFun e.2 - u.toFun e.1) / Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫) =
        u.toFun k_end - u.toFun k₀ := by
      rw [htele_fin]
      refine Finset.sum_congr rfl fun e he => ?_
      have hpos : 0 < ⟪T.z e.2 - T.z e.1, δ⟫ := (hprop e (List.mem_toFinset.mp he)).1
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
    have hsq1_eq : ∑ e ∈ S_L, (Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫) ^ 2 =
        ⟪T.z k_end - T.z k₀, δ⟫ := by
      rw [← hslope_fin]
      refine Finset.sum_congr rfl fun e he => ?_
      exact Real.sq_sqrt (hprop e (List.mem_toFinset.mp he)).1.le
    have hsq2_eq : ∑ e ∈ S_L, ((u.toFun e.2 - u.toFun e.1) /
        Real.sqrt ⟪T.z e.2 - T.z e.1, δ⟫) ^ 2 =
        ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [div_pow, Real.sq_sqrt (hprop e (List.mem_toFinset.mp he)).1.le]
    rw [hprod_eq, hsq1_eq, hsq2_eq] at hcs
    have hdiam_le : ⟪T.z k_end - T.z k₀, δ⟫ ≤ Metric.diam Y * ‖δ‖ := by
      calc
        ⟪T.z k_end - T.z k₀, δ⟫ ≤ |⟪T.z k_end - T.z k₀, δ⟫| := le_abs_self _
        _ ≤ ‖T.z k_end - T.z k₀‖ * ‖δ‖ := abs_real_inner_le_norm _ _
        _ = dist (T.z k_end) (T.z k₀) * ‖δ‖ := by rw [dist_eq_norm]
        _ ≤ Metric.diam Y * ‖δ‖ :=
          mul_le_mul_of_nonneg_right
            (Metric.dist_le_diam_of_mem hY.isBounded (T.z_mem k_end) (T.z_mem k₀))
            (norm_nonneg δ)
    have hsum_nn : 0 ≤ ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ :=
      Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _)
        (hprop e (List.mem_toFinset.mp he)).1.le
    have hsum_le_all :
        ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ ≤
        ∑ i : Fin T.n, ∑ j : Fin T.n,
          if 0 < ⟪T.z j - T.z i, δ⟫ then
            ((u.toFun j - u.toFun i) ^ 2 / ⟪T.z j - T.z i, δ⟫) *
              (facetPrism S.Ω T w δ i j).indicator (fun _ => (1 : ℝ)) x
          else 0 := by
      rw [← Fintype.sum_prod_type']
      have hterm_eq : ∀ e ∈ S_L,
          (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ =
          if 0 < ⟪T.z e.2 - T.z e.1, δ⟫ then
            ((u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫) *
              (facetPrism S.Ω T w δ e.1 e.2).indicator (fun _ => (1 : ℝ)) x
          else 0 := by
        intro e he
        have hp := hprop e (List.mem_toFinset.mp he)
        simp only [hp.1, ↓reduceIte, indicator_of_mem hp.2, mul_one]
      rw [Finset.sum_congr rfl hterm_eq]
      refine Finset.sum_le_univ_sum_of_nonneg fun e => ?_
      split_ifs with hpos
      · refine mul_nonneg (div_nonneg (sq_nonneg _) hpos.le) ?_
        by_cases hx : x ∈ facetPrism S.Ω T w δ e.1 e.2 <;> simp [hx]
      · exact le_rfl
    rw [hu_x, hu_xδ, sq_abs]
    calc
      (u.toFun k_end - u.toFun k₀) ^ 2
        ≤ ⟪T.z k_end - T.z k₀, δ⟫ *
            ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ := hcs
      _ ≤ (Metric.diam Y * ‖δ‖) *
            ∑ e ∈ S_L, (u.toFun e.2 - u.toFun e.1) ^ 2 / ⟪T.z e.2 - T.z e.1, δ⟫ :=
          mul_le_mul_of_nonneg_right hdiam_le hsum_nn
      _ ≤ F_dom x := mul_le_mul_of_nonneg_left hsum_le_all
          (mul_nonneg Metric.diam_nonneg (norm_nonneg δ))
  -- 2. Integrability of LHS on `Ωδ` and RHS `F_dom` on `ℝ^d`.
  have hLHS_int : IntegrableOn (fun x => |u_cell (x + δ) - u_cell x| ^ 2) Ωδ volume := by
    have hu_mem : MemLp u_cell 2 (volume.restrict S.Ω) :=
      S.memLp_volume_of_memLp_μ (Lp.memLp u_cell)
    have h1 : MemLp u_cell 2 (volume.restrict Ωδ) :=
      hu_mem.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have h2 : MemLp (fun x => u_cell (x + δ)) 2 (volume.restrict Ωδ) := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => x + δ) volume volume :=
        measurePreserving_add_right volume δ
      have hmap : Measure.map (fun x => x + δ) (volume.restrict Ωδ) ≤ volume.restrict S.Ω := by
        refine Measure.le_iff.mpr fun s hs => ?_
        rw [Measure.map_apply (measurable_add_const δ) hs, Measure.restrict_apply
          (hs.preimage (measurable_add_const δ)), Measure.restrict_apply hs]
        have hsub : (fun x => x + δ) ⁻¹' s ∩ Ωδ ⊆ (fun x => x + δ) ⁻¹' (s ∩ S.Ω) := by
          intro x ⟨hxs, hxΩδ⟩; exact ⟨hxs, hxΩδ.2⟩
        calc
          volume ((fun x => x + δ) ⁻¹' s ∩ Ωδ)
            ≤ volume ((fun x => x + δ) ⁻¹' (s ∩ S.Ω)) := measure_mono hsub
          _ = volume (s ∩ S.Ω) :=
              hmp.measure_preimage (hs.inter S.measurableSet_Ω).nullMeasurableSet
      change eLpNorm (fun x => u_cell (x + δ)) 2 (volume.restrict Ωδ) < ⊤
      calc
        eLpNorm (fun x => u_cell (x + δ)) 2 (volume.restrict Ωδ)
          = eLpNorm u_cell 2 (Measure.map (fun x => x + δ) (volume.restrict Ωδ)) :=
            (eLpNorm_map_measure (hu_mem.aestronglyMeasurable.mono_ac hmap.absolutelyContinuous)
              (measurable_add_const δ).aemeasurable).symm
        _ ≤ eLpNorm u_cell 2 (volume.restrict S.Ω) := eLpNorm_mono_measure _ hmap
        _ < ⊤ := hu_mem.eLpNorm_lt_top
    have hsub : MemLp (fun x => u_cell (x + δ) - u_cell x) 2 (volume.restrict Ωδ) := h2.sub h1
    exact (hsub.integrable_sq).congr (ae_of_all _ fun x => (sq_abs _).symm)
  have hF_term_int : ∀ i j : Fin T.n,
      Integrable (fun x =>
        if 0 < ⟪T.z j - T.z i, δ⟫ then
          ((u.toFun j - u.toFun i) ^ 2 / ⟪T.z j - T.z i, δ⟫) *
            (facetPrism S.Ω T w δ i j).indicator (fun _ => (1 : ℝ)) x
        else 0) volume := by
    intro i j
    split_ifs
    · exact ((integrable_indicator_iff
        (isCompact_facetPrism S T w δ i j).isClosed.measurableSet).mpr
        (integrableOn_const (isCompact_facetPrism S T w δ i j).measure_lt_top.ne)).const_mul _
    · exact integrable_zero _ _ _
  have hF_int : Integrable F_dom volume :=
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hF_term_int i j).const_mul _
  have hF_nn : ∀ x, 0 ≤ F_dom x := fun x =>
    mul_nonneg (mul_nonneg Metric.diam_nonneg (norm_nonneg δ))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs with hpos
        · refine mul_nonneg (div_nonneg (sq_nonneg _) hpos.le) ?_
          by_cases hx : x ∈ facetPrism S.Ω T w δ i j <;> simp [hx]
        · exact le_rfl)
  -- 3. Integrate `F_dom` using `volume_facetPrism`.
  have hF_integral : ∫ x, F_dom x ∂volume ≤ Metric.diam Y * ‖δ‖ * mid := by
    dsimp only [F_dom]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hF_term_int i j]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg Metric.diam_nonneg (norm_nonneg δ))
    have hsum_eval :
        ∑ i : Fin T.n, ∫ x, (∑ j : Fin T.n,
          if 0 < ⟪T.z j - T.z i, δ⟫ then
            ((u.toFun j - u.toFun i) ^ 2 / ⟪T.z j - T.z i, δ⟫) *
              (facetPrism S.Ω T w δ i j).indicator (fun _ => (1 : ℝ)) x
          else 0) ∂volume =
        ∑ i : Fin T.n, ∑ j : Fin T.n,
          if 0 < ⟪T.z j - T.z i, δ⟫ then
            (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) *
              (u.toFun j - u.toFun i) ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => hF_term_int i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hpos
      · have hij : i ≠ j := by
          intro h; subst h; simp at hpos
        have hznorm_pos : 0 < ‖T.z j - T.z i‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (T.z_inj h.symm))
        have hα_eq : ⟪facetNormal T i j, δ⟫ = ⟪T.z j - T.z i, δ⟫ / ‖T.z j - T.z i‖ := by
          simp only [facetNormal, real_inner_smul_left, div_eq_inv_mul]
        have hα_pos : 0 < ⟪facetNormal T i j, δ⟫ := by
          rw [hα_eq]; exact div_pos hpos hznorm_pos
        rw [integral_const_mul,
          integral_indicator_const (1 : ℝ)
            (isCompact_facetPrism S T w δ i j).isClosed.measurableSet,
          smul_eq_mul, mul_one, Measure.real, volume_facetPrism S T w δ hij hα_pos,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le, hα_eq]
        field_simp [hpos.ne', hznorm_pos.ne']
      · exact integral_zero _ _
    rw [hsum_eval]
    -- Compare the one-sided sum `0 < ⟪z^j - z^i, δ⟫` with `1/2` of the symmetric `i ≠ j` sum.
    let c : Fin T.n → Fin T.n → ℝ := fun i j =>
      if i = j then 0
      else (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) *
        (u.toFun j - u.toFun i) ^ 2
    have hc_symm : ∀ i j, c i j = c j i := by
      intro i j
      dsimp only [c]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, laguerreFacet, Set.inter_comm, norm_sub_rev]
        ring
    have hc_nn : ∀ i j, 0 ≤ c i j := by
      intro i j
      dsimp only [c]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (sq_nonneg _)
    have hpos_eq :
        ∑ i : Fin T.n, ∑ j : Fin T.n,
            (if 0 < ⟪T.z j - T.z i, δ⟫ then
              (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                (laguerreFacet S.Ω T w i j)).toReal / ‖T.z j - T.z i‖) *
                (u.toFun j - u.toFun i) ^ 2
            else 0) =
          ∑ i : Fin T.n, ∑ j : Fin T.n, if 0 < ⟪T.z j - T.z i, δ⟫ then c i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hpos
      · have hij : i ≠ j := by intro h; subst h; simp at hpos
        simp [c, hij]
      · rfl
    have hswap :
        (∑ i : Fin T.n, ∑ j : Fin T.n, if 0 < ⟪T.z j - T.z i, δ⟫ then c i j else 0) =
        (∑ i : Fin T.n, ∑ j : Fin T.n, if ⟪T.z j - T.z i, δ⟫ < 0 then c i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hneg : ⟪T.z i - T.z j, δ⟫ = -⟪T.z j - T.z i, δ⟫ := by
        rw [← neg_sub (T.z j) (T.z i), inner_neg_left]
      rw [hneg, hc_symm j i]
      by_cases hlt : ⟪T.z j - T.z i, δ⟫ < 0
      · have hpos : 0 < -⟪T.z j - T.z i, δ⟫ := neg_pos.mpr hlt
        simp [hlt, hpos]
      · have hnpos : ¬ (0 < -⟪T.z j - T.z i, δ⟫) := by linarith
        simp [hlt, hnpos]
    have h2le :
        (∑ i : Fin T.n, ∑ j : Fin T.n, if 0 < ⟪T.z j - T.z i, δ⟫ then c i j else 0) +
        (∑ i : Fin T.n, ∑ j : Fin T.n, if ⟪T.z j - T.z i, δ⟫ < 0 then c i j else 0) ≤
        ∑ i : Fin T.n, ∑ j : Fin T.n, c i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exfalso; linarith
      · linarith
      · linarith
      · linarith [hc_nn i j]
    rw [hpos_eq]
    change _ ≤ (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n, c i j
    linarith
  calc
    (∫ x in Ωδ, |u_cell (x + δ) - u_cell x| ^ 2 ∂volume)
      ≤ ∫ x in Ωδ, F_dom x ∂volume := integral_mono_ae hLHS_int hF_int.integrableOn hae_bound
    _ ≤ ∫ x, F_dom x ∂volume := setIntegral_le_integral hF_int (ae_of_all _ hF_nn)
    _ ≤ Metric.diam Y * ‖δ‖ * mid := hF_integral

end TranslationEstimate

/-! ## Section 3: Discrete Poincaré Inequality (`lem:poincare`) -/

section Poincare

open Classical in
/-- Shared Fubini integrability helper: for any `f ∈ L²(Ω)` and any finite-measure measurable set
`B ⊆ ℝ^d`, the shifted difference kernel `(x, δ) ↦ 1_{x + δ ∈ Ω} |f(x + δ) - f(x)|²` is jointly
integrable on `(volume.restrict Ω) × (volume.restrict B)`. -/
private lemma integrable_shift_sq_diff {d : ℕ} (S : SourceData d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_vol : MemLp f 2 (volume.restrict S.Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_fin : volume B ≠ ⊤) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        if p.1 + p.2 ∈ S.Ω then |f (p.1 + p.2) - f p.1| ^ 2 else 0)
      ((volume.restrict S.Ω).prod (volume.restrict B)) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB_fin
  have hadd_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hpre : MeasurableSet
      { p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 + p.2 ∈ S.Ω } :=
    S.measurableSet_Ω.preimage hadd_meas
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        if p.1 + p.2 ∈ S.Ω then |f (p.1 + p.2) - f p.1| ^ 2 else 0)
      ((volume.restrict S.Ω).prod (volume.restrict B)) := by
    have hf1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => f p.1)
        ((volume.restrict S.Ω).prod (volume.restrict B)) :=
      hf_vol.aestronglyMeasurable.comp_fst
    have hmap_add : Measure.map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (((volume.restrict S.Ω).prod (volume.restrict B)).restrict { p | p.1 + p.2 ∈ S.Ω })
          ≪ volume.restrict S.Ω := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.map_apply hadd_meas hs, Measure.restrict_apply (hs.preimage hadd_meas),
        Measure.prod_apply ((hs.preimage hadd_meas).inter hpre)]
      have h0_vol : volume (s ∩ S.Ω) = 0 := by rwa [Measure.restrict_apply hs] at h0
      refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun x => ?_)
      · exact measurable_measure_prodMk_left ((hs.preimage hadd_meas).inter hpre)
      · have hsub : Prod.mk x ⁻¹'
            ((fun p => p.1 + p.2) ⁻¹' s ∩ { p | p.1 + p.2 ∈ S.Ω }) ⊆
            (fun δ => x + δ) ⁻¹' (s ∩ S.Ω) := fun δ hδ => hδ
        refine le_antisymm ?_ bot_le
        calc
          volume.restrict B
              (Prod.mk x ⁻¹' ((fun p => p.1 + p.2) ⁻¹' s ∩ { p | p.1 + p.2 ∈ S.Ω }))
            ≤ volume ((fun δ => x + δ) ⁻¹' (s ∩ S.Ω)) :=
              (Measure.restrict_apply_le _ _).trans (measure_mono hsub)
          _ = volume (s ∩ S.Ω) :=
              (measurePreserving_add_left volume x).measure_preimage
                (hs.inter S.measurableSet_Ω).nullMeasurableSet
          _ = 0 := h0_vol
    have hf2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          if p.1 + p.2 ∈ S.Ω then f (p.1 + p.2) else 0)
        ((volume.restrict S.Ω).prod (volume.restrict B)) := by
      have h_ind : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          if p.1 + p.2 ∈ S.Ω then f (p.1 + p.2) else 0) =
          ({ p | p.1 + p.2 ∈ S.Ω }).indicator (fun p => f (p.1 + p.2)) := by
        funext p; simp [Set.indicator]
      rw [h_ind, aestronglyMeasurable_indicator_iff hpre]
      exact hf_vol.aestronglyMeasurable.comp_quasiMeasurePreserving
        ⟨hadd_meas.aemeasurable, hmap_add⟩
    have heq :
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          if p.1 + p.2 ∈ S.Ω then |f (p.1 + p.2) - f p.1| ^ 2 else 0) =
        ({ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 + p.2 ∈ S.Ω }).indicator
          (fun p => |(if p.1 + p.2 ∈ S.Ω then f (p.1 + p.2) else 0) - f p.1| ^ 2) := by
      funext ⟨x, δ⟩
      by_cases h : x + δ ∈ S.Ω <;> simp [h]
    rw [heq, aestronglyMeasurable_indicator_iff hpre]
    exact (((hf2.sub hf1).norm).pow 2).restrict
  refine ⟨hmeas, ?_⟩
  have hsq_fin : ∫⁻ x in S.Ω, ENNReal.ofReal ((f x) ^ 2) ∂volume < ⊤ := by
    have hi : IntegrableOn (fun x => (f x) ^ 2) S.Ω volume := by
      exact hf_vol.integrable_sq
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hi.2
  have hlint_le :
      ∫⁻ p, ‖if p.1 + p.2 ∈ S.Ω then |f (p.1 + p.2) - f p.1| ^ 2 else 0‖ₑ
          ∂((volume.restrict S.Ω).prod (volume.restrict B)) ≤
        2 * (volume B + volume S.Ω) *
          ∫⁻ x in S.Ω, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
    rw [lintegral_prod _ hmeas.eNorm]
    have hbound : ∀ x,
        ∫⁻ δ in B, ‖if x + δ ∈ S.Ω then |f (x + δ) - f x| ^ 2 else 0‖ₑ ∂volume ≤
          2 * (∫⁻ y in S.Ω, ENNReal.ofReal ((f y) ^ 2) ∂volume) +
          2 * volume B * ENNReal.ofReal ((f x) ^ 2) := by
      intro x
      have hpt : ∀ δ, ‖if x + δ ∈ S.Ω then |f (x + δ) - f x| ^ 2 else 0‖ₑ ≤
          2 * (S.Ω.indicator (fun y => ENNReal.ofReal ((f y) ^ 2)) (x + δ)) +
          2 * ENNReal.ofReal ((f x) ^ 2) := by
        intro δ
        by_cases h : x + δ ∈ S.Ω
        · simp only [h, ↓reduceIte, indicator_of_mem]
          rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
          have hineq : |f (x + δ) - f x| ^ 2 ≤ 2 * (f (x + δ)) ^ 2 + 2 * (f x) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (f (x + δ) + f x)]
          calc
            ENNReal.ofReal (|f (x + δ) - f x| ^ 2)
              ≤ ENNReal.ofReal (2 * (f (x + δ)) ^ 2 + 2 * (f x) ^ 2) :=
                ENNReal.ofReal_le_ofReal hineq
            _ = 2 * ENNReal.ofReal ((f (x + δ)) ^ 2) + 2 * ENNReal.ofReal ((f x) ^ 2) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_ofNat]
        · simp [h]
      calc
        ∫⁻ δ in B, ‖if x + δ ∈ S.Ω then |f (x + δ) - f x| ^ 2 else 0‖ₑ ∂volume
          ≤ ∫⁻ δ in B,
              (2 * S.Ω.indicator (fun y => ENNReal.ofReal ((f y) ^ 2)) (x + δ) +
                2 * ENNReal.ofReal ((f x) ^ 2)) ∂volume := lintegral_mono hpt
        _ = (∫⁻ δ in B,
              2 * S.Ω.indicator (fun y => ENNReal.ofReal ((f y) ^ 2)) (x + δ) ∂volume) +
            (∫⁻ δ in B, 2 * ENNReal.ofReal ((f x) ^ 2) ∂volume) :=
            lintegral_add_right _ measurable_const
        _ ≤ (2 * ∫⁻ δ, S.Ω.indicator (fun y => ENNReal.ofReal ((f y) ^ 2)) (x + δ) ∂volume) +
            2 * volume B * ENNReal.ofReal ((f x) ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [lintegral_const_mul' 2 _ (by simp)]
              gcongr
              exact Measure.restrict_le_self
            · rw [setLIntegral_const]; ring_nf; exact le_rfl
        _ = 2 * (∫⁻ y in S.Ω, ENNReal.ofReal ((f y) ^ 2) ∂volume) +
            2 * volume B * ENNReal.ofReal ((f x) ^ 2) := by
            rw [lintegral_add_left_eq_self _ x, lintegral_indicator S.measurableSet_Ω]
    calc
      ∫⁻ x in S.Ω, ∫⁻ δ in B, ‖if x + δ ∈ S.Ω then |f (x + δ) - f x| ^ 2 else 0‖ₑ ∂volume ∂volume
        ≤ ∫⁻ x in S.Ω,
            (2 * (∫⁻ y in S.Ω, ENNReal.ofReal ((f y) ^ 2) ∂volume) +
              2 * volume B * ENNReal.ofReal ((f x) ^ 2)) ∂volume := lintegral_mono hbound
      _ = (∫⁻ _ in S.Ω, 2 * (∫⁻ y in S.Ω, ENNReal.ofReal ((f y) ^ 2) ∂volume) ∂volume) +
          (∫⁻ x in S.Ω, 2 * volume B * ENNReal.ofReal ((f x) ^ 2) ∂volume) :=
          lintegral_add_left measurable_const _
      _ = 2 * (volume B + volume S.Ω) *
          ∫⁻ x in S.Ω, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
          rw [setLIntegral_const, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) hB_fin)]
          ring
  exact lt_of_le_of_lt hlint_le
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hB_fin, S.isCompact_Ω.measure_lt_top⟩))
      hsq_fin)

/-- **Lemma 3.1 (`lem:poincare`, `sections/fourestimates.tex:9-19`).**
Under `(H1)`, for every `u ∈ WeightedVec T.m T.m_pos`,
`‖u - ⟪u, 1⟫_m • 1‖_m² ≤ C_P Q_N(u)` with the exact uniform constant `C_P = poincareConst S Y`
independent of the discrete target `T`. -/
theorem lem_poincare {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (u : WeightedVec T.m T.m_pos) :
    ‖u - ⟪u, WeightedVec.ones⟫ • WeightedVec.ones‖ ^ 2 ≤
      poincareConst S Y * graphEnergy S T w u := by
  classical
  set u_cell : Lp ℝ 2 S.μ := cellReconstruction S T w hw u
  have hu_vol : MemLp u_cell 2 (volume.restrict S.Ω) :=
    S.memLp_volume_of_memLp_μ (Lp.memLp u_cell)
  have hu_int : IntegrableOn u_cell S.Ω volume := hu_vol.integrable one_le_two
  set t : ℝ := (volume S.Ω).toReal⁻¹ * ∫ x in S.Ω, u_cell x ∂volume
  -- 1. Mass mean minimizes `s ↦ ‖u - s • 1‖_m²`, so `‖u - ⟪u, 1⟫ • 1‖² ≤ ‖u - t • 1‖²`.
  have hmin_μ : ‖u - ⟪u, WeightedVec.ones⟫ • WeightedVec.ones‖ ^ 2 ≤
      ‖u - t • WeightedVec.ones‖ ^ 2 := by
    let ones : WeightedVec T.m T.m_pos := WeightedVec.ones
    have horth : ⟪u - ⟪u, ones⟫ • ones, ones⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        WeightedVec.norm_ones_sq, T.m_sum, mul_one, sub_self]
    have hdecomp : u - t • ones =
        (u - ⟪u, ones⟫ • ones) + (⟪u, ones⟫ - t) • ones := by
      module
    change ‖u - ⟪u, ones⟫ • ones‖ ^ 2 ≤ ‖u - t • ones‖ ^ 2
    rw [hdecomp, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(⟪u, ones⟫ - t) • ones‖]
  -- 2. Pass to `L²(μ)` via the isometry `cellReconstruction`, then bound `ρ ≤ ρ_+`.
  have hnorm_eq : ‖u - t • WeightedVec.ones‖ ^ 2 = ∫ x, (u_cell x - t) ^ 2 ∂S.μ := by
    rw [← (cellReconstruction S T w hw).norm_map, map_sub, map_smul, cellReconstruction_ones]
    have hsmul : ((t • Lp.const 2 S.μ (1 : ℝ) : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
        fun _ => t := by
      filter_upwards [Lp.coeFn_smul t (Lp.const 2 S.μ (1 : ℝ)), Lp.coeFn_const 2 S.μ (1 : ℝ)]
        with x h1 h2
      rw [h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one]
    have hsub : ((u_cell - t • Lp.const 2 S.μ (1 : ℝ) : Lp ℝ 2 S.μ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] fun x => u_cell x - t := by
      filter_upwards [Lp.coeFn_sub u_cell (t • Lp.const 2 S.μ (1 : ℝ)), hsmul] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsub] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hle_vol : ∫ x, (u_cell x - t) ^ 2 ∂S.μ ≤
      S.rhoMax * ∫ x in S.Ω, (u_cell x - t) ^ 2 ∂volume := by
    have hsq_int_vol : IntegrableOn (fun x => (u_cell x - t) ^ 2) S.Ω volume := by
      have hm : MemLp (fun x => u_cell x - t) 2 (volume.restrict S.Ω) :=
        hu_vol.sub (memLp_const t)
      exact hm.integrable_sq
    have hμ_int : Integrable (fun x => (u_cell x - t) ^ 2)
        ((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) := by
      have hm : MemLp (fun x => u_cell x - t) 2 S.μ :=
        (Lp.memLp u_cell).sub (memLp_const t)
      exact hm.integrable_sq
    change ∫ x, (u_cell x - t) ^ 2
        ∂((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h1 : ∫ x in S.Ω, (ENNReal.ofReal (S.ρ x)).toReal • (u_cell x - t) ^ 2 ∂volume ≤
        ∫ x in S.Ω, S.rhoMax * (u_cell x - t) ^ 2 ∂volume := by
      refine setIntegral_mono_on ?_ (hsq_int_vol.const_mul S.rhoMax) S.measurableSet_Ω
        fun x hx => ?_
      · exact (integrable_withDensity_iff_integrable_smul₀'
          (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hμ_int
      · rw [smul_eq_mul, ENNReal.toReal_ofReal (S.pos_ρ x hx).le]
        exact mul_le_mul_of_nonneg_right (S.le_rhoMax hx) (sq_nonneg _)
    rw [integral_const_mul] at h1
    exact h1
  -- 3. Variance identity: `∫_Ω (u - t)² dx = (1 / (2 |Ω|)) ∫_Ω ∫_Ω (u y - u x)² dy dx`.
  have hvar : ∫ x in S.Ω, (u_cell x - t) ^ 2 ∂volume =
      (1 / (2 * (volume S.Ω).toReal)) *
        ∫ x in S.Ω, ∫ y in S.Ω, |u_cell y - u_cell x| ^ 2 ∂volume ∂volume := by
    have hvol_pos : 0 < (volume S.Ω).toReal := S.volume_Ω_toReal_pos
    have hzero_mean : ∫ x in S.Ω, (u_cell x - t) ∂volume = 0 := by
      rw [integral_sub hu_int (integrable_const t), setIntegral_const, smul_eq_mul, Measure.real]
      dsimp only [t]
      rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, sub_self]
    have hsq_int : IntegrableOn (fun x => (u_cell x - t) ^ 2) S.Ω volume := by
      have hm : MemLp (fun x => u_cell x - t) 2 (volume.restrict S.Ω) :=
        hu_vol.sub (memLp_const t)
      exact hm.integrable_sq
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ y in S.Ω, |u_cell y - u_cell x| ^ 2 ∂volume =
          (∫ y in S.Ω, (u_cell y - t) ^ 2 ∂volume) +
            (volume S.Ω).toReal * (u_cell x - t) ^ 2 := by
      intro x
      have hexp : (fun y => |u_cell y - u_cell x| ^ 2) =
          fun y => (u_cell y - t) ^ 2 - 2 * (u_cell x - t) * (u_cell y - t) +
            (u_cell x - t) ^ 2 := by
        funext y; rw [sq_abs]; ring
      have hlin : IntegrableOn (fun y => 2 * (u_cell x - t) * (u_cell y - t)) S.Ω volume :=
        (hu_int.sub (integrable_const t)).const_mul (2 * (u_cell x - t))
      have hsub_int : IntegrableOn
          (fun y => (u_cell y - t) ^ 2 - 2 * (u_cell x - t) * (u_cell y - t)) S.Ω volume :=
        hsq_int.sub hlin
      rw [hexp, integral_add hsub_int (integrable_const _), integral_sub hsq_int hlin,
        integral_const_mul, hzero_mean, mul_zero, sub_zero, setIntegral_const, smul_eq_mul,
        Measure.real]
    simp_rw [hinner]
    rw [integral_add (integrable_const _) (hsq_int.const_mul _), setIntegral_const, smul_eq_mul,
      Measure.real, integral_const_mul]
    field_simp [hvol_pos.ne']
    ring
  -- 4. Change of variables `y = x + δ` + Fubini:
  --    `∫_Ω ∫_Ω |u y - u x|² dy dx = ∫_{Ω - Ω} ∫_{Ω_δ} |u(x+δ) - u(x)|² dx dδ`.
  have hΩ_sub_comp : IsCompact (S.Ω - S.Ω) := by
    have h : S.Ω - S.Ω = (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        p.1 - p.2) '' (S.Ω ×ˢ S.Ω) := by
      ext z; simp [Set.mem_sub]
    rw [h]
    exact (S.isCompact_Ω.prod S.isCompact_Ω).image (by fun_prop)
  have hΩ_sub_meas : MeasurableSet (S.Ω - S.Ω) := hΩ_sub_comp.isClosed.measurableSet
  have hfin_sub : IsFiniteMeasure (volume.restrict (S.Ω - S.Ω)) :=
    isFiniteMeasure_restrict.mpr hΩ_sub_comp.measure_lt_top.ne
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x δ =>
    if x + δ ∈ S.Ω then |u_cell (x + δ) - u_cell x| ^ 2 else 0
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict S.Ω).prod (volume.restrict (S.Ω - S.Ω))) :=
    integrable_shift_sq_diff S hu_vol hΩ_sub_comp.measure_lt_top.ne
  have hfubini :
      ∫ x in S.Ω, ∫ y in S.Ω, |u_cell y - u_cell x| ^ 2 ∂volume ∂volume =
      ∫ δ in S.Ω - S.Ω, ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω),
        |u_cell (x + δ) - u_cell x| ^ 2 ∂volume ∂volume := by
    have hlhs' :
        ∫ x in S.Ω, ∫ y in S.Ω, |u_cell y - u_cell x| ^ 2 ∂volume ∂volume =
        ∫ x in S.Ω, ∫ δ in S.Ω - S.Ω, G x δ ∂volume ∂volume := by
      refine setIntegral_congr_fun S.measurableSet_Ω fun x hx => ?_
      have h1 : ∫ y in S.Ω, |u_cell y - u_cell x| ^ 2 ∂volume =
          ∫ δ, G x δ ∂volume := by
        rw [← integral_indicator S.measurableSet_Ω, ← integral_add_left_eq_self _ x]
        refine integral_congr_ae (ae_of_all _ fun δ => ?_)
        by_cases h : x + δ ∈ S.Ω <;> simp [G, Set.indicator, h]
      rw [h1]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun δ hδ => ?_
      dsimp only [G]
      have hnot : x + δ ∉ S.Ω := fun hmem => hδ ⟨x + δ, hmem, x, hx, add_sub_cancel_left x δ⟩
      simp only [hnot, ↓reduceIte]
    rw [hlhs', integral_integral_swap hG_int]
    refine setIntegral_congr_fun hΩ_sub_meas fun δ _ => ?_
    rw [← setIntegral_indicator (S.measurableSet_Ω.preimage (measurable_add_const δ))]
    refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
    by_cases h : x + δ ∈ S.Ω <;> simp [G, Set.indicator, h]
  -- 5. Apply `lem_translation_estimate` pointwise in `δ ∈ S.Ω - S.Ω`.
  have htrans_int :
      ∫ δ in S.Ω - S.Ω, ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω),
          |u_cell (x + δ) - u_cell x| ^ 2 ∂volume ∂volume ≤
        (Metric.diam Y / S.rhoMin) * (∫ δ in S.Ω - S.Ω, ‖δ‖ ∂volume) *
          graphEnergy S T w u := by
    have hrhs_int : IntegrableOn
        (fun δ : EuclideanSpace ℝ (Fin d) =>
          (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u)
        (S.Ω - S.Ω) volume := by
      have hnorm_int : IntegrableOn (fun δ : EuclideanSpace ℝ (Fin d) => ‖δ‖)
          (S.Ω - S.Ω) volume :=
        continuous_norm.continuousOn.integrableOn_compact hΩ_sub_comp
      have hrhs_eq : (fun δ : EuclideanSpace ℝ (Fin d) =>
          (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u) =
          fun δ => ((Metric.diam Y / S.rhoMin) * graphEnergy S T w u) * ‖δ‖ := by
        funext δ; ring
      rw [hrhs_eq]
      exact hnorm_int.const_mul _
    have hlhs_int : IntegrableOn
        (fun δ : EuclideanSpace ℝ (Fin d) =>
          ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω), |u_cell (x + δ) - u_cell x| ^ 2 ∂volume)
        (S.Ω - S.Ω) volume := by
      refine (hG_int.integral_prod_right).congr (ae_of_all _ fun δ => ?_)
      dsimp only
      rw [← setIntegral_indicator (S.measurableSet_Ω.preimage (measurable_add_const δ))]
      refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
      by_cases h : x + δ ∈ S.Ω <;> simp [G, Set.indicator, h]
    have hle := setIntegral_mono_on hlhs_int hrhs_int hΩ_sub_meas fun δ _ => by
      have ht := lem_translation_estimate S hY T w hw u δ
      exact ht.1.trans ht.2
    have hrhs_eval :
        ∫ δ in S.Ω - S.Ω, (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u ∂volume =
          (Metric.diam Y / S.rhoMin) * (∫ δ in S.Ω - S.Ω, ‖δ‖ ∂volume) *
            graphEnergy S T w u := by
      have h : (fun δ : EuclideanSpace ℝ (Fin d) =>
          (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S T w u) =
          fun δ => ((Metric.diam Y / S.rhoMin) * graphEnergy S T w u) * ‖δ‖ := by
        funext δ; ring
      rw [h, integral_const_mul]
      ring
    linarith
  -- Combine Steps 1–5.
  calc
    ‖u - ⟪u, WeightedVec.ones⟫ • WeightedVec.ones‖ ^ 2
      ≤ ‖u - t • WeightedVec.ones‖ ^ 2 := hmin_μ
    _ = ∫ x, (u_cell x - t) ^ 2 ∂S.μ := hnorm_eq
    _ ≤ S.rhoMax * ∫ x in S.Ω, (u_cell x - t) ^ 2 ∂volume := hle_vol
    _ = S.rhoMax * ((1 / (2 * (volume S.Ω).toReal)) *
          ∫ δ in S.Ω - S.Ω, ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω),
            |u_cell (x + δ) - u_cell x| ^ 2 ∂volume ∂volume) := by rw [hvar, hfubini]
    _ ≤ S.rhoMax * ((1 / (2 * (volume S.Ω).toReal)) *
          ((Metric.diam Y / S.rhoMin) * (∫ δ in S.Ω - S.Ω, ‖δ‖ ∂volume) *
            graphEnergy S T w u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htrans_int (by positivity)) S.rhoMax_pos.le
    _ = poincareConst S Y * graphEnergy S T w u := by
        unfold poincareConst
        ring

end Poincare

/-! ## Section 4: Compactness (`lem:compactness`) -/

section Compactness

/-- The diameter of a compact convex body with nonempty interior is strictly positive. -/
private lemma diam_Ω_pos {d : ℕ} [NeZero d] (S : SourceData d) : 0 < Metric.diam S.Ω := by
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set y := x₀ + (ε / 2) • e₀
  have hy_ball : y ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y - x₀ = (ε / 2) • e₀ := by simp [y]
    rw [this, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hyΩ : y ∈ S.Ω := interior_subset (hball hy_ball)
  have hxΩ : x₀ ∈ S.Ω := interior_subset hx₀
  have hdist : dist y x₀ = ε / 2 := by
    rw [dist_eq_norm]
    have : y - x₀ = (ε / 2) • e₀ := by simp [y]
    rw [this, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    0 < ε / 2 := by positivity
    _ = dist y x₀ := hdist.symm
    _ ≤ Metric.diam S.Ω := Metric.dist_le_diam_of_mem S.isCompact_Ω.isBounded hyΩ hxΩ

/-- Uniform lower volume bound on `Ω ∩ B_r(x)` for `x ∈ Ω` and `0 < r ≤ diam Ω` via homothety
centered at `x` with ratio `θ = r / (2 * diam Ω)`. -/
private lemma volume_inter_ball_ge {d : ℕ} [NeZero d] (S : SourceData d)
    {r : ℝ} (hr0 : 0 < r) (hr_le : r ≤ Metric.diam S.Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    (r / (2 * Metric.diam S.Ω)) ^ d * (volume S.Ω).toReal ≤
      (volume (S.Ω ∩ Metric.ball x r)).toReal := by
  have hdiam_pos : 0 < Metric.diam S.Ω := diam_Ω_pos S
  set θ : ℝ := r / (2 * Metric.diam S.Ω)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y =>
    (1 - θ) • x + θ • y
  have hsub : h '' S.Ω ⊆ S.Ω ∩ Metric.ball x r := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨S.convex_Ω hx hy (by linarith) hθ0.le (by ring), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : (1 - θ) • x + θ • y - x = θ • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0]
    have hdist : ‖y - x‖ ≤ Metric.diam S.Ω := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem S.isCompact_Ω.isBounded hy hx
    calc
      θ * ‖y - x‖ ≤ θ * Metric.diam S.Ω := mul_le_mul_of_nonneg_left hdist hθ0.le
      _ = r / 2 := by dsimp only [θ]; field_simp [hdiam_pos.ne']
      _ < r := by linarith
  have hvol_img : volume (h '' S.Ω) = ENNReal.ofReal (θ ^ d) * volume S.Ω := by
    have himg : h '' S.Ω = ((1 - θ) • x + ·) '' (θ • S.Ω) := by
      ext z
      simp only [mem_image, Set.mem_smul_set, h]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨θ • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, abs_pow, abs_of_pos hθ0]
  have hle_enn : ENNReal.ofReal (θ ^ d) * volume S.Ω ≤ volume (S.Ω ∩ Metric.ball x r) := by
    rw [← hvol_img]; exact measure_mono hsub
  have hfin : volume (S.Ω ∩ Metric.ball x r) ≠ ⊤ :=
    (measure_mono Set.inter_subset_left |>.trans_lt S.isCompact_Ω.measure_lt_top).ne
  have hto := ENNReal.toReal_mono hfin hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  exact hto

/-- Measurability of the ball-averaging kernel `K_r(x, y) = 1_{‖y - x‖ < r} / |Ω ∩ B_r(x)|`. -/
private lemma measurable_ballKernel {d : ℕ} (S : SourceData d) (r : ℝ) :
    Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) =>
      if dist x y < r then (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ else 0) := by
  have hopen : IsOpen { p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist p.1 p.2 < r } :=
    isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hvol_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      (volume (S.Ω ∩ Metric.ball x r)).toReal := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) => volume (S.Ω ∩ Metric.ball x r)) =
        fun x => ∫⁻ y in S.Ω, ({ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          dist p.1 p.2 < r }).indicator (fun _ => (1 : ℝ≥0∞)) (x, y) ∂volume := by
      funext x
      have hslice : (fun y : EuclideanSpace ℝ (Fin d) =>
          ({ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            dist p.1 p.2 < r }).indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) =
          (Metric.ball x r).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext y
        by_cases h : dist y x < r
        · have h' : dist x y < r := by rwa [dist_comm]
          simp [Metric.mem_ball, h, h']
        · have h' : ¬ (dist x y < r) := by rwa [dist_comm]
          simp [Metric.mem_ball, h, h']
      rw [hslice, lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_one,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
    refine ENNReal.measurable_toReal.comp ?_
    rw [hfun]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hopen.measurableSet)
  refine Measurable.ite hopen.measurableSet ?_ measurable_const
  exact (hvol_meas.inv).comp measurable_fst

/-- Pointwise Cauchy--Schwarz estimate for the ball-averaging kernel `K_r(x, y)`:
for `f ∈ L²(Ω)` and `x ∈ Ω`,
`(f x - ∫_Ω K_r(x, y) f y dy)² ≤ C_K ∫_Ω 1_{dist x y < r} |f y - f x|² dy`. -/
private lemma ballKernel_cs_bound {d : ℕ} [NeZero d] (S : SourceData d)
    {r C_K : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_vol : MemLp f 2 (volume.restrict S.Ω))
    {x : EuclideanSpace ℝ (Fin d)}
    (hVx_pos : 0 < (volume (S.Ω ∩ Metric.ball x r)).toReal)
    (hK_bound : ∀ y ∈ S.Ω,
      |if dist x y < r then (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ else 0| ≤ C_K) :
    let K : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
      if dist x y < r then (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ else 0
    (f x - ∫ y in S.Ω, K y * f y ∂volume) ^ 2 ≤
      C_K * ∫ y in S.Ω, (if dist x y < r then |f y - f x| ^ 2 else 0) ∂volume := by
  intro K
  set V_x : ℝ := (volume (S.Ω ∩ Metric.ball x r)).toReal
  have hball_meas : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  have hK_eq_ind : K = (Metric.ball x r).indicator (fun _ => V_x⁻¹) := by
    funext y
    by_cases hy : dist y x < r
    · have hy' : dist x y < r := by rwa [dist_comm]
      simp [K, Metric.mem_ball, hy, hy', V_x]
    · have hy' : ¬ (dist x y < r) := by rwa [dist_comm]
      simp [K, Metric.mem_ball, hy, hy']
  have hK_int1 : ∫ y in S.Ω, K y ∂volume = 1 := by
    rw [hK_eq_ind, setIntegral_indicator hball_meas, setIntegral_const, smul_eq_mul, Measure.real,
      mul_inv_cancel₀ hVx_pos.ne']
  have hK_int : IntegrableOn K S.Ω volume := by
    rw [hK_eq_ind]
    exact (integrable_const V_x⁻¹).indicator hball_meas
  have hKf_int : IntegrableOn (fun y => K y * f y) S.Ω volume := by
    have hK_mem : MemLp K 2 (volume.restrict S.Ω) := by
      refine MemLp.of_bound hK_int.aestronglyMeasurable C_K ?_
      refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun y hy => ?_)
      rw [Real.norm_eq_abs]; exact hK_bound y hy
    exact hK_mem.integrable_mul hf_vol
  have hdiff_eq : f x - ∫ y in S.Ω, K y * f y ∂volume =
      ∫ y in S.Ω, K y * (f x - f y) ∂volume := by
    have h1 : f x = ∫ y in S.Ω, K y * f x ∂volume := by
      rw [integral_mul_const, hK_int1, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub (hK_int.mul_const _) hKf_int]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  have hK_nn : ∀ y, 0 ≤ K y := fun y => by
    dsimp only [K]; split_ifs
    · exact inv_nonneg.mpr hVx_pos.le
    · exact le_rfl
  have ha_mem : MemLp (fun y => Real.sqrt (K y)) 2 (volume.restrict S.Ω) := by
    have hmeas : AEStronglyMeasurable (fun y => Real.sqrt (K y)) (volume.restrict S.Ω) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hK_int.aestronglyMeasurable
    refine MemLp.of_bound hmeas (Real.sqrt C_K) ?_
    refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hK_bound y hy))
  have hb_mem : MemLp (fun y => Real.sqrt (K y) * (f x - f y)) 2 (volume.restrict S.Ω) := by
    have hsub : MemLp (fun y => f x - f y) 2 (volume.restrict S.Ω) :=
      (memLp_const (f x)).sub hf_vol
    refine hsub.of_le_mul (c := Real.sqrt C_K)
      (ha_mem.aestronglyMeasurable.mul hsub.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun y hy => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((le_abs_self _).trans (hK_bound y hy))) (norm_nonneg _)
  have hcs : |∫ y in S.Ω, Real.sqrt (K y) * (Real.sqrt (K y) * (f x - f y)) ∂volume| ≤
      ‖ha_mem.toLp‖ * ‖hb_mem.toLp‖ := by
    have h1 : ∫ y in S.Ω, Real.sqrt (K y) * (Real.sqrt (K y) * (f x - f y)) ∂volume =
        ⟪ha_mem.toLp, hb_mem.toLp⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha_mem.coeFn_toLp, hb_mem.coeFn_toLp] with y h1 h2
      rw [h1, h2, Real.inner_apply]
    rw [h1]
    exact abs_real_inner_le_norm _ _
  have hha_sq : ‖ha_mem.toLp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hK_int1]
    refine integral_congr_ae ?_
    filter_upwards [ha_mem.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hK_nn y)]
  have hhb_sq : ‖hb_mem.toLp‖ ^ 2 = ∫ y in S.Ω, K y * (f y - f x) ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb_mem.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hK_nn y)]
    ring
  have hprod_eq : (fun y => Real.sqrt (K y) * (Real.sqrt (K y) * (f x - f y))) =
      fun y => K y * (f x - f y) := by
    funext y; rw [← mul_assoc, Real.mul_self_sqrt (hK_nn y)]
  rw [hprod_eq, ← hdiff_eq] at hcs
  have hsq_le : (f x - ∫ y in S.Ω, K y * f y ∂volume) ^ 2 ≤
      ∫ y in S.Ω, K y * (f y - f x) ^ 2 ∂volume := by
    have h1 : |f x - ∫ y in S.Ω, K y * f y ∂volume| ^ 2 ≤ (‖ha_mem.toLp‖ * ‖hb_mem.toLp‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, hha_sq, one_mul, hhb_sq] at h1
    exact h1
  have hdom_int : IntegrableOn
      (fun y => if dist x y < r then |f y - f x| ^ 2 else 0) S.Ω volume := by
    have hsq : IntegrableOn (fun y => |f y - f x| ^ 2) S.Ω volume :=
      ((hf_vol.sub (memLp_const (f x))).integrable_sq).congr (ae_of_all _ fun y => (sq_abs _).symm)
    have h_ind : (fun y => if dist x y < r then |f y - f x| ^ 2 else 0) =
        (Metric.ball x r).indicator (fun y => |f y - f x| ^ 2) := by
      funext y
      by_cases hy : dist y x < r
      · have hy' : dist x y < r := by rwa [dist_comm]
        simp [Metric.mem_ball, hy, hy']
      · have hy' : ¬ (dist x y < r) := by rwa [dist_comm]
        simp [Metric.mem_ball, hy, hy']
    rw [h_ind]
    exact hsq.indicator hball_meas
  have hKsq_int : IntegrableOn (fun y => K y * (f y - f x) ^ 2) S.Ω volume := by
    refine (hdom_int.const_mul C_K).mono' ?_ ?_
    · exact hK_int.aestronglyMeasurable.mul
        ((hf_vol.sub (memLp_const (f x))).aestronglyMeasurable.pow 2)
    · refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn y) (sq_nonneg _))]
      dsimp only [K]
      split_ifs with hlt
      · rw [sq_abs]
        have hle : (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ ≤ C_K := by
          have hb := hK_bound y hy
          simp only [hlt, ↓reduceIte] at hb
          rwa [abs_of_pos (inv_pos.mpr hVx_pos)] at hb
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · simp
  calc
    (f x - ∫ y in S.Ω, K y * f y ∂volume) ^ 2
      ≤ ∫ y in S.Ω, K y * (f y - f x) ^ 2 ∂volume := hsq_le
    _ ≤ ∫ y in S.Ω, C_K * (if dist x y < r then |f y - f x| ^ 2 else 0) ∂volume := by
        refine setIntegral_mono_on hKsq_int (hdom_int.const_mul C_K) S.measurableSet_Ω
          fun y hy => ?_
        dsimp only [K]
        split_ifs with hlt
        · rw [sq_abs]
          have hle : (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ ≤ C_K := by
            have hb := hK_bound y hy
            simp only [hlt, ↓reduceIte] at hb
            rwa [abs_of_pos (inv_pos.mpr hVx_pos)] at hb
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · simp
    _ = C_K * ∫ y in S.Ω, (if dist x y < r then |f y - f x| ^ 2 else 0) ∂volume :=
        integral_const_mul C_K _

/-- **Lemma 3.2 (`lem:compactness`, `sections/fourestimates.tex:70-75`).**
Under `(H1)`, for any sequence of discrete targets `T k` (with arbitrary seed counts `(T k).n`)
and vectors `u k` with uniformly bounded `‖u k‖_m² + Q_k(u k)`, the
reconstructed functions `I_k (u k)` admit a strongly convergent subsequence in `L²(μ)`. -/
theorem lem_compactness {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    (u : ∀ k, WeightedVec (T k).m (T k).m_pos)
    (hbd : ∃ M : ℝ, ∀ k, ‖u k‖ ^ 2 + graphEnergy S (T k) (w k) (u k) ≤ M) :
    ∃ (ψ : ℕ → ℕ) (u_lim : Lp ℝ 2 S.μ), StrictMono ψ ∧
      Tendsto (fun j => cellReconstruction S (T (ψ j)) (w (ψ j)) (hw (ψ j)) (u (ψ j)))
        atTop (𝓝 u_lim) := by
  obtain ⟨M₀, hM₀⟩ := hbd
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ k, ‖u k‖ ^ 2 + graphEnergy S (T k) (w k) (u k) ≤ M := fun k =>
    (hM₀ k).trans (le_max_left M₀ 1)
  have hQ_nn : ∀ k, 0 ≤ graphEnergy S (T k) (w k) (u k) := fun k =>
    (graphOp_isPositive S (T k) (w k)).inner_nonneg_left (u k)
  have hu_norm_sq : ∀ k, ‖u k‖ ^ 2 ≤ M := fun k => by linarith [hM k, hQ_nn k]
  have hQ_le : ∀ k, graphEnergy S (T k) (w k) (u k) ≤ M := fun k => by
    linarith [hM k, sq_nonneg ‖u k‖]
  let f : ℕ → Lp ℝ 2 S.μ := fun k => cellReconstruction S (T k) (w k) (hw k) (u k)
  let g : ℕ → Lp ℝ 2 (volume.restrict S.Ω) := fun k =>
    (S.memLp_volume_of_memLp_μ (Lp.memLp (f k))).toLp
  -- Norm equivalence between `Lp ℝ 2 S.μ` and `Lp ℝ 2 (volume.restrict S.Ω)`.
  have hnorm_vol_le : ∀ v : Lp ℝ 2 S.μ,
      ‖(S.memLp_volume_of_memLp_μ (Lp.memLp v)).toLp‖ ^ 2 ≤ S.rhoMin⁻¹ * ‖v‖ ^ 2 := by
    intro v
    set gv := (S.memLp_volume_of_memLp_μ (Lp.memLp v)).toLp
    have hgv_ae : (gv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] v :=
      (S.memLp_volume_of_memLp_μ (Lp.memLp v)).coeFn_toLp
    have h1 : ‖gv‖ ^ 2 = ∫ x in S.Ω, (v x) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgv_ae] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have h2 : ‖v‖ ^ 2 = ∫ x in S.Ω, S.ρ x * (v x) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      change ∫ a, ⟪v a, v a⟫
          ∂((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀
          (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun S.measurableSet_Ω fun x hx => ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (S.pos_ρ x hx).le,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hsq_vol : IntegrableOn (fun x => (v x) ^ 2) S.Ω volume := by
      exact (S.memLp_volume_of_memLp_μ (Lp.memLp v)).integrable_sq
    have hsq_μ : IntegrableOn (fun x => S.ρ x * (v x) ^ 2) S.Ω volume := by
      have hm : Integrable (fun x => (v x) ^ 2)
          ((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) :=
        (Lp.memLp v).integrable_sq
      have hm' := (integrable_withDensity_iff_integrable_smul₀'
        (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hm
      refine hm'.congr ?_
      refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun x hx => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (S.pos_ρ x hx).le]
    have hle : S.rhoMin * ∫ x in S.Ω, (v x) ^ 2 ∂volume ≤
        ∫ x in S.Ω, S.ρ x * (v x) ^ 2 ∂volume := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hsq_vol.const_mul S.rhoMin) hsq_μ S.measurableSet_Ω
        fun x hx => mul_le_mul_of_nonneg_right (S.rhoMin_le hx) (sq_nonneg _)
    rw [h1, h2]
    rw [inv_mul_eq_div, le_div_iff₀ S.rhoMin_pos]
    linarith
  have hnorm_μ_le : ∀ w₁ w₂ : Lp ℝ 2 (volume.restrict S.Ω),
      ‖(S.memLp_μ_of_memLp_volume (Lp.memLp w₁)).toLp -
        (S.memLp_μ_of_memLp_volume (Lp.memLp w₂)).toLp‖ ^ 2 ≤
        S.rhoMax * ‖w₁ - w₂‖ ^ 2 := by
    intro w₁ w₂
    set v₁ := (S.memLp_μ_of_memLp_volume (Lp.memLp w₁)).toLp
    set v₂ := (S.memLp_μ_of_memLp_volume (Lp.memLp w₂)).toLp
    have hv_ae : ((v₁ - v₂ : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
        fun x => w₁ x - w₂ x := by
      have h1 := S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_sub v₁ v₂)
      have h2 := S.ae_μ_iff_ae_volume_Ω.mp (S.memLp_μ_of_memLp_volume (Lp.memLp w₁)).coeFn_toLp
      have h3 := S.ae_μ_iff_ae_volume_Ω.mp (S.memLp_μ_of_memLp_volume (Lp.memLp w₂)).coeFn_toLp
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    have hsub_vol : ((w₁ - w₂ : Lp ℝ 2 (volume.restrict S.Ω)) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict S.Ω] fun x => w₁ x - w₂ x := Lp.coeFn_sub w₁ w₂
    have h1 : ‖v₁ - v₂‖ ^ 2 = ∫ x in S.Ω, S.ρ x * (w₁ x - w₂ x) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      change ∫ a, ⟪(v₁ - v₂) a, (v₁ - v₂) a⟫
          ∂((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀
          (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae, ae_restrict_mem S.measurableSet_Ω] with x hx hxΩ
      rw [smul_eq_mul, ENNReal.toReal_ofReal (S.pos_ρ x hxΩ).le, hx,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have h2 : ‖w₁ - w₂‖ ^ 2 = ∫ x in S.Ω, (w₁ x - w₂ x) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsub_vol] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hsq_vol : IntegrableOn (fun x => (w₁ x - w₂ x) ^ 2) S.Ω volume := by
      have hm : MemLp (fun x => w₁ x - w₂ x) 2 (volume.restrict S.Ω) :=
        (Lp.memLp w₁).sub (Lp.memLp w₂)
      exact hm.integrable_sq
    have hsq_μ : IntegrableOn (fun x => S.ρ x * (w₁ x - w₂ x) ^ 2) S.Ω volume := by
      refine (hsq_vol.const_mul S.rhoMax).mono' ?_ ?_
      · exact (S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).mul
          hsq_vol.aestronglyMeasurable
      · refine (ae_restrict_iff' S.measurableSet_Ω).mpr (ae_of_all _ fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (S.pos_ρ x hx).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (S.le_rhoMax hx) (sq_nonneg _)
    rw [h1, h2, ← integral_const_mul]
    exact setIntegral_mono_on hsq_μ (hsq_vol.const_mul S.rhoMax) S.measurableSet_Ω
      fun x hx => mul_le_mul_of_nonneg_right (S.le_rhoMax hx) (sq_nonneg _)
  -- Uniform bound on `‖g k‖`.
  set R_g : ℝ := Real.sqrt (S.rhoMin⁻¹ * M)
  have hg_bdd : ∀ k, ‖g k‖ ≤ R_g := by
    intro k
    have hsq : ‖g k‖ ^ 2 ≤ S.rhoMin⁻¹ * M := by
      calc
        ‖g k‖ ^ 2 ≤ S.rhoMin⁻¹ * ‖f k‖ ^ 2 := hnorm_vol_le (f k)
        _ = S.rhoMin⁻¹ * ‖u k‖ ^ 2 := by rw [(cellReconstruction S (T k) (w k) (hw k)).norm_map]
        _ ≤ S.rhoMin⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hu_norm_sq k) (inv_nonneg.mpr S.rhoMin_pos.le)
    calc
      ‖g k‖ = Real.sqrt (‖g k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (S.rhoMin⁻¹ * M) := Real.sqrt_le_sqrt hsq
  -- Total boundedness of `Set.range g` in `Lp ℝ 2 (volume.restrict S.Ω)`.
  have htb : TotallyBounded (Set.range g) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    -- Choose `r ∈ (0, diam Ω]` small enough that `‖g k - A_r (g k)‖ < ε / 3` for all `k`.
    have hdiam_pos : 0 < Metric.diam S.Ω := diam_Ω_pos S
    have hB1_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
      have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      exact ENNReal.toReal_pos hpos.ne' hfin
    set C_app : ℝ :=
      ((2 * Metric.diam S.Ω) ^ d / (volume S.Ω).toReal) *
        (Metric.diam Y / S.rhoMin) * M *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    have hC_nn : 0 ≤ C_app := by
      have := Metric.diam_nonneg (s := Y)
      have := S.volume_Ω_toReal_pos
      have := S.rhoMin_pos
      positivity
    set r : ℝ := min (Metric.diam S.Ω) ((ε / 3) ^ 2 / (C_app + 1))
    have hr_pos : 0 < r := lt_min hdiam_pos (by positivity)
    have hr_le : r ≤ Metric.diam S.Ω := min_le_left _ _
    have hr_small : C_app * r < (ε / 3) ^ 2 := by
      have h1 : r ≤ (ε / 3) ^ 2 / (C_app + 1) := min_le_right _ _
      calc
        C_app * r ≤ C_app * ((ε / 3) ^ 2 / (C_app + 1)) := mul_le_mul_of_nonneg_left h1 hC_nn
        _ < (C_app + 1) * ((ε / 3) ^ 2 / (C_app + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one C_app) (by positivity)
        _ = (ε / 3) ^ 2 := mul_div_cancel₀ _ (by positivity)
    -- Construct the compact averaging operator `A_r = restrictKernelOp ...` on `L²(Ω)`.
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y =>
      if dist x y < r then (volume (S.Ω ∩ Metric.ball x r)).toReal⁻¹ else 0
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict S.Ω).prod (volume.restrict S.Ω)) :=
      (measurable_ballKernel S r).aestronglyMeasurable
    set C_K : ℝ := ((r / (2 * Metric.diam S.Ω)) ^ d * (volume S.Ω).toReal)⁻¹
    have hC_K_pos : 0 < C_K := by
      have := S.volume_Ω_toReal_pos
      positivity
    have hvol_pos_x : ∀ x ∈ S.Ω, 0 < (volume (S.Ω ∩ Metric.ball x r)).toReal := fun x hx =>
      lt_of_lt_of_le (by have := S.volume_Ω_toReal_pos; positivity)
        (volume_inter_ball_ge S hr_pos hr_le hx)
    have hK_bound : ∀ x ∈ S.Ω, ∀ y ∈ S.Ω, |K x y| ≤ C_K := by
      intro x hx y _
      dsimp only [K]
      split_ifs
      · rw [abs_of_pos (inv_pos.mpr (hvol_pos_x x hx))]
        exact inv_anti₀ (by have := S.volume_Ω_toReal_pos; positivity)
          (volume_inter_ball_ge S hr_pos hr_le hx)
      · rw [abs_zero]; exact hC_K_pos.le
    let A_r : Lp ℝ 2 (volume.restrict S.Ω) →L[ℝ] Lp ℝ 2 (volume.restrict S.Ω) :=
      Analysis.restrictKernelOp S.Ω S.measurableSet_Ω S.volume_Ω_ne_top hK_meas hK_bound
    have hAr_compact : IsCompactOperator A_r :=
      Analysis.isCompactOperator_restrictKernelOp S.Ω S.measurableSet_Ω S.volume_Ω_ne_top
        hK_meas hK_bound
    -- Uniform approximation bound `‖g k - A_r (g k)‖ < ε / 3` for all `k`.
    have happrox : ∀ k, ‖g k - A_r (g k)‖ < ε / 3 := by
      intro k
      have hAr_ae := Analysis.restrictKernelOp_ae_eq S.Ω S.measurableSet_Ω S.volume_Ω_ne_top
        hK_meas hK_bound (g k)
      have hgk_ae : (g k : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] f k :=
        (S.memLp_volume_of_memLp_μ (Lp.memLp (f k))).coeFn_toLp
      have hdiff_ae : ((g k - A_r (g k) : Lp ℝ 2 (volume.restrict S.Ω)) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
          fun x => f k x - ∫ y in S.Ω, K x y * f k y ∂volume := by
        filter_upwards [Lp.coeFn_sub (g k) (A_r (g k)), hgk_ae, hAr_ae] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hgk_ae] with y hy
        rw [hy]
      -- Pointwise Cauchy--Schwarz on `K x y` via `ballKernel_cs_bound`.
      have hpt_cs : ∀ x ∈ S.Ω,
          (f k x - ∫ y in S.Ω, K x y * f k y ∂volume) ^ 2 ≤
            C_K * ∫ y in S.Ω, (if dist x y < r then |f k y - f k x| ^ 2 else 0) ∂volume := by
        intro x hx
        exact ballKernel_cs_bound S (S.memLp_volume_of_memLp_μ (Lp.memLp (f k)))
          (hvol_pos_x x hx) (fun y hy => hK_bound x hx y hy)
      -- Integrate the pointwise bound over `x ∈ S.Ω`, change variables `y = x + δ`, apply Fubini
      -- and `lem_translation_estimate`.
      have hnorm_sq : ‖g k - A_r (g k)‖ ^ 2 ≤ C_app * r := by
        classical
        have hLHS_eq : ‖g k - A_r (g k)‖ ^ 2 =
            ∫ x in S.Ω, (f k x - ∫ y in S.Ω, K x y * f k y ∂volume) ^ 2 ∂volume := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hdiff_ae] with x hx
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hLHS_int : IntegrableOn
            (fun x => (f k x - ∫ y in S.Ω, K x y * f k y ∂volume) ^ 2) S.Ω volume := by
          have hi : IntegrableOn (fun x => ((g k - A_r (g k) : Lp ℝ 2 (volume.restrict S.Ω)) x) ^ 2)
              S.Ω volume := by
            exact (Lp.memLp (g k - A_r (g k))).integrable_sq
          refine hi.congr ?_
          filter_upwards [hdiff_ae] with x hx; rw [hx]
        let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x δ =>
          if x + δ ∈ S.Ω then |f k (x + δ) - f k x| ^ 2 else 0
        have hB_meas : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
          Metric.isOpen_ball.measurableSet
        have hB_fin : IsFiniteMeasure
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) :=
          isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
        have hf_vol : MemLp (f k) 2 (volume.restrict S.Ω) :=
          S.memLp_volume_of_memLp_μ (Lp.memLp (f k))
        have hH_int : Integrable (Function.uncurry H)
            ((volume.restrict S.Ω).prod
              (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))) :=
          integrable_shift_sq_diff S hf_vol measure_ball_lt_top.ne
        have hinner_eq : ∀ x,
            ∫ y in S.Ω, (if dist x y < r then |f k y - f k x| ^ 2 else 0) ∂volume =
              ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, H x δ ∂volume := by
          intro x
          rw [← integral_indicator S.measurableSet_Ω, ← integral_add_left_eq_self _ x,
            ← integral_indicator hB_meas]
          refine integral_congr_ae (ae_of_all _ fun δ => ?_)
          have hdist : dist x (x + δ) = ‖δ‖ := by
            rw [dist_eq_norm]; simp [norm_neg]
          by_cases h1 : x + δ ∈ S.Ω <;> by_cases h2 : ‖δ‖ < r <;>
            simp [H, Set.indicator, Metric.mem_ball, dist_zero_right, hdist, h1, h2]
        have hRHS_int_x : IntegrableOn
            (fun x => C_K * ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, H x δ ∂volume)
            S.Ω volume :=
          (hH_int.integral_prod_left).const_mul C_K
        have hball_vol : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
            r ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
          have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
            refine ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, ?_⟩⟩
            intro h
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp ⟨0, NeZero.pos d⟩) h
            simp at h0
          rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin d)) hr_pos.le,
            finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        calc
          ‖g k - A_r (g k)‖ ^ 2
            = ∫ x in S.Ω, (f k x - ∫ y in S.Ω, K x y * f k y ∂volume) ^ 2 ∂volume := hLHS_eq
          _ ≤ ∫ x in S.Ω,
                C_K * ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
                  H x δ ∂volume ∂volume := by
              refine setIntegral_mono_on hLHS_int hRHS_int_x S.measurableSet_Ω fun x hx => ?_
              rw [← hinner_eq x]
              exact hpt_cs x hx
          _ = C_K * ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
                ∫ x in S.Ω, H x δ ∂volume ∂volume := by
              rw [integral_const_mul, integral_integral_swap hH_int]
          _ = C_K * ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
                ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω), |f k (x + δ) - f k x| ^ 2 ∂volume ∂volume := by
              congr 1
              refine setIntegral_congr_fun hB_meas fun δ _ => ?_
              rw [← setIntegral_indicator (S.measurableSet_Ω.preimage (measurable_add_const δ))]
              refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
              by_cases h : x + δ ∈ S.Ω <;> simp [H, Set.indicator, h]
          _ ≤ C_K * ∫ δ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
                ((Metric.diam Y / S.rhoMin) * r * M) ∂volume := by
              refine mul_le_mul_of_nonneg_left ?_ hC_K_pos.le
              refine setIntegral_mono_on ?_ (integrable_const _) hB_meas fun δ hδ => ?_
              · have hi := hH_int.integral_prod_right
                refine hi.congr (ae_of_all _ fun δ => ?_)
                dsimp only
                rw [← setIntegral_indicator (S.measurableSet_Ω.preimage (measurable_add_const δ))]
                refine setIntegral_congr_fun S.measurableSet_Ω fun x _ => ?_
                by_cases h : x + δ ∈ S.Ω <;> simp [H, Set.indicator, h]
              · have ht := lem_translation_estimate S hY (T k) (w k) (hw k) (u k) δ
                have hδr : ‖δ‖ ≤ r := by
                  have hlt : ‖δ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hδ
                  exact hlt.le
                have hdiam_nn : 0 ≤ Metric.diam Y := Metric.diam_nonneg
                calc
                  ∫ x in S.Ω ∩ ((· + δ) ⁻¹' S.Ω), |f k (x + δ) - f k x| ^ 2 ∂volume
                    ≤ (Metric.diam Y / S.rhoMin) * ‖δ‖ * graphEnergy S (T k) (w k) (u k) :=
                      ht.1.trans ht.2
                  _ ≤ (Metric.diam Y / S.rhoMin) * r * M := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hδr
                        (div_nonneg hdiam_nn S.rhoMin_pos.le)) (hQ_le k) (hQ_nn k)
                        (mul_nonneg (div_nonneg hdiam_nn S.rhoMin_pos.le) hr_pos.le)
          _ = C_K * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal *
                ((Metric.diam Y / S.rhoMin) * r * M)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ = C_app * r := by
              rw [hball_vol]
              dsimp only [C_K, C_app]
              rw [div_pow]
              have h1 : (2 * Metric.diam S.Ω) ^ d ≠ 0 := by positivity
              have h2 : (volume S.Ω).toReal ≠ 0 := S.volume_Ω_toReal_pos.ne'
              have h3 : r ^ d ≠ 0 := by positivity
              field_simp [h1, h2, h3]
      calc
        ‖g k - A_r (g k)‖ = Real.sqrt (‖g k - A_r (g k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (C_app * r) := Real.sqrt_le_sqrt hnorm_sq
        _ < Real.sqrt ((ε / 3) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hr_small
        _ = ε / 3 := Real.sqrt_sq (by positivity)
    -- Cover the relatively compact set `A_r '' closedBall 0 R_g` by finitely many `(ε/3)`-balls.
    have hcomp_img : IsCompact (closure (A_r '' Metric.closedBall 0 R_g)) :=
      hAr_compact.isCompact_closure_image_closedBall R_g
    have htb_img : TotallyBounded (A_r '' Metric.closedBall 0 R_g) :=
      hcomp_img.totallyBounded.subset subset_closure
    obtain ⟨t_fin, ht_fin, hcover⟩ := Metric.totallyBounded_iff.mp htb_img (ε / 3) (by positivity)
    -- Each `g k` lies within `ε / 3` of some `y ∈ t_fin`, so `t_fin` covers `Set.range g`
    -- by `ε`-balls.
    refine ⟨t_fin, ht_fin, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hg_mem_ball : g k ∈ Metric.closedBall (0 : Lp ℝ 2 (volume.restrict S.Ω)) R_g := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hg_bdd k
    have hAr_in : A_r (g k) ∈ ⋃ y ∈ t_fin, Metric.ball y (ε / 3) :=
      hcover ⟨g k, hg_mem_ball, rfl⟩
    obtain ⟨y, hy_mem, hy_ball⟩ := mem_iUnion₂.mp hAr_in
    refine mem_iUnion₂.mpr ⟨y, hy_mem, ?_⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    calc
      dist (g k) y ≤ dist (g k) (A_r (g k)) + dist (A_r (g k)) y := dist_triangle _ _ _
      _ = ‖g k - A_r (g k)‖ + dist (A_r (g k)) y := by rw [dist_eq_norm]
      _ < ε / 3 + ε / 3 := add_lt_add (happrox k) hy_ball
      _ < ε := by linarith
  -- Complete metric space + totally bounded ⇒ precompact ⇒ convergent subsequence in `L²(Ω)`.
  have hcomp_cl : IsCompact (closure (Set.range g)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨g_lim, _, ψ, hψ_mono, hψ_conv⟩ := hcomp_cl.tendsto_subseq
    (fun k => subset_closure ⟨k, rfl⟩)
  -- Transfer `g_lim` back to `Lp ℝ 2 S.μ` and deduce `f (ψ j) → u_lim`.
  let u_lim : Lp ℝ 2 S.μ := (S.memLp_μ_of_memLp_volume (Lp.memLp g_lim)).toLp
  refine ⟨ψ, u_lim, hψ_mono, ?_⟩
  rw [Metric.tendsto_atTop] at hψ_conv ⊢
  intro ε hε
  have hρ_pos : 0 < S.rhoMax := S.rhoMax_pos
  obtain ⟨N, hN⟩ := hψ_conv (ε / Real.sqrt S.rhoMax) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hfg : f (ψ j) = (S.memLp_μ_of_memLp_volume (Lp.memLp (g (ψ j)))).toLp := by
    apply Lp.ext
    have h1 := (S.memLp_μ_of_memLp_volume (Lp.memLp (g (ψ j)))).coeFn_toLp
    have h2 := S.ae_μ_iff_ae_volume_Ω.mpr
      (S.memLp_volume_of_memLp_μ (Lp.memLp (f (ψ j)))).coeFn_toLp
    exact (h1.trans h2).symm
  rw [dist_eq_norm]
  change ‖f (ψ j) - u_lim‖ < ε
  rw [hfg]
  have hsq : ‖(S.memLp_μ_of_memLp_volume (Lp.memLp (g (ψ j)))).toLp - u_lim‖ ^ 2 ≤
      S.rhoMax * ‖g (ψ j) - g_lim‖ ^ 2 := hnorm_μ_le (g (ψ j)) g_lim
  have hdist_lt : ‖g (ψ j) - g_lim‖ < ε / Real.sqrt S.rhoMax := by
    simpa [dist_eq_norm] using hN j hj
  calc
    ‖(S.memLp_μ_of_memLp_volume (Lp.memLp (g (ψ j)))).toLp - u_lim‖
      = Real.sqrt (‖(S.memLp_μ_of_memLp_volume (Lp.memLp (g (ψ j)))).toLp - u_lim‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (S.rhoMax * ‖g (ψ j) - g_lim‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt S.rhoMax * ‖g (ψ j) - g_lim‖ := by
        rw [Real.sqrt_mul hρ_pos.le, Real.sqrt_sq (norm_nonneg _)]
    _ < Real.sqrt S.rhoMax * (ε / Real.sqrt S.rhoMax) :=
        mul_lt_mul_of_pos_left hdist_lt (Real.sqrt_pos.mpr hρ_pos)
    _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hρ_pos).ne'

end Compactness

end LaguerreLaplacian
