/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Transport.Forms

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Laguerre Cell Divergence, Facet Distributional Hessian (`eq:discrete-hessian`), and Weak-$*$ Limit

Helper module for Phase 2 (`lem:lower-bound` and `lem:recovery`):
- smooth compactly supported cutoffs (`exists_testFun_eq_one_on_compact`) and uniform smooth
  approximation inside an open set (`exists_testFun_approx_of_continuous`);
- Laguerre cell geometry: nonempty interior (`nonempty_interior_laguerreCell`), facet boundary
  characterization, outward unit normal `facetNormal T i j`, codimension-2 / collinearity
  Hausdorff nullity of triple intersections (`facet_triple_inter_hausdorff_zero`), and the cell
  divergence formula (`cell_divergence_eq_sum_facets`);
- discrete Brenier potential as a genuine Kantorovich/Brenier potential on `S.Ω`
  (`exists_isBrenierPotential_eq_on_discrete`);
- facet-supported distributional Hessian formula (`eq:discrete-hessian`, `setting.tex:205`:
  `distSecondDerivMeasure_discrete`, `distHessianPairing_discrete`);
- weak-$*$ convergence `D²φ_k ⇀* D²φ` against continuous compactly supported test functions and
  matrix fields (`tendsto_distSecondDerivMeasure_discrete`, `tendsto_distHessianPairing_discrete`).
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace LaguerreLaplacian

section SmoothCutoffs

/-- For any compact subset `K` of an open set `U ⊂ ℝ^d`, there exists a smooth test function
`η ∈ 𝓓(U, ℝ)` with `0 ≤ η ≤ 1` everywhere and `η = 1` on `K`. -/
lemma exists_testFun_eq_one_on_compact {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ (U : Set _)) :
    ∃ η : 𝓓(U, ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ ∀ x ∈ K, η x = 1 := by
  classical
  have hcover : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ (U : Set _) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen x (hKU hx)
    refine ⟨ε / 3, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hball
  choose r hr_pos hr_sub using hcover
  have hopen_cover : K ⊆ ⋃ x ∈ K, ball x (if h : x ∈ K then r x h else 1) := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    simp only [hx, ↓reduceDIte]
    exact mem_ball_self (hr_pos x hx)
  obtain ⟨s_set, hsK_set, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ => isOpen_ball) hopen_cover
  let s : Finset (EuclideanSpace ℝ (Fin d)) := hs_fin.toFinset
  have hsK : ∀ c ∈ s, c ∈ K := fun c hc => hsK_set (hs_fin.mem_toFinset.mp hc)
  let bfun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun c =>
    if hc : c ∈ K then
      (ContDiffBump.mk (r c hc) (2 * r c hc) (hr_pos c hc) (by linarith [hr_pos c hc]) :
        ContDiffBump c)
    else 0
  have hbfun_smooth : ∀ c ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (bfun c) := by
    intro c hc
    have hcK : c ∈ K := hsK c hc
    simp only [bfun, hcK, ↓reduceDIte]
    exact ContDiffBump.contDiff _
  have hbfun_bounds : ∀ c ∈ s, ∀ x, 0 ≤ bfun c x ∧ bfun c x ≤ 1 := by
    intro c hc x
    have hcK : c ∈ K := hsK c hc
    simp only [bfun, hcK, ↓reduceDIte]
    exact ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
  have hbfun_one : ∀ c (hc : c ∈ s), ∀ x ∈ ball c (r c (hsK c hc)), bfun c x = 1 := by
    intro c hc x hx
    have hcK : c ∈ K := hsK c hc
    simp only [bfun, hcK, ↓reduceDIte]
    exact ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hx)
  have hbfun_zero : ∀ c (hc : c ∈ s), ∀ x,
      x ∉ closedBall c (2 * r c (hsK c hc)) → bfun c x = 0 := by
    intro c hc x hx
    have hcK : c ∈ K := hsK c hc
    simp only [bfun, hcK, ↓reduceDIte]
    refine ContDiffBump.zero_of_le_dist _ ?_
    rw [mem_closedBall, not_le] at hx
    exact hx.le
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - ∏ c ∈ s, (1 - bfun c x)
  have hprod_smooth : ∀ t : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ c ∈ t, ContDiff ℝ (∞ : WithTop ℕ∞) (bfun c)) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∏ c ∈ t, (1 - bfun c x)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [contDiff_const]
    | insert a t' hat ih =>
      intro ht
      have hfun : (fun x => ∏ c ∈ insert a t', (1 - bfun c x)) =
          fun x => (1 - bfun a x) * ∏ c ∈ t', (1 - bfun c x) :=
        funext fun x => Finset.prod_insert hat
      rw [hfun]
      exact (contDiff_const.sub (ht a (Finset.mem_insert_self a t'))).mul
        (ih fun c hc => ht c (Finset.mem_insert_of_mem hc))
  have hf_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
    contDiff_const.sub (hprod_smooth s hbfun_smooth)
  have hprod_bounds : ∀ x, 0 ≤ ∏ c ∈ s, (1 - bfun c x) ∧ ∏ c ∈ s, (1 - bfun c x) ≤ 1 := by
    intro x
    refine ⟨Finset.prod_nonneg fun c hc => sub_nonneg.mpr (hbfun_bounds c hc x).2,
      Finset.prod_le_one₀ (fun c hc => sub_nonneg.mpr (hbfun_bounds c hc x).2)
        (fun c hc => sub_le_self 1 (hbfun_bounds c hc x).1)⟩
  let K' : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ c ∈ s, closedBall c (if h : c ∈ K then 2 * r c h else 1)
  have hK'_comp : IsCompact K' :=
    s.finite_toSet.isCompact_biUnion fun c _ => isCompact_closedBall _ _
  have hK'_sub : K' ⊆ (U : Set _) := by
    intro x hx
    obtain ⟨c, hc, hxball⟩ := mem_iUnion₂.mp hx
    have hcK : c ∈ K := hsK c hc
    simp only [hcK, ↓reduceDIte] at hxball
    exact hr_sub c hcK hxball
  have hsupp_sub : Function.support f ⊆ K' := by
    intro x hx
    by_contra hxK'
    have hall : ∀ c ∈ s, 1 - bfun c x = 1 := by
      intro c hc
      have hnot : x ∉ closedBall c (2 * r c (hsK c hc)) := by
        intro hmem
        apply hxK'
        refine mem_iUnion₂.mpr ⟨c, hc, ?_⟩
        simp only [hsK c hc, ↓reduceDIte]
        exact hmem
      rw [hbfun_zero c hc x hnot, sub_zero]
    have hf0 : f x = 0 := by simp [f, Finset.prod_eq_one hall]
    exact hx hf0
  have htsupp_sub : tsupport f ⊆ K' := closure_minimal hsupp_sub hK'_comp.isClosed
  refine ⟨⟨f, hf_smooth, HasCompactSupport.of_support_subset_isCompact hK'_comp hsupp_sub,
      htsupp_sub.trans hK'_sub⟩,
    fun x => ⟨sub_nonneg.mpr (hprod_bounds x).2, sub_le_self 1 (hprod_bounds x).1⟩,
    fun x hx => ?_⟩
  obtain ⟨c, hc_set, hxball⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hc : c ∈ s := hs_fin.mem_toFinset.mpr hc_set
  have hcK : c ∈ K := hsK c hc
  simp only [hcK, ↓reduceDIte] at hxball
  have hprod0 : ∏ c' ∈ s, (1 - bfun c' x) = 0 :=
    Finset.prod_eq_zero hc (by rw [hbfun_one c hc x hxball, sub_self])
  change 1 - ∏ c' ∈ s, (1 - bfun c' x) = 1
  rw [hprod0, sub_zero]

/-- Uniform approximation of any continuous compactly supported function `f` with
`tsupport f ⊆ U` by test functions `χ ∈ 𝓓(U, ℝ)` supported inside a fixed compact `K' ⊆ U`. -/
lemma exists_testFun_approx_of_continuous {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_sub : tsupport f ⊆ (U : Set _)) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ (U : Set _) ∧
      tsupport f ⊆ K' ∧
      ∀ ε : ℝ, 0 < ε → ∃ χ : 𝓓(U, ℝ), tsupport (χ : _ → ℝ) ⊆ K' ∧ ∀ x, |χ x - f x| ≤ ε := by
  obtain ⟨η, hη_bounds, hη_one⟩ := exists_testFun_eq_one_on_compact U hf_supp hf_sub
  refine ⟨tsupport (η : _ → ℝ) ∪ tsupport f,
    η.hasCompactSupport.union hf_supp,
    union_subset η.tsupport_subset hf_sub,
    subset_union_right, fun ε hε => ?_⟩
  have hf_unif : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  obtain ⟨g, hg_smooth, hg_close⟩ := hf_unif.exists_contDiff_dist_le hε
  let χfun : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η x * g x
  have hχ_supp : Function.support χfun ⊆ tsupport (η : _ → ℝ) := by
    intro x hx
    apply subset_tsupport (η : _ → ℝ)
    intro h0
    exact hx (by simp [χfun, h0])
  have hχ_tsupp : tsupport χfun ⊆ tsupport (η : _ → ℝ) :=
    closure_minimal hχ_supp (isClosed_tsupport _)
  refine ⟨⟨χfun, η.contDiff.mul hg_smooth,
      HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport hχ_supp,
      hχ_tsupp.trans η.tsupport_subset⟩,
    hχ_tsupp.trans subset_union_left, fun x => ?_⟩
  have hgx : |g x - f x| < ε := by simpa [Real.dist_eq] using hg_close x
  change |η x * g x - f x| ≤ ε
  by_cases hxf : x ∈ tsupport f
  · rw [hη_one x hxf, one_mul]
    exact hgx.le
  · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
    rw [hf0, sub_zero] at hgx ⊢
    rw [abs_mul, abs_of_nonneg (hη_bounds x).1]
    calc
      η x * |g x| ≤ 1 * |g x| := mul_le_mul_of_nonneg_right (hη_bounds x).2 (abs_nonneg _)
      _ = |g x| := one_mul _
      _ ≤ ε := hgx.le

end SmoothCutoffs

section LaguerreCellGeometry

lemma nonempty_interior_laguerreCell {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w) (i : Fin T.n) :
    (interior (laguerreCell S.Ω T w i)).Nonempty := by
  have hconv := convex_laguerreCell S.convex_Ω T w i
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  have hvol0 : volume (laguerreCell S.Ω T w i) = 0 :=
    measure_mono_null (subset_affineSpan ℝ _) (Measure.addHaar_affineSubspace volume _ hne)
  have hμ0 : S.μ (laguerreCell S.Ω T w i) = 0 := by
    have hres : volume.restrict S.Ω (laguerreCell S.Ω T w i) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol0.le)
    have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w i)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [hw i] at hμ0
  exact (ENNReal.ofReal_pos.mpr (T.m_pos i)).ne' hμ0

lemma laguerreCell_ineq_iff {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i j : Fin T.n) (x : EuclideanSpace ℝ (Fin d)) :
    quadCost x (T.z i) - w i ≤ quadCost x (T.z j) - w j ↔
      ⟪x, T.z j - T.z i⟫ ≤ (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j := by
  unfold quadCost
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

lemma norm_facetNormal {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {i j : Fin T.n} (hij : i ≠ j) :
    ‖facetNormal T i j‖ = 1 := by
  have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  simp [facetNormal, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

lemma facetNormal_symm {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (i j : Fin T.n) :
    facetNormal T j i = -facetNormal T i j := by
  unfold facetNormal
  rw [norm_sub_rev, ← smul_neg, neg_sub]

lemma isOutwardUnitNormal_facetNormal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ laguerreFacet Ω T w i j) :
    IsOutwardUnitNormal (laguerreCell Ω T w i) x (facetNormal T i j) := by
  refine ⟨norm_facetNormal T hij, fun y hy => ?_⟩
  have hxH : ⟪x, T.z j - T.z i⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
    laguerreFacet_subset_hyperplane Ω T w i j hx
  have hyH : ⟪y, T.z j - T.z i⟫ ≤ (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
    (laguerreCell_ineq_iff T w i j y).mp (hy.2 j)
  rw [facetNormal, real_inner_smul_right, inner_sub_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith)

lemma laguerreFacet_subset_frontier {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j) :
    laguerreFacet S.Ω T w i j ⊆ frontier (laguerreCell S.Ω T w i) := by
  intro x hx
  have hcl : x ∈ closure (laguerreCell S.Ω T w i) := subset_closure hx.1
  refine ⟨hcl, fun hx_int => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hnorm : ‖facetNormal T i j‖ = 1 := norm_facetNormal T hij
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • facetNormal T i j
  have hy_mem : y ∈ laguerreCell S.Ω T w i := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show y - x = (r / 2) • facetNormal T i j by simp [y],
      norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), hnorm, mul_one]
    linarith
  have hout := (isOutwardUnitNormal_facetNormal S.Ω T w hij hx).2 y hy_mem
  rw [show y - x = (r / 2) • facetNormal T i j by simp [y],
    real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm] at hout
  linarith

lemma frontier_laguerreCell_inter_interior_subset_biUnion_facets {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) :
    frontier (laguerreCell S.Ω T w i) ∩ interior S.Ω ⊆
      ⋃ j ∈ Finset.univ.erase i, laguerreFacet S.Ω T w i j := by
  rintro x ⟨hx_fr, hx_int⟩
  have hxi : x ∈ laguerreCell S.Ω T w i :=
    (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).closure_eq ▸ hx_fr.1
  by_contra hnot
  have hstrict : ∀ j : Fin T.n, j ≠ i →
      quadCost x (T.z i) - w i < quadCost x (T.z j) - w j := by
    intro j hji
    have hle := hxi.2 j
    refine lt_of_le_of_ne hle fun heq => hnot ?_
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hxi,
      ⟨hxi.1, fun k => heq.symm.trans_le (hxi.2 k)⟩⟩
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    interior S.Ω ∩ ⋂ j ∈ Finset.univ.erase i,
      { y | quadCost y (T.z i) - w i < quadCost y (T.z j) - w j }
  have hV_open : IsOpen V := by
    refine isOpen_interior.inter (isOpen_biInter_finset fun j _ => isOpen_lt ?_ ?_) <;>
      exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
        continuous_const
  have hxV : x ∈ V := ⟨hx_int, mem_iInter₂.mpr fun j hj => hstrict j (Finset.mem_erase.mp hj).1⟩
  have hV_sub : V ⊆ laguerreCell S.Ω T w i := by
    rintro y ⟨hy_int, hy_lt⟩
    refine ⟨interior_subset hy_int, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact (mem_iInter₂.mp hy_lt j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
  exact hx_fr.2 (mem_interior.mpr ⟨V, hV_sub, hV_open, hxV⟩)

/-- Helper: any compact subset `K` of an affine subspace `A ⊂ ℝ^d` of dimension `< d - 1` has
`μHE[d - 1] K = 0`. -/
lemma euclideanHausdorffMeasure_eq_zero_of_subset_affineSubspace {d : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ A.direction < d - 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hKA : K ⊆ (A : Set _)) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) K = 0 := by
  rcases Set.eq_empty_or_nonempty K with rfl | ⟨p₀, hp₀K⟩
  · simp
  have hp₀A : p₀ ∈ A := hKA hp₀K
  let f : A.direction → EuclideanSpace ℝ (Fin d) := fun v => (v : EuclideanSpace ℝ (Fin d)) + p₀
  have hf_iso : Isometry f := by
    intro u v
    simp [f, edist_dist, dist_eq_norm]
  let t : Set A.direction := f ⁻¹' K
  have hft : f '' t = K := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hxK
      have hv_mem : x - p₀ ∈ A.direction := AffineSubspace.vsub_mem_direction (hKA hxK) hp₀A
      exact ⟨⟨x - p₀, hv_mem⟩, by simpa [t, f] using hxK, by simp [f]⟩
  have ht_comp : IsCompact t :=
    hf_iso.isClosedEmbedding.isCompact_preimage hK_comp
  have ht_lt_top : (μHE[Module.finrank ℝ A.direction] : Measure A.direction) t < ⊤ :=
    ht_comp.measure_lt_top
  rw [← hft, hf_iso.euclideanHausdorffMeasure_image]
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (X := A.direction) hdim t with h0 | htop
  · exact h0
  · exact absurd htop ht_lt_top.ne

/-- Triple intersections of distinct Laguerre cells have `(d - 1)`-dimensional Euclidean Hausdorff
measure zero (proved internally from positive cell masses + linear algebra: collinear triples give
empty intersection, non-collinear triples lie in a codimension-2 affine subspace). -/
lemma facet_triple_inter_hausdorff_zero {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    {i j k : Fin T.n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) = 0 := by
  set K := laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k
  rcases Set.eq_empty_or_nonempty K with hK_emp | ⟨p₀, hp₀⟩
  · rw [hK_emp]; simp
  set v₁ := T.z j - T.z i
  set v₂ := T.z k - T.z i
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  have hv₂ : v₂ ≠ 0 := sub_ne_zero.mpr (fun h => hik (T.z_inj h.symm))
  have hv₁₂ : v₁ ≠ v₂ := fun h => hjk (T.z_inj (by
    have : T.z j - T.z i = T.z k - T.z i := h
    exact sub_left_inj.mp this))
  have hK_comp : IsCompact K :=
    (isCompact_laguerreCell S T w i).of_isClosed_subset
      (((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).inter
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w k)))
      (fun _ hx => hx.1.1)
  have hp₀_j : ⟪p₀, v₁⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
    laguerreFacet_subset_hyperplane S.Ω T w i j hp₀.1
  have hp₀_k : ⟪p₀, v₂⟫ = (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w k :=
    laguerreFacet_subset_hyperplane S.Ω T w i k hp₀.2
  have hp₀_jk : ⟪p₀, T.z k - T.z j⟫ = (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z j‖ ^ 2) + w j - w k :=
    laguerreFacet_subset_hyperplane S.Ω T w j k ⟨hp₀.1.2, hp₀.2.2⟩
  -- Case split on whether `v₁` and `v₂` are collinear
  by_cases hdep : ∃ α : ℝ, v₁ = α • v₂
  · -- Collinear seeds with a common triple point force one cell into a hyperplane, contradicting
    -- positive cell mass!
    obtain ⟨α, hα⟩ := hdep
    have hα0 : α ≠ 0 := fun h0 => hv₁ (by rw [hα, h0, zero_smul])
    have hα1 : α ≠ 1 := fun h1 => hv₁₂ (by rw [hα, h1, one_smul])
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
    exfalso
    rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos
    · -- `α < 0`: `z^i` lies strictly between `z^j` and `z^k`, forcing `L_i ⊆ H_{ik}`
      refine hcell_null i fun x hxi => ?_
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
      · -- `0 < α < 1`: `z^j` lies strictly between `z^i` and `z^k`, forcing `L_j ⊆ H_{ik}`
        refine hcell_null j fun x hxj => ?_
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
      · -- `α > 1`: `z^k` lies strictly between `z^i` and `z^j`, forcing `L_k ⊆ H_{ik}`
        refine hcell_null k fun x hxk => ?_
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
  · -- Linearly independent `v₁, v₂`: `K` lies in an affine subspace of dimension `d - 2 < d - 1`
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({v₁, v₂} : Set _)
    have hli : LinearIndependent ℝ ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg0 : g 0 = 0 := by
        by_contra h0
        apply hdep
        refine ⟨-(g 1 / g 0), ?_⟩
        have h1 : g 0 • v₁ = -(g 1 • v₂) := eq_neg_of_add_eq_zero_left hg
        have h2 := congrArg (fun z => (g 0)⁻¹ • z) h1
        simp only [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_neg] at h2
        rw [h2, neg_smul, div_eq_inv_mul, mul_comm]
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv₂
      intro idx
      fin_cases idx <;> assumption
    have hW_dim : Module.finrank ℝ W = 2 := by
      have hrange : Set.range (![v₁, v₂] : Fin 2 → _) = {v₁, v₂} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [show W = Submodule.span ℝ (Set.range (![v₁, v₂] : Fin 2 → _)) by rw [hrange],
        finrank_span_eq_card hli, Fintype.card_fin]
    have hW_orth_dim : Module.finrank ℝ Wᗮ + 2 = d := by
      have := Submodule.finrank_add_finrank_orthogonal W
      rw [hW_dim, finrank_euclideanSpace_fin] at this
      omega
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' p₀ Wᗮ
    have hA_dim : Module.finrank ℝ A.direction < d - 1 := by
      rw [AffineSubspace.direction_mk']
      omega
    have hKA : K ⊆ (A : Set _) := by
      intro x hx
      change x ∈ AffineSubspace.mk' p₀ Wᗮ
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal]
      intro u hu
      have hspan : u ∈ Submodule.span ℝ ({v₁, v₂} : Set _) := hu
      rw [Submodule.mem_span_pair] at hspan
      obtain ⟨a, b, rfl⟩ := hspan
      have hx1 : ⟪x, v₁⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
        laguerreFacet_subset_hyperplane S.Ω T w i j hx.1
      have hx2 : ⟪x, v₂⟫ = (1 / 2 : ℝ) * (‖T.z k‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w k :=
        laguerreFacet_subset_hyperplane S.Ω T w i k hx.2
      change ⟪a • v₁ + b • v₂, x - p₀⟫ = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (x - p₀) v₁, real_inner_comm (x - p₀) v₂,
        inner_sub_left, inner_sub_left, hx1, hp₀_j, hx2, hp₀_k]
      ring
    exact euclideanHausdorffMeasure_eq_zero_of_subset_affineSubspace hA_dim hK_comp hKA

/-- Helper: set integral over a finite union of measurable sets with pairwise `μ`-null
intersections equals the sum of set integrals. -/
lemma setIntegral_biUnion_finset_ae {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hdisj : Set.Pairwise (↑t) fun i j => μ (s i ∩ s j) = 0)
    {f : X → E} (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t' hat ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hdisj hf ⊢
    have hae_disj : AEDisjoint μ (s a) (⋃ i ∈ t', s i) := by
      change μ (s a ∩ ⋃ i ∈ t', s i) = 0
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff (Finset.countable_toSet t')).mpr fun i hi => ?_
      exact (hdisj.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1
    rw [setIntegral_union₀ hae_disj (Finset.measurableSet_biUnion t' hs.2).nullMeasurableSet
      hf.1 (integrableOn_finset_iUnion.mpr hf.2), Finset.sum_insert hat,
      ih hs.2 hdisj.1 hf.2]

/-- **Cell divergence identity (`sections/fourestimates.tex:131-136`):**
for any `F ∈ 𝓓(Opens.interior S.Ω, ℝ^d)` and any Laguerre cell `L^i(w)`,
`∫_{L^i} (∇ · F) dx = ∑_{j ≠ i} ∫_{F^{ij}} ⟪F, n^{ij}⟫ dH^{d-1}`. -/
lemma cell_divergence_eq_sum_facets {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (i : Fin T.n) (F : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d))) :
    ∫ x in laguerreCell S.Ω T w i, vecDiv F x ∂volume =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in laguerreFacet S.Ω T w i j, ⟪F x, facetNormal T i j⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  let Li := laguerreCell S.Ω T w i
  have hgg := ext_gauss_green_convex (isCompact_laguerreCell S T w i)
    (convex_laguerreCell S.convex_Ω T w i) (nonempty_interior_laguerreCell S T w hw i)
  have hfr_fin : μH (frontier Li) < ⊤ := hgg.1
  have huniq : ∀ᵐ x ∂μH.restrict (frontier Li), ∃! u, IsOutwardUnitNormal Li x u := hgg.2.1
  -- Build a unit outward normal field `ν` agreeing with `facetNormal T i j` on each `F^{ij}`
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
    if h : ∃ j ∈ Finset.univ.erase i, x ∈ laguerreFacet S.Ω T w i j then
      facetNormal T i h.choose
    else if h2 : ∃ u, IsOutwardUnitNormal Li x u then
      h2.choose
    else 0
  have hν_out : ∀ᵐ x ∂μH.restrict (frontier Li), IsOutwardUnitNormal Li x (ν x) := by
    filter_upwards [huniq] with x hx
    dsimp only [ν]
    by_cases h1 : ∃ j ∈ Finset.univ.erase i, x ∈ laguerreFacet S.Ω T w i j
    · simp only [h1, ↓reduceDIte]
      exact isOutwardUnitNormal_facetNormal S.Ω T w (Finset.mem_erase.mp h1.choose_spec.1).1.symm
        h1.choose_spec.2
    · simp only [h1, ↓reduceDIte]
      have h2 : ∃ u, IsOutwardUnitNormal Li x u := hx.exists
      simp only [h2, ↓reduceDIte]
      exact h2.choose_spec
  have hν_meas : AEStronglyMeasurable ν (μH.restrict (frontier Li)) := (hgg.2.2 ν hν_out).1
  have hdiv := (hgg.2.2 ν hν_out).2 F
    (F.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  rw [hdiv]
  let Ufac : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ j ∈ Finset.univ.erase i, laguerreFacet S.Ω T w i j
  have hUfac_sub : Ufac ⊆ frontier Li :=
    iUnion₂_subset fun j hj => laguerreFacet_subset_frontier S T w (Finset.mem_erase.mp hj).1.symm
  have hUfac_meas : MeasurableSet Ufac :=
    Finset.measurableSet_biUnion _ fun j _ =>
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet
  -- Outside `Ufac` on `frontier Li`, `x ∉ interior S.Ω`, so `F x = 0`
  have hzero_sdiff : ∀ x ∈ frontier Li \ Ufac, ⟪F x, ν x⟫ = 0 := by
    intro x ⟨hx_fr, hx_not⟩
    have hx_not_int : x ∉ interior S.Ω := fun hx_int =>
      hx_not (frontier_laguerreCell_inter_interior_subset_biUnion_facets S T w i ⟨hx_fr, hx_int⟩)
    have hF0 : F x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx_not_int (F.tsupport_subset h)
    rw [hF0, inner_zero_left]
  -- Integrability of `⟪F x, ν x⟫` on `frontier Li`
  obtain ⟨M, hM⟩ := F.contDiff.continuous.bounded_above_of_compact_support F.hasCompactSupport
  have hM_nn : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hint_fr : IntegrableOn (fun x => ⟪F x, ν x⟫) (frontier Li) μH := by
    have : Fact (μH (frontier Li) < ⊤) := ⟨hfr_fin⟩
    have hmeas : AEStronglyMeasurable (fun x => ⟪F x, ν x⟫) (μH.restrict (frontier Li)) :=
      continuous_inner.comp_aestronglyMeasurable
        (F.contDiff.continuous.aestronglyMeasurable.prodMk hν_meas)
    refine Integrable.mono' (integrable_const M) hmeas ?_
    filter_upwards [hν_out] with x hx
    rw [Real.norm_eq_abs]
    calc
      |⟪F x, ν x⟫| ≤ ‖F x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hx.1, mul_one]
      _ ≤ M := hM x
  have hsplit : ∫ x in frontier Li, ⟪F x, ν x⟫ ∂μH = ∫ x in Ufac, ⟪F x, ν x⟫ ∂μH := by
    rw [← integral_inter_add_sdiff hUfac_meas hint_fr, Set.inter_eq_right.mpr hUfac_sub]
    have h0 : ∫ x in frontier Li \ Ufac, ⟪F x, ν x⟫ ∂μH = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hzero_sdiff
    rw [h0, add_zero]
  rw [hsplit]
  have hdisj : Set.Pairwise (↑(Finset.univ.erase i) : Set (Fin T.n))
      fun j k => μH (laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) = 0 := by
    intro j hj k hk hjk
    exact facet_triple_inter_hausdorff_zero S T w hw
      (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp hk).1.symm hjk
  dsimp only [Ufac]
  rw [setIntegral_biUnion_finset_ae (s := fun j => laguerreFacet S.Ω T w i j) (Finset.univ.erase i)
    (fun j _ => ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet)
    hdisj
    (fun j hj => hint_fr.mono_set
      (laguerreFacet_subset_frontier S T w (Finset.mem_erase.mp hj).1.symm))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hbad_null : μH (⋃ k ∈ (Finset.univ.erase i).erase j,
      laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk =>
      facet_triple_inter_hausdorff_zero S T w hw hji.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        (Finset.mem_erase.mp hk).1.symm
  have hFij_meas : MeasurableSet (laguerreFacet S.Ω T w i j) :=
    ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet
  refine setIntegral_congr_ae hFij_meas ?_
  have hae_not_bad : ∀ᵐ x ∂μH, x ∉ ⋃ k ∈ (Finset.univ.erase i).erase j,
      laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k :=
    compl_mem_ae_iff.mpr (by simpa using hbad_null)
  filter_upwards [hae_not_bad] with x hx_nb hx_fac
  have h1 : ∃ k ∈ Finset.univ.erase i, x ∈ laguerreFacet S.Ω T w i k := ⟨j, hj, hx_fac⟩
  have hchoose_eq : h1.choose = j := by
    by_contra hne
    apply hx_nb
    exact mem_iUnion₂.mpr ⟨h1.choose, Finset.mem_erase.mpr ⟨hne, h1.choose_spec.1⟩,
      hx_fac, h1.choose_spec.2⟩
  dsimp only [ν]
  simp only [h1, ↓reduceDIte, hchoose_eq]

end LaguerreCellGeometry

section DiscreteBrenierPotential

lemma discreteBrenierPotential_convexOn_univ {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    ConvexOn ℝ Set.univ (discreteBrenierPotential T w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, discreteBrenierPotential]
  rw [Finset.sup'_le_iff]
  intro i _
  have hx : ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) :=
    Finset.le_sup' (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)
  have hy : ⟪y, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j => ⟪y, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) :=
    Finset.le_sup' (fun j => ⟪y, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hc : (a + b) * (-(1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) = -(1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i := by
    rw [hab, one_mul]
  nlinarith

lemma discreteBrenierPotential_convexOn_interior {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    ConvexOn ℝ (interior S.Ω) (discreteBrenierPotential T w) :=
  (discreteBrenierPotential_convexOn_univ T w).subset (subset_univ _) S.convex_Ω.interior

private lemma discreteBrenierPotential_continuous' {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    Continuous (discreteBrenierPotential T w) := by
  unfold discreteBrenierPotential
  have h := Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
    (f := fun (i : Fin T.n) (x : EuclideanSpace ℝ (Fin d)) =>
      ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)
    (fun i _ => by fun_prop)
  exact h

lemma discreteBrenierPotential_eq_on_cell {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ laguerreCell Ω T w i) :
    discreteBrenierPotential T w x = ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i := by
  rw [discreteBrenierPotential_eq_sub]
  have hc : discreteCTransform T w x = quadCost x (T.z i) - w i := by
    unfold discreteCTransform
    apply le_antisymm
    · exact Finset.inf'_le (fun j => quadCost x (T.z j) - w j) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]
      intro j _
      exact hx.2 j
  rw [hc, quadCost, norm_sub_sq_real]
  ring

/-- Shifting a Brenier potential by any additive constant preserves `IsBrenierPotential`. -/
lemma isBrenierPotential_sub_const {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ) (c : ℝ) :
    IsBrenierPotential S Y ν (fun x => φ x - c) := by
  obtain ⟨w, ⟨hw_cont, hw_max⟩, hφ_eq⟩ := hφ
  have hYne : Y.Nonempty := nonempty_of_isProbabilityMeasure_compl_eq_zero hν
  refine ⟨fun y => w y - c, ⟨hw_cont.sub continuousOn_const, fun w' hw' => ?_⟩, fun x => ?_⟩
  · have hc_shift : ∀ x, cTransform Y (fun y => w y - c) x = cTransform Y w x + c := by
      intro x
      unfold cTransform
      have heq : (fun y => quadCost x y - (w y - c)) '' Y =
          (fun r => r + c) '' ((fun y => quadCost x y - w y) '' Y) := by
        ext r; simp only [mem_image, exists_exists_and_eq_and]; constructor <;>
          rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by ring⟩
      have hcont_w : ContinuousOn (fun y => quadCost x y - w y) Y :=
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub
          hw_cont
      obtain ⟨y₀, hy₀, hmin⟩ := hY.exists_isMinOn hYne hcont_w
      have hmin1 : IsLeast ((fun y => quadCost x y - w y) '' Y) (quadCost x y₀ - w y₀) :=
        ⟨⟨y₀, hy₀, rfl⟩, fun _ ⟨y, hy, hEq⟩ => hEq ▸ hmin hy⟩
      have hmin2 : IsLeast ((fun y => quadCost x y - (w y - c)) '' Y)
          (quadCost x y₀ - w y₀ + c) :=
        ⟨⟨y₀, hy₀, by ring⟩, fun _ ⟨y, hy, hEq⟩ => by
          have hle : quadCost x y₀ - w y₀ ≤ quadCost x y - w y := hmin hy
          rw [← hEq]
          dsimp only
          linarith⟩
      rw [hmin1.csInf_eq, hmin2.csInf_eq]
    have hdual_eq : kantorovichDual S Y ν (fun y => w y - c) = kantorovichDual S Y ν w := by
      unfold kantorovichDual
      have h1 : ∫ x, cTransform Y (fun y => w y - c) x ∂S.μ =
          (∫ x, cTransform Y w x ∂S.μ) + c := by
        simp_rw [hc_shift]
        have hint : Integrable (cTransform Y w) S.μ := by
          have hcont : Continuous (cTransform Y w) := by
            have : cTransform Y w = fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Y w x :=
              funext fun x => by unfold brenierFromKantorovich; ring
            rw [this]
            obtain ⟨_, hK⟩ := brenierFromKantorovich_lipschitzWith hY hYne hw_cont
            exact (continuous_const.mul (continuous_norm.pow 2)).sub hK.continuous
          exact (S.memLp_μ_of_memLp_volume
            (MemLp.of_bound hcont.aestronglyMeasurable
              (sSup ((fun x => ‖cTransform Y w x‖) '' S.Ω))
              ((ae_restrict_mem S.measurableSet_Ω).mono fun x hx =>
                le_csSup (S.isCompact_Ω.image hcont.norm).bddAbove ⟨x, hx, rfl⟩))).integrable
            one_le_two
        rw [integral_add hint (integrable_const c), integral_const, probReal_univ, one_smul]
      have h2 : ∫ y, (w y - c) ∂ν = (∫ y, w y ∂ν) - c := by
        have hint_w : Integrable w ν := by
          have hmeas : AEStronglyMeasurable w ν := by
            have h1 : AEStronglyMeasurable w (ν.restrict Y) :=
              hw_cont.aestronglyMeasurable hY.measurableSet
            have hres : ν.restrict Y = ν := Measure.restrict_eq_self_of_ae_mem
              (mem_ae_iff.mpr hν)
            rwa [hres] at h1
          obtain ⟨y_max, _, hmax⟩ := hY.exists_isMaxOn hYne hw_cont.norm
          refine Integrable.mono' (integrable_const ‖w y_max‖) hmeas ?_
          filter_upwards [mem_ae_iff.mpr hν] with y hy
          exact hmax hy
        rw [integral_sub hint_w (integrable_const c), integral_const, probReal_univ, one_smul]
      rw [h1, h2]; ring
    rw [hdual_eq]
    exact hw_max w' hw'
  · dsimp only
    rw [hφ_eq x]
    unfold brenierFromKantorovich
    have hc_shift : cTransform Y (fun y => w y - c) x = cTransform Y w x + c := by
      unfold cTransform
      have hcont_w : ContinuousOn (fun y => quadCost x y - w y) Y :=
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub
          hw_cont
      obtain ⟨y₀, hy₀, hmin⟩ := hY.exists_isMinOn hYne hcont_w
      have hmin1 : IsLeast ((fun y => quadCost x y - w y) '' Y) (quadCost x y₀ - w y₀) :=
        ⟨⟨y₀, hy₀, rfl⟩, fun _ ⟨y, hy, hEq⟩ => hEq ▸ hmin hy⟩
      have hmin2 : IsLeast ((fun y => quadCost x y - (w y - c)) '' Y)
          (quadCost x y₀ - w y₀ + c) :=
        ⟨⟨y₀, hy₀, by ring⟩, fun _ ⟨y, hy, hEq⟩ => by
          have hle : quadCost x y₀ - w y₀ ≤ quadCost x y - w y := hmin hy
          rw [← hEq]
          dsimp only
          linarith⟩
      rw [hmin1.csInf_eq, hmin2.csInf_eq]
    rw [hc_shift]; ring

/-- Every balanced discrete Kantorovich potential `w` induces a continuous Kantorovich potential
`w_ext` on `Y` whose associated Brenier potential `φ_ext` agrees identically with
`discreteBrenierPotential T w` on `S.Ω` (pure Mathlib, zero external axioms). -/
lemma exists_isBrenierPotential_eq_on_discrete {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w) :
    ∃ φ_ext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsBrenierPotential S Y T.measure φ_ext ∧
      ∀ x ∈ S.Ω, φ_ext x = discreteBrenierPotential T w x := by
  -- Define `w_ext y = inf_{x ∈ S.Ω} (c(x, y) - w^c(x))`
  let w_ext : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    sInf ((fun x => quadCost x y - discreteCTransform T w x) '' S.Ω)
  have hdisc_cont : Continuous (discreteCTransform T w) := by
    have : discreteCTransform T w =
        fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - discreteBrenierPotential T w x :=
      funext fun x => by rw [discreteBrenierPotential_eq_sub]; ring
    rw [this]
    exact (continuous_const.mul (continuous_norm.pow 2)).sub
      (discreteBrenierPotential_continuous' T w)
  have hw_ext_isMin : ∀ y, ∃ x₀ ∈ S.Ω,
      IsMinOn (fun x => quadCost x y - discreteCTransform T w x) S.Ω x₀ ∧
      w_ext y = quadCost x₀ y - discreteCTransform T w x₀ := by
    intro y
    have hcont : ContinuousOn (fun x => quadCost x y - discreteCTransform T w x) S.Ω :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
        hdisc_cont).continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := S.isCompact_Ω.exists_isMinOn S.nonempty_Ω hcont
    have hleast : IsLeast ((fun x => quadCost x y - discreteCTransform T w x) '' S.Ω)
        (quadCost x₀ y - discreteCTransform T w x₀) :=
      ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨x, hx, hEq⟩ => hEq ▸ hmin hx⟩
    exact ⟨x₀, hx₀, hmin, hleast.csInf_eq⟩
  have hw_ext_le : ∀ x ∈ S.Ω, ∀ y, w_ext y ≤ quadCost x y - discreteCTransform T w x := by
    intro x hx y
    obtain ⟨x₀, _, hmin, heq⟩ := hw_ext_isMin y
    rw [heq]
    exact hmin hx
  have hw_ext_cont : ContinuousOn w_ext Y := by
    -- `w_ext` is Lipschitz on bounded `Y`
    obtain ⟨R₁, hR₁⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨R₂, hR₂⟩ := hY.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set M := max R₁ 0 + max R₂ 0
    have hM_nn : 0 ≤ M := by positivity
    have hlip : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, |w_ext y₁ - w_ext y₂| ≤ M * ‖y₁ - y₂‖ := by
      have hstep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, w_ext y₁ - w_ext y₂ ≤ M * ‖y₁ - y₂‖ := by
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨x₂, hx₂, _, heq₂⟩ := hw_ext_isMin y₂
        have h1 := hw_ext_le x₂ hx₂ y₁
        have hdiff : quadCost x₂ y₁ - quadCost x₂ y₂ =
            (1 / 2 : ℝ) * ⟪(x₂ - y₁) + (x₂ - y₂), y₂ - y₁⟫ := by
          unfold quadCost
          rw [norm_sub_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left, inner_sub_left,
            inner_sub_right, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            real_inner_comm y₂ y₁]
          ring
        have hbound : (1 / 2 : ℝ) * ⟪(x₂ - y₁) + (x₂ - y₂), y₂ - y₁⟫ ≤ M * ‖y₁ - y₂‖ := by
          have hcs := abs_real_inner_le_norm ((x₂ - y₁) + (x₂ - y₂)) (y₂ - y₁)
          have hle_abs := le_abs_self ⟪(x₂ - y₁) + (x₂ - y₂), y₂ - y₁⟫
          have hx₂_n : ‖x₂‖ ≤ max R₁ 0 :=
            (mem_closedBall_zero_iff.mp (hR₁ hx₂)).trans (le_max_left R₁ 0)
          have hy₁_n : ‖y₁‖ ≤ max R₂ 0 :=
            (mem_closedBall_zero_iff.mp (hR₂ hy₁)).trans (le_max_left R₂ 0)
          have hy₂_n : ‖y₂‖ ≤ max R₂ 0 :=
            (mem_closedBall_zero_iff.mp (hR₂ hy₂)).trans (le_max_left R₂ 0)
          have hsum_n : ‖(x₂ - y₁) + (x₂ - y₂)‖ ≤ 2 * M := by
            calc
              ‖(x₂ - y₁) + (x₂ - y₂)‖ ≤ ‖x₂ - y₁‖ + ‖x₂ - y₂‖ := norm_add_le _ _
              _ ≤ (‖x₂‖ + ‖y₁‖) + (‖x₂‖ + ‖y₂‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
              _ ≤ 2 * M := by dsimp [M]; linarith
          rw [norm_sub_rev y₂ y₁] at hcs
          have := hle_abs.trans (hcs.trans (mul_le_mul_of_nonneg_right hsum_n (norm_nonneg _)))
          linarith
        linarith
      intro y₁ hy₁ y₂ hy₂
      rw [abs_le]
      have h2 := hstep y₂ hy₂ y₁ hy₁
      rw [norm_sub_rev] at h2
      exact ⟨by linarith, hstep y₁ hy₁ y₂ hy₂⟩
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M)
      fun y₁ hy₁ y₂ hy₂ => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM_nn]
    exact hlip y₁ hy₁ y₂ hy₂
  have hw_ext_zi : ∀ i : Fin T.n, w_ext (T.z i) = w i := by
    intro i
    apply le_antisymm
    · obtain ⟨x_i, hx_i⟩ := nonempty_interior_laguerreCell S T w hw i
      have hcell : x_i ∈ laguerreCell S.Ω T w i := interior_subset hx_i
      have hle := hw_ext_le x_i hcell.1 (T.z i)
      have hc : discreteCTransform T w x_i = quadCost x_i (T.z i) - w i := by
        unfold discreteCTransform
        exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_inf' _ _ fun j _ => hcell.2 j)
      linarith
    · obtain ⟨x₀, hx₀, _, heq⟩ := hw_ext_isMin (T.z i)
      rw [heq]
      have hle : discreteCTransform T w x₀ ≤ quadCost x₀ (T.z i) - w i :=
        Finset.inf'_le (fun j => quadCost x₀ (T.z j) - w j) (Finset.mem_univ i)
      linarith
  have hcTransform_eq : ∀ x ∈ S.Ω, cTransform Y w_ext x = discreteCTransform T w x := by
    intro x hx
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
        (fun j => quadCost x (T.z j) - w j) Finset.univ_nonempty
      have hdisc_eq : discreteCTransform T w x = quadCost x (T.z i) - w i := by
        unfold discreteCTransform
        exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_inf' _ _ fun j _ => hi j (Finset.mem_univ j))
      have hbdd : BddBelow ((fun y => quadCost x y - w_ext y) '' Y) :=
        ⟨discreteCTransform T w x, by rintro _ ⟨y, _, rfl⟩; linarith [hw_ext_le x hx y]⟩
      rw [hdisc_eq, ← hw_ext_zi i]
      exact csInf_le hbdd ⟨T.z i, T.z_mem i, rfl⟩
    · have hYne : Y.Nonempty := ⟨T.z ⟨0, NeZero.pos T.n⟩, T.z_mem _⟩
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      linarith [hw_ext_le x hx y]
  have hint_measure : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ y, f y ∂T.measure = ∑ i : Fin T.n, T.m i * f (T.z i) := by
    intro f
    unfold DiscreteTarget.measure
    rw [integral_finsetSum_measure fun i _ =>
      (integrable_dirac (by simp : ‖f (T.z i)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (T.m_pos i).le, integral_dirac, smul_eq_mul]
  have hYne : Y.Nonempty := ⟨T.z ⟨0, NeZero.pos T.n⟩, T.z_mem _⟩
  have hkont_cT_int : ∀ w' : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn w' Y →
      Integrable (cTransform Y w') S.μ := by
    intro w' hw'
    have hcont : Continuous (cTransform Y w') := by
      have : cTransform Y w' = fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Y w' x :=
        funext fun x => by unfold brenierFromKantorovich; ring
      rw [this]
      obtain ⟨_, hK⟩ := brenierFromKantorovich_lipschitzWith hY hYne hw'
      exact (continuous_const.mul (continuous_norm.pow 2)).sub hK.continuous
    refine (S.memLp_μ_of_memLp_volume (MemLp.of_bound hcont.aestronglyMeasurable
      (sSup ((fun x => ‖cTransform Y w' x‖) '' S.Ω))
      ((ae_restrict_mem S.measurableSet_Ω).mono fun x hx =>
        le_csSup (S.isCompact_Ω.image hcont.norm).bddAbove ⟨x, hx, rfl⟩))).integrable one_le_two
  have hint_cells : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Integrable f S.μ →
      ∫ x, f x ∂S.μ = ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i, f x ∂S.μ := by
    intro f hf
    have hΩ_ae : ∀ᵐ x ∂S.μ, x ∈ S.Ω := by
      rw [ae_iff, SourceData.μ]
      change ((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) S.Ωᶜ = 0
      rw [withDensity_apply _ S.measurableSet_Ω.compl,
        Measure.restrict_restrict S.measurableSet_Ω.compl,
        Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    rw [integral_eq_setIntegral hΩ_ae]
    conv_lhs => rw [← iUnion_laguerreCell S.Ω T w]
    have hbi : (⋃ i : Fin T.n, laguerreCell S.Ω T w i) =
        ⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i := by simp
    rw [hbi]
    exact setIntegral_biUnion_finset_ae Finset.univ
      (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)
      (fun i _ j _ hij => μ_laguerreFacet_eq_zero S T w hij)
      (fun i _ => hf.integrableOn)
  refine ⟨brenierFromKantorovich Y w_ext, ⟨w_ext, ⟨hw_ext_cont, fun w' hw' => ?_⟩, fun _ => rfl⟩,
    fun x hx => ?_⟩
  · unfold kantorovichDual
    rw [hint_measure w', hint_measure w_ext, hint_cells (cTransform Y w') (hkont_cT_int w' hw'),
      hint_cells (cTransform Y w_ext) (hkont_cT_int w_ext hw_ext_cont)]
    -- Direct cell-by-cell bound
    have hcell_le : ∀ i : Fin T.n,
        (∫ x in laguerreCell S.Ω T w i, cTransform Y w' x ∂S.μ) + T.m i * w' (T.z i) ≤
        (∫ x in laguerreCell S.Ω T w i, cTransform Y w_ext x ∂S.μ) + T.m i * w_ext (T.z i) := by
      intro i
      have hconst' : T.m i * w' (T.z i) = ∫ _ in laguerreCell S.Ω T w i, w' (T.z i) ∂S.μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hw i,
          ENNReal.toReal_ofReal (T.m_pos i).le]
      have hconst_ext : T.m i * w_ext (T.z i) =
          ∫ _ in laguerreCell S.Ω T w i, w_ext (T.z i) ∂S.μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hw i,
          ENNReal.toReal_ofReal (T.m_pos i).le]
      rw [hconst', hconst_ext,
        ← integral_add (hkont_cT_int w' hw').integrableOn (integrable_const _),
        ← integral_add (hkont_cT_int w_ext hw_ext_cont).integrableOn (integrable_const _)]
      refine setIntegral_mono_on
        ((hkont_cT_int w' hw').integrableOn.add (integrable_const _))
        ((hkont_cT_int w_ext hw_ext_cont).integrableOn.add (integrable_const _))
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet fun x hxi => ?_
      have hbdd' : BddBelow ((fun y => quadCost x y - w' y) '' Y) := by
        have hc : ContinuousOn (fun y => quadCost x y - w' y) Y :=
          (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub
            hw'
        obtain ⟨y₀, _, hmin⟩ := hY.exists_isMinOn hYne hc
        exact ⟨quadCost x y₀ - w' y₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
      have hle' : cTransform Y w' x ≤ quadCost x (T.z i) - w' (T.z i) :=
        csInf_le hbdd' ⟨T.z i, T.z_mem i, rfl⟩
      have heq_ext : cTransform Y w_ext x = quadCost x (T.z i) - w i := by
        rw [hcTransform_eq x hxi.1]
        unfold discreteCTransform
        exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_inf' _ _ fun j _ => hxi.2 j)
      rw [heq_ext, hw_ext_zi i]
      linarith
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hcell_le i
  · unfold brenierFromKantorovich
    rw [hcTransform_eq x hx, discreteBrenierPotential_eq_sub]

end DiscreteBrenierPotential

section FacetHessianFormula

/-- Helper: `vecDiv (fun y => g y • v) x = fderiv ℝ g x v` for a `C¹` scalar function `g` and
constant vector `v`. -/
lemma vecDiv_smul_const {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (v x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y => g y • v) x = fderiv ℝ g x v := by
  rw [vecDiv_smul hg contDiff_const, show vecDiv (fun _ => v) x = 0 by
      simp [vecDiv, fderiv_const_apply], mul_zero, add_zero, inner_gradient_left]

/-- Helper: `∫ x, secondDirDeriv χ v x ∂volume = 0` for every test function `χ ∈ 𝓓(U, ℝ)`. -/
lemma integral_secondDirDeriv_eq_zero {d : ℕ} [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (χ : 𝓓(U, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, secondDirDeriv χ v x ∂volume = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => fderiv ℝ χ y v
  have hg_diff : ContDiff ℝ 1 g := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (χ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right (by norm_num)
    exact hfd.clm_apply contDiff_const
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
      by_contra hnot
      exact hx (by simp [g, fderiv_eq_zero_of_notMem_tsupport hnot])
  have hF_diff : ContDiff ℝ 1 (fun y => g y • v) := hg_diff.smul contDiff_const
  have hF_supp : HasCompactSupport (fun y => g y • v) := hg_supp.smul_right
  have heq : (fun x => secondDirDeriv χ v x) = fun x => vecDiv (fun y => g y • v) x :=
    funext fun x => (vecDiv_smul_const hg_diff v x).symm
  rw [heq]
  exact integral_vecDiv_eq_zero_of_hasCompactSupport hF_diff hF_supp

/-- Explicit facet-supported distributional second-derivative measure for `φ_N` in direction `v`
(`sections/setting.tex:205`, eq. `eq:discrete-hessian`). -/
noncomputable def discreteFacetSecondDerivMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (v : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
    ENNReal.ofReal ((1 / 2 : ℝ) * ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2) •
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (laguerreFacet S.Ω T w i j ∩ interior S.Ω))

/-- **Distributional facet formula (`eq:discrete-hessian`, `sections/setting.tex:205`):**
for every `χ ∈ 𝓓(Opens.interior S.Ω, ℝ)` and direction `v`,
`∫ φ_N ∂_{vv} χ dx = (1/2) ∑_i ∑_{j ≠ i} ‖z^j - z^i‖ ⟪v, n^{ij}⟫² ∫_{F^{ij}} χ dH^{d-1}`. -/
lemma discreteBrenierPotential_distSecondDeriv {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior S.Ω, ℝ)) :
    ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, χ x
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => fderiv ℝ χ y v
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      χ.contDiff.fderiv_right (by simp)
    exact hfd.clm_apply contDiff_const
  have hg_tsupp : tsupport g ⊆ tsupport (χ : _ → ℝ) :=
    closure_minimal (fun x hx => by
      by_contra hnot
      exact hx (by simp [g, fderiv_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport _)
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx =>
      hg_tsupp (subset_tsupport g hx)
  let α : Fin T.n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x =>
    ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i
  have hα_smooth : ∀ i, ContDiff ℝ ∞ (α i) := fun i => by
    unfold α
    exact ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const).add contDiff_const
  have hα_grad : ∀ i x, gradient (α i) x = T.z i := by
    intro i x
    have hfd : HasFDerivAt (α i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T.z i)) x := by
      have hα_eq : α i = fun y =>
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T.z i)) y -
            (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i :=
        funext fun y => by
          simp only [α, InnerProductSpace.toDual_apply_apply, real_inner_comm y (T.z i)]
      rw [hα_eq]
      exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T.z i)).hasFDerivAt).sub_const
        ((1 / 2 : ℝ) * ‖T.z i‖ ^ 2)).add_const (w i)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  -- First, integrate `vecDiv (χ • v) = g` on each cell `L_i`
  let Gfun : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun y => χ y • v
      contDiff' := χ.contDiff.smul contDiff_const
      hasCompactSupport' := χ.hasCompactSupport.smul_right
      tsupport_subset' := (tsupport_smul_subset_left (χ : _ → ℝ) _).trans χ.tsupport_subset }
  have hG_div : ∀ x, vecDiv Gfun x = g x := fun x =>
    vecDiv_smul_const (χ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) v x
  have hcell_g : ∀ i : Fin T.n,
      ∫ x in laguerreCell S.Ω T w i, g x ∂volume =
        ∑ j ∈ Finset.univ.erase i,
          ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
    intro i
    have h := cell_divergence_eq_sum_facets S T w hw i Gfun
    simp_rw [hG_div] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∫ x in laguerreFacet S.Ω T w i j, ⟪χ x • v, facetNormal T i j⟫ ∂μH = _
    simp_rw [real_inner_smul_left, mul_comm (χ _) ⟪v, facetNormal T i j⟫]
    exact integral_const_mul _ _
  -- Second, integrate `vecDiv ((α i * g) • v)` on each cell `L_i`
  have hcell_phi : ∀ i : Fin T.n,
      ∫ x in laguerreCell S.Ω T w i,
          discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
        (∑ j ∈ Finset.univ.erase i,
          ∫ x in laguerreFacet S.Ω T w i j,
            discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH) -
        ⟪T.z i, v⟫ * ∫ x in laguerreCell S.Ω T w i, g x ∂volume := by
    intro i
    let Fi : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun y => α i y • (g y • v)
        contDiff' := (hα_smooth i).smul (hg_smooth.smul contDiff_const)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx => by
          by_contra hnot
          have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by simp [h0])
        tsupport_subset' :=
          (closure_minimal (fun x hx => by
            apply subset_tsupport g
            intro h0
            exact hx (by simp [h0])) (isClosed_tsupport g)).trans
            (hg_tsupp.trans χ.tsupport_subset) }
    have hFi_div : ∀ x, vecDiv Fi x = ⟪T.z i, v⟫ * g x + α i x * secondDirDeriv χ v x := by
      intro x
      change vecDiv (fun y => α i y • (g y • v)) x = _
      have hα1 : ContDiff ℝ 1 (α i) :=
        (hα_smooth i).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hg1 : ContDiff ℝ 1 g :=
        hg_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hg1v : ContDiff ℝ 1 (fun y => g y • v) := hg1.smul contDiff_const
      rw [vecDiv_smul hα1 hg1v x,
        hα_grad i x, real_inner_smul_right, vecDiv_smul_const hg1 v x]
      change g x * ⟪T.z i, v⟫ + α i x * secondDirDeriv χ v x = _
      ring
    have hdiv := cell_divergence_eq_sum_facets S T w hw i Fi
    simp_rw [hFi_div] at hdiv
    have hint1 : IntegrableOn (fun x => ⟪T.z i, v⟫ * g x) (laguerreCell S.Ω T w i) volume :=
      (hg_smooth.continuous.const_mul ⟪T.z i, v⟫).continuousOn.integrableOn_compact
        (isCompact_laguerreCell S T w i)
    have hsd_cont : Continuous (fun x => secondDirDeriv χ v x) := by
      have hfd : Continuous (fderiv ℝ g) :=
        (hg_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv
          one_ne_zero
      exact hfd.clm_apply continuous_const
    have hint2 : IntegrableOn (fun x => α i x * secondDirDeriv χ v x)
        (laguerreCell S.Ω T w i) volume :=
      ((hα_smooth i).continuous.mul hsd_cont).continuousOn.integrableOn_compact
        (isCompact_laguerreCell S T w i)
    rw [integral_add hint1 hint2, integral_const_mul] at hdiv
    have hcongr_vol : ∫ x in laguerreCell S.Ω T w i,
        discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
        ∫ x in laguerreCell S.Ω T w i, α i x * secondDirDeriv χ v x ∂volume :=
      setIntegral_congr_fun (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        fun x hx => by rw [discreteBrenierPotential_eq_on_cell S.Ω T w i hx]
    have hcongr_fac : ∀ j ∈ Finset.univ.erase i,
        ∫ x in laguerreFacet S.Ω T w i j, ⟪Fi x, facetNormal T i j⟫ ∂μH =
        ∫ x in laguerreFacet S.Ω T w i j,
          discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH := by
      intro j _
      refine setIntegral_congr_fun
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
          (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet fun x hx => ?_
      change ⟪α i x • (g x • v), facetNormal T i j⟫ = _
      dsimp only [α]
      rw [real_inner_smul_left, real_inner_smul_left,
        ← discreteBrenierPotential_eq_on_cell S.Ω T w i hx.1]
      ring
    rw [hcongr_vol]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, ∫ x in laguerreFacet S.Ω T w i j,
        ⟪Fi x, facetNormal T i j⟫ ∂μH =
      ∑ j ∈ Finset.univ.erase i, ∫ x in laguerreFacet S.Ω T w i j,
        discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH :=
      Finset.sum_congr rfl hcongr_fac
    rw [hsum_eq] at hdiv
    linarith
  -- Sum over all cells `i : Fin T.n`
  have hsd_cont : Continuous (fun x => secondDirDeriv χ v x) := by
    have hfd : Continuous (fderiv ℝ g) :=
      (hg_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv
        one_ne_zero
    exact hfd.clm_apply continuous_const
  have hvol_split : ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
      ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
        discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume := by
    have hcompl : ∀ x, x ∉ S.Ω → discreteBrenierPotential T w x * secondDirDeriv χ v x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport g := fun h => hx (interior_subset (χ.tsupport_subset (hg_tsupp h)))
      have h0 : secondDirDeriv χ v x = 0 := by
        change (fderiv ℝ g x) v = 0
        rw [fderiv_eq_zero_of_notMem_tsupport hnot]
        simp
      rw [h0, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hΩ_eq : S.Ω = ⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i := by
      simpa using (iUnion_laguerreCell S.Ω T w).symm
    rw [show (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict S.Ω =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i) from
      congrArg volume.restrict hΩ_eq]
    exact setIntegral_biUnion_finset_ae Finset.univ
      (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)
      (fun i _ j _ hij =>
        measure_mono_null (laguerreFacet_subset_hyperplane S.Ω T w i j)
          (volume_laguerreHyperplane_eq_zero T w hij))
      (fun i _ =>
        ((discreteBrenierPotential_continuous' T w).mul hsd_cont).continuousOn.integrableOn_compact
          (isCompact_laguerreCell S T w i))
  rw [hvol_split]
  simp_rw [hcell_phi, Finset.sum_sub_distrib]
  -- The first double sum cancels by antisymmetry `n^{ji} = -n^{ij}`
  have hcancel : ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      ∫ x in laguerreFacet S.Ω T w i j,
        discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH = 0 := by
    let term : Fin T.n → Fin T.n → ℝ := fun i j =>
      if i = j then 0
      else ∫ x in laguerreFacet S.Ω T w i j,
        discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH
    have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i,
        ∫ x in laguerreFacet S.Ω T w i j,
          discreteBrenierPotential T w x * g x * ⟪v, facetNormal T i j⟫ ∂μH =
        ∑ j : Fin T.n, term i j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [term, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hij]
    simp_rw [h1]
    have hanti : ∀ i j, term j i = -term i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [term]
      · have hji : j ≠ i := Ne.symm hij
        simp only [term, hij, hji, ↓reduceIte, laguerreFacet, Set.inter_comm]
        rw [facetNormal_symm T i j]
        simp [inner_neg_right, mul_neg, integral_neg]
    have hswap : ∑ i : Fin T.n, ∑ j : Fin T.n, term i j =
        -(∑ i : Fin T.n, ∑ j : Fin T.n, term i j) := by
      calc
        ∑ i : Fin T.n, ∑ j : Fin T.n, term i j
          = ∑ j : Fin T.n, ∑ i : Fin T.n, term i j := Finset.sum_comm
        _ = ∑ j : Fin T.n, ∑ i : Fin T.n, -term j i := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            linarith [hanti j i]
        _ = -(∑ j : Fin T.n, ∑ i : Fin T.n, term j i) := by
            simp [Finset.sum_neg_distrib]
    linarith
  rw [hcancel, zero_sub]
  -- Symmetrize the second double sum using `hcell_g`
  simp_rw [hcell_g, Finset.mul_sum]
  let S2 : Fin T.n → Fin T.n → ℝ := fun i j =>
    if i = j then 0
    else ⟪T.z i, v⟫ * (⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH)
  have hS2_eq : ∀ i, ∑ j ∈ Finset.univ.erase i,
      ⟪T.z i, v⟫ * (⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH) =
      ∑ j : Fin T.n, S2 i j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [S2, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hij]
  simp_rw [hS2_eq]
  have hsymm : -(∑ i : Fin T.n, ∑ j : Fin T.n, S2 i j) =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n, (-S2 i j - S2 j i) := by
    have hcomm : ∑ i : Fin T.n, ∑ j : Fin T.n, S2 j i =
        ∑ i : Fin T.n, ∑ j : Fin T.n, S2 i j := Finset.sum_comm
    have hcomb : ∑ i : Fin T.n, ∑ j : Fin T.n, (-S2 i j - S2 j i) =
        -(∑ i : Fin T.n, ∑ j : Fin T.n, S2 i j) - ∑ i : Fin T.n, ∑ j : Fin T.n, S2 j i := by
      simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hcomb, hcomm]; ring
  rw [hsymm]
  simp_rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [S2, ↓reduceIte, neg_zero, sub_self, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hji : j ≠ i := Ne.symm hij
  simp only [hij, hji, ↓reduceIte, laguerreFacet, Set.inter_comm (laguerreCell S.Ω T w j)]
  rw [facetNormal_symm T i j, inner_neg_right, neg_mul]
  have hdiff : ⟪T.z j, v⟫ - ⟪T.z i, v⟫ = ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ := by
    rw [← inner_sub_left, facetNormal, real_inner_smul_right, real_inner_comm (T.z j - T.z i) v]
    have hne : ‖T.z j - T.z i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm)))
    field_simp [hne]
  have hcalc : -(⟪T.z i, v⟫ * (⟪v, facetNormal T i j⟫ *
        ∫ x in laguerreCell S.Ω T w i ∩ laguerreCell S.Ω T w j, χ x ∂μH)) -
      ⟪T.z j, v⟫ * -(⟪v, facetNormal T i j⟫ *
        ∫ x in laguerreCell S.Ω T w i ∩ laguerreCell S.Ω T w j, χ x ∂μH) =
      (⟪T.z j, v⟫ - ⟪T.z i, v⟫) * ⟪v, facetNormal T i j⟫ *
        ∫ x in laguerreCell S.Ω T w i ∩ laguerreCell S.Ω T w j, χ x ∂μH := by ring
  rw [hcalc, hdiff]
  ring

/-- Helper: evaluating a finite sum of measures on a set. -/
private lemma measure_finsetSum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (t : Set X) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Identification of the distributional second-derivative measure `D²_{vv} φ_N` with the explicit
facet-supported measure `discreteFacetSecondDerivMeasure S T w v`. -/
lemma distSecondDerivMeasure_discrete {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (v : EuclideanSpace ℝ (Fin d)) :
    distSecondDerivMeasure (Opens.interior S.Ω) (discreteBrenierPotential T w)
        (discreteBrenierPotential_convexOn_interior S T w) v =
      discreteFacetSecondDerivMeasure S T w v := by
  symm
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  have hfac_fin : ∀ (i : Fin T.n) (j : Fin T.n), i ≠ j →
      μH (laguerreFacet S.Ω T w i j ∩ interior S.Ω) < ⊤ := by
    intro i j hij
    have hfr := (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
      (convex_laguerreCell S.convex_Ω T w i) (nonempty_interior_laguerreCell S T w hw i)).1
    exact lt_of_le_of_lt
      (measure_mono (inter_subset_left.trans (laguerreFacet_subset_frontier S T w hij))) hfr
  refine distSecondDerivMeasure_unique (Opens.interior S.Ω) (discreteBrenierPotential T w)
    (discreteBrenierPotential_convexOn_interior S T w) v
    (discreteFacetSecondDerivMeasure S T w v) ?_ ?_ ?_
  · unfold discreteFacetSecondDerivMeasure
    rw [measure_finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [measure_finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Opens.coe_interior]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply isOpen_interior.measurableSet.compl,
      show (interior S.Ω)ᶜ ∩ (laguerreFacet S.Ω T w i j ∩ interior S.Ω) = ∅ by
        ext x; simp; tauto,
      measure_empty, mul_zero]
  · intro K _ _
    unfold discreteFacetSecondDerivMeasure
    rw [measure_finsetSum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    rw [measure_finsetSum_apply]
    refine ENNReal.sum_lt_top.mpr fun j hj => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact lt_of_le_of_lt
      ((measure_mono (Set.subset_univ K)).trans_eq (Measure.restrict_apply_univ _))
      (hfac_fin i j (Finset.mem_erase.mp hj).1.symm)
  · intro χ
    unfold discreteFacetSecondDerivMeasure
    have hterm_int : ∀ i : Fin T.n, ∀ j ∈ Finset.univ.erase i,
        Integrable (χ : EuclideanSpace ℝ (Fin d) → ℝ)
          (ENNReal.ofReal ((1 / 2 : ℝ) * ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2) •
            μH.restrict (laguerreFacet S.Ω T w i j ∩ interior S.Ω)) := by
      intro i j hj
      have : Fact (μH (laguerreFacet S.Ω T w i j ∩ interior S.Ω) < ⊤) :=
        ⟨hfac_fin i j (Finset.mem_erase.mp hj).1.symm⟩
      obtain ⟨M, hM⟩ := χ.contDiff.continuous.bounded_above_of_compact_support χ.hasCompactSupport
      have h1 : Integrable (χ : _ → ℝ) (μH.restrict (laguerreFacet S.Ω T w i j ∩ interior S.Ω)) :=
        Integrable.mono' (integrable_const M) χ.contDiff.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => hM x)
      exact h1.smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.mpr (hterm_int i)]
    simp_rw [integral_finsetSum_measure (hterm_int _), integral_smul_measure]
    rw [discreteBrenierPotential_distSecondDeriv S T w hw v χ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 := by positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hset_eq : ∫ x in laguerreFacet S.Ω T w i j ∩ interior S.Ω, χ x ∂μH =
        ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
      have hfin : μH (laguerreFacet S.Ω T w i j) < ⊤ :=
        lt_of_le_of_lt (measure_mono (laguerreFacet_subset_frontier S T w
          (Finset.mem_erase.mp hj).1.symm))
          (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
            (convex_laguerreCell S.convex_Ω T w i)
            (nonempty_interior_laguerreCell S T w hw i)).1
      have : Fact (μH (laguerreFacet S.Ω T w i j) < ⊤) := ⟨hfin⟩
      obtain ⟨M, hM⟩ := χ.contDiff.continuous.bounded_above_of_compact_support χ.hasCompactSupport
      have hint : IntegrableOn (χ : _ → ℝ) (laguerreFacet S.Ω T w i j) μH :=
        Integrable.mono' (integrable_const M) χ.contDiff.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => hM x)
      rw [← integral_inter_add_sdiff (isOpen_interior (s := S.Ω)).measurableSet hint]
      have h0 : ∫ x in laguerreFacet S.Ω T w i j \ interior S.Ω, χ x ∂μH = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx.2 (χ.tsupport_subset h)
      rw [h0, add_zero]
    rw [hset_eq]
    ring

/-- Explicit facet integration formula for `distHessianPairing` applied to any continuous
compactly supported matrix field `A` with `tsupport A ⊆ interior S.Ω`
(`sections/fourestimates.tex:139-142`, `sections/setting.tex:205`). -/
theorem distHessianPairing_discrete {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (hw : IsDiscreteKantorovichPotential S T w)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    (hA_sub : tsupport A ⊆ interior S.Ω) :
    distHessianPairing (Opens.interior S.Ω) (discreteBrenierPotential T w)
        (discreteBrenierPotential_convexOn_interior S T w) A =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ *
          ∫ x in laguerreFacet S.Ω T w i j,
            ⟪facetNormal T i j, Matrix.toEuclideanLin (A x) (facetNormal T i j)⟫
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  have hfac_fin : ∀ (i : Fin T.n) (j : Fin T.n), i ≠ j →
      μH (laguerreFacet S.Ω T w i j) < ⊤ := fun i j hij =>
    lt_of_le_of_lt (measure_mono (laguerreFacet_subset_frontier S T w hij))
      (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
        (convex_laguerreCell S.convex_Ω T w i) (nonempty_interior_laguerreCell S T w hw i)).1
  have hA_ent_int : ∀ (i : Fin T.n) (j : Fin T.n), i ≠ j → ∀ (a b : Fin d),
      IntegrableOn (fun x => A x a b) (laguerreFacet S.Ω T w i j) μH := by
    intro i j hij a b
    have : Fact (μH (laguerreFacet S.Ω T w i j) < ⊤) := ⟨hfac_fin i j hij⟩
    have hcont : Continuous (fun x => A x a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hA_cont)
    have hsupp : HasCompactSupport (fun x => A x a b) :=
      HasCompactSupport.of_support_subset_isCompact hA_supp fun x hx => by
        by_contra hnot
        have h0 : A x = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hx (by simp [h0])
    obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
    exact Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable
      (ae_of_all _ fun x => hM x)
  have hint_eval : ∀ (v : EuclideanSpace ℝ (Fin d)) (a b : Fin d),
      ∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) (discreteBrenierPotential T w)
        (discreteBrenierPotential_convexOn_interior S T w) v) =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH := by
    intro v a b
    rw [distSecondDerivMeasure_discrete S T w hw v]
    unfold discreteFacetSecondDerivMeasure
    have hterm : ∀ i : Fin T.n, ∀ j ∈ Finset.univ.erase i,
        Integrable (fun x => A x a b)
          (ENNReal.ofReal ((1 / 2 : ℝ) * ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2) •
            μH.restrict (laguerreFacet S.Ω T w i j ∩ interior S.Ω)) := by
      intro i j hj
      exact ((hA_ent_int i j (Finset.mem_erase.mp hj).1.symm a b).mono_set
        inter_subset_left).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.mpr (hterm i)]
    simp_rw [integral_finsetSum_measure (hterm _), integral_smul_measure]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 := by positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hset_eq : ∫ x in laguerreFacet S.Ω T w i j ∩ interior S.Ω, A x a b ∂μH =
        ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH := by
      rw [← integral_inter_add_sdiff (isOpen_interior (s := S.Ω)).measurableSet
        (hA_ent_int i j (Finset.mem_erase.mp hj).1.symm a b)]
      have h0 : ∫ x in laguerreFacet S.Ω T w i j \ interior S.Ω, A x a b ∂μH = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
          have hA0 : A x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx.2 (hA_sub h)
          simp [hA0]
      rw [h0, add_zero]
    rw [hset_eq]
    ring
  unfold distHessianPairing
  simp_rw [hint_eval]
  -- Pull `(1 / 4) * (1 / 2)` and swap `∑ a, ∑ b` inside `∑ i, ∑ j ≠ i`
  have hpol : ∀ (i : Fin T.n) (j : Fin T.n), i ≠ j →
      (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (‖T.z j - T.z i‖ * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            facetNormal T i j⟫ ^ 2 * ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
         ‖T.z j - T.z i‖ * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            facetNormal T i j⟫ ^ 2 * ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
      ‖T.z j - T.z i‖ * ∫ x in laguerreFacet S.Ω T w i j,
        ⟪facetNormal T i j, Matrix.toEuclideanLin (A x) (facetNormal T i j)⟫ ∂μH := by
    intro i j hij
    set u := facetNormal T i j
    have hpol_pt : ∀ x,
        ∑ a : Fin d, ∑ b : Fin d, (u.ofLp a * u.ofLp b) * A x a b =
          ⟪u, Matrix.toEuclideanLin (A x) u⟫ := by
      intro x
      rw [PiLp.inner_apply]
      have htoEuc : ∀ a : Fin d,
          (Matrix.toEuclideanLin (A x) u).ofLp a = ∑ b : Fin d, A x a b * u.ofLp b := by
        intro a
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      simp_rw [RCLike.inner_apply, conj_trivial, htoEuc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hterm_eq : ∀ a b : Fin d,
        (1 / 4 : ℝ) *
          (‖T.z j - T.z i‖ * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            u⟫ ^ 2 * ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
          ‖T.z j - T.z i‖ * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            u⟫ ^ 2 * ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
        ‖T.z j - T.z i‖ *
          ∫ x in laguerreFacet S.Ω T w i j, (u.ofLp a * u.ofLp b) * A x a b ∂μH := by
      intro a b
      rw [inner_add_left, inner_sub_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left, integral_const_mul]
      simp only [one_mul, starRingEnd_apply, star_trivial]
      ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm_eq, ← Finset.mul_sum]
    congr 1
    have hinner_sum : ∀ a : Fin d,
        ∑ b : Fin d, ∫ x in laguerreFacet S.Ω T w i j, (u.ofLp a * u.ofLp b) * A x a b ∂μH =
        ∫ x in laguerreFacet S.Ω T w i j, ∑ b : Fin d, (u.ofLp a * u.ofLp b) * A x a b ∂μH :=
      fun a => (integral_finsetSum Finset.univ fun b _ => (hA_ent_int i j hij a b).const_mul _).symm
    simp_rw [hinner_sum]
    rw [← integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => (hA_ent_int i j hij a b).const_mul _]
    exact setIntegral_congr_fun
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)).measurableSet fun x _ => hpol_pt x
  -- Swap sums `(a, b)` and `(i, j)`
  have hswap :
      (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        ((1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
            ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
         (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
            ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
          (‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
           ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) := by
    let F : Fin d → Fin d → Fin T.n → Fin T.n → ℝ := fun a b i j =>
      if j ∈ Finset.univ.erase i then
        ‖T.z j - T.z i‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
        ‖T.z j - T.z i‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH
      else 0
    have hL : ∀ a b,
        ((1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
            ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
         (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
            ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
        (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j : Fin T.n, F a b i j := fun a b => by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hFi : F a b i i = 0 := by simp [F]
      rw [hFi, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp only [F, hj, ↓reduceIte]
    have hR : ∀ i, ∀ j ∈ Finset.univ.erase i,
        (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
          (‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
           ‖T.z j - T.z i‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, facetNormal T i j⟫ ^ 2 *
              ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
        (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, F a b i j := fun i j hj => by
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        simp only [F, hj, ↓reduceIte]
    have hR2 :
        (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
          (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
            (‖T.z j - T.z i‖ *
                ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
                  facetNormal T i j⟫ ^ 2 *
                ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH -
             ‖T.z j - T.z i‖ *
                ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
                  facetNormal T i j⟫ ^ 2 *
                ∫ x in laguerreFacet S.Ω T w i j, A x a b ∂μH) =
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
          ∑ i : Fin T.n, ∑ j : Fin T.n, ∑ a : Fin d, ∑ b : Fin d, F a b i j) := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hFi : ∑ a : Fin d, ∑ b : Fin d, F a b i i = 0 := by simp [F]
      rw [hFi, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj => hR i j hj
    rw [hR2]
    simp_rw [hL, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc, mul_comm (1 / 4 : ℝ) (1 / 2 : ℝ)]
    congr 1
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin T.n, ∑ j : Fin T.n, F a b i j
        = ∑ a : Fin d, ∑ i : Fin T.n, ∑ b : Fin d, ∑ j : Fin T.n, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin T.n, ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin T.n, F a b i j := Finset.sum_comm
      _ = ∑ i : Fin T.n, ∑ a : Fin d, ∑ j : Fin T.n, ∑ b : Fin d, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin T.n, ∑ j : Fin T.n, ∑ a : Fin d, ∑ b : Fin d, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    hpol i j (Finset.mem_erase.mp hj).1.symm

end FacetHessianFormula

section WeakStarHessianConvergence

/-- **Weak-$*$ convergence of directional second-derivative measures (`sections/setting.tex:209`):**
under `(H1)` and `(H2)`, for any continuous compactly supported `f : ℝ^d → ℝ` with
`tsupport f ⊆ interior S.Ω` and any direction `v : ℝ^d`,
`∫ f d(D²_{vv} φ_k) → ∫ f d(D²_{vv} φ)`. -/
theorem tendsto_distSecondDerivMeasure_discrete {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ) (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    (v : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ interior S.Ω) :
    Tendsto
      (fun k => ∫ x, f x ∂(distSecondDerivMeasure (Opens.interior S.Ω)
        (discreteBrenierPotential (T k) (w k))
        (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v))
      atTop
      (𝓝 (∫ x, f x ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ
        (hφ.convexOn_interior hY hν) v))) := by
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  -- Construct normalized Brenier potentials matching `φ_k - φ_k(x₀)` on `S.Ω`
  have hex : ∀ k, ∃ φ_ext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsBrenierPotential S Y (T k).measure φ_ext ∧
      ∀ x ∈ S.Ω, φ_ext x = discreteBrenierPotential (T k) (w k) x :=
    fun k => exists_isBrenierPotential_eq_on_discrete S hY (T k) (w k) (hw k)
  choose φ_ext hφ_ext_bren hφ_ext_eq using hex
  let c_k : ℕ → ℝ := fun k => discreteBrenierPotential (T k) (w k) x₀
  let c : ℝ := φ x₀
  let φs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x => φ_ext k x - c_k k
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x - c
  have hφs_bren : ∀ k, IsBrenierPotential S Y (T k).measure (φs k) := fun k =>
    isBrenierPotential_sub_const S hY ((T k).measure_compl_eq_zero hY.measurableSet)
      (hφ_ext_bren k) (c_k k)
  have hφs_norm : ∀ k, φs k x₀ = 0 := fun k => by
    simp [φs, c_k, hφ_ext_eq k x₀ (interior_subset hx₀)]
  have hφ₀_bren : IsBrenierPotential S Y ν φ₀ :=
    isBrenierPotential_sub_const S hY hν hφ c
  have hφ₀_norm : φ₀ x₀ = 0 := by simp [φ₀, c]
  have hunif : TendstoUniformlyOn φs φ₀ atTop S.Ω :=
    ext_kantorovich_stability S hY (fun k => (T k).measure_compl_eq_zero hY.measurableSet) hν hH2
      hx₀ hφs_bren hφs_norm hφ₀_bren hφ₀_norm
  let μk : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k =>
    distSecondDerivMeasure (Opens.interior S.Ω) (discreteBrenierPotential (T k) (w k))
      (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v
  let μ0 : Measure (EuclideanSpace ℝ (Fin d)) :=
    distSecondDerivMeasure (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) v
  -- Step 1: Convergence on smooth test functions `χ ∈ 𝓓(Opens.interior S.Ω, ℝ)`
  have htend_smooth : ∀ χ : 𝓓(Opens.interior S.Ω, ℝ),
      Tendsto (fun k => ∫ x, χ x ∂(μk k)) atTop (𝓝 (∫ x, χ x ∂μ0)) := by
    intro χ
    have hsd_cont : Continuous (fun x => secondDirDeriv χ v x) := by
      have hfd : Continuous (fderiv ℝ (fun y => fderiv ℝ χ y v)) :=
        (((χ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right
          (by norm_num)).clm_apply contDiff_const).continuous_fderiv one_ne_zero
      exact hfd.clm_apply continuous_const
    have hsd_zero_outside : ∀ x, x ∉ tsupport (χ : _ → ℝ) → secondDirDeriv χ v x = 0 := by
      intro x hx
      have hnotg : x ∉ tsupport (fun y => fderiv ℝ χ y v) := fun h =>
        hx ((closure_minimal (fun y hy => by
          by_contra hn; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hn]))
          (isClosed_tsupport _)) h)
      simp [secondDirDeriv, fderiv_eq_zero_of_notMem_tsupport hnotg]
    have hsd_supp : HasCompactSupport (fun x => secondDirDeriv χ v x) :=
      HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
        by_contra hnot
        exact hx (hsd_zero_outside x hnot)
    have hsd_int : Integrable (fun x => secondDirDeriv χ v x) volume :=
      hsd_cont.integrable_of_hasCompactSupport hsd_supp
    have hshift : ∀ k, ∫ x, χ x ∂(μk k) = ∫ x, φs k x * secondDirDeriv χ v x ∂volume := by
      intro k
      change ∫ x, χ x ∂(distSecondDerivMeasure (Opens.interior S.Ω)
          (discreteBrenierPotential (T k) (w k))
          (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v) = _
      rw [(distSecondDerivMeasure_spec (Opens.interior S.Ω)
        (discreteBrenierPotential (T k) (w k))
        (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v).2.2 χ]
      have h0 : ∫ x, c_k k * secondDirDeriv χ v x ∂volume = 0 := by
        rw [integral_const_mul, integral_secondDirDeriv_eq_zero, mul_zero]
      have hφ_int : Integrable (fun x => discreteBrenierPotential (T k) (w k) x *
          secondDirDeriv χ v x) volume :=
        ((discreteBrenierPotential_continuous' (T k) (w k)).mul
          hsd_cont).integrable_of_hasCompactSupport (hsd_supp.mul_left)
      have hsub : ∫ x, (discreteBrenierPotential (T k) (w k) x - c_k k) *
          secondDirDeriv χ v x ∂volume =
          ∫ x, discreteBrenierPotential (T k) (w k) x * secondDirDeriv χ v x ∂volume := by
        simp_rw [sub_mul]
        rw [integral_sub hφ_int (hsd_int.const_mul (c_k k)), h0, sub_zero]
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hxΩ : x ∈ S.Ω
      · simp [φs, hφ_ext_eq k x hxΩ]
      · have hsd0 : secondDirDeriv χ v x = 0 :=
          hsd_zero_outside x fun h => hxΩ (interior_subset (χ.tsupport_subset h))
        simp [hsd0]
    have hshift0 : ∫ x, χ x ∂μ0 = ∫ x, φ₀ x * secondDirDeriv χ v x ∂volume := by
      change ∫ x, χ x ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ
        (hφ.convexOn_interior hY hν) v) = _
      rw [(distSecondDerivMeasure_spec (Opens.interior S.Ω) φ
        (hφ.convexOn_interior hY hν) v).2.2 χ]
      have h0 : ∫ x, c * secondDirDeriv χ v x ∂volume = 0 := by
        rw [integral_const_mul, integral_secondDirDeriv_eq_zero, mul_zero]
      have hφ_int : Integrable (fun x => φ x * secondDirDeriv χ v x) volume :=
        ((hφ.continuous hY hν).mul hsd_cont).integrable_of_hasCompactSupport (hsd_supp.mul_left)
      simp_rw [φ₀, sub_mul]
      rw [integral_sub hφ_int (hsd_int.const_mul c), h0, sub_zero]
    simp_rw [hshift, hshift0]
    have hsd_norm_int : Integrable (fun x => ‖secondDirDeriv χ v x‖) volume :=
      hsd_cont.norm.integrable_of_hasCompactSupport (hsd_supp.norm)
    set Csd : ℝ := ∫ x, ‖secondDirDeriv χ v x‖ ∂volume
    have hCsd_nn : 0 ≤ Csd := integral_nonneg fun _ => norm_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (Csd + 1) := by positivity
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (Csd + 1)) hδ)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hφk_int : Integrable (fun x => φs k x * secondDirDeriv χ v x) volume :=
      (((hφs_bren k).continuous hY ((T k).measure_compl_eq_zero hY.measurableSet)).mul
        hsd_cont).integrable_of_hasCompactSupport (hsd_supp.mul_left)
    have hφ0_int : Integrable (fun x => φ₀ x * secondDirDeriv χ v x) volume :=
      ((hφ₀_bren.continuous hY hν).mul hsd_cont).integrable_of_hasCompactSupport (hsd_supp.mul_left)
    rw [← integral_sub hφk_int hφ0_int]
    have hbound : |∫ x, (φs k x * secondDirDeriv χ v x - φ₀ x * secondDirDeriv χ v x) ∂volume| ≤
        (ε / (Csd + 1)) * Csd := by
      calc
        |∫ x, (φs k x * secondDirDeriv χ v x - φ₀ x * secondDirDeriv χ v x) ∂volume|
          ≤ ∫ x, ‖φs k x * secondDirDeriv χ v x - φ₀ x * secondDirDeriv χ v x‖ ∂volume := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x, (ε / (Csd + 1)) * ‖secondDirDeriv χ v x‖ ∂volume := by
            refine integral_mono (hφk_int.sub hφ0_int).norm (hsd_norm_int.const_mul _) fun x => ?_
            rw [← sub_mul, norm_mul]
            by_cases hxΩ : x ∈ S.Ω
            · have hdist := hN k hk x hxΩ
              rw [Real.dist_eq, abs_sub_comm] at hdist
              exact mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
            · have hsd0 : secondDirDeriv χ v x = 0 :=
                hsd_zero_outside x fun h => hxΩ (interior_subset (χ.tsupport_subset h))
              simp [hsd0]
        _ = (ε / (Csd + 1)) * Csd := integral_const_mul _ _
    have hlt : (ε / (Csd + 1)) * Csd < ε := by
      have hpos : 0 < Csd + 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith
    exact hbound.trans_lt hlt
  -- Step 2: Uniform approximation of continuous `f` with fixed compact support `K' ⊆ interior S.Ω`
  obtain ⟨K', hK'_comp, hK'_sub, hf_K', happrox⟩ :=
    exists_testFun_approx_of_continuous (Opens.interior S.Ω) hf_cont hf_supp hf_sub
  obtain ⟨η, hη_bounds, hη_one⟩ :=
    exists_testFun_eq_one_on_compact (Opens.interior S.Ω) hK'_comp hK'_sub
  -- Uniform local mass bound on `K'` for `μk k` and `μ0`
  have hμk_fin : ∀ k, μk k K' < ⊤ := fun k =>
    (distSecondDerivMeasure_spec (Opens.interior S.Ω) (discreteBrenierPotential (T k) (w k))
      (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v).2.1 K' hK'_comp hK'_sub
  have hμ0_fin : μ0 K' < ⊤ :=
    (distSecondDerivMeasure_spec (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) v).2.1
      K' hK'_comp hK'_sub
  have hmass_le : ∀ (m : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ K, IsCompact K → K ⊆ interior S.Ω → m K < ⊤) →
      (m K').toReal ≤ ∫ x, η x ∂m := by
    intro m hm_fin
    have hη_supp_fin : m (tsupport (η : _ → ℝ)) < ⊤ :=
      hm_fin _ η.hasCompactSupport η.tsupport_subset
    have hint_η : Integrable (η : _ → ℝ) m := by
      have h1 : IntegrableOn (η : _ → ℝ) (tsupport (η : _ → ℝ)) m := by
        have : Fact (m (tsupport (η : _ → ℝ)) < ⊤) := ⟨hη_supp_fin⟩
        exact Integrable.mono' (integrable_const (1 : ℝ)) η.contDiff.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_bounds x).1]; exact (hη_bounds x).2)
      exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp h1
    calc
      (m K').toReal = ∫ _ in K', (1 : ℝ) ∂m := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ = ∫ x in K', η x ∂m :=
        setIntegral_congr_fun hK'_comp.measurableSet fun x hx => (hη_one x hx).symm
      _ ≤ ∫ x, η x ∂m :=
        setIntegral_le_integral hint_η (ae_of_all _ fun x => (hη_bounds x).1)
  have hη_tend := htend_smooth η
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hη_tend) 1 zero_lt_one
  set M_mass : ℝ := max (|∫ x, η x ∂μ0| + 1) (μ0 K').toReal
  have hM_nn : 0 ≤ M_mass := (ENNReal.toReal_nonneg).trans (le_max_right _ _)
  have hmass_bd : ∀ k ≥ N₀, (μk k K').toReal ≤ M_mass := by
    intro k hk
    have h1 := hmass_le (μk k)
      (distSecondDerivMeasure_spec (Opens.interior S.Ω) (discreteBrenierPotential (T k) (w k))
        (discreteBrenierPotential_convexOn_interior S (T k) (w k)) v).2.1
    have h2 := hN₀ k hk
    rw [Real.dist_eq] at h2
    have h3 : ∫ x, η x ∂(μk k) ≤ |∫ x, η x ∂μ0| + 1 := by
      linarith [(abs_lt.mp h2).2, le_abs_self (∫ x, η x ∂μ0)]
    exact (h1.trans h3).trans (le_max_left _ _)
  -- Helper: bound `|∫ (χ - f) dm| ≤ δ * (m K').toReal` whenever `tsupport (χ - f) ⊆ K'`
  have herr_bound : ∀ (m : Measure (EuclideanSpace ℝ (Fin d)))
      (hm_fin : m K' < ⊤) (χ : 𝓓(Opens.interior S.Ω, ℝ))
      (hχ_K' : tsupport (χ : _ → ℝ) ⊆ K') {δ : ℝ} (hδ : 0 ≤ δ) (hclose : ∀ x, |χ x - f x| ≤ δ),
      |∫ x, χ x ∂m - ∫ x, f x ∂m| ≤ δ * (m K').toReal := by
    intro m hm_fin χ hχ_K' δ hδ hclose
    have : Fact (m K' < ⊤) := ⟨hm_fin⟩
    have hint_f : Integrable f m := by
      obtain ⟨Cf, hCf⟩ := hf_cont.bounded_above_of_compact_support hf_supp
      have h1 : IntegrableOn f K' m :=
        Integrable.mono' (integrable_const Cf) hf_cont.aestronglyMeasurable (ae_of_all _ hCf)
      exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport f).trans hf_K')).mp h1
    have hint_χ : Integrable (χ : _ → ℝ) m := by
      obtain ⟨Cχ, hCχ⟩ := χ.contDiff.continuous.bounded_above_of_compact_support χ.hasCompactSupport
      have h1 : IntegrableOn (χ : _ → ℝ) K' m :=
        Integrable.mono' (integrable_const Cχ) χ.contDiff.continuous.aestronglyMeasurable
          (ae_of_all _ hCχ)
      exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hχ_K')).mp h1
    rw [← integral_sub hint_χ hint_f]
    have hcompl : ∀ x, x ∉ K' → χ x - f x = 0 := by
      intro x hx
      have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχ_K' h)
      have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hf_K' h)
      rw [h1, h2, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    calc
      |∫ x in K', (χ x - f x) ∂m|
        ≤ ∫ x in K', ‖χ x - f x‖ ∂m := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K', δ ∂m := by
          refine setIntegral_mono_on (hint_χ.sub hint_f).integrableOn.norm (integrable_const δ)
            hK'_comp.measurableSet fun x _ => by
              rw [Real.norm_eq_abs]; exact hclose x
      _ = δ * (m K').toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  -- Step 3: `ε / 3` triangle inequality
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * (M_mass + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨χ, hχ_K', hclose⟩ := happrox δ hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (htend_smooth χ)) (ε / 3) (by positivity)
  refine ⟨max N₀ N₁, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have he1 := herr_bound (μk k) (hμk_fin k) χ hχ_K' hδ.le hclose
  have he2 := herr_bound μ0 hμ0_fin χ hχ_K' hδ.le hclose
  have he3 := hN₁ k (le_trans (le_max_right N₀ N₁) hk)
  rw [Real.dist_eq] at he3
  have hmk_le : (μk k K').toReal ≤ M_mass := hmass_bd k (le_trans (le_max_left N₀ N₁) hk)
  have hm0_le : (μ0 K').toReal ≤ M_mass := le_max_right _ _
  have hδM : δ * M_mass < ε / 3 := by
    dsimp [δ]
    have hpos : 0 < 3 * (M_mass + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have h1 : |∫ x, f x ∂(μk k) - ∫ x, χ x ∂(μk k)| < ε / 3 := by
    rw [abs_sub_comm]
    exact (he1.trans (mul_le_mul_of_nonneg_left hmk_le hδ.le)).trans_lt hδM
  have h2 : |∫ x, χ x ∂μ0 - ∫ x, f x ∂μ0| < ε / 3 :=
    (he2.trans (mul_le_mul_of_nonneg_left hm0_le hδ.le)).trans_lt hδM
  have htri : |∫ x, f x ∂(μk k) - ∫ x, f x ∂μ0| ≤
      |∫ x, f x ∂(μk k) - ∫ x, χ x ∂(μk k)| +
      |∫ x, χ x ∂(μk k) - ∫ x, χ x ∂μ0| +
      |∫ x, χ x ∂μ0 - ∫ x, f x ∂μ0| := by
    have hsplit : (∫ x, f x ∂(μk k) - ∫ x, f x ∂μ0) =
        ((∫ x, f x ∂(μk k) - ∫ x, χ x ∂(μk k)) +
         (∫ x, χ x ∂(μk k) - ∫ x, χ x ∂μ0)) +
        (∫ x, χ x ∂μ0 - ∫ x, f x ∂μ0) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Weak-$*$ convergence of matrix Hessian pairings (`sections/setting.tex:209`,
`sections/fourestimates.tex:146`):**
under `(H1)` and `(H2)`, for any continuous compactly supported matrix field `A` with
`tsupport A ⊆ interior S.Ω`, `∫ A : d(D²φ_k) → ∫ A : d(D²φ)`. -/
theorem tendsto_distHessianPairing_discrete {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ) (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    (hA_sub : tsupport A ⊆ interior S.Ω) :
    Tendsto
      (fun k => distHessianPairing (Opens.interior S.Ω)
        (discreteBrenierPotential (T k) (w k))
        (discreteBrenierPotential_convexOn_interior S (T k) (w k)) A)
      atTop
      (𝓝 (distHessianPairing (Opens.interior S.Ω) φ (hφ.convexOn_interior hY hν) A)) := by
  unfold distHessianPairing
  refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => ?_)
  have hcont : Continuous (fun x => A x a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hA_cont)
  have hsupp_sub : Function.support (fun x => A x a b) ⊆ tsupport A := fun x hx => by
    apply subset_tsupport A
    intro h0
    exact hx (by simp [h0])
  have hsupp : HasCompactSupport (fun x => A x a b) :=
    HasCompactSupport.of_support_subset_isCompact hA_supp hsupp_sub
  have htsub : tsupport (fun x => A x a b) ⊆ interior S.Ω :=
    (closure_minimal hsupp_sub (isClosed_tsupport A)).trans hA_sub
  exact (tendsto_distSecondDerivMeasure_discrete S hY T w hw hν hH2 hφ _ hcont hsupp htsub).sub
    (tendsto_distSecondDerivMeasure_discrete S hY T w hw hν hH2 hφ _ hcont hsupp htsub)

end WeakStarHessianConvergence

end LaguerreLaplacian
