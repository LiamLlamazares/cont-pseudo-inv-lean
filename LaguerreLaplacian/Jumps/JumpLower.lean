/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.Forms
public import LaguerreLaplacian.Jumps.JumpStructure
public import LaguerreLaplacian.Transport.LowerBound

import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Discontinuous Lower Bound (`lem:jump-lower`)

Proves Lemma 5.3 (`lem:jump-lower`, `sections/discontinuoustransport.tex:171-291`): under `d ≥ 2`,
`(H1)`, `(H2)`, and `(J)`,
- `Q(u) ≤ Q̃(u)` in `ℝ≥0∞` (so `Q̃(u) < ∞` implies `u ∈ D(Q)` and `Q(u) ≤ Q̃(u)`), and
- whenever `I_k u_k ⇀ u` weakly in `L²(μ)`, `Q(u) ≤ liminf_k Q_k(u_k)` in `ℝ≥0∞`.

## Main Results
- `lem_jump_lower_of_struct`: parameterized by an arbitrary `hStruct : JumpStructureProps`,
  establishing `(jumpQuadraticForm hd S hStruct).toENNReal u ≤ dualLowerForm S φ hφ_conv u`
  through Steps 1–5 of `sections/discontinuoustransport.tex:183-291`.
- `lem_jump_lower_of_struct_liminf`: combines `lem_jump_lower_of_struct` with
  `Transport.LowerBound.lem_lower_bound_a` (`Step 0`).
- `lem_jump_lower`: Lemma 5.3 (`lem:jump-lower`), instantiating
  `lem_jump_lower_of_struct_liminf` with `lem_jump_structure`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Elementary Matrix, Regular-Domain, and Tear-Geometry Helpers -/

section Helpers

private lemma quad_discriminant {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ^ 2 ≤ a * c ∧ (a = 0 → b = 0) := by
  have ha0 : a = 0 → b = 0 := by
    intro h0
    by_contra hb
    have h1 := h ((|c| + 1) / (2 * b))
    rw [h0, zero_mul, zero_sub] at h1
    have hmul : 2 * b * ((|c| + 1) / (2 * b)) = |c| + 1 :=
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb)
    rw [hmul] at h1
    linarith [le_abs_self c]
  refine ⟨?_, ha0⟩
  by_cases h0 : a = 0
  · rw [h0, ha0 h0]; simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have ht := h (b / a)
    have hsimp : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']
      ring
    rw [hsimp] at ht
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg ht ha_pos.le
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    linarith

private lemma toEuclideanLin_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (Matrix.toEuclideanLin A v).ofLp a = ∑ b : Fin d, A a b * v.ofLp b := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanLin_le_of_loewner {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hM_symm : M.IsHermitian)
    (hM_psd : M.PosSemidef) (hM_hi : M ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ Lam * ‖v‖ := by
  have hinner_eq : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, Matrix.toEuclideanLin M w⟫ = u.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
    intro u w
    simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hquad_bounds : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪u, Matrix.toEuclideanLin M u⟫ ∧ ⟪u, Matrix.toEuclideanLin M u⟫ ≤ Lam * ‖u‖ ^ 2 := by
    intro u
    refine ⟨?_, ?_⟩
    · rw [hinner_eq]
      simpa using hM_psd.dotProduct_mulVec_nonneg u.ofLp
    · have hhi : (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef := hM_hi
      have hnn := hhi.dotProduct_mulVec_nonneg u.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq, ← hinner_eq] at hnn
      linarith
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM_symm
  have hcs : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, Matrix.toEuclideanLin M w⟫ ^ 2 ≤
        ⟪u, Matrix.toEuclideanLin M u⟫ * ⟪w, Matrix.toEuclideanLin M w⟫ := by
    intro u w
    rw [mul_comm]
    refine (quad_discriminant (hquad_bounds w).1 fun t => ?_).1
    have hnn := (hquad_bounds (u - t • w)).1
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (Matrix.toEuclideanLin M u) w, hsym u w] at hnn
    linarith
  set u := Matrix.toEuclideanLin M v
  have h1 : ‖u‖ ^ 4 ≤ (Lam * ‖u‖ * ‖v‖) ^ 2 := by
    calc
      ‖u‖ ^ 4 = ⟪u, u⟫ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
      _ = ⟪u, Matrix.toEuclideanLin M v⟫ ^ 2 := rfl
      _ ≤ ⟪u, Matrix.toEuclideanLin M u⟫ * ⟪v, Matrix.toEuclideanLin M v⟫ := hcs u v
      _ ≤ (Lam * ‖u‖ ^ 2) * (Lam * ‖v‖ ^ 2) :=
        mul_le_mul (hquad_bounds u).2 (hquad_bounds v).2 (hquad_bounds v).1 (by positivity)
      _ = (Lam * ‖u‖ * ‖v‖) ^ 2 := by ring
  have hsq : ‖u‖ ^ 2 ≤ Lam * ‖u‖ * ‖v‖ := by
    nlinarith [sq_nonneg (‖u‖ ^ 2), mul_nonneg (mul_nonneg hLam (norm_nonneg u)) (norm_nonneg v)]
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

private lemma toEuclideanLin_mul_inv_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hM_symm : M.IsHermitian)
    (hM_lo : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ v) = v := by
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
    rw [star_trivial]
    nlinarith
  have hdet_ne : M.det ≠ 0 := hM_pd.det_pos.ne'
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_ne)
  ext i
  change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Embed a test function on `V` into `𝓓(U, E)` whenever `V ⊆ U`. -/
private noncomputable def embedTestFun {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V U : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : 𝓓(V, E)) : 𝓓(U, E) :=
  ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩

private lemma isClosed_threeClosures {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    IsClosed { x : EuclideanSpace ℝ (Fin d) |
      3 ≤ (activeClosures hStruct.toTearGeometry.G hStruct.toTearGeometry.Y x).card } := by
  set g := hStruct.toTearGeometry
  have hT3 : { x | 3 ≤ (activeClosures g.G g.Y x).card } =
      ⋃ S_f : { S_f : Finset (Fin k) // 3 ≤ S_f.card },
        ⋂ l ∈ S_f.1, closure (componentRegion g.G g.Y l) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hc
      exact ⟨activeClosures g.G g.Y x, hc, fun l hl => by simpa [activeClosures] using hl⟩
    · rintro ⟨S_f, hc, hm⟩
      exact hc.trans (Finset.card_le_card fun l hl => by simpa [activeClosures] using hm l hl)
  rw [hT3]
  exact isClosed_iUnion_of_finite fun _ => isClosed_biInter fun _ _ => isClosed_closure

/-- The junction-free interior domain `U_reg = int Ω \ J` is open
(`sections/discontinuoustransport.tex:286`). -/
private lemma isOpen_regularDomain {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    IsOpen (interior S.Ω \
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y) := by
  set g := hStruct.toTearGeometry
  set T3 := { x : EuclideanSpace ℝ (Fin d) | 3 ≤ (activeClosures g.G g.Y x).card }
  have heq : interior S.Ω \ junctions g.Ω g.G g.Y =
      (⋃ l, componentRegion g.G g.Y l) ∪ (interior S.Ω \ T3) := by
    ext x
    simp only [junctions, tear, Set.mem_sdiff, Set.mem_union,
      Set.mem_iUnion, T3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx_int, hnot⟩
      by_cases hU : ∃ l, x ∈ componentRegion g.G g.Y l
      · exact Or.inl hU
      · refine Or.inr ⟨hx_int, fun h3 => hnot ⟨⟨hx_int, hU⟩, h3⟩⟩
    · rintro (⟨l, hl⟩ | ⟨hx_int, hnot3⟩)
      · exact ⟨hStruct.componentRegion_subset_interior l hl,
          fun h => h.1.2 ⟨l, hl⟩⟩
      · exact ⟨hx_int, fun h => hnot3 h.2⟩
  rw [heq]
  exact (isOpen_iUnion hStruct.isOpen_componentRegion).union
    (isOpen_interior.sdiff (isClosed_threeClosures hStruct))

/-- The open junction-free domain `U_reg = int Ω \ J`. -/
private noncomputable def regularDomain {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨interior S.Ω \
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
    isOpen_regularDomain hStruct⟩

private lemma regularDomain_subset_interior {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    (regularDomain hStruct : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior S.Ω :=
  Set.sdiff_subset

private lemma bulkOpen_subset_regularDomain {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (regularDomain hStruct : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ hx => ⟨hx.1, fun hJ => hx.2 hJ.1⟩

private lemma measurableSet_tear {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    MeasurableSet (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
      hStruct.toTearGeometry.Y) :=
  isOpen_interior.measurableSet.diff
    (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)

private lemma tear_inter_chart_subset_frontier_subGraph {d k : ℕ}
    {g : TearGeometry d k} {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin k} {r s₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hx₀ : x₀ ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)
    (hc : IsLocalC11Chart g x₀ i j r s₀ h Lh) :
    let u₀ := g.tearNormal x₀
    let C := graphCylinder x₀ u₀ r s₀
    let Cminus := { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
    tear g.Ω g.G g.Y ∩ C ⊆ frontier Cminus := by
  intro u₀ C Cminus x ⟨hx_tear, hxC⟩
  have hheq : ⟪x - x₀, u₀⟫ = h (projPerp u₀ (x - x₀)) := (hc.mem_tear_iff x hxC).mp hx_tear
  refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_graphCylinder x₀ u₀ r s₀) x hxC
  let t := min (ε / 2) (δ / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  let y := x - t • u₀
  have hy_dist : dist x y < ε := by
    rw [dist_eq_norm, show x - y = t • u₀ by dsimp only [y]; abel,
      norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hyC : y ∈ C := hball (by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm,
      show x - y = t • u₀ by dsimp only [y]; abel,
      norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ))
  have hproj_eq : projPerp u₀ (y - x₀) = projPerp u₀ (x - x₀) := by
    have hyx : y - x₀ = (x - x₀) - t • u₀ := by dsimp only [y]; abel
    simp only [projPerp, hyx, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, sub_smul]
    abel
  have hlt_y : ⟪y - x₀, u₀⟫ < h (projPerp u₀ (y - x₀)) := by
    have hyx : y - x₀ = (x - x₀) - t • u₀ := by dsimp only [y]; abel
    rw [hproj_eq, ← hheq, hyx, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
    linarith
  exact ⟨y, ⟨hyC, hlt_y⟩, hy_dist⟩

private lemma tear_inter_chart_subset_frontier_superGraph {d k : ℕ}
    {g : TearGeometry d k} {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin k} {r s₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hx₀ : x₀ ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)
    (hc : IsLocalC11Chart g x₀ i j r s₀ h Lh) :
    let u₀ := g.tearNormal x₀
    let C := graphCylinder x₀ u₀ r s₀
    let Cplus := { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
    tear g.Ω g.G g.Y ∩ C ⊆ frontier Cplus := by
  intro u₀ C Cplus x ⟨hx_tear, hxC⟩
  have hheq : ⟪x - x₀, u₀⟫ = h (projPerp u₀ (x - x₀)) := (hc.mem_tear_iff x hxC).mp hx_tear
  refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_graphCylinder x₀ u₀ r s₀) x hxC
  let t := min (ε / 2) (δ / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  let y := x + t • u₀
  have hy_dist : dist x y < ε := by
    rw [dist_eq_norm, show x - y = -(t • u₀) by dsimp only [y]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hyC : y ∈ C := hball (by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm,
      show x - y = -(t • u₀) by dsimp only [y]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ))
  have hproj_eq : projPerp u₀ (y - x₀) = projPerp u₀ (x - x₀) := by
    have hyx : y - x₀ = (x - x₀) + t • u₀ := by dsimp only [y]; abel
    simp only [projPerp, hyx, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, add_smul]
    abel
  have hgt_y : h (projPerp u₀ (y - x₀)) < ⟪y - x₀, u₀⟫ := by
    have hyx : y - x₀ = (x - x₀) + t • u₀ := by dsimp only [y]; abel
    rw [hproj_eq, ← hheq, hyx, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
    linarith
  exact ⟨y, ⟨hyC, hgt_y⟩, hy_dist⟩

/-- For any compact `K ⊆ U_reg`, `Σ ∩ K` is compact and has finite `(d - 1)`-Hausdorff measure
(by a finite cover of `C^{1,1}` chart cylinders and `ext_lipschitz_domain_trace_gauss_green`). -/
private lemma hausdorff_tear_inter_compact_lt_top {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ (regularDomain hStruct : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompact (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
        hStruct.toTearGeometry.Y ∩ K) ∧
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
        hStruct.toTearGeometry.Y ∩ K) < ⊤ := by
  set g := hStruct.toTearGeometry
  have hK_tear_eq : tear g.Ω g.G g.Y ∩ K = K \ ⋃ l, componentRegion g.G g.Y l := by
    ext x
    simp only [tear, Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨_, hnot⟩, hxK⟩ => ⟨hxK, hnot⟩,
      fun ⟨hxK, hnot⟩ => ⟨⟨(hK_sub hxK).1, hnot⟩, hxK⟩⟩
  have hK_tear_comp : IsCompact (tear g.Ω g.G g.Y ∩ K) := by
    rw [hK_tear_eq]
    exact hK_comp.diff (isOpen_iUnion hStruct.isOpen_componentRegion)
  refine ⟨hK_tear_comp, ?_⟩
  have hK_tear_reg : tear g.Ω g.G g.Y ∩ K ⊆ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
    fun x hx => ⟨hx.1, (hK_sub hx.2).2⟩
  have hcover : ∀ x : { x // x ∈ tear g.Ω g.G g.Y ∩ K },
      ∃ (C : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen C ∧ x.1 ∈ C ∧
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ C) < ⊤ := by
    intro x
    have hx_reg := hK_tear_reg x.2
    obtain ⟨i, j, r, s₀, h, Lh, hc⟩ := hStruct.local_C11_chart x.1 hx_reg
    set u₀ := g.tearNormal x.1
    set C := graphCylinder x.1 u₀ r s₀
    refine ⟨C, isOpen_graphCylinder _ _ _ _, ?_, ?_⟩
    · simp only [C, graphCylinder, Set.mem_ofPred_eq, sub_self, projPerp, inner_zero_left,
        zero_smul, norm_zero, abs_zero]
      exact ⟨hc.r_pos, hc.s₀_pos⟩
    · have hfin_f := (ext_lipschitz_domain_trace_gauss_green hd hc.isBoundedLipschitz_subGraph).1
      exact (measure_mono (tear_inter_chart_subset_frontier_subGraph hx_reg hc)).trans_lt hfin_f
  choose C hC_open hC_mem hC_fin using hcover
  have hsub_cov : tear g.Ω g.G g.Y ∩ K ⊆ ⋃ x : { x // x ∈ tear g.Ω g.G g.Y ∩ K }, C x :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hC_mem ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK_tear_comp.elim_finite_subcover C hC_open hsub_cov
  have hsub_inter : tear g.Ω g.G g.Y ∩ K ⊆ ⋃ x ∈ s, (tear g.Ω g.G g.Y ∩ C x) := by
    intro y hy
    obtain ⟨x, hx, hyC⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hy.1, hyC⟩
  calc
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K)
      ≤ (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (⋃ x ∈ s, tear g.Ω g.G g.Y ∩ C x) := measure_mono hsub_inter
    _ ≤ ∑ x ∈ s, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (tear g.Ω g.G g.Y ∩ C x) := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun x _ => hC_fin x

/-- Uniform positive lower and finite upper bounds on `‖[∇φ](x)‖` along `Σ \ J`. -/
private lemma exists_jumpGradPhi_bounds {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    ∃ (c_jump M_jump : ℝ), 0 < c_jump ∧ 0 < M_jump ∧
      (∀ x, ‖hStruct.toTearGeometry.jumpGradPhi x‖ ≤ M_jump) ∧
      (∀ x ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
          junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        c_jump ≤ ‖hStruct.toTearGeometry.jumpGradPhi x‖) := by
  classical
  set g := hStruct.toTearGeometry
  have hU_comp : IsCompact (⋃ l : Fin k, Y_comp l) := isCompact_iUnion hStruct.isCompact_Y
  obtain ⟨R, hR⟩ := hU_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set M_jump : ℝ := max (2 * max R 0) 1
  have hM_pos : 0 < M_jump := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ x, ‖g.jumpGradPhi x‖ ≤ M_jump := by
    intro x
    by_cases hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
    · have h2 := g.two_closures_of_mem_tear x hx.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
      have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
      have hpair : ∀ {p q : Fin k}, p < q →
          (hp : x ∈ closure (componentRegion g.G g.Y p)) →
          (hq : x ∈ closure (componentRegion g.G g.Y q)) → ‖g.jumpGradPhi x‖ ≤ M_jump := by
        intro p q hpq hp hq
        rw [g.jumpGradPhi_eq hx hpq hp hq]
        have hnp : ‖g.gradPhiAt p hp‖ ≤ max R 0 :=
          (mem_closedBall_zero_iff.mp (hR (Set.mem_iUnion.mpr ⟨p, g.gradPhiAt_mem_Y p hp⟩))).trans
            (le_max_left R 0)
        have hnq : ‖g.gradPhiAt q hq‖ ≤ max R 0 :=
          (mem_closedBall_zero_iff.mp (hR (Set.mem_iUnion.mpr ⟨q, g.gradPhiAt_mem_Y q hq⟩))).trans
            (le_max_left R 0)
        calc
          ‖g.gradPhiAt q hq - g.gradPhiAt p hp‖
            ≤ ‖g.gradPhiAt q hq‖ + ‖g.gradPhiAt p hp‖ := norm_sub_le _ _
          _ ≤ 2 * max R 0 := by linarith
          _ ≤ M_jump := le_max_left _ _
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hpair hlt ha' hb'
      · exact hpair hgt hb' ha'
    · simp only [TearGeometry.jumpGradPhi, hx, ↓reduceDIte, norm_zero]
      exact hM_pos.le
  -- Pairwise positive lower distance between disjoint compact components `Y_comp i`, `Y_comp j`.
  have hpair_dist : ∀ p : Fin k × Fin k,
      ∃ c : ℝ, 0 < c ∧
        (p.1 ≠ p.2 → ∀ y₁ ∈ Y_comp p.1, ∀ y₂ ∈ Y_comp p.2, c ≤ ‖y₂ - y₁‖) := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, zero_lt_one, fun h => absurd hij h⟩
    · rcases (Y_comp i ×ˢ Y_comp j).eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun _ y₁ hy₁ y₂ hy₂ => ?_⟩
        have hmem : (y₁, y₂) ∈ (∅ : Set _) := hemp ▸ ⟨hy₁, hy₂⟩
        exact hmem.elim
      · have hcomp_prod : IsCompact (Y_comp i ×ˢ Y_comp j) :=
          (hStruct.isCompact_Y i).prod (hStruct.isCompact_Y j)
        have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            ‖q.2 - q.1‖) (Y_comp i ×ˢ Y_comp j) := by
          fun_prop
        obtain ⟨⟨y₁₀, y₂₀⟩, hmem₀, hmin⟩ := hcomp_prod.exists_isMinOn hne hcont
        have hpos : 0 < ‖y₂₀ - y₁₀‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro heq
          exact Set.disjoint_left.mp (hStruct.disjoint_Y hij) hmem₀.1 (heq ▸ hmem₀.2)
        refine ⟨‖y₂₀ - y₁₀‖, hpos, fun _ y₁ hy₁ y₂ hy₂ => ?_⟩
        exact isMinOn_iff.mp hmin (y₁, y₂) ⟨hy₁, hy₂⟩
  choose c_pair hc_pos hc_le using hpair_dist
  set c_jump : ℝ :=
    if hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty then
      min 1 (Finset.univ.inf' hne c_pair)
    else 1
  have hc_jump_pos : 0 < c_jump := by
    dsimp only [c_jump]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      exact fun p _ => hc_pos p
    · exact zero_lt_one
  refine ⟨c_jump, M_jump, hc_jump_pos, hM_pos, hM_bound, ?_⟩
  intro x hx
  have h2 := g.two_closures_of_mem_tear x hx.1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
  have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
  have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty := ⟨(a, b), Finset.mem_univ _⟩
  have hle_pair : ∀ p : Fin k × Fin k, c_jump ≤ c_pair p := fun p => by
    simp only [c_jump, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le c_pair (Finset.mem_univ p))
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [g.jumpGradPhi_eq hx hlt ha' hb']
    exact (hle_pair (a, b)).trans (hc_le (a, b) hlt.ne _ (g.gradPhiAt_mem_Y a ha') _
      (g.gradPhiAt_mem_Y b hb'))
  · rw [g.jumpGradPhi_eq hx hgt hb' ha']
    exact (hle_pair (b, a)).trans (hc_le (b, a) hgt.ne _ (g.gradPhiAt_mem_Y b hb') _
      (g.gradPhiAt_mem_Y a ha'))

/-- `AEStronglyMeasurable` of `[∇φ]` and the unit normal `n` on `Σ` with respect to `μHE[d - 1]`. -/
private lemma aestronglyMeasurable_jumpGradPhi_and_tearNormal {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    let g := hStruct.toTearGeometry
    let μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
    AEStronglyMeasurable g.jumpGradPhi μTear ∧ AEStronglyMeasurable g.tearNormal μTear := by
  classical
  intro g μTear
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) := measurableSet_tear hStruct
  have hinv_cont : ∀ l : Fin k, ContinuousOn
      (fun x => if hx : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l hx else 0)
      (closure (componentRegion g.G g.Y l)) := by
    intro l
    have hlip : LipschitzOnWith ⟨Lam, (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le⟩
        (fun x => if hx : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l hx else 0)
        (closure (componentRegion g.G g.Y l)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simp only [hx, hy, ↓reduceDIte]
      have hlow : Lam⁻¹ * dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤
          dist (g.G (g.gradPhiAt l hx)) (g.G (g.gradPhiAt l hy)) :=
        hStruct.lower_lipschitz_G_on_Y l (g.gradPhiAt l hx) (g.gradPhiAt_mem_Y l hx)
          (g.gradPhiAt l hy) (g.gradPhiAt_mem_Y l hy)
      rw [g.G_gradPhiAt l hx, g.G_gradPhiAt l hy] at hlow
      have hLam : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
      have hmul : dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤ Lam * dist x y := by
        rw [inv_mul_eq_div, div_le_iff₀ hLam] at hlow
        linarith
      exact hmul
    exact hlip.continuousOn
  let piece : Fin k × Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun p =>
    if p.1 < p.2 then
      (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) ∩
        closure (componentRegion g.G g.Y p.1) ∩ closure (componentRegion g.G g.Y p.2)
    else ∅
  have hJ_m : MeasurableSet (junctions g.Ω g.G g.Y) :=
    hTear_m.inter (isClosed_threeClosures hStruct).measurableSet
  have hpiece_m : ∀ p, MeasurableSet (piece p) := by
    intro p; dsimp only [piece]; split_ifs
    · exact ((hTear_m.diff hJ_m).inter isClosed_closure.measurableSet).inter
        isClosed_closure.measurableSet
    · exact MeasurableSet.empty
  have hpiece_meas : ∀ p,
      AEStronglyMeasurable g.jumpGradPhi (μTear.restrict (piece p)) := by
    intro p
    by_cases hp : p.1 < p.2
    · have hcont_p : ContinuousOn
          (fun x => (if hx : x ∈ closure (componentRegion g.G g.Y p.2) then
                g.gradPhiAt p.2 hx else 0) -
              (if hx : x ∈ closure (componentRegion g.G g.Y p.1) then
                g.gradPhiAt p.1 hx else 0))
          (piece p) := by
        have hsub1 : piece p ⊆ closure (componentRegion g.G g.Y p.1) := by
          simp only [piece, hp, ↓reduceIte]; exact fun _ h => h.1.2
        have hsub2 : piece p ⊆ closure (componentRegion g.G g.Y p.2) := by
          simp only [piece, hp, ↓reduceIte]; exact fun _ h => h.2
        exact ((hinv_cont p.2).mono hsub2).sub ((hinv_cont p.1).mono hsub1)
      have hae : g.jumpGradPhi =ᵐ[μTear.restrict (piece p)]
          fun x => (if hx : x ∈ closure (componentRegion g.G g.Y p.2) then
                g.gradPhiAt p.2 hx else 0) -
              (if hx : x ∈ closure (componentRegion g.G g.Y p.1) then
                g.gradPhiAt p.1 hx else 0) := by
        filter_upwards [ae_restrict_mem (hpiece_m p)] with x hx
        simp only [piece, hp, ↓reduceIte] at hx
        rw [g.jumpGradPhi_eq hx.1.1 hp hx.1.2 hx.2]
        simp [hx.1.2, hx.2]
      exact (hcont_p.aestronglyMeasurable (hpiece_m p)).congr hae.symm
    · have hpe : piece p = ∅ := by simp [piece, hp]
      rw [hpe, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure _
  have hcov_reg : tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y ⊆ ⋃ p, piece p := by
    intro x hx
    have h2 := g.two_closures_of_mem_tear x hx.1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
    have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Set.mem_iUnion.mpr ⟨(a, b), ?_⟩
      simp only [piece, hlt, ↓reduceIte]; exact ⟨⟨hx, ha'⟩, hb'⟩
    · refine Set.mem_iUnion.mpr ⟨(b, a), ?_⟩
      simp only [piece, hgt, ↓reduceIte]; exact ⟨⟨hx, hb'⟩, ha'⟩
  have hunion_meas : AEStronglyMeasurable g.jumpGradPhi (μTear.restrict (⋃ p, piece p)) :=
    aestronglyMeasurable_iUnion_iff.mpr hpiece_meas
  have hJ_zero_on :
      AEStronglyMeasurable g.jumpGradPhi (μTear.restrict (junctions g.Ω g.G g.Y)) := by
    have hae : g.jumpGradPhi =ᵐ[μTear.restrict (junctions g.Ω g.G g.Y)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem hJ_m] with x hx
      have hnot : x ∉ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := fun h => h.2 hx
      simp [TearGeometry.jumpGradPhi, hnot]
    exact aestronglyMeasurable_const.congr hae.symm
  have hfull : μTear.restrict ((⋃ p, piece p) ∪ junctions g.Ω g.G g.Y) = μTear := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_restrict_mem hTear_m] with x hx
    by_cases hxJ : x ∈ junctions g.Ω g.G g.Y
    · exact Or.inr hxJ
    · exact Or.inl (hcov_reg ⟨hx, hxJ⟩)
  have hjump_meas : AEStronglyMeasurable g.jumpGradPhi μTear := by
    rw [← hfull]
    exact aestronglyMeasurable_union_iff.mpr ⟨hunion_meas, hJ_zero_on⟩
  refine ⟨hjump_meas, ?_⟩
  exact (hjump_meas.norm.aemeasurable.inv.aestronglyMeasurable).smul hjump_meas

end Helpers

/-! ## Section 2: Distributional Hessian Evaluation on `U_reg = int Ω \ J` -/

section HessianEvaluation

/-- For any continuous compactly supported `f` with `tsupport f ⊆ U_reg`, the distributional second
derivative measure `D²_v φ` integrates `f` as the bulk-plus-tear decomposition `eq:hessian-jump`. -/
private lemma integral_distSecondDerivMeasure_eq_jump {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (v : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ (regularDomain hStruct : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, f x ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv v) =
      (∫ x in (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
        f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
      (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        f x * ‖hStruct.toTearGeometry.jumpGradPhi x‖ *
          ⟪v, hStruct.toTearGeometry.tearNormal x⟫ ^ 2
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  set g := hStruct.toTearGeometry
  set μv := distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv v
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  obtain ⟨_, M_jump, _, hM_pos, hM_bound, _⟩ := exists_jumpGradPhi_bounds hStruct
  obtain ⟨hjump_meas, hnorm_meas⟩ := aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct
  obtain ⟨K', hK'_comp, hK'_sub, hf_K', happrox⟩ :=
    exists_testFun_approx_of_continuous (regularDomain hStruct) hf_cont hf_supp hf_sub
  have hK'_int : K' ⊆ interior S.Ω := hK'_sub.trans (regularDomain_subset_interior hStruct)
  have hμv_fin : μv K' < ⊤ :=
    (distSecondDerivMeasure_spec (Opens.interior S.Ω) φ hφ_conv v).2.1 K' hK'_comp hK'_int
  have hvol_fin : volume K' < ⊤ := hK'_comp.measure_lt_top
  have htearK'_fin :
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K') < ⊤ :=
    (hausdorff_tear_inter_compact_lt_top hd hStruct hK'_comp hK'_sub).2
  -- Pointwise bounds on bulk and tear kernels.
  have hH_ae : ∀ᵐ x ∂volume.restrict (hStruct.bulkOpen : Set _),
      |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ≤ Lam * ‖v‖ ^ 2 := by
    filter_upwards [hStruct.hessian_bounds_ae] with x hx
    have hpsd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hx.2.1
      have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      simpa [sub_add_cancel] using h1.add h2
    have hnorm := norm_toEuclideanLin_le_of_loewner hLam_pos.le hx.1 hpsd hx.2.2 v
    calc
      |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫|
        ≤ ‖v‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (Lam * ‖v‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg v)
      _ = Lam * ‖v‖ ^ 2 := by ring
  have hH_meas : AEStronglyMeasurable
      (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
      (volume.restrict (hStruct.bulkOpen : Set _)) := by
    have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
        fun x => ∑ a : Fin d, ∑ b : Fin d,
          v.ofLp a * hessianMatrix φ x a b * v.ofLp b := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun b _ => ?_
    exact (aestronglyMeasurable_const.mul
      ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) a b).aestronglyMeasurable).mul
        aestronglyMeasurable_const
  have hS_bound : ∀ x, |‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2| ≤ M_jump * ‖v‖ ^ 2 := by
    intro x
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    have hnorm_n : ‖g.tearNormal x‖ ≤ 1 := by
      by_cases hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
      · rw [g.norm_tearNormal hx]
      · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hx]
    have hsq : ⟪v, g.tearNormal x⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : |⟪v, g.tearNormal x⟫| ≤ ‖v‖ := by
        calc
          |⟪v, g.tearNormal x⟫| ≤ ‖v‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hnorm_n (norm_nonneg v)
          _ = ‖v‖ := mul_one _
      nlinarith [sq_abs ⟪v, g.tearNormal x⟫, abs_nonneg ⟪v, g.tearNormal x⟫, norm_nonneg v]
    exact mul_le_mul (hM_bound x) hsq (sq_nonneg _) hM_pos.le
  have hS_meas : AEStronglyMeasurable
      (fun x => ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) μTear :=
    hjump_meas.norm.mul ((continuous_inner.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hnorm_meas)).pow 2)
  -- Integrability and `K'`-localized error bound for continuous functions supported in `K'`.
  have hμv_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous h → tsupport h ⊆ K' →
      Integrable h μv := by
    intro h hh_cont hh_K'
    obtain ⟨B, hB⟩ := (hK'_comp.image hh_cont).isBounded.subset_closedBall (0 : ℝ)
    have hdom : Integrable (K'.indicator (fun _ => max B 0)) μv :=
      (integrable_indicator_iff hK'_comp.isClosed.measurableSet).mpr
        (integrableOn_const hμv_fin.ne)
    refine hdom.mono' hh_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      have hmem : h x ∈ Metric.closedBall (0 : ℝ) B := hB ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hh_K' hm)), norm_zero]
  have hbulk_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous h → tsupport h ⊆ K' →
      Integrable (fun x => h x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) := by
    intro h hh_cont hh_K'
    obtain ⟨B, hB⟩ := (hK'_comp.image hh_cont).isBounded.subset_closedBall (0 : ℝ)
    have hdom : Integrable (K'.indicator (fun _ => max B 0 * (Lam * ‖v‖ ^ 2)))
        (volume.restrict (hStruct.bulkOpen : Set _)) := by
      refine (integrable_indicator_iff hK'_comp.isClosed.measurableSet).mpr
        (integrableOn_const ?_)
      exact ((Measure.restrict_apply_le _ _).trans_lt hvol_fin).ne
    refine hdom.mono' (hh_cont.aestronglyMeasurable.mul hH_meas) ?_
    filter_upwards [hH_ae] with x hxH
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hmem : |h x| ≤ max B 0 := by
        have hm := mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left B 0)
      exact mul_le_mul hmem hxH (abs_nonneg _) (le_max_right B 0)
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hh_K' hm)), zero_mul, norm_zero]
  have htear_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous h → tsupport h ⊆ K' →
      Integrable (fun x => h x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) μTear := by
    intro h hh_cont hh_K'
    obtain ⟨B, hB⟩ := (hK'_comp.image hh_cont).isBounded.subset_closedBall (0 : ℝ)
    have hK'_μTear : μTear K' < ⊤ := by
      dsimp only [μTear]
      rw [Measure.restrict_apply hK'_comp.isClosed.measurableSet, Set.inter_comm]
      exact htearK'_fin
    have hdom : Integrable (K'.indicator (fun _ => max B 0 * (M_jump * ‖v‖ ^ 2))) μTear :=
      (integrable_indicator_iff hK'_comp.isClosed.measurableSet).mpr
        (integrableOn_const hK'_μTear.ne)
    have hmeas : AEStronglyMeasurable
        (fun x => h x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) μTear := by
      have heq : (fun x => h x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) =
          fun x => h x * (‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) := by
        ext x; ring
      rw [heq]
      exact hh_cont.aestronglyMeasurable.mul hS_meas
    refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        show h x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 =
          h x * (‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) by ring, abs_mul]
      have hmem : |h x| ≤ max B 0 := by
        have hm := mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left B 0)
      exact mul_le_mul hmem (hS_bound x) (abs_nonneg _) (le_max_right B 0)
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hh_K' hm)), zero_mul, zero_mul, norm_zero]
  -- Conclude equality by showing the difference is `≤ ε * C_err` for all `ε > 0`.
  set C_err : ℝ := (μv K').toReal + Lam * ‖v‖ ^ 2 * (volume K').toReal +
      M_jump * ‖v‖ ^ 2 *
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K')).toReal
  have hC_nn : 0 ≤ C_err := by
    have := ENNReal.toReal_nonneg (a := μv K')
    have := ENNReal.toReal_nonneg (a := volume K')
    have := ENNReal.toReal_nonneg
      (a := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K'))
    positivity
  apply eq_of_abs_sub_le_all
  intro δ hδ
  set ε : ℝ := δ / (C_err + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨χ, hχ_K', hχ_close⟩ := happrox ε hε
  let χ_int : 𝓓(Opens.interior S.Ω, ℝ) := embedTestFun (regularDomain_subset_interior hStruct) χ
  have hχ_eq : ∫ x, χ x ∂μv =
      (∫ x in (hStruct.bulkOpen : Set _),
        χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
      (∫ x in tear g.Ω g.G g.Y,
        χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := (distSecondDerivMeasure_spec (Opens.interior S.Ω) φ hφ_conv v).2.2 χ_int
    have h2 := hStruct.hessian_jump_decomp v χ_int
    exact h1.trans h2
  have hdiff_μv : |∫ x, f x ∂μv - ∫ x, χ x ∂μv| ≤ ε * (μv K').toReal := by
    rw [← integral_sub (hμv_int hf_cont hf_K') (hμv_int χ.contDiff.continuous hχ_K')]
    have h1 : ∫ x, (f x - χ x) ∂μv = ∫ x in K', (f x - χ x) ∂μv := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hf_K' hm)),
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hχ_K' hm)), sub_self]
    rw [h1, ← Real.norm_eq_abs]
    have hbd := norm_setIntegral_le_of_norm_le_const hμv_fin (C := ε) fun x _ => by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hχ_close x
    simpa only [Measure.real, mul_comm] using hbd
  have hdiff_bulk :
      |(∫ x in (hStruct.bulkOpen : Set _),
          f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) -
       (∫ x in (hStruct.bulkOpen : Set _),
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)| ≤
        ε * (Lam * ‖v‖ ^ 2 * (volume K').toReal) := by
    rw [← integral_sub (hbulk_int hf_cont hf_K') (hbulk_int χ.contDiff.continuous hχ_K')]
    calc
      |∫ x in (hStruct.bulkOpen : Set _),
          (f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
           χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) ∂volume|
        ≤ ∫ x in (hStruct.bulkOpen : Set _),
            |f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
             χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ∂volume := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in (hStruct.bulkOpen : Set _),
            K'.indicator (fun _ => ε * (Lam * ‖v‖ ^ 2)) x ∂volume := by
          refine integral_mono_ae
            (((hbulk_int hf_cont hf_K').sub (hbulk_int χ.contDiff.continuous hχ_K')).norm)
            ((integrable_indicator_iff hK'_comp.isClosed.measurableSet).mpr
              (integrableOn_const (((Measure.restrict_apply_le _ _).trans_lt hvol_fin).ne))) ?_
          filter_upwards [hH_ae] with x hxH
          by_cases hx : x ∈ K'
          · rw [Set.indicator_of_mem hx, ← sub_mul, abs_mul, abs_sub_comm]
            exact mul_le_mul (hχ_close x) hxH (abs_nonneg _) hε.le
          · rw [Set.indicator_of_notMem hx,
              image_eq_zero_of_notMem_tsupport (fun hm => hx (hf_K' hm)),
              image_eq_zero_of_notMem_tsupport (fun hm => hx (hχ_K' hm))]
            simp
      _ = ((volume.restrict (hStruct.bulkOpen : Set _)) K').toReal * (ε * (Lam * ‖v‖ ^ 2)) := by
          rw [integral_indicator_const _ hK'_comp.isClosed.measurableSet, smul_eq_mul, Measure.real]
      _ ≤ (volume K').toReal * (ε * (Lam * ‖v‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ENNReal.toReal_mono hvol_fin.ne (Measure.restrict_apply_le _ _)
      _ = ε * (Lam * ‖v‖ ^ 2 * (volume K').toReal) := by ring
  have hdiff_tear :
      |(∫ x in tear g.Ω g.G g.Y,
          f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
       (∫ x in tear g.Ω g.G g.Y,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))| ≤
        ε * (M_jump * ‖v‖ ^ 2 *
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K')).toReal) := by
    rw [← integral_sub (htear_int hf_cont hf_K') (htear_int χ.contDiff.continuous hχ_K')]
    have hK'_μTear : μTear K' =
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (tear g.Ω g.G g.Y ∩ K') := by
      dsimp only [μTear]
      rw [Measure.restrict_apply hK'_comp.isClosed.measurableSet, Set.inter_comm]
    calc
      |∫ x, (f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 -
             χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) ∂μTear|
        ≤ ∫ x, |f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 -
                χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2| ∂μTear := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ x, K'.indicator (fun _ => ε * (M_jump * ‖v‖ ^ 2)) x ∂μTear := by
          refine integral_mono_ae
            (((htear_int hf_cont hf_K').sub (htear_int χ.contDiff.continuous hχ_K')).norm)
            ((integrable_indicator_iff hK'_comp.isClosed.measurableSet).mpr
              (integrableOn_const (by rw [hK'_μTear]; exact htearK'_fin.ne)))
            (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ K'
          · dsimp only
            rw [Set.indicator_of_mem hx,
              show f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 -
                χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 =
                (f x - χ x) * (‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) by ring,
              abs_mul, abs_sub_comm]
            exact mul_le_mul (hχ_close x) (hS_bound x) (abs_nonneg _) hε.le
          · dsimp only
            rw [Set.indicator_of_notMem hx,
              image_eq_zero_of_notMem_tsupport (fun hm => hx (hf_K' hm)),
              image_eq_zero_of_notMem_tsupport (fun hm => hx (hχ_K' hm))]
            simp
      _ = (μTear K').toReal * (ε * (M_jump * ‖v‖ ^ 2)) := by
          rw [integral_indicator_const _ hK'_comp.isClosed.measurableSet, smul_eq_mul, Measure.real]
      _ = ε * (M_jump * ‖v‖ ^ 2 *
            ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (tear g.Ω g.G g.Y ∩ K')).toReal) := by
          rw [hK'_μTear]; ring
  have htotal : |∫ x, f x ∂μv -
      ((∫ x in (hStruct.bulkOpen : Set _),
          f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
       (∫ x in tear g.Ω g.G g.Y,
          f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))))| ≤ ε * C_err := by
    have hsplit : ∫ x, f x ∂μv -
        ((∫ x in (hStruct.bulkOpen : Set _),
            f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
         (∫ x in tear g.Ω g.G g.Y,
            f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) =
        (∫ x, f x ∂μv - ∫ x, χ x ∂μv) -
        ((∫ x in (hStruct.bulkOpen : Set _),
            f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) -
         (∫ x in (hStruct.bulkOpen : Set _),
            χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)) -
        ((∫ x in tear g.Ω g.G g.Y,
            f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
         (∫ x in tear g.Ω g.G g.Y,
            χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
      linarith [hχ_eq]
    rw [hsplit]
    set t1 : ℝ := ∫ x, f x ∂μv - ∫ x, χ x ∂μv
    set t2 : ℝ :=
      (∫ x in (hStruct.bulkOpen : Set _),
          f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) -
       (∫ x in (hStruct.bulkOpen : Set _),
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)
    set t3 : ℝ :=
      (∫ x in tear g.Ω g.G g.Y,
          f x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
       (∫ x in tear g.Ω g.G g.Y,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
    calc
      |t1 - t2 - t3| ≤ |t1 - t2| + |t3| := abs_sub _ _
      _ ≤ |t1| + |t2| + |t3| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ ε * (μv K').toReal + ε * (Lam * ‖v‖ ^ 2 * (volume K').toReal) +
            ε * (M_jump * ‖v‖ ^ 2 *
              ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                (tear g.Ω g.G g.Y ∩ K')).toReal) :=
          add_le_add (add_le_add hdiff_μv hdiff_bulk) hdiff_tear
      _ = ε * C_err := by dsimp only [C_err]; ring
  exact htotal.trans ((mul_le_mul_of_nonneg_left (by linarith) hε.le).trans_eq
    (div_mul_cancel₀ δ (by positivity)))

/-- For any vector test field `ψ ∈ 𝓓(U_reg, ℝ^d)`, the distributional Hessian pairing
`∫ (1/ρ) (ψ ⊗ ψ) : d D²φ` splits into the exact bulk + tear quadratic form `q_V(ψ)`. -/
private lemma distHessianPairing_outer_eq_jump {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (ψ : 𝓓(regularDomain hStruct, EuclideanSpace ℝ (Fin d))) :
    distHessianPairing (Opens.interior S.Ω) φ hφ_conv
      (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) =
      (∫ x in (hStruct.bulkOpen : Set _),
        (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume) +
      (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        (S.ρ x)⁻¹ * ‖hStruct.toTearGeometry.jumpGradPhi x‖ *
          ⟪ψ x, hStruct.toTearGeometry.tearNormal x⟫ ^ 2
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  obtain ⟨_, M_jump, _, hM_pos, hM_bound, _⟩ := exists_jumpGradPhi_bounds hStruct
  obtain ⟨hjump_meas, hnorm_meas⟩ := aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b
  have hA_cont : ∀ a b : Fin d, Continuous (fun x => A x a b) := by
    intro a b
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (regularDomain hStruct : Set _)
    · have hρ_at : ContinuousAt (fun y => (S.ρ y)⁻¹) x := by
        have hsub : (regularDomain hStruct : Set _) ⊆ S.Ω :=
          (regularDomain_subset_interior hStruct).trans interior_subset
        have hmem : S.Ω ∈ 𝓝 x :=
          Filter.mem_of_superset ((regularDomain hStruct).isOpen.mem_nhds hx) hsub
        exact (S.continuousOn_ρ.continuousAt hmem).inv₀ (S.pos_ρ x (hsub hx)).ne'
      have hψ_at : ContinuousAt (fun y => (ψ y).ofLp a * (ψ y).ofLp b) x :=
        (((EuclideanSpace.proj a).continuous.comp ψ.contDiff.continuous).mul
          ((EuclideanSpace.proj b).continuous.comp ψ.contDiff.continuous)).continuousAt
      exact hρ_at.mul hψ_at
    · have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (ψ.tsupport_subset hm)
      have hopen : IsOpen (tsupport (ψ : _ → _))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev : (fun y => A y a b) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [A, h0]
      exact continuousAt_const.congr hev.symm
  have hA_tsupp : ∀ a b : Fin d, tsupport (fun x => A x a b) ⊆ tsupport (ψ : _ → _) := by
    intro a b
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    apply subset_tsupport (ψ : _ → _)
    intro h0
    exact hx (by simp [A, h0])
  have hA_supp : ∀ a b : Fin d, HasCompactSupport (fun x => A x a b) := fun a b =>
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
      ((subset_tsupport _).trans (hA_tsupp a b))
  have hA_sub : ∀ a b : Fin d,
      tsupport (fun x => A x a b) ⊆ (regularDomain hStruct : Set _) := fun a b =>
    (hA_tsupp a b).trans ψ.tsupport_subset
  have hpair_eval : ∀ a b : Fin d,
      ((∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
          (EuclideanSpace.single a 1 + EuclideanSpace.single b 1))) -
       (∫ x, A x a b ∂(distSecondDerivMeasure (Opens.interior S.Ω) φ hφ_conv
          (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)))) =
      ((∫ x in (hStruct.bulkOpen : Set _),
          A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ ∂volume) -
       (∫ x in (hStruct.bulkOpen : Set _),
          A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫ ∂volume)) +
      ((∫ x in tear g.Ω g.G g.Y,
          A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
              g.tearNormal x⟫ ^ 2 ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
       (∫ x in tear g.Ω g.G g.Y,
          A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
              g.tearNormal x⟫ ^ 2 ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
    intro a b
    rw [integral_distSecondDerivMeasure_eq_jump hd S hφ_conv hStruct _
        (hA_cont a b) (hA_supp a b) (hA_sub a b),
      integral_distSecondDerivMeasure_eq_jump hd S hφ_conv hStruct _
        (hA_cont a b) (hA_supp a b) (hA_sub a b)]
    ring
  -- Integrability of each polarized term on `bulkOpen` and `tear`.
  set Kψ := tsupport (ψ : _ → _)
  have hKψ_comp : IsCompact Kψ := ψ.hasCompactSupport
  have hKψ_sub : Kψ ⊆ (regularDomain hStruct : Set _) := ψ.tsupport_subset
  have htearKψ_fin : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (tear g.Ω g.G g.Y ∩ Kψ) < ⊤ :=
    (hausdorff_tear_inter_compact_lt_top hd hStruct hKψ_comp hKψ_sub).2
  have hbulk_term_int : ∀ (a b : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      Integrable (fun x => A x a b * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) := by
    intro a b v
    obtain ⟨B, hB⟩ := (hKψ_comp.image (hA_cont a b)).isBounded.subset_closedBall (0 : ℝ)
    have hH_meas : AEStronglyMeasurable
        (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) := by
      have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
          fun x => ∑ p : Fin d, ∑ q : Fin d,
            v.ofLp p * hessianMatrix φ x p q * v.ofLp q := by
        ext x
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
          (aestronglyMeasurable_const.mul
            ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) p q).aestronglyMeasurable).mul
              aestronglyMeasurable_const
    have hdom : Integrable (Kψ.indicator (fun _ => max B 0 * (Lam * ‖v‖ ^ 2)))
        (volume.restrict (hStruct.bulkOpen : Set _)) :=
      (integrable_indicator_iff hKψ_comp.isClosed.measurableSet).mpr
        (integrableOn_const (((Measure.restrict_apply_le _ _).trans_lt hKψ_comp.measure_lt_top).ne))
    refine hdom.mono' ((hA_cont a b).aestronglyMeasurable.mul hH_meas) ?_
    filter_upwards [hStruct.hessian_bounds_ae] with x hxH
    by_cases hx : x ∈ Kψ
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hB' : |A x a b| ≤ max B 0 := by
        have hm := mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left B 0)
      have hpsd : (hessianMatrix φ x).PosSemidef := by
        have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hxH.2.1
        have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
        simpa [sub_add_cancel] using h1.add h2
      have hHbd : |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ≤ Lam * ‖v‖ ^ 2 := by
        calc
          |⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫|
            ≤ ‖v‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x) v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * (Lam * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (norm_toEuclideanLin_le_of_loewner hLam_pos.le hxH.1 hpsd hxH.2.2 v) (norm_nonneg v)
          _ = Lam * ‖v‖ ^ 2 := by ring
      exact mul_le_mul hB' hHbd (abs_nonneg _) (le_max_right B 0)
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hA_tsupp a b hm)), zero_mul, norm_zero]
  have htear_term_int : ∀ (a b : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      Integrable (fun x => A x a b * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) μTear := by
    intro a b v
    obtain ⟨B, hB⟩ := (hKψ_comp.image (hA_cont a b)).isBounded.subset_closedBall (0 : ℝ)
    have hKψ_μTear : μTear Kψ < ⊤ := by
      dsimp only [μTear]
      rw [Measure.restrict_apply hKψ_comp.isClosed.measurableSet, Set.inter_comm]
      exact htearKψ_fin
    have hdom : Integrable (Kψ.indicator (fun _ => max B 0 * (M_jump * ‖v‖ ^ 2))) μTear :=
      (integrable_indicator_iff hKψ_comp.isClosed.measurableSet).mpr
        (integrableOn_const hKψ_μTear.ne)
    have hmeas : AEStronglyMeasurable
        (fun x => A x a b * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) μTear := by
      have heq : (fun x => A x a b * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) =
          fun x => A x a b * (‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) := by ext x; ring
      rw [heq]
      exact (hA_cont a b).aestronglyMeasurable.mul
        (hjump_meas.norm.mul ((continuous_inner.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk hnorm_meas)).pow 2))
    refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Kψ
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        show A x a b * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2 =
          A x a b * (‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2) by ring, abs_mul]
      have hB' : |A x a b| ≤ max B 0 := by
        have hm := mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left B 0)
      have hnorm_n : ‖g.tearNormal x‖ ≤ 1 := by
        by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
        · rw [g.norm_tearNormal hreg]
        · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
      have hsq : ⟪v, g.tearNormal x⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : |⟪v, g.tearNormal x⟫| ≤ ‖v‖ := by
          calc
            |⟪v, g.tearNormal x⟫| ≤ ‖v‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hnorm_n (norm_nonneg v)
            _ = ‖v‖ := mul_one _
        nlinarith [sq_abs ⟪v, g.tearNormal x⟫, abs_nonneg ⟪v, g.tearNormal x⟫, norm_nonneg v]
      have hSbd : |‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2| ≤ M_jump * ‖v‖ ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact mul_le_mul (hM_bound x) hsq (sq_nonneg _) hM_pos.le
      exact mul_le_mul hB' hSbd (abs_nonneg _) (le_max_right B 0)
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hA_tsupp a b hm)), zero_mul, zero_mul,
        norm_zero]
  -- Evaluate `distHessianPairing` by separating the bulk and tear double sums and polarizing.
  have hpair_def : distHessianPairing (Opens.interior S.Ω) φ hφ_conv A =
      (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (((∫ x in (hStruct.bulkOpen : Set _),
            A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ ∂volume) -
          (∫ x in (hStruct.bulkOpen : Set _),
            A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫ ∂volume)) +
         ((∫ x in tear g.Ω g.G g.Y,
            A x a b * ‖g.jumpGradPhi x‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
                g.tearNormal x⟫ ^ 2 ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
          (∫ x in tear g.Ω g.G g.Y,
            A x a b * ‖g.jumpGradPhi x‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
                g.tearNormal x⟫ ^ 2 ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))))) := by
    unfold distHessianPairing
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpair_eval a b
  change distHessianPairing (Opens.interior S.Ω) φ hφ_conv A = _
  rw [hpair_def]
  simp_rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · -- Bulk polarization
    have hdiff_int : ∀ a b : Fin d, Integrable (fun x =>
        A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
        A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
          Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) := fun a b =>
      (hbulk_term_int a b _).sub (hbulk_term_int a b _)
    have hsub_int : ∀ a b : Fin d,
        (∫ x in (hStruct.bulkOpen : Set _),
          A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ ∂volume) -
        (∫ x in (hStruct.bulkOpen : Set _),
          A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫ ∂volume) =
        ∫ x in (hStruct.bulkOpen : Set _),
          (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume := fun a b =>
      (integral_sub (hbulk_term_int a b _) (hbulk_term_int a b _)).symm
    simp_rw [hsub_int]
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, ∫ x in (hStruct.bulkOpen : Set _),
          (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume =
        ∫ x in (hStruct.bulkOpen : Set _), ∑ b : Fin d,
          (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) ∂volume := fun a =>
      (integral_finsetSum _ fun b _ => hdiff_int a b).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hdiff_int a b,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hStruct.hessian_bounds_ae] with x hx
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hx.1
    have hpol_pt : ∀ a b : Fin d,
        (1 / 4 : ℝ) *
          (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
           ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
              Matrix.toEuclideanLin (hessianMatrix φ x)
                (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
          hessianMatrix φ x a b := by
      intro a b
      have h4 :
          (1 / 4 : ℝ) *
            (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
                Matrix.toEuclideanLin (hessianMatrix φ x)
                  (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
             ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
                Matrix.toEuclideanLin (hessianMatrix φ x)
                  (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
            ⟪EuclideanSpace.single a (1 : ℝ),
              Matrix.toEuclideanLin (hessianMatrix φ x) (EuclideanSpace.single b 1)⟫ := by
        rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
          inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm (Matrix.toEuclideanLin (hessianMatrix φ x)
            (EuclideanSpace.single a (1 : ℝ))) (EuclideanSpace.single b 1),
          hsym (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)]
        ring
      rw [h4, EuclideanSpace.inner_single_left, toEuclideanLin_ofLp]
      simp [EuclideanSpace.single]
    rw [Finset.mul_sum]
    have hlhs : ∑ a : Fin d, (1 / 4 : ℝ) * ∑ b : Fin d,
        (A x a b * ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 + EuclideanSpace.single b 1)⟫ -
         A x a b * ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
            Matrix.toEuclideanLin (hessianMatrix φ x)
              (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)⟫) =
        ∑ a : Fin d, ∑ b : Fin d, A x a b * hessianMatrix φ x a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_sub, ← mul_left_comm, hpol_pt a b]
    rw [hlhs]
    simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · -- Tear polarization
    have hdiff_int : ∀ a b : Fin d, Integrable (fun x =>
        A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
        A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2)
        μTear := fun a b => (htear_term_int a b _).sub (htear_term_int a b _)
    have hsub_int : ∀ a b : Fin d,
        (∫ x, A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2
          ∂μTear) -
        (∫ x, A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2
          ∂μTear) =
        ∫ x, (A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
         A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2)
          ∂μTear := fun a b => (integral_sub (htear_term_int a b _) (htear_term_int a b _)).symm
    change (1 / 4 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        ((∫ x, _ ∂μTear) - (∫ x, _ ∂μTear)) = ∫ x, _ ∂μTear
    simp_rw [hsub_int]
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, ∫ x,
          (A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
           A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2)
          ∂μTear =
        ∫ x, ∑ b : Fin d,
          (A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
           A x a b * ‖g.jumpGradPhi x‖ *
            ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2)
          ∂μTear := fun a => (integral_finsetSum _ fun b _ => hdiff_int a b).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hdiff_int a b,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hpol_n : ∀ a b : Fin d,
        (1 / 4 : ℝ) *
          (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
           ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2) =
          (g.tearNormal x).ofLp a * (g.tearNormal x).ofLp b := by
      intro a b
      rw [inner_add_left, inner_sub_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul, one_mul]
      ring
    dsimp only
    rw [Finset.mul_sum]
    have hlhs : ∑ a : Fin d, (1 / 4 : ℝ) * ∑ b : Fin d,
        (A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
         A x a b * ‖g.jumpGradPhi x‖ *
          ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2) =
        ∑ a : Fin d, ∑ b : Fin d,
          A x a b * ‖g.jumpGradPhi x‖ * ((g.tearNormal x).ofLp a * (g.tearNormal x).ofLp b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfac :
          (1 / 4 : ℝ) *
            (A x a b * ‖g.jumpGradPhi x‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
             A x a b * ‖g.jumpGradPhi x‖ *
              ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2) =
          A x a b * ‖g.jumpGradPhi x‖ *
            ((1 / 4 : ℝ) *
              (⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b 1, g.tearNormal x⟫ ^ 2 -
               ⟪EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1,
                 g.tearNormal x⟫ ^ 2)) := by ring
      rw [hfac, hpol_n a b]
    rw [hlhs]
    simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end HessianEvaluation

/-! ## Section 3: Generic Smooth Test-Function Density & Step 1 (`u ∈ H¹(int Ω \ Σ)`) -/

section DensityAndStep1

/-- Generic density of `𝓓(U, ℝ^d)` in `L²(μ; ℝ^d)` for any bounded open set `U ⊂ ℝ^d` and any
finite Borel measure `μ` supported in `U` (`μ Uᶜ = 0`), proved purely from Mathlib's
`MemLp.exist_eLpNorm_sub_le` and smooth bump cutoffs (`exists_testFun_eq_one_on_compact`). -/
private lemma exists_testFun_eLpNorm_sub_le {d : ℕ} [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_compl : μ (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)),
      eLpNorm (fun x => ψ x - f x) 2 μ ≤ ENNReal.ofReal ε := by
  let Uset : Set (EuclideanSpace ℝ (Fin d)) := (U : Set (EuclideanSpace ℝ (Fin d)))
  let Uc : Set (EuclideanSpace ℝ (Fin d)) := Usetᶜ
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hclU_comp : IsCompact (closure Uset) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset isClosed_closure
      (closure_minimal hR Metric.isClosed_closedBall)
  have hcompl_ne : Uc.Nonempty := by
    let p : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    refine ⟨p, fun hp => ?_⟩
    have hp_norm : ‖p‖ ≤ R := mem_closedBall_zero_iff.mp (hR hp)
    have hnorm_p : ‖p‖ = max R 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max R 0 + 1)]
    linarith [le_max_left R 0]
  -- Step A: Compact exhaustion `K n ⊆ U` with `eLpNorm ((K n).indicator f - f) 2 μ ≤ ε / 2`.
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    { x ∈ closure Uset | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist x Uc }
  have hK_closed : ∀ n, IsClosed (K n) := fun n =>
    isClosed_closure.inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt Uc))
  have hK_comp : ∀ n, IsCompact (K n) := fun n =>
    hclU_comp.of_isClosed_subset (hK_closed n) fun _ hx => hx.1
  have hK_sub : ∀ n, K n ⊆ Uset := by
    intro n x hx
    by_contra hnot
    have h0 : Metric.infDist x Uc = 0 := Metric.infDist_zero_of_mem hnot
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hx.2]
  have hK_tend : Tendsto (fun n => ∫ x, ‖f x - (K n).indicator f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hbound_int : Integrable (fun x => ‖f x‖ ^ 2) μ :=
      (hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun x => by simp)
    rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) ?_ hbound_int ?_ ?_
    · intro n
      have hind_meas : AEStronglyMeasurable ((K n).indicator f) μ :=
        hf.aestronglyMeasurable.indicator (hK_closed n).measurableSet
      exact ((hf.aestronglyMeasurable.sub hind_meas).norm).pow 2
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · have hmemU : ∀ᵐ x ∂μ, x ∈ Uset := by rw [ae_iff]; exact hμ_compl
      filter_upwards [hmemU] with x hx
      have hpos : 0 < Metric.infDist x Uc := by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp U.isOpen x hx
        refine hr_pos.trans_le ((Metric.le_infDist hcompl_ne).mpr fun y hy => ?_)
        by_contra hlt
        push Not at hlt
        exact hy (hr_sub (by rwa [Metric.mem_ball, dist_comm]))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hxK : x ∈ K n := by
        refine ⟨subset_closure hx, ?_⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact hle.trans hN.le
      simp [Set.indicator_of_mem hxK]
  rw [Metric.tendsto_atTop] at hK_tend
  obtain ⟨N, hN⟩ := hK_tend ((ε / 2) ^ 2) (by positivity)
  have hN_sq : ∫ x, ‖(K N).indicator f x - f x‖ ^ 2 ∂μ ≤ (ε / 2) ^ 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    have heq : (fun x => ‖(K N).indicator f x - f x‖ ^ 2) =
        fun x => ‖f x - (K N).indicator f x‖ ^ 2 :=
      funext fun x => by rw [norm_sub_rev]
    rw [heq]
    exact h.le
  set fKN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := (K N).indicator f
  have hfK_mem : MemLp fKN 2 μ :=
    hf.indicator (hK_closed N).measurableSet.nullMeasurableSet
  have heLp_K : eLpNorm (fun x => fKN x - f x) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    have hdiff_mem : MemLp (fun x => fKN x - f x) 2 μ := hfK_mem.sub hf
    have hsq_eq : (eLpNorm (fun x => fKN x - f x) 2 μ).toReal ^ 2 =
        ∫ x, ‖fKN x - f x‖ ^ 2 ∂μ := by
      have h1 : ‖hdiff_mem.toLp‖ = (eLpNorm (fun x => fKN x - f x) 2 μ).toReal :=
        Lp.norm_toLp _ hdiff_mem
      rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    have htoReal : (eLpNorm (fun x => fKN x - f x) 2 μ).toReal ≤ ε / 2 :=
      (sq_le_sq₀ ENNReal.toReal_nonneg (half_pos hε).le).mp (hsq_eq.trans_le hN_sq)
    rw [← ENNReal.ofReal_toReal hdiff_mem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal htoReal
  -- Step B: Smooth cutoff `η ∈ 𝓓(U, ℝ)` with `0 ≤ η ≤ 1`, `η = 1` on `K N`.
  obtain ⟨η, hη_bounds, hη_one⟩ := exists_testFun_eq_one_on_compact U (hK_comp N) (hK_sub N)
  -- Step C: Approximate `fKN` in `L²(μ)` by `g ∈ C_c^∞(ℝ^d; ℝ^d)` and multiply by `η`.
  obtain ⟨g_sm, _, hg_diff, hg_close⟩ :=
    hfK_mem.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) (half_pos hε)
  let ψfun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => η x • g_sm x
  have hψ_supp : Function.support ψfun ⊆ tsupport (η : _ → ℝ) := by
    intro x hx
    apply subset_tsupport (η : _ → ℝ)
    intro h0
    exact hx (by simp [ψfun, h0])
  have hψ_tsupp : tsupport ψfun ⊆ tsupport (η : _ → ℝ) :=
    closure_minimal hψ_supp (isClosed_tsupport _)
  let ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    ⟨ψfun, η.contDiff.smul hg_diff,
      HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport hψ_supp,
      hψ_tsupp.trans η.tsupport_subset⟩
  refine ⟨ψ, ?_⟩
  have hpt_le : ∀ x, ‖ψ x - fKN x‖ ≤ ‖(fKN - g_sm) x‖ := by
    intro x
    change ‖η x • g_sm x - fKN x‖ ≤ ‖fKN x - g_sm x‖
    have hη_fix : η x • fKN x = fKN x := by
      by_cases hx : x ∈ K N
      · rw [hη_one x hx, one_smul]
      · simp only [fKN, Set.indicator_of_notMem hx, smul_zero]
    calc
      ‖η x • g_sm x - fKN x‖
        = ‖η x • (g_sm x - fKN x)‖ := by rw [smul_sub, hη_fix]
      _ = |η x| * ‖g_sm x - fKN x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖g_sm x - fKN x‖ := by
          rw [abs_of_nonneg (hη_bounds x).1]
          exact mul_le_mul_of_nonneg_right (hη_bounds x).2 (norm_nonneg _)
      _ = ‖fKN x - g_sm x‖ := by rw [one_mul, norm_sub_rev]
  have heLp_ψ : eLpNorm (fun x => ψ x - fKN x) 2 μ ≤ ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono (ψ.contDiff.continuous.aestronglyMeasurable.sub hfK_mem.aestronglyMeasurable)
      hpt_le).trans hg_close
  have hsplit : (fun x => ψ x - f x) =
      (fun x => ψ x - fKN x) + fun x => fKN x - f x := by
    ext x; simp
  calc
    eLpNorm (fun x => ψ x - f x) 2 μ
      ≤ eLpNorm (fun x => ψ x - fKN x) 2 μ + eLpNorm (fun x => fKN x - f x) 2 μ := by
        rw [hsplit]
        exact eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add heLp_ψ heLp_K
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Step 1 (`sections/discontinuoustransport.tex:183-200`):**
If `Q̃(u) < ∞`, then `u ∈ H¹(int Ω \ Σ)` (`sobolevH1On S hStruct.bulkOpen`). -/
private lemma mem_sobolevH1On_bulk_of_dualLowerForm_lt_top {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {u : Lp ℝ 2 S.μ}
    (hfin : dualLowerForm S φ hφ_conv u < ⊤) :
    u ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq := by
  have : NeZero d := ⟨by omega⟩
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  set M : ℝ := (dualLowerForm S φ hφ_conv u).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hu_mem : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict S.Ω) :=
    S.memLp_volume_of_memLp_μ (Lp.memLp u)
  let E := Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)
  let toLpBulk : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)) → E := fun ψ =>
    have hm : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict S.Ω) := by
      rw [← hStruct.volume_restrict_bulkOpen_eq]
      exact testFunction_memLp_restrict hStruct.bulkOpen ψ
    hm.toLp ψ
  have htoLp_coeFn : ∀ ψ, (toLpBulk ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict S.Ω] ψ := fun ψ => MemLp.coeFn_toLp _
  have htoLp_add : ∀ ψ₁ ψ₂, toLpBulk (ψ₁ + ψ₂) = toLpBulk ψ₁ + toLpBulk ψ₂ := by
    intro ψ₁ ψ₂
    apply Lp.ext
    filter_upwards [htoLp_coeFn (ψ₁ + ψ₂), Lp.coeFn_add (toLpBulk ψ₁) (toLpBulk ψ₂),
      htoLp_coeFn ψ₁, htoLp_coeFn ψ₂] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  have htoLp_smul : ∀ (c : ℝ) ψ, toLpBulk (c • ψ) = c • toLpBulk ψ := by
    intro c ψ
    apply Lp.ext
    filter_upwards [htoLp_coeFn (c • ψ), Lp.coeFn_smul c (toLpBulk ψ), htoLp_coeFn ψ]
      with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl
  let ell : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun ψ => -∫ x in S.Ω, u x * vecDiv ψ x ∂volume
  have hvecDiv_add : ∀ (ψ₁ ψ₂ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d))) x,
      vecDiv (⇑(ψ₁ + ψ₂)) x = vecDiv ψ₁ x + vecDiv ψ₂ x := by
    intro ψ₁ ψ₂ x
    have h1 : ContDiff ℝ 1 (ψ₁ : _ → _) :=
      ψ₁.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have h2 : ContDiff ℝ 1 (ψ₂ : _ → _) :=
      ψ₂.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hfd : fderiv ℝ (fun y => ψ₁ y + ψ₂ y) x =
        fderiv ℝ (ψ₁ : _ → _) x + fderiv ℝ (ψ₂ : _ → _) x :=
      ((h1.differentiable one_ne_zero x).hasFDerivAt.add
        (h2.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change vecDiv (fun y => ψ₁ y + ψ₂ y) x = _
    rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfd, add_apply, PiLp.add_apply]
  have hvecDiv_smul : ∀ (c : ℝ) (ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d))) x,
      vecDiv (⇑(c • ψ)) x = c * vecDiv ψ x := by
    intro c ψ x
    have h1 : ContDiff ℝ 1 (ψ : _ → _) :=
      ψ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hfd : fderiv ℝ (fun y => c • ψ y) x = c • fderiv ℝ (ψ : _ → _) x :=
      ((h1.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv
    change vecDiv (fun y => c • ψ y) x = _
    rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfd, smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hell_add : ∀ ψ₁ ψ₂, ell (ψ₁ + ψ₂) = ell ψ₁ + ell ψ₂ := by
    intro ψ₁ ψ₂
    dsimp only [ell]
    have hint : ∀ ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)),
        IntegrableOn (fun x => u x * vecDiv ψ x) S.Ω volume := fun ψ => by
      have h1 : MemLp (vecDiv (ψ : _ → _)) 2 (volume.restrict S.Ω) := by
        rw [← hStruct.volume_restrict_bulkOpen_eq]
        exact testFunction_vecDiv_memLp_restrict hStruct.bulkOpen ψ
      exact hu_mem.integrable_mul h1
    have hcongr : ∫ x in S.Ω, u x * vecDiv (⇑(ψ₁ + ψ₂)) x ∂volume =
        ∫ x in S.Ω, (u x * vecDiv ψ₁ x + u x * vecDiv ψ₂ x) ∂volume :=
      setIntegral_congr_fun S.measurableSet_Ω fun x _ => by rw [hvecDiv_add ψ₁ ψ₂ x, mul_add]
    rw [hcongr, integral_add (hint ψ₁) (hint ψ₂)]
    ring
  have hell_smul : ∀ (c : ℝ) ψ, ell (c • ψ) = c * ell ψ := by
    intro c ψ
    dsimp only [ell]
    have hcongr : ∫ x in S.Ω, u x * vecDiv (⇑(c • ψ)) x ∂volume =
        ∫ x in S.Ω, c * (u x * vecDiv ψ x) ∂volume :=
      setIntegral_congr_fun S.measurableSet_Ω fun x _ => by rw [hvecDiv_smul c ψ x]; ring
    rw [hcongr, integral_const_mul]
    ring
  -- Bound the Hessian pairing for `ψ ∈ 𝓓(bulkOpen, ℝ^d)` by `(Lam / ρ_-) ‖ψ‖_{L²(Ω)}²`.
  have hle_M : ∀ ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)),
      2 * ell ψ - (Lam / S.rhoMin) * ‖toLpBulk ψ‖ ^ 2 ≤ M := by
    intro ψ
    let ψ_reg : 𝓓(regularDomain hStruct, EuclideanSpace ℝ (Fin d)) :=
      embedTestFun (bulkOpen_subset_regularDomain hStruct) ψ
    let ψ_int : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) :=
      embedTestFun hStruct.bulkOpen_subset_interior ψ
    have hsup : ENNReal.ofReal (-2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
        distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b)) ≤
        dualLowerForm S φ hφ_conv u :=
      le_iSup (fun ψ' : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (-2 * (∫ x in S.Ω, u x * vecDiv ψ' x ∂volume) -
          distHessianPairing (Opens.interior S.Ω) φ hφ_conv
            (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ' x).ofLp a * (ψ' x).ofLp b))) ψ_int
    have hreal : -2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
        distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) ≤ M := by
      by_cases hneg : -2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
          distHessianPairing (Opens.interior S.Ω) φ hφ_conv
            (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) ≤ 0
      · exact hneg.trans hM_nn
      · push Not at hneg
        have h2 := ENNReal.toReal_mono hfin.ne hsup
        rwa [ENNReal.toReal_ofReal hneg.le] at h2
    have hpair : distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) =
        (∫ x in (hStruct.bulkOpen : Set _),
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume) +
        (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
          (S.ρ x)⁻¹ * ‖hStruct.toTearGeometry.jumpGradPhi x‖ *
            ⟪ψ x, hStruct.toTearGeometry.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) :=
      distHessianPairing_outer_eq_jump hd S hφ_conv hStruct ψ_reg
    have htear0 : ∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
          hStruct.toTearGeometry.Y,
        (S.ρ x)⁻¹ * ‖hStruct.toTearGeometry.jumpGradPhi x‖ *
          ⟪ψ x, hStruct.toTearGeometry.tearNormal x⟫ ^ 2
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
      have h0 : ∀ x ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
          hStruct.toTearGeometry.Y,
          (S.ρ x)⁻¹ * ‖hStruct.toTearGeometry.jumpGradPhi x‖ *
            ⟪ψ x, hStruct.toTearGeometry.tearNormal x⟫ ^ 2 = 0 := by
        intro x hx
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => (ψ.tsupport_subset hm).2 hx
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]
        ring
      exact setIntegral_eq_zero_of_forall_eq_zero h0
    have hpair_eq : distHessianPairing (Opens.interior S.Ω) φ hφ_conv
        (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) =
        ∫ x in (hStruct.bulkOpen : Set _),
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume := by
      rw [hpair, htear0, add_zero]
    have hpair_le : ∫ x in (hStruct.bulkOpen : Set _),
        (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume ≤
        (Lam / S.rhoMin) * ‖toLpBulk ψ‖ ^ 2 := by
      have hnorm_sq : ‖toLpBulk ψ‖ ^ 2 = ∫ x in (hStruct.bulkOpen : Set _), ‖ψ x‖ ^ 2 ∂volume := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : ∫ a in S.Ω, ⟪(toLpBulk ψ) a, (toLpBulk ψ) a⟫ ∂volume =
            ∫ a in S.Ω, ‖ψ a‖ ^ 2 ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [htoLp_coeFn ψ] with x hx
          rw [hx, real_inner_self_eq_norm_sq]
        rw [h1, ← hStruct.volume_restrict_bulkOpen_eq]
      rw [hnorm_sq, ← integral_const_mul]
      have hψ_sq : Integrable (fun x => ‖ψ x‖ ^ 2)
          (volume.restrict (hStruct.bulkOpen : Set _)) :=
        ((testFunction_memLp_restrict hStruct.bulkOpen ψ).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top).congr (ae_of_all _ fun x => by simp)
      have hH_meas : AEStronglyMeasurable
          (fun x => (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫)
          (volume.restrict (hStruct.bulkOpen : Set _)) := by
        have hfun : (fun x => ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫) =
            fun x => ∑ a : Fin d, ∑ b : Fin d,
              (ψ x).ofLp a * hessianMatrix φ x a b * (ψ x).ofLp b := by
          ext x
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hinv_m : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹)
            (volume.restrict (hStruct.bulkOpen : Set _)) := by
          rw [hStruct.volume_restrict_bulkOpen_eq]
          exact (S.continuousOn_ρ.inv₀ fun x hx => (S.pos_ρ x hx).ne').aestronglyMeasurable
            S.measurableSet_Ω
        refine hinv_m.mul ?_
        rw [hfun]
        refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun b _ => ?_
        exact (((EuclideanSpace.proj a).continuous.comp
            ψ.contDiff.continuous).aestronglyMeasurable.mul
          ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) a b).aestronglyMeasurable).mul
          ((EuclideanSpace.proj b).continuous.comp ψ.contDiff.continuous).aestronglyMeasurable
      have hpt : ∀ᵐ x ∂volume.restrict (hStruct.bulkOpen : Set _),
          ‖(S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫‖ ≤
            (Lam / S.rhoMin) * ‖ψ x‖ ^ 2 := by
        filter_upwards [ae_restrict_mem hStruct.bulkOpen.isOpen.measurableSet,
          hStruct.hessian_bounds_ae] with x hxB hxH
        have hxΩ : x ∈ S.Ω := interior_subset hxB.1
        have hpsd : (hessianMatrix φ x).PosSemidef := by
          have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
            hxH.2.1
          have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
            Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
          simpa [sub_add_cancel] using h1.add h2
        have hinv : (S.ρ x)⁻¹ ≤ S.rhoMin⁻¹ := inv_anti₀ S.rhoMin_pos (S.rhoMin_le hxΩ)
        have hnorm := norm_toEuclideanLin_le_of_loewner hLam_pos.le hxH.1 hpsd hxH.2.2 (ψ x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (S.pos_ρ x hxΩ))]
        calc
          (S.ρ x)⁻¹ * |⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫|
            ≤ S.rhoMin⁻¹ * (‖ψ x‖ * (Lam * ‖ψ x‖)) :=
              mul_le_mul hinv
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
                (abs_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
          _ = (Lam / S.rhoMin) * ‖ψ x‖ ^ 2 := by ring
      have hL_int : Integrable
          (fun x => (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫)
          (volume.restrict (hStruct.bulkOpen : Set _)) :=
        (hψ_sq.const_mul (Lam / S.rhoMin)).mono' hH_meas hpt
      refine integral_mono_ae hL_int (hψ_sq.const_mul (Lam / S.rhoMin)) ?_
      filter_upwards [hpt] with x hx
      exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hx)
    dsimp only [ell]
    rw [hpair_eq] at hreal
    linarith
  -- Boundedness of `ell` in `L²(Ω; ℝ^d)` via scaling `t • ψ`.
  set C := Real.sqrt (M * (Lam / S.rhoMin))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hell_bound : ∀ ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)),
      |ell ψ| ≤ C * ‖toLpBulk ψ‖ := by
    intro ψ
    have hquad : ∀ t : ℝ,
        0 ≤ ((Lam / S.rhoMin) * ‖toLpBulk ψ‖ ^ 2) * t ^ 2 - 2 * ell ψ * t + M := by
      intro t
      have ht := hle_M (t • ψ)
      rw [hell_smul t ψ, htoLp_smul t ψ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at ht
      linarith
    have hdisc := (quad_discriminant
      (mul_nonneg (div_nonneg hLam_pos.le S.rhoMin_pos.le) (sq_nonneg _)) hquad).1
    have hsq : (ell ψ) ^ 2 ≤ (C * ‖toLpBulk ψ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_nn (div_nonneg hLam_pos.le S.rhoMin_pos.le))]
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (mul_nonneg hC_nn (norm_nonneg _))] at habs
  -- Extend `ell` from the dense range of `toLpBulk` to a `StrongDual ℝ E` and apply Riesz.
  let ψLin : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] E :=
    { toFun := toLpBulk
      map_add' := htoLp_add
      map_smul' := fun c ψ => by rw [RingHom.id_apply]; exact htoLp_smul c ψ }
  let V_sub : Submodule ℝ E := LinearMap.range ψLin
  have hell_eq_of_eq : ∀ {ψ₁ ψ₂}, toLpBulk ψ₁ = toLpBulk ψ₂ → ell ψ₁ = ell ψ₂ := by
    intro ψ₁ ψ₂ heq
    have hdiff : toLpBulk (ψ₁ - ψ₂) = 0 := by
      rw [sub_eq_add_neg, htoLp_add, show -ψ₂ = (-1 : ℝ) • ψ₂ by simp, htoLp_smul, heq,
        neg_one_smul, add_neg_cancel]
    have hbd := hell_bound (ψ₁ - ψ₂)
    rw [hdiff, norm_zero, mul_zero] at hbd
    have h0 : ell (ψ₁ - ψ₂) = 0 := abs_nonpos_iff.mp hbd
    have hsub : ell (ψ₁ - ψ₂) = ell ψ₁ - ell ψ₂ := by
      rw [sub_eq_add_neg, hell_add, show -ψ₂ = (-1 : ℝ) • ψ₂ by simp, hell_smul]; ring
    linarith
  have hspec : ∀ v : V_sub, toLpBulk v.2.choose = v.1 := fun v => v.2.choose_spec
  let LV_lin : V_sub →ₗ[ℝ] ℝ :=
    { toFun := fun v => ell v.2.choose
      map_add' := fun v₁ v₂ => by
        have heq : toLpBulk (v₁ + v₂).2.choose = toLpBulk (v₁.2.choose + v₂.2.choose) := by
          rw [hspec (v₁ + v₂), htoLp_add, hspec v₁, hspec v₂]; rfl
        rw [hell_eq_of_eq heq, hell_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        have heq : toLpBulk (c • v).2.choose = toLpBulk (c • v.2.choose) := by
          rw [hspec (c • v), htoLp_smul, hspec v]; rfl
        rw [hell_eq_of_eq heq, hell_smul, smul_eq_mul] }
  have hLV_apply : ∀ ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)),
      LV_lin ⟨toLpBulk ψ, ⟨ψ, rfl⟩⟩ = ell ψ := fun ψ =>
    hell_eq_of_eq (hspec ⟨toLpBulk ψ, ⟨ψ, rfl⟩⟩)
  let LV : V_sub →L[ℝ] ℝ := LV_lin.mkContinuous C fun v => by
    change |ell v.2.choose| ≤ C * ‖(v : E)‖
    have h := hell_bound v.2.choose
    rwa [hspec v] at h
  have hV_dense : DenseRange V_sub.subtypeL := by
    rw [Metric.denseRange_iff]
    intro f r hr
    have hbulk_bdd : Bornology.IsBounded (hStruct.bulkOpen : Set _) :=
      S.isCompact_Ω.isBounded.subset (hStruct.bulkOpen_subset_interior.trans interior_subset)
    have hcompl0 : (volume.restrict S.Ω) (hStruct.bulkOpen : Set _)ᶜ = 0 := by
      rw [← hStruct.volume_restrict_bulkOpen_eq,
        Measure.restrict_apply hStruct.bulkOpen.isOpen.measurableSet.compl,
        Set.compl_inter_self, measure_empty]
    obtain ⟨ψ, hψ⟩ := exists_testFun_eLpNorm_sub_le hStruct.bulkOpen hbulk_bdd hcompl0
      (Lp.memLp f) (half_pos hr)
    refine ⟨⟨toLpBulk ψ, ⟨ψ, rfl⟩⟩, ?_⟩
    change dist f (toLpBulk ψ) < r
    rw [dist_comm, dist_eq_norm]
    have hnorm_le : ‖toLpBulk ψ - f‖ ≤ r / 2 := by
      rw [Lp.norm_def]
      have hcongr : eLpNorm (toLpBulk ψ - f) 2 (volume.restrict S.Ω) =
          eLpNorm (fun x => ψ x - f x) 2 (volume.restrict S.Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (toLpBulk ψ) f, htoLp_coeFn ψ] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [hcongr]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ).trans_eq
        (ENNReal.toReal_ofReal (half_pos hr).le)
    linarith
  have hV_unif : IsUniformInducing V_sub.subtypeL := Isometry.isUniformInducing fun _ _ => rfl
  let L : StrongDual ℝ E := LV.extend V_sub.subtypeL
  have hL_apply : ∀ ψ : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)), L (toLpBulk ψ) = ell ψ := by
    intro ψ
    have h1 := ContinuousLinearMap.extend_eq LV hV_dense hV_unif ⟨toLpBulk ψ, ⟨ψ, rfl⟩⟩
    simpa only [Submodule.subtypeL_apply, LV, LinearMap.mkContinuous_apply, hLV_apply] using h1
  let g_weak : E := (InnerProductSpace.toDual ℝ E).symm L
  refine ⟨g_weak, ?_, ?_, fun ψ => ?_⟩
  · rw [hStruct.volume_restrict_bulkOpen_eq]; exact hu_mem
  · rw [hStruct.volume_restrict_bulkOpen_eq]; exact Lp.memLp g_weak
  · rw [hStruct.volume_restrict_bulkOpen_eq]
    have hinner : ⟪g_weak, toLpBulk ψ⟫ = ell ψ := by
      have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := toLpBulk ψ) (y := L)
      change ⟪(InnerProductSpace.toDual ℝ E).symm L, toLpBulk ψ⟫ = ell ψ
      rw [h1, hL_apply ψ]
    rw [L2.inner_def] at hinner
    have hcongr : ∫ x in S.Ω, ⟪g_weak x, (toLpBulk ψ) x⟫ ∂volume =
        ∫ x in S.Ω, ⟪g_weak x, ψ x⟫ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [htoLp_coeFn ψ] with x hx
      rw [hx]
    rw [hcongr] at hinner
    exact hinner

end DensityAndStep1

/-! ## Section 4: Step 2 — Local `C^{1,1}` Chart IBP & Partition of Unity (`eq:jump-ibp`) -/

section Step2IBP

/-- Telescoping partition-of-unity identity without denominators:
`∑_{m < M} a_m ∏_{j < m} (1 - a_j) + ∏_{j < M} (1 - a_j) = 1`. -/
private lemma telescoping_sum_add_prod {M : ℕ} (a : Fin M → ℝ) :
    (∑ m : Fin M, a m * ∏ j ∈ Finset.univ.filter (· < m), (1 - a j)) +
      ∏ j : Fin M, (1 - a j) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hfilt_cast : ∀ i : Fin M,
        (∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 - a j)) =
          ∏ j ∈ Finset.univ.filter (· < i), (1 - a j.castSucc) := by
      intro i
      refine Finset.prod_bij (fun j hj => ⟨j.1, by
          have hlt : j.1 < i.1 := Finset.mem_filter.mp hj |>.2
          exact lt_trans hlt i.2⟩) ?_ ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro b hb
        refine ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (Finset.mem_filter.mp hb).2
      · intro j _
        rfl
    have hfilt_last :
        (∏ j ∈ Finset.univ.filter (· < Fin.last M), (1 - a j)) =
          ∏ j : Fin M, (1 - a j.castSucc) := by
      refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro b _
        exact ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      · intro _ _; rfl
    simp_rw [hfilt_cast]
    rw [hfilt_last]
    have hih := ih (fun i => a i.castSucc)
    linarith

private lemma vecDiv_add_smooth {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y => F y + G y) x = vecDiv F x + vecDiv G x := by
  have h1 : ContDiff ℝ 1 F := hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have h2 : ContDiff ℝ 1 G := hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hfd : fderiv ℝ (fun y => F y + G y) x = fderiv ℝ F x + fderiv ℝ G x :=
    ((h1.differentiable one_ne_zero x).hasFDerivAt.add
      (h2.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfd, add_apply, PiLp.add_apply]

private lemma vecDiv_finsetSum_smooth {d : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ m ∈ s, ContDiff ℝ ∞ (F m)) (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y => ∑ m ∈ s, F m y) x = ∑ m ∈ s, vecDiv (F m) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [vecDiv_eq_sum_fderiv]
    simp
  | @insert a t hat ih =>
    have hfun : (fun y => ∑ m ∈ insert a t, F m y) = fun y => F a y + ∑ m ∈ t, F m y :=
      funext fun y => Finset.sum_insert hat
    have hsum_cd : ContDiff ℝ ∞ (fun y => ∑ m ∈ t, F m y) :=
      ContDiff.sum fun m hm => hF m (Finset.mem_insert_of_mem hm)
    rw [hfun, vecDiv_add_smooth (hF a (Finset.mem_insert_self a t)) hsum_cd,
      ih (fun m hm => hF m (Finset.mem_insert_of_mem hm)), Finset.sum_insert hat]

/-- Single-chart trace `L²`-regularity and integration by parts
(`sections/discontinuoustransport.tex:208-222`):
on a `C^{1,1}` chart cylinder `C` around `x₀ ∈ Σ \ J`, `[u] ∈ L²(Σ ∩ C, μHE[d-1])`, and for every
`ψ ∈ 𝓓(C, ℝ^d)`, `-∫_Ω u (∇·ψ) dx = ∫_{bulk} ⟪gradU, ψ⟫ dx + ∫_{Σ ∩ C} [u] ⟪ψ, n⟫ dH^{d-1}`. -/
private lemma chart_ibp_and_memLp {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)
    {i j : Fin k} {r s₀ : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hc : IsLocalC11Chart hStruct.toTearGeometry x₀ i j r s₀ h Lh) :
    let g := hStruct.toTearGeometry
    let C := graphCylinder x₀ (g.tearNormal x₀) r s₀
    let gradU := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u
    MemLp (g.traceJump u.1) 2
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) ∧
    ∀ ψ : 𝓓(⟨C, isOpen_graphCylinder x₀ (g.tearNormal x₀) r s₀⟩, EuclideanSpace ℝ (Fin d)),
      - ∫ x in S.Ω, u.1 x * vecDiv ψ x ∂volume =
        (∫ x in (hStruct.bulkOpen : Set _), ⟪gradU x, ψ x⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y ∩ C, g.traceJump u.1 x * ⟪ψ x, g.tearNormal x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro g C gradU
  set u₀ := g.tearNormal x₀
  have hC_open : IsOpen C := isOpen_graphCylinder x₀ u₀ r s₀
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  set Cminus := { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
  set Cplus := { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
  have hCm_lip : IsBoundedLipschitzDomain Cminus := hc.isBoundedLipschitz_subGraph
  have hCp_lip : IsBoundedLipschitzDomain Cplus := hc.isBoundedLipschitz_superGraph
  have hCm_sub_bulk : Cminus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
    ⟨hStruct.componentRegion_subset_interior i (hc.subGraph_subset hy),
      fun htear => htear.2 (Set.mem_iUnion.mpr ⟨i, hc.subGraph_subset hy⟩)⟩
  have hCp_sub_bulk : Cplus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
    ⟨hStruct.componentRegion_subset_interior j (hc.superGraph_subset hy),
      fun htear => htear.2 (Set.mem_iUnion.mpr ⟨j, hc.superGraph_subset hy⟩)⟩
  have hwg_mono : ∀ {W : Opens (EuclideanSpace ℝ (Fin d))},
      (W : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) → HasWeakGradientOn W u.1 gradU := by
    intro W hW
    have hbase := hasWeakGradientOn_weakGradOn S hStruct.bulkOpen
      hStruct.volume_restrict_bulkOpen_eq u
    refine ⟨hbase.1.mono_measure (Measure.restrict_mono hW le_rfl),
      hbase.2.1.mono_measure (Measure.restrict_mono hW le_rfl), fun ψ => ?_⟩
    let ψB : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)) := embedTestFun hW ψ
    have h1 := hbase.2.2 ψB
    have hl : ∫ x in (W : Set _), ⟪gradU x, ψ x⟫ ∂volume =
        ∫ x in (hStruct.bulkOpen : Set _), ⟪gradU x, ψB x⟫ ∂volume := by
      have hW' : ∫ x in (W : Set _), ⟪gradU x, ψ x⟫ ∂volume = ∫ x, ⟪gradU x, ψ x⟫ ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
            inner_zero_right]
      have hB' : ∫ x in (hStruct.bulkOpen : Set _), ⟪gradU x, ψB x⟫ ∂volume =
          ∫ x, ⟪gradU x, ψ x⟫ ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          change ⟪gradU x, ψ x⟫ = 0
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hW (ψ.tsupport_subset hm))),
            inner_zero_right]
      rw [hW', hB']
    have hr : ∫ x in (W : Set _), u.1 x * vecDiv ψ x ∂volume =
        ∫ x in (hStruct.bulkOpen : Set _), u.1 x * vecDiv ψB x ∂volume := by
      have hW' : ∫ x in (W : Set _), u.1 x * vecDiv ψ x ∂volume =
          ∫ x, u.1 x * vecDiv ψ x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [vecDiv_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)), mul_zero]
      have hB' : ∫ x in (hStruct.bulkOpen : Set _), u.1 x * vecDiv ψB x ∂volume =
          ∫ x, u.1 x * vecDiv ψ x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          change u.1 x * vecDiv ψ x = 0
          rw [vecDiv_eq_zero_of_notMem_tsupport (fun hm => hx (hW (ψ.tsupport_subset hm))),
            mul_zero]
      rw [hW', hB']
    rw [hl, hr, h1]
  have hwg_m : HasWeakGradientOn ⟨Cminus, hCm_lip.1⟩ u.1 gradU := hwg_mono hCm_sub_bulk
  have hwg_p : HasWeakGradientOn ⟨Cplus, hCp_lip.1⟩ u.1 gradU := hwg_mono hCp_sub_bulk
  -- Frontier intersections `frontier Cminus ∩ C = tear ∩ C = frontier Cplus ∩ C`.
  have hfm_eq : frontier Cminus ∩ C = tear g.Ω g.G g.Y ∩ C := by
    apply Subset.antisymm
    · intro x ⟨hxf, hxC⟩
      refine ⟨(hc.mem_tear_iff x hxC).mpr ?_, hxC⟩
      have hnot_m : x ∉ Cminus := by
        intro hm; exact hxf.2 (hCm_lip.1.interior_eq.symm ▸ hm)
      have hnot_p : x ∉ Cplus := by
        intro hp
        have hdisj : Disjoint Cplus Cminus := Set.disjoint_left.mpr fun y hy1 hy2 => by
          linarith [hy1.2, hy2.2]
        have hopen_compl : Cplus ⊆ Cminusᶜ := hdisj.subset_compl_right
        have : x ∈ interior Cminusᶜ :=
          hCp_lip.1.subset_interior_iff.mpr hopen_compl hp
        rw [interior_compl] at this
        exact this hxf.1
      have h1 : ¬ (⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀))) := fun hlt => hnot_m ⟨hxC, hlt⟩
      have h2 : ¬ (h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫) := fun hgt => hnot_p ⟨hxC, hgt⟩
      linarith
    · exact fun x hx => ⟨tear_inter_chart_subset_frontier_subGraph hx₀ hc hx, hx.2⟩
  have hfp_eq : frontier Cplus ∩ C = tear g.Ω g.G g.Y ∩ C := by
    apply Subset.antisymm
    · intro x ⟨hxf, hxC⟩
      refine ⟨(hc.mem_tear_iff x hxC).mpr ?_, hxC⟩
      have hnot_p : x ∉ Cplus := by
        intro hp; exact hxf.2 (hCp_lip.1.interior_eq.symm ▸ hp)
      have hnot_m : x ∉ Cminus := by
        intro hm
        have hdisj : Disjoint Cminus Cplus := Set.disjoint_left.mpr fun y hy1 hy2 => by
          linarith [hy1.2, hy2.2]
        have : x ∈ interior Cplusᶜ :=
          hCm_lip.1.subset_interior_iff.mpr hdisj.subset_compl_right hm
        rw [interior_compl] at this
        exact this hxf.1
      have h1 : ¬ (⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀))) := fun hlt => hnot_m ⟨hxC, hlt⟩
      have h2 : ¬ (h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫) := fun hgt => hnot_p ⟨hxC, hgt⟩
      linarith
    · exact fun x hx => ⟨tear_inter_chart_subset_frontier_superGraph hx₀ hc hx, hx.2⟩
  -- Identify `g.traceMinus u.1` and `g.tracePlus u.1` with `sideTrace Cminus/Cplus u.1`.
  have hC_inter_i : C ∩ componentRegion g.G g.Y i = Cminus := by
    ext y; constructor
    · rintro ⟨hyC, hyi⟩
      refine ⟨hyC, ?_⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact ((hc.mem_tear_iff y hyC).mpr heq.symm).2 (Set.mem_iUnion.mpr ⟨i, hyi⟩)
      · exact Set.disjoint_left.mp (hStruct.pairwise_disjoint_componentRegion hc.i_lt_j.ne)
          hyi (hc.superGraph_subset ⟨hyC, hlt⟩)
    · intro hy; exact ⟨hy.1, hc.subGraph_subset hy⟩
  have hC_inter_j : C ∩ componentRegion g.G g.Y j = Cplus := by
    ext y; constructor
    · rintro ⟨hyC, hyj⟩
      refine ⟨hyC, ?_⟩
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact ((hc.mem_tear_iff y hyC).mpr heq).2 (Set.mem_iUnion.mpr ⟨j, hyj⟩)
      · exact Set.disjoint_left.mp (hStruct.pairwise_disjoint_componentRegion hc.i_lt_j.ne)
          (hc.subGraph_subset ⟨hyC, hlt⟩) hyj
    · intro hy; exact ⟨hy.1, hc.superGraph_subset hy⟩
  have hside_eq : ∀ x ∈ tear g.Ω g.G g.Y ∩ C,
      g.traceMinus u.1 x = sideTrace Cminus u.1 x ∧
      g.tracePlus u.1 x = sideTrace Cplus u.1 x := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hx.2
    have hev_i : (fun r' => ⨍ y in Metric.ball x r' ∩ componentRegion g.G g.Y i, u.1 y ∂volume)
        =ᶠ[𝓝[>] (0 : ℝ)] fun r' => ⨍ y in Metric.ball x r' ∩ Cminus, u.1 y ∂volume := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r' hr'
      have hsub : Metric.ball x r' ⊆ C := (Metric.ball_subset_ball hr'.2.le).trans hball
      have heq : Metric.ball x r' ∩ componentRegion g.G g.Y i = Metric.ball x r' ∩ Cminus := by
        rw [← hC_inter_i]; ext y; simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [heq]
    have hev_j : (fun r' => ⨍ y in Metric.ball x r' ∩ componentRegion g.G g.Y j, u.1 y ∂volume)
        =ᶠ[𝓝[>] (0 : ℝ)] fun r' => ⨍ y in Metric.ball x r' ∩ Cplus, u.1 y ∂volume := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r' hr'
      have hsub : Metric.ball x r' ⊆ C := (Metric.ball_subset_ball hr'.2.le).trans hball
      have heq : Metric.ball x r' ∩ componentRegion g.G g.Y j = Metric.ball x r' ∩ Cplus := by
        rw [← hC_inter_j]; ext y; simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [heq]
    have hsi : sideTrace (componentRegion g.G g.Y i) u.1 x = sideTrace Cminus u.1 x :=
      congrArg lim (Filter.map_congr hev_i)
    have hsj : sideTrace (componentRegion g.G g.Y j) u.1 x = sideTrace Cplus u.1 x :=
      congrArg lim (Filter.map_congr hev_j)
    have hreg_x : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
      ⟨hx.1, (hc.tear_inter_cyl_subset hx).2⟩
    have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hreg_x hc.i_lt_j
      (hc.tear_inter_cyl_subset hx).1.1 (hc.tear_inter_cyl_subset hx).1.2
    have hne : (activeClosures g.G g.Y x).Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    have hmin : (activeClosures g.G g.Y x).min' hne = i := by
      apply le_antisymm (Finset.min'_le _ _ (by rw [hSeq]; simp))
      refine Finset.le_min' _ hne _ fun m hm => ?_
      rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact le_rfl
      · exact hc.i_lt_j.le
    have hmax : (activeClosures g.G g.Y x).max' hne = j := by
      apply le_antisymm _ (Finset.le_max' _ _ (by rw [hSeq]; simp))
      refine Finset.max'_le _ hne _ fun m hm => ?_
      rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hc.i_lt_j.le
      · exact le_rfl
    exact ⟨by simp only [TearGeometry.traceMinus, hreg_x, ↓reduceDIte, hmin]; exact hsi,
      by simp only [TearGeometry.tracePlus, hreg_x, ↓reduceDIte, hmax]; exact hsj⟩
  -- Apply `ext_lipschitz_domain_trace_gauss_green` to `Cminus` and `Cplus`.
  obtain ⟨hfm_fin, _, νm, _, _, _, hνm_chart, htr_m⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hCm_lip
  obtain ⟨hfp_fin, _, νp, _, _, _, hνp_chart, htr_p⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hCp_lip
  obtain ⟨_, hmem_m, _, hgg_m⟩ := htr_m hwg_m
  obtain ⟨_, hmem_p, _, hgg_p⟩ := htr_p hwg_p
  set μTC : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)
  have hTC_meas : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
    (measurableSet_tear hStruct).inter hC_open.measurableSet
  have hle_fm : μTC ≤
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cminus) :=
    Measure.restrict_mono (tear_inter_chart_subset_frontier_subGraph hx₀ hc) le_rfl
  have hle_fp : μTC ≤ (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cplus) :=
    Measure.restrict_mono (tear_inter_chart_subset_frontier_superGraph hx₀ hc) le_rfl
  -- Part (a): `MemLp (g.traceJump u.1) 2 μTC`.
  have hjump_ae : g.traceJump u.1 =ᵐ[μTC]
      fun x => sideTrace Cplus u.1 x - sideTrace Cminus u.1 x := by
    filter_upwards [ae_restrict_mem hTC_meas] with x hx
    have hs := hside_eq x hx
    simp only [TearGeometry.traceJump, hs.1, hs.2]
  have hjump_memLp : MemLp (g.traceJump u.1) 2 μTC :=
    ((hmem_p.mono_measure hle_fp).sub (hmem_m.mono_measure hle_fm)).ae_eq hjump_ae.symm
  -- Identify outward normals `νm = g.tearNormal` and `νp = -g.tearNormal` a.e. on `tear ∩ C`.
  have hνm_ae : ∀ᵐ x ∂μTC, νm x = g.tearNormal x := by
    have h1 := hνm_chart x₀ u₀ r s₀ h hu₀_norm hc.r_pos hc.s₀_pos hc.h_inv_axis
      hc.h_contDiffOn hc.h_abs_lt (fun x hx => by change x ∈ C at hx; simp [Cminus, hx])
    rw [hfm_eq] at h1
    filter_upwards [h1, ae_restrict_mem hTC_meas] with x hx1 hxTC
    rw [hx1, hc.tearNormal_eq x hxTC]
  have hνp_ae : ∀ᵐ x ∂μTC, νp x = -g.tearNormal x := by
    have hproj_neg : ∀ ξ, projPerp (-u₀) ξ = projPerp u₀ ξ := fun ξ => by
      simp [projPerp, inner_neg_right, neg_smul, smul_neg]
    have hcyl_neg : graphCylinder x₀ (-u₀) r s₀ = C := by
      ext x; simp [C, u₀, graphCylinder, hproj_neg, inner_neg_right, abs_neg]
    have htube_neg : { ξ | ‖projPerp (-u₀) ξ‖ < r } = { ξ | ‖projPerp u₀ ξ‖ < r } := by
      ext ξ; simp [hproj_neg]
    have h1 := hνp_chart x₀ (-u₀) r s₀ (fun ξ => -h ξ)
      (by rwa [norm_neg]) hc.r_pos hc.s₀_pos
      (fun ξ => by rw [hproj_neg, hc.h_inv_axis])
      (by rw [htube_neg]; exact hc.h_contDiffOn.neg)
      (fun ξ hξ => by rw [abs_neg]; exact hc.h_abs_lt ξ (by rwa [hproj_neg] at hξ))
      (fun x hx => by
        rw [hcyl_neg] at hx
        simp only [Cplus, hx, true_and, Set.mem_ofPred_eq, hproj_neg, inner_neg_right,
          neg_lt_neg_iff])
    rw [hcyl_neg, hfp_eq] at h1
    filter_upwards [h1, ae_restrict_mem hTC_meas] with x hx1 hxTC
    have hgrad_neg : gradient (fun y => -h y) (projPerp u₀ (x - x₀)) =
        -gradient h (projPerp u₀ (x - x₀)) := by
      unfold gradient
      rw [show (fun y => -h y) = -h from rfl, fderiv_neg, map_neg]
    rw [hx1, hproj_neg, hgrad_neg, sub_neg_eq_add,
      show -u₀ + gradient h (projPerp u₀ (x - x₀)) = -(u₀ - gradient h (projPerp u₀ (x - x₀))) by
        abel,
      norm_neg, smul_neg, hc.tearNormal_eq x hxTC]
  -- Part (b): IBP for every `ψ ∈ 𝓓(C, ℝ^d)`.
  refine ⟨hjump_memLp, fun ψ => ?_⟩
  have hgg1 := hgg_m ψ ψ.contDiff ψ.hasCompactSupport
  have hgg2 := hgg_p ψ ψ.contDiff ψ.hasCompactSupport
  have hC_sub_int : C ⊆ interior S.Ω := hc.cyl_subset_interior
  have hC_sub_Ω : C ⊆ S.Ω := hC_sub_int.trans interior_subset
  have hdisj_mp : Disjoint Cminus Cplus :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2]
  have hunion_eq : Cminus ∪ Cplus = C \ tear g.Ω g.G g.Y := by
    ext y
    simp only [Cminus, Cplus, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hyC, hlt⟩ | ⟨hyC, hgt⟩)
      · exact ⟨hyC, fun ht => by linarith [(hc.mem_tear_iff y hyC).mp ht]⟩
      · exact ⟨hyC, fun ht => by linarith [(hc.mem_tear_iff y hyC).mp ht]⟩
    · rintro ⟨hyC, hnot⟩
      have hne : ⟪y - x₀, u₀⟫ ≠ h (projPerp u₀ (y - x₀)) :=
        fun heq => hnot ((hc.mem_tear_iff y hyC).mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hyC, hlt⟩
      · exact Or.inr ⟨hyC, hgt⟩
  have hvol_union : volume.restrict (Cminus ∪ Cplus) = volume.restrict C := by
    apply Measure.restrict_congr_set
    rw [hunion_eq, MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty], ?_⟩
    exact measure_mono_null (fun y hy => by by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩)
      hStruct.volume_tear_eq_zero
  -- Combine LHS integrals: `∫_{Cminus} u div ψ + ∫_{Cplus} u div ψ = ∫_{S.Ω} u div ψ`.
  have hLHS_comb : (∫ x in Cminus, u.1 x * vecDiv ψ x ∂volume) +
      (∫ x in Cplus, u.1 x * vecDiv ψ x ∂volume) =
      ∫ x in S.Ω, u.1 x * vecDiv ψ x ∂volume := by
    have hdiv_mem : MemLp (vecDiv (ψ : _ → _)) 2 (volume.restrict C) :=
      testFunction_vecDiv_memLp_restrict ⟨C, hC_open⟩ ψ
    have hu_C : MemLp u.1 2 (volume.restrict C) :=
      (S.memLp_volume_of_memLp_μ (Lp.memLp u.1)).mono_measure
        (Measure.restrict_mono hC_sub_Ω le_rfl)
    have hint_C : IntegrableOn (fun x => u.1 x * vecDiv ψ x) C volume :=
      hu_C.integrable_mul hdiv_mem
    have h1 := setIntegral_union hdisj_mp hCp_lip.1.measurableSet
      (hint_C.mono_set (fun _ h => h.1)) (hint_C.mono_set (fun _ h => h.1))
    rw [← h1, hvol_union]
    have hC_all : ∫ x in C, u.1 x * vecDiv ψ x ∂volume = ∫ x, u.1 x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [vecDiv_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)), mul_zero]
    have hΩ_all : ∫ x in S.Ω, u.1 x * vecDiv ψ x ∂volume = ∫ x, u.1 x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [vecDiv_eq_zero_of_notMem_tsupport (fun hm => hx (hC_sub_Ω (ψ.tsupport_subset hm))),
          mul_zero]
    rw [hC_all, hΩ_all]
  -- Combine bulk RHS integrals: `∫_{Cminus} + ∫_{Cplus} = ∫_{bulk} ⟪gradU, ψ⟫`.
  have hBulk_comb : (∫ x in Cminus, ⟪gradU x, ψ x⟫ ∂volume) +
      (∫ x in Cplus, ⟪gradU x, ψ x⟫ ∂volume) =
      ∫ x in (hStruct.bulkOpen : Set _), ⟪gradU x, ψ x⟫ ∂volume := by
    have hψ_mem : MemLp (ψ : _ → _) 2 (volume.restrict C) :=
      testFunction_memLp_restrict ⟨C, hC_open⟩ ψ
    have hg_C : MemLp gradU 2 (volume.restrict C) :=
      (Lp.memLp gradU).mono_measure (Measure.restrict_mono hC_sub_Ω le_rfl)
    have hint_C : IntegrableOn (fun x => ⟪gradU x, ψ x⟫) C volume :=
      memLp_integrable_inner hg_C hψ_mem
    have h1 := setIntegral_union hdisj_mp hCp_lip.1.measurableSet
      (hint_C.mono_set (fun _ h => h.1)) (hint_C.mono_set (fun _ h => h.1))
    rw [← h1, hvol_union, hStruct.volume_restrict_bulkOpen_eq]
    have hC_all : ∫ x in C, ⟪gradU x, ψ x⟫ ∂volume = ∫ x, ⟪gradU x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
          inner_zero_right]
    have hΩ_all : ∫ x in S.Ω, ⟪gradU x, ψ x⟫ ∂volume = ∫ x, ⟪gradU x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hC_sub_Ω (ψ.tsupport_subset hm))),
          inner_zero_right]
    rw [hC_all, hΩ_all]
  -- Reduce frontier integrals on `frontier Cminus` and `frontier Cplus` to `tear ∩ C`.
  have hSurf_m : ∫ x in frontier Cminus, sideTrace Cminus u.1 x * ⟪ψ x, νm x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cminus u.1 x * ⟪ψ x, g.tearNormal x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hsplit : ∫ x in frontier Cminus, sideTrace Cminus u.1 x * ⟪ψ x, νm x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ x in frontier Cminus ∩ C, sideTrace Cminus u.1 x * ⟪ψ x, νm x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Set.inter_comm (frontier Cminus) C, ← Measure.restrict_restrict hC_open.measurableSet]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
        inner_zero_left, mul_zero]
    rw [hsplit, hfm_eq]
    refine integral_congr_ae ?_
    filter_upwards [hνm_ae] with x hx
    rw [hx]
  have hSurf_p : ∫ x in frontier Cplus, sideTrace Cplus u.1 x * ⟪ψ x, νp x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      - ∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cplus u.1 x * ⟪ψ x, g.tearNormal x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hsplit : ∫ x in frontier Cplus, sideTrace Cplus u.1 x * ⟪ψ x, νp x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ x in frontier Cplus ∩ C, sideTrace Cplus u.1 x * ⟪ψ x, νp x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Set.inter_comm (frontier Cplus) C, ← Measure.restrict_restrict hC_open.measurableSet]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
        inner_zero_left, mul_zero]
    rw [hsplit, hfp_eq, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hνp_ae] with x hx
    rw [hx, inner_neg_right, mul_neg]
  -- Integrability of both surface terms on `tear ∩ C`.
  have hTC_fin : μTC Set.univ < ⊤ :=
    ((hle_fm Set.univ).trans_eq (Measure.restrict_apply_univ _)).trans_lt hfm_fin
  have : IsFiniteMeasure μTC := ⟨hTC_fin⟩
  have hψn_memLp : MemLp (fun x => ⟪ψ x, g.tearNormal x⟫) 2 μTC := by
    obtain ⟨B, hB⟩ := (ψ.hasCompactSupport.image ψ.contDiff.continuous).isBounded
      |>.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hmeas : AEStronglyMeasurable (fun x => ⟪ψ x, g.tearNormal x⟫) μTC := by
      have hn_m : AEStronglyMeasurable g.tearNormal μTC :=
        (aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct).2.mono_measure
          (Measure.restrict_mono Set.inter_subset_left le_rfl)
      exact continuous_inner.comp_aestronglyMeasurable
        (ψ.contDiff.continuous.aestronglyMeasurable.prodMk hn_m)
    refine MemLp.of_bound hmeas (max B 0) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have hψ_bd : ‖ψ x‖ ≤ max B 0 := by
      by_cases hx : x ∈ tsupport (ψ : _ → _)
      · exact (mem_closedBall_zero_iff.mp (hB ⟨x, hx, rfl⟩)).trans (le_max_left B 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right B 0
    have hn_le : ‖g.tearNormal x‖ ≤ 1 := by
      by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
      · rw [g.norm_tearNormal hreg]
      · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
    calc
      |⟪ψ x, g.tearNormal x⟫| ≤ ‖ψ x‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
      _ ≤ max B 0 * 1 := mul_le_mul hψ_bd hn_le (norm_nonneg _) (le_max_right B 0)
      _ = max B 0 := mul_one _
  have hint_sm : Integrable (fun x => sideTrace Cminus u.1 x * ⟪ψ x, g.tearNormal x⟫) μTC :=
    (hmem_m.mono_measure hle_fm).integrable_mul hψn_memLp
  have hint_sp : Integrable (fun x => sideTrace Cplus u.1 x * ⟪ψ x, g.tearNormal x⟫) μTC :=
    (hmem_p.mono_measure hle_fp).integrable_mul hψn_memLp
  have hSurf_comb :
      (∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cplus u.1 x * ⟪ψ x, g.tearNormal x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) -
      (∫ x in tear g.Ω g.G g.Y ∩ C, sideTrace Cminus u.1 x * ⟪ψ x, g.tearNormal x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in tear g.Ω g.G g.Y ∩ C, g.traceJump u.1 x * ⟪ψ x, g.tearNormal x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← integral_sub hint_sp hint_sm]
    refine integral_congr_ae ?_
    filter_upwards [hjump_ae] with x hx
    rw [hx, sub_mul]
  rw [hSurf_m] at hgg1
  rw [hSurf_p] at hgg2
  linarith

/-- **Step 2 (`sections/discontinuoustransport.tex:201-230`, eq. `eq:jump-ibp`):**
For any open `V ⊆ U_reg` with `closure V` compact and `closure V ⊆ U_reg`:
1. `[u] ∈ L²(Σ ∩ V, μHE[d - 1])`;
2. for every `ψ ∈ 𝓓(V, ℝ^d)`,
   `-∫_Ω u (∇·ψ) dx = ∫_{V \ Σ} ⟪gradU, ψ⟫ dx + ∫_{Σ ∩ V} [u] ⟪ψ, n⟫ dH^{d - 1}`. -/
private lemma jump_ibp_on_open {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_open : IsOpen V)
    (hV_cl_comp : IsCompact (closure V))
    (hV_cl_sub : closure V ⊆ (regularDomain hStruct : Set _)) :
    let g := hStruct.toTearGeometry
    let gradU := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u
    MemLp (g.traceJump u.1) 2
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V)) ∧
    ∀ ψ : 𝓓(⟨V, hV_open⟩, EuclideanSpace ℝ (Fin d)),
      - ∫ x in S.Ω, u.1 x * vecDiv ψ x ∂volume =
        (∫ x in V \ tear g.Ω g.G g.Y, ⟪gradU x, ψ x⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y ∩ V, g.traceJump u.1 x * ⟪ψ x, g.tearNormal x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  classical
  intro g gradU
  have hV_sub_reg : V ⊆ (regularDomain hStruct : Set _) := subset_closure.trans hV_cl_sub
  have hV_sub_Ω : V ⊆ S.Ω :=
    hV_sub_reg.trans ((regularDomain_subset_interior hStruct).trans interior_subset)
  -- Part 1: `MemLp (g.traceJump u.1) 2 (μHE[d-1].restrict (tear ∩ V))` via finite chart cover.
  have hKcl_comp : IsCompact (tear g.Ω g.G g.Y ∩ closure V) :=
    (hausdorff_tear_inter_compact_lt_top hd hStruct hV_cl_comp hV_cl_sub).1
  have hchart_cl : ∀ x : { x // x ∈ tear g.Ω g.G g.Y ∩ closure V },
      ∃ (C : Set (EuclideanSpace ℝ (Fin d))), IsOpen C ∧ x.1 ∈ C ∧
        MemLp (g.traceJump u.1) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) := by
    intro x
    have hx_reg : x.1 ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨x.2.1, (hV_cl_sub x.2.2).2⟩
    obtain ⟨i, j, r, s₀, h, Lh, hc⟩ := hStruct.local_C11_chart x.1 hx_reg
    refine ⟨graphCylinder x.1 (g.tearNormal x.1) r s₀, isOpen_graphCylinder _ _ _ _, ?_,
      (chart_ibp_and_memLp hd S hStruct u hx_reg hc).1⟩
    simp only [graphCylinder, Set.mem_ofPred_eq, sub_self, projPerp, inner_zero_left, zero_smul,
      norm_zero, abs_zero]
    exact ⟨hc.r_pos, hc.s₀_pos⟩
  choose C_cl hCcl_open hCcl_mem hCcl_memLp using hchart_cl
  obtain ⟨s_cl, hs_cl⟩ := hKcl_comp.elim_finite_subcover C_cl hCcl_open
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hCcl_mem ⟨x, hx⟩⟩)
  have hmemLp_sum : ∀ t : Finset { x // x ∈ tear g.Ω g.G g.Y ∩ closure V },
      MemLp (g.traceJump u.1) 2
        (∑ x ∈ t, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (tear g.Ω g.G g.Y ∩ C_cl x)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [MemLp]
    | @insert a t' hat ih =>
      rw [Finset.sum_insert hat]
      exact (hCcl_memLp a).add_measure ih
  have hsum_meas_apply : ∀ (t : Finset { x // x ∈ tear g.Ω g.G g.Y ∩ closure V })
      (A : Set (EuclideanSpace ℝ (Fin d))),
      (∑ x ∈ t, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y ∩ C_cl x)) A =
      ∑ x ∈ t, ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y ∩ C_cl x)) A := by
    intro t A
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t' hat ih =>
      rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]
  have hμV_le : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V) ≤
      ∑ x ∈ s_cl, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y ∩ C_cl x) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.restrict_apply hA, hsum_meas_apply]
    have hsub : A ∩ (tear g.Ω g.G g.Y ∩ V) ⊆ ⋃ x ∈ s_cl, A ∩ (tear g.Ω g.G g.Y ∩ C_cl x) := by
      intro y ⟨hyA, hyT, hyV⟩
      obtain ⟨x, hx, hyC⟩ := Set.mem_iUnion₂.mp (hs_cl ⟨hyT, subset_closure hyV⟩)
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hyA, hyT, hyC⟩
    calc
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (A ∩ (tear g.Ω g.G g.Y ∩ V))
        ≤ (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (⋃ x ∈ s_cl, A ∩ (tear g.Ω g.G g.Y ∩ C_cl x)) := measure_mono hsub
      _ ≤ ∑ x ∈ s_cl, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (A ∩ (tear g.Ω g.G g.Y ∩ C_cl x)) := measure_biUnion_finset_le _ _
      _ = ∑ x ∈ s_cl, ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (tear g.Ω g.G g.Y ∩ C_cl x)) A := by
          refine Finset.sum_congr rfl fun x _ => (Measure.restrict_apply hA).symm
  have hjump_memLp_V : MemLp (g.traceJump u.1) 2
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V)) :=
    (hmemLp_sum s_cl).mono_measure hμV_le
  -- Part 2: Smooth telescoping partition of unity for any `ψ ∈ 𝓓(V, ℝ^d)`.
  refine ⟨hjump_memLp_V, fun ψ => ?_⟩
  have hKψ_sub_reg : tsupport (ψ : _ → _) ⊆ (regularDomain hStruct : Set _) :=
    ψ.tsupport_subset.trans hV_sub_reg
  have hKtear_comp : IsCompact (tear g.Ω g.G g.Y ∩ tsupport (ψ : _ → _)) :=
    (hausdorff_tear_inter_compact_lt_top hd hStruct ψ.hasCompactSupport hKψ_sub_reg).1
  have hball_chart : ∀ x : { x // x ∈ tear g.Ω g.G g.Y ∩ tsupport (ψ : _ → _) },
      ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (hC_open : IsOpen C) (δ : ℝ),
        0 < δ ∧ Metric.closedBall x.1 δ ⊆ C ∧
        (∀ ϕ : 𝓓(⟨C, hC_open⟩, EuclideanSpace ℝ (Fin d)),
          - ∫ y in S.Ω, u.1 y * vecDiv ϕ y ∂volume =
            (∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ϕ y⟫ ∂volume) +
            (∫ y in tear g.Ω g.G g.Y ∩ C, g.traceJump u.1 y * ⟪ϕ y, g.tearNormal y⟫
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
    intro x
    have hx_reg : x.1 ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
      ⟨x.2.1, (hKψ_sub_reg x.2.2).2⟩
    obtain ⟨i, j, r, s₀, h, Lh, hc⟩ := hStruct.local_C11_chart x.1 hx_reg
    set C := graphCylinder x.1 (g.tearNormal x.1) r s₀
    have hC_open : IsOpen C := isOpen_graphCylinder _ _ _ _
    have hxC : x.1 ∈ C := by
      simp only [C, graphCylinder, Set.mem_ofPred_eq, sub_self, projPerp, inner_zero_left,
        zero_smul, norm_zero, abs_zero]
      exact ⟨hc.r_pos, hc.s₀_pos⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open x.1 hxC
    exact ⟨C, hC_open, ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball,
      (chart_ibp_and_memLp hd S hStruct u hx_reg hc).2⟩
  choose C_p hCp_open δ_p hδp_pos hball_sub hCp_ibp using hball_chart
  obtain ⟨s_p, hs_p⟩ := hKtear_comp.elim_finite_subcover
    (fun x => Metric.ball x.1 (δ_p x)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδp_pos ⟨x, hx⟩)⟩)
  -- Enumerate `s_p` by `Fin M` and build smooth cutoffs `η m ∈ 𝓓(C_m, ℝ)`.
  set M := s_p.card
  let e_s : Fin M ≃ { x // x ∈ s_p } := (Fintype.equivFinOfCardEq (Fintype.card_coe s_p)).symm
  let pts : Fin M → { x // x ∈ tear g.Ω g.G g.Y ∩ tsupport (ψ : _ → _) } := fun m => (e_s m).1
  have hη_exists : ∀ m : Fin M, ∃ η : 𝓓(⟨C_p (pts m), hCp_open (pts m)⟩, ℝ),
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ ∀ y ∈ Metric.closedBall (pts m).1 (δ_p (pts m)), η y = 1 :=
    fun m => exists_testFun_eq_one_on_compact ⟨C_p (pts m), hCp_open (pts m)⟩
      (isCompact_closedBall _ _) (hball_sub (pts m))
  choose η hη_bounds hη_one using hη_exists
  -- Telescoping partition `θ m` and bulk remainder `θ_bulk`.
  let θ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m y =>
    η m y * ∏ j ∈ Finset.univ.filter (· < m), (1 - η j y)
  let θ_bulk : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∏ j : Fin M, (1 - η j y)
  have hθ_sum : ∀ y, (∑ m : Fin M, θ m y) + θ_bulk y = 1 :=
    fun y => telescoping_sum_add_prod (fun m => η m y)
  have hθ_cd : ∀ m : Fin M, ContDiff ℝ ∞ (θ m) := fun m =>
    (η m).contDiff.mul (contDiff_prod fun j _ => contDiff_const.sub (η j).contDiff)
  have hθ_bulk_cd : ContDiff ℝ ∞ θ_bulk :=
    contDiff_prod fun j _ => contDiff_const.sub (η j).contDiff
  -- Build component test fields `ψ_m ∈ 𝓓(C_m, ℝ^d)` and `ψ_bulk ∈ 𝓓(bulkOpen, ℝ^d)`.
  let ψ_m : ∀ m : Fin M, 𝓓(⟨C_p (pts m), hCp_open (pts m)⟩, EuclideanSpace ℝ (Fin d)) := fun m =>
    have hsupp : Function.support (fun y => θ m y • ψ y) ⊆ tsupport (η m : _ → ℝ) := by
      intro y hy
      apply subset_tsupport (η m : _ → ℝ)
      intro h0
      exact hy (by simp [θ, h0])
    ⟨fun y => θ m y • ψ y, (hθ_cd m).smul ψ.contDiff,
      HasCompactSupport.of_support_subset_isCompact (η m).hasCompactSupport hsupp,
      (closure_minimal hsupp (isClosed_tsupport _)).trans (η m).tsupport_subset⟩
  let W_balls : Set (EuclideanSpace ℝ (Fin d)) := ⋃ m : Fin M, Metric.ball (pts m).1 (δ_p (pts m))
  have hW_open : IsOpen W_balls := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKtear_sub_W : tear g.Ω g.G g.Y ∩ tsupport (ψ : _ → _) ⊆ W_balls := by
    intro y hy
    obtain ⟨x, hx_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_p hy)
    refine Set.mem_iUnion.mpr ⟨e_s.symm ⟨x, hx_s⟩, ?_⟩
    simpa only [pts, Equiv.apply_symm_apply] using hy_ball
  have hθ_bulk_zero_W : ∀ y ∈ W_balls, θ_bulk y = 0 := by
    intro y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    rw [hη_one m y (Metric.ball_subset_closedBall hm), sub_self]
  let ψ_bulk : 𝓓(hStruct.bulkOpen, EuclideanSpace ℝ (Fin d)) :=
    have hsupp : Function.support (fun y => θ_bulk y • ψ y) ⊆ tsupport (ψ : _ → _) \ W_balls := by
      intro y hy
      refine ⟨subset_tsupport (ψ : _ → _) (fun h0 => hy (by simp [h0])),
        fun hyW => hy (by simp [hθ_bulk_zero_W y hyW])⟩
    have hclosed : IsClosed (tsupport (ψ : _ → _) \ W_balls) :=
      (isClosed_tsupport _).sdiff hW_open
    have hsub_bulk : tsupport (ψ : _ → _) \ W_balls ⊆ (hStruct.bulkOpen : Set _) := by
      intro y ⟨hyψ, hyW⟩
      exact ⟨(hKψ_sub_reg hyψ).1, fun hyT => hyW (hKtear_sub_W ⟨hyT, hyψ⟩)⟩
    ⟨fun y => θ_bulk y • ψ y, hθ_bulk_cd.smul ψ.contDiff,
      HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport.diff hW_open) hsupp,
      (closure_minimal hsupp hclosed).trans hsub_bulk⟩
  -- Pointwise decomposition `ψ = ∑_m ψ_m + ψ_bulk` and `vecDiv ψ = ∑_m vecDiv ψ_m + vecDiv ψ_bulk`.
  have hψ_decomp : ∀ y, ψ y = (∑ m : Fin M, ψ_m m y) + ψ_bulk y := by
    intro y
    change ψ y = (∑ m : Fin M, θ m y • ψ y) + θ_bulk y • ψ y
    rw [← Finset.sum_smul, ← add_smul, hθ_sum y, one_smul]
  have hdiv_decomp : ∀ y, vecDiv ψ y = (∑ m : Fin M, vecDiv (ψ_m m) y) + vecDiv ψ_bulk y := by
    intro y
    have hfun : (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun z => (∑ m : Fin M, ψ_m m z) + ψ_bulk z := funext hψ_decomp
    rw [hfun, vecDiv_add_smooth (ContDiff.sum fun m _ => (ψ_m m).contDiff) ψ_bulk.contDiff,
      vecDiv_finsetSum_smooth Finset.univ (fun m _ => (ψ_m m).contDiff)]
  -- Integrate `u * vecDiv ψ`, `⟪gradU, ψ⟫`, and `[u] * ⟪ψ, n⟫` term by term.
  have hu_mem : MemLp u.1 2 (volume.restrict S.Ω) := S.memLp_volume_of_memLp_μ (Lp.memLp u.1)
  have hdiv_int_m : ∀ m : Fin M, IntegrableOn (fun y => u.1 y * vecDiv (ψ_m m) y) S.Ω volume := by
    intro m
    have h1 : MemLp (vecDiv (ψ_m m : _ → _)) 2 (volume.restrict S.Ω) := by
      have hcd : ContDiff ℝ 1 (ψ_m m : _ → _) :=
        (ψ_m m).contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hcont : Continuous (vecDiv (ψ_m m : _ → _)) := by
        rw [show vecDiv (ψ_m m : _ → _) = fun y => ∑ i : Fin d,
            (fderiv ℝ (ψ_m m : _ → _) y (EuclideanSpace.single i 1)).ofLp i from
          funext fun y => vecDiv_eq_sum_fderiv _ y]
        refine Finset.induction_on (Finset.univ : Finset (Fin d))
          (by simpa using continuous_const) fun i s hi ih => ?_
        simp_rw [Finset.sum_insert hi]
        exact ((EuclideanSpace.proj i).continuous.comp
          ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add ih
      have hcs : HasCompactSupport (vecDiv (ψ_m m : _ → _)) :=
        HasCompactSupport.of_support_subset_isCompact (ψ_m m).hasCompactSupport fun y hy => by
          by_contra hnot; exact hy (vecDiv_eq_zero_of_notMem_tsupport hnot)
      exact (hcont.memLp_of_hasCompactSupport hcs).mono_measure Measure.restrict_le_self
    exact hu_mem.integrable_mul h1
  have hdiv_int_bulk : IntegrableOn (fun y => u.1 y * vecDiv ψ_bulk y) S.Ω volume := by
    have h1 : MemLp (vecDiv (ψ_bulk : _ → _)) 2 (volume.restrict S.Ω) := by
      rw [← hStruct.volume_restrict_bulkOpen_eq]
      exact testFunction_vecDiv_memLp_restrict hStruct.bulkOpen ψ_bulk
    exact hu_mem.integrable_mul h1
  have hLHS_sum : - ∫ y in S.Ω, u.1 y * vecDiv ψ y ∂volume =
      (∑ m : Fin M, - ∫ y in S.Ω, u.1 y * vecDiv (ψ_m m) y ∂volume) +
      (- ∫ y in S.Ω, u.1 y * vecDiv ψ_bulk y ∂volume) := by
    have hcongr : ∫ y in S.Ω, u.1 y * vecDiv ψ y ∂volume =
        ∫ y in S.Ω, ((∑ m : Fin M, u.1 y * vecDiv (ψ_m m) y) +
          u.1 y * vecDiv ψ_bulk y) ∂volume :=
      setIntegral_congr_fun S.measurableSet_Ω fun y _ => by
        rw [hdiv_decomp y, mul_add, Finset.mul_sum]
    rw [hcongr, integral_add (integrable_finsetSum _ fun m _ => hdiv_int_m m) hdiv_int_bulk,
      integral_finsetSum _ fun m _ => hdiv_int_m m, neg_add, Finset.sum_neg_distrib]
  have hbulk_ibp : - ∫ y in S.Ω, u.1 y * vecDiv ψ_bulk y ∂volume =
      ∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ψ_bulk y⟫ ∂volume := by
    have hwg := (hasWeakGradientOn_weakGradOn S hStruct.bulkOpen
      hStruct.volume_restrict_bulkOpen_eq u).2.2 ψ_bulk
    have h1 : ∫ y in S.Ω, u.1 y * vecDiv ψ_bulk y ∂volume =
        ∫ y in (hStruct.bulkOpen : Set _), u.1 y * vecDiv ψ_bulk y ∂volume := by
      rw [hStruct.volume_restrict_bulkOpen_eq]
    rw [h1]
    exact hwg.symm
  have hsurf_rewrite : ∀ m : Fin M,
      ∫ y in tear g.Ω g.G g.Y ∩ C_p (pts m), g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ y in tear g.Ω g.G g.Y ∩ V, g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro m
    have h1 : ∫ y in tear g.Ω g.G g.Y ∩ C_p (pts m), g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ y in tear g.Ω g.G g.Y, g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Set.inter_comm (tear g.Ω g.G g.Y) (C_p (pts m)),
        ← Measure.restrict_restrict (hCp_open (pts m)).measurableSet]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hy ((ψ_m m).tsupport_subset hm)),
          inner_zero_left, mul_zero]
    have h2 : ∫ y in tear g.Ω g.G g.Y ∩ V, g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        ∫ y in tear g.Ω g.G g.Y, g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Set.inter_comm (tear g.Ω g.G g.Y) V, ← Measure.restrict_restrict hV_open.measurableSet]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hy (ψ.tsupport_subset hm))
        change g.traceJump u.1 y * ⟪θ m y • ψ y, g.tearNormal y⟫ = 0
        rw [h0, smul_zero, inner_zero_left, mul_zero]
    rw [h1, h2]
  have hbulk_sum : (∑ m : Fin M, ∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ψ_m m y⟫ ∂volume) +
      (∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ψ_bulk y⟫ ∂volume) =
      ∫ y in V \ tear g.Ω g.G g.Y, ⟪gradU y, ψ y⟫ ∂volume := by
    have hgm : MemLp gradU 2 (volume.restrict (hStruct.bulkOpen : Set _)) := by
      rw [hStruct.volume_restrict_bulkOpen_eq]; exact Lp.memLp gradU
    have hint_m : ∀ m : Fin M, Integrable (fun y => ⟪gradU y, ψ_m m y⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) := fun m =>
      memLp_integrable_inner hgm
        (((ψ_m m).contDiff.continuous.memLp_of_hasCompactSupport
          (ψ_m m).hasCompactSupport).mono_measure Measure.restrict_le_self)
    have hint_b : Integrable (fun y => ⟪gradU y, ψ_bulk y⟫)
        (volume.restrict (hStruct.bulkOpen : Set _)) :=
      memLp_integrable_inner hgm (testFunction_memLp_restrict hStruct.bulkOpen ψ_bulk)
    rw [← integral_finsetSum _ fun m _ => hint_m m,
      ← integral_add (integrable_finsetSum _ fun m _ => hint_m m) hint_b]
    have hcongr : ∫ y in (hStruct.bulkOpen : Set _),
        ((∑ m : Fin M, ⟪gradU y, ψ_m m y⟫) + ⟪gradU y, ψ_bulk y⟫) ∂volume =
        ∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ψ y⟫ ∂volume :=
      integral_congr_ae (ae_of_all _ fun y => by
        dsimp only
        rw [hψ_decomp y, inner_add_right, inner_sum])
    rw [hcongr]
    have h1 : ∫ y in (hStruct.bulkOpen : Set _), ⟪gradU y, ψ y⟫ ∂volume =
        ∫ y in (hStruct.bulkOpen : Set _) ∩ V, ⟪gradU y, ψ y⟫ ∂volume := by
      rw [Set.inter_comm (hStruct.bulkOpen : Set _) V,
        ← Measure.restrict_restrict hV_open.measurableSet]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (ψ.tsupport_subset hm)),
          inner_zero_right]
    have hset : (hStruct.bulkOpen : Set _) ∩ V = V \ tear g.Ω g.G g.Y := by
      ext y
      simp only [JumpStructureProps.bulkOpen, Opens.coe_mk, Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨_, hnot⟩, hyV⟩ => ⟨hyV, hnot⟩,
        fun ⟨hyV, hnot⟩ => ⟨⟨(hV_sub_reg hyV).1, hnot⟩, hyV⟩⟩
    rw [h1, hset]
  have hsurf_sum :
      (∑ m : Fin M, ∫ y in tear g.Ω g.G g.Y ∩ V, g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ y in tear g.Ω g.G g.Y ∩ V, g.traceJump u.1 y * ⟪ψ y, g.tearNormal y⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    set μTV : Measure (EuclideanSpace ℝ (Fin d)) :=
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V)
    have hTV_fin : μTV Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.inter_subset_inter_right _ subset_closure)).trans_lt
        (hausdorff_tear_inter_compact_lt_top hd hStruct hV_cl_comp hV_cl_sub).2
    have : IsFiniteMeasure μTV := ⟨hTV_fin⟩
    have hn_m : AEStronglyMeasurable g.tearNormal μTV :=
      (aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct).2.mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hint_m : ∀ m : Fin M,
        Integrable (fun y => g.traceJump u.1 y * ⟪ψ_m m y, g.tearNormal y⟫) μTV := by
      intro m
      obtain ⟨B, hB⟩ := ((ψ_m m).hasCompactSupport.image
        (ψ_m m).contDiff.continuous).isBounded.subset_closedBall
        (0 : EuclideanSpace ℝ (Fin d))
      have hmem2 : MemLp (fun y => ⟪ψ_m m y, g.tearNormal y⟫) 2 μTV := by
        refine MemLp.of_bound
          (continuous_inner.comp_aestronglyMeasurable
            ((ψ_m m).contDiff.continuous.aestronglyMeasurable.prodMk hn_m))
          (max B 0) (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs]
        have hbd : ‖ψ_m m y‖ ≤ max B 0 := by
          by_cases hy : y ∈ tsupport (ψ_m m : _ → _)
          · exact (mem_closedBall_zero_iff.mp (hB ⟨y, hy, rfl⟩)).trans (le_max_left B 0)
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right B 0
        have hn_le : ‖g.tearNormal y‖ ≤ 1 := by
          by_cases hreg : y ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
          · rw [g.norm_tearNormal hreg]
          · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
        calc
          |⟪ψ_m m y, g.tearNormal y⟫| ≤ ‖ψ_m m y‖ * ‖g.tearNormal y‖ := abs_real_inner_le_norm _ _
          _ ≤ max B 0 * 1 := mul_le_mul hbd hn_le (norm_nonneg _) (le_max_right B 0)
          _ = max B 0 := mul_one _
      exact hjump_memLp_V.integrable_mul hmem2
    rw [← integral_finsetSum _ fun m _ => hint_m m]
    refine setIntegral_congr_fun ((measurableSet_tear hStruct).inter hV_open.measurableSet)
      fun y hy => ?_
    have hb0 : ψ_bulk y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => (ψ_bulk.tsupport_subset hm).2 hy.1
    rw [← Finset.mul_sum, ← sum_inner, hψ_decomp y, hb0, add_zero]
  rw [hLHS_sum]
  simp_rw [hCp_ibp, hsurf_rewrite]
  rw [Finset.sum_add_distrib, hbulk_ibp, hsurf_sum]
  linarith [hbulk_sum]

end Step2IBP

/-! ## Section 5: Steps 3–5 — Completing the Square, Approximation, Exhaustion, and Main Theorem -/

section Steps3To5

/-- **Steps 3–4 (`sections/discontinuoustransport.tex:232-283`):**
For any open `V ⊆ U_reg` with `closure V` compact and `closure V ⊆ U_reg`, completing the square
with `a_*` on `H_V = L²(V, μ_V; ℝ^d)` and approximating by `𝓓(V, ℝ^d)` yields
`∫_{V \ Σ} ρ ⟪gradU, H⁻¹ gradU⟫ dx + ∫_{Σ ∩ V} (ρ [u]² / ‖[∇φ]‖) dH^{d-1} ≤ Q̃(u).toReal`. -/
private lemma jump_energy_on_open_le {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {u : Lp ℝ 2 S.μ}
    (hfin : dualLowerForm S φ hφ_conv u < ⊤)
    (hu_h1 : u ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_open : IsOpen V)
    (hV_cl_comp : IsCompact (closure V))
    (hV_cl_sub : closure V ⊆ (regularDomain hStruct : Set _)) :
    let g := hStruct.toTearGeometry
    let gradU := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨u, hu_h1⟩
    (∫ x in V \ tear g.Ω g.G g.Y,
      S.ρ x * ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂volume) +
    (∫ x in tear g.Ω g.G g.Y ∩ V,
      S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
      (dualLowerForm S φ hφ_conv u).toReal := by
  classical
  have : NeZero d := ⟨by omega⟩
  intro g gradU
  set M : ℝ := (dualLowerForm S φ hφ_conv u).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  have hV_sub_reg : V ⊆ (regularDomain hStruct : Set _) := subset_closure.trans hV_cl_sub
  have hV_sub_int : V ⊆ interior S.Ω := hV_sub_reg.trans (regularDomain_subset_interior hStruct)
  have hV_sub_Ω : V ⊆ S.Ω := hV_sub_int.trans interior_subset
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) := measurableSet_tear hStruct
  have hVb_m : MeasurableSet (V \ tear g.Ω g.G g.Y) := hV_open.measurableSet.diff hTear_m
  have hVs_m : MeasurableSet (tear g.Ω g.G g.Y ∩ V) := hTear_m.inter hV_open.measurableSet
  have hVb_sub_bulk : V \ tear g.Ω g.G g.Y ⊆ (hStruct.bulkOpen : Set _) :=
    fun _ hx => ⟨hV_sub_int hx.1, hx.2⟩
  have hVs_sub_reg : tear g.Ω g.G g.Y ∩ V ⊆ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
    fun _ hx => ⟨hx.1, (hV_sub_reg hx.2).2⟩
  set μVb : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (V \ tear g.Ω g.G g.Y)
  set μVs : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V)
  set μV : Measure (EuclideanSpace ℝ (Fin d)) := μVb + μVs
  have hμVb_fin : μVb Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.sdiff_subset.trans subset_closure)).trans_lt hV_cl_comp.measure_lt_top
  have hμVs_fin : μVs Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.inter_subset_inter_right _ subset_closure)).trans_lt
      (hausdorff_tear_inter_compact_lt_top hd hStruct hV_cl_comp hV_cl_sub).2
  have : IsFiniteMeasure μVb := ⟨hμVb_fin⟩
  have : IsFiniteMeasure μVs := ⟨hμVs_fin⟩
  have : IsFiniteMeasure μV := ⟨by
    change μVb Set.univ + μVs Set.univ < ⊤
    exact ENNReal.add_lt_top.mpr ⟨hμVb_fin, hμVs_fin⟩⟩
  have hμV_compl : μV Vᶜ = 0 := by
    change μVb Vᶜ + μVs Vᶜ = 0
    have h1 : μVb Vᶜ = 0 := by
      rw [Measure.restrict_apply hV_open.measurableSet.compl]
      have : Vᶜ ∩ (V \ tear g.Ω g.G g.Y) = ∅ := by ext x; simp; tauto
      rw [this, measure_empty]
    have h2 : μVs Vᶜ = 0 := by
      rw [Measure.restrict_apply hV_open.measurableSet.compl]
      have : Vᶜ ∩ (tear g.Ω g.G g.Y ∩ V) = ∅ := by ext x; simp; tauto
      rw [this, measure_empty]
    rw [h1, h2, add_zero]
  -- Bounds and Step 2 results.
  obtain ⟨c_jump, M_jump, hc_pos, hM_pos, hM_bound, hc_bound⟩ := exists_jumpGradPhi_bounds hStruct
  obtain ⟨hjump_memLp_V, hibp_V⟩ :=
    jump_ibp_on_open hd S hStruct ⟨u, hu_h1⟩ hV_open hV_cl_comp hV_cl_sub
  obtain ⟨hjump_m, hnorm_m⟩ := aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct
  have hjump_mVs : AEStronglyMeasurable g.jumpGradPhi μVs :=
    hjump_m.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hnorm_mVs : AEStronglyMeasurable g.tearNormal μVs :=
    hnorm_m.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hH_ae_Vb : ∀ᵐ x ∂μVb,
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hVb_sub_bulk hStruct.hessian_bounds_ae
  -- Define optimal field `a_star` separately on `V \ Σ` and `Σ ∩ V`.
  let a_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
    if x ∈ tear g.Ω g.G g.Y then
      (S.ρ x * g.traceJump u x / ‖g.jumpGradPhi x‖) • g.tearNormal x
    else
      S.ρ x • Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)
  have ha_star_memVb : MemLp a_star 2 μVb := by
    have hgrad_Vb : MemLp gradU 2 μVb :=
      (Lp.memLp gradU).mono_measure (Measure.restrict_mono (Set.sdiff_subset.trans hV_sub_Ω) le_rfl)
    have hA_m : ∀ p q, AEStronglyMeasurable (fun x => (hessianMatrix φ x)⁻¹ p q) μVb := fun p q =>
      ((Matrix.measurable_iff.mp (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) p q)
        |>.aestronglyMeasurable
    have hHinv_m : AEStronglyMeasurable
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)) μVb := by
      have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)) =
          fun x => ∑ p : Fin d,
            (∑ q : Fin d, (hessianMatrix φ x)⁻¹ p q * (gradU x).ofLp q) •
              EuclideanSpace.single p (1 : ℝ) := by
        ext x p
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          Pi.single_apply]
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
      exact (Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
        (hA_m p q).mul
          ((EuclideanSpace.proj q).continuous.comp_aestronglyMeasurable
            hgrad_Vb.aestronglyMeasurable)).smul aestronglyMeasurable_const
    have hρ_m : AEStronglyMeasurable S.ρ μVb :=
      (S.continuousOn_ρ.mono (Set.sdiff_subset.trans hV_sub_Ω)).aestronglyMeasurable hVb_m
    have hmeas : AEStronglyMeasurable a_star μVb := by
      refine (hρ_m.smul hHinv_m).congr ?_
      filter_upwards [ae_restrict_mem hVb_m] with x hx
      simp [a_star, hx.2]
    refine hgrad_Vb.of_le_mul (c := S.rhoMax * lam⁻¹) hmeas ?_
    filter_upwards [ae_restrict_mem hVb_m, hH_ae_Vb] with x hx hH
    have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.1
    simp only [a_star, hx.2, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_pos (S.pos_ρ x hxΩ)]
    have hinv_bd := (matrix_inv_props_of_loewner_ge hStruct.lam_pos hH.1 hH.2.1).2.2 (gradU x)
    calc
      S.ρ x * ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)‖
        ≤ S.rhoMax * (lam⁻¹ * ‖gradU x‖) :=
          mul_le_mul (S.le_rhoMax hxΩ) hinv_bd (norm_nonneg _) S.rhoMax_pos.le
      _ = (S.rhoMax * lam⁻¹) * ‖gradU x‖ := by ring
  have ha_star_memVs : MemLp a_star 2 μVs := by
    have hρ_m : AEStronglyMeasurable S.ρ μVs :=
      (S.continuousOn_ρ.mono (Set.inter_subset_right.trans hV_sub_Ω)).aestronglyMeasurable hVs_m
    have hmeas : AEStronglyMeasurable a_star μVs := by
      have hsc_m : AEStronglyMeasurable
          (fun x => S.ρ x * g.traceJump u x / ‖g.jumpGradPhi x‖) μVs :=
        ((hρ_m.mul hjump_memLp_V.aestronglyMeasurable).mul
          hjump_mVs.norm.aemeasurable.inv.aestronglyMeasurable).congr
          (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
      refine (hsc_m.smul hnorm_mVs).congr ?_
      filter_upwards [ae_restrict_mem hVs_m] with x hx
      simp [a_star, hx.1]
    refine hjump_memLp_V.of_le_mul (c := S.rhoMax / c_jump) hmeas ?_
    filter_upwards [ae_restrict_mem hVs_m] with x hx
    have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.2
    have hx_reg := hVs_sub_reg hx
    simp only [a_star, hx.1, ↓reduceIte, norm_smul, Real.norm_eq_abs, g.norm_tearNormal hx_reg,
      mul_one, abs_div, abs_mul, abs_of_pos (S.pos_ρ x hxΩ),
      abs_of_pos (g.norm_jumpGradPhi_pos hx_reg)]
    calc
      S.ρ x * |g.traceJump u x| / ‖g.jumpGradPhi x‖
        = (S.ρ x / ‖g.jumpGradPhi x‖) * |g.traceJump u x| := by ring
      _ ≤ (S.rhoMax / c_jump) * |g.traceJump u x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact div_le_div₀ S.rhoMax_pos.le (S.le_rhoMax hxΩ) hc_pos (hc_bound x hx_reg)
  have ha_star_mem : MemLp a_star 2 μV := ha_star_memVb.add_measure ha_star_memVs
  -- Define `q_V` and `B_V` on `L²(μV)` functions.
  let B_V : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ := fun f₁ f₂ =>
    (∫ x, (S.ρ x)⁻¹ * ⟪f₁ x, Matrix.toEuclideanLin (hessianMatrix φ x) (f₂ x)⟫ ∂μVb) +
    (∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪f₁ x, g.tearNormal x⟫ * ⟪f₂ x, g.tearNormal x⟫ ∂μVs)
  -- Integrability and upper bound for `B_V` on any `f₁, f₂ ∈ L²(μV)`.
  have hB_bulk_int : ∀ {f₁ f₂}, MemLp f₁ 2 μVb → MemLp f₂ 2 μVb →
      Integrable (fun x => (S.ρ x)⁻¹ * ⟪f₁ x, Matrix.toEuclideanLin (hessianMatrix φ x) (f₂ x)⟫)
        μVb := by
    intro f₁ f₂ hf₁ hf₂
    have hH_m : AEStronglyMeasurable
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (f₂ x)) μVb := by
      have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (f₂ x)) =
          fun x => ∑ p : Fin d,
            (∑ q : Fin d, hessianMatrix φ x p q * (f₂ x).ofLp q) •
              EuclideanSpace.single p (1 : ℝ) := by
        ext x p
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          Pi.single_apply]
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
      exact (Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
        ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ)) p q).aestronglyMeasurable.mul
          ((EuclideanSpace.proj q).continuous.comp_aestronglyMeasurable
            hf₂.aestronglyMeasurable)).smul aestronglyMeasurable_const
    have hinv_m : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹) μVb :=
      ((S.continuousOn_ρ.mono (Set.sdiff_subset.trans hV_sub_Ω)).inv₀
        fun x hx => (S.pos_ρ x (hV_sub_Ω hx.1)).ne').aestronglyMeasurable hVb_m
    refine ((hf₁.norm.integrable_mul hf₂.norm).const_mul (S.rhoMin⁻¹ * Lam)).mono'
      (hinv_m.mul (continuous_inner.comp_aestronglyMeasurable
        (hf₁.aestronglyMeasurable.prodMk hH_m))) ?_
    filter_upwards [ae_restrict_mem hVb_m, hH_ae_Vb] with x hx hH
    have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.1
    have hpsd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hH.2.1
      have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      simpa [sub_add_cancel] using h1.add h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (S.pos_ρ x hxΩ))]
    calc
      (S.ρ x)⁻¹ * |⟪f₁ x, Matrix.toEuclideanLin (hessianMatrix φ x) (f₂ x)⟫|
        ≤ S.rhoMin⁻¹ * (‖f₁ x‖ * (Lam * ‖f₂ x‖)) :=
          mul_le_mul (inv_anti₀ S.rhoMin_pos (S.rhoMin_le hxΩ))
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              (norm_toEuclideanLin_le_of_loewner hLam_pos.le hH.1 hpsd hH.2.2 (f₂ x))
              (norm_nonneg _)))
            (abs_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
      _ = S.rhoMin⁻¹ * Lam * (‖f₁ x‖ * ‖f₂ x‖) := by ring
  have hB_surf_int : ∀ {f₁ f₂}, MemLp f₁ 2 μVs → MemLp f₂ 2 μVs →
      Integrable
        (fun x => (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪f₁ x, g.tearNormal x⟫ * ⟪f₂ x, g.tearNormal x⟫)
        μVs := by
    intro f₁ f₂ hf₁ hf₂
    have hinv_m : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹) μVs :=
      ((S.continuousOn_ρ.mono (Set.inter_subset_right.trans hV_sub_Ω)).inv₀
        fun x hx => (S.pos_ρ x (hV_sub_Ω hx.2)).ne').aestronglyMeasurable hVs_m
    have hmeas : AEStronglyMeasurable
        (fun x => (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪f₁ x, g.tearNormal x⟫ * ⟪f₂ x, g.tearNormal x⟫)
        μVs :=
      ((hinv_m.mul hjump_mVs.norm).mul
        (continuous_inner.comp_aestronglyMeasurable
          (hf₁.aestronglyMeasurable.prodMk hnorm_mVs))).mul
        (continuous_inner.comp_aestronglyMeasurable
          (hf₂.aestronglyMeasurable.prodMk hnorm_mVs))
    refine ((hf₁.norm.integrable_mul hf₂.norm).const_mul (S.rhoMin⁻¹ * M_jump)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hVs_m] with x hx
    have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.2
    have hx_reg := hVs_sub_reg hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (S.pos_ρ x hxΩ)),
      abs_of_nonneg (norm_nonneg _)]
    have h1 : |⟪f₁ x, g.tearNormal x⟫| ≤ ‖f₁ x‖ := by
      calc
        |⟪f₁ x, g.tearNormal x⟫| ≤ ‖f₁ x‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
        _ = ‖f₁ x‖ := by rw [g.norm_tearNormal hx_reg, mul_one]
    have h2 : |⟪f₂ x, g.tearNormal x⟫| ≤ ‖f₂ x‖ := by
      calc
        |⟪f₂ x, g.tearNormal x⟫| ≤ ‖f₂ x‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
        _ = ‖f₂ x‖ := by rw [g.norm_tearNormal hx_reg, mul_one]
    calc
      (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * |⟪f₁ x, g.tearNormal x⟫| * |⟪f₂ x, g.tearNormal x⟫|
        ≤ (S.rhoMin⁻¹ * M_jump) * ‖f₁ x‖ * ‖f₂ x‖ := by
          have hc_nn : 0 ≤ S.rhoMin⁻¹ * M_jump :=
            mul_nonneg (inv_nonneg.mpr S.rhoMin_pos.le) hM_pos.le
          refine mul_le_mul ?_ h2 (abs_nonneg _) (mul_nonneg hc_nn (norm_nonneg _))
          refine mul_le_mul ?_ h1 (abs_nonneg _) hc_nn
          exact mul_le_mul (inv_anti₀ S.rhoMin_pos (S.rhoMin_le hxΩ)) (hM_bound x)
            (norm_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
      _ = S.rhoMin⁻¹ * M_jump * (‖f₁ x‖ * ‖f₂ x‖) := by ring
  -- Evaluate `B_V a_star a_star` as the exact target energy on `V`.
  have hB_star_star : B_V a_star a_star =
      (∫ x in V \ tear g.Ω g.G g.Y,
        S.ρ x * ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂volume) +
      (∫ x in tear g.Ω g.G g.Y ∩ V,
        S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
    dsimp only [B_V]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hVb_m, hH_ae_Vb] with x hx hH
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x (hV_sub_Ω hx.1)).ne'
      simp only [a_star, hx.2, ↓reduceIte, map_smul,
        toEuclideanLin_mul_inv_apply hStruct.lam_pos hH.1 hH.2.1,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)) (gradU x)]
      field_simp [hρ_ne]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hVs_m] with x hx
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x (hV_sub_Ω hx.2)).ne'
      have hj_ne : ‖g.jumpGradPhi x‖ ≠ 0 := (g.norm_jumpGradPhi_pos (hVs_sub_reg hx)).ne'
      have hn1 : ⟪g.tearNormal x, g.tearNormal x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, g.norm_tearNormal (hVs_sub_reg hx), one_pow]
      simp only [a_star, hx.1, ↓reduceIte, real_inner_smul_left, hn1, mul_one]
      field_simp [hρ_ne, hj_ne]
  -- Upper bound `B_V f f ≤ C_q * ∫ ‖f‖² ∂μV`.
  set C_q : ℝ := max (Lam / S.rhoMin) (M_jump / S.rhoMin)
  have hCq_pos : 0 < C_q := lt_of_lt_of_le (div_pos hLam_pos S.rhoMin_pos) (le_max_left _ _)
  have hB_upper : ∀ {f}, MemLp f 2 μV →
      B_V f f ≤ C_q * (∫ x, ‖f x‖ ^ 2 ∂μV) := by
    intro f hf
    have hfb : MemLp f 2 μVb := hf.mono_measure (Measure.le_add_right le_rfl)
    have hfs : MemLp f 2 μVs := hf.mono_measure (Measure.le_add_left le_rfl)
    have hsq_b : Integrable (fun x => ‖f x‖ ^ 2) μVb :=
      (hfb.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun x => by simp)
    have hsq_s : Integrable (fun x => ‖f x‖ ^ 2) μVs :=
      (hfs.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun x => by simp)
    have h1 : ∫ x, (S.ρ x)⁻¹ * ⟪f x, Matrix.toEuclideanLin (hessianMatrix φ x) (f x)⟫ ∂μVb ≤
        C_q * ∫ x, ‖f x‖ ^ 2 ∂μVb := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hB_bulk_int hfb hfb) (hsq_b.const_mul C_q) ?_
      filter_upwards [ae_restrict_mem hVb_m, hH_ae_Vb] with x hx hH
      have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.1
      have hpsd : (hessianMatrix φ x).PosSemidef := by
        have h1 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hH.2.1
        have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
        simpa [sub_add_cancel] using h1.add h2
      have hbd : |⟪f x, Matrix.toEuclideanLin (hessianMatrix φ x) (f x)⟫| ≤ Lam * ‖f x‖ ^ 2 := by
        calc
          |⟪f x, Matrix.toEuclideanLin (hessianMatrix φ x) (f x)⟫|
            ≤ ‖f x‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x) (f x)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖f x‖ * (Lam * ‖f x‖) := mul_le_mul_of_nonneg_left
              (norm_toEuclideanLin_le_of_loewner hLam_pos.le hH.1 hpsd hH.2.2 (f x)) (norm_nonneg _)
          _ = Lam * ‖f x‖ ^ 2 := by ring
      calc
        (S.ρ x)⁻¹ * ⟪f x, Matrix.toEuclideanLin (hessianMatrix φ x) (f x)⟫
          ≤ (S.ρ x)⁻¹ * (Lam * ‖f x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbd)
              (inv_nonneg.mpr (S.pos_ρ x hxΩ).le)
        _ ≤ S.rhoMin⁻¹ * (Lam * ‖f x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ S.rhoMin_pos (S.rhoMin_le hxΩ)) (by positivity)
        _ = (Lam / S.rhoMin) * ‖f x‖ ^ 2 := by ring
        _ ≤ C_q * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : ∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪f x, g.tearNormal x⟫ *
          ⟪f x, g.tearNormal x⟫ ∂μVs ≤ C_q * ∫ x, ‖f x‖ ^ 2 ∂μVs := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hB_surf_int hfs hfs) (hsq_s.const_mul C_q) ?_
      filter_upwards [ae_restrict_mem hVs_m] with x hx
      have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.2
      have hsq : ⟪f x, g.tearNormal x⟫ * ⟪f x, g.tearNormal x⟫ ≤ ‖f x‖ ^ 2 := by
        have hcs : |⟪f x, g.tearNormal x⟫| ≤ ‖f x‖ := by
          calc
            |⟪f x, g.tearNormal x⟫| ≤ ‖f x‖ * ‖g.tearNormal x‖ := abs_real_inner_le_norm _ _
            _ = ‖f x‖ := by rw [g.norm_tearNormal (hVs_sub_reg hx), mul_one]
        nlinarith [sq_abs ⟪f x, g.tearNormal x⟫,
          abs_nonneg ⟪f x, g.tearNormal x⟫, norm_nonneg (f x)]
      calc
        (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪f x, g.tearNormal x⟫ * ⟪f x, g.tearNormal x⟫
          = ((S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖) * (⟪f x, g.tearNormal x⟫ * ⟪f x, g.tearNormal x⟫) := by
            ring
        _ ≤ (S.rhoMin⁻¹ * M_jump) * ‖f x‖ ^ 2 := by
            refine mul_le_mul ?_ hsq (mul_self_nonneg _)
              (mul_nonneg (inv_nonneg.mpr S.rhoMin_pos.le) hM_pos.le)
            exact mul_le_mul (inv_anti₀ S.rhoMin_pos (S.rhoMin_le hxΩ)) (hM_bound x)
              (norm_nonneg _) (inv_nonneg.mpr S.rhoMin_pos.le)
        _ = (M_jump / S.rhoMin) * ‖f x‖ ^ 2 := by ring
        _ ≤ C_q * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hadd_norm : ∫ x, ‖f x‖ ^ 2 ∂μV = (∫ x, ‖f x‖ ^ 2 ∂μVb) + ∫ x, ‖f x‖ ^ 2 ∂μVs :=
      integral_add_measure hsq_b hsq_s
    rw [hadd_norm, mul_add]
    exact add_le_add h1 h2
  -- Show `B_V a_star a_star ≤ M + ε` for every `ε > 0` by approximating `a_star` in `L²(μV)`.
  rw [← hB_star_star]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := Real.sqrt (ε / C_q)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hCq_pos)
  have hV_bdd : Bornology.IsBounded V :=
    hV_cl_comp.isBounded.subset subset_closure
  obtain ⟨ψ, hψ_close⟩ :=
    exists_testFun_eLpNorm_sub_le ⟨V, hV_open⟩ hV_bdd hμV_compl ha_star_mem hδ
  have hψ_mem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μV :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure le_rfl
  have hψ_memVb : MemLp (ψ : _ → _) 2 μVb := hψ_mem.mono_measure (Measure.le_add_right le_rfl)
  have hψ_memVs : MemLp (ψ : _ → _) 2 μVs := hψ_mem.mono_measure (Measure.le_add_left le_rfl)
  -- Evaluate the dual lower bound at `ψ`: `2 * B_V ψ a_star - B_V ψ ψ ≤ M`.
  let ψ_reg : 𝓓(regularDomain hStruct, EuclideanSpace ℝ (Fin d)) := embedTestFun hV_sub_reg ψ
  let ψ_int : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) := embedTestFun hV_sub_int ψ
  have hreal_M : -2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
      distHessianPairing (Opens.interior S.Ω) φ hφ_conv
        (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) ≤ M := by
    have hsup : ENNReal.ofReal (-2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
        distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b)) ≤
        dualLowerForm S φ hφ_conv u :=
      le_iSup (fun ψ' : 𝓓(Opens.interior S.Ω, EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (-2 * (∫ x in S.Ω, u x * vecDiv ψ' x ∂volume) -
          distHessianPairing (Opens.interior S.Ω) φ hφ_conv
            (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ' x).ofLp a * (ψ' x).ofLp b))) ψ_int
    by_cases hneg : -2 * (∫ x in S.Ω, u x * vecDiv ψ x ∂volume) -
        distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) ≤ 0
    · exact hneg.trans hM_nn
    · push Not at hneg
      have h2 := ENNReal.toReal_mono hfin.ne hsup
      rwa [ENNReal.toReal_ofReal hneg.le] at h2
  have hpair_eq : distHessianPairing (Opens.interior S.Ω) φ hφ_conv
      (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) = B_V ψ ψ := by
    have h1 : distHessianPairing (Opens.interior S.Ω) φ hφ_conv
          (fun x => (S.ρ x)⁻¹ • Matrix.of fun a b => (ψ x).ofLp a * (ψ x).ofLp b) =
        (∫ x in (hStruct.bulkOpen : Set _),
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ ^ 2
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) :=
      distHessianPairing_outer_eq_jump hd S hφ_conv hStruct ψ_reg
    rw [h1]
    dsimp only [B_V, μVb, μVs]
    congr 1
    · have h2 : ∫ x in (hStruct.bulkOpen : Set _),
            (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume =
          ∫ x in (hStruct.bulkOpen : Set _) ∩ V,
            (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂volume := by
        rw [Set.inter_comm (hStruct.bulkOpen : Set _) V,
          ← Measure.restrict_restrict hV_open.measurableSet]
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
            inner_zero_left, mul_zero]
      have hset : (hStruct.bulkOpen : Set _) ∩ V = V \ tear g.Ω g.G g.Y := by
        ext x
        simp only [JumpStructureProps.bulkOpen, Opens.coe_mk, Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨⟨_, hnot⟩, hxV⟩ => ⟨hxV, hnot⟩,
          fun ⟨hxV, hnot⟩ => ⟨⟨(hV_sub_reg hxV).1, hnot⟩, hxV⟩⟩
      rw [h2, hset]
    · have h2 : ∫ x in tear g.Ω g.G g.Y,
            (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
          ∫ x in tear g.Ω g.G g.Y ∩ V,
            (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
        rw [Set.inter_comm (tear g.Ω g.G g.Y) V, ← Measure.restrict_restrict hV_open.measurableSet]
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (ψ.tsupport_subset hm)),
            inner_zero_left, zero_pow two_ne_zero, mul_zero]
      rw [h2]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
  have hcross_eq : - ∫ x in S.Ω, u x * vecDiv ψ x ∂volume = B_V ψ a_star := by
    rw [hibp_V ψ]
    dsimp only [B_V, μVb, μVs]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hVb_m, hH_ae_Vb] with x hx hH
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x (hV_sub_Ω hx.1)).ne'
      have hx2 : x ∉ tear g.Ω g.G g.Y := hx.2
      simp only [a_star, hx2, ↓reduceIte, map_smul,
        toEuclideanLin_mul_inv_apply hStruct.lam_pos hH.1 hH.2.1,
        real_inner_smul_right]
      rw [real_inner_comm (ψ x) (gradU x)]
      field_simp [hρ_ne]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hVs_m] with x hx
      have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x (hV_sub_Ω hx.2)).ne'
      have hj_ne : ‖g.jumpGradPhi x‖ ≠ 0 := (g.norm_jumpGradPhi_pos (hVs_sub_reg hx)).ne'
      have hn1 : ⟪g.tearNormal x, g.tearNormal x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, g.norm_tearNormal (hVs_sub_reg hx), one_pow]
      have hx1 : x ∈ tear g.Ω g.G g.Y := hx.1
      simp only [a_star, hx1, ↓reduceIte, real_inner_smul_left, hn1, mul_one]
      dsimp only [g] at hj_ne ⊢
      field_simp [hρ_ne, hj_ne]
  -- Complete the square: `B_V (ψ - a_star) (ψ - a_star) = B_V ψ ψ - 2 B_V ψ a_star + B_V a_star²`.
  have hsq_expand : B_V (fun x => ψ x - a_star x) (fun x => ψ x - a_star x) =
      B_V ψ ψ - 2 * B_V ψ a_star + B_V a_star a_star := by
    have hsymm_bulk :
        ∫ x, (S.ρ x)⁻¹ * ⟪a_star x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂μVb =
        ∫ x, (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫ ∂μVb := by
      refine integral_congr_ae ?_
      filter_upwards [hH_ae_Vb] with x hH
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hH.1
      rw [real_inner_comm, ← hsym]
    have h1 : ∫ x, (S.ρ x)⁻¹ * ⟪ψ x - a_star x,
            Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x - a_star x)⟫ ∂μVb =
        (∫ x, (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ ∂μVb) -
        2 * (∫ x, (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫ ∂μVb) +
        (∫ x, (S.ρ x)⁻¹ * ⟪a_star x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫
          ∂μVb) := by
      have hexp : ∀ x,
          (S.ρ x)⁻¹ * ⟪ψ x - a_star x,
              Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x - a_star x)⟫ =
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫ -
          (S.ρ x)⁻¹ * ⟪a_star x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ +
          (S.ρ x)⁻¹ * ⟪a_star x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫ := by
        intro x
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      simp_rw [hexp]
      have hi1 := hB_bulk_int hψ_memVb hψ_memVb
      have hi2 := hB_bulk_int hψ_memVb ha_star_memVb
      have hi3 := hB_bulk_int ha_star_memVb hψ_memVb
      have hi4 := hB_bulk_int ha_star_memVb ha_star_memVb
      have hi12 : Integrable (fun x =>
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫) μVb :=
        hi1.sub hi2
      have hi123 : Integrable (fun x =>
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫ -
          (S.ρ x)⁻¹ * ⟪ψ x, Matrix.toEuclideanLin (hessianMatrix φ x) (a_star x)⟫ -
          (S.ρ x)⁻¹ * ⟪a_star x, Matrix.toEuclideanLin (hessianMatrix φ x) (ψ x)⟫) μVb :=
        hi12.sub hi3
      rw [integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2, hsymm_bulk]
      ring
    have h2 : ∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x - a_star x, g.tearNormal x⟫ *
            ⟪ψ x - a_star x, g.tearNormal x⟫ ∂μVs =
        (∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ *
          ⟪ψ x, g.tearNormal x⟫ ∂μVs) -
        2 * (∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ *
          ⟪a_star x, g.tearNormal x⟫ ∂μVs) +
        (∫ x, (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪a_star x, g.tearNormal x⟫ *
          ⟪a_star x, g.tearNormal x⟫ ∂μVs) := by
      have hexp : ∀ x,
          (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x - a_star x, g.tearNormal x⟫ *
            ⟪ψ x - a_star x, g.tearNormal x⟫ =
          (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ * ⟪ψ x, g.tearNormal x⟫ -
          2 * ((S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ *
            ⟪a_star x, g.tearNormal x⟫) +
          (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪a_star x, g.tearNormal x⟫ *
            ⟪a_star x, g.tearNormal x⟫ := by
        intro x; rw [inner_sub_left]; ring
      simp_rw [hexp]
      have hi1 := hB_surf_int hψ_memVs hψ_memVs
      have hi2 := hB_surf_int hψ_memVs ha_star_memVs
      have hi3 := hB_surf_int ha_star_memVs ha_star_memVs
      have hi2' : Integrable (fun x =>
          2 * ((S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ *
            ⟪a_star x, g.tearNormal x⟫)) μVs := hi2.const_mul 2
      have hi12 : Integrable (fun x =>
          (S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ * ⟪ψ x, g.tearNormal x⟫ -
          2 * ((S.ρ x)⁻¹ * ‖g.jumpGradPhi x‖ * ⟪ψ x, g.tearNormal x⟫ *
            ⟪a_star x, g.tearNormal x⟫)) μVs := hi1.sub hi2'
      rw [integral_add hi12 hi3, integral_sub hi1 hi2', integral_const_mul]
    dsimp only [B_V]
    rw [h1, h2]
    ring
  -- Bound `B_V (ψ - a_star) (ψ - a_star) ≤ ε`.
  have hdiff_mem : MemLp (fun x => ψ x - a_star x) 2 μV := hψ_mem.sub ha_star_mem
  have hnorm_sq_le : ∫ x, ‖ψ x - a_star x‖ ^ 2 ∂μV ≤ δ ^ 2 := by
    have hsq_eq : (eLpNorm (fun x => ψ x - a_star x) 2 μV).toReal ^ 2 =
        ∫ x, ‖ψ x - a_star x‖ ^ 2 ∂μV := by
      have h1 : ‖hdiff_mem.toLp‖ = (eLpNorm (fun x => ψ x - a_star x) 2 μV).toReal :=
        Lp.norm_toLp _ hdiff_mem
      rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [← hsq_eq]
    have hto : (eLpNorm (fun x => ψ x - a_star x) 2 μV).toReal ≤ δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_close).trans_eq (ENNReal.toReal_ofReal hδ.le)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2
  have hB_diff_le : B_V (fun x => ψ x - a_star x) (fun x => ψ x - a_star x) ≤ ε := by
    calc
      B_V (fun x => ψ x - a_star x) (fun x => ψ x - a_star x)
        ≤ C_q * ∫ x, ‖ψ x - a_star x‖ ^ 2 ∂μV := hB_upper hdiff_mem
      _ ≤ C_q * δ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq_le hCq_pos.le
      _ = C_q * (ε / C_q) := by rw [Real.sq_sqrt (div_nonneg hε.le hCq_pos.le)]
      _ = ε := mul_div_cancel₀ ε hCq_pos.ne'
  rw [hpair_eq] at hreal_M
  linarith [hcross_eq, hsq_expand, hB_diff_le]

/-- **Lemma 5.3 Part 1 (parameterized by `hStruct : JumpStructureProps`,
`sections/discontinuoustransport.tex:171-291`):**
Under `d ≥ 2`, `(H1)`, and `hStruct`, `Q(u) ≤ Q̃(u)` in `ℝ≥0∞` (so `Q̃(u) < ∞` implies
`u ∈ D(Q)` and `Q(u) ≤ Q̃(u)`). -/
theorem lem_jump_lower_of_struct {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_conv : ConvexOn ℝ (interior S.Ω) φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : Lp ℝ 2 S.μ) :
    (jumpQuadraticForm hd S hStruct).toENNReal u ≤ dualLowerForm S φ hφ_conv u := by
  classical
  have : NeZero d := ⟨by omega⟩
  by_cases htop : dualLowerForm S φ hφ_conv u = ⊤
  · rw [htop]; exact le_top
  have hfin : dualLowerForm S φ hφ_conv u < ⊤ := lt_top_iff_ne_top.mpr htop
  set M : ℝ := (dualLowerForm S φ hφ_conv u).toReal
  set g := hStruct.toTearGeometry
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) := measurableSet_tear hStruct
  have hBulk_m : MeasurableSet (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) :=
    hStruct.bulkOpen.isOpen.measurableSet
  -- Step 1: `u ∈ H¹(int Ω \ Σ)`.
  have hu_h1 : u ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    mem_sobolevH1On_bulk_of_dualLowerForm_lt_top hd S hφ_conv hStruct hfin
  set gradU := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨u, hu_h1⟩
  -- Step 5: Monotone exhaustion `V n ↑ U_reg = int Ω \ J`.
  let Ureg : Set (EuclideanSpace ℝ (Fin d)) :=
    (regularDomain hStruct : Set (EuclideanSpace ℝ (Fin d)))
  let Uregc : Set (EuclideanSpace ℝ (Fin d)) := Uregᶜ
  have hcompl_ne : Uregc.Nonempty := by
    obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let p : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    refine ⟨p, fun hp => ?_⟩
    have hp_norm : ‖p‖ ≤ R := mem_closedBall_zero_iff.mp (hR (interior_subset hp.1))
    have hnorm_p : ‖p‖ = max R 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max R 0 + 1)]
    linarith [le_max_left R 0]
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    { x ∈ interior S.Ω | (1 : ℝ) / ((n : ℝ) + 1) < Metric.infDist x Uregc }
  have hV_open : ∀ n, IsOpen (V n) := fun n =>
    isOpen_interior.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uregc))
  have hV_cl_sub : ∀ n, closure (V n) ⊆ Ureg := by
    intro n x hx
    have hsub_closed : closure (V n) ⊆
        { y ∈ S.Ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist y Uregc } :=
      closure_minimal (fun y hy => ⟨interior_subset hy.1, hy.2.le⟩)
        (S.isCompact_Ω.isClosed.inter
          (isClosed_le continuous_const (Metric.continuous_infDist_pt Uregc)))
    have hx' := hsub_closed hx
    by_contra hnot
    have h0 : Metric.infDist x Uregc = 0 := Metric.infDist_zero_of_mem hnot
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hx'.2]
  have hV_cl_comp : ∀ n, IsCompact (closure (V n)) := fun n =>
    S.isCompact_Ω.of_isClosed_subset isClosed_closure
      ((hV_cl_sub n).trans ((regularDomain_subset_interior hStruct).trans interior_subset))
  have hV_mono : Monotone V := by
    intro m n hmn x hx
    refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hV_union : (⋃ n, V n) = Ureg := by
    ext x; constructor
    · rintro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact hV_cl_sub n (subset_closure hn)
    · intro hx
      have hpos : 0 < Metric.infDist x Uregc := by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (regularDomain hStruct).isOpen x hx
        refine hr_pos.trans_le ((Metric.le_infDist hcompl_ne).mpr fun y hy => ?_)
        by_contra hlt
        push Not at hlt
        exact hy (hr_sub (by rwa [Metric.mem_ball, dist_comm]))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨n, hx.1, hn⟩
  -- Define bulk and surface integrands `b` and `s`, prove measurability & nonnegativity.
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    S.ρ x * ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hb_int_bulk : Integrable b (volume.restrict (hStruct.bulkOpen : Set _)) := by
    have hgrad_b : MemLp gradU 2 (volume.restrict (hStruct.bulkOpen : Set _)) := by
      rw [hStruct.volume_restrict_bulkOpen_eq]; exact Lp.memLp gradU
    have hA_m : ∀ p q, AEStronglyMeasurable (fun x => (hessianMatrix φ x)⁻¹ p q)
        (volume.restrict (hStruct.bulkOpen : Set _)) := fun p q =>
      ((Matrix.measurable_iff.mp (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) p q)
        |>.aestronglyMeasurable
    have hHinv_m : AEStronglyMeasurable
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x))
        (volume.restrict (hStruct.bulkOpen : Set _)) := by
      have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)) =
          fun x => ∑ p : Fin d,
            (∑ q : Fin d, (hessianMatrix φ x)⁻¹ p q * (gradU x).ofLp q) •
              EuclideanSpace.single p (1 : ℝ) := by
        ext x p
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          Pi.single_apply]
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
      exact (Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
        (hA_m p q).mul
          ((EuclideanSpace.proj q).continuous.comp_aestronglyMeasurable
            hgrad_b.aestronglyMeasurable)).smul aestronglyMeasurable_const
    have hρ_m : AEStronglyMeasurable S.ρ (volume.restrict (hStruct.bulkOpen : Set _)) :=
      (S.continuousOn_ρ.mono (hStruct.bulkOpen_subset_interior.trans interior_subset))
        |>.aestronglyMeasurable hBulk_m
    refine ((hgrad_b.norm.integrable_mul hgrad_b.norm).const_mul (S.rhoMax * lam⁻¹)).mono'
      (hρ_m.mul (continuous_inner.comp_aestronglyMeasurable
        (hgrad_b.aestronglyMeasurable.prodMk hHinv_m))) ?_
    filter_upwards [ae_restrict_mem hBulk_m, hStruct.hessian_bounds_ae] with x hxB hH
    have hxΩ : x ∈ S.Ω := interior_subset hxB.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (S.pos_ρ x hxΩ)]
    have hinv_bd := (matrix_inv_props_of_loewner_ge hStruct.lam_pos hH.1 hH.2.1).2.2 (gradU x)
    calc
      S.ρ x * |⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫|
        ≤ S.rhoMax * (‖gradU x‖ * (lam⁻¹ * ‖gradU x‖)) :=
          mul_le_mul (S.le_rhoMax hxΩ)
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hinv_bd (norm_nonneg _)))
            (abs_nonneg _) S.rhoMax_pos.le
      _ = S.rhoMax * lam⁻¹ * (‖gradU x‖ * ‖gradU x‖) := by ring
  have hb_nn : ∀ᵐ x ∂volume.restrict (hStruct.bulkOpen : Set _), 0 ≤ b x := by
    filter_upwards [ae_restrict_mem hBulk_m, hStruct.hessian_bounds_ae] with x hxB hH
    have hpsd := (matrix_inv_props_of_loewner_ge hStruct.lam_pos hH.1 hH.2.1).2.1
    have hnn := hpsd.dotProduct_mulVec_nonneg (gradU x).ofLp
    have heq : ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ =
        (gradU x).ofLp ⬝ᵥ ((hessianMatrix φ x)⁻¹ *ᵥ (gradU x).ofLp) := by
      simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec, dotProduct, mul_comm]
    exact mul_nonneg (S.pos_ρ x (interior_subset hxB.1)).le (by rw [heq]; simpa using hnn)
  obtain ⟨c_jump, _, hc_pos, _, _, hc_bound⟩ := exists_jumpGradPhi_bounds hStruct
  have hs_nn : ∀ᵐ x ∂μTear, 0 ≤ s x := by
    filter_upwards [ae_restrict_mem hTear_m] with x hx
    exact div_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (sq_nonneg _))
      (norm_nonneg _)
  have hs_int_Vn : ∀ n, IntegrableOn s (tear g.Ω g.G g.Y ∩ V n)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro n
    have hmem_j := (jump_ibp_on_open hd S hStruct ⟨u, hu_h1⟩ (hV_open n) (hV_cl_comp n)
      (hV_cl_sub n)).1
    have hV_sub_Ω : V n ⊆ S.Ω :=
      subset_closure.trans ((hV_cl_sub n).trans
        ((regularDomain_subset_interior hStruct).trans interior_subset))
    have hρ_m : AEStronglyMeasurable S.ρ
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V n)) :=
      (S.continuousOn_ρ.mono (Set.inter_subset_right.trans hV_sub_Ω)).aestronglyMeasurable
        (hTear_m.inter (hV_open n).measurableSet)
    have hnorm_j : AEStronglyMeasurable (fun x => ‖g.jumpGradPhi x‖)
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V n)) :=
      (aestronglyMeasurable_jumpGradPhi_and_tearNormal hStruct).1.norm.mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hmeas : AEStronglyMeasurable s
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ V n)) := by
      have heq : s = fun x => (S.ρ x * (g.traceJump u x) ^ 2) * (‖g.jumpGradPhi x‖)⁻¹ := by
        ext x; simp [s, div_eq_mul_inv]
      rw [heq]
      exact (hρ_m.mul (hmem_j.aestronglyMeasurable.pow 2)).mul
        hnorm_j.aemeasurable.inv.aestronglyMeasurable
    refine (hmem_j.integrable_sq.const_mul (S.rhoMax / c_jump)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (hTear_m.inter (hV_open n).measurableSet)] with x hx
    have hxΩ : x ∈ S.Ω := hV_sub_Ω hx.2
    have hx_reg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
      ⟨hx.1, (hV_cl_sub n (subset_closure hx.2)).2⟩
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (S.pos_ρ x hxΩ).le (sq_nonneg _)) (norm_nonneg _))]
    calc
      S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖
        = (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump u x) ^ 2 := by ring
      _ ≤ (S.rhoMax / c_jump) * (g.traceJump u x) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div₀ S.rhoMax_pos.le (S.le_rhoMax hxΩ) hc_pos (hc_bound x hx_reg))
            (sq_nonneg _)
  have hUregc_m : MeasurableSet Uregc := (regularDomain hStruct).isOpen.measurableSet.compl
  have hs_meas_tear : AEStronglyMeasurable s μTear := by
    have hres_eq : μTear.restrict (⋃ n, V n) = μTear := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [hV_union, ae_iff]
      change ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y))
          Uregc = 0
      rw [Measure.restrict_apply hUregc_m]
      have hsub : Uregc ∩ tear g.Ω g.G g.Y ⊆ junctions g.Ω g.G g.Y := by
        intro x ⟨hnot, hxT⟩
        by_contra hnotJ
        exact hnot ⟨hxT.1, hnotJ⟩
      exact measure_mono_null hsub (hStruct.hausdorff_junctions_eq_zero hd)
    rw [← hres_eq]
    refine aestronglyMeasurable_iUnion_iff.mpr fun n => ?_
    dsimp only [μTear]
    rw [Measure.restrict_restrict (hV_open n).measurableSet, Set.inter_comm]
    exact (hs_int_Vn n).aestronglyMeasurable
  -- Convert Step 3–4 bound on each `V n` into `lintegral` inequalities.
  have hlint_le : ∀ n : ℕ,
      (∫⁻ x in (hStruct.bulkOpen : Set _),
        (V n).indicator (fun x => ENNReal.ofReal (b x)) x ∂volume) +
      (∫⁻ x, (V n).indicator (fun x => ENNReal.ofReal (s x)) x ∂μTear) ≤
        ENNReal.ofReal M := by
    intro n
    have hstep := jump_energy_on_open_le hd S hφ_conv hStruct hfin hu_h1
      (hV_open n) (hV_cl_comp n) (hV_cl_sub n)
    have hVb_sub_bulk : V n \ tear g.Ω g.G g.Y ⊆ (hStruct.bulkOpen : Set _) :=
      fun _ hx => ⟨(hV_cl_sub n (subset_closure hx.1)).1, hx.2⟩
    have h1_eq : ∫⁻ x in (hStruct.bulkOpen : Set _),
          (V n).indicator (fun x => ENNReal.ofReal (b x)) x ∂volume =
        ENNReal.ofReal (∫ x in V n \ tear g.Ω g.G g.Y, b x ∂volume) := by
      have hset : (hStruct.bulkOpen : Set _) ∩ V n = V n \ tear g.Ω g.G g.Y := by
        ext x
        simp only [JumpStructureProps.bulkOpen, Opens.coe_mk, Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨⟨_, hnot⟩, hxV⟩ => ⟨hxV, hnot⟩,
          fun ⟨hxV, hnot⟩ => ⟨⟨(hV_cl_sub n (subset_closure hxV)).1, hnot⟩, hxV⟩⟩
      rw [lintegral_indicator (hV_open n).measurableSet,
        Measure.restrict_restrict (hV_open n).measurableSet, Set.inter_comm, hset]
      exact (ofReal_integral_eq_lintegral_ofReal
        (hb_int_bulk.mono_measure (Measure.restrict_mono hVb_sub_bulk le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hVb_sub_bulk hb_nn)).symm
    have h2_eq : ∫⁻ x, (V n).indicator (fun x => ENNReal.ofReal (s x)) x ∂μTear =
        ENNReal.ofReal (∫ x in tear g.Ω g.G g.Y ∩ V n, s x
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [lintegral_indicator (hV_open n).measurableSet]
      dsimp only [μTear]
      rw [Measure.restrict_restrict (hV_open n).measurableSet, Set.inter_comm]
      exact (ofReal_integral_eq_lintegral_ofReal (hs_int_Vn n)
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hs_nn)).symm
    have hb_int_nn : 0 ≤ ∫ x in V n \ tear g.Ω g.G g.Y, b x ∂volume :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hVb_sub_bulk hb_nn)
    have hs_int_nn : 0 ≤ ∫ x in tear g.Ω g.G g.Y ∩ V n, s x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hs_nn)
    rw [h1_eq, h2_eq, ← ENNReal.ofReal_add hb_int_nn hs_int_nn]
    exact ENNReal.ofReal_le_ofReal hstep
  -- Pass to `⨆ n` via `lintegral_iSup'`.
  have hbulk_sup : (⨆ n, ∫⁻ x in (hStruct.bulkOpen : Set _),
        (V n).indicator (fun x => ENNReal.ofReal (b x)) x ∂volume) =
      ∫⁻ x in (hStruct.bulkOpen : Set _), ENNReal.ofReal (b x) ∂volume := by
    rw [← lintegral_iSup']
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hBulk_m] with x hxB
      have hxU : x ∈ ⋃ n, V n := by
        rw [hV_union]; exact bulkOpen_subset_regularDomain hStruct hxB
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hxU
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · by_cases h : x ∈ V n
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le
      · refine le_iSup_of_le n₀ ?_
        rw [Set.indicator_of_mem hn₀]
    · intro n
      exact (hb_int_bulk.aestronglyMeasurable.aemeasurable.ennreal_ofReal).indicator
        (hV_open n).measurableSet
    · refine ae_of_all _ fun x m n hmn => ?_
      dsimp only
      by_cases hm : x ∈ V m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hV_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
  have hsurf_sup : (⨆ n, ∫⁻ x, (V n).indicator (fun x => ENNReal.ofReal (s x)) x ∂μTear) =
      ∫⁻ x, ENNReal.ofReal (s x) ∂μTear := by
    rw [← lintegral_iSup']
    · have hae_U : ∀ᵐ x ∂μTear, x ∈ ⋃ n, V n := by
        rw [hV_union, ae_iff]
        change ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y))
            Uregc = 0
        rw [Measure.restrict_apply hUregc_m]
        have hsub : Uregc ∩ tear g.Ω g.G g.Y ⊆ junctions g.Ω g.G g.Y := fun x ⟨hnot, hxT⟩ => by
          by_contra hnotJ; exact hnot ⟨hxT.1, hnotJ⟩
        exact measure_mono_null hsub (hStruct.hausdorff_junctions_eq_zero hd)
      refine lintegral_congr_ae ?_
      filter_upwards [hae_U] with x hxU
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hxU
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · by_cases h : x ∈ V n
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le
      · refine le_iSup_of_le n₀ ?_
        rw [Set.indicator_of_mem hn₀]
    · intro n
      exact (hs_meas_tear.aemeasurable.ennreal_ofReal).indicator (hV_open n).measurableSet
    · refine ae_of_all _ fun x m n hmn => ?_
      dsimp only
      by_cases hm : x ∈ V m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hV_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
  have hsum_lint_le :
      (∫⁻ x in (hStruct.bulkOpen : Set _), ENNReal.ofReal (b x) ∂volume) +
      (∫⁻ x, ENNReal.ofReal (s x) ∂μTear) ≤ ENNReal.ofReal M := by
    rw [← hbulk_sup, ← hsurf_sup, ENNReal.iSup_add]
    refine iSup_le fun n₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun n₂ => ?_
    set N := max n₁ n₂
    have h1 : ∫⁻ x in (hStruct.bulkOpen : Set _),
          (V n₁).indicator (fun x => ENNReal.ofReal (b x)) x ∂volume ≤
        ∫⁻ x in (hStruct.bulkOpen : Set _),
          (V N).indicator (fun x => ENNReal.ofReal (b x)) x ∂volume :=
      lintegral_mono fun x => by
        by_cases h : x ∈ V n₁
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hV_mono (le_max_left _ _) h)]
        · rw [Set.indicator_of_notMem h]; exact bot_le
    have h2 : ∫⁻ x, (V n₂).indicator (fun x => ENNReal.ofReal (s x)) x ∂μTear ≤
        ∫⁻ x, (V N).indicator (fun x => ENNReal.ofReal (s x)) x ∂μTear :=
      lintegral_mono fun x => by
        by_cases h : x ∈ V n₂
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hV_mono (le_max_right _ _) h)]
        · rw [Set.indicator_of_notMem h]; exact bot_le
    exact (add_le_add h1 h2).trans (hlint_le N)
  -- Deduce `IntegrableOn s tear μHE[d - 1]`, hence `u ∈ jumpDomain hd S hStruct`.
  have hs_int : IntegrableOn s (tear g.Ω g.G g.Y)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hs_meas_tear, ?_⟩
    have hcongr : ∫⁻ x, ‖s x‖ₑ ∂μTear = ∫⁻ x, ENNReal.ofReal (s x) ∂μTear := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs_nn] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, hcongr]
    exact (le_add_left le_rfl |>.trans hsum_lint_le).trans_lt ENNReal.ofReal_lt_top
  have hu_dom : u ∈ jumpDomain hd S hStruct := ⟨hu_h1, hs_int⟩
  -- Compare `(jumpQuadraticForm hd S hStruct).toENNReal u` with `dualLowerForm S φ hφ_conv u`.
  unfold NonnegQuadraticForm.toENNReal
  change (if h : u ∈ jumpDomain hd S hStruct then
      ENNReal.ofReal ((jumpQuadraticForm hd S hStruct).form ⟨u, h⟩) else ⊤) ≤ _
  simp only [hu_dom, ↓reduceDIte]
  have hbulk_μ : ∫ x, ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂S.μ =
      ∫ x in (hStruct.bulkOpen : Set _), b x ∂volume := by
    change ∫ x, ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫
        ∂((volume.restrict S.Ω).withDensity (fun x => ENNReal.ofReal (S.ρ x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (S.continuousOn_ρ.aemeasurable S.measurableSet_Ω |>.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hres : ∫ x in S.Ω,
          (ENNReal.ofReal (S.ρ x)).toReal •
            ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂volume =
        ∫ x in (hStruct.bulkOpen : Set _),
          (ENNReal.ofReal (S.ρ x)).toReal •
            ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂volume := by
      let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
        (ENNReal.ofReal (S.ρ x)).toReal •
          ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫
      change (∫ x, f x ∂volume.restrict S.Ω) = ∫ x, f x ∂volume.restrict (hStruct.bulkOpen : Set _)
      rw [hStruct.volume_restrict_bulkOpen_eq]
    rw [hres]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hBulk_m] with x hxB
    rw [smul_eq_mul, ENNReal.toReal_ofReal (S.pos_ρ x (interior_subset hxB.1)).le]
  have hsurf_sq : (∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump u x * g.traceJump u x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in tear g.Ω g.G g.Y, s x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only [s]; ring)
  have hQ_eq : (jumpQuadraticForm hd S hStruct).form ⟨u, hu_dom⟩ =
      (∫ x in (hStruct.bulkOpen : Set _), b x ∂volume) +
      (∫ x in tear g.Ω g.G g.Y, s x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
    change (∫ x, ⟪gradU x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (gradU x)⟫ ∂S.μ) +
      (∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump u x * g.traceJump u x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) = _
    rw [hbulk_μ, hsurf_sq]
  have hb_int_nn : 0 ≤ ∫ x in (hStruct.bulkOpen : Set _), b x ∂volume :=
    integral_nonneg_of_ae hb_nn
  have hs_int_nn : 0 ≤ ∫ x in tear g.Ω g.G g.Y, s x
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_nonneg_of_ae hs_nn
  rw [hQ_eq, ENNReal.ofReal_add hb_int_nn hs_int_nn,
    ofReal_integral_eq_lintegral_ofReal hb_int_bulk hb_nn,
    ofReal_integral_eq_lintegral_ofReal hs_int hs_nn]
  exact hsum_lint_le.trans_eq (ENNReal.ofReal_toReal hfin.ne)

/-- **Lemma 5.3 Part 1 & Part 2 (parameterized by `hStruct : JumpStructureProps`):**
combines `lem_jump_lower_of_struct` with `Transport.LowerBound.lem_lower_bound_a`. -/
theorem lem_jump_lower_of_struct_liminf {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u_disc : ∀ m, WeightedVec (T m).m (T m).m_pos)
    (u : Lp ℝ 2 S.μ)
    (hweak : Tendsto
      (fun m => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T m) (w m) (hw m) (u_disc m)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) u))) :
    letI : NeZero d := ⟨by omega⟩
    let Q := jumpQuadraticForm hd S hStruct
    Q.toENNReal u ≤ dualLowerForm S φ (hφ.convexOn_interior hY hν) u ∧
    Q.toENNReal u ≤
      liminf (fun m => ENNReal.ofReal (graphEnergy S (T m) (w m) (u_disc m))) atTop := by
  have : NeZero d := ⟨by omega⟩
  have h1 := lem_jump_lower_of_struct hd S (hφ.convexOn_interior hY hν) hStruct u
  exact ⟨h1, h1.trans (lem_lower_bound_a S hY T w hw hν hH2 hφ u_disc u hweak)⟩

/-- **Lemma 5.3 (`lem:jump-lower`, `sections/discontinuoustransport.tex:171-177`):**
Lower bound under `d ≥ 2`, `(H1)`, `(H2)`, and `(J)`:
1. `Q(u) ≤ Q̃(u)` in `ℝ≥0∞` (so `Q̃(u) < ∞ ⇒ u ∈ D(Q)` and `Q(u) ≤ Q̃(u)`);
2. whenever `I_k u_k ⇀ u` weakly in `L²(μ)`, `Q(u) ≤ liminf_k Q_k(u_k)` in `ℝ≥0∞` (in particular
   `liminf_k Q_k(u_k) = +∞` when `u ∉ D(Q)`). -/
theorem lem_jump_lower {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (u_disc : ∀ m, WeightedVec (T m).m (T m).m_pos)
    (u : Lp ℝ 2 S.μ)
    (hweak : Tendsto
      (fun m => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T m) (w m) (hw m) (u_disc m)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) u))) :
    letI : NeZero d := ⟨by omega⟩
    let hStruct := lem_jump_structure hd S hY hν hφ hJ
    let Q := jumpQuadraticForm hd S hStruct
    Q.toENNReal u ≤ dualLowerForm S φ (hφ.convexOn_interior hY hν) u ∧
    Q.toENNReal u ≤
      liminf (fun m => ENNReal.ofReal (graphEnergy S (T m) (w m) (u_disc m))) atTop := by
  exact lem_jump_lower_of_struct_liminf hd S hY T w hw hν hH2 hφ
    (lem_jump_structure hd S hY hν hφ hJ) u_disc u hweak

end Steps3To5

end LaguerreLaplacian
