/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Transport.Forms

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Sample Geometry: Cell Radii and Boundary-Layer Energy (`lem:sample-geometry`)

Complete sorry-free proof of **Lemma 3.5** (`lem:sample-geometry`,
`sections/fourestimates.tex:237-286`) under `(H1)`, `(H2)`, and the distributional lower Hessian
bound `D²φ ≥ λ I` (`λ > 0`):

1. **Discrete Kantorovich extension & uniform convergence:** extending any balanced discrete
   weight vector `w` via its double `c`-transform yields a continuous Kantorovich potential `w̃`
   on `Y` whose Brenier potential agrees with `discreteBrenierPotential T w` on `S.Ω`, enabling
   direct application of `ext_kantorovich_stability` (`EXT-OT-3`) to obtain `ε_k → 0`.
2. **Shrinking Laguerre cells (`eq:cells-shrink`):** using
   `ext_distHessian_lower_iff_strongConvexOn` (`EXT-CVX-3b`) and
   `Analysis.quadratic_growth_legendreGrad`, every `x ∈ L_k^i` satisfies
   `‖x - x_k^i‖ ≤ r_k = 2 √(ε_k / λ) → 0`.
3. **Cell-boundary decomposition & Gauss--Green divergence measure (`eq:boundary-layer`):**
   using `ext_gauss_green_convex` (`EXT-PDE-1`), the nonnegative facet divergence measure `σ_k`
   of the pulled-back seeds converges narrowly to `d • volume.restrict S.Ω`. Cocoercivity
   (`Analysis.legendreGrad_cocoercive`) dominates the boundary-layer energy by `σ_k(K_{2η})`, and
   Mathlib's Portmanteau theorem (`FiniteMeasure.limsup_measure_closed_le_of_tendsto`) closes
   `lim_{η ↓ 0} limsup_k E_k(η) = 0`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Discrete Kantorovich Extension and Potential Stability -/

section DiscreteStability

/-- On `S.Ω`, `discreteBrenierPotential T w` is continuous. -/
lemma continuous_discreteBrenierPotential {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    Continuous (discreteBrenierPotential T w) := by
  unfold discreteBrenierPotential
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  fun_prop

/-- On `S.Ω`, `discreteCTransform T w` is continuous. -/
lemma continuous_discreteCTransform {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    Continuous (discreteCTransform T w) := by
  have h : discreteCTransform T w =
      fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - discreteBrenierPotential T w x := by
    ext x
    linarith [discreteBrenierPotential_eq_sub T w x]
  rw [h]
  exact (continuous_const.mul (continuous_norm.pow 2)).sub (continuous_discreteBrenierPotential T w)

/-- On `laguerreCell Ω T w i`, `discreteCTransform T w x = quadCost x (T.z i) - w i`. -/
lemma discreteCTransform_eq_on_laguerreCell {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {i : Fin T.n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ laguerreCell Ω T w i) :
    discreteCTransform T w x = quadCost x (T.z i) - w i := by
  unfold discreteCTransform
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ i)
  · rw [Finset.le_inf'_iff]
    intro j _
    exact hx.2 j

/-- On `laguerreCell Ω T w i`, `discreteBrenierPotential T w` equals its `i`-th affine piece. -/
lemma discreteBrenierPotential_eq_on_laguerreCell {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {i : Fin T.n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ laguerreCell Ω T w i) :
    discreteBrenierPotential T w x =
      ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i := by
  rw [discreteBrenierPotential_eq_sub, discreteCTransform_eq_on_laguerreCell T w hx]
  unfold quadCost
  rw [norm_sub_sq_real]
  ring

/-- Every `x` satisfies `⟪x, z^i⟫ - ½ ‖z^i‖² + w^i ≤ discreteBrenierPotential T w x`. -/
lemma affine_le_discreteBrenierPotential {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    (i : Fin T.n) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤ discreteBrenierPotential T w x :=
  Finset.le_sup' (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)

/-- Every balanced Laguerre cell is nonempty. -/
lemma nonempty_laguerreCell_of_balanced {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) (i : Fin T.n) :
    (laguerreCell S.Ω T w i).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h0 := hw i
  rw [h, measure_empty] at h0
  exact (ENNReal.ofReal_pos.mpr (T.m_pos i)).ne h0

/-- Continuous `c`-transform extension `w̃(y) = ½ ‖y‖² - (φ_disc)*(y)` of discrete weights `w`. -/
private noncomputable def discreteWeightExt {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2 - Analysis.legendreConj S.Ω (discreteBrenierPotential T w) y

private lemma continuous_legendreConj_of_continuous {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ Ω) :
    Continuous (Analysis.legendreConj Ω φ) := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hR' : ∀ x ∈ Ω, ‖x‖ ≤ max R 0 := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
  have hlip : LipschitzWith (Real.toNNReal (max R 0)) (Analysis.legendreConj Ω φ) := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
    have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
        Analysis.legendreConj Ω φ u - Analysis.legendreConj Ω φ v ≤ max R 0 * dist u v := by
      intro u v
      unfold Analysis.legendreConj
      rw [sub_le_iff_le_add]
      refine csSup_le (hΩne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hcont : ContinuousOn (fun y => ⟪y, v⟫ - φ y) Ω :=
        (continuous_id.inner continuous_const).continuousOn.sub hφ
      obtain ⟨_, _, hmax⟩ := hΩ.exists_isMaxOn hΩne hcont
      have hbdd : BddAbove ((fun y => ⟪y, v⟫ - φ y) '' Ω) :=
        ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
      have hv : ⟪x, v⟫ - φ x ≤ sSup ((fun y => ⟪y, v⟫ - φ y) '' Ω) :=
        le_csSup hbdd ⟨x, hx, rfl⟩
      have hcs : ⟪x, u⟫ - ⟪x, v⟫ ≤ max R 0 * dist u v := by
        rw [← inner_sub_right, dist_eq_norm]
        calc
          ⟪x, u - v⟫ ≤ |⟪x, u - v⟫| := le_abs_self _
          _ ≤ ‖x‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
          _ ≤ max R 0 * ‖u - v‖ := mul_le_mul_of_nonneg_right (hR' x hx) (norm_nonneg _)
      dsimp only
      linarith
    rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (le_max_right R 0)]
    have h2 := hstep p₂ p₁
    rw [dist_comm] at h2
    exact ⟨by linarith, hstep p₁ p₂⟩
  exact hlip.continuous

private lemma discreteWeightExt_continuous {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    Continuous (discreteWeightExt S T w) :=
  (continuous_const.mul (continuous_norm.pow 2)).sub
    (continuous_legendreConj_of_continuous S.isCompact_Ω S.nonempty_Ω
      (continuous_discreteBrenierPotential T w).continuousOn)

private lemma discreteWeightExt_le_sub {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) (y : EuclideanSpace ℝ (Fin d)) :
    discreteWeightExt S T w y ≤ quadCost x y - discreteCTransform T w x := by
  unfold discreteWeightExt quadCost
  have hsub := Analysis.sub_le_legendreConj S.isCompact_Ω
    (continuous_discreteBrenierPotential T w).continuousOn hx y
  have hdb := discreteBrenierPotential_eq_sub T w x
  rw [norm_sub_sq_real]
  linarith

private lemma discreteWeightExt_apply_seed {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) (i : Fin T.n) :
    discreteWeightExt S T w (T.z i) = w i := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := nonempty_laguerreCell_of_balanced S T hw i
    have hle := discreteWeightExt_le_sub S T w hx.1 (T.z i)
    rw [discreteCTransform_eq_on_laguerreCell T w hx] at hle
    linarith
  · unfold discreteWeightExt Analysis.legendreConj
    have hsup : sSup ((fun x => ⟪x, T.z i⟫ - discreteBrenierPotential T w x) '' S.Ω) ≤
        (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 - w i := by
      refine csSup_le (S.nonempty_Ω.image _) ?_
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      linarith [affine_le_discreteBrenierPotential T w i x]
    linarith

private lemma cTransform_discreteWeightExt_eq {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    cTransform Y (discreteWeightExt S T w) x = discreteCTransform T w x := by
  unfold cTransform
  have hYne : Y.Nonempty := ⟨T.z ⟨0, Nat.pos_of_ne_zero (NeZero.ne T.n)⟩, T.z_mem _⟩
  have hcont : ContinuousOn (fun y => quadCost x y - discreteWeightExt S T w y) Y := by
    have h1 : Continuous (fun y => quadCost x y - discreteWeightExt S T w y) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).sub
        (discreteWeightExt_continuous S T w)
    exact h1.continuousOn
  obtain ⟨y_min, _, hmin⟩ := hY.exists_isMinOn hYne hcont
  have hbdd : BddBelow ((fun y => quadCost x y - discreteWeightExt S T w y) '' Y) :=
    ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  apply le_antisymm
  · unfold discreteCTransform
    rw [Finset.le_inf'_iff]
    intro i _
    have hi : sInf ((fun y => quadCost x y - discreteWeightExt S T w y) '' Y) ≤
        quadCost x (T.z i) - discreteWeightExt S T w (T.z i) :=
      csInf_le hbdd ⟨T.z i, T.z_mem i, rfl⟩
    rwa [discreteWeightExt_apply_seed S T hw i] at hi
  · refine le_csInf (hYne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    linarith [discreteWeightExt_le_sub S T w hx y]

/-- Integral of any function against the discrete target measure `T.measure`. -/
lemma integral_discreteTarget_measure {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂T.measure = ∑ i : Fin T.n, T.m i * f (T.z i) := by
  unfold DiscreteTarget.measure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (T.m_pos i).le, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (a := T.z i) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Evaluation of a finite sum of measures on a set. -/
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Splitting a Bochner set integral over a finite `AEDisjoint` union (fast Finset induction). -/
private lemma setIntegral_finset_biUnion_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {A : ι → Set α} {f : α → ℝ}
    (hm : ∀ i ∈ s, MeasurableSet (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → AEDisjoint μ (A i) (A j))
    (hf : IntegrableOn f (⋃ i ∈ s, A i) μ) :
    ∫ x in ⋃ i ∈ s, A i, f x ∂μ = ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hmt : MeasurableSet (⋃ i ∈ t, A i) :=
      Finset.measurableSet_biUnion t fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hdisj : AEDisjoint μ (A a) (⋃ i ∈ t, A i) := by
      change μ (A a ∩ ⋃ i ∈ t, A i) = 0
      rw [Set.inter_iUnion₂]
      refine measure_biUnion_null_iff t.countable_toSet |>.mpr fun i hi => ?_
      exact hd a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hfa : IntegrableOn f (A a) μ := hf.mono_set (by
      rw [Finset.set_biUnion_insert]; exact subset_union_left)
    have hft : IntegrableOn f (⋃ i ∈ t, A i) μ := hf.mono_set (by
      rw [Finset.set_biUnion_insert]; exact subset_union_right)
    rw [setIntegral_union₀ hdisj hmt.nullMeasurableSet hfa hft,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        hft]

/-- Splitting an `S.μ`-integral over the Laguerre cells. -/
lemma integral_eq_sum_setIntegral_laguerreCell {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f S.μ) :
    ∫ x, f x ∂S.μ = ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i, f x ∂S.μ := by
  have hae : ∀ᵐ x ∂S.μ, x ∈ S.Ω := ae_iff.mpr S.μ_compl_Ω
  have hcompl : ∫ x, f x ∂S.μ = ∫ x in S.Ω, f x ∂S.μ := by
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i) = S.Ω := by
    simpa using iUnion_laguerreCell S.Ω T w
  rw [hcompl]
  conv_lhs => rw [← hunion]
  exact setIntegral_finset_biUnion_ae Finset.univ
    (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)
    (fun i _ j _ hij => μ_laguerreFacet_eq_zero S T w hij)
    (by rw [hunion]; exact hf.integrableOn)

private lemma cTransform_continuous {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (hYne : Y.Nonempty)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Y) :
    Continuous (cTransform Y w) := by
  have h : cTransform Y w = fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Y w x := by
    ext x; unfold brenierFromKantorovich; ring
  rw [h]
  obtain ⟨_, hK⟩ := brenierFromKantorovich_lipschitzWith hY hYne hw
  exact (continuous_const.mul (continuous_norm.pow 2)).sub hK.continuous

/-- Every balanced discrete Kantorovich potential `w` extends to a continuous Kantorovich
potential `wExt` on `Y` whose Brenier potential agrees with `discreteBrenierPotential T w` on
`S.Ω`. -/
theorem exists_isBrenierPotential_discrete {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y) (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) :
    ∃ φ_ext : EuclideanSpace ℝ (Fin d) → ℝ,
      IsBrenierPotential S Y T.measure φ_ext ∧
      ∀ x ∈ S.Ω, φ_ext x = discreteBrenierPotential T w x := by
  let wExt := discreteWeightExt S T w
  have hYne : Y.Nonempty := ⟨T.z ⟨0, Nat.pos_of_ne_zero (NeZero.ne T.n)⟩, T.z_mem _⟩
  refine ⟨brenierFromKantorovich Y wExt,
    ⟨wExt, ⟨(discreteWeightExt_continuous S T w).continuousOn, ?_⟩, fun _ => rfl⟩,
    fun x hx => ?_⟩
  · intro w' hw'
    unfold kantorovichDual
    have hcont_c' : Continuous (cTransform Y w') := cTransform_continuous hY hYne hw'
    have hcont_cw : Continuous (cTransform Y wExt) :=
      cTransform_continuous hY hYne (discreteWeightExt_continuous S T w).continuousOn
    have hae_Ω : ∀ᵐ x ∂S.μ, x ∈ S.Ω := ae_iff.mpr S.μ_compl_Ω
    have hint_c' : Integrable (cTransform Y w') S.μ := by
      obtain ⟨x₀, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω hcont_c'.norm.continuousOn
      refine Integrable.mono' (integrable_const ‖cTransform Y w' x₀‖)
        hcont_c'.aestronglyMeasurable ?_
      filter_upwards [hae_Ω] with x hx
      exact hmax hx
    have hint_cw : Integrable (cTransform Y wExt) S.μ := by
      obtain ⟨x₀, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω hcont_cw.norm.continuousOn
      refine Integrable.mono' (integrable_const ‖cTransform Y wExt x₀‖)
        hcont_cw.aestronglyMeasurable ?_
      filter_upwards [hae_Ω] with x hx
      exact hmax hx
    rw [integral_eq_sum_setIntegral_laguerreCell S T w hint_c',
        integral_eq_sum_setIntegral_laguerreCell S T w hint_cw,
        integral_discreteTarget_measure T w',
        integral_discreteTarget_measure T wExt,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hconst : ∀ c : ℝ, T.m i * c = ∫ _ in laguerreCell S.Ω T w i, c ∂S.μ := fun c => by
      rw [setIntegral_const, Measure.real, hw i, ENNReal.toReal_ofReal (T.m_pos i).le, smul_eq_mul]
    rw [hconst (w' (T.z i)), hconst (wExt (T.z i)),
      ← integral_add hint_c'.integrableOn (integrable_const _),
      ← integral_add hint_cw.integrableOn (integrable_const _)]
    refine setIntegral_mono_on (hint_c'.integrableOn.add (integrable_const _))
      (hint_cw.integrableOn.add (integrable_const _))
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet fun x hx => ?_
    have hcont_f : ContinuousOn (fun y => quadCost x y - w' y) Y :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub hw'
    obtain ⟨_, _, hmin⟩ := hY.exists_isMinOn hYne hcont_f
    have hbdd_f : BddBelow ((fun y => quadCost x y - w' y) '' Y) :=
      ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
    have hle' : cTransform Y w' x ≤ quadCost x (T.z i) - w' (T.z i) :=
      csInf_le hbdd_f ⟨T.z i, T.z_mem i, rfl⟩
    have heq_w : cTransform Y wExt x = quadCost x (T.z i) - w i := by
      rw [cTransform_discreteWeightExt_eq S hY T hw hx.1,
          discreteCTransform_eq_on_laguerreCell T w hx]
    have hw_seed : wExt (T.z i) = w i := discreteWeightExt_apply_seed S T hw i
    linarith
  · rw [brenierFromKantorovich, cTransform_discreteWeightExt_eq S hY T hw hx,
        discreteBrenierPotential_eq_sub]

/-- Uniform convergence `φ_k → φ` on `S.Ω` for normalized discrete Brenier potentials. -/
theorem tendstoUniformlyOn_discreteBrenierPotential {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior S.Ω)
    (hφ_norm : φ x₀ = 0)
    (hw_norm : ∀ k, discreteBrenierPotential (T k) (w k) x₀ = 0) :
    TendstoUniformlyOn (fun k => discreteBrenierPotential (T k) (w k)) φ atTop S.Ω := by
  have hchoose : ∀ k, ∃ φ_ext, IsBrenierPotential S Y (T k).measure φ_ext ∧
      ∀ x ∈ S.Ω, φ_ext x = discreteBrenierPotential (T k) (w k) x :=
    fun k => exists_isBrenierPotential_discrete S hY (T k) (hw k)
  choose φs hφs hφs_eq using hchoose
  have hνs : ∀ k, (T k).measure Yᶜ = 0 := fun k => (T k).measure_compl_eq_zero hY.measurableSet
  have hφs_norm : ∀ k, φs k x₀ = 0 := fun k => by
    rw [hφs_eq k x₀ (interior_subset hx₀), hw_norm k]
  have hunif := ext_kantorovich_stability S hY hνs hν hH2 hx₀ hφs hφs_norm hφ hφ_norm
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with k hk x hx
  rw [← hφs_eq k x hx]
  exact hk x hx

/-- `potentialError S.Ω φ₁ φ₂` upper-bounds `|φ₁ x - φ₂ x|` on `S.Ω` and is nonnegative. -/
lemma abs_sub_le_potentialError {d : ℕ} (S : SourceData d)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContinuousOn φ₁ S.Ω) (hφ₂ : ContinuousOn φ₂ S.Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    |φ₁ x - φ₂ x| ≤ potentialError S.Ω φ₁ φ₂ := by
  have hcont : ContinuousOn (fun y => |φ₁ y - φ₂ y|) S.Ω := (hφ₁.sub hφ₂).abs
  obtain ⟨_, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω hcont
  exact le_csSup ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩ ⟨x, hx, rfl⟩

lemma potentialError_nonneg {d : ℕ} (S : SourceData d)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContinuousOn φ₁ S.Ω) (hφ₂ : ContinuousOn φ₂ S.Ω) :
    0 ≤ potentialError S.Ω φ₁ φ₂ := by
  obtain ⟨x, hx⟩ := S.nonempty_Ω
  exact (abs_nonneg _).trans (abs_sub_le_potentialError S hφ₁ hφ₂ hx)

lemma tendsto_potentialError_zero_of_tendstoUniformlyOn {d : ℕ} (S : SourceData d)
    {φs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφs : ∀ k, ContinuousOn (φs k) S.Ω) (hφ : ContinuousOn φ S.Ω)
    (hunif : TendstoUniformlyOn φs φ atTop S.Ω) :
    Tendsto (fun k => potentialError S.Ω (φs k) φ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (potentialError_nonneg S (hφs k) hφ)]
  have hle : potentialError S.Ω (φs k) φ ≤ ε / 2 := by
    refine csSup_le (S.nonempty_Ω.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hlt := hN k hk x hx
    rw [Real.dist_eq, abs_sub_comm] at hlt
    exact hlt.le
  linarith

end DiscreteStability

/-! ## Section 2: Cell Radius Estimate (`eq:cells-shrink`) -/

section CellRadius

lemma pulledBackSeed_eq_legendreGrad {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    (p : EuclideanSpace ℝ (Fin d)) :
    pulledBackSeed S.Ω φ p =
      Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p :=
  Analysis.gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p

/-- Quantitative cell radius bound `‖x - x^i‖ ≤ 2 √(ε_N / λ)` for any `x ∈ L^i`. -/
theorem laguerreCell_radius_bound {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hlow : HasDistHessianLowerBound S.Ω φ lam)
    (i : Fin T.n) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ laguerreCell S.Ω T w i) :
    ‖x - pulledBackSeed S.Ω φ (T.z i)‖ ≤
      2 * Real.sqrt (potentialError S.Ω (discreteBrenierPotential T w) φ / lam) := by
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hlow
  rw [pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc (T.z i)]
  set xi := Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam (T.z i)
  set φd := discreteBrenierPotential T w
  set ε := potentialError S.Ω φd φ
  have hxi_mem : xi ∈ S.Ω :=
    Analysis.legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam (T.z i)
  have hquad :=
    Analysis.quadratic_growth_legendreGrad S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      (T.z i) hx.1
  have hφd_cont : ContinuousOn φd S.Ω := (continuous_discreteBrenierPotential T w).continuousOn
  have hεx : |φd x - φ x| ≤ ε := abs_sub_le_potentialError S hφd_cont hφ_cont hx.1
  have hεxi : |φd xi - φ xi| ≤ ε := abs_sub_le_potentialError S hφd_cont hφ_cont hxi_mem
  have hε_nn : 0 ≤ ε := potentialError_nonneg S hφd_cont hφ_cont
  have hmin : φd x - ⟪x, T.z i⟫ ≤ φd xi - ⟪xi, T.z i⟫ := by
    have h1 := discreteBrenierPotential_eq_on_laguerreCell T w hx
    have h2 := affine_le_discreteBrenierPotential T w i xi
    change φd x = _ at h1
    change _ ≤ φd xi at h2
    linarith
  have hdiff : (lam / 2) * ‖x - xi‖ ^ 2 ≤ 2 * ε := by
    have h1 : φ x - φd x ≤ ε := by linarith [(abs_le.mp hεx).1]
    have h2 : φd xi - φ xi ≤ ε := (abs_le.mp hεxi).2
    linarith
  have hsq : ‖x - xi‖ ^ 2 ≤ (2 * Real.sqrt (ε / lam)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hε_nn hlam.le)]
    have hmul : lam * ‖x - xi‖ ^ 2 ≤ 4 * ε := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hlam.le
    rw [mul_div_cancel_left₀ _ hlam.ne', mul_div_assoc] at hdiv
    linarith
  have hnn : 0 ≤ 2 * Real.sqrt (ε / lam) := by positivity
  nlinarith [norm_nonneg (x - xi)]

end CellRadius

/-! ## Section 3: Laguerre Cell Geometry and Boundary Decomposition -/

section CellGeometry

/-- Any convex set in `ℝ^d` with positive Lebesgue measure has nonempty interior. -/
lemma interior_nonempty_of_convex_volume_pos {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ K) (hvol : 0 < volume K) :
    (interior K).Nonempty := by
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top hconv]
  by_contra hne
  have h0 : volume (affineSpan ℝ K : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_affineSubspace volume (affineSpan ℝ K) hne
  have hle : volume K ≤ 0 := (measure_mono (subset_affineSpan ℝ K)).trans h0.le
  exact hvol.not_ge hle

/-- Every balanced Laguerre cell has nonempty interior. -/
lemma laguerreCell_interior_nonempty {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) (i : Fin T.n) :
    (interior (laguerreCell S.Ω T w i)).Nonempty := by
  refine interior_nonempty_of_convex_volume_pos (convex_laguerreCell S.convex_Ω T w i) ?_
  by_contra h
  have h0 : volume (laguerreCell S.Ω T w i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hres : volume.restrict S.Ω (laguerreCell S.Ω T w i) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans h0.le)
  have hμ0 : S.μ (laguerreCell S.Ω T w i) = 0 := by
    have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w i)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [hw i] at hμ0
  exact (ENNReal.ofReal_pos.mpr (T.m_pos i)).ne' hμ0

/-- Half-space inequality characterizing `quadCost u (z^i) - w^i ≤ quadCost u (z^j) - w^j`. -/
lemma quadCost_le_iff_inner {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    (i j : Fin T.n) (u : EuclideanSpace ℝ (Fin d)) :
    quadCost u (T.z i) - w i ≤ quadCost u (T.z j) - w j ↔
      ⟪u, T.z j - T.z i⟫ ≤ (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j := by
  unfold quadCost
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Along `F^{ij}` (`i ≠ j`), `facetNormal T i j` is an outward unit normal to `L^i`. -/
lemma isOutwardUnitNormal_laguerreCell_facet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ laguerreFacet Ω T w i j) :
    IsOutwardUnitNormal (laguerreCell Ω T w i) x (facetNormal T i j) := by
  have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  have hpos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
  refine ⟨?_, fun y hy => ?_⟩
  · unfold facetNormal
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · unfold facetNormal
    rw [real_inner_smul_right, inner_sub_left]
    have hxhyp : ⟪x, T.z j - T.z i⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
      laguerreFacet_subset_hyperplane Ω T w i j hx
    have hyle := (quadCost_le_iff_inner T w i j y).mp (hy.2 j)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by linarith)

/-- Every facet `F^{ij}` (`i ≠ j`) lies in `frontier (L^i)`. -/
lemma laguerreFacet_subset_frontier_laguerreCell {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) {i j : Fin T.n} (hij : i ≠ j) :
    laguerreFacet Ω T w i j ⊆ frontier (laguerreCell Ω T w i) := by
  intro x hx
  have hcl : x ∈ closure (laguerreCell Ω T w i) :=
    subset_closure hx.1
  refine ⟨hcl, fun hint => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr, hball⟩ := hint
  have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr (fun h => hij (T.z_inj h.symm))
  have hpos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
  let y : EuclideanSpace ℝ (Fin d) := x + (r / (2 * ‖T.z j - T.z i‖)) • (T.z j - T.z i)
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (r / (2 * ‖T.z j - T.z i‖)) • (T.z j - T.z i) := by
      dsimp [y]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : r / (2 * ‖T.z j - T.z i‖) * ‖T.z j - T.z i‖ = r / 2 := by
      field_simp [hpos.ne']
    linarith
  have hy_cell : y ∈ laguerreCell Ω T w i := hball hy_ball
  have hnorm := (isOutwardUnitNormal_laguerreCell_facet T w hij hx).2 y hy_cell
  have hcalc : ⟪y - x, facetNormal T i j⟫ = r / 2 := by
    have hsub : y - x = (r / (2 * ‖T.z j - T.z i‖)) • (T.z j - T.z i) := by
      dsimp [y]; abel
    rw [hsub, facetNormal, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']
  linarith

/-- Exact boundary decomposition of a Laguerre cell:
`frontier (L^i) = (L^i ∩ frontier Ω) ∪ ⋃_{j ≠ i} F^{ij}`. -/
lemma frontier_laguerreCell_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsClosed Ω) {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (i : Fin T.n) :
    frontier (laguerreCell Ω T w i) =
      (laguerreCell Ω T w i ∩ frontier Ω) ∪
        ⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet Ω T w i j := by
  ext x
  constructor
  · intro hx
    have hx_mem : x ∈ laguerreCell Ω T w i :=
      (isClosed_laguerreCell hΩ T w i).closure_eq ▸ hx.1
    by_cases hbd : x ∈ frontier Ω
    · exact Or.inl ⟨hx_mem, hbd⟩
    · right
      have hx_intΩ : x ∈ interior Ω := by
        have hcl : x ∈ closure Ω := subset_closure hx_mem.1
        by_contra hnot
        exact hbd ⟨hcl, hnot⟩
      by_contra hnone
      simp only [mem_iUnion, not_exists] at hnone
      have hstrict : ∀ j : Fin T.n, j ≠ i →
          quadCost x (T.z i) - w i < quadCost x (T.z j) - w j := by
        intro j hji
        refine lt_of_le_of_ne (hx_mem.2 j) fun heq => hnone j hji ⟨hx_mem, hx_mem.1, fun k => ?_⟩
        rw [← heq]
        exact hx_mem.2 k
      let U : Set (EuclideanSpace ℝ (Fin d)) :=
        interior Ω ∩ ⋂ j ∈ Finset.univ.erase i,
          { y | quadCost y (T.z i) - w i < quadCost y (T.z j) - w j }
      have hU_open : IsOpen U :=
        isOpen_interior.inter (isOpen_biInter_finset fun j _ =>
          isOpen_lt
            ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
              continuous_const)
            ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).sub
              continuous_const))
      have hxU : x ∈ U := by
        refine ⟨hx_intΩ, mem_iInter₂.mpr fun j hj => hstrict j (Finset.mem_erase.mp hj).1⟩
      have hU_sub : U ⊆ laguerreCell Ω T w i := by
        intro y hy
        refine ⟨interior_subset hy.1, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · exact (mem_iInter₂.mp hy.2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
      exact hx.2 (mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩)
  · rintro (⟨hx_mem, hx_bd⟩ | hx_fac)
    · refine ⟨subset_closure hx_mem, fun hint => hx_bd.2 ?_⟩
      exact interior_mono (fun _ (hy : _ ∈ laguerreCell Ω T w i) => hy.1) hint
    · simp only [mem_iUnion] at hx_fac
      obtain ⟨j, hji, hxf⟩ := hx_fac
      exact laguerreFacet_subset_frontier_laguerreCell T w hji.symm hxf

/-- Canonical outward unit normal field on `frontier K` via `Classical.choose`. -/
noncomputable def outwardUnitNormal {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : ∃ u, IsOutwardUnitNormal K x u then h.choose else 0

lemma isOutwardUnitNormal_outwardUnitNormal_of_exists {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ u, IsOutwardUnitNormal K x u) :
    IsOutwardUnitNormal K x (outwardUnitNormal K x) := by
  unfold outwardUnitNormal
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

lemma ae_isOutwardUnitNormal_outwardUnitNormal {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier K)),
      IsOutwardUnitNormal K x (outwardUnitNormal K x) := by
  have huniq := (ext_gauss_green_convex hK_comp hK_conv hK_int).2.1
  filter_upwards [huniq] with x hx
  exact isOutwardUnitNormal_outwardUnitNormal_of_exists hx.exists

/-- If `i, j, k` are distinct and `facetNormal T i j = facetNormal T i k`, then
`F^{ij} ∩ F^{ik} = ∅` for any balanced weights. -/
lemma laguerreFacet_inter_empty_of_same_normal {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {i j k : Fin T.n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnorm : facetNormal T i j = facetNormal T i k) :
    laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hxij, hxik⟩
  have hzj : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr fun h => hij (T.z_inj h.symm)
  have hzk : T.z k - T.z i ≠ 0 := sub_ne_zero.mpr fun h => hik (T.z_inj h.symm)
  have hnj_pos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hzj
  have hnk_pos : 0 < ‖T.z k - T.z i‖ := norm_pos_iff.mpr hzk
  set t : ℝ := ‖T.z k - T.z i‖ / ‖T.z j - T.z i‖
  have ht_pos : 0 < t := div_pos hnk_pos hnj_pos
  have hcol : T.z k - T.z i = t • (T.z j - T.z i) := by
    have h1 := congrArg (fun v => ‖T.z k - T.z i‖ • v) hnorm.symm
    simp only [facetNormal, smul_smul] at h1
    rw [mul_inv_cancel₀ hnk_pos.ne', one_smul] at h1
    simpa [t, div_eq_mul_inv] using h1
  have ht_ne : t ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hcol
    have : T.z k = T.z j := by
      have := congrArg (· + T.z i) hcol
      simpa using this
    exact hjk (T.z_inj this.symm)
  have haux : ∀ {a b m : Fin T.n} {s : ℝ}, a ≠ b → 0 < s → s < 1 →
      T.z m - T.z a = s • (T.z b - T.z a) →
      x ∈ laguerreCell S.Ω T w a → x ∈ laguerreCell S.Ω T w b → x ∈ laguerreCell S.Ω T w m →
      False := by
    intro a b m s hab hs0 hs1 hrel hxa hxb hxm
    have hsub : laguerreCell S.Ω T w m ⊆ laguerreHyperplane T w a b := by
      intro y hy
      have hma : ⟪y - x, T.z a - T.z m⟫ ≤ 0 := by
        have h1 := (quadCost_le_iff_inner T w m a y).mp (hy.2 a)
        have h2 : ⟪x, T.z a - T.z m⟫ =
            (1 / 2 : ℝ) * (‖T.z a‖ ^ 2 - ‖T.z m‖ ^ 2) + w m - w a :=
          laguerreFacet_subset_hyperplane S.Ω T w m a ⟨hxm, hxa⟩
        rw [inner_sub_left]; linarith
      have hmb : ⟪y - x, T.z b - T.z m⟫ ≤ 0 := by
        have h1 := (quadCost_le_iff_inner T w m b y).mp (hy.2 b)
        have h2 : ⟪x, T.z b - T.z m⟫ =
            (1 / 2 : ℝ) * (‖T.z b‖ ^ 2 - ‖T.z m‖ ^ 2) + w m - w b :=
          laguerreFacet_subset_hyperplane S.Ω T w m b ⟨hxm, hxb⟩
        rw [inner_sub_left]; linarith
      have hza : T.z a - T.z m = (-s) • (T.z b - T.z a) := by
        rw [← neg_sub (T.z m) (T.z a), hrel, neg_smul]
      have hzb : T.z b - T.z m = (1 - s) • (T.z b - T.z a) := by
        have : T.z b - T.z m = (T.z b - T.z a) - (T.z m - T.z a) := by abel
        rw [this, hrel, sub_smul, one_smul]
      rw [hza, real_inner_smul_right] at hma
      rw [hzb, real_inner_smul_right] at hmb
      have hzero : ⟪y - x, T.z b - T.z a⟫ = 0 := by nlinarith
      rw [inner_sub_left] at hzero
      have hxab : ⟪x, T.z b - T.z a⟫ =
          (1 / 2 : ℝ) * (‖T.z b‖ ^ 2 - ‖T.z a‖ ^ 2) + w a - w b :=
        laguerreFacet_subset_hyperplane S.Ω T w a b ⟨hxa, hxb⟩
      change ⟪y, T.z b - T.z a⟫ = _
      linarith
    have hvol : volume (laguerreCell S.Ω T w m) = 0 :=
      measure_mono_null hsub (volume_laguerreHyperplane_eq_zero T w hab)
    have hres : volume.restrict S.Ω (laguerreCell S.Ω T w m) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol.le)
    have hμ0 : S.μ (laguerreCell S.Ω T w m) = 0 := by
      have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w m)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    rw [hw m] at hμ0
    exact (ENNReal.ofReal_pos.mpr (T.m_pos m)).ne' hμ0
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · exact haux hij ht_pos hlt hcol hxij.1 hxij.2 hxik.2
  · have hcol' : T.z j - T.z i = t⁻¹ • (T.z k - T.z i) := by
      rw [hcol, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    exact haux hik (inv_pos.mpr ht_pos) (inv_lt_one_of_one_lt₀ hgt) hcol'
      hxij.1 hxik.2 hxij.2

/-- Distinct facets of `L^i` intersect in a `μHE[d-1]`-null set. -/
lemma muHE_laguerreFacet_inter_facet_eq_zero {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {i j k : Fin T.n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (laguerreFacet S.Ω T w i j ∩ laguerreFacet S.Ω T w i k) = 0 := by
  by_cases hnorm : facetNormal T i j = facetNormal T i k
  · rw [laguerreFacet_inter_empty_of_same_normal S T hw hij hik hjk hnorm, measure_empty]
  · have huniq := (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
      (convex_laguerreCell S.convex_Ω T w i) (laguerreCell_interior_nonempty S T hw i)).2.1
    have hbad : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        ({x ∈ frontier (laguerreCell S.Ω T w i) |
          ¬ ∃! u, IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u}) = 0 := by
      have h1 := ae_restrict_iff' isClosed_frontier.measurableSet |>.mp huniq
      simpa [ae_iff, not_imp] using h1
    refine measure_mono_null (fun x ⟨hxj, hxk⟩ => ?_) hbad
    refine ⟨laguerreFacet_subset_frontier_laguerreCell T w hij hxj, fun hu => ?_⟩
    have hj := isOutwardUnitNormal_laguerreCell_facet T w hij hxj
    have hk := isOutwardUnitNormal_laguerreCell_facet T w hik hxk
    exact hnorm (hu.unique hj hk)

/-- Every interior facet `F^{ij}` (`i ≠ j`) meets `frontier S.Ω` in a `μHE[d-1]`-null set. -/
lemma muHE_laguerreFacet_inter_frontier_eq_zero {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {i j : Fin T.n} (hij : i ≠ j) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (laguerreFacet S.Ω T w i j ∩ frontier S.Ω) = 0 := by
  have huniq_Ω := (ext_gauss_green_convex S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω).2.1
  have huniq_i := (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
    (convex_laguerreCell S.convex_Ω T w i) (laguerreCell_interior_nonempty S T hw i)).2.1
  have hbad_Ω : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      ({x ∈ frontier S.Ω | ¬ ∃! u, IsOutwardUnitNormal S.Ω x u}) = 0 := by
    have h1 := ae_restrict_iff' isClosed_frontier.measurableSet |>.mp huniq_Ω
    simpa [ae_iff, not_imp] using h1
  have hbad_i : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      ({x ∈ frontier (laguerreCell S.Ω T w i) |
        ¬ ∃! u, IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u}) = 0 := by
    have h1 := ae_restrict_iff' isClosed_frontier.measurableSet |>.mp huniq_i
    simpa [ae_iff, not_imp] using h1
  -- Pick a point `p ∈ L^j` strictly on the `j`-side of `H_{ij}`
  have hp : ∃ p ∈ laguerreCell S.Ω T w j, p ∉ laguerreHyperplane T w i j := by
    by_contra hall
    push Not at hall
    have hvol : volume (laguerreCell S.Ω T w j) = 0 :=
      measure_mono_null hall (volume_laguerreHyperplane_eq_zero T w hij)
    have hres : volume.restrict S.Ω (laguerreCell S.Ω T w j) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol.le)
    have hμ0 : S.μ (laguerreCell S.Ω T w j) = 0 := by
      have hle := Measure.le_iff'.mp S.μ_le_rhoMax_mul_volume (laguerreCell S.Ω T w j)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    rw [hw j] at hμ0
    exact (ENNReal.ofReal_pos.mpr (T.m_pos j)).ne' hμ0
  obtain ⟨p, hpj, hpnot⟩ := hp
  have hsub : laguerreFacet S.Ω T w i j ∩ frontier S.Ω ⊆
      {x ∈ frontier S.Ω | ¬ ∃! u, IsOutwardUnitNormal S.Ω x u} ∪
      {x ∈ frontier (laguerreCell S.Ω T w i) |
        ¬ ∃! u, IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u} := by
    rintro x ⟨hxf, hxbd⟩
    by_cases hΩu : ∃! u, IsOutwardUnitNormal S.Ω x u
    · right
      refine ⟨laguerreFacet_subset_frontier_laguerreCell T w hij hxf, fun hiu => ?_⟩
      obtain ⟨u, huΩ, _⟩ := hΩu
      have hui : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u :=
        ⟨huΩ.1, fun y hy => huΩ.2 y hy.1⟩
      have hni : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x (facetNormal T i j) :=
        isOutwardUnitNormal_laguerreCell_facet T w hij hxf
      have heq : u = facetNormal T i j := hiu.unique hui hni
      have hple : ⟪p - x, facetNormal T i j⟫ ≤ 0 := heq ▸ huΩ.2 p hpj.1
      have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr fun h => hij (T.z_inj h.symm)
      have hpos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
      have hpge : (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j ≤ ⟪p, T.z j - T.z i⟫ := by
        have h1 := (quadCost_le_iff_inner T w j i p).mp (hpj.2 i)
        have h2 : T.z i - T.z j = -(T.z j - T.z i) := (neg_sub _ _).symm
        rw [h2, inner_neg_right] at h1
        linarith
      have hpgt : (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j < ⟪p, T.z j - T.z i⟫ :=
        lt_of_le_of_ne hpge fun h => hpnot h.symm
      have hxhyp : ⟪x, T.z j - T.z i⟫ = (1 / 2 : ℝ) * (‖T.z j‖ ^ 2 - ‖T.z i‖ ^ 2) + w i - w j :=
        laguerreFacet_subset_hyperplane S.Ω T w i j hxf
      have hpos_in : 0 < ⟪p - x, facetNormal T i j⟫ := by
        unfold facetNormal
        rw [real_inner_smul_right, inner_sub_left]
        exact mul_pos (inv_pos.mpr hpos) (by linarith)
      linarith
    · exact Or.inl ⟨hxbd, hΩu⟩
  exact measure_mono_null hsub (measure_union_null hbad_Ω hbad_i)

/-- Splitting a `μHE[d-1]` integral over `frontier (L^i)` into `L^i ∩ frontier Ω` and the
facets `F^{ij}` (`j ≠ i`), while replacing `outwardUnitNormal (L^i)` by `outwardUnitNormal S.Ω`
and `facetNormal T i j` respectively. -/
lemma integral_frontier_laguerreCell_eq {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) (i : Fin T.n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF_cont : Continuous F) :
    ∫ x in frontier (laguerreCell S.Ω T w i),
        ⟪F x, outwardUnitNormal (laguerreCell S.Ω T w i) x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      (∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
        ⟪F x, outwardUnitNormal S.Ω x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in laguerreFacet S.Ω T w i j,
          ⟪F x, facetNormal T i j⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  have hLi_comp := isCompact_laguerreCell S T w i
  have hLi_conv := convex_laguerreCell S.convex_Ω T w i
  have hLi_int := laguerreCell_interior_nonempty S T hw i
  have hgg_i := ext_gauss_green_convex hLi_comp hLi_conv hLi_int
  have hgg_Ω := ext_gauss_green_convex S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
  have hνi_ae := ae_isOutwardUnitNormal_outwardUnitNormal hLi_comp hLi_conv hLi_int
  have hνi_meas : AEStronglyMeasurable (outwardUnitNormal (laguerreCell S.Ω T w i))
      (μH.restrict (frontier (laguerreCell S.Ω T w i))) :=
    (hgg_i.2.2 (outwardUnitNormal (laguerreCell S.Ω T w i)) hνi_ae).1
  have hfin_i : μH (frontier (laguerreCell S.Ω T w i)) < ⊤ := hgg_i.1
  -- Integrability of `⟪F x, outwardUnitNormal (L^i) x⟫` on `frontier (L^i)`
  have hF_bdd : ∃ C, ∀ x ∈ frontier (laguerreCell S.Ω T w i), ‖F x‖ ≤ C := by
    have hcomp : IsCompact (frontier (laguerreCell S.Ω T w i)) :=
      hLi_comp.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (hLi_comp.isClosed.closure_eq.subset))
    by_cases hne : (frontier (laguerreCell S.Ω T w i)).Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hF_cont.norm.continuousOn
      exact ⟨‖F x₀‖, fun x hx => hmax hx⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨C, hC⟩ := hF_bdd
  have hint_all : IntegrableOn (fun x => ⟪F x, outwardUnitNormal (laguerreCell S.Ω T w i) x⟫)
      (frontier (laguerreCell S.Ω T w i)) μH := by
    have : IsFiniteMeasure (μH.restrict (frontier (laguerreCell S.Ω T w i))) :=
      ⟨by simpa using hfin_i⟩
    refine Integrable.mono' (integrable_const (max C 0))
      (continuous_inner.comp_aestronglyMeasurable
        (hF_cont.aestronglyMeasurable.prodMk hνi_meas)) ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, hνi_ae] with x hx hnx
    rw [Real.norm_eq_abs]
    calc
      |⟪F x, outwardUnitNormal (laguerreCell S.Ω T w i) x⟫|
        ≤ ‖F x‖ * ‖outwardUnitNormal (laguerreCell S.Ω T w i) x‖ := abs_real_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hnx.1, mul_one]
      _ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)
  -- Decompose `frontier (L^i)` into `(L^i ∩ frontier Ω) ∪ ⋃_{j ∈ univ.erase i} F^{ij}`
  have hfac_eq : (⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet S.Ω T w i j) =
      ⋃ j ∈ Finset.univ.erase i, laguerreFacet S.Ω T w i j := by
    ext x; simp
  rw [frontier_laguerreCell_eq S.isCompact_Ω.isClosed T w i] at hint_all ⊢
  have hmeas_bd : MeasurableSet (laguerreCell S.Ω T w i ∩ frontier S.Ω) :=
    (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
      isClosed_frontier.measurableSet
  have hmeas_fac : ∀ j : Fin T.n, MeasurableSet (laguerreFacet S.Ω T w i j) := fun j =>
    (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
      (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j).measurableSet
  have hmeas_ufac : MeasurableSet (⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet S.Ω T w i j) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hmeas_fac j
  have haedisj_top : AEDisjoint μH (laguerreCell S.Ω T w i ∩ frontier S.Ω)
      (⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet S.Ω T w i j) := by
    change μH ((laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
      ⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet S.Ω T w i j) = 0
    have hsub : (laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
        (⋃ (j : Fin T.n) (_ : j ≠ i), laguerreFacet S.Ω T w i j) ⊆
        ⋃ j ∈ Finset.univ.erase i, laguerreFacet S.Ω T w i j ∩ frontier S.Ω := by
      rintro x ⟨⟨_, hxf⟩, hxu⟩
      simp only [mem_iUnion] at hxu ⊢
      obtain ⟨j, hji, hxj⟩ := hxu
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hxj, hxf⟩
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.univ.erase i).countable_toSet).mpr fun j hj => ?_)
    exact muHE_laguerreFacet_inter_frontier_eq_zero S T hw (Finset.mem_erase.mp hj).1.symm
  rw [setIntegral_union₀ haedisj_top hmeas_ufac.nullMeasurableSet
    (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)]
  congr 1
  · -- Replace `outwardUnitNormal (L^i)` with `outwardUnitNormal S.Ω` on `L^i ∩ frontier Ω`
    refine setIntegral_congr_ae hmeas_bd ?_
    have huniq_Ω := (ae_restrict_iff' isClosed_frontier.measurableSet).mp hgg_Ω.2.1
    have huniq_i := (ae_restrict_iff' isClosed_frontier.measurableSet).mp hgg_i.2.1
    filter_upwards [huniq_Ω, huniq_i] with x hxΩ hxi ⟨hxLi, hxfr⟩
    have huΩ : ∃! u, IsOutwardUnitNormal S.Ω x u := hxΩ hxfr
    have hui : ∃! u, IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u :=
      hxi (by rw [frontier_laguerreCell_eq S.isCompact_Ω.isClosed T w i]; exact Or.inl ⟨hxLi, hxfr⟩)
    have hspec_Ω : IsOutwardUnitNormal S.Ω x (outwardUnitNormal S.Ω x) :=
      isOutwardUnitNormal_outwardUnitNormal_of_exists huΩ.exists
    have hspec_i : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x
        (outwardUnitNormal (laguerreCell S.Ω T w i) x) :=
      isOutwardUnitNormal_outwardUnitNormal_of_exists hui.exists
    have hΩ_is_i : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x (outwardUnitNormal S.Ω x) :=
      ⟨hspec_Ω.1, fun y hy => hspec_Ω.2 y hy.1⟩
    rw [hui.unique hspec_i hΩ_is_i]
  · -- Split `⋃_{j ≠ i} F^{ij}` and replace `outwardUnitNormal (L^i)` with `facetNormal T i j`
    rw [hfac_eq, setIntegral_finset_biUnion_ae (Finset.univ.erase i)
      (fun j _ => hmeas_fac j)
      (fun j₁ hj₁ j₂ hj₂ hne => muHE_laguerreFacet_inter_facet_eq_zero S T hw
        (Finset.mem_erase.mp hj₁).1.symm (Finset.mem_erase.mp hj₂).1.symm hne)
      (by rw [← hfac_eq]; exact hint_all.mono_set subset_union_right)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    refine setIntegral_congr_ae (hmeas_fac j) ?_
    have huniq_i := (ae_restrict_iff' isClosed_frontier.measurableSet).mp hgg_i.2.1
    filter_upwards [huniq_i] with x hxi hxf
    have hui : ∃! u, IsOutwardUnitNormal (laguerreCell S.Ω T w i) x u :=
      hxi (laguerreFacet_subset_frontier_laguerreCell T w hji.symm hxf)
    have hspec_i : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x
        (outwardUnitNormal (laguerreCell S.Ω T w i) x) :=
      isOutwardUnitNormal_outwardUnitNormal_of_exists hui.exists
    have hnf : IsOutwardUnitNormal (laguerreCell S.Ω T w i) x (facetNormal T i j) :=
      isOutwardUnitNormal_laguerreCell_facet T w hji.symm hxf
    rw [hui.unique hspec_i hnf]

end CellGeometry

/-! ## Section 4: Divergence Measure `σ_k`, Narrow Convergence, and `lem_sample_geometry` -/

section BoundaryLayer

/-- Nonnegative facet weight `⟪x^j - x^i, n^{ij}⟫` appearing in the divergence measure `σ_k`. -/
private noncomputable def divFacetWeight {d : ℕ} (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (i j : Fin T.n) : ℝ :=
  if i = j then 0
  else ⟪pulledBackSeed S.Ω φ (T.z j) - pulledBackSeed S.Ω φ (T.z i), facetNormal T i j⟫

private lemma divFacetWeight_nonneg {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (i j : Fin T.n) :
    0 ≤ divFacetWeight S φ T i j := by
  unfold divFacetWeight
  split_ifs with h
  · exact le_rfl
  · rw [pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc (T.z j),
        pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc (T.z i),
        facetNormal, real_inner_smul_right]
    have hco := Analysis.legendreGrad_cocoercive S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      (T.z j) (T.z i)
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (le_trans (by positivity) hco)

private lemma divFacetWeight_cocoercive {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {i j : Fin T.n} (hij : i ≠ j) :
    lam * ‖pulledBackSeed S.Ω φ (T.z j) - pulledBackSeed S.Ω φ (T.z i)‖ ^ 2 ≤
      ‖T.z j - T.z i‖ * divFacetWeight S φ T i j := by
  unfold divFacetWeight
  simp only [hij, ↓reduceIte, pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc,
    facetNormal, real_inner_smul_right]
  have hne : T.z j - T.z i ≠ 0 := sub_ne_zero.mpr fun h => hij (T.z_inj h.symm)
  have hpos : 0 < ‖T.z j - T.z i‖ := norm_pos_iff.mpr hne
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  exact Analysis.legendreGrad_cocoercive S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
    (T.z j) (T.z i)

/-- Facet-supported divergence measure
`σ_N = (1/2) ∑_{i, j} ⟪x^j - x^i, n^{ij}⟫ μHE[d-1]|_{F^{ij}}` (`fourestimates.tex:263`). -/
private noncomputable def divMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 / 2 : ℝ) •
    ∑ i : Fin T.n, ∑ j : Fin T.n,
      ENNReal.ofReal (divFacetWeight S φ T i j) •
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (laguerreFacet S.Ω T w i j)

private lemma isFiniteMeasure_divMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w) :
    IsFiniteMeasure (divMeasure S φ T w) := by
  constructor
  unfold divMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun j _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  by_cases hij : i = j
  · subst hij
    simp [divFacetWeight]
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hfin := (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
      (convex_laguerreCell S.convex_Ω T w i) (laguerreCell_interior_nonempty S T hw i)).1
    exact (measure_mono (laguerreFacet_subset_frontier_laguerreCell T w hij)).trans_lt hfin

private lemma divMeasure_compl_Ω {d : ℕ} [NeZero d] (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) :
    divMeasure S φ T w S.Ωᶜ = 0 := by
  unfold divMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hzero : ∀ i : Fin T.n,
      (∑ j : Fin T.n, ENNReal.ofReal (divFacetWeight S φ T i j) •
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (laguerreFacet S.Ω T w i j)) S.Ωᶜ = 0 := by
    intro i
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply S.measurableSet_Ω.compl]
    have hempty : S.Ωᶜ ∩ laguerreFacet S.Ω T w i j = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxf; exact hx hxf.1.1
    rw [hempty, measure_empty, mul_zero]
  simp [hzero]

private lemma integral_divMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂divMeasure S φ T w =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        divFacetWeight S φ T i j *
          ∫ x in laguerreFacet S.Ω T w i j, g x
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hint_fac : ∀ i j : Fin T.n,
      Integrable g (ENNReal.ofReal (divFacetWeight S φ T i j) •
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (laguerreFacet S.Ω T w i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [divFacetWeight]
    · have hfin : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (laguerreFacet S.Ω T w i j) < ⊤ :=
        (measure_mono (laguerreFacet_subset_frontier_laguerreCell T w hij)).trans_lt
          (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
            (convex_laguerreCell S.convex_Ω T w i) (laguerreCell_interior_nonempty S T hw i)).1
      have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (laguerreFacet S.Ω T w i j)) := ⟨by simpa using hfin⟩
      have hcomp : IsCompact (laguerreFacet S.Ω T w i j) :=
        (isCompact_laguerreCell S T w i).inter_right
          (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j)
      have hbdd : ∃ C, ∀ x ∈ laguerreFacet S.Ω T w i j, ‖g x‖ ≤ C := by
        by_cases hne : (laguerreFacet S.Ω T w i j).Nonempty
        · obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hg.norm.continuousOn
          exact ⟨‖g x₀‖, fun x hx => hmax hx⟩
        · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
      obtain ⟨C, hC⟩ := hbdd
      have hbase : Integrable g ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (laguerreFacet S.Ω T w i j)) := by
        refine Integrable.mono' (integrable_const (max C 0)) hg.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hcomp.isClosed.measurableSet] with x hx
        exact (hC x hx).trans (le_max_left C 0)
      exact hbase.smul_measure ENNReal.ofReal_ne_top
  unfold divMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_finsetSum_measure
        (fun i _ => integrable_finsetSum_measure.mpr fun j _ => hint_fac i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint_fac i j)]
  rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure,
        ENNReal.toReal_ofReal (divFacetWeight_nonneg S hφ_cont hlam hφ_sc T i j), smul_eq_mul]
  · intro j _ hnot
    have hji : j = i := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    subst hji
    simp [divFacetWeight]

/-- Gauss--Green identity for `σ_N` against any `g ∈ C¹(ℝ^d)` (`fourestimates.tex:272`). -/
private lemma integral_divMeasure_sub_d_volume {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    {r : ℝ} (hr : ∀ (i : Fin T.n), ∀ x ∈ laguerreCell S.Ω T w i,
      ‖x - pulledBackSeed S.Ω φ (T.z i)‖ ≤ r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    {Mg Mgrad : ℝ} (hMg : ∀ x ∈ S.Ω, ‖g x‖ ≤ Mg) (hMgrad : ∀ x ∈ S.Ω, ‖gradient g x‖ ≤ Mgrad) :
    |∫ x, g x ∂divMeasure S φ T w - (d : ℝ) * ∫ x in S.Ω, g x ∂volume| ≤
      (Mg * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier S.Ω)).toReal +
        Mgrad * (volume S.Ω).toReal) * r := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  have hg_cont : Continuous g := hg.continuous
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hg.continuous_fderiv one_ne_zero)
  have hgg_Ω := ext_gauss_green_convex S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
  have hνΩ_ae := ae_isOutwardUnitNormal_outwardUnitNormal S.isCompact_Ω S.convex_Ω
    S.nonempty_interior_Ω
  have hνΩ_meas := (hgg_Ω.2.2 (outwardUnitNormal S.Ω) hνΩ_ae).1
  -- Cell-by-cell Gauss-Green on `L^i` for `F_i(x) = g(x) • x^i`
  have hcell_gg : ∀ i : Fin T.n,
      ∫ x in laguerreCell S.Ω T w i, ⟪pulledBackSeed S.Ω φ (T.z i), gradient g x⟫ ∂volume =
      (∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪pulledBackSeed S.Ω φ (T.z i), outwardUnitNormal S.Ω x⟫ ∂μH) +
        ∑ j ∈ Finset.univ.erase i,
          ⟪pulledBackSeed S.Ω φ (T.z i), facetNormal T i j⟫ *
            ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH := by
    intro i
    let xi := pulledBackSeed S.Ω φ (T.z i)
    let Fi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => g x • xi
    have hFi_diff : ContDiff ℝ 1 Fi := hg.smul contDiff_const
    have hFi_div : ∀ x, vecDiv Fi x = ⟪xi, gradient g x⟫ := fun x => by
      have h1 := vecDiv_smul hg (contDiff_const (c := xi)) x
      have h0 : vecDiv (fun _ : EuclideanSpace ℝ (Fin d) => xi) x = 0 := by
        simp [vecDiv, fderiv_const_apply]
      rw [h1, h0, mul_zero, add_zero, real_inner_comm]
    have hLi_comp := isCompact_laguerreCell S T w i
    have hLi_conv := convex_laguerreCell S.convex_Ω T w i
    have hLi_int := laguerreCell_interior_nonempty S T hw i
    have hgg_i := (ext_gauss_green_convex hLi_comp hLi_conv hLi_int).2.2
      (outwardUnitNormal (laguerreCell S.Ω T w i))
      (ae_isOutwardUnitNormal_outwardUnitNormal hLi_comp hLi_conv hLi_int)
    have hdiv_eq := hgg_i.2 Fi hFi_diff
    rw [integral_frontier_laguerreCell_eq S T hw i hFi_diff.continuous] at hdiv_eq
    have hlhs : ∫ x in laguerreCell S.Ω T w i, vecDiv Fi x ∂volume =
        ∫ x in laguerreCell S.Ω T w i, ⟪xi, gradient g x⟫ ∂volume :=
      setIntegral_congr_ae (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        (ae_of_all _ fun x _ => hFi_div x)
    rw [hlhs] at hdiv_eq
    rw [hdiv_eq]
    congr 1
    · refine setIntegral_congr_ae
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
          isClosed_frontier.measurableSet) (ae_of_all _ fun x _ => ?_)
      simp [Fi, xi, real_inner_smul_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hpull : (fun x => ⟪Fi x, facetNormal T i j⟫) =
          fun x => ⟪xi, facetNormal T i j⟫ * g x := by
        ext x; simp [Fi, real_inner_smul_left, mul_comm]
      rw [hpull, integral_const_mul]
  -- Sum over `i` to isolate `∫ g dσ_N`
  have hfacet_sum :
      (∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ⟪pulledBackSeed S.Ω φ (T.z i), facetNormal T i j⟫ *
          ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH) =
      - ∫ x, g x ∂divMeasure S φ T w := by
    rw [integral_divMeasure S hφ_cont hlam hφ_sc T hw hg_cont]
    set S₁ := ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      ⟪pulledBackSeed S.Ω φ (T.z i), facetNormal T i j⟫ *
        ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH
    set S₂ := ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      (-⟪pulledBackSeed S.Ω φ (T.z j), facetNormal T i j⟫) *
        ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH
    have hS12 : S₁ = S₂ := by
      have h1 : S₁ = ∑ i : Fin T.n, ∑ j : Fin T.n,
          if j = i then 0
          else ⟪pulledBackSeed S.Ω φ (T.z i), facetNormal T i j⟫ *
            ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [(Finset.mem_erase.mp hj).1]
        · intro j _ hnot
          have hji : j = i := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          simp [hji]
      have h2 : S₂ = ∑ i : Fin T.n, ∑ j : Fin T.n,
          if j = i then 0
          else (-⟪pulledBackSeed S.Ω φ (T.z j), facetNormal T i j⟫) *
            ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [(Finset.mem_erase.mp hj).1]
        · intro j _ hnot
          have hji : j = i := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          simp [hji]
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        have hfac : laguerreFacet S.Ω T w j i = laguerreFacet S.Ω T w i j := Set.inter_comm _ _
        have hnf : facetNormal T j i = -facetNormal T i j := by
          unfold facetNormal
          rw [norm_sub_rev, ← neg_sub (T.z j) (T.z i), smul_neg]
        rw [hfac, hnf, inner_neg_right]
    have hadd : S₁ + S₂ =
        - ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
          divFacetWeight S φ T i j * ∫ x in laguerreFacet S.Ω T w i j, g x ∂μH := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      unfold divFacetWeight
      simp only [hji.symm, ↓reduceIte, inner_sub_left]
      ring
    linarith
  have hσ_eq : ∫ x, g x ∂divMeasure S φ T w =
      (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪pulledBackSeed S.Ω φ (T.z i), outwardUnitNormal S.Ω x⟫ ∂μH) -
      (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
          ⟪pulledBackSeed S.Ω φ (T.z i), gradient g x⟫ ∂volume) := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcell_gg i)
    rw [Finset.sum_add_distrib, hfacet_sum] at hsum
    linarith
  -- Gauss-Green on `S.Ω` for `F(x) = g(x) • x`
  have hΩ_gg : (d : ℝ) * ∫ x in S.Ω, g x ∂volume =
      (∫ x in frontier S.Ω, g x * ⟪x, outwardUnitNormal S.Ω x⟫ ∂μH) -
      (∫ x in S.Ω, ⟪x, gradient g x⟫ ∂volume) := by
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => g x • x
    have hF_diff : ContDiff ℝ 1 F := hg.smul contDiff_id
    have hF_div : ∀ x, vecDiv F x = ⟪x, gradient g x⟫ + (d : ℝ) * g x := fun x => by
      have h1 : vecDiv F x = ⟪gradient g x, x⟫ + g x * vecDiv id x :=
        vecDiv_smul hg contDiff_id x
      have hid : vecDiv (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = (d : ℝ) := by
        rw [vecDiv_eq_sum_fderiv]
        simp [EuclideanSpace.single]
      rw [h1, hid, real_inner_comm]
      ring
    have hdiv := (hgg_Ω.2.2 (outwardUnitNormal S.Ω) hνΩ_ae).2 F hF_diff
    have hint1 : IntegrableOn (fun x => ⟪x, gradient g x⟫) S.Ω volume :=
      (continuous_id.inner hgrad_cont).continuousOn.integrableOn_compact S.isCompact_Ω
    have hint2 : IntegrableOn (fun x => (d : ℝ) * g x) S.Ω volume :=
      (continuous_const.mul hg_cont).continuousOn.integrableOn_compact S.isCompact_Ω
    have hlhs : ∫ x in S.Ω, vecDiv F x ∂volume =
        (∫ x in S.Ω, ⟪x, gradient g x⟫ ∂volume) + (d : ℝ) * ∫ x in S.Ω, g x ∂volume := by
      calc
        _ = ∫ x in S.Ω, (⟪x, gradient g x⟫ + (d : ℝ) * g x) ∂volume :=
          setIntegral_congr_ae S.measurableSet_Ω (ae_of_all _ fun x _ => hF_div x)
        _ = (∫ x in S.Ω, ⟪x, gradient g x⟫ ∂volume) +
            ∫ x in S.Ω, (d : ℝ) * g x ∂volume := integral_add hint1 hint2
        _ = _ := by rw [integral_const_mul]
    have hrhs : ∫ x in frontier S.Ω, ⟪F x, outwardUnitNormal S.Ω x⟫ ∂μH =
        ∫ x in frontier S.Ω, g x * ⟪x, outwardUnitNormal S.Ω x⟫ ∂μH :=
      setIntegral_congr_ae isClosed_frontier.measurableSet
        (ae_of_all _ fun x _ => by simp [F, real_inner_smul_left])
    linarith
  -- Split `∫_{frontier Ω}` and `∫_Ω` across cells `L^i`
  have hunion_cells : (⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i) = S.Ω := by
    simpa using iUnion_laguerreCell S.Ω T w
  have hsplit_Ω : ∫ x in S.Ω, ⟪x, gradient g x⟫ ∂volume =
      ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i, ⟪x, gradient g x⟫ ∂volume := by
    conv_lhs => rw [← hunion_cells]
    exact setIntegral_finset_biUnion_ae Finset.univ
      (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)
      (fun i _ j _ hij => measure_mono_null (laguerreFacet_subset_hyperplane S.Ω T w i j)
        (volume_laguerreHyperplane_eq_zero T w hij))
      (by rw [hunion_cells]; exact
        (continuous_id.inner hgrad_cont).continuousOn.integrableOn_compact S.isCompact_Ω)
  have hfr_union :
      (⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i ∩ frontier S.Ω) =
      frontier S.Ω := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨_, _, hx⟩; exact hx
    · intro hx
      have hxΩ : x ∈ S.Ω := S.isCompact_Ω.isClosed.closure_eq ▸ frontier_subset_closure hx
      have hxU : x ∈ ⋃ i : Fin T.n, laguerreCell S.Ω T w i := by
        rw [iUnion_laguerreCell]; exact hxΩ
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      exact ⟨i, hi, hx⟩
  have hint_fr : IntegrableOn (fun x => g x * ⟪x, outwardUnitNormal S.Ω x⟫) (frontier S.Ω) μH := by
    have : IsFiniteMeasure (μH.restrict (frontier S.Ω)) := ⟨by simpa using hgg_Ω.1⟩
    obtain ⟨x₀, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω
      (hg_cont.norm.mul continuous_norm).continuousOn
    refine Integrable.mono' (integrable_const (‖g x₀‖ * ‖x₀‖))
      (hg_cont.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable
          (continuous_id.aestronglyMeasurable.prodMk hνΩ_meas))) ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, hνΩ_ae] with x hx hnx
    have hxΩ : x ∈ S.Ω := S.isCompact_Ω.isClosed.closure_eq ▸ frontier_subset_closure hx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |g x| * |⟪x, outwardUnitNormal S.Ω x⟫|
        ≤ ‖g x‖ * (‖x‖ * ‖outwardUnitNormal S.Ω x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ‖g x‖ * ‖x‖ := by rw [hnx.1, mul_one]
      _ ≤ ‖g x₀‖ * ‖x₀‖ := hmax hxΩ
  have hsplit_fr : ∫ x in frontier S.Ω, g x * ⟪x, outwardUnitNormal S.Ω x⟫ ∂μH =
      ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
        g x * ⟪x, outwardUnitNormal S.Ω x⟫ ∂μH := by
    conv_lhs => rw [← hfr_union]
    exact setIntegral_finset_biUnion_ae Finset.univ
      (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
        isClosed_frontier.measurableSet)
      (fun i _ j _ hij => by
        change μH ((laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
          (laguerreCell S.Ω T w j ∩ frontier S.Ω)) = 0
        have heq : (laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
            (laguerreCell S.Ω T w j ∩ frontier S.Ω) =
            laguerreFacet S.Ω T w i j ∩ frontier S.Ω := by
          ext x; simp [laguerreFacet]; tauto
        rw [heq]
        exact muHE_laguerreFacet_inter_frontier_eq_zero S T hw hij)
      (by rwa [hfr_union])
  -- Bound `|g|` and `‖∇g‖` on compact `S.Ω` using `hMg` and `hMgrad`
  have hMg_nn : 0 ≤ Mg := by
    obtain ⟨x₀, hx₀⟩ := S.nonempty_Ω
    exact (norm_nonneg _).trans (hMg x₀ hx₀)
  have hMgrad_nn : 0 ≤ Mgrad := by
    obtain ⟨x₀, hx₀⟩ := S.nonempty_Ω
    exact (norm_nonneg _).trans (hMgrad x₀ hx₀)
  have hdiff : ∫ x, g x ∂divMeasure S φ T w - (d : ℝ) * ∫ x in S.Ω, g x ∂volume =
      (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫ ∂μH) -
      (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
          ⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫ ∂volume) := by
    rw [hσ_eq, hΩ_gg, hsplit_fr, hsplit_Ω]
    have hA : (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪pulledBackSeed S.Ω φ (T.z i), outwardUnitNormal S.Ω x⟫ ∂μH) -
        (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪x, outwardUnitNormal S.Ω x⟫ ∂μH) =
        ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
          g x * ⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫ ∂μH := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : IsFiniteMeasure (μH.restrict (laguerreCell S.Ω T w i ∩ frontier S.Ω)) :=
        ⟨by simpa using (measure_mono inter_subset_right).trans_lt hgg_Ω.1⟩
      have hνi_m : AEStronglyMeasurable (outwardUnitNormal S.Ω)
          (μH.restrict (laguerreCell S.Ω T w i ∩ frontier S.Ω)) :=
        hνΩ_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
      have h1 : IntegrableOn (fun x => g x * ⟪pulledBackSeed S.Ω φ (T.z i),
          outwardUnitNormal S.Ω x⟫) (laguerreCell S.Ω T w i ∩ frontier S.Ω) μH := by
        refine Integrable.mono' (integrable_const (Mg * ‖pulledBackSeed S.Ω φ (T.z i)‖))
          (hg_cont.aestronglyMeasurable.mul
            (continuous_inner.comp_aestronglyMeasurable
              (aestronglyMeasurable_const.prodMk hνi_m))) ?_
        filter_upwards [ae_restrict_mem
          ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
            isClosed_frontier.measurableSet),
          ae_restrict_of_ae_restrict_of_subset inter_subset_right hνΩ_ae] with x hx hnx
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |g x| * |⟪pulledBackSeed S.Ω φ (T.z i), outwardUnitNormal S.Ω x⟫|
            ≤ Mg * (‖pulledBackSeed S.Ω φ (T.z i)‖ * ‖outwardUnitNormal S.Ω x‖) :=
              mul_le_mul (hMg x hx.1.1) (abs_real_inner_le_norm _ _) (abs_nonneg _) hMg_nn
          _ = Mg * ‖pulledBackSeed S.Ω φ (T.z i)‖ := by rw [hnx.1, mul_one]
      have h2 : IntegrableOn (fun x => g x * ⟪x, outwardUnitNormal S.Ω x⟫)
          (laguerreCell S.Ω T w i ∩ frontier S.Ω) μH :=
        hint_fr.mono_set inter_subset_right
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_ae
        ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
          isClosed_frontier.measurableSet) (ae_of_all _ fun x _ => ?_)
      rw [inner_sub_left, mul_sub]
    have hB : (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
          ⟪pulledBackSeed S.Ω φ (T.z i), gradient g x⟫ ∂volume) -
        (∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
          ⟪x, gradient g x⟫ ∂volume) =
        ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
          ⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫ ∂volume := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : IntegrableOn (fun x => ⟪pulledBackSeed S.Ω φ (T.z i), gradient g x⟫)
          (laguerreCell S.Ω T w i) volume :=
        (continuous_const.inner hgrad_cont).continuousOn.integrableOn_compact
          (isCompact_laguerreCell S T w i)
      have h2 : IntegrableOn (fun x => ⟪x, gradient g x⟫) (laguerreCell S.Ω T w i) volume :=
        (continuous_id.inner hgrad_cont).continuousOn.integrableOn_compact
          (isCompact_laguerreCell S T w i)
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_ae
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        (ae_of_all _ fun x _ => (inner_sub_left _ _ _).symm)
    linarith
  rw [hdiff]
  -- Bound the two sums using `‖x - x^i‖ ≤ r` on `L^i`
  have hr_nn : 0 ≤ r := by
    obtain ⟨i⟩ : Nonempty (Fin T.n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne T.n)⟩⟩
    obtain ⟨x, hx⟩ := nonempty_laguerreCell_of_balanced S T hw i
    exact (norm_nonneg _).trans (hr i x hx)
  have hsum_fr_meas : ∑ i : Fin T.n, (μH (laguerreCell S.Ω T w i ∩ frontier S.Ω)).toReal =
      (μH (frontier S.Ω)).toReal := by
    have h1 : ∫ _ in frontier S.Ω, (1 : ℝ) ∂μH =
        ∑ i : Fin T.n, ∫ _ in laguerreCell S.Ω T w i ∩ frontier S.Ω, (1 : ℝ) ∂μH := by
      have : IsFiniteMeasure (μH.restrict (frontier S.Ω)) := ⟨by simpa using hgg_Ω.1⟩
      conv_lhs => rw [← hfr_union]
      exact setIntegral_finset_biUnion_ae Finset.univ
        (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
          isClosed_frontier.measurableSet)
        (fun i _ j _ hij => by
          change μH ((laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
            (laguerreCell S.Ω T w j ∩ frontier S.Ω)) = 0
          have heq : (laguerreCell S.Ω T w i ∩ frontier S.Ω) ∩
              (laguerreCell S.Ω T w j ∩ frontier S.Ω) =
              laguerreFacet S.Ω T w i j ∩ frontier S.Ω := by
            ext x; simp [laguerreFacet]; tauto
          rw [heq]
          exact muHE_laguerreFacet_inter_frontier_eq_zero S T hw hij)
        (by rw [hfr_union]; exact integrable_const (1 : ℝ))
    simpa [setIntegral_const, Measure.real] using h1.symm
  have hsum_vol_meas : ∑ i : Fin T.n, (volume (laguerreCell S.Ω T w i)).toReal =
      (volume S.Ω).toReal := by
    have h1 : ∫ _ in S.Ω, (1 : ℝ) ∂volume =
        ∑ i : Fin T.n, ∫ _ in laguerreCell S.Ω T w i, (1 : ℝ) ∂volume := by
      conv_lhs => rw [← hunion_cells]
      exact setIntegral_finset_biUnion_ae Finset.univ
        (fun i _ => (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet)
        (fun i _ j _ hij => measure_mono_null (laguerreFacet_subset_hyperplane S.Ω T w i j)
          (volume_laguerreHyperplane_eq_zero T w hij))
        (by rw [hunion_cells]; exact integrableOn_const S.volume_Ω_ne_top)
    simpa [setIntegral_const, Measure.real] using h1.symm
  have hbd1 : |∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
        g x * ⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫ ∂μH| ≤
      Mg * r * (μH (frontier S.Ω)).toReal := by
    calc
      |∑ i : Fin T.n, _|
        ≤ ∑ i : Fin T.n, |∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
            g x * ⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫ ∂μH| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin T.n, (Mg * r) * (μH (laguerreCell S.Ω T w i ∩ frontier S.Ω)).toReal := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : IsFiniteMeasure (μH.restrict (laguerreCell S.Ω T w i ∩ frontier S.Ω)) :=
            ⟨by simpa using (measure_mono inter_subset_right).trans_lt hgg_Ω.1⟩
          have hnorm_le : ‖∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
              g x * ⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫ ∂μH‖ ≤
              (Mg * r) * (μH.restrict (laguerreCell S.Ω T w i ∩ frontier S.Ω)).real Set.univ := by
            refine norm_integral_le_of_norm_le_const ?_
            filter_upwards [ae_restrict_mem
              ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
                isClosed_frontier.measurableSet),
              ae_restrict_of_ae_restrict_of_subset inter_subset_right hνΩ_ae] with x hx hnx
            rw [Real.norm_eq_abs, abs_mul]
            calc
              |g x| * |⟪pulledBackSeed S.Ω φ (T.z i) - x, outwardUnitNormal S.Ω x⟫|
                ≤ Mg * (‖pulledBackSeed S.Ω φ (T.z i) - x‖ * ‖outwardUnitNormal S.Ω x‖) :=
                  mul_le_mul (hMg x hx.1.1) (abs_real_inner_le_norm _ _) (abs_nonneg _) hMg_nn
              _ ≤ Mg * r := by
                  rw [hnx.1, mul_one, norm_sub_rev]
                  exact mul_le_mul_of_nonneg_left (hr i x hx.1) hMg_nn
          simpa [Real.norm_eq_abs, Measure.real] using hnorm_le
      _ = Mg * r * (μH (frontier S.Ω)).toReal := by
          rw [← Finset.mul_sum, hsum_fr_meas]
  have hbd2 : |∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
        ⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫ ∂volume| ≤
      Mgrad * r * (volume S.Ω).toReal := by
    calc
      |∑ i : Fin T.n, _|
        ≤ ∑ i : Fin T.n, |∫ x in laguerreCell S.Ω T w i,
            ⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫ ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin T.n, (Mgrad * r) * (volume (laguerreCell S.Ω T w i)).toReal := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : IsFiniteMeasure (volume.restrict (laguerreCell S.Ω T w i)) :=
            ⟨by simpa using (isCompact_laguerreCell S T w i).measure_lt_top⟩
          have hnorm_le : ‖∫ x in laguerreCell S.Ω T w i,
              ⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫ ∂volume‖ ≤
              (Mgrad * r) * (volume.restrict (laguerreCell S.Ω T w i)).real Set.univ := by
            refine norm_integral_le_of_norm_le_const ?_
            filter_upwards [ae_restrict_mem
              (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet] with x hx
            rw [Real.norm_eq_abs]
            calc
              |⟪pulledBackSeed S.Ω φ (T.z i) - x, gradient g x⟫|
                ≤ ‖pulledBackSeed S.Ω φ (T.z i) - x‖ * ‖gradient g x‖ := abs_real_inner_le_norm _ _
              _ ≤ r * Mgrad := by
                  rw [norm_sub_rev]
                  exact mul_le_mul (hr i x hx) (hMgrad x hx.1) (norm_nonneg _) hr_nn
              _ = Mgrad * r := mul_comm _ _
          simpa [Real.norm_eq_abs, Measure.real] using hnorm_le
      _ = Mgrad * r * (volume S.Ω).toReal := by
          rw [← Finset.mul_sum, hsum_vol_meas]
  calc
    |(∑ i : Fin T.n, _) - (∑ i : Fin T.n, _)|
      ≤ |∑ i : Fin T.n, _| + |∑ i : Fin T.n, _| := abs_sub _ _
    _ ≤ Mg * r * (μH (frontier S.Ω)).toReal + Mgrad * r * (volume S.Ω).toReal :=
        add_le_add hbd1 hbd2
    _ = (Mg * (μH (frontier S.Ω)).toReal + Mgrad * (volume S.Ω).toReal) * r := by ring

/-- Helper: `(d : ℝ≥0∞) • volume.restrict S.Ω` is a finite measure. -/
private lemma isFiniteMeasure_d_volume {d : ℕ} (S : SourceData d) :
    IsFiniteMeasure ((d : ℝ≥0∞) • volume.restrict S.Ω) :=
  ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top d).lt_top S.isCompact_Ω.measure_lt_top⟩

/-- Package a finite measure as a `FiniteMeasure` (avoiding subtype/topological-space ambiguity). -/
private noncomputable def mkFiniteMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : IsFiniteMeasure μ) : FiniteMeasure α :=
  ⟨μ, h⟩

/-- Narrow convergence `σ_k ⇀ d • volume.restrict S.Ω` in `FiniteMeasure`. -/
private lemma tendsto_divMeasure_finiteMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : ℕ → DiscreteTarget d Y) (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam : ℝ} (hlam : 0 < lam) (hφ_sc : StrongConvexOn S.Ω lam φ)
    {r : ℕ → ℝ} (hr_tend : Tendsto r atTop (𝓝 0))
    (hr_bd : ∀ k (i : Fin (T k).n), ∀ x ∈ laguerreCell S.Ω (T k) (w k) i,
      ‖x - pulledBackSeed S.Ω φ ((T k).z i)‖ ≤ r k) :
    Tendsto
      (fun k => mkFiniteMeasure (divMeasure S φ (T k) (w k))
        (isFiniteMeasure_divMeasure S φ (T k) (hw k)))
      atTop
      (𝓝 (mkFiniteMeasure ((d : ℝ≥0∞) • volume.restrict S.Ω) (isFiniteMeasure_d_volume S))) := by
  let μlim : Measure (EuclideanSpace ℝ (Fin d)) := (d : ℝ≥0∞) • volume.restrict S.Ω
  have hfin_lim : IsFiniteMeasure μlim := isFiniteMeasure_d_volume S
  -- Step 1: Convergence on `C¹(ℝ^d)` test functions
  have hsmooth : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 g →
      Tendsto (fun k => ∫ x, g x ∂divMeasure S φ (T k) (w k)) atTop
        (𝓝 (∫ x, g x ∂μlim)) := by
    intro g hg
    have hlim_eq : ∫ x, g x ∂μlim = (d : ℝ) * ∫ x in S.Ω, g x ∂volume := by
      simp [μlim, integral_smul_measure]
    have hg_cont : Continuous g := hg.continuous
    have hgrad_cont : Continuous (gradient g) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hg.continuous_fderiv one_ne_zero)
    obtain ⟨xg, _, hmax_g⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω hg_cont.norm.continuousOn
    obtain ⟨xgrad, _, hmax_grad⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω
      hgrad_cont.norm.continuousOn
    set Cg : ℝ :=
      ‖g xg‖ * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier S.Ω)).toReal +
        ‖gradient g xgrad‖ * (volume S.Ω).toReal
    rw [hlim_eq, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun k => Cg * r k) ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      rw [norm_norm, Real.norm_eq_abs]
      exact integral_divMeasure_sub_d_volume S hφ_cont hlam hφ_sc (T k) (hw k) (hr_bd k) hg
        (fun x hx => hmax_g hx) (fun x hx => hmax_grad hx)
    · simpa [mul_zero] using hr_tend.const_mul Cg
  -- Step 2: Uniform mass bound using `g = 1`
  have hmass_tend : Tendsto (fun k => (divMeasure S φ (T k) (w k)).real Set.univ) atTop
      (𝓝 (μlim.real Set.univ)) := by
    have h1 := hsmooth (fun _ => (1 : ℝ)) contDiff_const
    simpa [integral_const, smul_eq_mul, mul_one] using h1
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hmass_tend 1 zero_lt_one
  set M_mass : ℝ := μlim.real Set.univ + 1
  have hmass_ev : ∀ k ≥ K0, (divMeasure S φ (T k) (w k)).real Set.univ ≤ M_mass := by
    intro k hk
    have hlt := hK0 k hk
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  -- Step 3: Narrow convergence against all `f : BoundedContinuousFunction`
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M_tot : ℝ := M_mass + μlim.real Set.univ + 1
  have hM_tot_pos : 0 < M_tot := by positivity
  set δ_app : ℝ := ε / (2 * M_tot)
  have hδ_app : 0 < δ_app := by positivity
  -- Smooth approximation of `f` on compact `S.Ω`
  have happrox : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ S.Ω, |g x - f x| < δ_app := by
    have hcont : Continuous (f : EuclideanSpace ℝ (Fin d) → ℝ) := f.continuous
    have hunif : UniformContinuousOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (Metric.cthickening 1 S.Ω) :=
      S.isCompact_Ω.cthickening.uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ', hδ', hfδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ_app / 2) (half_pos hδ_app)
    obtain ⟨g, hg_diff, hg_bd⟩ := hcont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
      (lt_min one_pos hδ')
    refine ⟨g, hg_diff, fun x hx => ?_⟩
    have hlt := hg_bd x (δ_app / 2) fun y hy => ?_
    · rw [Real.dist_eq] at hlt
      linarith
    · rw [Metric.mem_ball, lt_min_iff] at hy
      exact (hfδ' y (Metric.mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) x
        (Metric.self_subset_cthickening _ hx) hy.2).le
  obtain ⟨g, hg_diff, hg_close⟩ := happrox
  have hg1 : ContDiff ℝ 1 g := hg_diff.of_le (by simp)
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp (hsmooth g hg1) (ε / 2) (half_pos hε)
  refine ⟨max K0 K1, fun k hk => ?_⟩
  have hk0 : K0 ≤ k := le_of_max_le_left hk
  have hk1 : K1 ≤ k := le_of_max_le_right hk
  have hfin_k : IsFiniteMeasure (divMeasure S φ (T k) (w k)) :=
    isFiniteMeasure_divMeasure S φ (T k) (hw k)
  -- Compare `∫ f` and `∫ g` under both `σ_k` and `μlim` (both supported on `S.Ω`)
  have hint_f_k : Integrable f (divMeasure S φ (T k) (w k)) := f.integrable _
  have hint_f_lim : Integrable f μlim := f.integrable _
  have hg_bdd_Ω : ∃ Cg, ∀ x ∈ S.Ω, ‖g x‖ ≤ Cg := by
    obtain ⟨xg, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω
      hg1.continuous.norm.continuousOn
    exact ⟨‖g xg‖, fun x hx => hmax hx⟩
  obtain ⟨Cg, hCg⟩ := hg_bdd_Ω
  have hae_k : ∀ᵐ x ∂divMeasure S φ (T k) (w k), x ∈ S.Ω :=
    ae_iff.mpr (divMeasure_compl_Ω S φ (T k) (w k))
  have hμlim_compl : μlim S.Ωᶜ = 0 := by
    simp [μlim, Measure.restrict_apply S.measurableSet_Ω.compl]
  have hae_lim : ∀ᵐ x ∂μlim, x ∈ S.Ω := ae_iff.mpr hμlim_compl
  have hint_g_k : Integrable g (divMeasure S φ (T k) (w k)) := by
    refine Integrable.mono' (integrable_const (max Cg 0)) hg1.continuous.aestronglyMeasurable ?_
    filter_upwards [hae_k] with x hx
    exact (hCg x hx).trans (le_max_left Cg 0)
  have hint_g_lim : Integrable g μlim := by
    refine Integrable.mono' (integrable_const (max Cg 0)) hg1.continuous.aestronglyMeasurable ?_
    filter_upwards [hae_lim] with x hx
    exact (hCg x hx).trans (le_max_left Cg 0)
  have hdiff_k : |∫ x, f x ∂divMeasure S φ (T k) (w k) -
      ∫ x, g x ∂divMeasure S φ (T k) (w k)| ≤ δ_app * M_mass := by
    rw [← integral_sub hint_f_k hint_g_k]
    have hnorm : ‖∫ x, (f x - g x) ∂divMeasure S φ (T k) (w k)‖ ≤
        δ_app * (divMeasure S φ (T k) (w k)).real Set.univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hae_k] with x hx
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hg_close x hx).le
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hmass_ev k hk0) hδ_app.le)
  have hdiff_lim : |∫ x, f x ∂μlim - ∫ x, g x ∂μlim| ≤ δ_app * μlim.real Set.univ := by
    rw [← integral_sub hint_f_lim hint_g_lim]
    have hnorm : ‖∫ x, (f x - g x) ∂μlim‖ ≤ δ_app * μlim.real Set.univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hae_lim] with x hx
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hg_close x hx).le
    simpa [Real.norm_eq_abs] using hnorm
  have hmid : |∫ x, g x ∂divMeasure S φ (T k) (w k) - ∫ x, g x ∂μlim| < ε / 2 := by
    simpa [Real.dist_eq] using hK1 k hk1
  change dist (∫ x, f x ∂divMeasure S φ (T k) (w k)) (∫ x, f x ∂μlim) < ε
  rw [Real.dist_eq]
  have htri : |∫ x, f x ∂divMeasure S φ (T k) (w k) - ∫ x, f x ∂μlim| ≤
      |∫ x, f x ∂divMeasure S φ (T k) (w k) - ∫ x, g x ∂divMeasure S φ (T k) (w k)| +
      |∫ x, g x ∂divMeasure S φ (T k) (w k) - ∫ x, g x ∂μlim| +
      |∫ x, f x ∂μlim - ∫ x, g x ∂μlim| := by
    have h1 := abs_sub_le (∫ x, f x ∂divMeasure S φ (T k) (w k))
      (∫ x, g x ∂divMeasure S φ (T k) (w k)) (∫ x, f x ∂μlim)
    have h2 := abs_sub_le (∫ x, g x ∂divMeasure S φ (T k) (w k))
      (∫ x, g x ∂μlim) (∫ x, f x ∂μlim)
    rw [abs_sub_comm (∫ x, g x ∂μlim) (∫ x, f x ∂μlim)] at h2
    linarith
  have hsum_δ : δ_app * M_mass + δ_app * μlim.real Set.univ ≤ ε / 2 := by
    have h1 : M_mass + μlim.real Set.univ ≤ M_tot := by dsimp [M_tot]; linarith
    calc
      δ_app * M_mass + δ_app * μlim.real Set.univ = δ_app * (M_mass + μlim.real Set.univ) := by ring
      _ ≤ δ_app * M_tot := mul_le_mul_of_nonneg_left h1 hδ_app.le
      _ = ε / 2 := by dsimp [δ_app]; field_simp [hM_tot_pos.ne']
  linarith

/-- For `d ≥ 1`, `frontier S.Ω` is nonempty. -/
lemma nonempty_frontier_Ω {d : ℕ} [NeZero d] (S : SourceData d) : (frontier S.Ω).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hclopen : IsClopen S.Ω := by
    refine ⟨S.isCompact_Ω.isClosed, ?_⟩
    have heq : interior S.Ω = S.Ω := by
      have h1 : closure S.Ω = interior S.Ω ∪ frontier S.Ω := by
        ext x
        simp only [frontier, mem_union, Set.mem_sdiff]
        constructor
        · intro hx
          by_cases hi : x ∈ interior S.Ω
          · exact Or.inl hi
          · exact Or.inr ⟨hx, hi⟩
        · rintro (hi | ⟨hx, _⟩)
          · exact interior_subset_closure hi
          · exact hx
      rw [S.isCompact_Ω.isClosed.closure_eq, h, union_empty] at h1
      exact h1.symm
    rw [← heq]
    exact isOpen_interior
  have huniv : S.Ω = Set.univ := hclopen.eq_univ S.nonempty_Ω
  obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let e : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • e
  have hy_mem : y ∈ S.Ω := by rw [huniv]; trivial
  have hy_le : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy_mem)
  have hy_norm : ‖y‖ = max R 0 + 1 := by
    simp only [y, norm_smul, Real.norm_eq_abs, he, mul_one]
    exact abs_of_pos (by positivity)
  linarith [le_max_left R 0]

/-- `volume (boundaryStrip S.Ω (2 * η)) → 0` as `η → 0⁺`. -/
lemma tendsto_volume_boundaryStrip_zero {d : ℕ} [NeZero d] (S : SourceData d) :
    Tendsto (fun η : ℝ => volume (boundaryStrip S.Ω (2 * η))) (𝓝[>] 0) (𝓝 0) := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => boundaryStrip S.Ω (1 / ((n : ℝ) + 1))
  have hanti : Antitone K := fun m n hmn x ⟨hxΩ, hle⟩ =>
    ⟨hxΩ, hle.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hmeas : ∀ n, NullMeasurableSet (K n) volume := fun n =>
    (S.isCompact_Ω.isClosed.inter
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)).measurableSet
        |>.nullMeasurableSet
  have hfin : ∃ n, volume (K n) ≠ ⊤ :=
    ⟨0, ((measure_mono (fun _ (hx : _ ∈ K 0) => hx.1)).trans_lt S.isCompact_Ω.measure_lt_top).ne⟩
  have hiInter : (⋂ n : ℕ, K n) = frontier S.Ω := by
    ext x
    simp only [mem_iInter, K, boundaryStrip, mem_ofPred_eq]
    constructor
    · intro h
      have h0 : Metric.infDist x (frontier S.Ω) = 0 := by
        apply le_antisymm _ Metric.infDist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have := (h n).2
        linarith
      rw [← isClosed_frontier.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero (nonempty_frontier_Ω S)).mpr h0
    · intro hx n
      refine ⟨S.isCompact_Ω.isClosed.closure_eq ▸ frontier_subset_closure hx, ?_⟩
      rw [Metric.infDist_zero_of_mem hx]
      positivity
  have hseq : Tendsto (fun n : ℕ => volume (K n)) atTop (𝓝 0) := by
    rw [← S.volume_frontier_eq_zero, ← hiInter]
    exact tendsto_measure_iInter_atTop hmeas hanti hfin
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hseq ε hε)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) by positivity)]
    with η ⟨_, hη_lt⟩
  have hsub : boundaryStrip S.Ω (2 * η) ⊆ K N := by
    intro x ⟨hxΩ, hxle⟩
    refine ⟨hxΩ, hxle.trans ?_⟩
    have h1 : 2 * η < 1 / ((N : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have := mul_lt_mul_of_pos_left hη_lt two_pos
      have hcalc : 2 * (1 / (2 * ((N : ℝ) + 1))) = 1 / ((N : ℝ) + 1) := by field_simp
      linarith
    exact h1.le
  exact (measure_mono hsub).trans (hN N le_rfl)

/-- **Lemma 3.5 (`lem:sample-geometry`, `sections/fourestimates.tex:237-249`).**
Assume `(H1)`, `(H2)`, and the lower Hessian bound `D²φ ≥ λ I` (`λ > 0`) in the sense of
distributions on `int Ω`, with potentials normalized at `x₀ ∈ int Ω` (`φ_k(x₀) = φ(x₀) = 0`):
1. every Laguerre cell `L_k^i` lies in the ball of radius `r_k = 2 √(ε_k / λ)` centered at the
   pulled-back seed `x_k^i = ∇φ*(z_k^i)`, and `r_k → 0`;
2. for any `δ > 0`, `L ≥ 0`, and `v` that is `L`-Lipschitz along every segment contained in the
   boundary strip `K_δ`, any discrete vectors `v_k` matching `v(x_k^i)` whenever `x_k^i ∈ K_δ`
   satisfy `lim_{η ↓ 0} limsup_{k → ∞} ∑_{dist(F^{ij}, ∂Ω) < η} τ^{ij} (v_k^j - v_k^i)² = 0`. -/
theorem lem_sample_geometry {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior S.Ω)
    (hφ_norm : φ x₀ = 0)
    (hw_norm : ∀ k, discreteBrenierPotential (T k) (w k) x₀ = 0)
    {lam : ℝ} (hlam : 0 < lam) (hlow : HasDistHessianLowerBound S.Ω φ lam) :
    let r : ℕ → ℝ := fun k =>
      2 * Real.sqrt (potentialError S.Ω (discreteBrenierPotential (T k) (w k)) φ / lam)
    (∀ k (i : Fin (T k).n), ∀ x ∈ laguerreCell S.Ω (T k) (w k) i,
      ‖x - pulledBackSeed S.Ω φ ((T k).z i)‖ ≤ r k) ∧
    Tendsto r atTop (𝓝 0) ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ {L : ℝ}, 0 ≤ L →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x y, segment ℝ x y ⊆ boundaryStrip S.Ω δ → |v x - v y| ≤ L * ‖x - y‖) →
        ∀ (v_disc : ∀ k, Fin (T k).n → ℝ),
          (∀ k i, pulledBackSeed S.Ω φ ((T k).z i) ∈ boundaryStrip S.Ω δ →
            v_disc k i = v (pulledBackSeed S.Ω φ ((T k).z i))) →
          Tendsto
            (fun η : ℝ =>
              limsup (fun k => ENNReal.ofReal
                (boundaryLayerEnergy S (T k) (w k) (v_disc k) η)) atTop)
            (𝓝[>] 0) (𝓝 0) := by
  intro r
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hlow
  have hr_bd : ∀ k (i : Fin (T k).n), ∀ x ∈ laguerreCell S.Ω (T k) (w k) i,
      ‖x - pulledBackSeed S.Ω φ ((T k).z i)‖ ≤ r k :=
    fun k i x hx => laguerreCell_radius_bound S (T k) (w k) hφ_cont hlam hlow i hx
  have hunif := tendstoUniformlyOn_discreteBrenierPotential S hY T w hw hν hH2 hφ hx₀
    hφ_norm hw_norm
  have hε_tend : Tendsto (fun k => potentialError S.Ω (discreteBrenierPotential (T k) (w k)) φ)
      atTop (𝓝 0) :=
    tendsto_potentialError_zero_of_tendstoUniformlyOn S
      (fun k => (continuous_discreteBrenierPotential (T k) (w k)).continuousOn) hφ_cont hunif
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 2 * Real.sqrt
        (potentialError S.Ω (discreteBrenierPotential (T k) (w k)) φ / lam))
        atTop (𝓝 (2 * Real.sqrt (0 / lam))) :=
      ((hε_tend.div_const lam).sqrt).const_mul 2
    simpa [r, zero_div, Real.sqrt_zero, mul_zero] using h1
  refine ⟨hr_bd, hr_tend, fun {δ} hδ {L} hL v hv_lip v_disc hv_match => ?_⟩
  -- Set up narrow convergence of `σ_k` to `d • volume.restrict S.Ω`
  let μlim : FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    mkFiniteMeasure ((d : ℝ≥0∞) • volume.restrict S.Ω) (isFiniteMeasure_d_volume S)
  have hσ_tend : Tendsto
      (fun k => mkFiniteMeasure (divMeasure S φ (T k) (w k))
        (isFiniteMeasure_divMeasure S φ (T k) (hw k)))
      atTop (𝓝 μlim) :=
    tendsto_divMeasure_finiteMeasure S T w hw hφ_cont hlam hφ_sc hr_tend hr_bd
  -- Constant `C = L^2 * ρ_+ / λ`
  set C : ℝ := L ^ 2 * S.rhoMax / lam
  have hC_nn : 0 ≤ C := by
    have := S.rhoMax_pos
    positivity
  -- Show for `0 < η < δ / 2`: `limsup_k ofReal(E_k(η)) ≤ ofReal(C) * d * volume(K_{2η})`
  have hlimsup_le : ∀ η : ℝ, 0 < η → 2 * η < δ →
      limsup (fun k => ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (v_disc k) η)) atTop ≤
        ENNReal.ofReal C * (d : ℝ≥0∞) * volume (boundaryStrip S.Ω (2 * η)) := by
    intro η hη h2η
    -- Eventually `2 * r k ≤ η`
    have hr_ev : ∀ᶠ k in atTop, 2 * r k ≤ η := by
      have h1 : Tendsto (fun k => 2 * r k) atTop (𝓝 0) := by
        simpa [mul_zero] using hr_tend.const_mul 2
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 η hη
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    -- Pointwise domination `ofReal(E_k(η)) ≤ ofReal(C) * σ_k(K_{2η})` whenever `2 * r k ≤ η`
    have hdom : ∀ᶠ k in atTop,
        ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (v_disc k) η) ≤
          ENNReal.ofReal C * divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η)) := by
      filter_upwards [hr_ev] with k hk
      classical
      let K2η := boundaryStrip S.Ω (2 * η)
      have hK2η_meas : MeasurableSet K2η :=
        (S.isCompact_Ω.isClosed.inter
          (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)).measurableSet
      -- Evaluate `σ_k(K_{2η})` explicitly as a finite sum
      have hσ_eval : divMeasure S φ (T k) (w k) K2η =
          ENNReal.ofReal (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j : Fin (T k).n,
            ENNReal.ofReal (divFacetWeight S φ (T k) i j) *
              (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                (K2η ∩ laguerreFacet S.Ω (T k) (w k) i j) := by
        unfold divMeasure
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finset_sum_measure_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [finset_sum_measure_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hK2η_meas]
      -- Show `ofReal (boundaryLayerEnergy ...) ≤ ofReal C * σ_k(K_{2η})` term by term
      unfold boundaryLayerEnergy
      rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact mul_nonneg (transmissibility_nonneg S (T k) (w k) i j) (sq_nonneg _)
            · exact le_rfl)]
      rw [hσ_eval, mul_left_comm (ENNReal.ofReal C) (ENNReal.ofReal (1 / 2 : ℝ))]
      refine mul_le_mul_right ?_ _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
            split_ifs
            · exact mul_nonneg (transmissibility_nonneg S (T k) (w k) i j) (sq_nonneg _)
            · exact le_rfl),
          Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hfac
      · by_cases hij : i = j
        · subst hij
          simp [transmissibility_self]
        · obtain ⟨y, hy_fac, hy_dist⟩ := hfac
          set xi := pulledBackSeed S.Ω φ ((T k).z i)
          set xj := pulledBackSeed S.Ω φ ((T k).z j)
          have hxi_mem : xi ∈ S.Ω := by
            rw [show xi = Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
              ((T k).z i) from pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc _]
            exact Analysis.legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam _
          have hxj_mem : xj ∈ S.Ω := by
            rw [show xj = Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
              ((T k).z j) from pulledBackSeed_eq_legendreGrad S hφ_cont hlam hφ_sc _]
            exact Analysis.legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam _
          have hy_xi : ‖y - xi‖ ≤ r k := hr_bd k i y hy_fac.1
          have hy_xj : ‖y - xj‖ ≤ r k := hr_bd k j y hy_fac.2
          have hseg_sub : segment ℝ xi xj ⊆ boundaryStrip S.Ω δ := by
            intro z hz
            refine ⟨S.convex_Ω.segment_subset hxi_mem hxj_mem hz, ?_⟩
            have hz_ball : z ∈ Metric.closedBall y (r k) := by
              refine (convex_closedBall y (r k)).segment_subset ?_ ?_ hz
              · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hy_xi
              · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hy_xj
            have hzd : dist z y ≤ r k := Metric.mem_closedBall.mp hz_ball
            have hinf := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := frontier S.Ω)
            linarith
          have hxi_strip : xi ∈ boundaryStrip S.Ω δ := hseg_sub (left_mem_segment ℝ xi xj)
          have hxj_strip : xj ∈ boundaryStrip S.Ω δ := hseg_sub (right_mem_segment ℝ xi xj)
          have hvi : v_disc k i = v xi := hv_match k i hxi_strip
          have hvj : v_disc k j = v xj := hv_match k j hxj_strip
          have hv_diff : (v_disc k j - v_disc k i) ^ 2 ≤ L ^ 2 * ‖xj - xi‖ ^ 2 := by
            rw [hvi, hvj]
            have h1 : |v xj - v xi| ≤ L * ‖xj - xi‖ := by
              rw [abs_sub_comm, norm_sub_rev]
              exact hv_lip xi xj hseg_sub
            have h2 : |v xj - v xi| ^ 2 ≤ (L * ‖xj - xi‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs, mul_pow] using h2
          -- `F^{ij} ⊆ K_{2η}`
          have hfac_sub : laguerreFacet S.Ω (T k) (w k) i j ⊆ K2η := by
            intro x hx
            refine ⟨hx.1.1, ?_⟩
            have hx_xi : ‖x - xi‖ ≤ r k := hr_bd k i x hx.1
            have hxy : dist x y ≤ 2 * r k := by
              rw [dist_eq_norm]
              calc
                ‖x - y‖ = ‖(x - xi) - (y - xi)‖ := by congr 1; abel
                _ ≤ ‖x - xi‖ + ‖y - xi‖ := norm_sub_le _ _
                _ ≤ r k + r k := add_le_add hx_xi hy_xi
                _ = 2 * r k := by ring
            have hinf := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier S.Ω)
            linarith
          have hinter_eq : K2η ∩ laguerreFacet S.Ω (T k) (w k) i j =
              laguerreFacet S.Ω (T k) (w k) i j := Set.inter_eq_right.mpr hfac_sub
          rw [hinter_eq]
          -- Bound `facetMass ≤ rhoMax * (μHE F^{ij}).toReal`
          have hfin_fac_lt : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (laguerreFacet S.Ω (T k) (w k) i j) < ⊤ :=
            (measure_mono (laguerreFacet_subset_frontier_laguerreCell (T k) (w k) hij)).trans_lt
              (ext_gauss_green_convex (isCompact_laguerreCell S (T k) (w k) i)
                (convex_laguerreCell S.convex_Ω (T k) (w k) i)
                (laguerreCell_interior_nonempty S (T k) (hw k) i)).1
          have hfin_fac : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (laguerreFacet S.Ω (T k) (w k) i j) ≠ ⊤ := hfin_fac_lt.ne
          have hmass_le : facetMass S (T k) (w k) i j ≤
              S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                (laguerreFacet S.Ω (T k) (w k) i j)).toReal := by
            unfold facetMass
            have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (laguerreFacet S.Ω (T k) (w k) i j)) := ⟨by simpa using hfin_fac_lt⟩
            have hnorm_le : ‖∫ x in laguerreFacet S.Ω (T k) (w k) i j, S.ρ x
                ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))‖ ≤
                S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                  (laguerreFacet S.Ω (T k) (w k) i j)).real Set.univ := by
              refine norm_integral_le_of_norm_le_const ?_
              filter_upwards [ae_restrict_mem
                ((isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) i).measurableSet.inter
                  (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) j).measurableSet)]
                with x hx
              rw [Real.norm_eq_abs, abs_of_pos (S.pos_ρ x hx.1.1)]
              exact S.le_rhoMax hx.1.1
            have hnn := facetMass_nonneg S (T k) (w k) i j
            unfold facetMass at hnn
            rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm_le
            simpa [Measure.real] using hnorm_le
          -- Combine with cocoercivity `lam * ‖xj - xi‖^2 ≤ ‖zj - zi‖ * divFacetWeight`
          have hco := divFacetWeight_cocoercive S hφ_cont hlam hφ_sc (T k) hij
          have hdz_pos : 0 < ‖(T k).z j - (T k).z i‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij ((T k).z_inj h.symm))
          have hreal_le : transmissibility S (T k) (w k) i j * (v_disc k j - v_disc k i) ^ 2 ≤
              C * divFacetWeight S φ (T k) i j *
                ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j)).toReal := by
            unfold transmissibility
            simp only [hij, ↓reduceIte]
            have h1 : (facetMass S (T k) (w k) i j / ‖(T k).z j - (T k).z i‖) *
                (v_disc k j - v_disc k i) ^ 2 ≤
                (S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j)).toReal / ‖(T k).z j - (T k).z i‖) *
                  (L ^ 2 * ‖xj - xi‖ ^ 2) :=
              mul_le_mul (div_le_div_of_nonneg_right hmass_le hdz_pos.le) hv_diff
                (sq_nonneg _) (by have := S.rhoMax_pos; positivity)
            have h2 : ‖xj - xi‖ ^ 2 / ‖(T k).z j - (T k).z i‖ ≤
                divFacetWeight S φ (T k) i j / lam := by
              rw [div_le_div_iff₀ hdz_pos hlam]
              linarith
            have h3 : (S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j)).toReal / ‖(T k).z j - (T k).z i‖) *
                  (L ^ 2 * ‖xj - xi‖ ^ 2) =
                (L ^ 2 * S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j)).toReal) *
                  (‖xj - xi‖ ^ 2 / ‖(T k).z j - (T k).z i‖) := by ring
            have h4 : (L ^ 2 * S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j)).toReal) *
                  (divFacetWeight S φ (T k) i j / lam) =
                C * divFacetWeight S φ (T k) i j *
                  ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                    (laguerreFacet S.Ω (T k) (w k) i j)).toReal := by
              dsimp [C]; ring
            calc
              _ ≤ _ := h1
              _ = _ := h3
              _ ≤ (L ^ 2 * S.rhoMax * ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                    (laguerreFacet S.Ω (T k) (w k) i j)).toReal) *
                    (divFacetWeight S φ (T k) i j / lam) :=
                  mul_le_mul_of_nonneg_left h2 (by have := S.rhoMax_pos; positivity)
              _ = _ := h4
          calc
            ENNReal.ofReal (transmissibility S (T k) (w k) i j * (v_disc k j - v_disc k i) ^ 2)
              ≤ ENNReal.ofReal (C * divFacetWeight S φ (T k) i j *
                  ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                    (laguerreFacet S.Ω (T k) (w k) i j)).toReal) :=
                ENNReal.ofReal_le_ofReal hreal_le
            _ = ENNReal.ofReal C * (ENNReal.ofReal (divFacetWeight S φ (T k) i j) *
                  (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                    (laguerreFacet S.Ω (T k) (w k) i j)) := by
                rw [ENNReal.ofReal_mul (mul_nonneg hC_nn
                      (divFacetWeight_nonneg S hφ_cont hlam hφ_sc (T k) i j)),
                    ENNReal.ofReal_mul hC_nn,
                    ENNReal.ofReal_toReal hfin_fac, mul_assoc]
      · simp
    -- Take `limsup` and apply Portmanteau theorem on closed set `K_{2η}`
    have hclosed : IsClosed (boundaryStrip S.Ω (2 * η)) :=
      S.isCompact_Ω.isClosed.inter
        (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
    have hport := FiniteMeasure.limsup_measure_closed_le_of_tendsto hσ_tend hclosed
    have hmul_lim : limsup (fun k => ENNReal.ofReal C *
        divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η))) atTop ≤
        ENNReal.ofReal C * limsup (fun k =>
          divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η))) atTop := by
      have hcont : Continuous (fun x : ℝ≥0∞ => ENNReal.ofReal C * x) :=
        ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
      have hmap := Monotone.map_limsup_of_continuousAt (F := atTop)
        (f := fun x : ℝ≥0∞ => ENNReal.ofReal C * x)
        (fun _ _ h => mul_le_mul_right h _)
        (fun k => divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η))) hcont.continuousAt
      exact hmap.ge
    have hμlim_val : (μlim : Measure (EuclideanSpace ℝ (Fin d)))
        (boundaryStrip S.Ω (2 * η)) = (d : ℝ≥0∞) * volume (boundaryStrip S.Ω (2 * η)) := by
      change ((d : ℝ≥0∞) • volume.restrict S.Ω) (boundaryStrip S.Ω (2 * η)) = _
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply hclosed.measurableSet,
          Set.inter_eq_left.mpr (fun _ (hx : _ ∈ boundaryStrip S.Ω (2 * η)) => hx.1)]
    calc
      limsup (fun k => ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (v_disc k) η)) atTop
        ≤ limsup (fun k => ENNReal.ofReal C *
            divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η))) atTop :=
          limsup_le_limsup hdom
      _ ≤ ENNReal.ofReal C * limsup (fun k =>
            divMeasure S φ (T k) (w k) (boundaryStrip S.Ω (2 * η))) atTop := hmul_lim
      _ ≤ ENNReal.ofReal C * (μlim : Measure (EuclideanSpace ℝ (Fin d)))
            (boundaryStrip S.Ω (2 * η)) := mul_le_mul_right hport _
      _ = ENNReal.ofReal C * (d : ℝ≥0∞) * volume (boundaryStrip S.Ω (2 * η)) := by
          rw [hμlim_val, mul_assoc]
  -- Squeeze `limsup_k` to `0` as `η ↓ 0`
  have hrhs_tend : Tendsto (fun η : ℝ =>
      ENNReal.ofReal C * (d : ℝ≥0∞) * volume (boundaryStrip S.Ω (2 * η))) (𝓝[>] 0) (𝓝 0) := by
    have hmul : ENNReal.ofReal C * (d : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top d)
    have h1 := ((ENNReal.continuous_const_mul hmul).tendsto 0).comp
      (tendsto_volume_boundaryStrip_zero S)
    simpa [Function.comp_def, mul_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with η ⟨hη0, hηlt⟩
  exact hlimsup_le η hη0 (by linarith)

end BoundaryLayer

end LaguerreLaplacian

