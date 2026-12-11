/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Convergence
public import LaguerreLaplacian.Jumps.Forms
public import LaguerreLaplacian.Jumps.JumpLower
public import LaguerreLaplacian.Jumps.JumpRecovery
public import LaguerreLaplacian.Jumps.JumpStructure
public import LaguerreLaplacian.Transport.PoincareCompactness

import LaguerreLaplacian.Framework.CompactSpectrum
import LaguerreLaplacian.Framework.Resolvent
import LaguerreLaplacian.Framework.Spectral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Main Theorem 3: Discontinuous Transport Maps (`thm:jumps`)

Complete, sorry-free proof of **Main Theorem 3 (`thm_jumps`, `sections/setting.tex:364-383`,
`sections/discontinuoustransport.tex:460-465`)** under `d ≥ 2`, `(H1)`, `(H2)`, and `(J)`.

Assembles Phase 1's abstract convergence framework (`Framework.prop_convergence_L2`) with:
- Phase 2's uniform discrete Poincaré inequality (`lem_poincare`) and precompactness
  (`lem_compactness`);
- Phase 4's structure theorem (`lem_jump_structure`), continuum quadratic form and density
  (`jumpQuadraticForm`, `dense_jumpDomain`, `const_mem_jumpDomain`, `jumpQuadraticForm_add_const`),
  Mosco liminf lower bound (`lem_jump_lower_of_struct_liminf`), and recovery sequences
  (`lem_jump_recovery_b`);
- exact weak-operator characterization (`Q.associatedOperator_apply_iff` +
  `jumpQuadraticForm_polar_eq`), finite min-max eigenvalues (`λ_j < ⊤`), spectral gap
  (`0 < λ_1`), and divergence (`λ_j → ∞`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Matrix NNReal RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Spectral and Variational Helpers -/

section Helpers

private lemma abs_polar_le_sqrt_mul_sqrt' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Q : NonnegQuadraticForm H) (a b : Q.domain) :
    |Q.polar a b| ≤ Real.sqrt (Q.form a) * Real.sqrt (Q.form b) := by
  have hsq : Q.polar a b ^ 2 ≤ Q.form a * Q.form b := by
    by_cases ha : Q.form a = 0
    · have h0 : Q.polar a b = 0 := by
        by_contra hne
        let t : ℝ := -(Q.form b + 1) / (2 * Q.polar a b)
        have hnn := Q.nonneg (t • a + b)
        have hexp : Q.form (t • a + b) = t ^ 2 * Q.form a + 2 * t * Q.polar a b + Q.form b := by
          rw [← Q.polar_self]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            Q.polar_self, Q.polar_symm b a]
          ring
        rw [hexp, ha, mul_zero, zero_add] at hnn
        have h2t : 2 * t * Q.polar a b = -(Q.form b + 1) := by
          dsimp only [t]; field_simp [hne]
        linarith
      rw [h0, sq, mul_zero, ha, zero_mul]
    · have ha_pos : 0 < Q.form a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm ha)
      have hnn := Q.nonneg (Q.polar a b • a - Q.form a • b)
      have hexp : Q.form (Q.polar a b • a - Q.form a • b) =
          Q.form a * (Q.form a * Q.form b - Q.polar a b ^ 2) := by
        rw [← Q.polar_self]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          Q.polar_self, Q.polar_symm b a]
        ring
      rw [hexp] at hnn
      nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Q.nonneg a)] at h1

private lemma sqrt_form_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : NonnegQuadraticForm H) (a b : Q.domain) :
    Real.sqrt (Q.form (a + b)) ≤ Real.sqrt (Q.form a) + Real.sqrt (Q.form b) := by
  have h1 : Q.form (a + b) = Q.form a + 2 * Q.polar a b + Q.form b := by
    rw [← Q.polar_self, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Q.polar_self, Q.polar_self, Q.polar_symm b a]
    ring
  have hcs := abs_polar_le_sqrt_mul_sqrt' Q a b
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

private lemma sideTrace_of_continuous' {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure U) :
    sideTrace U g x = g x := by
  unfold sideTrace
  apply Filter.Tendsto.limUnder_eq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hne : (Metric.ball x r ∩ U).Nonempty := by
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx r hr.1
    exact ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hyU⟩
  have hvol_pos : 0 < volume (Metric.ball x r ∩ U) :=
    (Metric.isOpen_ball.inter hU_open).measure_pos volume hne
  have hvol_fin : volume (Metric.ball x r ∩ U) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hint : IntegrableOn g (Metric.ball x r ∩ U) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  have hconst : (⨍ _ in Metric.ball x r ∩ U, g x ∂volume) = g x :=
    setAverage_const hvol_pos.ne' hvol_fin (g x)
  rw [Real.dist_eq]
  have habs_le : |(⨍ y in Metric.ball x r ∩ U, g y ∂volume) - g x| ≤
      ⨍ y in Metric.ball x r ∩ U, |g y - g x| ∂volume := by
    have hsub : (⨍ y in Metric.ball x r ∩ U, g y ∂volume) - g x =
        ⨍ y in Metric.ball x r ∩ U, (g y - g x) ∂volume := by
      conv_lhs => rw [← hconst]
      rw [setAverage_eq, setAverage_eq, setAverage_eq, ← smul_sub,
        ← integral_sub hint (integrableOn_const hvol_fin)]
    rw [hsub, ← Real.norm_eq_abs, setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
      smul_eq_mul, Measure.real, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact norm_integral_le_integral_norm (fun y => g y - g x)
  have hbound : (⨍ y in Metric.ball x r ∩ U, |g y - g x| ∂volume) ≤ ε / 2 := by
    have hint_abs : IntegrableOn (fun y => |g y - g x|) (Metric.ball x r ∩ U) volume :=
      (hint.sub (integrableOn_const hvol_fin)).norm
    have hconst_eps : (⨍ _ in Metric.ball x r ∩ U, (ε / 2) ∂volume) = ε / 2 :=
      setAverage_const hvol_pos.ne' hvol_fin (ε / 2)
    have hinv_ne : ((volume.restrict (Metric.ball x r ∩ U)) Set.univ)⁻¹ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ, ENNReal.inv_ne_top]
      exact hvol_pos.ne'
    rw [← hconst_eps]
    refine integral_mono_ae (hint_abs.smul_measure hinv_ne)
      ((integrableOn_const hvol_fin).smul_measure hinv_ne) ?_
    have hsmul : ∀ᵐ y ∂(((volume.restrict (Metric.ball x r ∩ U)) Set.univ)⁻¹ •
        volume.restrict (Metric.ball x r ∩ U)), y ∈ Metric.ball x r ∩ U :=
      Measure.ae_smul_measure
        (ae_restrict_mem (Metric.isOpen_ball.inter hU_open).measurableSet) _
    filter_upwards [hsmul] with y hy
    rw [← Real.dist_eq]
    exact (hball ((Metric.mem_ball.mp hy.1).trans hr.2)).le
  exact (habs_le.trans hbound).trans_lt (half_lt_self hε)

private lemma hasWeakGradientOn_mono_open' {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasWeakGradientOn U f g) :
    HasWeakGradientOn V f g := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), fun ψ => ?_⟩
  let ψU : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have h1 := h.2.2 ψU
  have hl : ∫ x in (V : Set _), ⟪g x, ψ x⟫ ∂volume = ∫ x in (U : Set _), ⟪g x, ψU x⟫ ∂volume := by
    have hV : ∫ x in (V : Set _), ⟪g x, ψ x⟫ ∂volume = ∫ x, ⟪g x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (ψ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
    have hU : ∫ x in (U : Set _), ⟪g x, ψU x⟫ ∂volume = ∫ x, ⟪g x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (hVU (ψ.tsupport_subset hm))
        change ⟪g x, ψ x⟫ = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
    rw [hV, hU]
  have hr : ∫ x in (V : Set _), f x * vecDiv ψ x ∂volume =
      ∫ x in (U : Set _), f x * vecDiv ψU x ∂volume := by
    have hV : ∫ x in (V : Set _), f x * vecDiv ψ x ∂volume = ∫ x, f x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (ψ.tsupport_subset hm)
        rw [vecDiv_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hU : ∫ x in (U : Set _), f x * vecDiv ψU x ∂volume = ∫ x, f x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (hVU (ψ.tsupport_subset hm))
        change f x * vecDiv ψ x = 0
        rw [vecDiv_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [hV, hU]
  rw [hl, hr]
  exact h1

private lemma contDiff_hasCompactSupport_mem_jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ∃ hLp : MemLp f 2 S.μ, hLp.toLp ∈ (jumpQuadraticForm hd S hStruct).domain := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hf_mem, ⟨gw, hgw⟩, _⟩ := contDiff_hasCompactSupport_mem_sobolevH1 S hf_diff hf_supp
  refine ⟨hf_mem, ⟨gw, hasWeakGradientOn_mono_open' hStruct.bulkOpen_subset_interior hgw⟩, ?_⟩
  set g := hStruct.toTearGeometry
  have hopen : ∀ l, IsOpen (componentRegion g.G g.Y l) := hStruct.isOpen_componentRegion
  have hj0 : ∀ x, g.traceJump hf_mem.toLp x = 0 := by
    intro x
    have hae : ∀ l, (hf_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] f := fun l =>
      ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
        (S.ae_μ_iff_ae_volume_Ω.mp hf_mem.coeFn_toLp)
    rw [g.traceJump_congr_ae hae x]
    unfold TearGeometry.traceJump TearGeometry.tracePlus TearGeometry.traceMinus
    split_ifs with hx
    · dsimp only
      set S_act := activeClosures g.G g.Y x
      have hne : S_act.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      have hmin_cl : x ∈ closure (componentRegion g.G g.Y (S_act.min' hne)) := by
        have hm := S_act.min'_mem hne; simpa [S_act, activeClosures] using hm
      have hmax_cl : x ∈ closure (componentRegion g.G g.Y (S_act.max' hne)) := by
        have hm := S_act.max'_mem hne; simpa [S_act, activeClosures] using hm
      rw [sideTrace_of_continuous' (hopen _) hf_diff.continuous hmax_cl,
        sideTrace_of_continuous' (hopen _) hf_diff.continuous hmin_cl, sub_self]
    · simp
  have hfun : (fun x => S.ρ x * (g.traceJump hf_mem.toLp x) ^ 2 / ‖g.jumpGradPhi x‖) =
      fun _ => 0 := by
    ext x; rw [hj0 x]; simp
  rw [hfun]
  exact integrableOn_zero

/-- Every min-max eigenvalue `Q.minMaxEigenvalue m` of `jumpQuadraticForm` is finite,
witnessed by `m + 1` smooth bump functions supported on pairwise disjoint balls in `int Ω`. -/
private lemma minMaxEigenvalue_lt_top_of_jump {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) (m : ℕ) :
    (jumpQuadraticForm hd S hStruct).minMaxEigenvalue m < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  let Q := jumpQuadraticForm hd S hStruct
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
  have hmem_dom : ∀ j : Fin (m + 1),
      ∃ hLp : MemLp (b j : EuclideanSpace ℝ (Fin d) → ℝ) 2 S.μ,
        hLp.toLp ∈ Q.domain := fun j =>
    contDiff_hasCompactSupport_mem_jumpDomain hd S hStruct (b j).contDiff (b j).hasCompactSupport
  let u : Fin (m + 1) → Lp ℝ 2 S.μ := fun j => (hmem_dom j).choose.toLp
  have hu_mem : ∀ j, u j ∈ Q.domain := fun j => (hmem_dom j).choose_spec
  have hu_ae : ∀ j, (u j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] b j :=
    fun j => (hmem_dom j).choose.coeFn_toLp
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
              setIntegral_le_integral hint (ae_of_all _ fun _ => real_inner_self_nonneg)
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
        (fun j : Fin (m + 1) => |α j|)
        (fun j : Fin (m + 1) => Real.sqrt (Q.form ⟨e j, he_mem j⟩))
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

/-! ## Section 2: Main Theorem 3 (`thm_jumps`) -/

section MainJumpsTheorem

/-- **Main Theorem 3 (`thm:jumps`, Discontinuous transport maps — `sections/setting.tex:364-383`,
`sections/discontinuoustransport.tex:460-465`):**
Let `d ≥ 2` and assume `(H1)`, `(H2)`, and `(J)`. Let `Q` be `jumpQuadraticForm` on `L²(μ)` with
associated unbounded operator `L`. Then:
- `Q` is closed and densely defined, and `L` is self-adjoint with compact shifted resolvent and
  exact weak-operator characterization
  `L u = b ↔ ∀ v ∈ D(Q), ∫_{Ω\Σ} ∇u · H⁻¹ ∇v dμ + ∫_Σ (ρ [u][v] / |[∇φ]|) dH^{d-1} = ∫_Ω b v dμ`;
- **(i) Solutions:** for any mean-zero `b_disc m` with `I_m b_disc m ⇀ b` weakly in `L²(μ)`,
  `∫ b dμ = 0`, the discrete and continuum equations have unique mean-zero solutions `u_m` and
  `u ∈ D(L)`, satisfying `I_m u_m → u` strongly in `L²(μ)`, `Q_m(u_m) → Q(u) = ∫ b u dμ`, and
  `‖u_m - s_m‖_m + √Q_m(u_m - s_m) → 0` for every recovery sequence `s_m` of `u`;
- **(ii) Spectra:** all min-max eigenvalues `λ_j` of `L` are finite (`0 < λ_1`, `λ_j → ∞`),
  `λ_{m,j} → λ_j` for every `j : ℕ`, and `‖Π_{m,j} - Π_j‖ → 0` across every spectral gap
  `λ_j < λ_{j+1}`. -/
theorem thm_jumps {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    letI : NeZero d := ⟨by omega⟩
    let hStruct := lem_jump_structure hd S hY hν hφ hJ
    let Q := jumpQuadraticForm hd S hStruct
    let L := Q.associatedOperator (dense_jumpDomain hd S hStruct)
    let I := fun m => cellReconstruction S (T m) (w m) (hw m)
    let A := fun m => graphOp S (T m) (w m)
    let hA_pos := fun m => graphOp_isPositive S (T m) (w m)
    Q.IsClosed ∧
    (∀ (u : L.domain) (b : Lp ℝ 2 S.μ),
      L u = b ↔ ∀ v : Q.domain,
        jumpBilinForm hd S hStruct ⟨u.1, Q.opDomain_le_domain u.2⟩ v =
          ∫ x, b x * (v : Lp ℝ 2 S.μ) x ∂S.μ) ∧
    (∀ (b_disc : ∀ m, WeightedVec (T m).m (T m).m_pos) (b : Lp ℝ 2 S.μ),
      (∀ m, ⟪b_disc m, WeightedVec.ones⟫ = 0) →
      Tendsto (fun m => toWeakSpace ℝ (Lp ℝ 2 S.μ) (I m (b_disc m)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) b)) →
      (∫ x, b x ∂S.μ = 0) ∧
      (∀ m, ∃! u_m : WeightedVec (T m).m (T m).m_pos,
        ⟪u_m, WeightedVec.ones⟫ = 0 ∧ A m u_m = b_disc m) ∧
      ∃ u : Q.domain,
        ((∫ x, (u : Lp ℝ 2 S.μ) x ∂S.μ = 0) ∧
          ∃ hu : (u : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
        (∀ u' : Q.domain, (∫ x, (u' : Lp ℝ 2 S.μ) x ∂S.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
        Q.form u = ∫ x, b x * (u : Lp ℝ 2 S.μ) x ∂S.μ ∧
        ∀ u_disc : ∀ m, WeightedVec (T m).m (T m).m_pos,
          (∀ m, ⟪u_disc m, WeightedVec.ones⟫ = 0 ∧ A m (u_disc m) = b_disc m) →
          Tendsto (fun m => I m (u_disc m)) atTop (𝓝 (u : Lp ℝ 2 S.μ)) ∧
          Tendsto (fun m => graphEnergy S (T m) (w m) (u_disc m)) atTop (𝓝 (Q.form u)) ∧
          ∀ s : ∀ m, WeightedVec (T m).m (T m).m_pos, IsRecoverySeq I A Q u s →
            Tendsto (fun m => ‖u_disc m - s m‖ +
              Real.sqrt (graphEnergy S (T m) (w m) (u_disc m - s m))) atTop (𝓝 0)) ∧
    IsSelfAdjoint L ∧
    HasCompactShiftedResolvent L ∧
    (∀ j : ℕ, Q.minMaxEigenvalue j < ⊤) ∧
    (0 < (Q.minMaxEigenvalue 1).toReal) ∧
    Tendsto (fun j => (Q.minMaxEigenvalue j).toReal) atTop atTop ∧
    (∀ j : ℕ, Tendsto (fun m => discreteEigenvalue (hA_pos m) j)
      atTop (𝓝 (Q.minMaxEigenvalue j))) ∧
    (∀ j : ℕ, Q.minMaxEigenvalue j < Q.minMaxEigenvalue (j + 1) →
      Module.finrank ℝ (spectralSubspace L (Q.minMaxEigenvalue j)) = j + 1 ∧
      (∀ᶠ m in atTop,
        discreteEigenvalue (hA_pos m) j < discreteEigenvalue (hA_pos m) (j + 1) ∧
        Module.finrank ℝ (discreteSpectralSubspace (A m) (I m)
          (discreteEigenvalue (hA_pos m) j)) = j + 1) ∧
      Tendsto (fun m => ‖discreteSpectralProjection (A m) (I m)
          (discreteEigenvalue (hA_pos m) j) -
        spectralProjection L (Q.minMaxEigenvalue j)‖) atTop (𝓝 0)) := by
  have : NeZero d := ⟨by omega⟩
  dsimp only
  let hStruct := lem_jump_structure hd S hY hν hφ hJ
  let Q := jumpQuadraticForm hd S hStruct
  let L := Q.associatedOperator (dense_jumpDomain hd S hStruct)
  let I := fun m => cellReconstruction S (T m) (w m) (hw m)
  let A := fun m => graphOp S (T m) (w m)
  let hA_pos := fun m => graphOp_isPositive S (T m) (w m)
  -- Verify the four estimates required by `prop_convergence_L2`.
  have hPoincare : ∃ C : ℝ, ∀ (m : ℕ) (v : WeightedVec (T m).m (T m).m_pos),
      ‖v - ⟪v, WeightedVec.ones⟫ • WeightedVec.ones‖ ^ 2 ≤ C * ⟪A m v, v⟫ :=
    ⟨poincareConst S Y, fun m v => lem_poincare S hY (T m) (w m) (hw m) v⟩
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
    exact (lem_jump_lower_of_struct_liminf hd S hY (fun j => T (φ_idx j))
      (fun j => w (φ_idx j)) (fun j => hw (φ_idx j)) hν (hH2.comp hφ_top) hφ hStruct v u hweak).2
  have hRecovery : ∀ v : Q.domain,
      ∃ s : ∀ m, WeightedVec (T m).m (T m).m_pos, IsRecoverySeq I A Q v s :=
    fun v => lem_jump_recovery_b hd S hY T w hw hν hH2 hφ hJ v
  have hconv := prop_convergence_L2 S.μ Q (dense_jumpDomain hd S hStruct)
    (const_mem_jumpDomain hd S hStruct 1)
    (jumpQuadraticForm_add_const hd S hStruct) (fun _ => WeightedVec.ones) I
    (fun m => cellReconstruction_ones S (T m) (w m) (hw m)) A hA_pos
    (fun m v c => graphEnergy_add_const S (T m) (w m) v c)
    hPoincare hCompact hLower hRecovery
  rcases hconv with ⟨hClosed, hSol, hSelfAdj, hCompRes, _, hMult, _, hEigConv, hProjConv⟩
  -- Weak-operator characterization of `L`.
  have hWeakOp : ∀ (u : L.domain) (b : Lp ℝ 2 S.μ),
      L u = b ↔ ∀ v : Q.domain,
        jumpBilinForm hd S hStruct ⟨u.1, Q.opDomain_le_domain u.2⟩ v =
          ∫ x, b x * (v : Lp ℝ 2 S.μ) x ∂S.μ := by
    intro u b
    rw [Q.associatedOperator_apply_iff (dense_jumpDomain hd S hStruct) u b]
    refine forall_congr' fun v => ?_
    rw [jumpQuadraticForm_polar_eq hd S hStruct ⟨u.1, Q.opDomain_le_domain u.2⟩ v, L2.inner_def]
    have hint_eq : (∫ x, ⟪b x, (v : Lp ℝ 2 S.μ) x⟫ ∂S.μ) =
        ∫ x, b x * (v : Lp ℝ 2 S.μ) x ∂S.μ :=
      integral_congr_ae (ae_of_all _ fun x => by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hint_eq]
    rfl
  -- Part (i): Solution convergence (upgrading uniqueness from variational to weak-operator).
  have hSol' : ∀ (b_disc : ∀ m, WeightedVec (T m).m (T m).m_pos) (b : Lp ℝ 2 S.μ),
      (∀ m, ⟪b_disc m, WeightedVec.ones⟫ = 0) →
      Tendsto (fun m => toWeakSpace ℝ (Lp ℝ 2 S.μ) (I m (b_disc m)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) b)) →
      (∫ x, b x ∂S.μ = 0) ∧
      (∀ m, ∃! u_m : WeightedVec (T m).m (T m).m_pos,
        ⟪u_m, WeightedVec.ones⟫ = 0 ∧ A m u_m = b_disc m) ∧
      ∃ u : Q.domain,
        ((∫ x, (u : Lp ℝ 2 S.μ) x ∂S.μ = 0) ∧
          ∃ hu : (u : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
        (∀ u' : Q.domain, (∫ x, (u' : Lp ℝ 2 S.μ) x ∂S.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 S.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
        Q.form u = ∫ x, b x * (u : Lp ℝ 2 S.μ) x ∂S.μ ∧
        ∀ u_disc : ∀ m, WeightedVec (T m).m (T m).m_pos,
          (∀ m, ⟪u_disc m, WeightedVec.ones⟫ = 0 ∧ A m (u_disc m) = b_disc m) →
          Tendsto (fun m => I m (u_disc m)) atTop (𝓝 (u : Lp ℝ 2 S.μ)) ∧
          Tendsto (fun m => graphEnergy S (T m) (w m) (u_disc m)) atTop (𝓝 (Q.form u)) ∧
          ∀ s : ∀ m, WeightedVec (T m).m (T m).m_pos, IsRecoverySeq I A Q u s →
            Tendsto (fun m => ‖u_disc m - s m‖ +
              Real.sqrt (graphEnergy S (T m) (w m) (u_disc m - s m))) atTop (𝓝 0) := by
    intro b_disc b hb_disc hb_weak
    obtain ⟨hb_zero, hdisc_uniq, u, ⟨hu_zero, _⟩, hu_uniq_var, hu_op, hu_energy, hu_conv⟩ :=
      hSol b_disc b hb_disc hb_weak
    refine ⟨hb_zero, hdisc_uniq, u, ⟨hu_zero, hu_op⟩, ?_, hu_energy, hu_conv⟩
    intro u' hu'_zero ⟨hu'_dom, hLu'⟩
    exact hu_uniq_var u' hu'_zero
      (isMin_of_associatedOperator_eq S.μ Q (dense_jumpDomain hd S hStruct) b u' hu'_dom hLu')
  -- Part (ii): Spectral properties (`λ_j < ⊤`, `0 < λ_1.toReal`, and `λ_j.toReal → ∞`).
  have hEigFin : ∀ j : ℕ, Q.minMaxEigenvalue j < ⊤ :=
    fun j => minMaxEigenvalue_lt_top_of_jump hd S hStruct j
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
    have hQ_one_zero : Q.form ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩ = 0 := by
      have h := jumpQuadraticForm_add_const hd S hStruct 0 1
      simpa only [zero_add, one_smul, map_zero] using h
    have hpolar_one : ∀ v : Q.domain,
        Q.polar ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩ v = 0 := by
      intro v
      have h := jumpQuadraticForm_add_const hd S hStruct v 1
      rw [one_smul, ← Q.polar_self, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, Q.polar_self, Q.polar_self,
        Q.polar_symm ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩ v, hQ_one_zero] at h
      have h' : Q.polar v ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩ = 0 := by linarith
      rwa [Q.polar_symm]
    have hone_mem_L : oneLp ∈ L.domain :=
      ⟨const_mem_jumpDomain hd S hStruct 1, 0, fun v => by rw [hpolar_one v, inner_zero_left]⟩
    have hL_one : L ⟨oneLp, hone_mem_L⟩ = 0 :=
      (Q.associatedOperator_apply_iff (dense_jumpDomain hd S hStruct) ⟨oneLp, hone_mem_L⟩ 0).mpr
        fun v => by rw [hpolar_one v, inner_zero_left]
    have hker_eq : pmapEigenspace L 0 = Submodule.span ℝ {oneLp} := by
      apply le_antisymm
      · intro u ⟨hu_dom, hLu⟩
        rw [zero_smul] at hLu
        let c : ℝ := ∫ x, u x ∂S.μ
        let w_dom : Q.domain :=
          ⟨u, Q.opDomain_le_domain hu_dom⟩ - c • ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩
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
        (Submodule.span_singleton_le_iff_mem oneLp Q.domain).mpr
          (const_mem_jumpDomain hd S hStruct 1)
      have hV0_dim : Module.finrank ℝ V0 = 0 + 1 := finrank_span_singleton hone_ne
      have hsup0 : (⨆ v : { v : Lp ℝ 2 S.μ // v ∈ V0 ∧ v ≠ 0 },
          Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2)) ≤ 0 := by
        refine iSup_le fun ⟨v, hvV, _⟩ => ?_
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvV
        have hQc : Q.form ⟨c • oneLp, hV0_le hvV⟩ = 0 := by
          have hsub : (⟨c • oneLp, hV0_le hvV⟩ : Q.domain) =
              c • ⟨oneLp, const_mem_jumpDomain hd S hStruct 1⟩ := rfl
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
  have hEigTop : Tendsto (fun j => (Q.minMaxEigenvalue j).toReal) atTop atTop := by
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
      ⟨Module.finrank ℝ (weakAbove (shiftedResolvent Q hClosed) t), fun j hj => ?_⟩
    have hnot : ¬ (j + 1 ≤ Module.finrank ℝ (weakAbove (shiftedResolvent Q hClosed) t)) := by omega
    have hlt_t : compactMaxMin (shiftedResolvent Q hClosed) j < t :=
      lt_of_not_ge fun hge => hnot ((le_compactMaxMin_iff hR_compact hRp ht_pos j).mp hge)
    have hη_nn : 0 ≤ compactMaxMin (shiftedResolvent Q hClosed) j := compactMaxMin_nonneg hRp j
    have hη_le1 : compactMaxMin (shiftedResolvent Q hClosed) j ≤ 1 :=
      (compactMaxMin_le_opNorm _ j).trans hRnorm
    have hinv_eq :=
      minMaxEigenvalue_eq_inv_sub_one Q hClosed (dense_jumpDomain hd S hStruct) hR_compact j
    have hη_pos : 0 < compactMaxMin (shiftedResolvent Q hClosed) j := by
      refine lt_of_le_of_ne hη_nn fun h0 => ?_
      have htop : Q.minMaxEigenvalue j = ⊤ := by
        rw [hinv_eq, ← h0, ENNReal.ofReal_zero, ENNReal.inv_zero,
          ENNReal.top_sub ENNReal.one_ne_top]
      exact (hEigFin j).ne htop
    have hinv_ge : 1 + M' ≤ (compactMaxMin (shiftedResolvent Q hClosed) j)⁻¹ := by
      have h := (inv_lt_inv₀ ht_pos hη_pos).mpr hlt_t
      rw [inv_inv] at h
      exact h.le
    have htoReal : (Q.minMaxEigenvalue j).toReal =
        (compactMaxMin (shiftedResolvent Q hClosed) j)⁻¹ - 1 := by
      rw [hinv_eq, ← ENNReal.ofReal_inv_of_pos hη_pos,
        ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.toReal_ofReal (by
          have h1 : (1 : ℝ) ≤ (compactMaxMin (shiftedResolvent Q hClosed) j)⁻¹ :=
            one_le_inv₀ hη_pos |>.mpr hη_le1
          linarith)]
    rw [htoReal]
    linarith [le_max_left M 0]
  exact ⟨hClosed, hWeakOp, hSol', hSelfAdj, hCompRes, hEigFin, hEig1_pos, hEigTop,
    hEigConv, hProjConv⟩

end MainJumpsTheorem

end LaguerreLaplacian

end
