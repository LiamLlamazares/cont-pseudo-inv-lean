/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.StronglyConvexConjugate
public import LaguerreLaplacian.Derivatives.DiscreteDerivative
public import LaguerreLaplacian.Derivatives.Observations
public import LaguerreLaplacian.External.Phase3External
public import LaguerreLaplacian.Inference.GaussianInference

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport Derivatives and Uniform Convergence (`thm:derivatives`)

This file proves Main Theorem 2 (`thm:derivatives`, `sections/setting.tex:332-342`,
`sections/applications.tex:54-88`) and its direct composition with `cor:gaussian-inference`
(`LaguerreLaplacian.gaussian_inference`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace
open LaguerreLaplacian LaguerreLaplacian.Framework

namespace LaguerreLaplacian.Derivatives

/-! ## Section 1: Shift Invariance and Smooth Partition Masses -/

section ShiftAndPartitionMass

private lemma meanZeroPotential_add_const {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ S.μ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanZeroPotential S.μ (fun y ↦ φ y + c) x = meanZeroPotential S.μ φ x := by
  unfold meanZeroPotential
  rw [integral_add hφ (integrable_const c), integral_const]
  simp only [probReal_univ, one_smul]
  ring

private lemma cellReconstructionOfSeeds_add_const {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (c : ℝ) (u : Fin N → ℝ) :
    cellReconstructionOfSeeds S z (fun j ↦ w j + c) u =
      cellReconstructionOfSeeds S z w u := by
  simp only [cellReconstructionOfSeeds, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact laguerreCellOfSeeds_add_const S.Ω z w c i

private lemma gradient_add_const_eq {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    gradient (fun x ↦ φ x + c) = gradient φ := by
  ext x
  simp only [gradient, fderiv_add_const]

private lemma avgObservation_congr_sub_const {d r : ℕ} (S : SourceData d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    {θ : EuclideanSpace ℝ (Fin r)} (c : ℝ)
    (h : ∀ x, φ₁ θ x = φ₂ θ x + c) :
    avgObservation S g φ₁ θ = avgObservation S g φ₂ θ := by
  unfold avgObservation
  have hfun : φ₁ θ = fun x ↦ φ₂ θ x + c := funext h
  rw [hfun, gradient_add_const_eq]

private lemma rawDiscretePotential_lipschitzWith {d N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    LipschitzWith
      (Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖)))
      (rawDiscretePotential z w) := by
  set R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖)
  have hR_nn : 0 ≤ R := by
    obtain ⟨i₀, hi₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty)
    exact (norm_nonneg (z i₀)).trans (Finset.le_sup' (fun i ↦ ‖z i‖) hi₀)
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
      rawDiscretePotential z w u - rawDiscretePotential z w v ≤ R * dist u v := by
    intro u v
    unfold rawDiscretePotential
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have hv : ⟪v, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪v, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j) :=
      Finset.le_sup' (fun j ↦ ⟪v, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j) (Finset.mem_univ i)
    have hzi : ‖z i‖ ≤ R := Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)
    have hcs : ⟪u, z i⟫ - ⟪v, z i⟫ ≤ R * dist u v := by
      rw [← inner_sub_left, dist_eq_norm]
      calc
        ⟪u - v, z i⟫ ≤ |⟪u - v, z i⟫| := le_abs_self _
        _ ≤ ‖u - v‖ * ‖z i‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u - v‖ * R := mul_le_mul_of_nonneg_left hzi (norm_nonneg _)
        _ = R * ‖u - v‖ := mul_comm _ _
    linarith
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal R hR_nn]
  have h2 := hstep x₂ x₁
  rw [dist_comm] at h2
  exact ⟨by linarith, hstep x₁ x₂⟩

private lemma densityOn_add {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (f g : C(closure Y, ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    densityOn Y (f + g) y = densityOn Y f y + densityOn Y g y := by
  by_cases hy : y ∈ Y <;> simp [densityOn, hy]

private lemma densityOn_smul {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (f : C(closure Y, ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    densityOn Y (c • f) y = c * densityOn Y f y := by
  by_cases hy : y ∈ Y <;> simp [densityOn, hy]

/-- Continuous linear functional `f ↦ ∫_{P_k^i} (densityOn Y f) dy` on `C(closure Y, ℝ)`. -/
private noncomputable def partitionCellIntegralCLM {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (P : TargetPartitionSeq d Y) (k : ℕ) (i : Fin (P.n k)) :
    C(closure Y, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y in P.P k i, densityOn Y f y ∂volume
      map_add' := fun f g ↦ by
        simp_rw [densityOn_add]
        exact integral_add
          (integrable_densityOn P.measurableSet_Y f).integrableOn
          (integrable_densityOn P.measurableSet_Y g).integrableOn
      map_smul' := fun c f ↦ by
        simp_rw [densityOn_smul, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
    (volume.real (P.P k i))
    (fun f ↦ by
      have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
      have hfin : volume (P.P k i) ≠ ⊤ :=
        ne_of_lt ((measure_mono ((P.subset_Y k i).trans subset_closure)).trans_lt
          hcomp.measure_lt_top)
      have hle : ∀ y ∈ P.P k i, ‖densityOn Y f y‖ ≤ ‖f‖ := fun y hy ↦ by
        have hyY : y ∈ Y := P.subset_Y k i hy
        simp only [densityOn, hyY, ↓reduceDIte]
        exact ContinuousMap.norm_coe_le_norm f ⟨y, subset_closure hyY⟩
      have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := P.P k i)
        (C := ‖f‖) hfin.lt_top hle
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [mul_comm] using hbound)

/-- Continuous linear map `f ↦ (∫_{P_k^i} f 1_Y dy)_i` on `C(closure Y, ℝ)`. -/
private noncomputable def partitionMassCLM {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (P : TargetPartitionSeq d Y) (k : ℕ) :
    C(closure Y, ℝ) →L[ℝ] (Fin (P.n k) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ partitionCellIntegralCLM P k i

private lemma partitionMass_eq_clm_comp {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ)) (k : ℕ) :
    partitionMass P p k = fun θ ↦ partitionMassCLM P k (p θ) := rfl

lemma contDiffOn_partitionMass {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D) (k : ℕ) :
    ContDiffOn ℝ 1 (partitionMass P p k) D :=
  (partitionMassCLM P k).contDiff.comp_contDiffOn hp_diff

private lemma fderiv_partitionMass_apply {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D) (k : ℕ)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin (P.n k)) :
    fderiv ℝ (partitionMass P p k) θ v i =
      ∫ y in P.P k i, densityOn Y (fderiv ℝ p θ v) y ∂volume := by
  have hp_at : DifferentiableAt ℝ p θ :=
    (hp_diff.differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
  have hcomp : HasFDerivAt (partitionMass P p k)
      ((partitionMassCLM P k).comp (fderiv ℝ p θ)) θ :=
    (partitionMassCLM P k).hasFDerivAt.comp θ hp_at.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

lemma partitionMass_pos {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    {θ : EuclideanSpace ℝ (Fin r)} (hp_pos : ∀ y : closure Y, 0 < p θ y)
    (k : ℕ) (i : Fin (P.n k)) :
    0 < partitionMass P p k θ i := by
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  have hne : (Set.univ : Set (closure Y)).Nonempty :=
    ⟨⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩, trivial⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn hne (p θ).continuous.continuousOn
  have hm_pos : 0 < p θ y₀ := hp_pos y₀
  have hfin : volume (P.P k i) ≠ ⊤ :=
    ne_of_lt ((measure_mono ((P.subset_Y k i).trans subset_closure)).trans_lt
      hcomp.measure_lt_top)
  have hvol_pos : 0 < volume.real (P.P k i) :=
    ENNReal.toReal_pos (P.volume_pos k i).ne' hfin
  have hle : ∫ _y in P.P k i, p θ y₀ ∂volume ≤ partitionMass P p k θ i := by
    refine setIntegral_mono_on (integrableOn_const hfin)
      (integrable_densityOn P.measurableSet_Y (p θ)).integrableOn (P.measurableSet_P k i)
      fun y hy ↦ ?_
    have hyY : y ∈ Y := P.subset_Y k i hy
    simp only [densityOn, hyY, ↓reduceDIte]
    exact hy₀ (Set.mem_univ _)
  have hconst : ∫ _y in P.P k i, p θ y₀ ∂volume = volume.real (P.P k i) * p θ y₀ := by
    simp [smul_eq_mul]
  rw [hconst] at hle
  exact lt_of_lt_of_le (mul_pos hvol_pos hm_pos) hle

lemma partitionMass_sum_eq_one {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (P : TargetPartitionSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    {θ : EuclideanSpace ℝ (Fin r)}
    (hp_prob : ∫ y, densityOn Y (p θ) y ∂volume = 1) (k : ℕ) :
    ∑ i : Fin (P.n k), partitionMass P p k θ i = 1 := by
  have hint := integrable_densityOn P.measurableSet_Y (p θ)
  have hsum : ∑ i : Fin (P.n k), partitionMass P p k θ i =
      ∫ y in ⋃ i, P.P k i, densityOn Y (p θ) y ∂volume :=
    (integral_iUnion_fintype (P.measurableSet_P k) (P.pairwise_disjoint k)
      (fun _ ↦ hint.integrableOn)).symm
  rw [hsum, P.iUnion_eq k]
  have heq : ∫ y in Y, densityOn Y (p θ) y ∂volume = ∫ y, densityOn Y (p θ) y ∂volume := by
    rw [← integral_indicator P.measurableSet_Y]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Y <;> simp [densityOn, hy]
  rw [heq, hp_prob]

end ShiftAndPartitionMass

/-! ## Section 2: Double `c`-Transform Bridge for Discrete Brenier Potentials -/

section DiscreteBrenierBridge

private lemma cTransform_sub_const {d : ℕ}
    {Ybar : Set (EuclideanSpace ℝ (Fin d))} (hYbar : IsCompact Ybar) (hYne : Ybar.Nonempty)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContinuousOn w Ybar) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cTransform Ybar (fun y ↦ w y - c) x = cTransform Ybar w x + c := by
  have h1 := brenierFromKantorovich_eq_sSup hYbar hYne hw x
  have h2 := brenierFromKantorovich_eq_sSup hYbar hYne (w := fun y ↦ w y - c)
    (hw.sub continuousOn_const) x
  have hsup : sSup ((fun y ↦ ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + (w y - c)) '' Ybar) =
      sSup ((fun y ↦ ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Ybar) - c := by
    have hcont : ContinuousOn (fun y ↦ ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) Ybar := by
      fun_prop
    obtain ⟨y₀, hy₀, hmax⟩ := hYbar.exists_isMaxOn hYne hcont
    have hg1 : IsGreatest ((fun y ↦ ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y) '' Ybar)
        (⟪x, y₀⟫ - (1 / 2 : ℝ) * ‖y₀‖ ^ 2 + w y₀) :=
      ⟨⟨y₀, hy₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
    have hg2 : IsGreatest ((fun y ↦ ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + (w y - c)) '' Ybar)
        (⟪x, y₀⟫ - (1 / 2 : ℝ) * ‖y₀‖ ^ 2 + (w y₀ - c)) :=
      ⟨⟨y₀, hy₀, rfl⟩, by
        rintro _ ⟨y, hy, rfl⟩
        have hm : ⟪x, y⟫ - (1 / 2 : ℝ) * ‖y‖ ^ 2 + w y ≤
            ⟪x, y₀⟫ - (1 / 2 : ℝ) * ‖y₀‖ ^ 2 + w y₀ := hmax hy
        linarith⟩
    rw [hg1.csSup_eq, hg2.csSup_eq]
    ring
  unfold brenierFromKantorovich at h1 h2
  linarith

private lemma isBrenierPotential_sub_const {d : ℕ} (S : SourceData d)
    {Ybar : Set (EuclideanSpace ℝ (Fin d))} (hYbar : IsCompact Ybar)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Ybarᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBrenierPotential S Ybar ν φ) (c : ℝ) :
    IsBrenierPotential S Ybar ν (fun x ↦ φ x - c) := by
  have hYne : Ybar.Nonempty := nonempty_of_isProbabilityMeasure_compl_eq_zero hν
  obtain ⟨w, ⟨hw_cont, hw_max⟩, hφ_eq⟩ := hφ
  refine ⟨fun y ↦ w y - c, ⟨hw_cont.sub continuousOn_const, fun w' hw' ↦ ?_⟩, fun x ↦ ?_⟩
  · have hdual_eq : kantorovichDual S Ybar ν (fun y ↦ w y - c) = kantorovichDual S Ybar ν w := by
      unfold kantorovichDual
      have hc_eq : (fun x ↦ cTransform Ybar (fun y ↦ w y - c) x) =
          fun x ↦ cTransform Ybar w x + c :=
        funext (cTransform_sub_const hYbar hYne hw_cont c)
      have hc_cont : Continuous (cTransform Ybar w) := by
        obtain ⟨_, hlip⟩ := brenierFromKantorovich_lipschitzWith hYbar hYne hw_cont
        have heq : cTransform Ybar w =
            fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Ybar w x := by
          ext x; unfold brenierFromKantorovich; ring
        rw [heq]
        exact (continuous_const.mul (continuous_norm.pow 2)).sub hlip.continuous
      have hc_int : Integrable (cTransform Ybar w) S.μ :=
        (memLp_of_continuousOn S hc_cont.continuousOn).integrable one_le_two
      have hw_int : Integrable w ν := by
        have h_ae : ∀ᵐ y ∂ν, y ∈ Ybar := by rw [ae_iff]; exact hν
        obtain ⟨M, hM⟩ := hYbar.exists_bound_of_continuousOn hw_cont
        have hmeas : AEStronglyMeasurable w ν := by
          rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
          exact hw_cont.aestronglyMeasurable hYbar.isClosed.measurableSet
        refine (integrable_const (max M 0)).mono' hmeas ?_
        filter_upwards [h_ae] with y hy
        exact (hM y hy).trans (le_max_left M 0)
      rw [hc_eq, integral_add hc_int (integrable_const c),
        integral_sub hw_int (integrable_const c), integral_const, integral_const]
      simp only [probReal_univ, one_smul]
      ring
    rw [hdual_eq]
    exact hw_max w' hw'
  · dsimp only
    rw [hφ_eq x]
    unfold brenierFromKantorovich
    rw [cTransform_sub_const hYbar hYne hw_cont c x]
    ring

private lemma integral_discreteTargetMeasure {d N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin d)) {m : Fin N → ℝ}
    (hm_nn : ∀ i, 0 ≤ m i) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂(discreteTargetMeasure z m) = ∑ i : Fin N, m i * f (z i) := by
  unfold discreteTargetMeasure
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable f (ENNReal.ofReal (m i) • Measure.dirac (z i)) := by
    intro i _
    exact (integrable_dirac (a := z i) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm_nn i), smul_eq_mul]

private lemma isMax_of_concaveOn_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : E → ℝ} (hK : ConcaveOn ℝ Set.univ K)
    {w : E} (hderiv : HasFDerivAt K (0 : E →L[ℝ] ℝ) w) (w' : E) :
    K w' ≤ K w := by
  let γ : ℝ → E := fun t ↦ w + t • (w' - w)
  have hγ : HasDerivAt γ (w' - w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (w' - w)) ((1 : ℝ) • (w' - w)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (w' - w)
    rw [one_smul] at h1
    exact h1.const_add w
  have hcomp : HasDerivAt (fun t : ℝ ↦ K (γ t)) 0 0 := by
    have h0 : γ 0 = w := by simp [γ]
    have hK0 : HasFDerivAt K (0 : E →L[ℝ] ℝ) (γ 0) := by rw [h0]; exact hderiv
    have h1 := hK0.comp_hasDerivAt 0 hγ
    rw [zero_apply] at h1
    exact h1
  have htend : Tendsto (fun t : ℝ ↦ (K (γ t) - K w) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
    have hmono : Tendsto (slope (fun t : ℝ ↦ K (γ t)) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun t ht ↦ ne_of_gt ht)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have h0 : γ 0 = w := by simp [γ]
    simp [slope, h0, div_eq_inv_mul]
  have hge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), K w' - K w ≤ (K (γ t) - K w) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hγ_eq : γ t = (1 - t) • w + t • w' := by dsimp [γ]; module
    have hc := hK.2 (Set.mem_univ w) (Set.mem_univ w')
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc
    rw [← hγ_eq] at hc
    rw [le_div_iff₀ ht0]
    linarith
  have hlim : K w' - K w ≤ 0 := ge_of_tendsto htend hge
  linarith

/-- Any balanced discrete weight vector `w` induces a genuine continuous Kantorovich potential
`wExt` on `closure Y` whose Brenier potential agrees with `rawDiscretePotential z w` on `S.Ω`. -/
private lemma exists_isBrenierPotential_eq_rawDiscretePotential {d N : ℕ} [NeZero N]
    (S : SourceData d) {Ybar : Set (EuclideanSpace ℝ (Fin d))} (hYbar : IsCompact Ybar)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (hz_mem : ∀ i, z i ∈ Ybar)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (w : Fin N → ℝ) (hw : cellMassMap S z w = m) :
    ∃ φd : EuclideanSpace ℝ (Fin d) → ℝ,
      IsBrenierPotential S Ybar (discreteTargetMeasure z m) φd ∧
      ∀ x ∈ S.Ω, φd x = rawDiscretePotential z w x := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := discreteCTransformOfSeeds z w
  have hg_eq : ∀ x, g x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - rawDiscretePotential z w x := fun x ↦ by
    let T := discreteTargetOfSeeds z hz m hm_pos hm_sum
    have h := discreteBrenierPotential_eq_sub T w x
    change rawDiscretePotential z w x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - g x at h
    linarith
  have hg_cont : Continuous g := by
    have : g = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - rawDiscretePotential z w x := funext hg_eq
    rw [this]
    exact (continuous_const.mul (continuous_norm.pow 2)).sub (continuous_rawDiscretePotential z w)
  have hΩ_ne : S.Ω.Nonempty := S.nonempty_interior_Ω.mono interior_subset
  let wExt : EuclideanSpace ℝ (Fin d) → ℝ := cTransform S.Ω g
  have hwExt_cont : Continuous wExt := by
    obtain ⟨_, hlip⟩ :=
      brenierFromKantorovich_lipschitzWith S.isCompact_Ω hΩ_ne hg_cont.continuousOn
    have heq : wExt = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - brenierFromKantorovich S.Ω g y := by
      ext y; unfold wExt brenierFromKantorovich; ring
    rw [heq]
    exact (continuous_const.mul (continuous_norm.pow 2)).sub hlip.continuous
  have hbdd_Ω : ∀ y, BddBelow ((fun x ↦ quadCost y x - g x) '' S.Ω) := fun y ↦ by
    have hc : ContinuousOn (fun x ↦ quadCost y x - g x) S.Ω := by
      unfold quadCost; fun_prop
    exact (S.isCompact_Ω.image_of_continuousOn hc).bddBelow
  have hquad_symm : ∀ x y : EuclideanSpace ℝ (Fin d), quadCost x y = quadCost y x := fun x y ↦ by
    unfold quadCost; rw [norm_sub_rev]
  have hwExt_eq : ∀ i : Fin N, wExt (z i) = w i := by
    intro i
    apply le_antisymm
    · have hcell_ne : (laguerreCellOfSeeds S.Ω z w i).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hmi : m i = 0 := by
          have := congrFun hw i
          rw [cellMassMap, hne, measure_empty, ENNReal.toReal_zero] at this
          exact this.symm
        exact (hm_pos i).ne' hmi
      obtain ⟨xi, hxi_Ω, hxi_min⟩ := hcell_ne
      have hg_xi : g xi = quadCost xi (z i) - w i := by
        apply le_antisymm
        · exact Finset.inf'_le (fun j ↦ quadCost xi (z j) - w j) (Finset.mem_univ i)
        · dsimp only [g, discreteCTransformOfSeeds]
          rw [Finset.le_inf'_iff]; intro j _; exact hxi_min j
      have hle : wExt (z i) ≤ quadCost (z i) xi - g xi :=
        csInf_le (hbdd_Ω (z i)) ⟨xi, hxi_Ω, rfl⟩
      rw [hquad_symm (z i) xi, hg_xi] at hle
      linarith
    · refine le_csInf (hΩ_ne.image _) ?_
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      have hle : g x ≤ quadCost x (z i) - w i :=
        Finset.inf'_le (fun j ↦ quadCost x (z j) - w j) (Finset.mem_univ i)
      rw [hquad_symm (z i) x]
      linarith
  have hYbar_ne : Ybar.Nonempty := ⟨z 0, hz_mem 0⟩
  have hbdd_Y : ∀ x, BddBelow ((fun y ↦ quadCost x y - wExt y) '' Ybar) := fun x ↦ by
    have hc : ContinuousOn (fun y ↦ quadCost x y - wExt y) Ybar := by
      unfold quadCost; fun_prop
    exact (hYbar.image_of_continuousOn hc).bddBelow
  have hcTrans_eq : ∀ x ∈ S.Ω, cTransform Ybar wExt x = g x := by
    intro x hx
    apply le_antisymm
    · unfold g discreteCTransformOfSeeds
      rw [Finset.le_inf'_iff]
      intro i _
      have hle := csInf_le (hbdd_Y x) ⟨z i, hz_mem i, rfl⟩
      dsimp only at hle
      rwa [hwExt_eq i] at hle
    · refine le_csInf (hYbar_ne.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      have hle : wExt y ≤ quadCost y x - g x := csInf_le (hbdd_Ω y) ⟨x, hx, rfl⟩
      rw [hquad_symm y x] at hle
      linarith
  have hK_max : IsKantorovichPotential S Ybar (discreteTargetMeasure z m) wExt := by
    refine ⟨hwExt_cont.continuousOn, fun w' hw' ↦ ?_⟩
    have hc_le : ∀ x ∈ S.Ω, cTransform Ybar w' x ≤ discreteCTransformOfSeeds z (w' ∘ z) x := by
      intro x _
      have hbdd' : BddBelow ((fun y ↦ quadCost x y - w' y) '' Ybar) := by
        have hc : ContinuousOn (fun y ↦ quadCost x y - w' y) Ybar := by
          unfold quadCost; fun_prop
        exact (hYbar.image_of_continuousOn hc).bddBelow
      unfold discreteCTransformOfSeeds
      rw [Finset.le_inf'_iff]
      intro i _
      exact csInf_le hbdd' ⟨z i, hz_mem i, rfl⟩
    have hc'_cont : Continuous (cTransform Ybar w') := by
      obtain ⟨_, hlip⟩ := brenierFromKantorovich_lipschitzWith hYbar hYbar_ne hw'
      have heq : cTransform Ybar w' =
          fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Ybar w' x := by
        ext x; unfold brenierFromKantorovich; ring
      rw [heq]
      exact (continuous_const.mul (continuous_norm.pow 2)).sub hlip.continuous
    have hd'_cont : Continuous (discreteCTransformOfSeeds z (w' ∘ z)) := by
      have heq : discreteCTransformOfSeeds z (w' ∘ z) =
          fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - rawDiscretePotential z (w' ∘ z) x := by
        ext x
        let T := discreteTargetOfSeeds z hz m hm_pos hm_sum
        have h := discreteBrenierPotential_eq_sub T (w' ∘ z) x
        change rawDiscretePotential z (w' ∘ z) x =
          (1 / 2 : ℝ) * ‖x‖ ^ 2 - discreteCTransformOfSeeds z (w' ∘ z) x at h
        linarith
      rw [heq]
      exact (continuous_const.mul (continuous_norm.pow 2)).sub
        (continuous_rawDiscretePotential z (w' ∘ z))
    have hae_Ω : ∀ᵐ x ∂S.μ, x ∈ S.Ω := by rw [ae_iff]; exact S.μ_compl_Ω
    have hint_le : ∫ x, cTransform Ybar w' x ∂S.μ ≤
        ∫ x, discreteCTransformOfSeeds z (w' ∘ z) x ∂S.μ :=
      integral_mono_ae
        ((memLp_of_continuousOn S hc'_cont.continuousOn).integrable one_le_two)
        ((memLp_of_continuousOn S hd'_cont.continuousOn).integrable one_le_two)
        (hae_Ω.mono hc_le)
    have hdual'_le : kantorovichDual S Ybar (discreteTargetMeasure z m) w' ≤
        kantorovichFunctionalOfSeeds S z m (w' ∘ z) := by
      unfold kantorovichDual kantorovichFunctionalOfSeeds
      rw [integral_discreteTargetMeasure z (fun i ↦ (hm_pos i).le) w']
      have hsum_eq : ∑ i : Fin N, m i * w' (z i) = ∑ i : Fin N, m i * (w' ∘ z) i := rfl
      linarith
    have hdual_ext : kantorovichDual S Ybar (discreteTargetMeasure z m) wExt =
        kantorovichFunctionalOfSeeds S z m w := by
      unfold kantorovichDual kantorovichFunctionalOfSeeds
      rw [integral_discreteTargetMeasure z (fun i ↦ (hm_pos i).le) wExt]
      have h1 : ∫ x, cTransform Ybar wExt x ∂S.μ = ∫ x, g x ∂S.μ :=
        integral_congr_ae (hae_Ω.mono hcTrans_eq)
      have h2 : ∑ i : Fin N, m i * wExt (z i) = ∑ i : Fin N, m i * w i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hwExt_eq i]
      rw [h1, h2]
    have hgrad0 : kantorovichGradCLM S z m w = 0 := by
      ext h
      simp only [kantorovichGradCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, zero_apply, hw, sub_self, zero_mul, Finset.sum_const_zero]
    have hderiv0 : HasFDerivAt (kantorovichFunctionalOfSeeds S z m)
        (0 : (Fin N → ℝ) →L[ℝ] ℝ) w := by
      rw [← hgrad0]
      exact ext_semiDiscrete_kantorovich_hasFDerivAt S z hz m hm_pos hm_sum w
    have hmax_K := isMax_of_concaveOn_hasFDerivAt_zero
      (concaveOn_kantorovichFunctionalOfSeeds S z m) hderiv0 (w' ∘ z)
    linarith
  refine ⟨brenierFromKantorovich Ybar wExt, ⟨wExt, hK_max, fun _ ↦ rfl⟩, fun x hx ↦ ?_⟩
  unfold brenierFromKantorovich
  rw [hcTrans_eq x hx, hg_eq x]
  ring

end DiscreteBrenierBridge

/-! ## Section 3: Narrow Target Convergence and Uniform Potential Convergence -/

section NarrowAndPotentialConvergence

private lemma discreteTargetMeasure_compl_eq_zero {d N : ℕ}
    {Ybar : Set (EuclideanSpace ℝ (Fin d))} (hYbar : MeasurableSet Ybar)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz_mem : ∀ i, z i ∈ Ybar)
    (m : Fin N → ℝ) :
    discreteTargetMeasure z m Ybarᶜ = 0 := by
  unfold discreteTargetMeasure
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : z i ∉ Ybarᶜ := Set.notMem_compl_iff.mpr (hz_mem i)
  rw [Measure.dirac_apply' (z i) hYbar.compl, Set.indicator_of_notMem hnot, mul_zero]

private lemma targetMeasure_compl_eq_zero {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (f : C(closure Y, ℝ)) :
    targetMeasure Y f (closure Y)ᶜ = 0 := by
  rw [targetMeasure, withDensity_apply _ isClosed_closure.measurableSet.compl]
  refine setLIntegral_eq_zero isClosed_closure.measurableSet.compl fun y hy ↦ ?_
  have hyY : y ∉ Y := fun h ↦ hy (subset_closure h)
  simp [densityOn, hyY]

private lemma integral_targetMeasure {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY : MeasurableSet Y) {f : C(closure Y, ℝ)} (hf_nn : ∀ y : closure Y, 0 ≤ f y)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, g y ∂(targetMeasure Y f) = ∫ y, densityOn Y f y * g y ∂volume := by
  have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (densityOn Y f y)) volume :=
    (measurable_densityOn hY f).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂volume, ENNReal.ofReal (densityOn Y f y) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [targetMeasure, integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hnn : 0 ≤ densityOn Y f y := by
    by_cases hy : y ∈ Y
    · simp only [densityOn, hy, ↓reduceDIte]; exact hf_nn ⟨y, subset_closure hy⟩
    · simp only [densityOn, hy, ↓reduceDIte, le_refl]
  dsimp only
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

/-- Narrow convergence `ν_{k_j, θ_j} ⇀ ν_θ` along any `k_j → ∞` and `θ_j → θ` in `D`
(`sections/applications.tex:57-62`). -/
private lemma tendsto_discreteTargetMeasure {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ)) :
    letI : ∀ j, IsProbabilityMeasure
        (discreteTargetMeasure (P.z (k_seq j)) (partitionMass P p (k_seq j) (θ_seq j))) :=
      fun j ↦ isProbabilityMeasure_discreteTargetMeasure (P.z (k_seq j))
        (fun i ↦ (partitionMass_pos P p (hp_pos (θ_seq j) (hθ_mem j)) (k_seq j) i).le)
        (partitionMass_sum_eq_one P p (hp_prob (θ_seq j) (hθ_mem j)) (k_seq j))
    letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
      isProbabilityMeasure_targetMeasure P.measurableSet_Y
        (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
    Tendsto
      (fun j ↦ (discreteTargetMeasure (P.z (k_seq j))
        (partitionMass P p (k_seq j) (θ_seq j))).toProbabilityMeasure)
      atTop (𝓝 (targetMeasure Y (p θ)).toProbabilityMeasure) := by
  let : ∀ j, IsProbabilityMeasure
      (discreteTargetMeasure (P.z (k_seq j)) (partitionMass P p (k_seq j) (θ_seq j))) :=
    fun j ↦ isProbabilityMeasure_discreteTargetMeasure (P.z (k_seq j))
      (fun i ↦ (partitionMass_pos P p (hp_pos (θ_seq j) (hθ_mem j)) (k_seq j) i).le)
      (partitionMass_sum_eq_one P p (hp_prob (θ_seq j) (hθ_mem j)) (k_seq j))
  let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
    isProbabilityMeasure_targetMeasure P.measurableSet_Y
      (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro η
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  have huc : UniformContinuousOn η (closure Y) :=
    hcomp.uniformContinuousOn_of_continuous η.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  have hdiam_ev : ∀ᶠ j in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.diam (P.P (k_seq j) i)) < δ :=
    (P.diam_tendsto.comp hk_top).eventually (isOpen_Iio.mem_nhds hδ_pos)
  have hp_cont_at : ContinuousAt p θ :=
    (hp_diff.continuousOn.continuousAt (hD.mem_nhds hθ))
  have hp_tend : Tendsto (fun j ↦ p (θ_seq j)) atTop (𝓝 (p θ)) := hp_cont_at.tendsto.comp hθ_lim
  let M : ℝ := (‖η‖ + 1) * (volume.real (closure Y) + 1)
  have hM_pos : 0 < M := by positivity
  have hp_ev : ∀ᶠ j in atTop, ‖p (θ_seq j) - p θ‖ < ε / (2 * M) := by
    have hball := hp_tend.eventually
      (Metric.ball_mem_nhds (p θ) (div_pos hε (mul_pos two_pos hM_pos)))
    exact hball.mono fun j hj ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hj
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hdiam_ev.and hp_ev)
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hdiam_j, hp_j⟩ := hJ j hj
  rw [Real.dist_eq]
  change |∫ y, η y ∂(discreteTargetMeasure (P.z (k_seq j))
        (partitionMass P p (k_seq j) (θ_seq j))) -
      ∫ y, η y ∂(targetMeasure Y (p θ))| < ε
  rw [integral_discreteTargetMeasure _
      (fun i ↦ (partitionMass_pos P p (hp_pos (θ_seq j) (hθ_mem j)) (k_seq j) i).le),
    integral_targetMeasure P.measurableSet_Y (fun y ↦ (hp_pos θ hθ y).le)]
  have hint_prod : ∀ f : C(closure Y, ℝ), Integrable (fun y ↦ densityOn Y f y * η y) volume := by
    intro f
    simpa only [mul_comm] using (integrable_densityOn P.measurableSet_Y f).bdd_mul
      η.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ η.norm_coe_le_norm y)
  have hterm1 : ∑ i : Fin (P.n (k_seq j)),
      partitionMass P p (k_seq j) (θ_seq j) i * η (P.z (k_seq j) i) =
      ∑ i : Fin (P.n (k_seq j)),
        ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) ∂volume := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partitionMass, integral_mul_const]
  have hmid : ∑ i : Fin (P.n (k_seq j)),
      ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η y ∂volume =
      ∫ y, densityOn Y (p (θ_seq j)) y * η y ∂volume := by
    rw [← integral_iUnion_fintype (P.measurableSet_P (k_seq j)) (P.pairwise_disjoint (k_seq j))
        (fun _ ↦ (hint_prod (p (θ_seq j))).integrableOn), P.iUnion_eq (k_seq j),
      ← integral_indicator P.measurableSet_Y]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Y <;> simp [densityOn, hy]
  have hpart1 : |∑ i : Fin (P.n (k_seq j)),
      ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) ∂volume -
      ∑ i : Fin (P.n (k_seq j)),
      ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η y ∂volume| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin (P.n (k_seq j)),
          ((∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) ∂volume) -
            ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η y ∂volume)|
          ≤ ∑ i : Fin (P.n (k_seq j)),
            |(∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) ∂volume) -
              ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η y ∂volume| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (P.n (k_seq j)), (ε / 2) * partitionMass P p (k_seq j) (θ_seq j) i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← integral_sub ((integrable_densityOn P.measurableSet_Y _).integrableOn.mul_const _)
              (hint_prod (p (θ_seq j))).integrableOn]
            calc
              |∫ y in P.P (k_seq j) i,
                  (densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) -
                    densityOn Y (p (θ_seq j)) y * η y) ∂volume|
                  ≤ ∫ y in P.P (k_seq j) i,
                      |densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) -
                        densityOn Y (p (θ_seq j)) y * η y| ∂volume :=
                    abs_integral_le_integral_abs
              _ ≤ ∫ y in P.P (k_seq j) i, (ε / 2) * densityOn Y (p (θ_seq j)) y ∂volume := by
                    refine setIntegral_mono_on
                      (((integrable_densityOn P.measurableSet_Y _).integrableOn.mul_const _).sub
                        (hint_prod (p (θ_seq j))).integrableOn).abs
                      ((integrable_densityOn P.measurableSet_Y _).integrableOn.const_mul _)
                      (P.measurableSet_P (k_seq j) i) fun y hy ↦ ?_
                    have hyY : y ∈ Y := P.subset_Y (k_seq j) i hy
                    have hnn : 0 ≤ densityOn Y (p (θ_seq j)) y := by
                      simp only [densityOn, hyY, ↓reduceDIte]
                      exact (hp_pos (θ_seq j) (hθ_mem j) ⟨y, subset_closure hyY⟩).le
                    have hdist : dist (P.z (k_seq j) i) y < δ := by
                      have hbdd_P : Bornology.IsBounded (P.P (k_seq j) i) :=
                        hcomp.isBounded.subset ((P.subset_Y (k_seq j) i).trans subset_closure)
                      exact (Metric.dist_le_diam_of_mem hbdd_P (P.z_mem (k_seq j) i) hy).trans_lt
                        (lt_of_le_of_lt (Finset.le_sup' (fun l ↦ Metric.diam (P.P (k_seq j) l))
                          (Finset.mem_univ i)) hdiam_j)
                    have hη : |η (P.z (k_seq j) i) - η y| < ε / 2 := by
                      have := hδ (P.z (k_seq j) i)
                        (subset_closure (P.subset_Y (k_seq j) i (P.z_mem (k_seq j) i)))
                        y (subset_closure hyY) hdist
                      rwa [Real.dist_eq] at this
                    rw [← mul_sub, abs_mul, abs_of_nonneg hnn, mul_comm]
                    exact mul_le_mul_of_nonneg_right hη.le hnn
              _ = (ε / 2) * partitionMass P p (k_seq j) (θ_seq j) i := by
                    rw [integral_const_mul, partitionMass]
      _ = ε / 2 := by
            rw [← Finset.mul_sum,
              partitionMass_sum_eq_one P p (hp_prob (θ_seq j) (hθ_mem j)) (k_seq j), mul_one]
  have hpart2 : |∫ y, densityOn Y (p (θ_seq j)) y * η y ∂volume -
      ∫ y, densityOn Y (p θ) y * η y ∂volume| < ε / 2 := by
    rw [← integral_sub (hint_prod (p (θ_seq j))) (hint_prod (p θ))]
    have hdom : Integrable ((closure Y).indicator
        (fun _ ↦ ‖p (θ_seq j) - p θ‖ * ‖η‖)) volume :=
      (integrableOn_const hcomp.measure_lt_top.ne).integrable_indicator
        isClosed_closure.measurableSet
    calc
      |∫ y, (densityOn Y (p (θ_seq j)) y * η y - densityOn Y (p θ) y * η y) ∂volume|
          ≤ ∫ y, |densityOn Y (p (θ_seq j)) y * η y - densityOn Y (p θ) y * η y| ∂volume :=
            abs_integral_le_integral_abs
      _ ≤ ∫ y, (closure Y).indicator (fun _ ↦ ‖p (θ_seq j) - p θ‖ * ‖η‖) y ∂volume := by
            refine integral_mono ((hint_prod (p (θ_seq j))).sub (hint_prod (p θ))).abs hdom
              fun y ↦ ?_
            by_cases hy : y ∈ Y
            · rw [Set.indicator_of_mem (subset_closure hy), ← sub_mul, abs_mul]
              have hd : |densityOn Y (p (θ_seq j)) y - densityOn Y (p θ) y| ≤
                  ‖p (θ_seq j) - p θ‖ := by
                simp only [densityOn, hy, ↓reduceDIte]
                have hsub : p (θ_seq j) ⟨y, subset_closure hy⟩ - p θ ⟨y, subset_closure hy⟩ =
                    (p (θ_seq j) - p θ) ⟨y, subset_closure hy⟩ := rfl
                rw [hsub, ← Real.norm_eq_abs]
                exact ContinuousMap.norm_coe_le_norm (p (θ_seq j) - p θ) _
              exact mul_le_mul hd (by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm y)
                (abs_nonneg _) (norm_nonneg _)
            · simp only [densityOn, hy, ↓reduceDIte, zero_mul, sub_self, abs_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) y
      _ = volume.real (closure Y) * (‖p (θ_seq j) - p θ‖ * ‖η‖) := by
            rw [integral_indicator isClosed_closure.measurableSet, setIntegral_const, smul_eq_mul]
      _ < ε / 2 := by
            have hvol_lt : volume.real (closure Y) < volume.real (closure Y) + 1 := lt_add_one _
            have hη_lt : ‖η‖ < ‖η‖ + 1 := lt_add_one _
            have hprod_le : volume.real (closure Y) * ‖η‖ ≤ M := by
              dsimp [M]; nlinarith [ENNReal.toReal_nonneg (a := volume (closure Y)), norm_nonneg η]
            have h1 : volume.real (closure Y) * (‖p (θ_seq j) - p θ‖ * ‖η‖) =
                ‖p (θ_seq j) - p θ‖ * (volume.real (closure Y) * ‖η‖) := by ring
            rw [h1]
            calc
              ‖p (θ_seq j) - p θ‖ * (volume.real (closure Y) * ‖η‖)
                  ≤ ‖p (θ_seq j) - p θ‖ * M :=
                    mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
              _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hp_j hM_pos
              _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [hmid] at hpart1
  rw [hterm1]
  have htri := abs_sub_le
    (∑ i : Fin (P.n (k_seq j)),
      ∫ y in P.P (k_seq j) i, densityOn Y (p (θ_seq j)) y * η (P.z (k_seq j) i) ∂volume)
    (∫ y, densityOn Y (p (θ_seq j)) y * η y ∂volume)
    (∫ y, densityOn Y (p θ) y * η y ∂volume)
  linarith

/-- Operator norm bound on `EuclideanSpace ℝ (Fin r) →L[ℝ] E` via coordinate basis vectors. -/
private lemma opNorm_le_sum_single {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : EuclideanSpace ℝ (Fin r) →L[ℝ] E) :
    ‖A‖ ≤ ∑ a : Fin r, ‖A (EuclideanSpace.single a (1 : ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound A
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv_eq : v = ∑ a : Fin r, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hv_eq]
  rw [map_sum]
  calc
    ‖∑ a : Fin r, A (v a • EuclideanSpace.single a (1 : ℝ))‖
        ≤ ∑ a : Fin r, ‖A (v a • EuclideanSpace.single a (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ a : Fin r, |v a| * ‖A (EuclideanSpace.single a (1 : ℝ))‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ a : Fin r, ‖v‖ * ‖A (EuclideanSpace.single a (1 : ℝ))‖ := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le v a
    _ = (∑ a : Fin r, ‖A (EuclideanSpace.single a (1 : ℝ))‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]

/-- Elementary exponential bound: `|u| ≤ t` implies `|exp u - 1| ≤ exp t - 1`. -/
private lemma abs_exp_sub_one_le {u t : ℝ} (hu : |u| ≤ t) :
    |Real.exp u - 1| ≤ Real.exp t - 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have h1 : Real.exp u ≤ Real.exp t := Real.exp_le_exp.mpr hhi
  have h2 : Real.exp (-t) ≤ Real.exp u := Real.exp_le_exp.mpr hlo
  have hsq : 0 ≤ Real.exp (-t) * (Real.exp t - 1) ^ 2 :=
    mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg _)
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hident : Real.exp t + Real.exp (-t) - 2 =
      Real.exp (-t) * (Real.exp t - 1) ^ 2 -
        (Real.exp t - 2) * (Real.exp (-t) * Real.exp t - 1) := by ring
  rw [hexp, sub_self, mul_zero, sub_zero] at hident
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On a small closed ball `closedBall θ δ ⊆ D`, continuity of the score `s_ξ` and compact-uniform
discrete score convergence bound `‖∇_θ log m_k^i(ξ)‖ ≤ M` uniformly in `i` and `ξ` for large `k`,
yielding `|m_k^i(ξ) - m_k^i(θ)| ≤ m_k^i(θ) (exp(M ‖ξ - θ‖) - 1)` via the mean value theorem. -/
private lemma exists_closedBall_mass_ratio_bound {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (T : FixedSeedTargetSeq d r Y D)
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) :
    ∃ δ > 0, ∃ M ≥ 0, Metric.closedBall θ δ ⊆ D ∧
      ∀ᶠ k in atTop, ∀ ξ ∈ Metric.closedBall θ δ, ∀ i : Fin (T.n k),
        |T.m k ξ i - T.m k θ i| ≤ T.m k θ i * (Real.exp (M * ‖ξ - θ‖) - 1) := by
  have hY_ne : (Set.univ : Set (closure Y)).Nonempty :=
    ⟨⟨T.z 0 ⟨0, NeZero.pos _⟩, T.z_mem 0 _⟩, trivial⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn hY_ne (p θ).continuous.continuousOn
  set m₀ : ℝ := p θ y₀
  have hm₀_pos : 0 < m₀ := hp_pos θ hθ y₀
  have hp_at : ContinuousAt p θ := hp_diff.continuousOn.continuousAt (hD.mem_nhds hθ)
  have hfd_cont : ContinuousOn (fderiv ℝ p) D :=
    (hp_diff.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).congr
      fun ξ hξ ↦ (fderivWithin_of_isOpen hD hξ).symm
  have hfd_at : ContinuousAt (fderiv ℝ p) θ := hfd_cont.continuousAt (hD.mem_nhds hθ)
  have hnhds : D ∩ (p ⁻¹' Metric.ball (p θ) (m₀ / 2)) ∩
      (fderiv ℝ p ⁻¹' Metric.ball (fderiv ℝ p θ) 1) ∈ 𝓝 θ :=
    Filter.inter_mem
      (Filter.inter_mem (hD.mem_nhds hθ)
        (hp_at.preimage_mem_nhds (Metric.ball_mem_nhds (p θ) (half_pos hm₀_pos))))
      (hfd_at.preimage_mem_nhds (Metric.ball_mem_nhds (fderiv ℝ p θ) zero_lt_one))
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  let B : Set (EuclideanSpace ℝ (Fin r)) := Metric.closedBall θ δ
  have hB_ball : B ⊆ Metric.ball θ δ₀ := Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)
  have hB_sub : B ⊆ D := fun ξ hξ ↦ (hball₀ (hB_ball hξ)).1.1
  have hB_comp : IsCompact B := isCompact_closedBall θ δ
  have hB_conv : Convex ℝ B := convex_closedBall θ δ
  have hθ_B : θ ∈ B := Metric.mem_closedBall_self hδ_pos.le
  set C_score : ℝ := (‖fderiv ℝ p θ‖ + 1) / (m₀ / 2)
  have hC_score_nn : 0 ≤ C_score := by positivity
  have hscore_bdd : ∀ ξ ∈ B, ∀ a : Fin r, ∀ y : closure Y,
      |scoreMap p ξ a y.1| ≤ C_score := by
    intro ξ hξ a y
    have hξ_mem := hball₀ (hB_ball hξ)
    have hp_near : ‖p ξ - p θ‖ < m₀ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hξ_mem.1.2
    have hfd_near : ‖fderiv ℝ p ξ - fderiv ℝ p θ‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hξ_mem.2
    have hpy_ge : m₀ / 2 ≤ p ξ y := by
      have hdiff : |p ξ y - p θ y| ≤ ‖p ξ - p θ‖ := by
        have : p ξ y - p θ y = (p ξ - p θ) y := rfl
        rw [this, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (p ξ - p θ) y
      have hpy₀ : m₀ ≤ p θ y := hy₀ (Set.mem_univ y)
      linarith [(abs_le.mp hdiff).1]
    have hnum : |(fderiv ℝ p ξ (EuclideanSpace.single a (1 : ℝ))) y| ≤ ‖fderiv ℝ p θ‖ + 1 := by
      have hfd_le : ‖fderiv ℝ p ξ‖ ≤ ‖fderiv ℝ p θ‖ + 1 := by
        have htri := norm_sub_norm_le (fderiv ℝ p ξ) (fderiv ℝ p θ)
        linarith
      calc
        |(fderiv ℝ p ξ (EuclideanSpace.single a (1 : ℝ))) y|
            = ‖(fderiv ℝ p ξ (EuclideanSpace.single a (1 : ℝ))) y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ p ξ (EuclideanSpace.single a (1 : ℝ))‖ :=
              ContinuousMap.norm_coe_le_norm _ y
        _ ≤ ‖fderiv ℝ p ξ‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ p ξ‖ := by
              have hsingle : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin r))‖ = 1 :=
                by simp [EuclideanSpace.single, PiLp.norm_single]
              rw [hsingle, mul_one]
        _ ≤ ‖fderiv ℝ p θ‖ + 1 := hfd_le
    simp only [scoreMap, y.2, ↓reduceDIte]
    rw [abs_div, abs_of_pos (hp_pos ξ (hB_sub hξ) y)]
    exact div_le_div₀ (by positivity) hnum (half_pos hm₀_pos) hpy_ge
  set M : ℝ := (r : ℝ) * (C_score + 1)
  have hM_nn : 0 ≤ M := by positivity
  have hscore_ev_all : ∀ᶠ k in atTop, ∀ a : Fin r, ∀ ξ ∈ B, ∀ i : Fin (T.n k),
      |fderiv ℝ (T.m k) ξ (EuclideanSpace.single a 1) i / T.m k ξ i -
        scoreMap p ξ a (T.z k i)| < 1 := by
    rw [Filter.eventually_all]
    intro a
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hScore_unif B hB_comp hB_sub a) 1 zero_lt_one
    refine hunif.mono fun k hk ξ hξ i ↦ ?_
    have h1 := hk ξ hξ
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l : Fin (T.n k) ↦
        |fderiv ℝ (T.m k) ξ (EuclideanSpace.single a 1) l / T.m k ξ l -
          scoreMap p ξ a (T.z k l)|) := by
      obtain ⟨i₀, hi₀⟩ :=
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin (T.n k))).Nonempty)
      exact (abs_nonneg _).trans
        (Finset.le_sup' (fun l ↦ |fderiv ℝ (T.m k) ξ (EuclideanSpace.single a 1) l /
          T.m k ξ l - scoreMap p ξ a (T.z k l)|) hi₀)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at h1
    exact lt_of_le_of_lt
      (Finset.le_sup' (fun l ↦ |fderiv ℝ (T.m k) ξ (EuclideanSpace.single a 1) l /
        T.m k ξ l - scoreMap p ξ a (T.z k l)|) (Finset.mem_univ i)) h1
  refine ⟨δ, hδ_pos, M, hM_nn, hB_sub, hscore_ev_all.mono fun k hk ξ hξ i ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin r) → ℝ := fun x ↦ Real.log (T.m k x i)
  let L : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := fun x ↦
    (T.m k x i)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.n k) ↦ ℝ) i).comp
      (fderiv ℝ (T.m k) x))
  have hf_fd : ∀ x ∈ B, HasFDerivWithinAt f (L x) B x := fun x hx ↦ by
    have hxD : x ∈ D := hB_sub hx
    have hm_at : DifferentiableAt ℝ (T.m k) x :=
      ((T.m_contDiff k).differentiableOn one_ne_zero x hxD).differentiableAt (hD.mem_nhds hxD)
    have hm_i_fd : HasFDerivAt (fun x' ↦ T.m k x' i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.n k) ↦ ℝ) i).comp
          (fderiv ℝ (T.m k) x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.n k) ↦ ℝ) i).hasFDerivAt.comp x
        hm_at.hasFDerivAt
    exact (hm_i_fd.log (T.m_pos k x hxD i).ne').hasFDerivWithinAt
  have hL_bdd : ∀ x ∈ B, ‖L x‖ ≤ M := fun x hx ↦ by
    refine (opNorm_le_sum_single (L x)).trans ?_
    calc
      ∑ a : Fin r, ‖L x (EuclideanSpace.single a (1 : ℝ))‖
          ≤ ∑ _a : Fin r, (C_score + 1) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hval : ‖L x (EuclideanSpace.single a (1 : ℝ))‖ =
                |fderiv ℝ (T.m k) x (EuclideanSpace.single a 1) i / T.m k x i| := by
              simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div]
            rw [hval]
            have h1 := hk a x hx i
            have h2 := hscore_bdd x hx a ⟨T.z k i, T.z_mem k i⟩
            have htri := abs_sub_le
              (fderiv ℝ (T.m k) x (EuclideanSpace.single a 1) i / T.m k x i)
              (scoreMap p x a (T.z k i)) 0
            simp only [sub_zero] at htri
            linarith
      _ = M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
  have hmvt : |Real.log (T.m k ξ i / T.m k θ i)| ≤ M * ‖ξ - θ‖ := by
    have h := hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf_fd hL_bdd hθ_B hξ
    have hlog : f ξ - f θ = Real.log (T.m k ξ i / T.m k θ i) :=
      (Real.log_div (T.m_pos k ξ (hB_sub hξ) i).ne' (T.m_pos k θ hθ i).ne').symm
    rwa [Real.norm_eq_abs, hlog] at h
  have hexp_le : |T.m k ξ i / T.m k θ i - 1| ≤ Real.exp (M * ‖ξ - θ‖) - 1 := by
    have h := abs_exp_sub_one_le hmvt
    rwa [Real.exp_log (div_pos (T.m_pos k ξ (hB_sub hξ) i) (T.m_pos k θ hθ i))] at h
  have hmθ_pos : 0 < T.m k θ i := T.m_pos k θ hθ i
  have hmul : |T.m k ξ i - T.m k θ i| = T.m k θ i * |T.m k ξ i / T.m k θ i - 1| := by
    calc
      |T.m k ξ i - T.m k θ i|
          = |T.m k θ i * (T.m k ξ i / T.m k θ i - 1)| := by
              congr 1; field_simp [hmθ_pos.ne']
      _ = |T.m k θ i| * |T.m k ξ i / T.m k θ i - 1| := abs_mul _ _
      _ = T.m k θ i * |T.m k ξ i / T.m k θ i - 1| := by rw [abs_of_pos hmθ_pos]
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hexp_le hmθ_pos.le

/-- Continuous convergence of discrete target integrals `∫ η dν_{k_j, θ_j} → ∫_Y η p_θ dy`
from pointwise narrow convergence (`H2`) at `θ ∈ D` and compact-uniform discrete score
convergence (`eq:discrete-score-uniform`). -/
private lemma tendsto_discreteTarget_integral_of_pointwise {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ))
    (η : C(closure Y, ℝ)) :
    Tendsto
      (fun j ↦ ∑ i : Fin (T.n (k_seq j)),
        T.m (k_seq j) (θ_seq j) i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) := by
  obtain ⟨δ, hδ_pos, M, hM_nn, _, hratio_ev⟩ :=
    exists_closedBall_mass_ratio_bound hD p hp_diff hp_pos T hScore_unif hθ
  have hθ_ball : ∀ᶠ j in atTop, θ_seq j ∈ Metric.closedBall θ δ :=
    hθ_lim.eventually (Metric.closedBall_mem_nhds θ hδ_pos)
  have hdiff_ev : ∀ᶠ j in atTop,
      ‖(∑ i : Fin (T.n (k_seq j)),
          T.m (k_seq j) (θ_seq j) i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩) -
        (∑ i : Fin (T.n (k_seq j)),
          T.m (k_seq j) θ i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩)‖ ≤
        (Real.exp (M * ‖θ_seq j - θ‖) - 1) * ‖η‖ := by
    refine ((hk_top.eventually hratio_ev).and hθ_ball).mono fun j ⟨hj_ratio, hj_ball⟩ ↦ ?_
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin (T.n (k_seq j)),
          (T.m (k_seq j) (θ_seq j) i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩ -
            T.m (k_seq j) θ i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩)|
          ≤ ∑ i : Fin (T.n (k_seq j)),
            |T.m (k_seq j) (θ_seq j) i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩ -
              T.m (k_seq j) θ i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (T.n (k_seq j)),
            (T.m (k_seq j) θ i * (Real.exp (M * ‖θ_seq j - θ‖) - 1)) * ‖η‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul (hj_ratio (θ_seq j) hj_ball i)
              (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm η _)
              (abs_nonneg _)
              (mul_nonneg (T.m_pos (k_seq j) θ hθ i).le
                (by linarith [Real.one_le_exp (mul_nonneg hM_nn (norm_nonneg (θ_seq j - θ)))]))
      _ = (∑ i : Fin (T.n (k_seq j)), T.m (k_seq j) θ i) *
            ((Real.exp (M * ‖θ_seq j - θ‖) - 1) * ‖η‖) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (Real.exp (M * ‖θ_seq j - θ‖) - 1) * ‖η‖ := by
            rw [T.m_sum (k_seq j) θ hθ, one_mul]
  have hrhs_tend : Tendsto (fun j ↦ (Real.exp (M * ‖θ_seq j - θ‖) - 1) * ‖η‖) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j ↦ ‖θ_seq j - θ‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hθ_lim.sub (tendsto_const_nhds (x := θ))).norm
    have hexp : Tendsto (fun j ↦ (Real.exp (M * ‖θ_seq j - θ‖) - 1) * ‖η‖) atTop
        (𝓝 ((Real.exp (M * 0) - 1) * ‖η‖)) :=
      (((Real.continuous_exp.tendsto (M * 0)).comp (hnorm.const_mul M)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).mul_const ‖η‖
    simpa only [mul_zero, Real.exp_zero, sub_self, zero_mul] using hexp
  have hdiff_tend : Tendsto
      (fun j ↦ (∑ i : Fin (T.n (k_seq j)),
          T.m (k_seq j) (θ_seq j) i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩) -
        (∑ i : Fin (T.n (k_seq j)),
          T.m (k_seq j) θ i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩))
      atTop (𝓝 0) :=
    squeeze_zero_norm' hdiff_ev hrhs_tend
  have hpt_tend : Tendsto
      (fun j ↦ ∑ i : Fin (T.n (k_seq j)),
        T.m (k_seq j) θ i * η ⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) :=
    (hTarget θ hθ η).comp hk_top
  simpa only [sub_add_cancel, zero_add] using hdiff_tend.add hpt_tend

/-- Narrow convergence `ν_{k_j, θ_j} ⇀ ν_θ` for an arbitrary fixed-seed target sequence
satisfying pointwise narrow convergence (`H2`) at every `θ ∈ D` and compact-uniform score
convergence (`eq:discrete-score-uniform`, `sections/applications.tex`, Step 1). -/
private lemma tendsto_discreteTargetMeasure_of_pointwise {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ)) :
    letI : ∀ j, IsProbabilityMeasure
        (discreteTargetMeasure (T.z (k_seq j)) (T.m (k_seq j) (θ_seq j))) :=
      fun j ↦ isProbabilityMeasure_discreteTargetMeasure (T.z (k_seq j))
        (fun i ↦ (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j) i).le)
        (T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
    letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
      isProbabilityMeasure_targetMeasure hY_meas
        (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
    Tendsto
      (fun j ↦ (discreteTargetMeasure (T.z (k_seq j))
        (T.m (k_seq j) (θ_seq j))).toProbabilityMeasure)
      atTop (𝓝 (targetMeasure Y (p θ)).toProbabilityMeasure) := by
  let : ∀ j, IsProbabilityMeasure
      (discreteTargetMeasure (T.z (k_seq j)) (T.m (k_seq j) (θ_seq j))) :=
    fun j ↦ isProbabilityMeasure_discreteTargetMeasure (T.z (k_seq j))
      (fun i ↦ (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j) i).le)
      (T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
  let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
    isProbabilityMeasure_targetMeasure hY_meas
      (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro η
  let η_cl : C(closure Y, ℝ) := ⟨fun y ↦ η y.1, η.continuous.comp continuous_subtype_val⟩
  have htend := tendsto_discreteTarget_integral_of_pointwise hD p hp_diff hp_pos T hTarget
    hScore_unif hk_top hθ hθ_lim η_cl
  have hprod_eq : (fun y ↦ densityOn Y (p θ * η_cl) y) = fun y ↦ densityOn Y (p θ) y * η y := by
    ext y
    by_cases hy : y ∈ Y <;> simp [densityOn, η_cl, hy]
  have hlim_eq : ∫ y, densityOn Y (p θ * η_cl) y ∂volume =
      ∫ y, η y ∂(targetMeasure Y (p θ)) := by
    rw [hprod_eq, integral_targetMeasure hY_meas (fun y ↦ (hp_pos θ hθ y).le)]
  rw [hlim_eq] at htend
  refine htend.congr fun j ↦ ?_
  exact (integral_discreteTargetMeasure _
    (fun i ↦ (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j) i).le) η).symm

/-- Uniform convergence on `S.Ω` of mean-zero discrete Brenier potentials to `φ θ` along any
`k_j → ∞` and `θ_j → θ` in `D` (`sections/applications.tex:62`). -/
private lemma tendstoUniformlyOn_meanZeroDiscretePotential {d r : ℕ}
    (src : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ)) :
    TendstoUniformlyOn
      (fun j ↦ meanZeroPotential src.μ
        (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))))
      (φ θ) atTop src.Ω := by
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  let : ∀ j, IsProbabilityMeasure
      (discreteTargetMeasure (T.z (k_seq j)) (T.m (k_seq j) (θ_seq j))) :=
    fun j ↦ isProbabilityMeasure_discreteTargetMeasure (T.z (k_seq j))
      (fun i ↦ (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j) i).le)
      (T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
  let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
    isProbabilityMeasure_targetMeasure hY_meas
      (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
  have hnarrow :=
    tendsto_discreteTargetMeasure_of_pointwise hY_meas hD p hp_diff hp_pos hp_prob T hTarget
      hScore_unif hk_top hθ hθ_mem hθ_lim
  obtain ⟨x₀, hx₀⟩ := src.nonempty_interior_Ω
  have hex_brenier : ∀ j, ∃ φd : EuclideanSpace ℝ (Fin d) → ℝ,
      IsBrenierPotential src (closure Y)
        (discreteTargetMeasure (T.z (k_seq j)) (T.m (k_seq j) (θ_seq j))) φd ∧
      ∀ x ∈ src.Ω, φd x = rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x :=
    fun j ↦ exists_isBrenierPotential_eq_rawDiscretePotential src hcomp (T.z (k_seq j))
      (T.z_inj (k_seq j)) (T.z_mem (k_seq j))
      (T.m (k_seq j) (θ_seq j))
      (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j))
      (T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
      (w (k_seq j) (θ_seq j)) (hw (k_seq j) (θ_seq j) (hθ_mem j))
  choose φd hφd_brenier hφd_eq using hex_brenier
  have hνs_compl : ∀ j,
      discreteTargetMeasure (T.z (k_seq j)) (T.m (k_seq j) (θ_seq j))
        (closure Y)ᶜ = 0 :=
    fun j ↦ discreteTargetMeasure_compl_eq_zero isClosed_closure.measurableSet (T.z (k_seq j))
      (T.z_mem (k_seq j)) _
  have hν_compl : targetMeasure Y (p θ) (closure Y)ᶜ = 0 :=
    targetMeasure_compl_eq_zero (p θ)
  have hstab := ext_kantorovich_stability src hcomp hνs_compl hν_compl hnarrow hx₀
    (fun j ↦ isBrenierPotential_sub_const src hcomp (hνs_compl j) (hφd_brenier j) (φd j x₀))
    (fun j ↦ sub_self (φd j x₀))
    (isBrenierPotential_sub_const src hcomp hν_compl (hφ θ hθ) (φ θ x₀))
    (sub_self (φ θ x₀))
  have hstab_raw : TendstoUniformlyOn
      (fun j x ↦ rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x -
        rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀)
      (fun x ↦ φ θ x - φ θ x₀) atTop src.Ω := by
    rw [Metric.tendstoUniformlyOn_iff] at hstab ⊢
    intro ε hε
    refine (hstab ε hε).mono fun j hj x hx ↦ ?_
    have h1 := hj x hx
    rw [hφd_eq j x hx, hφd_eq j x₀ (interior_subset hx₀)] at h1
    exact h1
  have hφ_cont : Continuous (φ θ) := (hφ θ hθ).continuous hcomp hν_compl
  have hφ_int : Integrable (φ θ) src.μ :=
    (memLp_of_continuousOn src hφ_cont.continuousOn).integrable one_le_two
  have hraw_int : ∀ j, Integrable
      (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) src.μ := fun j ↦
    (memLp_of_continuousOn src (continuous_rawDiscretePotential _ _).continuousOn).integrable
      one_le_two
  have hae_Ω : ∀ᵐ x ∂src.μ, x ∈ src.Ω := by rw [ae_iff]; exact src.μ_compl_Ω
  rw [Metric.tendstoUniformlyOn_iff] at hstab_raw ⊢
  intro ε hε
  refine (hstab_raw (ε / 2) (half_pos hε)).mono fun j hj x hx ↦ ?_
  have hpt : |(rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x -
      rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) -
      (φ θ x - φ θ x₀)| < ε / 2 := by
    have := hj x hx
    rwa [Real.dist_eq, abs_sub_comm] at this
  have hmean_diff : |(∫ y, rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y ∂src.μ -
      rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) -
      (0 - φ θ x₀)| ≤ ε / 2 := by
    have h1 : (∫ y, rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y ∂src.μ -
        rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) - (0 - φ θ x₀) =
        ∫ y, ((rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y -
          rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) -
          (φ θ y - φ θ x₀)) ∂src.μ := by
      have ha_int : Integrable (fun y ↦
          rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y -
            rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) src.μ :=
        (hraw_int j).sub (integrable_const _)
      have hb_int : Integrable (fun y ↦ φ θ y - φ θ x₀) src.μ :=
        hφ_int.sub (integrable_const _)
      symm
      rw [integral_sub ha_int hb_int, integral_sub (hraw_int j) (integrable_const _),
        integral_sub hφ_int (integrable_const _), hφ_mean θ hθ, integral_const, integral_const]
      simp only [probReal_univ, one_smul]
    rw [h1]
    calc
      |∫ y, ((rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y -
          rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) -
          (φ θ y - φ θ x₀)) ∂src.μ|
          ≤ ∫ y, |(rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y -
              rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) -
              (φ θ y - φ θ x₀)| ∂src.μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (ε / 2) ∂src.μ := by
            refine integral_mono_ae
              (((hraw_int j).sub (integrable_const _)).sub (hφ_int.sub (integrable_const _))).abs
              (integrable_const (ε / 2)) ?_
            filter_upwards [hae_Ω] with y hy
            have hyj := hj y hy
            rw [Real.dist_eq, abs_sub_comm] at hyj
            exact hyj.le
      _ = ε / 2 := by simp [integral_const]
  rw [Real.dist_eq, abs_sub_comm]
  unfold meanZeroPotential
  have hsplit : (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x -
      ∫ y, rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y ∂src.μ) - φ θ x =
      ((rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x -
        rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) - (φ θ x - φ θ x₀)) -
      ((∫ y, rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y ∂src.μ -
        rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) x₀) - (0 - φ θ x₀)) := by
    ring
  rw [hsplit]
  calc
    |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpt hmean_diff
    _ = ε := add_halves ε

private lemma tendsto_Lp_of_tendstoUniformlyOn {d : ℕ} (S : SourceData d)
    {fs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfs_cont : ∀ j, ContinuousOn (fs j) S.Ω) (hf_cont : ContinuousOn f S.Ω)
    (hunif : TendstoUniformlyOn fs f atTop S.Ω) :
    Tendsto (fun j ↦ toLpOfContinuousOn S (hfs_cont j)) atTop
      (𝓝 (toLpOfContinuousOn S hf_cont)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖toLpOfContinuousOn S (hfs_cont j) - toLpOfContinuousOn S hf_cont‖ ^ 2 ≤
      (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae_Ω : ∀ᵐ x ∂S.μ, x ∈ S.Ω := by rw [ae_iff]; exact S.μ_compl_Ω
    have hae : (fun x ↦ ⟪(toLpOfContinuousOn S (hfs_cont j) - toLpOfContinuousOn S hf_cont :
        Lp ℝ 2 S.μ) x,
        (toLpOfContinuousOn S (hfs_cont j) - toLpOfContinuousOn S hf_cont :
        Lp ℝ 2 S.μ) x⟫) =ᵐ[S.μ] fun x ↦ (fs j x - f x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (toLpOfContinuousOn S (hfs_cont j))
          (toLpOfContinuousOn S hf_cont),
        (memLp_of_continuousOn S (hfs_cont j)).coeFn_toLp,
        (memLp_of_continuousOn S hf_cont).coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply]
      unfold toLpOfContinuousOn
      rw [h1, h2]
      simp [sq]
    rw [integral_congr_ae hae]
    have hint_sq : Integrable (fun x ↦ (fs j x - f x) ^ 2) S.μ :=
      (memLp_of_continuousOn S ((hfs_cont j).sub hf_cont)).integrable_sq
    calc
      ∫ x, (fs j x - f x) ^ 2 ∂S.μ ≤ ∫ _x, (ε / 2) ^ 2 ∂S.μ := by
        refine integral_mono_ae hint_sq (integrable_const _) ?_
        filter_upwards [hae_Ω] with x hx
        have hlt := hJ j hj x hx
        rw [Real.dist_eq, abs_sub_comm] at hlt
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      _ = (ε / 2) ^ 2 := by simp [integral_const]
  have hnorm : ‖toLpOfContinuousOn S (hfs_cont j) - toLpOfContinuousOn S hf_cont‖ ≤ ε / 2 := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at this
  linarith

end NarrowAndPotentialConvergence

/-! ## Section 4: Rockafellar Thm. 25.7 (Internal) and Discrete Datum Convergence -/

section RockafellarAndDatumConvergence

/-- **Rockafellar Theorem 25.7 (proved completely internally):**
If convex functions `φs j` on `Ω` converge uniformly on `Ω` to a function `φ`, and `x ∈ int Ω` is
a differentiability point of `φ` and of every `φs j`, then `gradient (φs j) x → gradient φ x`. -/
private lemma tendsto_gradient_of_convexOn_tendstoUniformlyOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ j, ConvexOn ℝ Ω (φs j))
    (hunif : TendstoUniformlyOn φs φ atTop Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx_int : x ∈ interior Ω)
    (hdiff_φ : DifferentiableAt ℝ φ x)
    (hdiff_φs : ∀ j, DifferentiableAt ℝ (φs j) x) :
    Tendsto (fun j ↦ gradient (φs j) x) atTop (𝓝 (gradient φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hgrad_φ : HasGradientAt φ (gradient φ x) x := hdiff_φ.hasGradientAt
  have hlo := (Asymptotics.isLittleO_iff.mp
    (hasGradientAt_iff_isLittleO_nhds_zero.mp hgrad_φ)) (half_pos hε)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hlo
  let r : ℝ := min (δ / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hr₀_pos)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hunif (ε * r / 4) (by positivity))
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [dist_eq_norm]
  set gj := gradient (φs j) x
  set g := gradient φ x
  by_cases heq : gj = g
  · rw [heq, sub_self, norm_zero]; exact hε
  · have hpos : 0 < ‖gj - g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let v : EuclideanSpace ℝ (Fin d) := (r / ‖gj - g‖) • (gj - g)
    have hv_norm : ‖v‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hxv_mem : x + v ∈ Ω := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
      exact hr_lt_δ
    have hx_mem : x ∈ Ω := interior_subset hx_int
    have hsub := LaguerreLaplacian.Analysis.subgradient_of_hasGradientAt (hconv j) hx_mem
      (hdiff_φs j).hasGradientAt (x + v) hxv_mem
    rw [add_sub_cancel_left] at hsub
    have herr_φ : |φ (x + v) - φ x - ⟪g, v⟫| ≤ (ε / 2) * r := by
      have hv_lt : dist v 0 < r₀ := by rw [dist_zero_right, hv_norm]; exact hr_lt_r₀
      have h := hr₀ hv_lt
      simpa only [Real.norm_eq_abs, hv_norm] using h
    have herr_xv : |φs j (x + v) - φ (x + v)| < ε * r / 4 := by
      have h := hJ j hj (x + v) hxv_mem
      rwa [Real.dist_eq, abs_sub_comm] at h
    have herr_x : |φs j x - φ x| < ε * r / 4 := by
      have h := hJ j hj x hx_mem
      rwa [Real.dist_eq, abs_sub_comm] at h
    have hinner_v : ⟪gj - g, v⟫ = r * ‖gj - g‖ := by
      dsimp [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hpos.ne']
    have hbound : ⟪gj - g, v⟫ < ε * r := by
      have h1 := (abs_le.mp herr_φ).2
      have h2 := (abs_lt.mp herr_xv).2
      have h3 := (abs_lt.mp herr_x).1
      rw [inner_sub_left]
      linarith
    rw [hinner_v] at hbound
    have hmul : ‖gj - g‖ * r < ε * r := by linarith
    exact lt_of_mul_lt_mul_right hmul hr_pos.le

/-- For `S.μ`-a.e. `x`, `x` lies in a unique Laguerre cell `L^i(w)` (strictly) and
`gradient (rawDiscretePotential z w) x = z i`. -/
private lemma ae_gradient_rawDiscretePotential_eq_seed {d N : ℕ} [NeZero N]
    (S : SourceData d) (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) (w : Fin N → ℝ) :
    ∀ᵐ x ∂S.μ, ∃ i : Fin N,
      x ∈ laguerreCellOfSeeds S.Ω z w i ∧
      (∀ j : Fin N, j ≠ i → x ∉ laguerreCellOfSeeds S.Ω z w j) ∧
      gradient (rawDiscretePotential z w) x = z i := by
  let T := discreteTargetOfSeeds z hz m hm_pos hm_sum
  have hae_Ω : ∀ᵐ x ∂S.μ, x ∈ S.Ω := by rw [ae_iff]; exact S.μ_compl_Ω
  have hae_facets : ∀ᵐ x ∂S.μ, ∀ i j : Fin N, i ≠ j →
      x ∉ laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · have hzero : S.μ (laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j) = 0 :=
        μ_laguerreFacet_eq_zero S T w hij
      have hnot : ∀ᵐ x ∂S.μ, x ∉ laguerreCellOfSeeds S.Ω z w i ∩ laguerreCellOfSeeds S.Ω z w j := by
        rw [ae_iff]
        simpa using hzero
      filter_upwards [hnot] with x hx _
      exact hx
  filter_upwards [hae_Ω, hae_facets] with x hxΩ hxf
  have hx_union : x ∈ ⋃ i : Fin T.n, laguerreCell S.Ω T w i := by
    rw [iUnion_laguerreCell S.Ω T w]; exact hxΩ
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_union
  have hxi' : x ∈ laguerreCellOfSeeds S.Ω z w i := hxi
  have huniq : ∀ j : Fin N, j ≠ i → x ∉ laguerreCellOfSeeds S.Ω z w j := fun j hji hxj ↦
    hxf i j hji.symm ⟨hxi', hxj⟩
  refine ⟨i, hxi', huniq, ?_⟩
  have hstrict : ∀ j : Fin N, j ≠ i →
      ⟪x, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j < ⟪x, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i := by
    intro j hji
    have hle : quadCost x (z i) - w i ≤ quadCost x (z j) - w j := hxi'.2 j
    have hlt : quadCost x (z i) - w i < quadCost x (z j) - w j := by
      refine lt_of_le_of_ne hle fun heq ↦ huniq j hji ⟨hxΩ, fun l ↦ ?_⟩
      linarith [hxi'.2 l]
    unfold quadCost at hlt
    rw [norm_sub_sq_real, norm_sub_sq_real] at hlt
    linarith
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j ∈ (Finset.univ.erase i),
      {y | ⟪y, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j < ⟪y, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun j _ ↦ isOpen_lt ?_ ?_ <;>
      exact ((continuous_id.inner continuous_const).sub continuous_const).add continuous_const
  have hxU : x ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq]
    intro j ⟨hji, _⟩
    exact hstrict j hji
  have hev : rawDiscretePotential z w =ᶠ[𝓝 x]
      fun y ↦ ⟪y, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i := by
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    unfold rawDiscretePotential
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · simp only [U, Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq] at hy
        exact (hy j ⟨hji, Finset.mem_univ j⟩).le
    · exact Finset.le_sup' (fun j ↦ ⟪y, z j⟫ - (1 / 2 : ℝ) * ‖z j‖ ^ 2 + w j) (Finset.mem_univ i)
  have haff : HasGradientAt (fun y ↦ ⟪y, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i) (z i) x := by
    have h1 : HasGradientAt (fun y ↦ ⟪z i, y⟫) (z i) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (z i)).hasFDerivAt
    have h2 : (fun y ↦ ⟪y, z i⟫ - (1 / 2 : ℝ) * ‖z i‖ ^ 2 + w i) =
        fun y ↦ ⟪z i, y⟫ + (w i - (1 / 2 : ℝ) * ‖z i‖ ^ 2) := by
      ext y; rw [real_inner_comm]; ring
    rw [h2]
    exact h1.add_const _
  exact (haff.congr_of_eventuallyEq hev).gradient

/-- Uniform convergence of scores `scoreMap p (θ_j) a → scoreMap p θ a` on `closure Y`. -/
private lemma tendsto_scoreMap_uniform {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ)) (a : Fin r) :
    Tendsto
      (fun j ↦ Finset.univ.sup' (Finset.univ_nonempty (α := Fin 1)) fun _ ↦
        sSup ((fun y : closure Y ↦ |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ))
      atTop (𝓝 0) := by
  by_cases hY : (closure Y).Nonempty
  · let e_a : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single a 1
    have hp_cont_at : ContinuousAt p θ := hp_diff.continuousOn.continuousAt (hD.mem_nhds hθ)
    have hfd_cont_at : ContinuousAt (fun θ' ↦ fderiv ℝ p θ' e_a) θ := by
      have h1 : ContinuousOn (fderiv ℝ p) D := by
        have hu := hp_diff.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl
        refine hu.congr fun θ' hθ' ↦ ?_
        exact (fderivWithin_of_isOpen hD hθ').symm
      exact (((ContinuousLinearMap.apply ℝ C(closure Y, ℝ)) e_a).continuous.comp_continuousOn
        h1).continuousAt (hD.mem_nhds hθ)
    have hp_tend : Tendsto (fun j ↦ p (θ_seq j)) atTop (𝓝 (p θ)) := hp_cont_at.tendsto.comp hθ_lim
    have hfd_tend : Tendsto (fun j ↦ fderiv ℝ p (θ_seq j) e_a) atTop (𝓝 (fderiv ℝ p θ e_a)) :=
      hfd_cont_at.tendsto.comp hθ_lim
    have hne : (Set.univ : Set (closure Y)).Nonempty := by
      obtain ⟨y, hy⟩ := hY; exact ⟨⟨y, hy⟩, trivial⟩
    obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn hne (p θ).continuous.continuousOn
    set m₀ : ℝ := p θ y₀
    have hm₀_pos : 0 < m₀ := hp_pos θ hθ y₀
    set M₀ : ℝ := ‖fderiv ℝ p θ e_a‖ + 1
    have hM₀_pos : 0 < M₀ := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp_ev1 : ∀ᶠ j in atTop, ‖p (θ_seq j) - p θ‖ < m₀ / 2 :=
      (hp_tend.eventually (Metric.ball_mem_nhds (p θ) (half_pos hm₀_pos))).mono
        fun j hj ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hj
    let η : ℝ := min (ε * m₀ ^ 2 / (8 * M₀)) (ε * m₀ / 8)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hp_ev2 : ∀ᶠ j in atTop, ‖p (θ_seq j) - p θ‖ < η :=
      (hp_tend.eventually (Metric.ball_mem_nhds (p θ) hη_pos)).mono
        fun j hj ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hj
    have hfd_ev : ∀ᶠ j in atTop, ‖fderiv ℝ p (θ_seq j) e_a - fderiv ℝ p θ e_a‖ < η :=
      (hfd_tend.eventually (Metric.ball_mem_nhds _ hη_pos)).mono
        fun j hj ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hj
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((hp_ev1.and hp_ev2).and hfd_ev)
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨⟨hp1, hp2⟩, hfd⟩ := hJ j hj
    simp only [Finset.sup'_const, Real.dist_eq, sub_zero]
    have hpt : ∀ y : closure Y, |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1| ≤ ε / 2 := by
      intro y
      simp only [scoreMap, y.2, ↓reduceDIte]
      have hpy_ge : m₀ ≤ p θ y := hy₀ (Set.mem_univ y)
      have hpy_pos : 0 < p θ y := lt_of_lt_of_le hm₀_pos hpy_ge
      have hdiff_p : |p (θ_seq j) y - p θ y| ≤ ‖p (θ_seq j) - p θ‖ := by
        have : p (θ_seq j) y - p θ y = (p (θ_seq j) - p θ) y := rfl
        rw [this, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm _ _
      have hpyj_ge : m₀ / 2 ≤ p (θ_seq j) y := by
        have := (abs_le.mp hdiff_p).1
        linarith
      have hpyj_pos : 0 < p (θ_seq j) y := lt_of_lt_of_le (half_pos hm₀_pos) hpyj_ge
      have hdiff_fd : |(fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y| ≤
          ‖fderiv ℝ p (θ_seq j) e_a - fderiv ℝ p θ e_a‖ := by
        have : (fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y =
            (fderiv ℝ p (θ_seq j) e_a - fderiv ℝ p θ e_a) y := rfl
        rw [this, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm _ _
      have hfd_le : |(fderiv ℝ p θ e_a) y| ≤ M₀ := by
        have : |(fderiv ℝ p θ e_a) y| ≤ ‖fderiv ℝ p θ e_a‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _
        dsimp [M₀]; linarith
      have halg : (fderiv ℝ p (θ_seq j) e_a) y / p (θ_seq j) y -
          (fderiv ℝ p θ e_a) y / p θ y =
          ((fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y) / p (θ_seq j) y -
          (fderiv ℝ p θ e_a) y * (p (θ_seq j) y - p θ y) / (p (θ_seq j) y * p θ y) := by
        field_simp [hpyj_pos.ne', hpy_pos.ne']
        ring
      rw [halg]
      have ht1 : |((fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y) / p (θ_seq j) y| ≤
          ε / 4 := by
        rw [abs_div, abs_of_pos hpyj_pos]
        have hnum : |(fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y| ≤ ε * m₀ / 8 :=
          hdiff_fd.trans (hfd.le.trans (min_le_right _ _))
        calc
          |(fderiv ℝ p (θ_seq j) e_a) y - (fderiv ℝ p θ e_a) y| / p (θ_seq j) y
              ≤ (ε * m₀ / 8) / (m₀ / 2) := by
                exact div_le_div₀ (by positivity) hnum (half_pos hm₀_pos) hpyj_ge
          _ = ε / 4 := by field_simp [hm₀_pos.ne']; ring
      have ht2 : |(fderiv ℝ p θ e_a) y * (p (θ_seq j) y - p θ y) / (p (θ_seq j) y * p θ y)| ≤
          ε / 4 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hpyj_pos hpy_pos)]
        have hnum : |(fderiv ℝ p θ e_a) y| * |p (θ_seq j) y - p θ y| ≤
            M₀ * (ε * m₀ ^ 2 / (8 * M₀)) :=
          mul_le_mul hfd_le (hdiff_p.trans (hp2.le.trans (min_le_left _ _)))
            (abs_nonneg _) hM₀_pos.le
        have hden : m₀ ^ 2 / 2 ≤ p (θ_seq j) y * p θ y := by
          have := mul_le_mul hpyj_ge hpy_ge hm₀_pos.le hpyj_pos.le
          linarith
        calc
          |(fderiv ℝ p θ e_a) y| * |p (θ_seq j) y - p θ y| / (p (θ_seq j) y * p θ y)
              ≤ (M₀ * (ε * m₀ ^ 2 / (8 * M₀))) / (m₀ ^ 2 / 2) := by
                exact div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = ε / 4 := by field_simp [hm₀_pos.ne', hM₀_pos.ne']; ring
      calc
        |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add ht1 ht2
        _ = ε / 2 := by ring
    have hsup_nn : 0 ≤ sSup ((fun y : closure Y ↦
        |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ) :=
      le_csSup_of_le ⟨ε / 2, by rintro _ ⟨y, _, rfl⟩; exact hpt y⟩
        ⟨y₀, Set.mem_univ _, rfl⟩ (abs_nonneg _)
    have hsup_le : sSup ((fun y : closure Y ↦
        |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ) ≤ ε / 2 :=
      csSup_le (hne.image _) (by rintro _ ⟨y, _, rfl⟩; exact hpt y)
    rw [abs_of_nonneg hsup_nn]
    linarith
  · have hemp : (Set.univ : Set (closure Y)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun y _ ↦ hY ⟨y.1, y.2⟩
    simp [hemp]

private lemma cellReconstructionOfSeeds_ae_eq {d N : ℕ} (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (w u : Fin N → ℝ) :
    (cellReconstructionOfSeeds S z w u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
      fun x ↦ ∑ i : Fin N, (laguerreCellOfSeeds S.Ω z w i).indicator (fun _ ↦ u i) x := by
  let f : Fin N → Lp ℝ 2 S.μ := fun i ↦
    indicatorConstLp 2
      (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w i).measurableSet
      (measure_ne_top S.μ _) (u i)
  have hsum : ∀ s : Finset (Fin N),
      ∀ᵐ x ∂S.μ, (∑ i ∈ s, f i : Lp ℝ 2 S.μ) x =
        ∑ i ∈ s, (laguerreCellOfSeeds S.Ω z w i).indicator (fun _ ↦ u i) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 S.μ] with x _
      simp
    | @insert a s has ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i),
        indicatorConstLp_coeFn (p := 2)
          (hs := (isClosed_laguerreCellOfSeeds S.isCompact_Ω.isClosed z w a).measurableSet)
          (hμs := measure_ne_top S.μ _) (c := u a),
        ih] with x hadd ha hs
      rw [Finset.sum_insert has, hadd, Pi.add_apply, Finset.sum_insert has]
      exact congrArg₂ (· + ·) ha hs
  exact hsum Finset.univ

/-- Uniform error bound `sup_i |b_{k_j, θ_j, a}^i - s_{θ, a}(z_{k_j}^i)| → 0`. -/
private lemma tendsto_discreteDatum_err {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (P : TargetPartitionSeq d Y)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ))
    (a : Fin r) :
    let b_seq : ∀ j, Fin (P.n (k_seq j)) → ℝ := fun j i ↦
      fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        partitionMass P p (k_seq j) (θ_seq j) i
    Tendsto
      (fun j ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (P.n (k_seq j)) ↦ |b_seq j i - scoreMap p θ a (P.z (k_seq j) i)|))
      atTop (𝓝 0) := by
  intro b_seq
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  have hscore_cont : Continuous (fun y : closure Y ↦ scoreMap p θ a y.1) := by
    have heq : (fun y : closure Y ↦ scoreMap p θ a y.1) =
        fun y : closure Y ↦ (fderiv ℝ p θ (EuclideanSpace.single a 1)) y / p θ y := by
      ext y; simp only [scoreMap, y.2, ↓reduceDIte]
    rw [heq]
    exact (fderiv ℝ p θ (EuclideanSpace.single a 1)).continuous.div (p θ).continuous
      fun y ↦ (hp_pos θ hθ y).ne'
  have hscore_uc : UniformContinuous (fun y : closure Y ↦ scoreMap p θ a y.1) :=
    CompactSpace.uniformContinuous_of_continuous hscore_cont
  have hscore_unif := tendsto_scoreMap_uniform hD p hp_diff hp_pos hθ hθ_lim a
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuous_iff] at hscore_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hscore_uc (ε / 2) (half_pos hε)
  have hdiam_ev : ∀ᶠ j in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.diam (P.P (k_seq j) i)) < δ :=
    (P.diam_tendsto.comp hk_top).eventually (isOpen_Iio.mem_nhds hδ_pos)
  have hsc_ev : ∀ᶠ j in atTop,
      sSup ((fun y : closure Y ↦ |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ)
        < ε / 2 := by
    have h := hscore_unif.eventually (isOpen_Iio.mem_nhds (half_pos hε))
    exact h.mono fun j hj ↦ by simpa only [Finset.sup'_const] using hj
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hdiam_ev.and hsc_ev)
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hdiam_j, hsc_j⟩ := hJ j hj
  rw [Real.dist_eq, sub_zero]
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (P.n (k_seq j)) ↦ |b_seq j i - scoreMap p θ a (P.z (k_seq j) i)|) := by
    obtain ⟨i₀, hi₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (P.n (k_seq j)))).Nonempty)
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |b_seq j i - scoreMap p θ a (P.z (k_seq j) i)|) hi₀)
  rw [abs_of_nonneg hsup_nn, Finset.sup'_lt_iff]
  intro i _
  have hm_pos_i : 0 < partitionMass P p (k_seq j) (θ_seq j) i :=
    partitionMass_pos P p (hp_pos (θ_seq j) (hθ_mem j)) (k_seq j) i
  have hfd_i : fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i =
      ∫ y in P.P (k_seq j) i,
        densityOn Y (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) y ∂volume :=
    fderiv_partitionMass_apply hD P p hp_diff (k_seq j) (hθ_mem j) (EuclideanSpace.single a 1) i
  have hdiff_eq : b_seq j i - scoreMap p θ a (P.z (k_seq j) i) =
      (∫ y in P.P (k_seq j) i,
        (scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
          densityOn Y (p (θ_seq j)) y ∂volume) /
        partitionMass P p (k_seq j) (θ_seq j) i := by
    dsimp [b_seq]
    rw [hfd_i]
    have hsub_div :
        (∫ y in P.P (k_seq j) i,
            densityOn Y (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) y ∂volume) /
          partitionMass P p (k_seq j) (θ_seq j) i -
        scoreMap p θ a (P.z (k_seq j) i) =
        ((∫ y in P.P (k_seq j) i,
            densityOn Y (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) y ∂volume) -
          scoreMap p θ a (P.z (k_seq j) i) * partitionMass P p (k_seq j) (θ_seq j) i) /
          partitionMass P p (k_seq j) (θ_seq j) i := by
      rw [sub_div, mul_div_cancel_right₀ _ hm_pos_i.ne']
    rw [hsub_div]
    congr 1
    rw [partitionMass, ← integral_const_mul,
      ← integral_sub (integrable_densityOn P.measurableSet_Y _).integrableOn
        ((integrable_densityOn P.measurableSet_Y _).integrableOn.const_mul _)]
    refine setIntegral_congr_ae (P.measurableSet_P (k_seq j) i) (ae_of_all _ fun y hy ↦ ?_)
    have hyY : y ∈ Y := P.subset_Y (k_seq j) i hy
    have hyC : y ∈ closure Y := subset_closure hyY
    have hpy_ne : (p (θ_seq j)) ⟨y, hyC⟩ ≠ 0 := (hp_pos (θ_seq j) (hθ_mem j) ⟨y, hyC⟩).ne'
    have hsc_y : scoreMap p (θ_seq j) a y =
        (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) ⟨y, hyC⟩ / (p (θ_seq j)) ⟨y, hyC⟩ := by
      simp only [scoreMap, hyC, ↓reduceDIte]
    simp only [densityOn, hyY, ↓reduceDIte]
    rw [hsc_y]
    field_simp [hpy_ne]
  rw [hdiff_eq, abs_div, abs_of_pos hm_pos_i, div_lt_iff₀ hm_pos_i]
  have hsc_j_cont : Continuous (fun z : closure Y ↦
      |scoreMap p (θ_seq j) a z.1 - scoreMap p θ a z.1|) := by
    have h1 : Continuous (fun z : closure Y ↦ scoreMap p (θ_seq j) a z.1) := by
      have heq : (fun z : closure Y ↦ scoreMap p (θ_seq j) a z.1) =
          fun z : closure Y ↦
            (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) z / p (θ_seq j) z := by
        ext z; simp only [scoreMap, z.2, ↓reduceDIte]
      rw [heq]
      exact (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)).continuous.div
        (p (θ_seq j)).continuous fun z ↦ (hp_pos (θ_seq j) (hθ_mem j) z).ne'
    exact (h1.sub hscore_cont).abs
  set S_j : ℝ := sSup ((fun z : closure Y ↦
      |scoreMap p (θ_seq j) a z.1 - scoreMap p θ a z.1|) '' Set.univ)
  have hpt_le : ∀ y ∈ P.P (k_seq j) i,
      |(scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
          densityOn Y (p (θ_seq j)) y| ≤
        (S_j + ε / 2) * densityOn Y (p (θ_seq j)) y := by
    intro y hy
    have hyY : y ∈ Y := P.subset_Y (k_seq j) i hy
    have hyC : y ∈ closure Y := subset_closure hyY
    have hzC : P.z (k_seq j) i ∈ closure Y :=
      subset_closure (P.subset_Y (k_seq j) i (P.z_mem (k_seq j) i))
    have hnn : 0 ≤ densityOn Y (p (θ_seq j)) y := by
      simp only [densityOn, hyY, ↓reduceDIte]
      exact (hp_pos (θ_seq j) (hθ_mem j) ⟨y, hyC⟩).le
    have hdist : dist (⟨y, hyC⟩ : closure Y) ⟨P.z (k_seq j) i, hzC⟩ < δ := by
      have hbdd_P : Bornology.IsBounded (P.P (k_seq j) i) :=
        hcomp.isBounded.subset ((P.subset_Y (k_seq j) i).trans subset_closure)
      exact (Metric.dist_le_diam_of_mem hbdd_P hy (P.z_mem (k_seq j) i)).trans_lt
        (lt_of_le_of_lt (Finset.le_sup' (fun l ↦ Metric.diam (P.P (k_seq j) l))
          (Finset.mem_univ i)) hdiam_j)
    have huc_y : |scoreMap p θ a y - scoreMap p θ a (P.z (k_seq j) i)| < ε / 2 := by
      have := hδ hdist
      rwa [Real.dist_eq] at this
    have hsc_y : |scoreMap p (θ_seq j) a y - scoreMap p θ a y| ≤ S_j :=
      le_csSup (isCompact_univ.image hsc_j_cont).bddAbove ⟨⟨y, hyC⟩, Set.mem_univ _, rfl⟩
    rw [abs_mul, abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_right ?_ hnn
    have htri := abs_sub_le (scoreMap p (θ_seq j) a y) (scoreMap p θ a y)
      (scoreMap p θ a (P.z (k_seq j) i))
    linarith
  have hint_l : IntegrableOn
      (fun y ↦ (scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
        densityOn Y (p (θ_seq j)) y) (P.P (k_seq j) i) volume := by
    have heq_on : Set.EqOn
        (fun y ↦ (scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
          densityOn Y (p (θ_seq j)) y)
        (fun y ↦ densityOn Y (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) y -
          scoreMap p θ a (P.z (k_seq j) i) * densityOn Y (p (θ_seq j)) y)
        (P.P (k_seq j) i) := fun y hy ↦ by
      have hyY : y ∈ Y := P.subset_Y (k_seq j) i hy
      have hyC : y ∈ closure Y := subset_closure hyY
      have hpy_ne : (p (θ_seq j)) ⟨y, hyC⟩ ≠ 0 := (hp_pos (θ_seq j) (hθ_mem j) ⟨y, hyC⟩).ne'
      have hsc_y : scoreMap p (θ_seq j) a y =
          (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) ⟨y, hyC⟩ / (p (θ_seq j)) ⟨y, hyC⟩ := by
        simp only [scoreMap, hyC, ↓reduceDIte]
      simp only [densityOn, hyY, ↓reduceDIte]
      rw [hsc_y]
      field_simp [hpy_ne]
    exact ((integrable_densityOn P.measurableSet_Y _).integrableOn.sub
      ((integrable_densityOn P.measurableSet_Y _).integrableOn.const_mul _)).congr_fun
      heq_on.symm (P.measurableSet_P (k_seq j) i)
  calc
    |∫ y in P.P (k_seq j) i,
        (scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
          densityOn Y (p (θ_seq j)) y ∂volume|
        ≤ ∫ y in P.P (k_seq j) i,
            |(scoreMap p (θ_seq j) a y - scoreMap p θ a (P.z (k_seq j) i)) *
              densityOn Y (p (θ_seq j)) y| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ y in P.P (k_seq j) i, (S_j + ε / 2) * densityOn Y (p (θ_seq j)) y ∂volume :=
          setIntegral_mono_on hint_l.abs
            ((integrable_densityOn P.measurableSet_Y _).integrableOn.const_mul _)
            (P.measurableSet_P (k_seq j) i) hpt_le
    _ = (S_j + ε / 2) * partitionMass P p (k_seq j) (θ_seq j) i := by
          rw [integral_const_mul, partitionMass]
    _ < ε * partitionMass P p (k_seq j) (θ_seq j) i :=
          mul_lt_mul_of_pos_right (by linarith) hm_pos_i

/-- Uniform error bound `sup_i |b_{k_j, θ_j, a}^i - s_{θ, a}(z_{k_j}^i)| → 0` for an arbitrary
fixed-seed target sequence satisfying compact-uniform score convergence
(`sections/setting.tex`, `eq:discrete-score-uniform`). -/
private lemma tendsto_discreteDatum_err_of_unif {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (T : FixedSeedTargetSeq d r Y D)
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ))
    (a : Fin r) :
    let b_seq : ∀ j, Fin (T.n (k_seq j)) → ℝ := fun j i ↦
      fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        T.m (k_seq j) (θ_seq j) i
    Tendsto
      (fun j ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (T.n (k_seq j)) ↦ |b_seq j i - scoreMap p θ a (T.z (k_seq j) i)|))
      atTop (𝓝 0) := by
  intro b_seq
  have hscore_cont : Continuous (fun y : closure Y ↦ scoreMap p θ a y.1) := by
    have heq : (fun y : closure Y ↦ scoreMap p θ a y.1) =
        fun y : closure Y ↦ (fderiv ℝ p θ (EuclideanSpace.single a 1)) y / p θ y := by
      ext y; simp only [scoreMap, y.2, ↓reduceDIte]
    rw [heq]
    exact (fderiv ℝ p θ (EuclideanSpace.single a 1)).continuous.div (p θ).continuous
      fun y ↦ (hp_pos θ hθ y).ne'
  let K : Set (EuclideanSpace ℝ (Fin r)) := insert θ (Set.range θ_seq)
  have hK_comp : IsCompact K := hθ_lim.isCompact_insert_range
  have hK_sub : K ⊆ D := Set.insert_subset hθ (Set.range_subset_iff.mpr hθ_mem)
  have hscore_unif := tendsto_scoreMap_uniform hD p hp_diff hp_pos hθ hθ_lim a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsc_ev : ∀ᶠ j in atTop,
      sSup ((fun y : closure Y ↦ |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ)
        < ε / 2 := by
    have h := hscore_unif.eventually (isOpen_Iio.mem_nhds (half_pos hε))
    exact h.mono fun j hj ↦ by simpa only [Finset.sup'_const] using hj
  have hunif_K := Metric.tendstoUniformlyOn_iff.mp (hScore_unif K hK_comp hK_sub a)
    (ε / 2) (half_pos hε)
  have hpart_ev : ∀ᶠ j in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n (k_seq j)) ↦
        |b_seq j i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)|) < ε / 2 := by
    refine (hk_top.eventually hunif_K).mono fun j hj ↦ ?_
    have h1 := hj (θ_seq j) (Set.mem_insert_of_mem θ (Set.mem_range_self j))
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n (k_seq j)) ↦
        |b_seq j i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)|) := by
      obtain ⟨i₀, hi₀⟩ :=
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin (T.n (k_seq j)))).Nonempty)
      exact (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |b_seq j i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)|) hi₀)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at h1
    exact h1
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hpart_ev.and hsc_ev)
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hpart_j, hsc_j⟩ := hJ j hj
  rw [Real.dist_eq, sub_zero]
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (T.n (k_seq j)) ↦ |b_seq j i - scoreMap p θ a (T.z (k_seq j) i)|) := by
    obtain ⟨i₀, hi₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (T.n (k_seq j)))).Nonempty)
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |b_seq j i - scoreMap p θ a (T.z (k_seq j) i)|) hi₀)
  rw [abs_of_nonneg hsup_nn, Finset.sup'_lt_iff]
  intro i _
  have hsc_j_cont : Continuous (fun z : closure Y ↦
      |scoreMap p (θ_seq j) a z.1 - scoreMap p θ a z.1|) := by
    have h1 : Continuous (fun z : closure Y ↦ scoreMap p (θ_seq j) a z.1) := by
      have heq : (fun z : closure Y ↦ scoreMap p (θ_seq j) a z.1) =
          fun z : closure Y ↦
            (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)) z / p (θ_seq j) z := by
        ext z; simp only [scoreMap, z.2, ↓reduceDIte]
      rw [heq]
      exact (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1)).continuous.div
        (p (θ_seq j)).continuous fun z ↦ (hp_pos (θ_seq j) (hθ_mem j) z).ne'
    exact (h1.sub hscore_cont).abs
  have h1 : |b_seq j i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)| < ε / 2 :=
    lt_of_le_of_lt
      (Finset.le_sup' (fun l ↦ |b_seq j l - scoreMap p (θ_seq j) a (T.z (k_seq j) l)|)
        (Finset.mem_univ i)) hpart_j
  have h2 : |scoreMap p (θ_seq j) a (T.z (k_seq j) i) - scoreMap p θ a (T.z (k_seq j) i)| < ε / 2 :=
    lt_of_le_of_lt
      (le_csSup (isCompact_univ.image hsc_j_cont).bddAbove
        ⟨⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩, Set.mem_univ _, rfl⟩)
      hsc_j
  have htri := abs_sub_le (b_seq j i) (scoreMap p (θ_seq j) a (T.z (k_seq j) i))
    (scoreMap p θ a (T.z (k_seq j) i))
  linarith

/-- Strong `L²(μ)` convergence of discrete forcing `I_{k_j} b_{k_j, θ_j, a} → s_{θ, a} ∘ ∇φ_θ`
(`sections/applications.tex`, Step 1). -/
private lemma tendsto_discreteDatum_Lp {d r : ℕ}
    (src : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin r)} {θ : EuclideanSpace ℝ (Fin r)}
    (hθ : θ ∈ D) (hθ_mem : ∀ j, θ_seq j ∈ D) (hθ_lim : Tendsto θ_seq atTop (𝓝 θ))
    (a : Fin r) :
    let b_seq : ∀ j, Fin (T.n (k_seq j)) → ℝ := fun j i ↦
      fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        T.m (k_seq j) (θ_seq j) i
    Tendsto
      (fun j ↦ cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j))
      atTop (𝓝 (scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ))) := by
  intro b_seq
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
    isProbabilityMeasure_targetMeasure hY_meas
      (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
  have hν_compl : targetMeasure Y (p θ) (closure Y)ᶜ = 0 :=
    targetMeasure_compl_eq_zero (p θ)
  have hscore_cont : Continuous (fun y : closure Y ↦ scoreMap p θ a y.1) := by
    have heq : (fun y : closure Y ↦ scoreMap p θ a y.1) =
        fun y : closure Y ↦ (fderiv ℝ p θ (EuclideanSpace.single a 1)) y / p θ y := by
      ext y; simp only [scoreMap, y.2, ↓reduceDIte]
    rw [heq]
    exact (fderiv ℝ p θ (EuclideanSpace.single a 1)).continuous.div (p θ).continuous
      fun y ↦ (hp_pos θ hθ y).ne'
  have hb_err_tend := tendsto_discreteDatum_err_of_unif hD p hp_diff hp_pos T hScore_unif
    hk_top hθ hθ_mem hθ_lim a
  dsimp only at hb_err_tend
  let φd_mz : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦
    meanZeroPotential src.μ (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)))
  have hunif_φ : TendstoUniformlyOn φd_mz (φ θ) atTop src.Ω :=
    tendstoUniformlyOn_meanZeroDiscretePotential src hY_meas hD p hp_diff hp_pos hp_prob T
      hTarget hScore_unif w hw φ hφ hφ_mean hk_top hθ hθ_mem hθ_lim
  have hconv_φd : ∀ j, ConvexOn ℝ src.Ω (φd_mz j) := fun j ↦ by
    have hraw_conv : ConvexOn ℝ Set.univ
        (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) := by
      refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
      simp only [smul_eq_mul]
      unfold rawDiscretePotential
      rw [Finset.sup'_le_iff]
      intro i _
      have h1 := Finset.le_sup'
        (fun l ↦ ⟪x, T.z (k_seq j) l⟫ - (1 / 2 : ℝ) * ‖T.z (k_seq j) l‖ ^ 2 +
          w (k_seq j) (θ_seq j) l) (Finset.mem_univ i)
      have h2 := Finset.le_sup'
        (fun l ↦ ⟪y, T.z (k_seq j) l⟫ - (1 / 2 : ℝ) * ‖T.z (k_seq j) l‖ ^ 2 +
          w (k_seq j) (θ_seq j) l) (Finset.mem_univ i)
      have hlin : ⟪t₁ • x + t₂ • y, T.z (k_seq j) i⟫ -
          (1 / 2 : ℝ) * ‖T.z (k_seq j) i‖ ^ 2 + w (k_seq j) (θ_seq j) i =
          t₁ * (⟪x, T.z (k_seq j) i⟫ - (1 / 2 : ℝ) * ‖T.z (k_seq j) i‖ ^ 2 +
            w (k_seq j) (θ_seq j) i) +
          t₂ * (⟪y, T.z (k_seq j) i⟫ - (1 / 2 : ℝ) * ‖T.z (k_seq j) i‖ ^ 2 +
            w (k_seq j) (θ_seq j) i) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hct : (t₁ + t₂) * (-(1 / 2 : ℝ) * ‖T.z (k_seq j) i‖ ^ 2 + w (k_seq j) (θ_seq j) i) =
            -(1 / 2 : ℝ) * ‖T.z (k_seq j) i‖ ^ 2 + w (k_seq j) (θ_seq j) i := by
          rw [hsum, one_mul]
        linarith
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂)
    exact (hraw_conv.sub (concaveOn_const _ convex_univ)).subset (subset_univ _) src.convex_Ω
  have hae_int : ∀ᵐ x ∂src.μ, x ∈ interior src.Ω := by
    have hfront_μ : src.μ (frontier src.Ω) = 0 := by
      have hres : volume.restrict src.Ω (frontier src.Ω) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans src.volume_frontier_eq_zero.le)
      have hle := Measure.le_iff'.mp src.μ_le_rhoMax_mul_volume (frontier src.Ω)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hres, mul_zero, nonpos_iff_eq_zero] at hle
      exact hle
    have hcompl_μ : src.μ src.Ωᶜ = 0 := src.μ_compl_Ω
    have hsub : (interior src.Ω)ᶜ ⊆ src.Ωᶜ ∪ frontier src.Ω := by
      intro x hx
      by_cases hxΩ : x ∈ src.Ω
      · exact Or.inr ⟨subset_closure hxΩ, hx⟩
      · exact Or.inl hxΩ
    rw [ae_iff]
    exact measure_mono_null hsub (measure_union_null hcompl_μ hfront_μ)
  have hdiff_φ_ae : ∀ᵐ x ∂src.μ, DifferentiableAt ℝ (φ θ) x := by
    obtain ⟨w_c, ⟨hw_c, _⟩, hφ_eq⟩ := hφ θ hθ
    have hYne : (closure Y).Nonempty := nonempty_of_isProbabilityMeasure_compl_eq_zero hν_compl
    obtain ⟨L, hL⟩ := brenierFromKantorovich_lipschitzWith hcomp hYne hw_c
    have hφ_lip : LipschitzWith L (φ θ) := by
      have : φ θ = brenierFromKantorovich (closure Y) w_c := funext hφ_eq
      rwa [this]
    have hvol : ∀ᵐ x ∂volume, DifferentiableAt ℝ (φ θ) x := hφ_lip.ae_differentiableAt
    have hres : ∀ᵐ x ∂volume.restrict src.Ω, DifferentiableAt ℝ (φ θ) x :=
      ae_restrict_of_ae hvol
    exact src.ae_μ_iff_ae_volume_Ω.mpr hres
  have hdiff_φd_ae : ∀ᵐ x ∂src.μ, ∀ j, DifferentiableAt ℝ (φd_mz j) x := by
    rw [ae_all_iff]
    intro j
    have hlip := rawDiscretePotential_lipschitzWith (T.z (k_seq j)) (w (k_seq j) (θ_seq j))
    have hvol : ∀ᵐ x ∂volume,
        DifferentiableAt ℝ (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) x :=
      hlip.ae_differentiableAt
    have hres : ∀ᵐ x ∂volume.restrict src.Ω,
        DifferentiableAt ℝ (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) x :=
      ae_restrict_of_ae hvol
    filter_upwards [src.ae_μ_iff_ae_volume_Ω.mpr hres] with x hx
    exact hx.sub (differentiableAt_const _)
  have hae_cell : ∀ᵐ x ∂src.μ, ∀ j, ∃ i : Fin (T.n (k_seq j)),
      x ∈ laguerreCellOfSeeds src.Ω (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) i ∧
      (∀ l : Fin (T.n (k_seq j)), l ≠ i →
        x ∉ laguerreCellOfSeeds src.Ω (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) l) ∧
      gradient (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) x =
        T.z (k_seq j) i := by
    rw [ae_all_iff]
    intro j
    exact ae_gradient_rawDiscretePotential_eq_seed src (T.z (k_seq j)) (T.z_inj (k_seq j))
      (T.m (k_seq j) (θ_seq j))
      (T.m_pos (k_seq j) (θ_seq j) (hθ_mem j))
      (T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
      (w (k_seq j) (θ_seq j))
  have hae_rec : ∀ j,
      (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ]
      fun x ↦ ∑ i : Fin (T.n (k_seq j)),
        (laguerreCellOfSeeds src.Ω (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) i).indicator
          (fun _ ↦ b_seq j i) x :=
    fun j ↦ cellReconstructionOfSeeds_ae_eq src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j)
  have hae_rec_all : ∀ᵐ x ∂src.μ, ∀ j,
      (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i : Fin (T.n (k_seq j)),
        (laguerreCellOfSeeds src.Ω (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) i).indicator
          (fun _ ↦ b_seq j i) x :=
    ae_all_iff.mpr hae_rec
  have hae_rhs : (scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] fun x ↦ scoreMap p θ a (gradient (φ θ) x) :=
    (memLp_scorePullback src p θ (hp_pos θ hθ) a (φ θ)).coeFn_toLp
  -- Bound for DCT: eventual uniform bound on b_seq
  obtain ⟨Cs, hCs⟩ := isCompact_univ.exists_bound_of_continuousOn hscore_cont.continuousOn
  have hscore_bdd : ∀ y ∈ closure Y, |scoreMap p θ a y| ≤ max Cs 0 := fun y hy ↦ by
    have := hCs ⟨y, hy⟩ (Set.mem_univ _)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left Cs 0)
  have hb_ev_bdd : ∀ᶠ j in atTop, ∀ i : Fin (T.n (k_seq j)),
      |b_seq j i| ≤ max Cs 0 + 1 := by
    have h1 := hb_err_tend.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    refine h1.mono fun j hj i ↦ ?_
    have hi_lt : |b_seq j i - scoreMap p θ a (T.z (k_seq j) i)| < 1 :=
      lt_of_le_of_lt
        (Finset.le_sup' (fun l ↦ |b_seq j l - scoreMap p θ a (T.z (k_seq j) l)|)
          (Finset.mem_univ i)) hj
    have hz_bdd := hscore_bdd (T.z (k_seq j) i) (T.z_mem (k_seq j) i)
    have htri := abs_add_le (b_seq j i - scoreMap p θ a (T.z (k_seq j) i))
      (scoreMap p θ a (T.z (k_seq j) i))
    have heq : b_seq j i = (b_seq j i - scoreMap p θ a (T.z (k_seq j) i)) +
        scoreMap p θ a (T.z (k_seq j) i) := by ring
    rw [heq]
    linarith
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hb_ev_bdd
  -- Pointwise a.e. convergence of the Lp difference to 0
  have hae_tend : ∀ᵐ x ∂src.μ,
      Tendsto (fun j ↦
        ((cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) -
          scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x) ^ 2)
        atTop (𝓝 0) := by
    have hae_sub_all : ∀ᵐ x ∂src.μ, ∀ j,
        (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) -
          scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x =
        (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) :
          Lp ℝ 2 src.μ) x -
        (scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x :=
      ae_all_iff.mpr fun j ↦ Lp.coeFn_sub _ _
    filter_upwards [hae_int, hdiff_φ_ae, hdiff_φd_ae, hae_cell, hae_rec_all, hae_rhs, hae_sub_all]
      with x hx_int hdx hdx_d hcell hrec hrhs hsub
    have hgrad_tend : Tendsto (fun j ↦ gradient (φd_mz j) x) atTop (𝓝 (gradient (φ θ) x)) :=
      tendsto_gradient_of_convexOn_tendstoUniformlyOn hconv_φd hunif_φ hx_int hdx hdx_d
    have hgrad_eq : ∀ j, gradient (φd_mz j) x =
        gradient (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))) x := fun j ↦ by
      have : φd_mz j = fun y ↦ rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) y +
          (-(∫ z, rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) z ∂src.μ)) := by
        ext y; unfold φd_mz meanZeroPotential; ring
      rw [this, gradient_add_const_eq]
    have hgrad_mem_cl : ∀ j, gradient (φd_mz j) x ∈ closure Y := fun j ↦ by
      obtain ⟨i, _, _, hgi⟩ := hcell j
      rw [hgrad_eq j, hgi]
      exact T.z_mem (k_seq j) i
    have hgrad_φ_mem : gradient (φ θ) x ∈ closure Y :=
      isClosed_closure.mem_of_tendsto hgrad_tend (Eventually.of_forall hgrad_mem_cl)
    have hscore_tend : Tendsto (fun j ↦ scoreMap p θ a (gradient (φd_mz j) x))
        atTop (𝓝 (scoreMap p θ a (gradient (φ θ) x))) := by
      let seqSub : ℕ → closure Y := fun j ↦ ⟨gradient (φd_mz j) x, hgrad_mem_cl j⟩
      have hseq_tend : Tendsto seqSub atTop (𝓝 ⟨gradient (φ θ) x, hgrad_φ_mem⟩) :=
        tendsto_subtype_rng.mpr hgrad_tend
      exact (hscore_cont.tendsto ⟨gradient (φ θ) x, hgrad_φ_mem⟩).comp hseq_tend
    have hdiff_tend : Tendsto (fun j ↦
        (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) :
          Lp ℝ 2 src.μ) x - scoreMap p θ a (gradient (φd_mz j) x))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb_err_tend
      refine Eventually.of_forall fun j ↦ ?_
      obtain ⟨i, hxi, huniq, hgi⟩ := hcell j
      rw [hrec j, hgrad_eq j, hgi, Real.norm_eq_abs]
      have hsum_i : ∑ l : Fin (T.n (k_seq j)),
          (laguerreCellOfSeeds src.Ω (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) l).indicator
            (fun _ ↦ b_seq j l) x = b_seq j i := by
        rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hxi _
        · intro l _ hli; exact Set.indicator_of_notMem (huniq l hli) _
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum_i]
      exact Finset.le_sup' (fun l ↦ |b_seq j l - scoreMap p θ a (T.z (k_seq j) l)|)
        (Finset.mem_univ i)
    have htot : Tendsto (fun j ↦
        (cellReconstructionOfSeeds src (T.z (k_seq j)) (w (k_seq j) (θ_seq j)) (b_seq j) -
          scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x)
        atTop (𝓝 0) := by
      have hadd := hdiff_tend.add
        (hscore_tend.sub (tendsto_const_nhds (x := scoreMap p θ a (gradient (φ θ) x))))
      simp only [add_zero, sub_self] at hadd
      refine hadd.congr fun j ↦ ?_
      rw [hsub j, hrhs]
      ring
    simpa only [sq, mul_zero] using htot.pow 2
  -- Apply DCT to the tail j ↦ j + J₀
  have hsq_tend : Tendsto (fun j ↦
      ‖cellReconstructionOfSeeds src (T.z (k_seq (j + J₀)))
          (w (k_seq (j + J₀)) (θ_seq (j + J₀))) (b_seq (j + J₀)) -
        scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)‖ ^ 2) atTop (𝓝 0) := by
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
      ((cellReconstructionOfSeeds src (T.z (k_seq (j + J₀)))
          (w (k_seq (j + J₀)) (θ_seq (j + J₀))) (b_seq (j + J₀)) -
        scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x) ^ 2
    have heq_norm : ∀ j,
        ‖cellReconstructionOfSeeds src (T.z (k_seq (j + J₀)))
            (w (k_seq (j + J₀)) (θ_seq (j + J₀))) (b_seq (j + J₀)) -
          scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)‖ ^ 2 = ∫ x, F j x ∂src.μ := fun j ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [F, sq]
    simp_rw [heq_norm]
    have hbound : ∀ j, ∀ᵐ x ∂src.μ, ‖F j x‖ ≤ (2 * max Cs 0 + 1) ^ 2 := by
      intro j
      filter_upwards [hae_cell, hae_rec (j + J₀), hae_rhs,
        Lp.coeFn_sub
          (cellReconstructionOfSeeds src (T.z (k_seq (j + J₀)))
            (w (k_seq (j + J₀)) (θ_seq (j + J₀))) (b_seq (j + J₀)))
          (scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ))] with x hcell hrec hrhs hsub
      obtain ⟨i, hxi, huniq, _⟩ := hcell (j + J₀)
      have hsum_i : ∑ l : Fin (T.n (k_seq (j + J₀))),
          (laguerreCellOfSeeds src.Ω (T.z (k_seq (j + J₀)))
            (w (k_seq (j + J₀)) (θ_seq (j + J₀))) l).indicator
            (fun _ ↦ b_seq (j + J₀) l) x = b_seq (j + J₀) i := by
        rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hxi _
        · intro l _ hli; exact Set.indicator_of_notMem (huniq l hli) _
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hb_le : |b_seq (j + J₀) i| ≤ max Cs 0 + 1 := hJ₀ (j + J₀) (Nat.le_add_left J₀ j) i
      have hs_le : |scoreMap p θ a (gradient (φ θ) x)| ≤ max Cs 0 := by
        by_cases hm : gradient (φ θ) x ∈ closure Y
        · exact hscore_bdd _ hm
        · simp [scoreMap, hm]
      change |((cellReconstructionOfSeeds src (T.z (k_seq (j + J₀)))
          (w (k_seq (j + J₀)) (θ_seq (j + J₀))) (b_seq (j + J₀)) -
        scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ) : Lp ℝ 2 src.μ) x) ^ 2| ≤ _
      rw [hsub, Pi.sub_apply, hrec, hsum_i, hrhs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc
        |b_seq (j + J₀) i - scoreMap p θ a (gradient (φ θ) x)|
            ≤ |b_seq (j + J₀) i| + |scoreMap p θ a (gradient (φ θ) x)| := abs_sub _ _
        _ ≤ (max Cs 0 + 1) + max Cs 0 := add_le_add hb_le hs_le
        _ = 2 * max Cs 0 + 1 := by ring
    have hdct := tendsto_integral_of_dominated_convergence (F := F)
      (fun _ ↦ (2 * max Cs 0 + 1) ^ 2)
      (fun j ↦ (Lp.aestronglyMeasurable _).pow 2)
      (integrable_const _) hbound
      (hae_tend.mono fun x hx ↦ hx.comp (tendsto_add_atTop_nat J₀))
    simpa only [integral_zero] using hdct
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat J₀]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end RockafellarAndDatumConvergence

/-! ## Section 5: Continuous Partial Derivatives to `ContDiffOn ℝ 1` -/

section ContinuousPartialDerivsToC1

private lemma fin_sum_sub_telescope {r : ℕ} {E : Type*} [AddCommGroup E]
    (f : Fin (r + 1) → E) :
    ∑ a : Fin r, (f a.succ - f a.castSucc) = f (Fin.last r) - f 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin r, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
    rw [ih (fun k : Fin (r + 1) ↦ f k.castSucc)]
    have h2 : (Fin.last r).succ = Fin.last (r + 1) := rfl
    have h3 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
    rw [h2, h3]
    abel

/-- If `F : ℝ^r → E` satisfies the fundamental theorem of calculus along every coordinate axis
segment in an open set `D` with continuous partial derivatives `u · a`, then `F ∈ C¹(D)` with
`fderiv ℝ F θ e_a = u θ a`. -/
private lemma contDiffOn_one_of_integral_partials {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {F : EuclideanSpace ℝ (Fin r) → E}
    {u : EuclideanSpace ℝ (Fin r) → Fin r → E}
    (hu_cont : ∀ a : Fin r, ContinuousOn (fun θ ↦ u θ a) D)
    (hint : ∀ θ ∈ D, ∀ a : Fin r, ∀ h : ℝ,
      (∀ t ∈ Set.uIcc (0 : ℝ) h, θ + t • EuclideanSpace.single a 1 ∈ D) →
      F (θ + h • EuclideanSpace.single a 1) - F θ =
        ∫ t in (0 : ℝ)..h, u (θ + t • EuclideanSpace.single a 1) a) :
    ContDiffOn ℝ 1 F D ∧
    ∀ θ ∈ D, ∀ a : Fin r, fderiv ℝ F θ (EuclideanSpace.single a 1) = u θ a := by
  let L : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] E := fun θ ↦
    ∑ a : Fin r, (innerSL ℝ (EuclideanSpace.single a 1)).smulRight (u θ a)
  have hL_apply : ∀ θ v, L θ v = ∑ a : Fin r, v a • u θ a := fun θ v ↦ by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  have hL_single : ∀ θ (a : Fin r), L θ (EuclideanSpace.single a 1) = u θ a := fun θ a ↦ by
    rw [hL_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hhasFDeriv : ∀ θ ∈ D, HasFDerivAt F (L θ) θ := by
    intro θ hθ
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hθ)
    have hcont_at : ∀ a : Fin r, ContinuousAt (fun θ' ↦ u θ' a) θ :=
      fun a ↦ (hu_cont a).continuousAt (hD.mem_nhds hθ)
    have hδ_each : ∀ a : Fin r, ∃ δ > 0, ∀ θ', dist θ' θ < δ →
        ‖u θ' a - u θ a‖ ≤ c / (r + 1 : ℝ) := fun a ↦ by
      obtain ⟨δ, hδp, hδ⟩ :=
        Metric.continuousAt_iff.mp (hcont_at a) (c / (r + 1 : ℝ)) (by positivity)
      exact ⟨δ, hδp, fun θ' hθ' ↦ by rw [← dist_eq_norm]; exact (hδ hθ').le⟩
    choose δ_a hδ_a_pos hδ_a using hδ_each
    let δ : ℝ := min δ₀ (Finset.univ.inf' (Finset.univ_nonempty (α := Fin (r + 1)))
      fun i ↦ if hi : i.val < r then δ_a ⟨i.val, hi⟩ else δ₀)
    have hδ_pos : 0 < δ := by
      refine lt_min hδ₀_pos ?_
      rw [Finset.lt_inf'_iff]
      intro i _
      split_ifs with hi
      · exact hδ_a_pos ⟨i.val, hi⟩
      · exact hδ₀_pos
    have hδ_le₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_a : ∀ a : Fin r, δ ≤ δ_a a := fun a ↦ by
      refine (min_le_right _ _).trans ?_
      have hmem : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (r + 1)) ∈ Finset.univ :=
        Finset.mem_univ _
      have hle := Finset.inf'_le
        (fun i : Fin (r + 1) ↦ if hi : i.val < r then δ_a ⟨i.val, hi⟩ else δ₀) hmem
      simpa only [a.isLt, ↓reduceDIte] using hle
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin r)) hδ_pos] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    let p : Fin (r + 1) → EuclideanSpace ℝ (Fin r) := fun k ↦
      θ + ∑ i : Fin r,
        if i.val < k.val then v i • EuclideanSpace.single i (1 : ℝ) else 0
    have hp0 : p 0 = θ := by simp [p]
    have hpr : p (Fin.last r) = θ + v := by
      dsimp [p]
      congr 1
      ext j
      simp only [Fin.isLt, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hp_step : ∀ a : Fin r,
        p a.succ = p a.castSucc + v a • EuclideanSpace.single a (1 : ℝ) := fun a ↦ by
      dsimp [p]
      rw [add_assoc]
      congr 1
      ext j
      simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hja : j = a
      · subst hja
        rw [Finset.sum_eq_single j, Finset.sum_eq_zero]
        · simp
        · intro b _
          split_ifs with hlt
          · have hbj : b ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
            simp [hbj.symm]
          · rfl
        · intro b _ hbj
          split_ifs
          · simp [hbj.symm]
          · rfl
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · simp only [hja, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hba : b = a
        · subst hba
          simp [hja]
        · have hiff : b.val < a.val + 1 ↔ b.val < a.val := by
            have hne : b.val ≠ a.val := fun h ↦ hba (Fin.ext h)
            omega
          simp only [hiff]
    have hdist_seg : ∀ (a : Fin r) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) (v a) →
        dist (p a.castSucc + t • EuclideanSpace.single a (1 : ℝ)) θ ≤ ‖v‖ := by
      intro a t ht
      rw [dist_eq_norm]
      have hdiff : p a.castSucc + t • EuclideanSpace.single a (1 : ℝ) - θ =
          (∑ i : Fin r,
            if i.val < a.val then v i • EuclideanSpace.single i (1 : ℝ)
            else (0 : EuclideanSpace ℝ (Fin r))) +
          t • EuclideanSpace.single a (1 : ℝ) := by
        dsimp [p]; abel
      rw [hdiff]
      have hsq_le :
          ‖(∑ i : Fin r,
              if i.val < a.val then v i • EuclideanSpace.single i (1 : ℝ)
              else (0 : EuclideanSpace ℝ (Fin r))) +
            t • EuclideanSpace.single a (1 : ℝ)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
          mul_zero]
        by_cases hja : j = a
        · subst hja
          rw [Finset.sum_eq_zero, zero_add]
          · simp only [↓reduceIte]
            have ht_abs : |t| ≤ |v j| := by
              rcases le_total 0 (v j) with hnn | hnp
              · rw [Set.uIcc_of_le hnn] at ht
                rw [abs_of_nonneg ht.1, abs_of_nonneg hnn]
                exact ht.2
              · rw [Set.uIcc_of_ge hnp] at ht
                rw [abs_of_nonpos ht.2, abs_of_nonpos hnp]
                linarith [ht.1]
            rw [← sq_abs t, ← sq_abs (v j)]
            exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          · intro b _
            split_ifs with hlt
            · have hbj : b ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
              simp [hbj.symm]
            · rfl
        · simp only [hja, ↓reduceIte, add_zero]
          by_cases hjlt : j.val < a.val
          · rw [Finset.sum_eq_single j]
            · simp [hjlt]
            · intro b _ hbj
              split_ifs
              · simp [hbj.symm]
              · rfl
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · rw [Finset.sum_eq_zero]
            · simp [sq_nonneg]
            · intro b _
              split_ifs with hblt
              · have hbj : b ≠ j := fun h ↦ by subst h; exact hjlt hblt
                simp [hbj.symm]
              · rfl
      have := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have hp_mem : ∀ a : Fin r, p a.castSucc ∈ D := fun a ↦ by
      refine hball₀ ?_
      have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) (v a) := Set.left_mem_uIcc
      have hd := hdist_seg a 0 h0
      rw [zero_smul, add_zero] at hd
      exact (hd.trans_lt hv).trans_le hδ_le₀
    have hseg_mem : ∀ (a : Fin r) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) (v a) →
        p a.castSucc + t • EuclideanSpace.single a 1 ∈ D := fun a t ht ↦
      hball₀ ((hdist_seg a t ht |>.trans_lt hv).trans_le hδ_le₀)
    have htele : F (θ + v) - F θ = ∑ a : Fin r, (F (p a.succ) - F (p a.castSucc)) := by
      rw [fin_sum_sub_telescope (fun k ↦ F (p k)), hpr, hp0]
    rw [htele, hL_apply, ← Finset.sum_sub_distrib]
    calc
      ‖∑ a : Fin r, (F (p a.succ) - F (p a.castSucc) - v a • u θ a)‖
          ≤ ∑ a : Fin r, ‖F (p a.succ) - F (p a.castSucc) - v a • u θ a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin r, (c / (r + 1 : ℝ)) * ‖v‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [hp_step a, hint (p a.castSucc) (hp_mem a) a (v a) (hseg_mem a)]
            have hconst_int : ∫ _t in (0 : ℝ)..(v a), u θ a = v a • u θ a := by
              simp [intervalIntegral.integral_const]
            rw [← hconst_int, ← intervalIntegral.integral_sub]
            · have hnorm_le : ∀ t ∈ Set.uIcc (0 : ℝ) (v a),
                  ‖u (p a.castSucc + t • EuclideanSpace.single a 1) a - u θ a‖ ≤
                    c / (r + 1 : ℝ) := fun t ht ↦
                hδ_a a _ (((hdist_seg a t ht).trans_lt hv).trans_le (hδ_le_a a))
              have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
                (f := fun t ↦ u (p a.castSucc + t • EuclideanSpace.single a 1) a - u θ a)
                (C := c / (r + 1 : ℝ)) (fun t ht ↦ hnorm_le t (Set.uIoc_subset_uIcc ht))
              have hva_le : |v a| ≤ ‖v‖ := by
                rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v a
              calc
                ‖∫ t in (0 : ℝ)..(v a),
                    (u (p a.castSucc + t • EuclideanSpace.single a 1) a - u θ a)‖
                    ≤ (c / (r + 1 : ℝ)) * |v a - 0| := hbound
                _ = (c / (r + 1 : ℝ)) * |v a| := by rw [sub_zero]
                _ ≤ (c / (r + 1 : ℝ)) * ‖v‖ :=
                      mul_le_mul_of_nonneg_left hva_le (by positivity)
            · refine ContinuousOn.intervalIntegrable ?_
              have hc1 : ContinuousOn (fun t : ℝ ↦ p a.castSucc + t • EuclideanSpace.single a 1)
                  (Set.uIcc 0 (v a)) :=
                (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
              exact (hu_cont a).comp hc1 (hseg_mem a)
            · exact intervalIntegrable_const
      _ = (r : ℝ) * ((c / (r + 1 : ℝ)) * ‖v‖) := by simp
      _ ≤ c * ‖v‖ := by
            have hr_le : (r : ℝ) / (r + 1 : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have heq : (r : ℝ) * ((c / (r + 1 : ℝ)) * ‖v‖) =
                ((r : ℝ) / (r + 1 : ℝ)) * (c * ‖v‖) := by ring
            rw [heq]
            exact mul_le_of_le_one_left (mul_nonneg hc.le (norm_nonneg v)) hr_le
  have hL_cont : ContinuousOn L D := by
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin r)) E
      (innerSL ℝ (EuclideanSpace.single a 1))).continuous.comp_continuousOn (hu_cont a))
  have hC1 : ContDiffOn ℝ 1 F D := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderivWithin hD.uniqueDiffOn]
    refine ⟨fun θ hθ ↦ (hhasFDeriv θ hθ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine hL_cont.congr fun θ hθ ↦ ?_
    rw [fderivWithin_of_isOpen hD hθ, (hhasFDeriv θ hθ).fderiv]
  refine ⟨hC1, fun θ hθ a ↦ ?_⟩
  rw [(hhasFDeriv θ hθ).fderiv, hL_single θ a]

end ContinuousPartialDerivsToC1

/-! ## Section 6: Main Theorem (`thm:derivatives`) and Composition with `cor:gaussian-inference` -/

section MainTheorem

/-- Continuous convergence `F (k_j) (θ_j) → G θ` along every `k_j → ∞` and `θ_j → θ` in an open
set `D` implies that `G` is continuous on `D` and `F k → G` uniformly on every compact `K ⊆ D`. -/
private lemma continuousOn_and_tendstoUniformlyOn_of_continuous_convergence {r : ℕ} {E : Type*}
    [PseudoMetricSpace E]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (F : ℕ → EuclideanSpace ℝ (Fin r) → E)
    (G : EuclideanSpace ℝ (Fin r) → E)
    (hcc : ∀ θ ∈ D, ∀ (k_seq : ℕ → ℕ), Tendsto k_seq atTop atTop →
      ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin r)), (∀ j, θ_seq j ∈ D) →
        Tendsto θ_seq atTop (𝓝 θ) →
        Tendsto (fun j ↦ F (k_seq j) (θ_seq j)) atTop (𝓝 (G θ))) :
    ContinuousOn G D ∧
    ∀ K, IsCompact K → K ⊆ D → TendstoUniformlyOn F G atTop K := by
  have hG_cont : ContinuousOn G D := by
    intro θ hθ
    rw [continuousWithinAt_iff_continuousAt (hD.mem_nhds hθ)]
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ θ' : EuclideanSpace ℝ (Fin r),
        dist θ' θ < 1 / ((n : ℝ) + 1) ∧ θ' ∈ D ∧ ε ≤ dist (G θ') (G θ) := by
      intro n
      obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hθ)
      let δ : ℝ := min δ₀ (1 / ((n : ℝ) + 1))
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
      obtain ⟨θ', hdist, hge⟩ := hnot δ hδ_pos
      refine ⟨θ', lt_of_lt_of_le hdist (min_le_right _ _),
        hball₀ (lt_of_lt_of_le hdist (min_le_left _ _)), hge⟩
    choose θ_seq hθ_dist hθ_D hθ_ge using hex
    have hθ_lim : Tendsto θ_seq atTop (𝓝 θ) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < η := by
        rw [div_lt_iff₀ hpos]
        have h1 : 1 / η < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 := (div_lt_iff₀ hη).mp h1
        linarith
      exact (hθ_dist n).trans hlt
    have hex_k : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧
        dist (F k (θ_seq n)) (G (θ_seq n)) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpt := hcc (θ_seq n) (hθ_D n) id tendsto_id (fun _ ↦ θ_seq n)
        (fun _ ↦ hθ_D n) tendsto_const_nhds
      rw [Metric.tendsto_atTop] at hpt
      obtain ⟨K, hK⟩ := hpt (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨max n K, le_max_left n K, hK (max n K) (le_max_right n K)⟩
    choose k_seq hk_ge hk_dist using hex_k
    have hk_top : Tendsto k_seq atTop atTop :=
      tendsto_atTop_mono hk_ge tendsto_id
    have hF_lim : Tendsto (fun n ↦ F (k_seq n) (θ_seq n)) atTop (𝓝 (G θ)) :=
      hcc θ hθ k_seq hk_top θ_seq hθ_D hθ_lim
    rw [Metric.tendsto_atTop] at hF_lim
    obtain ⟨N₁, hN₁⟩ := hF_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    let n : ℕ := max N₁ N₂
    have h1 : dist (F (k_seq n) (θ_seq n)) (G θ) < ε / 2 := hN₁ n (le_max_left N₁ N₂)
    have h2 : dist (F (k_seq n) (θ_seq n)) (G (θ_seq n)) < ε / 2 := by
      refine (hk_dist n).trans ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N₁ N₂)
      have hgt : 2 / ε < (n : ℝ) + 1 := by linarith
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_div_iff₀ hpos two_pos]
      linarith
    have htri := dist_triangle_left (G (θ_seq n)) (G θ) (F (k_seq n) (θ_seq n))
    have hge := hθ_ge n
    linarith
  refine ⟨hG_cont, fun K hK hKD ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ j : ℕ, ∃ k ≥ j, ∃ θ ∈ K, ε ≤ dist (G θ) (F k θ) := by
    intro j
    obtain ⟨k, hkj, θ, hθK, hge⟩ := (Filter.frequently_atTop.mp hfreq) j
    exact ⟨k, hkj, θ, hθK, hge⟩
  choose k_seq hk_ge θ_seq hθ_K hdist_ge using hex
  obtain ⟨θ, hθK, φ_idx, hφ_mono, hθ_sub⟩ := hK.tendsto_subseq hθ_K
  have hk_top : Tendsto (k_seq ∘ φ_idx) atTop atTop :=
    (tendsto_atTop_mono hk_ge tendsto_id).comp hφ_mono.tendsto_atTop
  have hF_lim : Tendsto (fun j ↦ F (k_seq (φ_idx j)) (θ_seq (φ_idx j))) atTop (𝓝 (G θ)) :=
    hcc θ (hKD hθK) (k_seq ∘ φ_idx) hk_top (θ_seq ∘ φ_idx) (fun j ↦ hKD (hθ_K (φ_idx j))) hθ_sub
  have hG_lim : Tendsto (fun j ↦ G (θ_seq (φ_idx j))) atTop (𝓝 (G θ)) :=
    ((hG_cont θ (hKD hθK)).continuousAt (hD.mem_nhds (hKD hθK))).tendsto.comp hθ_sub
  have hdist_lim :
      Tendsto (fun j ↦ dist (G (θ_seq (φ_idx j))) (F (k_seq (φ_idx j)) (θ_seq (φ_idx j))))
        atTop (𝓝 0) := by
    simpa only [dist_self] using hG_lim.dist hF_lim
  have hle : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ hdist_ge (φ_idx j))
  linarith

/-- Pointwise narrow convergence (`H2`) at every `θ ∈ D` together with compact-uniform discrete
score convergence (`eq:discrete-score-uniform`) automatically upgrades to compact-uniform narrow
convergence on every compact `K ⊆ D`. -/
theorem tendstoUniformlyOn_discreteTarget_of_pointwise {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (K : Set (EuclideanSpace ℝ (Fin r))) (hK : IsCompact K) (hKD : K ⊆ D)
    (η : C(closure Y, ℝ)) :
    TendstoUniformlyOn
      (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
      (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) atTop K :=
  (continuousOn_and_tendstoUniformlyOn_of_continuous_convergence hD
    (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
    (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume)
    (fun _ hθ _ hk_top _ _ hθ_lim ↦
      tendsto_discreteTarget_integral_of_pointwise hD p hp_diff hp_pos T hTarget hScore_unif
        hk_top hθ hθ_lim η)).2 K hK hKD

/-- Conservation of total discrete mass `∑_i m_{k,i}(θ) = 1` differentiates to
`∑_i ∂_{θ_a} m_{k,i}(θ) = 0`. -/
private lemma mass_fderiv_sum_eq_zero {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (T : FixedSeedTargetSeq d r Y D)
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D)
    (v : EuclideanSpace ℝ (Fin r)) :
    ∑ i : Fin (T.n k), fderiv ℝ (T.m k) θ v i = 0 := by
  let sumCLM : (Fin (T.n k) → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin (T.n k), ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.n k) ↦ ℝ) i
  have hm_at : DifferentiableAt ℝ (T.m k) θ :=
    ((T.m_contDiff k).differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
  have hcomp : HasFDerivAt (fun θ' ↦ sumCLM (T.m k θ'))
      (sumCLM.comp (fderiv ℝ (T.m k) θ)) θ :=
    sumCLM.hasFDerivAt.comp θ hm_at.hasFDerivAt
  have hev : (fun θ' ↦ sumCLM (T.m k θ')) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hD.mem_nhds hθ] with θ' hθ'
    simp only [sumCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply]
    exact T.m_sum k θ' hθ'
  have h0 : HasFDerivAt (fun θ' ↦ sumCLM (T.m k θ'))
      (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) θ :=
    (hasFDerivAt_const (1 : ℝ) θ).congr_of_eventuallyEq hev
  have heq := hcomp.unique h0
  have hv := congrArg (fun L ↦ L v) heq
  simpa only [sumCLM, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, zero_apply] using hv

/-- **Main Theorem 2 (`thm:derivatives`, `sections/setting.tex`, `sections/applications.tex`):**
Differentiability and locally uniform convergence of transport potentials and averaged observations
for an arbitrary sequence of fixed-seed discrete targets satisfying pointwise narrow convergence
(`H2`) at every `θ ∈ D` and compact-uniform score convergence (`eq:discrete-score-uniform`).

Parameterized by:
- the discrete Poincaré kernel condition `hker` (`lem:poincare`, Phase 2), and
- the regular-transport solution convergence `hMain` (`thm:main` (i), Phase 2) for the
  continuum quadratic forms `Q θ` (`regularQuadraticForm` under `(R)` at `θ`),
so `thm_derivatives` composes directly with `thm_main` from Phase 2, and its second part feeds
directly into `LaguerreLaplacian.gaussian_inference` from Phase 1 with zero type adaptation. -/
theorem thm_derivatives {d r : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ))
    (hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)))
    (hker : ∀ k, ∀ w' : Fin (T.n k) → ℝ,
      (∀ i, 0 < src.μ (laguerreCellOfSeeds src.Ω (T.z k) w' i)) →
      ∀ u : Fin (T.n k) → ℝ,
        graphLaplacianOfSeeds src (T.z k) w' *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c)
    (hMain : ∀ θ (hθ : θ ∈ D),
      ∀ (n_seq : ℕ → ℕ) [∀ j, NeZero (n_seq j)]
        (z_seq : ∀ j, Fin (n_seq j) → EuclideanSpace ℝ (Fin d))
        (_ : ∀ j, Function.Injective (z_seq j))
        (_ : ∀ j i, z_seq j i ∈ closure Y)
        (m_seq : ∀ j, Fin (n_seq j) → ℝ)
        (hm_pos : ∀ j i, 0 < m_seq j i)
        (hm_sum : ∀ j, ∑ i, m_seq j i = 1)
        (w_seq : ∀ j, Fin (n_seq j) → ℝ)
        (_ : ∀ j, cellMassMap src (z_seq j) (w_seq j) = m_seq j),
        letI : ∀ j, IsProbabilityMeasure (discreteTargetMeasure (z_seq j) (m_seq j)) :=
          fun j ↦ isProbabilityMeasure_discreteTargetMeasure (z_seq j)
            (fun i ↦ (hm_pos j i).le) (hm_sum j)
        letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
          isProbabilityMeasure_targetMeasure hY_meas
            (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
        Tendsto (fun j ↦ (discreteTargetMeasure (z_seq j) (m_seq j)).toProbabilityMeasure)
          atTop (𝓝 (targetMeasure Y (p θ)).toProbabilityMeasure) →
        ∀ (b_seq : ∀ j, Fin (n_seq j) → ℝ) (b : Lp ℝ 2 src.μ),
          (∀ j, ∑ i, m_seq j i * b_seq j i = 0) →
          Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (b_seq j))
            atTop (𝓝 b) →
          let L := (Q θ).associatedOperator (hDense θ hθ)
          ∃ u : (Q θ).domain,
            ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
              ∃ hu : (u : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
            (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
              (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
            ∀ (u_seq : ∀ j, Fin (n_seq j) → ℝ),
              (∀ j, (∑ i, m_seq j i * u_seq j i = 0) ∧
                graphLaplacianOfSeeds src (z_seq j) (w_seq j) *ᵥ u_seq j =
                  Matrix.diagonal (m_seq j) *ᵥ b_seq j) →
              Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (u_seq j))
                atTop (𝓝 (u : Lp ℝ 2 src.μ))) :
    (∃ φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ,
      (∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] φ θ) ∧
      ContDiffOn ℝ 1 φLp D ∧
      (∀ θ (hθ : θ ∈ D), ∀ a : Fin r,
        let L := (Q θ).associatedOperator (hDense θ hθ)
        let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
        let dφ := fderiv ℝ φLp θ (EuclideanSpace.single a 1)
        (dφ ∈ (Q θ).domain ∧
          (∫ x, dφ x ∂src.μ = 0) ∧
          ∃ hu : dφ ∈ L.domain, L ⟨dφ, hu⟩ = rhs) ∧
        (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) →
          (u' : Lp ℝ 2 src.μ) = dφ)) ∧
      (∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
        TendstoUniformlyOn
          (fun k θ ↦ fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (T.z k) (w k θ')) θ
            (EuclideanSpace.single a 1))
          (fun θ ↦ fderiv ℝ φLp θ (EuclideanSpace.single a 1)) atTop K)) ∧
    (ContDiffOn ℝ 1 src.ρ src.Ω →
      ∀ {q : ℕ} (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        (∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω) →
        (∀ ℓ, ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
          ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0) →
        ContDiffOn ℝ 1 (obsVec src g φ) D ∧
        (∀ k, ContDiffOn ℝ 1
          (fun θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ) D) ∧
        (∀ K, IsCompact K → K ⊆ D →
          TendstoUniformlyOn
            (fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ)
            (obsVec src g φ) atTop K ∧
          TendstoUniformlyOn
            (fun k θ ↦ fderiv ℝ
              (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (T.z k) (w k θ'')) θ') θ)
            (fderiv ℝ (obsVec src g φ)) atTop K)) := by
  classical
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  -- Step 1: Canonical zero-sum `C¹` weights `w₀ k` from `lem_review_discrete_derivative` and
  -- shift equivalence with `w k`.
  have hex_w₀ : ∀ k : ℕ, ∃ w₀ : EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ,
      (∀ θ ∈ D,
        (cellMassMap src (T.z k) (w₀ θ) = T.m k θ ∧ ∑ i, w₀ θ i = 0) ∧
        ∀ w', cellMassMap src (T.z k) w' = T.m k θ → ∑ i, w' i = 0 → w' = w₀ θ) ∧
      ContDiffOn ℝ 1 w₀ D ∧
      (∀ θ ∈ D,
        HasFDerivAt (cellMassMap src (T.z k))
          (Matrix.toLin' (graphLaplacianOfSeeds src (T.z k) (w₀ θ))).toContinuousLinearMap
          (w₀ θ)) ∧
      ContDiffOn ℝ 1 (fun θ ↦ meanZeroDiscretePotentialLp src (T.z k) (w₀ θ)) D ∧
      (∀ θ ∈ D, ∀ a : Fin r,
        let dw : Fin (T.n k) → ℝ := fderiv ℝ w₀ θ (EuclideanSpace.single a 1)
        let dm : Fin (T.n k) → ℝ := fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1)
        let u : Fin (T.n k) → ℝ := fun i ↦ dw i - ∑ j, T.m k θ j * dw j
        let b : Fin (T.n k) → ℝ := fun i ↦ dm i / T.m k θ i
        ((graphLaplacianOfSeeds src (T.z k) (w₀ θ) *ᵥ u =
              Matrix.diagonal (T.m k θ) *ᵥ b ∧
            ∑ i, T.m k θ i * u i = 0) ∧
          ∀ u', graphLaplacianOfSeeds src (T.z k) (w₀ θ) *ᵥ u' =
              Matrix.diagonal (T.m k θ) *ᵥ b →
            ∑ i, T.m k θ i * u' i = 0 → u' = u) ∧
        fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (T.z k) (w₀ θ')) θ
          (EuclideanSpace.single a 1) =
          cellReconstructionOfSeeds src (T.z k) (w₀ θ) u) :=
    fun k ↦ lem_review_discrete_derivative src (T.z k) (T.z_inj k) hD
      (T.m k) (T.m_contDiff k) (T.m_pos k) (T.m_sum k) (hker k)
  choose w₀ hw₀_uniq hw₀_C1 _ hφd₀_C1 hφd₀_deriv using hex_w₀
  have hw_shift : ∀ k, ∀ θ ∈ D, ∃ c : ℝ, w k θ = fun i ↦ w₀ k θ i + c := by
    intro k θ hθ
    let c : ℝ := (∑ i : Fin (T.n k), w k θ i) / (T.n k : ℝ)
    let w' : Fin (T.n k) → ℝ := fun i ↦ w k θ i + (-c)
    have hmass : cellMassMap src (T.z k) w' = T.m k θ := by
      rw [cellMassMap_add_const, hw k θ hθ]
    have hsum : ∑ i : Fin (T.n k), w' i = 0 := by
      have hn_ne : (T.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (T.n k))
      simp only [w', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
      field_simp [hn_ne]
      ring
    have heq : w' = w₀ k θ := (hw₀_uniq k θ hθ).2 w' hmass hsum
    refine ⟨c, funext fun i ↦ ?_⟩
    have hi := congrFun heq i
    dsimp only [w'] at hi
    linarith
  let φdLp : ℕ → EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ :=
    fun k θ ↦ meanZeroDiscretePotentialLp src (T.z k) (w k θ)
  have hφd_eq : ∀ k, ∀ θ ∈ D, φdLp k θ = meanZeroDiscretePotentialLp src (T.z k) (w₀ k θ) := by
    intro k θ hθ
    obtain ⟨c, hc⟩ := hw_shift k θ hθ
    dsimp only [φdLp]
    rw [hc, meanZeroDiscretePotentialLp_add_const]
  have hφd_C1 : ∀ k, ContDiffOn ℝ 1 (φdLp k) D :=
    fun k ↦ (hφd₀_C1 k).congr (hφd_eq k)
  have hdφd_eq : ∀ k, ∀ θ ∈ D,
      fderiv ℝ (φdLp k) θ =
        fderiv ℝ (fun θ' ↦ meanZeroDiscretePotentialLp src (T.z k) (w₀ k θ')) θ := by
    intro k θ hθ
    have hev : φdLp k =ᶠ[𝓝 θ] fun θ' ↦ meanZeroDiscretePotentialLp src (T.z k) (w₀ k θ') :=
      Filter.mem_of_superset (hD.mem_nhds hθ) (hφd_eq k)
    exact hev.fderiv_eq
  -- Step 2: Canonical `L²(μ)` potential `φLp` and continuous convergence `φdLp → φLp`.
  have hφ_cont : ∀ θ ∈ D, Continuous (φ θ) := fun θ hθ ↦
    let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
      isProbabilityMeasure_targetMeasure hY_meas
        (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
    (hφ θ hθ).continuous hcomp (targetMeasure_compl_eq_zero (p θ))
  let φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 src.μ := fun θ ↦
    if hθ : θ ∈ D then toLpOfContinuousOn src (hφ_cont θ hθ).continuousOn else 0
  have hφLp_rep : ∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] φ θ := fun θ hθ ↦ by
    simp only [φLp, hθ, ↓reduceDIte, toLpOfContinuousOn]
    exact (memLp_of_continuousOn src (hφ_cont θ hθ).continuousOn).coeFn_toLp
  have hφLp_cc : ∀ θ ∈ D, ∀ (k_seq : ℕ → ℕ), Tendsto k_seq atTop atTop →
      ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin r)), (∀ j, θ_seq j ∈ D) →
        Tendsto θ_seq atTop (𝓝 θ) →
        Tendsto (fun j ↦ φdLp (k_seq j) (θ_seq j)) atTop (𝓝 (φLp θ)) := by
    intro θ hθ k_seq hk_top θ_seq hθ_mem hθ_lim
    have hunif := tendstoUniformlyOn_meanZeroDiscretePotential src hY_meas hD p hp_diff hp_pos
      hp_prob T hTarget hScore_unif w hw φ hφ hφ_mean hk_top hθ hθ_mem hθ_lim
    have hcont_seq : ∀ j, ContinuousOn
        (meanZeroPotential src.μ (rawDiscretePotential (T.z (k_seq j)) (w (k_seq j) (θ_seq j))))
        src.Ω :=
      fun j ↦ ((continuous_rawDiscretePotential _ _).sub continuous_const).continuousOn
    have hLp := tendsto_Lp_of_tendstoUniformlyOn src hcont_seq (hφ_cont θ hθ).continuousOn hunif
    simpa only [φLp, hθ, ↓reduceDIte, φdLp, meanZeroDiscretePotentialLp] using hLp
  have ⟨_, hφLp_unif⟩ := continuousOn_and_tendstoUniformlyOn_of_continuous_convergence
    hD φdLp φLp hφLp_cc
  -- Step 3: Discrete forcing mean-zero property + `hMain` gives unique weak solutions `u_sol` and
  -- continuous convergence `∂_{θ_a} φdLp (k_j) (θ_j) → u_sol θ a`.
  have hb_mean : ∀ k, ∀ θ ∈ D, ∀ a : Fin r,
      ∑ i : Fin (T.n k), T.m k θ i *
        (fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i) = 0 := by
    intro k θ hθ a
    have hcancel : ∀ i : Fin (T.n k),
        T.m k θ i * (fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i) =
          fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i :=
      fun i ↦ mul_div_cancel₀ _ (T.m_pos k θ hθ i).ne'
    simp_rw [hcancel]
    exact mass_fderiv_sum_eq_zero hD T k hθ (EuclideanSpace.single a 1)
  have hMain_step : ∀ θ (hθ : θ ∈ D) (a : Fin r) (k_seq : ℕ → ℕ), Tendsto k_seq atTop atTop →
      ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin r)), (∀ j, θ_seq j ∈ D) →
        Tendsto θ_seq atTop (𝓝 θ) →
        let L := (Q θ).associatedOperator (hDense θ hθ)
        let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
        ∃ u : (Q θ).domain,
          ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
            ∃ hu : (u : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u, hu⟩ = rhs) ∧
          (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
            (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) → u' = u) ∧
          Tendsto
            (fun j ↦ fderiv ℝ (φdLp (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1))
            atTop (𝓝 (u : Lp ℝ 2 src.μ)) := by
    intro θ hθ a k_seq hk_top θ_seq hθ_mem hθ_lim
    let b_seq : ∀ j, Fin (T.n (k_seq j)) → ℝ := fun j i ↦
      fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        T.m (k_seq j) (θ_seq j) i
    let u_seq : ∀ j, Fin (T.n (k_seq j)) → ℝ := fun j i ↦
      fderiv ℝ (w₀ (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i -
        ∑ l, T.m (k_seq j) (θ_seq j) l *
          fderiv ℝ (w₀ (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) l
    have hnarrow :=
      tendsto_discreteTargetMeasure_of_pointwise hY_meas hD p hp_diff hp_pos hp_prob T hTarget
        hScore_unif hk_top hθ hθ_mem hθ_lim
    have hdatum :=
      tendsto_discreteDatum_Lp src hY_meas hD p hp_diff hp_pos hp_prob T hTarget hScore_unif
        w₀ (fun k θ' hθ' ↦ (hw₀_uniq k θ' hθ').1.1) φ hφ hφ_mean hk_top hθ hθ_mem hθ_lim a
    obtain ⟨u, hu_sol, hu_uniq, hu_conv⟩ := hMain θ hθ
      (fun j ↦ T.n (k_seq j))
      (fun j ↦ T.z (k_seq j))
      (fun j ↦ T.z_inj (k_seq j))
      (fun j ↦ T.z_mem (k_seq j))
      (fun j ↦ T.m (k_seq j) (θ_seq j))
      (fun j ↦ T.m_pos (k_seq j) (θ_seq j) (hθ_mem j))
      (fun j ↦ T.m_sum (k_seq j) (θ_seq j) (hθ_mem j))
      (fun j ↦ w₀ (k_seq j) (θ_seq j))
      (fun j ↦ (hw₀_uniq (k_seq j) (θ_seq j) (hθ_mem j)).1.1)
      hnarrow b_seq (scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ))
      (fun j ↦ hb_mean (k_seq j) (θ_seq j) (hθ_mem j) a)
      hdatum
    refine ⟨u, hu_sol, hu_uniq, ?_⟩
    have hu_seq_prop : ∀ j,
        (∑ i, T.m (k_seq j) (θ_seq j) i * u_seq j i = 0) ∧
        graphLaplacianOfSeeds src (T.z (k_seq j)) (w₀ (k_seq j) (θ_seq j)) *ᵥ u_seq j =
          Matrix.diagonal (T.m (k_seq j) (θ_seq j)) *ᵥ b_seq j := fun j ↦ by
      have hspec := (hφd₀_deriv (k_seq j) (θ_seq j) (hθ_mem j) a).1.1
      exact ⟨hspec.2, hspec.1⟩
    have hconv := hu_conv u_seq hu_seq_prop
    refine hconv.congr fun j ↦ ?_
    have hfd_eq := (hφd₀_deriv (k_seq j) (θ_seq j) (hθ_mem j) a).2
    rw [hdφd_eq (k_seq j) (θ_seq j) (hθ_mem j), hfd_eq]
  -- Pick canonical `u_sol θ hθ a` using the constant sequence `θ_seq = fun _ ↦ θ`, `k_seq = id`.
  have hex_u : ∀ θ (hθ : θ ∈ D) (a : Fin r),
      let L := (Q θ).associatedOperator (hDense θ hθ)
      let rhs := scorePullbackLp src p θ (hp_pos θ hθ) a (φ θ)
      ∃ u : (Q θ).domain,
        ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
          ∃ hu : (u : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u, hu⟩ = rhs) ∧
        (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
          (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = rhs) → u' = u) := by
    intro θ hθ a
    obtain ⟨u, h1, h2, _⟩ := hMain_step θ hθ a id tendsto_id (fun _ ↦ θ) (fun _ ↦ hθ)
      tendsto_const_nhds
    exact ⟨u, h1, h2⟩
  let uMap : EuclideanSpace ℝ (Fin r) → Fin r → Lp ℝ 2 src.μ := fun θ a ↦
    if hθ : θ ∈ D then ((hex_u θ hθ a).choose : Lp ℝ 2 src.μ) else 0
  have hu_cc : ∀ a : Fin r, ∀ θ ∈ D, ∀ (k_seq : ℕ → ℕ), Tendsto k_seq atTop atTop →
      ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin r)), (∀ j, θ_seq j ∈ D) →
        Tendsto θ_seq atTop (𝓝 θ) →
        Tendsto
          (fun j ↦ fderiv ℝ (φdLp (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1))
          atTop (𝓝 (uMap θ a)) := by
    intro a θ hθ k_seq hk_top θ_seq hθ_mem hθ_lim
    obtain ⟨u, hu_sol, _, hu_conv⟩ := hMain_step θ hθ a k_seq hk_top θ_seq hθ_mem hθ_lim
    have hu_eq : u = (hex_u θ hθ a).choose :=
      (hex_u θ hθ a).choose_spec.2 u hu_sol.1 hu_sol.2
    simp only [uMap, hθ, ↓reduceDIte]
    rwa [← hu_eq]
  have hu_cont_unif : ∀ a : Fin r,
      ContinuousOn (fun θ ↦ uMap θ a) D ∧
      ∀ K, IsCompact K → K ⊆ D →
        TendstoUniformlyOn
          (fun k θ ↦ fderiv ℝ (φdLp k) θ (EuclideanSpace.single a 1))
          (fun θ ↦ uMap θ a) atTop K :=
    fun a ↦ continuousOn_and_tendstoUniformlyOn_of_continuous_convergence hD
      (fun k θ ↦ fderiv ℝ (φdLp k) θ (EuclideanSpace.single a 1))
      (fun θ ↦ uMap θ a) (hu_cc a)
  -- Step 4: Axis FTC at finite `k` passes to the limit, upgrading `φLp` to `C¹(D; L²(μ))`.
  have hFTC : ∀ θ ∈ D, ∀ a : Fin r, ∀ h : ℝ,
      (∀ t ∈ Set.uIcc (0 : ℝ) h, θ + t • EuclideanSpace.single a 1 ∈ D) →
      φLp (θ + h • EuclideanSpace.single a 1) - φLp θ =
        ∫ t in (0 : ℝ)..h, uMap (θ + t • EuclideanSpace.single a 1) a := by
    intro θ hθ a h hseg
    let γ : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ θ + t • EuclideanSpace.single a 1
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single a (1 : ℝ)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single a (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single a (1 : ℝ)) t :=
        (hasDerivAt_id t).smul_const (EuclideanSpace.single a (1 : ℝ))
      rw [one_smul] at h1
      exact h1.const_add θ
    have hK_comp : IsCompact (γ '' Set.uIcc (0 : ℝ) h) := isCompact_uIcc.image hγ_cont
    have hK_sub : γ '' Set.uIcc (0 : ℝ) h ⊆ D := by
      rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
    have hFTC_k : ∀ k : ℕ,
        ∫ t in (0 : ℝ)..h, fderiv ℝ (φdLp k) (γ t) (EuclideanSpace.single a 1) =
          φdLp k (γ h) - φdLp k (γ 0) := by
      intro k
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ φdLp k (γ t)) (fun t ht ↦ ?_) ?_
      · have hdiff_at : DifferentiableAt ℝ (φdLp k) (γ t) :=
          ((hφd_C1 k).differentiableOn one_ne_zero (γ t) (hseg t ht)).differentiableAt
            (hD.mem_nhds (hseg t ht))
        exact hdiff_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      · refine ContinuousOn.intervalIntegrable ?_
        have hfd_cont : ContinuousOn (fderiv ℝ (φdLp k)) D :=
          ((hφd_C1 k).continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).congr
            fun θ' hθ' ↦ (fderivWithin_of_isOpen hD hθ').symm
        have hcomp_cont : ContinuousOn
            (fun θ' ↦ fderiv ℝ (φdLp k) θ' (EuclideanSpace.single a 1)) D :=
          ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 src.μ)) (EuclideanSpace.single a 1)).continuous
            |>.comp_continuousOn hfd_cont
        exact hcomp_cont.comp hγ_cont.continuousOn hseg
    have hrhs_lim : Tendsto (fun k ↦ φdLp k (γ h) - φdLp k (γ 0)) atTop
        (𝓝 (φLp (γ h) - φLp (γ 0))) := by
      have hh := hφLp_cc (γ h) (hseg h Set.right_mem_uIcc) id tendsto_id
        (fun _ ↦ γ h) (fun _ ↦ hseg h Set.right_mem_uIcc) tendsto_const_nhds
      have h0 := hφLp_cc (γ 0) (hseg 0 Set.left_mem_uIcc) id tendsto_id
        (fun _ ↦ γ 0) (fun _ ↦ hseg 0 Set.left_mem_uIcc) tendsto_const_nhds
      exact hh.sub h0
    have hlhs_lim : Tendsto
        (fun k ↦ ∫ t in (0 : ℝ)..h, fderiv ℝ (φdLp k) (γ t) (EuclideanSpace.single a 1))
        atTop (𝓝 (∫ t in (0 : ℝ)..h, uMap (γ t) a)) := by
      have hunif_K := (hu_cont_unif a).2 (γ '' Set.uIcc (0 : ℝ) h) hK_comp hK_sub
      rw [Metric.tendstoUniformlyOn_iff] at hunif_K
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := |h| + 1
      have hM_pos : 0 < M := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_K (ε / M) (div_pos hε hM_pos))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub]
      · have hle : ∀ t ∈ Set.uIoc (0 : ℝ) h,
            ‖fderiv ℝ (φdLp k) (γ t) (EuclideanSpace.single a 1) - uMap (γ t) a‖ ≤ ε / M := by
          intro t ht
          have hmem : γ t ∈ γ '' Set.uIcc (0 : ℝ) h := ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩
          have hlt := hN k hk (γ t) hmem
          rw [dist_comm, dist_eq_norm] at hlt
          exact hlt.le
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_zero] at hbound
        calc
          ‖∫ t in (0 : ℝ)..h,
              (fderiv ℝ (φdLp k) (γ t) (EuclideanSpace.single a 1) - uMap (γ t) a)‖
              ≤ (ε / M) * |h| := hbound
          _ < (ε / M) * M := by
                refine mul_lt_mul_of_pos_left ?_ (div_pos hε hM_pos)
                dsimp [M]; linarith
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      · refine ContinuousOn.intervalIntegrable ?_
        have hfd_cont : ContinuousOn (fderiv ℝ (φdLp k)) D :=
          ((hφd_C1 k).continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).congr
            fun θ' hθ' ↦ (fderivWithin_of_isOpen hD hθ').symm
        have hcomp_cont : ContinuousOn
            (fun θ' ↦ fderiv ℝ (φdLp k) θ' (EuclideanSpace.single a 1)) D :=
          ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 src.μ)) (EuclideanSpace.single a 1)).continuous
            |>.comp_continuousOn hfd_cont
        exact hcomp_cont.comp hγ_cont.continuousOn hseg
      · exact ((hu_cont_unif a).1.comp hγ_cont.continuousOn hseg).intervalIntegrable
    have heq_lim := tendsto_nhds_unique (hlhs_lim.congr hFTC_k) hrhs_lim
    have hγ0 : γ 0 = θ := by simp [γ]
    rw [hγ0] at heq_lim
    exact heq_lim.symm
  obtain ⟨hφLp_C1, hφLp_fderiv⟩ := contDiffOn_one_of_integral_partials hD
    (fun a ↦ (hu_cont_unif a).1) hFTC
  -- Assemble Part 1 and Part 2.
  refine ⟨⟨φLp, hφLp_rep, hφLp_C1, ?_, ?_⟩, ?_⟩
  · -- Weak equation and uniqueness for `dφ = fderiv ℝ φLp θ e_a`
    intro θ hθ a
    dsimp only
    have hd_eq : fderiv ℝ φLp θ (EuclideanSpace.single a 1) =
        ((hex_u θ hθ a).choose : Lp ℝ 2 src.μ) := by
      rw [hφLp_fderiv θ hθ a]
      simp only [uMap, hθ, ↓reduceDIte]
    rw [hd_eq]
    refine ⟨⟨(hex_u θ hθ a).choose.2, (hex_u θ hθ a).choose_spec.1⟩, fun u' hu'_mean hu'_eq ↦ ?_⟩
    exact congrArg Subtype.val ((hex_u θ hθ a).choose_spec.2 u' hu'_mean hu'_eq)
  · -- Uniform convergence of coordinate derivatives on every compact `K ⊆ D`
    intro K hK hKD a
    have hunif := (hu_cont_unif a).2 K hK hKD
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    refine (hunif ε hε).mono fun k hk θ hθK ↦ ?_
    rw [hφLp_fderiv θ (hKD hθK) a]
    exact hk θ hθK
  · -- Step 5 (Part 2): Averaged observations via `Observations.lean` and CLM composition `H`.
    intro hρ q g hg hg_bdry
    let H : Lp ℝ 2 src.μ →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun ℓ ↦ innerSL ℝ (obsWeightLp src hρ (hg ℓ)))
    have hφ_lip : ∀ θ ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (φ θ) src.Ω := fun θ hθ ↦ by
      let : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
        isProbabilityMeasure_targetMeasure hY_meas
          (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
      have hν_compl : targetMeasure Y (p θ) (closure Y)ᶜ = 0 :=
        targetMeasure_compl_eq_zero (p θ)
      have hYne : (closure Y).Nonempty := nonempty_of_isProbabilityMeasure_compl_eq_zero hν_compl
      obtain ⟨wc, ⟨hwc, _⟩, hφ_eq⟩ := hφ θ hθ
      obtain ⟨L, hL⟩ := brenierFromKantorovich_lipschitzWith hcomp hYne hwc
      refine ⟨L, ?_⟩
      have heq : φ θ = brenierFromKantorovich (closure Y) wc := funext hφ_eq
      rw [heq]
      exact hL.lipschitzOnWith
    have hobs_eq : ∀ θ ∈ D, obsVec src g φ θ = H (φLp θ) := fun θ hθ ↦ by
      ext ℓ
      change avgObservation src (g ℓ) φ θ = ⟪obsWeightLp src hρ (hg ℓ), φLp θ⟫
      exact avgObservation_eq_inner_obsWeightLp src hρ (hg ℓ) (hg_bdry ℓ) hφ_lip hφLp_rep hθ
    have hobsd_eq : ∀ k, ∀ θ ∈ D,
        obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ = H (φdLp k θ) := by
      intro k θ hθ
      let ψ_k : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun θ' ↦ meanZeroPotential src.μ (rawDiscretePotential (T.z k) (w k θ'))
      have hψ_lip : ∀ θ' ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (ψ_k θ') src.Ω := fun θ' _ ↦ by
        have hlip := rawDiscretePotential_lipschitzWith (T.z k) (w k θ')
        refine ⟨(Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖T.z k i‖)).toNNReal,
          fun x _ y _ ↦ ?_⟩
        simpa only [ψ_k, meanZeroPotential, edist_dist, dist_sub_right] using hlip x y
      have hψ_rep : ∀ θ' ∈ D, (φdLp k θ' : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[src.μ] ψ_k θ' :=
        fun θ' _ ↦ (memLp_of_continuousOn src
          ((continuous_rawDiscretePotential _ _).sub continuous_const).continuousOn).coeFn_toLp
      ext ℓ
      have hshift_obs : avgObservation src (g ℓ)
          (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ =
          avgObservation src (g ℓ) ψ_k θ := by
        refine avgObservation_congr_sub_const src (g ℓ) _ ψ_k
          (∫ x, rawDiscretePotential (T.z k) (w k θ) x ∂src.μ) fun x ↦ ?_
        dsimp only [ψ_k, meanZeroPotential]
        ring
      change avgObservation src (g ℓ) (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ =
        ⟪obsWeightLp src hρ (hg ℓ), φdLp k θ⟫
      rw [hshift_obs]
      exact avgObservation_eq_inner_obsWeightLp src hρ (hg ℓ) (hg_bdry ℓ) hψ_lip hψ_rep hθ
    have hobs_C1 : ContDiffOn ℝ 1 (obsVec src g φ) D :=
      (H.contDiff.comp_contDiffOn hφLp_C1).congr hobs_eq
    have hobsd_C1 : ∀ k, ContDiffOn ℝ 1
        (fun θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ) D :=
      fun k ↦ (H.contDiff.comp_contDiffOn (hφd_C1 k)).congr (hobsd_eq k)
    have hobs_fderiv : ∀ θ ∈ D, fderiv ℝ (obsVec src g φ) θ = H.comp (fderiv ℝ φLp θ) := by
      intro θ hθ
      have hdiff_at : DifferentiableAt ℝ φLp θ :=
        (hφLp_C1.differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
      have hcomp_fd : HasFDerivAt (fun θ' ↦ H (φLp θ')) (H.comp (fderiv ℝ φLp θ)) θ :=
        H.hasFDerivAt.comp θ hdiff_at.hasFDerivAt
      have hev : obsVec src g φ =ᶠ[𝓝 θ] fun θ' ↦ H (φLp θ') :=
        Filter.mem_of_superset (hD.mem_nhds hθ) hobs_eq
      exact (hcomp_fd.congr_of_eventuallyEq hev).fderiv
    have hobsd_fderiv : ∀ k, ∀ θ ∈ D,
        fderiv ℝ (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (T.z k) (w k θ'')) θ') θ =
          H.comp (fderiv ℝ (φdLp k) θ) := by
      intro k θ hθ
      have hdiff_at : DifferentiableAt ℝ (φdLp k) θ :=
        ((hφd_C1 k).differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
      have hcomp_fd : HasFDerivAt (fun θ' ↦ H (φdLp k θ')) (H.comp (fderiv ℝ (φdLp k) θ)) θ :=
        H.hasFDerivAt.comp θ hdiff_at.hasFDerivAt
      have hev : (fun θ' ↦ obsVec src g (fun θ'' ↦ rawDiscretePotential (T.z k) (w k θ'')) θ')
          =ᶠ[𝓝 θ] fun θ' ↦ H (φdLp k θ') :=
        Filter.mem_of_superset (hD.mem_nhds hθ) (hobsd_eq k)
      exact (hcomp_fd.congr_of_eventuallyEq hev).fderiv
    refine ⟨hobs_C1, hobsd_C1, fun K hK hKD ↦ ⟨?_, ?_⟩⟩
    · -- Uniform convergence of `obsVec` on compact `K ⊆ D`
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let M : ℝ := ‖H‖ + 1
      have hM_pos : 0 < M := by positivity
      have hφ_ev := (Metric.tendstoUniformlyOn_iff.mp (hφLp_unif K hK hKD)) (ε / M)
        (div_pos hε hM_pos)
      refine hφ_ev.mono fun k hk θ hθK ↦ ?_
      rw [hobs_eq θ (hKD hθK), hobsd_eq k θ (hKD hθK), dist_eq_norm, ← map_sub]
      have hlt : ‖φLp θ - φdLp k θ‖ < ε / M := by
        simpa only [dist_eq_norm] using hk θ hθK
      calc
        ‖H (φLp θ - φdLp k θ)‖ ≤ ‖H‖ * ‖φLp θ - φdLp k θ‖ := H.le_opNorm _
        _ ≤ M * ‖φLp θ - φdLp k θ‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    · -- Uniform convergence of `fderiv ℝ (obsVec ...)` on compact `K ⊆ D`
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let M : ℝ := (‖H‖ + 1) * ((r : ℝ) + 1)
      have hM_pos : 0 < M := by positivity
      have hall : ∀ᶠ k in atTop, ∀ a : Fin r, ∀ θ ∈ K,
          ‖fderiv ℝ φLp θ (EuclideanSpace.single a 1) -
            fderiv ℝ (φdLp k) θ (EuclideanSpace.single a 1)‖ < ε / M := by
        rw [Filter.eventually_all]
        intro a
        have ha_ev := (Metric.tendstoUniformlyOn_iff.mp ((hu_cont_unif a).2 K hK hKD)) (ε / M)
          (div_pos hε hM_pos)
        refine ha_ev.mono fun k hk θ hθK ↦ ?_
        have hlt := hk θ hθK
        rw [← hφLp_fderiv θ (hKD hθK) a, dist_eq_norm] at hlt
        exact hlt
      refine hall.mono fun k hk θ hθK ↦ ?_
      rw [hobs_fderiv θ (hKD hθK), hobsd_fderiv k θ (hKD hθK), dist_eq_norm,
        ← ContinuousLinearMap.comp_sub]
      have hdiff_le : ‖fderiv ℝ φLp θ - fderiv ℝ (φdLp k) θ‖ ≤ (r : ℝ) * (ε / M) := by
        calc
          ‖fderiv ℝ φLp θ - fderiv ℝ (φdLp k) θ‖
              ≤ ∑ a : Fin r,
                  ‖(fderiv ℝ φLp θ - fderiv ℝ (φdLp k) θ) (EuclideanSpace.single a 1)‖ :=
                opNorm_le_sum_single _
          _ ≤ ∑ _a : Fin r, (ε / M) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                exact (hk a θ hθK).le
          _ = (r : ℝ) * (ε / M) := by simp
      calc
        ‖H.comp (fderiv ℝ φLp θ - fderiv ℝ (φdLp k) θ)‖
            ≤ ‖H‖ * ‖fderiv ℝ φLp θ - fderiv ℝ (φdLp k) θ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖H‖ + 1) * ((r : ℝ) * (ε / M)) := by
              refine mul_le_mul (by linarith) hdiff_le (norm_nonneg _) (by positivity)
        _ < (‖H‖ + 1) * (((r : ℝ) + 1) * (ε / M)) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hM_pos)
        _ = ε := by
              dsimp [M]
              have hne1 : ‖H‖ + 1 ≠ 0 := by positivity
              have hne2 : (r : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne1, hne2]

/-- Direct composition check: Part 2 of `thm_derivatives` plugs into
`LaguerreLaplacian.gaussian_inference` (`cor:gaussian-inference`) with zero type adaptation. -/
theorem thm_derivatives_gaussian_inference {d r q : ℕ} [NeZero d]
    (src : SourceData d)
    (Y : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (T : FixedSeedTargetSeq d r Y D)
    (hTarget : ∀ θ ∈ D, ∀ η : C(closure Y, ℝ),
      Tendsto
        (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
        atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)))
    (hScore_unif : ∀ K, IsCompact K → K ⊆ D → ∀ a : Fin r,
      TendstoUniformlyOn
        (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
          |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
            scoreMap p θ a (T.z k i)|))
        (fun _ ↦ (0 : ℝ)) atTop K)
    (w : ∀ k, EuclideanSpace ℝ (Fin r) → Fin (T.n k) → ℝ)
    (hw : ∀ k, ∀ θ ∈ D, cellMassMap src (T.z k) (w k θ) = T.m k θ)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ θ ∈ D, IsBrenierPotential src (closure Y) (targetMeasure Y (p θ)) (φ θ))
    (hφ_mean : ∀ θ ∈ D, ∫ x, φ θ x ∂src.μ = 0)
    (Q : EuclideanSpace ℝ (Fin r) → NonnegQuadraticForm (Lp ℝ 2 src.μ))
    (hDense : ∀ θ ∈ D, Dense ((Q θ).domain : Set (Lp ℝ 2 src.μ)))
    (hker : ∀ k, ∀ w' : Fin (T.n k) → ℝ,
      (∀ i, 0 < src.μ (laguerreCellOfSeeds src.Ω (T.z k) w' i)) →
      ∀ u : Fin (T.n k) → ℝ,
        graphLaplacianOfSeeds src (T.z k) w' *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c)
    (hMain : ∀ θ (hθ : θ ∈ D),
      ∀ (n_seq : ℕ → ℕ) [∀ j, NeZero (n_seq j)]
        (z_seq : ∀ j, Fin (n_seq j) → EuclideanSpace ℝ (Fin d))
        (_ : ∀ j, Function.Injective (z_seq j))
        (_ : ∀ j i, z_seq j i ∈ closure Y)
        (m_seq : ∀ j, Fin (n_seq j) → ℝ)
        (hm_pos : ∀ j i, 0 < m_seq j i)
        (hm_sum : ∀ j, ∑ i, m_seq j i = 1)
        (w_seq : ∀ j, Fin (n_seq j) → ℝ)
        (_ : ∀ j, cellMassMap src (z_seq j) (w_seq j) = m_seq j),
        letI : ∀ j, IsProbabilityMeasure (discreteTargetMeasure (z_seq j) (m_seq j)) :=
          fun j ↦ isProbabilityMeasure_discreteTargetMeasure (z_seq j)
            (fun i ↦ (hm_pos j i).le) (hm_sum j)
        letI : IsProbabilityMeasure (targetMeasure Y (p θ)) :=
          isProbabilityMeasure_targetMeasure hY_meas
            (fun y ↦ (hp_pos θ hθ y).le) (hp_prob θ hθ)
        Tendsto (fun j ↦ (discreteTargetMeasure (z_seq j) (m_seq j)).toProbabilityMeasure)
          atTop (𝓝 (targetMeasure Y (p θ)).toProbabilityMeasure) →
        ∀ (b_seq : ∀ j, Fin (n_seq j) → ℝ) (b : Lp ℝ 2 src.μ),
          (∀ j, ∑ i, m_seq j i * b_seq j i = 0) →
          Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (b_seq j))
            atTop (𝓝 b) →
          let L := (Q θ).associatedOperator (hDense θ hθ)
          ∃ u : (Q θ).domain,
            ((∫ x, (u : Lp ℝ 2 src.μ) x ∂src.μ = 0) ∧
              ∃ hu : (u : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
            (∀ u' : (Q θ).domain, (∫ x, (u' : Lp ℝ 2 src.μ) x ∂src.μ = 0) →
              (∃ hu' : (u' : Lp ℝ 2 src.μ) ∈ L.domain, L ⟨u', hu'⟩ = b) → u' = u) ∧
            ∀ (u_seq : ∀ j, Fin (n_seq j) → ℝ),
              (∀ j, (∑ i, m_seq j i * u_seq j i = 0) ∧
                graphLaplacianOfSeeds src (z_seq j) (w_seq j) *ᵥ u_seq j =
                  Matrix.diagonal (m_seq j) *ᵥ b_seq j) →
              Tendsto (fun j ↦ cellReconstructionOfSeeds src (z_seq j) (w_seq j) (u_seq j))
                atTop (𝓝 (u : Lp ℝ 2 src.μ)))
    (hρ : ContDiffOn ℝ 1 src.ρ src.Ω)
    (g : Fin q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : ∀ ℓ, ContDiffOn ℝ 1 (g ℓ) src.Ω)
    (hg_bdry : ∀ ℓ,
      ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier src.Ω)),
      ∀ u, IsOutwardUnitNormal src.Ω x u → ⟪g ℓ x, u⟫ = 0)
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    let S := obsVec src g φ
    let S_N := fun k θ ↦ obsVec src g (fun θ' ↦ rawDiscretePotential (T.z k) (w k θ')) θ
    (∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn (fun N ↦ negLogLikelihood Γ y (S_N N))
        (negLogLikelihood Γ y S) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gradient (negLogLikelihood Γ y (S_N N)))
        (gradient (negLogLikelihood Γ y S)) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gaussNewtonMatrix Γ (S_N N))
        (gaussNewtonMatrix Γ S) atTop K) ∧
    (∀ (π₀ : Measure (EuclideanSpace ℝ (Fin r))),
      [IsProbabilityMeasure π₀] → π₀ Dᶜ = 0 →
      Tendsto (fun N ↦
        tvDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0)) ∧
    (∀ θbar ∈ D, ∀ (θbar_N : ℕ → EuclideanSpace ℝ (Fin r)),
      (∀ N, θbar_N N ∈ D) → Tendsto θbar_N atTop (𝓝 θbar) →
      ∀ (θ₀ : EuclideanSpace ℝ (Fin r)) {C₀ : Matrix (Fin r) (Fin r) ℝ},
      C₀.PosDef →
      (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel S θbar) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
          (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)) ∧
      (∀ N, (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel (S_N N) (θbar_N N)) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
            (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
          (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))) ∧
      Tendsto (fun N ↦
        affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
          (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        tvDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0)) := by
  have h := (thm_derivatives src Y hY_meas hD p hp_diff hp_pos hp_prob T hTarget hScore_unif
    w hw φ hφ hφ_mean Q hDense hker hMain).2 hρ g hg hg_bdry
  exact LaguerreLaplacian.gaussian_inference hD h.1 h.2.1 h.2.2 y hΓ

end MainTheorem

/-! ## Section 7: Natural Target Discretisations (`rmk:review-quadrature` (a)--(b)) -/

section NaturalTargetDiscretisations

/-- **Remark 4.4(a) (`rmk:review-quadrature` (a)):** A shrinking target partition sequence
`P : TargetPartitionSeq d Y` defines a `FixedSeedTargetSeq`. -/
noncomputable def FixedSeedTargetSeq.ofPartition {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y) : FixedSeedTargetSeq d r Y D where
  n := P.n
  neZero_n := P.neZero_n
  z := P.z
  z_inj := P.injective_z
  z_mem := fun k i ↦ subset_closure (P.subset_Y k i (P.z_mem k i))
  m := partitionMass P p
  m_contDiff := contDiffOn_partitionMass P p hp_diff
  m_pos := fun k θ hθ ↦ partitionMass_pos P p (hp_pos θ hθ) k
  m_sum := fun k θ hθ ↦ partitionMass_sum_eq_one P p (hp_prob θ hθ) k

/-- **Remark 4.4(a), narrow convergence (`eq:discrete-target-uniform`):** Shrinking target
partitions satisfy compact-uniform narrow convergence on every `K ⊆ D` (uniformly on `D`). -/
theorem ofPartition_target_unif {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y)
    (K : Set (EuclideanSpace ℝ (Fin r))) (_ : IsCompact K) (hKD : K ⊆ D)
    (η : C(closure Y, ℝ)) :
    let T := FixedSeedTargetSeq.ofPartition p hp_diff hp_pos hp_prob P
    TendstoUniformlyOn
      (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
      (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) atTop K := by
  intro T
  have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
  have huc : UniformContinuous η := CompactSpace.uniformContinuous_of_continuous η.continuous
  rw [Metric.uniformContinuous_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  have hdiam_ev : ∀ᶠ k in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.diam (P.P k i)) < δ :=
    P.diam_tendsto.eventually (isOpen_Iio.mem_nhds hδ_pos)
  refine hdiam_ev.mono fun k hk θ hθK ↦ ?_
  have hθD : θ ∈ D := hKD hθK
  rw [Real.dist_eq, abs_sub_comm]
  have hterm1 : ∑ i : Fin (P.n k),
      partitionMass P p k θ i * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩ =
      ∑ i : Fin (P.n k),
        ∫ y in P.P k i,
          densityOn Y (p θ) y * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩
          ∂volume := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partitionMass, integral_mul_const]
  have hmid : ∑ i : Fin (P.n k), ∫ y in P.P k i, densityOn Y (p θ * η) y ∂volume =
      ∫ y, densityOn Y (p θ * η) y ∂volume := by
    rw [← integral_iUnion_fintype (P.measurableSet_P k) (P.pairwise_disjoint k)
        (fun _ ↦ (integrable_densityOn P.measurableSet_Y (p θ * η)).integrableOn),
      P.iUnion_eq k, ← integral_indicator P.measurableSet_Y]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Y <;> simp [densityOn, hy]
  change |∑ i : Fin (P.n k),
      partitionMass P p k θ i * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩ -
      ∫ y, densityOn Y (p θ * η) y ∂volume| < ε
  rw [hterm1, ← hmid, ← Finset.sum_sub_distrib]
  have hle : |∑ i : Fin (P.n k),
      ((∫ y in P.P k i,
          densityOn Y (p θ) y * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩
          ∂volume) -
        ∫ y in P.P k i, densityOn Y (p θ * η) y ∂volume)| ≤ ε / 2 := by
    calc
      |∑ i : Fin (P.n k),
          ((∫ y in P.P k i,
              densityOn Y (p θ) y * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩
              ∂volume) -
            ∫ y in P.P k i, densityOn Y (p θ * η) y ∂volume)|
          ≤ ∑ i : Fin (P.n k),
            |(∫ y in P.P k i,
                densityOn Y (p θ) y * η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩
                ∂volume) -
              ∫ y in P.P k i, densityOn Y (p θ * η) y ∂volume| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (P.n k), (ε / 2) * partitionMass P p k θ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← integral_sub ((integrable_densityOn P.measurableSet_Y _).integrableOn.mul_const _)
              (integrable_densityOn P.measurableSet_Y _).integrableOn]
            calc
              |∫ y in P.P k i,
                  (densityOn Y (p θ) y *
                    η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩ -
                    densityOn Y (p θ * η) y) ∂volume|
                  ≤ ∫ y in P.P k i,
                      |densityOn Y (p θ) y *
                        η ⟨P.z k i, subset_closure (P.subset_Y k i (P.z_mem k i))⟩ -
                        densityOn Y (p θ * η) y| ∂volume :=
                    abs_integral_le_integral_abs
              _ ≤ ∫ y in P.P k i, (ε / 2) * densityOn Y (p θ) y ∂volume := by
                    refine setIntegral_mono_on
                      (((integrable_densityOn P.measurableSet_Y _).integrableOn.mul_const _).sub
                        (integrable_densityOn P.measurableSet_Y _).integrableOn).abs
                      ((integrable_densityOn P.measurableSet_Y _).integrableOn.const_mul _)
                      (P.measurableSet_P k i) fun y hy ↦ ?_
                    have hyY : y ∈ Y := P.subset_Y k i hy
                    have hyC : y ∈ closure Y := subset_closure hyY
                    have hzC : P.z k i ∈ closure Y :=
                      subset_closure (P.subset_Y k i (P.z_mem k i))
                    have hnn : 0 ≤ p θ ⟨y, hyC⟩ := (hp_pos θ hθD ⟨y, hyC⟩).le
                    have hdist : dist (⟨P.z k i, hzC⟩ : closure Y) ⟨y, hyC⟩ < δ := by
                      have hbdd_P : Bornology.IsBounded (P.P k i) :=
                        hcomp.isBounded.subset ((P.subset_Y k i).trans subset_closure)
                      exact (Metric.dist_le_diam_of_mem hbdd_P (P.z_mem k i) hy).trans_lt
                        (lt_of_le_of_lt (Finset.le_sup' (fun l ↦ Metric.diam (P.P k l))
                          (Finset.mem_univ i)) hk)
                    have hη : |η ⟨P.z k i, hzC⟩ - η ⟨y, hyC⟩| < ε / 2 := by
                      have := hδ hdist
                      rwa [Real.dist_eq] at this
                    simp only [densityOn, hyY, ↓reduceDIte, ContinuousMap.mul_apply]
                    rw [← mul_sub, abs_mul, abs_of_nonneg hnn, mul_comm]
                    exact mul_le_mul_of_nonneg_right hη.le hnn
              _ = (ε / 2) * partitionMass P p k θ i := by
                    rw [integral_const_mul, partitionMass]
      _ = ε / 2 := by
            rw [← Finset.mul_sum, partitionMass_sum_eq_one P p (hp_prob θ hθD) k, mul_one]
  linarith

/-- **Remark 4.4(a), pointwise narrow convergence (`H2`):** Shrinking target partitions satisfy
pointwise narrow convergence at every `θ ∈ D`. -/
theorem ofPartition_target {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y)
    (θ : EuclideanSpace ℝ (Fin r)) (hθ : θ ∈ D) (η : C(closure Y, ℝ)) :
    let T := FixedSeedTargetSeq.ofPartition p hp_diff hp_pos hp_prob P
    Tendsto
      (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) :=
  (ofPartition_target_unif p hp_diff hp_pos hp_prob P {θ} isCompact_singleton
    (Set.singleton_subset_iff.mpr hθ) η).tendsto_at (Set.mem_singleton θ)

/-- **Remark 4.4(a), score convergence (`eq:discrete-score-uniform`):** Shrinking target
partitions satisfy compact-uniform score convergence on every `K ⊆ D`. -/
theorem ofPartition_score_unif {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (P : TargetPartitionSeq d Y)
    (K : Set (EuclideanSpace ℝ (Fin r))) (hK : IsCompact K) (hKD : K ⊆ D) (a : Fin r) :
    let T := FixedSeedTargetSeq.ofPartition p hp_diff hp_pos hp_prob P
    TendstoUniformlyOn
      (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
        |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
          scoreMap p θ a (T.z k i)|))
      (fun _ ↦ (0 : ℝ)) atTop K := by
  intro T
  refine (continuousOn_and_tendstoUniformlyOn_of_continuous_convergence hD
    (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
      |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
        scoreMap p θ a (T.z k i)|))
    (fun _ ↦ (0 : ℝ)) ?_).2 K hK hKD
  intro θ hθ k_seq hk_top θ_seq hθ_mem hθ_lim
  have herr := tendsto_discreteDatum_err hD p hp_diff hp_pos P hk_top hθ hθ_mem hθ_lim a
  have hsc := tendsto_scoreMap_uniform hD p hp_diff hp_pos hθ hθ_lim a
  rw [Metric.tendsto_atTop] at herr hsc ⊢
  intro ε hε
  obtain ⟨J₁, hJ₁⟩ := herr (ε / 2) (half_pos hε)
  obtain ⟨J₂, hJ₂⟩ := hsc (ε / 2) (half_pos hε)
  refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
  have h1 := hJ₁ j (le_trans (le_max_left J₁ J₂) hj)
  have h2 := hJ₂ j (le_trans (le_max_right J₁ J₂) hj)
  rw [Real.dist_eq, sub_zero] at h1 h2 ⊢
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n (k_seq j)) ↦
      |fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        T.m (k_seq j) (θ_seq j) i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)|) := by
    obtain ⟨i₀, hi₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (T.n (k_seq j)))).Nonempty)
    exact (abs_nonneg _).trans
      (Finset.le_sup' (f := fun i : Fin (T.n (k_seq j)) ↦
        |fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
          T.m (k_seq j) (θ_seq j) i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)|) hi₀)
  have h1_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (P.n (k_seq j)) ↦
      |fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        partitionMass P p (k_seq j) (θ_seq j) i - scoreMap p θ a (P.z (k_seq j) i)|) := by
    obtain ⟨i₀, hi₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (P.n (k_seq j)))).Nonempty)
    exact (abs_nonneg _).trans
      (Finset.le_sup' (f := fun i : Fin (P.n (k_seq j)) ↦
        |fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
          partitionMass P p (k_seq j) (θ_seq j) i - scoreMap p θ a (P.z (k_seq j) i)|) hi₀)
  have hscore_cont_j : Continuous (fun z : closure Y ↦
      |scoreMap p (θ_seq j) a z.1 - scoreMap p θ a z.1|) := by
    have hc : ∀ θ' ∈ D, Continuous (fun z : closure Y ↦ scoreMap p θ' a z.1) := fun θ' hθ' ↦ by
      have heq : (fun z : closure Y ↦ scoreMap p θ' a z.1) =
          fun z : closure Y ↦ (fderiv ℝ p θ' (EuclideanSpace.single a 1)) z / p θ' z := by
        ext z; simp only [scoreMap, z.2, ↓reduceDIte]
      rw [heq]
      exact (fderiv ℝ p θ' (EuclideanSpace.single a 1)).continuous.div
        (p θ').continuous fun z ↦ (hp_pos θ' hθ' z).ne'
    exact ((hc (θ_seq j) (hθ_mem j)).sub (hc θ hθ)).abs
  have h2_nn : 0 ≤ sSup ((fun y : closure Y ↦
      |scoreMap p (θ_seq j) a y.1 - scoreMap p θ a y.1|) '' Set.univ) := by
    obtain ⟨i₀, _⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (P.n (k_seq j)))).Nonempty)
    exact (abs_nonneg _).trans
      (le_csSup (isCompact_univ.image hscore_cont_j).bddAbove
        ⟨⟨T.z (k_seq j) i₀, T.z_mem (k_seq j) i₀⟩, Set.mem_univ _, rfl⟩)
  rw [abs_of_nonneg h1_nn] at h1
  simp only [Finset.sup'_const] at h2
  rw [abs_of_nonneg h2_nn] at h2
  rw [abs_of_nonneg hnn, Finset.sup'_lt_iff]
  intro i _
  have hi1 : |fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
      partitionMass P p (k_seq j) (θ_seq j) i - scoreMap p θ a (P.z (k_seq j) i)| < ε / 2 :=
    lt_of_le_of_lt
      (Finset.le_sup' (f := fun l : Fin (P.n (k_seq j)) ↦
        |fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) l /
          partitionMass P p (k_seq j) (θ_seq j) l - scoreMap p θ a (P.z (k_seq j) l)|)
        (Finset.mem_univ i)) h1
  have hi2 : |scoreMap p (θ_seq j) a (P.z (k_seq j) i) - scoreMap p θ a (P.z (k_seq j) i)| <
      ε / 2 :=
    lt_of_le_of_lt
      (le_csSup (isCompact_univ.image hscore_cont_j).bddAbove
        ⟨⟨T.z (k_seq j) i, T.z_mem (k_seq j) i⟩, Set.mem_univ _, rfl⟩) h2
  have htri := abs_sub_le
    (fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
      partitionMass P p (k_seq j) (θ_seq j) i)
    (scoreMap p θ a (P.z (k_seq j) i))
    (scoreMap p (θ_seq j) a (P.z (k_seq j) i))
  rw [abs_sub_comm (scoreMap p θ a (P.z (k_seq j) i))] at htri
  change |fderiv ℝ (partitionMass P p (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
      partitionMass P p (k_seq j) (θ_seq j) i - scoreMap p (θ_seq j) a (P.z (k_seq j) i)| < ε
  linarith

/-- Evaluation functional `f ↦ f y` as a continuous linear functional on `C(closure Y, ℝ)`. -/
private noncomputable def evalContinuousMapCLM {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (y : closure Y) : C(closure Y, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm f y)

/-- Continuous linear functional `f ↦ ∫_Y f dy` on `C(closure Y, ℝ)`. -/
private noncomputable def fullTargetIntegralCLM {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y) : C(closure Y, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y, densityOn Y f y ∂volume
      map_add' := fun f g ↦ by
        simp_rw [densityOn_add]
        exact integral_add (integrable_densityOn hY_meas f) (integrable_densityOn hY_meas g)
      map_smul' := fun c f ↦ by
        simp_rw [densityOn_smul, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
    (volume.real (closure Y))
    (fun f ↦ by
      have hcomp : IsCompact (closure Y) := isCompact_iff_compactSpace.mpr inferInstance
      have hle : ∀ y ∈ closure Y, ‖densityOn Y f y‖ ≤ ‖f‖ := fun y _ ↦ by
        by_cases hy : y ∈ Y
        · simp only [densityOn, hy, ↓reduceDIte]
          exact ContinuousMap.norm_coe_le_norm f ⟨y, subset_closure hy⟩
        · simp only [densityOn, hy, ↓reduceDIte, norm_zero]
          exact norm_nonneg f
      have hset : ∫ y, densityOn Y f y ∂volume = ∫ y in closure Y, densityOn Y f y ∂volume := by
        rw [← integral_indicator isClosed_closure.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Y
        · rw [Set.indicator_of_mem (subset_closure hy)]
        · by_cases hyC : y ∈ closure Y <;> simp [densityOn, hy, hyC]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hset]
      have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closure Y)
        (C := ‖f‖) hcomp.measure_lt_top hle
      simpa only [mul_comm] using hbound)

/-- Differentiating `∫_Y p_θ dy = 1` gives `∫_Y (∂_{θ_a} p_θ) dy = 0`. -/
private lemma integral_densityOn_fderiv_eq_zero {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) (v : EuclideanSpace ℝ (Fin r)) :
    ∫ y, densityOn Y (fderiv ℝ p θ v) y ∂volume = 0 := by
  let I := fullTargetIntegralCLM hY_meas
  have hp_at : DifferentiableAt ℝ p θ :=
    (hp_diff.differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
  have hcomp : HasFDerivAt (fun θ' ↦ I (p θ')) (I.comp (fderiv ℝ p θ)) θ :=
    I.hasFDerivAt.comp θ hp_at.hasFDerivAt
  have hev : (fun θ' ↦ I (p θ')) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hD.mem_nhds hθ] with θ' hθ'
    exact hp_prob θ' hθ'
  have h0 : HasFDerivAt (fun θ' ↦ I (p θ')) (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) θ :=
    (hasFDerivAt_const (1 : ℝ) θ).congr_of_eventuallyEq hev
  have hv := congrArg (fun L ↦ L v) (hcomp.unique h0)
  simpa only [I, fullTargetIntegralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, zero_apply] using hv

/-- Quadrature normalising constant `Z_k(θ) = ∑_j a_k^j p_θ(z_k^j)`. -/
noncomputable def quadratureDenom {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (Qseq : QuadratureSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ j : Fin (Qseq.n k), Qseq.a k j * p θ ⟨Qseq.z k j, Qseq.z_mem k j⟩

lemma quadratureDenom_pos {d r : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (Qseq : QuadratureSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    {θ : EuclideanSpace ℝ (Fin r)} (hp_pos : ∀ y : closure Y, 0 < p θ y) (k : ℕ) :
    0 < quadratureDenom Qseq p k θ :=
  Finset.sum_pos (fun j _ ↦ mul_pos (Qseq.a_pos k j) (hp_pos _)) Finset.univ_nonempty

lemma contDiffOn_quadratureMass {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (Qseq : QuadratureSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y) (k : ℕ) :
    ContDiffOn ℝ 1 (quadratureMass Qseq p k) D := by
  have hterm : ∀ j : Fin (Qseq.n k),
      ContDiffOn ℝ 1 (fun θ ↦ Qseq.a k j * p θ ⟨Qseq.z k j, Qseq.z_mem k j⟩) D := fun j ↦
    contDiffOn_const.mul
      ((evalContinuousMapCLM ⟨Qseq.z k j, Qseq.z_mem k j⟩).contDiff.comp_contDiffOn hp_diff)
  have hden : ContDiffOn ℝ 1 (quadratureDenom Qseq p k) D :=
    ContDiffOn.sum fun j _ ↦ hterm j
  rw [contDiffOn_pi]
  intro i
  exact (hterm i).div hden fun θ hθ ↦ (quadratureDenom_pos Qseq p (hp_pos θ hθ) k).ne'

/-- **Remark 4.4(b) (`rmk:review-quadrature` (b)):** A positive quadrature sequence
`Qseq : QuadratureSeq d Y` defines a `FixedSeedTargetSeq` via renormalised weights
`m_k^i(θ) = a_k^i p_θ(z_k^i) / ∑_j a_k^j p_θ(z_k^j)`. -/
noncomputable def FixedSeedTargetSeq.ofQuadrature {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (Qseq : QuadratureSeq d Y) : FixedSeedTargetSeq d r Y D where
  n := Qseq.n
  neZero_n := Qseq.neZero_n
  z := Qseq.z
  z_inj := Qseq.z_inj
  z_mem := Qseq.z_mem
  m := quadratureMass Qseq p
  m_contDiff := contDiffOn_quadratureMass Qseq p hp_diff hp_pos
  m_pos := fun k θ hθ i ↦ div_pos
    (mul_pos (Qseq.a_pos k i) (hp_pos θ hθ _))
    (quadratureDenom_pos Qseq p (hp_pos θ hθ) k)
  m_sum := fun k θ hθ ↦ by
    unfold quadratureMass
    rw [← Finset.sum_div]
    exact div_self (quadratureDenom_pos Qseq p (hp_pos θ hθ) k).ne'

/-- Narrow quadrature convergence upgrades automatically along any convergent sequence `f_j → f`
in `C(closure Y, ℝ)` because `∑_i a_k^i` is uniformly bounded. -/
private lemma quadrature_tendsto_of_tendsto {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (Qseq : QuadratureSeq d Y)
    {k_seq : ℕ → ℕ} (hk_top : Tendsto k_seq atTop atTop)
    {f_seq : ℕ → C(closure Y, ℝ)} {f : C(closure Y, ℝ)}
    (hf : Tendsto f_seq atTop (𝓝 f)) :
    Tendsto
      (fun j ↦ ∑ i : Fin (Qseq.n (k_seq j)),
        Qseq.a (k_seq j) i * f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)
      atTop (𝓝 (∫ y, densityOn Y f y ∂volume)) := by
  have h1_lim := (Qseq.narrow_tendsto 1).comp hk_top
  simp only [Function.comp_def, ContinuousMap.one_apply, mul_one] at h1_lim
  set A : ℝ := |∫ y, densityOn Y (1 : C(closure Y, ℝ)) y ∂volume| + 1
  have hA_pos : 0 < A := by positivity
  have hsum_bdd : ∀ᶠ j in atTop, ∑ i : Fin (Qseq.n (k_seq j)), Qseq.a (k_seq j) i ≤ A := by
    have hball := h1_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    refine hball.mono fun j hj ↦ ?_
    rw [Real.dist_eq] at hj
    have htri := abs_sub_le (∑ i : Fin (Qseq.n (k_seq j)), Qseq.a (k_seq j) i)
      (∫ y, densityOn Y (1 : C(closure Y, ℝ)) y ∂volume) 0
    simp only [sub_zero] at htri
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (Qseq.a_pos _ i).le)] at htri
    dsimp [A]
    linarith
  have hf_lim := (Qseq.narrow_tendsto f).comp hk_top
  rw [Metric.tendsto_atTop] at hf hf_lim ⊢
  intro ε hε
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp hsum_bdd
  obtain ⟨J₂, hJ₂⟩ := hf (ε / (2 * A)) (div_pos hε (mul_pos two_pos hA_pos))
  obtain ⟨J₃, hJ₃⟩ := hf_lim (ε / 2) (half_pos hε)
  refine ⟨max J₁ (max J₂ J₃), fun j hj ↦ ?_⟩
  have hsum_j := hJ₁ j (le_trans (le_max_left _ _) hj)
  have hf_j := hJ₂ j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj)
  have hlim_j := hJ₃ j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj)
  rw [dist_eq_norm] at hf_j
  rw [Real.dist_eq] at hlim_j ⊢
  have hdiff_le : |∑ i : Fin (Qseq.n (k_seq j)),
      Qseq.a (k_seq j) i * f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ -
      ∑ i : Fin (Qseq.n (k_seq j)),
      Qseq.a (k_seq j) i * f ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin (Qseq.n (k_seq j)),
          (Qseq.a (k_seq j) i * f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ -
            Qseq.a (k_seq j) i * f ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)|
          ≤ ∑ i : Fin (Qseq.n (k_seq j)),
              |Qseq.a (k_seq j) i * f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ -
                Qseq.a (k_seq j) i * f ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (Qseq.n (k_seq j)), Qseq.a (k_seq j) i * ‖f_seq j - f‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_pos (Qseq.a_pos _ i)]
            refine mul_le_mul_of_nonneg_left ?_ (Qseq.a_pos _ i).le
            have hsub : f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ -
                f ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ =
                (f_seq j - f) ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ := rfl
            rw [hsub, ← Real.norm_eq_abs]
            exact ContinuousMap.norm_coe_le_norm (f_seq j - f) _
      _ = (∑ i : Fin (Qseq.n (k_seq j)), Qseq.a (k_seq j) i) * ‖f_seq j - f‖ :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ A * (ε / (2 * A)) :=
            mul_le_mul hsum_j hf_j.le (norm_nonneg _) hA_pos.le
      _ = ε / 2 := by field_simp [hA_pos.ne']
  have htri := abs_sub_le
    (∑ i : Fin (Qseq.n (k_seq j)),
      Qseq.a (k_seq j) i * f_seq j ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)
    (∑ i : Fin (Qseq.n (k_seq j)),
      Qseq.a (k_seq j) i * f ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)
    (∫ y, densityOn Y f y ∂volume)
  dsimp only [Function.comp_def] at hlim_j
  linarith

/-- Exact quotient-rule formula for the discrete quadrature score error:
`∂_{θ_a} m_k^i(θ) / m_k^i(θ) - s_{θ,a}(z_k^i) = -(∑_j a_k^j ∂_{θ_a} p_θ(z_k^j)) / Z_k(θ)`. -/
private lemma fderiv_quadratureMass_div_sub_score {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (Qseq : QuadratureSeq d Y)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (k : ℕ) {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) (a : Fin r) (i : Fin (Qseq.n k)) :
    fderiv ℝ (quadratureMass Qseq p k) θ (EuclideanSpace.single a 1) i /
        quadratureMass Qseq p k θ i - scoreMap p θ a (Qseq.z k i) =
      -(∑ j : Fin (Qseq.n k),
          Qseq.a k j * (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k j, Qseq.z_mem k j⟩) /
        quadratureDenom Qseq p k θ := by
  have hp_at : DifferentiableAt ℝ p θ :=
    (hp_diff.differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
  have hterm_fd : ∀ j : Fin (Qseq.n k),
      HasFDerivAt (fun θ' ↦ Qseq.a k j * p θ' ⟨Qseq.z k j, Qseq.z_mem k j⟩)
        (Qseq.a k j • ((evalContinuousMapCLM ⟨Qseq.z k j, Qseq.z_mem k j⟩).comp
          (fderiv ℝ p θ))) θ := fun j ↦
    ((evalContinuousMapCLM ⟨Qseq.z k j, Qseq.z_mem k j⟩).hasFDerivAt.comp θ
      hp_at.hasFDerivAt).const_mul (Qseq.a k j)
  have hden_fd : HasFDerivAt (quadratureDenom Qseq p k)
      (∑ j : Fin (Qseq.n k),
        Qseq.a k j • ((evalContinuousMapCLM ⟨Qseq.z k j, Qseq.z_mem k j⟩).comp
          (fderiv ℝ p θ))) θ :=
    (HasFDerivAt.sum fun j _ ↦ hterm_fd j).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ by simp [quadratureDenom])
  have hZ_pos : 0 < quadratureDenom Qseq p k θ := quadratureDenom_pos Qseq p (hp_pos θ hθ) k
  have hm_at : DifferentiableAt ℝ (quadratureMass Qseq p k) θ :=
    ((contDiffOn_quadratureMass Qseq p hp_diff hp_pos k).differentiableOn one_ne_zero θ hθ
      ).differentiableAt (hD.mem_nhds hθ)
  have hproj : HasFDerivAt (fun θ' ↦ quadratureMass Qseq p k θ' i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Qseq.n k) ↦ ℝ) i).comp
        (fderiv ℝ (quadratureMass Qseq p k) θ)) θ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Qseq.n k) ↦ ℝ) i).hasFDerivAt.comp
      θ hm_at.hasFDerivAt
  have hprod_eq : (fun θ' ↦ quadratureMass Qseq p k θ' i * quadratureDenom Qseq p k θ') =ᶠ[𝓝 θ]
      fun θ' ↦ Qseq.a k i * p θ' ⟨Qseq.z k i, Qseq.z_mem k i⟩ := by
    filter_upwards [hD.mem_nhds hθ] with θ' hθ'
    unfold quadratureMass quadratureDenom
    exact div_mul_cancel₀ _ (quadratureDenom_pos Qseq p (hp_pos θ' hθ') k).ne'
  have hprod_fd : HasFDerivAt (fun θ' ↦ Qseq.a k i * p θ' ⟨Qseq.z k i, Qseq.z_mem k i⟩)
      (quadratureMass Qseq p k θ i •
          (∑ j : Fin (Qseq.n k),
            Qseq.a k j • ((evalContinuousMapCLM ⟨Qseq.z k j, Qseq.z_mem k j⟩).comp
              (fderiv ℝ p θ))) +
        quadratureDenom Qseq p k θ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Qseq.n k) ↦ ℝ) i).comp
            (fderiv ℝ (quadratureMass Qseq p k) θ))) θ :=
    (hproj.mul hden_fd).congr_of_eventuallyEq hprod_eq.symm
  have hprod_val :
      quadratureMass Qseq p k θ i *
          (∑ j : Fin (Qseq.n k),
            Qseq.a k j * (fderiv ℝ p θ (EuclideanSpace.single a 1))
              ⟨Qseq.z k j, Qseq.z_mem k j⟩) +
        quadratureDenom Qseq p k θ *
          fderiv ℝ (quadratureMass Qseq p k) θ (EuclideanSpace.single a 1) i =
      Qseq.a k i * (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k i, Qseq.z_mem k i⟩ := by
    have heq := congrArg (fun L ↦ L (EuclideanSpace.single a 1)) (hprod_fd.unique (hterm_fd i))
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, evalContinuousMapCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using heq
  have hp_i_pos : 0 < p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ := hp_pos θ hθ _
  have ha_i_pos : 0 < Qseq.a k i := Qseq.a_pos k i
  have hm_i_pos : 0 < quadratureMass Qseq p k θ i :=
    div_pos (mul_pos ha_i_pos hp_i_pos) hZ_pos
  have hsc_i : scoreMap p θ a (Qseq.z k i) =
      (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k i, Qseq.z_mem k i⟩ /
        p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ := by
    simp only [scoreMap, Qseq.z_mem k i, ↓reduceDIte]
  rw [hsc_i]
  have hmZ : quadratureMass Qseq p k θ i * quadratureDenom Qseq p k θ =
      Qseq.a k i * p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ :=
    div_mul_cancel₀ _ hZ_pos.ne'
  have hstep :
      fderiv ℝ (quadratureMass Qseq p k) θ (EuclideanSpace.single a 1) i *
          p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ * quadratureDenom Qseq p k θ -
        (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k i, Qseq.z_mem k i⟩ *
          quadratureMass Qseq p k θ i * quadratureDenom Qseq p k θ =
      -(∑ j : Fin (Qseq.n k),
          Qseq.a k j * (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k j, Qseq.z_mem k j⟩) *
        quadratureMass Qseq p k θ i * p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ := by
    linear_combination p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ * hprod_val -
      (fderiv ℝ p θ (EuclideanSpace.single a 1)) ⟨Qseq.z k i, Qseq.z_mem k i⟩ * hmZ
  field_simp [hm_i_pos.ne', hp_i_pos.ne', hZ_pos.ne']
  linarith [hstep]

/-- **Remark 4.4(b), pointwise narrow convergence (`H2`):** Positive quadrature weights satisfy
pointwise narrow convergence at every `θ ∈ D` directly from `Qseq.narrow_tendsto`. -/
theorem ofQuadrature_target {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))}
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (Qseq : QuadratureSeq d Y)
    (θ : EuclideanSpace ℝ (Fin r)) (hθ : θ ∈ D) (η : C(closure Y, ℝ)) :
    let T := FixedSeedTargetSeq.ofQuadrature p hp_diff hp_pos Qseq
    Tendsto
      (fun k ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) := by
  intro T
  have hnum : Tendsto
      (fun k ↦ ∑ i : Fin (Qseq.n k),
        Qseq.a k i * (p θ * η) ⟨Qseq.z k i, Qseq.z_mem k i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) :=
    Qseq.narrow_tendsto (p θ * η)
  have hden : Tendsto (fun k ↦ quadratureDenom Qseq p k θ) atTop (𝓝 (1 : ℝ)) := by
    rw [← hp_prob θ hθ]
    exact Qseq.narrow_tendsto (p θ)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun k ↦ ?_
  change (∑ i : Fin (Qseq.n k),
      Qseq.a k i * (p θ ⟨Qseq.z k i, Qseq.z_mem k i⟩ * η ⟨Qseq.z k i, Qseq.z_mem k i⟩)) /
      quadratureDenom Qseq p k θ =
    ∑ i : Fin (Qseq.n k), quadratureMass Qseq p k θ i * η ⟨Qseq.z k i, Qseq.z_mem k i⟩
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold quadratureMass quadratureDenom
  ring

/-- **Remark 4.4(b), narrow convergence (`eq:discrete-target-uniform`):** Positive quadrature
weights satisfy compact-uniform narrow convergence on every `K ⊆ D`. -/
theorem ofQuadrature_target_unif {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (Qseq : QuadratureSeq d Y)
    (K : Set (EuclideanSpace ℝ (Fin r))) (hK : IsCompact K) (hKD : K ⊆ D)
    (η : C(closure Y, ℝ)) :
    let T := FixedSeedTargetSeq.ofQuadrature p hp_diff hp_pos Qseq
    TendstoUniformlyOn
      (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
      (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) atTop K := by
  intro T
  refine (continuousOn_and_tendstoUniformlyOn_of_continuous_convergence hD
    (fun k θ ↦ ∑ i : Fin (T.n k), T.m k θ i * η ⟨T.z k i, T.z_mem k i⟩)
    (fun θ ↦ ∫ y, densityOn Y (p θ * η) y ∂volume) ?_).2 K hK hKD
  intro θ hθ k_seq hk_top θ_seq hθ_mem hθ_lim
  have hp_tend : Tendsto (fun j ↦ p (θ_seq j)) atTop (𝓝 (p θ)) :=
    (hp_diff.continuousOn.continuousAt (hD.mem_nhds hθ)).tendsto.comp hθ_lim
  have hnum_tend : Tendsto
      (fun j ↦ ∑ i : Fin (Qseq.n (k_seq j)),
        Qseq.a (k_seq j) i * (p (θ_seq j) * η) ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)
      atTop (𝓝 (∫ y, densityOn Y (p θ * η) y ∂volume)) :=
    quadrature_tendsto_of_tendsto Qseq hk_top (hp_tend.mul tendsto_const_nhds)
  have hden_tend : Tendsto (fun j ↦ quadratureDenom Qseq p (k_seq j) (θ_seq j))
      atTop (𝓝 (1 : ℝ)) := by
    rw [← hp_prob θ hθ]
    exact quadrature_tendsto_of_tendsto Qseq hk_top hp_tend
  have hdiv := hnum_tend.div hden_tend one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun j ↦ ?_
  change (∑ i : Fin (Qseq.n (k_seq j)),
      Qseq.a (k_seq j) i * (p (θ_seq j) ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩ *
        η ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩)) /
      quadratureDenom Qseq p (k_seq j) (θ_seq j) =
    ∑ i : Fin (Qseq.n (k_seq j)),
      quadratureMass Qseq p (k_seq j) (θ_seq j) i *
        η ⟨Qseq.z (k_seq j) i, Qseq.z_mem (k_seq j) i⟩
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold quadratureMass quadratureDenom
  ring

/-- **Remark 4.4(b), score convergence (`eq:discrete-score-uniform`):** Positive quadrature
weights satisfy compact-uniform score convergence on every `K ⊆ D`. -/
theorem ofQuadrature_score_unif {d r : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Y)]
    (hY_meas : MeasurableSet Y)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (p : EuclideanSpace ℝ (Fin r) → C(closure Y, ℝ))
    (hp_diff : ContDiffOn ℝ 1 p D)
    (hp_pos : ∀ θ ∈ D, ∀ y : closure Y, 0 < p θ y)
    (hp_prob : ∀ θ ∈ D, ∫ y, densityOn Y (p θ) y ∂volume = 1)
    (Qseq : QuadratureSeq d Y)
    (K : Set (EuclideanSpace ℝ (Fin r))) (hK : IsCompact K) (hKD : K ⊆ D) (a : Fin r) :
    let T := FixedSeedTargetSeq.ofQuadrature p hp_diff hp_pos Qseq
    TendstoUniformlyOn
      (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
        |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
          scoreMap p θ a (T.z k i)|))
      (fun _ ↦ (0 : ℝ)) atTop K := by
  intro T
  refine (continuousOn_and_tendstoUniformlyOn_of_continuous_convergence hD
    (fun k θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (T.n k) ↦
      |fderiv ℝ (T.m k) θ (EuclideanSpace.single a 1) i / T.m k θ i -
        scoreMap p θ a (T.z k i)|))
    (fun _ ↦ (0 : ℝ)) ?_).2 K hK hKD
  intro θ hθ k_seq hk_top θ_seq hθ_mem hθ_lim
  have hp_tend : Tendsto (fun j ↦ p (θ_seq j)) atTop (𝓝 (p θ)) :=
    (hp_diff.continuousOn.continuousAt (hD.mem_nhds hθ)).tendsto.comp hθ_lim
  have hdp_cont : ContinuousOn (fun θ' ↦ fderiv ℝ p θ' (EuclideanSpace.single a 1)) D := by
    have hfd_cont : ContinuousOn (fderiv ℝ p) D :=
      (hp_diff.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).congr
        fun θ' hθ' ↦ (fderivWithin_of_isOpen hD hθ').symm
    exact ((ContinuousLinearMap.apply ℝ (C(closure Y, ℝ)))
      (EuclideanSpace.single a 1)).continuous.comp_continuousOn hfd_cont
  have hdp_tend : Tendsto (fun j ↦ fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1))
      atTop (𝓝 (fderiv ℝ p θ (EuclideanSpace.single a 1))) :=
    (hdp_cont.continuousAt (hD.mem_nhds hθ)).tendsto.comp hθ_lim
  have hnum_tend : Tendsto
      (fun j ↦ ∑ l : Fin (Qseq.n (k_seq j)),
        Qseq.a (k_seq j) l *
          (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1))
            ⟨Qseq.z (k_seq j) l, Qseq.z_mem (k_seq j) l⟩)
      atTop (𝓝 (0 : ℝ)) := by
    rw [← integral_densityOn_fderiv_eq_zero hY_meas hD p hp_diff hp_prob hθ
      (EuclideanSpace.single a 1)]
    exact quadrature_tendsto_of_tendsto Qseq hk_top hdp_tend
  have hden_tend : Tendsto (fun j ↦ quadratureDenom Qseq p (k_seq j) (θ_seq j))
      atTop (𝓝 (1 : ℝ)) := by
    rw [← hp_prob θ hθ]
    exact quadrature_tendsto_of_tendsto Qseq hk_top hp_tend
  have hquot_tend : Tendsto
      (fun j ↦ |-(∑ l : Fin (Qseq.n (k_seq j)),
          Qseq.a (k_seq j) l *
            (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1))
              ⟨Qseq.z (k_seq j) l, Qseq.z_mem (k_seq j) l⟩) /
        quadratureDenom Qseq p (k_seq j) (θ_seq j)|)
      atTop (𝓝 0) := by
    have h1 := (hnum_tend.neg.div hden_tend one_ne_zero).abs
    simpa only [Pi.div_apply, neg_zero, zero_div, abs_zero] using h1
  refine hquot_tend.congr fun j ↦ ?_
  have hconst : ∀ i : Fin (T.n (k_seq j)),
      |fderiv ℝ (T.m (k_seq j)) (θ_seq j) (EuclideanSpace.single a 1) i /
        T.m (k_seq j) (θ_seq j) i - scoreMap p (θ_seq j) a (T.z (k_seq j) i)| =
      |-(∑ l : Fin (Qseq.n (k_seq j)),
          Qseq.a (k_seq j) l *
            (fderiv ℝ p (θ_seq j) (EuclideanSpace.single a 1))
              ⟨Qseq.z (k_seq j) l, Qseq.z_mem (k_seq j) l⟩) /
        quadratureDenom Qseq p (k_seq j) (θ_seq j)| := fun i ↦
    congrArg abs (fderiv_quadratureMass_div_sub_score hD Qseq p hp_diff hp_pos
      (k_seq j) (hθ_mem j) a i)
  simp_rw [hconst]
  exact (Finset.sup'_const Finset.univ_nonempty _).symm

end NaturalTargetDiscretisations

end LaguerreLaplacian.Derivatives

end
