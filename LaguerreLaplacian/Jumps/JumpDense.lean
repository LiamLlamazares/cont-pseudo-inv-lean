/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase4External
public import LaguerreLaplacian.Jumps.Forms
public import LaguerreLaplacian.Jumps.JumpStructure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Density Away from Junctions and Tear Boundary (`lem:jump-dense`)

Complete, sorry-free proof of **Lemma B.3 (`lem:jump-dense`,
`appendices/liftedHessians.tex:401-450`)**: `lem_jump_dense_of_struct` for an arbitrary
`JumpStructureProps`, and the main theorem `lem_jump_dense`.

Proof stages following `appendices/liftedHessians.tex:408-450`:
1. **Truncation (Stage A):** `clamp M u → u` in `L²(μ)` and `Q` via `ext_sobolevH1_truncation`
   and Lebesgue-point trace commutation (`ext_lipschitz_domain_trace_gauss_green`).
2. **Zero-capacity cutoffs (Stage B):** compact `Z = J ∪ ∂Σ` with `σ`-finite `μHE[d-2]`-measure
   admits smooth cutoffs `ζ_j ∈ C_c^∞(ℝ^d; [0, 1])` equal to `1` on an open neighbourhood
   `O_j ⊇ Z` with `‖∇ζ_j‖_{L²} ≤ 1/j` (built directly from `ext_ziemer_zero_capacity` +
   `ContDiffBump` + `Real.smoothTransition`, without needing `ext_mollify_lipschitz`), yielding
   `(1 - ζ_j) u_M → u_M`.
3. **Componentwise Lipschitz pullback & finite chart trace bound (Stage C):** bi-Lipschitz
   pullback between `Ω_l` and Lipschitz `int Y_l` (`ext_sobolevH1_bilipschitz_comp` +
   `ext_lipschitz_domain_smooth_approx`), multiplication by `1 - ζ_j`, and `L²` trace convergence
   on a finite `C^{1,1}` chart cover of the compact set `Σ \ O_j`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace
open LaguerreLaplacian.Framework

namespace LaguerreLaplacian

/-! ## Section 1: Weak-Gradient Algebra, Product Rule, Disjoint Gluing, and Trace Helpers -/

section WeakGradAndTraces

private lemma one_le_infty_withTop : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 f :=
  hf.of_le one_le_infty_withTop

private lemma hasWeakGradientOn_mono_open {d : ℕ}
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
  rw [hl, hr, h1]

private lemma hasWeakGradientOn_congr_ae {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f₁ =ᵐ[volume.restrict (U : Set _)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (U : Set _)] g₂)
    (h : HasWeakGradientOn U f₁ g₁) :
    HasWeakGradientOn U f₂ g₂ := by
  refine ⟨h.1.ae_eq hf, h.2.1.ae_eq hg, fun ψ => ?_⟩
  have hl : ∫ x in (U : Set _), ⟪g₂ x, ψ x⟫ ∂volume = ∫ x in (U : Set _), ⟪g₁ x, ψ x⟫ ∂volume :=
    integral_congr_ae (hg.mono fun x hx => by dsimp only; rw [hx])
  have hr : ∫ x in (U : Set _), f₂ x * vecDiv ψ x ∂volume =
      ∫ x in (U : Set _), f₁ x * vecDiv ψ x ∂volume :=
    integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx])
  rw [hl, hr, h.2.2 ψ]

private lemma hasWeakGradientOn_add {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasWeakGradientOn U f₁ g₁) (h₂ : HasWeakGradientOn U f₂ g₂) :
    HasWeakGradientOn U (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ψ => ?_⟩
  have hψ_mem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set _)) :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  have hdiv_mem : MemLp (vecDiv (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 2
      (volume.restrict (U : Set _)) :=
    ((continuous_vecDiv (ψ.contDiff.of_le one_le_infty_withTop)).memLp_of_hasCompactSupport
      (hasCompactSupport_vecDiv ψ.hasCompactSupport)).mono_measure Measure.restrict_le_self
  have hl : ∫ x in (U : Set _), ⟪g₁ x + g₂ x, ψ x⟫ ∂volume =
      (∫ x in (U : Set _), ⟪g₁ x, ψ x⟫ ∂volume) + ∫ x in (U : Set _), ⟪g₂ x, ψ x⟫ ∂volume := by
    simp_rw [inner_add_left]
    exact integral_add (memLp_integrable_inner h₁.2.1 hψ_mem) (memLp_integrable_inner h₂.2.1 hψ_mem)
  have hr : ∫ x in (U : Set _), (f₁ x + f₂ x) * vecDiv ψ x ∂volume =
      (∫ x in (U : Set _), f₁ x * vecDiv ψ x ∂volume) +
      ∫ x in (U : Set _), f₂ x * vecDiv ψ x ∂volume := by
    simp_rw [add_mul]
    exact integral_add (h₁.1.integrable_mul hdiv_mem) (h₂.1.integrable_mul hdiv_mem)
  rw [hl, hr, h₁.2.2 ψ, h₂.2.2 ψ]; ring

private lemma hasWeakGradientOn_sub {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasWeakGradientOn U f₁ g₁) (h₂ : HasWeakGradientOn U f₂ g₂) :
    HasWeakGradientOn U (fun x => f₁ x - f₂ x) (fun x => g₁ x - g₂ x) := by
  refine ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun ψ => ?_⟩
  have hψ_mem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set _)) :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  have hdiv_mem : MemLp (vecDiv (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 2
      (volume.restrict (U : Set _)) :=
    ((continuous_vecDiv (ψ.contDiff.of_le one_le_infty_withTop)).memLp_of_hasCompactSupport
      (hasCompactSupport_vecDiv ψ.hasCompactSupport)).mono_measure Measure.restrict_le_self
  have hl : ∫ x in (U : Set _), ⟪g₁ x - g₂ x, ψ x⟫ ∂volume =
      (∫ x in (U : Set _), ⟪g₁ x, ψ x⟫ ∂volume) - ∫ x in (U : Set _), ⟪g₂ x, ψ x⟫ ∂volume := by
    simp_rw [inner_sub_left]
    exact integral_sub (memLp_integrable_inner h₁.2.1 hψ_mem) (memLp_integrable_inner h₂.2.1 hψ_mem)
  have hr : ∫ x in (U : Set _), (f₁ x - f₂ x) * vecDiv ψ x ∂volume =
      (∫ x in (U : Set _), f₁ x * vecDiv ψ x ∂volume) -
      ∫ x in (U : Set _), f₂ x * vecDiv ψ x ∂volume := by
    simp_rw [sub_mul]
    exact integral_sub (h₁.1.integrable_mul hdiv_mem) (h₂.1.integrable_mul hdiv_mem)
  rw [hl, hr, h₁.2.2 ψ, h₂.2.2 ψ]; ring

private lemma vecDiv_smul_eq {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 1 η)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiff ℝ 1 ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y => η y • ψ y) x = η x * vecDiv ψ x + ⟪gradient η x, ψ x⟫ := by
  rw [vecDiv_eq_sum_fderiv, vecDiv_eq_sum_fderiv]
  have hηd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero).differentiableAt
  have hψd : DifferentiableAt ℝ ψ x := (hψ.differentiable one_ne_zero).differentiableAt
  have hfd : fderiv ℝ (fun y => η y • ψ y) x =
      η x • fderiv ℝ ψ x + (fderiv ℝ η x).smulRight (ψ x) :=
    (hηd.hasFDerivAt.smul hψd.hasFDerivAt).fderiv
  have hgrad_coord : ∀ i : Fin d,
      fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ)) = (gradient η x).ofLp i := by
    intro i
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hηd.hasGradientAt
    rw [h1.fderiv, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  have hinner : ⟪gradient η x, ψ x⟫ =
      ∑ i : Fin d, (gradient η x).ofLp i * (ψ x).ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hfd, hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hgrad_coord i]

/-- Product rule for weak gradients against a smooth compactly supported scalar function `η`. -/
private lemma hasWeakGradientOn_mul_smooth {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakGradientOn U u g)
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_diff : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) :
    HasWeakGradientOn U (fun x => η x * u x) (fun x => η x • g x + u x • gradient η x) := by
  have hη1 : ContDiff ℝ 1 η := contDiff_one_of_infty hη_diff
  have hη_cont : Continuous η := hη1.continuous
  obtain ⟨Cη, hCη⟩ := hη_cont.bounded_above_of_compact_support hη_supp
  have hgrad_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hη1.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient η) :=
    HasCompactSupport.of_support_subset_isCompact hη_supp fun x hx => by
      by_contra hnot
      exact hx (by rw [gradient, fderiv_eq_zero_of_notMem_tsupport hnot, map_zero])
  obtain ⟨Cg, hCg⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_supp
  have hηu_mem : MemLp (fun x => η x * u x) 2 (volume.restrict (U : Set _)) := by
    refine (hu.1.norm.const_mul (max Cη 0)).mono'
      (hη_cont.aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (η x), ← Real.norm_eq_abs (u x)]
    exact mul_le_mul_of_nonneg_right ((hCη x).trans (le_max_left Cη 0)) (norm_nonneg _)
  have hηg_mem : MemLp (fun x => η x • g x) 2 (volume.restrict (U : Set _)) := by
    refine (hu.2.1.norm.const_mul (max Cη 0)).mono'
      (hη_cont.aestronglyMeasurable.smul hu.2.1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hCη x).trans (le_max_left Cη 0)) (norm_nonneg _)
  have hugrad_mem : MemLp (fun x => u x • gradient η x) 2 (volume.restrict (U : Set _)) := by
    refine (hu.1.norm.const_mul (max Cg 0)).mono'
      (hu.1.aestronglyMeasurable.smul hgrad_cont.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hCg x).trans (le_max_left Cg 0)) (norm_nonneg _)
  have hsum_mem : MemLp (fun x => η x • g x + u x • gradient η x) 2
      (volume.restrict (U : Set _)) :=
    (hηg_mem.add hugrad_mem).ae_eq (ae_of_all _ fun _ => rfl)
  refine ⟨hηu_mem, hsum_mem, fun ψ => ?_⟩
  have hηψ_cd : ContDiff ℝ ∞ (fun x => η x • ψ x) := hη_diff.smul ψ.contDiff
  have hηψ_supp_sub : Function.support (fun x => η x • ψ x) ⊆ tsupport (ψ : _ → _) :=
    fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0]))
  have hηψ_supp : HasCompactSupport (fun x => η x • ψ x) :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hηψ_supp_sub
  have hηψ_ts : tsupport (fun x => η x • ψ x) ⊆ (U : Set _) :=
    (closure_minimal hηψ_supp_sub (isClosed_tsupport _)).trans ψ.tsupport_subset
  let ηψ : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x => η x • ψ x
      contDiff' := hηψ_cd
      hasCompactSupport' := hηψ_supp
      tsupport_subset' := hηψ_ts }
  have hηψ_coe : (ηψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x => η x • ψ x := rfl
  have htest := hu.2.2 ηψ
  have hψ1 : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    contDiff_one_of_infty ψ.contDiff
  have hψ_mem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set _)) :=
    (hψ1.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  have hdiv_mem : MemLp (vecDiv (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 2
      (volume.restrict (U : Set _)) :=
    ((continuous_vecDiv hψ1).memLp_of_hasCompactSupport
      (hasCompactSupport_vecDiv ψ.hasCompactSupport)).mono_measure Measure.restrict_le_self
  have hint1 : Integrable (fun x => (η x * u x) * vecDiv ψ x) (volume.restrict (U : Set _)) :=
    hηu_mem.integrable_mul hdiv_mem
  have hint2 : Integrable (fun x => ⟪u x • gradient η x, ψ x⟫) (volume.restrict (U : Set _)) :=
    memLp_integrable_inner hugrad_mem hψ_mem
  have hint3 : Integrable (fun x => ⟪η x • g x, ψ x⟫) (volume.restrict (U : Set _)) :=
    memLp_integrable_inner hηg_mem hψ_mem
  have hL : ∫ x in (U : Set _), ⟪g x, ηψ x⟫ ∂volume =
      ∫ x in (U : Set _), ⟪η x • g x, ψ x⟫ ∂volume := by
    rw [hηψ_coe]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_smul_left]
  have hR : ∫ x in (U : Set _), u x * vecDiv ηψ x ∂volume =
      (∫ x in (U : Set _), (η x * u x) * vecDiv ψ x ∂volume) +
      ∫ x in (U : Set _), ⟪u x • gradient η x, ψ x⟫ ∂volume := by
    rw [hηψ_coe, ← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [vecDiv_smul_eq hη1 hψ1 x, real_inner_smul_left]
    ring
  rw [hL, hR] at htest
  have hgoal : ∫ x in (U : Set _), ⟪η x • g x + u x • gradient η x, ψ x⟫ ∂volume =
      (∫ x in (U : Set _), ⟪η x • g x, ψ x⟫ ∂volume) +
      ∫ x in (U : Set _), ⟪u x • gradient η x, ψ x⟫ ∂volume := by
    rw [← integral_add hint3 hint2]
    refine integral_congr_ae (ae_of_all _ fun x => inner_add_left _ _ _)
  rw [hgoal]
  linarith

private lemma memLp_restrict_iUnion_fin {d k : ℕ} {E : Type} [NormedAddCommGroup E]
    {U : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → E}
    (h : ∀ l, MemLp f 2 (volume.restrict (U l))) :
    MemLp f 2 (volume.restrict (⋃ l, U l)) := by
  have hfin : ∀ s : Finset (Fin k), MemLp f 2 (volume.restrict (⋃ l ∈ s, U l)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert]
      exact ((h a).add_measure ih).mono_measure (Measure.restrict_union_le _ _)
  have hEq : (⋃ l, U l) = ⋃ l ∈ (Finset.univ : Finset (Fin k)), U l := by simp
  rw [hEq]
  exact hfin Finset.univ

/-- Gluing `HasWeakGradientOn` across finitely many pairwise disjoint open sets `U l` (`l : Fin k`)
whose union is `W`. -/
private lemma hasWeakGradientOn_iUnion_disjoint {d k : ℕ}
    {U : Fin k → Opens (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise (fun i j => Disjoint (U i : Set (EuclideanSpace ℝ (Fin d))) (U j : Set _)))
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = ⋃ l, (U l : Set _))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ l, HasWeakGradientOn (U l) f g) :
    HasWeakGradientOn W f g := by
  have hfW : MemLp f 2 (volume.restrict (W : Set _)) := by
    rw [hW]; exact memLp_restrict_iUnion_fin (fun l => (h l).1)
  have hgW : MemLp g 2 (volume.restrict (W : Set _)) := by
    rw [hW]; exact memLp_restrict_iUnion_fin (fun l => (h l).2.1)
  refine ⟨hfW, hgW, fun ψ => ?_⟩
  have hψ_split : ∀ l : Fin k, ∃ ψl : 𝓓(U l, EuclideanSpace ℝ (Fin d)),
      (ψl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (U l : Set _).indicator (ψ : _ → _) := by
    intro l
    let fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      (U l : Set _).indicator (ψ : _ → _)
    have hK_cl : IsClosed (tsupport (ψ : _ → _) ∩ (U l : Set _)) := by
      have heq : tsupport (ψ : _ → _) ∩ (U l : Set _) =
          tsupport (ψ : _ → _) \ ⋃ (m : Fin k) (_ : m ≠ l), (U m : Set _) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
        constructor
        · rintro ⟨hxK, hxl⟩
          exact ⟨hxK, fun m hml hxm => Set.disjoint_left.mp (hdisj hml.symm) hxl hxm⟩
        · rintro ⟨hxK, hnot⟩
          have hxW : x ∈ (W : Set _) := ψ.tsupport_subset hxK
          rw [hW, Set.mem_iUnion] at hxW
          obtain ⟨m, hxm⟩ := hxW
          by_cases hml : m = l
          · subst hml; exact ⟨hxK, hxm⟩
          · exact absurd hxm (hnot m hml)
      rw [heq]
      exact (isClosed_tsupport _).sdiff (isOpen_iUnion fun m => isOpen_iUnion fun _ => (U m).isOpen)
    have hcd : ContDiff ℝ ∞ fn := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxl : x ∈ (U l : Set _)
      · have hev : fn =ᶠ[𝓝 x] (ψ : _ → _) :=
          Filter.mem_of_superset ((U l).isOpen.mem_nhds hxl) fun y hy => Set.indicator_of_mem hy _
        exact ψ.contDiff.contDiffAt.congr_of_eventuallyEq hev
      · have hnotK : x ∉ tsupport (ψ : _ → _) ∩ (U l : Set _) := fun hx => hxl hx.2
        have hopen : IsOpen (tsupport (ψ : _ → _) ∩ (U l : Set _))ᶜ := hK_cl.isOpen_compl
        have hev : fn =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hnotK] with y hy
          by_cases hyl : y ∈ (U l : Set _)
          · have hnot_ts : y ∉ tsupport (ψ : _ → _) := fun hts => hy ⟨hts, hyl⟩
            simp [fn, Set.indicator_of_mem hyl, image_eq_zero_of_notMem_tsupport hnot_ts]
          · simp [fn, Set.indicator_of_notMem hyl]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hts_sub : tsupport fn ⊆ tsupport (ψ : _ → _) ∩ (U l : Set _) := by
      refine closure_minimal ?_ hK_cl
      intro x hx
      rw [Function.mem_support] at hx
      dsimp only [fn] at hx
      by_cases hxl : x ∈ (U l : Set _)
      · rw [Set.indicator_of_mem hxl] at hx
        exact ⟨subset_tsupport _ hx, hxl⟩
      · exact absurd (Set.indicator_of_notMem hxl _) hx
    have hsupp : HasCompactSupport fn :=
      HasCompactSupport.of_support_subset_isCompact
        (ψ.hasCompactSupport.of_isClosed_subset hK_cl Set.inter_subset_left)
        (subset_closure.trans hts_sub)
    exact ⟨⟨fn, hcd, hsupp, hts_sub.trans Set.inter_subset_right⟩, rfl⟩
  choose ψl hψl using hψ_split
  have hsum_ψ : ∀ x, ψ x = ∑ l : Fin k, ψl l x := by
    intro x
    by_cases hxW : x ∈ (W : Set _)
    · rw [hW, Set.mem_iUnion] at hxW
      obtain ⟨l₀, hl₀⟩ := hxW
      rw [Finset.sum_eq_single l₀]
      · simp [hψl l₀, Set.indicator_of_mem hl₀]
      · intro l _ hll₀
        have hnot : x ∉ (U l : Set _) := Set.disjoint_right.mp (hdisj hll₀) hl₀
        simp [hψl l, Set.indicator_of_notMem hnot]
      · intro hl₀'; exact absurd (Finset.mem_univ l₀) hl₀'
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hts => hxW (ψ.tsupport_subset hts)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : x ∉ (U l : Set _) := fun hxl => hxW (hW ▸ Set.mem_iUnion.mpr ⟨l, hxl⟩)
      simp [hψl l, Set.indicator_of_notMem hnot]
  have hsum_div : ∀ x, vecDiv ψ x = ∑ l : Fin k, vecDiv (ψl l) x := by
    intro x
    have hfun : (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun y => ∑ l : Fin k, ψl l y := funext hsum_ψ
    rw [hfun]
    simp only [vecDiv_eq_sum_fderiv]
    have hfd : fderiv ℝ (fun y => ∑ l : Fin k, ψl l y) x =
        ∑ l : Fin k, fderiv ℝ (ψl l) x :=
      fderiv_fun_sum fun l _ =>
        ((contDiff_one_of_infty (ψl l).contDiff).differentiable one_ne_zero).differentiableAt
    rw [hfd]
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
    exact Finset.sum_comm
  have hl_sum : ∫ x in (W : Set _), ⟪g x, ψ x⟫ ∂volume =
      ∑ l : Fin k, ∫ x in (U l : Set _), ⟪g x, ψl l x⟫ ∂volume := by
    have h1 : ∀ l, ∫ x in (W : Set _), ⟪g x, ψl l x⟫ ∂volume =
        ∫ x in (U l : Set _), ⟪g x, ψl l x⟫ ∂volume := fun l => by
      have hsub : (U l : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _) := by
        rw [hW]; exact Set.subset_iUnion (fun m => (U m).carrier) l
      have hW' : ∫ x in (W : Set _), ⟪g x, ψl l x⟫ ∂volume = ∫ x, ⟪g x, ψl l x⟫ ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun hm => hx (hsub ((ψl l).tsupport_subset hm)),
            inner_zero_right]
      have hU' : ∫ x in (U l : Set _), ⟪g x, ψl l x⟫ ∂volume = ∫ x, ⟪g x, ψl l x⟫ ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun hm => hx ((ψl l).tsupport_subset hm),
            inner_zero_right]
      rw [hW', hU']
    simp_rw [← h1]
    have heq : (fun x => ⟪g x, ψ x⟫) = fun x => ∑ l : Fin k, ⟪g x, ψl l x⟫ := by
      ext x; rw [hsum_ψ x, inner_sum]
    rw [heq]
    exact integral_finsetSum Finset.univ fun l _ =>
      memLp_integrable_inner hgW
        (((ψl l).contDiff.continuous.memLp_of_hasCompactSupport
          (ψl l).hasCompactSupport).mono_measure Measure.restrict_le_self)
  have hr_sum : ∫ x in (W : Set _), f x * vecDiv ψ x ∂volume =
      ∑ l : Fin k, ∫ x in (U l : Set _), f x * vecDiv (ψl l) x ∂volume := by
    have h1 : ∀ l, ∫ x in (W : Set _), f x * vecDiv (ψl l) x ∂volume =
        ∫ x in (U l : Set _), f x * vecDiv (ψl l) x ∂volume := fun l => by
      have hsub : (U l : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _) := by
        rw [hW]; exact Set.subset_iUnion (fun m => (U m).carrier) l
      have hW' : ∫ x in (W : Set _), f x * vecDiv (ψl l) x ∂volume =
          ∫ x, f x * vecDiv (ψl l) x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [vecDiv_eq_zero_of_notMem_tsupport fun hm => hx (hsub ((ψl l).tsupport_subset hm)),
            mul_zero]
      have hU' : ∫ x in (U l : Set _), f x * vecDiv (ψl l) x ∂volume =
          ∫ x, f x * vecDiv (ψl l) x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [vecDiv_eq_zero_of_notMem_tsupport fun hm => hx ((ψl l).tsupport_subset hm),
            mul_zero]
      rw [hW', hU']
    simp_rw [← h1]
    have heq : (fun x => f x * vecDiv ψ x) = fun x => ∑ l : Fin k, f x * vecDiv (ψl l) x := by
      ext x; rw [hsum_div x, Finset.mul_sum]
    rw [heq]
    exact integral_finsetSum Finset.univ fun l _ =>
      have hdiv : MemLp (vecDiv (ψl l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 2
          (volume.restrict (W : Set _)) :=
        ((continuous_vecDiv (contDiff_one_of_infty (ψl l).contDiff)).memLp_of_hasCompactSupport
          (hasCompactSupport_vecDiv (ψl l).hasCompactSupport)).mono_measure
            Measure.restrict_le_self
      hfW.integrable_mul hdiv
  rw [hl_sum, hr_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => (h l).2.2 (ψl l)

/-- At a Lebesgue point `x` of `u` on `U` where `ball x r ∩ U` has positive finite volume for small
`r`, composing `u` with a globally Lipschitz map `Φ` commutes with `sideTrace`. -/
private lemma sideTrace_comp_lipschitz_of_lebesgue {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hvol : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < volume (Metric.ball x r ∩ U) ∧ volume (Metric.ball x r ∩ U) < ⊤)
    (hleb : Tendsto (fun r => ⨍ y in Metric.ball x r ∩ U, |u y - sideTrace U u x| ∂volume)
      (𝓝[>] 0) (𝓝 0))
    (hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn u (Metric.ball x r ∩ U) volume)
    {Φ : ℝ → ℝ} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) :
    sideTrace U (fun y => Φ (u y)) x = Φ (sideTrace U u x) := by
  set c := sideTrace U u x
  have htend : Tendsto (fun r => ⨍ y in Metric.ball x r ∩ U, Φ (u y) ∂volume)
      (𝓝[>] 0) (𝓝 (Φ c)) := by
    rw [Metric.tendsto_nhds]
    have hmul : Tendsto
        (fun r => (L : ℝ) * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume) (𝓝[>] 0) (𝓝 0) := by
      simpa using hleb.const_mul (L : ℝ)
    intro ε hε
    have hsmall : ∀ᶠ r in 𝓝[>] 0,
        (L : ℝ) * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume < ε :=
      (Metric.tendsto_nhds.mp hmul ε hε).mono fun r hr => by
        have hnn : 0 ≤ (L : ℝ) * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume := by
          rw [average_eq, smul_eq_mul]
          exact mul_nonneg L.coe_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (integral_nonneg fun _ => abs_nonneg _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr
        exact hr
    filter_upwards [hvol, hint, hsmall] with r ⟨hpos, hlt⟩ hr_int hr_small
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ U)) := ⟨by simp [hlt]⟩
    have hvol_pos : 0 < (volume (Metric.ball x r ∩ U)).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt.ne
    have hΦ_int : Integrable (fun y => Φ (u y)) (volume.restrict (Metric.ball x r ∩ U)) := by
      have hdom : Integrable (fun y => (L : ℝ) * |u y - c| + |Φ c|)
          (volume.restrict (Metric.ball x r ∩ U)) :=
        ((hr_int.sub (integrable_const c)).abs.const_mul (L : ℝ)).add (integrable_const _)
      refine hdom.mono' (hΦ.continuous.comp_aestronglyMeasurable hr_int.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      have hlip : |Φ (u y) - Φ c| ≤ (L : ℝ) * |u y - c| := by
        simpa [Real.dist_eq] using hΦ.dist_le_mul (u y) c
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (Φ (u y)) (Φ c)]
    have hsub_avg :
        (⨍ y in Metric.ball x r ∩ U, Φ (u y) ∂volume) - Φ c =
          (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
            ∫ y in Metric.ball x r ∩ U, (Φ (u y) - Φ c) ∂volume := by
      rw [average_eq, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        integral_sub hΦ_int (integrable_const (Φ c)), integral_const,
        Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul]
    have habs_le : |(⨍ y in Metric.ball x r ∩ U, Φ (u y) ∂volume) - Φ c| ≤
        (L : ℝ) * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume := by
      rw [hsub_avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le),
        average_eq, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
      calc (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              |∫ y in Metric.ball x r ∩ U, (Φ (u y) - Φ c) ∂volume|
          ≤ (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, |Φ (u y) - Φ c| ∂volume := by
            gcongr
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun y => Φ (u y) - Φ c) (μ := volume.restrict (Metric.ball x r ∩ U))
        _ ≤ (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, (L : ℝ) * |u y - c| ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
            refine integral_mono (hΦ_int.sub (integrable_const _)).abs
              ((hr_int.sub (integrable_const c)).abs.const_mul (L : ℝ)) fun y => ?_
            simpa [Real.dist_eq] using hΦ.dist_le_mul (u y) c
        _ = (L : ℝ) * ((volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, |u y - c| ∂volume) := by
            rw [integral_const_mul]; ring
    rw [Real.dist_eq]
    exact habs_le.trans_lt hr_small
  exact htend.limUnder_eq

/-- At a Lebesgue point `x` of bounded `u` on open `U`, multiplying `u` by a continuous function
`η` commutes with `sideTrace`. -/
private lemma sideTrace_mul_continuous_of_lebesgue {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ y ∂volume.restrict U, |u y| ≤ M)
    (hvol : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < volume (Metric.ball x r ∩ U) ∧ volume (Metric.ball x r ∩ U) < ⊤)
    (hleb : Tendsto (fun r => ⨍ y in Metric.ball x r ∩ U, |u y - sideTrace U u x| ∂volume)
      (𝓝[>] 0) (𝓝 0))
    (hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn u (Metric.ball x r ∩ U) volume)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : Continuous η) :
    sideTrace U (fun y => η y * u y) x = η x * sideTrace U u x := by
  set c := sideTrace U u x
  have htend : Tendsto (fun r => ⨍ y in Metric.ball x r ∩ U, η y * u y ∂volume)
      (𝓝[>] 0) (𝓝 (η x * c)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hη_close⟩ := Metric.continuousAt_iff.mp hη.continuousAt
      (ε / (2 * (M + 1))) (by positivity)
    have hmul : Tendsto
        (fun r => |η x| * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume) (𝓝[>] 0) (𝓝 0) := by
      simpa using hleb.const_mul |η x|
    have hsmall : ∀ᶠ r in 𝓝[>] 0,
        |η x| * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume < ε / 2 :=
      (Metric.tendsto_nhds.mp hmul (ε / 2) (half_pos hε)).mono fun r hr => by
        have hnn : 0 ≤ |η x| * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume := by
          rw [average_eq, smul_eq_mul]
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (integral_nonneg fun _ => abs_nonneg _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr
        exact hr
    filter_upwards [hvol, hint, hsmall, Ioo_mem_nhdsGT hδ] with r ⟨hpos, hlt⟩ hr_int hr_small hr_δ
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ U)) := ⟨by simp [hlt]⟩
    have hvol_pos : 0 < (volume (Metric.ball x r ∩ U)).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt.ne
    have hmeas_s : MeasurableSet (Metric.ball x r ∩ U) :=
      Metric.isOpen_ball.measurableSet.inter hU.measurableSet
    have hηu_int : Integrable (fun y => η y * u y) (volume.restrict (Metric.ball x r ∩ U)) := by
      refine (integrable_const ((|η x| + ε / (2 * (M + 1))) * M)).mono'
        (hη.aestronglyMeasurable.mul hr_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hmeas_s,
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hu_bd] with y hy hbd
      have h1 : |η y - η x| < ε / (2 * (M + 1)) := by
        simpa [Real.dist_eq] using hη_close (lt_trans (Metric.mem_ball.mp hy.1) hr_δ.2)
      have h2 : |η y| ≤ |η x| + ε / (2 * (M + 1)) := by
        linarith [abs_sub_abs_le_abs_sub (η y) (η x)]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h2 hbd (abs_nonneg _) (by positivity)
    have hsub_avg :
        (⨍ y in Metric.ball x r ∩ U, η y * u y ∂volume) - η x * c =
          (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
            ∫ y in Metric.ball x r ∩ U, (η y * u y - η x * c) ∂volume := by
      rw [average_eq, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        integral_sub hηu_int (integrable_const (η x * c)), integral_const,
        Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul]
    have hdom_int : Integrable (fun y => ε / (2 * (M + 1)) * M + |η x| * |u y - c|)
        (volume.restrict (Metric.ball x r ∩ U)) :=
      (integrable_const _).add ((hr_int.sub (integrable_const c)).abs.const_mul |η x|)
    have habs_le : |(⨍ y in Metric.ball x r ∩ U, η y * u y ∂volume) - η x * c| ≤
        ε / (2 * (M + 1)) * M + |η x| * ⨍ y in Metric.ball x r ∩ U, |u y - c| ∂volume := by
      rw [hsub_avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le),
        average_eq, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
      calc (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              |∫ y in Metric.ball x r ∩ U, (η y * u y - η x * c) ∂volume|
          ≤ (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, |η y * u y - η x * c| ∂volume := by
            gcongr
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun y => η y * u y - η x * c) (μ := volume.restrict (Metric.ball x r ∩ U))
        _ ≤ (volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, (ε / (2 * (M + 1)) * M + |η x| * |u y - c|) ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
            refine integral_mono_ae (hηu_int.sub (integrable_const _)).abs hdom_int ?_
            filter_upwards [ae_restrict_mem hmeas_s,
              ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hu_bd] with y hy hbd
            have h1 : |η y - η x| < ε / (2 * (M + 1)) := by
              simpa [Real.dist_eq] using hη_close (lt_trans (Metric.mem_ball.mp hy.1) hr_δ.2)
            have hsplit : η y * u y - η x * c = (η y - η x) * u y + η x * (u y - c) := by ring
            rw [hsplit]
            calc |(η y - η x) * u y + η x * (u y - c)|
                ≤ |(η y - η x) * u y| + |η x * (u y - c)| := abs_add_le _ _
              _ = |η y - η x| * |u y| + |η x| * |u y - c| := by rw [abs_mul, abs_mul]
              _ ≤ ε / (2 * (M + 1)) * M + |η x| * |u y - c| := by
                  gcongr
        _ = ε / (2 * (M + 1)) * M + |η x| * ((volume (Metric.ball x r ∩ U)).toReal⁻¹ *
              ∫ y in Metric.ball x r ∩ U, |u y - c| ∂volume) := by
            have hsub_int : Integrable (fun y => |η x| * |u y - c|)
                (volume.restrict (Metric.ball x r ∩ U)) :=
              (hr_int.sub (integrable_const c)).abs.const_mul |η x|
            rw [integral_add (integrable_const _) hsub_int,
              integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
              integral_const_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
            ring
    have hfirst : ε / (2 * (M + 1)) * M < ε / 2 := by
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [Real.dist_eq]
    linarith
  exact htend.limUnder_eq

end WeakGradAndTraces

/-! ## Section 2: Tear Lebesgue Points, Energy Bounds, and Stage A (Truncation) -/

section TearLebesgueAndTruncation

private lemma exists_pos_lower_bound_norm_jumpGradPhi {d k : ℕ} (g : TearGeometry d k) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y, δ ≤ ‖g.jumpGradPhi x‖ := by
  have hpair : ∀ i j : Fin k, i ≠ j → ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ g.Y i, ∀ q ∈ g.Y j, δ ≤ ‖q - p‖ := by
    intro i j hij
    by_cases hne : (g.Y i ×ˢ g.Y j).Nonempty
    · have hcomp : IsCompact (g.Y i ×ˢ g.Y j) := (g.isCompact_Y i).prod (g.isCompact_Y j)
      have hcont : ContinuousOn (fun pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ‖pq.2 - pq.1‖) (g.Y i ×ˢ g.Y j) :=
        (continuous_snd.sub continuous_fst).norm.continuousOn
      obtain ⟨⟨p₀, q₀⟩, hpq₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
      have hne0 : q₀ ≠ p₀ := fun heq =>
        Set.disjoint_left.mp (g.disjoint_Y hij) hpq₀.1 (heq ▸ hpq₀.2)
      refine ⟨‖q₀ - p₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne0), fun p hp q hq =>
        isMinOn_iff.mp hmin (p, q) ⟨hp, hq⟩⟩
    · refine ⟨1, zero_lt_one, fun p hp q hq => absurd ⟨⟨p, q⟩, hp, hq⟩ hne⟩
  choose δpair hδpair_pos hδpair_le using fun p : { pq : Fin k × Fin k // pq.1 ≠ pq.2 } =>
    hpair p.1.1 p.1.2 p.2
  classical
  let s : Finset (Fin k × Fin k) := Finset.univ.filter fun pq => pq.1 ≠ pq.2
  by_cases hs : s.Nonempty
  · let δmin : ℝ := s.inf' hs fun pq =>
      if h : pq.1 ≠ pq.2 then δpair ⟨pq, h⟩ else 1
    have hδmin_pos : 0 < δmin := by
      rw [Finset.lt_inf'_iff]
      intro pq hpq
      have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
      split_ifs
      exact hδpair_pos ⟨pq, hne⟩
    refine ⟨δmin, hδmin_pos, fun x hx => ?_⟩
    set S_act := activeClosures g.G g.Y x
    have hne_act : S_act.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    set i := S_act.min' hne_act
    set j := S_act.max' hne_act
    have hij : i < j := by
      have hcard : 2 ≤ S_act.card := g.two_closures_of_mem_tear x hx.1
      have hne_ij : i ≠ j := by
        intro heq
        have hsub : S_act ⊆ {i} := fun m hm => by
          rw [Finset.mem_singleton]
          exact le_antisymm (heq ▸ Finset.le_max' S_act m hm) (Finset.min'_le S_act m hm)
        have hle1 : S_act.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      exact lt_of_le_of_ne (Finset.min'_le S_act j (Finset.max'_mem S_act hne_act)) hne_ij
    have hi : x ∈ closure (componentRegion g.G g.Y i) := by
      have hmem : i ∈ S_act := S_act.min'_mem hne_act
      simpa [S_act, activeClosures] using hmem
    have hj : x ∈ closure (componentRegion g.G g.Y j) := by
      have hmem : j ∈ S_act := S_act.max'_mem hne_act
      simpa [S_act, activeClosures] using hmem
    rw [g.jumpGradPhi_eq hx hij hi hj]
    have hmem_s : (i, j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne⟩
    have hle1 : δmin ≤ δpair ⟨(i, j), hij.ne⟩ := by
      have h1 := Finset.inf'_le (f := fun pq : Fin k × Fin k =>
        if h : pq.1 ≠ pq.2 then δpair ⟨pq, h⟩ else 1) hmem_s
      split_ifs at h1 with h
      · exact h1
      · exact absurd hij.ne h
    exact hle1.trans
      (hδpair_le ⟨(i, j), hij.ne⟩ _ (g.gradPhiAt_mem_Y i hi) _ (g.gradPhiAt_mem_Y j hj))
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    set S_act := activeClosures g.G g.Y x
    have hne_act : S_act.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    have hcard : 2 ≤ S_act.card := g.two_closures_of_mem_tear x hx.1
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard)
    exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hs

/-- On a local `C^{1,1}` chart `C`, points of `Σ ∩ C` lie in `frontier Cminus ∩ frontier Cplus`,
`C ∩ Ω_i = Cminus`, `C ∩ Ω_j = Cplus`, and small balls intersected with `Ω_i` / `Ω_j` have
positive finite volume and agree with `Cminus` / `Cplus`. -/
private lemma chart_side_geometry {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)
    {i j : Fin k} {r s₀ : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hc : IsLocalC11Chart hStruct.toTearGeometry x₀ i j r s₀ h Lh) :
    let g := hStruct.toTearGeometry
    let u₀ := g.tearNormal x₀
    let C := graphCylinder x₀ u₀ r s₀
    let Cminus := { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
    let Cplus := { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
    (tear g.Ω g.G g.Y ∩ C ⊆ frontier Cminus) ∧
    (tear g.Ω g.G g.Y ∩ C ⊆ frontier Cplus) ∧
    (C ∩ componentRegion g.G g.Y i = Cminus) ∧
    (C ∩ componentRegion g.G g.Y j = Cplus) ∧
    (∀ x ∈ tear g.Ω g.G g.Y ∩ C,
      (∀ᶠ ρ : ℝ in 𝓝[>] 0,
        Metric.ball x ρ ∩ componentRegion g.G g.Y i = Metric.ball x ρ ∩ Cminus ∧
        Metric.ball x ρ ∩ componentRegion g.G g.Y j = Metric.ball x ρ ∩ Cplus ∧
        0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) ∧
        volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) < ⊤ ∧
        0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) ∧
        volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) < ⊤)) ∧
    (∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ tear g.Ω g.G g.Y ∩ C →
      sideTrace (componentRegion g.G g.Y i) u x = sideTrace Cminus u x ∧
      sideTrace (componentRegion g.G g.Y j) u x = sideTrace Cplus u x ∧
      g.traceMinus u x = sideTrace Cminus u x ∧
      g.tracePlus u x = sideTrace Cplus u x) := by
  set g := hStruct.toTearGeometry
  set u₀ := g.tearNormal x₀
  set C := graphCylinder x₀ u₀ r s₀
  set Cminus := { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
  set Cplus := { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
  have hC_open : IsOpen C := isOpen_graphCylinder _ _ _ _
  have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal hx₀
  have hfm : tear g.Ω g.G g.Y ∩ C ⊆ frontier Cminus := by
    intro x ⟨hx_tear, hxC⟩
    have hheq : ⟪x - x₀, u₀⟫ = h (projPerp u₀ (x - x₀)) := (hc.mem_tear_iff x hxC).mp hx_tear
    refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hxC
    let t := min (ε / 2) (δ / 2)
    have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
    let y := x - t • u₀
    have hy_dist : dist x y < ε := by
      rw [dist_eq_norm, show x - y = t • u₀ by dsimp only [y]; abel,
        norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hyC : y ∈ C := hball (by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, show x - y = t • u₀ by dsimp only [y]; abel,
        norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    have hproj : projPerp u₀ (y - x₀) = projPerp u₀ (x - x₀) := by
      have hyx : y - x₀ = (x - x₀) - t • u₀ := by dsimp only [y]; abel
      simp only [projPerp, hyx, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, sub_smul]
      abel
    have hlt : ⟪y - x₀, u₀⟫ < h (projPerp u₀ (y - x₀)) := by
      have hyx : y - x₀ = (x - x₀) - t • u₀ := by dsimp only [y]; abel
      rw [hproj, ← hheq, hyx, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
      linarith
    exact ⟨y, ⟨hyC, hlt⟩, hy_dist⟩
  have hfp : tear g.Ω g.G g.Y ∩ C ⊆ frontier Cplus := by
    intro x ⟨hx_tear, hxC⟩
    have hheq : ⟪x - x₀, u₀⟫ = h (projPerp u₀ (x - x₀)) := (hc.mem_tear_iff x hxC).mp hx_tear
    refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hxC
    let t := min (ε / 2) (δ / 2)
    have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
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
    have hproj : projPerp u₀ (y - x₀) = projPerp u₀ (x - x₀) := by
      have hyx : y - x₀ = (x - x₀) + t • u₀ := by dsimp only [y]; abel
      simp only [projPerp, hyx, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, add_smul]
      abel
    have hgt : h (projPerp u₀ (y - x₀)) < ⟪y - x₀, u₀⟫ := by
      have hyx : y - x₀ = (x - x₀) + t • u₀ := by dsimp only [y]; abel
      rw [hproj, ← hheq, hyx, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
      linarith
    exact ⟨y, ⟨hyC, hgt⟩, hy_dist⟩
  have hCi : C ∩ componentRegion g.G g.Y i = Cminus := by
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
  have hCj : C ∩ componentRegion g.G g.Y j = Cplus := by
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
  have hball_props : ∀ x ∈ tear g.Ω g.G g.Y ∩ C,
      ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        Metric.ball x ρ ∩ componentRegion g.G g.Y i = Metric.ball x ρ ∩ Cminus ∧
        Metric.ball x ρ ∩ componentRegion g.G g.Y j = Metric.ball x ρ ∩ Cplus ∧
        0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) ∧
        volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) < ⊤ ∧
        0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) ∧
        volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) < ⊤ := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hx.2
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    have hsub : Metric.ball x ρ ⊆ C := (Metric.ball_subset_ball hρ.2.le).trans hball
    have heq_i : Metric.ball x ρ ∩ componentRegion g.G g.Y i = Metric.ball x ρ ∩ Cminus := by
      rw [← hCi]; ext y; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have heq_j : Metric.ball x ρ ∩ componentRegion g.G g.Y j = Metric.ball x ρ ∩ Cplus := by
      rw [← hCj]; ext y; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have hne_i : (Metric.ball x ρ ∩ Cminus).Nonempty := by
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (hfm hx).1 ρ hρ.1
      exact ⟨y, Metric.mem_ball'.mpr hyd, hy⟩
    have hne_j : (Metric.ball x ρ ∩ Cplus).Nonempty := by
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (hfp hx).1 ρ hρ.1
      exact ⟨y, Metric.mem_ball'.mpr hyd, hy⟩
    have hpos_i : 0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) := by
      rw [heq_i]
      exact (Metric.isOpen_ball.inter hc.isBoundedLipschitz_subGraph.1).measure_pos volume hne_i
    have hpos_j : 0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) := by
      rw [heq_j]
      exact (Metric.isOpen_ball.inter hc.isBoundedLipschitz_superGraph.1).measure_pos volume hne_j
    have hlt_ball : volume (Metric.ball x ρ) < ⊤ := measure_ball_lt_top
    exact ⟨heq_i, heq_j, hpos_i, (measure_mono Set.inter_subset_left).trans_lt hlt_ball,
      hpos_j, (measure_mono Set.inter_subset_left).trans_lt hlt_ball⟩
  refine ⟨hfm, hfp, hCi, hCj, hball_props, fun u x hx => ?_⟩
  have h1 : sideTrace (componentRegion g.G g.Y i) u x = sideTrace Cminus u x := by
    unfold sideTrace Filter.limUnder
    exact congrArg lim (Filter.map_congr ((hball_props x hx).mono fun ρ hρ => by
      dsimp only; rw [hρ.1]))
  have h2 : sideTrace (componentRegion g.G g.Y j) u x = sideTrace Cplus u x := by
    unfold sideTrace Filter.limUnder
    exact congrArg lim (Filter.map_congr ((hball_props x hx).mono fun ρ hρ => by
      dsimp only; rw [hρ.2.1]))
  have hx_mem : x ∈ (closure (componentRegion g.G g.Y i) ∩
      closure (componentRegion g.G g.Y j)) \ junctions g.Ω g.G g.Y :=
    hc.tear_inter_cyl_subset hx
  have hx_reg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hx.1, hx_mem.2⟩
  have hSeq : activeClosures g.G g.Y x = {i, j} :=
    g.activeClosures_eq_pair_of_mem_regular_tear hx_reg hc.i_lt_j hx_mem.1.1 hx_mem.1.2
  have hne : (activeClosures g.G g.Y x).Nonempty := by rw [hSeq]; simp
  have hmin : (activeClosures g.G g.Y x).min' hne = i := by
    apply le_antisymm (Finset.min'_le _ i (by rw [hSeq]; simp))
    refine Finset.le_min' _ hne i fun m hm => ?_
    rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact le_rfl
    · exact hc.i_lt_j.le
  have hmax : (activeClosures g.G g.Y x).max' hne = j := by
    apply le_antisymm _ (Finset.le_max' _ j (by rw [hSeq]; simp))
    refine Finset.max'_le _ hne j fun m hm => ?_
    rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hc.i_lt_j.le
    · exact le_rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold TearGeometry.traceMinus
    simp only [hx_reg, ↓reduceDIte, hmin, h1]
    rfl
  · unfold TearGeometry.tracePlus
    simp only [hx_reg, ↓reduceDIte, hmax, h2]
    rfl

/-- On `Σ`, for any `u ∈ H¹(int Ω \ Σ)`, `μHE[d-1]`-a.e. point `x ∈ Σ` is a regular tear point and
an `L¹`-Lebesgue point of `u` from both adjacent sides `Ω_i` and `Ω_j`, and `traceJump u` is
`AEStronglyMeasurable`. -/
private lemma ae_lebesgue_point_on_tear {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq) :
    (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)),
      ∃ hx : x ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
          junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        let g := hStruct.toTearGeometry
        let S_act := activeClosures g.G g.Y x
        have hne : S_act.Nonempty := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
        let i := S_act.min' hne
        let j := S_act.max' hne
        (∀ᶠ ρ : ℝ in 𝓝[>] 0,
          0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) ∧
          volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) < ⊤) ∧
        (∀ᶠ ρ : ℝ in 𝓝[>] 0,
          0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) ∧
          volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) < ⊤) ∧
        Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y i,
            |u.1 y - sideTrace (componentRegion g.G g.Y i) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y j,
            |u.1 y - sideTrace (componentRegion g.G g.Y j) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
        (∀ᶠ ρ : ℝ in 𝓝[>] 0,
          IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y i) volume) ∧
        (∀ᶠ ρ : ℝ in 𝓝[>] 0,
          IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y j) volume) ∧
        g.traceMinus u.1 x = sideTrace (componentRegion g.G g.Y i) u.1 x ∧
        g.tracePlus u.1 x = sideTrace (componentRegion g.G g.Y j) u.1 x) ∧
    AEStronglyMeasurable (hStruct.toTearGeometry.traceJump u.1)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)) ∧
    AEStronglyMeasurable (fun x => S.ρ x / ‖hStruct.toTearGeometry.jumpGradPhi x‖)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)) := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
    hStruct.hausdorff_junctions_eq_zero hd
  have hchart : ∀ x₀ : { x // x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y },
      ∃ (i j : Fin k) (r s₀ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (Lh : ℝ≥0),
        IsLocalC11Chart g x₀.1 i j r s₀ h Lh :=
    fun x₀ => hStruct.local_C11_chart x₀.1 x₀.2
  choose iC jC rC sC hC LhC hchart_spec using hchart
  let cyl : { x // x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y } →
      Set (EuclideanSpace ℝ (Fin d)) :=
    fun x₀ => graphCylinder x₀.1 (g.tearNormal x₀.1) (rC x₀) (sC x₀)
  have hcyl_open : ∀ x₀, IsOpen (cyl x₀) := fun x₀ => isOpen_graphCylinder _ _ _ _
  have hcyl_mem : ∀ x₀, x₀.1 ∈ cyl x₀ := by
    intro x₀
    have hc := hchart_spec x₀
    simp only [cyl, graphCylinder, Set.mem_ofPred_eq, sub_self, projPerp, inner_zero_left,
      zero_smul, norm_zero, abs_zero]
    exact ⟨hc.r_pos, hc.s₀_pos⟩
  obtain ⟨I, hI_count, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable cyl hcyl_open
  have hcover_reg : tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y ⊆ ⋃ x₀ ∈ I, cyl x₀ := by
    intro x hx
    rw [hI_eq]
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hcyl_mem ⟨x, hx⟩⟩
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hchart_ok : ∀ x₀,
      (∀ᵐ x ∂(μTear.restrict (cyl x₀)),
        ∃ hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
          let S_act := activeClosures g.G g.Y x
          have hne : S_act.Nonempty := Finset.card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
          let i := S_act.min' hne
          let j := S_act.max' hne
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) ∧
            volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) < ⊤) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) ∧
            volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) < ⊤) ∧
          Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y i,
              |u.1 y - sideTrace (componentRegion g.G g.Y i) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y j,
              |u.1 y - sideTrace (componentRegion g.G g.Y j) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y i) volume) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y j) volume) ∧
          g.traceMinus u.1 x = sideTrace (componentRegion g.G g.Y i) u.1 x ∧
          g.tracePlus u.1 x = sideTrace (componentRegion g.G g.Y j) u.1 x) ∧
      AEStronglyMeasurable (g.traceJump u.1) (μTear.restrict (cyl x₀)) ∧
      AEStronglyMeasurable (fun x => S.ρ x / ‖g.jumpGradPhi x‖) (μTear.restrict (cyl x₀)) := by
    intro x₀
    have hc := hchart_spec x₀
    set u₀ := g.tearNormal x₀.1
    set C := cyl x₀
    set Cminus := { x ∈ C | ⟪x - x₀.1, u₀⟫ < hC x₀ (projPerp u₀ (x - x₀.1)) }
    set Cplus := { x ∈ C | hC x₀ (projPerp u₀ (x - x₀.1)) < ⟪x - x₀.1, u₀⟫ }
    obtain ⟨hfm, hfp, _, _, hball_props, hside_eq⟩ := chart_side_geometry hStruct x₀.2 hc
    have hCm_sub_bulk : Cminus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
      ⟨hStruct.componentRegion_subset_interior (iC x₀) (hc.subGraph_subset hy),
        fun htear => htear.2 (Set.mem_iUnion.mpr ⟨iC x₀, hc.subGraph_subset hy⟩)⟩
    have hCp_sub_bulk : Cplus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
      ⟨hStruct.componentRegion_subset_interior (jC x₀) (hc.superGraph_subset hy),
        fun htear => htear.2 (Set.mem_iUnion.mpr ⟨jC x₀, hc.superGraph_subset hy⟩)⟩
    have hwg_m : HasWeakGradientOn ⟨Cminus, hc.isBoundedLipschitz_subGraph.1⟩ u.1
        (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u) :=
      hasWeakGradientOn_mono_open hCm_sub_bulk (hasWeakGradientOn_weakGradOn S _ _ u)
    have hwg_p : HasWeakGradientOn ⟨Cplus, hc.isBoundedLipschitz_superGraph.1⟩ u.1
        (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u) :=
      hasWeakGradientOn_mono_open hCp_sub_bulk (hasWeakGradientOn_weakGradOn S _ _ u)
    obtain ⟨_, _, _, _, _, _, _, htr_m⟩ :=
      ext_lipschitz_domain_trace_gauss_green hd hc.isBoundedLipschitz_subGraph
    obtain ⟨_, _, _, _, _, _, _, htr_p⟩ :=
      ext_lipschitz_domain_trace_gauss_green hd hc.isBoundedLipschitz_superGraph
    obtain ⟨htend_m, hmem_m, _, _⟩ := htr_m hwg_m
    obtain ⟨htend_p, hmem_p, _, _⟩ := htr_p hwg_p
    have hμTearC_eq : μTear.restrict C =
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C) := by
      rw [Measure.restrict_restrict (hcyl_open x₀).measurableSet, Set.inter_comm]
    have hle_fm : μTear.restrict C ≤
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cminus) := by
      rw [hμTearC_eq]; exact Measure.restrict_mono hfm le_rfl
    have hle_fp : μTear.restrict C ≤
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cplus) := by
      rw [hμTearC_eq]; exact Measure.restrict_mono hfp le_rfl
    have hInt_Ω : IntegrableOn u.1 S.Ω volume :=
      (S.memLp_volume_of_memLp_μ (Lp.memLp u.1)).integrable one_le_two
    refine ⟨?_, ?_, ?_⟩
    · have hmem_tc : ∀ᵐ x ∂(μTear.restrict C), x ∈ tear g.Ω g.G g.Y ∩ C := by
        rw [hμTearC_eq]
        exact ae_restrict_mem (hTear_m.inter (hcyl_open x₀).measurableSet)
      filter_upwards [hmem_tc, ae_mono hle_fm htend_m, ae_mono hle_fp htend_p] with x hx htm htp
      have hx_mem := hc.tear_inter_cyl_subset hx
      have hx_reg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := ⟨hx.1, hx_mem.2⟩
      have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hx_reg hc.i_lt_j
        hx_mem.1.1 hx_mem.1.2
      have hne : (activeClosures g.G g.Y x).Nonempty := by rw [hSeq]; simp
      have hmin : (activeClosures g.G g.Y x).min' hne = iC x₀ := by
        apply le_antisymm (Finset.min'_le _ (iC x₀) (by rw [hSeq]; simp))
        refine Finset.le_min' _ hne (iC x₀) fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact le_rfl
        · exact hc.i_lt_j.le
      have hmax : (activeClosures g.G g.Y x).max' hne = jC x₀ := by
        apply le_antisymm _ (Finset.le_max' _ (jC x₀) (by rw [hSeq]; simp))
        refine Finset.max'_le _ hne (jC x₀) fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hc.i_lt_j.le
        · exact le_rfl
      obtain ⟨h1, h2, h3, h4⟩ := hside_eq u.1 x hx
      refine ⟨hx_reg, ?_⟩
      dsimp only
      rw [hmin, hmax]
      refine ⟨(hball_props x hx).mono fun ρ hρ => ⟨hρ.2.2.1, hρ.2.2.2.1⟩,
        (hball_props x hx).mono fun ρ hρ => ⟨hρ.2.2.2.2.1, hρ.2.2.2.2.2⟩,
        ?_, ?_, ?_, ?_, h3.trans h1.symm, h4.trans h2.symm⟩
      · refine htm.congr' ((hball_props x hx).mono fun ρ hρ => ?_)
        dsimp only [g]
        rw [hρ.1, h1]
      · refine htp.congr' ((hball_props x hx).mono fun ρ hρ => ?_)
        dsimp only [g]
        rw [hρ.2.1, h2]
      · exact Eventually.of_forall fun ρ =>
          hInt_Ω.mono_set (Set.inter_subset_right.trans
            ((hStruct.componentRegion_subset_interior (iC x₀)).trans interior_subset))
      · exact Eventually.of_forall fun ρ =>
          hInt_Ω.mono_set (Set.inter_subset_right.trans
            ((hStruct.componentRegion_subset_interior (jC x₀)).trans interior_subset))
    · have hmeas_diff : AEStronglyMeasurable
          (fun x => sideTrace Cplus u.1 x - sideTrace Cminus u.1 x) (μTear.restrict C) :=
        (hmem_p.aestronglyMeasurable.mono_measure hle_fp).sub
          (hmem_m.aestronglyMeasurable.mono_measure hle_fm)
      refine hmeas_diff.congr ?_
      rw [hμTearC_eq]
      filter_upwards [ae_restrict_mem (hTear_m.inter (hcyl_open x₀).measurableSet)] with x hx
      obtain ⟨_, _, h3, h4⟩ := hside_eq u.1 x hx
      rw [TearGeometry.traceJump, h3, h4]
    · have hcont_j : ContinuousOn (fun x => S.ρ x / ‖g.jumpGradPhi x‖) (tear g.Ω g.G g.Y ∩ C) := by
        have hcont_ρ : ContinuousOn S.ρ (tear g.Ω g.G g.Y ∩ C) :=
          S.continuousOn_ρ.mono fun x hx => interior_subset hx.1.1
        have hcont_jump : ContinuousOn g.jumpGradPhi (tear g.Ω g.G g.Y ∩ C) := by
          rw [Metric.continuousOn_iff]
          intro x hx ε hε
          have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
          refine ⟨ε / (2 * Lam), by positivity, fun y hy hdist => ?_⟩
          have hxm := hc.tear_inter_cyl_subset hx
          have hym := hc.tear_inter_cyl_subset hy
          rw [dist_eq_norm, g.jumpGradPhi_eq ⟨hy.1, hym.2⟩ hc.i_lt_j hym.1.1 hym.1.2,
            g.jumpGradPhi_eq ⟨hx.1, hxm.2⟩ hc.i_lt_j hxm.1.1 hxm.1.2]
          have hlip_side : ∀ (l : Fin k) (hy' : y ∈ closure (componentRegion g.G g.Y l))
              (hx' : x ∈ closure (componentRegion g.G g.Y l)),
              ‖g.gradPhiAt l hy' - g.gradPhiAt l hx'‖ ≤ Lam * ‖y - x‖ := by
            intro l hy' hx'
            have h1 := hStruct.lower_lipschitz_G_on_Y l
              (g.gradPhiAt l hy') (g.gradPhiAt_mem_Y l hy')
              (g.gradPhiAt l hx') (g.gradPhiAt_mem_Y l hx')
            change Lam⁻¹ * dist (g.gradPhiAt l hy') (g.gradPhiAt l hx') ≤
              dist (g.G (g.gradPhiAt l hy')) (g.G (g.gradPhiAt l hx')) at h1
            rw [g.G_gradPhiAt l hy', g.G_gradPhiAt l hx', dist_eq_norm, dist_eq_norm,
              inv_mul_le_iff₀ hLam_pos] at h1
            exact h1
          have htri : ‖(g.gradPhiAt (jC x₀) hym.1.2 - g.gradPhiAt (iC x₀) hym.1.1) -
              (g.gradPhiAt (jC x₀) hxm.1.2 - g.gradPhiAt (iC x₀) hxm.1.1)‖ ≤
              ‖g.gradPhiAt (jC x₀) hym.1.2 - g.gradPhiAt (jC x₀) hxm.1.2‖ +
              ‖g.gradPhiAt (iC x₀) hym.1.1 - g.gradPhiAt (iC x₀) hxm.1.1‖ := by
            have hrew : (g.gradPhiAt (jC x₀) hym.1.2 - g.gradPhiAt (iC x₀) hym.1.1) -
                (g.gradPhiAt (jC x₀) hxm.1.2 - g.gradPhiAt (iC x₀) hxm.1.1) =
                (g.gradPhiAt (jC x₀) hym.1.2 - g.gradPhiAt (jC x₀) hxm.1.2) -
                (g.gradPhiAt (iC x₀) hym.1.1 - g.gradPhiAt (iC x₀) hxm.1.1) := by abel
            rw [hrew]
            exact norm_sub_le _ _
          have hdist_norm : ‖y - x‖ < ε / (2 * Lam) := by rwa [← dist_eq_norm]
          calc ‖(g.gradPhiAt (jC x₀) hym.1.2 - g.gradPhiAt (iC x₀) hym.1.1) -
                  (g.gradPhiAt (jC x₀) hxm.1.2 - g.gradPhiAt (iC x₀) hxm.1.1)‖
              ≤ Lam * ‖y - x‖ + Lam * ‖y - x‖ :=
                htri.trans (add_le_add (hlip_side _ _ _) (hlip_side _ _ _))
            _ = (2 * Lam) * ‖y - x‖ := by ring
            _ < (2 * Lam) * (ε / (2 * Lam)) :=
                mul_lt_mul_of_pos_left hdist_norm (by positivity)
            _ = ε := by field_simp [hLam_pos.ne']
        refine hcont_ρ.div hcont_jump.norm fun x hx => ?_
        exact (g.norm_jumpGradPhi_pos ⟨hx.1, (hc.tear_inter_cyl_subset hx).2⟩).ne'
      rw [hμTearC_eq]
      exact hcont_j.aestronglyMeasurable (hTear_m.inter (hcyl_open x₀).measurableSet)
  -- Stitch the countable cover `I` back to `μTear`.
  have hcover_ae : ∀ᵐ x ∂μTear, x ∈ ⋃ x₀ ∈ I, cyl x₀ := by
    rw [ae_iff]
    have hsub : { x | x ∉ ⋃ x₀ ∈ I, cyl x₀ } ∩ tear g.Ω g.G g.Y ⊆ junctions g.Ω g.G g.Y := by
      intro x ⟨hnot, htear⟩
      by_contra hnotJ
      exact hnot (hcover_reg ⟨htear, hnotJ⟩)
    rw [Measure.restrict_apply' hTear_m]
    exact measure_mono_null hsub hJ0
  refine ⟨?_, ?_, ?_⟩
  · have h_all : ∀ x₀ ∈ I, ∀ᵐ x ∂μTear, x ∈ cyl x₀ →
        ∃ hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
          let S_act := activeClosures g.G g.Y x
          have hne : S_act.Nonempty := Finset.card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
          let i := S_act.min' hne
          let j := S_act.max' hne
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) ∧
            volume (Metric.ball x ρ ∩ componentRegion g.G g.Y i) < ⊤) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            0 < volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) ∧
            volume (Metric.ball x ρ ∩ componentRegion g.G g.Y j) < ⊤) ∧
          Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y i,
              |u.1 y - sideTrace (componentRegion g.G g.Y i) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ρ => ⨍ y in Metric.ball x ρ ∩ componentRegion g.G g.Y j,
              |u.1 y - sideTrace (componentRegion g.G g.Y j) u.1 x| ∂volume) (𝓝[>] 0) (𝓝 0) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y i) volume) ∧
          (∀ᶠ ρ : ℝ in 𝓝[>] 0,
            IntegrableOn u.1 (Metric.ball x ρ ∩ componentRegion g.G g.Y j) volume) ∧
          g.traceMinus u.1 x = sideTrace (componentRegion g.G g.Y i) u.1 x ∧
          g.tracePlus u.1 x = sideTrace (componentRegion g.G g.Y j) u.1 x :=
      fun x₀ _ => (ae_restrict_iff' (hcyl_open x₀).measurableSet).mp (hchart_ok x₀).1
    filter_upwards [hcover_ae, (ae_ball_iff hI_count).mpr h_all] with x hx_cov hx_all
    obtain ⟨x₀, hx₀I, hxC⟩ := Set.mem_iUnion₂.mp hx_cov
    exact hx_all x₀ hx₀I hxC
  · have : Countable I := hI_count.to_subtype
    have hmeas_union : AEStronglyMeasurable (g.traceJump u.1)
        (μTear.restrict (⋃ x₀ ∈ I, cyl x₀)) := by
      rw [Set.biUnion_eq_iUnion]
      exact aestronglyMeasurable_iUnion_iff.mpr fun x₀ : I => (hchart_ok x₀.1).2.1
    rwa [Measure.restrict_eq_self_of_ae_mem hcover_ae] at hmeas_union
  · have : Countable I := hI_count.to_subtype
    have hmeas_union : AEStronglyMeasurable (fun x => S.ρ x / ‖g.jumpGradPhi x‖)
        (μTear.restrict (⋃ x₀ ∈ I, cyl x₀)) := by
      rw [Set.biUnion_eq_iUnion]
      exact aestronglyMeasurable_iUnion_iff.mpr fun x₀ : I => (hchart_ok x₀.1).2.2
    rwa [Measure.restrict_eq_self_of_ae_mem hcover_ae] at hmeas_union

/-- Energy upper bound for `jumpQuadraticForm` in terms of `L²(Ω)` weak-gradient norm and
surface jump integral. -/
private lemma jumpQuadraticForm_le_bound {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (w : (jumpQuadraticForm hd S hStruct).domain) :
    (jumpQuadraticForm hd S hStruct).form w ≤
      (S.rhoMax * lam⁻¹) *
        (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨w.1, w.2.1⟩ x‖ ^ 2 ∂volume) +
      ∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        S.ρ x * (hStruct.toTearGeometry.traceJump w.1 x) ^ 2 /
          ‖hStruct.toTearGeometry.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  set wg := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨w.1, w.2.1⟩
  have hbulk_le : (∫ x, ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫ ∂S.μ) ≤
      (S.rhoMax * lam⁻¹) * ∫ x in S.Ω, ‖wg x‖ ^ 2 ∂volume := by
    have hAb : ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
        ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ v‖ ≤ lam⁻¹ * ‖v‖ := by
      rw [S.ae_μ_iff_ae_volume_Ω, ← hStruct.volume_restrict_bulkOpen_eq]
      filter_upwards [hStruct.hessian_bounds_ae] with x hx
      exact (matrix_inv_props_of_loewner_ge hStruct.lam_pos hx.1 hx.2.1).2.2
    have hwg_μ : MemLp wg 2 S.μ := S.memLp_μ_of_memLp_volume (Lp.memLp wg)
    have hwg_sq_vol : Integrable (fun x => ‖wg x‖ ^ 2) (volume.restrict S.Ω) :=
      (Lp.memLp wg).norm.integrable_sq
    have hwg_sq_μ : Integrable (fun x => ‖wg x‖ ^ 2) S.μ := hwg_μ.norm.integrable_sq
    have hstep1 : (∫ x, ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫ ∂S.μ) ≤
        ∫ x, lam⁻¹ * ‖wg x‖ ^ 2 ∂S.μ := by
      have hint_lhs : Integrable
          (fun x => ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫) S.μ := by
        have hA_meas : ∀ i j, AEStronglyMeasurable (fun x => (hessianMatrix φ x)⁻¹ i j) S.μ :=
          fun i j => ((Matrix.measurable_iff.mp
            (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) i j).aestronglyMeasurable
        have hAv_meas : AEStronglyMeasurable
            (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)) S.μ := by
          have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)) =
              fun x => ∑ i : Fin d,
                (∑ j : Fin d, (hessianMatrix φ x)⁻¹ i j * (wg x).ofLp j) •
                  EuclideanSpace.single i (1 : ℝ) := by
            ext x m
            simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
              Pi.single_apply]
          rw [hfun]
          refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
            (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
              (hA_meas i j).mul
                ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
                  hwg_μ.aestronglyMeasurable)).smul aestronglyMeasurable_const
        refine (hwg_sq_μ.const_mul lam⁻¹).mono'
          (continuous_inner.comp_aestronglyMeasurable (hwg_μ.aestronglyMeasurable.prodMk hAv_meas))
          ?_
        filter_upwards [hAb] with x hx
        rw [Real.norm_eq_abs]
        calc |⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫|
            ≤ ‖wg x‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖wg x‖ * (lam⁻¹ * ‖wg x‖) := mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
          _ = lam⁻¹ * ‖wg x‖ ^ 2 := by ring
      refine integral_mono_ae hint_lhs (hwg_sq_μ.const_mul lam⁻¹) ?_
      filter_upwards [hAb] with x hx
      calc ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫
          ≤ |⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫| := le_abs_self _
        _ ≤ ‖wg x‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖wg x‖ * (lam⁻¹ * ‖wg x‖) := mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
        _ = lam⁻¹ * ‖wg x‖ ^ 2 := by ring
    have hstep2 : (∫ x, ‖wg x‖ ^ 2 ∂S.μ) ≤ S.rhoMax * ∫ x in S.Ω, ‖wg x‖ ^ 2 ∂volume := by
      have hle_l : (∫⁻ x, ENNReal.ofReal (‖wg x‖ ^ 2) ∂S.μ) ≤
          ∫⁻ x, ENNReal.ofReal (‖wg x‖ ^ 2) ∂(ENNReal.ofReal S.rhoMax • volume.restrict S.Ω) :=
        lintegral_mono' S.μ_le_rhoMax_mul_volume le_rfl
      rw [lintegral_smul_measure, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal hwg_sq_μ (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hwg_sq_vol (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul S.rhoMax_pos.le] at hle_l
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.rhoMax_pos.le
        (integral_nonneg fun _ => sq_nonneg _))).mp hle_l
    calc (∫ x, ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫ ∂S.μ)
        ≤ lam⁻¹ * ∫ x, ‖wg x‖ ^ 2 ∂S.μ := by rwa [integral_const_mul] at hstep1
      _ ≤ lam⁻¹ * (S.rhoMax * ∫ x in S.Ω, ‖wg x‖ ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hStruct.lam_pos.le)
      _ = (S.rhoMax * lam⁻¹) * ∫ x in S.Ω, ‖wg x‖ ^ 2 ∂volume := by ring
  change (∫ x, ⟪wg x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (wg x)⟫ ∂S.μ) +
      (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        S.ρ x * hStruct.toTearGeometry.traceJump w.1 x *
          hStruct.toTearGeometry.traceJump w.1 x /
          ‖hStruct.toTearGeometry.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤ _
  have hsurf_eq :
      (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        S.ρ x * hStruct.toTearGeometry.traceJump w.1 x *
          hStruct.toTearGeometry.traceJump w.1 x /
          ‖hStruct.toTearGeometry.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        S.ρ x * (hStruct.toTearGeometry.traceJump w.1 x) ^ 2 /
          ‖hStruct.toTearGeometry.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  linarith

private lemma jumpQuadraticForm_add_le {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (w₁ w₂ : (jumpQuadraticForm hd S hStruct).domain) :
    (jumpQuadraticForm hd S hStruct).form (w₁ + w₂) ≤
      2 * (jumpQuadraticForm hd S hStruct).form w₁ +
      2 * (jumpQuadraticForm hd S hStruct).form w₂ := by
  have hnn : 0 ≤ (jumpQuadraticForm hd S hStruct).form (w₁ - w₂) :=
    (jumpQuadraticForm hd S hStruct).nonneg (w₁ - w₂)
  have hpar : (jumpQuadraticForm hd S hStruct).form (w₁ + w₂) +
      (jumpQuadraticForm hd S hStruct).form (w₁ - w₂) =
      2 * (jumpQuadraticForm hd S hStruct).form w₁ +
      2 * (jumpQuadraticForm hd S hStruct).form w₂ := by
    let u₁ : jumpDomain hd S hStruct := w₁
    let u₂ : jumpDomain hd S hStruct := w₂
    change jumpBilinForm hd S hStruct (u₁ + u₂) (u₁ + u₂) +
        jumpBilinForm hd S hStruct (u₁ - u₂) (u₁ - u₂) =
      2 * jumpBilinForm hd S hStruct u₁ u₁ + 2 * jumpBilinForm hd S hStruct u₂ u₂
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  linarith

private lemma integral_μ_le_rhoMax_mul_volume {d : ℕ} {S : SourceData d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ᵐ x ∂S.μ, 0 ≤ f x)
    (hf_μ : Integrable f S.μ) (hf_vol : Integrable f (volume.restrict S.Ω)) :
    ∫ x, f x ∂S.μ ≤ S.rhoMax * ∫ x in S.Ω, f x ∂volume := by
  have hf_nn_vol : ∀ᵐ x ∂volume.restrict S.Ω, 0 ≤ f x := S.ae_μ_iff_ae_volume_Ω.mp hf_nn
  have hle_l : (∫⁻ x, ENNReal.ofReal (f x) ∂S.μ) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂(ENNReal.ofReal S.rhoMax • volume.restrict S.Ω) :=
    lintegral_mono' S.μ_le_rhoMax_mul_volume le_rfl
  rw [lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hf_μ hf_nn,
    ← ofReal_integral_eq_lintegral_ofReal hf_vol hf_nn_vol,
    ← ENNReal.ofReal_mul S.rhoMax_pos.le] at hle_l
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.rhoMax_pos.le
    (integral_nonneg_of_ae hf_nn_vol))).mp hle_l

private lemma mem_sobolevH1On_of_hasWeakGradientOn {d : ℕ} {S : SourceData d}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω}
    {u : Lp ℝ 2 S.μ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : HasWeakGradientOn U u g) :
    u ∈ sobolevH1On S U hU_vol := by
  have hg_mem : MemLp g 2 (volume.restrict S.Ω) := hU_vol ▸ hg.2.1
  exact ⟨hg_mem.toLp g,
    hasWeakGradientOn_congr_ae (ae_eq_refl _) (hU_vol.symm ▸ hg_mem.coeFn_toLp.symm) hg⟩

private lemma weakGradOn_ae_eq {d : ℕ} {S : SourceData d}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω}
    (u : sobolevH1On S U hU_vol)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : HasWeakGradientOn U u.1 g) :
    (weakGradOn S U hU_vol u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict S.Ω] g := by
  have hg_mem : MemLp g 2 (volume.restrict S.Ω) := hU_vol ▸ hg.2.1
  have h1 : HasWeakGradientOn U u.1 (hg_mem.toLp g) :=
    hasWeakGradientOn_congr_ae (ae_eq_refl _) (hU_vol.symm ▸ hg_mem.coeFn_toLp.symm) hg
  rw [weakGradOn_unique S U hU_vol u h1]
  exact hg_mem.coeFn_toLp

private lemma norm_sq_Lp_eq_integral {d : ℕ} {S : SourceData d} (w : Lp ℝ 2 S.μ) :
    ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂S.μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [sq])

/-- Symmetric truncation `t ↦ max (-M) (min M t)`. -/
private def clamp (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clamp M t| ≤ M := by
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma abs_clamp_le_abs {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clamp M t| ≤ |t| := by
  unfold clamp
  rcases le_total t (-M) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_nonneg hM,
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hM,
        abs_of_nonneg (by linarith)]
      exact h2

private lemma abs_clamp_sub_self_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clamp M t - t| ≤ |t| := by
  unfold clamp
  rcases le_total t (-M) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
      exact abs_nonneg t
    · rw [min_eq_left h2, max_eq_right (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma clamp_sub_self_eq_zero {M t : ℝ} (ht : |t| ≤ M) : clamp M t - t = 0 := by
  have h := abs_le.mp ht
  unfold clamp
  rw [min_eq_right h.2, max_eq_right h.1, sub_self]

private lemma lipschitzWith_clamp (M : ℝ) : LipschitzWith 1 (clamp M) := by
  have hmin : ∀ x y : ℝ, |min M x - min M y| ≤ |x - y| := fun x y => by
    rcases le_total x M with hx | hx <;> rcases le_total y M with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax : ∀ x y : ℝ, |max (-M) x - max (-M) y| ≤ |x - y| := fun x y => by
    rcases le_total (-M) x with hx | hx <;> rcases le_total (-M) y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp]
  exact (hmax _ _).trans (hmin _ _)

private lemma lipschitzWith_clamp_sub_id (M : ℝ) :
    LipschitzWith 1 (fun t => clamp M t - t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp]
  have h1 : ∀ x y : ℝ, x ≤ y →
      0 ≤ (max (-M) (min M y) - max (-M) (min M x)) ∧
      (max (-M) (min M y) - max (-M) (min M x)) ≤ y - x := by
    intro x y hxy
    constructor
    · linarith [max_le_max_left (-M) (min_le_min_left M hxy)]
    · have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clamp M)) y x
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp] at hlip
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
      exact (le_abs_self _).trans hlip
  rcases le_total a b with hab | hba
  · obtain ⟨hlo, hhi⟩ := h1 a b hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_le]
    constructor <;> linarith
  · obtain ⟨hlo, hhi⟩ := h1 b a hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_le]
    constructor <;> linarith

/-- **Stage A (Stampacchia truncation):** every `u ∈ D(Q)` is approximated in `H¹_Q`-form norm
by bounded functions `u_M ∈ D(Q)` (`|u_M| ≤ M` a.e. on `Ω`). -/
private lemma exists_bounded_approx_jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : (jumpQuadraticForm hd S hStruct).domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (uM : (jumpQuadraticForm hd S hStruct).domain),
      0 ≤ M ∧
      (∀ᵐ x ∂volume.restrict S.Ω, |uM.1 x| ≤ M) ∧
      ‖(uM.1 : Lp ℝ 2 S.μ) - u.1‖ ^ 2 + (jumpQuadraticForm hd S hStruct).form (uM - u) < ε := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  set wg := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨u.1, u.2.1⟩
  have hwg_spec : HasWeakGradientOn hStruct.bulkOpen u.1 wg :=
    hasWeakGradientOn_weakGradOn S _ _ ⟨u.1, u.2.1⟩
  obtain ⟨hleb, _, _⟩ := ae_lebesgue_point_on_tear hd hStruct ⟨u.1, u.2.1⟩
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x => clamp (n : ℝ) (u.1 x)
  have hf_memLp : ∀ n, MemLp (f n) 2 S.μ := fun n =>
    (Lp.memLp u.1).mono
      ((lipschitzWith_clamp (n : ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u.1))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_clamp_le_abs (Nat.cast_nonneg n) (u.1 x))
  let un_Lp : ℕ → Lp ℝ 2 S.μ := fun n => (hf_memLp n).toLp (f n)
  have hun_ae_μ : ∀ n, (un_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] f n :=
    fun n => (hf_memLp n).coeFn_toLp
  have hun_ae_Ω : ∀ n, (un_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] f n :=
    fun n => S.ae_μ_iff_ae_volume_Ω.mp (hun_ae_μ n)
  have hun_h1 : ∀ n, HasWeakGradientOn hStruct.bulkOpen (un_Lp n)
      (fun x => if |u.1 x| ≤ (n : ℝ) then wg x else 0) := fun n =>
    hasWeakGradientOn_congr_ae
      (hStruct.volume_restrict_bulkOpen_eq.symm ▸ (hun_ae_Ω n).symm)
      (ae_eq_refl _)
      (ext_sobolevH1_truncation hStruct.bulkOpen hwg_spec (Nat.cast_nonneg n))
  have hun_sob : ∀ n,
      un_Lp n ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    fun n => mem_sobolevH1On_of_hasWeakGradientOn (hun_h1 n)
  have hun_trace_eq : ∀ n, ∀ᵐ x ∂μTear,
      g.traceJump (un_Lp n) x =
        clamp (n : ℝ) (g.tracePlus u.1 x) - clamp (n : ℝ) (g.traceMinus u.1 x) := by
    intro n
    have hae_comp : ∀ l, (un_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] f n := fun l =>
      ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset) (hun_ae_Ω n)
    filter_upwards [hleb] with x ⟨hx, hvol_i, hvol_j, htm, htp, hint_i, hint_j, htm_eq, htp_eq⟩
    change x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y at hx
    rw [g.traceJump_congr_ae hae_comp x, TearGeometry.traceJump]
    have htm_f : g.traceMinus (f n) x = clamp (n : ℝ) (g.traceMinus u.1 x) := by
      rw [htm_eq]
      unfold TearGeometry.traceMinus
      simp only [hx, ↓reduceDIte]
      exact sideTrace_comp_lipschitz_of_lebesgue hvol_i htm hint_i (lipschitzWith_clamp (n : ℝ))
    have htp_f : g.tracePlus (f n) x = clamp (n : ℝ) (g.tracePlus u.1 x) := by
      rw [htp_eq]
      unfold TearGeometry.tracePlus
      simp only [hx, ↓reduceDIte]
      exact sideTrace_comp_lipschitz_of_lebesgue hvol_j htp hint_j (lipschitzWith_clamp (n : ℝ))
    rw [htm_f, htp_f]
  have hun_surf : ∀ n, IntegrableOn
      (fun x => S.ρ x * (g.traceJump (un_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖)
      (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro n
    obtain ⟨_, hmeas_tr, hmeas_wt⟩ := ae_lebesgue_point_on_tear hd hStruct ⟨un_Lp n, hun_sob n⟩
    have hmeas_int : AEStronglyMeasurable
        (fun x => S.ρ x * (g.traceJump (un_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) μTear := by
      have hrew : (fun x => S.ρ x * (g.traceJump (un_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) =
          fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump (un_Lp n) x) ^ 2 := by
        ext x; ring
      rw [hrew]
      exact hmeas_wt.mul (hmeas_tr.pow 2)
    refine u.2.2.mono' hmeas_int ?_
    have htear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
      isOpen_interior.measurableSet.diff
        (isOpen_iUnion fun l => hStruct.isOpen_componentRegion l).measurableSet
    filter_upwards [hun_trace_eq n, ae_restrict_mem htear_m] with x htr hx_tear
    have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_tear.1)).le
    have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clamp (n : ℝ)))
      (g.tracePlus u.1 x) (g.traceMinus u.1 x)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    have habs_le : |g.traceJump (un_Lp n) x| ≤ |g.traceJump u.1 x| := by
      rw [htr]; exact hlip
    have hsq_le : (g.traceJump (un_Lp n) x) ^ 2 ≤ (g.traceJump u.1 x) ^ 2 := by
      nlinarith [sq_abs (g.traceJump (un_Lp n) x), sq_abs (g.traceJump u.1 x),
        abs_nonneg (g.traceJump (un_Lp n) x), abs_nonneg (g.traceJump u.1 x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hρ_nn) (norm_nonneg _)
  let un_dom : ℕ → (jumpQuadraticForm hd S hStruct).domain :=
    fun n => ⟨un_Lp n, hun_sob n, hun_surf n⟩
  -- 1. `L²(μ)` convergence: `‖un_Lp n - u.1‖ ^ 2 → 0`.
  have hL2_tend : Tendsto (fun n => ‖un_Lp n - u.1‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n => ‖un_Lp n - u.1‖ ^ 2) =
        fun n : ℕ => ∫ x, (clamp (n : ℝ) (u.1 x) - u.1 x) ^ 2 ∂S.μ := by
      ext n
      rw [norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (un_Lp n) u.1, hun_ae_μ n] with x hsub hf
      rw [hsub, Pi.sub_apply, hf]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂S.μ := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (u.1 x) ^ 2)
      (fun n => (((lipschitzWith_clamp (n : ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u.1)).sub (Lp.aestronglyMeasurable u.1)).pow 2)
      (Lp.memLp u.1).integrable_sq
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := abs_clamp_sub_self_le (Nat.cast_nonneg n) (u.1 x)
        nlinarith [sq_abs (clamp (n : ℝ) (u.1 x) - u.1 x), sq_abs (u.1 x),
          abs_nonneg (clamp (n : ℝ) (u.1 x) - u.1 x), abs_nonneg (u.1 x)])
      (ae_of_all _ fun x => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |u.1 x|
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => by
      have hle : |u.1 x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      dsimp only
      rw [clamp_sub_self_eq_zero hle]; ring⟩)
  -- 2. Bulk weak-gradient convergence: `∫_Ω ‖∇(un_dom n - u)‖² → 0`.
  have hbulk_tend : Tendsto (fun n =>
      ∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
        ⟨(un_dom n - u).1, (un_dom n - u).2.1⟩ x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have heq : (fun n =>
        ∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨(un_dom n - u).1, (un_dom n - u).2.1⟩ x‖ ^ 2 ∂volume) =
        fun n : ℕ => ∫ x in S.Ω, (if |u.1 x| ≤ (n : ℝ) then (0 : ℝ) else ‖wg x‖ ^ 2) ∂volume := by
      ext n
      have hdiff_ae : ((un_dom n - u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict hStruct.bulkOpen] fun x => un_Lp n x - u.1 x := by
        rw [hStruct.volume_restrict_bulkOpen_eq]
        exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_sub (un_Lp n) u.1)
      have hdiff_h1 : HasWeakGradientOn hStruct.bulkOpen (un_dom n - u).1
          (fun x => (if |u.1 x| ≤ (n : ℝ) then wg x else 0) - wg x) :=
        hasWeakGradientOn_congr_ae hdiff_ae.symm (ae_eq_refl _)
          (hasWeakGradientOn_sub (hun_h1 n) hwg_spec)
      have hwg_diff := weakGradOn_ae_eq ⟨(un_dom n - u).1, (un_dom n - u).2.1⟩ hdiff_h1
      refine integral_congr_ae ?_
      filter_upwards [hwg_diff] with x hx
      rw [hx]
      split_ifs <;> simp
    rw [heq]
    have hhu : Tendsto
        (fun n : ℕ => ∫ x in S.Ω, (if |u.1 x| ≤ (n : ℝ) then (0 : ℝ) else ‖wg x‖ ^ 2) ∂volume)
        atTop (𝓝 (∫ _ in S.Ω, (0 : ℝ) ∂volume)) := by
      have hu_meas_Ω : AEStronglyMeasurable u.1 (volume.restrict S.Ω) :=
        (S.memLp_volume_of_memLp_μ (Lp.memLp u.1)).aestronglyMeasurable
      refine tendsto_integral_of_dominated_convergence (fun x => ‖wg x‖ ^ 2)
        (fun n => by
          have hrew : (fun x => if |u.1 x| ≤ (n : ℝ) then (0 : ℝ) else ‖wg x‖ ^ 2) =
              (Set.indicator { x | (n : ℝ) < |u.1 x| } fun x => ‖wg x‖ ^ 2) := by
            ext x
            by_cases h : |u.1 x| ≤ (n : ℝ)
            · have hnot : ¬ (n : ℝ) < |u.1 x| := not_lt.mpr h
              simp [Set.indicator, h, hnot]
            · have hlt : (n : ℝ) < |u.1 x| := not_le.mp h
              simp [Set.indicator, h, hlt]
          rw [hrew]
          have hset : NullMeasurableSet { x | (n : ℝ) < |u.1 x| } (volume.restrict S.Ω) := by
            have hae_m : AEMeasurable (fun x => |u.1 x|) (volume.restrict S.Ω) :=
              (continuous_abs.comp_aestronglyMeasurable hu_meas_Ω).aemeasurable
            exact hae_m.nullMeasurable measurableSet_Ioi
          exact (((Lp.memLp wg).norm.aestronglyMeasurable.pow 2).indicator₀ hset))
        (Lp.memLp wg).norm.integrable_sq
        (fun n => ae_of_all _ fun x => by
          split_ifs
          · simp
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
        (ae_of_all _ fun x => ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge |u.1 x|
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => by
        have hle : |u.1 x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        simp [hle]⟩)
    simpa only [integral_zero] using hhu
  -- 3. Surface jump convergence: `∫_Σ ρ [un_dom n - u]² / |[∇φ]| → 0`.
  have hsurf_tend : Tendsto (fun n =>
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * (g.traceJump (un_dom n - u).1 x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    have hdiff_trace : ∀ n, ∀ᵐ x ∂μTear,
        g.traceJump (un_dom n - u).1 x =
          (clamp (n : ℝ) (g.tracePlus u.1 x) - g.tracePlus u.1 x) -
          (clamp (n : ℝ) (g.traceMinus u.1 x) - g.traceMinus u.1 x) := by
      intro n
      have hdiff_Ω : ((un_dom n - u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
          fun y => clamp (n : ℝ) (u.1 y) - u.1 y := by
        filter_upwards [S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_sub (un_Lp n) u.1), hun_ae_Ω n]
          with y hsub hf
        change (un_Lp n - u.1 : Lp ℝ 2 S.μ) y = _
        rw [hsub, Pi.sub_apply, hf]
      have hae_comp : ∀ l, ((un_dom n - u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (componentRegion g.G g.Y l)]
          fun y => clamp (n : ℝ) (u.1 y) - u.1 y := fun l =>
        ae_restrict_of_ae_restrict_of_subset
          ((hStruct.componentRegion_subset_interior l).trans interior_subset) hdiff_Ω
      filter_upwards [hleb] with x ⟨hx, hvol_i, hvol_j, htm, htp, hint_i, hint_j, htm_eq, htp_eq⟩
      change x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y at hx
      rw [g.traceJump_congr_ae hae_comp x, TearGeometry.traceJump]
      have htm_d : g.traceMinus (fun y => clamp (n : ℝ) (u.1 y) - u.1 y) x =
          clamp (n : ℝ) (g.traceMinus u.1 x) - g.traceMinus u.1 x := by
        rw [htm_eq]
        unfold TearGeometry.traceMinus
        simp only [hx, ↓reduceDIte]
        exact sideTrace_comp_lipschitz_of_lebesgue hvol_i htm hint_i
          (lipschitzWith_clamp_sub_id (n : ℝ))
      have htp_d : g.tracePlus (fun y => clamp (n : ℝ) (u.1 y) - u.1 y) x =
          clamp (n : ℝ) (g.tracePlus u.1 x) - g.tracePlus u.1 x := by
        rw [htp_eq]
        unfold TearGeometry.tracePlus
        simp only [hx, ↓reduceDIte]
        exact sideTrace_comp_lipschitz_of_lebesgue hvol_j htp hint_j
          (lipschitzWith_clamp_sub_id (n : ℝ))
      rw [htm_d, htp_d]
    have h0 : (0 : ℝ) = ∫ _ in tear g.Ω g.G g.Y, (0 : ℝ)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := (integral_zero _ _).symm
    rw [h0]
    have htear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
      isOpen_interior.measurableSet.diff
        (isOpen_iUnion fun l => hStruct.isOpen_componentRegion l).measurableSet
    refine tendsto_integral_of_dominated_convergence
      (fun x => S.ρ x * (g.traceJump u.1 x) ^ 2 / ‖g.jumpGradPhi x‖)
      (fun n => by
        obtain ⟨_, hmeas_tr, hmeas_wt⟩ :=
          ae_lebesgue_point_on_tear hd hStruct ⟨(un_dom n - u).1, (un_dom n - u).2.1⟩
        have hrew : (fun x => S.ρ x * (g.traceJump (un_dom n - u).1 x) ^ 2 / ‖g.jumpGradPhi x‖) =
            fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump (un_dom n - u).1 x) ^ 2 := by
          ext x; ring
        rw [hrew]
        exact hmeas_wt.mul (hmeas_tr.pow 2))
      u.2.2
      (fun n => by
        filter_upwards [hdiff_trace n, ae_restrict_mem htear_m] with x htr hx_tear
        have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_tear.1)).le
        have hlip := (lipschitzWith_iff_dist_le_mul.mp
          (lipschitzWith_clamp_sub_id (n : ℝ)))
          (g.tracePlus u.1 x) (g.traceMinus u.1 x)
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have habs_le : |g.traceJump (un_dom n - u).1 x| ≤ |g.traceJump u.1 x| := by
          rw [htr]; exact hlip
        have hsq_le : (g.traceJump (un_dom n - u).1 x) ^ 2 ≤ (g.traceJump u.1 x) ^ 2 := by
          nlinarith [sq_abs (g.traceJump (un_dom n - u).1 x), sq_abs (g.traceJump u.1 x),
            abs_nonneg (g.traceJump (un_dom n - u).1 x), abs_nonneg (g.traceJump u.1 x)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hρ_nn) (norm_nonneg _))
      ?_
    filter_upwards [ae_all_iff.mpr hdiff_trace] with x hx_all
    obtain ⟨N, hN⟩ := exists_nat_ge (max |g.tracePlus u.1 x| |g.traceMinus u.1 x|)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => by
      have hle : max |g.tracePlus u.1 x| |g.traceMinus u.1 x| ≤ (n : ℝ) :=
        hN.trans (Nat.cast_le.mpr hn)
      have hp0 := clamp_sub_self_eq_zero ((le_max_left _ _).trans hle)
      have hm0 := clamp_sub_self_eq_zero ((le_max_right _ _).trans hle)
      dsimp only
      rw [hx_all n, hp0, hm0]
      simp⟩)
  -- 4. Combine all three limits.
  have hsum_tend : Tendsto (fun n =>
      ‖un_Lp n - u.1‖ ^ 2 +
      ((S.rhoMax * lam⁻¹) *
        (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨(un_dom n - u).1, (un_dom n - u).2.1⟩ x‖ ^ 2 ∂volume) +
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * (g.traceJump (un_dom n - u).1 x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
    have h := hL2_tend.add ((hbulk_tend.const_mul (S.rhoMax * lam⁻¹)).add hsurf_tend)
    simpa only [mul_zero, add_zero] using h
  obtain ⟨n, hn⟩ := (hsum_tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(n : ℝ), un_dom n, Nat.cast_nonneg n, ?_, ?_⟩
  · filter_upwards [hun_ae_Ω n] with x hx
    rw [hx]
    exact abs_clamp_le (Nat.cast_nonneg n) (u.1 x)
  · linarith [jumpQuadraticForm_le_bound hd hStruct (un_dom n - u)]

end TearLebesgueAndTruncation

/-! ## Section 3: Zero-Capacity Smooth Cutoffs and Stage B -/

section ZeroCapacityCutoffs

private lemma exists_bound_norm_of_continuous_hasCompactSupport {d : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, _, hmax⟩ := hf_supp.isCompact.exists_isMaxOn hne hf_cont.norm.continuousOn
    refine ⟨‖f x₀‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact isMaxOn_iff.mp hmax x hx
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact norm_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hx : x ∉ tsupport f := fun h => hne ⟨x, h⟩
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]

private lemma continuous_and_hasCompactSupport_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    Continuous (gradient f) ∧ HasCompactSupport (gradient f) := by
  have hcont : Continuous (gradient f) := by
    have heq : gradient f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
        fderiv ℝ f := by
      funext x
      rw [Function.comp_apply, ← toDual_gradient (𝕜 := ℝ) (f := f) (x := x),
        LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf_smooth.continuous_fderiv (by simp))
  have hsupp : HasCompactSupport (gradient f) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
    by_contra hnot
    have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfderiv0 : fderiv ℝ f x = 0 := by
      rw [hzero.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    have hgrad0 : gradient f x = 0 := by
      have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f x) = 0 := by
        rw [toDual_gradient, hfderiv0]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
        (h1.trans (map_zero _).symm)
    exact hx hgrad0
  exact ⟨hcont, hsupp⟩

private lemma lipschitzWith_of_contDiff_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨hcont_g, hsupp_g⟩ := continuous_and_hasCompactSupport_gradient hf_smooth hf_supp
  obtain ⟨M, hM_nn, hM_le⟩ := exists_bound_norm_of_continuous_hasCompactSupport hcont_g hsupp_g
  let L : ℝ≥0 := ⟨M, hM_nn⟩
  refine ⟨L, lipschitzWith_of_nnNorm_fderiv_le
    (hf_smooth.differentiable (by simp)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← toDual_gradient (𝕜 := ℝ) (f := f) (x := x),
    LinearIsometryEquiv.norm_map]
  exact hM_le x

private lemma integrable_sq_of_continuous_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    Integrable (fun x => (f x) ^ 2) volume :=
  ((continuous_pow 2).comp hf_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hf_supp (by norm_num))

/-- Uniform derivative and linear growth bound for `Real.smoothTransition`. -/
private lemma smoothTransition_deriv_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C) ∧
      (∀ t : ℝ, |Real.smoothTransition t| ≤ C * |t|) := by
  have hcont_d : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hcont_d.abs.continuousOn
  let C : ℝ := max 1 |deriv Real.smoothTransition t₀|
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_nn : 0 ≤ C := zero_le_one.trans hC1
  have hderiv_le : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
    intro t
    by_cases ht0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hC_nn
    · by_cases ht1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs =>
            Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const, abs_zero]
        exact hC_nn
      · have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
        exact (isMaxOn_iff.mp hmax t htIcc).trans (le_max_right _ _)
  have hval_le : ∀ t : ℝ, |Real.smoothTransition t| ≤ C * |t| := by
    intro t
    have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Real.smoothTransition x := fun x _ =>
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) x
    have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv Real.smoothTransition x‖ ≤ C := fun x _ => by
      rw [Real.norm_eq_abs]; exact hderiv_le x
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    simpa [Real.smoothTransition.zero, Real.norm_eq_abs] using hmvt
  exact ⟨C, hC1, hderiv_le, hval_le⟩

/-- Smooth compactly supported `[0, 1]` cutoff equal to `1` on an open neighborhood of a compact
set `Z` and vanishing at distance `≥ δ` from `Z`. -/
private lemma exists_smooth_cutoff_compact {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZ : IsCompact Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      IsOpen U ∧ Z ⊆ U ∧
      (∀ x ∈ U, θ x = 1) ∧
      (∀ x, (∀ z ∈ Z, δ ≤ dist x z) → θ x = 0) := by
  have hcov : Z ⊆ ⋃ z ∈ Z, Metric.ball z (δ / 2) := fun z hz =>
    Set.mem_biUnion hz (Metric.mem_ball_self (half_pos hδ))
  obtain ⟨Fset, hFZ, hFfin, hZF⟩ := hZ.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcov
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hFfin.toFinset
  have hF_sub : ∀ z ∈ F, z ∈ Z := fun z hz => hFZ (hFfin.mem_toFinset.mp hz)
  have hZF' : Z ⊆ ⋃ z ∈ F, Metric.ball z (δ / 2) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hZF hz)
    exact Set.mem_biUnion (hFfin.mem_toFinset.mpr hw) hzw
  let b : EuclideanSpace ℝ (Fin d) → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun _ => ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let bAt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x => (b z) (x - z)
  let θ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => Real.smoothTransition (∑ z ∈ F, bAt z x)
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ z ∈ F, Metric.ball z (δ / 2)
  have hθ_smooth : ContDiff ℝ ∞ θ := by
    refine Real.smoothTransition.contDiff.comp ?_
    refine ContDiff.sum fun z _ => ?_
    exact (b z).contDiff.comp (contDiff_id.sub contDiff_const)
  have hθ_supp : HasCompactSupport θ := by
    have hcomp_K : IsCompact (⋃ z ∈ F, Metric.closedBall z δ) :=
      F.isCompact_biUnion fun z _ => isCompact_closedBall z δ
    refine HasCompactSupport.of_support_subset_isCompact hcomp_K fun x hx => ?_
    by_contra hnot
    have hsum0 : ∑ z ∈ F, bAt z x = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hgt : δ < dist x z := by
        by_contra hle
        exact hnot (Set.mem_biUnion hz (Metric.mem_closedBall.mpr (not_lt.mp hle)))
      have hdist0 : (b z).rOut ≤ dist (x - z) 0 := by
        simpa [b, dist_eq_norm] using hgt.le
      exact (b z).zero_of_le_dist hdist0
    exact hx (by simp only [θ, hsum0, Real.smoothTransition.zero])
  have hθ_range : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hθ_one : ∀ x ∈ U, θ x = 1 := by
    intro x hx
    obtain ⟨z₀, hz₀F, hz₀_ball⟩ := Set.mem_iUnion₂.mp hx
    have hge1 : (1 : ℝ) ≤ ∑ z ∈ F, bAt z x := by
      have h1 : bAt z₀ x = 1 := by
        apply (b z₀).one_of_mem_closedBall
        simpa [b, Metric.mem_closedBall, dist_eq_norm, Metric.mem_ball] using hz₀_ball.le
      calc (1 : ℝ) = bAt z₀ x := h1.symm
        _ ≤ ∑ z ∈ F, bAt z x :=
          Finset.single_le_sum (f := fun z => bAt z x) (fun z _ => (b z).nonneg) hz₀F
    exact Real.smoothTransition.one_of_one_le hge1
  have hθ_zero : ∀ x, (∀ z ∈ Z, δ ≤ dist x z) → θ x = 0 := by
    intro x hx
    have hsum0 : ∑ z ∈ F, bAt z x = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hdist : δ ≤ dist x z := hx z (hF_sub z hz)
      have hdist0 : (b z).rOut ≤ dist (x - z) 0 := by
        simpa [b, dist_eq_norm] using hdist
      exact (b z).zero_of_le_dist hdist0
    simp only [θ, hsum0, Real.smoothTransition.zero]
  exact ⟨θ, U, hθ_smooth, hθ_supp, hθ_range, hU_open, hZF', hθ_one, hθ_zero⟩

/-- Pure-Mathlib smooth zero-capacity cutoff (`ζ = θ * smoothTransition (2 * f)`),
avoiding mollification while preserving `[0, 1]`, `ζ ≡ 1` on open `O ⊇ Z`, vanishing at distance
`≥ δ` from `Z`, and `∫ ζ² ≤ δ²`, `∫ ‖∇ζ‖² ≤ δ²`. -/
private lemma exists_zero_capacity_cutoff {d : ℕ} (hd : 2 ≤ d)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZ : IsCompact Z)
    (hZ_sf : ∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Z ⊆ ⋃ n, E n ∧ ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (O : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      IsOpen O ∧ Z ⊆ O ∧
      (∀ x ∈ O, ζ x = 1) ∧
      (∀ x, (∀ z ∈ Z, δ ≤ dist x z) → ζ x = 0) ∧
      (∫ x, (ζ x) ^ 2 ∂volume) ≤ δ ^ 2 ∧
      (∫ x, ‖gradient ζ x‖ ^ 2 ∂volume) ≤ δ ^ 2 := by
  obtain ⟨θ, U, hθ_sm, hθ_supp, hθ_rng, hU_open, hZU, hθ_one, hθ_zero⟩ :=
    exists_smooth_cutoff_compact hZ hδ
  obtain ⟨hcont_gθ, hsupp_gθ⟩ := continuous_and_hasCompactSupport_gradient hθ_sm hθ_supp
  obtain ⟨Mθ, hMθ_nn, hMθ_le⟩ := exists_bound_norm_of_continuous_hasCompactSupport hcont_gθ hsupp_gθ
  obtain ⟨Cτ, hCτ_1, hCτ_d, hCτ_v⟩ := smoothTransition_deriv_bound
  have hCτ_pos : 0 < Cτ := lt_of_lt_of_le zero_lt_one hCτ_1
  let Kconst : ℝ := 2 * Cτ * (2 + 2 * Mθ)
  have hK_pos : 0 < Kconst := by positivity
  let εZ : ℝ := δ / Kconst
  have hεZ_pos : 0 < εZ := div_pos hδ hK_pos
  obtain ⟨f, hf_sm, hf_supp, hf_ge1, hf_H1⟩ := ext_ziemer_zero_capacity hd hZ hZ_sf hεZ_pos
  let τ₂ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  let ζ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => θ x * τ₂ (f x)
  let O : Set (EuclideanSpace ℝ (Fin d)) := U ∩ { x | (1 / 2 : ℝ) < f x }
  have hτ₂_sm : ContDiff ℝ ∞ τ₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hζ_sm : ContDiff ℝ ∞ ζ := hθ_sm.mul (hτ₂_sm.comp hf_sm)
  have hζ_supp : HasCompactSupport ζ := hθ_supp.mul_right
  have hζ_rng : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x =>
    ⟨mul_nonneg (hθ_rng x).1 (Real.smoothTransition.nonneg _),
      (mul_le_mul (hθ_rng x).2 (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  have hO_open : IsOpen O := hU_open.inter (isOpen_lt continuous_const hf_sm.continuous)
  have hZO : Z ⊆ O := fun x hx => ⟨hZU hx, by
    change (1 / 2 : ℝ) < f x
    linarith [hf_ge1 x hx]⟩
  have hζ_one : ∀ x ∈ O, ζ x = 1 := fun x ⟨hxU, hxf⟩ => by
    dsimp only [ζ, τ₂]
    have hxf' : (1 / 2 : ℝ) < f x := hxf
    rw [hθ_one x hxU, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hζ_zero : ∀ x, (∀ z ∈ Z, δ ≤ dist x z) → ζ x = 0 := fun x hx => by
    dsimp only [ζ]
    rw [hθ_zero x hx, zero_mul]
  have hτ₂_deriv : ∀ t : ℝ, |deriv τ₂ t| ≤ 2 * Cτ := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * t)) (2 * t) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (2 * t)).hasDerivAt
    have hcomp : HasDerivAt τ₂ (deriv Real.smoothTransition (2 * t) * 2) t := hd2.comp t hd1
    rw [hcomp.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hCτ_d (2 * t)]
  have hτ₂_val : ∀ t : ℝ, |τ₂ t| ≤ 2 * Cτ * |t| := fun t => by
    have h1 := hCτ_v (2 * t)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hgrad_ζ : ∀ x, gradient ζ x =
      (θ x * deriv τ₂ (f x)) • gradient f x + τ₂ (f x) • gradient θ x := by
    intro x
    have hθ_fd : HasFDerivAt θ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient θ x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hθ_sm.differentiable (by simp) x).hasGradientAt)
    have hf_fd : HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hf_sm.differentiable (by simp) x).hasGradientAt)
    have hτ_d : HasDerivAt τ₂ (deriv τ₂ (f x)) (f x) :=
      ((hτ₂_sm.differentiable (by simp)) (f x)).hasDerivAt
    have hτf_fd : HasFDerivAt (fun y => τ₂ (f y))
        (deriv τ₂ (f x) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f x)) x :=
      hτ_d.comp_hasFDerivAt x hf_fd
    have hmul_fd := hθ_fd.mul hτf_fd
    have hgrad_at : HasGradientAt ζ
        ((θ x * deriv τ₂ (f x)) • gradient f x + τ₂ (f x) • gradient θ x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hmul_fd using 1
      simp only [map_add, map_smul, mul_smul]
    exact hgrad_at.gradient
  have hcont_gf_supp := continuous_and_hasCompactSupport_gradient hf_sm hf_supp
  have hcont_gζ_supp := continuous_and_hasCompactSupport_gradient hζ_sm hζ_supp
  have hint_f2 : Integrable (fun x => (f x) ^ 2) volume :=
    integrable_sq_of_continuous_hasCompactSupport hf_sm.continuous hf_supp
  have hint_gf2 : Integrable (fun x => ‖gradient f x‖ ^ 2) volume :=
    integrable_sq_of_continuous_hasCompactSupport hcont_gf_supp.1.norm hcont_gf_supp.2.norm
  have hint_ζ2 : Integrable (fun x => (ζ x) ^ 2) volume :=
    integrable_sq_of_continuous_hasCompactSupport hζ_sm.continuous hζ_supp
  have hint_gζ2 : Integrable (fun x => ‖gradient ζ x‖ ^ 2) volume :=
    integrable_sq_of_continuous_hasCompactSupport hcont_gζ_supp.1.norm hcont_gζ_supp.2.norm
  have hL2_le : ∫ x, (ζ x) ^ 2 ∂volume ≤ δ ^ 2 := by
    have hpt : ∀ x, (ζ x) ^ 2 ≤ Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) := by
      intro x
      have h1 : |ζ x| ≤ 2 * Cτ * |f x| := by
        calc |ζ x| = |θ x| * |τ₂ (f x)| := abs_mul _ _
          _ ≤ 1 * (2 * Cτ * |f x|) :=
              mul_le_mul (by rw [abs_of_nonneg (hθ_rng x).1]; exact (hθ_rng x).2)
                (hτ₂_val (f x)) (abs_nonneg _) zero_le_one
          _ = 2 * Cτ * |f x| := one_mul _
      have h2 : (ζ x) ^ 2 ≤ (2 * Cτ) ^ 2 * (f x) ^ 2 := by
        have hsq : |ζ x| ^ 2 ≤ (2 * Cτ * |f x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [mul_pow, sq_abs] using hsq
      have hle : 2 * Cτ ≤ Kconst := by
        dsimp only [Kconst]
        have h1' : (1 : ℝ) ≤ 2 + 2 * Mθ := by linarith
        simpa using mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 2 * Cτ)
      have h3 : (2 * Cτ) ^ 2 ≤ Kconst ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      calc (ζ x) ^ 2
          ≤ (2 * Cτ) ^ 2 * (f x) ^ 2 := h2
        _ ≤ Kconst ^ 2 * (f x) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ ≤ Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    calc ∫ x, (ζ x) ^ 2 ∂volume
        ≤ ∫ x, Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) ∂volume :=
          integral_mono hint_ζ2 ((hint_f2.add hint_gf2).const_mul _) hpt
      _ = Kconst ^ 2 * ((∫ x, (f x) ^ 2 ∂volume) + ∫ x, ‖gradient f x‖ ^ 2 ∂volume) := by
          rw [integral_const_mul, integral_add hint_f2 hint_gf2]
      _ ≤ Kconst ^ 2 * εZ ^ 2 := mul_le_mul_of_nonneg_left hf_H1 (sq_nonneg _)
      _ = δ ^ 2 := by dsimp only [εZ]; field_simp [hK_pos.ne']
  have hgrad_le : ∫ x, ‖gradient ζ x‖ ^ 2 ∂volume ≤ δ ^ 2 := by
    have hpt : ∀ x, ‖gradient ζ x‖ ^ 2 ≤ Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) := by
      intro x
      have hnorm : ‖gradient ζ x‖ ≤ (2 * Cτ) * ‖gradient f x‖ + (2 * Cτ * Mθ) * |f x| := by
        rw [hgrad_ζ x]
        calc ‖(θ x * deriv τ₂ (f x)) • gradient f x + τ₂ (f x) • gradient θ x‖
            ≤ ‖(θ x * deriv τ₂ (f x)) • gradient f x‖ + ‖τ₂ (f x) • gradient θ x‖ :=
              norm_add_le _ _
          _ = |θ x * deriv τ₂ (f x)| * ‖gradient f x‖ + |τ₂ (f x)| * ‖gradient θ x‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ (2 * Cτ) * ‖gradient f x‖ + (2 * Cτ * |f x|) * Mθ := by
              have h1 : |θ x * deriv τ₂ (f x)| ≤ 2 * Cτ := by
                rw [abs_mul, abs_of_nonneg (hθ_rng x).1]
                exact (mul_le_mul (hθ_rng x).2 (hτ₂_deriv (f x)) (abs_nonneg _) zero_le_one).trans
                  (by rw [one_mul])
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul (hτ₂_val (f x)) (hMθ_le x) (norm_nonneg _) (by positivity))
          _ = (2 * Cτ) * ‖gradient f x‖ + (2 * Cτ * Mθ) * |f x| := by ring
      have hsq1 : ‖gradient ζ x‖ ^ 2 ≤
          2 * ((2 * Cτ) * ‖gradient f x‖) ^ 2 + 2 * ((2 * Cτ * Mθ) * |f x|) ^ 2 := by
        nlinarith [norm_nonneg (gradient ζ x),
          sq_nonneg ((2 * Cτ) * ‖gradient f x‖ - (2 * Cτ * Mθ) * |f x|)]
      have hK_a : 2 * (2 * Cτ) ^ 2 ≤ Kconst ^ 2 := by
        dsimp only [Kconst]
        nlinarith [sq_nonneg Cτ, sq_nonneg Mθ]
      have hK_b : 2 * (2 * Cτ * Mθ) ^ 2 ≤ Kconst ^ 2 := by
        dsimp only [Kconst]
        nlinarith [sq_nonneg Cτ, sq_nonneg Mθ]
      calc ‖gradient ζ x‖ ^ 2
          ≤ (2 * (2 * Cτ) ^ 2) * ‖gradient f x‖ ^ 2 +
            (2 * (2 * Cτ * Mθ) ^ 2) * (f x) ^ 2 := by
              have hsq2 : ‖gradient ζ x‖ ^ 2 ≤
                  2 * ((2 * Cτ) ^ 2 * ‖gradient f x‖ ^ 2) +
                  2 * ((2 * Cτ * Mθ) ^ 2 * (f x) ^ 2) := by
                simpa [mul_pow, sq_abs] using hsq1
              linarith
        _ ≤ Kconst ^ 2 * ‖gradient f x‖ ^ 2 + Kconst ^ 2 * (f x) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hK_a (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hK_b (sq_nonneg _))
        _ = Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) := by ring
    calc ∫ x, ‖gradient ζ x‖ ^ 2 ∂volume
        ≤ ∫ x, Kconst ^ 2 * ((f x) ^ 2 + ‖gradient f x‖ ^ 2) ∂volume :=
          integral_mono hint_gζ2 ((hint_f2.add hint_gf2).const_mul _) hpt
      _ = Kconst ^ 2 * ((∫ x, (f x) ^ 2 ∂volume) + ∫ x, ‖gradient f x‖ ^ 2 ∂volume) := by
          rw [integral_const_mul, integral_add hint_f2 hint_gf2]
      _ ≤ Kconst ^ 2 * εZ ^ 2 := mul_le_mul_of_nonneg_left hf_H1 (sq_nonneg _)
      _ = δ ^ 2 := by dsimp only [εZ]; field_simp [hK_pos.ne']
  exact ⟨ζ, O, hζ_sm, hζ_supp, hζ_rng, hO_open, hZO, hζ_one, hζ_zero, hL2_le, hgrad_le⟩

private lemma isClosed_junctions_union_tearBoundary_aux {d k : ℕ} (g : TearGeometry d k) :
    IsClosed (junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y) := by
  let T₃ : Set (EuclideanSpace ℝ (Fin d)) := { x | 3 ≤ (activeClosures g.G g.Y x).card }
  have hT₃_eq : T₃ = ⋃ S : { S : Finset (Fin k) // 3 ≤ S.card },
      ⋂ l ∈ S.1, closure (componentRegion g.G g.Y l) := by
    ext x
    simp only [T₃, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hcard
      refine ⟨activeClosures g.G g.Y x, hcard, fun l hl => ?_⟩
      simpa [activeClosures] using hl
    · rintro ⟨S, hScard, hSmem⟩
      have hsub : S ⊆ activeClosures g.G g.Y x := fun l hl => by
        simpa [activeClosures] using hSmem l hl
      exact hScard.trans (Finset.card_le_card hsub)
  have hT₃_closed : IsClosed T₃ := by
    rw [hT₃_eq]
    exact isClosed_iUnion_of_finite fun S => isClosed_biInter fun _ _ => isClosed_closure
  have hmem_tear_of_two : ∀ x ∈ interior g.Ω, 2 ≤ (activeClosures g.G g.Y x).card →
      x ∈ tear g.Ω g.G g.Y := by
    intro x hx_int hcard
    refine ⟨hx_int, ?_⟩
    rintro ⟨_, ⟨l, rfl⟩, hxl⟩
    obtain ⟨i, hi, j, hj, hij⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard)
    have hpick : ∃ m ∈ activeClosures g.G g.Y x, m ≠ l := by
      by_cases hil : i = l
      · exact ⟨j, hj, hil ▸ hij.symm⟩
      · exact ⟨i, hi, hil⟩
    rcases hpick with ⟨m, hm, hml⟩
    have hxm : x ∈ closure (componentRegion g.G g.Y m) := by simpa [activeClosures] using hm
    rw [← g.image_Y_eq_closure_componentRegion m] at hxm
    rcases hxm with ⟨q, hqYm, hqG⟩
    have hqYl : q ∈ g.Y l := g.preimage_componentRegion_subset l q (hqG.symm ▸ hxl)
    exact Set.disjoint_left.mp (g.disjoint_Y hml) hqYm hqYl
  have hJ_tear : junctions g.Ω g.G g.Y ⊆ tear g.Ω g.G g.Y := fun _ hy => hy.1
  have hJ_T₃ : junctions g.Ω g.G g.Y ⊆ T₃ := fun _ hy => hy.2
  have hJ_Ω : junctions g.Ω g.G g.Y ⊆ g.Ω := fun _ hy => interior_subset hy.1.1
  have hcl_J : closure (junctions g.Ω g.G g.Y) ⊆
      junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y := by
    intro x hx
    have hx_cl_tear : x ∈ closure (tear g.Ω g.G g.Y) := closure_mono hJ_tear hx
    have hx_T₃ : x ∈ T₃ := hT₃_closed.closure_subset_iff.mpr hJ_T₃ hx
    have hx_Ω : x ∈ g.Ω := g.isCompact_Ω.isClosed.closure_subset_iff.mpr hJ_Ω hx
    by_cases hx_int : x ∈ interior g.Ω
    · have hcard2 : 2 ≤ (activeClosures g.G g.Y x).card :=
        le_trans (by decide : 2 ≤ 3) hx_T₃
      exact Or.inl ⟨hmem_tear_of_two x hx_int hcard2, hx_T₃⟩
    · exact Or.inr ⟨hx_cl_tear, ⟨subset_closure hx_Ω, hx_int⟩⟩
  have hTB_closed : IsClosed (tearBoundary g.Ω g.G g.Y) :=
    isClosed_closure.inter isClosed_frontier
  rw [← closure_subset_iff_isClosed, closure_union, hTB_closed.closure_eq]
  exact Set.union_subset hcl_J Set.subset_union_right

/-- Compactness, `σ`-finiteness for `μHE[d-2]`, and `volume`/`μHE[d-1]`-nullity of the
singular set `Z = Σ_J ∪ ∂Σ`. -/
private lemma singularSet_props {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    let g := hStruct.toTearGeometry
    let Z := junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y
    IsCompact Z ∧
    (∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Z ⊆ ⋃ n, E n ∧ ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤) ∧
    volume Z = 0 ∧
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) Z = 0 := by
  set g := hStruct.toTearGeometry
  set Z := junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y
  have hZ_sub_Ω : Z ⊆ S.Ω := by
    intro x hx
    rcases hx with hJ | hB
    · exact interior_subset hJ.1.1
    · exact S.isCompact_Ω.isClosed.frontier_subset hB.2
  have hZ_comp : IsCompact Z :=
    S.isCompact_Ω.of_isClosed_subset (isClosed_junctions_union_tearBoundary_aux g) hZ_sub_Ω
  have hJ_fin : (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) < ⊤ := by
    have hsub : junctions g.Ω g.G g.Y ⊆
        { x ∈ S.Ω | 3 ≤ (activeClosures g.G g.Y x).card } :=
      fun _ hx => ⟨interior_subset hx.1.1, hx.2⟩
    exact (measure_mono hsub).trans_lt hStruct.hausdorff_three_closures_lt_top
  obtain ⟨E, hEB, hEfin⟩ := hStruct.sigmaFinite_tearBoundary
  let E' : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    match n with
    | 0 => junctions g.Ω g.G g.Y
    | m + 1 => E m
  have hZ_sf : Z ⊆ ⋃ n, E' n ∧
      ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E' n) < ⊤ := by
    refine ⟨fun x hx => ?_, fun n => ?_⟩
    · rcases hx with hJ | hB
      · exact Set.mem_iUnion.mpr ⟨0, hJ⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hEB hB)
        exact Set.mem_iUnion.mpr ⟨m + 1, hm⟩
    · cases n with
      | zero => exact hJ_fin
      | succ m => exact hEfin m
  have hvol_Z : volume Z = 0 := by
    have hsub : Z ⊆ tear g.Ω g.G g.Y ∪ frontier S.Ω := by
      intro x hx
      rcases hx with hJ | hB
      · exact Or.inl hJ.1
      · exact Or.inr hB.2
    exact measure_mono_null hsub
      (measure_union_null hStruct.volume_tear_eq_zero S.volume_frontier_eq_zero)
  have hH_Z : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) Z = 0 := by
    have hlt : d - 2 < d - 1 := by omega
    have hEn0 : ∀ n, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (E' n) = 0 := fun n => by
      rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hlt (E' n) with h0 | htop
      · exact h0
      · exact absurd htop (hZ_sf.2 n).ne
    exact measure_mono_null hZ_sf.1 (measure_iUnion_null hEn0)
  exact ⟨hZ_comp, ⟨E', hZ_sf⟩, hvol_Z, hH_Z⟩

/-- **Stage B (Zero-capacity cutoff):** every bounded `u_M ∈ D(Q)` is approximated in `H¹_Q`-form
norm by `(1 - ζ) u_M ∈ D(Q)` where `ζ ∈ C_c^∞(ℝ^d; [0, 1])` equals `1` on an open neighborhood `O`
of `Z = Σ_J ∪ ∂Σ`. -/
private lemma exists_cutoff_approx_jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {M : ℝ} (hM : 0 ≤ M)
    (uM : (jumpQuadraticForm hd S hStruct).domain)
    (huM_bdd : ∀ᵐ x ∂volume.restrict S.Ω, |uM.1 x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (O : Set (EuclideanSpace ℝ (Fin d)))
      (w : (jumpQuadraticForm hd S hStruct).domain),
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      IsOpen O ∧
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ∪
        tearBoundary hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y
          ⊆ O ∧
      (∀ x ∈ O, ζ x = 1) ∧
      ((w.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
        fun x => (1 - ζ x) * uM.1 x) ∧
      ‖(w.1 : Lp ℝ 2 S.μ) - uM.1‖ ^ 2 + (jumpQuadraticForm hd S hStruct).form (w - uM) < ε := by
  set g := hStruct.toTearGeometry
  set Z := junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  set wg := weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨uM.1, uM.2.1⟩
  have hwg_spec : HasWeakGradientOn hStruct.bulkOpen uM.1 wg :=
    hasWeakGradientOn_weakGradOn S _ _ ⟨uM.1, uM.2.1⟩
  obtain ⟨hZ_comp, hZ_sf, hvol_Z, hH_Z⟩ := singularSet_props hd hStruct
  obtain ⟨hleb, _, _⟩ := ae_lebesgue_point_on_tear hd hStruct ⟨uM.1, uM.2.1⟩
  have hcut : ∀ n : ℕ, ∃ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (O : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      IsOpen O ∧ Z ⊆ O ∧ (∀ x ∈ O, ζ x = 1) ∧
      (∀ x, (∀ z ∈ Z, (1 : ℝ) / ((n : ℝ) + 1) ≤ dist x z) → ζ x = 0) ∧
      (∫ x, (ζ x) ^ 2 ∂volume) ≤ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 ∧
      (∫ x, ‖gradient ζ x‖ ^ 2 ∂volume) ≤ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := fun n =>
    exists_zero_capacity_cutoff hd hZ_comp hZ_sf (by positivity)
  choose ζ O hζ_sm hζ_supp hζ_rng hO_open hZO hζ_one hζ_zero hζ_L2 hζ_grad using hcut
  -- For every `x ∉ Z`, `ζ n x = 0` for all sufficiently large `n`.
  have hζ_tend_compl : ∀ x, x ∉ Z → Tendsto (fun n => ζ n x) atTop (𝓝 0) := by
    intro x hx
    obtain ⟨r, hr_pos, hball_compl⟩ := Metric.isOpen_iff.mp hZ_comp.isClosed.isOpen_compl x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => by
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ r := by
        calc (1 : ℝ) / ((n : ℝ) + 1)
            ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
              gcongr
          _ ≤ r := hN.le
      symm
      refine hζ_zero n x fun z hz => hle.trans ?_
      by_contra hlt
      exact hball_compl (Metric.mem_ball.mpr (by rw [dist_comm]; exact not_le.mp hlt)) hz⟩)
  -- Construct `z_n := ζ_n * uM ∈ D(Q)` and `w_n := uM - z_n ∈ D(Q)`.
  have hzn_memLp : ∀ n, MemLp (fun x => ζ n x * uM.1 x) 2 S.μ := fun n =>
    (Lp.memLp uM.1).mono
      ((hζ_sm n).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable uM.1))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ_rng n x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hζ_rng n x).2)
  let zn_Lp : ℕ → Lp ℝ 2 S.μ := fun n => (hzn_memLp n).toLp (fun x => ζ n x * uM.1 x)
  have hzn_ae_μ : ∀ n, (zn_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
      fun x => ζ n x * uM.1 x := fun n => (hzn_memLp n).coeFn_toLp
  have hzn_ae_Ω : ∀ n, (zn_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
      fun x => ζ n x * uM.1 x := fun n => S.ae_μ_iff_ae_volume_Ω.mp (hzn_ae_μ n)
  have hzn_h1 : ∀ n, HasWeakGradientOn hStruct.bulkOpen (zn_Lp n)
      (fun x => ζ n x • wg x + uM.1 x • gradient (ζ n) x) := fun n =>
    hasWeakGradientOn_congr_ae
      (hStruct.volume_restrict_bulkOpen_eq.symm ▸ (hzn_ae_Ω n).symm)
      (ae_eq_refl _)
      (hasWeakGradientOn_mul_smooth hwg_spec (hζ_sm n) (hζ_supp n))
  have hzn_sob : ∀ n,
      zn_Lp n ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    fun n => mem_sobolevH1On_of_hasWeakGradientOn (hzn_h1 n)
  have hzn_trace : ∀ n, ∀ᵐ x ∂μTear,
      g.traceJump (zn_Lp n) x = ζ n x * g.traceJump uM.1 x := by
    intro n
    have hae_comp : ∀ l, (zn_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] fun x => ζ n x * uM.1 x := fun l =>
      ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset) (hzn_ae_Ω n)
    have hbdd_comp : ∀ l, ∀ᵐ y ∂volume.restrict (componentRegion g.G g.Y l), |uM.1 y| ≤ M :=
      fun l => ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset) huM_bdd
    filter_upwards [hleb] with x ⟨hx, hvol_i, hvol_j, htm, htp, hint_i, hint_j, htm_eq, htp_eq⟩
    change x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y at hx
    rw [g.traceJump_congr_ae hae_comp x, TearGeometry.traceJump, TearGeometry.traceJump]
    have htm_z : g.traceMinus (fun y => ζ n y * uM.1 y) x = ζ n x * g.traceMinus uM.1 x := by
      rw [htm_eq]
      unfold TearGeometry.traceMinus
      simp only [hx, ↓reduceDIte]
      exact sideTrace_mul_continuous_of_lebesgue (hStruct.isOpen_componentRegion _) hM
        (hbdd_comp _) hvol_i htm hint_i (hζ_sm n).continuous
    have htp_z : g.tracePlus (fun y => ζ n y * uM.1 y) x = ζ n x * g.tracePlus uM.1 x := by
      rw [htp_eq]
      unfold TearGeometry.tracePlus
      simp only [hx, ↓reduceDIte]
      exact sideTrace_mul_continuous_of_lebesgue (hStruct.isOpen_componentRegion _) hM
        (hbdd_comp _) hvol_j htp hint_j (hζ_sm n).continuous
    rw [htm_z, htp_z]
    ring
  have htear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (isOpen_iUnion fun l => hStruct.isOpen_componentRegion l).measurableSet
  have hzn_surf : ∀ n, IntegrableOn
      (fun x => S.ρ x * (g.traceJump (zn_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖)
      (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro n
    obtain ⟨_, hmeas_tr, hmeas_wt⟩ := ae_lebesgue_point_on_tear hd hStruct ⟨zn_Lp n, hzn_sob n⟩
    have hmeas_int : AEStronglyMeasurable
        (fun x => S.ρ x * (g.traceJump (zn_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) μTear := by
      have hrew : (fun x => S.ρ x * (g.traceJump (zn_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) =
          fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump (zn_Lp n) x) ^ 2 := by
        ext x; ring
      rw [hrew]
      exact hmeas_wt.mul (hmeas_tr.pow 2)
    refine uM.2.2.mono' hmeas_int ?_
    filter_upwards [hzn_trace n, ae_restrict_mem htear_m] with x htr hx_tear
    have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_tear.1)).le
    have hζ_sq : (ζ n x) ^ 2 ≤ 1 := by nlinarith [(hζ_rng n x).1, (hζ_rng n x).2]
    have hsq_le : (g.traceJump (zn_Lp n) x) ^ 2 ≤ (g.traceJump uM.1 x) ^ 2 := by
      rw [htr, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hζ_sq
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hρ_nn) (norm_nonneg _)
  let zn_dom : ℕ → (jumpQuadraticForm hd S hStruct).domain :=
    fun n => ⟨zn_Lp n, hzn_sob n, hzn_surf n⟩
  let wn_dom : ℕ → (jumpQuadraticForm hd S hStruct).domain := fun n => uM - zn_dom n
  have hwn_sub : ∀ n, wn_dom n - uM = -zn_dom n := fun n => by
    dsimp only [wn_dom]; abel
  have hQ_neg : ∀ n, (jumpQuadraticForm hd S hStruct).form (wn_dom n - uM) =
      (jumpQuadraticForm hd S hStruct).form (zn_dom n) := fun n => by
    rw [hwn_sub n]
    let z : jumpDomain hd S hStruct := zn_dom n
    change jumpBilinForm hd S hStruct (-z) (-z) = jumpBilinForm hd S hStruct z z
    simp
  -- 1. `L²(μ)` error: `‖wn_dom n - uM‖² = ‖zn_Lp n‖² → 0`.
  have hL2_tend : Tendsto (fun n => ‖(wn_dom n).1 - uM.1‖ ^ 2) atTop (𝓝 0) := by
    have hle : ∀ n, ‖(wn_dom n).1 - uM.1‖ ^ 2 ≤
        S.rhoMax * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      intro n
      have hnorm_eq : ‖(wn_dom n).1 - uM.1‖ ^ 2 = ‖zn_Lp n‖ ^ 2 := by
        have h1 : (wn_dom n).1 - uM.1 = -zn_Lp n := by
          change (uM.1 - zn_Lp n) - uM.1 = -zn_Lp n; abel
        rw [h1, norm_neg]
      rw [hnorm_eq, norm_sq_Lp_eq_integral]
      have hint_μ : Integrable (fun x => (zn_Lp n x) ^ 2) S.μ := (Lp.memLp (zn_Lp n)).integrable_sq
      have hint_vol : Integrable (fun x => (zn_Lp n x) ^ 2) (volume.restrict S.Ω) :=
        (S.memLp_volume_of_memLp_μ (Lp.memLp (zn_Lp n))).integrable_sq
      have h1 := integral_μ_le_rhoMax_mul_volume (ae_of_all _ fun _ => sq_nonneg _) hint_μ hint_vol
      have hint_ζ_all : Integrable (fun x => (ζ n x) ^ 2) volume :=
        integrable_sq_of_continuous_hasCompactSupport (hζ_sm n).continuous (hζ_supp n)
      have h2 : (∫ x in S.Ω, (zn_Lp n x) ^ 2 ∂volume) ≤ M ^ 2 * ∫ x, (ζ n x) ^ 2 ∂volume := by
        have h2a : (∫ x in S.Ω, (zn_Lp n x) ^ 2 ∂volume) ≤
            ∫ x in S.Ω, M ^ 2 * (ζ n x) ^ 2 ∂volume := by
          refine integral_mono_ae hint_vol (hint_ζ_all.integrableOn.const_mul _) ?_
          filter_upwards [hzn_ae_Ω n, huM_bdd] with x hzx hbdd
          rw [hzx, mul_pow]
          have hsq : (uM.1 x) ^ 2 ≤ M ^ 2 := by
            nlinarith [sq_abs (uM.1 x), abs_nonneg (uM.1 x)]
          nlinarith [sq_nonneg (ζ n x)]
        calc (∫ x in S.Ω, (zn_Lp n x) ^ 2 ∂volume)
            ≤ M ^ 2 * ∫ x in S.Ω, (ζ n x) ^ 2 ∂volume := by rwa [integral_const_mul] at h2a
          _ ≤ M ^ 2 * ∫ x, (ζ n x) ^ 2 ∂volume := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
              exact setIntegral_le_integral hint_ζ_all (ae_of_all _ fun _ => sq_nonneg _)
      calc ∫ x, (zn_Lp n x) ^ 2 ∂S.μ
          ≤ S.rhoMax * ∫ x in S.Ω, (zn_Lp n x) ^ 2 ∂volume := h1
        _ ≤ S.rhoMax * (M ^ 2 * ∫ x, (ζ n x) ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left h2 S.rhoMax_pos.le
        _ ≤ S.rhoMax * (M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hζ_L2 n) (sq_nonneg M))
              S.rhoMax_pos.le
        _ = S.rhoMax * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by ring
    have hupper : Tendsto (fun n : ℕ => S.rhoMax * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.pow 2).const_mul (S.rhoMax * M ^ 2)
    exact squeeze_zero (fun _ => sq_nonneg _) hle hupper
  -- 2. Bulk gradient error: `∫_Ω ‖∇(zn_dom n)‖² → 0`.
  have hbulk_tend : Tendsto (fun n =>
      ∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
        ⟨(zn_dom n).1, (zn_dom n).2.1⟩ x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have hsplit : ∀ n,
        (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨(zn_dom n).1, (zn_dom n).2.1⟩ x‖ ^ 2 ∂volume) ≤
        (2 * ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume) +
        (2 * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
      intro n
      have hwg_z := weakGradOn_ae_eq ⟨(zn_dom n).1, (zn_dom n).2.1⟩ (hzn_h1 n)
      have hcont_gζ := continuous_and_hasCompactSupport_gradient (hζ_sm n) (hζ_supp n)
      have hint_gζ_all : Integrable (fun x => ‖gradient (ζ n) x‖ ^ 2) volume :=
        integrable_sq_of_continuous_hasCompactSupport hcont_gζ.1.norm hcont_gζ.2.norm
      have hint_term1 : Integrable (fun x => (ζ n x) ^ 2 * ‖wg x‖ ^ 2) (volume.restrict S.Ω) := by
        refine (Lp.memLp wg).norm.integrable_sq.mono'
          (((hζ_sm n).continuous.pow 2).aestronglyMeasurable.mul
            ((Lp.memLp wg).norm.aestronglyMeasurable.pow 2))
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hζ2 : (ζ n x) ^ 2 ≤ 1 := by nlinarith [(hζ_rng n x).1, (hζ_rng n x).2]
        exact mul_le_of_le_one_left (sq_nonneg _) hζ2
      have h1 : (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
            ⟨(zn_dom n).1, (zn_dom n).2.1⟩ x‖ ^ 2 ∂volume) ≤
          ∫ x in S.Ω, (2 * ((ζ n x) ^ 2 * ‖wg x‖ ^ 2) +
            (2 * M ^ 2) * ‖gradient (ζ n) x‖ ^ 2) ∂volume := by
        refine integral_mono_ae
          (Lp.memLp (weakGradOn S _ _ ⟨(zn_dom n).1, (zn_dom n).2.1⟩)).norm.integrable_sq
          ((hint_term1.const_mul 2).add (hint_gζ_all.integrableOn.const_mul (2 * M ^ 2))) ?_
        filter_upwards [hwg_z, huM_bdd] with x hzx hbdd
        rw [hzx]
        have htri : ‖ζ n x • wg x + uM.1 x • gradient (ζ n) x‖ ≤
            |ζ n x| * ‖wg x‖ + |uM.1 x| * ‖gradient (ζ n) x‖ := by
          calc ‖ζ n x • wg x + uM.1 x • gradient (ζ n) x‖
              ≤ ‖ζ n x • wg x‖ + ‖uM.1 x • gradient (ζ n) x‖ := norm_add_le _ _
            _ = |ζ n x| * ‖wg x‖ + |uM.1 x| * ‖gradient (ζ n) x‖ := by
                simp [norm_smul, Real.norm_eq_abs]
        have hsq : ‖ζ n x • wg x + uM.1 x • gradient (ζ n) x‖ ^ 2 ≤
            2 * (|ζ n x| * ‖wg x‖) ^ 2 + 2 * (|uM.1 x| * ‖gradient (ζ n) x‖) ^ 2 := by
          nlinarith [norm_nonneg (ζ n x • wg x + uM.1 x • gradient (ζ n) x),
            sq_nonneg (|ζ n x| * ‖wg x‖ - |uM.1 x| * ‖gradient (ζ n) x‖)]
        have hM2 : (uM.1 x) ^ 2 ≤ M ^ 2 := by
          nlinarith [sq_abs (uM.1 x), abs_nonneg (uM.1 x)]
        calc ‖ζ n x • wg x + uM.1 x • gradient (ζ n) x‖ ^ 2
            ≤ 2 * ((ζ n x) ^ 2 * ‖wg x‖ ^ 2) + 2 * ((uM.1 x) ^ 2 * ‖gradient (ζ n) x‖ ^ 2) := by
              simpa [mul_pow, sq_abs] using hsq
          _ ≤ 2 * ((ζ n x) ^ 2 * ‖wg x‖ ^ 2) + (2 * M ^ 2) * ‖gradient (ζ n) x‖ ^ 2 := by
              nlinarith [sq_nonneg ‖gradient (ζ n) x‖]
      have h2 : ∫ x in S.Ω, ‖gradient (ζ n) x‖ ^ 2 ∂volume ≤
          ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 :=
        (setIntegral_le_integral hint_gζ_all (ae_of_all _ fun _ => sq_nonneg _)).trans (hζ_grad n)
      calc (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
              ⟨(zn_dom n).1, (zn_dom n).2.1⟩ x‖ ^ 2 ∂volume)
          ≤ (2 * ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume) +
            (2 * M ^ 2) * ∫ x in S.Ω, ‖gradient (ζ n) x‖ ^ 2 ∂volume := by
              rw [integral_add (hint_term1.const_mul 2)
                (hint_gζ_all.integrableOn.const_mul (2 * M ^ 2)),
                integral_const_mul, integral_const_mul] at h1
              exact h1
        _ ≤ (2 * ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume) +
            (2 * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
              linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * M ^ 2)]
    have hterm1_tend : Tendsto (fun n => ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume)
        atTop (𝓝 0) := by
      have hhu : Tendsto (fun n => ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume)
          atTop (𝓝 (∫ _ in S.Ω, (0 : ℝ) ∂volume)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖wg x‖ ^ 2)
          (fun n => ((hζ_sm n).continuous.pow 2).aestronglyMeasurable.mul
            ((Lp.memLp wg).norm.aestronglyMeasurable.pow 2))
          (Lp.memLp wg).norm.integrable_sq
          (fun n => ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hζ2 : (ζ n x) ^ 2 ≤ 1 := by nlinarith [(hζ_rng n x).1, (hζ_rng n x).2]
            exact mul_le_of_le_one_left (sq_nonneg _) hζ2)
          ?_
        have hnotZ : ∀ᵐ x ∂volume.restrict S.Ω, x ∉ Z :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa [Z] using hvol_Z))
        filter_upwards [hnotZ] with x hx
        simpa using ((hζ_tend_compl x hx).pow 2).mul_const (‖wg x‖ ^ 2)
      simpa only [integral_zero] using hhu
    have hterm2_tend : Tendsto (fun n : ℕ => 2 * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.pow 2).const_mul (2 * M ^ 2)
    have hupper : Tendsto (fun n =>
        (2 * ∫ x in S.Ω, (ζ n x) ^ 2 * ‖wg x‖ ^ 2 ∂volume) +
        (2 * M ^ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      simpa using (hterm1_tend.const_mul 2).add hterm2_tend
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hsplit hupper
  -- 3. Surface jump error: `∫_Σ ρ [zn_dom n]² / |[∇φ]| → 0`.
  have hsurf_tend : Tendsto (fun n =>
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * (g.traceJump (zn_dom n).1 x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    have hhu : Tendsto (fun n =>
        ∫ x in tear g.Ω g.G g.Y,
          S.ρ x * (g.traceJump (zn_dom n).1 x) ^ 2 / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 (∫ _ in tear g.Ω g.G g.Y, (0 : ℝ)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => S.ρ x * (g.traceJump uM.1 x) ^ 2 / ‖g.jumpGradPhi x‖)
        (fun n => by
          obtain ⟨_, hmeas_tr, hmeas_wt⟩ :=
            ae_lebesgue_point_on_tear hd hStruct ⟨zn_Lp n, hzn_sob n⟩
          have hrew : (fun x => S.ρ x * (g.traceJump (zn_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) =
              fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump (zn_Lp n) x) ^ 2 := by
            ext x; ring
          rw [hrew]
          exact hmeas_wt.mul (hmeas_tr.pow 2))
        uM.2.2
        (fun n => by
          filter_upwards [hzn_trace n, ae_restrict_mem htear_m] with x htr hx_tear
          have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_tear.1)).le
          have hζ2 : (ζ n x) ^ 2 ≤ 1 := by nlinarith [(hζ_rng n x).1, (hζ_rng n x).2]
          have hsq_le : (g.traceJump (zn_Lp n) x) ^ 2 ≤ (g.traceJump uM.1 x) ^ 2 := by
            rw [htr, mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) hζ2
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hρ_nn)
            (norm_nonneg _))
        ?_
      have hnotZ : ∀ᵐ x ∂μTear, x ∉ Z :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa [Z] using hH_Z))
      filter_upwards [hnotZ, ae_all_iff.mpr hzn_trace] with x hx hx_all
      have hrew_n : (fun n => S.ρ x * (g.traceJump (zn_Lp n) x) ^ 2 / ‖g.jumpGradPhi x‖) =
          fun n => (ζ n x) ^ 2 * (S.ρ x * (g.traceJump uM.1 x) ^ 2 / ‖g.jumpGradPhi x‖) := by
        ext n
        rw [hx_all n]
        ring
      rw [hrew_n]
      simpa using ((hζ_tend_compl x hx).pow 2).mul_const
        (S.ρ x * (g.traceJump uM.1 x) ^ 2 / ‖g.jumpGradPhi x‖)
    simpa only [integral_zero] using hhu
  -- 4. Combine the three limits.
  have hsum_tend : Tendsto (fun n =>
      ‖(wn_dom n).1 - uM.1‖ ^ 2 +
      ((S.rhoMax * lam⁻¹) *
        (∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨(zn_dom n).1, (zn_dom n).2.1⟩ x‖ ^ 2 ∂volume) +
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * (g.traceJump (zn_dom n).1 x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
    have h := hL2_tend.add ((hbulk_tend.const_mul (S.rhoMax * lam⁻¹)).add hsurf_tend)
    simpa only [mul_zero, add_zero] using h
  obtain ⟨n, hn⟩ := (hsum_tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨ζ n, O n, wn_dom n, hζ_sm n, hζ_supp n, hζ_rng n, hO_open n, hZO n, hζ_one n, ?_, ?_⟩
  · filter_upwards [S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_sub uM.1 (zn_Lp n)), hzn_ae_Ω n]
      with x hsub hzx
    change (uM.1 - zn_Lp n : Lp ℝ 2 S.μ) x = _
    rw [hsub, Pi.sub_apply, hzx]
    ring
  · rw [hQ_neg n]
    linarith [jumpQuadraticForm_le_bound hd hStruct (zn_dom n)]

end ZeroCapacityCutoffs

/-! ## Section 4: Stage C (Componentwise Lipschitz Pullback & Chart Trace Bounds) -/

section ComponentwiseLipschitzApprox

/-- Any `ψ ∈ C_c^∞(ℝ^d)` has weak gradient `∇ψ` on any open set `U ⊆ ℝ^d`. -/
private lemma hasWeakGradientOn_of_contDiff_hasCompactSupport_open {d : ℕ} [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    HasWeakGradientOn U f (gradient f) := by
  obtain ⟨hg_cont, hg_supp⟩ := continuous_and_hasCompactSupport_gradient hf_diff hf_supp
  have hf_mem : MemLp f 2 (volume.restrict (U : Set _)) :=
    (hf_diff.continuous.memLp_of_hasCompactSupport hf_supp).mono_measure Measure.restrict_le_self
  have hg_mem : MemLp (gradient f) 2 (volume.restrict (U : Set _)) :=
    (hg_cont.memLp_of_hasCompactSupport hg_supp).mono_measure Measure.restrict_le_self
  refine ⟨hf_mem, hg_mem, fun ψ => ?_⟩
  have hf1 : ContDiff ℝ 1 f := contDiff_one_of_infty hf_diff
  have hψ1 : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    contDiff_one_of_infty ψ.contDiff
  have hF_diff : ContDiff ℝ 1 (fun y => f y • ψ y) := hf1.smul hψ1
  have hF_supp : HasCompactSupport (fun y => f y • ψ y) :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx =>
      subset_tsupport _ fun h0 => hx (by simp [h0])
  have hzero := integral_vecDiv_eq_zero_of_hasCompactSupport hF_diff hF_supp
  have hcompl : ∀ x, x ∉ (U : Set _) → vecDiv (fun y => f y • ψ y) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (fun y => f y • ψ y) := fun hmem => by
      have hsub : tsupport (fun y => f y • ψ y) ⊆ tsupport (ψ : _ → _) :=
        closure_minimal (fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0]))
          (isClosed_tsupport _)
      exact hx (ψ.tsupport_subset (hsub hmem))
    exact vecDiv_eq_zero_of_notMem_tsupport hnot
  have hset : ∫ x in (U : Set _), vecDiv (fun y => f y • ψ y) x ∂volume = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).trans hzero
  have hψ_mem := testFunction_memLp_restrict U ψ
  have hdiv_mem : MemLp (vecDiv (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      2 (volume.restrict (U : Set _)) := testFunction_vecDiv_memLp_restrict U ψ
  have hint1 : IntegrableOn (fun x => ⟪gradient f x, ψ x⟫) (U : Set _) volume :=
    memLp_integrable_inner hg_mem hψ_mem
  have hint2 : IntegrableOn (fun x => f x * vecDiv ψ x) (U : Set _) volume :=
    hf_mem.integrable_mul hdiv_mem
  have hadd : (∫ x in (U : Set _), ⟪gradient f x, ψ x⟫ ∂volume) +
      (∫ x in (U : Set _), f x * vecDiv ψ x ∂volume) = 0 := by
    rw [← integral_add hint1 hint2]
    have heq : (fun x => ⟪gradient f x, ψ x⟫ + f x * vecDiv ψ x) =
        fun x => vecDiv (fun y => f y • ψ y) x := funext fun x => (vecDiv_smul hf1 hψ1 x).symm
    rw [heq, hset]
  exact eq_neg_of_add_eq_zero_left hadd

/-- On a finite cover `A ⊆ ⋃ i ∈ F, B i`, a nonnegative function that is integrable on each
`A ∩ B i` is integrable on `A`, with integral bounded by the sum over `i ∈ F`. -/
private lemma setIntegral_le_sum_finset_of_nonneg {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset ι) {A : Set α} {B : ι → Set α}
    (hA : MeasurableSet A) (hB : ∀ i ∈ F, MeasurableSet (B i))
    (hcov : A ⊆ ⋃ i ∈ F, B i)
    {f : α → ℝ} (hf_nn : ∀ x ∈ A, 0 ≤ f x)
    (hf_int : ∀ i ∈ F, IntegrableOn f (A ∩ B i) μ) :
    IntegrableOn f A μ ∧
    ∫ x in A, f x ∂μ ≤ ∑ i ∈ F, ∫ x in A ∩ B i, f x ∂μ := by
  classical
  have hunion : ∀ s : Finset ι, (∀ i ∈ s, MeasurableSet (B i)) →
      (∀ i ∈ s, IntegrableOn f (A ∩ B i) μ) →
      IntegrableOn f (A ∩ ⋃ i ∈ s, B i) μ ∧
      ∫ x in A ∩ ⋃ i ∈ s, B i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in A ∩ B i, f x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s has ih =>
      intro hBs hints
      obtain ⟨ih_int, ih_le⟩ := ih
        (fun i hi => hBs i (Finset.mem_insert_of_mem hi))
        (fun i hi => hints i (Finset.mem_insert_of_mem hi))
      have ha_int : IntegrableOn f (A ∩ B a) μ := hints a (Finset.mem_insert_self a s)
      have hset_eq : A ∩ (⋃ i ∈ insert a s, B i) =
          (A ∩ B a) ∪ (A ∩ ⋃ i ∈ s, B i) := by
        ext x; simp [and_or_left]
      rw [hset_eq, Finset.sum_insert has]
      refine ⟨ha_int.union ih_int, ?_⟩
      set S₁ := A ∩ B a
      set S₂ := A ∩ ⋃ i ∈ s, B i
      have hS₁_m : MeasurableSet S₁ := hA.inter (hBs a (Finset.mem_insert_self a s))
      have hS₂_m : MeasurableSet S₂ :=
        hA.inter (Finset.measurableSet_biUnion s fun i hi => hBs i (Finset.mem_insert_of_mem hi))
      have hdecomp : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := by ext x; by_cases hx : x ∈ S₁ <;> simp [hx]
      have hdisj : Disjoint S₁ (S₂ \ S₁) := disjoint_sdiff_self_right
      have hS₂diff_int : IntegrableOn f (S₂ \ S₁) μ := ih_int.mono_set Set.sdiff_subset
      rw [hdecomp, setIntegral_union hdisj (hS₂_m.diff hS₁_m) ha_int hS₂diff_int]
      have hmono : ∫ x in S₂ \ S₁, f x ∂μ ≤ ∫ x in S₂, f x ∂μ :=
        setIntegral_mono_set ih_int
          (ae_restrict_of_forall_mem hS₂_m fun x hx => hf_nn x hx.1)
          (Eventually.of_forall Set.sdiff_subset)
      linarith
  have hA_eq : A = A ∩ ⋃ i ∈ F, B i := (Set.inter_eq_left.mpr hcov).symm
  have hres := hunion F hB hf_int
  rwa [← hA_eq] at hres

/-- If `u = 0` a.e. on `O ∩ U` for an open set `O ∋ x`, then `sideTrace U u x = 0`. -/
private lemma sideTrace_eq_zero_of_ae_zero_on_open {d : ℕ}
    {U O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu0 : ∀ᵐ y ∂volume.restrict (O ∩ U), u y = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hxO : x ∈ O) :
    sideTrace U u x = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (⨍ y in Metric.ball x r ∩ U, u y ∂volume) = 0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun r ⟨_, hrδ⟩ => ?_
    have hsub : Metric.ball x r ∩ U ⊆ O ∩ U :=
      Set.inter_subset_inter_left U ((Metric.ball_subset_ball hrδ.le).trans hball)
    have hae : ∀ᵐ y ∂volume.restrict (Metric.ball x r ∩ U), u y = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hu0
    rw [average_eq, smul_eq_mul, integral_congr_ae hae, integral_zero, mul_zero]
  unfold sideTrace
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limUnder_eq

/-- Bi-Lipschitz correspondence between `interior (Y_comp l)` and `Ω_l = componentRegion g.G g.Y l`
under `g.G = ∇φ*` and its exact inverse `∇φ`. -/
private lemma component_bilipschitz_correspondence {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) (l : Fin k) :
    let g := hStruct.toTearGeometry
    let Ωl := componentRegion g.G g.Y l
    (g.G '' interior (Y_comp l) = Ωl) ∧
    (gradient φ '' Ωl = interior (Y_comp l)) ∧
    (∀ x ∈ Ωl, gradient φ x ∈ interior (Y_comp l) ∧ g.G (gradient φ x) = x) ∧
    (∀ p ∈ interior (Y_comp l), gradient φ (g.G p) = p) ∧
    (∀ p ∈ interior (Y_comp l), ∀ q ∈ interior (Y_comp l),
      Lam⁻¹ * ‖p - q‖ ≤ ‖g.G p - g.G q‖ ∧ ‖g.G p - g.G q‖ ≤ lam⁻¹ * ‖p - q‖) ∧
    (∀ x ∈ Ωl, ∀ y ∈ Ωl,
      lam * ‖x - y‖ ≤ ‖gradient φ x - gradient φ y‖ ∧
      ‖gradient φ x - gradient φ y‖ ≤ Lam * ‖x - y‖) := by
  set g := hStruct.toTearGeometry
  set Ωl := componentRegion g.G g.Y l
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  have hG_bilip : ∀ p ∈ interior (Y_comp l), ∀ q ∈ interior (Y_comp l),
      Lam⁻¹ * ‖p - q‖ ≤ ‖g.G p - g.G q‖ ∧ ‖g.G p - g.G q‖ ≤ lam⁻¹ * ‖p - q‖ := by
    intro p hp q hq
    constructor
    · have h1 := hStruct.lower_lipschitz_G_on_Y l p (interior_subset hp) q (interior_subset hq)
      change Lam⁻¹ * dist p q ≤ dist (g.G p) (g.G q) at h1
      simpa [dist_eq_norm] using h1
    · have h2 := hStruct.lipschitz_G.dist_le_mul p q
      change dist (g.G p) (g.G q) ≤ lam⁻¹ * dist p q at h2
      simpa [dist_eq_norm] using h2
  have hinv_on_Ω : ∀ x ∈ Ωl, gradient φ x ∈ interior (Y_comp l) ∧ g.G (gradient φ x) = x := by
    intro x hx
    obtain ⟨p, hp_int, hpG⟩ := hx
    obtain ⟨hgrad_Y, hG_grad⟩ := hStruct.gradient_on_componentRegion l x ⟨p, hp_int, hpG⟩
    change g.G (gradient φ x) = x at hG_grad
    have heq_p : gradient φ x = p := by
      have h1 := hStruct.lower_lipschitz_G_on_Y l (gradient φ x) hgrad_Y p (interior_subset hp_int)
      change Lam⁻¹ * dist (gradient φ x) p ≤ dist (g.G (gradient φ x)) (g.G p) at h1
      rw [hG_grad, hpG, dist_self] at h1
      have hdist0 : dist (gradient φ x) p ≤ 0 := by
        nlinarith [inv_pos.mpr hLam_pos, dist_nonneg (x := gradient φ x) (y := p)]
      exact dist_le_zero.mp hdist0
    exact ⟨heq_p ▸ hp_int, hG_grad⟩
  have hinv_on_Y : ∀ p ∈ interior (Y_comp l), gradient φ (g.G p) = p := by
    intro p hp
    have hx : g.G p ∈ Ωl := ⟨p, hp, rfl⟩
    obtain ⟨hgrad_int, hG_grad⟩ := hinv_on_Ω (g.G p) hx
    have h1 := hStruct.lower_lipschitz_G_on_Y l
      (gradient φ (g.G p)) (interior_subset hgrad_int) p (interior_subset hp)
    change Lam⁻¹ * dist (gradient φ (g.G p)) p ≤ dist (g.G (gradient φ (g.G p))) (g.G p) at h1
    rw [hG_grad, dist_self] at h1
    have hdist0 : dist (gradient φ (g.G p)) p ≤ 0 := by
      nlinarith [inv_pos.mpr hLam_pos, dist_nonneg (x := gradient φ (g.G p)) (y := p)]
    exact dist_le_zero.mp hdist0
  have himg_grad : gradient φ '' Ωl = interior (Y_comp l) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hinv_on_Ω x hx).1
    · intro hp; exact ⟨g.G p, ⟨p, hp, rfl⟩, hinv_on_Y p hp⟩
  have hgrad_bilip : ∀ x ∈ Ωl, ∀ y ∈ Ωl,
      lam * ‖x - y‖ ≤ ‖gradient φ x - gradient φ y‖ ∧
      ‖gradient φ x - gradient φ y‖ ≤ Lam * ‖x - y‖ := by
    intro x hx y hy
    obtain ⟨hpx, hGpx⟩ := hinv_on_Ω x hx
    obtain ⟨hqy, hGqy⟩ := hinv_on_Ω y hy
    obtain ⟨hlo, hhi⟩ := hG_bilip (gradient φ x) hpx (gradient φ y) hqy
    rw [hGpx, hGqy] at hlo hhi
    constructor
    · rwa [inv_mul_eq_div, le_div_iff₀ hStruct.lam_pos, mul_comm] at hhi
    · rwa [inv_mul_eq_div, div_le_iff₀ hLam_pos, mul_comm] at hlo
  exact ⟨rfl, himg_grad, hinv_on_Ω, hinv_on_Y, hG_bilip, hgrad_bilip⟩

/-- On each component `Ω_l`, any `u ∈ H¹(int Ω \ Σ)` is approximated in `H¹(Ω_l)` by
`ψ_n ∘ ∇φ` with `ψ_n ∈ C_c^∞(ℝ^d)`. -/
private lemma exists_component_smooth_pullback_approx {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (hLipY : ∀ l : Fin k, IsBoundedLipschitzDomain (interior (Y_comp l)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {gu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakGradientOn hStruct.bulkOpen u gu) (l : Fin k) :
    let g := hStruct.toTearGeometry
    let Ωl : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨componentRegion g.G g.Y l, hStruct.isOpen_componentRegion l⟩
    ∃ (ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (gψ gdiff : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      (∀ n, HasWeakGradientOn Ωl (fun x => ψ n (gradient φ x)) (gψ n)) ∧
      (∀ n, HasWeakGradientOn Ωl (fun x => ψ n (gradient φ x) - u x) (gdiff n)) ∧
      Tendsto (fun n => ∫ x in (Ωl : Set _), (ψ n (gradient φ x) - u x) ^ 2 ∂volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (Ωl : Set _), ‖gdiff n x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set Ωl : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨componentRegion g.G g.Y l, hStruct.isOpen_componentRegion l⟩
  set intY : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior (Y_comp l), isOpen_interior⟩
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  have hΩl_sub : (Ωl : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) := fun x hx =>
    ⟨hStruct.componentRegion_subset_interior l hx,
      fun htear => htear.2 (Set.mem_iUnion.mpr ⟨l, hx⟩)⟩
  have hu_Ωl : HasWeakGradientOn Ωl u gu := hasWeakGradientOn_mono_open hΩl_sub hu
  obtain ⟨hG_img, hgrad_img, hinv_Ω, _, hG_bilip, hgrad_bilip⟩ :=
    component_bilipschitz_correspondence hStruct l
  -- Pull `u` forward to `intY` via `g.G`.
  have hinv_le : Lam⁻¹ ≤ lam⁻¹ := inv_anti₀ hStruct.lam_pos hStruct.lam_le_Lam
  obtain ⟨hpull_h1, _, _⟩ := ext_sobolevH1_bilipschitz_comp intY Ωl
    (inv_pos.mpr hLam_pos) hinv_le hG_img hG_bilip hu_Ωl
  -- Smooth compactly supported approximation on the bounded Lipschitz domain `intY`.
  obtain ⟨ψ, hψ_sm, hψ_L2, hψ_grad⟩ :=
    ext_lipschitz_domain_smooth_approx hd (hLipY l) hpull_h1
  -- Push both `ψ n` and `ψ n - u ∘ g.G` back to `Ωl` via `gradient φ`.
  have hback_ψ : ∀ n, HasWeakGradientOn Ωl ((ψ n) ∘ gradient φ)
      (fun x => (fderiv ℝ (gradient φ) x).adjoint (gradient (ψ n) (gradient φ x))) := fun n =>
    (ext_sobolevH1_bilipschitz_comp Ωl intY hStruct.lam_pos hStruct.lam_le_Lam
      hgrad_img hgrad_bilip
      (hasWeakGradientOn_of_contDiff_hasCompactSupport_open intY (hψ_sm n).1 (hψ_sm n).2)).1
  let gpull : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p => (fderiv ℝ g.G p).adjoint (gu (g.G p))
  have hdiff_intY : ∀ n, HasWeakGradientOn intY
      (fun p => ψ n p - u (g.G p)) (fun p => gradient (ψ n) p - gpull p) := fun n =>
    hasWeakGradientOn_sub
      (hasWeakGradientOn_of_contDiff_hasCompactSupport_open intY (hψ_sm n).1 (hψ_sm n).2)
      hpull_h1
  have hback_diff_raw : ∀ n,
      HasWeakGradientOn Ωl ((fun p => ψ n p - u (g.G p)) ∘ gradient φ)
        (fun x => (fderiv ℝ (gradient φ) x).adjoint
          (gradient (ψ n) (gradient φ x) - gpull (gradient φ x))) ∧
      (∫ x in (Ωl : Set _), (ψ n (gradient φ x) - u (g.G (gradient φ x))) ^ 2 ∂volume ≤
        lam⁻¹ ^ d * ∫ p in (intY : Set _), (ψ n p - u (g.G p)) ^ 2 ∂volume) ∧
      (∫ x in (Ωl : Set _),
          ‖(fderiv ℝ (gradient φ) x).adjoint
            (gradient (ψ n) (gradient φ x) - gpull (gradient φ x))‖ ^ 2 ∂volume ≤
        Lam ^ 2 * lam⁻¹ ^ d * ∫ p in (intY : Set _), ‖gradient (ψ n) p - gpull p‖ ^ 2 ∂volume) :=
    fun n => ext_sobolevH1_bilipschitz_comp Ωl intY hStruct.lam_pos hStruct.lam_le_Lam
      hgrad_img hgrad_bilip (hdiff_intY n)
  let gψ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n x => (fderiv ℝ (gradient φ) x).adjoint (gradient (ψ n) (gradient φ x))
  let gdiff : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n x => (fderiv ℝ (gradient φ) x).adjoint
      (gradient (ψ n) (gradient φ x) - gpull (gradient φ x))
  have hae_comp_eq : ∀ n,
      ((fun p => ψ n p - u (g.G p)) ∘ gradient φ) =ᵐ[volume.restrict (Ωl : Set _)]
      fun x => ψ n (gradient φ x) - u x := fun n =>
    ae_restrict_of_forall_mem Ωl.isOpen.measurableSet fun x hx => by
      dsimp only [Function.comp_apply, g]
      rw [(hinv_Ω x hx).2]
  refine ⟨ψ, gψ, gdiff, hψ_sm, hback_ψ,
    fun n => hasWeakGradientOn_congr_ae (hae_comp_eq n) (ae_eq_refl _) (hback_diff_raw n).1,
    ?_, ?_⟩
  · have hle : ∀ n,
        ∫ x in (Ωl : Set _), (ψ n (gradient φ x) - u x) ^ 2 ∂volume ≤
          lam⁻¹ ^ d * ∫ p in (intY : Set _), (ψ n p - u (g.G p)) ^ 2 ∂volume := by
      intro n
      have hcongr : ∫ x in (Ωl : Set _), (ψ n (gradient φ x) - u x) ^ 2 ∂volume =
          ∫ x in (Ωl : Set _), (ψ n (gradient φ x) - u (g.G (gradient φ x))) ^ 2 ∂volume :=
        setIntegral_congr_fun Ωl.isOpen.measurableSet fun x hx => by
          dsimp only [g]; rw [(hinv_Ω x hx).2]
      rw [hcongr]
      exact (hback_diff_raw n).2.1
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle
      (by simpa [g, intY] using hψ_L2.const_mul (lam⁻¹ ^ d))
  · exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (hback_diff_raw n).2.2)
      (by simpa [g, intY, gpull] using hψ_grad.const_mul (Lam ^ 2 * lam⁻¹ ^ d))

/-- For any open set `O ⊇ Σ_J ∪ ∂Σ`, the remaining tear set `Σ \ O` is compact. -/
private lemma isCompact_tear_sdiff_open {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ∪
      tearBoundary hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ⊆ O) :
    IsCompact
      (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \ O) := by
  set g := hStruct.toTearGeometry
  have heq : tear g.Ω g.G g.Y \ O = closure (tear g.Ω g.G g.Y) \ O := by
    ext x
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨subset_closure h1, h2⟩
    · rintro ⟨hcl, hnotO⟩
      have hxΩ : x ∈ S.Ω :=
        S.isCompact_Ω.isClosed.closure_subset_iff.mpr
          (fun _ (hy : _ ∈ tear g.Ω g.G g.Y) => interior_subset hy.1) hcl
      have hx_int : x ∈ interior S.Ω := by
        by_contra hnot_int
        have htb : x ∈ tearBoundary g.Ω g.G g.Y := ⟨hcl, ⟨subset_closure hxΩ, hnot_int⟩⟩
        exact hnotO (hZO (Or.inr htb))
      have hnot_union : x ∉ ⋃ l, componentRegion g.G g.Y l := by
        intro hx_u
        have hu_open : IsOpen (⋃ l, componentRegion g.G g.Y l) :=
          isOpen_iUnion fun l => hStruct.isOpen_componentRegion l
        obtain ⟨y, hy_u, hy_tear⟩ := (mem_closure_iff.mp hcl) _ hu_open hx_u
        exact hy_tear.2 hy_u
      exact ⟨⟨hx_int, hnot_union⟩, hnotO⟩
  rw [heq]
  have hcl : IsClosed (closure (tear g.Ω g.G g.Y) \ O) := isClosed_closure.sdiff hO
  have hsub : closure (tear g.Ω g.G g.Y) \ O ⊆ S.Ω := fun x hx =>
    S.isCompact_Ω.isClosed.closure_subset_iff.mpr
      (fun _ (hy : _ ∈ tear g.Ω g.G g.Y) => interior_subset hy.1) hx.1
  exact S.isCompact_Ω.of_isClosed_subset hcl hsub

/-- On a local `C^{1,1}` chart `C` around `x₀ ∈ Σ \ Σ_J`, there is a constant `C_chart ≥ 0`
(depending only on the chart and `hStruct`) such that for any `f ∈ H¹(bulkOpen)` with weak
gradient `gf`, the weighted jump energy on `Σ ∩ C` is integrable and bounded by
`C_chart * (∫_Ω f² + ∫_Ω ‖gf‖²)`. -/
private lemma exists_chart_traceJump_bound {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
      junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)
    {i j : Fin k} {r s₀ : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ≥0}
    (hc : IsLocalC11Chart hStruct.toTearGeometry x₀ i j r s₀ h Lh)
    {δJ : ℝ} (hδJ_pos : 0 < δJ)
    (hδJ_le : ∀ x ∈
        tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
          junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
      δJ ≤ ‖hStruct.toTearGeometry.jumpGradPhi x‖) :
    let g := hStruct.toTearGeometry
    let C := graphCylinder x₀ (g.tearNormal x₀) r s₀
    ∃ Cchart : ℝ, 0 ≤ Cchart ∧
      ∀ {f : Lp ℝ 2 S.μ} {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        HasWeakGradientOn hStruct.bulkOpen f gf →
        IntegrableOn
          (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
          (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ∧
        (∫ x in tear g.Ω g.G g.Y ∩ C,
            S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          Cchart * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
  set g := hStruct.toTearGeometry
  set u₀ := g.tearNormal x₀
  set C := graphCylinder x₀ u₀ r s₀
  set Cminus := { x ∈ C | ⟪x - x₀, u₀⟫ < h (projPerp u₀ (x - x₀)) }
  set Cplus := { x ∈ C | h (projPerp u₀ (x - x₀)) < ⟪x - x₀, u₀⟫ }
  obtain ⟨hfm, hfp, hCi, hCj, _, hside_eq⟩ := chart_side_geometry hStruct hx₀ hc
  obtain ⟨_, Cm, _, hCm_nn, _, _, _, htr_m⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hc.isBoundedLipschitz_subGraph
  obtain ⟨_, Cp, _, hCp_nn, _, _, _, htr_p⟩ :=
    ext_lipschitz_domain_trace_gauss_green hd hc.isBoundedLipschitz_superGraph
  have hCm_sub_bulk : Cminus ⊆ (hStruct.bulkOpen : Set _) := by
    intro x hx
    have hxi : x ∈ componentRegion g.G g.Y i := by
      have hx' : x ∈ C ∩ componentRegion g.G g.Y i := by rw [hCi]; exact hx
      exact hx'.2
    exact ⟨hStruct.componentRegion_subset_interior i hxi,
      fun ht => ht.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩)⟩
  have hCp_sub_bulk : Cplus ⊆ (hStruct.bulkOpen : Set _) := by
    intro x hx
    have hxj : x ∈ componentRegion g.G g.Y j := by
      have hx' : x ∈ C ∩ componentRegion g.G g.Y j := by rw [hCj]; exact hx
      exact hx'.2
    exact ⟨hStruct.componentRegion_subset_interior j hxj,
      fun ht => ht.2 (Set.mem_iUnion.mpr ⟨j, hxj⟩)⟩
  have hCm_sub_Ω : Cminus ⊆ S.Ω :=
    hCm_sub_bulk.trans (hStruct.bulkOpen_subset_interior.trans interior_subset)
  have hCp_sub_Ω : Cplus ⊆ S.Ω :=
    hCp_sub_bulk.trans (hStruct.bulkOpen_subset_interior.trans interior_subset)
  have htearC_m : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
    (isOpen_interior.measurableSet.diff
      (isOpen_iUnion fun l => hStruct.isOpen_componentRegion l).measurableSet).inter
      (isOpen_graphCylinder _ _ _ _).measurableSet
  let W : ℝ := S.rhoMax / δJ
  have hW_nn : 0 ≤ W := div_nonneg S.rhoMax_pos.le hδJ_pos.le
  refine ⟨W * (2 * (Cm + Cp)), by positivity, fun {f gf} hf => ?_⟩
  have hf_sob : f ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    mem_sobolevH1On_of_hasWeakGradientOn hf
  obtain ⟨_, hmeas_tr, hmeas_wt⟩ := ae_lebesgue_point_on_tear hd hStruct ⟨f, hf_sob⟩
  have hfm_h1 : HasWeakGradientOn ⟨Cminus, hc.isBoundedLipschitz_subGraph.1⟩ f gf :=
    hasWeakGradientOn_mono_open hCm_sub_bulk hf
  have hfp_h1 : HasWeakGradientOn ⟨Cplus, hc.isBoundedLipschitz_superGraph.1⟩ f gf :=
    hasWeakGradientOn_mono_open hCp_sub_bulk hf
  obtain ⟨_, hmem_m, hbd_m, _⟩ := htr_m hfm_h1
  obtain ⟨_, hmem_p, hbd_p, _⟩ := htr_p hfp_h1
  have hint_m_fr : IntegrableOn (fun x => (sideTrace Cminus f x) ^ 2) (frontier Cminus)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hmem_m.integrable_sq
  have hint_p_fr : IntegrableOn (fun x => (sideTrace Cplus f x) ^ 2) (frontier Cplus)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hmem_p.integrable_sq
  have hint_m : IntegrableOn (fun x => (sideTrace Cminus f x) ^ 2) (tear g.Ω g.G g.Y ∩ C)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hint_m_fr.mono_set hfm
  have hint_p : IntegrableOn (fun x => (sideTrace Cplus f x) ^ 2) (tear g.Ω g.G g.Y ∩ C)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := hint_p_fr.mono_set hfp
  have hdom_int : IntegrableOn
      (fun x => W * (2 * (sideTrace Cplus f x) ^ 2 + 2 * (sideTrace Cminus f x) ^ 2))
      (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hint_p.const_mul 2).add (hint_m.const_mul 2)).const_mul W
  have hmeas_lhs : AEStronglyMeasurable
      (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C)) := by
    have hrew : (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖) =
        fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump f x) ^ 2 := by ext x; ring
    rw [hrew]
    have hle : ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y ∩ C)) ≤
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) :=
      Measure.restrict_mono Set.inter_subset_left le_rfl
    exact (hmeas_wt.mono_measure hle).mul ((hmeas_tr.mono_measure hle).pow 2)
  have hpt : ∀ x ∈ tear g.Ω g.G g.Y ∩ C,
      0 ≤ S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖ ∧
      S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖ ≤
        W * (2 * (sideTrace Cplus f x) ^ 2 + 2 * (sideTrace Cminus f x) ^ 2) := by
    intro x hx
    have hx_reg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
      ⟨hx.1, (hc.tear_inter_cyl_subset hx).2⟩
    have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx.1.1)).le
    have hρ_le : S.ρ x ≤ S.rhoMax := S.le_rhoMax (interior_subset hx.1.1)
    have hjump_ge : δJ ≤ ‖g.jumpGradPhi x‖ := hδJ_le x hx_reg
    have hW_le : S.ρ x / ‖g.jumpGradPhi x‖ ≤ W :=
      div_le_div₀ S.rhoMax_pos.le hρ_le hδJ_pos hjump_ge
    obtain ⟨_, _, h3, h4⟩ := hside_eq f x hx
    have hsq : (g.traceJump f x) ^ 2 ≤
        2 * (sideTrace Cplus f x) ^ 2 + 2 * (sideTrace Cminus f x) ^ 2 := by
      rw [TearGeometry.traceJump, h3, h4]
      nlinarith [sq_nonneg (sideTrace Cplus f x + sideTrace Cminus f x)]
    refine ⟨by positivity, ?_⟩
    calc S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
        = (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump f x) ^ 2 := by ring
      _ ≤ W * (2 * (sideTrace Cplus f x) ^ 2 + 2 * (sideTrace Cminus f x) ^ 2) :=
          mul_le_mul hW_le hsq (sq_nonneg _) hW_nn
  have hint_lhs : IntegrableOn
      (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
      (tear g.Ω g.G g.Y ∩ C) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine hdom_int.mono' hmeas_lhs ?_
    filter_upwards [ae_restrict_mem htearC_m] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x hx).1]
    exact (hpt x hx).2
  refine ⟨hint_lhs, ?_⟩
  have hf_sq_Ω : IntegrableOn (fun x => (f x) ^ 2) S.Ω volume :=
    (S.memLp_volume_of_memLp_μ (Lp.memLp f)).integrable_sq
  have hgf_sq_Ω : IntegrableOn (fun x => ‖gf x‖ ^ 2) S.Ω volume :=
    (hStruct.volume_restrict_bulkOpen_eq ▸ hf.2.1).norm.integrable_sq
  have hCm_L2 : ∫ x in Cminus, (f x) ^ 2 ∂volume ≤ ∫ x in S.Ω, (f x) ^ 2 ∂volume :=
    setIntegral_mono_set hf_sq_Ω (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hCm_sub_Ω)
  have hCm_H1 : ∫ x in Cminus, ‖gf x‖ ^ 2 ∂volume ≤ ∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume :=
    setIntegral_mono_set hgf_sq_Ω (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall hCm_sub_Ω)
  have hCp_L2 : ∫ x in Cplus, (f x) ^ 2 ∂volume ≤ ∫ x in S.Ω, (f x) ^ 2 ∂volume :=
    setIntegral_mono_set hf_sq_Ω (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hCp_sub_Ω)
  have hCp_H1 : ∫ x in Cplus, ‖gf x‖ ^ 2 ∂volume ≤ ∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume :=
    setIntegral_mono_set hgf_sq_Ω (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall hCp_sub_Ω)
  have htr_m_le : ∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cminus f x) ^ 2
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
      Cm * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
    calc ∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cminus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ x in frontier Cminus, (sideTrace Cminus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
          setIntegral_mono_set hint_m_fr (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall hfm)
      _ ≤ Cm * ((∫ x in Cminus, (f x) ^ 2 ∂volume) + (∫ x in Cminus, ‖gf x‖ ^ 2 ∂volume)) :=
          hbd_m
      _ ≤ Cm * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) :=
          mul_le_mul_of_nonneg_left (add_le_add hCm_L2 hCm_H1) hCm_nn
  have htr_p_le : ∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cplus f x) ^ 2
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
      Cp * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
    calc ∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cplus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ x in frontier Cplus, (sideTrace Cplus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
          setIntegral_mono_set hint_p_fr (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall hfp)
      _ ≤ Cp * ((∫ x in Cplus, (f x) ^ 2 ∂volume) + (∫ x in Cplus, ‖gf x‖ ^ 2 ∂volume)) :=
          hbd_p
      _ ≤ Cp * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) :=
          mul_le_mul_of_nonneg_left (add_le_add hCp_L2 hCp_H1) hCp_nn
  calc ∫ x in tear g.Ω g.G g.Y ∩ C,
          S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      ≤ ∫ x in tear g.Ω g.G g.Y ∩ C,
          W * (2 * (sideTrace Cplus f x) ^ 2 + 2 * (sideTrace Cminus f x) ^ 2)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
        setIntegral_mono_on hint_lhs hdom_int htearC_m fun x hx => (hpt x hx).2
    _ = W * (2 * (∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cplus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
          2 * (∫ x in tear g.Ω g.G g.Y ∩ C, (sideTrace Cminus f x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
        rw [integral_const_mul, integral_add (hint_p.const_mul 2) (hint_m.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ W * (2 * (Cp * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume))) +
          2 * (Cm * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hW_nn
        · exact mul_le_mul_of_nonneg_left htr_p_le (by norm_num)
        · exact mul_le_mul_of_nonneg_left htr_m_le (by norm_num)
    _ = W * (2 * (Cm + Cp)) *
          ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by ring

/-- **Stage C (Componentwise Lipschitz approximation):** given `w = (1 - ζ) u_M ∈ D(Q)` vanishing
on an open neighborhood `O ⊇ Z`, approximates `w` in `H¹_Q`-form norm by a function `v` that is
Lipschitz on each `Ω_l` and vanishes on `O ∩ Ω_l`. -/
private lemma exists_lipschitz_cutoff_approx_of_cutoff {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (hLipY : ∀ l : Fin k, IsBoundedLipschitzDomain (interior (Y_comp l)))
    (uM w : (jumpQuadraticForm hd S hStruct).domain)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_rng : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hO_open : IsOpen O)
    (hZO : junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ∪
      tearBoundary hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ⊆ O)
    (hζ_one : ∀ x ∈ O, ζ x = 1)
    (hw_eq : (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω]
      fun x => (1 - ζ x) * uM.1 x)
    {ε : ℝ} (hε : 0 < ε) :
    let g := hStruct.toTearGeometry
    let Q := jumpQuadraticForm hd S hStruct
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (hv_mem : MemLp v 2 S.μ)
      (hv_dom : hv_mem.toLp ∈ Q.domain),
      (∀ l, ∃ L : ℝ≥0, LipschitzOnWith L v (componentRegion g.G g.Y l)) ∧
      (∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0) ∧
      ‖hv_mem.toLp - w.1‖ ^ 2 + Q.form (⟨hv_mem.toLp, hv_dom⟩ - w) < ε := by
  let g := hStruct.toTearGeometry
  let Q := jumpQuadraticForm hd S hStruct
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  have huM_h1 : HasWeakGradientOn hStruct.bulkOpen uM.1
      (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨uM.1, uM.2.1⟩) :=
    hasWeakGradientOn_weakGradOn S _ _ ⟨uM.1, uM.2.1⟩
  -- 1. Componentwise smooth pullback sequences `ψ l n`.
  choose ψ gψ gdiff hψ_sm hψ_h1 hdiff_h1 hL2_l hgrad_l using
    fun l : Fin k => exists_component_smooth_pullback_approx hd hStruct hLipY huM_h1 l
  let Ωop : Fin k → Opens (EuclideanSpace ℝ (Fin d)) :=
    fun l => ⟨componentRegion g.G g.Y l, hStruct.isOpen_componentRegion l⟩
  have hbulk_eq : (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ l : Fin k, (Ωop l : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    constructor
    · rintro ⟨hx_int, hnot_tear⟩
      by_contra hnot_u
      exact hnot_tear ⟨hx_int, hnot_u⟩
    · intro hx_u
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx_u
      exact ⟨hStruct.componentRegion_subset_interior l hl, fun ht => ht.2 hx_u⟩
  have hdisj_op : Pairwise (fun i j : Fin k =>
      Disjoint (Ωop i : Set (EuclideanSpace ℝ (Fin d)))
        (Ωop j : Set (EuclideanSpace ℝ (Fin d)))) :=
    hStruct.pairwise_disjoint_componentRegion
  -- 2. Glued raw functions `v_raw n`, cut-off functions `v n = (1 - ζ) * v_raw n`, and weak grads.
  let v_raw : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x =>
    ∑ l : Fin k, Set.indicator (Ωop l : Set _) (fun y => ψ l n (gradient φ y)) x
  let g_raw : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n x =>
    ∑ l : Fin k, Set.indicator (Ωop l : Set _) (gψ l n) x
  let g_raw_diff : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n x =>
    ∑ l : Fin k, Set.indicator (Ωop l : Set _) (gdiff l n) x
  let v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x => (1 - ζ x) * v_raw n x
  have hv_raw_on : ∀ n l x, x ∈ (Ωop l : Set _) → v_raw n x = ψ l n (gradient φ x) := by
    intro n l x hx
    dsimp only [v_raw]
    rw [Finset.sum_eq_single l]
    · exact Set.indicator_of_mem hx _
    · intro m _ hml
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj_op hml) hx) _
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hg_raw_on : ∀ n l x, x ∈ (Ωop l : Set _) → g_raw n x = gψ l n x := by
    intro n l x hx
    dsimp only [g_raw]
    rw [Finset.sum_eq_single l]
    · exact Set.indicator_of_mem hx _
    · intro m _ hml
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj_op hml) hx) _
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hg_raw_diff_on : ∀ n l x, x ∈ (Ωop l : Set _) → g_raw_diff n x = gdiff l n x := by
    intro n l x hx
    dsimp only [g_raw_diff]
    rw [Finset.sum_eq_single l]
    · exact Set.indicator_of_mem hx _
    · intro m _ hml
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj_op hml) hx) _
    · intro hl; exact absurd (Finset.mem_univ l) hl
  -- 3. `v n` vanishes on `O ∩ Ω_l`, is Lipschitz on `Ω_l`, and belongs to `L²(μ)`.
  have hv_zero_O : ∀ n l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v n x = 0 := by
    intro n l x ⟨hxO, _⟩
    dsimp only [v]
    rw [hζ_one x hxO, sub_self, zero_mul]
  obtain ⟨Lζ, hLζ⟩ := lipschitzWith_of_contDiff_hasCompactSupport hζ_sm hζ_supp
  have hv_lip : ∀ n l, ∃ L : ℝ≥0, LipschitzOnWith L (v n) (componentRegion g.G g.Y l) := by
    intro n l
    obtain ⟨Lψ, hLψ⟩ := lipschitzWith_of_contDiff_hasCompactSupport (hψ_sm l n).1 (hψ_sm l n).2
    obtain ⟨Bψ, hBψ_nn, hBψ_le⟩ :=
      exists_bound_norm_of_continuous_hasCompactSupport (hψ_sm l n).1.continuous (hψ_sm l n).2
    obtain ⟨_, _, _, _, _, hgrad_bilip⟩ := component_bilipschitz_correspondence hStruct l
    let Lval : ℝ := (Lζ : ℝ) * Bψ + (Lψ : ℝ) * Lam
    have hLval_nn : 0 ≤ Lval := by positivity
    let L : ℝ≥0 := ⟨Lval, hLval_nn⟩
    refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
    change |v n x - v n y| ≤ Lval * dist x y
    dsimp only [v]
    rw [hv_raw_on n l x hx, hv_raw_on n l y hy]
    have hsplit : (1 - ζ x) * ψ l n (gradient φ x) - (1 - ζ y) * ψ l n (gradient φ y) =
        (ζ y - ζ x) * ψ l n (gradient φ x) +
          (1 - ζ y) * (ψ l n (gradient φ x) - ψ l n (gradient φ y)) := by ring
    rw [hsplit]
    have h1 : |ζ y - ζ x| ≤ (Lζ : ℝ) * dist x y := by
      rw [dist_comm]
      simpa [Real.dist_eq] using hLζ.dist_le_mul y x
    have h2 : |ψ l n (gradient φ x)| ≤ Bψ := by
      simpa [Real.norm_eq_abs] using hBψ_le (gradient φ x)
    have h3 : |1 - ζ y| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [(hζ_rng y).2])]; linarith [(hζ_rng y).1]
    have h4 : |ψ l n (gradient φ x) - ψ l n (gradient φ y)| ≤ (Lψ : ℝ) * (Lam * dist x y) := by
      calc |ψ l n (gradient φ x) - ψ l n (gradient φ y)|
          ≤ (Lψ : ℝ) * dist (gradient φ x) (gradient φ y) := by
              simpa [Real.dist_eq] using hLψ.dist_le_mul (gradient φ x) (gradient φ y)
        _ ≤ (Lψ : ℝ) * (Lam * dist x y) := by
              rw [dist_eq_norm, dist_eq_norm]
              exact mul_le_mul_of_nonneg_left (hgrad_bilip x hx y hy).2 Lψ.coe_nonneg
    calc |(ζ y - ζ x) * ψ l n (gradient φ x) +
            (1 - ζ y) * (ψ l n (gradient φ x) - ψ l n (gradient φ y))|
        ≤ |(ζ y - ζ x) * ψ l n (gradient φ x)| +
            |(1 - ζ y) * (ψ l n (gradient φ x) - ψ l n (gradient φ y))| := abs_add_le _ _
      _ = |ζ y - ζ x| * |ψ l n (gradient φ x)| +
            |1 - ζ y| * |ψ l n (gradient φ x) - ψ l n (gradient φ y)| := by rw [abs_mul, abs_mul]
      _ ≤ ((Lζ : ℝ) * dist x y) * Bψ + 1 * ((Lψ : ℝ) * (Lam * dist x y)) :=
          add_le_add
            (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
            (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one)
      _ = Lval * dist x y := by dsimp only [Lval]; ring
  -- 4. Glued `HasWeakGradientOn bulkOpen` for `v n` and for `v n - w`.
  have hv_raw_h1 : ∀ n, HasWeakGradientOn hStruct.bulkOpen (v_raw n) (g_raw n) := fun n =>
    hasWeakGradientOn_iUnion_disjoint hdisj_op hbulk_eq fun l =>
      hasWeakGradientOn_congr_ae
        (ae_restrict_of_forall_mem (Ωop l).isOpen.measurableSet fun x hx =>
          (hv_raw_on n l x hx).symm)
        (ae_restrict_of_forall_mem (Ωop l).isOpen.measurableSet fun x hx =>
          (hg_raw_on n l x hx).symm)
        (hψ_h1 l n)
  have hraw_diff_h1 : ∀ n,
      HasWeakGradientOn hStruct.bulkOpen (fun x => v_raw n x - uM.1 x) (g_raw_diff n) := fun n =>
    hasWeakGradientOn_iUnion_disjoint hdisj_op hbulk_eq fun l =>
      hasWeakGradientOn_congr_ae
        (ae_restrict_of_forall_mem (Ωop l).isOpen.measurableSet fun x hx => by
          dsimp only; rw [hv_raw_on n l x hx])
        (ae_restrict_of_forall_mem (Ωop l).isOpen.measurableSet fun x hx =>
          (hg_raw_diff_on n l x hx).symm)
        (hdiff_h1 l n)
  have hv_h1_fn : ∀ n, HasWeakGradientOn hStruct.bulkOpen (v n)
      (fun x => (1 - ζ x) • g_raw n x - v_raw n x • gradient ζ x) := by
    intro n
    have hsub := hasWeakGradientOn_sub (hv_raw_h1 n)
      (hasWeakGradientOn_mul_smooth (hv_raw_h1 n) hζ_sm hζ_supp)
    refine hasWeakGradientOn_congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) hsub
    · dsimp only [v]; ring
    · dsimp only; module
  have hv_mem : ∀ n, MemLp (v n) 2 S.μ := fun n =>
    S.memLp_μ_of_memLp_volume (hStruct.volume_restrict_bulkOpen_eq ▸ (hv_h1_fn n).1)
  let v_Lp : ℕ → Lp ℝ 2 S.μ := fun n => (hv_mem n).toLp (v n)
  have hv_ae_Ω : ∀ n, (v_Lp n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] v n :=
    fun n => S.ae_μ_iff_ae_volume_Ω.mp (hv_mem n).coeFn_toLp
  have hv_h1 : ∀ n, HasWeakGradientOn hStruct.bulkOpen (v_Lp n)
      (fun x => (1 - ζ x) • g_raw n x - v_raw n x • gradient ζ x) := fun n =>
    hasWeakGradientOn_congr_ae
      (hStruct.volume_restrict_bulkOpen_eq.symm ▸ (hv_ae_Ω n).symm)
      (ae_eq_refl _)
      (hv_h1_fn n)
  have hv_sob : ∀ n,
      v_Lp n ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    fun n => mem_sobolevH1On_of_hasWeakGradientOn (hv_h1 n)
  let gd : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n x => (1 - ζ x) • g_raw_diff n x - (v_raw n x - uM.1 x) • gradient ζ x
  have hvw_ae_Ω : ∀ n, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict S.Ω] fun x => (1 - ζ x) * (v_raw n x - uM.1 x) := fun n => by
    filter_upwards [S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_sub (v_Lp n) w.1),
      hv_ae_Ω n, hw_eq] with x hsub hvx hwx
    rw [hsub, Pi.sub_apply, hvx, hwx]
    dsimp only [v]
    ring
  have hvw_h1 : ∀ n, HasWeakGradientOn hStruct.bulkOpen (v_Lp n - w.1 : Lp ℝ 2 S.μ) (gd n) := by
    intro n
    have hsub := hasWeakGradientOn_sub (hraw_diff_h1 n)
      (hasWeakGradientOn_mul_smooth (hraw_diff_h1 n) hζ_sm hζ_supp)
    have h1 : HasWeakGradientOn hStruct.bulkOpen
        (fun x => (1 - ζ x) * (v_raw n x - uM.1 x)) (gd n) :=
      hasWeakGradientOn_congr_ae (ae_of_all _ fun x => by ring)
        (ae_of_all _ fun x => by dsimp only [gd]; module) hsub
    exact hasWeakGradientOn_congr_ae
      (hStruct.volume_restrict_bulkOpen_eq.symm ▸ (hvw_ae_Ω n).symm)
      (ae_eq_refl _) h1
  -- 5. Finite `C^{1,1}` chart cover of compact `K_tear = Σ \ O` and global surface bound.
  obtain ⟨δJ, hδJ_pos, hδJ_le⟩ := exists_pos_lower_bound_norm_jumpGradPhi g
  set Ktear := tear g.Ω g.G g.Y \ O
  have hK_comp : IsCompact Ktear := isCompact_tear_sdiff_open hStruct hO_open hZO
  have hK_reg : ∀ x ∈ Ktear, x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
    fun x ⟨ht, hnotO⟩ => ⟨ht, fun hJ => hnotO (hZO (Or.inl hJ))⟩
  choose iC jC rC sC hC LhC hchart_spec using
    fun x : Ktear => hStruct.local_C11_chart x.1 (hK_reg x.1 x.2)
  classical
  let cyl : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) := fun x₀ =>
    if hx : x₀ ∈ Ktear then
      graphCylinder x₀ (g.tearNormal x₀) (rC ⟨x₀, hx⟩) (sC ⟨x₀, hx⟩)
    else ∅
  have hcyl_open : ∀ x₀ ∈ Ktear, IsOpen (cyl x₀) := fun x₀ hx => by
    dsimp only [cyl]; simp only [hx, ↓reduceDIte]; exact isOpen_graphCylinder _ _ _ _
  have hcyl_cov : Ktear ⊆ ⋃ x₀ ∈ Ktear, cyl x₀ := fun x₀ hx => by
    refine Set.mem_biUnion hx ?_
    dsimp only [cyl]; simp only [hx, ↓reduceDIte]
    exact ⟨by simp [projPerp, (hchart_spec ⟨x₀, hx⟩).r_pos],
      by simp [(hchart_spec ⟨x₀, hx⟩).s₀_pos]⟩
  obtain ⟨Fset, hFK, hFfin, hK_F⟩ := hK_comp.elim_finite_subcover_image hcyl_open hcyl_cov
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hFfin.toFinset
  have hF_sub : ∀ x₀ ∈ F, x₀ ∈ Ktear := fun x₀ hx => hFK (hFfin.mem_toFinset.mp hx)
  have hK_F' : Ktear ⊆ ⋃ x₀ ∈ F, cyl x₀ := fun x hx => by
    obtain ⟨x₀, hx₀, hxC⟩ := Set.mem_iUnion₂.mp (hK_F hx)
    exact Set.mem_biUnion (hFfin.mem_toFinset.mpr hx₀) hxC
  have hchart_bd_ex : ∀ x₀ : { x // x ∈ Ktear }, ∃ Cchart : ℝ, 0 ≤ Cchart ∧
      ∀ {f : Lp ℝ 2 S.μ} {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        HasWeakGradientOn hStruct.bulkOpen f gf →
        IntegrableOn
          (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
          (tear g.Ω g.G g.Y ∩ cyl x₀.1) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ∧
        (∫ x in tear g.Ω g.G g.Y ∩ cyl x₀.1,
            S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          Cchart * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
    intro x₀
    have hcyl_eq : cyl x₀.1 = graphCylinder x₀.1 (g.tearNormal x₀.1) (rC x₀) (sC x₀) := by
      dsimp only [cyl]; simp only [x₀.2, ↓reduceDIte]
    rw [hcyl_eq]
    exact exists_chart_traceJump_bound hd hStruct (hK_reg x₀.1 x₀.2) (hchart_spec x₀)
      hδJ_pos hδJ_le
  choose Cchart hCchart_nn hCchart_spec using hchart_bd_ex
  let Ctot : ℝ := ∑ x₀ ∈ F, if hx : x₀ ∈ Ktear then Cchart ⟨x₀, hx⟩ else 0
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun x₀ _ => by
    split_ifs with hx
    · exact hCchart_nn ⟨x₀, hx⟩
    · exact le_rfl
  have htear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (isOpen_iUnion fun l => hStruct.isOpen_componentRegion l).measurableSet
  -- Helper: any `f ∈ H¹(bulkOpen)` with `f = 0` a.e. on `O ∩ Ω_l` has global surface bound
  -- `∫_Σ ρ [f]² / |[∇φ]| ≤ Ctot * (∫_Ω f² + ∫_Ω ‖gf‖²)`.
  have hsurf_global : ∀ {f : Lp ℝ 2 S.μ}
      {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      HasWeakGradientOn hStruct.bulkOpen f gf →
      (∀ l, ∀ᵐ y ∂volume.restrict (O ∩ componentRegion g.G g.Y l), f y = 0) →
      IntegrableOn
        (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
        (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        Ctot * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
    intro f gf hf hf0
    have hzero_O : ∀ x ∈ tear g.Ω g.G g.Y ∩ O, g.traceJump f x = 0 := by
      intro x ⟨_, hxO⟩
      unfold TearGeometry.traceJump TearGeometry.traceMinus TearGeometry.tracePlus
      split_ifs with hreg
      · rw [sideTrace_eq_zero_of_ae_zero_on_open hO_open (hf0 _) hxO,
          sideTrace_eq_zero_of_ae_zero_on_open hO_open (hf0 _) hxO, sub_self]
      · simp
    have hF_cov_K : IntegrableOn
        (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
        Ktear (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ∧
        (∫ x in Ktear, S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          ∑ x₀ ∈ F, ∫ x in Ktear ∩ cyl x₀,
            S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine setIntegral_le_sum_finset_of_nonneg F (htear_m.diff hO_open.measurableSet)
        (fun x₀ hx₀ => (hcyl_open x₀ (hF_sub x₀ hx₀)).measurableSet) hK_F'
        (fun x hx => by
          have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx.1.1)).le
          positivity)
        (fun x₀ hx₀ =>
          ((hCchart_spec ⟨x₀, hF_sub x₀ hx₀⟩ hf).1).mono_set
            (Set.inter_subset_inter_left _ Set.sdiff_subset))
    have hint_O : IntegrableOn
        (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
        (tear g.Ω g.G g.Y ∩ O) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) (tear g.Ω g.G g.Y ∩ O)
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))).congr_fun ?_
        (htear_m.inter hO_open.measurableSet)
      intro x hx
      have hz := hzero_O x hx
      dsimp only
      rw [hz]; simp
    have htear_eq : tear g.Ω g.G g.Y = Ktear ∪ (tear g.Ω g.G g.Y ∩ O) := by
      ext x; by_cases hx : x ∈ O <;> simp [Ktear]
    have hdisj_KO : Disjoint Ktear (tear g.Ω g.G g.Y ∩ O) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    have hint_all : IntegrableOn
        (fun x => S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖)
        (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [htear_eq]
      exact hF_cov_K.1.union hint_O
    refine ⟨hint_all, ?_⟩
    have hint_O_zero : ∫ x in tear g.Ω g.G g.Y ∩ O,
        S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
      calc ∫ x in tear g.Ω g.G g.Y ∩ O,
              S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          = ∫ _ in tear g.Ω g.G g.Y ∩ O, (0 : ℝ)
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
            setIntegral_congr_fun (htear_m.inter hO_open.measurableSet) fun x hx => by
              rw [hzero_O x hx]; simp
        _ = 0 := integral_zero _ _
    have hsum_le : ∑ x₀ ∈ F, ∫ x in Ktear ∩ cyl x₀,
          S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
        Ctot * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := by
      rw [show Ctot * ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) =
          ∑ x₀ ∈ F, (if hx : x₀ ∈ Ktear then Cchart ⟨x₀, hx⟩ else 0) *
            ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) by
          dsimp only [Ctot]; rw [Finset.sum_mul]]
      refine Finset.sum_le_sum fun x₀ hx₀ => ?_
      have hxK : x₀ ∈ Ktear := hF_sub x₀ hx₀
      simp only [hxK, ↓reduceDIte]
      obtain ⟨hint_c, hbd_c⟩ := hCchart_spec ⟨x₀, hxK⟩ hf
      calc ∫ x in Ktear ∩ cyl x₀,
              S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          ≤ ∫ x in tear g.Ω g.G g.Y ∩ cyl x₀,
              S.ρ x * (g.traceJump f x) ^ 2 / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
            setIntegral_mono_set hint_c
              (ae_restrict_of_forall_mem
                (htear_m.inter (hcyl_open x₀ hxK).measurableSet) fun x hx => by
                  have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx.1.1)).le
                  positivity)
              (Eventually.of_forall (Set.inter_subset_inter_left _ Set.sdiff_subset))
        _ ≤ Cchart ⟨x₀, hxK⟩ *
              ((∫ x in S.Ω, (f x) ^ 2 ∂volume) + (∫ x in S.Ω, ‖gf x‖ ^ 2 ∂volume)) := hbd_c
    rw [htear_eq, setIntegral_union hdisj_KO (htear_m.inter hO_open.measurableSet)
      hF_cov_K.1 hint_O, hint_O_zero, add_zero]
    exact hF_cov_K.2.trans hsum_le
  -- 6. Show `v_Lp n ∈ Q.domain` and bound `v_Lp n - w` in `L²(Ω)`, `H¹(Ω)`, and `Q`.
  have hv_ae_zero_O : ∀ n l,
      ∀ᵐ y ∂volume.restrict (O ∩ componentRegion g.G g.Y l), (v_Lp n) y = 0 := fun n l => by
    have hsub_Ω : O ∩ componentRegion g.G g.Y l ⊆ S.Ω :=
      Set.inter_subset_right.trans
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ω (hv_ae_Ω n),
      ae_restrict_mem (hO_open.measurableSet.inter (Ωop l).isOpen.measurableSet)] with y hvy hy
    rw [hvy, hv_zero_O n l y hy]
  have hv_dom : ∀ n, v_Lp n ∈ Q.domain := fun n =>
    ⟨hv_sob n, (hsurf_global (hv_h1 n) (hv_ae_zero_O n)).1⟩
  have hvw_ae_zero_O : ∀ n l,
      ∀ᵐ y ∂volume.restrict (O ∩ componentRegion g.G g.Y l),
        (v_Lp n - w.1 : Lp ℝ 2 S.μ) y = 0 := fun n l => by
    have hsub_Ω : O ∩ componentRegion g.G g.Y l ⊆ S.Ω :=
      Set.inter_subset_right.trans
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ω (hvw_ae_Ω n),
      ae_restrict_mem (hO_open.measurableSet.inter (Ωop l).isOpen.measurableSet)] with y hvy hy
    rw [hvy, hζ_one y hy.1, sub_self, zero_mul]
  -- 7. Show `∫_Ω (v_Lp n - w.1)² → 0` and `∫_Ω ‖gd n‖² → 0`.
  obtain ⟨hcont_gζ, hsupp_gζ⟩ := continuous_and_hasCompactSupport_gradient hζ_sm hζ_supp
  obtain ⟨Mζ, hMζ_nn, hMζ_le⟩ := exists_bound_norm_of_continuous_hasCompactSupport hcont_gζ hsupp_gζ
  have hΩ_union_ae : ∀ f_int : EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn f_int S.Ω volume →
      ∫ x in S.Ω, f_int x ∂volume = ∑ l : Fin k, ∫ x in (Ωop l : Set _), f_int x ∂volume := by
    intro f_int hf_int
    rw [← hStruct.volume_restrict_bulkOpen_eq, hbulk_eq]
    have hpart : ∫ x in ⋃ l ∈ (Finset.univ : Finset (Fin k)), (Ωop l : Set _), f_int x ∂volume =
        ∑ l ∈ (Finset.univ : Finset (Fin k)), ∫ x in (Ωop l : Set _), f_int x ∂volume :=
      integral_biUnion_finset Finset.univ (fun l _ => (Ωop l).isOpen.measurableSet)
        (fun i _ j _ hij => hdisj_op hij)
        (fun l _ => hf_int.mono_set ((hStruct.componentRegion_subset_interior l).trans
          interior_subset))
    simpa using hpart
  have hsum_tend0 : ∀ (s : Finset (Fin k)) (G : Fin k → ℕ → ℝ),
      (∀ l ∈ s, Tendsto (G l) atTop (𝓝 0)) →
      Tendsto (fun n => ∑ l ∈ s, G l n) atTop (𝓝 0) := by
    intro s G hG
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      simpa using (hG a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hG b (Finset.mem_insert_of_mem hb))
  have hL2_Ω_tend : Tendsto (fun n => ∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume)
      atTop (𝓝 0) := by
    have hle : ∀ n,
        ∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume ≤
          ∑ l : Fin k, ∫ x in (Ωop l : Set _), (ψ l n (gradient φ x) - uM.1 x) ^ 2 ∂volume := by
      intro n
      have hint_Ω : IntegrableOn (fun x => ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2) S.Ω volume :=
        (S.memLp_volume_of_memLp_μ (Lp.memLp (v_Lp n - w.1))).integrable_sq
      rw [hΩ_union_ae _ hint_Ω]
      refine Finset.sum_le_sum fun l _ => ?_
      have hsub_l : (Ωop l : Set _) ⊆ S.Ω :=
        (hStruct.componentRegion_subset_interior l).trans interior_subset
      refine integral_mono_ae (hint_Ω.mono_set hsub_l) (hdiff_h1 l n).1.integrable_sq ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_l (hvw_ae_Ω n),
        ae_restrict_mem (Ωop l).isOpen.measurableSet] with x hx hxl
      rw [hx, hv_raw_on n l x hxl, mul_pow]
      have h1ζ : (1 - ζ x) ^ 2 ≤ 1 := by nlinarith [(hζ_rng x).1, (hζ_rng x).2]
      exact mul_le_of_le_one_left (sq_nonneg _) h1ζ
    have hupper : Tendsto (fun n =>
        ∑ l : Fin k, ∫ x in (Ωop l : Set _), (ψ l n (gradient φ x) - uM.1 x) ^ 2 ∂volume)
        atTop (𝓝 0) :=
      hsum_tend0 Finset.univ _ fun l _ => hL2_l l
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle hupper
  have hgrad_Ω_tend : Tendsto (fun n => ∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have hle : ∀ n,
        ∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume ≤
          2 * (∑ l : Fin k, ∫ x in (Ωop l : Set _), ‖gdiff l n x‖ ^ 2 ∂volume) +
          2 * Mζ ^ 2 * (∑ l : Fin k,
            ∫ x in (Ωop l : Set _), (ψ l n (gradient φ x) - uM.1 x) ^ 2 ∂volume) := by
      intro n
      have hint_gd : IntegrableOn (fun x => ‖gd n x‖ ^ 2) S.Ω volume :=
        (hStruct.volume_restrict_bulkOpen_eq ▸ (hvw_h1 n).2.1).norm.integrable_sq
      rw [hΩ_union_ae _ hint_gd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hsub_l : (Ωop l : Set _) ⊆ S.Ω :=
        (hStruct.componentRegion_subset_interior l).trans interior_subset
      have hint_a : IntegrableOn (fun x => ‖gdiff l n x‖ ^ 2) (Ωop l : Set _) volume :=
        (hdiff_h1 l n).2.1.norm.integrable_sq
      have hint_b : IntegrableOn (fun x => (ψ l n (gradient φ x) - uM.1 x) ^ 2)
          (Ωop l : Set _) volume := (hdiff_h1 l n).1.integrable_sq
      have h1 : ∫ x in (Ωop l : Set _), ‖gd n x‖ ^ 2 ∂volume ≤
          ∫ x in (Ωop l : Set _), (2 * ‖gdiff l n x‖ ^ 2 +
            (2 * Mζ ^ 2) * (ψ l n (gradient φ x) - uM.1 x) ^ 2) ∂volume := by
        refine setIntegral_mono_on (hint_gd.mono_set hsub_l)
          ((hint_a.const_mul 2).add (hint_b.const_mul (2 * Mζ ^ 2)))
          (Ωop l).isOpen.measurableSet fun x hxl => ?_
        dsimp only [gd]
        rw [hg_raw_diff_on n l x hxl, hv_raw_on n l x hxl]
        have h1ζ : |1 - ζ x| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [(hζ_rng x).2])]; linarith [(hζ_rng x).1]
        have htri : ‖(1 - ζ x) • gdiff l n x - (ψ l n (gradient φ x) - uM.1 x) • gradient ζ x‖ ≤
            ‖gdiff l n x‖ + Mζ * |ψ l n (gradient φ x) - uM.1 x| := by
          calc ‖(1 - ζ x) • gdiff l n x - (ψ l n (gradient φ x) - uM.1 x) • gradient ζ x‖
              ≤ ‖(1 - ζ x) • gdiff l n x‖ + ‖(ψ l n (gradient φ x) - uM.1 x) • gradient ζ x‖ :=
                norm_sub_le _ _
            _ = |1 - ζ x| * ‖gdiff l n x‖ + |ψ l n (gradient φ x) - uM.1 x| * ‖gradient ζ x‖ := by
                simp [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖gdiff l n x‖ + |ψ l n (gradient φ x) - uM.1 x| * Mζ :=
                add_le_add (mul_le_mul_of_nonneg_right h1ζ (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hMζ_le x) (abs_nonneg _))
            _ = ‖gdiff l n x‖ + Mζ * |ψ l n (gradient φ x) - uM.1 x| := by ring
        have hsq : ‖(1 - ζ x) • gdiff l n x -
              (ψ l n (gradient φ x) - uM.1 x) • gradient ζ x‖ ^ 2 ≤
            2 * ‖gdiff l n x‖ ^ 2 + 2 * (Mζ * |ψ l n (gradient φ x) - uM.1 x|) ^ 2 := by
          nlinarith [norm_nonneg
            ((1 - ζ x) • gdiff l n x - (ψ l n (gradient φ x) - uM.1 x) • gradient ζ x),
            sq_nonneg (‖gdiff l n x‖ - Mζ * |ψ l n (gradient φ x) - uM.1 x|)]
        have hsq2 : 2 * (Mζ * |ψ l n (gradient φ x) - uM.1 x|) ^ 2 =
            (2 * Mζ ^ 2) * (ψ l n (gradient φ x) - uM.1 x) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        linarith
      rw [integral_add (hint_a.const_mul 2) (hint_b.const_mul (2 * Mζ ^ 2)),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have hupper : Tendsto (fun n =>
        2 * (∑ l : Fin k, ∫ x in (Ωop l : Set _), ‖gdiff l n x‖ ^ 2 ∂volume) +
        2 * Mζ ^ 2 * (∑ l : Fin k,
          ∫ x in (Ωop l : Set _), (ψ l n (gradient φ x) - uM.1 x) ^ 2 ∂volume)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∑ l : Fin k, ∫ x in (Ωop l : Set _), ‖gdiff l n x‖ ^ 2 ∂volume)
          atTop (𝓝 0) :=
        hsum_tend0 Finset.univ _ fun l _ => hgrad_l l
      have h2 : Tendsto (fun n =>
          ∑ l : Fin k, ∫ x in (Ωop l : Set _), (ψ l n (gradient φ x) - uM.1 x) ^ 2 ∂volume)
          atTop (𝓝 0) :=
        hsum_tend0 Finset.univ _ fun l _ => hL2_l l
      simpa using (h1.const_mul 2).add (h2.const_mul (2 * Mζ ^ 2))
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle hupper
  -- 8. Combine `L²(μ)`, bulk gradient, and surface jump bounds and pick `n`.
  have htot_tend : Tendsto (fun n =>
      S.rhoMax * (∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume) +
      (S.rhoMax * lam⁻¹) * (∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume) +
      Ctot * ((∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume) +
        (∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume))) atTop (𝓝 0) := by
    have h1 := (hL2_Ω_tend.const_mul S.rhoMax).add
      (hgrad_Ω_tend.const_mul (S.rhoMax * lam⁻¹))
    have h2 := (hL2_Ω_tend.add hgrad_Ω_tend).const_mul Ctot
    simpa only [mul_zero, add_zero] using h1.add h2
  obtain ⟨n, hn⟩ := (htot_tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨v n, hv_mem n, hv_dom n, hv_lip n, hv_zero_O n, ?_⟩
  let vn_dom : Q.domain := ⟨v_Lp n, hv_dom n⟩
  have hL2_le : ‖v_Lp n - w.1‖ ^ 2 ≤
      S.rhoMax * ∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume := by
    rw [norm_sq_Lp_eq_integral]
    exact integral_μ_le_rhoMax_mul_volume (ae_of_all _ fun _ => sq_nonneg _)
      (Lp.memLp (v_Lp n - w.1)).integrable_sq
      (S.memLp_volume_of_memLp_μ (Lp.memLp (v_Lp n - w.1))).integrable_sq
  have hwg_eq : ∫ x in S.Ω, ‖weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
        ⟨(vn_dom - w).1, (vn_dom - w).2.1⟩ x‖ ^ 2 ∂volume =
      ∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [weakGradOn_ae_eq ⟨(vn_dom - w).1, (vn_dom - w).2.1⟩ (hvw_h1 n)] with x hx
    rw [hx]
  have hsurf_le := (hsurf_global (hvw_h1 n) (hvw_ae_zero_O n)).2
  change (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
      S.ρ x * (hStruct.toTearGeometry.traceJump (vn_dom - w).1 x) ^ 2 /
        ‖hStruct.toTearGeometry.jumpGradPhi x‖
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤ _ at hsurf_le
  have hQ_le := jumpQuadraticForm_le_bound hd hStruct (vn_dom - w)
  rw [hwg_eq] at hQ_le
  have hcomb : ‖v_Lp n - w.1‖ ^ 2 + Q.form (vn_dom - w) ≤
      S.rhoMax * (∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume) +
      (S.rhoMax * lam⁻¹) * (∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume) +
      Ctot * ((∫ x in S.Ω, ((v_Lp n - w.1 : Lp ℝ 2 S.μ) x) ^ 2 ∂volume) +
        (∫ x in S.Ω, ‖gd n x‖ ^ 2 ∂volume)) := by
    change ‖v_Lp n - w.1‖ ^ 2 + (jumpQuadraticForm hd S hStruct).form (vn_dom - w) ≤ _
    linarith
  exact hcomb.trans_lt hn

end ComponentwiseLipschitzApprox

/-! ## Section 5: Main Density Theorem (`lem_jump_dense_of_struct`) -/

section MainDensity

/-- **Lemma B.3 (`lem:jump-dense`, `appendices/liftedHessians.tex:401-450`),
parameterized by `JumpStructureProps`:** every `u ∈ D(Q)` is approximated in the form norm
`‖v_m - u‖_{L²(μ)}² + Q(v_m - u) → 0` by functions `v_m` that are Lipschitz on each `Ω_l` and
vanish on `O_m ∩ Ω_l` for an open neighborhood `O_m ⊇ Σ_J ∪ ∂Σ`. -/
theorem lem_jump_dense_of_struct {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (hLipY : ∀ l : Fin k, IsBoundedLipschitzDomain (interior (Y_comp l)))
    (u : (jumpQuadraticForm hd S hStruct).domain) :
    let g := hStruct.toTearGeometry
    let Q := jumpQuadraticForm hd S hStruct
    ∃ (v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (O : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hv_mem : ∀ m, MemLp (v m) 2 S.μ)
      (hv_dom : ∀ m, (hv_mem m).toLp ∈ Q.domain),
      (∀ m, IsOpen (O m) ∧ junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O m) ∧
      (∀ m l, ∃ L : ℝ≥0, LipschitzOnWith L (v m) (componentRegion g.G g.Y l)) ∧
      (∀ m l, ∀ x ∈ O m ∩ componentRegion g.G g.Y l, v m x = 0) ∧
      Tendsto
        (fun m => ‖(hv_mem m).toLp - (u : Lp ℝ 2 S.μ)‖ ^ 2 +
          Q.form (⟨(hv_mem m).toLp, hv_dom m⟩ - u))
        atTop (𝓝 0) := by
  let g := hStruct.toTearGeometry
  let Q := jumpQuadraticForm hd S hStruct
  have hstep : ∀ m : ℕ, ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (O : Set (EuclideanSpace ℝ (Fin d)))
      (hv_mem : MemLp v 2 S.μ)
      (hv_dom : hv_mem.toLp ∈ Q.domain),
      (IsOpen O ∧ junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O) ∧
      (∀ l, ∃ L : ℝ≥0, LipschitzOnWith L v (componentRegion g.G g.Y l)) ∧
      (∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0) ∧
      ‖hv_mem.toLp - (u : Lp ℝ 2 S.μ)‖ ^ 2 + Q.form (⟨hv_mem.toLp, hv_dom⟩ - u) <
        (1 : ℝ) / ((m : ℝ) + 1) := by
    intro m
    let δ : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hε : 0 < δ / 12 := by positivity
    -- Stage A: Stampacchia truncation.
    obtain ⟨M, uM, hM, huM_bdd, hA⟩ := exists_bounded_approx_jumpDomain hd hStruct u hε
    -- Stage B: Zero-capacity smooth cutoff.
    obtain ⟨ζ, O, w, hζ_sm, hζ_supp, hζ_rng, hO_open, hZO, hζ_one, hw_eq, hB⟩ :=
      exists_cutoff_approx_jumpDomain hd hStruct hM uM huM_bdd hε
    -- Stage C: Componentwise Lipschitz pullback + finite `C^{1,1}` chart trace bound.
    obtain ⟨v, hv_mem, hv_dom, hv_lip, hv_zero, hC⟩ :=
      exists_lipschitz_cutoff_approx_of_cutoff hd hStruct hLipY uM w hζ_sm hζ_supp hζ_rng
        hO_open hZO hζ_one hw_eq hε
    refine ⟨v, O, hv_mem, hv_dom, ⟨hO_open, hZO⟩, hv_lip, hv_zero, ?_⟩
    let v_dom : Q.domain := ⟨hv_mem.toLp, hv_dom⟩
    have htri_L2 : ‖hv_mem.toLp - u.1‖ ^ 2 ≤
        4 * ‖hv_mem.toLp - w.1‖ ^ 2 + 4 * ‖w.1 - uM.1‖ ^ 2 + 2 * ‖uM.1 - u.1‖ ^ 2 := by
      have h1 : ‖hv_mem.toLp - u.1‖ ≤ ‖hv_mem.toLp - w.1‖ + ‖w.1 - uM.1‖ + ‖uM.1 - u.1‖ := by
        calc ‖hv_mem.toLp - u.1‖
            = ‖(hv_mem.toLp - w.1) + ((w.1 - uM.1) + (uM.1 - u.1))‖ := by
                congr 1; abel
          _ ≤ ‖hv_mem.toLp - w.1‖ + ‖(w.1 - uM.1) + (uM.1 - u.1)‖ := norm_add_le _ _
          _ ≤ ‖hv_mem.toLp - w.1‖ + (‖w.1 - uM.1‖ + ‖uM.1 - u.1‖) := by
                linarith [norm_add_le (w.1 - uM.1) (uM.1 - u.1)]
          _ = ‖hv_mem.toLp - w.1‖ + ‖w.1 - uM.1‖ + ‖uM.1 - u.1‖ := by ring
      have h2 : (‖hv_mem.toLp - w.1‖ + ‖w.1 - uM.1‖ + ‖uM.1 - u.1‖) ^ 2 ≤
          4 * ‖hv_mem.toLp - w.1‖ ^ 2 + 4 * ‖w.1 - uM.1‖ ^ 2 + 2 * ‖uM.1 - u.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖hv_mem.toLp - w.1‖ - ‖w.1 - uM.1‖),
          sq_nonneg (‖hv_mem.toLp - w.1‖ + ‖w.1 - uM.1‖ - ‖uM.1 - u.1‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have htri_Q : Q.form (v_dom - u) ≤
        4 * Q.form (v_dom - w) + 4 * Q.form (w - uM) + 2 * Q.form (uM - u) := by
      have hdecomp : v_dom - u = ((v_dom - w) + (w - uM)) + (uM - u) := by abel
      rw [hdecomp]
      have h1 := jumpQuadraticForm_add_le hd hStruct ((v_dom - w) + (w - uM)) (uM - u)
      have h2 := jumpQuadraticForm_add_le hd hStruct (v_dom - w) (w - uM)
      linarith
    linarith
  choose v O hv_mem hv_dom hO hv_lip hv_zero hbound using hstep
  refine ⟨v, O, hv_mem, hv_dom, hO, hv_lip, hv_zero, ?_⟩
  refine squeeze_zero
    (fun m => add_nonneg (sq_nonneg _) (Q.nonneg _))
    (fun m => (hbound m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Lemma B.3 (`lem:jump-dense`, `appendices/liftedHessians.tex:401-406`):**
Density away from `Z = J ∪ ∂Σ`: every `u ∈ D(Q)` can be approximated in the form norm
`‖v_m - u‖_{L²(μ)}² + Q(v_m - u) → 0` by functions `v_m` that are Lipschitz on each `Ω_l` and
vanish on `O_m ∩ Ω_l` for an open neighbourhood `O_m ⊇ Z` (feeding `jump_lift_lipschitz`
directly). -/
theorem lem_jump_dense {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (u : (jumpQuadraticForm hd S (lem_jump_structure hd S hY hν hφ hJ)).domain) :
    let hStruct := lem_jump_structure hd S hY hν hφ hJ
    let g := hStruct.toTearGeometry
    let Q := jumpQuadraticForm hd S hStruct
    ∃ (v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (O : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hv_mem : ∀ m, MemLp (v m) 2 S.μ)
      (hv_dom : ∀ m, (hv_mem m).toLp ∈ Q.domain),
      (∀ m, IsOpen (O m) ∧ junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O m) ∧
      (∀ m l, ∃ L : ℝ≥0, LipschitzOnWith L (v m) (componentRegion g.G g.Y l)) ∧
      (∀ m l, ∀ x ∈ O m ∩ componentRegion g.G g.Y l, v m x = 0) ∧
      Tendsto
        (fun m => ‖(hv_mem m).toLp - (u : Lp ℝ 2 S.μ)‖ ^ 2 +
          Q.form (⟨(hv_mem m).toLp, hv_dom m⟩ - u))
        atTop (𝓝 0) :=
  lem_jump_dense_of_struct hd S (lem_jump_structure hd S hY hν hφ hJ)
    hJ.isBoundedLipschitz_interior_Y u

end MainDensity

end LaguerreLaplacian

end
