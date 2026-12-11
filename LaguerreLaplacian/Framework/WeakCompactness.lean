/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Hilbert-Space Weak Convergence and Compactness Utilities

Self-contained Hilbert-space helpers used in the proof of `prop:convergence`:
- characterization of weak convergence in `WeakSpace ℝ H` via inner products;
- uniform boundedness of weakly convergent sequences (via Banach--Steinhaus);
- inner-product continuity along weakly × strongly convergent pairs;
- weak sequential compactness of norm-bounded sequences in any real Hilbert space `H`
  (without assuming separability of `H`, by passing to the closed linear span);
- strong convergence of `T (x_k)` for a compact operator `T` and weakly convergent `x_k`.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section HilbertWeak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence in a real Hilbert space `H` is equivalent to pointwise convergence of inner
products against every vector `y : H`. -/
lemma tendsto_weakSpace_iff_inner {ι : Type*} {l : Filter ι} {x : ι → H} {x₀ : H} :
    Tendsto (fun i => toWeakSpace ℝ H (x i)) l (𝓝 (toWeakSpace ℝ H x₀)) ↔
      ∀ y : H, Tendsto (fun i => ⟪y, x i⟫) l (𝓝 ⟪y, x₀⟫) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro u v huv
    apply ext_inner_left ℝ
    intro w
    have h := congr_arg (fun f => f (InnerProductSpace.toDual ℝ H w)) huv
    simpa [topDualPairing] using h
  have h1 :
      Tendsto (fun i => toWeakSpace ℝ H (x i)) l (𝓝 (toWeakSpace ℝ H x₀)) ↔
        ∀ f : StrongDual ℝ H, Tendsto (fun i => f (x i)) l (𝓝 (f x₀)) :=
    WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ H).flip hinj
      (l := l) (f := fun i => toWeakSpace ℝ H (x i)) (x := toWeakSpace ℝ H x₀)
  rw [h1]
  constructor
  · intro hf y
    exact hf (InnerProductSpace.toDual ℝ H y)
  · intro hy f
    have hf := hy ((InnerProductSpace.toDual ℝ H).symm f)
    simpa [InnerProductSpace.toDual_symm_apply] using hf

/-- Every weakly convergent sequence in a real Hilbert space is norm-bounded. -/
lemma bounded_of_tendsto_weakSpace {x : ℕ → H} {x₀ : H}
    (hx : Tendsto (fun k => toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖x k‖ ≤ M := by
  have hinner := tendsto_weakSpace_iff_inner.mp hx
  have hpt : ∀ y : H, ∃ C : ℝ, ∀ k, ‖(InnerProductSpace.toDual ℝ H (x k)) y‖ ≤ C := by
    intro y
    have hconv : Tendsto (fun k => ⟪x k, y⟫) atTop (𝓝 ⟪x₀, y⟫) := by
      simpa [real_inner_comm] using hinner y
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hconv).subset_closedBall 0
    refine ⟨max R 0, fun k => ?_⟩
    have hk : ⟪x k, y⟫ ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hk
    exact hk.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun k => InnerProductSpace.toDual ℝ H (x k)) hpt
  refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
  calc
    ‖x k‖ = ‖InnerProductSpace.toDual ℝ H (x k)‖ :=
      ((InnerProductSpace.toDual ℝ H).norm_map (x k)).symm
    _ ≤ M := hM k
    _ ≤ max M 0 := le_max_left _ _

/-- If `x_k ⇀ x` weakly and `y_k → y` strongly in a real Hilbert space,
then `⟪x_k, y_k⟫ → ⟪x, y⟫`. -/
lemma tendsto_inner_of_weak_strong {x y : ℕ → H} {x₀ y₀ : H}
    (hx : Tendsto (fun k => toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k => ⟪x k, y k⟫) atTop (𝓝 ⟪x₀, y₀⟫) := by
  obtain ⟨M, hM0, hM⟩ := bounded_of_tendsto_weakSpace hx
  have h1 : Tendsto (fun k => ⟪x k, y₀⟫) atTop (𝓝 ⟪x₀, y₀⟫) := by
    simpa [real_inner_comm] using (tendsto_weakSpace_iff_inner.mp hx) y₀
  have h2 : Tendsto (fun k => ⟪x k, y k - y₀⟫) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hy' : Tendsto (fun k => ‖y k - y₀‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hy
    rw [Metric.tendsto_atTop] at hy'
    obtain ⟨N, hN⟩ := hy' (ε / (M + 1)) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hny : ‖y k - y₀‖ < ε / (M + 1) := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    calc
      |⟪x k, y k - y₀⟫| ≤ ‖x k‖ * ‖y k - y₀‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖y k - y₀‖ := mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
      _ ≤ (M + 1) * ‖y k - y₀‖ := by nlinarith [norm_nonneg (y k - y₀)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hny (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun k => ?_
  rw [← inner_add_right, add_sub_cancel]

/-- Every norm-bounded sequence in an arbitrary (not necessarily separable) real Hilbert space `H`
admits a weakly convergent subsequence. -/
lemma exists_subseq_tendsto_weakSpace_of_bounded {x : ℕ → H} {M : ℝ} (hM : ∀ k, ‖x k‖ ≤ M) :
    ∃ (ψ : ℕ → ℕ) (x₀ : H), StrictMono ψ ∧
      Tendsto (fun j => toWeakSpace ℝ H (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ H x₀)) := by
  let K : Submodule ℝ H := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have : CompleteSpace K :=
    (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hsep_span : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range x) : Set H) :=
    (Set.countable_range x).isSeparable.span
  have hsep_K : TopologicalSpace.IsSeparable (K : Set H) := hsep_span.closure
  have : TopologicalSpace.SeparableSpace K := hsep_K.separableSpace
  have hxK : ∀ k, x k ∈ K := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  let f : ℕ → WeakDual ℝ K := fun k =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K ⟨x k, hxK k⟩)
  have hf_mem : ∀ k, f k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ K) M := by
    intro k
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ K ⟨x k, hxK k⟩‖ ≤ M
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hM k
  have hseq : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ K) M : Set (WeakDual ℝ K)) :=
    WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) M
  obtain ⟨g, -, ψ, hψ, hg⟩ := hseq hf_mem
  let x₀ : K := (InnerProductSpace.toDual ℝ K).symm (WeakDual.toStrongDual g)
  refine ⟨ψ, (x₀ : H), hψ, ?_⟩
  rw [tendsto_weakSpace_iff_inner]
  intro y
  have hproj_mem : K.starProjection y ∈ K := K.starProjection_apply_mem y
  have hinner_proj : ∀ z : H, z ∈ K → ⟪K.starProjection y, z⟫ = ⟪y, z⟫ := by
    intro z hz
    have h0 := K.starProjection_inner_eq_zero y z hz
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have hg_eval :=
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hg) ⟨K.starProjection y, hproj_mem⟩
  have hgx : g ⟨K.starProjection y, hproj_mem⟩ = ⟪K.starProjection y, (x₀ : H)⟫ := by
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := ⟨K.starProjection y, hproj_mem⟩) (y := WeakDual.toStrongDual g)
    have h2 : ⟪(x₀ : H), K.starProjection y⟫ = g ⟨K.starProjection y, hproj_mem⟩ := h1
    rw [← h2, real_inner_comm]
  have hlim : Tendsto (fun j => ⟪K.starProjection y, x (ψ j)⟫) atTop
      (𝓝 ⟪K.starProjection y, (x₀ : H)⟫) := by
    rw [← hgx]
    refine hg_eval.congr fun j => ?_
    change ⟪(⟨x (ψ j), hxK (ψ j)⟩ : K), ⟨K.starProjection y, hproj_mem⟩⟫ =
      ⟪K.starProjection y, x (ψ j)⟫
    exact real_inner_comm _ _
  rw [← hinner_proj (x₀ : H) x₀.2]
  exact hlim.congr fun j => hinner_proj (x (ψ j)) (hxK (ψ j))

/-- A compact bounded linear operator maps weakly convergent sequences to strongly convergent
sequences. -/
lemma isCompactOperator_tendsto_of_tendsto_weakSpace
    {T : H →L[ℝ] H} (hT : IsCompactOperator T) {x : ℕ → H} {x₀ : H}
    (hx : Tendsto (fun k => toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀))) :
    Tendsto (fun k => T (x k)) atTop (𝓝 (T x₀)) := by
  obtain ⟨M, _, hM⟩ := bounded_of_tendsto_weakSpace hx
  have hTx_weak : Tendsto (fun k => toWeakSpace ℝ H (T (x k))) atTop
      (𝓝 (toWeakSpace ℝ H (T x₀))) :=
    (WeakSpace.map T).continuous.continuousAt.tendsto.comp hx
  have hcomp : IsCompact (closure (T '' Metric.closedBall (0 : H) M)) :=
    hT.isCompact_closure_image_closedBall M
  have hmem : ∀ k, T (x k) ∈ closure (T '' Metric.closedBall (0 : H) M) := fun k =>
    subset_closure ⟨x k, by simpa [Metric.mem_closedBall, dist_zero_right] using hM k, rfl⟩
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨y, -, ψ, hψ, hy⟩ := hcomp.isSeqCompact (fun j => hmem (φ j))
  have hy_weak : Tendsto (fun j => toWeakSpace ℝ H (T (x (φ (ψ j))))) atTop
      (𝓝 (toWeakSpace ℝ H y)) :=
    (toWeakSpaceCLM ℝ H).continuous.continuousAt.tendsto.comp hy
  have hTx_sub : Tendsto (fun j => toWeakSpace ℝ H (T (x (φ (ψ j))))) atTop
      (𝓝 (toWeakSpace ℝ H (T x₀))) :=
    hTx_weak.comp (hφ.comp hψ.tendsto_atTop)
  have heq : y = T x₀ := by
    apply ext_inner_left ℝ
    intro v
    exact tendsto_nhds_unique
      ((tendsto_weakSpace_iff_inner.mp hy_weak) v)
      ((tendsto_weakSpace_iff_inner.mp hTx_sub) v)
  rw [heq] at hy
  exact ⟨ψ, hy⟩

end HilbertWeak

end LaguerreLaplacian.Framework
