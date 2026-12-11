/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Transport.SampleGeometry

import LaguerreLaplacian.Transport.LowerBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovery by Sampling at Pulled-Back Seeds (`lem:recovery`)

Complete sorry-free proof of **Lemma 3.6** (`lem:recovery` (a) and (b),
`sections/fourestimates.tex:288-336`) under `(H1)`, `(H2)`, and `(R)`:

1. **Bi-Lipschitz transport map (`eq:bi-lipschitz`):** under `(R)`, `T = transportMapExt S.Ω φ`
   satisfies `λ ‖x - y‖ ≤ ‖T x - T y‖ ≤ Λ ‖x - y‖` on `Ω`, `∇φ*(T x) = x` on `Ω`, `T(x^i) = z^i`
   whenever `x^i ∈ int Ω`, and `T(int Ω)` is open (`ext_invariance_of_domain`, `EXT-GMT-1`).
2. **Pullback `H¹` regularity & energy identity:** for `ψ ∈ C_c^∞(ℝ^d)`, `u = ψ ∘ T ∈ H¹(Ω)`
   with weak gradient `H(x) ∇ψ(T x)` a.e. (`ext_sobolevH1_bilipschitz_comp`, `EXT-PDE-2c`) and
   continuum energy `Q(u) = ∫_Ω ⟪a, H a⟫ dμ` (`a = ∇ψ ∘ T`).
3. **`H¹` density (`lem:recovery` (b), first half):** combining `EXT-PDE-2a`, `EXT-PDE-2b`, and
   `EXT-PDE-2c`, `{ ψ ∘ T | ψ ∈ C_c^∞(ℝ^d) }` is dense in `SobolevH1 S`.
4. **Discrete Hessian weak-$*$ convergence & recovery upper bound (`lem:recovery` (a)):**
   cell-by-cell Gauss--Green gives the facet representation of `D²φ_k` and weak-$*$ convergence
   against `C_c(int Ω)`, yielding `I_k s_k → u` in `L²(μ)` and `limsup_k Q_k(s_k) ≤ Q(u)` via
   `lem_sample_geometry`.
5. **Diagonal extraction (`lem:recovery` (b), second half):** every `u ∈ H¹(Ω)` admits a
   recovery sequence.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

/-! ## Section 1: Bi-Lipschitz Geometry of `transportMapExt` under `(R)` -/

section TransportMapGeometry

lemma closure_interior_source {d : ℕ} (S : SourceData d) : closure (interior S.Ω) = S.Ω := by
  rw [S.convex_Ω.closure_interior_eq_closure_of_nonempty_interior S.nonempty_interior_Ω,
    S.isCompact_Ω.isClosed.closure_eq]

/-- Under `(R)`, `transportMapExt S.Ω φ` agrees with `gradient φ` on `interior S.Ω`. -/
lemma transportMapExt_eq_gradient_on_interior {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S.Ω) :
    transportMapExt S.Ω φ x = gradient φ x := by
  have hlip := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.1
  have hcont : ContinuousOn (gradient φ) (interior S.Ω) := hlip.continuousOn
  exact extendFrom_eq (subset_closure hx) (hcont x hx)

/-- Under `(R)`, `transportMapExt S.Ω φ` is continuous on `S.Ω`. -/
lemma transportMapExt_continuousOn {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    ContinuousOn (transportMapExt S.Ω φ) S.Ω := by
  have hlip := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.1
  have hclos := closure_interior_source S
  refine continuousOn_extendFrom hclos.symm.subset fun x hx => ?_
  have : (𝓝[interior S.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclos.symm ▸ hx)
  rw [← cauchy_map_iff_exists_tendsto]
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
  set δ := ε / (2 * Lam)
  have hδ : 0 < δ := by positivity
  refine ⟨gradient φ '' (Metric.ball x δ ∩ interior S.Ω), ?_, ?_⟩
  · exact Filter.image_mem_map
      (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin)
  · rintro _ ⟨y₁, ⟨hy₁b, hy₁i⟩, rfl⟩ _ ⟨y₂, ⟨hy₂b, hy₂i⟩, rfl⟩
    have hdist : dist (gradient φ y₁) (gradient φ y₂) ≤ Lam * dist y₁ y₂ := by
      simpa [Real.coe_toNNReal Lam hLam_pos.le] using hlip.dist_le_mul y₁ hy₁i y₂ hy₂i
    have hy12 : dist y₁ y₂ < 2 * δ := by
      calc
        dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
        _ < δ + δ :=
          add_lt_add (Metric.mem_ball.mp hy₁b) (by rw [dist_comm]; exact Metric.mem_ball.mp hy₂b)
        _ = 2 * δ := by ring
    calc
      dist (gradient φ y₁) (gradient φ y₂) ≤ Lam * dist y₁ y₂ := hdist
      _ < Lam * (2 * δ) := mul_lt_mul_of_pos_left hy12 hLam_pos
      _ = ε := by dsimp only [δ]; field_simp

/-- Under `(R)`, `transportMapExt S.Ω φ` is `Lam`-Lipschitz on `S.Ω`. -/
lemma transportMapExt_lipschitz_on_Ω {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) (hy : y ∈ S.Ω) :
    ‖transportMapExt S.Ω φ x - transportMapExt S.Ω φ y‖ ≤ Lam * ‖x - y‖ := by
  have hlip := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.1
  have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
  have hcont := transportMapExt_continuousOn S hφ_cont hR
  have hclos := closure_interior_source S
  obtain ⟨xs, hxs_mem, hxs_lim⟩ := mem_closure_iff_seq_limit.mp (hclos.symm ▸ hx)
  obtain ⟨ys, hys_mem, hys_lim⟩ := mem_closure_iff_seq_limit.mp (hclos.symm ▸ hy)
  have hTxs : Tendsto (fun n => transportMapExt S.Ω φ (xs n)) atTop
      (𝓝 (transportMapExt S.Ω φ x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
      (Eventually.of_forall fun n => interior_subset (hxs_mem n)))
  have hTys : Tendsto (fun n => transportMapExt S.Ω φ (ys n)) atTop
      (𝓝 (transportMapExt S.Ω φ y)) :=
    (hcont y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hys_lim
      (Eventually.of_forall fun n => interior_subset (hys_mem n)))
  refine le_of_tendsto_of_tendsto (hTxs.sub hTys).norm ((hxs_lim.sub hys_lim).norm.const_mul Lam) ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [transportMapExt_eq_gradient_on_interior S hφ_cont hR (hxs_mem n),
      transportMapExt_eq_gradient_on_interior S hφ_cont hR (hys_mem n)]
  have hdist := hlip.dist_le_mul (xs n) (hxs_mem n) (ys n) (hys_mem n)
  simpa [dist_eq_norm, Real.coe_toNNReal Lam hLam_pos.le] using hdist

/-- Under `(R)`, `pulledBackSeed S.Ω φ (transportMapExt S.Ω φ x) = x` for every `x ∈ S.Ω`. -/
lemma pulledBackSeed_comp_transportMapExt {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) :
    pulledBackSeed S.Ω φ (transportMapExt S.Ω φ x) = x := by
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hR.lower
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  have hint_eq : ∀ y ∈ interior S.Ω, pulledBackSeed S.Ω φ (transportMapExt S.Ω φ y) = y := by
    intro y hy
    rw [transportMapExt_eq_gradient_on_interior S hφ_cont hR hy,
        pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc]
    have hdiff : DifferentiableAt ℝ φ y :=
      (hreg.1.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_interior.mem_nhds hy)
    exact Analysis.legendreGrad_eq_of_hasGradientAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc
      hR.lam_pos (interior_subset hy) hdiff.hasGradientAt
  have hG_cont : Continuous (pulledBackSeed S.Ω φ) := by
    have hfun : pulledBackSeed S.Ω φ =
        Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hR.lam_pos :=
      funext (pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc)
    rw [hfun]
    exact (Analysis.legendreGrad_lipschitzWith S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc
      hR.lam_pos).continuous
  have hcomp_cont : ContinuousOn (fun y => pulledBackSeed S.Ω φ (transportMapExt S.Ω φ y)) S.Ω :=
    hG_cont.comp_continuousOn (transportMapExt_continuousOn S hφ_cont hR)
  have hclos := closure_interior_source S
  obtain ⟨xs, hxs_mem, hxs_lim⟩ := mem_closure_iff_seq_limit.mp (hclos.symm ▸ hx)
  have hlim1 : Tendsto (fun n => pulledBackSeed S.Ω φ (transportMapExt S.Ω φ (xs n))) atTop
      (𝓝 (pulledBackSeed S.Ω φ (transportMapExt S.Ω φ x))) :=
    (hcomp_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
        (Eventually.of_forall fun n => interior_subset (hxs_mem n)))
  have hlim2 : Tendsto (fun n => pulledBackSeed S.Ω φ (transportMapExt S.Ω φ (xs n))) atTop
      (𝓝 x) := by
    refine hxs_lim.congr fun n => (hint_eq (xs n) (hxs_mem n)).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Bi-Lipschitz bounds (`eq:bi-lipschitz`, `fourestimates.tex:230`):
`lam * ‖x - y‖ ≤ ‖T x - T y‖ ≤ Lam * ‖x - y‖` for all `x, y ∈ S.Ω`. -/
lemma transportMapExt_bilipschitz {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.Ω) (hy : y ∈ S.Ω) :
    lam * ‖x - y‖ ≤ ‖transportMapExt S.Ω φ x - transportMapExt S.Ω φ y‖ ∧
      ‖transportMapExt S.Ω φ x - transportMapExt S.Ω φ y‖ ≤ Lam * ‖x - y‖ := by
  refine ⟨?_, transportMapExt_lipschitz_on_Ω S hφ_cont hR hx hy⟩
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hR.lower
  have hlip := Analysis.legendreGrad_lipschitz S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hR.lam_pos
    (transportMapExt S.Ω φ x) (transportMapExt S.Ω φ y)
  rw [← pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc,
      ← pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc,
      pulledBackSeed_comp_transportMapExt S hφ_cont hR hx,
      pulledBackSeed_comp_transportMapExt S hφ_cont hR hy] at hlip
  have hmul := mul_le_mul_of_nonneg_left hlip hR.lam_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hR.lam_pos.ne', one_mul] at hmul

/-- If a pulled-back seed `x = ∇φ*(z)` lies in `interior S.Ω`, then `T(x) = z`
(`fourestimates.tex:302`). -/
lemma transportMapExt_pulledBackSeed_of_mem_interior {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {z : EuclideanSpace ℝ (Fin d)} (hx : pulledBackSeed S.Ω φ z ∈ interior S.Ω) :
    transportMapExt S.Ω φ (pulledBackSeed S.Ω φ z) = z := by
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hR.lower
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  set x := pulledBackSeed S.Ω φ z
  rw [transportMapExt_eq_gradient_on_interior S hφ_cont hR hx]
  have hmax : IsMaxOn (fun y => ⟪y, z⟫ - φ y) S.Ω x := by
    have hxeq : x = Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc
        hR.lam_pos z := pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc z
    rw [hxeq]
    exact Analysis.legendreGrad_isMaxOn S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hR.lam_pos z
  have hloc : IsLocalMax (fun y => ⟪y, z⟫ - φ y) x :=
    hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  have hdiff_φ : DifferentiableAt ℝ φ x :=
    (hreg.1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_interior.mem_nhds hx)
  have hfderiv_lin : HasFDerivAt (fun y => ⟪y, z⟫) (InnerProductSpace.toDual ℝ _ z) x := by
    have hclm : (fun y : EuclideanSpace ℝ (Fin d) => ⟪y, z⟫) =
        fun y => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) z y := by
      ext y; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hclm]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) z).hasFDerivAt
  have hfderiv : HasFDerivAt (fun y => ⟪y, z⟫ - φ y)
      (InnerProductSpace.toDual ℝ _ z - InnerProductSpace.toDual ℝ _ (gradient φ x)) x :=
    hfderiv_lin.sub hdiff_φ.hasGradientAt.hasFDerivAt
  have hzero := hloc.hasFDerivAt_eq_zero hfderiv
  have heq_dual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) z =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x) :=
    sub_eq_zero.mp hzero
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective heq_dual).symm

/-- By Brouwer Invariance of Domain (`EXT-GMT-1`), `T(int Ω)` is open (`fourestimates.tex:232`). -/
lemma isOpen_image_transportMapExt_interior {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    IsOpen (transportMapExt S.Ω φ '' interior S.Ω) := by
  refine ext_invariance_of_domain isOpen_interior
    ((transportMapExt_continuousOn S hφ_cont hR).mono interior_subset) ?_
  intro x hx y hy hxy
  have hlo := (transportMapExt_bilipschitz S hφ_cont hR (interior_subset hx) (interior_subset hy)).1
  rw [hxy, sub_self, norm_zero] at hlo
  have h0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith [hR.lam_pos, norm_nonneg (x - y)])
    (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end TransportMapGeometry

/-! ## Section 2: `H¹` Regularity and Energy Identity for `ψ ∘ T` -/

section PullbackRegularity

/-- Every `ψ ∈ C_c^∞(ℝ^d)` has weak gradient `gradient ψ` on any open set `V ⊂ ℝ^d`. -/
lemma hasWeakGradientOn_of_contDiff_compactSupport_open {d : ℕ} [NeZero d]
    (V : Opens (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) :
    HasWeakGradientOn V ψ (gradient ψ) := by
  have hψ_mem : MemLp ψ 2 (volume.restrict (V : Set _)) :=
    (hψ_diff.continuous.memLp_of_hasCompactSupport hψ_supp).mono_measure Measure.restrict_le_self
  have hgrad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_diff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (gradient ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
      by_contra hnot
      exact hx (by simp [gradient, fderiv_eq_zero_of_notMem_tsupport hnot])
  have hgrad_mem : MemLp (gradient ψ) 2 (volume.restrict (V : Set _)) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_supp).mono_measure Measure.restrict_le_self
  refine ⟨hψ_mem, hgrad_mem, fun η => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ_diff.of_le (by simp)
  have hη1 : ContDiff ℝ 1 (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    η.contDiff.of_le (by simp)
  have hF_diff : ContDiff ℝ 1 (fun y => ψ y • η y) := hψ1.smul hη1
  have hF_supp : HasCompactSupport (fun y => ψ y • η y) :=
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun x hx => by
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hzero := integral_vecDiv_eq_zero_of_hasCompactSupport hF_diff hF_supp
  have hcompl : ∀ x, x ∉ (V : Set _) → vecDiv (fun y => ψ y • η y) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (fun y => ψ y • η y) := by
      intro hmem
      have hsub : tsupport (fun y => ψ y • η y) ⊆ tsupport (η : _ → _) :=
        closure_minimal (fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0]))
          (isClosed_tsupport _)
      exact hx (η.tsupport_subset (hsub hmem))
    exact vecDiv_eq_zero_of_notMem_tsupport hnot
  have hset : ∫ x in (V : Set _), vecDiv (fun y => ψ y • η y) x ∂volume = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).trans hzero
  have hη_mem := testFunction_memLp_restrict V η
  have hdiv_mem := testFunction_vecDiv_memLp_restrict V η
  have hint1 : IntegrableOn (fun x => ⟪gradient ψ x, η x⟫) (V : Set _) volume :=
    memLp_integrable_inner hgrad_mem hη_mem
  have hint2 : IntegrableOn (fun x => ψ x * vecDiv η x) (V : Set _) volume :=
    hψ_mem.integrable_mul hdiv_mem
  have hadd : (∫ x in (V : Set _), ⟪gradient ψ x, η x⟫ ∂volume) +
      (∫ x in (V : Set _), ψ x * vecDiv η x ∂volume) = 0 := by
    rw [← integral_add hint1 hint2]
    have heq : (fun x => ⟪gradient ψ x, η x⟫ + ψ x * vecDiv η x) =
        fun x => vecDiv (fun y => ψ y • η y) x := funext fun x => (vecDiv_smul hψ1 hη1 x).symm
    rw [heq, hset]
  exact eq_neg_of_add_eq_zero_left hadd

/-- For `ψ ∈ C_c^∞(ℝ^d)` under `(R)`, `ψ ∘ T` has weak gradient `x ↦ H(x) (∇ψ(T x))` on
`int Ω`. -/
lemma hasWeakGradientOn_comp_transportMapExt {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) :
    HasWeakGradientOn (Opens.interior S.Ω) (ψ ∘ transportMapExt S.Ω φ)
      (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)
        (gradient ψ (transportMapExt S.Ω φ x))) := by
  let V : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨transportMapExt S.Ω φ '' interior S.Ω, isOpen_image_transportMapExt_interior S hφ_cont hR⟩
  have hcomp := (ext_sobolevH1_bilipschitz_comp (Opens.interior S.Ω) V hR.lam_pos hR.lam_le_Lam
    rfl (fun x hx y hy => transportMapExt_bilipschitz S hφ_cont hR (interior_subset hx)
      (interior_subset hy))
    (hasWeakGradientOn_of_contDiff_compactSupport_open V hψ_diff hψ_supp)).1
  have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.2.1
  refine hcomp.congr_ae EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet, hreg] with x hx hHx
  have hev : transportMapExt S.Ω φ =ᶠ[𝓝 x] gradient φ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy =>
      transportMapExt_eq_gradient_on_interior S hφ_cont hR hy
  rw [hev.fderiv_eq]
  have hsym : (fderiv ℝ (gradient φ) x).toLinearMap.IsSymmetric := by
    have hlin : (fderiv ℝ (gradient φ) x).toLinearMap =
        Matrix.toEuclideanLin (hessianMatrix φ x) := by
      unfold hessianMatrix
      simp
    rw [hlin]
    exact (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hHx.1
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪(fderiv ℝ (gradient φ) x) v, gradient ψ (transportMapExt S.Ω φ x)⟫ =
      ⟪v, (fderiv ℝ (gradient φ) x) (gradient ψ (transportMapExt S.Ω φ x))⟫ := hsym v _
  rw [h1]
  have hlin : (fderiv ℝ (gradient φ) x).toLinearMap =
      Matrix.toEuclideanLin (hessianMatrix φ x) := by
    unfold hessianMatrix
    simp
  change ⟪v, (fderiv ℝ (gradient φ) x).toLinearMap (gradient ψ (transportMapExt S.Ω φ x))⟫ = _
  rw [hlin]

/-- For `ψ ∈ C_c^∞(ℝ^d)` under `(R)`, `(ψ ∘ T) ∈ sobolevH1 S` with weak gradient `H (∇ψ ∘ T)`. -/
lemma mem_sobolevH1_comp_transportMapExt {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) :
    ∃ hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ sobolevH1 S,
      (weakGrad S ⟨_, hu⟩ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict S.Ω]
      fun x => Matrix.toEuclideanLin (hessianMatrix φ x)
        (gradient ψ (transportMapExt S.Ω φ x)) := by
  have hwg := hasWeakGradientOn_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp
  have hg_mem : MemLp (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)
      (gradient ψ (transportMapExt S.Ω φ x))) 2 (volume.restrict S.Ω) := by
    rw [← S.volume_restrict_interior_eq]
    exact hwg.2.1
  have hwg_lp : HasWeakGradientOn (Opens.interior S.Ω)
      ((memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp)
      (hg_mem.toLp) := by
    have hf : (ψ ∘ transportMapExt S.Ω φ) =ᵐ[volume.restrict (interior S.Ω)]
        (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp := by
      rw [S.volume_restrict_interior_eq]
      exact S.ae_μ_iff_ae_volume_Ω.mp
        (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).coeFn_toLp.symm
    have hg : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)
        (gradient ψ (transportMapExt S.Ω φ x))) =ᵐ[volume.restrict (interior S.Ω)]
        hg_mem.toLp := by
      rw [S.volume_restrict_interior_eq]
      exact hg_mem.coeFn_toLp.symm
    exact hwg.congr_ae hf hg
  refine ⟨⟨hg_mem.toLp, hwg_lp⟩, ?_⟩
  rw [weakGrad_unique S ⟨_, ⟨hg_mem.toLp, hwg_lp⟩⟩ hwg_lp]
  exact hg_mem.coeFn_toLp

/-- Continuum energy identity (`fourestimates.tex:321`): for `u = ψ ∘ T` and `a = ∇ψ ∘ T`,
`Q(u) = ∫_Ω ⟪a x, H(x) (a x)⟫ dμ`. -/
lemma regularQuadraticForm_comp_transportMapExt {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈
      (regularQuadraticForm S hφ_cont hR).domain) :
    (regularQuadraticForm S hφ_cont hR).form ⟨_, hu⟩ =
      ∫ x, ⟪gradient ψ (transportMapExt S.Ω φ x),
        Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (transportMapExt S.Ω φ x))⟫
        ∂S.μ := by
  obtain ⟨hu', hwg⟩ := mem_sobolevH1_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp
  have hwg_μ : (weakGrad S ⟨_, hu⟩ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[S.μ] fun x => Matrix.toEuclideanLin (hessianMatrix φ x)
        (gradient ψ (transportMapExt S.Ω φ x)) :=
    S.ae_μ_iff_ae_volume_Ω.mpr hwg
  have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.2.1
  have hreg_μ : ∀ᵐ x ∂S.μ,
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [S.volume_restrict_interior_eq] at hreg
    exact S.ae_μ_iff_ae_volume_Ω.mpr hreg
  change ∫ x, ⟪weakGrad S ⟨_, hu⟩ x,
      Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S ⟨_, hu⟩ x)⟫ ∂S.μ = _
  refine integral_congr_ae ?_
  filter_upwards [hwg_μ, hreg_μ] with x hwx hHx
  rw [hwx]
  have hinv_mul : Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
      (Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (transportMapExt S.Ω φ x))) =
      gradient ψ (transportMapExt S.Ω φ x) := by
    have hpd : (hessianMatrix φ x).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hHx.1, fun v hv => ?_⟩
      have hpsd : (hessianMatrix φ x - lam • 1).PosSemidef := hHx.2.1
      have hnn := hpsd.dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hnn
      have hpos : 0 < v ⬝ᵥ v := by
        have hne : ∃ i, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨i, hi⟩ := hne
        exact (mul_self_pos.mpr hi).trans_le
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
      simp only [star_trivial]
      nlinarith [hR.lam_pos]
    apply WithLp.ofLp_injective 2
    have htoEuc : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
        (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp := fun A v => by
      ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [htoEuc, htoEuc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), Matrix.one_mulVec]
  rw [hinv_mul, real_inner_comm]

end PullbackRegularity

/-! ## Section 3: Density of `{ ψ ∘ T | ψ ∈ C_c^∞(ℝ^d) }` in `SobolevH1 S` -/

section PullbackDensity

/-- **Lemma 3.6(b), first half (`fourestimates.tex:327-331`):**
the pullbacks `ψ ∘ T` (`ψ ∈ C_c^∞(ℝ^d)`) are dense in `SobolevH1 S`. -/
theorem lem_recovery_density {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (u : SobolevH1 S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
      (hψ_supp : HasCompactSupport ψ)
      (hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ sobolevH1 S),
      ‖(⟨⟨_, hu⟩⟩ : SobolevH1 S) - u‖ < ε := by
  -- Step 1: Approximate `u` within `ε / 2` by `v ∈ C_c^∞(ℝ^d)` (`EXT-PDE-2a`)
  obtain ⟨v, hv_diff, hv_supp, hv_close⟩ :=
    ext_sobolevH1_dense_contDiff_compactSupport S u (half_pos hε)
  set vH1 : SobolevH1 S :=
    ⟨⟨(contDiff_hasCompactSupport_mem_sobolevH1 S hv_diff hv_supp).choose.toLp,
      (contDiff_hasCompactSupport_mem_sobolevH1 S hv_diff hv_supp).choose_spec.1⟩⟩
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hR.lower
  -- Step 2: Cutoff `χ ∈ C_c^∞(ℝ^d)` equal to `1` on compact `T(Ω)`
  have hT_comp : IsCompact (transportMapExt S.Ω φ '' S.Ω) :=
    S.isCompact_Ω.image_of_continuousOn (transportMapExt_continuousOn S hφ_cont hR)
  obtain ⟨R, hRball⟩ := hT_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R' : ℝ := max R 0 + 1
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R', R' + 1, by positivity, by linarith⟩
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := b
  have hχ_diff : ContDiff ℝ ∞ χ := b.contDiff
  have hχ_supp : HasCompactSupport χ := b.hasCompactSupport
  have hχ_one : ∀ y ∈ transportMapExt S.Ω φ '' S.Ω, χ y = 1 := fun y hy => by
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hRball hy)
    linarith [le_max_left R 0]
  -- Step 3: `f(y) = χ(y) * v(∇φ*(y))` is compactly supported and Lipschitz on `ℝ^d`
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := pulledBackSeed S.Ω φ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => χ y * v (G y)
  have hf_supp : HasCompactSupport f := hχ_supp.mul_right
  have hG_lip : LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr hR.lam_pos.le⟩ G := by
    have hfun : G = Analysis.legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc
        hR.lam_pos := funext (pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc)
    rw [hfun]
    exact Analysis.legendreGrad_lipschitzWith S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hR.lam_pos
  obtain ⟨Lv, hv_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hv_supp hv_diff (by simp)
  obtain ⟨Lχ, hχ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχ_supp hχ_diff (by simp)
  obtain ⟨Mv, hMv⟩ := hv_diff.continuous.bounded_above_of_compact_support hv_supp
  obtain ⟨Mχ, hMχ⟩ := hχ_diff.continuous.bounded_above_of_compact_support hχ_supp
  have hMv_nn : 0 ≤ Mv := (norm_nonneg (v 0)).trans (hMv 0)
  have hMχ_nn : 0 ≤ Mχ := (norm_nonneg (χ 0)).trans (hMχ 0)
  have hf_lip : ∃ Lf : ℝ≥0, LipschitzWith Lf f := by
    set Lf_real : ℝ := Mχ * (Lv * lam⁻¹) + Mv * Lχ
    have hLf_nn : 0 ≤ Lf_real := by have := hR.lam_pos; positivity
    refine ⟨⟨Lf_real, hLf_nn⟩, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
    rw [Real.dist_eq]
    have hsplit : f y₁ - f y₂ = χ y₁ * (v (G y₁) - v (G y₂)) + (χ y₁ - χ y₂) * v (G y₂) := by
      dsimp [f]; ring
    rw [hsplit]
    have h1 : |χ y₁| ≤ Mχ := by simpa [Real.norm_eq_abs] using hMχ y₁
    have h2 : |v (G y₂)| ≤ Mv := by simpa [Real.norm_eq_abs] using hMv (G y₂)
    have h3 : |v (G y₁) - v (G y₂)| ≤ Lv * lam⁻¹ * dist y₁ y₂ := by
      calc
        |v (G y₁) - v (G y₂)| = dist (v (G y₁)) (v (G y₂)) := (Real.dist_eq _ _).symm
        _ ≤ Lv * dist (G y₁) (G y₂) := hv_lip.dist_le_mul _ _
        _ ≤ Lv * (lam⁻¹ * dist y₁ y₂) :=
            mul_le_mul_of_nonneg_left (hG_lip.dist_le_mul y₁ y₂) Lv.coe_nonneg
        _ = Lv * lam⁻¹ * dist y₁ y₂ := by ring
    have h4 : |χ y₁ - χ y₂| ≤ Lχ * dist y₁ y₂ := by
      simpa [Real.dist_eq] using hχ_lip.dist_le_mul y₁ y₂
    calc
      |χ y₁ * (v (G y₁) - v (G y₂)) + (χ y₁ - χ y₂) * v (G y₂)|
        ≤ |χ y₁ * (v (G y₁) - v (G y₂))| + |(χ y₁ - χ y₂) * v (G y₂)| := abs_add_le _ _
      _ = |χ y₁| * |v (G y₁) - v (G y₂)| + |χ y₁ - χ y₂| * |v (G y₂)| := by
          rw [abs_mul, abs_mul]
      _ ≤ Mχ * (Lv * lam⁻¹ * dist y₁ y₂) + (Lχ * dist y₁ y₂) * Mv :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) hMχ_nn)
            (mul_le_mul h4 h2 (abs_nonneg _) (by positivity))
      _ = Lf_real * dist y₁ y₂ := by dsimp [Lf_real]; ring
  obtain ⟨Lf, hLf⟩ := hf_lip
  -- Step 4: Mollify `f` in `H¹(V)` where `V = T(int Ω)` (`EXT-PDE-2b`)
  let V : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨transportMapExt S.Ω φ '' interior S.Ω, isOpen_image_transportMapExt_interior S hφ_cont hR⟩
  obtain ⟨hf_wg, ψs, hψs_reg, hψs_L2, hψs_grad⟩ :=
    ext_sobolevH1_lipschitz_approx V hLf hf_supp
  -- Step 5: Pull back `ψ_k - f` along `T` (`EXT-PDE-2c`)
  have hpull_tend : Tendsto (fun k =>
      lam⁻¹ ^ d * (∫ y in (V : Set _), (ψs k y - f y) ^ 2 ∂volume) +
      Lam ^ 2 * lam⁻¹ ^ d *
        (∫ y in (V : Set _), ‖gradient (ψs k) y - gradient f y‖ ^ 2 ∂volume))
      atTop (𝓝 0) := by
    have h1 := hψs_L2.const_mul (lam⁻¹ ^ d)
    have h2 := hψs_grad.const_mul (Lam ^ 2 * lam⁻¹ ^ d)
    simpa [mul_zero, add_zero] using h1.add h2
  have hε2_pos : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hpull_tend ((ε / 2) ^ 2) hε2_pos
  have hk_lt := hk k le_rfl
  rw [Real.dist_eq, sub_zero] at hk_lt
  have hψ_diff : ContDiff ℝ ∞ (ψs k) := (hψs_reg k).1
  have hψ_supp : HasCompactSupport (ψs k) := (hψs_reg k).2
  obtain ⟨hu_mem, _⟩ := mem_sobolevH1_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp
  refine ⟨ψs k, hψ_diff, hψ_supp, hu_mem, ?_⟩
  -- Compute `‖(ψ_k ∘ T) - v‖_{H¹(Ω)}^2` via `ext_sobolevH1_bilipschitz_comp` on `w = ψ_k - f`
  have hψk_wg : HasWeakGradientOn V (ψs k) (gradient (ψs k)) :=
    hasWeakGradientOn_of_contDiff_compactSupport_open V hψ_diff hψ_supp
  have hdiff_wg : HasWeakGradientOn V (fun y => ψs k y - f y)
      (fun y => gradient (ψs k) y - gradient f y) := by
    refine ⟨hψk_wg.1.sub hf_wg.1, hψk_wg.2.1.sub hf_wg.2.1, fun η => ?_⟩
    have hη_mem := testFunction_memLp_restrict V η
    have hdiv_mem := testFunction_vecDiv_memLp_restrict V η
    have hl : ∫ x in (V : Set _), ⟪gradient (ψs k) x - gradient f x, η x⟫ ∂volume =
        (∫ x in (V : Set _), ⟪gradient (ψs k) x, η x⟫ ∂volume) -
        (∫ x in (V : Set _), ⟪gradient f x, η x⟫ ∂volume) := by
      simp_rw [inner_sub_left]
      exact integral_sub (memLp_integrable_inner hψk_wg.2.1 hη_mem)
        (memLp_integrable_inner hf_wg.2.1 hη_mem)
    have hr : ∫ x in (V : Set _), (ψs k x - f x) * vecDiv η x ∂volume =
        (∫ x in (V : Set _), ψs k x * vecDiv η x ∂volume) -
        (∫ x in (V : Set _), f x * vecDiv η x ∂volume) := by
      simp_rw [sub_mul]
      exact integral_sub (hψk_wg.1.integrable_mul hdiv_mem) (hf_wg.1.integrable_mul hdiv_mem)
    rw [hl, hr, hψk_wg.2.2 η, hf_wg.2.2 η]
    ring
  obtain ⟨hcomp_wg, hcomp_L2, hcomp_grad⟩ :=
    ext_sobolevH1_bilipschitz_comp (Opens.interior S.Ω) V hR.lam_pos hR.lam_le_Lam rfl
      (fun x hx y hy => transportMapExt_bilipschitz S hφ_cont hR (interior_subset hx)
        (interior_subset hy))
      hdiff_wg
  -- On `interior S.Ω`, `f (T x) = v x`
  have hfT : ∀ x ∈ interior S.Ω, f (transportMapExt S.Ω φ x) = v x := fun x hx => by
    dsimp [f, G]
    rw [hχ_one _ ⟨x, interior_subset hx, rfl⟩, one_mul,
        pulledBackSeed_comp_transportMapExt S hφ_cont hR (interior_subset hx)]
  let ψH1 : SobolevH1 S := ⟨⟨_, hu_mem⟩⟩
  have hsub_ae : ((ψH1 - vH1).val : Lp ℝ 2 S.μ) =ᵐ[volume.restrict (interior S.Ω)]
      ((fun y => ψs k y - f y) ∘ transportMapExt S.Ω φ) := by
    have h1 : ((ψH1 - vH1).val : Lp ℝ 2 S.μ) =ᵐ[S.μ]
        fun x => (ψH1.val : Lp ℝ 2 S.μ) x - (vH1.val : Lp ℝ 2 S.μ) x :=
      Lp.coeFn_sub (ψH1.val : Lp ℝ 2 S.μ) (vH1.val : Lp ℝ 2 S.μ)
    have h2 : (ψH1.val : Lp ℝ 2 S.μ) =ᵐ[S.μ] ψs k ∘ transportMapExt S.Ω φ :=
      (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).coeFn_toLp
    have h3 : (vH1.val : Lp ℝ 2 S.μ) =ᵐ[S.μ] v :=
      (contDiff_hasCompactSupport_mem_sobolevH1 S hv_diff hv_supp).choose.coeFn_toLp
    have hμ : ((ψH1 - vH1).val : Lp ℝ 2 S.μ) =ᵐ[S.μ]
        fun x => ψs k (transportMapExt S.Ω φ x) - v x := by
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; rfl
    have hvol := S.ae_μ_iff_ae_volume_Ω.mp hμ
    rw [← S.volume_restrict_interior_eq] at hvol
    filter_upwards [hvol, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
    rw [hx, Function.comp_apply, hfT x hxi]
  have hgrad_mem : MemLp (fun x => (fderiv ℝ (transportMapExt S.Ω φ) x).adjoint
      (gradient (ψs k) (transportMapExt S.Ω φ x) - gradient f (transportMapExt S.Ω φ x)))
      2 (volume.restrict S.Ω) := by
    rw [← S.volume_restrict_interior_eq]
    exact hcomp_wg.2.1
  have hwg_eq : weakGrad S (ψH1 - vH1).val = hgrad_mem.toLp := by
    refine weakGrad_unique S (ψH1 - vH1).val ?_
    refine hcomp_wg.congr_ae hsub_ae.symm ?_
    change _ =ᵐ[volume.restrict (interior S.Ω)] _
    rw [S.volume_restrict_interior_eq]
    exact hgrad_mem.coeFn_toLp.symm
  have hnorm_sub_sq : ‖ψH1 - vH1‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [SobolevH1.norm_sq, hwg_eq]
    have hL2_eq : ∫ x in S.Ω, ((ψH1 - vH1).val : Lp ℝ 2 S.μ) x ^ 2 ∂volume =
        ∫ x in interior S.Ω, (ψs k (transportMapExt S.Ω φ x) - f (transportMapExt S.Ω φ x)) ^ 2
          ∂volume := by
      rw [← S.volume_restrict_interior_eq]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with x hx
      rw [hx]; rfl
    have hgrad_eq : ‖hgrad_mem.toLp‖ ^ 2 =
        ∫ x in interior S.Ω, ‖(fderiv ℝ (transportMapExt S.Ω φ) x).adjoint
          (gradient (ψs k) (transportMapExt S.Ω φ x) -
            gradient f (transportMapExt S.Ω φ x))‖ ^ 2 ∂volume := by
      let gLp := hgrad_mem.toLp
      change ‖gLp‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ x in S.Ω, ⟪gLp x, gLp x⟫ ∂volume =
          ∫ x in S.Ω, ‖(fderiv ℝ (transportMapExt S.Ω φ) x).adjoint
            (gradient (ψs k) (transportMapExt S.Ω φ x) -
              gradient f (transportMapExt S.Ω φ x))‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_mem.coeFn_toLp] with x hx
        change ⟪(hgrad_mem.toLp : _ → _) x, (hgrad_mem.toLp : _ → _) x⟫ = _
        rw [hx, real_inner_self_eq_norm_sq]
      rw [h1, ← S.volume_restrict_interior_eq]
    rw [hL2_eq, hgrad_eq]
    have hle := add_le_add hcomp_L2 hcomp_grad
    exact hle.trans_lt ((le_abs_self _).trans_lt hk_lt)
  have hnorm_sub : ‖ψH1 - vH1‖ < ε / 2 := by
    nlinarith [norm_nonneg (ψH1 - vH1), half_pos hε]
  calc
    ‖ψH1 - u‖ = ‖(ψH1 - vH1) + (vH1 - u)‖ := by congr 1; abel
    _ ≤ ‖ψH1 - vH1‖ + ‖vH1 - u‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_sub hv_close
    _ = ε := add_halves ε

end PullbackDensity

/-! ## Section 4: Shift Invariance and Discrete Hessian Weak-$*$ Convergence -/

section DiscreteHessianWeakStar

private lemma inner_toEuclideanLin_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanLin M v⟫ =
      ∑ p : Fin d, ∑ q : Fin d, v.ofLp p * v.ofLp q * M p q := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Shifting discrete weights `w` by a constant preserves Laguerre cells. -/
lemma laguerreCell_sub_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (c : ℝ)
    (i : Fin T.n) :
    laguerreCell Ω T (fun j => w j - c) i = laguerreCell Ω T w i := by
  ext x
  simp only [laguerreCell, mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  constructor <;> intro h <;> linarith

lemma discreteBrenierPotential_sub_const {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteBrenierPotential T (fun j => w j - c) x = discreteBrenierPotential T w x - c := by
  unfold discreteBrenierPotential
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hi : ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) :=
      Finset.le_sup' (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have hi : ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + (w i - c) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + (w j - c)) :=
      Finset.le_sup' (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + (w j - c))
        (Finset.mem_univ i)
    linarith

lemma boundaryLayerEnergy_sub_const {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ) (c : ℝ)
    (v : Fin T.n → ℝ) (η : ℝ) :
    boundaryLayerEnergy S T (fun j => w j - c) v η = boundaryLayerEnergy S T w v η := by
  have hfac : ∀ i j, laguerreFacet S.Ω T (fun k => w k - c) i j = laguerreFacet S.Ω T w i j :=
    fun i j => by simp [laguerreFacet, laguerreCell_sub_const]
  have hfm : ∀ i j, facetMass S T (fun k => w k - c) i j = facetMass S T w i j :=
    fun i j => by simp [facetMass, hfac]
  have htr : ∀ i j, transmissibility S T (fun k => w k - c) i j = transmissibility S T w i j :=
    fun i j => by simp [transmissibility, hfm]
  unfold boundaryLayerEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ∃ x ∈ laguerreFacet S.Ω T w i j, Metric.infDist x (frontier S.Ω) < η <;>
    simp [hfac, htr, h]

/-- Shifting a Brenier potential `φ` by a constant preserves `IsBrenierPotential`,
`HasDistHessianLowerBound`, and `pulledBackSeed`. -/
lemma isBrenierPotential_sub_const' {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ) (c : ℝ) :
    IsBrenierPotential S Y ν (fun x => φ x - c) := by
  obtain ⟨w, ⟨hw_cont, hw_opt⟩, hφ_eq⟩ := hφ
  have hYne := nonempty_of_isProbabilityMeasure_compl_eq_zero hν
  have hcT : ∀ x, cTransform Y (fun y => w y - c) x = cTransform Y w x + c := by
    intro x
    unfold cTransform
    have hcont : ContinuousOn (fun y => quadCost x y - w y) Y :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub
        hw_cont
    obtain ⟨_, _, hmin⟩ := hY.exists_isMinOn hYne hcont
    have hbdd : BddBelow ((fun y => quadCost x y - w y) '' Y) :=
      ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
    have hbdd' : BddBelow ((fun y => quadCost x y - (w y - c)) '' Y) :=
      ⟨sInf ((fun y => quadCost x y - w y) '' Y) + c, by
        rintro _ ⟨y, hy, rfl⟩
        have hle := csInf_le hbdd ⟨y, hy, rfl⟩
        dsimp only at hle ⊢
        linarith⟩
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hle := csInf_le hbdd' ⟨y, hy, rfl⟩
      dsimp only at hle ⊢
      linarith
    · refine le_csInf (hYne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hle := csInf_le hbdd ⟨y, hy, rfl⟩
      dsimp only at hle ⊢
      linarith
  refine ⟨fun y => w y - c, ⟨hw_cont.sub continuousOn_const, fun w' hw' => ?_⟩, fun x => ?_⟩
  · have hdual_eq : kantorovichDual S Y ν (fun y => w y - c) = kantorovichDual S Y ν w := by
      unfold kantorovichDual
      have hcont_c : Continuous (cTransform Y w) := by
        have hfun : cTransform Y w =
            fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - brenierFromKantorovich Y w x := by
          ext x; unfold brenierFromKantorovich; ring
        rw [hfun]
        obtain ⟨_, hK⟩ := brenierFromKantorovich_lipschitzWith hY hYne hw_cont
        exact (continuous_const.mul (continuous_norm.pow 2)).sub hK.continuous
      have hint_c : Integrable (cTransform Y w) S.μ := by
        obtain ⟨x₀, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω
          hcont_c.norm.continuousOn
        refine Integrable.mono' (integrable_const ‖cTransform Y w x₀‖)
          hcont_c.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr S.μ_compl_Ω] with x hx
        exact hmax hx
      have hint_w : Integrable w ν := by
        obtain ⟨y₀, _, hmax⟩ := hY.exists_isMaxOn hYne hw_cont.norm
        have hae_Y : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr hν
        have hmeas : AEStronglyMeasurable w ν := by
          rw [← Measure.restrict_eq_self_of_ae_mem hae_Y]
          exact hw_cont.aestronglyMeasurable hY.measurableSet
        refine Integrable.mono' (integrable_const ‖w y₀‖) hmeas ?_
        filter_upwards [hae_Y] with y hy
        exact hmax hy
      simp_rw [hcT]
      rw [integral_add hint_c (integrable_const c),
          integral_sub hint_w (integrable_const c),
          integral_const, integral_const]
      simp only [probReal_univ, one_smul]
      ring
    rw [hdual_eq]
    exact hw_opt w' hw'
  · dsimp only
    rw [hφ_eq x, brenierFromKantorovich, brenierFromKantorovich, hcT x]
    ring

lemma integral_secondDirDeriv_eq_zero' {d : ℕ} [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d))) (χ : 𝓓(U, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, secondDirDeriv χ v x ∂volume = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => fderiv ℝ χ y v
  have hg_diff : ContDiff ℝ 1 g := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      χ.contDiff.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd).of_le (by simp)
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
      by_contra hnot
      exact hx (by simp [g, fderiv_eq_zero_of_notMem_tsupport hnot])
  have hvec : ∀ x, vecDiv (fun y => g y • v) x = secondDirDeriv χ v x := fun x => by
    have h1 := vecDiv_smul hg_diff (contDiff_const (c := v)) x
    have h0 : vecDiv (fun _ : EuclideanSpace ℝ (Fin d) => v) x = 0 := by
      simp [vecDiv, fderiv_const_apply]
    rw [h1, h0, mul_zero, add_zero, inner_gradient_left]
    rfl
  simp_rw [← hvec]
  exact integral_vecDiv_eq_zero_of_hasCompactSupport (hg_diff.smul contDiff_const)
    hg_supp.smul_right

lemma hasDistHessianLowerBound_sub_const {d : ℕ} [NeZero d] (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {lam : ℝ} (hlow : HasDistHessianLowerBound S.Ω φ lam) (c : ℝ) :
    HasDistHessianLowerBound S.Ω (fun x => φ x - c) lam := by
  intro χ hχ v
  have h2_cont : Continuous (secondDirDeriv χ v) := by
    have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (χ.contDiff.fderiv_right (by simp))
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (h1.continuous_fderiv (by simp)))
  have h2_supp : HasCompactSupport (secondDirDeriv χ v) :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
      by_contra hnot
      have hev : (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        simp [fderiv_eq_zero_of_notMem_tsupport hy]
      exact hx (by simp [secondDirDeriv, hev.fderiv_eq])
  have hint1 : Integrable (fun x => φ x * secondDirDeriv χ v x) volume :=
    (hφ_cont.mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
  have hint2 : Integrable (fun x => c * secondDirDeriv χ v x) volume :=
    (continuous_const.mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
  have heq : ∫ x, (φ x - c) * secondDirDeriv χ v x ∂volume =
      ∫ x, φ x * secondDirDeriv χ v x ∂volume := by
    simp_rw [sub_mul]
    rw [integral_sub hint1 hint2, integral_const_mul, integral_secondDirDeriv_eq_zero', mul_zero,
      sub_zero]
  rw [heq]
  exact hlow χ hχ v

lemma pulledBackSeed_sub_const {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    pulledBackSeed S.Ω (fun x => φ x - c) z = pulledBackSeed S.Ω φ z := by
  have hconj : Analysis.legendreConj S.Ω (fun x => φ x - c) =
      fun p => Analysis.legendreConj S.Ω φ p + c := by
    ext p
    unfold Analysis.legendreConj
    have hcont : ContinuousOn (fun x => ⟪x, p⟫ - φ x) S.Ω :=
      (continuous_id.inner continuous_const).continuousOn.sub hφ_cont
    obtain ⟨_, _, hmax⟩ := S.isCompact_Ω.exists_isMaxOn S.nonempty_Ω hcont
    have hbdd : BddAbove ((fun x => ⟪x, p⟫ - φ x) '' S.Ω) :=
      ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
    have hbdd' : BddAbove ((fun x => ⟪x, p⟫ - (φ x - c)) '' S.Ω) :=
      ⟨sSup ((fun x => ⟪x, p⟫ - φ x) '' S.Ω) + c, by
        rintro _ ⟨x, hx, rfl⟩
        have hle := le_csSup hbdd ⟨x, hx, rfl⟩
        dsimp only at hle ⊢
        linarith⟩
    apply le_antisymm
    · refine csSup_le (S.nonempty_Ω.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle := le_csSup hbdd ⟨x, hx, rfl⟩
      dsimp only at hle ⊢
      linarith
    · rw [← le_sub_iff_add_le]
      refine csSup_le (S.nonempty_Ω.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle := le_csSup hbdd' ⟨x, hx, rfl⟩
      dsimp only at hle ⊢
      linarith
  unfold pulledBackSeed
  rw [hconj]
  simp [gradient, fderiv_add_const]

/-- Existence of a smooth cutoff `χ ∈ 𝓓(U, ℝ)` with `0 ≤ χ ≤ 1` and `χ = 1` on compact `K ⊆ U`. -/
lemma exists_smooth_cutoff_on_compact {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ (U : Set _)) :
    ∃ χ : 𝓓(U, ℝ), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ (U : Set _) := by
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp U.isOpen x (hKU hx)
    refine ⟨ρ / 3, by positivity, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball]
    have hle : dist y x ≤ 2 * (ρ / 3) := Metric.mem_closedBall.mp hy
    linarith
  choose r hr_pos hr_sub using fun x : K => hball x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hcov
  let b : K → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun x =>
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let f : K → EuclideanSpace ℝ (Fin d) → ℝ := fun x y => b x (y - x.1)
  have hf_diff : ∀ x : K, ContDiff ℝ ∞ (f x) := fun x =>
    (b x).contDiff.comp (contDiff_id.sub contDiff_const)
  have hf_bounds : ∀ x : K, ∀ y, 0 ≤ f x y ∧ f x y ≤ 1 := fun x y =>
    ⟨(b x).nonneg, (b x).le_one⟩
  have hf_one : ∀ x : K, ∀ y ∈ Metric.ball x.1 (r x), f x y = 1 := fun x y hy => by
    refine (b x).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le
  have hf_zero : ∀ x : K, ∀ y, y ∉ Metric.closedBall x.1 (2 * r x) → f x y = 0 := fun x y hy => by
    refine (b x).zero_of_le_dist ?_
    rw [dist_zero_right, ← dist_eq_norm]
    exact le_of_not_ge (fun hle => hy (Metric.mem_closedBall.mpr hle))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => 1 - ∏ x ∈ s, (1 - f x y)
  have hg_diff : ContDiff ℝ ∞ g := by
    have hprod_diff : ∀ t : Finset K, ContDiff ℝ ∞ (fun y => ∏ x ∈ t, (1 - f x y)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)))
      | @insert a t' ha ih =>
        have heq : (fun y => ∏ x ∈ insert a t', (1 - f x y)) =
            fun y => (1 - f a y) * ∏ x ∈ t', (1 - f x y) := by
          ext y; exact Finset.prod_insert ha
        rw [heq]
        exact (contDiff_const.sub (hf_diff a)).mul ih
    exact contDiff_const.sub (hprod_diff s)
  have hprod_bounds : ∀ y, 0 ≤ ∏ x ∈ s, (1 - f x y) ∧ ∏ x ∈ s, (1 - f x y) ≤ 1 := fun y =>
    ⟨Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hf_bounds x y).2,
     Finset.prod_le_one₀ (fun x _ => sub_nonneg.mpr (hf_bounds x y).2)
       (fun x _ => sub_le_self 1 (hf_bounds x y).1)⟩
  have hg_supp_sub : tsupport g ⊆ ⋃ x ∈ s, Metric.closedBall x.1 (2 * r x) := by
    have hclosed : IsClosed (⋃ x ∈ s, Metric.closedBall x.1 (2 * r x)) :=
      isClosed_biUnion_finset fun x _ => Metric.isClosed_closedBall
    refine closure_minimal (fun y hy => ?_) hclosed
    by_contra hnot
    apply hy
    have hprod1 : ∏ x ∈ s, (1 - f x y) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hxnot : y ∉ Metric.closedBall x.1 (2 * r x) := fun hmem =>
        hnot (mem_biUnion hx hmem)
      rw [hf_zero x y hxnot, sub_zero]
    simp [g, hprod1]
  have hcomp_union : IsCompact (⋃ x ∈ s, Metric.closedBall x.1 (2 * r x)) :=
    s.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hg_comp : HasCompactSupport g :=
    hcomp_union.of_isClosed_subset (isClosed_tsupport g) hg_supp_sub
  have hg_U : tsupport g ⊆ (U : Set _) :=
    hg_supp_sub.trans (iUnion₂_subset fun x _ => hr_sub x)
  refine ⟨⟨g, hg_diff, hg_comp, hg_U⟩, fun y => ⟨sub_nonneg.mpr (hprod_bounds y).2,
    sub_le_self 1 (hprod_bounds y).1⟩, fun y hy => ?_⟩
  have hy_cov := hs hy
  simp only [mem_iUnion] at hy_cov
  obtain ⟨x, hx, hyb⟩ := hy_cov
  have hprod0 : ∏ z ∈ s, (1 - f z y) = 0 :=
    Finset.prod_eq_zero hx (by rw [hf_one x y hyb, sub_self])
  change 1 - ∏ z ∈ s, (1 - f z y) = 1
  rw [hprod0, sub_zero]

/-- Facet-supported directional Hessian measure of `φ_N` along direction `v`:
`ν_{N, v} = (1/2) ∑_{i ≠ j} ‖z^j - z^i‖ ⟪v, n^{ij}⟫² μHE[d-1]|_{F^{ij}}`. -/
private noncomputable def discreteHessDirMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y) (w : Fin T.n → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 / 2 : ℝ) •
    ∑ i : Fin T.n, ∑ j : Fin T.n,
      ENNReal.ofReal (if i = j then 0 else ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2) •
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (laguerreFacet S.Ω T w i j)

private lemma isFiniteMeasure_discreteHessDirMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (discreteHessDirMeasure S T w v) := by
  constructor
  unfold discreteHessDirMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hsum_apply : ∀ (s : Finset (Fin T.n)) (μ : Fin T.n → Measure (EuclideanSpace ℝ (Fin d)))
      (A : Set (EuclideanSpace ℝ (Fin d))), (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
    intro s μ A
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [hsum_apply]
  refine ENNReal.sum_lt_top.mpr fun j _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  by_cases hij : i = j
  · subst hij; simp
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact (measure_mono (laguerreFacet_subset_frontier_laguerreCell T w hij)).trans_lt
      (ext_gauss_green_convex (isCompact_laguerreCell S T w i)
        (convex_laguerreCell S.convex_Ω T w i) (laguerreCell_interior_nonempty S T hw i)).1

private lemma integral_discreteHessDirMeasure {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    (v : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂discreteHessDirMeasure S T w v =
      (1 / 2 : ℝ) * ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, g x
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hint_fac : ∀ i j : Fin T.n,
      Integrable g (ENNReal.ofReal
        (if i = j then 0 else ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2) •
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (laguerreFacet S.Ω T w i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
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
      refine (Integrable.mono' (integrable_const (max C 0)) hg.aestronglyMeasurable ?_).smul_measure
        ENNReal.ofReal_ne_top
      filter_upwards [ae_restrict_mem hcomp.isClosed.measurableSet] with x hx
      exact (hC x hx).trans (le_max_left C 0)
  unfold discreteHessDirMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_finsetSum_measure
        (fun i _ => integrable_finsetSum_measure.mpr fun j _ => hint_fac i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint_fac i j),
      ← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [hij, ↓reduceIte]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro j _ hnot
    have hji : j = i := by
      by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    subst hji; simp

/-- **Facet formula (`eq:discrete-hessian`, `setting.tex:205`)** for `D²_{vv} φ_N` against
`χ ∈ 𝓓(int Ω, ℝ)`: `∫ χ dν_{N, v} = ∫ φ_N ∂_{vv} χ dx`. -/
private lemma integral_discreteHessDirMeasure_eq_dist {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    {w : Fin T.n → ℝ} (hw : IsDiscreteKantorovichPotential S T w)
    (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior S.Ω, ℝ)) :
    ∫ x, χ x ∂discreteHessDirMeasure S T w v =
      ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume := by
  let μH : Measure (EuclideanSpace ℝ (Fin d)) := μHE[d - 1]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => fderiv ℝ χ y v
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff.of_le (by simp)
  have hg_diff : ContDiff ℝ 1 g := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      χ.contDiff.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd).of_le (by simp)
  have hχ_fr : ∀ x ∈ frontier S.Ω, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => hx.2 (χ.tsupport_subset hmem)
  have hg_fr : ∀ x ∈ frontier S.Ω, g x = 0 := fun x hx => by
    have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun hmem => hx.2 (χ.tsupport_subset hmem)
    simp [g, fderiv_eq_zero_of_notMem_tsupport hnot]
  -- Step 1: First Gauss--Green on each `L^i` for `F_i(x) = (a_i(x) * g(x)) • v`
  let a : Fin T.n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i
  have ha_diff : ∀ i, ContDiff ℝ 1 (a i) := fun i =>
    ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const).add contDiff_const
  have hstep1_cell : ∀ i : Fin T.n,
      (⟪T.z i, v⟫ * ∫ x in laguerreCell S.Ω T w i, g x ∂volume) +
      (∫ x in laguerreCell S.Ω T w i,
        discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume) =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in laguerreFacet S.Ω T w i j, a i x * g x * ⟪v, facetNormal T i j⟫ ∂μH := by
    intro i
    let Fi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (a i x * g x) • v
    have hFi_diff : ContDiff ℝ 1 Fi := ((ha_diff i).mul hg_diff).smul contDiff_const
    have hFi_div : ∀ x, vecDiv Fi x = ⟪T.z i, v⟫ * g x + a i x * secondDirDeriv χ v x := by
      intro x
      have h1 := vecDiv_smul ((ha_diff i).mul hg_diff) (contDiff_const (c := v)) x
      have h0 : vecDiv (fun _ : EuclideanSpace ℝ (Fin d) => v) x = 0 := by
        simp [vecDiv, fderiv_const_apply]
      rw [h1, h0, mul_zero, add_zero, inner_gradient_left]
      have hfa : HasFDerivAt (a i) (InnerProductSpace.toDual ℝ _ (T.z i)) x := by
        have hlin : (fun y : EuclideanSpace ℝ (Fin d) => ⟪y, T.z i⟫) =
            fun y => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T.z i) y := by
          ext y; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        have h1' : HasFDerivAt (fun y => ⟪y, T.z i⟫) (InnerProductSpace.toDual ℝ _ (T.z i)) x := by
          rw [hlin]; exact (InnerProductSpace.toDual ℝ _ (T.z i)).hasFDerivAt
        simpa [a] using (h1'.sub_const ((1 / 2 : ℝ) * ‖T.z i‖ ^ 2)).add_const (w i)
      have hfg : HasFDerivAt g (fderiv ℝ g x) x :=
        (hg_diff.differentiable one_ne_zero x).hasFDerivAt
      have hmul_fd : fderiv ℝ (fun y => a i y * g y) x =
          a i x • fderiv ℝ g x + g x • InnerProductSpace.toDual ℝ _ (T.z i) :=
        (hfa.fun_mul hfg).fderiv
      rw [hmul_fd]
      simp only [add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply]
      change a i x * secondDirDeriv χ v x + g x * ⟪T.z i, v⟫ = _
      ring
    have hLi_comp := isCompact_laguerreCell S T w i
    have hLi_conv := convex_laguerreCell S.convex_Ω T w i
    have hLi_int := laguerreCell_interior_nonempty S T hw i
    have hgg_i := (ext_gauss_green_convex hLi_comp hLi_conv hLi_int).2.2
      (outwardUnitNormal (laguerreCell S.Ω T w i))
      (ae_isOutwardUnitNormal_outwardUnitNormal hLi_comp hLi_conv hLi_int)
    have hdiv_eq := hgg_i.2 Fi hFi_diff
    rw [integral_frontier_laguerreCell_eq S T hw i hFi_diff.continuous] at hdiv_eq
    have hbd0 : ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
        ⟪Fi x, outwardUnitNormal S.Ω x⟫ ∂μH = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [Fi, hg_fr x hx.2]
    rw [hbd0, zero_add] at hdiv_eq
    have h2_cont : Continuous (secondDirDeriv χ v) := by
      have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (χ.contDiff.fderiv_right (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (h1.continuous_fderiv (by simp))
    have hint1 : IntegrableOn (fun x => ⟪T.z i, v⟫ * g x) (laguerreCell S.Ω T w i) volume :=
      (continuous_const.mul hg_diff.continuous).continuousOn.integrableOn_compact hLi_comp
    have hint2 : IntegrableOn (fun x => a i x * secondDirDeriv χ v x)
        (laguerreCell S.Ω T w i) volume :=
      ((ha_diff i).continuous.mul h2_cont).continuousOn.integrableOn_compact hLi_comp
    have hlhs : ∫ x in laguerreCell S.Ω T w i, vecDiv Fi x ∂volume =
        (⟪T.z i, v⟫ * ∫ x in laguerreCell S.Ω T w i, g x ∂volume) +
        ∫ x in laguerreCell S.Ω T w i, discreteBrenierPotential T w x * secondDirDeriv χ v x
          ∂volume := by
      calc
        _ = ∫ x in laguerreCell S.Ω T w i, (⟪T.z i, v⟫ * g x + a i x * secondDirDeriv χ v x)
              ∂volume :=
          setIntegral_congr_ae (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (ae_of_all _ fun x _ => hFi_div x)
        _ = (∫ x in laguerreCell S.Ω T w i, ⟪T.z i, v⟫ * g x ∂volume) +
            (∫ x in laguerreCell S.Ω T w i, a i x * secondDirDeriv χ v x ∂volume) :=
          integral_add hint1 hint2
        _ = _ := by
          rw [integral_const_mul]
          congr 1
          refine setIntegral_congr_ae
            (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
            (ae_of_all _ fun x hx => ?_)
          rw [discreteBrenierPotential_eq_on_laguerreCell T w hx]
    rw [← hlhs, hdiv_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine setIntegral_congr_ae
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j).measurableSet)
      (ae_of_all _ fun x _ => by simp [Fi, real_inner_smul_left])
  -- The double facet sum from Step 1 cancels by antisymmetry (`a i = a j` on `F^{ij}`)
  have hcancel : (∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      ∫ x in laguerreFacet S.Ω T w i j, a i x * g x * ⟪v, facetNormal T i j⟫ ∂μH) = 0 := by
    set S₁ := ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
      ∫ x in laguerreFacet S.Ω T w i j, a i x * g x * ⟪v, facetNormal T i j⟫ ∂μH
    have hrewrite : S₁ = ∑ i : Fin T.n, ∑ j : Fin T.n,
        if j = i then 0
        else ∫ x in laguerreFacet S.Ω T w i j, a i x * g x * ⟪v, facetNormal T i j⟫ ∂μH := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · intro j _ hnot
        have hji : j = i := by
          by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        simp [hji]
    have hneg : S₁ = -S₁ := by
      conv_lhs => rw [hrewrite, Finset.sum_comm]
      rw [hrewrite, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        have hfac : laguerreFacet S.Ω T w j i = laguerreFacet S.Ω T w i j := Set.inter_comm _ _
        have hnf : facetNormal T j i = -facetNormal T i j := by
          unfold facetNormal
          rw [norm_sub_rev, ← neg_sub (T.z j) (T.z i), smul_neg]
        rw [hfac, hnf, ← integral_neg]
        refine setIntegral_congr_ae
          ((isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet.inter
            (isClosed_laguerreCell S.isCompact_Ω.isClosed T w j).measurableSet)
          (ae_of_all _ fun x hx => ?_)
        have hai : a i x = discreteBrenierPotential T w x :=
          (discreteBrenierPotential_eq_on_laguerreCell T w hx.1).symm
        have haj : a j x = discreteBrenierPotential T w x :=
          (discreteBrenierPotential_eq_on_laguerreCell T w hx.2).symm
        rw [hai, haj, inner_neg_right]; ring
    linarith
  -- Step 2: Second Gauss--Green on each `L^i` for `G_i(x) = χ(x) • v`
  have hstep2_cell : ∀ i : Fin T.n,
      ∫ x in laguerreCell S.Ω T w i, g x ∂volume =
      ∑ j ∈ Finset.univ.erase i,
        ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
    intro i
    let Gi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => χ x • v
    have hGi_diff : ContDiff ℝ 1 Gi := hχ1.smul contDiff_const
    have hGi_div : ∀ x, vecDiv Gi x = g x := fun x => by
      have h1 := vecDiv_smul hχ1 (contDiff_const (c := v)) x
      have h0 : vecDiv (fun _ : EuclideanSpace ℝ (Fin d) => v) x = 0 := by
        simp [vecDiv, fderiv_const_apply]
      rw [h1, h0, mul_zero, add_zero, inner_gradient_left]
    have hLi_comp := isCompact_laguerreCell S T w i
    have hLi_conv := convex_laguerreCell S.convex_Ω T w i
    have hLi_int := laguerreCell_interior_nonempty S T hw i
    have hgg_i := (ext_gauss_green_convex hLi_comp hLi_conv hLi_int).2.2
      (outwardUnitNormal (laguerreCell S.Ω T w i))
      (ae_isOutwardUnitNormal_outwardUnitNormal hLi_comp hLi_conv hLi_int)
    have hdiv_eq := hgg_i.2 Gi hGi_diff
    rw [integral_frontier_laguerreCell_eq S T hw i hGi_diff.continuous] at hdiv_eq
    have hbd0 : ∫ x in laguerreCell S.Ω T w i ∩ frontier S.Ω,
        ⟪Gi x, outwardUnitNormal S.Ω x⟫ ∂μH = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [Gi, hχ_fr x hx.2]
    rw [hbd0, zero_add] at hdiv_eq
    have hlhs : ∫ x in laguerreCell S.Ω T w i, vecDiv Gi x ∂volume =
        ∫ x in laguerreCell S.Ω T w i, g x ∂volume :=
      setIntegral_congr_ae (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        (ae_of_all _ fun x _ => hGi_div x)
    rw [← hlhs, hdiv_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (fun x => ⟪Gi x, facetNormal T i j⟫) =
        fun x => ⟪v, facetNormal T i j⟫ * χ x := by
      ext x; simp [Gi, real_inner_smul_left, mul_comm]
    rw [hpull, integral_const_mul]
  -- Combine Step 1 and Step 2 and split `∫ φ_N ∂_{vv} χ` across cells
  have hsum_cells :
      ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
      ∑ i : Fin T.n, ∫ x in laguerreCell S.Ω T w i,
        discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume := by
    have hsupp_Ω : ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
        ∫ x in S.Ω, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
        fun hmem => hx (interior_subset (χ.tsupport_subset hmem))
      have hev : (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        simp [fderiv_eq_zero_of_notMem_tsupport hy]
      simp [secondDirDeriv, hev.fderiv_eq]
    have h2_cont : Continuous (secondDirDeriv χ v) := by
      have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (χ.contDiff.fderiv_right (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (h1.continuous_fderiv (by simp))
    have hint_Ω : IntegrableOn (fun x => discreteBrenierPotential T w x * secondDirDeriv χ v x)
        S.Ω volume :=
      ((continuous_discreteBrenierPotential T w).mul h2_cont).continuousOn.integrableOn_compact
        S.isCompact_Ω
    rw [hsupp_Ω]
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin T.n)), laguerreCell S.Ω T w i) = S.Ω := by
      simpa using iUnion_laguerreCell S.Ω T w
    have hsplit : ∀ (s : Finset (Fin T.n)),
        ∫ x in ⋃ i ∈ s, laguerreCell S.Ω T w i,
          discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
        ∑ i ∈ s, ∫ x in laguerreCell S.Ω T w i,
          discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hmt : MeasurableSet (⋃ i ∈ t, laguerreCell S.Ω T w i) :=
          Finset.measurableSet_biUnion t fun i _ =>
            (isClosed_laguerreCell S.isCompact_Ω.isClosed T w i).measurableSet
        have hdisj : AEDisjoint volume (laguerreCell S.Ω T w a)
            (⋃ i ∈ t, laguerreCell S.Ω T w i) := by
          change volume (laguerreCell S.Ω T w a ∩ ⋃ i ∈ t, laguerreCell S.Ω T w i) = 0
          rw [Set.inter_iUnion₂]
          refine (measure_biUnion_null_iff t.countable_toSet).mpr fun j hj => ?_
          exact measure_mono_null (laguerreFacet_subset_hyperplane S.Ω T w a j)
            (volume_laguerreHyperplane_eq_zero T w (fun h => ha (h ▸ hj)))
        have hfa : IntegrableOn (fun x => discreteBrenierPotential T w x * secondDirDeriv χ v x)
            (laguerreCell S.Ω T w a) volume := hint_Ω.mono_set (fun _ hx => hx.1)
        have hft : IntegrableOn (fun x => discreteBrenierPotential T w x * secondDirDeriv χ v x)
            (⋃ i ∈ t, laguerreCell S.Ω T w i) volume :=
          hint_Ω.mono_set (iUnion₂_subset fun _ _ _ hx => hx.1)
        rw [setIntegral_union₀ hdisj hmt.nullMeasurableSet hfa hft, ih]
    have hsplit_all := hsplit Finset.univ
    rw [hunion] at hsplit_all
    exact hsplit_all
  have hsum1 : (∑ i : Fin T.n, ⟪T.z i, v⟫ * ∫ x in laguerreCell S.Ω T w i, g x ∂volume) +
      (∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume) = 0 := by
    rw [hsum_cells, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
            ∫ x in laguerreFacet S.Ω T w i j, a i x * g x * ⟪v, facetNormal T i j⟫ ∂μH :=
        Finset.sum_congr rfl fun i _ => hstep1_cell i
      _ = 0 := hcancel
  have hrhs_eq : ∫ x, discreteBrenierPotential T w x * secondDirDeriv χ v x ∂volume =
      - ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ⟪T.z i, v⟫ * ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
    have h2 : ∑ i : Fin T.n, ⟪T.z i, v⟫ * ∫ x in laguerreCell S.Ω T w i, g x ∂volume =
        ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
          ⟪T.z i, v⟫ * ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hstep2_cell i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hrhs_eq, integral_discreteHessDirMeasure S T hw v χ.contDiff.continuous]
  -- Symmetrize `(i, j)` ↔ `(j, i)`
  set P₁ := ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
    ⟪T.z i, v⟫ * ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH
  set P₂ := ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
    (-⟪T.z j, v⟫) * ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH
  have hP12 : P₁ = P₂ := by
    have h1 : P₁ = ∑ i : Fin T.n, ∑ j : Fin T.n,
        if j = i then 0
        else ⟪T.z i, v⟫ * ⟪v, facetNormal T i j⟫ * ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · intro j _ hnot
        have hji : j = i := by
          by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        simp [hji]
    have h2 : P₂ = ∑ i : Fin T.n, ∑ j : Fin T.n,
        if j = i then 0
        else (-⟪T.z j, v⟫) * ⟪v, facetNormal T i j⟫ *
          ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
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
      rw [hfac, hnf, inner_neg_right]; ring
  have hPadd : -(P₁ + P₂) =
      ∑ i : Fin T.n, ∑ j ∈ Finset.univ.erase i,
        ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 *
          ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hdz : 0 < ‖T.z j - T.z i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (T.z_inj h.symm))
    have hzn : ⟪T.z j - T.z i, v⟫ = ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ := by
      unfold facetNormal
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hdz.ne', one_mul, real_inner_comm]
    have hsub : ⟪T.z j - T.z i, v⟫ = ⟪T.z j, v⟫ - ⟪T.z i, v⟫ := inner_sub_left _ _ _
    linarith [show ‖T.z j - T.z i‖ * ⟪v, facetNormal T i j⟫ ^ 2 *
        ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH =
      (⟪T.z j, v⟫ - ⟪T.z i, v⟫) * ⟪v, facetNormal T i j⟫ *
        ∫ x in laguerreFacet S.Ω T w i j, χ x ∂μH by rw [← hsub, hzn]; ring]
  linarith

/-- Weak-$*$ convergence of directional discrete Hessian measures `ν_{k, v}` against any
continuous function `g` with compact support in `interior S.Ω`, under `(R)`. -/
private lemma tendsto_discreteHessDirMeasure_cc {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (v : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ interior S.Ω) :
    Tendsto (fun k => ∫ x, g x ∂discreteHessDirMeasure S (T k) (w k) v) atTop
      (𝓝 (∫ x in interior S.Ω,
        g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)) := by
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hreg := ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR
  -- Normalize `φ` and `w k` at `x₀ ∈ interior S.Ω` for uniform convergence `φ_k' → φ'`
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x - φ x₀
  let w' : ∀ k, Fin (T k).n → ℝ := fun k i => w k i - discreteBrenierPotential (T k) (w k) x₀
  have hw'_bal : ∀ k, IsDiscreteKantorovichPotential S (T k) (w' k) := fun k i => by
    dsimp [w']; rw [laguerreCell_sub_const]; exact hw k i
  have hφ'_br : IsBrenierPotential S Y ν φ' :=
    isBrenierPotential_sub_const' S hY hν hφ (φ x₀)
  have hunif := tendstoUniformlyOn_discreteBrenierPotential S hY T w' hw'_bal hν hH2 hφ'_br hx₀
    (by simp [φ']) (fun k => by simp [w', discreteBrenierPotential_sub_const])
  -- Note `discreteHessDirMeasure S (T k) (w' k) v = discreteHessDirMeasure S (T k) (w k) v`
  have hmeas_eq : ∀ k, discreteHessDirMeasure S (T k) (w' k) v =
      discreteHessDirMeasure S (T k) (w k) v := fun k => by
    unfold discreteHessDirMeasure
    congr 2; ext i; congr 1; ext j
    simp [laguerreFacet, w', laguerreCell_sub_const]
  -- Step 1: Convergence on smooth `χ ∈ 𝓓(int Ω, ℝ)`
  have hsmooth : ∀ χ : 𝓓(Opens.interior S.Ω, ℝ),
      Tendsto (fun k => ∫ x, χ x ∂discreteHessDirMeasure S (T k) (w k) v) atTop
        (𝓝 (∫ x in interior S.Ω,
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)) := by
    intro χ
    have h2_cont : Continuous (secondDirDeriv χ v) := by
      have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (χ.contDiff.fderiv_right (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (h1.continuous_fderiv (by simp))
    have h2_int : IntegrableOn (fun x => |secondDirDeriv χ v x|) S.Ω volume :=
      h2_cont.abs.continuousOn.integrableOn_compact S.isCompact_Ω
    have h2_supp_Ω : ∀ x, x ∉ S.Ω → secondDirDeriv χ v x = 0 := fun x hx => by
      have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
        fun hmem => hx (interior_subset (χ.tsupport_subset hmem))
      have hev : (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        simp [fderiv_eq_zero_of_notMem_tsupport hy]
      simp [secondDirDeriv, hev.fderiv_eq]
    have hlim_eq : ∫ x in interior S.Ω,
        χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume =
        ∫ x, φ' x * secondDirDeriv χ v x ∂volume := by
      rw [← hreg.2.2.2 v χ]
      have h2_supp : HasCompactSupport (secondDirDeriv χ v) :=
        HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx => by
          by_contra hnot
          have hev : (fun y => fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) y v) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            simp [fderiv_eq_zero_of_notMem_tsupport hy]
          exact hx (by simp [secondDirDeriv, hev.fderiv_eq])
      have hint1 : Integrable (fun x => φ x * secondDirDeriv χ v x) volume :=
        ((hφ.continuous hY hν).mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
      have hint2 : Integrable (fun x => φ x₀ * secondDirDeriv χ v x) volume :=
        (continuous_const.mul h2_cont).integrable_of_hasCompactSupport h2_supp.mul_left
      dsimp [φ']
      simp_rw [sub_mul]
      rw [integral_sub hint1 hint2, integral_const_mul, integral_secondDirDeriv_eq_zero', mul_zero,
        sub_zero]
    rw [hlim_eq, Metric.tendsto_atTop]
    intro ε hε
    set M2 : ℝ := (∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume) + 1
    have hM2_pos : 0 < M2 := by
      have : 0 ≤ ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume :=
        setIntegral_nonneg S.measurableSet_Ω fun _ _ => abs_nonneg _
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / M2) (div_pos hε hM2_pos))
    refine ⟨N, fun k hk => ?_⟩
    rw [← hmeas_eq k, integral_discreteHessDirMeasure_eq_dist S (T k) (hw'_bal k) v χ,
        Real.dist_eq]
    have hset_eq : ∫ x, discreteBrenierPotential (T k) (w' k) x * secondDirDeriv χ v x ∂volume -
        ∫ x, φ' x * secondDirDeriv χ v x ∂volume =
        ∫ x in S.Ω, (discreteBrenierPotential (T k) (w' k) x - φ' x) * secondDirDeriv χ v x
          ∂volume := by
      have h1 : ∫ x, discreteBrenierPotential (T k) (w' k) x * secondDirDeriv χ v x ∂volume =
          ∫ x in S.Ω, discreteBrenierPotential (T k) (w' k) x * secondDirDeriv χ v x ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [h2_supp_Ω x hx, mul_zero]).symm
      have h2 : ∫ x, φ' x * secondDirDeriv χ v x ∂volume =
          ∫ x in S.Ω, φ' x * secondDirDeriv χ v x ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [h2_supp_Ω x hx, mul_zero]).symm
      have h1i : IntegrableOn (fun x => discreteBrenierPotential (T k) (w' k) x *
          secondDirDeriv χ v x) S.Ω volume :=
        ((continuous_discreteBrenierPotential (T k) (w' k)).mul
          h2_cont).continuousOn.integrableOn_compact S.isCompact_Ω
      have h2i : IntegrableOn (fun x => φ' x * secondDirDeriv χ v x) S.Ω volume :=
        (((hφ.continuous hY hν).sub continuous_const).mul
          h2_cont).continuousOn.integrableOn_compact S.isCompact_Ω
      rw [h1, h2, ← integral_sub h1i h2i]
      refine setIntegral_congr_ae S.measurableSet_Ω (ae_of_all _ fun x _ => by ring)
    rw [hset_eq]
    have hbd : |∫ x in S.Ω, (discreteBrenierPotential (T k) (w' k) x - φ' x) *
        secondDirDeriv χ v x ∂volume| ≤
        (ε / M2) * ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume := by
      calc
        |∫ x in S.Ω, _|
          ≤ ∫ x in S.Ω, |(discreteBrenierPotential (T k) (w' k) x - φ' x) *
              secondDirDeriv χ v x| ∂volume :=
            by simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (f := fun x => (discreteBrenierPotential (T k) (w' k) x - φ' x) *
                  secondDirDeriv χ v x)
        _ ≤ ∫ x in S.Ω, (ε / M2) * |secondDirDeriv χ v x| ∂volume := by
            have hdiff_int : IntegrableOn
                (fun x => |(discreteBrenierPotential (T k) (w' k) x - φ' x) *
                  secondDirDeriv χ v x|) S.Ω volume :=
              (((continuous_discreteBrenierPotential (T k) (w' k)).sub
                ((hφ.continuous hY hν).sub continuous_const)).mul
                h2_cont).abs.continuousOn.integrableOn_compact S.isCompact_Ω
            refine setIntegral_mono_on hdiff_int
              (h2_int.const_mul (ε / M2)) S.measurableSet_Ω fun x hx => ?_
            rw [abs_mul]
            have hlt := hN k hk x hx
            rw [Real.dist_eq, abs_sub_comm] at hlt
            exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        _ = (ε / M2) * ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume := integral_const_mul _ _
    have hlt2 : (ε / M2) * ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume < ε := by
      have hle : ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume < M2 := by dsimp [M2]; linarith
      calc
        (ε / M2) * ∫ x in S.Ω, |secondDirDeriv χ v x| ∂volume
          < (ε / M2) * M2 := mul_lt_mul_of_pos_left hle (div_pos hε hM2_pos)
        _ = ε := div_mul_cancel₀ ε hM2_pos.ne'
    exact hbd.trans_lt hlt2
  -- Step 2: Uniform mass bound on `K = tsupport g` using a smooth cutoff `χ_K ∈ 𝓓(int Ω, ℝ)`
  obtain ⟨χK, hχK_bd, hχK_one⟩ :=
    exists_smooth_cutoff_on_compact (U := Opens.interior S.Ω) hg_supp hg_sub
  set L_K : ℝ := ∫ x in interior S.Ω,
    χK x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp (hsmooth χK) 1 zero_lt_one
  set M_K : ℝ := |L_K| + 1
  have hmass_ev : ∀ k ≥ K0,
      ∫ x, χK x ∂discreteHessDirMeasure S (T k) (w k) v ≤ M_K := fun k hk => by
    have hlt := hK0 k hk
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2, le_abs_self L_K]
  -- Step 3: Approximate `g` uniformly by `h * χK ∈ 𝓓(int Ω, ℝ)`
  have hH_le : ∀ᵐ x ∂volume.restrict (interior S.Ω),
      0 ≤ ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∧
      ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ≤ Lam * ‖v‖ ^ 2 := by
    filter_upwards [hreg.2.2.1] with x hHx
    have htoEuc : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
        ⟪u, Matrix.toEuclideanLin A u⟫ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := fun A u => by
      simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hv_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by simp [sq]
    have hlo_nn := hHx.2.1.dotProduct_mulVec_nonneg v.ofLp
    have hhi_nn := hHx.2.2.dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_sq] at hlo_nn hhi_nn
    rw [htoEuc]
    exact ⟨by nlinarith [hR.lam_pos, sq_nonneg ‖v‖], by linarith⟩
  have hL_K_nn : 0 ≤ L_K := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hH_le] with x hHx
    exact mul_nonneg (hχK_bd x).1 hHx.1
  have hM_K_pos : 0 < M_K := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ_app : ℝ := ε / (2 * (M_K + L_K + 1))
  have hδ_app : 0 < δ_app := by positivity
  have hunif_g : UniformContinuousOn g (Metric.cthickening 1 (tsupport χK)) :=
    χK.hasCompactSupport.cthickening.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ', hδ', hgδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif_g (δ_app / 2) (half_pos hδ_app)
  obtain ⟨h, hh_diff, hh_bd⟩ := hg_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos hδ')
  have hh_close : ∀ x ∈ tsupport χK, |h x - g x| < δ_app := fun x hx => by
    have hlt := hh_bd x (δ_app / 2) fun y hy => by
      rw [Metric.mem_ball, lt_min_iff] at hy
      exact (hgδ' y (Metric.mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) x
        (Metric.self_subset_cthickening _ hx) hy.2).le
    rw [Real.dist_eq] at hlt
    linarith
  let χg : 𝓓(Opens.interior S.Ω, ℝ) :=
    { toFun := fun x => h x * χK x
      contDiff' := hh_diff.mul χK.contDiff
      hasCompactSupport' := χK.hasCompactSupport.mul_left
      tsupport_subset' := tsupport_mul_subset_right.trans χK.tsupport_subset }
  -- Pointwise bound `|g x - χg x| ≤ δ_app * χK x` everywhere!
  have hpt : ∀ x, |g x - χg x| ≤ δ_app * χK x := fun x => by
    by_cases hx : x ∈ tsupport g
    · have hx1 : χK x = 1 := hχK_one x hx
      have hx_suppK : x ∈ tsupport χK :=
        subset_tsupport _ (by simp [Function.mem_support, hx1])
      change |g x - h x * χK x| ≤ _
      rw [hx1, mul_one, mul_one, abs_sub_comm]
      exact (hh_close x hx_suppK).le
    · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hxK : x ∈ tsupport χK
      · change |g x - h x * χK x| ≤ _
        rw [hg0, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hχK_bd x).1]
        have hlt := hh_close x hxK
        rw [hg0, sub_zero] at hlt
        exact mul_le_mul_of_nonneg_right hlt.le (hχK_bd x).1
      · have hK0' : χK x = 0 := image_eq_zero_of_notMem_tsupport hxK
        change |g x - h x * χK x| ≤ _
        simp [hg0, hK0']
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp (hsmooth χg) (ε / 2) (half_pos hε)
  refine ⟨max K0 K1, fun k hk => ?_⟩
  have hk0 : K0 ≤ k := le_of_max_le_left hk
  have hk1 : K1 ≤ k := le_of_max_le_right hk
  have hfin_k : IsFiniteMeasure (discreteHessDirMeasure S (T k) (w k) v) :=
    isFiniteMeasure_discreteHessDirMeasure S (T k) (hw k) v
  have hint_g_k : Integrable g (discreteHessDirMeasure S (T k) (w k) v) := by
    obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support hg_supp
    exact Integrable.mono' (integrable_const C) hg_cont.aestronglyMeasurable
      (ae_of_all _ fun x => hC x)
  have hint_χg_k : Integrable χg (discreteHessDirMeasure S (T k) (w k) v) := by
    obtain ⟨C, hC⟩ := χg.contDiff.continuous.bounded_above_of_compact_support χg.hasCompactSupport
    exact Integrable.mono' (integrable_const C) χg.contDiff.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => hC x)
  have hint_χK_k : Integrable χK (discreteHessDirMeasure S (T k) (w k) v) := by
    obtain ⟨C, hC⟩ := χK.contDiff.continuous.bounded_above_of_compact_support χK.hasCompactSupport
    exact Integrable.mono' (integrable_const C) χK.contDiff.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => hC x)
  have hdiff_k : |∫ x, g x ∂discreteHessDirMeasure S (T k) (w k) v -
      ∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v| ≤ δ_app * M_K := by
    rw [← integral_sub hint_g_k hint_χg_k]
    calc
      |∫ x, (g x - χg x) ∂discreteHessDirMeasure S (T k) (w k) v|
        ≤ ∫ x, |g x - χg x| ∂discreteHessDirMeasure S (T k) (w k) v :=
          by simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun x => g x - χg x)
      _ ≤ ∫ x, δ_app * χK x ∂discreteHessDirMeasure S (T k) (w k) v :=
          integral_mono (hint_g_k.sub hint_χg_k).abs (hint_χK_k.const_mul δ_app) hpt
      _ = δ_app * ∫ x, χK x ∂discreteHessDirMeasure S (T k) (w k) v := integral_const_mul _ _
      _ ≤ δ_app * M_K := mul_le_mul_of_nonneg_left (hmass_ev k hk0) hδ_app.le
  -- Integrability on `interior S.Ω` with respect to `⟪v, H v⟫ dx`
  have hH_meas : AEStronglyMeasurable
      (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
      (volume.restrict (interior S.Ω)) := by
    have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
        fun x => ∑ p : Fin d, ∑ q : Fin d, v.ofLp p * v.ofLp q * hessianMatrix φ x p q :=
      funext fun x => inner_toEuclideanLin_eq_sum (hessianMatrix φ x) v
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ => ?_
    exact aestronglyMeasurable_const.mul
      ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ) p q).aestronglyMeasurable)
  have hint_prod : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f → HasCompactSupport f →
      IntegrableOn (fun x => f x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
        (interior S.Ω) volume := fun f hf_cont hf_supp => by
    obtain ⟨C, hC⟩ := hf_cont.bounded_above_of_compact_support hf_supp
    have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
    refine Integrable.mono' (integrable_const (max C 0 * (Lam * ‖v‖ ^ 2)))
      (hf_cont.aestronglyMeasurable.mul hH_meas) ?_
    filter_upwards [hH_le] with x hHx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hHx.1]
    exact mul_le_mul ((hC x).trans (le_max_left C 0)) hHx.2 hHx.1 (by positivity)
  have hint_g_lim := hint_prod g hg_cont hg_supp
  have hint_χg_lim := hint_prod χg χg.contDiff.continuous χg.hasCompactSupport
  have hint_χK_lim := hint_prod χK χK.contDiff.continuous χK.hasCompactSupport
  have hdiff_lim : |∫ x in interior S.Ω,
        g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume -
      ∫ x in interior S.Ω,
        χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume| ≤ δ_app * L_K := by
    rw [← integral_sub hint_g_lim hint_χg_lim]
    have h1 : |∫ x in interior S.Ω,
        (g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
          χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) ∂volume| ≤
        ∫ x in interior S.Ω,
          |g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
            χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ∂volume := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun x => g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
          χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
    have h2 : ∫ x in interior S.Ω,
        |g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ -
          χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫| ∂volume ≤
        ∫ x in interior S.Ω,
          δ_app * (χK x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) ∂volume := by
      refine integral_mono_ae (hint_g_lim.sub hint_χg_lim).abs (hint_χK_lim.const_mul δ_app) ?_
      filter_upwards [hH_le] with x hHx
      rw [← sub_mul, abs_mul, abs_of_nonneg hHx.1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt x) hHx.1
    rw [integral_const_mul] at h2
    exact h1.trans h2
  have hmid : |∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v -
      ∫ x in interior S.Ω,
        χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume| < ε / 2 := by
    simpa [Real.dist_eq] using hK1 k hk1
  rw [Real.dist_eq]
  have htri : |∫ x, g x ∂discreteHessDirMeasure S (T k) (w k) v -
      ∫ x in interior S.Ω, g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume| ≤
      |∫ x, g x ∂discreteHessDirMeasure S (T k) (w k) v -
        ∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v| +
      |∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v -
        ∫ x in interior S.Ω, χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume| +
      |∫ x in interior S.Ω, g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume -
        ∫ x in interior S.Ω, χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume| := by
    have t1 := abs_sub_le (∫ x, g x ∂discreteHessDirMeasure S (T k) (w k) v)
      (∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v)
      (∫ x in interior S.Ω, g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)
    have t2 := abs_sub_le (∫ x, χg x ∂discreteHessDirMeasure S (T k) (w k) v)
      (∫ x in interior S.Ω, χg x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)
      (∫ x in interior S.Ω, g x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)
    rw [abs_sub_comm (∫ x in interior S.Ω, χg x * _ ∂volume)
      (∫ x in interior S.Ω, g x * _ ∂volume)] at t2
    linarith
  have hsum_δ : δ_app * M_K + δ_app * L_K ≤ ε / 2 := by
    have hle : M_K + L_K ≤ M_K + L_K + 1 := by linarith
    calc
      δ_app * M_K + δ_app * L_K = δ_app * (M_K + L_K) := by ring
      _ ≤ δ_app * (M_K + L_K + 1) := mul_le_mul_of_nonneg_left hle hδ_app.le
      _ = ε / 2 := by
          dsimp [δ_app]
          have hpos : 0 < M_K + L_K + 1 := by positivity
          field_simp [hpos.ne']
  linarith

end DiscreteHessianWeakStar

/-! ## Section 5: `L²` Convergence and Energy Upper Bound for Smooth Pullbacks -/

section SmoothRecoveryUpper

/-- Polarization identity for a symmetric matrix:
`(1/4) ∑_{p,q} a_p a_q (⟪e_p + e_q, M(e_p + e_q)⟫ - ⟪e_p - e_q, M(e_p - e_q)⟫) = ⟪a, M a⟫`. -/
private lemma polarization_hermitian_matrix {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (a : EuclideanSpace ℝ (Fin d)) :
    (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
      a.ofLp p * a.ofLp q *
        (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
            Matrix.toEuclideanLin M (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
         ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
            Matrix.toEuclideanLin M (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫) =
      ⟪a, Matrix.toEuclideanLin M a⟫ := by
  have hsingle : ∀ p q : Fin d,
      ⟪EuclideanSpace.single p (1 : ℝ), Matrix.toEuclideanLin M (EuclideanSpace.single q 1)⟫ =
        M p q := fun p q => by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have hpol : ∀ p q : Fin d,
      ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
          Matrix.toEuclideanLin M (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
      ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
          Matrix.toEuclideanLin M (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫ =
        4 * M p q := fun p q => by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsingle]
    have hsym : M p q = M q p := by
      have := congrFun (congrFun hM q) p
      simpa [Matrix.conjTranspose_apply, star_trivial] using this
    rw [← hsym]
    ring
  simp_rw [hpol]
  have hrhs : ⟪a, Matrix.toEuclideanLin M a⟫ =
      ∑ p : Fin d, ∑ q : Fin d, a.ofLp p * a.ofLp q * M p q :=
    inner_toEuclideanLin_eq_sum M a
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Polarization identity for squared inner product:
`(1/4) ∑_{p,q} a_p a_q (⟪e_p + e_q, n⟫^2 - ⟪e_p - e_q, n⟫^2) = ⟪a, n⟫^2`. -/
private lemma polarization_inner_sq {d : ℕ} (a n : EuclideanSpace ℝ (Fin d)) :
    (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
      a.ofLp p * a.ofLp q *
        (⟪EuclideanSpace.single p (1 : ℝ) + EuclideanSpace.single q 1, n⟫ ^ 2 -
         ⟪EuclideanSpace.single p (1 : ℝ) - EuclideanSpace.single q 1, n⟫ ^ 2) =
      ⟪a, n⟫ ^ 2 := by
  have hpol : ∀ p q : Fin d,
      ⟪EuclideanSpace.single p (1 : ℝ) + EuclideanSpace.single q 1, n⟫ ^ 2 -
      ⟪EuclideanSpace.single p (1 : ℝ) - EuclideanSpace.single q 1, n⟫ ^ 2 =
        4 * (n.ofLp p * n.ofLp q) := fun p q => by
    rw [inner_add_left, inner_sub_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul]
    ring
  simp_rw [hpol]
  have hrhs : ⟪a, n⟫ ^ 2 =
      ∑ p : Fin d, ∑ q : Fin d, a.ofLp p * a.ofLp q * (n.ofLp p * n.ofLp q) := by
    rw [PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by
      simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- **Lemma 3.6(a), `L²` convergence and energy upper bound (`fourestimates.tex:296-323`):**
for `ψ ∈ C_c^∞(ℝ^d)` and `u = ψ ∘ T`, the pulled-back seed samples `s_k^i = u(x_k^i)` satisfy
`I_k s_k → u` strongly in `L²(μ)` and `limsup_k Q_k(s_k) ≤ Q(u)`. -/
theorem lem_recovery_smooth_upper {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) :
    let hφ_cont := (hφ.continuous hY hν).continuousOn
    let Q := regularQuadraticForm S hφ_cont hR
    let s : ∀ k, WeightedVec (T k).m (T k).m_pos :=
      fun k => ⟨fun i => (ψ ∘ transportMapExt S.Ω φ) (pulledBackSeed S.Ω φ ((T k).z i))⟩
    ∃ hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ Q.domain,
      Tendsto (fun k => cellReconstruction S (T k) (w k) (hw k) (s k)) atTop
        (𝓝 (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp) ∧
      limsup (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))) atTop ≤
        ENNReal.ofReal (Q.form ⟨_, hu⟩) := by
  intro hφ_cont Q s
  obtain ⟨hu, _⟩ := mem_sobolevH1_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp
  refine ⟨hu, ?_, ?_⟩
  -- Normalize `φ` and `w k` at `x₀ ∈ interior S.Ω` to invoke `lem_sample_geometry`
  all_goals
    obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
    let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x - φ x₀
    let w' : ∀ k, Fin (T k).n → ℝ := fun k i => w k i - discreteBrenierPotential (T k) (w k) x₀
    have hw'_bal : ∀ k, IsDiscreteKantorovichPotential S (T k) (w' k) := fun k i => by
      dsimp [w']; rw [laguerreCell_sub_const]; exact hw k i
    have hφ'_br : IsBrenierPotential S Y ν φ' := isBrenierPotential_sub_const' S hY hν hφ (φ x₀)
    have hlow' : HasDistHessianLowerBound S.Ω φ' lam :=
      hasDistHessianLowerBound_sub_const S (hφ.continuous hY hν) hR.lower (φ x₀)
    have hsg := lem_sample_geometry S hY T w' hw'_bal hν hH2 hφ'_br hx₀
      (by simp [φ']) (fun k => by simp [w', discreteBrenierPotential_sub_const]) hR.lam_pos hlow'
    set r : ℕ → ℝ := fun k =>
      2 * Real.sqrt (potentialError S.Ω (discreteBrenierPotential (T k) (w' k)) φ' / lam)
    have hr_bd : ∀ k (i : Fin (T k).n), ∀ x ∈ laguerreCell S.Ω (T k) (w k) i,
        ‖x - pulledBackSeed S.Ω φ ((T k).z i)‖ ≤ r k := fun k i x hx => by
      have h1 := hsg.1 k i x (by dsimp [w']; rw [laguerreCell_sub_const]; exact hx)
      rwa [pulledBackSeed_sub_const S hφ_cont (φ x₀)] at h1
    have hr_tend : Tendsto r atTop (𝓝 0) := hsg.2.1
    have hLam_pos : 0 < Lam := hR.lam_pos.trans_le hR.lam_le_Lam
    obtain ⟨Lψ, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_supp hψ_diff (by simp)
    have hu_lip : ∀ x ∈ S.Ω, ∀ y ∈ S.Ω,
        |(ψ ∘ transportMapExt S.Ω φ) x - (ψ ∘ transportMapExt S.Ω φ) y| ≤
          (Lψ * Lam) * ‖x - y‖ := fun x hx y hy => by
      calc
        |ψ (transportMapExt S.Ω φ x) - ψ (transportMapExt S.Ω φ y)|
          = dist (ψ (transportMapExt S.Ω φ x)) (ψ (transportMapExt S.Ω φ y)) :=
            (Real.dist_eq _ _).symm
        _ ≤ Lψ * dist (transportMapExt S.Ω φ x) (transportMapExt S.Ω φ y) :=
            hψ_lip.dist_le_mul _ _
        _ = Lψ * ‖transportMapExt S.Ω φ x - transportMapExt S.Ω φ y‖ := by rw [dist_eq_norm]
        _ ≤ Lψ * (Lam * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (transportMapExt_lipschitz_on_Ω S hφ_cont hR hx hy)
              Lψ.coe_nonneg
        _ = (Lψ * Lam) * ‖x - y‖ := by ring
    have hφ_sc : StrongConvexOn S.Ω lam φ :=
      (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
        hφ_cont lam).mp hR.lower
    have hseed_mem : ∀ k i, pulledBackSeed S.Ω φ ((T k).z i) ∈ S.Ω := fun k i => by
      rw [pulledBackSeed_eq_legendreGrad S hφ_cont hR.lam_pos hφ_sc]
      exact Analysis.legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hR.lam_pos _
  · -- Part 1: Strong `L²(μ)` convergence `I_k s_k → u`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun k => (Lψ * Lam) * r k) ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      rw [norm_norm]
      have hsq : ‖cellReconstruction S (T k) (w k) (hw k) (s k) -
          (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp‖ ^ 2 ≤
          ((Lψ * Lam) * r k) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsub_ae : (((cellReconstruction S (T k) (w k) (hw k) (s k) -
            (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp : Lp ℝ 2 S.μ) :
              EuclideanSpace ℝ (Fin d) → ℝ)) =ᵐ[S.μ]
            fun x => (cellReconstruction S (T k) (w k) (hw k) (s k)) x -
              (ψ ∘ transportMapExt S.Ω φ) x := by
          filter_upwards [Lp.coeFn_sub (cellReconstruction S (T k) (w k) (hw k) (s k))
              (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp,
            (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).coeFn_toLp] with x hx1 hx2
          rw [hx1, Pi.sub_apply, hx2]
        have hI_ae : ∀ i : Fin (T k).n,
            ∀ᵐ x ∂(S.μ.restrict (laguerreCell S.Ω (T k) (w k) i)),
              (cellReconstruction S (T k) (w k) (hw k) (s k)) x = (s k).toFun i := by
          intro i
          have hsum_fn : (cellReconstruction S (T k) (w k) (hw k) (s k) :
              EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
              fun x => ∑ j : Fin (T k).n,
                (indicatorConstLp 2
                  (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) j).measurableSet
                  (measure_ne_top S.μ _) ((s k).toFun j)) x := by
            have hfin : ∀ (t : Finset (Fin (T k).n)) (g : Fin (T k).n → Lp ℝ 2 S.μ),
                ((∑ j ∈ t, g j : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
                  fun x => ∑ j ∈ t, (g j) x := by
              intro t g
              classical
              induction t using Finset.induction_on with
              | empty =>
                filter_upwards [Lp.coeFn_zero ℝ 2 S.μ] with x _
                simp
              | @insert a t' ha ih =>
                rw [Finset.sum_insert ha]
                filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ t', g j), ih] with x hx1 hx2
                rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
            exact hfin Finset.univ _
          have hind : ∀ j : Fin (T k).n,
              (indicatorConstLp 2
                (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) j).measurableSet
                (measure_ne_top S.μ _) ((s k).toFun j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
              (laguerreCell S.Ω (T k) (w k) j).indicator (fun _ => (s k).toFun j) :=
            fun j => indicatorConstLp_coeFn
          have hno_other : ∀ j : Fin (T k).n,
              ∀ᵐ x ∂(S.μ.restrict (laguerreCell S.Ω (T k) (w k) i)),
                j ≠ i → x ∉ laguerreCell S.Ω (T k) (w k) j := fun j => by
            by_cases hji : j = i
            · exact ae_of_all _ fun _ h => absurd hji h
            · rw [ae_restrict_iff'
                (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) i).measurableSet]
              have h0 : S.μ (laguerreCell S.Ω (T k) (w k) i ∩ laguerreCell S.Ω (T k) (w k) j) = 0 :=
                μ_laguerreFacet_eq_zero S (T k) (w k) (Ne.symm hji)
              rw [ae_iff]
              refine measure_mono_null (fun x hx => ?_) h0
              push Not at hx
              exact ⟨hx.1, hx.2.2⟩
          filter_upwards [ae_restrict_of_ae hsum_fn,
            ae_all_iff.mpr (fun j => ae_restrict_of_ae (hind j)),
            ae_restrict_mem
              (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) i).measurableSet,
            ae_all_iff.mpr hno_other] with x hxsum hxind hxi hxno
          rw [hxsum, Finset.sum_eq_single i]
          · rw [hxind i, Set.indicator_of_mem hxi]
          · intro j _ hji
            rw [hxind j, Set.indicator_of_notMem (hxno j hji)]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hint_sq : Integrable (fun x =>
            ⟪(cellReconstruction S (T k) (w k) (hw k) (s k) -
              (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp) x,
             (cellReconstruction S (T k) (w k) (hw k) (s k) -
              (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp) x⟫) S.μ :=
          memLp_integrable_inner (Lp.memLp _) (Lp.memLp _)
        rw [integral_eq_sum_setIntegral_laguerreCell S (T k) (w k) hint_sq]
        have hcell_le : ∀ i : Fin (T k).n,
            ∫ x in laguerreCell S.Ω (T k) (w k) i,
              ⟪(cellReconstruction S (T k) (w k) (hw k) (s k) -
                (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp) x,
               (cellReconstruction S (T k) (w k) (hw k) (s k) -
                (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp) x⟫ ∂S.μ ≤
              (T k).m i * ((Lψ * Lam) * r k) ^ 2 := by
          intro i
          have hconst : (T k).m i * ((Lψ * Lam) * r k) ^ 2 =
              ∫ _ in laguerreCell S.Ω (T k) (w k) i, ((Lψ * Lam) * r k) ^ 2 ∂S.μ := by
            rw [setIntegral_const, Measure.real, hw k i, ENNReal.toReal_ofReal ((T k).m_pos i).le,
              smul_eq_mul]
          rw [hconst]
          refine integral_mono_ae hint_sq.integrableOn (integrable_const _) ?_
          filter_upwards [ae_restrict_of_ae hsub_ae, hI_ae i,
            ae_restrict_mem
              (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) i).measurableSet]
            with x hxsub hxI hxi
          rw [real_inner_self_eq_norm_sq, hxsub, hxI, Real.norm_eq_abs]
          have h1 := hu_lip (pulledBackSeed S.Ω φ ((T k).z i)) (hseed_mem k i) x hxi.1
          have h2 : ‖pulledBackSeed S.Ω φ ((T k).z i) - x‖ ≤ r k := by
            rw [norm_sub_rev]; exact hr_bd k i x hxi
          have h3 : |(s k).toFun i - (ψ ∘ transportMapExt S.Ω φ) x| ≤ (Lψ * Lam) * r k :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        calc
          ∑ i : Fin (T k).n, _ ≤ ∑ i : Fin (T k).n, (T k).m i * ((Lψ * Lam) * r k) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcell_le i
          _ = (∑ i : Fin (T k).n, (T k).m i) * ((Lψ * Lam) * r k) ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = ((Lψ * Lam) * r k) ^ 2 := by rw [(T k).m_sum, one_mul]
      have hr_nn : 0 ≤ (Lψ * Lam) * r k := by positivity
      nlinarith [norm_nonneg (cellReconstruction S (T k) (w k) (hw k) (s k) -
        (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp)]
    · simpa [mul_zero] using hr_tend.const_mul (Lψ * Lam)
  · -- Part 2: Energy upper bound `limsup_k ofReal (Q_k(s_k)) ≤ ofReal (Q(u))`
    have hgradψ_diff : ContDiff ℝ ∞ (gradient ψ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hψ_diff.fderiv_right (by simp))
    have hgradψ_supp : HasCompactSupport (gradient ψ) :=
      HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
        by_contra hnot
        exact hx (by simp [gradient, fderiv_eq_zero_of_notMem_tsupport hnot])
    obtain ⟨M₁, hM₁⟩ := hgradψ_diff.continuous.bounded_above_of_compact_support hgradψ_supp
    have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
    obtain ⟨L₂, hgradψ_lip⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport hgradψ_supp hgradψ_diff (by simp)
    set c_ψ : ℝ := 2 * M₁ * L₂ * Lam
    have hc_ψ_nn : 0 ≤ c_ψ := by positivity
    let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y => gradient ψ (transportMapExt S.Ω φ y)
    -- Show for every `η > 0`, `limsup_k ofReal(Q_k(s_k)) ≤ ofReal(Q(u)) + limsup_k ofReal(E_k(η))`
    have hη_bound : ∀ η : ℝ, 0 < η →
        limsup (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))) atTop ≤
          ENNReal.ofReal (Q.form ⟨_, hu⟩) +
            limsup (fun k => ENNReal.ofReal
              (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop := by
      intro η hη
      -- Smooth cutoff `ζ ∈ 𝓓(int Ω, ℝ)` with `0 ≤ ζ ≤ 1` and `ζ = 1` on `{x ∈ Ω | η ≤ dist(x, ∂Ω)}`
      let Kη : Set (EuclideanSpace ℝ (Fin d)) :=
        { x ∈ S.Ω | η ≤ Metric.infDist x (frontier S.Ω) }
      have hKη_comp : IsCompact Kη :=
        S.isCompact_Ω.of_isClosed_subset
          (S.isCompact_Ω.isClosed.inter
            (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
          (fun _ hx => hx.1)
      have hKη_sub : Kη ⊆ interior S.Ω := fun x ⟨hxΩ, hxη⟩ => by
        have hnotfr : x ∉ frontier S.Ω := fun hfr => by
          have h0 := Metric.infDist_zero_of_mem hfr
          linarith
        by_contra hnotint
        exact hnotfr ⟨subset_closure hxΩ, hnotint⟩
      obtain ⟨ζ, hζ_bd, hζ_one⟩ :=
        exists_smooth_cutoff_on_compact (U := Opens.interior S.Ω) hKη_comp hKη_sub
      -- Define continuous compactly supported functions `g_{pq}(x) = ζ(x) * ρ(x) * a_p(x) * a_q(x)`
      -- and `g_tr(x) = ζ(x) * ρ(x)`
      have hζρ_cont : Continuous (fun x => ζ x * S.ρ x) := by
        have hcont_on : ContinuousOn (fun x => ζ x * S.ρ x) (interior S.Ω) :=
          (ζ.contDiff.continuous.continuousOn.mono (subset_univ _)).mul
            (S.continuousOn_ρ.mono interior_subset)
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ interior S.Ω
        · exact hcont_on.continuousAt (isOpen_interior.mem_nhds hx)
        · have hnot : x ∉ tsupport (ζ : EuclideanSpace ℝ (Fin d) → ℝ) :=
            fun hmem => hx (ζ.tsupport_subset hmem)
          have hev : (fun y => ζ y * S.ρ y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      have hζρ_supp : HasCompactSupport (fun x => ζ x * S.ρ x) :=
        ζ.hasCompactSupport.mul_right
      have hζρ_sub : tsupport (fun x => ζ x * S.ρ x) ⊆ interior S.Ω :=
        tsupport_mul_subset_left.trans ζ.tsupport_subset
      have hζa_cont : ∀ p q : Fin d,
          Continuous (fun x => ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q) := by
        intro p q
        have ha_cont_int : ContinuousOn a (interior S.Ω) :=
          hgradψ_diff.continuous.comp_continuousOn
            ((transportMapExt_continuousOn S hφ_cont hR).mono interior_subset)
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ interior S.Ω
        · have hc : ContinuousOn (fun y => ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q)
              (interior S.Ω) :=
            ((hζρ_cont.continuousOn.mul ((EuclideanSpace.proj p).continuous.comp_continuousOn
              ha_cont_int)).mul ((EuclideanSpace.proj q).continuous.comp_continuousOn ha_cont_int))
          exact hc.continuousAt (isOpen_interior.mem_nhds hx)
        · have hnot : x ∉ tsupport (ζ : EuclideanSpace ℝ (Fin d) → ℝ) :=
            fun hmem => hx (ζ.tsupport_subset hmem)
          have hev : (fun y => ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      have hζa_supp : ∀ p q : Fin d,
          HasCompactSupport (fun x => ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q) := fun p q =>
        ((hζρ_supp.mul_right).mul_right)
      have hζa_sub : ∀ p q : Fin d,
          tsupport (fun x => ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q) ⊆ interior S.Ω :=
        fun p q =>
          (tsupport_mul_subset_left (f := fun x => ζ x * S.ρ x * (a x).ofLp p)).trans
            ((tsupport_mul_subset_left (f := fun x => ζ x * S.ρ x)).trans hζρ_sub)
      -- Define the polarized RHS `R_k` and error term `Etr_k`
      let Rk : ℕ → ℝ := fun k =>
        (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
          ((∫ x, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q
              ∂discreteHessDirMeasure S (T k) (w k)
                (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)) -
           (∫ x, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q
              ∂discreteHessDirMeasure S (T k) (w k)
                (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)))
      let Trk : ℕ → ℝ := fun k =>
        ∑ p : Fin d, ∫ x, ζ x * S.ρ x
          ∂discreteHessDirMeasure S (T k) (w k) (EuclideanSpace.single p 1)
      -- Show `Rk k → ∫_{int Ω} ζ ρ ⟪a, H a⟫ dx ≤ Q(u)` and `c_ψ * r k * Trk k → 0`
      have hRk_tend : Tendsto Rk atTop
          (𝓝 (∫ x in interior S.Ω,
            ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∂volume)) := by
        have hterm : ∀ p q : Fin d,
            Tendsto (fun k =>
              (∫ x, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q
                ∂discreteHessDirMeasure S (T k) (w k)
                  (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)) -
              (∫ x, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q
                ∂discreteHessDirMeasure S (T k) (w k)
                  (EuclideanSpace.single p 1 - EuclideanSpace.single q 1))) atTop
            (𝓝 ((∫ x in interior S.Ω,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ ∂volume) -
              (∫ x in interior S.Ω,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫ ∂volume))) :=
          fun p q =>
            (tendsto_discreteHessDirMeasure_cc S hY T w hw hν hH2 hφ hR _
              (hζa_cont p q) (hζa_supp p q) (hζa_sub p q)).sub
            (tendsto_discreteHessDirMeasure_cc S hY T w hw hν hH2 hφ hR _
              (hζa_cont p q) (hζa_supp p q) (hζa_sub p q))
        have hsum_tend := (tendsto_finsetSum Finset.univ fun p _ =>
          tendsto_finsetSum Finset.univ fun q _ => hterm p q).const_mul (1 / 4 : ℝ)
        -- Identify the limit integral via polarization of symmetric `H(x)`
        have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω
          S.nonempty_interior_Ω hφ_cont hR).2.2.1
        have hint_p : ∀ (p q : Fin d) (v : EuclideanSpace ℝ (Fin d)),
            IntegrableOn (fun x => ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
              ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) (interior S.Ω) volume := by
          intro p q v
          obtain ⟨C, hC⟩ := (hζa_cont p q).bounded_above_of_compact_support (hζa_supp p q)
          have hH_meas : AEStronglyMeasurable
              (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫)
              (volume.restrict (interior S.Ω)) := by
            have hfun : (fun x => ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫) =
                fun x => ∑ i : Fin d, ∑ j : Fin d,
                  v.ofLp i * v.ofLp j * hessianMatrix φ x i j :=
              funext fun x => inner_toEuclideanLin_eq_sum (hessianMatrix φ x) v
            rw [hfun]
            refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
              Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
                aestronglyMeasurable_const.mul
                  ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ) i j).aestronglyMeasurable)
          refine Integrable.mono' (integrable_const (max C 0 * (Lam * ‖v‖ ^ 2)))
            ((hζa_cont p q).aestronglyMeasurable.mul hH_meas) ?_
          filter_upwards [hreg] with x hHx
          have htoEuc : ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ =
              v.ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ v.ofLp) := by
            simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
            refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec, dotProduct, mul_comm]
          have hv_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
            refine Finset.sum_congr rfl fun i _ => by simp [sq]
          have hlo := hHx.2.1.dotProduct_mulVec_nonneg v.ofLp
          have hhi := hHx.2.2.dotProduct_mulVec_nonneg v.ofLp
          simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_sq] at hlo hhi
          have hnn : 0 ≤ v.ofLp ⬝ᵥ hessianMatrix φ x *ᵥ v.ofLp := by
            nlinarith [hR.lam_pos, sq_nonneg ‖v‖]
          rw [Real.norm_eq_abs, abs_mul, htoEuc, abs_of_nonneg hnn]
          exact mul_le_mul ((hC x).trans (le_max_left C 0)) (by linarith) hnn (by positivity)
        have hlim_eq : (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
            ((∫ x in interior S.Ω,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ ∂volume) -
              (∫ x in interior S.Ω,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫ ∂volume)) =
            ∫ x in interior S.Ω,
              ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∂volume := by
          have hstep1 : ∀ p q : Fin d,
              (∫ x in interior S.Ω, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ ∂volume) -
              (∫ x in interior S.Ω, ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫ ∂volume) =
              ∫ x in interior S.Ω,
                (ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
                   ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫)) ∂volume := by
            intro p q
            rw [← integral_sub (hint_p p q _) (hint_p p q _)]
            refine integral_congr_ae (ae_of_all _ fun x => by ring)
          simp_rw [hstep1]
          have hpush : ∀ p : Fin d,
              (∑ q : Fin d, ∫ x in interior S.Ω,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
                   ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫) ∂volume) =
              ∫ x in interior S.Ω, ∑ q : Fin d,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
                   ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫) ∂volume :=
            fun p => (integral_finsetSum Finset.univ fun q _ =>
              ((hint_p p q (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)).sub
                (hint_p p q (EuclideanSpace.single p 1 - EuclideanSpace.single q 1))).congr
                (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)).symm
          simp_rw [hpush]
          rw [← integral_finsetSum Finset.univ (fun p _ =>
            integrable_finsetSum Finset.univ fun q _ =>
              ((hint_p p q (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)).sub
                (hint_p p q (EuclideanSpace.single p 1 - EuclideanSpace.single q 1))).congr
                (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)),
            ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hreg] with x hHx
          have hpull : (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
                ζ x * S.ρ x * (a x).ofLp p * (a x).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
                   ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫) =
              ζ x * S.ρ x * ((1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
                (a x).ofLp p * (a x).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 + EuclideanSpace.single q 1)⟫ -
                   ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    Matrix.toEuclideanLin (hessianMatrix φ x)
                      (EuclideanSpace.single p 1 - EuclideanSpace.single q 1)⟫)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hpull, polarization_hermitian_matrix hHx.1 (a x)]
        rwa [hlim_eq] at hsum_tend
      have hTrk_tend : Tendsto (fun k => c_ψ * r k * Trk k) atTop (𝓝 0) := by
        have hTr_lim : Tendsto Trk atTop
            (𝓝 (∑ p : Fin d, ∫ x in interior S.Ω,
              ζ x * S.ρ x * ⟪EuclideanSpace.single p 1,
                Matrix.toEuclideanLin (hessianMatrix φ x) (EuclideanSpace.single p 1)⟫ ∂volume)) :=
          tendsto_finsetSum Finset.univ fun p _ =>
            tendsto_discreteHessDirMeasure_cc S hY T w hw hν hH2 hφ hR _
              hζρ_cont hζρ_supp hζρ_sub
        have hmul := (hr_tend.const_mul c_ψ).mul hTr_lim
        simpa [mul_zero, zero_mul] using hmul
      -- Limit of `Rk k` is `≤ Q.form ⟨_, hu⟩`
      have hlim_le_Q : ∫ x in interior S.Ω,
          ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∂volume ≤
          Q.form ⟨_, hu⟩ := by
        rw [regularQuadraticForm_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp hu]
        have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω
          S.nonempty_interior_Ω hφ_cont hR).2.2.1
        have ha_meas : AEStronglyMeasurable
            (fun x => ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫)
            (volume.restrict S.Ω) := by
          have ha_cont : ContinuousOn a S.Ω :=
            hgradψ_diff.continuous.comp_continuousOn (transportMapExt_continuousOn S hφ_cont hR)
          have hfun : (fun x => ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫) =
              fun x => ∑ p : Fin d, ∑ q : Fin d,
                (a x).ofLp p * (a x).ofLp q * hessianMatrix φ x p q :=
            funext fun x => inner_toEuclideanLin_eq_sum (hessianMatrix φ x) (a x)
          rw [hfun]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ =>
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ => ?_
          have hap : AEStronglyMeasurable (fun x => (a x).ofLp p) (volume.restrict S.Ω) :=
            ((EuclideanSpace.proj p).continuous.comp_continuousOn ha_cont).aestronglyMeasurable
              S.measurableSet_Ω
          have haq : AEStronglyMeasurable (fun x => (a x).ofLp q) (volume.restrict S.Ω) :=
            ((EuclideanSpace.proj q).continuous.comp_continuousOn ha_cont).aestronglyMeasurable
              S.measurableSet_Ω
          exact (hap.mul haq).mul
            ((Matrix.measurable_iff.mp (measurable_hessianMatrix φ) p q).aestronglyMeasurable)
        have haHa_bd : ∀ᵐ x ∂volume.restrict S.Ω,
            0 ≤ ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∧
            ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ≤ Lam * M₁ ^ 2 := by
          rw [S.volume_restrict_interior_eq] at hreg
          filter_upwards [hreg] with x hHx
          have htoEuc : ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ =
              (a x).ofLp ⬝ᵥ (hessianMatrix φ x *ᵥ (a x).ofLp) := by
            simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
            refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec, dotProduct, mul_comm]
          have ha_sq : (a x).ofLp ⬝ᵥ (a x).ofLp = ‖a x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
            refine Finset.sum_congr rfl fun i _ => by simp [sq]
          have hlo := hHx.2.1.dotProduct_mulVec_nonneg (a x).ofLp
          have hhi := hHx.2.2.dotProduct_mulVec_nonneg (a x).ofLp
          simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ha_sq] at hlo hhi
          have hnorm_a : ‖a x‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM₁ _) 2
          rw [htoEuc]
          exact ⟨by nlinarith [hR.lam_pos, sq_nonneg ‖a x‖],
            by nlinarith [hLam_pos, hnorm_a]⟩
        have hint_lhs : IntegrableOn (fun x =>
            ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫)
            (interior S.Ω) volume := by
          unfold IntegrableOn
          rw [S.volume_restrict_interior_eq]
          refine Integrable.mono' (integrable_const (S.rhoMax * (Lam * M₁ ^ 2)))
            (hζρ_cont.aestronglyMeasurable.mul ha_meas) ?_
          filter_upwards [ae_restrict_mem S.measurableSet_Ω, haHa_bd] with x hxΩ hHa
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hζ_bd x).1,
              abs_of_pos (S.pos_ρ x hxΩ), abs_of_nonneg hHa.1]
          have h1 : ζ x * S.ρ x ≤ S.rhoMax := by
            calc
              ζ x * S.ρ x ≤ 1 * S.rhoMax :=
                mul_le_mul (hζ_bd x).2 (S.le_rhoMax hxΩ) (S.pos_ρ x hxΩ).le zero_le_one
              _ = S.rhoMax := one_mul _
          exact mul_le_mul h1 hHa.2 hHa.1 S.rhoMax_pos.le
        have hint_rhs : Integrable (fun x =>
            ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫) S.μ := by
          have ha_meas_μ : AEStronglyMeasurable
              (fun x => ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫) S.μ :=
            (S.memLp_μ_of_memLp_volume (p := 2) (MemLp.of_bound ha_meas (Lam * M₁ ^ 2)
              (haHa_bd.mono fun x h => by
                rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2))).aestronglyMeasurable
          refine Integrable.mono' (integrable_const (Lam * M₁ ^ 2)) ha_meas_μ ?_
          filter_upwards [S.ae_μ_iff_ae_volume_Ω.mpr haHa_bd] with x hHa
          rw [Real.norm_eq_abs, abs_of_nonneg hHa.1]
          exact hHa.2
        have hlint_le : ∫⁻ x in interior S.Ω,
            ENNReal.ofReal (ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫)
              ∂volume ≤
            ∫⁻ x, ENNReal.ofReal ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∂S.μ := by
          unfold SourceData.μ
          rw [lintegral_withDensity_eq_lintegral_mul₀
            ((S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).aemeasurable.ennreal_ofReal)
            ha_meas.aemeasurable.ennreal_ofReal, S.volume_restrict_interior_eq]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem S.measurableSet_Ω, haHa_bd] with x hxΩ hHa
          rw [Pi.mul_apply, ← ENNReal.ofReal_mul (S.pos_ρ x hxΩ).le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫
              ≤ 1 * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hζ_bd x).2 (S.pos_ρ x hxΩ).le) hHa.1
            _ = S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ := by ring
        have hnn_lhs : 0 ≤ᵐ[volume.restrict (interior S.Ω)] fun x =>
            ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ := by
          rw [S.volume_restrict_interior_eq]
          filter_upwards [ae_restrict_mem S.measurableSet_Ω, haHa_bd] with x hxΩ hHa
          exact mul_nonneg (mul_nonneg (hζ_bd x).1 (S.pos_ρ x hxΩ).le) hHa.1
        have hnn_rhs : 0 ≤ᵐ[S.μ] fun x =>
            ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ :=
          (S.ae_μ_iff_ae_volume_Ω.mpr haHa_bd).mono fun _ h => h.1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
            ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs] at hlint_le
        exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn_rhs)).mp hlint_le
      -- Pointwise interior facet domination for `r k < η`
      have hinterior_dom : ∀ᶠ k in atTop,
          graphEnergy S (T k) (w k) (s k) ≤
            (Rk k + c_ψ * r k * Trk k) +
              boundaryLayerEnergy S (T k) (w k) (s k).toFun η := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_tend η hη
        refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
        have hrk_lt : r k < η := by
          have h := hN k hk; rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
        classical
        -- Split `graphEnergy` into boundary facets (`< η`) and interior facets (`≥ η`)
        rw [graphEnergy_eq_half_sum]
        unfold boundaryLayerEnergy
        have hsplit : (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j : Fin (T k).n,
              transmissibility S (T k) (w k) i j * ((s k).toFun j - (s k).toFun i) ^ 2 =
            ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j : Fin (T k).n,
              if ∃ x ∈ laguerreFacet S.Ω (T k) (w k) i j, Metric.infDist x (frontier S.Ω) < η
              then 0
              else transmissibility S (T k) (w k) i j * ((s k).toFun j - (s k).toFun i) ^ 2) +
            ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j : Fin (T k).n,
              if ∃ x ∈ laguerreFacet S.Ω (T k) (w k) i j, Metric.infDist x (frontier S.Ω) < η
              then transmissibility S (T k) (w k) i j * ((s k).toFun j - (s k).toFun i) ^ 2
              else 0) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsplit]
        refine add_le_add ?_ le_rfl
        -- Express `Rk k` and `Trk k` as facet sums
        have hRk_eq : Rk k = (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
            ‖(T k).z j - (T k).z i‖ *
              ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2
                ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          dsimp [Rk]
          simp_rw [integral_discreteHessDirMeasure S (T k) (hw k) _ (hζa_cont _ _)]
          -- Pull `(1/2)` and `∑ i, ∑ j ∈ erase i` outside `∑ p, ∑ q`
          have hswap : (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
              ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                  ‖(T k).z j - (T k).z i‖ *
                    ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                      facetNormal (T k) i j⟫ ^ 2 *
                    ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                      ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) -
               (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                  ‖(T k).z j - (T k).z i‖ *
                    ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                      facetNormal (T k) i j⟫ ^ 2 *
                    ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                      ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
              (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                ‖(T k).z j - (T k).z i‖ *
                  ((1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
                    (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2 -
                     ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2) *
                    ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                      ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
            have h1 : ∀ p q : Fin d,
                ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                    ‖(T k).z j - (T k).z i‖ *
                      ⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2 *
                      ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                        ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) -
                 (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                    ‖(T k).z j - (T k).z i‖ *
                      ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2 *
                      ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                        ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
                (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                  ‖(T k).z j - (T k).z i‖ *
                    (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2 -
                     ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                        facetNormal (T k) i j⟫ ^ 2) *
                    ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                      ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q
                      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
              intro p q
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            -- Swap `(p, q)` with `(i, j)` cleanly
            simp_rw [h1, ← Finset.mul_sum]
            rw [mul_left_comm (1 / 4 : ℝ) (1 / 2 : ℝ)]
            congr 1
            have hcomm : ∀ (f : Fin d → Fin d → Fin (T k).n → Fin (T k).n → ℝ),
                (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin (T k).n,
                    ∑ j ∈ Finset.univ.erase i, f p q i j =
                ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
                  (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, f p q i j := fun f => by
              rw [Finset.mul_sum]
              have hA : (∑ p : Fin d, (1 / 4 : ℝ) * ∑ q : Fin d, ∑ i : Fin (T k).n,
                  ∑ j ∈ Finset.univ.erase i, f p q i j) =
                  ∑ i : Fin (T k).n, ∑ p : Fin d, (1 / 4 : ℝ) * ∑ q : Fin d,
                    ∑ j ∈ Finset.univ.erase i, f p q i j := by
                have hinner : ∀ p : Fin d,
                    (1 / 4 : ℝ) * ∑ q : Fin d, ∑ i : Fin (T k).n,
                      ∑ j ∈ Finset.univ.erase i, f p q i j =
                    ∑ i : Fin (T k).n, (1 / 4 : ℝ) * ∑ q : Fin d,
                      ∑ j ∈ Finset.univ.erase i, f p q i j := fun p => by
                  rw [Finset.sum_comm, Finset.mul_sum]
                simp_rw [hinner]
                exact Finset.sum_comm
              rw [hA]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hinner2 : ∀ p : Fin d,
                  (1 / 4 : ℝ) * ∑ q : Fin d, ∑ j ∈ Finset.univ.erase i, f p q i j =
                  ∑ j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * ∑ q : Fin d, f p q i j := fun p => by
                rw [Finset.sum_comm, Finset.mul_sum]
              simp_rw [hinner2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
            rw [hcomm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [mul_left_comm ‖(T k).z j - (T k).z i‖ (1 / 4 : ℝ)]
            refine congrArg ((1 / 4 : ℝ) * ·) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hswap]
          refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j hj => ?_)
          congr 1
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hfin_fac : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (laguerreFacet S.Ω (T k) (w k) i j) < ⊤ :=
            (measure_mono (laguerreFacet_subset_frontier_laguerreCell (T k) (w k) hij)).trans_lt
              (ext_gauss_green_convex (isCompact_laguerreCell S (T k) (w k) i)
                (convex_laguerreCell S.convex_Ω (T k) (w k) i)
                (laguerreCell_interior_nonempty S (T k) (hw k) i)).1
          have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
              (laguerreFacet S.Ω (T k) (w k) i j)) := ⟨by simpa using hfin_fac⟩
          have hint_pq : ∀ p q : Fin d, IntegrableOn
              (fun y => (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                  facetNormal (T k) i j⟫ ^ 2 -
                ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                  facetNormal (T k) i j⟫ ^ 2) * (ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q))
              (laguerreFacet S.Ω (T k) (w k) i j)
              (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := fun p q => by
            obtain ⟨C, hC⟩ := (hζa_cont p q).bounded_above_of_compact_support (hζa_supp p q)
            exact (Integrable.mono' (integrable_const C) (hζa_cont p q).aestronglyMeasurable
              (ae_of_all _ fun y => hC y)).const_mul _
          simp_rw [← integral_const_mul]
          have hpush_q : ∀ p : Fin d,
              (∑ q : Fin d, ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2 -
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2) * (ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q)
                ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
              ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ∑ q : Fin d,
                (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2 -
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2) * (ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q)
                ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
            fun p => (integral_finsetSum Finset.univ fun q _ => hint_pq p q).symm
          simp_rw [hpush_q]
          rw [← integral_finsetSum Finset.univ (fun p _ =>
                integrable_finsetSum Finset.univ fun q _ => hint_pq p q),
              ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          have hpull : (1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
                (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2 -
                  ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                    facetNormal (T k) i j⟫ ^ 2) * (ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q) =
              ζ y * S.ρ y * ((1 / 4 : ℝ) * ∑ p : Fin d, ∑ q : Fin d,
                (a y).ofLp p * (a y).ofLp q *
                  (⟪EuclideanSpace.single p 1 + EuclideanSpace.single q 1,
                      facetNormal (T k) i j⟫ ^ 2 -
                    ⟪EuclideanSpace.single p 1 - EuclideanSpace.single q 1,
                      facetNormal (T k) i j⟫ ^ 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          dsimp only
          rw [hpull, polarization_inner_sq (a y) (facetNormal (T k) i j)]
        have hTrk_eq : Trk k = (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
            ‖(T k).z j - (T k).z i‖ *
              ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          dsimp [Trk]
          simp_rw [integral_discreteHessDirMeasure S (T k) (hw k) _ hζρ_cont, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hnorm1 : ∑ p : Fin d, ⟪EuclideanSpace.single p (1 : ℝ), facetNormal (T k) i j⟫ ^ 2 =
              1 := by
            have hsq : ∑ p : Fin d, (facetNormal (T k) i j).ofLp p ^ 2 =
                ‖facetNormal (T k) i j‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
              refine Finset.sum_congr rfl fun p _ => by simp [sq]
            have hunit : ‖facetNormal (T k) i j‖ = 1 := by
              have hne : (T k).z j - (T k).z i ≠ 0 :=
                sub_ne_zero.mpr fun h => hij ((T k).z_inj h.symm)
              have hpos : 0 < ‖(T k).z j - (T k).z i‖ := norm_pos_iff.mpr hne
              unfold facetNormal
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
                inv_mul_cancel₀ hpos.ne']
            calc
              ∑ p : Fin d, ⟪EuclideanSpace.single p (1 : ℝ), facetNormal (T k) i j⟫ ^ 2
                = ∑ p : Fin d, (facetNormal (T k) i j).ofLp p ^ 2 :=
                  Finset.sum_congr rfl fun p _ => by
                    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
              _ = ‖facetNormal (T k) i j‖ ^ 2 := hsq
              _ = 1 := by rw [hunit, one_pow]
          calc
            ∑ p : Fin d, ‖(T k).z j - (T k).z i‖ *
                ⟪EuclideanSpace.single p (1 : ℝ), facetNormal (T k) i j⟫ ^ 2 *
                ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              = (∑ p : Fin d, ⟪EuclideanSpace.single p (1 : ℝ), facetNormal (T k) i j⟫ ^ 2) *
                (‖(T k).z j - (T k).z i‖ *
                  ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                    ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by ring
            _ = ‖(T k).z j - (T k).z i‖ *
                ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                rw [hnorm1, one_mul]
        rw [hRk_eq, hTrk_eq]
        -- Term-by-term comparison on interior facets
        have hsum_combine :
            ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
              ‖(T k).z j - (T k).z i‖ *
                ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                  ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
            c_ψ * r k * ((1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j ∈ Finset.univ.erase i,
              ‖(T k).z j - (T k).z i‖ *
                ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
            (1 / 2 : ℝ) * ∑ i : Fin (T k).n, ∑ j : Fin (T k).n,
              if i = j then 0
              else ‖(T k).z j - (T k).z i‖ *
                ((∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                    ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2
                    ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
                  c_ψ * r k * ∫ y in laguerreFacet S.Ω (T k) (w k) i j, ζ y * S.ρ y
                    ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
          rw [mul_left_comm (c_ψ * r k) (1 / 2 : ℝ), ← mul_add, Finset.mul_sum,
              ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp only [hij, ↓reduceIte]; ring
          · intro j _ hnot
            have hji : j = i := by
              by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            simp [hji]
        rw [hsum_combine]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_) (by norm_num)
        by_cases hij : i = j
        · subst hij; simp [transmissibility_self]
        · simp only [hij, ↓reduceIte]
          have hdz_pos : 0 < ‖(T k).z j - (T k).z i‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij ((T k).z_inj h.symm))
          have hmeas_fac : MeasurableSet (laguerreFacet S.Ω (T k) (w k) i j) :=
            (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) i).measurableSet.inter
              (isClosed_laguerreCell S.isCompact_Ω.isClosed (T k) (w k) j).measurableSet
          split_ifs with hbd
          · -- Boundary facet: LHS = 0, RHS ≥ 0
            refine mul_nonneg (norm_nonneg _) (add_nonneg ?_ (mul_nonneg (by positivity) ?_))
            · exact setIntegral_nonneg hmeas_fac fun y hy =>
                mul_nonneg (mul_nonneg (hζ_bd y).1 (S.pos_ρ y hy.1.1).le) (sq_nonneg _)
            · exact setIntegral_nonneg hmeas_fac fun y hy =>
                mul_nonneg (hζ_bd y).1 (S.pos_ρ y hy.1.1).le
          · -- Interior facet: `∀ y ∈ F^{ij}, η ≤ dist(y, ∂Ω)`
            push Not at hbd
            by_cases hne : (laguerreFacet S.Ω (T k) (w k) i j).Nonempty
            · obtain ⟨y₀, hy₀⟩ := hne
              set xi := pulledBackSeed S.Ω φ ((T k).z i)
              set xj := pulledBackSeed S.Ω φ ((T k).z j)
              have hxi_int : xi ∈ interior S.Ω := by
                have hnotfr : xi ∉ frontier S.Ω := fun hfr => by
                  have hle1 : Metric.infDist y₀ (frontier S.Ω) ≤ dist y₀ xi :=
                    Metric.infDist_le_dist_of_mem hfr
                  rw [dist_eq_norm] at hle1
                  linarith [hbd y₀ hy₀, hr_bd k i y₀ hy₀.1]
                by_contra hnotint
                exact hnotfr ⟨subset_closure (hseed_mem k i), hnotint⟩
              have hxj_int : xj ∈ interior S.Ω := by
                have hnotfr : xj ∉ frontier S.Ω := fun hfr => by
                  have hle1 : Metric.infDist y₀ (frontier S.Ω) ≤ dist y₀ xj :=
                    Metric.infDist_le_dist_of_mem hfr
                  rw [dist_eq_norm] at hle1
                  linarith [hbd y₀ hy₀, hr_bd k j y₀ hy₀.2]
                by_contra hnotint
                exact hnotfr ⟨subset_closure (hseed_mem k j), hnotint⟩
              have hsi : (s k).toFun i = ψ ((T k).z i) := by
                change ψ (transportMapExt S.Ω φ xi) = ψ ((T k).z i)
                rw [transportMapExt_pulledBackSeed_of_mem_interior S hφ_cont hR hxi_int]
              have hsj : (s k).toFun j = ψ ((T k).z j) := by
                change ψ (transportMapExt S.Ω φ xj) = ψ ((T k).z j)
                rw [transportMapExt_pulledBackSeed_of_mem_interior S hφ_cont hR hxj_int]
              -- FTC along `γ(t) = z^i + t • (z^j - z^i)`
              let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
                fun t => (T k).z i + t • ((T k).z j - (T k).z i)
              have hftc : ((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖ =
                  ∫ t in (0 : ℝ)..1, ⟪gradient ψ (γ t), facetNormal (T k) i j⟫ := by
                rw [hsi, hsj]
                have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
                    HasDerivAt (fun τ => ψ (γ τ))
                      ⟪gradient ψ (γ t), (T k).z j - (T k).z i⟫ t := fun t _ => by
                  have hγ : HasDerivAt γ ((T k).z j - (T k).z i) t := by
                    have h1 := (hasDerivAt_id t).smul_const ((T k).z j - (T k).z i)
                    rw [one_smul] at h1
                    simpa [γ] using h1.const_add ((T k).z i)
                  have hψg := (hψ_diff.differentiable (by simp) (γ t)).hasGradientAt.hasFDerivAt
                  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
                    hψg.comp_hasDerivAt t hγ
                have hcont_d : Continuous (fun t => ⟪gradient ψ (γ t), (T k).z j - (T k).z i⟫) :=
                  (hgradψ_diff.continuous.comp (continuous_const.add
                    (continuous_id.smul continuous_const))).inner continuous_const
                have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
                  (hcont_d.intervalIntegrable 0 1)
                have hγ0 : γ 0 = (T k).z i := by simp [γ]
                have hγ1 : γ 1 = (T k).z j := by simp [γ]
                rw [hγ0, hγ1] at hsub_eq
                rw [← hsub_eq, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun t _ => ?_
                unfold facetNormal
                rw [real_inner_smul_right]
              -- Pointwise squared bound (`eq:squared-bound`, `fourestimates.tex:312`)
              have hsq_bound : ∀ y ∈ laguerreFacet S.Ω (T k) (w k) i j,
                  (((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖) ^ 2 ≤
                    ⟪a y, facetNormal (T k) i j⟫ ^ 2 + c_ψ * r k := by
                intro y hy
                have hnf_norm : ‖facetNormal (T k) i j‖ = 1 :=
                  (isOutwardUnitNormal_laguerreCell_facet (T k) (w k) hij hy).1
                have hdiff_le : |((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖ -
                    ⟪a y, facetNormal (T k) i j⟫| ≤ L₂ * Lam * r k := by
                  rw [hftc]
                  have hconst_int : ⟪a y, facetNormal (T k) i j⟫ =
                      ∫ _ in (0 : ℝ)..1, ⟪a y, facetNormal (T k) i j⟫ := by simp
                  have hcont_γ : Continuous (fun t =>
                      ⟪gradient ψ (γ t), facetNormal (T k) i j⟫) :=
                    (hgradψ_diff.continuous.comp (continuous_const.add
                      (continuous_id.smul continuous_const))).inner continuous_const
                  rw [hconst_int, ← intervalIntegral.integral_sub
                    (hcont_γ.intervalIntegrable 0 1) intervalIntegrable_const]
                  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := (0 : ℝ)) (b := 1) (C := L₂ * Lam * r k)
                    (f := fun t => ⟪gradient ψ (γ t), facetNormal (T k) i j⟫ -
                      ⟪a y, facetNormal (T k) i j⟫) fun t ht => by
                    rw [Set.uIoc_of_le zero_le_one] at ht
                    rw [Real.norm_eq_abs, ← inner_sub_left]
                    have hdist_γ : dist (γ t) (transportMapExt S.Ω φ y) ≤ Lam * r k := by
                      have hzi : dist ((T k).z i) (transportMapExt S.Ω φ y) ≤ Lam * r k := by
                        rw [← transportMapExt_pulledBackSeed_of_mem_interior S hφ_cont hR hxi_int,
                            dist_eq_norm]
                        exact (transportMapExt_lipschitz_on_Ω S hφ_cont hR
                          (hseed_mem k i) hy.1.1).trans
                          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hr_bd k i y hy.1)
                            hLam_pos.le)
                      have hzj : dist ((T k).z j) (transportMapExt S.Ω φ y) ≤ Lam * r k := by
                        rw [← transportMapExt_pulledBackSeed_of_mem_interior S hφ_cont hR hxj_int,
                            dist_eq_norm]
                        exact (transportMapExt_lipschitz_on_Ω S hφ_cont hR
                          (hseed_mem k j) hy.2.1).trans
                          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hr_bd k j y hy.2)
                            hLam_pos.le)
                      have hγ_seg : γ t ∈ segment ℝ ((T k).z i) ((T k).z j) := by
                        refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1.le, sub_add_cancel 1 t, ?_⟩
                        dsimp [γ]; module
                      exact Metric.mem_closedBall.mp
                        ((convex_closedBall (transportMapExt S.Ω φ y) (Lam * r k)).segment_subset
                          (Metric.mem_closedBall.mpr hzi) (Metric.mem_closedBall.mpr hzj) hγ_seg)
                    calc
                      |⟪gradient ψ (γ t) - a y, facetNormal (T k) i j⟫|
                        ≤ ‖gradient ψ (γ t) - a y‖ * ‖facetNormal (T k) i j‖ :=
                          abs_real_inner_le_norm _ _
                      _ = dist (gradient ψ (γ t)) (gradient ψ (transportMapExt S.Ω φ y)) := by
                          rw [hnf_norm, mul_one, ← dist_eq_norm]
                      _ ≤ L₂ * dist (γ t) (transportMapExt S.Ω φ y) :=
                          hgradψ_lip.dist_le_mul _ _
                      _ ≤ L₂ * (Lam * r k) :=
                          mul_le_mul_of_nonneg_left hdist_γ L₂.coe_nonneg
                      _ = L₂ * Lam * r k := by ring
                  simpa [Real.norm_eq_abs] using hnorm_int
                have hq_bd : |⟪a y, facetNormal (T k) i j⟫| ≤ M₁ := by
                  calc
                    |⟪a y, facetNormal (T k) i j⟫|
                      ≤ ‖a y‖ * ‖facetNormal (T k) i j‖ := abs_real_inner_le_norm _ _
                    _ = ‖gradient ψ (transportMapExt S.Ω φ y)‖ := by rw [hnf_norm, mul_one]
                    _ ≤ M₁ := hM₁ _
                have hp_bd : |((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖| ≤ M₁ := by
                  rw [hftc]
                  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := (0 : ℝ)) (b := 1) (C := M₁)
                    (f := fun t => ⟪gradient ψ (γ t), facetNormal (T k) i j⟫) fun t _ => by
                    rw [Real.norm_eq_abs]
                    calc
                      |⟪gradient ψ (γ t), facetNormal (T k) i j⟫|
                        ≤ ‖gradient ψ (γ t)‖ * ‖facetNormal (T k) i j‖ := abs_real_inner_le_norm _ _
                      _ ≤ M₁ := by rw [hnf_norm, mul_one]; exact hM₁ _
                  simpa [Real.norm_eq_abs] using hnorm_int
                set p := ((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖
                set q := ⟪a y, facetNormal (T k) i j⟫
                have hdiff_sq : |p ^ 2 - q ^ 2| ≤ c_ψ * r k := by
                  have hfac : p ^ 2 - q ^ 2 = (p - q) * (p + q) := by ring
                  rw [hfac, abs_mul]
                  calc
                    |p - q| * |p + q|
                      ≤ (L₂ * Lam * r k) * (2 * M₁) :=
                        mul_le_mul hdiff_le ((abs_add_le p q).trans (by linarith))
                          (abs_nonneg _) (by positivity)
                    _ = c_ψ * r k := by dsimp [c_ψ]; ring
                linarith [(abs_le.mp hdiff_sq).2]
              -- Integrate `S.ρ y * ‖z^j - z^i‖ * hsq_bound` over `F^{ij}` (where `ζ y = 1`)
              have hfin_fac : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
                  (laguerreFacet S.Ω (T k) (w k) i j) < ⊤ :=
                (measure_mono (laguerreFacet_subset_frontier_laguerreCell (T k) (w k) hij)).trans_lt
                  (ext_gauss_green_convex (isCompact_laguerreCell S (T k) (w k) i)
                    (convex_laguerreCell S.convex_Ω (T k) (w k) i)
                    (laguerreCell_interior_nonempty S (T k) (hw k) i)).1
              have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                  (laguerreFacet S.Ω (T k) (w k) i j)) := ⟨by simpa using hfin_fac⟩
              have hint_ρ : IntegrableOn S.ρ (laguerreFacet S.Ω (T k) (w k) i j)
                  (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                have hsub_fac : laguerreFacet S.Ω (T k) (w k) i j ⊆ S.Ω := fun _ hy => hy.1.1
                refine Integrable.mono' (integrable_const S.rhoMax)
                  ((S.continuousOn_ρ.mono hsub_fac).aestronglyMeasurable hmeas_fac) ?_
                filter_upwards [ae_restrict_mem hmeas_fac] with y hy
                rw [Real.norm_eq_abs, abs_of_pos (S.pos_ρ y hy.1.1)]
                exact S.le_rhoMax hy.1.1
              have hint_ζa : IntegrableOn (fun y => ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2)
                  (laguerreFacet S.Ω (T k) (w k) i j)
                  (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                have hcont_f : Continuous
                    (fun y => ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2) := by
                  have hsum : (fun y => ζ y * S.ρ y * ⟪a y, facetNormal (T k) i j⟫ ^ 2) =
                      fun y => ∑ p : Fin d, ∑ q : Fin d,
                        (ζ y * S.ρ y * (a y).ofLp p * (a y).ofLp q) *
                          ((facetNormal (T k) i j).ofLp p * (facetNormal (T k) i j).ofLp q) := by
                    ext y
                    rw [PiLp.inner_apply, sq, Finset.sum_mul]
                    simp_rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                      simp only [RCLike.inner_apply, conj_trivial]; ring
                  rw [hsum]
                  exact continuous_finsetSum Finset.univ fun p _ =>
                    continuous_finsetSum Finset.univ fun q _ =>
                      (hζa_cont p q).mul continuous_const
                obtain ⟨C, hC⟩ := hcont_f.bounded_above_of_compact_support
                  (hζρ_supp.mul_right)
                exact Integrable.mono' (integrable_const C) hcont_f.aestronglyMeasurable
                  (ae_of_all _ fun y => hC y)
              have hint_ζρ : IntegrableOn (fun y => ζ y * S.ρ y)
                  (laguerreFacet S.Ω (T k) (w k) i j)
                  (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                obtain ⟨C, hC⟩ := hζρ_cont.bounded_above_of_compact_support hζρ_supp
                exact Integrable.mono' (integrable_const C) hζρ_cont.aestronglyMeasurable
                  (ae_of_all _ fun y => hC y)
              have hlhs_eq :
                  transmissibility S (T k) (w k) i j * ((s k).toFun j - (s k).toFun i) ^ 2 =
                  ‖(T k).z j - (T k).z i‖ *
                    ∫ y in laguerreFacet S.Ω (T k) (w k) i j,
                      S.ρ y * (((s k).toFun j - (s k).toFun i) / ‖(T k).z j - (T k).z i‖) ^ 2
                      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                unfold transmissibility facetMass
                simp only [hij, ↓reduceIte, integral_mul_const]
                field_simp [hdz_pos.ne']
              rw [hlhs_eq]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [← integral_const_mul, ← integral_add hint_ζa (hint_ζρ.const_mul (c_ψ * r k))]
              refine setIntegral_mono_on (hint_ρ.mul_const _)
                (hint_ζa.add (hint_ζρ.const_mul _)) hmeas_fac fun y hy => ?_
              have hζ1 : ζ y = 1 := hζ_one y ⟨hy.1.1, hbd y hy⟩
              rw [hζ1, one_mul]
              have h1 := mul_le_mul_of_nonneg_left (hsq_bound y hy) (S.pos_ρ y hy.1.1).le
              linarith
            · -- Empty facet: LHS = 0, RHS ≥ 0
              rw [Set.not_nonempty_iff_eq_empty] at hne
              simp [transmissibility, facetMass, hne]
      -- Take `limsup` in `ℝ≥0∞`
      set Lη : ℝ := ∫ x in interior S.Ω,
        ζ x * S.ρ x * ⟪a x, Matrix.toEuclideanLin (hessianMatrix φ x) (a x)⟫ ∂volume
      have hRT_tend : Tendsto (fun k => Rk k + c_ψ * r k * Trk k) atTop (𝓝 Lη) := by
        simpa [add_zero] using hRk_tend.add hTrk_tend
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hRT_tend (ε : ℝ) hε_pos
      have hdom_enn : ∀ᶠ k in atTop,
          ENNReal.ofReal (graphEnergy S (T k) (w k) (s k)) ≤
            (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) +
              ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (s k).toFun η) := by
        filter_upwards [hinterior_dom, eventually_ge_atTop M] with k hk hkm
        have hlt := hM k hkm
        rw [Real.dist_eq] at hlt
        have hRT_le : Rk k + c_ψ * r k * Trk k ≤ Q.form ⟨_, hu⟩ + (ε : ℝ) := by
          linarith [(abs_lt.mp hlt).2, hlim_le_Q]
        calc
          ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))
            ≤ ENNReal.ofReal ((Q.form ⟨_, hu⟩ + (ε : ℝ)) +
                boundaryLayerEnergy S (T k) (w k) (s k).toFun η) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ ≤ ENNReal.ofReal (Q.form ⟨_, hu⟩ + (ε : ℝ)) +
                ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (s k).toFun η) :=
              ENNReal.ofReal_add_le
          _ = (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) +
                ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (s k).toFun η) := by
              rw [ENNReal.ofReal_add (Q.nonneg ⟨_, hu⟩) hε_pos.le, ENNReal.ofReal_coe_nnreal]
      have hmap := Monotone.map_limsup_of_continuousAt (F := atTop)
        (f := fun x : ℝ≥0∞ => (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) + x)
        (fun _ _ h => add_le_add le_rfl h)
        (fun k => ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (s k).toFun η))
        (by fun_prop : Continuous
          (fun x : ℝ≥0∞ => (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) + x)).continuousAt
      calc
        limsup (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))) atTop
          ≤ limsup (fun k => (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) +
              ENNReal.ofReal (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop :=
            limsup_le_limsup hdom_enn
        _ = (ENNReal.ofReal (Q.form ⟨_, hu⟩) + (ε : ℝ≥0∞)) +
              limsup (fun k => ENNReal.ofReal
                (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop := hmap.symm
        _ = (ENNReal.ofReal (Q.form ⟨_, hu⟩) +
              limsup (fun k => ENNReal.ofReal
                (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop) + (ε : ℝ≥0∞) := by
            ac_rfl
    -- Let `η ↓ 0` using `lem_sample_geometry` Part 2
    have hbl_tend : Tendsto (fun η : ℝ =>
        limsup (fun k => ENNReal.ofReal
          (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop) (𝓝[>] 0) (𝓝 0) := by
      have h2 := hsg.2.2 zero_lt_one (by positivity : (0 : ℝ) ≤ Lψ * Lam)
        (ψ ∘ transportMapExt S.Ω φ)
        (fun x y hseg => hu_lip x (hseg (left_mem_segment ℝ x y)).1 y
          (hseg (right_mem_segment ℝ x y)).1)
        (fun k => (s k).toFun)
        (fun k i _ => by
          dsimp [s]
          rw [pulledBackSeed_sub_const S hφ_cont (φ x₀)])
      refine h2.congr fun η => ?_
      congr 1; ext k; congr 1
      dsimp [w']
      exact boundaryLayerEnergy_sub_const S (T k) (w k)
        (discreteBrenierPotential (T k) (w k) x₀) (s k).toFun η
    have hlim_bl : Tendsto (fun η : ℝ =>
        ENNReal.ofReal (Q.form ⟨_, hu⟩) +
          limsup (fun k => ENNReal.ofReal
            (boundaryLayerEnergy S (T k) (w k) (s k).toFun η)) atTop)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Q.form ⟨_, hu⟩))) := by
      simpa [add_zero] using tendsto_const_nhds.add hbl_tend
    refine ge_of_tendsto hlim_bl ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact hη_bound η hη

end SmoothRecoveryUpper

/-! ## Section 6: Diagonal Extraction for Arbitrary `u ∈ H¹(Ω)` -/

section DiagonalRecovery

/-- Bound `Q.form w ≤ (lam⁻¹ * ρ_+) * ‖⟨w⟩‖_{H¹}^2` and continuity of `Q.form` on `SobolevH1 S`. -/
lemma regularQuadraticForm_le_sobolevH1_norm_sq {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (w : (regularQuadraticForm S hφ_cont hR).domain) :
    (regularQuadraticForm S hφ_cont hR).form w ≤
      (lam⁻¹ * S.rhoMax) * ‖(⟨w⟩ : SobolevH1 S)‖ ^ 2 := by
  have hreg := (ext_distHessian_twoSided_regularity S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
    hφ_cont hR).2.2.1
  have hae : ∀ᵐ x ∂S.μ, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ v‖ ≤ lam⁻¹ * ‖v‖ := by
    rw [S.volume_restrict_interior_eq] at hreg
    exact (S.ae_μ_iff_ae_volume_Ω.mpr hreg).mono fun x hx =>
      (matrix_inv_props_of_loewner_ge hR.lam_pos hx.1 hx.2.1).2.2
  have hwg_μ : MemLp (weakGrad S w) 2 S.μ := S.memLp_μ_of_memLp_volume (Lp.memLp _)
  have hint_norm : Integrable (fun x => lam⁻¹ * ‖weakGrad S w x‖ ^ 2) S.μ := by
    have h1 := (hwg_μ.norm.integrable_mul hwg_μ.norm).const_mul lam⁻¹
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, sq]
  have hle_μ : (regularQuadraticForm S hφ_cont hR).form w ≤
      lam⁻¹ * ∫ x, ‖weakGrad S w x‖ ^ 2 ∂S.μ := by
    change ∫ x, ⟪weakGrad S w x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S w x)⟫
        ∂S.μ ≤ _
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ hint_norm ?_
    · exact ellipticIntegrable S (fun x => (hessianMatrix φ x)⁻¹)
        (fun i j => ((Matrix.measurable_iff.mp
          (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) i j).aestronglyMeasurable)
        ⟨lam⁻¹, inv_nonneg.mpr hR.lam_pos.le, hae⟩ w w
    · filter_upwards [hae] with x hx
      calc
        ⟪weakGrad S w x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S w x)⟫
          ≤ |⟪weakGrad S w x, Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S w x)⟫| :=
            le_abs_self _
        _ ≤ ‖weakGrad S w x‖ * ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ (weakGrad S w x)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖weakGrad S w x‖ * (lam⁻¹ * ‖weakGrad S w x‖) :=
            mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
        _ = lam⁻¹ * ‖weakGrad S w x‖ ^ 2 := by ring
  have hμ_vol : ∫ x, ‖weakGrad S w x‖ ^ 2 ∂S.μ ≤
      S.rhoMax * ∫ x in S.Ω, ‖weakGrad S w x‖ ^ 2 ∂volume := by
    have h1 : (∫⁻ x, ENNReal.ofReal (‖weakGrad S w x‖ ^ 2) ∂S.μ) ≤
        ENNReal.ofReal S.rhoMax * ∫⁻ x in S.Ω, ENNReal.ofReal (‖weakGrad S w x‖ ^ 2) ∂volume := by
      have := lintegral_mono' S.μ_le_rhoMax_mul_volume le_rfl
        (f := fun x => ENNReal.ofReal (‖weakGrad S w x‖ ^ 2))
      simpa [lintegral_smul_measure] using this
    have hint_lhs : Integrable (fun x => ‖weakGrad S w x‖ ^ 2) S.μ :=
      (hwg_μ.norm.integrable_mul hwg_μ.norm).congr (ae_of_all _ fun x => by simp [Pi.mul_apply, sq])
    have hint_rhs : IntegrableOn (fun x => ‖weakGrad S w x‖ ^ 2) S.Ω volume :=
      ((Lp.memLp (weakGrad S w)).norm.integrable_mul (Lp.memLp (weakGrad S w)).norm).congr
        (ae_of_all _ fun x => by simp [Pi.mul_apply, sq])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul S.rhoMax_pos.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.rhoMax_pos.le
      (setIntegral_nonneg S.measurableSet_Ω fun _ _ => sq_nonneg _))).mp h1
  have hvol_grad : ∫ x in S.Ω, ‖weakGrad S w x‖ ^ 2 ∂volume = ‖weakGrad S w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => (real_inner_self_eq_norm_sq _).symm)
  have hgrad_le_H1 : ‖weakGrad S w‖ ^ 2 ≤ ‖(⟨w⟩ : SobolevH1 S)‖ ^ 2 := by
    rw [SobolevH1.norm_sq]
    linarith [setIntegral_nonneg (μ := volume) S.measurableSet_Ω fun x _ =>
      sq_nonneg ((w : Lp ℝ 2 S.μ) x)]
  calc
    (regularQuadraticForm S hφ_cont hR).form w
      ≤ lam⁻¹ * ∫ x, ‖weakGrad S w x‖ ^ 2 ∂S.μ := hle_μ
    _ ≤ lam⁻¹ * (S.rhoMax * ‖weakGrad S w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hvol_grad ▸ hμ_vol) (inv_nonneg.mpr hR.lam_pos.le)
    _ ≤ (lam⁻¹ * S.rhoMax) * ‖(⟨w⟩ : SobolevH1 S)‖ ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hgrad_le_H1
          (by have := S.rhoMax_pos; have := hR.lam_pos; positivity)

/-- Cauchy--Schwarz for any `NonnegQuadraticForm`: `|Q.polar a b| ≤ √(Q.form a) * √(Q.form b)`. -/
lemma abs_polar_le_sqrt_mul_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : NonnegQuadraticForm H) (a b : Q.domain) :
    |Q.polar a b| ≤ Real.sqrt (Q.form a) * Real.sqrt (Q.form b) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Q.form a + 2 * t * Q.polar a b + Q.form b := fun t => by
    have hnn := Q.nonneg (t • a + b)
    rw [← Q.polar_self, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Q.polar_self, Q.polar_self, Q.polar_symm b a] at hnn
    linarith
  have hsq : Q.polar a b ^ 2 ≤ Q.form a * Q.form b := by
    by_cases ha : Q.form a = 0
    · by_contra hgt
      push Not at hgt
      have hpne : Q.polar a b ≠ 0 := by
        intro h0; rw [h0, ha] at hgt; norm_num at hgt
      have h := hquad (-(Q.form b + 1) / (2 * Q.polar a b))
      rw [ha, mul_zero, zero_add] at h
      have hcalc : 2 * (-(Q.form b + 1) / (2 * Q.polar a b)) * Q.polar a b = -(Q.form b + 1) := by
        field_simp [hpne]
      linarith
    · have ha_pos : 0 < Q.form a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm ha)
      have h := hquad (-Q.polar a b / Q.form a)
      have hmul := mul_nonneg h ha_pos.le
      have hcalc : ((-Q.polar a b / Q.form a) ^ 2 * Q.form a +
          2 * (-Q.polar a b / Q.form a) * Q.polar a b + Q.form b) * Q.form a =
          Q.form a * Q.form b - Q.polar a b ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
  have hrt : (Real.sqrt (Q.form a) * Real.sqrt (Q.form b)) ^ 2 = Q.form a * Q.form b := by
    rw [mul_pow, Real.sq_sqrt (Q.nonneg a), Real.sq_sqrt (Q.nonneg b)]
  have hnn : 0 ≤ Real.sqrt (Q.form a) * Real.sqrt (Q.form b) := by positivity
  nlinarith [sq_abs (Q.polar a b), abs_nonneg (Q.polar a b)]

/-- `L²(μ)` norm is controlled by `SobolevH1 S` norm: `‖u‖_{L²(μ)} ≤ √ρ_+ ‖u‖_{H¹(Ω)}`. -/
lemma norm_Lp_le_sobolevH1_norm {d : ℕ} (S : SourceData d) (u : SobolevH1 S) :
    ‖(u.val : Lp ℝ 2 S.μ)‖ ≤ Real.sqrt S.rhoMax * ‖u‖ := by
  have h1 : (∫⁻ x, ENNReal.ofReal ((u.val : Lp ℝ 2 S.μ) x ^ 2) ∂S.μ) ≤
      ENNReal.ofReal S.rhoMax *
        ∫⁻ x in S.Ω, ENNReal.ofReal ((u.val : Lp ℝ 2 S.μ) x ^ 2) ∂volume := by
    have := lintegral_mono' S.μ_le_rhoMax_mul_volume le_rfl
      (f := fun x => ENNReal.ofReal ((u.val : Lp ℝ 2 S.μ) x ^ 2))
    simpa [lintegral_smul_measure] using this
  have hu_μ : MemLp (u.val : Lp ℝ 2 S.μ) 2 S.μ := Lp.memLp _
  have hu_vol : MemLp (u.val : Lp ℝ 2 S.μ) 2 (volume.restrict S.Ω) := S.memLp_volume_of_memLp_μ hu_μ
  have hint_μ : Integrable (fun x => (u.val : Lp ℝ 2 S.μ) x ^ 2) S.μ :=
    (hu_μ.integrable_mul hu_μ).congr (ae_of_all _ fun x => (sq _).symm)
  have hint_vol : IntegrableOn (fun x => (u.val : Lp ℝ 2 S.μ) x ^ 2) S.Ω volume :=
    (hu_vol.integrable_mul hu_vol).congr (ae_of_all _ fun x => (sq _).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_μ (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_vol (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul S.rhoMax_pos.le] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.rhoMax_pos.le
    (setIntegral_nonneg S.measurableSet_Ω fun _ _ => sq_nonneg _))).mp h1
  have hlhs : ‖(u.val : Lp ℝ 2 S.μ)‖ ^ 2 = ∫ x, (u.val : Lp ℝ 2 S.μ) x ^ 2 ∂S.μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => by simp [sq])
  have hrhs : ∫ x in S.Ω, (u.val : Lp ℝ 2 S.μ) x ^ 2 ∂volume ≤ ‖u‖ ^ 2 := by
    rw [SobolevH1.norm_sq]
    linarith [sq_nonneg ‖weakGrad S u.val‖]
  have hsq : ‖(u.val : Lp ℝ 2 S.μ)‖ ^ 2 ≤ (Real.sqrt S.rhoMax * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt S.rhoMax_pos.le, hlhs]
    exact h2.trans (mul_le_mul_of_nonneg_left hrhs S.rhoMax_pos.le)
  have hnn : 0 ≤ Real.sqrt S.rhoMax * ‖u‖ := by positivity
  nlinarith [norm_nonneg (u.val : Lp ℝ 2 S.μ)]

/-- Strictly increasing sequence `N m ≥ K m` for diagonal extraction. -/
private def diagThreshold (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => K 0
  | m + 1 => max (diagThreshold K m + 1) (K (m + 1))

private lemma strictMono_diagThreshold (K : ℕ → ℕ) : StrictMono (diagThreshold K) :=
  strictMono_nat_of_lt_succ fun m =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (diagThreshold K m)) (le_max_left _ _)

private lemma le_diagThreshold (K : ℕ → ℕ) (m : ℕ) : K m ≤ diagThreshold K m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

/-- Abstract diagonal extraction over an opaque `NonnegQuadraticForm (Lp ℝ 2 S.μ)` bounded by
`C * ‖toH1 v‖²`, keeping `regularQuadraticForm` completely folded during elaboration. -/
private theorem lem_recovery_diag_aux {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ) (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    (Q : NonnegQuadraticForm (Lp ℝ 2 S.μ))
    (toH1 : Q.domain →ₗ[ℝ] SobolevH1 S)
    (htoH1_val : ∀ v : Q.domain, ((toH1 v).val : Lp ℝ 2 S.μ) = (v : Lp ℝ 2 S.μ))
    {C : ℝ} (hC_nn : 0 ≤ C) (hQ_le : ∀ v : Q.domain, Q.form v ≤ C * ‖toH1 v‖ ^ 2)
    (hdense_rec : ∀ u : SobolevH1 S, ∀ ε > 0,
      ∃ (v : Q.domain) (s : ∀ k, WeightedVec (T k).m (T k).m_pos),
        ‖toH1 v - u‖ < ε ∧
        IsRecoverySeq (fun k => cellReconstruction S (T k) (w k) (hw k))
          (fun k => graphOp S (T k) (w k)) Q v s)
    (u : Q.domain) :
    ∃ s : ∀ k, WeightedVec (T k).m (T k).m_pos,
      IsRecoverySeq (fun k => cellReconstruction S (T k) (w k) (hw k))
        (fun k => graphOp S (T k) (w k)) Q u s := by
  let I := fun k => cellReconstruction S (T k) (w k) (hw k)
  let A := fun k => graphOp S (T k) (w k)
  have hchoose : ∀ m : ℕ, ∃ (v : Q.domain) (s : ∀ k, WeightedVec (T k).m (T k).m_pos),
      ‖toH1 v - toH1 u‖ < 1 / ((m : ℝ) + 1) ∧ IsRecoverySeq I A Q v s :=
    fun m => hdense_rec (toH1 u) (1 / ((m : ℝ) + 1)) (by positivity)
  choose um sm hum_close hsm_rec using hchoose
  have hKm : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K,
      ‖I k (sm m k) - (um m : Lp ℝ 2 S.μ)‖ < 1 / ((m : ℝ) + 1) ∧
      |⟪A k (sm m k), sm m k⟫ - Q.form (um m)| < 1 / ((m : ℝ) + 1) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hsm_rec m).1 _ hpos
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hsm_rec m).2 _ hpos
    refine ⟨max K₁ K₂, fun k hk => ⟨?_, ?_⟩⟩
    · simpa [dist_eq_norm] using hK₁ k (le_of_max_le_left hk)
    · simpa [Real.dist_eq] using hK₂ k (le_of_max_le_right hk)
  choose K hK using hKm
  let N : ℕ → ℕ := diagThreshold K
  have hN_mono : StrictMono N := strictMono_diagThreshold K
  have hK_le_N : ∀ m, K m ≤ N m := le_diagThreshold K
  have hm_le_N : ∀ m, m ≤ N m := hN_mono.id_le
  let idx : ℕ → ℕ := fun k =>
    ((Finset.range (k + 1)).filter (fun m => N m ≤ k)).sup id
  have hidx_le : ∀ k ≥ N 0, N (idx k) ≤ k := by
    intro k hk
    have hne : ((Finset.range (k + 1)).filter (fun m => N m ≤ k)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), hk⟩⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
    have hidx_eq : idx k = m := hmax
    rw [hidx_eq]
    exact (Finset.mem_filter.mp hm).2
  have hidx_ge : ∀ M k, N M ≤ k → M ≤ idx k := by
    intro M k hk
    have hM_mem : M ∈ (Finset.range (k + 1)).filter (fun m => N m ≤ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hm_le_N M).trans hk)), hk⟩
    exact Finset.le_sup (f := id) hM_mem
  have hidx_tend : Tendsto idx atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => ⟨N M, fun k hk => hidx_ge M k hk⟩
  have hum_H1 : Tendsto (fun m => toH1 (um m)) atTop (𝓝 (toH1 u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hum_close m).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hM)
  have hum_L2 : Tendsto (fun m => (um m : Lp ℝ 2 S.μ)) atTop (𝓝 (u : Lp ℝ 2 S.μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun m => Real.sqrt S.rhoMax * ‖toH1 (um m) - toH1 u‖)
      (Eventually.of_forall fun m => by
        rw [norm_norm]
        have hcoe : ((toH1 (um m - u)).val : Lp ℝ 2 S.μ) =
            (um m : Lp ℝ 2 S.μ) - (u : Lp ℝ 2 S.μ) := by
          rw [htoH1_val (um m - u), Submodule.coe_sub]
        rw [← hcoe, ← map_sub]
        exact norm_Lp_le_sobolevH1_norm S (toH1 (um m - u))) ?_
    simpa [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hum_H1).const_mul (Real.sqrt S.rhoMax)
  have hum_Q : Tendsto (fun m => Q.form (um m)) atTop (𝓝 (Q.form u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ m, ‖Q.form (um m) - Q.form u‖ ≤
        C * ‖toH1 (um m) - toH1 u‖ * (‖toH1 (um m)‖ + ‖toH1 u‖) := by
      intro m
      rw [Real.norm_eq_abs]
      have hpol : Q.form (um m) - Q.form u = Q.polar (um m - u) (um m + u) := by
        rw [map_sub, LinearMap.sub_apply, map_add, map_add, Q.polar_self, Q.polar_self,
            Q.polar_symm u (um m)]
        ring
      rw [hpol]
      have hcs := abs_polar_le_sqrt_mul_sqrt Q (um m - u) (um m + u)
      have h1 : Real.sqrt (Q.form (um m - u)) ≤ Real.sqrt C * ‖toH1 (um m) - toH1 u‖ := by
        have := Real.sqrt_le_sqrt (hQ_le (um m - u))
        rw [map_sub toH1, Real.sqrt_mul hC_nn, Real.sqrt_sq (norm_nonneg _)] at this
        exact this
      have h2 : Real.sqrt (Q.form (um m + u)) ≤ Real.sqrt C * ‖toH1 (um m) + toH1 u‖ := by
        have := Real.sqrt_le_sqrt (hQ_le (um m + u))
        rw [map_add toH1, Real.sqrt_mul hC_nn, Real.sqrt_sq (norm_nonneg _)] at this
        exact this
      calc
        |Q.polar (um m - u) (um m + u)|
          ≤ Real.sqrt (Q.form (um m - u)) * Real.sqrt (Q.form (um m + u)) := hcs
        _ ≤ (Real.sqrt C * ‖toH1 (um m) - toH1 u‖) *
              (Real.sqrt C * ‖toH1 (um m) + toH1 u‖) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt C) ^ 2 * ‖toH1 (um m) - toH1 u‖ * ‖toH1 (um m) + toH1 u‖ := by ring
        _ = C * ‖toH1 (um m) - toH1 u‖ * ‖toH1 (um m) + toH1 u‖ := by rw [Real.sq_sqrt hC_nn]
        _ ≤ C * ‖toH1 (um m) - toH1 u‖ * (‖toH1 (um m)‖ + ‖toH1 u‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    refine squeeze_zero_norm'
      (a := fun m => C * ‖toH1 (um m) - toH1 u‖ * (‖toH1 (um m)‖ + ‖toH1 u‖))
      (Eventually.of_forall fun m => by rw [norm_norm]; exact hbound m) ?_
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hum_H1).const_mul C).mul
      (hum_H1.norm.add (tendsto_const_nhds (x := ‖toH1 u‖)))
    simpa [mul_zero, zero_mul] using h1
  refine ⟨fun k => sm (idx k) k, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun k => (1 : ℝ) / ((idx k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hidx_tend
    refine squeeze_zero_norm'
      (a := fun k => 1 / ((idx k : ℝ) + 1) + ‖(um (idx k) : Lp ℝ 2 S.μ) - (u : Lp ℝ 2 S.μ)‖)
      ?_ ?_
    · refine eventually_atTop.mpr ⟨N 0, fun k hk => ?_⟩
      rw [norm_norm]
      have hk' : K (idx k) ≤ k := (hK_le_N (idx k)).trans (hidx_le k hk)
      calc
        ‖I k (sm (idx k) k) - (u : Lp ℝ 2 S.μ)‖
          = ‖(I k (sm (idx k) k) - (um (idx k) : Lp ℝ 2 S.μ)) +
              ((um (idx k) : Lp ℝ 2 S.μ) - (u : Lp ℝ 2 S.μ))‖ := by congr 1; abel
        _ ≤ ‖I k (sm (idx k) k) - (um (idx k) : Lp ℝ 2 S.μ)‖ +
              ‖(um (idx k) : Lp ℝ 2 S.μ) - (u : Lp ℝ 2 S.μ)‖ := norm_add_le _ _
        _ ≤ 1 / ((idx k : ℝ) + 1) + ‖(um (idx k) : Lp ℝ 2 S.μ) - (u : Lp ℝ 2 S.μ)‖ :=
            add_le_add (hK (idx k) k hk').1.le le_rfl
    · simpa [add_zero] using hinv.add ((tendsto_iff_norm_sub_tendsto_zero.mp hum_L2).comp hidx_tend)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun k => (1 : ℝ) / ((idx k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hidx_tend
    refine squeeze_zero_norm'
      (a := fun k => 1 / ((idx k : ℝ) + 1) + |Q.form (um (idx k)) - Q.form u|)
      ?_ ?_
    · refine eventually_atTop.mpr ⟨N 0, fun k hk => ?_⟩
      rw [norm_norm, Real.norm_eq_abs]
      have hk' : K (idx k) ≤ k := (hK_le_N (idx k)).trans (hidx_le k hk)
      have htri := abs_sub_le (⟪A k (sm (idx k) k), sm (idx k) k⟫) (Q.form (um (idx k))) (Q.form u)
      exact htri.trans (add_le_add (hK (idx k) k hk').2.le le_rfl)
    · have hQ' : Tendsto (fun k => |Q.form (um (idx k)) - Q.form u|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs, Function.comp_def] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hum_Q).comp hidx_tend
      simpa [add_zero] using hinv.add hQ'

/-- Diagonal extraction (`fourestimates.tex:332-336`): given recovery sequences on a dense subset
of `SobolevH1 S`, every `u ∈ Q.domain` admits a recovery sequence. -/
theorem lem_recovery_diag {d : ℕ} [NeZero d] (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ) (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ S.Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam)
    (hdense_rec : ∀ u : SobolevH1 S, ∀ ε > 0,
      ∃ (v : (regularQuadraticForm S hφ_cont hR).domain)
        (s : ∀ k, WeightedVec (T k).m (T k).m_pos),
        ‖(⟨v⟩ : SobolevH1 S) - u‖ < ε ∧
        IsRecoverySeq (fun k => cellReconstruction S (T k) (w k) (hw k))
          (fun k => graphOp S (T k) (w k)) (regularQuadraticForm S hφ_cont hR) v s)
    (u : (regularQuadraticForm S hφ_cont hR).domain) :
    ∃ s : ∀ k, WeightedVec (T k).m (T k).m_pos,
      IsRecoverySeq (fun k => cellReconstruction S (T k) (w k) (hw k))
        (fun k => graphOp S (T k) (w k)) (regularQuadraticForm S hφ_cont hR) u s :=
  lem_recovery_diag_aux S T w hw (regularQuadraticForm S hφ_cont hR)
    { toFun := fun v => ⟨v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ => rfl)
    (mul_nonneg (inv_nonneg.mpr hR.lam_pos.le) S.rhoMax_pos.le)
    (regularQuadraticForm_le_sobolevH1_norm_sq S hφ_cont hR)
    hdense_rec u

end DiagonalRecovery

/-! ## Section 7: Main Theorem (`lem_recovery`) -/

section MainTheorem

/-- **Lemma 3.6 (`lem:recovery` (a) and (b), `sections/fourestimates.tex:288-294`).**
Assume `(H1)`, `(H2)`, and `(R)`:
- (a) for every `ψ ∈ C_c^∞(ℝ^d)`, `u = ψ ∘ T` lies in `H¹(Ω)` and the pulled-back seed samples
  `s_k^i = (ψ ∘ T)(x_k^i)` form a recovery sequence for `u`;
- (b) the functions `ψ ∘ T` (`ψ ∈ C_c^∞(ℝ^d)`) are dense in `SobolevH1 S`, and every
  `u ∈ H¹(Ω)` admits a recovery sequence. -/
theorem lem_recovery {d : ℕ} [NeZero d]
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ k, Fin (T k).n → ℝ)
    (hw : ∀ k, IsDiscreteKantorovichPotential S (T k) (w k))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun k => (T k).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {lam Lam : ℝ} (hR : RegularTransportBounds S.Ω φ lam Lam) :
    let hφ_cont := (hφ.continuous hY hν).continuousOn
    let Q := regularQuadraticForm S hφ_cont hR
    (∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
        (hψ_supp : HasCompactSupport ψ),
      ∃ hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ Q.domain,
        IsRecoverySeq
          (fun k => cellReconstruction S (T k) (w k) (hw k))
          (fun k => graphOp S (T k) (w k))
          Q
          ⟨_, hu⟩
          (fun k => ⟨fun i => (ψ ∘ transportMapExt S.Ω φ)
            (pulledBackSeed S.Ω φ ((T k).z i))⟩)) ∧
    (∀ u : SobolevH1 S, ∀ ε > 0,
      ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
        (hψ_supp : HasCompactSupport ψ)
        (hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ sobolevH1 S),
        ‖(⟨⟨_, hu⟩⟩ : SobolevH1 S) - u‖ < ε) ∧
    (∀ u : Q.domain, ∃ s : ∀ k, WeightedVec (T k).m (T k).m_pos,
      IsRecoverySeq
        (fun k => cellReconstruction S (T k) (w k) (hw k))
        (fun k => graphOp S (T k) (w k))
        Q u s) := by
  dsimp only
  let hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  let Q := regularQuadraticForm S hφ_cont hR
  have hrec_smooth : ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
      (hψ_supp : HasCompactSupport ψ),
      ∃ hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ Q.domain,
        IsRecoverySeq
          (fun k => cellReconstruction S (T k) (w k) (hw k))
          (fun k => graphOp S (T k) (w k))
          Q
          ⟨_, hu⟩
          (fun k => ⟨fun i => (ψ ∘ transportMapExt S.Ω φ)
            (pulledBackSeed S.Ω φ ((T k).z i))⟩) := by
    intro ψ hψ_diff hψ_supp
    obtain ⟨hu, hL2, hlimsup⟩ :=
      lem_recovery_smooth_upper S hY T w hw hν hH2 hφ hR ψ hψ_diff hψ_supp
    refine ⟨hu, hL2, ?_⟩
    let s : ∀ k, WeightedVec (T k).m (T k).m_pos :=
      fun k => ⟨fun i => (ψ ∘ transportMapExt S.Ω φ) (pulledBackSeed S.Ω φ ((T k).z i))⟩
    let uLp : Lp ℝ 2 S.μ := (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp
    have hweak : Tendsto
        (fun k => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T k) (w k) (hw k) (s k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) uLp)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 2 S.μ)).continuous.tendsto uLp).comp hL2
    obtain ⟨hlb_a, hlb_b⟩ := lem_lower_bound S hY T w hw hν hH2 hφ s uLp hweak
    have hliminf : ENNReal.ofReal (Q.form ⟨uLp, hu⟩) ≤
        liminf (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))) atTop := by
      rw [hlb_b hR] at hlb_a
      have hQ_eq : (regularQuadraticForm S hφ_cont hR).toENNReal uLp =
          ENNReal.ofReal (Q.form ⟨uLp, hu⟩) := by
        unfold Framework.NonnegQuadraticForm.toENNReal
        split_ifs with h
        · rfl
        · exact absurd hu h
      rwa [hQ_eq] at hlb_a
    have hten_enn : Tendsto (fun k => ENNReal.ofReal (graphEnergy S (T k) (w k) (s k)))
        atTop (𝓝 (ENNReal.ofReal (Q.form ⟨uLp, hu⟩))) :=
      tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
    have hten_real : Tendsto (fun k => (ENNReal.ofReal (graphEnergy S (T k) (w k) (s k))).toReal)
        atTop (𝓝 (ENNReal.ofReal (Q.form ⟨uLp, hu⟩)).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hten_enn
    have hge_nn : ∀ k, 0 ≤ graphEnergy S (T k) (w k) (s k) := fun k => by
      rw [graphEnergy_eq_half_sum]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (transmissibility_nonneg S (T k) (w k) i j) (sq_nonneg _))
    refine hten_real.congr' (Eventually.of_forall fun k => ?_) |>.trans (by
      rw [ENNReal.toReal_ofReal (Q.nonneg ⟨uLp, hu⟩)])
    exact ENNReal.toReal_ofReal (hge_nn k)
  have hdense : ∀ u : SobolevH1 S, ∀ ε > 0,
      ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ)
        (hψ_supp : HasCompactSupport ψ)
        (hu : (memLp_comp_transportMapExt S hφ_cont hR hψ_diff hψ_supp).toLp ∈ sobolevH1 S),
        ‖(⟨⟨_, hu⟩⟩ : SobolevH1 S) - u‖ < ε :=
    fun u _ hε => lem_recovery_density S hφ_cont hR u hε
  refine ⟨hrec_smooth, hdense, ?_⟩
  intro u
  refine lem_recovery_diag S T w hw hφ_cont hR (fun v ε hε => ?_) u
  obtain ⟨ψ, hψ_diff, hψ_supp, hv, hclose⟩ := hdense v ε hε
  obtain ⟨hv', hrec⟩ := hrec_smooth ψ hψ_diff hψ_supp
  exact ⟨⟨_, hv'⟩, _, hclose, hrec⟩

end MainTheorem

end LaguerreLaplacian
