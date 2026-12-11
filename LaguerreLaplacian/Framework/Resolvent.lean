/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Variational
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Step 4 of `prop:convergence`: Shifted Resolvent, Self-Adjointness, and Norm Convergence

Implements Step 4 of `prop:convergence` (`appendices/framework.tex:51-56`) directly via Riesz
representation on the Hilbert space `FormDomain Q`:
- Constructs the continuum shifted resolvent `R = (1 + L)⁻¹` directly via `ι ∘L ι†` for the
  bounded inclusion `ι : FormDomain Q →L[ℝ] H` (using completeness of `FormDomain Q` from Step 1);
- Proves `R` is compact, positive, injective, with `‖R‖ ≤ 1`, and proves `IsSelfAdjoint L` and
  `HasCompactShiftedResolvent L` directly without external axioms;
- Constructs the discrete shifted resolvents `R_k = I_k ∘ (1 + A_k)⁻¹ ∘ I_k†` and proves
  strong convergence along weakly convergent inputs (`f_j ⇀ f ⟹ R_{φ j} f_j → R f`) and
  operator-norm convergence `‖R_k - R‖ → 0`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section ContinuumResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded inclusion `FormDomain Q →L[ℝ] H` of norm at most `1`. -/
noncomputable def formDomainInclusion (Q : NonnegQuadraticForm H) : FormDomain Q →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => (v.val : H)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by
      rw [one_mul]
      have hsq : ‖(v.val : H)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [v.norm_sq]
        linarith [Q.nonneg v.val]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

omit [CompleteSpace H] in
lemma formDomainInclusion_apply (Q : NonnegQuadraticForm H) (v : FormDomain Q) :
    formDomainInclusion Q v = (v.val : H) :=
  rfl

omit [CompleteSpace H] in
lemma formDomainInclusion_opNorm_le_one (Q : NonnegQuadraticForm H) :
    ‖formDomainInclusion Q‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The continuum shifted resolvent `R = (1 + L)⁻¹ : H →L[ℝ] H`, constructed directly via
`ι ∘L ι†` for `ι : FormDomain Q →L[ℝ] H`. -/
noncomputable def shiftedResolvent (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) :
    H →L[ℝ] H :=
  letI : CompleteSpace (FormDomain Q) := hClosed
  (formDomainInclusion Q).comp (formDomainInclusion Q).adjoint

/-- The lifted resolvent `ι† : H →L[ℝ] FormDomain Q`. -/
noncomputable def shiftedResolventDom (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) :
    H →L[ℝ] FormDomain Q :=
  letI : CompleteSpace (FormDomain Q) := hClosed
  (formDomainInclusion Q).adjoint

lemma shiftedResolvent_eq_inclusion_comp (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (f : H) :
    shiftedResolvent Q hClosed f = ((shiftedResolventDom Q hClosed f).val : H) :=
  rfl

lemma shiftedResolvent_mem_domain (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) (f : H) :
    shiftedResolvent Q hClosed f ∈ Q.domain :=
  (shiftedResolventDom Q hClosed f).val.2

lemma shiftedResolventDom_inner (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (f : H) (v : FormDomain Q) :
    ⟪shiftedResolventDom Q hClosed f, v⟫ = ⟪f, (v.val : H)⟫ := by
  have : CompleteSpace (FormDomain Q) := hClosed
  exact ContinuousLinearMap.adjoint_inner_left (formDomainInclusion Q) v f

lemma shiftedResolvent_weak_eq (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (f : H) (v : Q.domain) :
    ⟪shiftedResolvent Q hClosed f, (v : H)⟫ +
      Q.polar ⟨shiftedResolvent Q hClosed f, shiftedResolvent_mem_domain Q hClosed f⟩ v =
      ⟪f, (v : H)⟫ :=
  shiftedResolventDom_inner Q hClosed f ⟨v⟩

lemma shiftedResolvent_mem_opDomain (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) (f : H) :
    shiftedResolvent Q hClosed f ∈ (Q.associatedOperator hDense).domain := by
  rw [Q.mem_associatedOperator_domain_iff hDense]
  refine ⟨shiftedResolvent_mem_domain Q hClosed f, f - shiftedResolvent Q hClosed f, fun v => ?_⟩
  have h := shiftedResolvent_weak_eq Q hClosed f v
  rw [inner_sub_left]
  linarith

lemma shiftedResolvent_right_inv (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) (f : H) :
    shiftedResolvent Q hClosed f +
      Q.associatedOperator hDense
        ⟨shiftedResolvent Q hClosed f, shiftedResolvent_mem_opDomain Q hClosed hDense f⟩ = f := by
  have hL : Q.associatedOperator hDense
      ⟨shiftedResolvent Q hClosed f, shiftedResolvent_mem_opDomain Q hClosed hDense f⟩ =
      f - shiftedResolvent Q hClosed f := by
    rw [Q.associatedOperator_apply_iff hDense]
    intro v
    have h := shiftedResolvent_weak_eq Q hClosed f v
    rw [inner_sub_left]
    linarith
  rw [hL, add_sub_cancel]

lemma shiftedResolvent_left_inv (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) (u : (Q.associatedOperator hDense).domain) :
    shiftedResolvent Q hClosed ((u : H) + Q.associatedOperator hDense u) = u := by
  let uF : FormDomain Q := ⟨⟨u.1, Q.opDomain_le_domain u.2⟩⟩
  have hdom : shiftedResolventDom Q hClosed ((u : H) + Q.associatedOperator hDense u) = uF := by
    apply ext_inner_right ℝ
    intro v
    rw [shiftedResolventDom_inner, inner_add_left, FormDomain.inner_def]
    have hL :=
      (Q.associatedOperator_apply_iff hDense u (Q.associatedOperator hDense u)).mp rfl v.val
    rw [← hL]
  rw [shiftedResolvent_eq_inclusion_comp, hdom]

lemma shiftedResolvent_injective (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) :
    Function.Injective (shiftedResolvent Q hClosed) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hR := shiftedResolvent_right_inv Q hClosed hDense f
  have h0 : (⟨shiftedResolvent Q hClosed f, shiftedResolvent_mem_opDomain Q hClosed hDense f⟩ :
      (Q.associatedOperator hDense).domain) = 0 := Subtype.ext hf
  rw [h0, (Q.associatedOperator hDense).map_zero, add_zero, hf] at hR
  exact hR.symm

lemma shiftedResolvent_isPositive (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) :
    (shiftedResolvent Q hClosed).IsPositive := by
  have : CompleteSpace (FormDomain Q) := hClosed
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · change ⟪((shiftedResolventDom Q hClosed f).val : H), g⟫ =
      ⟪f, ((shiftedResolventDom Q hClosed g).val : H)⟫
    rw [real_inner_comm g ((shiftedResolventDom Q hClosed f).val : H), ← shiftedResolventDom_inner,
      real_inner_comm (shiftedResolventDom Q hClosed f), shiftedResolventDom_inner]
  · change 0 ≤ ⟪((shiftedResolventDom Q hClosed f).val : H), f⟫
    rw [real_inner_comm, ← shiftedResolventDom_inner]
    exact real_inner_self_nonneg

lemma shiftedResolventDom_norm_le (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) (f : H) :
    ‖shiftedResolventDom Q hClosed f‖ ≤ ‖f‖ := by
  have : CompleteSpace (FormDomain Q) := hClosed
  have hnorm : ‖(formDomainInclusion Q).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact formDomainInclusion_opNorm_le_one Q
  exact ((formDomainInclusion Q).adjoint.le_opNorm f).trans
    (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))

lemma shiftedResolvent_opNorm_le_one (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) :
    ‖shiftedResolvent Q hClosed‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, shiftedResolvent_eq_inclusion_comp]
  have h1 : ‖((shiftedResolventDom Q hClosed f).val : H)‖ ≤ ‖shiftedResolventDom Q hClosed f‖ := by
    have hsq : ‖((shiftedResolventDom Q hClosed f).val : H)‖ ^ 2 ≤
        ‖shiftedResolventDom Q hClosed f‖ ^ 2 := by
      rw [(shiftedResolventDom Q hClosed f).norm_sq]
      linarith [Q.nonneg (shiftedResolventDom Q hClosed f).val]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact h1.trans (shiftedResolventDom_norm_le Q hClosed f)

/-- `R f` uniquely minimizes `F(v) = (1/2) Q(v) + (1/2) ‖v‖^2 - ⟪f, v⟫` on `Q.domain`. -/
lemma shiftedResolvent_min_expand (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (f : H) (v : Q.domain) :
    (1 / 2 : ℝ) * Q.form v + (1 / 2 : ℝ) * ‖(v : H)‖ ^ 2 - ⟪f, (v : H)⟫ =
      ((1 / 2 : ℝ) * Q.form (shiftedResolventDom Q hClosed f).val +
        (1 / 2 : ℝ) * ‖shiftedResolvent Q hClosed f‖ ^ 2 -
        ⟪f, shiftedResolvent Q hClosed f⟫) +
      (1 / 2 : ℝ) * ‖(⟨v⟩ : FormDomain Q) - shiftedResolventDom Q hClosed f‖ ^ 2 := by
  let uF : FormDomain Q := shiftedResolventDom Q hClosed f
  have hdiff : ‖(⟨v⟩ : FormDomain Q) - uF‖ ^ 2 =
      ‖(⟨v⟩ : FormDomain Q)‖ ^ 2 - 2 * ⟪uF, (⟨v⟩ : FormDomain Q)⟫ + ‖uF‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h1 : ⟪uF, (⟨v⟩ : FormDomain Q)⟫ = ⟪f, (v : H)⟫ :=
    shiftedResolventDom_inner Q hClosed f ⟨v⟩
  have h2 : ‖uF‖ ^ 2 = ⟪f, shiftedResolvent Q hClosed f⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    exact shiftedResolventDom_inner Q hClosed f uF
  have hvn : ‖(⟨v⟩ : FormDomain Q)‖ ^ 2 = ‖(v : H)‖ ^ 2 + Q.form v := (⟨v⟩ : FormDomain Q).norm_sq
  have hun : ‖uF‖ ^ 2 = ‖shiftedResolvent Q hClosed f‖ ^ 2 + Q.form uF.val := uF.norm_sq
  linarith

/-- Self-adjointness of the associated unbounded operator `L = Q.associatedOperator hDense`
(Reed--Simon Thm. VIII.15, proved internally via Riesz representation on `FormDomain Q`). -/
lemma associatedOperator_isSelfAdjoint (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) :
    IsSelfAdjoint (Q.associatedOperator hDense) := by
  let L := Q.associatedOperator hDense
  have hL_dense : Dense (L.domain : Set H) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hD : x ∈ closure (Q.domain : Set H) := hDense x
    -- Every `v ∈ Q.domain` is approached in `FormDomain Q`? Better: `(L.domain)ᗮ = ⊥`!
    -- Wait: `closure L.domain = ⊤ ↔ L.domainᗮ = ⊥` in Hilbert space!
    have hbot : L.domainᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hRy_mem : shiftedResolvent Q hClosed y ∈ L.domain :=
        shiftedResolvent_mem_opDomain Q hClosed hDense y
      have h0 : ⟪y, shiftedResolvent Q hClosed y⟫ = 0 := by
        rw [real_inner_comm]
        exact hy _ hRy_mem
      have hdom0 : ‖shiftedResolventDom Q hClosed y‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, shiftedResolventDom_inner,
          ← shiftedResolvent_eq_inclusion_comp]
        exact h0
      have hR0 : shiftedResolvent Q hClosed y = 0 := by
        rw [shiftedResolvent_eq_inclusion_comp]
        have hdom_eq : shiftedResolventDom Q hClosed y = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hdom0)
        rw [hdom_eq]
        rfl
      exact shiftedResolvent_injective Q hClosed hDense (by simp [hR0])
    have htop : L.domain.topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr hbot
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  have hformal : L.IsFormalAdjoint L := by
    intro u v
    have hu :=
      (Q.associatedOperator_apply_iff hDense u (L u)).mp rfl ⟨v.1, Q.opDomain_le_domain v.2⟩
    have hv :=
      (Q.associatedOperator_apply_iff hDense v (L v)).mp rfl ⟨u.1, Q.opDomain_le_domain u.2⟩
    calc
      ⟪L u, (v : H)⟫ =
          Q.polar ⟨u.1, Q.opDomain_le_domain u.2⟩ ⟨v.1, Q.opDomain_le_domain v.2⟩ := hu.symm
      _ = Q.polar ⟨v.1, Q.opDomain_le_domain v.2⟩ ⟨u.1, Q.opDomain_le_domain u.2⟩ :=
          Q.polar_symm _ _
      _ = ⟪L v, (u : H)⟫ := hv
      _ = ⟪(u : H), L v⟫ := real_inner_comm _ _
  have hle : L ≤ L.adjoint := hformal.le_adjoint hL_dense
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ hle
  refine ⟨fun y hy => ?_, fun x y hxy => ?_⟩
  · let w : H := y + L.adjoint ⟨y, hy⟩
    let u : H := shiftedResolvent Q hClosed w
    have hu_mem : u ∈ L.domain := shiftedResolvent_mem_opDomain Q hClosed hDense w
    have hyu : y = u := by
      apply ext_inner_right ℝ
      intro f
      let x : H := shiftedResolvent Q hClosed f
      have hx_mem : x ∈ L.domain := shiftedResolvent_mem_opDomain Q hClosed hDense f
      have hfx : x + L ⟨x, hx_mem⟩ = f := shiftedResolvent_right_inv Q hClosed hDense f
      have hwu : u + L ⟨u, hu_mem⟩ = w := shiftedResolvent_right_inv Q hClosed hDense w
      have h1 : ⟪y, f⟫ = ⟪w, x⟫ := by
        rw [← hfx, inner_add_right, ← L.adjoint_isFormalAdjoint hL_dense ⟨y, hy⟩ ⟨x, hx_mem⟩,
          ← inner_add_left]
      have h2 : ⟪u, f⟫ = ⟪w, x⟫ := by
        rw [← hfx, inner_add_right, ← hformal ⟨u, hu_mem⟩ ⟨x, hx_mem⟩, ← inner_add_left, hwu]
      rw [h1, h2]
    exact hyu ▸ hu_mem
  · exact (hle.2 hxy.symm).symm

/-- Compactness of `shiftedResolvent Q hClosed` from sequential compactness of
`FormDomain Q ↪ H`. -/
lemma shiftedResolvent_isCompact
    {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed)
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k}
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    IsCompactOperator (shiftedResolvent Q hClosed) := by
  change IsCompactOperator (shiftedResolvent Q hClosed : H →ₗ[ℝ] H)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (shiftedResolvent Q hClosed : H →ₗ[ℝ] H) zero_lt_one]
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have happrox : ∀ j : ℕ, ∃ x ∈ Metric.closedBall (0 : H) 1,
      ‖y j - shiftedResolvent Q hClosed x‖ < 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      Metric.mem_closure_iff.mp (hy j) (1 / ((j : ℝ) + 1)) (by positivity)
    rcases hz_mem with ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simpa [dist_eq_norm] using hz_dist⟩
  choose x hx_ball hx_dist using happrox
  have hdom_bdd : ∀ j, ‖shiftedResolventDom Q hClosed (x j)‖ ≤ 1 := fun j =>
    (shiftedResolventDom_norm_le Q hClosed (x j)).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball j)
  obtain ⟨ψ, u, hψ_mono, hconv⟩ := compact_embedding hCompact hRecovery hdom_bdd
  have hy_conv : Tendsto (y ∘ ψ) atTop (𝓝 u) := by
    have hdiff : Tendsto (fun j => y (ψ j) - shiftedResolvent Q hClosed (x (ψ j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => 1 / ((ψ j : ℝ) + 1))
        (fun j => (hx_dist (ψ j)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hconv' : Tendsto (fun j => shiftedResolvent Q hClosed (x (ψ j))) atTop (𝓝 u) := hconv
    simpa [Function.comp_def] using hdiff.add hconv'
  refine ⟨u, isClosed_closure.mem_of_tendsto hy_conv (Eventually.of_forall fun j => hy (ψ j)),
    ψ, hψ_mono, hy_conv⟩

/-- `HasCompactShiftedResolvent L` follows directly from `shiftedResolvent`. -/
lemma hasCompactShiftedResolvent_of_estimates
    {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed) (hDense : Dense (Q.domain : Set H))
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k}
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    HasCompactShiftedResolvent (Q.associatedOperator hDense) :=
  ⟨shiftedResolvent Q hClosed,
    shiftedResolvent_isCompact hClosed hCompact hRecovery,
    fun f => ⟨shiftedResolvent_mem_opDomain Q hClosed hDense f,
      shiftedResolvent_right_inv Q hClosed hDense f⟩,
    fun u => shiftedResolvent_left_inv Q hClosed hDense u⟩

end ContinuumResolvent

section DiscreteResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section SingleSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The inverse `(1 + A)⁻¹ : F →ₗ[ℝ] F` for a positive operator `A` on finite-dimensional `F`. -/
noncomputable def invOneAdd {A : F →ₗ[ℝ] F} (hA : A.IsPositive) : F ≃ₗ[ℝ] F :=
  LinearEquiv.ofBijective (LinearMap.id (R := ℝ) (M := F) + A)
    (by
      have hinj : Function.Injective (LinearMap.id (R := ℝ) (M := F) + A) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have h0 : ⟪(LinearMap.id (R := ℝ) (M := F) + A) v, v⟫ = 0 := by rw [hv, inner_zero_left]
        rw [LinearMap.add_apply, LinearMap.id_apply, inner_add_left,
          real_inner_self_eq_norm_sq] at h0
        have hnn := hA.inner_nonneg_left v
        have hn0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        exact norm_eq_zero.mp hn0
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)

lemma invOneAdd_symm_eq {A : F →ₗ[ℝ] F} (hA : A.IsPositive) (v : F) :
    (invOneAdd hA).symm v + A ((invOneAdd hA).symm v) = v :=
  (invOneAdd hA).apply_symm_apply v

lemma invOneAdd_symm_apply_add {A : F →ₗ[ℝ] F} (hA : A.IsPositive) (v : F) :
    (invOneAdd hA).symm (v + A v) = v := by
  change (invOneAdd hA).symm ((invOneAdd hA) v) = v
  exact (invOneAdd hA).symm_apply_apply v

/-- Discrete shifted resolvent `R_N = I_N (1 + A_N)⁻¹ I_N† : H →L[ℝ] H`
(`appendices/framework.tex:54`). -/
noncomputable def discreteShiftedResolvent (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive) :
    H →L[ℝ] H :=
  I.toContinuousLinearMap.comp
    (((invOneAdd hA).symm.toLinearMap.toContinuousLinearMap).comp
      I.toContinuousLinearMap.adjoint)

/-- The discrete vector `v_N = (1 + A_N)⁻¹ I_N† f ∈ F` behind `R_N f = I_N v_N`. -/
noncomputable def discreteShiftedResolventVec (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (f : H) : F :=
  (invOneAdd hA).symm (I.toContinuousLinearMap.adjoint f)

lemma discreteShiftedResolvent_apply (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (f : H) :
    discreteShiftedResolvent I hA f = I (discreteShiftedResolventVec I hA f) :=
  rfl

lemma discreteShiftedResolventVec_eq (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (f : H) :
    discreteShiftedResolventVec I hA f + A (discreteShiftedResolventVec I hA f) =
      I.toContinuousLinearMap.adjoint f :=
  invOneAdd_symm_eq hA _

lemma discreteShiftedResolventVec_inner (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (f : H) (w : F) :
    ⟪discreteShiftedResolventVec I hA f, w⟫ +
      ⟪A (discreteShiftedResolventVec I hA f), w⟫ = ⟪f, I w⟫ := by
  rw [← inner_add_left, discreteShiftedResolventVec_eq, ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma discreteShiftedResolvent_isPositive (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive) :
    (discreteShiftedResolvent I hA).IsPositive := by
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · change ⟪discreteShiftedResolvent I hA f, g⟫ = ⟪f, discreteShiftedResolvent I hA g⟫
    rw [discreteShiftedResolvent_apply, discreteShiftedResolvent_apply]
    set vf := discreteShiftedResolventVec I hA f
    set vg := discreteShiftedResolventVec I hA g
    have h1 := discreteShiftedResolventVec_inner I hA f vg
    have h2 := discreteShiftedResolventVec_inner I hA g vf
    rw [real_inner_comm g (I vf), ← h2, ← h1,
      real_inner_comm vf vg, hA.isSymmetric vg vf, real_inner_comm (A vf) vg]
  · change 0 ≤ ⟪discreteShiftedResolvent I hA f, f⟫
    rw [discreteShiftedResolvent_apply]
    set vf := discreteShiftedResolventVec I hA f
    rw [real_inner_comm, ← discreteShiftedResolventVec_inner I hA f vf]
    exact add_nonneg real_inner_self_nonneg (hA.inner_nonneg_left vf)

lemma discreteShiftedResolvent_opNorm_le_one (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) :
    ‖discreteShiftedResolvent I hA‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, discreteShiftedResolvent_apply, I.norm_map]
  let vf := discreteShiftedResolventVec I hA f
  have h1 := discreteShiftedResolventVec_inner I hA f vf
  rw [real_inner_self_eq_norm_sq] at h1
  have hle : ‖vf‖ ^ 2 ≤ ‖f‖ * ‖vf‖ := by
    have hnn := hA.inner_nonneg_left vf
    have hcs : ⟪f, I vf⟫ ≤ ‖f‖ * ‖vf‖ := by
      rw [← I.norm_map vf]
      exact real_inner_le_norm f (I vf)
    linarith
  by_cases h0 : ‖vf‖ = 0
  · rw [h0]; exact norm_nonneg f
  · have hpos : 0 < ‖vf‖ := lt_of_le_of_ne (norm_nonneg vf) (Ne.symm h0)
    nlinarith

lemma discreteShiftedResolvent_isCompact (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) :
    IsCompactOperator (discreteShiftedResolvent I hA) := by
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ F) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := F)).mpr inferInstance
  have h1 : IsCompactOperator
      (I.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ F)) :=
    hid.clm_comp I.toContinuousLinearMap
  have h2 : IsCompactOperator
      ((I.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ F)).comp
        (((invOneAdd hA).symm.toLinearMap.toContinuousLinearMap).comp
          I.toContinuousLinearMap.adjoint)) :=
    h1.comp_clm _
  simpa [discreteShiftedResolvent] using h2

lemma discreteShiftedResolventVec_min (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (f : H) (w : F) :
    (1 / 2 : ℝ) * ⟪A (discreteShiftedResolventVec I hA f),
        discreteShiftedResolventVec I hA f⟫ +
      (1 / 2 : ℝ) * ‖discreteShiftedResolventVec I hA f‖ ^ 2 -
      ⟪f, I (discreteShiftedResolventVec I hA f)⟫ ≤
    (1 / 2 : ℝ) * ⟪A w, w⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪f, I w⟫ := by
  let v := discreteShiftedResolventVec I hA f
  have hdiff :
      ((1 / 2 : ℝ) * ⟪A w, w⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪f, I w⟫) -
      ((1 / 2 : ℝ) * ⟪A v, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪f, I v⟫) =
      (1 / 2 : ℝ) * ⟪A (w - v), w - v⟫ + (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
    have hv : ‖v‖ ^ 2 + ⟪A v, v⟫ = ⟪f, I v⟫ := by
      have h := discreteShiftedResolventVec_inner I hA f v
      rwa [real_inner_self_eq_norm_sq] at h
    have hw : ⟪v, w⟫ + ⟪A v, w⟫ = ⟪f, I w⟫ := discreteShiftedResolventVec_inner I hA f w
    have hsym : ⟪A w, v⟫ = ⟪A v, w⟫ := by rw [hA.isSymmetric w v, real_inner_comm]
    have hvw : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm v w
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, norm_sub_sq_real, hvw]
    linarith
  have h1 := hA.inner_nonneg_left (w - v)
  have h2 : 0 ≤ ‖w - v‖ ^ 2 := sq_nonneg _
  linarith

lemma discreteShiftedResolvent_apply_map (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) (v : F) :
    discreteShiftedResolvent I hA (I v) = I ((invOneAdd hA).symm v) := by
  rw [discreteShiftedResolvent_apply, discreteShiftedResolventVec]
  congr 1
  have hadj : I.toContinuousLinearMap.adjoint (I v) = v := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact I.inner_map_map v w
  rw [hadj]

lemma discreteShiftedResolvent_apply_orthogonal (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F}
    (hA : A.IsPositive) {w : H} (hw : w ∈ (LinearMap.range I.toLinearMap)ᗮ) :
    discreteShiftedResolvent I hA w = 0 := by
  have hadj : I.toContinuousLinearMap.adjoint w = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    change ⟪w, I v⟫ = 0
    rw [real_inner_comm]
    exact hw (I v) ⟨v, rfl⟩
  simp [discreteShiftedResolvent, hadj]

end SingleSpace

section ResolventConvergence

variable {E : ℕ → Type*}
variable [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
variable [∀ k, FiniteDimensional ℝ (E k)]

/-- Step 4a: Weakly convergent inputs `f_j ⇀ f` yield strongly convergent resolvents
`R_{φ j} f_j → R f` (`appendices/framework.tex:55`). -/
lemma discreteShiftedResolvent_tendsto_of_weak
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed)
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k} (hA_pos : ∀ k, (A k).IsPositive)
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hLower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)) (u : H),
        Tendsto (fun j => I (φ j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ j) (v j), v j⟫) atTop)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {f : ℕ → H} {f₀ : H}
    (hf : Tendsto (fun j => toWeakSpace ℝ H (f j)) atTop (𝓝 (toWeakSpace ℝ H f₀))) :
    Tendsto (fun j => discreteShiftedResolvent (I (φ j)) (hA_pos (φ j)) (f j)) atTop
      (𝓝 (shiftedResolvent Q hClosed f₀)) := by
  obtain ⟨Mf, hMf0, hMf⟩ := bounded_of_tendsto_weakSpace hf
  let v : ∀ j, E (φ j) := fun j =>
    discreteShiftedResolventVec (I (φ j)) (hA_pos (φ j)) (f j)
  have hv_bdd : ∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M := by
    refine ⟨Mf + Mf ^ 2, fun j => ?_⟩
    have h1 := discreteShiftedResolventVec_inner (I (φ j)) (hA_pos (φ j)) (f j) (v j)
    rw [real_inner_self_eq_norm_sq] at h1
    have hcs : ⟪f j, I (φ j) (v j)⟫ ≤ Mf * ‖v j‖ := by
      calc
        ⟪f j, I (φ j) (v j)⟫ ≤ ‖f j‖ * ‖I (φ j) (v j)‖ := real_inner_le_norm _ _
        _ = ‖f j‖ * ‖v j‖ := by rw [(I (φ j)).norm_map]
        _ ≤ Mf * ‖v j‖ := mul_le_mul_of_nonneg_right (hMf j) (norm_nonneg _)
    have hnn := (hA_pos (φ j)).inner_nonneg_left (v j)
    have hvn : ‖v j‖ ≤ Mf := by
      have hsq : ‖v j‖ ^ 2 ≤ Mf * ‖v j‖ := by linarith
      by_cases h0 : ‖v j‖ = 0
      · rw [h0]; exact hMf0
      · have hpos : 0 < ‖v j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hQ : ⟪A (φ j) (v j), v j⟫ ≤ Mf ^ 2 := by
      have h2 : ⟪A (φ j) (v j), v j⟫ ≤ Mf * ‖v j‖ := by linarith [sq_nonneg ‖v j‖]
      calc
        ⟪A (φ j) (v j), v j⟫ ≤ Mf * ‖v j‖ := h2
        _ ≤ Mf * Mf := mul_le_mul_of_nonneg_left hvn hMf0
        _ = Mf ^ 2 := (sq Mf).symm
    linarith
  refine tendsto_of_subseq_tendsto fun χ hχ => ?_
  obtain ⟨M, hM⟩ := hv_bdd
  obtain ⟨ψ, ustar, hψ_mono, hustar⟩ :=
    hCompact (φ ∘ χ) (hφ.comp hχ) (fun j => v (χ j)) ⟨M, fun j => hM (χ j)⟩
  let η : ℕ → ℕ := χ ∘ ψ
  have hη : Tendsto η atTop atTop := hχ.comp hψ_mono.tendsto_atTop
  have hφη : Tendsto (φ ∘ η) atTop atTop := hφ.comp hη
  have hustar' : Tendsto (fun j => I (φ (η j)) (v (η j))) atTop (𝓝 ustar) := hustar
  have hlow := hLower (φ ∘ η) hφη (fun j => v (η j)) ustar hustar'
  have hQstar_lt_top : Q.toENNReal ustar ≠ ⊤ := by
    have hbdd_en : ∀ j, ENNReal.ofReal ⟪A (φ (η j)) (v (η j)), v (η j)⟫ ≤ ENNReal.ofReal M :=
      fun j => ENNReal.ofReal_le_ofReal (by linarith [hM (η j), norm_nonneg (v (η j))])
    have hle : liminf (fun j => ENNReal.ofReal ⟪A (φ (η j)) (v (η j)), v (η j)⟫) atTop ≤
        ENNReal.ofReal M :=
      (Filter.liminf_le_liminf (Eventually.of_forall hbdd_en)).trans (by simp)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlow.trans hle)
  have hustar_mem : ustar ∈ Q.domain := by
    by_contra hnot
    simp [NonnegQuadraticForm.toENNReal, hnot] at hQstar_lt_top
  let ustarD : Q.domain := ⟨ustar, hustar_mem⟩
  -- Compare `ustarD` against `R f₀` using the variational principle
  let uR : Q.domain := (shiftedResolventDom Q hClosed f₀).val
  obtain ⟨s, hsI, hsQ⟩ := hRecovery uR
  have hf_sub : Tendsto (fun j => toWeakSpace ℝ H (f (η j))) atTop (𝓝 (toWeakSpace ℝ H f₀)) :=
    hf.comp hη
  have hinner_u : Tendsto (fun j => ⟪f (η j), I (φ (η j)) (v (η j))⟫) atTop (𝓝 ⟪f₀, ustar⟫) :=
    tendsto_inner_of_weak_strong hf_sub hustar'
  have hsI_sub : Tendsto (fun j => I (φ (η j)) (s (φ (η j)))) atTop (𝓝 (uR : H)) :=
    hsI.comp hφη
  have hsQ_sub : Tendsto (fun j => ⟪A (φ (η j)) (s (φ (η j))), s (φ (η j))⟫) atTop
      (𝓝 (Q.form uR)) := hsQ.comp hφη
  have hinner_s : Tendsto (fun j => ⟪f (η j), I (φ (η j)) (s (φ (η j)))⟫) atTop
      (𝓝 ⟪f₀, (uR : H)⟫) :=
    tendsto_inner_of_weak_strong hf_sub hsI_sub
  have hnorm_u : Tendsto (fun j => ‖v (η j)‖ ^ 2) atTop (𝓝 (‖ustar‖ ^ 2)) := by
    have h := (hustar'.norm).pow 2
    exact h.congr fun j => by rw [(I (φ (η j))).norm_map]
  have hnorm_s : Tendsto (fun j => ‖s (φ (η j))‖ ^ 2) atTop (𝓝 (‖(uR : H)‖ ^ 2)) := by
    have h := (hsI_sub.norm).pow 2
    exact h.congr fun j => by rw [(I (φ (η j))).norm_map]
  have hF_le :
      (1 / 2 : ℝ) * Q.form ustarD + (1 / 2 : ℝ) * ‖ustar‖ ^ 2 - ⟪f₀, ustar⟫ ≤
      (1 / 2 : ℝ) * Q.form uR + (1 / 2 : ℝ) * ‖(uR : H)‖ ^ 2 - ⟪f₀, (uR : H)⟫ := by
    by_contra hlt
    push Not at hlt
    set rhs : ℝ := Q.form uR + ‖(uR : H)‖ ^ 2 - ‖ustar‖ ^ 2 + 2 * (⟪f₀, ustar⟫ - ⟪f₀, (uR : H)⟫)
    have hrhs_lt : rhs < Q.form ustarD := by dsimp [rhs]; linarith
    set δ : ℝ := (Q.form ustarD - rhs) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hEv : ∀ᶠ j in atTop,
        ⟪A (φ (η j)) (v (η j)), v (η j)⟫ ≤ Q.form ustarD - δ := by
      have ht : Tendsto (fun j =>
          ⟪A (φ (η j)) (s (φ (η j))), s (φ (η j))⟫ +
          ‖s (φ (η j))‖ ^ 2 - ‖v (η j)‖ ^ 2 +
          2 * (⟪f (η j), I (φ (η j)) (v (η j))⟫ - ⟪f (η j), I (φ (η j)) (s (φ (η j)))⟫))
          atTop (𝓝 rhs) :=
        ((hsQ_sub.add hnorm_s).sub hnorm_u).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (hinner_u.sub hinner_s))
      have hlt2 : rhs < Q.form ustarD - δ := by dsimp [δ]; linarith
      filter_upwards [ht.eventually (gt_mem_nhds hlt2)] with j hj
      have hdm := discreteShiftedResolventVec_min (I (φ (η j))) (hA_pos (φ (η j))) (f (η j))
        (s (φ (η j)))
      linarith
    have hEv_enn : ∀ᶠ j in atTop,
        ENNReal.ofReal ⟪A (φ (η j)) (v (η j)), v (η j)⟫ ≤
        ENNReal.ofReal (Q.form ustarD - δ) :=
      hEv.mono fun j hj => ENNReal.ofReal_le_ofReal hj
    have hle_enn : ENNReal.ofReal (Q.form ustarD) ≤ ENNReal.ofReal (Q.form ustarD - δ) := by
      have h1 : Q.toENNReal ustar = ENNReal.ofReal (Q.form ustarD) := by
        simp [NonnegQuadraticForm.toENNReal, hustar_mem]; rfl
      rw [← h1]
      exact hlow.trans ((Filter.liminf_le_liminf hEv_enn).trans (by simp))
    have hle_r : Q.form ustarD ≤ Q.form ustarD - δ := by
      by_cases hneg : Q.form ustarD - δ < 0
      · exfalso
        obtain ⟨j, hj⟩ := hEv.exists
        have hnn := (hA_pos (φ (η j))).inner_nonneg_left (v (η j))
        linarith
      · exact (ENNReal.ofReal_le_ofReal_iff (not_lt.mp hneg)).mp hle_enn
    linarith
  have hexp := shiftedResolvent_min_expand Q hClosed f₀ ustarD
  have hnorm0 : ‖(⟨ustarD⟩ : FormDomain Q) - shiftedResolventDom Q hClosed f₀‖ ^ 2 ≤ 0 := by
    have h1 : (uR : H) = shiftedResolvent Q hClosed f₀ := rfl
    rw [h1] at hF_le
    linarith
  have heq_dom : (⟨ustarD⟩ : FormDomain Q) = shiftedResolventDom Q hClosed f₀ := by
    have h0 : ‖(⟨ustarD⟩ : FormDomain Q) - shiftedResolventDom Q hClosed f₀‖ = 0 := by
      nlinarith [norm_nonneg ((⟨ustarD⟩ : FormDomain Q) - shiftedResolventDom Q hClosed f₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have heqH : ustar = shiftedResolvent Q hClosed f₀ :=
    congr_arg (fun w : FormDomain Q => (w.val : H)) heq_dom
  rw [heqH] at hustar
  exact ⟨ψ, hustar⟩

/-- Step 4b: Operator-norm convergence `‖R_k - R‖ → 0` (`appendices/framework.tex:55`). -/
lemma discreteShiftedResolvent_tendsto_opNorm
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed)
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k} (hA_pos : ∀ k, (A k).IsPositive)
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hLower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)) (u : H),
        Tendsto (fun j => I (φ j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ j) (v j), v j⟫) atTop)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    Tendsto (fun k => ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖)
      atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ k ≥ N,
      ε ≤ ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖ := by
    intro N
    obtain ⟨k, hkN, hk⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    exact ⟨k, hkN, hk⟩
  let φ : ℕ → ℕ := Nat.rec
    (hfreq' 0).choose
    (fun j prev => (hfreq' (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    have hge := (hfreq' (φ j + 1)).choose_spec.1
    change φ j < (hfreq' (φ j + 1)).choose
    omega
  have hφ_ge : ∀ j,
      ε ≤ ‖discreteShiftedResolvent (I (φ j)) (hA_pos (φ j)) - shiftedResolvent Q hClosed‖ := by
    intro j
    cases j with
    | zero => exact (hfreq' 0).choose_spec.2
    | succ j => exact (hfreq' (φ j + 1)).choose_spec.2
  -- Pick `f j` with `‖f j‖ ≤ 1` witnessing `ε / 2 < ‖(R_{φ j} - R) (f j)‖`
  have hex_f : ∀ j, ∃ f : H, ‖f‖ ≤ 1 ∧
      ε / 2 < ‖(discreteShiftedResolvent (I (φ j)) (hA_pos (φ j)) -
        shiftedResolvent Q hClosed) f‖ := by
    intro j
    by_contra hall
    push Not at hall
    have hle : ‖discreteShiftedResolvent (I (φ j)) (hA_pos (φ j)) - shiftedResolvent Q hClosed‖ ≤
        ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
        have h1 := hall (‖x‖⁻¹ • x) hunit
        rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hpos] at h1
        linarith
    linarith [hφ_ge j]
  choose f hf_norm hf_large using hex_f
  obtain ⟨ψ, f₀, hψ_mono, hf_weak⟩ := exists_subseq_tendsto_weakSpace_of_bounded hf_norm
  have hR_disc : Tendsto (fun j =>
      discreteShiftedResolvent (I (φ (ψ j))) (hA_pos (φ (ψ j))) (f (ψ j)))
      atTop (𝓝 (shiftedResolvent Q hClosed f₀)) :=
    discreteShiftedResolvent_tendsto_of_weak hClosed hA_pos hCompact hLower hRecovery
      (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop) hf_weak
  have hR_cont : Tendsto (fun j => shiftedResolvent Q hClosed (f (ψ j)))
      atTop (𝓝 (shiftedResolvent Q hClosed f₀)) :=
    isCompactOperator_tendsto_of_tendsto_weakSpace
      (shiftedResolvent_isCompact hClosed hCompact hRecovery) hf_weak
  have hdiff0 : Tendsto (fun j =>
      ‖(discreteShiftedResolvent (I (φ (ψ j))) (hA_pos (φ (ψ j))) -
        shiftedResolvent Q hClosed) (f (ψ j))‖) atTop (𝓝 0) := by
    simpa [sub_apply] using (hR_disc.sub hR_cont).norm
  have hgt : ∀ᶠ j in atTop,
      ‖(discreteShiftedResolvent (I (φ (ψ j))) (hA_pos (φ (ψ j))) -
        shiftedResolvent Q hClosed) (f (ψ j))‖ < ε / 2 :=
    hdiff0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, hj⟩ := hgt.exists
  linarith [hf_large (ψ j)]

end ResolventConvergence

end DiscreteResolvent

end LaguerreLaplacian.Framework
