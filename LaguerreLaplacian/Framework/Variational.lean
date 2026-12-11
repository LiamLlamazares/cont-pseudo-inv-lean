/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Defs
public import LaguerreLaplacian.Framework.WeakCompactness
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Steps 1--3 of `prop:convergence`: Closedness, Compact Embedding, and Solutions

This file proves Steps 1--3 of `prop:convergence` (`appendices/framework.tex:29-50`):
- Step 1: lower semicontinuity of `Q.toENNReal`, closedness (`Q.IsClosed`), and sequential
  compactness of the embedding `FormDomain Q ↪ H`;
- Step 2: limit Poincaré inequality, existence and uniqueness of discrete mean-zero solutions
  `A_k u_k = b_k`, and existence and uniqueness of the continuum mean-zero minimizer `u ∈ D(L)`
  solving `L u = b` with `Q(u) = ⟪b, u⟫`;
- Step 3: strong convergence `I_k u_k → u`, energy convergence `Q_k(u_k) → Q(u)`, and recovery
  sequence error `‖u_k - s_k‖ + √Q_k(u_k - s_k) → 0`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section GeneralFormHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma FormDomain.val_sub {Q : NonnegQuadraticForm H} (u v : FormDomain Q) :
    (u - v).val = u.val - v.val :=
  (sub_eq_add_neg u.val v.val).symm

lemma FormDomain.coe_sub {Q : NonnegQuadraticForm H} (u v : FormDomain Q) :
    ((u - v).val : H) = (u.val : H) - (v.val : H) := by
  rw [FormDomain.val_sub]
  rfl

/-- Quadratic expansion of a nonnegative quadratic form `Q.form (u + v)`. -/
lemma form_add (Q : NonnegQuadraticForm H) (u v : Q.domain) :
    Q.form (u + v) = Q.form u + 2 * Q.polar u v + Q.form v := by
  have h := Q.polar_self (u + v)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    Q.polar_self u, Q.polar_self v, Q.polar_symm v u] at h
  linarith

/-- Quadratic expansion of `Q.form (u - v)`. -/
lemma form_sub (Q : NonnegQuadraticForm H) (u v : Q.domain) :
    Q.form (u - v) = Q.form u - 2 * Q.polar u v + Q.form v := by
  have h := Q.polar_self (u - v)
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    Q.polar_self u, Q.polar_self v, Q.polar_symm v u] at h
  linarith

/-- Quadratic expansion of `Q.form (u + t • v)`. -/
lemma form_add_smul (Q : NonnegQuadraticForm H) (u v : Q.domain) (t : ℝ) :
    Q.form (u + t • v) = Q.form u + 2 * t * Q.polar u v + t ^ 2 * Q.form v := by
  rw [form_add, map_smul, smul_eq_mul, QuadraticMap.map_smul, smul_eq_mul]
  ring

/-- Cauchy--Schwarz inequality for the nonnegative symmetric bilinear form `Q.polar`. -/
lemma polar_abs_le_sqrt (Q : NonnegQuadraticForm H) (u v : Q.domain) :
    |Q.polar u v| ≤ Real.sqrt (Q.form u) * Real.sqrt (Q.form v) := by
  have hsq : (Q.polar u v) ^ 2 ≤ Q.form u * Q.form v := by
    by_cases hv : Q.form v = 0
    · have h0 : Q.polar u v = 0 := by
        by_contra hne
        let t : ℝ := -(Q.form u + 1) / (2 * Q.polar u v)
        have hnn : 0 ≤ Q.form (u + t • v) := Q.nonneg (u + t • v)
        rw [form_add_smul, hv, mul_zero, add_zero] at hnn
        have h2 : 2 * t * Q.polar u v = -(Q.form u + 1) := by
          dsimp [t]
          field_simp [hne]
        linarith
      rw [h0, hv, mul_zero]
      simp
    · have hvpos : 0 < Q.form v := lt_of_le_of_ne (Q.nonneg v) (Ne.symm hv)
      let t : ℝ := -Q.polar u v / Q.form v
      have hnn : 0 ≤ Q.form (u + t • v) := Q.nonneg (u + t • v)
      rw [form_add_smul] at hnn
      have hcalc : Q.form u + 2 * t * Q.polar u v + t ^ 2 * Q.form v =
          Q.form u - (Q.polar u v) ^ 2 / Q.form v := by
        dsimp [t]
        field_simp [hv]
        ring
      rw [hcalc] at hnn
      have hdiv : (Q.polar u v) ^ 2 / Q.form v ≤ Q.form u := by linarith
      exact (div_le_iff₀ hvpos).mp hdiv
  have h1 : |Q.polar u v| ^ 2 ≤ (Real.sqrt (Q.form u) * Real.sqrt (Q.form v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Q.nonneg u), Real.sq_sqrt (Q.nonneg v)]
    exact hsq
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp h1

/-- If `Q` is invariant under adding multiples of `one`, then `Q.polar ⟨one, _⟩ v = 0`. -/
lemma polar_one_eq_zero {one : H} (Q : NonnegQuadraticForm H) (hone_mem : one ∈ Q.domain)
    (hQ_const : ∀ (v : Q.domain) (c : ℝ), Q.form (v + c • ⟨one, hone_mem⟩) = Q.form v)
    (v : Q.domain) : Q.polar ⟨one, hone_mem⟩ v = 0 := by
  have hone0 : Q.form ⟨one, hone_mem⟩ = 0 := by
    have h := hQ_const 0 1
    simpa using h
  have hcs := polar_abs_le_sqrt Q ⟨one, hone_mem⟩ v
  rw [hone0, Real.sqrt_zero, zero_mul] at hcs
  exact abs_nonpos_iff.mp hcs

/-- If `A` is positive and `⟪A (v + c • one), v + c • one⟫ = ⟪A v, v⟫`, then `A one = 0`. -/
lemma op_ones_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →ₗ[ℝ] E} (hA : A.IsPositive) {e : E}
    (hconst : ∀ (v : E) (c : ℝ), ⟪A (v + c • e), v + c • e⟫ = ⟪A v, v⟫) :
    A e = 0 := by
  have h0 : ⟪A e, e⟫ = 0 := by
    have h := hconst 0 1
    simpa using h
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left]
  by_contra hne
  let t : ℝ := -(⟪A w, w⟫ + 1) / (2 * ⟪A e, w⟫)
  have hnn : 0 ≤ ⟪A (w + t • e), w + t • e⟫ := hA.inner_nonneg_left (w + t • e)
  have hsym : ⟪A w, e⟫ = ⟪A e, w⟫ := by
    rw [hA.isSymmetric w e, real_inner_comm]
  have hexp : ⟪A (w + t • e), w + t • e⟫ =
      ⟪A w, w⟫ + 2 * t * ⟪A e, w⟫ + t ^ 2 * ⟪A e, e⟫ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym]
    ring
  rw [hexp, h0, mul_zero, add_zero] at hnn
  have h2 : 2 * t * ⟪A e, w⟫ = -(⟪A w, w⟫ + 1) := by
    dsimp [t]
    field_simp [hne]
  linarith

end GeneralFormHelpers

section StepsOneToThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]

/-- Diagonal extraction from recovery sequences (`appendices/framework.tex:29-34`). -/
lemma diagonal_recovery
    {Q : NonnegQuadraticForm H}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s)
    (v : ℕ → Q.domain) :
    ∃ (φ : ℕ → ℕ) (w : ∀ j, E (φ j)), StrictMono φ ∧
      (∀ j, ‖I (φ j) (w j) - (v j : H)‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      (∀ j, |⟪A (φ j) (w j), w j⟫ - Q.form (v j)| ≤ 1 / ((j : ℝ) + 1)) := by
  choose s hs using hRecovery
  have hex : ∀ j (N : ℕ), ∃ k > N,
      ‖I k (s (v j) k) - (v j : H)‖ ≤ 1 / ((j : ℝ) + 1) ∧
      |⟪A k (s (v j) k), s (v j) k⟫ - Q.form (v j)| ≤ 1 / ((j : ℝ) + 1) := by
    intro j N
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hs (v j)).1) (1 / ((j : ℝ) + 1)) hε
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hs (v j)).2) (1 / ((j : ℝ) + 1)) hε
    let k := max (max N₁ N₂) (N + 1)
    refine ⟨k, by omega, ?_, ?_⟩
    · have hk1 := hN₁ k (by omega)
      rw [dist_eq_norm] at hk1
      exact hk1.le
    · have hk2 := hN₂ k (by omega)
      rw [Real.dist_eq] at hk2
      exact hk2.le
  let φ : ℕ → ℕ := Nat.rec
    (hex 0 0).choose
    (fun j prev => (hex (j + 1) prev).choose)
  have hφ_spec : ∀ j,
      ‖I (φ j) (s (v j) (φ j)) - (v j : H)‖ ≤ 1 / ((j : ℝ) + 1) ∧
      |⟪A (φ j) (s (v j) (φ j)), s (v j) (φ j)⟫ - Q.form (v j)| ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero => exact (hex 0 0).choose_spec.2
    | succ j => exact (hex (j + 1) (φ j)).choose_spec.2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    (hex (j + 1) (φ j)).choose_spec.1
  exact ⟨φ, fun j => s (v j) (φ j), hφ_mono, fun j => (hφ_spec j).1, fun j => (hφ_spec j).2⟩

/-- Step 1a: Lower semicontinuity of `Q.toENNReal` on `H` (`appendices/framework.tex:29-35`). -/
lemma lsc_toENNReal
    {Q : NonnegQuadraticForm H}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hLower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)) (u : H),
        Tendsto (fun j => I (φ j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ j) (v j), v j⟫) atTop)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s)
    {v : ℕ → H} {u : H} (hv : Tendsto v atTop (𝓝 u)) :
    Q.toENNReal u ≤ liminf (fun j => Q.toENNReal (v j)) atTop := by
  set L : ℝ≥0∞ := liminf (fun j => Q.toENNReal (v j)) atTop
  by_cases hL : L = ⊤
  · rw [hL]
    exact le_top
  · have hmem : ∀ n : ℕ, ∃ k ≥ n, Q.toENNReal (v k) < L + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hlt : L < L + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.lt_add_right hL hpos.ne'
      have hfreq : ∃ᶠ j in atTop, Q.toENNReal (v j) < L + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        Filter.frequently_lt_of_liminf_lt (f := atTop) (u := fun j => Q.toENNReal (v j)) (h := hlt)
      rw [Filter.frequently_atTop] at hfreq
      exact hfreq n
    let ψ : ℕ → ℕ := Nat.rec
      (hmem 0).choose
      (fun n prev => (hmem (max (n + 1) (prev + 1))).choose)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n => by
      have hge := (hmem (max (n + 1) (ψ n + 1))).choose_spec.1
      change ψ n < (hmem (max (n + 1) (ψ n + 1))).choose
      omega
    have hψ_lt : ∀ n, Q.toENNReal (v (ψ n)) < L + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      cases n with
      | zero => exact (hmem 0).choose_spec.2
      | succ n =>
        have h1 := (hmem (max (n + 1) (ψ n + 1))).choose_spec.2
        refine h1.trans_le ?_
        gcongr
        exact le_max_left _ _
    have hv_mem : ∀ n, v (ψ n) ∈ Q.domain := by
      intro n
      by_contra hnot
      have htop : Q.toENNReal (v (ψ n)) = ⊤ := by
        simp [NonnegQuadraticForm.toENNReal, hnot]
      have hlt := hψ_lt n
      rw [htop] at hlt
      exact (not_lt_of_ge le_top) hlt
    let vdom : ℕ → Q.domain := fun n => ⟨v (ψ n), hv_mem n⟩
    obtain ⟨φ, w, hφ_mono, hdist, hE⟩ := diagonal_recovery hRecovery vdom
    have hIw_tendsto : Tendsto (fun j => I (φ j) (w j)) atTop (𝓝 u) := by
      have hv_sub : Tendsto (fun j => (vdom j : H)) atTop (𝓝 u) := hv.comp hψ_mono.tendsto_atTop
      have hdiff : Tendsto (fun j => I (φ j) (w j) - (vdom j : H)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun j => hdist j) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hdiff.add hv_sub
    have hlow := hLower φ hφ_mono.tendsto_atTop w u hIw_tendsto
    have hEv : ∀ᶠ j in atTop,
        ENNReal.ofReal ⟪A (φ j) (w j), w j⟫ ≤ L + ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
      refine Eventually.of_forall fun j => ?_
      have h1 : ⟪A (φ j) (w j), w j⟫ ≤ Q.form (vdom j) + 1 / ((j : ℝ) + 1) := by
        linarith [(abs_le.mp (hE j)).2]
      have h2 : ENNReal.ofReal (Q.form (vdom j)) = Q.toENNReal (v (ψ j)) := by
        simp [NonnegQuadraticForm.toENNReal, vdom, hv_mem j]
      calc
        ENNReal.ofReal ⟪A (φ j) (w j), w j⟫
            ≤ ENNReal.ofReal (Q.form (vdom j) + 1 / ((j : ℝ) + 1)) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (Q.form (vdom j)) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
            ENNReal.ofReal_add (Q.nonneg _) (by positivity)
        _ = Q.toENNReal (v (ψ j)) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by rw [h2]
        _ ≤ (L + ENNReal.ofReal (1 / ((j : ℝ) + 1))) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
            gcongr; exact (hψ_lt j).le
        _ = L + ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            ring
    have hlim2 : Tendsto (fun j : ℕ => L + ENNReal.ofReal (2 / ((j : ℝ) + 1))) atTop (𝓝 L) := by
      have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (2 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    have hle : liminf (fun j => ENNReal.ofReal ⟪A (φ j) (w j), w j⟫) atTop ≤ L := by
      calc
        liminf (fun j => ENNReal.ofReal ⟪A (φ j) (w j), w j⟫) atTop
            ≤ liminf (fun j : ℕ => L + ENNReal.ofReal (2 / ((j : ℝ) + 1))) atTop :=
              Filter.liminf_le_liminf hEv
        _ = L := hlim2.liminf_eq
    exact hlow.trans hle

/-- Step 1b: Closedness of `Q` (`CompleteSpace (FormDomain Q)`, `appendices/framework.tex:35`). -/
lemma isClosed_of_estimates
    [CompleteSpace H]
    {Q : NonnegQuadraticForm H}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hLower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)) (u : H),
        Tendsto (fun j => I (φ j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ j) (v j), v j⟫) atTop)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    Q.IsClosed := by
  rw [NonnegQuadraticForm.IsClosed]
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  have hv_H : CauchySeq (fun j => ((v j).val : H)) := by
    rw [Metric.cauchySeq_iff] at hv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hv ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    have hsq : ‖((v m).val : H) - ((v n).val : H)‖ ^ 2 ≤ ‖v m - v n‖ ^ 2 := by
      have hnorm := (v m - v n).norm_sq
      rw [FormDomain.coe_sub] at hnorm
      linarith [Q.nonneg (v m - v n).val]
    have hle : ‖((v m).val : H) - ((v n).val : H)‖ ≤ ‖v m - v n‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hle.trans_lt hmn
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hv_H
  have hQ_cauchy : ∀ ε > 0, ∃ N, ∀ j ≥ N, Q.toENNReal (u - ((v j).val : H)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun j hj => ?_⟩
    have hsub_t : Tendsto (fun l => ((v l).val : H) - ((v j).val : H)) atTop
        (𝓝 (u - ((v j).val : H))) :=
      hu.sub tendsto_const_nhds
    have hlsc := lsc_toENNReal hLower hRecovery hsub_t
    refine hlsc.trans ?_
    have hev : ∀ᶠ l in atTop, Q.toENNReal (((v l).val : H) - ((v j).val : H)) ≤
        ENNReal.ofReal ε := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun l hl => ?_⟩
      have hmem : ((v l).val : H) - ((v j).val : H) ∈ Q.domain :=
        Q.domain.sub_mem (v l).val.2 (v j).val.2
      have hdist := hN l hl j hj
      rw [dist_eq_norm] at hdist
      have hsq : Q.form (v l - v j).val ≤ ε := by
        have hnorm := (v l - v j).norm_sq
        have hlt : ‖v l - v j‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
          pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
        rw [Real.sq_sqrt hε.le] at hlt
        linarith [sq_nonneg ‖((v l - v j).val : H)‖]
      have hsub_eq : (⟨((v l).val : H) - ((v j).val : H), hmem⟩ : Q.domain) = (v l - v j).val := by
        apply Subtype.ext
        exact (FormDomain.coe_sub (v l) (v j)).symm
      have hval : Q.toENNReal (((v l).val : H) - ((v j).val : H)) =
          ENNReal.ofReal (Q.form (v l - v j).val) := by
        simp only [NonnegQuadraticForm.toENNReal, dite_eq_left, hmem, hsub_eq]
      rw [hval]
      exact ENNReal.ofReal_le_ofReal hsq
    exact (Filter.liminf_le_liminf hev).trans (by simp)
  have hu_mem : u ∈ Q.domain := by
    obtain ⟨N, hN⟩ := hQ_cauchy 1 zero_lt_one
    have hne_top : Q.toENNReal (u - ((v N).val : H)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN N le_rfl)
    have hsub_mem : u - ((v N).val : H) ∈ Q.domain := by
      by_contra hnot
      simp [NonnegQuadraticForm.toENNReal, hnot] at hne_top
    have := Q.domain.add_mem hsub_mem (v N).val.2
    simpa [sub_add_cancel] using this
  let uF : FormDomain Q := ⟨⟨u, hu_mem⟩⟩
  refine ⟨uF, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hQ_cauchy ((ε / 2) ^ 2) (by positivity)
  refine ⟨max N₁ N₂, fun j hj => ?_⟩
  rw [dist_eq_norm]
  have hnorm_H : ‖((v j).val : H) - u‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ j ((le_max_left N₁ N₂).trans hj)
  have hQ_le : Q.form (uF - v j).val ≤ (ε / 2) ^ 2 := by
    have hj2 := hN₂ j ((le_max_right N₁ N₂).trans hj)
    have hmem : u - ((v j).val : H) ∈ Q.domain := Q.domain.sub_mem hu_mem (v j).val.2
    have hsub_eq : (⟨u - ((v j).val : H), hmem⟩ : Q.domain) = (uF - v j).val := by
      apply Subtype.ext
      exact (FormDomain.coe_sub uF (v j)).symm
    have hval : Q.toENNReal (u - ((v j).val : H)) = ENNReal.ofReal (Q.form (uF - v j).val) := by
      simp only [NonnegQuadraticForm.toENNReal, dite_eq_left, hmem, hsub_eq]
    rw [hval] at hj2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hj2
  have hQ_eq : Q.form (v j - uF).val = Q.form (uF - v j).val := by
    have hneg : (v j - uF).val = -(uF - v j).val := by
      rw [FormDomain.val_sub, FormDomain.val_sub, neg_sub]
    rw [hneg, QuadraticMap.map_neg]
  have hsq : ‖v j - uF‖ ^ 2 < ε ^ 2 := by
    rw [(v j - uF).norm_sq, hQ_eq, FormDomain.coe_sub]
    have hH2 : ‖((v j).val : H) - u‖ ^ 2 < (ε / 2) ^ 2 :=
      pow_lt_pow_left₀ hnorm_H (norm_nonneg _) two_ne_zero
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- Step 1c: Compactness of the embedding `FormDomain Q ↪ H` (`appendices/framework.tex:35`). -/
lemma compact_embedding
    {Q : NonnegQuadraticForm H}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s)
    {v : ℕ → FormDomain Q} {M : ℝ} (hM : ∀ j, ‖v j‖ ≤ M) :
    ∃ (ψ : ℕ → ℕ) (u : H), StrictMono ψ ∧
      Tendsto (fun j => ((v (ψ j)).val : H)) atTop (𝓝 u) := by
  obtain ⟨φ, w, hφ_mono, hdist, hE⟩ := diagonal_recovery hRecovery (fun j => (v j).val)
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0)
  have hbdd : ∃ B : ℝ, ∀ j, ‖w j‖ + ⟪A (φ j) (w j), w j⟫ ≤ B := by
    refine ⟨M + 1 + (M ^ 2 + 1), fun j => ?_⟩
    have hj_sq := (v j).norm_sq
    have hvn : ‖((v j).val : H)‖ ≤ M := by
      have : ‖((v j).val : H)‖ ^ 2 ≤ M ^ 2 := by
        have hle : ‖v j‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM j) 2
        linarith [Q.nonneg (v j).val]
      exact (sq_le_sq₀ (norm_nonneg _) hM0).mp this
    have hvQ : Q.form (v j).val ≤ M ^ 2 := by
      have hle : ‖v j‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM j) 2
      linarith [sq_nonneg ‖((v j).val : H)‖]
    have h1j : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hw : ‖w j‖ ≤ M + 1 := by
      rw [← (I (φ j)).norm_map (w j)]
      have htri : ‖I (φ j) (w j)‖ ≤ ‖I (φ j) (w j) - ((v j).val : H)‖ + ‖((v j).val : H)‖ := by
        simpa [sub_add_cancel] using norm_add_le (I (φ j) (w j) - ((v j).val : H)) ((v j).val : H)
      linarith [hdist j, hvn, h1j]
    have hAw : ⟪A (φ j) (w j), w j⟫ ≤ M ^ 2 + 1 := by
      linarith [(abs_le.mp (hE j)).2, hvQ, h1j]
    linarith
  obtain ⟨ψ, u, hψ_mono, hconv⟩ := hCompact φ hφ_mono.tendsto_atTop w hbdd
  refine ⟨ψ, u, hψ_mono, ?_⟩
  have hdiff : Tendsto (fun j => ((v (ψ j)).val : H) - I (φ (ψ j)) (w (ψ j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => 1 / ((ψ j : ℝ) + 1)) (fun j => ?_) ?_
    · rw [norm_sub_rev]
      exact hdist (ψ j)
    · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  simpa using hdiff.add hconv

/-- Step 2a: Limit Poincaré inequality (`appendices/framework.tex:38`, eq. `eq:limit-poincare`). -/
lemma limit_poincare
    {one : H}
    {Q : NonnegQuadraticForm H}
    {ones : ∀ k, E k}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    (hI_ones : ∀ k, I k (ones k) = one)
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hA_pos : ∀ k, (A k).IsPositive)
    (hPoincare : ∃ C : ℝ, ∀ (k : ℕ) (v : E k),
      ‖v - ⟪v, ones k⟫ • ones k‖ ^ 2 ≤ C * ⟪A k v, v⟫)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v : Q.domain,
      ‖(v : H) - ⟪(v : H), one⟫ • one‖ ^ 2 ≤ C₀ * Q.form v := by
  obtain ⟨C, hC⟩ := hPoincare
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  obtain ⟨s, hsI, hsQ⟩ := hRecovery v
  have hLHS : Tendsto (fun k => ‖s k - ⟪s k, ones k⟫ • ones k‖ ^ 2) atTop
      (𝓝 (‖(v : H) - ⟪(v : H), one⟫ • one‖ ^ 2)) := by
    have hinner : Tendsto (fun k => ⟪I k (s k), one⟫) atTop (𝓝 ⟪(v : H), one⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hsI
    have hvec : Tendsto (fun k => I k (s k) - ⟪I k (s k), one⟫ • one) atTop
        (𝓝 ((v : H) - ⟪(v : H), one⟫ • one)) :=
      hsI.sub (hinner.smul tendsto_const_nhds)
    have hnorm := (hvec.norm).pow 2
    refine hnorm.congr fun k => ?_
    have h1 : ⟪s k, ones k⟫ = ⟪I k (s k), one⟫ := by
      rw [← hI_ones k, (I k).inner_map_map]
    have h2 : I k (s k - ⟪s k, ones k⟫ • ones k) = I k (s k) - ⟪I k (s k), one⟫ • one := by
      rw [map_sub, map_smul, hI_ones k, h1]
    rw [← h2, (I k).norm_map]
  have hRHS : Tendsto (fun k => max C 0 * ⟪A k (s k), s k⟫) atTop (𝓝 (max C 0 * Q.form v)) :=
    tendsto_const_nhds.mul hsQ
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k => ?_)
  exact (hC k (s k)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) ((hA_pos k).inner_nonneg_left (s k)))

/-- Step 2b: Existence and uniqueness of discrete mean-zero solutions
(`appendices/framework.tex:43`). -/
lemma discrete_existsUnique_sol
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {e : F} {A : F →ₗ[ℝ] F} (hA : A.IsPositive)
    (hconst : ∀ (v : F) (c : ℝ), ⟪A (v + c • e), v + c • e⟫ = ⟪A v, v⟫)
    {C : ℝ} (hP : ∀ v : F, ‖v - ⟪v, e⟫ • e‖ ^ 2 ≤ C * ⟪A v, v⟫)
    {b : F} (hb : ⟪b, e⟫ = 0) :
    ∃! u : F, ⟪u, e⟫ = 0 ∧ A u = b := by
  have hAe : A e = 0 := op_ones_eq_zero hA hconst
  let V : Submodule ℝ F := (Submodule.span ℝ ({e} : Set F))ᗮ
  have hmemV : ∀ v : F, v ∈ V ↔ ⟪v, e⟫ = 0 := by
    intro v
    simp only [V, Submodule.mem_orthogonal, Submodule.mem_span_singleton]
    constructor
    · intro h
      have := h e ⟨1, one_smul _ _⟩
      rwa [real_inner_comm]
    · rintro hv _ ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, hv, mul_zero]
  have hA_maps : ∀ v ∈ V, A v ∈ V := by
    intro v _
    rw [hmemV, hA.isSymmetric v e, hAe, inner_zero_right]
  let A_V : V →ₗ[ℝ] V :=
    { toFun := fun v => ⟨A v.1, hA_maps v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add A u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul A c u.1) }
  have hinj : Function.Injective A_V := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hAv : A v.1 = 0 := congr_arg Subtype.val hv
    have h0 : ⟪v.1, e⟫ = 0 := (hmemV v.1).mp v.2
    have hle := hP v.1
    rw [h0, zero_smul, sub_zero, hAv, inner_zero_left, mul_zero] at hle
    have hn0 : ‖v.1‖ = 0 := by nlinarith [norm_nonneg v.1]
    exact Subtype.ext (norm_eq_zero.mp hn0)
  have hsurj : Function.Surjective A_V := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨u, hu⟩ := hsurj ⟨b, (hmemV b).mpr hb⟩
  have huA : A u.1 = b := congr_arg Subtype.val hu
  refine ⟨u.1, ⟨(hmemV u.1).mp u.2, huA⟩, ?_⟩
  rintro u' ⟨hu'0, hu'A⟩
  have heq : A_V ⟨u', (hmemV u').mpr hu'0⟩ = A_V u := by
    apply Subtype.ext
    change A u' = A u.1
    rw [hu'A, huA]
  exact congr_arg Subtype.val (hinj heq)

/-- Step 2c: Existence and uniqueness of the continuum mean-zero minimizer `u ∈ D(L)`
solving `L u = b` with `Q(u) = ⟪b, u⟫` (`appendices/framework.tex:39-43,51`). -/
lemma continuum_existsUnique_min
    [CompleteSpace H]
    {one : H} (hone : ‖one‖ = 1)
    {Q : NonnegQuadraticForm H}
    (hDense : Dense (Q.domain : Set H))
    (hone_mem : one ∈ Q.domain)
    (hQ_const : ∀ (v : Q.domain) (c : ℝ), Q.form (v + c • ⟨one, hone_mem⟩) = Q.form v)
    (hClosed : Q.IsClosed)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hPoinc : ∀ v : Q.domain, ‖(v : H) - ⟪(v : H), one⟫ • one‖ ^ 2 ≤ C₀ * Q.form v)
    {b : H} (hb : ⟪b, one⟫ = 0) :
    let L := Q.associatedOperator hDense
    ∃ u : Q.domain,
      (⟪(u : H), one⟫ = 0 ∧
        ∀ v : Q.domain,
          (1 / 2 : ℝ) * Q.form u - ⟪b, (u : H)⟫ ≤
          (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫) ∧
      (∀ u' : Q.domain,
        ⟪(u' : H), one⟫ = 0 →
        (∀ v : Q.domain,
          (1 / 2 : ℝ) * Q.form u' - ⟪b, (u' : H)⟫ ≤
          (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫) →
        u' = u) ∧
      (∃ hu : (u : H) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
      Q.form u = ⟪b, (u : H)⟫ := by
  have : CompleteSpace (FormDomain Q) := hClosed
  let ι : FormDomain Q →L[ℝ] H :=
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
  let meanL : FormDomain Q →L[ℝ] ℝ := (innerSL ℝ one).comp ι
  let D₀ : Submodule ℝ (FormDomain Q) := meanL.ker
  have hD₀_closed : IsClosed (D₀ : Set (FormDomain Q)) := meanL.isClosed_ker
  have : CompleteSpace D₀ := hD₀_closed.completeSpace_coe
  have hmemD₀ : ∀ v : FormDomain Q, v ∈ D₀ ↔ ⟪(v.val : H), one⟫ = 0 := by
    intro v
    simp [D₀, meanL, ι, real_inner_comm]
  let B : D₀ →L[ℝ] D₀ →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u =>
          { toFun := fun v => Q.polar u.1.val v.1.val
            map_add' := fun v₁ v₂ => map_add (Q.polar u.1.val) v₁.1.val v₂.1.val
            map_smul' := fun c v => map_smul (Q.polar u.1.val) c v.1.val }
        map_add' := fun u₁ u₂ => by
          ext v
          change Q.polar (u₁.1.val + u₂.1.val) v.1.val =
            Q.polar u₁.1.val v.1.val + Q.polar u₂.1.val v.1.val
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun c u => by
          ext v
          change Q.polar (c • u.1.val) v.1.val = c * Q.polar u.1.val v.1.val
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
      1
      (fun u v => by
        rw [one_mul]
        have hcs := polar_abs_le_sqrt Q u.1.val v.1.val
        have hu_le : Real.sqrt (Q.form u.1.val) ≤ ‖u‖ := by
          have : Q.form u.1.val ≤ ‖u.1‖ ^ 2 := by
            rw [u.1.norm_sq]; linarith [sq_nonneg ‖(u.1.val : H)‖]
          exact Real.sqrt_le_iff.mpr ⟨norm_nonneg u, this⟩
        have hv_le : Real.sqrt (Q.form v.1.val) ≤ ‖v‖ := by
          have : Q.form v.1.val ≤ ‖v.1‖ ^ 2 := by
            rw [v.1.norm_sq]; linarith [sq_nonneg ‖(v.1.val : H)‖]
          exact Real.sqrt_le_iff.mpr ⟨norm_nonneg v, this⟩
        exact hcs.trans (mul_le_mul hu_le hv_le (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hCoerc : IsCoercive B := by
    refine ⟨(C₀ + 1)⁻¹, by positivity, fun u => ?_⟩
    have hu0 : ⟪(u.1.val : H), one⟫ = 0 := (hmemD₀ u.1).mp u.2
    have hP := hPoinc u.1.val
    rw [hu0, zero_smul, sub_zero] at hP
    have hnorm : ‖u‖ ^ 2 ≤ (C₀ + 1) * Q.form u.1.val := by
      change ‖u.1‖ ^ 2 ≤ _
      rw [u.1.norm_sq]
      linarith
    have hB : B u u = Q.form u.1.val := Q.polar_self u.1.val
    rw [hB, mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity)]
    exact hnorm
  let l : StrongDual ℝ D₀ := ((innerSL ℝ b).comp ι).comp D₀.subtypeL
  let f₀ : D₀ := (InnerProductSpace.toDual ℝ D₀).symm l
  let u₀ : D₀ := hCoerc.continuousLinearEquivOfBilin.symm f₀
  have hu₀_eq_D₀ : ∀ v : D₀, Q.polar u₀.1.val v.1.val = ⟪b, (v.1.val : H)⟫ := by
    intro v
    have h1 := hCoerc.continuousLinearEquivOfBilin_apply u₀ v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 : ⟪f₀, v⟫ = l v := InnerProductSpace.toDual_symm_apply
    exact h1.symm.trans h2
  let u : Q.domain := u₀.1.val
  have hu_mean : ⟪(u : H), one⟫ = 0 := (hmemD₀ u₀.1).mp u₀.2
  have hu_weak : ∀ v : Q.domain, Q.polar u v = ⟪b, (v : H)⟫ := by
    intro v
    let c : ℝ := ⟪(v : H), one⟫
    let eQ : Q.domain := ⟨one, hone_mem⟩
    let v₀ : Q.domain := v - c • eQ
    have hv₀_mean : ⟪(v₀ : H), one⟫ = 0 := by
      have h1 : (v₀ : H) = (v : H) - c • one := rfl
      rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hone]
      simp [c]
    have hsub := hu₀_eq_D₀ ⟨⟨v₀⟩, (hmemD₀ ⟨v₀⟩).mpr hv₀_mean⟩
    have hpol0 : Q.polar u eQ = 0 := by
      rw [Q.polar_symm]
      exact polar_one_eq_zero Q hone_mem hQ_const u
    have hpol : Q.polar u v₀ = Q.polar u v := by
      rw [show v₀ = v - c • eQ from rfl, map_sub, map_smul, smul_eq_mul, hpol0, mul_zero, sub_zero]
    have hbv : ⟪b, (v₀ : H)⟫ = ⟪b, (v : H)⟫ := by
      have h1 : (v₀ : H) = (v : H) - c • one := rfl
      rw [h1, inner_sub_right, real_inner_smul_right, hb, mul_zero, sub_zero]
    rw [← hpol, ← hbv]
    exact hsub
  have hu_energy_eq : Q.form u = ⟪b, (u : H)⟫ := by
    rw [← Q.polar_self u]
    exact hu_weak u
  have hE_expand : ∀ v : Q.domain,
      (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫ =
      ((1 / 2 : ℝ) * Q.form u - ⟪b, (u : H)⟫) + (1 / 2 : ℝ) * Q.form (v - u) := by
    intro v
    have hsub := form_sub Q v u
    have hpol : Q.polar v u = ⟪b, (v : H)⟫ := by
      rw [Q.polar_symm]
      exact hu_weak v
    linarith [hu_energy_eq]
  refine ⟨u, ⟨hu_mean, fun v => ?_⟩, ?_, ?_, hu_energy_eq⟩
  · rw [hE_expand v]
    linarith [Q.nonneg (v - u)]
  · intro u' hu'0 hu'min
    have hle := hu'min u
    rw [hE_expand u'] at hle
    have hQ0 : Q.form (u' - u) = 0 := by linarith [Q.nonneg (u' - u)]
    have hP := hPoinc (u' - u)
    have hm : ⟪((u' - u : Q.domain) : H), one⟫ = 0 := by
      change ⟪(u' : H) - (u : H), one⟫ = 0
      rw [inner_sub_left, hu'0, hu_mean, sub_zero]
    rw [hm, zero_smul, sub_zero, hQ0, mul_zero] at hP
    have hnorm0 : ‖((u' - u : Q.domain) : H)‖ = 0 := by
      nlinarith [norm_nonneg ((u' - u : Q.domain) : H)]
    have hsub0 : (u' : H) - (u : H) = 0 := norm_eq_zero.mp hnorm0
    exact Subtype.ext (sub_eq_zero.mp hsub0)
  · have huL : (u : H) ∈ (Q.associatedOperator hDense).domain :=
      (Q.mem_associatedOperator_domain_iff hDense u).mpr ⟨u.2, b, hu_weak⟩
    refine ⟨huL, (Q.associatedOperator_apply_iff hDense ⟨u, huL⟩ b).mpr hu_weak⟩

/-- Step 3: Convergence of solutions, energies, and recovery sequence errors
(`appendices/framework.tex:45-50`). -/
lemma solution_convergence
    [CompleteSpace H]
    [∀ k, FiniteDimensional ℝ (E k)]
    {one : H} (hone : ‖one‖ = 1)
    {Q : NonnegQuadraticForm H}
    (hDense : Dense (Q.domain : Set H))
    (hone_mem : one ∈ Q.domain)
    (hQ_const : ∀ (v : Q.domain) (c : ℝ), Q.form (v + c • ⟨one, hone_mem⟩) = Q.form v)
    {ones : ∀ k, E k}
    {I : ∀ k, E k →ₗᵢ[ℝ] H}
    (hI_ones : ∀ k, I k (ones k) = one)
    {A : ∀ k, E k →ₗ[ℝ] E k}
    (hA_pos : ∀ k, (A k).IsPositive)
    (hQ_disc_const : ∀ (k : ℕ) (v : E k) (c : ℝ),
      ⟪A k (v + c • ones k), v + c • ones k⟫ = ⟪A k v, v⟫)
    (hPoincare : ∃ C : ℝ, ∀ (k : ℕ) (v : E k),
      ‖v - ⟪v, ones k⟫ • ones k‖ ^ 2 ≤ C * ⟪A k v, v⟫)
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
    (b_disc : ∀ k, E k) (b : H)
    (hb_disc : ∀ k, ⟪b_disc k, ones k⟫ = 0)
    (hb_weak : Tendsto (fun k => toWeakSpace ℝ H (I k (b_disc k))) atTop
      (𝓝 (toWeakSpace ℝ H b))) :
    let L := Q.associatedOperator hDense
    ⟪b, one⟫ = 0 ∧
    (∀ k, ∃! u_k : E k, ⟪u_k, ones k⟫ = 0 ∧ A k u_k = b_disc k) ∧
    ∃ u : Q.domain,
      (⟪(u : H), one⟫ = 0 ∧
        ∀ v : Q.domain,
          (1 / 2 : ℝ) * Q.form u - ⟪b, (u : H)⟫ ≤
          (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫) ∧
      (∀ u' : Q.domain,
        ⟪(u' : H), one⟫ = 0 →
        (∀ v : Q.domain,
          (1 / 2 : ℝ) * Q.form u' - ⟪b, (u' : H)⟫ ≤
          (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫) →
        u' = u) ∧
      (∃ hu : (u : H) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
      Q.form u = ⟪b, (u : H)⟫ ∧
      ∀ u_disc : ∀ k, E k,
        (∀ k, ⟪u_disc k, ones k⟫ = 0 ∧ A k (u_disc k) = b_disc k) →
        Tendsto (fun k => I k (u_disc k)) atTop (𝓝 (u : H)) ∧
        Tendsto (fun k => ⟪A k (u_disc k), u_disc k⟫) atTop (𝓝 (Q.form u)) ∧
        ∀ s : ∀ k, E k, IsRecoverySeq I A Q u s →
          Tendsto (fun k => ‖u_disc k - s k‖ +
            Real.sqrt ⟪A k (u_disc k - s k), u_disc k - s k⟫) atTop (𝓝 0) := by
  have hb_mean : ⟪b, one⟫ = 0 := by
    have h1 := (tendsto_weakSpace_iff_inner.mp hb_weak) one
    have h0 : ∀ k, ⟪one, I k (b_disc k)⟫ = 0 := fun k => by
      rw [← hI_ones k, (I k).inner_map_map, real_inner_comm, hb_disc k]
    simp_rw [h0] at h1
    rw [real_inner_comm]
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨C, hC⟩ := hPoincare
  have hdisc_eu : ∀ k, ∃! u_k : E k, ⟪u_k, ones k⟫ = 0 ∧ A k u_k = b_disc k := fun k =>
    discrete_existsUnique_sol (hA_pos k) (hQ_disc_const k) (hC k) (hb_disc k)
  have hClosed : Q.IsClosed := isClosed_of_estimates hLower hRecovery
  obtain ⟨C₀, hC₀, hPoinc_lim⟩ := limit_poincare hI_ones hA_pos ⟨C, hC⟩ hRecovery
  obtain ⟨u, hu_min, hu_uniq, hu_op, hu_en⟩ :=
    continuum_existsUnique_min hone hDense hone_mem hQ_const hClosed hC₀ hPoinc_lim hb_mean
  refine ⟨hb_mean, hdisc_eu, u, hu_min, hu_uniq, hu_op, hu_en, fun u_disc hu_disc => ?_⟩
  obtain ⟨Mb, hMb0, hMb⟩ := bounded_of_tendsto_weakSpace hb_weak
  have hC1 : 0 ≤ max C 0 := le_max_right _ _
  have hu_bdd : ∃ M : ℝ, ∀ k, ‖u_disc k‖ + ⟪A k (u_disc k), u_disc k⟫ ≤ M := by
    refine ⟨max C 0 * Mb + max C 0 * Mb ^ 2, fun k => ?_⟩
    have hP := hC k (u_disc k)
    rw [(hu_disc k).1, zero_smul, sub_zero] at hP
    have hP' : ‖u_disc k‖ ^ 2 ≤ max C 0 * ⟪A k (u_disc k), u_disc k⟫ :=
      hP.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((hA_pos k).inner_nonneg_left _))
    have hEq : ⟪A k (u_disc k), u_disc k⟫ = ⟪b_disc k, u_disc k⟫ := by rw [(hu_disc k).2]
    have hbk : ‖b_disc k‖ ≤ Mb := by
      rw [← (I k).norm_map]
      exact hMb k
    have hQle : ⟪A k (u_disc k), u_disc k⟫ ≤ Mb * ‖u_disc k‖ := by
      rw [hEq]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbk (norm_nonneg _))
    have hnorm_le : ‖u_disc k‖ ≤ max C 0 * Mb := by
      have hsq : ‖u_disc k‖ ^ 2 ≤ max C 0 * Mb * ‖u_disc k‖ := by
        calc
          ‖u_disc k‖ ^ 2 ≤ max C 0 * ⟪A k (u_disc k), u_disc k⟫ := hP'
          _ ≤ max C 0 * (Mb * ‖u_disc k‖) := mul_le_mul_of_nonneg_left hQle hC1
          _ = max C 0 * Mb * ‖u_disc k‖ := by ring
      by_cases h0 : ‖u_disc k‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖u_disc k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hQ_le2 : ⟪A k (u_disc k), u_disc k⟫ ≤ max C 0 * Mb ^ 2 := by
      calc
        ⟪A k (u_disc k), u_disc k⟫ ≤ Mb * ‖u_disc k‖ := hQle
        _ ≤ Mb * (max C 0 * Mb) := mul_le_mul_of_nonneg_left hnorm_le hMb0
        _ = max C 0 * Mb ^ 2 := by ring
    linarith
  have hu_tendsto : Tendsto (fun k => I k (u_disc k)) atTop (𝓝 (u : H)) := by
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨M, hM⟩ := hu_bdd
    obtain ⟨ψ, ustar, hψ_mono, hustar⟩ :=
      hCompact φ hφ (fun j => u_disc (φ j)) ⟨M, fun j => hM (φ j)⟩
    have hcomp : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ_mono.tendsto_atTop
    have hmean_star : ⟪ustar, one⟫ = 0 := by
      have h1 : Tendsto (fun j => ⟪I (φ (ψ j)) (u_disc (φ (ψ j))), one⟫) atTop (𝓝 ⟪ustar, one⟫) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp hustar
      have h0 : ∀ j, ⟪I (φ (ψ j)) (u_disc (φ (ψ j))), one⟫ = 0 := fun j => by
        rw [← hI_ones (φ (ψ j)), (I (φ (ψ j))).inner_map_map, (hu_disc (φ (ψ j))).1]
      simp_rw [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hdisc_min : ∀ k (w : E k),
        (1 / 2 : ℝ) * ⟪A k (u_disc k), u_disc k⟫ - ⟪b_disc k, u_disc k⟫ ≤
        (1 / 2 : ℝ) * ⟪A k w, w⟫ - ⟪b_disc k, w⟫ := by
      intro k w
      have hdiff :
          ((1 / 2 : ℝ) * ⟪A k w, w⟫ - ⟪b_disc k, w⟫) -
          ((1 / 2 : ℝ) * ⟪A k (u_disc k), u_disc k⟫ - ⟪b_disc k, u_disc k⟫) =
          (1 / 2 : ℝ) * ⟪A k (w - u_disc k), w - u_disc k⟫ := by
        have hsym : ⟪A k w, u_disc k⟫ = ⟪b_disc k, w⟫ := by
          rw [(hA_pos k).isSymmetric w (u_disc k), (hu_disc k).2, real_inner_comm]
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, (hu_disc k).2, hsym]
        ring
      have hnn := (hA_pos k).inner_nonneg_left (w - u_disc k)
      linarith
    have hb_sub_weak : Tendsto (fun j => toWeakSpace ℝ H (I (φ (ψ j)) (b_disc (φ (ψ j))))) atTop
        (𝓝 (toWeakSpace ℝ H b)) := hb_weak.comp hcomp
    have hinner_u : Tendsto (fun j => ⟪b_disc (φ (ψ j)), u_disc (φ (ψ j))⟫) atTop
        (𝓝 ⟪b, ustar⟫) := by
      have h := tendsto_inner_of_weak_strong hb_sub_weak hustar
      refine h.congr fun j => (I (φ (ψ j))).inner_map_map _ _
    have hlow := hLower (φ ∘ ψ) hcomp (fun j => u_disc (φ (ψ j))) ustar hustar
    have hQstar_lt_top : Q.toENNReal ustar ≠ ⊤ := by
      have hbdd_en : ∀ j, ENNReal.ofReal ⟪A (φ (ψ j)) (u_disc (φ (ψ j))), u_disc (φ (ψ j))⟫ ≤
          ENNReal.ofReal M := fun j => ENNReal.ofReal_le_ofReal (by
        linarith [hM (φ (ψ j)), norm_nonneg (u_disc (φ (ψ j)))])
      have hle : liminf
          (fun j => ENNReal.ofReal ⟪A (φ (ψ j)) (u_disc (φ (ψ j))), u_disc (φ (ψ j))⟫)
          atTop ≤ ENNReal.ofReal M :=
        (Filter.liminf_le_liminf (Eventually.of_forall hbdd_en)).trans (by simp)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlow.trans hle)
    have hustar_mem : ustar ∈ Q.domain := by
      by_contra hnot
      simp [NonnegQuadraticForm.toENNReal, hnot] at hQstar_lt_top
    let ustarD : Q.domain := ⟨ustar, hustar_mem⟩
    have hstar_min : ∀ v : Q.domain,
        (1 / 2 : ℝ) * Q.form ustarD - ⟪b, ustar⟫ ≤ (1 / 2 : ℝ) * Q.form v - ⟪b, (v : H)⟫ := by
      intro v
      obtain ⟨s, hsI, hsQ⟩ := hRecovery v
      have hsI_sub : Tendsto (fun j => I (φ (ψ j)) (s (φ (ψ j)))) atTop (𝓝 (v : H)) :=
        hsI.comp hcomp
      have hsQ_sub : Tendsto (fun j => ⟪A (φ (ψ j)) (s (φ (ψ j))), s (φ (ψ j))⟫) atTop
          (𝓝 (Q.form v)) := hsQ.comp hcomp
      have hinner_s : Tendsto (fun j => ⟪b_disc (φ (ψ j)), s (φ (ψ j))⟫) atTop
          (𝓝 ⟪b, (v : H)⟫) := by
        have h := tendsto_inner_of_weak_strong hb_sub_weak hsI_sub
        refine h.congr fun j => (I (φ (ψ j))).inner_map_map _ _
      have hQstar_le : Q.form ustarD ≤ Q.form v + 2 * (⟪b, ustar⟫ - ⟪b, (v : H)⟫) := by
        by_contra hlt
        push Not at hlt
        set δ : ℝ := (Q.form ustarD - (Q.form v + 2 * (⟪b, ustar⟫ - ⟪b, (v : H)⟫))) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hEv : ∀ᶠ j in atTop,
            ⟪A (φ (ψ j)) (u_disc (φ (ψ j))), u_disc (φ (ψ j))⟫ ≤ Q.form ustarD - δ := by
          have ht : Tendsto (fun j =>
              ⟪A (φ (ψ j)) (s (φ (ψ j))), s (φ (ψ j))⟫ +
              2 * (⟪b_disc (φ (ψ j)), u_disc (φ (ψ j))⟫ -
                ⟪b_disc (φ (ψ j)), s (φ (ψ j))⟫)) atTop
              (𝓝 (Q.form v + 2 * (⟪b, ustar⟫ - ⟪b, (v : H)⟫))) :=
            hsQ_sub.add (tendsto_const_nhds.mul (hinner_u.sub hinner_s))
          have hlt2 : Q.form v + 2 * (⟪b, ustar⟫ - ⟪b, (v : H)⟫) < Q.form ustarD - δ := by
            dsimp [δ]; linarith
          filter_upwards [ht.eventually (gt_mem_nhds hlt2)] with j hj
          have hdm := hdisc_min (φ (ψ j)) (s (φ (ψ j)))
          linarith
        have hEv_enn : ∀ᶠ j in atTop,
            ENNReal.ofReal ⟪A (φ (ψ j)) (u_disc (φ (ψ j))), u_disc (φ (ψ j))⟫ ≤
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
            have hnn := (hA_pos (φ (ψ j))).inner_nonneg_left (u_disc (φ (ψ j)))
            linarith
          · exact (ENNReal.ofReal_le_ofReal_iff (not_lt.mp hneg)).mp hle_enn
        linarith
      linarith
    have heq : ustarD = u := hu_uniq ustarD hmean_star hstar_min
    have heqH : ustar = (u : H) := congr_arg Subtype.val heq
    rw [heqH] at hustar
    exact ⟨ψ, hustar⟩
  have hQ_tendsto : Tendsto (fun k => ⟪A k (u_disc k), u_disc k⟫) atTop (𝓝 (Q.form u)) := by
    rw [hu_en]
    have h := tendsto_inner_of_weak_strong hb_weak hu_tendsto
    refine h.congr fun k => ?_
    rw [(hu_disc k).2, (I k).inner_map_map]
  refine ⟨hu_tendsto, hQ_tendsto, fun s ⟨hsI, hsQ⟩ => ?_⟩
  have hnorm_diff : Tendsto (fun k => ‖u_disc k - s k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖I k (u_disc k) - I k (s k)‖) atTop (𝓝 0) := by
      simpa using (hu_tendsto.sub hsI).norm
    refine h1.congr fun k => ?_
    rw [← map_sub, (I k).norm_map]
  have hQ_diff : Tendsto (fun k => ⟪A k (u_disc k - s k), u_disc k - s k⟫) atTop (𝓝 0) := by
    have hinner_u : Tendsto (fun k => ⟪b_disc k, u_disc k⟫) atTop (𝓝 ⟪b, (u : H)⟫) :=
      (tendsto_inner_of_weak_strong hb_weak hu_tendsto).congr fun k => (I k).inner_map_map _ _
    have hinner_s : Tendsto (fun k => ⟪b_disc k, s k⟫) atTop (𝓝 ⟪b, (u : H)⟫) :=
      (tendsto_inner_of_weak_strong hb_weak hsI).congr fun k => (I k).inner_map_map _ _
    have hlim : Tendsto (fun k =>
        ⟪A k (s k), s k⟫ - ⟪A k (u_disc k), u_disc k⟫ -
        2 * (⟪b_disc k, s k⟫ - ⟪b_disc k, u_disc k⟫)) atTop (𝓝 0) := by
      have h := (hsQ.sub hQ_tendsto).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hinner_s.sub hinner_u))
      simpa using h
    refine hlim.congr fun k => ?_
    have hsym : ⟪A k (s k), u_disc k⟫ = ⟪b_disc k, s k⟫ := by
      rw [(hA_pos k).isSymmetric (s k) (u_disc k), (hu_disc k).2, real_inner_comm]
    have h1 : ⟪A k (u_disc k - s k), u_disc k - s k⟫ =
        ⟪A k (u_disc k), u_disc k⟫ - 2 * ⟪b_disc k, s k⟫ + ⟪A k (s k), s k⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, (hu_disc k).2, hsym]
      ring
    have h2 : ⟪A k (u_disc k), u_disc k⟫ = ⟪b_disc k, u_disc k⟫ := by rw [(hu_disc k).2]
    linarith
  have hsqrt : Tendsto (fun k => Real.sqrt ⟪A k (u_disc k - s k), u_disc k - s k⟫) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hQ_diff)
  simpa using hnorm_diff.add hsqrt

end StepsOneToThree

end LaguerreLaplacian.Framework
