/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import LaguerreLaplacian.Framework.Resolvent
import LaguerreLaplacian.Framework.Spectral
import LaguerreLaplacian.Framework.Variational

/-!
# Convergence of Nonnegative Quadratic Forms (`prop:convergence`)

This file proves Proposition A.1 (`prop:convergence`, `appendices/framework.tex:7-60`):
- `prop_convergence`: abstract Hilbert-space formulation on `(H, one)` with `‖one‖ = 1`;
- `prop_convergence_L2`: literal `Lp ℝ 2 μ` specialization for a probability measure `μ`,
  with Bochner integrals `∫ x, b x ∂μ = 0` and `∫ x, b x * v x ∂μ`.

Both theorems are proved completely axiom-free (beyond standard Lean axioms) by assembling:
- `Framework.Variational` (Steps 1–3: closedness, compact embedding, Poincaré inequality,
  existence/uniqueness of discrete and continuum mean-zero solutions, strong solution/energy
  convergence, and recovery-sequence error bound);
- `Framework.Resolvent` (Step 4: self-adjointness of `L = Q.associatedOperator hDense`,
  compactness of `R = (1 + L)⁻¹`, and norm-resolvent convergence `‖R_k - R‖ → 0`);
- `Framework.Spectral` (Step 5: min-max eigenvalue identification and multiplicity, completeness
  of eigenfunctions, eigenvalue convergence `λ_{k,m} → λ_m`, and spectral projection norm
  convergence `‖Π_{k,m} - Π_m‖ → 0` across every spectral gap).
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section QuadraticForms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### `prop:convergence` (`appendices/framework.tex:7-26`) -/

/-- **Proposition A.1 (`prop:convergence`, abstract Hilbert-space formulation).**
Given a densely defined nonnegative quadratic form `Q` on a real Hilbert space `H` with unit
constant vector `one` (`‖one‖ = 1`) and a sequence of finite-dimensional real inner product spaces
`E k` with isometries `I k : E k →ₗᵢ[ℝ] H` sending `ones k` to `one` and positive semidefinite
operators `A k` satisfying the four estimates (i) uniform Poincaré, (ii) compactness,
(iii) lower bound, and (iv) recovery:
1. `Q` is closed;
2. for every sequence of mean-zero data `b_disc k` with `I k (b_disc k) ⇀ b` weakly in `H`,
   `b` is mean-zero, the discrete and continuum variational equations have unique mean-zero
   solutions `u_disc k` and `u ∈ D(L)` with `L u = b`, `I k (u_disc k) → u` strongly in `H`,
   `Q_k(u_disc k) → Q(u) = ⟪b, u⟫`, and every recovery sequence `s` for `u` satisfies
   `‖u_disc k - s k‖ + Q_k(u_disc k - s k)^{1/2} → 0`;
3. the associated operator `L` is self-adjoint with compact shifted resolvent, its eigenvalues
   (with multiplicity) are the finite min-max values `λ_m` and its eigenspaces span a dense
   subspace of `H`, `λ_{k,m} → λ_m` for every `m`, and `‖Π_{k,m} - Π_m‖ → 0` across every
   spectral gap `λ_m < λ_{m+1}`. -/
theorem prop_convergence
    [CompleteSpace H]
    (one : H) (hone : ‖one‖ = 1)
    (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H))
    (hone_mem : one ∈ Q.domain)
    (hQ_const : ∀ (v : Q.domain) (c : ℝ),
      Q.form (v + c • ⟨one, hone_mem⟩) = Q.form v)
    {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, FiniteDimensional ℝ (E k)]
    (ones : ∀ k, E k)
    (I : ∀ k, E k →ₗᵢ[ℝ] H)
    (hI_ones : ∀ k, I k (ones k) = one)
    (A : ∀ k, E k →ₗ[ℝ] E k)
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
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    let L := Q.associatedOperator hDense
    Q.IsClosed ∧
    (∀ (b_disc : ∀ k, E k) (b : H),
      (∀ k, ⟪b_disc k, ones k⟫ = 0) →
      Tendsto (fun k => toWeakSpace ℝ H (I k (b_disc k))) atTop (𝓝 (toWeakSpace ℝ H b)) →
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
              Real.sqrt ⟪A k (u_disc k - s k), u_disc k - s k⟫) atTop (𝓝 0)) ∧
    IsSelfAdjoint L ∧
    HasCompactShiftedResolvent L ∧
    (∀ μ : ℝ, μ < 0 → pmapEigenspace L μ = ⊥) ∧
    (∀ μ : ℝ≥0,
      FiniteDimensional ℝ (pmapEigenspace L μ) ∧
      { m : ℕ | Q.minMaxEigenvalue m = (μ : ℝ≥0∞) }.Finite ∧
      { m : ℕ | Q.minMaxEigenvalue m = (μ : ℝ≥0∞) }.ncard =
        Module.finrank ℝ (pmapEigenspace L μ)) ∧
    (⨆ μ : ℝ, pmapEigenspace L μ)ᗮ = ⊥ ∧
    (∀ m : ℕ, Tendsto (fun k => discreteEigenvalue (hA_pos k) m)
      atTop (𝓝 (Q.minMaxEigenvalue m))) ∧
    (∀ m : ℕ, Q.minMaxEigenvalue m < Q.minMaxEigenvalue (m + 1) →
      Module.finrank ℝ (spectralSubspace L (Q.minMaxEigenvalue m)) = m + 1 ∧
      (∀ᶠ k in atTop,
        discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) ∧
        Module.finrank ℝ (discreteSpectralSubspace (A k) (I k)
          (discreteEigenvalue (hA_pos k) m)) = m + 1) ∧
      Tendsto (fun k => ‖discreteSpectralProjection (A k) (I k)
          (discreteEigenvalue (hA_pos k) m) -
        spectralProjection L (Q.minMaxEigenvalue m)‖) atTop (𝓝 0)) := by
  have hClosed : Q.IsClosed := isClosed_of_estimates hLower hRecovery
  have hR_compact : IsCompactOperator (shiftedResolvent Q hClosed) :=
    shiftedResolvent_isCompact hClosed hCompact hRecovery
  have hR_norm : Tendsto (fun k =>
      ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖) atTop (𝓝 0) :=
    discreteShiftedResolvent_tendsto_opNorm hClosed hA_pos hCompact hLower hRecovery
  refine ⟨hClosed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b_disc b hb_disc hb_weak
    exact solution_convergence hone hDense hone_mem hQ_const hI_ones hA_pos hQ_disc_const
      hPoincare hCompact hLower hRecovery b_disc b hb_disc hb_weak
  · exact associatedOperator_isSelfAdjoint Q hClosed hDense
  · exact hasCompactShiftedResolvent_of_estimates hClosed hDense hCompact hRecovery
  · intro μ hμ
    exact pmapEigenspace_eq_bot_of_neg Q hDense hμ
  · intro μ
    exact minMaxEigenvalue_multiplicity Q hClosed hDense hR_compact μ
  · exact orthogonalComplement_iSup_pmapEigenspace_eq_bot Q hClosed hDense hR_compact
  · intro m
    exact discreteEigenvalue_tendsto_minMaxEigenvalue hClosed hDense hR_compact hA_pos hR_norm m
  · intro m hgap
    exact spectralProjection_tendsto_of_gap hClosed hDense hR_compact hA_pos hR_norm hgap

/-- **Proposition A.1 (`prop:convergence`, literal `L^2(μ)` specialization).**
Direct instantiation of `prop_convergence` on `Lp ℝ 2 μ` for a probability measure `μ`,
writing the zero-mean condition and variational functional literally with Bochner integrals
`∫ x, b x ∂μ = 0` and `∫ x, b x * v x ∂μ` (`appendices/framework.tex:7-26`). -/
theorem prop_convergence_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : NonnegQuadraticForm (Lp ℝ 2 μ))
    (hDense : Dense (Q.domain : Set (Lp ℝ 2 μ)))
    (hone_mem : Lp.const 2 μ (1 : ℝ) ∈ Q.domain)
    (hQ_const : ∀ (v : Q.domain) (c : ℝ),
      Q.form (v + c • ⟨Lp.const 2 μ (1 : ℝ), hone_mem⟩) = Q.form v)
    {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, FiniteDimensional ℝ (E k)]
    (ones : ∀ k, E k)
    (I : ∀ k, E k →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hI_ones : ∀ k, I k (ones k) = Lp.const 2 μ (1 : ℝ))
    (A : ∀ k, E k →ₗ[ℝ] E k)
    (hA_pos : ∀ k, (A k).IsPositive)
    (hQ_disc_const : ∀ (k : ℕ) (v : E k) (c : ℝ),
      ⟪A k (v + c • ones k), v + c • ones k⟫ = ⟪A k v, v⟫)
    (hPoincare : ∃ C : ℝ, ∀ (k : ℕ) (v : E k),
      ‖v - ⟪v, ones k⟫ • ones k‖ ^ 2 ≤ C * ⟪A k v, v⟫)
    (hCompact : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)),
        (∃ M : ℝ, ∀ j, ‖v j‖ + ⟪A (φ j) (v j), v j⟫ ≤ M) →
        ∃ (ψ : ℕ → ℕ) (u : Lp ℝ 2 μ), StrictMono ψ ∧
          Tendsto (fun j => I (φ (ψ j)) (v (ψ j))) atTop (𝓝 u))
    (hLower : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (v : ∀ j, E (φ j)) (u : Lp ℝ 2 μ),
        Tendsto (fun j => I (φ j) (v j)) atTop (𝓝 u) →
        Q.toENNReal u ≤ liminf (fun j => ENNReal.ofReal ⟪A (φ j) (v j), v j⟫) atTop)
    (hRecovery : ∀ v : Q.domain, ∃ s : ∀ k, E k, IsRecoverySeq I A Q v s) :
    let L := Q.associatedOperator hDense
    Q.IsClosed ∧
    (∀ (b_disc : ∀ k, E k) (b : Lp ℝ 2 μ),
      (∀ k, ⟪b_disc k, ones k⟫ = 0) →
      Tendsto (fun k => toWeakSpace ℝ (Lp ℝ 2 μ) (I k (b_disc k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) b)) →
      (∫ x, b x ∂μ = 0) ∧
      (∀ k, ∃! u_k : E k, ⟪u_k, ones k⟫ = 0 ∧ A k u_k = b_disc k) ∧
      ∃ u : Q.domain,
        ((∫ x, (u : Lp ℝ 2 μ) x ∂μ = 0) ∧
          ∀ v : Q.domain,
            (1 / 2 : ℝ) * Q.form u - ∫ x, b x * (u : Lp ℝ 2 μ) x ∂μ ≤
            (1 / 2 : ℝ) * Q.form v - ∫ x, b x * (v : Lp ℝ 2 μ) x ∂μ) ∧
        (∀ u' : Q.domain,
          (∫ x, (u' : Lp ℝ 2 μ) x ∂μ = 0) →
          (∀ v : Q.domain,
            (1 / 2 : ℝ) * Q.form u' - ∫ x, b x * (u' : Lp ℝ 2 μ) x ∂μ ≤
            (1 / 2 : ℝ) * Q.form v - ∫ x, b x * (v : Lp ℝ 2 μ) x ∂μ) →
          u' = u) ∧
        (∃ hu : (u : Lp ℝ 2 μ) ∈ L.domain, L ⟨u, hu⟩ = b) ∧
        Q.form u = ∫ x, b x * (u : Lp ℝ 2 μ) x ∂μ ∧
        ∀ u_disc : ∀ k, E k,
          (∀ k, ⟪u_disc k, ones k⟫ = 0 ∧ A k (u_disc k) = b_disc k) →
          Tendsto (fun k => I k (u_disc k)) atTop (𝓝 (u : Lp ℝ 2 μ)) ∧
          Tendsto (fun k => ⟪A k (u_disc k), u_disc k⟫) atTop (𝓝 (Q.form u)) ∧
          ∀ s : ∀ k, E k, IsRecoverySeq I A Q u s →
            Tendsto (fun k => ‖u_disc k - s k‖ +
              Real.sqrt ⟪A k (u_disc k - s k), u_disc k - s k⟫) atTop (𝓝 0)) ∧
    IsSelfAdjoint L ∧
    HasCompactShiftedResolvent L ∧
    (∀ μ₀ : ℝ, μ₀ < 0 → pmapEigenspace L μ₀ = ⊥) ∧
    (∀ μ₀ : ℝ≥0,
      FiniteDimensional ℝ (pmapEigenspace L μ₀) ∧
      { m : ℕ | Q.minMaxEigenvalue m = (μ₀ : ℝ≥0∞) }.Finite ∧
      { m : ℕ | Q.minMaxEigenvalue m = (μ₀ : ℝ≥0∞) }.ncard =
        Module.finrank ℝ (pmapEigenspace L μ₀)) ∧
    (⨆ μ₀ : ℝ, pmapEigenspace L μ₀)ᗮ = ⊥ ∧
    (∀ m : ℕ, Tendsto (fun k => discreteEigenvalue (hA_pos k) m)
      atTop (𝓝 (Q.minMaxEigenvalue m))) ∧
    (∀ m : ℕ, Q.minMaxEigenvalue m < Q.minMaxEigenvalue (m + 1) →
      Module.finrank ℝ (spectralSubspace L (Q.minMaxEigenvalue m)) = m + 1 ∧
      (∀ᶠ k in atTop,
        discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) ∧
        Module.finrank ℝ (discreteSpectralSubspace (A k) (I k)
          (discreteEigenvalue (hA_pos k) m)) = m + 1) ∧
      Tendsto (fun k => ‖discreteSpectralProjection (A k) (I k)
          (discreteEigenvalue (hA_pos k) m) -
        spectralProjection L (Q.minMaxEigenvalue m)‖) atTop (𝓝 0)) := by
  have hone : ‖Lp.const 2 μ (1 : ℝ)‖ = 1 := by
    rw [Lp.norm_const' (p := 2) (μ := μ) (c := (1 : ℝ)) (by norm_num) (by norm_num)]
    simp [probReal_univ]
  have hinner_eq : ∀ f g : Lp ℝ 2 μ, ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_one : ∀ f : Lp ℝ 2 μ, ⟪f, Lp.const 2 μ (1 : ℝ)⟫ = ∫ x, f x ∂μ := by
    intro f
    rw [hinner_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ))] with x hx
    rw [hx]
    simp
  have hmain := prop_convergence (Lp.const 2 μ (1 : ℝ)) hone Q hDense hone_mem hQ_const
    ones I hI_ones A hA_pos hQ_disc_const hPoincare hCompact hLower hRecovery
  simpa only [hinner_one, hinner_eq] using hmain

end QuadraticForms

end LaguerreLaplacian.Framework
