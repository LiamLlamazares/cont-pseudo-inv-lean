/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.Defs
public import Mathlib.Analysis.Matrix.Hermitian

import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin

/-!
# Mass-Weighted Inner Product Space and Euclidean Spectrum (`cor:euclidean-spectrum`)

This file formalizes the mass-weighted inner product space `WeightedVec`, the mass-normalized
operator `A_N = M_N⁻¹ L_N` (`sections/setting.tex:211`), and Corollary 2.1
(`cor:euclidean-spectrum`, `sections/setting.tex:288-298`):
- `euclidean_eigenvalues_bounds`: fixed-`N` two-sided min-max eigenvalue comparison between
  the Euclidean eigenvalues of a symmetric positive semidefinite matrix `L` and the mass-weighted
  eigenvalues of `A = M⁻¹ L`;
- `cor_euclidean_spectrum`: equal-mass spectral gap scaling `n_k * λ^{euc}_{k,2} → λ_2`,
  divergence of the largest mass-weighted eigenvalue `λ_{k, n_k} → +∞`, and divergence of the
  condition number `λ_{k, n_k} / λ_{k, 2} → +∞`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace LaguerreLaplacian.Framework

/-! ### Mass-weighted inner product space and `cor:euclidean-spectrum` -/

section EuclideanSpectrum

/-- `ℝ^n` equipped with the positive-weight mass inner product
`⟪u, v⟫_m = ∑ i, m i * u i * v i` (`sections/setting.tex:211`). -/
structure WeightedVec {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) where
  /-- Underlying coordinate vector in `ℝ^n`. -/
  toFun : Fin n → ℝ

namespace WeightedVec

variable {n : ℕ} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}

@[ext]
lemma ext {u v : WeightedVec m hm} (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup (WeightedVec m hm) where
  add u v := ⟨u.toFun + v.toFun⟩
  add_assoc u v w := ext (add_assoc u.toFun v.toFun w.toFun)
  zero := ⟨0⟩
  zero_add u := ext (zero_add u.toFun)
  add_zero u := ext (add_zero u.toFun)
  nsmul n u := ⟨n • u.toFun⟩
  nsmul_zero u := ext (zero_nsmul u.toFun)
  nsmul_succ n u := ext (succ_nsmul u.toFun n)
  neg u := ⟨-u.toFun⟩
  zsmul n u := ⟨n • u.toFun⟩
  zsmul_zero' u := ext (zero_zsmul u.toFun)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.toFun)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.toFun)
  neg_add_cancel u := ext (neg_add_cancel u.toFun)
  add_comm u v := ext (add_comm u.toFun v.toFun)

instance : Module ℝ (WeightedVec m hm) where
  smul c u := ⟨c • u.toFun⟩
  one_smul u := ext (one_smul ℝ u.toFun)
  mul_smul c d u := ext (mul_smul c d u.toFun)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.toFun v.toFun)
  add_smul c d u := ext (add_smul c d u.toFun)
  zero_smul u := ext (zero_smul ℝ u.toFun)

/-- Linear equivalence identifying `WeightedVec m hm` with `Fin n → ℝ`. -/
def toFunLinearEquiv (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    WeightedVec m hm ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := WeightedVec.toFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := WeightedVec.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `InnerProductSpace.Core` for the mass inner product `⟪u, v⟫_m = ∑ i, m i * u i * v i`. -/
@[instance_reducible]
def innerCore (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    InnerProductSpace.Core ℝ (WeightedVec m hm) where
  inner u v := ∑ i : Fin n, m i * u.toFun i * v.toFun i
  conj_inner_symm u v := by
    simp only [conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmi : 0 ≤ m i := (hm i).le
    have hsq : 0 ≤ u.toFun i * u.toFun i := mul_self_nonneg (u.toFun i)
    calc
      0 ≤ m i * (u.toFun i * u.toFun i) := mul_nonneg hmi hsq
      _ = m i * u.toFun i * u.toFun i := by ring
  definite u hu := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ m i * u.toFun i * u.toFun i := by
      intro i _
      have hmi : 0 ≤ m i := (hm i).le
      calc
        0 ≤ m i * (u.toFun i * u.toFun i) := mul_nonneg hmi (mul_self_nonneg _)
        _ = m i * u.toFun i * u.toFun i := by ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hu
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hmul : m i * (u.toFun i * u.toFun i) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hmi | hsq
    · exact absurd hmi (hm i).ne'
    · exact mul_self_eq_zero.mp hsq
  add_left u v w := by
    change (∑ i : Fin n, m i * (u.toFun i + v.toFun i) * w.toFun i) =
      (∑ i : Fin n, m i * u.toFun i * w.toFun i) +
      (∑ i : Fin n, m i * v.toFun i * w.toFun i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  smul_left u v c := by
    change (∑ i : Fin n, m i * (c * u.toFun i) * v.toFun i) =
      c * ∑ i : Fin n, m i * u.toFun i * v.toFun i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

noncomputable instance : NormedAddCommGroup (WeightedVec m hm) :=
  (innerCore m hm).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (WeightedVec m hm) :=
  InnerProductSpace.ofCore (innerCore m hm).toCore

instance : FiniteDimensional ℝ (WeightedVec m hm) :=
  (toFunLinearEquiv m hm).symm.finiteDimensional

lemma finrank_weightedVec (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    Module.finrank ℝ (WeightedVec m hm) = n := by
  rw [(toFunLinearEquiv m hm).finrank_eq, Module.finrank_fin_fun]

lemma inner_def (u v : WeightedVec m hm) :
    ⟪u, v⟫ = ∑ i : Fin n, m i * u.toFun i * v.toFun i :=
  rfl

/-- The all-ones vector `1 = (1, ..., 1)ᵀ ∈ WeightedVec m hm`. -/
def ones : WeightedVec m hm := ⟨fun _ => 1⟩

lemma norm_ones_sq : ‖(ones : WeightedVec m hm)‖ ^ 2 = ∑ i : Fin n, m i := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  simp [ones]

end WeightedVec

/-- The mass-normalized operator `A_N = M_N⁻¹ L_N` acting on `WeightedVec m hm`
(`sections/setting.tex:211`). -/
noncomputable def massNormalizedOp {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (L : Matrix (Fin n) (Fin n) ℝ) : WeightedVec m hm →ₗ[ℝ] WeightedVec m hm where
  toFun u := ⟨fun i => (m i)⁻¹ * (L *ᵥ u.toFun) i⟩
  map_add' u v := by
    ext i
    change (m i)⁻¹ * (L *ᵥ (u.toFun + v.toFun)) i =
      (m i)⁻¹ * (L *ᵥ u.toFun) i + (m i)⁻¹ * (L *ᵥ v.toFun) i
    rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' c u := by
    ext i
    change (m i)⁻¹ * (L *ᵥ (c • u.toFun)) i = c * ((m i)⁻¹ * (L *ᵥ u.toFun) i)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma massNormalizedOp_inner {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (L : Matrix (Fin n) (Fin n) ℝ) (u v : WeightedVec m hm) :
    ⟪massNormalizedOp hm L u, v⟫ = (L *ᵥ u.toFun) ⬝ᵥ v.toFun := by
  rw [WeightedVec.inner_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change m i * ((m i)⁻¹ * (L *ᵥ u.toFun) i) * v.toFun i = (L *ᵥ u.toFun) i * v.toFun i
  rw [← mul_assoc, mul_inv_cancel₀ (hm i).ne', one_mul]

/-- If `L` is symmetric positive semidefinite, then `A = M⁻¹ L` is positive (symmetric and
positive semidefinite) with respect to the mass inner product `⟪·, ·⟫_m`. -/
lemma massNormalizedOp_isPositive {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) :
    (massNormalizedOp hm L).IsPositive := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [massNormalizedOp_inner, real_inner_comm, massNormalizedOp_inner]
    have hsymm : Lᵀ = L := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isHermitian
    calc
      (L *ᵥ u.toFun) ⬝ᵥ v.toFun = v.toFun ⬝ᵥ (L *ᵥ u.toFun) := dotProduct_comm _ _
      _ = (v.toFun ᵥ* L) ⬝ᵥ u.toFun := Matrix.dotProduct_mulVec _ _ _
      _ = (Lᵀ *ᵥ v.toFun) ⬝ᵥ u.toFun := by rw [Matrix.mulVec_transpose]
      _ = (L *ᵥ v.toFun) ⬝ᵥ u.toFun := by rw [hsymm]
  · simp only [RCLike.re_to_real, massNormalizedOp_inner]
    rw [dotProduct_comm]
    simpa using hL.dotProduct_mulVec_nonneg u.toFun

/-- The eigenvalues of a real symmetric `n × n` matrix `L` for the Euclidean inner product,
sorted in **nondecreasing** order (`λ^{euc}_{N,1} ≤ ⋯ ≤ λ^{euc}_{N,N}`, 0-indexed). -/
noncomputable def ascendingMatrixEigenvalues {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) : Fin n → ℝ :=
  ascendingEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL) finrank_euclideanSpace_fin

/-- The `m`-th Euclidean eigenvalue of a real symmetric positive semidefinite `n × n` matrix `L`
in `[0, +∞]` (0-indexed), equal to `ascendingMatrixEigenvalues hL.isHermitian ⟨m, hm⟩` when
`m < n` and `+∞` when `m ≥ n`. -/
noncomputable def discreteMatrixEigenvalue {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (m : ℕ) : ℝ≥0∞ :=
  if hm : m < n then
    ENNReal.ofReal (ascendingMatrixEigenvalues hL.isHermitian ⟨m, hm⟩)
  else
    ⊤

/-! ### Finite-dimensional Courant--Fischer min-max helpers -/

private lemma ascendingEigenvalues_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : A.IsPositive)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (j : Fin n) :
    0 ≤ ascendingEigenvalues hA.isSymmetric hn j :=
  hA.nonneg_eigenvalues hn j.rev

private lemma norm_sq_eq_sum_ascendingBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (x : E) :
    let b : OrthonormalBasis (Fin n) ℝ E := (hT.eigenvectorBasis hn).reindex Fin.revPerm
    ‖x‖ ^ 2 = ∑ k : Fin n, (b.repr x k) ^ 2 := by
  intro b
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_self_eq_sum_ascendingEigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (x : E) :
    let b : OrthonormalBasis (Fin n) ℝ E := (hT.eigenvectorBasis hn).reindex Fin.revPerm
    ⟪T x, x⟫ = ∑ k : Fin n, ascendingEigenvalues hT hn k * (b.repr x k) ^ 2 := by
  intro b
  rw [← b.repr.inner_map_map (T x) x, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoord : b.repr (T x) k = ascendingEigenvalues hT hn k * b.repr x k := by
    have h1 : b.repr (T x) k = (hT.eigenvectorBasis hn).repr (T x) k.rev := by
      simp [b, OrthonormalBasis.repr_apply_apply]
    have h2 : b.repr x k = (hT.eigenvectorBasis hn).repr x k.rev := by
      simp [b, OrthonormalBasis.repr_apply_apply]
    rw [h1, h2, hT.eigenvectorBasis_apply_self_apply]
    rfl
  rw [hcoord]
  ring

/-- Upper min-max half: there exists a `(j + 1)`-dimensional subspace on which the quadratic form
is bounded above by `λ_j * ‖x‖^2`. -/
private lemma exists_subspace_inner_le_ascendingEigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (j : Fin n) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = j.val + 1 ∧
      ∀ x ∈ V, ⟪T x, x⟫ ≤ ascendingEigenvalues hT hn j * ‖x‖ ^ 2 := by
  let b : OrthonormalBasis (Fin n) ℝ E := (hT.eigenvectorBasis hn).reindex Fin.revPerm
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Finset.Iic j => b i.1)
  refine ⟨V, ?_, ?_⟩
  · have hli : LinearIndependent ℝ (fun i : Finset.Iic j => b i.1) :=
      b.toBasis.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Iic]
  · intro x hx
    have hzero : ∀ k : Fin n, j < k → b.repr x k = 0 := by
      intro k hk
      rw [b.repr_apply_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        have hne : k ≠ i.1 := ne_of_gt (lt_of_le_of_lt (Finset.mem_Iic.mp i.2) hk)
        exact b.orthonormal.2 hne
      · exact inner_zero_right _
      · intro u v _ _ hu hv
        rw [inner_add_right, hu, hv, add_zero]
      · intro c u _ hu
        rw [real_inner_smul_right, hu, mul_zero]
    rw [inner_self_eq_sum_ascendingEigenvalues hT hn x, norm_sq_eq_sum_ascendingBasis hT hn x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hkj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (ascendingEigenvalues_monotone hT hn hkj) (sq_nonneg _)
    · have hk : j < k := lt_of_not_ge hkj
      change ascendingEigenvalues hT hn k * (b.repr x k) ^ 2 ≤
        ascendingEigenvalues hT hn j * (b.repr x k) ^ 2
      rw [hzero k hk, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Lower min-max half: every subspace of dimension `j + 1` contains a nonzero vector on which
the quadratic form is bounded below by `λ_j * ‖x‖^2`. -/
private lemma exists_ne_zero_ascendingEigenvalues_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (j : Fin n)
    (V : Submodule ℝ E) (hV : Module.finrank ℝ V = j.val + 1) :
    ∃ x ∈ V, x ≠ 0 ∧ ascendingEigenvalues hT hn j * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  let b : OrthonormalBasis (Fin n) ℝ E := (hT.eigenvectorBasis hn).reindex Fin.revPerm
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Finset.Ici j => b i.1)
  have hW : Module.finrank ℝ W = n - j.val := by
    have hli : LinearIndependent ℝ (fun i : Finset.Ici j => b i.1) :=
      b.toBasis.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Ici]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank ℝ (V ⊔ W : Submodule ℝ E) ≤ n := hn ▸ Submodule.finrank_le _
  have hinf_pos : 0 < Module.finrank ℝ (V ⊓ W : Submodule ℝ E) := by
    have hjlt : j.val < n := j.isLt
    omega
  have hinf_ne_bot : (V ⊓ W : Submodule ℝ E) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨x, hxVW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  obtain ⟨hxV, hxW⟩ := hxVW
  refine ⟨x, hxV, hxne, ?_⟩
  have hzero : ∀ k : Fin n, k < j → b.repr x k = 0 := by
    intro k hk
    rw [b.repr_apply_apply]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
    · rintro _ ⟨i, rfl⟩
      have hne : k ≠ i.1 := ne_of_lt (lt_of_lt_of_le hk (Finset.mem_Ici.mp i.2))
      exact b.orthonormal.2 hne
    · exact inner_zero_right _
    · intro u v _ _ hu hv
      rw [inner_add_right, hu, hv, add_zero]
    · intro c u _ hu
      rw [real_inner_smul_right, hu, mul_zero]
  rw [inner_self_eq_sum_ascendingEigenvalues hT hn x, norm_sq_eq_sum_ascendingBasis hT hn x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hjk : j ≤ k
  · exact mul_le_mul_of_nonneg_right (ascendingEigenvalues_monotone hT hn hjk) (sq_nonneg _)
  · have hk : k < j := lt_of_not_ge hjk
    change ascendingEigenvalues hT hn j * (b.repr x k) ^ 2 ≤
      ascendingEigenvalues hT hn k * (b.repr x k) ^ 2
    rw [hzero k hk, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Linear equivalence transferring coordinates between `WeightedVec m hm` and
`EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def weightedToEuclidean {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    WeightedVec m hm ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WeightedVec.toFunLinearEquiv m hm).trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv

private lemma weightedToEuclidean_inner_matrix {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (L : Matrix (Fin n) (Fin n) ℝ) (u : WeightedVec m hm) :
    ⟪L.toEuclideanLin (weightedToEuclidean m hm u), weightedToEuclidean m hm u⟫ =
      ⟪massNormalizedOp hm L u, u⟫ := by
  rw [massNormalizedOp_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_comm]
  rfl

private lemma weightedVec_norm_sq_bounds {n : ℕ} [NeZero n] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (u : WeightedVec m hm) :
    (Finset.univ.inf' Finset.univ_nonempty m) * ‖weightedToEuclidean m hm u‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
    ‖u‖ ^ 2 ≤ (Finset.univ.sup' Finset.univ_nonempty m) * ‖weightedToEuclidean m hm u‖ ^ 2 := by
  have hnorm_u : ‖u‖ ^ 2 = ∑ i : Fin n, m i * (u.toFun i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WeightedVec.inner_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnorm_euc : ‖weightedToEuclidean m hm u‖ ^ 2 = ∑ i : Fin n, (u.toFun i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖u.toFun i‖ ^ 2 = (u.toFun i) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_u, hnorm_euc, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le m (Finset.mem_univ i)) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' m (Finset.mem_univ i)) (sq_nonneg _)

/-- **Fixed-`N` two-sided min-max bound of `cor:euclidean-spectrum`**
(`sections/setting.tex:290-293`).
For any symmetric positive semidefinite matrix `L` and positive mass vector `m`, the ascending
Euclidean eigenvalues `λ^{euc}_j` of `L` and mass-weighted eigenvalues `λ_j` of `A = M⁻¹ L`
satisfy `(min_i m_i) * λ_j ≤ λ^{euc}_j ≤ (max_i m_i) * λ_j` for all `j : Fin n`. -/
theorem euclidean_eigenvalues_bounds
    {n : ℕ} [NeZero n]
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef)
    (j : Fin n) :
    (Finset.univ.inf' Finset.univ_nonempty m) *
        ascendingEigenvalues (massNormalizedOp_isPositive hm hL).isSymmetric
          (WeightedVec.finrank_weightedVec m hm) j ≤
      ascendingMatrixEigenvalues hL.isHermitian j ∧
    ascendingMatrixEigenvalues hL.isHermitian j ≤
      (Finset.univ.sup' Finset.univ_nonempty m) *
        ascendingEigenvalues (massNormalizedOp_isPositive hm hL).isSymmetric
          (WeightedVec.finrank_weightedVec m hm) j := by
  let hA := massNormalizedOp_isPositive hm hL
  let hE := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL.isHermitian
  let e := weightedToEuclidean m hm
  let lamA := ascendingEigenvalues hA.isSymmetric (WeightedVec.finrank_weightedVec m hm) j
  let lamE := ascendingMatrixEigenvalues hL.isHermitian j
  have hlamA_nonneg : 0 ≤ lamA :=
    ascendingEigenvalues_nonneg hA (WeightedVec.finrank_weightedVec m hm) j
  constructor
  · obtain ⟨VE, hVE_dim, hVE_bound⟩ :=
      exists_subspace_inner_le_ascendingEigenvalues hE finrank_euclideanSpace_fin j
    let VA : Submodule ℝ (WeightedVec m hm) := VE.map e.symm.toLinearMap
    have hVA_dim : Module.finrank ℝ VA = j.val + 1 := by
      rw [e.symm.finrank_map_eq VE, hVE_dim]
    obtain ⟨u, huVA, hu_ne, hu_bound⟩ :=
      exists_ne_zero_ascendingEigenvalues_le_inner hA.isSymmetric
        (WeightedVec.finrank_weightedVec m hm) j VA hVA_dim
    obtain ⟨y, hyVE, rfl⟩ := huVA
    have hy_ne : y ≠ 0 := fun h0 => hu_ne (by simp [h0])
    have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
    have hnorm := (weightedVec_norm_sq_bounds hm (e.symm y)).1
    have hey : e (e.symm y) = y := e.apply_symm_apply y
    rw [hey] at hnorm
    have hquad : ⟪massNormalizedOp hm L (e.symm y), e.symm y⟫ = ⟪L.toEuclideanLin y, y⟫ := by
      rw [← weightedToEuclidean_inner_matrix hm L (e.symm y), hey]
    have hmul : (Finset.univ.inf' Finset.univ_nonempty m * lamA) * ‖y‖ ^ 2 ≤ lamE * ‖y‖ ^ 2 := by
      calc
        (Finset.univ.inf' Finset.univ_nonempty m * lamA) * ‖y‖ ^ 2
            = lamA * (Finset.univ.inf' Finset.univ_nonempty m * ‖y‖ ^ 2) := by ring
        _ ≤ lamA * ‖e.symm y‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm hlamA_nonneg
        _ ≤ ⟪massNormalizedOp hm L (e.symm y), e.symm y⟫ := hu_bound
        _ = ⟪L.toEuclideanLin y, y⟫ := hquad
        _ ≤ lamE * ‖y‖ ^ 2 := hVE_bound y hyVE
    exact le_of_mul_le_mul_right hmul hy_sq_pos
  · obtain ⟨VA, hVA_dim, hVA_bound⟩ :=
      exists_subspace_inner_le_ascendingEigenvalues hA.isSymmetric
        (WeightedVec.finrank_weightedVec m hm) j
    let VE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := VA.map e.toLinearMap
    have hVE_dim : Module.finrank ℝ VE = j.val + 1 := by
      rw [e.finrank_map_eq VA, hVA_dim]
    obtain ⟨y, hyVE, hy_ne, hy_bound⟩ :=
      exists_ne_zero_ascendingEigenvalues_le_inner hE finrank_euclideanSpace_fin j VE hVE_dim
    obtain ⟨u, huVA, rfl⟩ := hyVE
    have hy_sq_pos : 0 < ‖e u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
    have hnorm := (weightedVec_norm_sq_bounds hm u).2
    have hquad : ⟪L.toEuclideanLin (e u), e u⟫ = ⟪massNormalizedOp hm L u, u⟫ :=
      weightedToEuclidean_inner_matrix hm L u
    have hmul : lamE * ‖e u‖ ^ 2 ≤
        (Finset.univ.sup' Finset.univ_nonempty m * lamA) * ‖e u‖ ^ 2 := by
      calc
        lamE * ‖e u‖ ^ 2
            ≤ ⟪L.toEuclideanLin (e u), e u⟫ := hy_bound
        _ = ⟪massNormalizedOp hm L u, u⟫ := hquad
        _ ≤ lamA * ‖u‖ ^ 2 := hVA_bound u huVA
        _ ≤ lamA * (Finset.univ.sup' Finset.univ_nonempty m * ‖e u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnorm hlamA_nonneg
        _ = (Finset.univ.sup' Finset.univ_nonempty m * lamA) * ‖e u‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul hy_sq_pos

/-! ### Asymptotic convergence helpers for `cor_euclidean_spectrum` -/

private lemma eventually_lt_of_tendsto_discreteEigenvalue
    {n : ℕ → ℕ}
    {m : ∀ k, Fin (n k) → ℝ} (hm : ∀ k i, 0 < m k i)
    {L : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hL : ∀ k, (L k).PosSemidef)
    {j : ℕ} {r : ℝ}
    (hconv : Tendsto (fun k => discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j)
      atTop (𝓝 (ENNReal.ofReal r))) :
    ∀ᶠ k in atTop, j < n k := by
  have hlt_top : ∀ᶠ k in atTop,
      discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j < ⊤ :=
    hconv.eventually (isOpen_Iio.mem_nhds ENNReal.ofReal_lt_top)
  refine hlt_top.mono fun k hk => ?_
  by_contra hnot
  have hfin : ¬ j < Module.finrank ℝ (WeightedVec (m k) (hm k)) := by
    rwa [WeightedVec.finrank_weightedVec]
  simp [discreteEigenvalue, hfin] at hk

private lemma tendsto_toReal_discreteEigenvalue
    {n : ℕ → ℕ}
    {m : ∀ k, Fin (n k) → ℝ} (hm : ∀ k i, 0 < m k i)
    {L : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hL : ∀ k, (L k).PosSemidef)
    {j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hconv : Tendsto (fun k => discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j)
      atTop (𝓝 (ENNReal.ofReal r))) :
    Tendsto (fun k => (discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j).toReal)
      atTop (𝓝 r) := by
  have hcont := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hconv
  rwa [ENNReal.toReal_ofReal hr] at hcont

private lemma discreteEigenvalue_toReal_eq
    {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef)
    {j : ℕ} (hj : j < n) :
    (discreteEigenvalue (massNormalizedOp_isPositive hm hL) j).toReal =
      ascendingEigenvalues (massNormalizedOp_isPositive hm hL).isSymmetric
        (WeightedVec.finrank_weightedVec m hm) ⟨j, hj⟩ := by
  rw [discreteEigenvalue_eq_of_lt (massNormalizedOp_isPositive hm hL)
    (WeightedVec.finrank_weightedVec m hm) hj,
    ENNReal.toReal_ofReal (ascendingEigenvalues_nonneg (massNormalizedOp_isPositive hm hL)
      (WeightedVec.finrank_weightedVec m hm) ⟨j, hj⟩)]

/-- **Corollary 2.1 (`cor:euclidean-spectrum`, `sections/setting.tex:288-298`).**
Parameterized by the spectral convergence interface of `thm:main` (ii):
1. Two-sided min-max eigenvalue bounds between `L_k` and `A_k = M_k⁻¹ L_k` for all `k` and `j`;
2. Under equal masses `m_k^i = 1 / n_k`, the scaled Euclidean spectral gap satisfies
   `n_k * λ^{euc}_{k, 2} → λ_2` (0-indexed: index `1`);
3. The largest eigenvalue `λ_{k, n_k}` of `A_k` diverges to `+∞`;
4. The condition number `λ_{k, n_k} / λ_{k, 2}` of `A_k` diverges to `+∞`. -/
theorem cor_euclidean_spectrum
    {n : ℕ → ℕ} [∀ k, NeZero (n k)]
    {m : ∀ k, Fin (n k) → ℝ} (hm : ∀ k i, 0 < m k i)
    {L : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hL : ∀ k, (L k).PosSemidef)
    {lam : ℕ → ℝ} (hlam_pos : 0 < lam 1) (hlam_top : Tendsto lam atTop atTop)
    (hconv : ∀ j : ℕ,
      Tendsto (fun k => discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j)
        atTop (𝓝 (ENNReal.ofReal (lam j)))) :
    let eigA := fun k =>
      ascendingEigenvalues (massNormalizedOp_isPositive (hm k) (hL k)).isSymmetric
        (WeightedVec.finrank_weightedVec (m k) (hm k))
    let eigEuc := fun k => ascendingMatrixEigenvalues (hL k).isHermitian
    (∀ (k : ℕ) (j : Fin (n k)),
      (Finset.univ.inf' Finset.univ_nonempty (m k)) * eigA k j ≤ eigEuc k j ∧
      eigEuc k j ≤ (Finset.univ.sup' Finset.univ_nonempty (m k)) * eigA k j) ∧
    ((∀ (k : ℕ) (i : Fin (n k)), m k i = (n k : ℝ)⁻¹) →
      Tendsto (fun k => (n k : ℝ≥0∞) * discreteMatrixEigenvalue (hL k) 1)
        atTop (𝓝 (ENNReal.ofReal (lam 1))) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∃ hk : 1 < n k,
        |(n k : ℝ) * eigEuc k ⟨1, hk⟩ - lam 1| < ε) ∧
    Tendsto (fun k => eigA k ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩) atTop atTop ∧
    (∀ M : ℝ, ∀ᶠ k in atTop, ∃ hk : 1 < n k,
      M ≤ eigA k ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩ / eigA k ⟨1, hk⟩) := by
  dsimp only
  set eigA := fun k =>
    ascendingEigenvalues (massNormalizedOp_isPositive (hm k) (hL k)).isSymmetric
      (WeightedVec.finrank_weightedVec (m k) (hm k))
  set eigEuc := fun k => ascendingMatrixEigenvalues (hL k).isHermitian
  have h1_lt : ∀ᶠ k in atTop, 1 < n k :=
    eventually_lt_of_tendsto_discreteEigenvalue hm hL (hconv 1)
  have h1_real : Tendsto (fun k => (discreteEigenvalue
      (massNormalizedOp_isPositive (hm k) (hL k)) 1).toReal) atTop (𝓝 (lam 1)) :=
    tendsto_toReal_discreteEigenvalue hm hL hlam_pos.le (hconv 1)
  have htop_eigA : Tendsto
      (fun k => eigA k ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    have hM_lt : M < M' := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
    obtain ⟨j, hjM'⟩ := (tendsto_atTop.mp hlam_top M').exists
    have hlamj_pos : 0 < lam j := lt_of_lt_of_le hM'_pos hjM'
    have hM_lt_lamj : M < lam j := lt_of_lt_of_le hM_lt hjM'
    have hj_lt : ∀ᶠ k in atTop, j < n k :=
      eventually_lt_of_tendsto_discreteEigenvalue hm hL (hconv j)
    have hj_real : Tendsto (fun k => (discreteEigenvalue
        (massNormalizedOp_isPositive (hm k) (hL k)) j).toReal) atTop (𝓝 (lam j)) :=
      tendsto_toReal_discreteEigenvalue hm hL hlamj_pos.le (hconv j)
    have hj_gt : ∀ᶠ k in atTop,
        M < (discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) j).toReal :=
      hj_real.eventually (isOpen_Ioi.mem_nhds hM_lt_lamj)
    refine (hj_lt.and hj_gt).mono fun k ⟨hjk, hgt⟩ => ?_
    rw [discreteEigenvalue_toReal_eq (hm k) (hL k) hjk] at hgt
    have hle_fin : (⟨j, hjk⟩ : Fin (n k)) ≤
        ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩ := by
      change j ≤ n k - 1
      omega
    exact le_trans hgt.le (ascendingEigenvalues_monotone _ _ hle_fin)
  refine ⟨fun k j => euclidean_eigenvalues_bounds (hm k) (hL k) j, ?_, htop_eigA, ?_⟩
  · intro heq
    have hscale : ∀ (k : ℕ) (j : Fin (n k)), (n k : ℝ) * eigEuc k j = eigA k j := by
      intro k j
      have hbounds := euclidean_eigenvalues_bounds (hm k) (hL k) j
      have hinf : Finset.univ.inf' Finset.univ_nonempty (m k) = (n k : ℝ)⁻¹ := by
        refine le_antisymm ?_ ?_
        · obtain ⟨i₀, hi₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n k))).Nonempty)
          exact le_trans (Finset.inf'_le (m k) hi₀) (le_of_eq (heq k i₀))
        · exact Finset.le_inf' Finset.univ_nonempty (m k) fun i _ => le_of_eq (heq k i).symm
      have hsup : Finset.univ.sup' Finset.univ_nonempty (m k) = (n k : ℝ)⁻¹ := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le Finset.univ_nonempty (m k) fun i _ => le_of_eq (heq k i)
        · obtain ⟨i₀, hi₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n k))).Nonempty)
          exact le_trans (le_of_eq (heq k i₀).symm) (Finset.le_sup' (m k) hi₀)
      rw [hinf, hsup] at hbounds
      have heq_euc : eigEuc k j = (n k : ℝ)⁻¹ * eigA k j := le_antisymm hbounds.2 hbounds.1
      have hnk_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n k))
      rw [heq_euc, ← mul_assoc, mul_inv_cancel₀ hnk_ne, one_mul]
    constructor
    · have hfun : (fun k => (n k : ℝ≥0∞) * discreteMatrixEigenvalue (hL k) 1) =
          (fun k => discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) 1) := by
        funext k
        by_cases hk : 1 < n k
        · simp only [discreteMatrixEigenvalue, hk, ↓reduceDIte]
          rw [discreteEigenvalue_eq_of_lt (massNormalizedOp_isPositive (hm k) (hL k))
              (WeightedVec.finrank_weightedVec (m k) (hm k)) hk,
            ← ENNReal.ofReal_natCast (n k),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg (n k)), hscale k ⟨1, hk⟩]
        · have hfin : ¬ 1 < Module.finrank ℝ (WeightedVec (m k) (hm k)) := by
            rwa [WeightedVec.finrank_weightedVec]
          have hnk_ne : (n k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n k))
          simp only [discreteMatrixEigenvalue, discreteEigenvalue, hk, hfin, ↓reduceDIte]
          exact ENNReal.mul_top hnk_ne
      rw [hfun]
      exact hconv 1
    · intro ε hε
      have hclose : ∀ᶠ k in atTop,
          |(discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) 1).toReal - lam 1| < ε :=
        (h1_real.eventually (Metric.ball_mem_nhds (lam 1) hε)).mono fun _ h => by
          simpa [Metric.mem_ball, Real.dist_eq] using h
      refine (h1_lt.and hclose).mono fun k ⟨hk, hdist⟩ => ⟨hk, ?_⟩
      rw [discreteEigenvalue_toReal_eq (hm k) (hL k) hk] at hdist
      change |(n k : ℝ) * eigEuc k ⟨1, hk⟩ - lam 1| < ε
      rw [hscale k ⟨1, hk⟩]
      exact hdist
  · intro M
    let M' : ℝ := max M 0
    have hM'_nonneg : 0 ≤ M' := le_max_right M 0
    have hM_le : M ≤ M' := le_max_left M 0
    have h1_pos : ∀ᶠ k in atTop,
        0 < (discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) 1).toReal :=
      h1_real.eventually (isOpen_Ioi.mem_nhds hlam_pos)
    have h1_upper : ∀ᶠ k in atTop,
        (discreteEigenvalue (massNormalizedOp_isPositive (hm k) (hL k)) 1).toReal < lam 1 + 1 :=
      h1_real.eventually (isOpen_Iio.mem_nhds (lt_add_one (lam 1)))
    have htop_bound : ∀ᶠ k in atTop,
        M' * (lam 1 + 1) ≤ eigA k ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩ :=
      tendsto_atTop.mp htop_eigA (M' * (lam 1 + 1))
    refine ((h1_lt.and h1_pos).and (h1_upper.and htop_bound)).mono
      fun k ⟨⟨hk, hpos⟩, ⟨hupper, htop⟩⟩ => ⟨hk, ?_⟩
    rw [discreteEigenvalue_toReal_eq (hm k) (hL k) hk] at hpos hupper
    rw [le_div_iff₀ hpos]
    calc
      M * eigA k ⟨1, hk⟩ ≤ M' * eigA k ⟨1, hk⟩ := mul_le_mul_of_nonneg_right hM_le hpos.le
      _ ≤ M' * (lam 1 + 1) := mul_le_mul_of_nonneg_left hupper.le hM'_nonneg
      _ ≤ eigA k ⟨n k - 1, Nat.sub_lt (NeZero.pos (n k)) one_pos⟩ := htop

end EuclideanSpectrum

end LaguerreLaplacian.Framework
