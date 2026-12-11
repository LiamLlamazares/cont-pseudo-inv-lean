/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Spectral Theory and Courant--Fischer Max-Min for Compact Positive Operators

Self-contained Hilbert-space spectral infrastructure for compact positive operators `T : H →L[ℝ] H`:
- `compactMaxMin T m`: the `m`-th eigenvalue via the Courant--Fischer max-min principle;
- Weyl perturbation bound `|compactMaxMin T₁ m - compactMaxMin T₂ m| ≤ ‖T₁ - T₂‖`;
- finite-dimensionality of `weakAbove T t` and `strictAbove T t` for `t > 0`;
- exact equivalence `t ≤ compactMaxMin T m ↔ m + 1 ≤ finrank (weakAbove T t)` and
  `t < compactMaxMin T m ↔ m + 1 ≤ finrank (strictAbove T t)`, giving exact multiplicity;
- operator-norm bound `‖Polynomial.aeval T p - (weakAbove T b).starProjection‖ ≤ ε` across a
  spectral gap `(a, b)`.
-/

@[expose] public section

open Filter Topology Module.End
open scoped Polynomial RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section CompactPositive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subspace spanned by all eigenspaces of `T` with eigenvalue `η ≥ t`. -/
def weakAbove (T : H →L[ℝ] H) (t : ℝ) : Submodule ℝ H :=
  ⨆ (η : ℝ) (_ : t ≤ η), eigenspace (T : H →ₗ[ℝ] H) η

/-- Subspace spanned by all eigenspaces of `T` with eigenvalue `η > t`. -/
def strictAbove (T : H →L[ℝ] H) (t : ℝ) : Submodule ℝ H :=
  ⨆ (η : ℝ) (_ : t < η), eigenspace (T : H →ₗ[ℝ] H) η

/-- Every finite-dimensional subspace `W` of dimension `≥ k` contains a `k`-dimensional subspace. -/
lemma exists_le_finrank_eq {W : Submodule ℝ H} [FiniteDimensional ℝ W] {k : ℕ}
    (hk : k ≤ Module.finrank ℝ W) :
    ∃ V : Submodule ℝ H, V ≤ W ∧ Module.finrank ℝ V = k := by
  let b := Module.finBasis ℝ W
  let s : Fin k → H := fun i => (b (Fin.castLE hk i) : H)
  refine ⟨Submodule.span ℝ (Set.range s), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk i)).2
  · have hli : LinearIndependent ℝ s :=
      (b.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)).map'
        W.subtype W.ker_subtype
    rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The `m`-th eigenvalue of a positive operator `T : H →L[ℝ] H` (0-based, nonincreasing),
defined by the Courant--Fischer max-min formula over `(m + 1)`-dimensional subspaces of `H`
(returning `0` via `sSup ∅ = 0` when `dim H ≤ m`). -/
noncomputable def compactMaxMin (T : H →L[ℝ] H) (m : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ V : Submodule ℝ H,
    Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ }

lemma bddAbove_compactMaxMin_set (T : H →L[ℝ] H) (m : ℕ) :
    BddAbove { r : ℝ | ∃ V : Submodule ℝ H,
      Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ } := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨V, hV, hr⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨⟨v, hvV⟩, hv0⟩ := exists_ne (0 : V)
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
  have h1 : r * ‖v‖ ^ 2 ≤ ‖T‖ * ‖v‖ ^ 2 := by
    calc
      r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := hr v hvV
      _ ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
      _ = ‖T‖ * ‖v‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right h1 hpos

lemma compactMaxMin_nonneg {T : H →L[ℝ] H} (hTp : T.IsPositive) (m : ℕ) :
    0 ≤ compactMaxMin T m := by
  by_cases hex : ∃ V : Submodule ℝ H, Module.finrank ℝ V = m + 1
  · obtain ⟨V, hV⟩ := hex
    refine le_csSup (bddAbove_compactMaxMin_set T m) ⟨V, hV, fun v _ => ?_⟩
    rw [zero_mul]
    exact hTp.inner_nonneg_left v
  · have hemp : { r : ℝ | ∃ V : Submodule ℝ H,
        Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, _⟩
      exact hex ⟨V, hV⟩
    rw [compactMaxMin, hemp, Real.sSup_empty]

/-- Weyl perturbation inequality: `|compactMaxMin T₁ m - compactMaxMin T₂ m| ≤ ‖T₁ - T₂‖`. -/
lemma abs_compactMaxMin_sub_le {T₁ T₂ : H →L[ℝ] H} (hT₁ : T₁.IsPositive) (hT₂ : T₂.IsPositive)
    (m : ℕ) : |compactMaxMin T₁ m - compactMaxMin T₂ m| ≤ ‖T₁ - T₂‖ := by
  have hone : ∀ (S₁ S₂ : H →L[ℝ] H), S₁.IsPositive → S₂.IsPositive →
      compactMaxMin S₁ m ≤ compactMaxMin S₂ m + ‖S₁ - S₂‖ := by
    intro S₁ S₂ hS₁ hS₂
    by_cases hex : ∃ V : Submodule ℝ H, Module.finrank ℝ V = m + 1
    · have hne : { r : ℝ | ∃ V : Submodule ℝ H,
          Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪S₁ v, v⟫ }.Nonempty := by
        obtain ⟨V, hV⟩ := hex
        exact ⟨0, V, hV, fun v _ => by rw [zero_mul]; exact hS₁.inner_nonneg_left v⟩
      refine csSup_le hne ?_
      rintro r ⟨V, hV, hr⟩
      have hmem : r - ‖S₁ - S₂‖ ∈ { s : ℝ | ∃ V : Submodule ℝ H,
          Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, s * ‖v‖ ^ 2 ≤ ⟪S₂ v, v⟫ } := by
        refine ⟨V, hV, fun v hv => ?_⟩
        have hdiff : ⟪S₁ v, v⟫ - ⟪S₂ v, v⟫ ≤ ‖S₁ - S₂‖ * ‖v‖ ^ 2 := by
          calc
            ⟪S₁ v, v⟫ - ⟪S₂ v, v⟫ = ⟪(S₁ - S₂) v, v⟫ := by
              rw [sub_apply, inner_sub_left]
            _ ≤ ‖(S₁ - S₂) v‖ * ‖v‖ := real_inner_le_norm _ _
            _ ≤ (‖S₁ - S₂‖ * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right ((S₁ - S₂).le_opNorm v) (norm_nonneg _)
            _ = ‖S₁ - S₂‖ * ‖v‖ ^ 2 := by ring
        have hrv := hr v hv
        linarith
      have hle : r - ‖S₁ - S₂‖ ≤ compactMaxMin S₂ m :=
        le_csSup (bddAbove_compactMaxMin_set S₂ m) hmem
      linarith
    · have hemp : ∀ S : H →L[ℝ] H, { r : ℝ | ∃ V : Submodule ℝ H,
          Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪S v, v⟫ } = ∅ := by
        intro S
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V, hV, _⟩
        exact hex ⟨V, hV⟩
      rw [compactMaxMin, compactMaxMin, hemp S₁, hemp S₂, Real.sSup_empty, zero_add]
      exact norm_nonneg _
  rw [abs_sub_le_iff]
  constructor
  · linarith [hone T₁ T₂ hT₁ hT₂]
  · have hsym := hone T₂ T₁ hT₂ hT₁
    rw [norm_sub_rev] at hsym
    linarith

/-- Positive operators have no negative eigenvalues. -/
lemma eigenspace_eq_bot_of_neg {T : H →L[ℝ] H} (hTp : T.IsPositive) {η : ℝ} (hη : η < 0) :
    eigenspace (T : H →ₗ[ℝ] H) η = ⊥ := by
  by_contra hne
  have hhas : HasEigenvalue (T : H →ₗ[ℝ] H) η := hasEigenvalue_iff.mpr hne
  have hnn : 0 ≤ η := eigenvalue_nonneg_of_nonneg hhas fun x => by
    simp only [RCLike.re_to_real]
    exact hTp.inner_nonneg_right x
  linarith

/-- `weakAbove T η` decomposes orthogonally as `strictAbove T η ⊔ eigenspace T η`. -/
lemma weakAbove_eq_strictAbove_sup_eigenspace (T : H →L[ℝ] H) (η : ℝ) :
    weakAbove T η = strictAbove T η ⊔ eigenspace (T : H →ₗ[ℝ] H) η := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rcases lt_or_eq_of_le hμ with hlt | rfl
    · exact (le_iSup₂ (f := fun r (_ : η < r) => eigenspace (T : H →ₗ[ℝ] H) r) μ hlt).trans
        le_sup_left
    · exact le_sup_right
  · refine sup_le ?_ (le_iSup₂ (f := fun r (_ : η ≤ r) => eigenspace (T : H →ₗ[ℝ] H) r) η le_rfl)
    exact iSup₂_le fun μ hμ =>
      le_iSup₂ (f := fun r (_ : η ≤ r) => eigenspace (T : H →ₗ[ℝ] H) r) μ hμ.le

lemma disjoint_strictAbove_eigenspace {T : H →L[ℝ] H} (hTs : T.IsSymmetric) (η : ℝ) :
    Disjoint (strictAbove T η) (eigenspace (T : H →ₗ[ℝ] H) η) := by
  have hle : strictAbove T η ≤ (eigenspace (T : H →ₗ[ℝ] H) η)ᗮ := by
    refine iSup₂_le fun μ hμ x hx y hy => ?_
    exact hTs.orthogonalFamily_eigenspaces hμ.ne ⟨y, hy⟩ ⟨x, hx⟩
  exact (Submodule.orthogonal_disjoint (eigenspace (T : H →ₗ[ℝ] H) η)).symm.mono_left hle

/-- Every `v ∈ weakAbove T t` satisfies `t * ‖v‖^2 ≤ ⟪T v, v⟫`. -/
lemma inner_ge_of_mem_weakAbove {T : H →L[ℝ] H} (hTs : T.IsSymmetric) {t : ℝ}
    {v : H} (hv : v ∈ weakAbove T t) : t * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
  have hmem : ∀ s : Finset ℝ, (∀ η ∈ s, t ≤ η) →
      ∀ w ∈ (⨆ η ∈ s, eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H),
        t * ‖w‖ ^ 2 ≤ ⟪T w, w⟫ := by
    intro s hs
    refine Finset.induction_on s ?_ ?_ hs
    · intro _ w hw
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hw
      simp [hw]
    · intro a s' ha ih hs' w hw
      rw [Finset.iSup_insert, Submodule.mem_sup] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      have hxa : T x = a • x := mem_eigenspace_iff.mp hx
      have hxy : ⟪x, y⟫ = 0 := by
        have hle : (⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) ≤
            (eigenspace (T : H →ₗ[ℝ] H) a)ᗮ := by
          refine iSup₂_le fun η hη z hz u hu => ?_
          have hne : a ≠ η := fun h => ha (h ▸ hη)
          exact hTs.orthogonalFamily_eigenspaces hne ⟨u, hu⟩ ⟨z, hz⟩
        exact hle hy x hx
      have hTxy : ⟪T x, y⟫ = 0 := by rw [hxa, real_inner_smul_left, hxy, mul_zero]
      have hTyx : ⟪T y, x⟫ = 0 := by
        change ⟪(T : H →ₗ[ℝ] H) y, x⟫ = 0
        rw [hTs y x, real_inner_comm]
        exact hTxy
      have hnorm : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, hxy, mul_zero, add_zero]
      have hTxy_exp : ⟪T (x + y), x + y⟫ = a * ‖x‖ ^ 2 + ⟪T y, y⟫ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hTxy, hTyx,
          hxa, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      have hy_le := ih (fun η hη => hs' η (Finset.mem_insert_of_mem hη)) y hy
      have ha_ge : t ≤ a := hs' a (Finset.mem_insert_self a s')
      rw [hnorm, hTxy_exp]
      nlinarith [sq_nonneg ‖x‖]
  rw [weakAbove, Submodule.mem_iSup_iff_exists_finset] at hv
  obtain ⟨s, hs⟩ := hv
  let s' : Finset ℝ := s.filter (fun η => t ≤ η)
  have hle : (⨆ i ∈ s, ⨆ (_ : t ≤ i), eigenspace (T : H →ₗ[ℝ] H) i : Submodule ℝ H) ≤
      ⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η := by
    refine iSup₂_le fun η hη => iSup_le fun htη => ?_
    exact le_iSup₂ (f := fun μ (_ : μ ∈ s') => eigenspace (T : H →ₗ[ℝ] H) μ)
      η (Finset.mem_filter.mpr ⟨hη, htη⟩)
  exact hmem s' (fun η hη => (Finset.mem_filter.mp hη).2) v (hle hs)

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- A compact symmetric operator has only finitely many eigenvalues with `|η| ≥ δ` for `δ > 0`. -/
lemma finite_eigenvalues_ge {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTs : T.IsSymmetric)
    {δ : ℝ} (hδ : 0 < δ) :
    { η : ℝ | δ ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η }.Finite := by
  by_contra hinf
  have : Infinite { η : ℝ | δ ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η } :=
    Set.infinite_coe_iff.mpr hinf
  let f : ℕ ↪ { η : ℝ | δ ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η } :=
    Infinite.natEmbedding _
  have hex_unit : ∀ n : ℕ, ∃ e : H, ‖e‖ = 1 ∧ T e = (f n).1 • e := by
    intro n
    obtain ⟨v, hv_mem, hv_ne⟩ := (f n).2.2.exists_hasEigenvector
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · rw [map_smul, show T v = (f n).1 • v from mem_eigenspace_iff.mp hv_mem, smul_comm]
  choose e he_norm he_eig using hex_unit
  have horth : ∀ m n : ℕ, m ≠ n → ⟪e m, e n⟫ = 0 := by
    intro m n hmn
    have hne : (f m).1 ≠ (f n).1 := fun h => hmn (f.injective (Subtype.ext h))
    have h1 : e m ∈ eigenspace (T : H →ₗ[ℝ] H) (f m).1 :=
      mem_eigenspace_iff.mpr (he_eig m)
    have h2 : e n ∈ eigenspace (T : H →ₗ[ℝ] H) (f n).1 :=
      mem_eigenspace_iff.mpr (he_eig n)
    exact hTs.orthogonalFamily_eigenspaces hne ⟨e m, h1⟩ ⟨e n, h2⟩
  have hcomp : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    hTc.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, T (e n) ∈ closure (T '' Metric.closedBall (0 : H) 1) := fun n =>
    subset_closure ⟨e n, by simp [Metric.mem_closedBall, dist_zero_right, he_norm n], rfl⟩
  obtain ⟨y, -, ψ, hψ_mono, hconv⟩ := hcomp.isSeqCompact hmem
  have hcauchy := hconv.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : ψ N ≠ ψ (N + 1) := (hψ_mono (Nat.lt_succ_self N)).ne
  have hsq : ‖T (e (ψ N)) - T (e (ψ (N + 1)))‖ ^ 2 ≥ 2 * δ ^ 2 := by
    rw [he_eig (ψ N), he_eig (ψ (N + 1)), norm_sub_sq_real, norm_smul, norm_smul,
      he_norm (ψ N), he_norm (ψ (N + 1)), mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right, horth _ _ hne, mul_zero, mul_zero, mul_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : δ ^ 2 ≤ |(f (ψ N)).1| ^ 2 :=
      pow_le_pow_left₀ hδ.le (f (ψ N)).2.1 2
    have h2 : δ ^ 2 ≤ |(f (ψ (N + 1))).1| ^ 2 :=
      pow_le_pow_left₀ hδ.le (f (ψ (N + 1))).2.1 2
    linarith
  have hlt : ‖T (e (ψ N)) - T (e (ψ (N + 1)))‖ ^ 2 < δ ^ 2 := by
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hdist
    exact pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
  nlinarith [sq_pos_of_pos hδ]

/-- For `t > 0`, `weakAbove T t` is finite-dimensional. -/
lemma finiteDimensional_weakAbove {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTs : T.IsSymmetric)
    {t : ℝ} (ht : 0 < t) : FiniteDimensional ℝ (weakAbove T t) := by
  let S : Set ℝ := { η : ℝ | t ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η }
  have hS : S.Finite := finite_eigenvalues_ge hTc hTs ht
  let F : Finset ℝ := hS.toFinset.filter (fun η => t ≤ η)
  have heq : weakAbove T t = ⨆ η ∈ F, eigenspace (T : H →ₗ[ℝ] H) η := by
    apply le_antisymm
    · refine iSup₂_le fun η hη => ?_
      by_cases hbot : eigenspace (T : H →ₗ[ℝ] H) η = ⊥
      · rw [hbot]; exact bot_le
      · have hmem : η ∈ F := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨hη.trans (le_abs_self η), hasEigenvalue_iff.mpr hbot⟩, hη⟩
        exact le_iSup₂ (f := fun μ (_ : μ ∈ F) => eigenspace (T : H →ₗ[ℝ] H) μ) η hmem
    · refine iSup₂_le fun η hη => ?_
      exact le_iSup₂ (f := fun μ (_ : t ≤ μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η
        (Finset.mem_filter.mp hη).2
  rw [heq]
  have hfin : ∀ η ∈ F, FiniteDimensional ℝ (eigenspace (T : H →ₗ[ℝ] H) η) := by
    intro η hη
    have hη' : t ≤ η := (Finset.mem_filter.mp hη).2
    exact T.finite_dimensional_eigenspace hTc η (ht.trans_le hη').ne'
  revert hfin
  refine Finset.induction_on F ?_ ?_
  · intro _
    have hbot : (⨆ η ∈ (∅ : Finset ℝ), eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) = ⊥ := by
      simp
    rw [hbot]
    infer_instance
  · intro a s _ ih hfin
    rw [Finset.iSup_insert]
    have : FiniteDimensional ℝ (eigenspace (T : H →ₗ[ℝ] H) a) := hfin a (Finset.mem_insert_self a s)
    have : FiniteDimensional ℝ (⨆ η ∈ s, eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) :=
      ih fun η hη => hfin η (Finset.mem_insert_of_mem hη)
    infer_instance

/-- For `t > 0`, `strictAbove T t` is finite-dimensional
(since `strictAbove T t ≤ weakAbove T t`). -/
lemma finiteDimensional_strictAbove {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTs : T.IsSymmetric) {t : ℝ} (ht : 0 < t) :
    FiniteDimensional ℝ (strictAbove T t) := by
  have : FiniteDimensional ℝ (weakAbove T t) := finiteDimensional_weakAbove hTc hTs ht
  exact Submodule.finiteDimensional_of_le
    (show strictAbove T t ≤ weakAbove T t from
      iSup₂_le fun η hη =>
        le_iSup₂ (f := fun μ (_ : t ≤ μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η hη.le)

/-- For a compact symmetric operator `T`, if every eigenvalue satisfies `|η| ≤ M` (`M ≥ 0`),
then `‖T‖ ≤ M`. -/
lemma opNorm_le_of_forall_eigenvalue_le {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTs : T.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ η : ℝ, HasEigenvalue (T : H →ₗ[ℝ] H) η → |η| ≤ M) :
    ‖T‖ ≤ M := by
  have hrad : spectralRadius ℝ T ≤ ENNReal.ofReal M := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun η hη => ?_
    by_cases h0 : η = 0
    · simp [h0]
    · have hhas : HasEigenvalue (T : H →ₗ[ℝ] H) η :=
        (hTc.hasEigenvalue_iff_mem_spectrum h0).mpr hη
      have habs := heig η hhas
      have hcoe : (‖η‖₊ : ENNReal) = ENNReal.ofReal |η| := by
        rw [← Real.norm_eq_abs, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg η)]
        rfl
      rw [hcoe]
      exact ENNReal.ofReal_le_ofReal habs
  rw [T.spectralRadius_eq_nnNorm hTs.isSelfAdjoint] at hrad
  have hcoe : (‖T‖₊ : ENNReal) = ENNReal.ofReal ‖T‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg T)]
    rfl
  rw [hcoe] at hrad
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hrad

/-- `⟪T v, v⟫ ≤ t * ‖v‖^2` on `(strictAbove T t)ᗮ`. -/
lemma inner_le_of_mem_strictAbove_orthogonal {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTp : T.IsPositive) {t : ℝ} (ht : 0 < t) {v : H} (hv : v ∈ (strictAbove T t)ᗮ) :
    ⟪T v, v⟫ ≤ t * ‖v‖ ^ 2 := by
  have hinv_S : ∀ x ∈ strictAbove T t, T x ∈ strictAbove T t := by
    intro x hx
    have hle : strictAbove T t ≤ Submodule.comap (T : H →ₗ[ℝ] H) (strictAbove T t) := by
      refine iSup₂_le fun η hη z hz => ?_
      change T z ∈ strictAbove T t
      rw [show T z = η • z from mem_eigenspace_iff.mp hz]
      exact (strictAbove T t).smul_mem η
        (le_iSup₂ (f := fun μ (_ : t < μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η hη hz)
    exact hle hx
  have hinv : ∀ x ∈ (strictAbove T t)ᗮ, T x ∈ (strictAbove T t)ᗮ := by
    intro x hx y hy
    change ⟪y, (T : H →ₗ[ℝ] H) x⟫ = 0
    rw [← hTp.isSymmetric y x]
    exact hx (T y) (hinv_S y hy)
  let T' : (strictAbove T t)ᗮ →L[ℝ] (strictAbove T t)ᗮ := T.restrict hinv
  have hT'c : IsCompactOperator T' := hTc.restrict' hinv
  have hT's : T'.IsSymmetric := hTp.isSymmetric.restrict_invariant hinv
  have hT'eig : ∀ η : ℝ, HasEigenvalue (T' : (strictAbove T t)ᗮ →ₗ[ℝ] (strictAbove T t)ᗮ) η →
      |η| ≤ t := by
    intro η hη
    obtain ⟨⟨x, hx_orth⟩, hx_eig, hx_ne⟩ := hη.exists_hasEigenvector
    have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
    have hTx : T x = η • x := congr_arg Subtype.val (mem_eigenspace_iff.mp hx_eig)
    have hhasT : HasEigenvalue (T : H →ₗ[ℝ] H) η :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hTx, hx0⟩
    have hη_nn : 0 ≤ η := eigenvalue_nonneg_of_nonneg hhasT fun z => by
      simp only [RCLike.re_to_real]; exact hTp.inner_nonneg_right z
    have hη_le : η ≤ t := by
      by_contra hgt
      push Not at hgt
      have hx_in : x ∈ strictAbove T t :=
        le_iSup₂ (f := fun μ (_ : t < μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η hgt
          (mem_eigenspace_iff.mpr hTx)
      have h0 : ⟪x, x⟫ = 0 := hx_orth x hx_in
      exact hx0 (inner_self_eq_zero.mp h0)
    rwa [abs_of_nonneg hη_nn]
  have hnorm : ‖T'‖ ≤ t := opNorm_le_of_forall_eigenvalue_le hT'c hT's ht.le hT'eig
  calc
    ⟪T v, v⟫ = ⟪T' ⟨v, hv⟩, ⟨v, hv⟩⟫ := rfl
    _ ≤ ‖T' ⟨v, hv⟩‖ * ‖(⟨v, hv⟩ : (strictAbove T t)ᗮ)‖ := real_inner_le_norm _ _
    _ ≤ (‖T'‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T'.le_opNorm ⟨v, hv⟩) (norm_nonneg _)
    _ ≤ (t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
    _ = t * ‖v‖ ^ 2 := by ring

omit [CompleteSpace H] in
/-- Dimension counting: if `S` is finite-dimensional with `finrank S ≤ m` and `finrank V = m + 1`,
then `V ∩ Sᗮ` contains a nonzero vector. -/
lemma exists_ne_zero_mem_inf_orthogonal {S V : Submodule ℝ H} [FiniteDimensional ℝ S]
    {m : ℕ} (hS : Module.finrank ℝ S ≤ m) (hV : Module.finrank ℝ V = m + 1) :
    ∃ v : H, v ∈ V ∧ v ∈ Sᗮ ∧ v ≠ 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  let f : V →ₗ[ℝ] S := (S.orthogonalProjectionOnto.toLinearMap).comp V.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ S :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by omega
  have hnt : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨⟨v, hvV⟩, hvker⟩, hv0⟩ := exists_ne (0 : LinearMap.ker f)
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext (Subtype.ext h))
  have hvorth : v ∈ Sᗮ := by
    have hproj : S.orthogonalProjectionOnto v = 0 := hvker
    exact (S.orthogonalProjectionOnto_eq_zero_iff).mp hproj
  exact ⟨v, hvV, hvorth, hvne⟩

/-- Key threshold characterization (a):
`t < compactMaxMin T m ↔ m + 1 ≤ finrank (strictAbove T t)`. -/
lemma lt_compactMaxMin_iff {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    t < compactMaxMin T m ↔ m + 1 ≤ Module.finrank ℝ (strictAbove T t) := by
  have : FiniteDimensional ℝ (strictAbove T t) :=
    finiteDimensional_strictAbove hTc hTp.isSymmetric ht
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hS : Module.finrank ℝ (strictAbove T t) ≤ m := Nat.lt_succ_iff.mp hle
    have htop : compactMaxMin T m ≤ t := by
      by_cases hne : { r : ℝ | ∃ V : Submodule ℝ H,
          Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ }.Nonempty
      · refine csSup_le hne ?_
        rintro r ⟨V, hV, hr⟩
        obtain ⟨v, hvV, hvorth, hvne⟩ := exists_ne_zero_mem_inf_orthogonal hS hV
        have h1 := hr v hvV
        have h2 := inner_le_of_mem_strictAbove_orthogonal hTc hTp ht hvorth
        have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
        exact le_of_mul_le_mul_right (h1.trans h2) hpos
      · rw [compactMaxMin, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact ht.le
    linarith
  · intro hdim
    let S : Set ℝ := { η : ℝ | t ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η }
    have hS : S.Finite := finite_eigenvalues_ge hTc hTp.isSymmetric ht
    let F : Finset ℝ := hS.toFinset.filter (fun η => t < η)
    have hF_ne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hbot : strictAbove T t = ⊥ := by
        rw [strictAbove, iSup_eq_bot]
        intro η
        rw [iSup_eq_bot]
        intro hη
        by_contra hne_e
        have hmem : η ∈ F := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨hη.le.trans (le_abs_self η), hasEigenvalue_iff.mpr hne_e⟩, hη⟩
        simp [hemp] at hmem
      rw [hbot, finrank_bot] at hdim
      omega
    let t' : ℝ := F.min' hF_ne
    have ht' : t < t' := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
    have hle_sub : strictAbove T t ≤ weakAbove T t' := by
      refine iSup₂_le fun η hη => ?_
      by_cases hbot : eigenspace (T : H →ₗ[ℝ] H) η = ⊥
      · rw [hbot]; exact bot_le
      · have hmem : η ∈ F := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨hη.le.trans (le_abs_self η), hasEigenvalue_iff.mpr hbot⟩, hη⟩
        exact le_iSup₂ (f := fun μ (_ : t' ≤ μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η
          (F.min'_le η hmem)
    have : FiniteDimensional ℝ (weakAbove T t') :=
      finiteDimensional_weakAbove hTc hTp.isSymmetric (ht.trans ht')
    have hdim' : m + 1 ≤ Module.finrank ℝ (weakAbove T t') :=
      hdim.trans (Submodule.finrank_mono hle_sub)
    obtain ⟨V, hV_le, hV_dim⟩ := exists_le_finrank_eq hdim'
    have hmem_set : t' ∈ { r : ℝ | ∃ V : Submodule ℝ H,
        Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ } :=
      ⟨V, hV_dim, fun v hv => inner_ge_of_mem_weakAbove hTp.isSymmetric (hV_le hv)⟩
    exact ht'.trans_le (le_csSup (bddAbove_compactMaxMin_set T m) hmem_set)

/-- Key threshold characterization (b):
`t ≤ compactMaxMin T m ↔ m + 1 ≤ finrank (weakAbove T t)`. -/
lemma le_compactMaxMin_iff {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    t ≤ compactMaxMin T m ↔ m + 1 ≤ Module.finrank ℝ (weakAbove T t) := by
  have : FiniteDimensional ℝ (weakAbove T t) :=
    finiteDimensional_weakAbove hTc hTp.isSymmetric ht
  constructor
  · intro hle
    let S : Set ℝ := { η : ℝ | t / 2 ≤ |η| ∧ HasEigenvalue (T : H →ₗ[ℝ] H) η }
    have hS : S.Finite := finite_eigenvalues_ge hTc hTp.isSymmetric (by positivity)
    let F : Finset ℝ := hS.toFinset.filter (fun η => η < t)
    let s : ℝ := if hF : F.Nonempty then (F.max' hF + t) / 2 else t / 2
    have hs_pos : 0 < s := by
      dsimp [s]
      split_ifs with hF
      · have hnn : 0 ≤ F.max' hF := by
          have hhas := ((Set.Finite.mem_toFinset hS).mp (Finset.mem_filter.mp (F.max'_mem hF)).1).2
          exact eigenvalue_nonneg_of_nonneg hhas fun z => by
            simp only [RCLike.re_to_real]; exact hTp.inner_nonneg_right z
        linarith
      · positivity
    have hs_lt : s < t := by
      dsimp [s]
      split_ifs with hF
      · have hlt := (Finset.mem_filter.mp (F.max'_mem hF)).2
        linarith
      · linarith
    have hs_ge_half : t / 2 ≤ s := by
      dsimp [s]
      split_ifs with hF
      · have h1 := ((Set.Finite.mem_toFinset hS).mp (Finset.mem_filter.mp (F.max'_mem hF)).1).1
        have hnn : 0 ≤ F.max' hF := by
          have hhas := ((Set.Finite.mem_toFinset hS).mp (Finset.mem_filter.mp (F.max'_mem hF)).1).2
          exact eigenvalue_nonneg_of_nonneg hhas fun z => by
            simp only [RCLike.re_to_real]; exact hTp.inner_nonneg_right z
        rw [abs_of_nonneg hnn] at h1
        linarith
      · exact le_rfl
    have heq : strictAbove T s = weakAbove T t := by
      apply le_antisymm
      · refine iSup₂_le fun η hη => ?_
        by_cases hbot : eigenspace (T : H →ₗ[ℝ] H) η = ⊥
        · rw [hbot]; exact bot_le
        · have hge_t : t ≤ η := by
            by_contra hlt_t
            push Not at hlt_t
            have hmem : η ∈ F := by
              rw [Finset.mem_filter, Set.Finite.mem_toFinset]
              exact ⟨⟨(hs_ge_half.trans hη.le).trans (le_abs_self η),
                hasEigenvalue_iff.mpr hbot⟩, hlt_t⟩
            have hF : F.Nonempty := ⟨η, hmem⟩
            have hle_max := F.le_max' η hmem
            have hs_eq : s = (F.max' hF + t) / 2 := by simp [s, hF]
            have hmax_lt : F.max' hF < t := (Finset.mem_filter.mp (F.max'_mem hF)).2
            linarith
          exact le_iSup₂ (f := fun μ (_ : t ≤ μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η hge_t
      · exact iSup₂_le fun η hη =>
          le_iSup₂ (f := fun μ (_ : s < μ) => eigenspace (T : H →ₗ[ℝ] H) μ) η (hs_lt.trans_le hη)
    rw [← heq, ← lt_compactMaxMin_iff hTc hTp hs_pos]
    exact hs_lt.trans_le hle
  · intro hdim
    obtain ⟨V, hV_le, hV_dim⟩ := exists_le_finrank_eq hdim
    refine le_csSup (bddAbove_compactMaxMin_set T m) ⟨V, hV_dim, fun v hv => ?_⟩
    exact inner_ge_of_mem_weakAbove hTp.isSymmetric (hV_le hv)

/-- Exact multiplicity of every positive `η > 0` in the sequence `compactMaxMin T`. -/
lemma compactMaxMin_preimage_eq_Ico {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    {η : ℝ} (hη : 0 < η) :
    { m : ℕ | compactMaxMin T m = η } =
      Set.Ico (Module.finrank ℝ (strictAbove T η)) (Module.finrank ℝ (weakAbove T η)) := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  rw [eq_comm, eq_iff_le_not_lt, le_compactMaxMin_iff hTc hTp hη, lt_compactMaxMin_iff hTc hTp hη]
  omega

lemma compactMaxMin_ncard_eq_finrank {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTp : T.IsPositive)
    {η : ℝ} (hη : 0 < η) :
    { m : ℕ | compactMaxMin T m = η }.Finite ∧
    { m : ℕ | compactMaxMin T m = η }.ncard =
      Module.finrank ℝ (eigenspace (T : H →ₗ[ℝ] H) η) := by
  have : FiniteDimensional ℝ (weakAbove T η) :=
    finiteDimensional_weakAbove hTc hTp.isSymmetric hη
  have : FiniteDimensional ℝ (strictAbove T η) :=
    finiteDimensional_strictAbove hTc hTp.isSymmetric hη
  have : FiniteDimensional ℝ (eigenspace (T : H →ₗ[ℝ] H) η) :=
    T.finite_dimensional_eigenspace hTc η hη.ne'
  rw [compactMaxMin_preimage_eq_Ico hTc hTp hη]
  refine ⟨Set.finite_Ico _ _, ?_⟩
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (strictAbove T η) (eigenspace (T : H →ₗ[ℝ] H) η)
  rw [← weakAbove_eq_strictAbove_sup_eigenspace T η,
    (disjoint_strictAbove_eigenspace hTp.isSymmetric η).eq_bot, finrank_bot, add_zero] at hsum
  omega

/-- Operator norm estimate for polynomial approximation of a spectral projection across a gap
`(a, b)`: if `T` is compact positive with `‖T‖ ≤ 1`, has no eigenvalues in `(a, b)`, and
`p : ℝ[X]` approximates `0` on `[0, a]` and `1` on `[b, 1]` within `ε`, then
`‖Polynomial.aeval T p - (weakAbove T b).starProjection‖ ≤ ε`. -/
lemma opNorm_aeval_sub_starProjection_le
    {T : H →L[ℝ] H} (hTc : IsCompactOperator T) (hTp : T.IsPositive) (hTnorm : ‖T‖ ≤ 1)
    {a b ε : ℝ} (hb : 0 < b) (hab : a < b) (hε : 0 ≤ ε)
    (hgap : ∀ η : ℝ, HasEigenvalue (T : H →ₗ[ℝ] H) η → η ≤ a ∨ b ≤ η)
    {p : ℝ[X]}
    (hp0 : ∀ x ∈ Set.Icc (0 : ℝ) a, |p.eval x| ≤ ε)
    (hp1 : ∀ x ∈ Set.Icc b 1, |p.eval x - 1| ≤ ε) :
    have : FiniteDimensional ℝ (weakAbove T b) := finiteDimensional_weakAbove hTc hTp.isSymmetric hb
    ‖Polynomial.aeval T p - (weakAbove T b).starProjection‖ ≤ ε := by
  have : FiniteDimensional ℝ (weakAbove T b) := finiteDimensional_weakAbove hTc hTp.isSymmetric hb
  let P : H →L[ℝ] H := (weakAbove T b).starProjection
  let S : H →L[ℝ] H := Polynomial.aeval T p - P
  have haeval_eig : ∀ (q : ℝ[X]) (μ : ℝ) (v : H), T v = μ • v →
      (Polynomial.aeval T q) v = (q.eval μ) • v := by
    intro q μ v hv
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂, add_smul]
    | monomial n c =>
      have hpow : ∀ k : ℕ, (T ^ k) v = (μ ^ k) • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ihk, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]
  have hS_eig : ∀ (μ : ℝ) (v : H), v ∈ eigenspace (T : H →ₗ[ℝ] H) μ →
      ∃ c : ℝ, |c| ≤ ε ∧ S v = c • v := by
    intro μ v hv
    by_cases hv0 : v = 0
    · exact ⟨0, by simpa using hε, by simp [hv0]⟩
    · have hhas : HasEigenvalue (T : H →ₗ[ℝ] H) μ := hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩
      have hμ_nn : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hhas fun z => by
        simp only [RCLike.re_to_real]; exact hTp.inner_nonneg_right z
      have hμ_le1 : μ ≤ 1 := by
        have hTv : T v = μ • v := mem_eigenspace_iff.mp hv
        have h1 : ‖μ • v‖ ≤ ‖T‖ * ‖v‖ := hTv ▸ T.le_opNorm v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ_nn] at h1
        have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have h2 : μ ≤ ‖T‖ := le_of_mul_le_mul_right h1 hpos
        exact h2.trans hTnorm
      have hTv : T v = μ • v := mem_eigenspace_iff.mp hv
      rcases hgap μ hhas with hle_a | hge_b
      · have hv_orth : v ∈ (weakAbove T b)ᗮ := by
          intro w hw
          have hle_orth : weakAbove T b ≤ (eigenspace (T : H →ₗ[ℝ] H) μ)ᗮ := by
            refine iSup₂_le fun η hη z hz u hu => ?_
            have hne : μ ≠ η := by linarith
            exact hTp.isSymmetric.orthogonalFamily_eigenspaces hne ⟨u, hu⟩ ⟨z, hz⟩
          rw [real_inner_comm]
          exact hle_orth hw v hv
        have hPv : P v = 0 := by
          change (weakAbove T b).starProjection v = 0
          rw [Submodule.starProjection_apply,
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hv_orth]
          rfl
        refine ⟨p.eval μ, hp0 μ ⟨hμ_nn, hle_a⟩, ?_⟩
        simp [S, haeval_eig p μ v hTv, hPv]
      · have hv_mem : v ∈ weakAbove T b :=
          le_iSup₂ (f := fun η (_ : b ≤ η) => eigenspace (T : H →ₗ[ℝ] H) η) μ hge_b hv
        have hPv : P v = v := Submodule.starProjection_eq_self_iff.mpr hv_mem
        refine ⟨p.eval μ - 1, hp1 μ ⟨hge_b, hμ_le1⟩, ?_⟩
        simp [S, haeval_eig p μ v hTv, hPv, sub_smul]
  have hS_span : ∀ v ∈ (⨆ μ : ℝ, eigenspace (T : H →ₗ[ℝ] H) μ : Submodule ℝ H),
      ‖S v‖ ≤ ε * ‖v‖ := by
    have hfin : ∀ s : Finset ℝ, ∀ v ∈ (⨆ μ ∈ s, eigenspace (T : H →ₗ[ℝ] H) μ : Submodule ℝ H),
        ‖S v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro v hv
        simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hv
        simp [hv]
      · intro μ s' hμ ih v hv
        rw [Finset.iSup_insert, Submodule.mem_sup] at hv
        obtain ⟨x, hx, y, hy, rfl⟩ := hv
        obtain ⟨c, hc, hSx⟩ := hS_eig μ x hx
        have horth_s' : (⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) ≤
            (eigenspace (T : H →ₗ[ℝ] H) μ)ᗮ := by
          refine iSup₂_le fun η hη z hz u hu => ?_
          have hne : μ ≠ η := fun h => hμ (h ▸ hη)
          exact hTp.isSymmetric.orthogonalFamily_eigenspaces hne ⟨u, hu⟩ ⟨z, hz⟩
        have hxy : ⟪x, y⟫ = 0 := horth_s' hy x hx
        have hS_pres : S y ∈ (⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) := by
          have hle : (⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) ≤
              Submodule.comap (S : H →ₗ[ℝ] H)
                (⨆ η ∈ s', eigenspace (T : H →ₗ[ℝ] H) η : Submodule ℝ H) := by
            refine iSup₂_le fun η hη z hz => ?_
            obtain ⟨d, _, hSz⟩ := hS_eig η z hz
            rw [Submodule.mem_comap]
            change S z ∈ _
            rw [hSz]
            exact Submodule.smul_mem _ d
              (le_iSup₂ (f := fun r (_ : r ∈ s') => eigenspace (T : H →ₗ[ℝ] H) r) η hη hz)
          exact hle hy
        have hSxy : ⟪S x, S y⟫ = 0 := by
          rw [hSx, real_inner_smul_left, horth_s' hS_pres x hx, mul_zero]
        have hnorm_xy : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
          rw [norm_add_sq_real, hxy, mul_zero, add_zero]
        have hnorm_Sxy : ‖S (x + y)‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 + ‖S y‖ ^ 2 := by
          rw [map_add, norm_add_sq_real, hSxy, mul_zero, add_zero, hSx, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
        have hc2 : c ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs c]
          exact pow_le_pow_left₀ (abs_nonneg c) hc 2
        have hy2 := ih y hy
        rw [hnorm_Sxy, mul_pow, hnorm_xy, mul_add]
        rw [mul_pow] at hy2
        nlinarith [sq_nonneg ‖x‖]
    intro v hv
    rw [Submodule.mem_iSup_iff_exists_finset] at hv
    obtain ⟨s, hs⟩ := hv
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp (hfin s v hs)
  have hdense : Dense ((⨆ μ : ℝ, eigenspace (T : H →ₗ[ℝ] H) μ : Submodule ℝ H) : Set H) := by
    have hbot := T.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTp.isSymmetric
    have htop : (⨆ μ : ℝ, eigenspace (T : H →ₗ[ℝ] H) μ : Submodule ℝ H).topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr hbot
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound S hε fun v => ?_
  have hclosed : IsClosed { x : H | ‖S x‖ ≤ ε * ‖x‖ } :=
    isClosed_le (S.continuous.norm) (continuous_const.mul continuous_norm)
  have hsub : ((⨆ μ : ℝ, eigenspace (T : H →ₗ[ℝ] H) μ : Submodule ℝ H) : Set H) ⊆
      { x : H | ‖S x‖ ≤ ε * ‖x‖ } := hS_span
  have hcl := closure_minimal hsub hclosed
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ v)

end CompactPositive

end LaguerreLaplacian.Framework
