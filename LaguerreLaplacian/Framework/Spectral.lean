/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Framework.CompactSpectrum
public import LaguerreLaplacian.Framework.Resolvent
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Step 5 of `prop:convergence`: Eigenvalues and Spectral Projection Convergence

Connects `CompactSpectrum` and `Resolvent` to complete Step 5 of `prop:convergence`
(`appendices/framework.tex:57-60`):
- identifies the eigenspaces of `L = Q.associatedOperator hDense` with the eigenspaces of
  `R = (1 + L)⁻¹` and shows `(⨆ μ, pmapEigenspace L μ)ᗮ = ⊥`;
- proves `Q.minMaxEigenvalue m = (ENNReal.ofReal (compactMaxMin R m))⁻¹ - 1` using the
  4-line Cauchy--Schwarz bound `‖v‖^4 ≤ ⟪R v, v⟫ * (‖v‖^2 + Q(v))`, yielding exact
  eigenvalue multiplicity;
- proves `discreteEigenvalue (hA_pos k) m = (ENNReal.ofReal (compactMaxMin R_k m))⁻¹ - 1`;
- deduces `discreteEigenvalue (hA_pos k) m → Q.minMaxEigenvalue m` in `ℝ≥0∞`;
- proves `‖Π_{k,m} - Π_m‖ → 0` across every spectral gap `λ_m < λ_{m+1}` via Weierstrass
  polynomial approximation on `[0, 1]`.
-/

public section

open Filter Topology Module.End
open scoped ENNReal NNReal Polynomial RealInnerProductSpace

namespace LaguerreLaplacian.Framework

section ContinuumSpectralLink

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma compactMaxMin_le_opNorm (T : H →L[ℝ] H) (m : ℕ) : compactMaxMin T m ≤ ‖T‖ := by
  by_cases hne : { r : ℝ | ∃ V : Submodule ℝ H,
      Module.finrank ℝ V = m + 1 ∧ ∀ v ∈ V, r * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨V, hV_dim, hV⟩
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv_ne : (v : H) ≠ 0 := by simpa using hv
    have hv_pos : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have h1 : r * ‖(v : H)‖ ^ 2 ≤ ⟪T (v : H), (v : H)⟫ := hV v.1 v.2
    have h2 : ⟪T (v : H), (v : H)⟫ ≤ ‖T‖ * ‖(v : H)‖ ^ 2 := by
      calc
        ⟪T (v : H), (v : H)⟫ ≤ ‖T (v : H)‖ * ‖(v : H)‖ := real_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖(v : H)‖) * ‖(v : H)‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ * ‖(v : H)‖ ^ 2 := by ring
    nlinarith
  · rw [compactMaxMin, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact norm_nonneg T

omit [CompleteSpace H] in
/-- `L = Q.associatedOperator hDense` has no negative eigenvalues. -/
lemma pmapEigenspace_eq_bot_of_neg (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H)) {μ : ℝ} (hμ : μ < 0) :
    pmapEigenspace (Q.associatedOperator hDense) μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro u ⟨hu, hLu⟩
  have hQ := (Q.associatedOperator_apply_iff hDense ⟨u, hu⟩ (μ • u)).mp hLu
    ⟨u, Q.opDomain_le_domain hu⟩
  rw [Q.polar_self, real_inner_smul_left, real_inner_self_eq_norm_sq] at hQ
  dsimp only at hQ
  have hnn : 0 ≤ Q.form ⟨u, Q.opDomain_le_domain hu⟩ := Q.nonneg _
  by_contra hu0
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  nlinarith

/-- For `μ ≥ 0`, the `μ`-eigenspace of `L` equals the `(1 + μ)⁻¹`-eigenspace of `R = (1 + L)⁻¹`. -/
lemma pmapEigenspace_eq_resolvent_eigenspace (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) {μ : ℝ} (hμ : 0 ≤ μ) :
    pmapEigenspace (Q.associatedOperator hDense) μ =
      eigenspace (shiftedResolvent Q hClosed : H →ₗ[ℝ] H) ((1 + μ)⁻¹) := by
  have hpos : 0 < 1 + μ := by linarith
  ext u
  rw [mem_eigenspace_iff]
  constructor
  · rintro ⟨hu, hLu⟩
    have hadd : u + Q.associatedOperator hDense ⟨u, hu⟩ = (1 + μ) • u := by
      rw [hLu, add_smul, one_smul]
    have hleft := shiftedResolvent_left_inv Q hClosed hDense ⟨u, hu⟩
    rw [hadd, map_smul] at hleft
    change shiftedResolvent Q hClosed u = (1 + μ)⁻¹ • u
    calc
      shiftedResolvent Q hClosed u = (1 + μ)⁻¹ • ((1 + μ) • shiftedResolvent Q hClosed u) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ = (1 + μ)⁻¹ • u := by rw [hleft]
  · intro hRu
    change shiftedResolvent Q hClosed u = (1 + μ)⁻¹ • u at hRu
    have hu_eq : shiftedResolvent Q hClosed ((1 + μ) • u) = u := by
      rw [map_smul, hRu, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hu_mem : u ∈ (Q.associatedOperator hDense).domain := by
      rw [← hu_eq]
      exact shiftedResolvent_mem_opDomain Q hClosed hDense ((1 + μ) • u)
    refine ⟨hu_mem, ?_⟩
    have hright := shiftedResolvent_right_inv Q hClosed hDense ((1 + μ) • u)
    have hsub_eq :
        (⟨shiftedResolvent Q hClosed ((1 + μ) • u),
          shiftedResolvent_mem_opDomain Q hClosed hDense ((1 + μ) • u)⟩ :
          (Q.associatedOperator hDense).domain) = ⟨u, hu_mem⟩ :=
      Subtype.ext hu_eq
    rw [hsub_eq, hu_eq, add_smul, one_smul] at hright
    exact add_left_cancel hright

/-- Completeness of the eigenfunctions of `L`: `(⨆ μ, pmapEigenspace L μ)ᗮ = ⊥`. -/
lemma orthogonalComplement_iSup_pmapEigenspace_eq_bot
    (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed) (hDense : Dense (Q.domain : Set H))
    (hR_compact : IsCompactOperator (shiftedResolvent Q hClosed)) :
    (⨆ μ : ℝ, pmapEigenspace (Q.associatedOperator hDense) μ)ᗮ = ⊥ := by
  let R := shiftedResolvent Q hClosed
  have hRp := shiftedResolvent_isPositive Q hClosed
  have hRnorm := shiftedResolvent_opNorm_le_one Q hClosed
  have hle : (⨆ η : ℝ, eigenspace (R : H →ₗ[ℝ] H) η) ≤
      ⨆ μ : ℝ, pmapEigenspace (Q.associatedOperator hDense) μ := by
    refine iSup_le fun η => ?_
    by_cases hbot : eigenspace (R : H →ₗ[ℝ] H) η = ⊥
    · rw [hbot]; exact bot_le
    · have hhas : HasEigenvalue (R : H →ₗ[ℝ] H) η := hasEigenvalue_iff.mpr hbot
      obtain ⟨v, hv_mem, hv_ne⟩ := hhas.exists_hasEigenvector
      have hη_nn : 0 ≤ η := eigenvalue_nonneg_of_nonneg hhas fun z => by
        simp only [RCLike.re_to_real]; exact hRp.inner_nonneg_right z
      have hη_ne0 : η ≠ 0 := by
        intro h0
        have hRv : R v = 0 := by simpa [h0] using mem_eigenspace_iff.mp hv_mem
        exact hv_ne (shiftedResolvent_injective Q hClosed hDense (by simp [R, hRv]))
      have hη_pos : 0 < η := lt_of_le_of_ne hη_nn (Ne.symm hη_ne0)
      have hη_le1 : η ≤ 1 := by
        have hRv : R v = η • v := mem_eigenspace_iff.mp hv_mem
        have h1 : ‖η • v‖ ≤ ‖R‖ * ‖v‖ := hRv ▸ R.le_opNorm v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn] at h1
        exact (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hv_ne)).trans hRnorm
      let μ : ℝ := η⁻¹ - 1
      have hμ_nn : 0 ≤ μ := by
        dsimp [μ]
        have : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
        linarith
      have hη_eq : (1 + μ)⁻¹ = η := by
        dsimp [μ]
        simp
      rw [← hη_eq, ← pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense hμ_nn]
      exact le_iSup (fun r : ℝ => pmapEigenspace (Q.associatedOperator hDense) r) μ
  rw [eq_bot_iff]
  calc
    (⨆ μ : ℝ, pmapEigenspace (Q.associatedOperator hDense) μ)ᗮ
        ≤ (⨆ η : ℝ, eigenspace (R : H →ₗ[ℝ] H) η)ᗮ := Submodule.orthogonal_le hle
    _ = ⊥ := R.orthogonalComplement_iSup_eigenspaces_eq_bot hR_compact hRp.isSymmetric

/-- For `t ≥ 0`, `spectralSubspace L (ENNReal.ofReal t) = weakAbove R ((1 + t)⁻¹)`. -/
lemma spectralSubspace_eq_weakAbove (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) {t : ℝ} (ht : 0 ≤ t) :
    spectralSubspace (Q.associatedOperator hDense) (ENNReal.ofReal t) =
      weakAbove (shiftedResolvent Q hClosed) ((1 + t)⁻¹) := by
  let R := shiftedResolvent Q hClosed
  have hRp := shiftedResolvent_isPositive Q hClosed
  have hRnorm := shiftedResolvent_opNorm_le_one Q hClosed
  have h1t : 0 < 1 + t := by linarith
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    by_cases hneg : μ < 0
    · rw [pmapEigenspace_eq_bot_of_neg Q hDense hneg]; exact bot_le
    · push Not at hneg
      have hμ_le : μ ≤ t := by
        have hcoe : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by
          rw [ENNReal.ofReal_eq_coe_nnreal ht]
          rfl
        rw [hcoe, EReal.coe_le_coe_iff] at hμ
        exact hμ
      rw [pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense hneg]
      have hinv : (1 + t)⁻¹ ≤ (1 + μ)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      exact le_iSup₂ (f := fun η (_ : (1 + t)⁻¹ ≤ η) => eigenspace (R : H →ₗ[ℝ] H) η)
        ((1 + μ)⁻¹) hinv
  · refine iSup₂_le fun η hη => ?_
    by_cases hbot : eigenspace (R : H →ₗ[ℝ] H) η = ⊥
    · rw [hbot]; exact bot_le
    · have hhas : HasEigenvalue (R : H →ₗ[ℝ] H) η := hasEigenvalue_iff.mpr hbot
      obtain ⟨v, hv_mem, hv_ne⟩ := hhas.exists_hasEigenvector
      have hη_pos : 0 < η := (inv_pos.mpr h1t).trans_le hη
      have hη_le1 : η ≤ 1 := by
        have hRv : R v = η • v := mem_eigenspace_iff.mp hv_mem
        have h1 : ‖η • v‖ ≤ ‖R‖ * ‖v‖ := hRv ▸ R.le_opNorm v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_pos.le] at h1
        exact (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hv_ne)).trans hRnorm
      let μ : ℝ := η⁻¹ - 1
      have hμ_nn : 0 ≤ μ := by
        dsimp [μ]
        have : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
        linarith
      have hμ_le : μ ≤ t := by
        dsimp [μ]
        have : η⁻¹ ≤ 1 + t := (inv_le_comm₀ hη_pos h1t).mpr hη
        linarith
      have hη_eq : (1 + μ)⁻¹ = η := by dsimp [μ]; simp
      rw [← hη_eq, ← pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense hμ_nn]
      have hμ_er : (μ : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht]
        exact EReal.coe_le_coe_iff.mpr hμ_le
      exact le_iSup₂ (f := fun (r : ℝ) (_ : (r : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal)) =>
        pmapEigenspace (Q.associatedOperator hDense) r) μ hμ_er

/-- Key 4-line Cauchy--Schwarz bound in `FormDomain Q`:
`‖v‖^4 ≤ ⟪R v, v⟫ * (‖v‖^2 + Q(v))` for every `v ∈ Q.domain`. -/
lemma norm_pow_four_le_resolvent_mul_form (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (v : Q.domain) :
    ‖(v : H)‖ ^ 4 ≤
      ⟪shiftedResolvent Q hClosed (v : H), (v : H)⟫ * (‖(v : H)‖ ^ 2 + Q.form v) := by
  let uF : FormDomain Q := shiftedResolventDom Q hClosed (v : H)
  let vF : FormDomain Q := ⟨v⟩
  have h1 : ‖(v : H)‖ ^ 2 = ⟪uF, vF⟫ := by
    rw [← real_inner_self_eq_norm_sq, shiftedResolventDom_inner]
  have h2 : ‖uF‖ ^ 2 = ⟪shiftedResolvent Q hClosed (v : H), (v : H)⟫ := by
    rw [← real_inner_self_eq_norm_sq, shiftedResolventDom_inner,
      ← shiftedResolvent_eq_inclusion_comp, real_inner_comm]
  have h3 : ‖vF‖ ^ 2 = ‖(v : H)‖ ^ 2 + Q.form v := vF.norm_sq
  have hcs : ‖(v : H)‖ ^ 2 ≤ ‖uF‖ * ‖vF‖ := by
    rw [h1]
    exact real_inner_le_norm uF vF
  have hsq : (‖(v : H)‖ ^ 2) ^ 2 ≤ (‖uF‖ * ‖vF‖) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hcs 2
  rw [mul_pow, h2, h3] at hsq
  linarith [show (‖(v : H)‖ ^ 2) ^ 2 = ‖(v : H)‖ ^ 4 by ring]

/-- Every `v ∈ spectralSubspace L (ENNReal.ofReal t)` (`t ≥ 0`) lies in `Q.domain` and satisfies
`Q(v) ≤ t * ‖v‖^2`. -/
lemma form_le_of_mem_spectralSubspace (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ v ∈ spectralSubspace (Q.associatedOperator hDense) (ENNReal.ofReal t),
      ∃ hv : v ∈ Q.domain, Q.form ⟨v, hv⟩ ≤ t * ‖v‖ ^ 2 := by
  let L := Q.associatedOperator hDense
  have hle_L : spectralSubspace L (ENNReal.ofReal t) ≤ L.domain := by
    refine iSup₂_le fun μ _ z ⟨hz, _⟩ => hz
  have hfin : ∀ s : Finset ℝ, (∀ μ ∈ s, 0 ≤ μ ∧ μ ≤ t) →
      ∀ v ∈ (⨆ μ ∈ s, pmapEigenspace L μ : Submodule ℝ H),
        ∃ hv : v ∈ Q.domain, Q.form ⟨v, hv⟩ ≤ t * ‖v‖ ^ 2 := by
    intro s hs
    refine Finset.induction_on s ?_ ?_ hs
    · intro _ v hv
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hv
      subst hv
      exact ⟨Q.domain.zero_mem, by
        change Q.form 0 ≤ t * ‖(0 : H)‖ ^ 2
        simp⟩
    · intro a s' ha ih hs' v hv
      rw [Finset.iSup_insert, Submodule.mem_sup] at hv
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      obtain ⟨hxL, hLx⟩ := hx
      have hy_sub : y ∈ ⨆ μ ∈ s', pmapEigenspace L μ := hy
      obtain ⟨hyD, hQy⟩ := ih (fun μ hμ => hs' μ (Finset.mem_insert_of_mem hμ)) y hy_sub
      have hxD : x ∈ Q.domain := Q.opDomain_le_domain hxL
      have hxy : ⟪x, y⟫ = 0 := by
        have horth : (⨆ μ ∈ s', pmapEigenspace L μ : Submodule ℝ H) ≤
            (pmapEigenspace L a)ᗮ := by
          refine iSup₂_le fun μ hμ z hz u hu => ?_
          have ha_nn : 0 ≤ a := (hs' a (Finset.mem_insert_self a s')).1
          have hμ_nn : 0 ≤ μ := (hs' μ (Finset.mem_insert_of_mem hμ)).1
          rw [pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense ha_nn] at hu
          rw [pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense hμ_nn] at hz
          have hne : (1 + a)⁻¹ ≠ (1 + μ)⁻¹ := by
            intro h
            have h1 : 1 + a = 1 + μ := inv_injective h
            exact ha (show a ∈ s' by rwa [show a = μ by linarith])
          exact (shiftedResolvent_isPositive Q hClosed).isSymmetric.orthogonalFamily_eigenspaces
            hne ⟨u, hu⟩ ⟨z, hz⟩
        exact horth hy_sub x ⟨hxL, hLx⟩
      have hQxy : Q.polar ⟨x, hxD⟩ ⟨y, hyD⟩ = 0 := by
        have h1 := (Q.associatedOperator_apply_iff hDense ⟨x, hxL⟩ (a • x)).mp hLx ⟨y, hyD⟩
        rw [h1, real_inner_smul_left, hxy, mul_zero]
      have hQx : Q.form ⟨x, hxD⟩ = a * ‖x‖ ^ 2 := by
        rw [← Q.polar_self]
        have h1 := (Q.associatedOperator_apply_iff hDense ⟨x, hxL⟩ (a • x)).mp hLx ⟨x, hxD⟩
        rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
      refine ⟨Q.domain.add_mem hxD hyD, ?_⟩
      have hadd : (⟨x + y, Q.domain.add_mem hxD hyD⟩ : Q.domain) = ⟨x, hxD⟩ + ⟨y, hyD⟩ := rfl
      rw [hadd, form_add, hQx, hQxy, mul_zero, add_zero, norm_add_sq_real, hxy, mul_zero, add_zero]
      have ha_le : a ≤ t := (hs' a (Finset.mem_insert_self a s')).2
      nlinarith [sq_nonneg ‖x‖]
  intro v hv
  rw [spectralSubspace, Submodule.mem_iSup_iff_exists_finset] at hv
  obtain ⟨s, hs⟩ := hv
  let s' : Finset ℝ := s.filter (fun μ => 0 ≤ μ ∧ μ ≤ t)
  have hle : (⨆ μ ∈ s, ⨆ (_ : (μ : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal)),
      pmapEigenspace L μ : Submodule ℝ H) ≤ ⨆ μ ∈ s', pmapEigenspace L μ := by
    refine iSup₂_le fun μ hμ => iSup_le fun hμt => ?_
    by_cases hneg : μ < 0
    · rw [pmapEigenspace_eq_bot_of_neg Q hDense hneg]; exact bot_le
    · push Not at hneg
      have hμ_le : μ ≤ t := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht] at hμt
        exact EReal.coe_le_coe_iff.mp hμt
      exact le_iSup₂ (f := fun r (_ : r ∈ s') => pmapEigenspace L r) μ
        (Finset.mem_filter.mpr ⟨hμ, hneg, hμ_le⟩)
  exact hfin s' (fun μ hμ => (Finset.mem_filter.mp hμ).2) v (hle hs)

/-- Fundamental identity linking the continuum min-max eigenvalues of `Q` with the compact
max-min eigenvalues of `R = (1 + L)⁻¹` (`appendices/framework.tex:57`). -/
lemma minMaxEigenvalue_eq_inv_sub_one (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H))
    (hR_compact : IsCompactOperator (shiftedResolvent Q hClosed)) (m : ℕ) :
    Q.minMaxEigenvalue m =
      (ENNReal.ofReal (compactMaxMin (shiftedResolvent Q hClosed) m))⁻¹ - 1 := by
  let R := shiftedResolvent Q hClosed
  have hRp := shiftedResolvent_isPositive Q hClosed
  have hRnorm := shiftedResolvent_opNorm_le_one Q hClosed
  set η : ℝ := compactMaxMin R m
  have hη_nn : 0 ≤ η := compactMaxMin_nonneg hRp m
  have hη_le1 : η ≤ 1 := (compactMaxMin_le_opNorm R m).trans hRnorm
  by_cases hη0 : η = 0
  · -- When `η = 0`, no `(m + 1)`-dimensional subspace `V ≤ Q.domain` can exist (since `R` is
    -- strictly positive on `H \ {0}`), so `Q.minMaxEigenvalue m = ⊤ = 0⁻¹ - 1`
    have hemp : { r : ℝ≥0∞ | ∃ V : Submodule ℝ H,
        V ≤ Q.domain ∧ Module.finrank ℝ V = m + 1 ∧
        r = ⨆ v : { v : H // v ∈ V ∧ v ≠ 0 },
          Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2) } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, _, hV_dim, _⟩
      have : FiniteDimensional ℝ V :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
      have hnt : Nontrivial V :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
      have hsph_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere (0 : V) 1
      have hsph_ne : (Metric.sphere (0 : V) 1).Nonempty := by
        obtain ⟨x, hx⟩ := exists_ne (0 : V)
        have hxH : (x : H) ≠ 0 := by simpa using hx
        refine ⟨‖x‖⁻¹ • x, ?_⟩
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxH)]
      have hcont : Continuous (fun x : V => ⟪R (x : H), (x : H)⟫) :=
        (R.continuous.comp continuous_subtype_val).inner continuous_subtype_val
      obtain ⟨x₀, hx₀_sph, hx₀_min⟩ := hsph_comp.exists_isMinOn hsph_ne hcont.continuousOn
      have hx₀_norm : ‖(x₀ : H)‖ = 1 := by
        simpa [Metric.mem_sphere] using hx₀_sph
      have hx₀_ne : (x₀ : H) ≠ 0 := by
        intro h; rw [h, norm_zero] at hx₀_norm; norm_num at hx₀_norm
      have hr₀_pos : 0 < ⟪R (x₀ : H), (x₀ : H)⟫ := by
        have hnn := hRp.inner_nonneg_left (x₀ : H)
        refine lt_of_le_of_ne hnn fun heq => ?_
        have hdom0 : ‖shiftedResolventDom Q hClosed (x₀ : H)‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, shiftedResolventDom_inner,
            ← shiftedResolvent_eq_inclusion_comp, real_inner_comm]
          exact heq.symm
        have hR0 : R (x₀ : H) = 0 := by
          change ((shiftedResolventDom Q hClosed (x₀ : H)).val : H) = 0
          have h0 : shiftedResolventDom Q hClosed (x₀ : H) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hdom0)
          rw [h0]; rfl
        exact hx₀_ne (shiftedResolvent_injective Q hClosed hDense (by simp [R, hR0]))
      have hmem : ⟪R (x₀ : H), (x₀ : H)⟫ ∈ { r : ℝ | ∃ W : Submodule ℝ H,
          Module.finrank ℝ W = m + 1 ∧ ∀ v ∈ W, r * ‖v‖ ^ 2 ≤ ⟪R v, v⟫ } := by
        refine ⟨V, hV_dim, fun v hv => ?_⟩
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : V := ‖v‖⁻¹ • ⟨v, hv⟩
          have hu_sph : u ∈ Metric.sphere (0 : V) 1 := by
            simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
          have hmin : ⟪R (x₀ : H), (x₀ : H)⟫ ≤ ⟪R (u : H), (u : H)⟫ := hx₀_min hu_sph
          have hu_val : (u : H) = ‖v‖⁻¹ • v := rfl
          rw [hu_val, map_smul, real_inner_smul_left, real_inner_smul_right] at hmin
          have hmul : ⟪R (x₀ : H), (x₀ : H)⟫ * ‖v‖ ^ 2 ≤
              (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪R v, v⟫)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
          have hsimp : (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪R v, v⟫)) * ‖v‖ ^ 2 = ⟪R v, v⟫ := by
            field_simp [hv_pos.ne']
          linarith
      have hle : ⟪R (x₀ : H), (x₀ : H)⟫ ≤ η := le_csSup (bddAbove_compactMaxMin_set R m) hmem
      linarith
    rw [NonnegQuadraticForm.minMaxEigenvalue, hemp, sInf_empty, hη0, ENNReal.ofReal_zero,
      ENNReal.inv_zero, ← ENNReal.coe_one, ENNReal.top_sub_coe]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη_nn (Ne.symm hη0)
    set μ : ℝ := η⁻¹ - 1
    have hμ_nn : 0 ≤ μ := by
      have : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
      linarith
    have h1μ_eq : (1 + μ)⁻¹ = η := by dsimp [μ]; simp
    have hRHS : (ENNReal.ofReal η)⁻¹ - 1 = ENNReal.ofReal μ := by
      rw [← ENNReal.ofReal_inv_of_pos hη_pos, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
    rw [hRHS]
    apply le_antisymm
    · -- Upper bound: construct an `(m + 1)`-dim subspace in `spectralSubspace L μ = weakAbove R η`
      have hdim : m + 1 ≤ Module.finrank ℝ (weakAbove R η) :=
        (le_compactMaxMin_iff hR_compact hRp hη_pos m).mp le_rfl
      have : FiniteDimensional ℝ (weakAbove R η) :=
        finiteDimensional_weakAbove hR_compact hRp.isSymmetric hη_pos
      obtain ⟨V, hV_le, hV_dim⟩ := exists_le_finrank_eq hdim
      have hspec_eq : spectralSubspace (Q.associatedOperator hDense) (ENNReal.ofReal μ) =
          weakAbove R η := by
        rw [spectralSubspace_eq_weakAbove Q hClosed hDense hμ_nn, h1μ_eq]
      have hV_dom : V ≤ Q.domain := fun v hv =>
        (form_le_of_mem_spectralSubspace Q hClosed hDense hμ_nn v
          (hspec_eq.symm ▸ hV_le hv)).1
      refine sInf_le_of_le ⟨V, hV_dom, hV_dim, rfl⟩ ?_
      refine iSup_le fun v => ?_
      have hle_Q := form_le_of_mem_spectralSubspace Q hClosed hDense hμ_nn v.1
        (hspec_eq.symm ▸ hV_le v.2.1)
      obtain ⟨hvD, hQle⟩ := hle_Q
      have hval : Q.toENNReal v.1 = ENNReal.ofReal (Q.form ⟨v.1, hvD⟩) := by
        simp only [NonnegQuadraticForm.toENNReal, dite_eq_left, hvD]
      rw [hval]
      have hv_pos : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr v.2.2)
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hv_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hμ_nn]
      exact ENNReal.ofReal_le_ofReal hQle
    · -- Lower bound: every `(m + 1)`-dim `V ≤ Q.domain` meets `(strictAbove R η)ᗮ` nontrivially
      have hdim_lt : Module.finrank ℝ (strictAbove R η) ≤ m := by
        have hnot : ¬ (m + 1 ≤ Module.finrank ℝ (strictAbove R η)) :=
          (lt_compactMaxMin_iff hR_compact hRp hη_pos m).not.mp (lt_irrefl η)
        omega
      have : FiniteDimensional ℝ (strictAbove R η) :=
        finiteDimensional_strictAbove hR_compact hRp.isSymmetric hη_pos
      refine le_sInf ?_
      rintro r ⟨V, hV_dom, hV_dim, rfl⟩
      obtain ⟨v, hvV, hv_orth, hv_ne⟩ := exists_ne_zero_mem_inf_orthogonal hdim_lt hV_dim
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      have hR_le : ⟪R v, v⟫ ≤ η * ‖v‖ ^ 2 :=
        inner_le_of_mem_strictAbove_orthogonal hR_compact hRp hη_pos hv_orth
      have hcs := norm_pow_four_le_resolvent_mul_form Q hClosed ⟨v, hV_dom hvV⟩
      have hQ_ge : μ * ‖v‖ ^ 2 ≤ Q.form ⟨v, hV_dom hvV⟩ := by
        have h1 : ‖v‖ ^ 4 ≤ (η * ‖v‖ ^ 2) * (‖v‖ ^ 2 + Q.form ⟨v, hV_dom hvV⟩) :=
          hcs.trans (mul_le_mul_of_nonneg_right hR_le
            (add_nonneg (sq_nonneg _) (Q.nonneg _)))
        have h2 : ‖v‖ ^ 2 ≤ η * (‖v‖ ^ 2 + Q.form ⟨v, hV_dom hvV⟩) := by
          have hpow : ‖v‖ ^ 4 = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by ring
          nlinarith
        have h3 : η⁻¹ * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + Q.form ⟨v, hV_dom hvV⟩ := by
          have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul] at this
        dsimp [μ]
        linarith
      have hval : Q.toENNReal v = ENNReal.ofReal (Q.form ⟨v, hV_dom hvV⟩) := by
        simp only [NonnegQuadraticForm.toENNReal, dite_eq_left, hV_dom hvV]
      refine le_trans ?_ (le_iSup (fun w : { w : H // w ∈ V ∧ w ≠ 0 } =>
        Q.toENNReal w.1 / ENNReal.ofReal (‖w.1‖ ^ 2)) ⟨v, hvV, hv_ne⟩)
      rw [hval, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hv_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hμ_nn]
      exact ENNReal.ofReal_le_ofReal hQ_ge

/-- Exact multiplicity of every `μ : ℝ≥0` in `Q.minMaxEigenvalue`. -/
lemma minMaxEigenvalue_multiplicity (Q : NonnegQuadraticForm H) (hClosed : Q.IsClosed)
    (hDense : Dense (Q.domain : Set H))
    (hR_compact : IsCompactOperator (shiftedResolvent Q hClosed)) (μ : ℝ≥0) :
    FiniteDimensional ℝ (pmapEigenspace (Q.associatedOperator hDense) (μ : ℝ)) ∧
    { m : ℕ | Q.minMaxEigenvalue m = (μ : ℝ≥0∞) }.Finite ∧
    { m : ℕ | Q.minMaxEigenvalue m = (μ : ℝ≥0∞) }.ncard =
      Module.finrank ℝ (pmapEigenspace (Q.associatedOperator hDense) (μ : ℝ)) := by
  let R := shiftedResolvent Q hClosed
  have hRp := shiftedResolvent_isPositive Q hClosed
  have h1μ_pos : (0 : ℝ) < 1 + (μ : ℝ) := by positivity
  let η : ℝ := (1 + (μ : ℝ))⁻¹
  have hη_pos : 0 < η := inv_pos.mpr h1μ_pos
  have heig : pmapEigenspace (Q.associatedOperator hDense) (μ : ℝ) =
      eigenspace (R : H →ₗ[ℝ] H) η :=
    pmapEigenspace_eq_resolvent_eigenspace Q hClosed hDense μ.2
  have hset : { m : ℕ | Q.minMaxEigenvalue m = (μ : ℝ≥0∞) } =
      { m : ℕ | compactMaxMin R m = η } := by
    ext m
    simp only [Set.mem_ofPred_eq, minMaxEigenvalue_eq_inv_sub_one Q hClosed hDense hR_compact m]
    have hnn := compactMaxMin_nonneg hRp m
    have hle1 := (compactMaxMin_le_opNorm R m).trans (shiftedResolvent_opNorm_le_one Q hClosed)
    constructor
    · intro h
      by_cases h0 : compactMaxMin R m = 0
      · rw [h0, ENNReal.ofReal_zero, ENNReal.inv_zero, ← ENNReal.coe_one, ENNReal.top_sub_coe] at h
        exact absurd h ENNReal.top_ne_coe
      · have hpos : 0 < compactMaxMin R m := lt_of_le_of_ne hnn (Ne.symm h0)
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ zero_le_one, ← ENNReal.ofReal_coe_nnreal] at h
        have hsub_nn : 0 ≤ (compactMaxMin R m)⁻¹ - 1 := by
          have : 1 ≤ (compactMaxMin R m)⁻¹ := (one_le_inv₀ hpos).mpr hle1
          linarith
        have hreal : (compactMaxMin R m)⁻¹ - 1 = (μ : ℝ) :=
          (ENNReal.ofReal_eq_ofReal_iff hsub_nn μ.2).mp h
        have hinv : (compactMaxMin R m)⁻¹ = 1 + (μ : ℝ) := by linarith
        dsimp [η]
        rw [← hinv, inv_inv]
    · intro h
      rw [h]
      dsimp [η]
      rw [← ENNReal.ofReal_inv_of_pos hη_pos, inv_inv, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
      simp [ENNReal.ofReal_coe_nnreal]
  rw [heig, hset]
  exact ⟨R.finite_dimensional_eigenspace hR_compact η hη_pos.ne',
    compactMaxMin_ncard_eq_finrank hR_compact hRp hη_pos⟩

end ContinuumSpectralLink

section DiscreteSpectralLink

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For `μ ≥ 0`, the `(1 + μ)⁻¹`-eigenspace of `R_disc` is the `I`-image of the `μ`-eigenspace
of `A`. -/
lemma discreteResolvent_eigenspace_eq (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    eigenspace (discreteShiftedResolvent I hA : H →ₗ[ℝ] H) ((1 + μ)⁻¹) =
      (eigenspace A μ).map I.toLinearMap := by
  have h1μ : 0 < 1 + μ := by linarith
  ext w
  rw [mem_eigenspace_iff, Submodule.mem_map]
  constructor
  · intro hw
    change discreteShiftedResolvent I hA w = (1 + μ)⁻¹ • w at hw
    let v : F := (1 + μ) • discreteShiftedResolventVec I hA w
    have hw_eq : I v = w := by
      dsimp [v]
      rw [map_smul, ← discreteShiftedResolvent_apply, hw, smul_smul,
        mul_inv_cancel₀ h1μ.ne', one_smul]
    refine ⟨v, ?_, hw_eq⟩
    rw [mem_eigenspace_iff]
    have hR : discreteShiftedResolvent I hA (I v) = I ((invOneAdd hA).symm v) :=
      discreteShiftedResolvent_apply_map I hA v
    rw [hw_eq, hw, ← hw_eq, ← map_smul] at hR
    have hinv : (invOneAdd hA).symm v = (1 + μ)⁻¹ • v := I.injective hR.symm
    have hadd := invOneAdd_symm_eq hA v
    rw [hinv, map_smul] at hadd
    have hmul : v + A v = (1 + μ) • v := by
      have := congr_arg (fun z : F => (1 + μ) • z) hadd
      simp only [smul_add, smul_smul, mul_inv_cancel₀ h1μ.ne', one_smul] at this
      exact this
    rw [add_smul, one_smul] at hmul
    exact add_left_cancel hmul
  · rintro ⟨v, hv, rfl⟩
    have hAv : A v = μ • v := mem_eigenspace_iff.mp hv
    change discreteShiftedResolvent I hA (I v) = (1 + μ)⁻¹ • I v
    rw [discreteShiftedResolvent_apply_map, ← map_smul]
    congr 1
    have h1 : (1 + μ)⁻¹ • v + A ((1 + μ)⁻¹ • v) = v := by
      rw [map_smul, hAv, smul_smul, ← add_smul]
      have hcoeff : (1 + μ)⁻¹ + (1 + μ)⁻¹ * μ = 1 := by
        field_simp [h1μ.ne']
      rw [hcoeff, one_smul]
    have h2 := invOneAdd_symm_apply_add hA ((1 + μ)⁻¹ • v)
    rw [h1] at h2
    exact h2

/-- For `t ≥ 0`,
`discreteSpectralSubspace A I (ENNReal.ofReal t) = weakAbove R_disc ((1 + t)⁻¹)`. -/
lemma discreteSpectralSubspace_eq_weakAbove (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive)
    {t : ℝ} (ht : 0 ≤ t) :
    discreteSpectralSubspace A I (ENNReal.ofReal t) =
      weakAbove (discreteShiftedResolvent I hA) ((1 + t)⁻¹) := by
  let R := discreteShiftedResolvent I hA
  have hRp := discreteShiftedResolvent_isPositive I hA
  have hRnorm := discreteShiftedResolvent_opNorm_le_one I hA
  have h1t : 0 < 1 + t := by linarith
  apply le_antisymm
  · rw [discreteSpectralSubspace, Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun μ hμ => ?_
    by_cases hneg : μ < 0
    · have hbot : eigenspace A μ = ⊥ := by
        by_contra hne
        have hnn : 0 ≤ μ := eigenvalue_nonneg_of_nonneg (hasEigenvalue_iff.mpr hne) fun z => by
          simp only [RCLike.re_to_real]; exact hA.inner_nonneg_right z
        linarith
      rw [hbot]; exact bot_le
    · push Not at hneg
      have hμ_le : μ ≤ t := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht] at hμ
        exact EReal.coe_le_coe_iff.mp hμ
      rw [← Submodule.map_le_iff_le_comap, ← discreteResolvent_eigenspace_eq I hA hneg]
      exact le_iSup₂ (f := fun η (_ : (1 + t)⁻¹ ≤ η) => eigenspace (R : H →ₗ[ℝ] H) η)
        ((1 + μ)⁻¹) (inv_anti₀ (by linarith) (by linarith))
  · refine iSup₂_le fun η hη => ?_
    by_cases hbot : eigenspace (R : H →ₗ[ℝ] H) η = ⊥
    · rw [hbot]; exact bot_le
    · have hhas : HasEigenvalue (R : H →ₗ[ℝ] H) η := hasEigenvalue_iff.mpr hbot
      obtain ⟨v, hv_mem, hv_ne⟩ := hhas.exists_hasEigenvector
      have hη_pos : 0 < η := (inv_pos.mpr h1t).trans_le hη
      have hη_le1 : η ≤ 1 := by
        have hRv : R v = η • v := mem_eigenspace_iff.mp hv_mem
        have h1 : ‖η • v‖ ≤ ‖R‖ * ‖v‖ := hRv ▸ R.le_opNorm v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_pos.le] at h1
        exact (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hv_ne)).trans hRnorm
      let μ : ℝ := η⁻¹ - 1
      have hμ_nn : 0 ≤ μ := by
        dsimp [μ]
        have : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
        linarith
      have hμ_le : μ ≤ t := by
        dsimp [μ]
        have : η⁻¹ ≤ 1 + t := (inv_le_comm₀ hη_pos h1t).mpr hη
        linarith
      have hη_eq : (1 + μ)⁻¹ = η := by dsimp [μ]; simp
      rw [← hη_eq, discreteResolvent_eigenspace_eq I hA hμ_nn]
      have hμ_er : (μ : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht]
        exact EReal.coe_le_coe_iff.mpr hμ_le
      exact Submodule.map_mono
        (le_iSup₂ (f := fun (r : ℝ) (_ : (r : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal)) =>
          eigenspace A r) μ hμ_er)

/-- Counting eigenvalues of `A` up to `t ≥ 0` matches `finrank (weakAbove R_disc ((1 + t)⁻¹))`. -/
lemma finrank_weakAbove_discreteResolvent (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive)
    {t : ℝ} (ht : 0 ≤ t) :
    Module.finrank ℝ (weakAbove (discreteShiftedResolvent I hA) ((1 + t)⁻¹)) =
      Finset.card (Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ F) => ascendingEigenvalues hA.isSymmetric rfl i ≤ t)) := by
  let n := Module.finrank ℝ F
  let b := hA.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℝ F = n)
  let ev := ascendingEigenvalues hA.isSymmetric (rfl : Module.finrank ℝ F = n)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ev i ≤ t)
  -- Show `discreteSpectralSubspace A I (ENNReal.ofReal t) = span (I (b i.rev) | i ∈ S)`
  have hsub : discreteSpectralSubspace A I (ENNReal.ofReal t) =
      Submodule.span ℝ (Set.image (fun i : Fin n => I (b i.rev)) (S : Set (Fin n))) := by
    apply le_antisymm
    · rw [discreteSpectralSubspace, Submodule.map_le_iff_le_comap]
      refine iSup₂_le fun μ hμ v hv => ?_
      have hμ_le : μ ≤ t := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht] at hμ
        exact EReal.coe_le_coe_iff.mp hμ
      have hv_repr : v = ∑ i : Fin n, (b.repr v i.rev) • b i.rev := by
        calc
          v = ∑ i : Fin n, (b.repr v i) • b i := (b.sum_repr v).symm
          _ = ∑ i : Fin n, (b.repr v i.rev) • b i.rev :=
            (Fintype.sum_equiv Fin.revPerm
              (fun i : Fin n => (b.repr v i.rev) • b i.rev)
              (fun i : Fin n => (b.repr v i) • b i) (fun _ => rfl)).symm
      rw [Submodule.mem_comap]
      change I v ∈ _
      rw [hv_repr, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      by_cases hi : i ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hne : ev i ≠ μ := by
          have hgt : t < ev i := by simpa [S] using hi
          linarith
        have hbi_eig : b i.rev ∈ eigenspace A (ev i) :=
          (hA.isSymmetric.hasEigenvector_eigenvectorBasis rfl i.rev).1
        have horth : ⟪b i.rev, v⟫ = 0 :=
          hA.isSymmetric.orthogonalFamily_eigenspaces hne ⟨b i.rev, hbi_eig⟩ ⟨v, hv⟩
        have hcoeff : b.repr v i.rev = 0 := by
          rw [OrthonormalBasis.repr_apply_apply, horth]
        rw [hcoeff, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi_le : ev i ≤ t := (Finset.mem_filter.mp hi).2
      have hbi_eig : b i.rev ∈ eigenspace A (ev i) :=
        (hA.isSymmetric.hasEigenvector_eigenvectorBasis rfl i.rev).1
      have her : (ev i : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht]
        exact EReal.coe_le_coe_iff.mpr hi_le
      exact ⟨b i.rev,
        le_iSup₂ (f := fun (r : ℝ) (_ : (r : EReal) ≤ ((ENNReal.ofReal t : ℝ≥0∞) : EReal)) =>
          eigenspace A r) (ev i) her hbi_eig, rfl⟩
  rw [← discreteSpectralSubspace_eq_weakAbove I hA ht, hsub]
  have hli : LinearIndependent ℝ (fun i : S => I (b i.1.rev)) := by
    have h1 : LinearIndependent ℝ (fun i : Fin n => b i.rev) :=
      b.toBasis.linearIndependent.comp Fin.rev Fin.rev_injective
    have h2 : LinearIndependent ℝ (fun i : Fin n => I (b i.rev)) :=
      h1.map' I.toLinearMap (LinearMap.ker_eq_bot.mpr I.injective)
    exact h2.comp Subtype.val Subtype.val_injective
  have hrange : Set.image (fun i : Fin n => I (b i.rev)) (S : Set (Fin n)) =
      Set.range (fun i : S => I (b i.1.rev)) := by
    ext x
    simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Fundamental identity for discrete eigenvalues:
`discreteEigenvalue hA m = (ENNReal.ofReal (compactMaxMin R_disc m))⁻¹ - 1` for ALL `m : ℕ`. -/
lemma discreteEigenvalue_eq_inv_sub_one (I : F →ₗᵢ[ℝ] H) {A : F →ₗ[ℝ] F} (hA : A.IsPositive)
    (m : ℕ) :
    discreteEigenvalue hA m =
      (ENNReal.ofReal (compactMaxMin (discreteShiftedResolvent I hA) m))⁻¹ - 1 := by
  let R := discreteShiftedResolvent I hA
  have hRc := discreteShiftedResolvent_isCompact I hA
  have hRp := discreteShiftedResolvent_isPositive I hA
  let n := Module.finrank ℝ F
  let ev := ascendingEigenvalues hA.isSymmetric (rfl : Module.finrank ℝ F = n)
  have hev_mono : Monotone ev := ascendingEigenvalues_monotone hA.isSymmetric rfl
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i := fun i =>
    eigenvalue_nonneg_of_nonneg (hA.isSymmetric.hasEigenvalue_eigenvalues rfl i.rev) fun z => by
      simp only [RCLike.re_to_real]; exact hA.inner_nonneg_right z
  by_cases hm : m < n
  · have hμ_nn : 0 ≤ ev ⟨m, hm⟩ := hev_nn ⟨m, hm⟩
    let η : ℝ := (1 + ev ⟨m, hm⟩)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr (by linarith)
    have hcm_eq : compactMaxMin R m = η := by
      apply le_antisymm
      · -- Show `∀ s > η`, `¬ (s ≤ compactMaxMin R m)`
        by_contra hgt
        push Not at hgt
        obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgt
        have hs_pos : 0 < s := hη_pos.trans hs_gt
        have hs_le1 : s ≤ 1 := hs_lt.le.trans
          ((compactMaxMin_le_opNorm R m).trans (discreteShiftedResolvent_opNorm_le_one I hA))
        let t : ℝ := s⁻¹ - 1
        have ht_nn : 0 ≤ t := by
          dsimp [t]
          have : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le1
          linarith
        have ht_lt : t < ev ⟨m, hm⟩ := by
          dsimp [t]
          have : s⁻¹ < 1 + ev ⟨m, hm⟩ := (inv_lt_comm₀ hs_pos (by linarith)).mpr hs_gt
          linarith
        have hs_eq : (1 + t)⁻¹ = s := by dsimp [t]; simp
        have hdim := (le_compactMaxMin_iff hRc hRp hs_pos m).mp hs_lt.le
        rw [← hs_eq, finrank_weakAbove_discreteResolvent I hA ht_nn] at hdim
        have hsub : Finset.univ.filter (fun i : Fin n => ev i ≤ t) ⊆
            Finset.univ.filter (fun i : Fin n => i.1 < m) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          push Not at hge
          have hmono : ev ⟨m, hm⟩ ≤ ev i := hev_mono hge
          linarith
        have hcard_le : (Finset.univ.filter (fun i : Fin n => i.1 < m)).card ≤ m := by
          have : (Finset.univ.filter (fun i : Fin n => i.1 < m)).card = m := by
            let e : { i : Fin n // i.1 < m } ≃ Fin m :=
              { toFun := fun i => ⟨i.1.1, i.2⟩
                invFun := fun j => ⟨⟨j.1, j.2.trans hm⟩, j.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
          omega
        have hle := (Finset.card_le_card hsub).trans hcard_le
        dsimp only [n, ev] at hdim hle
        omega
      · -- Show `η ≤ compactMaxMin R m` via `le_compactMaxMin_iff`
        rw [le_compactMaxMin_iff hRc hRp hη_pos m]
        dsimp [η]
        rw [finrank_weakAbove_discreteResolvent I hA hμ_nn]
        have hsub : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) ⊆
            Finset.univ.filter (fun i : Fin n => ev i ≤ ev ⟨m, hm⟩) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hev_mono (show i ≤ ⟨m, hm⟩ by exact Nat.lt_succ_iff.mp hi.2)⟩
        have hcard_eq : (Finset.univ.filter (fun i : Fin n => i.1 < m + 1)).card = m + 1 := by
          let e : { i : Fin n // i.1 < m + 1 } ≃ Fin (m + 1) :=
            { toFun := fun i => ⟨i.1.1, i.2⟩
              invFun := fun j => ⟨⟨j.1, j.2.trans_le (Nat.succ_le_of_lt hm)⟩, j.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
        rw [← hcard_eq]
        exact Finset.card_le_card hsub
    rw [discreteEigenvalue_eq_of_lt hA rfl hm, hcm_eq]
    dsimp [η]
    rw [← ENNReal.ofReal_inv_of_pos hη_pos, inv_inv, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
    simp [ev]
  · -- Case `m ≥ n`: `discreteEigenvalue hA m = ⊤` and `compactMaxMin R m = 0`
    have hcm0 : compactMaxMin R m = 0 := by
      apply le_antisymm _ (compactMaxMin_nonneg hRp m)
      by_contra hpos
      push Not at hpos
      have hdim := (le_compactMaxMin_iff hRc hRp hpos m).mp le_rfl
      have hle_range : weakAbove R (compactMaxMin R m) ≤ LinearMap.range I.toLinearMap := by
        refine iSup₂_le fun η hη x hx => ?_
        have hη_pos : 0 < η := hpos.trans_le hη
        have hRx : R x = η • x := mem_eigenspace_iff.mp hx
        refine ⟨η⁻¹ • discreteShiftedResolventVec I hA x, ?_⟩
        change I (η⁻¹ • discreteShiftedResolventVec I hA x) = x
        rw [map_smul, ← discreteShiftedResolvent_apply, hRx, smul_smul,
          inv_mul_cancel₀ hη_pos.ne', one_smul]
      have hfin_range : Module.finrank ℝ (LinearMap.range I.toLinearMap) = n := by
        rw [LinearMap.finrank_range_of_inj I.injective]
      have hdim_le : Module.finrank ℝ (weakAbove R (compactMaxMin R m)) ≤ n := by
        rw [← hfin_range]
        exact Submodule.finrank_mono hle_range
      dsimp only [R, n] at hdim hdim_le hm
      omega
    rw [discreteEigenvalue, dite_eq_right_of_eq_false (eq_false hm), hcm0, ENNReal.ofReal_zero,
      ENNReal.inv_zero, ← ENNReal.coe_one, ENNReal.top_sub_coe]

end DiscreteSpectralLink

section SpectralConvergenceMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {E : ℕ → Type*}
variable [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
variable [∀ k, FiniteDimensional ℝ (E k)]

/-- Step 5a: Eigenvalue convergence `λ_{k,m} → λ_m` in `ℝ≥0∞` for every `m : ℕ`
(`appendices/framework.tex:57`). -/
lemma discreteEigenvalue_tendsto_minMaxEigenvalue
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed) (hDense : Dense (Q.domain : Set H))
    (hR_compact : IsCompactOperator (shiftedResolvent Q hClosed))
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k} (hA_pos : ∀ k, (A k).IsPositive)
    (hR_norm : Tendsto (fun k =>
      ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun k => discreteEigenvalue (hA_pos k) m) atTop (𝓝 (Q.minMaxEigenvalue m)) := by
  have hη_tendsto : Tendsto (fun k => compactMaxMin (discreteShiftedResolvent (I k) (hA_pos k)) m)
      atTop (𝓝 (compactMaxMin (shiftedResolvent Q hClosed) m)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hR_norm) ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hnorm_lt :
        ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖ < ε := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact (abs_compactMaxMin_sub_le (discreteShiftedResolvent_isPositive (I k) (hA_pos k))
      (shiftedResolvent_isPositive Q hClosed) m).trans_lt hnorm_lt
  have hcont : Continuous (fun x : ℝ => (ENNReal.ofReal x)⁻¹ - 1) :=
    (ENNReal.continuous_sub_right 1).comp (continuous_inv.comp ENNReal.continuous_ofReal)
  have hlim := (hcont.continuousAt.tendsto.comp hη_tendsto)
  rw [minMaxEigenvalue_eq_inv_sub_one Q hClosed hDense hR_compact m]
  exact hlim.congr fun k => (discreteEigenvalue_eq_inv_sub_one (I k) (hA_pos k) m).symm

/-- Step 5b: Spectral projection convergence `‖Π_{k,m} - Π_m‖ → 0` across every spectral gap
`λ_m < λ_{m+1}` (`appendices/framework.tex:59`). -/
lemma spectralProjection_tendsto_of_gap
    {Q : NonnegQuadraticForm H} (hClosed : Q.IsClosed) (hDense : Dense (Q.domain : Set H))
    (hR_compact : IsCompactOperator (shiftedResolvent Q hClosed))
    {I : ∀ k, E k →ₗᵢ[ℝ] H} {A : ∀ k, E k →ₗ[ℝ] E k} (hA_pos : ∀ k, (A k).IsPositive)
    (hR_norm : Tendsto (fun k =>
      ‖discreteShiftedResolvent (I k) (hA_pos k) - shiftedResolvent Q hClosed‖) atTop (𝓝 0))
    {m : ℕ} (hgap : Q.minMaxEigenvalue m < Q.minMaxEigenvalue (m + 1)) :
    let L := Q.associatedOperator hDense
    Module.finrank ℝ (spectralSubspace L (Q.minMaxEigenvalue m)) = m + 1 ∧
    (∀ᶠ k in atTop,
      discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) ∧
      Module.finrank ℝ (discreteSpectralSubspace (A k) (I k)
        (discreteEigenvalue (hA_pos k) m)) = m + 1) ∧
    Tendsto (fun k => ‖discreteSpectralProjection (A k) (I k)
        (discreteEigenvalue (hA_pos k) m) -
      spectralProjection L (Q.minMaxEigenvalue m)‖) atTop (𝓝 0) := by
  let L := Q.associatedOperator hDense
  let R := shiftedResolvent Q hClosed
  let Rk : ℕ → (H →L[ℝ] H) := fun k => discreteShiftedResolvent (I k) (hA_pos k)
  have hRp := shiftedResolvent_isPositive Q hClosed
  have hRnorm := shiftedResolvent_opNorm_le_one Q hClosed
  set ηm : ℝ := compactMaxMin R m
  set ηm1 : ℝ := compactMaxMin R (m + 1)
  have hηm_nn : 0 ≤ ηm := compactMaxMin_nonneg hRp m
  have hηm1_nn : 0 ≤ ηm1 := compactMaxMin_nonneg hRp (m + 1)
  have hηm_le1 : ηm ≤ 1 := (compactMaxMin_le_opNorm R m).trans hRnorm
  have hη_gap : ηm1 < ηm := by
    have h1 := minMaxEigenvalue_eq_inv_sub_one Q hClosed hDense hR_compact m
    have h2 := minMaxEigenvalue_eq_inv_sub_one Q hClosed hDense hR_compact (m + 1)
    rw [h1, h2] at hgap
    by_contra hle
    push Not at hle
    have hinv : (ENNReal.ofReal ηm1)⁻¹ ≤ (ENNReal.ofReal ηm)⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)
    have hsub : (ENNReal.ofReal ηm1)⁻¹ - 1 ≤ (ENNReal.ofReal ηm)⁻¹ - 1 :=
      tsub_le_tsub_right hinv 1
    exact (not_lt_of_ge hsub) hgap
  have hηm_pos : 0 < ηm := hηm1_nn.trans_lt hη_gap
  set μm : ℝ := ηm⁻¹ - 1
  have hμm_nn : 0 ≤ μm := by
    have : 1 ≤ ηm⁻¹ := (one_le_inv₀ hηm_pos).mpr hηm_le1
    linarith
  have hμm_eq : Q.minMaxEigenvalue m = ENNReal.ofReal μm := by
    rw [minMaxEigenvalue_eq_inv_sub_one Q hClosed hDense hR_compact m,
      ← ENNReal.ofReal_inv_of_pos hηm_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
  have hspec_eq : spectralSubspace L (Q.minMaxEigenvalue m) = weakAbove R ηm := by
    rw [hμm_eq, spectralSubspace_eq_weakAbove Q hClosed hDense hμm_nn]
    have : (1 + μm)⁻¹ = ηm := by dsimp [μm]; simp
    rw [this]
  have hfin_spec : Module.finrank ℝ (weakAbove R ηm) = m + 1 := by
    have hge : m + 1 ≤ Module.finrank ℝ (weakAbove R ηm) :=
      (le_compactMaxMin_iff hR_compact hRp hηm_pos m).mp le_rfl
    have hle : ¬ (m + 2 ≤ Module.finrank ℝ (weakAbove R ηm)) :=
      (le_compactMaxMin_iff hR_compact hRp hηm_pos (m + 1)).not.mp (not_le_of_gt hη_gap)
    omega
  -- Gap buffer `γ = (ηm - ηm1) / 3`, `a = ηm1 + γ`, `b = ηm - γ`
  set γ : ℝ := (ηm - ηm1) / 3
  have hγ : 0 < γ := by dsimp [γ]; linarith
  set a : ℝ := ηm1 + γ
  set b : ℝ := ηm - γ
  have hb_pos : 0 < b := by dsimp [b, γ]; linarith
  have hab : a < b := by dsimp [a, b, γ]; linarith
  have hb_le1 : b ≤ 1 := by dsimp [b]; linarith
  have hR_no_gap : ∀ η : ℝ, HasEigenvalue (R : H →ₗ[ℝ] H) η → η ≤ a ∨ b ≤ η := by
    intro η hη
    by_contra hboth
    push Not at hboth
    obtain ⟨hgt_a, hlt_b⟩ := hboth
    have hη_pos : 0 < η := by linarith
    have : FiniteDimensional ℝ (eigenspace (R : H →ₗ[ℝ] H) η) :=
      R.finite_dimensional_eigenspace hR_compact η hη_pos.ne'
    have hcard := compactMaxMin_ncard_eq_finrank hR_compact hRp hη_pos
    have hpos_dim : 0 < Module.finrank ℝ (eigenspace (R : H →ₗ[ℝ] H) η) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hη))
    have hne : { j : ℕ | compactMaxMin R j = η }.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.ncard_empty] at hcard
      dsimp only [R] at hpos_dim
      omega
    obtain ⟨j, hj⟩ := hne
    change compactMaxMin R j = η at hj
    have h2 : ¬ (j + 1 ≤ Module.finrank ℝ (weakAbove R ηm)) := by
      intro hle_m
      have : ηm ≤ compactMaxMin R j := (le_compactMaxMin_iff hR_compact hRp hηm_pos j).mpr hle_m
      linarith [show b < ηm by dsimp [b]; linarith]
    have hj_ge : m + 1 ≤ j := by omega
    have hmono : compactMaxMin R j ≤ compactMaxMin R (m + 1) := by
      by_contra hlt_m1
      push Not at hlt_m1
      have hdim_j := (le_compactMaxMin_iff hR_compact hRp hη_pos j).mp hj.symm.le
      have hdim_m1 : m + 2 ≤ Module.finrank ℝ (weakAbove R η) := by
        dsimp only [R] at hdim_j ⊢
        omega
      have := (le_compactMaxMin_iff hR_compact hRp hη_pos (m + 1)).mpr hdim_m1
      linarith
    linarith [show ηm1 < a by dsimp [a]; linarith]
  have hweakR_eq : weakAbove R b = weakAbove R ηm := by
    apply le_antisymm
    · refine iSup₂_le fun η hη => ?_
      by_cases hbot : eigenspace (R : H →ₗ[ℝ] H) η = ⊥
      · rw [hbot]; exact bot_le
      · have hη_ge : ηm ≤ η := by
          by_contra hlt
          push Not at hlt
          have hη_pos : 0 < η := hb_pos.trans_le hη
          have : FiniteDimensional ℝ (eigenspace (R : H →ₗ[ℝ] H) η) :=
            R.finite_dimensional_eigenspace hR_compact η hη_pos.ne'
          have hcard := compactMaxMin_ncard_eq_finrank hR_compact hRp hη_pos
          have hpos_dim : 0 < Module.finrank ℝ (eigenspace (R : H →ₗ[ℝ] H) η) :=
            Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
          have hne : { j : ℕ | compactMaxMin R j = η }.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Set.ncard_empty] at hcard
            dsimp only [R] at hpos_dim
            omega
          obtain ⟨j, hj⟩ := hne
          change compactMaxMin R j = η at hj
          have hj_ge : m + 1 ≤ j := by
            by_contra hltj
            push Not at hltj
            have hle_j : j + 1 ≤ Module.finrank ℝ (weakAbove R ηm) := by omega
            have := (le_compactMaxMin_iff hR_compact hRp hηm_pos j).mpr hle_j
            linarith
          have hdim_j := (le_compactMaxMin_iff hR_compact hRp hη_pos j).mp hj.symm.le
          have hdim_m1 : m + 2 ≤ Module.finrank ℝ (weakAbove R η) := by
            dsimp only [R] at hdim_j ⊢
            omega
          have := (le_compactMaxMin_iff hR_compact hRp hη_pos (m + 1)).mpr hdim_m1
          linarith [show ηm1 < b by dsimp [b, γ]; linarith]
        exact le_iSup₂ (f := fun r (_ : ηm ≤ r) => eigenspace (R : H →ₗ[ℝ] H) r) η hη_ge
    · exact iSup₂_le fun η hη =>
        le_iSup₂ (f := fun r (_ : b ≤ r) => eigenspace (R : H →ₗ[ℝ] H) r) η (by dsimp [b]; linarith)
  have hEv_gap : ∀ᶠ k in atTop,
      ‖Rk k - R‖ < γ ∧
      compactMaxMin (Rk k) (m + 1) < a ∧
      b < compactMaxMin (Rk k) m := by
    have h1 : ∀ᶠ k in atTop, ‖Rk k - R‖ < γ := by
      have := hR_norm.eventually (gt_mem_nhds hγ)
      exact this
    filter_upwards [h1] with k hk
    have hdm : |compactMaxMin (Rk k) m - ηm| ≤ ‖Rk k - R‖ :=
      abs_compactMaxMin_sub_le (discreteShiftedResolvent_isPositive (I k) (hA_pos k)) hRp m
    have hdm1 : |compactMaxMin (Rk k) (m + 1) - ηm1| ≤ ‖Rk k - R‖ :=
      abs_compactMaxMin_sub_le (discreteShiftedResolvent_isPositive (I k) (hA_pos k)) hRp (m + 1)
    refine ⟨hk, ?_, ?_⟩
    · dsimp [a]; linarith [(abs_lt.mp (hdm1.trans_lt hk)).2]
    · dsimp [b]; linarith [(abs_lt.mp (hdm.trans_lt hk)).1]
  -- Discrete subspace equals `weakAbove (Rk k) b` and has dimension `m + 1` eventually
  have hEv_disc : ∀ᶠ k in atTop,
      discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) ∧
      discreteSpectralSubspace (A k) (I k) (discreteEigenvalue (hA_pos k) m) = weakAbove (Rk k) b ∧
      Module.finrank ℝ (discreteSpectralSubspace (A k) (I k)
        (discreteEigenvalue (hA_pos k) m)) = m + 1 ∧
      ∀ η : ℝ, HasEigenvalue (Rk k : H →ₗ[ℝ] H) η → η ≤ a ∨ b ≤ η := by
    filter_upwards [hEv_gap] with k ⟨_, hkm1_lt, hkm_gt⟩
    have hRkc := discreteShiftedResolvent_isCompact (I k) (hA_pos k)
    have hRkp := discreteShiftedResolvent_isPositive (I k) (hA_pos k)
    have hRknorm := discreteShiftedResolvent_opNorm_le_one (I k) (hA_pos k)
    set ηkm : ℝ := compactMaxMin (Rk k) m
    set ηkm1 : ℝ := compactMaxMin (Rk k) (m + 1)
    have hηkm_pos : 0 < ηkm := hb_pos.trans hkm_gt
    have hηkm_le1 : ηkm ≤ 1 := (compactMaxMin_le_opNorm (Rk k) m).trans hRknorm
    have hηkm1_nn : 0 ≤ ηkm1 := compactMaxMin_nonneg hRkp (m + 1)
    have hlt_eig : discreteEigenvalue (hA_pos k) m < discreteEigenvalue (hA_pos k) (m + 1) := by
      rw [discreteEigenvalue_eq_inv_sub_one (I k) (hA_pos k) m,
        discreteEigenvalue_eq_inv_sub_one (I k) (hA_pos k) (m + 1)]
      change (ENNReal.ofReal ηkm)⁻¹ - 1 < (ENNReal.ofReal ηkm1)⁻¹ - 1
      have hη_lt : ηkm1 < ηkm := hkm1_lt.trans (hab.trans hkm_gt)
      by_cases h0 : ηkm1 = 0
      · rw [h0, ENNReal.ofReal_zero, ENNReal.inv_zero, ← ENNReal.coe_one, ENNReal.top_sub_coe,
          ← ENNReal.ofReal_inv_of_pos hηkm_pos]
        exact lt_of_le_of_lt tsub_le_self ENNReal.ofReal_lt_top
      · have hpos1 : 0 < ηkm1 := lt_of_le_of_ne hηkm1_nn (Ne.symm h0)
        rw [← ENNReal.ofReal_inv_of_pos hηkm_pos, ← ENNReal.ofReal_inv_of_pos hpos1,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
          ← ENNReal.ofReal_sub _ zero_le_one]
        have h1le_km : 1 ≤ ηkm⁻¹ := (one_le_inv₀ hηkm_pos).mpr hηkm_le1
        have hinv_lt : ηkm⁻¹ < ηkm1⁻¹ := inv_strictAnti₀ hpos1 hη_lt
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    set μkm : ℝ := ηkm⁻¹ - 1
    have hμkm_nn : 0 ≤ μkm := by
      have : 1 ≤ ηkm⁻¹ := (one_le_inv₀ hηkm_pos).mpr hηkm_le1
      linarith
    have hμkm_eq : discreteEigenvalue (hA_pos k) m = ENNReal.ofReal μkm := by
      rw [discreteEigenvalue_eq_inv_sub_one (I k) (hA_pos k) m,
        ← ENNReal.ofReal_inv_of_pos hηkm_pos, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
    have hsub_eq_km : discreteSpectralSubspace (A k) (I k) (discreteEigenvalue (hA_pos k) m) =
        weakAbove (Rk k) ηkm := by
      rw [hμkm_eq, discreteSpectralSubspace_eq_weakAbove (I k) (hA_pos k) hμkm_nn]
      have : (1 + μkm)⁻¹ = ηkm := by dsimp [μkm]; simp
      rw [this]
    have hdim_km : Module.finrank ℝ (weakAbove (Rk k) ηkm) = m + 1 := by
      have hge : m + 1 ≤ Module.finrank ℝ (weakAbove (Rk k) ηkm) :=
        (le_compactMaxMin_iff hRkc hRkp hηkm_pos m).mp le_rfl
      have hle : ¬ (m + 2 ≤ Module.finrank ℝ (weakAbove (Rk k) ηkm)) :=
        (le_compactMaxMin_iff hRkc hRkp hηkm_pos (m + 1)).not.mp
          (not_le_of_gt (hkm1_lt.trans (hab.trans hkm_gt)))
      omega
    have hdim_b : Module.finrank ℝ (weakAbove (Rk k) b) = m + 1 := by
      have hge : m + 1 ≤ Module.finrank ℝ (weakAbove (Rk k) b) :=
        (le_compactMaxMin_iff hRkc hRkp hb_pos m).mp hkm_gt.le
      have hle : ¬ (m + 2 ≤ Module.finrank ℝ (weakAbove (Rk k) b)) :=
        (le_compactMaxMin_iff hRkc hRkp hb_pos (m + 1)).not.mp
          (not_le_of_gt (hkm1_lt.trans hab))
      omega
    have hweak_km_eq_b : weakAbove (Rk k) ηkm = weakAbove (Rk k) b := by
      have : FiniteDimensional ℝ (weakAbove (Rk k) b) :=
        finiteDimensional_weakAbove hRkc hRkp.isSymmetric hb_pos
      have hle : weakAbove (Rk k) ηkm ≤ weakAbove (Rk k) b :=
        iSup₂_le fun η hη =>
          le_iSup₂ (f := fun r (_ : b ≤ r) => eigenspace (Rk k : H →ₗ[ℝ] H) r) η
            (hkm_gt.le.trans hη)
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hRk_no_gap : ∀ η : ℝ, HasEigenvalue (Rk k : H →ₗ[ℝ] H) η → η ≤ a ∨ b ≤ η := by
      intro η hη
      by_contra hboth
      push Not at hboth
      obtain ⟨hgt_a, hlt_b⟩ := hboth
      have hη_pos : 0 < η := by linarith
      have : FiniteDimensional ℝ (eigenspace (Rk k : H →ₗ[ℝ] H) η) :=
        (Rk k).finite_dimensional_eigenspace hRkc η hη_pos.ne'
      have hcard := compactMaxMin_ncard_eq_finrank hRkc hRkp hη_pos
      have hpos_dim : 0 < Module.finrank ℝ (eigenspace (Rk k : H →ₗ[ℝ] H) η) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hη))
      have hne : { j : ℕ | compactMaxMin (Rk k) j = η }.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at hcard
        dsimp only [Rk] at hpos_dim
        omega
      obtain ⟨j, hj⟩ := hne
      change compactMaxMin (Rk k) j = η at hj
      have hj_ge : m + 1 ≤ j := by
        by_contra hltj
        push Not at hltj
        have hle_j : j + 1 ≤ Module.finrank ℝ (weakAbove (Rk k) b) := by omega
        have := (le_compactMaxMin_iff hRkc hRkp hb_pos j).mpr hle_j
        linarith
      have hdim_j := (le_compactMaxMin_iff hRkc hRkp hη_pos j).mp hj.symm.le
      have hdim_m1 : m + 2 ≤ Module.finrank ℝ (weakAbove (Rk k) η) := by
        dsimp only [Rk] at hdim_j ⊢
        omega
      have := (le_compactMaxMin_iff hRkc hRkp hη_pos (m + 1)).mpr hdim_m1
      linarith
    refine ⟨hlt_eig, hsub_eq_km.trans hweak_km_eq_b, ?_, hRk_no_gap⟩
    rw [hsub_eq_km, hdim_km]
  refine ⟨by rw [hspec_eq, hfin_spec], hEv_disc.mono fun k hk => ⟨hk.1, hk.2.2.1⟩, ?_⟩
  -- Polynomial approximation of the cutoff `χ` on `[0, 1]`
  rw [Metric.tendsto_atTop]
  intro ε hε
  let χ : ℝ → ℝ := fun x => min 1 (max 0 ((x - a) / (b - a)))
  have hχ_cont : Continuous χ :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 χ hχ_cont.continuousOn (ε / 3)
    (by positivity)
  have hp0 : ∀ x ∈ Set.Icc (0 : ℝ) a, |p.eval x| ≤ ε / 3 := by
    intro x hx
    have hχ0 : χ x = 0 := by
      dsimp [χ]
      have hdiv : (x - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith)
      rw [max_eq_left hdiv, min_eq_right zero_le_one]
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (hab.le.trans hb_le1)⟩
    have h := hp x hx01
    rw [hχ0, sub_zero] at h
    exact h.le
  have hp1 : ∀ x ∈ Set.Icc b 1, |p.eval x - 1| ≤ ε / 3 := by
    intro x hx
    have hχ1 : χ x = 1 := by
      dsimp [χ]
      have hdiv : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith [hx.1])
      rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le.trans hx.1, hx.2⟩
    have h := hp x hx01
    rw [hχ1] at h
    exact h.le
  -- Show `spectralProjection L (Q.minMaxEigenvalue m) = (weakAbove R b).starProjection`
  have : FiniteDimensional ℝ (weakAbove R b) :=
    finiteDimensional_weakAbove hR_compact hRp.isSymmetric hb_pos
  have hP_cont_eq :
      spectralProjection L (Q.minMaxEigenvalue m) = (weakAbove R b).starProjection := by
    have hcl : (spectralSubspace L (Q.minMaxEigenvalue m)).topologicalClosure = weakAbove R b := by
      rw [hspec_eq, ← hweakR_eq]
      exact (weakAbove R b).topologicalClosure_eq_self
    unfold spectralProjection
    refine ContinuousLinearMap.IsStarProjection.ext ?_ ?_ ?_
    · exact isStarProjection_starProjection
    · exact isStarProjection_starProjection
    · rw [Submodule.range_starProjection, Submodule.range_starProjection, hcl]
  have hP_R_bound :
      ‖Polynomial.aeval R p - spectralProjection L (Q.minMaxEigenvalue m)‖ ≤ ε / 3 := by
    rw [hP_cont_eq]
    exact opNorm_aeval_sub_starProjection_le hR_compact hRp hRnorm hb_pos hab (by positivity)
      hR_no_gap hp0 hp1
  -- Continuity of `T ↦ Polynomial.aeval T p` gives `‖aeval (Rk k) p - aeval R p‖ < ε / 3`
  have hRk_tendsto : Tendsto Rk atTop (𝓝 R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hR_norm
  have haeval_tendsto : Tendsto (fun k => Polynomial.aeval (Rk k) p) atTop
      (𝓝 (Polynomial.aeval R p)) :=
    (Polynomial.continuous_aeval (A := H →L[ℝ] H) p).continuousAt.tendsto.comp hRk_tendsto
  have hEv_poly : ∀ᶠ k in atTop, ‖Polynomial.aeval (Rk k) p - Polynomial.aeval R p‖ < ε / 3 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp haeval_tendsto).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
    exact this
  have hEv_all := hEv_disc.and hEv_poly
  rw [Filter.eventually_atTop] at hEv_all
  obtain ⟨N, hN⟩ := hEv_all
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨_, hsub_k, _, hRk_no_gap⟩, hpoly_k⟩ := hN k hk
  have hRkc := discreteShiftedResolvent_isCompact (I k) (hA_pos k)
  have hRkp := discreteShiftedResolvent_isPositive (I k) (hA_pos k)
  have hRknorm := discreteShiftedResolvent_opNorm_le_one (I k) (hA_pos k)
  have : FiniteDimensional ℝ (weakAbove (Rk k) b) :=
    finiteDimensional_weakAbove hRkc hRkp.isSymmetric hb_pos
  have hP_disc_eq : discreteSpectralProjection (A k) (I k) (discreteEigenvalue (hA_pos k) m) =
      (weakAbove (Rk k) b).starProjection := by
    have : FiniteDimensional ℝ
        (discreteSpectralSubspace (A k) (I k) (discreteEigenvalue (hA_pos k) m)) := by
      rw [hsub_k]; infer_instance
    unfold discreteSpectralProjection
    refine ContinuousLinearMap.IsStarProjection.ext ?_ ?_ ?_
    · exact isStarProjection_starProjection
    · exact isStarProjection_starProjection
    · rw [Submodule.range_starProjection, Submodule.range_starProjection, hsub_k]
  have hP_Rk_bound : ‖Polynomial.aeval (Rk k) p -
      discreteSpectralProjection (A k) (I k) (discreteEigenvalue (hA_pos k) m)‖ ≤ ε / 3 := by
    rw [hP_disc_eq]
    exact opNorm_aeval_sub_starProjection_le hRkc hRkp hRknorm hb_pos hab (by positivity)
      hRk_no_gap hp0 hp1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set Pk := discreteSpectralProjection (A k) (I k) (discreteEigenvalue (hA_pos k) m)
  set P := spectralProjection L (Q.minMaxEigenvalue m)
  calc
    ‖Pk - P‖ = ‖(Pk - Polynomial.aeval (Rk k) p) +
        ((Polynomial.aeval (Rk k) p - Polynomial.aeval R p) +
          (Polynomial.aeval R p - P))‖ := by congr 1; abel
    _ ≤ ‖Pk - Polynomial.aeval (Rk k) p‖ +
        ‖(Polynomial.aeval (Rk k) p - Polynomial.aeval R p) +
          (Polynomial.aeval R p - P)‖ := norm_add_le _ _
    _ ≤ ‖Pk - Polynomial.aeval (Rk k) p‖ +
        (‖Polynomial.aeval (Rk k) p - Polynomial.aeval R p‖ +
          ‖Polynomial.aeval R p - P‖) := add_le_add le_rfl (norm_add_le _ _)
    _ = ‖Polynomial.aeval (Rk k) p - Pk‖ +
        (‖Polynomial.aeval (Rk k) p - Polynomial.aeval R p‖ +
          ‖Polynomial.aeval R p - P‖) := by rw [norm_sub_rev]
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end SpectralConvergenceMain

end LaguerreLaplacian.Framework
