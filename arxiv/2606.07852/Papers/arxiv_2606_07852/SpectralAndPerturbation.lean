module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07852.Channels
public import Papers.arxiv_2606_07852.SDPLPEquivalence
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Two-Level Gram Spectrum, Rank-Deficient Perturbation, and Concrete Witness

Formalization of Sections 3.7 and 3.8 of `arXiv:2606.07852v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with a non-degenerate intended-domain
witness:

1. Section 3.7 (`lem:kappa_config_for_global_usd` and Corollary): nontrivial dual-coset count
   `nontrivialDualCosetCount` (`ξ_V(m)`), closed-form LP/SDP objective `κ_min * dim(C)` for
   two-level Gram spectra, and optimal `CodewordFilteringPOVM` attainment.
2. Section 3.8 (`lem:non-fullrank Gram`): full-rank seed perturbation `perturbedSeed`, Gram matrix
   identity `codewordGram_perturbedSeed`, eigenvalue formula `gramEigenvalue_perturbedSeed`,
   vanishing of `θ` on cosets meeting zero-eigenvalue characters, and limiting convergence
   `tendsto_optimalThetaLP_perturbed` / `tendsto_optimalAffineFilteringSDP_perturbedSeed`.
3. Non-vacuity witness on `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)` with biased product
   seed `witnessSeed` (`κ_1 = 52 / 25`, `κ_{χ ≠ 1} = 16 / 25`, `OPT = 32 / 25`).

Source: `affine_povm_lp.tex`, lines 1320–1902. Errata: None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix

/-! ### Section 3.7: Two-level Gram eigenvalue spectrum -/

section TwoLevelSpectrum

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

private abbrev TwoLevelProperIdx (C : TauCeti.LinearCode (ZMod q) I) :=
  Σ V : {V : Submodule (ZMod q) C // V ∈ properCodeSubspaces C},
    AddChar C ℂ ⧸ charAnnihilator V.1

/-- Number `ξ_V(m)` of nontrivial characters (`χ ≠ 1`) in `dualCosetFinset V m`. -/
def nontrivialDualCosetCount {C : TauCeti.LinearCode (ZMod q) I} (V : Submodule (ZMod q) C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) : ℕ := by
  classical
  exact ((dualCosetFinset V m).erase 1).card

theorem nontrivialDualCosetCount_def {C : TauCeti.LinearCode (ZMod q) I}
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    nontrivialDualCosetCount V m = by
      classical
      exact ((dualCosetFinset V m).erase 1).card := by rfl

theorem nontrivialDualCosetCount_eq_card_sub_one_of_mem {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} {m : AddChar C ℂ ⧸ charAnnihilator V}
    (hm : (1 : AddChar C ℂ) ∈ dualCosetFinset V m) :
    nontrivialDualCosetCount V m = (dualCosetFinset V m).card - 1 := by
  classical
  simpa [nontrivialDualCosetCount_def] using Finset.card_erase_of_mem hm

theorem nontrivialDualCosetCount_eq_card_of_notMem {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} {m : AddChar C ℂ ⧸ charAnnihilator V}
    (hm : (1 : AddChar C ℂ) ∉ dualCosetFinset V m) :
    nontrivialDualCosetCount V m = (dualCosetFinset V m).card := by
  classical
  simp [nontrivialDualCosetCount_def, hm]

theorem one_mem_dualCosetFinset_iff {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} {m : AddChar C ℂ ⧸ charAnnihilator V} :
    (1 : AddChar C ℂ) ∈ dualCosetFinset V m ↔ m = 1 := by
  rw [mem_dualCosetFinset_iff, QuotientGroup.mk_one, eq_comm]

theorem nontrivialDualCosetCount_one {C : TauCeti.LinearCode (ZMod q) I}
    (V : Submodule (ZMod q) C) :
    nontrivialDualCosetCount V 1 = (dualCosetFinset V 1).card - 1 :=
  nontrivialDualCosetCount_eq_card_sub_one_of_mem (one_mem_dualCosetFinset_iff.mpr rfl)

theorem nontrivialDualCosetCount_of_ne_one {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} {m : AddChar C ℂ ⧸ charAnnihilator V} (hm : m ≠ 1) :
    nontrivialDualCosetCount V m = (dualCosetFinset V m).card :=
  nontrivialDualCosetCount_eq_card_of_notMem (mt one_mem_dualCosetFinset_iff.mp hm)

theorem nontrivialDualCosetCount_bot (C : TauCeti.LinearCode (ZMod q) I) :
    nontrivialDualCosetCount (C := C) ⊥ 1 = (codewords C).card - 1 := by
  rw [nontrivialDualCosetCount_one, ← charAnnihilatorFinset_def, charAnnihilatorFinset_bot,
    card_dualChars_eq_card_codewords]

theorem sub_one_le_nontrivialDualCosetCount {C : TauCeti.LinearCode (ZMod q) I}
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) - 1 ≤
      nontrivialDualCosetCount V m := by
  rw [← card_dualCosetFinset V m]
  by_cases hm : m = 1
  · subst hm; rw [nontrivialDualCosetCount_one]
  · rw [nontrivialDualCosetCount_of_ne_one hm]; exact Nat.sub_le _ 1

theorem nontrivialDualCosetCount_pos {C : TauCeti.LinearCode (ZMod q) I}
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    0 < nontrivialDualCosetCount V m := by
  have ha : 1 ≤ Module.finrank (ZMod q) C - Module.finrank (ZMod q) V :=
    Nat.sub_pos_of_lt (finrank_lt_of_mem_properCodeSubspaces hV)
  have hpow : 2 ≤ q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left (Fact.out : q.Prime).two_le 1
      _ ≤ q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) :=
          Nat.pow_le_pow_right (Fact.out : q.Prime).pos ha
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt hpow) (sub_one_le_nontrivialDualCosetCount V m)

/-- Summing the `θ`-LP constraints over nontrivial characters `χ ≠ 1` yields
`∑ V, ∑ m, θ V m * ξ_V(m) ≤ κ_min * (|C| - 1)`. -/
theorem sum_theta_mul_nontrivialDualCosetCount_le {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} {κ_min : ℝ} (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → κ χ = κ_min)
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hθ : IsThetaLPFeasible C κ θ) :
    ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
      θ V m * (nontrivialDualCosetCount V m : ℝ) ≤
      κ_min * (((codewords C).card : ℝ) - 1) := by
  classical
  rw [isThetaLPFeasible_def] at hθ
  have hχ_le : ∀ χ ∈ (dualChars C).erase 1,
      (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        if χ ∈ dualCosetFinset V m then θ V m else 0) ≤ κ_min := fun χ hχ ↦
    (hθ.2 χ (Finset.mem_of_mem_erase hχ)).trans_eq (hκ_nontriv χ (Finset.ne_of_mem_erase hχ))
  have htot := Finset.sum_le_sum hχ_le
  have hswap : (∑ χ ∈ (dualChars C).erase 1, ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        if χ ∈ dualCosetFinset V m then θ V m else 0) =
      ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        θ V m * (nontrivialDualCosetCount V m : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : ((dualChars C).erase 1).filter (· ∈ dualCosetFinset V m) =
        (dualCosetFinset V m).erase 1 := by
      ext χ; simp only [Finset.mem_filter, Finset.mem_erase, mem_dualChars, true_and, and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hrhs : (∑ _χ ∈ (dualChars C).erase 1, κ_min) = κ_min * (((codewords C).card : ℝ) - 1) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_dualChars 1),
      card_dualChars_eq_card_codewords, nsmul_eq_mul, mul_comm]
    have hpos : 1 ≤ (codewords C).card := by
      rw [card_codewords]; exact Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  exact hswap ▸ hrhs ▸ htot

private lemma add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ n ih =>
      calc n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ']

/-- Core integer inequality for `q ≥ 2` and `1 ≤ a ≤ k`:
`q ^ a * a * (q ^ k - 1) ≤ k * q ^ k * (q ^ a - 1)`. -/
theorem pow_mul_mul_sub_one_le_mul_pow_mul_sub_one {q a k : ℕ} (hq : 2 ≤ q) (_ha : 1 ≤ a)
    (hak : a ≤ k) :
    q ^ a * a * (q ^ k - 1) ≤ k * q ^ k * (q ^ a - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
  have hqa : 1 ≤ q ^ a := Nat.one_le_pow a q (by omega)
  have hqd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hqad : 1 ≤ q ^ (a + d) := Nat.one_le_pow (a + d) q (by omega)
  have ha_le : a ≤ q ^ a - 1 := by
    have h1 : a + 1 ≤ 2 ^ a := add_one_le_two_pow a
    have h2 : 2 ^ a ≤ q ^ a := Nat.pow_le_pow_left hq a
    omega
  zify [hqa, hqad]
  have hdiff : ((a : ℤ) + d) * (q : ℤ) ^ (a + d) * ((q : ℤ) ^ a - 1) -
      (q : ℤ) ^ a * (a : ℤ) * ((q : ℤ) ^ (a + d) - 1) =
      (q : ℤ) ^ a * ((d : ℤ) * (q : ℤ) ^ d * ((q : ℤ) ^ a - 1) -
        (a : ℤ) * ((q : ℤ) ^ d - 1)) := by
    rw [pow_add]; ring
  rw [← sub_nonneg, hdiff]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  cases d with
  | zero => simp
  | succ m =>
      have hq_pos : (0 : ℤ) ≤ (q : ℤ) ^ (m + 1) := by positivity
      have hqd1 : (q : ℤ) ^ (m + 1) - 1 ≤ ((m : ℤ) + 1) * (q : ℤ) ^ (m + 1) := by
        have h1 : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
        nlinarith
      have ha_z : (a : ℤ) ≤ (q : ℤ) ^ a - 1 := by exact_mod_cast ha_le
      have hqd_z : (1 : ℤ) ≤ (q : ℤ) ^ (m + 1) := by exact_mod_cast hqd
      have hqa_z : (1 : ℤ) ≤ (q : ℤ) ^ a := by exact_mod_cast hqa
      calc (a : ℤ) * ((q : ℤ) ^ (m + 1) - 1)
          ≤ ((q : ℤ) ^ a - 1) * ((q : ℤ) ^ (m + 1) - 1) :=
            mul_le_mul_of_nonneg_right ha_z (sub_nonneg.mpr hqd_z)
        _ ≤ ((q : ℤ) ^ a - 1) * (((m : ℤ) + 1) * (q : ℤ) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hqd1 (sub_nonneg.mpr hqa_z)
        _ = ((m : ℤ) + 1) * (q : ℤ) ^ (m + 1) * ((q : ℤ) ^ a - 1) := by ring

/-- Dual-coset objective-to-constraint weight bound `Ξ_V(m) ≤ finrank C / (|C| - 1)`. -/
theorem dualCosetWeight_le_finrank_div {C : TauCeti.LinearCode (ZMod q) I}
    (hdim : 0 < Module.finrank (ZMod q) C) {V : Submodule (ZMod q) C}
    (hV : V ∈ properCodeSubspaces C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) *
        canonicalReward C V /
        (((codewords C).card : ℝ) * (nontrivialDualCosetCount V m : ℝ)) ≤
      (Module.finrank (ZMod q) C : ℝ) / (((codewords C).card : ℝ) - 1) := by
  set a := Module.finrank (ZMod q) C - Module.finrank (ZMod q) V
  set k := Module.finrank (ZMod q) C
  have ha : 1 ≤ a := Nat.sub_pos_of_lt (finrank_lt_of_mem_properCodeSubspaces hV)
  have hmul : q ^ a * a * (q ^ k - 1) ≤ k * q ^ k * nontrivialDualCosetCount V m :=
    (pow_mul_mul_sub_one_le_mul_pow_mul_sub_one (Fact.out : q.Prime).two_le ha
      (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ (sub_one_le_nontrivialDualCosetCount V m))
  have hcard : (codewords C).card = q ^ k := card_codewords
  have hqkp : 1 ≤ q ^ k := Nat.one_le_pow k q (Fact.out : q.Prime).pos
  have hreal : ((q ^ a : ℕ) : ℝ) * (a : ℝ) * (((codewords C).card : ℝ) - 1) ≤
      (k : ℝ) * (((codewords C).card : ℝ) * (nontrivialDualCosetCount V m : ℝ)) := by
    have hz : (((q ^ a * a * (q ^ k - 1) : ℕ) : ℝ)) ≤
        ((k * q ^ k * nontrivialDualCosetCount V m : ℕ) : ℝ) := by exact_mod_cast hmul
    have hcp : 1 ≤ (codewords C).card := hcard ▸ hqkp
    rw [← hcard] at hz
    simp only [Nat.cast_mul, Nat.cast_sub hcp, Nat.cast_one] at hz
    nlinarith [hz]
  have hpow_gt : (1 : ℝ) < ((codewords C).card : ℝ) := by
    rw [hcard]
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left (Fact.out : q.Prime).two_le 1
      _ ≤ q ^ k := Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdim)
  have hden1 : (0 : ℝ) < ((codewords C).card : ℝ) * (nontrivialDualCosetCount V m : ℝ) :=
    mul_pos (by linarith) (Nat.cast_pos.mpr (nontrivialDualCosetCount_pos hV m))
  rw [canonicalReward_def, div_le_div_iff₀ hden1 (sub_pos.mpr hpow_gt)]
  exact hreal

omit [Finite I] in
/-- Canonical optimal `θ`-assignment concentrating mass `κ_min` on the zero subspace `V = ⊥`. -/
def twoLevelOptimalTheta (C : TauCeti.LinearCode (ZMod q) I) (κ_min : ℝ)
    (V : Submodule (ZMod q) C) (_m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ := by
  classical
  exact if V = ⊥ then κ_min else 0

omit [Finite I] in
theorem twoLevelOptimalTheta_def (C : TauCeti.LinearCode (ZMod q) I) (κ_min : ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    twoLevelOptimalTheta C κ_min V m = by
      classical
      exact if V = ⊥ then κ_min else 0 := by rfl

omit [Finite I] in
@[simp]
theorem twoLevelOptimalTheta_bot (C : TauCeti.LinearCode (ZMod q) I) (κ_min : ℝ)
    (m : AddChar C ℂ ⧸ charAnnihilator (⊥ : Submodule (ZMod q) C)) :
    twoLevelOptimalTheta C κ_min ⊥ m = κ_min := by
  classical
  simp [twoLevelOptimalTheta_def]

omit [Finite I] in
@[simp]
theorem twoLevelOptimalTheta_of_ne_bot (C : TauCeti.LinearCode (ZMod q) I) (κ_min : ℝ)
    {V : Submodule (ZMod q) C} (hV : V ≠ ⊥) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    twoLevelOptimalTheta C κ_min V m = 0 := by
  classical
  simp [twoLevelOptimalTheta_def, hV]

private lemma properCodeSubspaces_eq_empty_of_finrank_zero {C : TauCeti.LinearCode (ZMod q) I}
    (hdim : ¬ 0 < Module.finrank (ZMod q) C) : properCodeSubspaces C = ∅ := by
  ext V; simp only [Finset.notMem_empty, iff_false, mem_properCodeSubspaces_iff]
  intro hV; have := finrank_lt_of_mem_properCodeSubspaces (mem_properCodeSubspaces_iff.mpr hV)
  omega

private lemma isThetaLPFeasible_twoLevelOptimalTheta {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} {κ_min κ_max : ℝ} (hκ_nonneg : 0 ≤ κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ_one : κ 1 = κ_max) (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → κ χ = κ_min) :
    IsThetaLPFeasible C κ (twoLevelOptimalTheta C κ_min) := by
  classical
  rw [isThetaLPFeasible_def]
  refine ⟨fun V _ m _ ↦ ?_, fun χ _ ↦ ?_⟩
  · by_cases hV : V = ⊥
    · subst hV; simp [hκ_nonneg]
    · simp [hV]
  · have hsum_le : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        if χ ∈ dualCosetFinset V m then twoLevelOptimalTheta C κ_min V m else 0) ≤ κ_min := by
      by_cases hdim : 0 < Module.finrank (ZMod q) C
      · have hbot : (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C :=
          bot_mem_properCodeSubspaces_iff.mpr hdim
        rw [← Finset.add_sum_erase _ _ hbot]
        have hrest : (∑ V ∈ (properCodeSubspaces C).erase ⊥, ∑ m ∈ dualCosets V,
            if χ ∈ dualCosetFinset V m then twoLevelOptimalTheta C κ_min V m else 0) = 0 :=
          Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun m _ ↦ by
            simp [twoLevelOptimalTheta_of_ne_bot C κ_min (Finset.ne_of_mem_erase hV)]
        have hmem : χ ∈ dualCosetFinset (⊥ : Submodule (ZMod q) C) 1 := by
          rw [← charAnnihilatorFinset_def, charAnnihilatorFinset_bot]; exact mem_dualChars χ
        rw [hrest, add_zero, dualCosets_bot, Finset.sum_singleton]; simp [hmem]
      · rw [properCodeSubspaces_eq_empty_of_finrank_zero hdim, Finset.sum_empty]; exact hκ_nonneg
    by_cases hχ1 : χ = 1
    · subst hχ1; exact hsum_le.trans (hκ_one ▸ hκ_le)
    · exact hsum_le.trans (hκ_nontriv χ hχ1).ge

private lemma thetaLPObj_twoLevelOptimalTheta {C : TauCeti.LinearCode (ZMod q) I}
    (hdim : 0 < Module.finrank (ZMod q) C) (κ_min : ℝ) :
    thetaLPObj C (canonicalReward C) (twoLevelOptimalTheta C κ_min) =
      κ_min * (Module.finrank (ZMod q) C : ℝ) := by
  have hbot : (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C :=
    bot_mem_properCodeSubspaces_iff.mpr hdim
  rw [thetaLPObj_def, ← Finset.add_sum_erase _ _ hbot]
  have hrest : (∑ V ∈ (properCodeSubspaces C).erase ⊥, ∑ m ∈ dualCosets V,
      twoLevelOptimalTheta C κ_min V m *
        (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
          ((codewords C).card : ℝ)) * canonicalReward C V) = 0 :=
    Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun m _ ↦ by
      rw [twoLevelOptimalTheta_of_ne_bot C κ_min (Finset.ne_of_mem_erase hV), zero_mul, zero_mul]
  rw [hrest, add_zero, dualCosets_bot, Finset.sum_singleton, twoLevelOptimalTheta_bot,
    finrank_bot, Nat.sub_zero, ← card_codewords, canonicalReward_def, finrank_bot, Nat.sub_zero]
  have hcard_ne : ((codewords C).card : ℝ) ≠ 0 := by
    rw [card_codewords]; exact Nat.cast_ne_zero.mpr (Nat.pow_pos (Fact.out : q.Prime).pos).ne'
  rw [div_self hcard_ne, mul_one]

/-- Lemma `lem:kappa_config_for_global_usd` (`θ`-LP): for any two-level spectrum (`κ 1 = κ_max`
and `κ χ = κ_min` for `χ ≠ 1` with `0 ≤ κ_min ≤ κ_max`), `optimalThetaLP = κ_min * dim(C)`. -/
theorem optimalThetaLP_eq_of_twoLevelSpectrum {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} {κ_min κ_max : ℝ} (hκ_nonneg : 0 ≤ κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ_one : κ 1 = κ_max) (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → κ χ = κ_min) :
    optimalThetaLP C κ (canonicalReward C) = κ_min * (Module.finrank (ZMod q) C : ℝ) := by
  by_cases hdim : 0 < Module.finrank (ZMod q) C
  · have hfeas := isThetaLPFeasible_twoLevelOptimalTheta hκ_nonneg hκ_le hκ_one hκ_nontriv
    have hach := thetaLPObj_twoLevelOptimalTheta hdim κ_min
    have hgreat : IsGreatest (thetaLPObj C (canonicalReward C) '' {θ | IsThetaLPFeasible C κ θ})
        (κ_min * (Module.finrank (ZMod q) C : ℝ)) := by
      refine ⟨⟨twoLevelOptimalTheta C κ_min, hfeas, hach⟩, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ' := (isThetaLPFeasible_def C κ θ).mp hθ
      have hcard_gt : (1 : ℝ) < ((codewords C).card : ℝ) := by
        rw [card_codewords]
        exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) (calc 2 = 2 ^ 1 := by norm_num
          _ ≤ q ^ 1 := Nat.pow_le_pow_left (Fact.out : q.Prime).two_le 1
          _ ≤ q ^ Module.finrank (ZMod q) C :=
              Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdim)
      have hden_pos : (0 : ℝ) < ((codewords C).card : ℝ) - 1 := sub_pos.mpr hcard_gt
      have hterm : ∀ V ∈ properCodeSubspaces C, ∀ m ∈ dualCosets V,
          θ V m * (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
              ((codewords C).card : ℝ)) * canonicalReward C V ≤
            ((Module.finrank (ZMod q) C : ℝ) / (((codewords C).card : ℝ) - 1)) *
              (θ V m * (nontrivialDualCosetCount V m : ℝ)) := fun V hV m hm ↦ by
        have hξ_pos : (0 : ℝ) < (nontrivialDualCosetCount V m : ℝ) :=
          Nat.cast_pos.mpr (nontrivialDualCosetCount_pos hV m)
        have heq1 : θ V m *
              (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
                ((codewords C).card : ℝ)) * canonicalReward C V =
            (θ V m * (nontrivialDualCosetCount V m : ℝ)) *
              (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) *
                canonicalReward C V /
                (((codewords C).card : ℝ) * (nontrivialDualCosetCount V m : ℝ))) := by
          field_simp [hξ_pos.ne']
        rw [heq1, mul_comm ((Module.finrank (ZMod q) C : ℝ) / _)]
        exact mul_le_mul_of_nonneg_left (dualCosetWeight_le_finrank_div hdim hV m)
          (mul_nonneg (hθ'.1 V hV m hm) hξ_pos.le)
      calc thetaLPObj C (canonicalReward C) θ
          ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
              ((Module.finrank (ZMod q) C : ℝ) / (((codewords C).card : ℝ) - 1)) *
                (θ V m * (nontrivialDualCosetCount V m : ℝ)) := by
            rw [thetaLPObj_def]
            exact Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun m hm ↦ hterm V hV m hm
        _ = ((Module.finrank (ZMod q) C : ℝ) / (((codewords C).card : ℝ) - 1)) *
              ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
                θ V m * (nontrivialDualCosetCount V m : ℝ) := by simp_rw [← Finset.mul_sum]
        _ ≤ ((Module.finrank (ZMod q) C : ℝ) / (((codewords C).card : ℝ) - 1)) *
              (κ_min * (((codewords C).card : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_theta_mul_nontrivialDualCosetCount_le hκ_nontriv hθ)
              (by positivity)
        _ = κ_min * (Module.finrank (ZMod q) C : ℝ) := by field_simp [hden_pos.ne']
    rw [optimalThetaLP_def, hgreat.csSup_eq]
  · have hdim0 : Module.finrank (ZMod q) C = 0 := Nat.eq_zero_of_not_pos hdim
    have hemp := properCodeSubspaces_eq_empty_of_finrank_zero hdim
    have hκ0 : ∀ χ : AddChar C ℂ, 0 ≤ κ χ := fun χ ↦ by
      by_cases hχ : χ = 1
      · subst hχ; exact hκ_nonneg.trans (hκ_one ▸ hκ_le)
      · rw [hκ_nontriv χ hχ]; exact hκ_nonneg
    have him : thetaLPObj C (canonicalReward C) '' {θ | IsThetaLPFeasible C κ θ} = {0} := by
      ext y; constructor
      · rintro ⟨θ, _, rfl⟩; simp [thetaLPObj_def, hemp]
      · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨fun _ _ ↦ 0, isThetaLPFeasible_zero C hκ0, by simp [thetaLPObj_def, hemp]⟩
    rw [optimalThetaLP_def, him, csSup_singleton, hdim0, Nat.cast_zero, mul_zero]

omit [Finite I] in
private lemma forall_pos_of_twoLevel {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    {κ_min κ_max : ℝ} (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max) (hκ_one : κ 1 = κ_max)
    (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → κ χ = κ_min) (χ : AddChar C ℂ) : 0 < κ χ := by
  by_cases hχ : χ = 1
  · subst hχ; exact hκ_pos.trans_le (hκ_one ▸ hκ_le)
  · rw [hκ_nontriv χ hχ]; exact hκ_pos

/-- Lemma `lem:kappa_config_for_global_usd` (`β`-LP): closed-form optimal value for positive
two-level spectra. -/
theorem optimalBetaLP_eq_of_twoLevelSpectrum {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} {κ_min κ_max : ℝ} (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ_one : κ 1 = κ_max) (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → κ χ = κ_min) :
    optimalBetaLP C κ (canonicalReward C) = κ_min * (Module.finrank (ZMod q) C : ℝ) := by
  rw [optimalBetaLP_eq_optimalThetaLP (forall_pos_of_twoLevel hκ_pos hκ_le hκ_one hκ_nontriv)]
  exact optimalThetaLP_eq_of_twoLevelSpectrum hκ_pos.le hκ_le hκ_one hκ_nontriv

/-- Lemma `lem:kappa_config_for_global_usd` (SDP): closed-form optimal affine filtering SDP value
for positive two-level Gram eigenvalue spectra. -/
theorem optimalAffineFilteringSDP_eq_of_twoLevelSpectrum {I' : Type*} [Fintype I'] [DecidableEq I']
    {C : TauCeti.LinearCode (ZMod q) I'} {ψ : (I' → ZMod q) → ℂ} {κ_min κ_max : ℝ}
    (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max) (hκ_one : gramEigenvalue C ψ 1 = κ_max)
    (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → gramEigenvalue C ψ χ = κ_min) :
    optimalAffineFilteringSDP C ψ (canonicalReward C) =
      κ_min * (Module.finrank (ZMod q) C : ℝ) := by
  rw [optimalAffineFilteringSDP_eq_optimalThetaLP
    (forall_pos_of_twoLevel hκ_pos hκ_le hκ_one hκ_nontriv)]
  exact optimalThetaLP_eq_of_twoLevelSpectrum hκ_pos.le hκ_le hκ_one hκ_nontriv

/-- Explicit codeword filtering POVM constructed from `twoLevelOptimalTheta` (or `trivialUSDPOVM`
when `Module.finrank (ZMod q) C = 0`). -/
def twoLevelCodewordFilteringPOVM {I' : Type*} [Fintype I'] [DecidableEq I']
    (C : TauCeti.LinearCode (ZMod q) I') (ψ : (I' → ZMod q) → ℂ) (κ_min : ℝ) :
    CodewordFilteringPOVM C :=
  if 0 < Module.finrank (ZMod q) C then
    let P := povmFromBeta C ψ
      (betaOfTheta C (gramEigenvalue C ψ) (twoLevelOptimalTheta C κ_min))
    { «Π» := fun c ↦ P.«Π» ⊥ (Submodule.Quotient.mk c)
      «Π_e» := P.«Π_e» }
  else
    trivialUSDPOVM

private lemma toAffineFilteringPOVM_twoLevelCodewordFilteringPOVM_of_pos {I' : Type*}
    [Fintype I'] [DecidableEq I'] (C : TauCeti.LinearCode (ZMod q) I')
    (ψ : (I' → ZMod q) → ℂ) (κ_min : ℝ) (hdim : 0 < Module.finrank (ZMod q) C) :
    (twoLevelCodewordFilteringPOVM C ψ κ_min).toAffineFilteringPOVM =
      povmFromBeta C ψ (betaOfTheta C (gramEigenvalue C ψ) (twoLevelOptimalTheta C κ_min)) := by
  classical
  ext V s i j
  · by_cases hV : V = ⊥
    · subst hV
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (⊥ : Submodule (ZMod q) C) s
      rw [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_bot_mk»]
      simp [twoLevelCodewordFilteringPOVM, hdim]
    · rw [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_of_ne_bot» _ hV s]
      simp [«povmFromBeta_Π», betaOfTheta_def, twoLevelOptimalTheta_of_ne_bot C κ_min hV]
  · simp [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_e», twoLevelCodewordFilteringPOVM, hdim]

private lemma isFeasibleForSeed_twoLevelCodewordFilteringPOVM {I' : Type*} [Fintype I']
    [DecidableEq I'] {C : TauCeti.LinearCode (ZMod q) I'} [Fintype C]
    {ψ : (I' → ZMod q) → ℂ} {κ_min κ_max : ℝ} (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ_one : gramEigenvalue C ψ 1 = κ_max)
    (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → gramEigenvalue C ψ χ = κ_min) :
    (twoLevelCodewordFilteringPOVM C ψ κ_min).IsFeasibleForSeed ψ := by
  by_cases hdim : 0 < Module.finrank (ZMod q) C
  · have hpos := forall_pos_of_twoLevel hκ_pos hκ_le hκ_one hκ_nontriv
    have hP := isFeasible_povmFromBeta hpos
      ((isBetaLPFeasible_betaOfTheta_iff hpos _).mpr
        (isThetaLPFeasible_twoLevelOptimalTheta hκ_pos.le hκ_le hκ_one hκ_nontriv))
    have hbot : (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C :=
      bot_mem_properCodeSubspaces_iff.mpr hdim
    let P := povmFromBeta C ψ
      (betaOfTheta C (gramEigenvalue C ψ) (twoLevelOptimalTheta C κ_min))
    have hcomp_zero : ∀ V ∈ (properCodeSubspaces C).erase ⊥, ∑ s ∈ syndromeCosets V,
        P.«Π» V s = 0 := fun V hV ↦ Finset.sum_eq_zero fun s _ ↦ by
      simp [P, «povmFromBeta_Π», betaOfTheta_def,
        twoLevelOptimalTheta_of_ne_bot C κ_min (Finset.ne_of_mem_erase hV)]
    have hsum_bot : (∑ c : C, P.«Π» ⊥ (Submodule.Quotient.mk c)) =
        ∑ s ∈ syndromeCosets (⊥ : Submodule (ZMod q) C), P.«Π» ⊥ s := by
      rw [sum_syndromeCosets_eq_univ]
      exact Fintype.sum_bijective
        (fun c : C ↦ (Submodule.Quotient.mk c : C ⧸ (⊥ : Submodule (ZMod q) C)))
        ⟨fun c₁ c₂ h ↦ by
          rwa [Submodule.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at h,
          Submodule.Quotient.mk_surjective _⟩ _ _ fun _ ↦ rfl
    have hcomp : (∑ c : C, P.«Π» ⊥ (Submodule.Quotient.mk c)) + P.«Π_e» = 1 := by
      have hc := hP.complete
      rw [← Finset.add_sum_erase _ _ hbot, Finset.sum_congr rfl hcomp_zero,
        Finset.sum_const_zero, add_zero, ← hsum_bot] at hc
      exact hc
    simp only [twoLevelCodewordFilteringPOVM, hdim, ↓reduceIte]
    refine ⟨fun c c' hne ↦ ?_, hcomp, fun c ↦ hP.posSemidef ⊥ hbot _ (mem_syndromeCosets _),
      hP.posSemidef_erasure⟩
    have hnot : c' ∉ affineCoset (⊥ : Submodule (ZMod q) C) (Submodule.Quotient.mk c) := by
      rw [affineCoset_bot_mk, Finset.mem_singleton]; exact hne.symm
    exact hP.unambiguous ⊥ hbot _ (mem_syndromeCosets _) c' hnot
  · simp only [twoLevelCodewordFilteringPOVM, hdim, ↓reduceIte]
    exact ⟨fun _ _ _ ↦ by simp, by simp, fun _ ↦ by rw [«trivialUSDPOVM_Π»]; exact PosSemidef.zero,
      by rw [«trivialUSDPOVM_Π_e»]; exact PosSemidef.one⟩

private lemma isFeasible_toAffineFilteringPOVM_trivial {I' : Type*} [Fintype I'] [DecidableEq I']
    (C : TauCeti.LinearCode (ZMod q) I') (ψ : (I' → ZMod q) → ℂ) :
    (CodewordFilteringPOVM.toAffineFilteringPOVM
      (trivialUSDPOVM : CodewordFilteringPOVM C)).IsFeasible ψ := by
  have hpi : ∀ V s, (CodewordFilteringPOVM.toAffineFilteringPOVM
      (trivialUSDPOVM : CodewordFilteringPOVM C)).«Π» V s = 0 := fun V s ↦ by
    by_cases hV : V = ⊥
    · subst hV; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ s
      simp [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_bot_mk»]
    · simp [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_of_ne_bot» _ hV s]
  exact ⟨fun V _ s _ _ _ ↦ by simp [hpi],
    by simp [hpi, CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_e»],
    fun V _ s _ ↦ by rw [hpi]; exact PosSemidef.zero,
    by rw [CodewordFilteringPOVM.«toAffineFilteringPOVM_Π_e», «trivialUSDPOVM_Π_e»]
       exact PosSemidef.one⟩

/-- Codeword-filtering optimality Corollary (Section 3.7): for a two-level Gram spectrum, an
optimal affine filtering measurement is realized by a `CodewordFilteringPOVM`, with inconclusive
probability `1 - κ_min` when `0 < finrank (ZMod q) C`. -/
theorem exists_codewordFilteringPOVM_attains_optimalAffineFilteringSDP {I' : Type*} [Fintype I']
    [DecidableEq I'] {C : TauCeti.LinearCode (ZMod q) I'} [Fintype C] {ψ : (I' → ZMod q) → ℂ}
    {κ_min κ_max : ℝ} (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ_one : gramEigenvalue C ψ 1 = κ_max)
    (hκ_nontriv : ∀ χ : AddChar C ℂ, χ ≠ 1 → gramEigenvalue C ψ χ = κ_min) :
    ∃ M : CodewordFilteringPOVM C,
      M.IsFeasibleForSeed ψ ∧
      M.toAffineFilteringPOVM.IsFeasible ψ ∧
      affineFilteringSDPObj C ψ (canonicalReward C) M.toAffineFilteringPOVM =
        optimalAffineFilteringSDP C ψ (canonicalReward C) ∧
      (0 < Module.finrank (ZMod q) C →
        ∀ hψ : ∑ x : I' → ZMod q, ‖ψ x‖ ^ 2 = 1,
          usdInconclusiveProb (codewordPureStateChannel C ψ hψ) M = 1 - κ_min) := by
  let M := twoLevelCodewordFilteringPOVM C ψ κ_min
  have hM_seed : M.IsFeasibleForSeed ψ :=
    isFeasibleForSeed_twoLevelCodewordFilteringPOVM hκ_pos hκ_le hκ_one hκ_nontriv
  have hopt := optimalAffineFilteringSDP_eq_of_twoLevelSpectrum hκ_pos hκ_le hκ_one hκ_nontriv
  have hpos := forall_pos_of_twoLevel hκ_pos hκ_le hκ_one hκ_nontriv
  refine ⟨M, hM_seed, ?_, ?_, ?_⟩
  · by_cases hdim : 0 < Module.finrank (ZMod q) C
    · exact CodewordFilteringPOVM.isFeasible_toAffineFilteringPOVM hM_seed hdim
    · have htriv : M = trivialUSDPOVM := by simp [M, twoLevelCodewordFilteringPOVM, hdim]
      rw [htriv]
      exact isFeasible_toAffineFilteringPOVM_trivial C ψ
  · by_cases hdim : 0 < Module.finrank (ZMod q) C
    · rw [show M = twoLevelCodewordFilteringPOVM C ψ κ_min from rfl,
        toAffineFilteringPOVM_twoLevelCodewordFilteringPOVM_of_pos C ψ κ_min hdim,
        affineFilteringSDPObj_povmFromBeta hpos, betaLPObj_betaOfTheta hpos,
        thetaLPObj_twoLevelOptimalTheta hdim κ_min, hopt]
    · have hdim0 : Module.finrank (ZMod q) C = 0 := Nat.eq_zero_of_not_pos hdim
      simp [affineFilteringSDPObj_def, properCodeSubspaces_eq_empty_of_finrank_zero hdim,
        hopt, hdim0]
  · intro hdim hψ
    have hobj : affineFilteringSDPObj C ψ (canonicalReward C) M.toAffineFilteringPOVM =
        κ_min * (Module.finrank (ZMod q) C : ℝ) := by
      rw [show M = twoLevelCodewordFilteringPOVM C ψ κ_min from rfl,
        toAffineFilteringPOVM_twoLevelCodewordFilteringPOVM_of_pos C ψ κ_min hdim,
        affineFilteringSDPObj_povmFromBeta hpos, betaLPObj_betaOfTheta hpos,
        thetaLPObj_twoLevelOptimalTheta hdim κ_min]
    rw [CodewordFilteringPOVM.affineFilteringSDPObj_toAffineFilteringPOVM M ψ hψ hM_seed hdim]
      at hobj
    have hsub := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hdim.ne') hobj
    linarith

end TwoLevelSpectrum

/-! ### Section 3.8: Full-rank perturbations of rank-deficient Gram matrices -/

section Perturbation

/-- Perturbed seed state `ψ^ε` (`Section 3.8`) yielding full-rank Gram matrix `(G + ε I)/(1 + ε)`
for `ε > 0`. -/
def perturbedSeed {q : ℕ} {I : Type*} [Fintype I] (ψ : (I → ZMod q) → ℂ) (ε : ℝ)
    (x : I → ZMod q) : ℂ :=
  if ψ x ≠ 0 then
    (ψ x / (‖ψ x‖ : ℂ)) *
      (Real.sqrt ((‖ψ x‖ ^ 2 + ε / (q : ℝ) ^ Fintype.card I) / (1 + ε)) : ℂ)
  else
    (Real.sqrt ((ε / (q : ℝ) ^ Fintype.card I) / (1 + ε)) : ℂ)

theorem perturbedSeed_def {q : ℕ} {I : Type*} [Fintype I] (ψ : (I → ZMod q) → ℂ) (ε : ℝ)
    (x : I → ZMod q) :
    perturbedSeed ψ ε x =
      if ψ x ≠ 0 then
        (ψ x / (‖ψ x‖ : ℂ)) *
          (Real.sqrt ((‖ψ x‖ ^ 2 + ε / (q : ℝ) ^ Fintype.card I) / (1 + ε)) : ℂ)
      else
        (Real.sqrt ((ε / (q : ℝ) ^ Fintype.card I) / (1 + ε)) : ℂ) := by rfl

/-- Squared amplitude of the perturbed seed: `‖ψ^ε_x‖^2 = (‖ψ_x‖^2 + ε / q^|I|) / (1 + ε)`. -/
theorem norm_sq_perturbedSeed {q : ℕ} {I : Type*} [Fintype I] (ψ : (I → ZMod q) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (x : I → ZMod q) :
    ‖perturbedSeed ψ ε x‖ ^ 2 = (‖ψ x‖ ^ 2 + ε / (q : ℝ) ^ Fintype.card I) / (1 + ε) := by
  have hden : 0 < 1 + ε := by linarith
  have hnonneg : 0 ≤ (‖ψ x‖ ^ 2 + ε / (q : ℝ) ^ Fintype.card I) / (1 + ε) := by positivity
  rw [perturbedSeed_def]
  split_ifs with hx
  · have hunit : ‖ψ x / (‖ψ x‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hx)]
    rw [norm_mul, hunit, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hnonneg]
  · push Not at hx
    simp [hx, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity :
      0 ≤ (ε / (q : ℝ) ^ Fintype.card I) / (1 + ε))]

/-- Perturbing a normalized seed preserves `ℓ²` normalization. -/
theorem sum_norm_sq_perturbedSeed_eq_one {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    [DecidableEq I] {ψ : (I → ZMod q) → ℂ} (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x : I → ZMod q, ‖perturbedSeed ψ ε x‖ ^ 2 = 1 := by
  simp_rw [norm_sq_perturbedSeed ψ hε, ← Finset.sum_div, Finset.sum_add_distrib, hψ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  have hq : (q : ℝ) ^ Fintype.card I ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hden : 1 + ε ≠ 0 := by linarith
  push_cast
  field_simp [hq, hden]

private lemma sum_rootOfUnity_dotProduct {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    [DecidableEq I] (a : I → ZMod q) :
    ∑ x : I → ZMod q, WeylHeisenberg.rootOfUnity (x ⬝ᵥ a) =
      if a = 0 then (q : ℂ) ^ Fintype.card I else 0 := by
  have hprod : ∀ x : I → ZMod q,
      WeylHeisenberg.rootOfUnity (x ⬝ᵥ a) = ∏ i : I, WeylHeisenberg.rootOfUnity (x i * a i) :=
    fun x ↦ (WeylHeisenberg.rootOfUnity_prod Finset.univ (fun i ↦ x i * a i)).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : I) (y : ZMod q) ↦ WeylHeisenberg.rootOfUnity (y * a i))]
  simp_rw [sum_rootOfUnity_mul]
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨i, hi⟩ : ∃ i : I, a i ≠ 0 := by by_contra! hall; exact ha (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact Gram matrix identity `G_ε = (1 + ε)⁻¹ • (G + ε • 1)` for `0 ≤ ε`. -/
theorem codewordGram_perturbedSeed {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
    (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    codewordGram C (perturbedSeed ψ ε) =
      ((1 + ε : ℂ)⁻¹) • (codewordGram C ψ + (ε : ℂ) • 1) := by
  classical
  ext c c'
  simp only [codewordGram_apply, inner_codewordState_eq_sum, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  simp_rw [← Complex.ofReal_pow, norm_sq_perturbedSeed ψ hε]
  have hsplit :
      (∑ x : I → ZMod q,
        (((‖ψ x‖ ^ 2 + ε / (q : ℝ) ^ Fintype.card I) / (1 + ε) : ℝ) : ℂ) *
          WeylHeisenberg.rootOfUnity (x ⬝ᵥ (c.1 - c'.1))) =
      ((1 + ε : ℂ)⁻¹) *
          (∑ x : I → ZMod q, (‖ψ x‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (x ⬝ᵥ (c.1 - c'.1))) +
        ((1 + ε : ℂ)⁻¹) * (ε : ℂ) * ((q : ℂ) ^ Fintype.card I)⁻¹ *
          ∑ x : I → ZMod q, WeylHeisenberg.rootOfUnity (x ⬝ᵥ (c.1 - c'.1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast; ring
  rw [hsplit, sum_rootOfUnity_dotProduct (c.1 - c'.1)]
  have hiff : c.1 - c'.1 = 0 ↔ c = c' := by rw [sub_eq_zero, SetLike.coe_eq_coe]
  have hq : ((q : ℂ) ^ Fintype.card I) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [hiff]
  split_ifs with h <;> simp [h, mul_assoc, inv_mul_cancel₀ hq]; ring

/-- Exact perturbed Gram eigenvalue formula `κ_χ^ε = (κ_χ + ε) / (1 + ε)` for `0 ≤ ε`. -/
theorem gramEigenvalue_perturbedSeed {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (χ : AddChar C ℂ) :
    gramEigenvalue C (perturbedSeed ψ ε) χ = (gramEigenvalue C ψ χ + ε) / (1 + ε) := by
  classical
  have hsum : (∑ c ∈ codewords C, gramCorr (perturbedSeed ψ ε) c.1 * χ c) =
      (((gramEigenvalue C ψ χ + ε) / (1 + ε) : ℝ) : ℂ) := by
    have hcorr : ∀ c : C, gramCorr (perturbedSeed ψ ε) c.1 =
        ((1 + ε : ℂ)⁻¹) * (gramCorr ψ c.1 + if (0 : C) = c then (ε : ℂ) else 0) := fun c ↦ by
      have hG := congrArg (fun M : Matrix C C ℂ ↦ M 0 c) (codewordGram_perturbedSeed C ψ hε)
      simpa [codewordGram_apply, gramCorr_def, Matrix.one_apply] using hG
    calc (∑ c ∈ codewords C, gramCorr (perturbedSeed ψ ε) c.1 * χ c)
        = ((1 + ε : ℂ)⁻¹) *
            ((∑ c ∈ codewords C, gramCorr ψ c.1 * χ c) +
              ∑ c ∈ codewords C, (if (0 : C) = c then (ε : ℂ) else 0) * χ c) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hcorr c]; ring
      _ = ((1 + ε : ℂ)⁻¹) * ((gramEigenvalue C ψ χ : ℂ) + (ε : ℂ)) := by
          rw [sum_gramCorr_mul_eq_coe_gramEigenvalue]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_codewords, ↓reduceIte,
            AddChar.map_zero_eq_one, mul_one]
      _ = (((gramEigenvalue C ψ χ + ε) / (1 + ε) : ℝ) : ℂ) := by
          push_cast; rw [div_eq_inv_mul]
  rw [gramEigenvalue_def, hsum, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Every perturbed Gram eigenvalue is strictly positive for `0 < ε`. -/
theorem gramEigenvalue_perturbedSeed_pos {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    {ε : ℝ} (hε : 0 < ε) (χ : AddChar C ℂ) :
    0 < gramEigenvalue C (perturbedSeed ψ ε) χ := by
  rw [gramEigenvalue_perturbedSeed C ψ hε.le χ]
  exact div_pos (add_pos_of_nonneg_of_pos (gramEigenvalue_nonneg C ψ χ) hε) (by linarith)

/-- For `0 < ε`, the perturbed Gram matrix `codewordGram C (perturbedSeed ψ ε)` is positive
definite (full rank). -/
theorem posDef_codewordGram_perturbedSeed {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    (codewordGram C (perturbedSeed ψ ε)).PosDef :=
  (posDef_codewordGram_iff_forall_gramEigenvalue_pos C (perturbedSeed ψ ε)).mpr
    (gramEigenvalue_perturbedSeed_pos C ψ hε)

/-- For `0 < ε`, the perturbed SDP value equals both the perturbed primal `θ`-LP and dual LP. -/
theorem optimalAffineFilteringSDP_perturbedSeed_eq {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) {ε : ℝ} (hε : 0 < ε) :
    optimalAffineFilteringSDP C (perturbedSeed ψ ε) R =
        optimalThetaLP C (gramEigenvalue C (perturbedSeed ψ ε)) R ∧
      optimalAffineFilteringSDP C (perturbedSeed ψ ε) R =
        optimalDualLP C (gramEigenvalue C (perturbedSeed ψ ε)) R :=
  ⟨optimalAffineFilteringSDP_eq_optimalThetaLP (gramEigenvalue_perturbedSeed_pos C ψ hε) R,
    optimalAffineFilteringSDP_eq_optimalDualLP (gramEigenvalue_perturbedSeed_pos C ψ hε) R⟩

/-- Any feasible `θ`-LP assignment vanishes on every dual coset containing a character with
`κ χ = 0` (`lem:non-fullrank Gram`). -/
theorem theta_eq_zero_of_mem_dualCosetFinset_of_kappa_eq_zero {q : ℕ} [Fact q.Prime] {I : Type*}
    [Finite I] {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hθ : IsThetaLPFeasible C κ θ) {V : Submodule (ZMod q) C}
    (hV : V ∈ properCodeSubspaces C) {m : AddChar C ℂ ⧸ charAnnihilator V}
    (hm : m ∈ dualCosets V) {χ : AddChar C ℂ} (hχm : χ ∈ dualCosetFinset V m) (hκ0 : κ χ = 0) :
    θ V m = 0 := by
  classical
  rw [isThetaLPFeasible_def] at hθ
  have hterm : ∀ V' ∈ properCodeSubspaces C, ∀ m' ∈ dualCosets V',
      0 ≤ (if χ ∈ dualCosetFinset V' m' then θ V' m' else 0) := fun V' hV' m' hm' ↦ by
    split_ifs <;> [exact hθ.1 V' hV' m' hm'; exact le_rfl]
  have hle1 : θ V m ≤ ∑ m' ∈ dualCosets V,
      if χ ∈ dualCosetFinset V m' then θ V m' else 0 := by
    simpa [hχm] using Finset.single_le_sum (fun m' hm' ↦ hterm V hV m' hm') hm
  have hle2 : (∑ m' ∈ dualCosets V, if χ ∈ dualCosetFinset V m' then θ V m' else 0) ≤
      ∑ V' ∈ properCodeSubspaces C, ∑ m' ∈ dualCosets V',
        if χ ∈ dualCosetFinset V' m' then θ V' m' else 0 :=
    Finset.single_le_sum (fun V' hV' ↦ Finset.sum_nonneg fun m' hm' ↦ hterm V' hV' m' hm') hV
  exact le_antisymm (hle1.trans (hle2.trans ((hθ.2 χ (mem_dualChars χ)).trans_eq hκ0)))
    (hθ.1 V hV m hm)

section LimitingLP

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

private def pertProperDualToTheta (C : TauCeti.LinearCode (ZMod q) I)
    (y : TwoLevelProperIdx C → ℝ) (V : Submodule (ZMod q) C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  if hV : V ∈ properCodeSubspaces C then y ⟨⟨V, hV⟩, m⟩ else 0

private lemma pertProperDualToTheta_pos {C : TauCeti.LinearCode (ZMod q) I}
    (y : TwoLevelProperIdx C → ℝ) {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    pertProperDualToTheta C y V m = y ⟨⟨V, hV⟩, m⟩ := by
  simp [pertProperDualToTheta, hV]

private lemma sum_sigma_twoLevelProper (C : TauCeti.LinearCode (ZMod q) I)
    [∀ V : Submodule (ZMod q) C, Fintype (AddChar C ℂ ⧸ charAnnihilator V)] {β : Type*}
    [AddCommMonoid β] (f : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → β) :
    ∑ p : TwoLevelProperIdx C, f p.1.1 p.2 =
      ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, f V m := by
  rw [Fintype.sum_sigma, Finset.univ_eq_attach, Finset.sum_attach (properCodeSubspaces C)
    (fun V ↦ ∑ m : AddChar C ℂ ⧸ charAnnihilator V, f V m)]
  exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl

private lemma optimalThetaLP_nonneg {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) (R : Submodule (ZMod q) C → ℝ) :
    0 ≤ optimalThetaLP C κ R := by
  rw [optimalThetaLP_def]
  exact le_csSup (bddAbove_image_thetaLPObj C κ R)
    ⟨fun _ _ ↦ 0, isThetaLPFeasible_zero C hκ, by simp [thetaLPObj_def]⟩

private lemma optimalThetaLP_eq_zero_of_forall_kappa_zero {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ0 : ∀ χ : AddChar C ℂ, κ χ = 0) (R : Submodule (ZMod q) C → ℝ) :
    optimalThetaLP C κ R = 0 := by
  have him : thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ} = {0} := by
    ext y; constructor
    · rintro ⟨θ, hθ, rfl⟩
      rw [thetaLPObj_def]
      refine Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨χ, hχ⟩ := dualCosetFinset_nonempty V m
      rw [theta_eq_zero_of_mem_dualCosetFinset_of_kappa_eq_zero hθ hV hm hχ (hκ0 χ), zero_mul,
        zero_mul]
    · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨fun _ _ ↦ 0, isThetaLPFeasible_zero C (fun χ ↦ (hκ0 χ).ge), by simp [thetaLPObj_def]⟩
  rw [optimalThetaLP_def, him, csSup_singleton]

private lemma sum_pertKappa_le_bound {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ χ ∈ dualChars C, (κ χ + ε) / (1 + ε) ≤
      (∑ χ ∈ dualChars C, κ χ) + ((codewords C).card : ℝ) := by
  have hden : (0 : ℝ) < 1 + ε := by linarith
  have hsum_nonneg : 0 ≤ ∑ χ ∈ dualChars C, κ χ := Finset.sum_nonneg fun χ _ ↦ hκ χ
  have hcard_nonneg : (0 : ℝ) ≤ ((codewords C).card : ℝ) := Nat.cast_nonneg _
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    card_dualChars_eq_card_codewords, div_le_iff₀ hden]
  nlinarith

private lemma eventually_forall_finset {α β : Type*} {s : Finset α}
    {P : α → β → Prop} {l : Filter β} (h : ∀ a ∈ s, ∀ᶠ b in l, P a b) :
    ∀ᶠ b in l, ∀ a ∈ s, P a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ ha ↦ absurd ha (Finset.notMem_empty _)
  | @insert a s ha ih =>
      filter_upwards [h a (Finset.mem_insert_self a s),
        ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)] with b h1 h2 x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · exact h2 x hx'

private lemma tendsto_pertRatio {κχ : ℝ} (hκχ : 0 < κχ) {u : ℕ → ℝ}
    (hu0 : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ((κχ + u n) / (1 + u n)) / κχ) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun n ↦ ((κχ + u n) / (1 + u n)) / κχ) Filter.atTop
      (nhds (((κχ + 0) / (1 + 0)) / κχ)) :=
    ((tendsto_const_nhds.add hu0).div (tendsto_const_nhds.add hu0) (by norm_num)).div_const _
  simpa [hκχ.ne'] using hlim

private lemma tendsto_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma eventually_lower_optimalThetaLP_perturbed {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) (R : Submodule (ZMod q) C → ℝ)
    {u : ℕ → ℝ} (hu0 : Filter.Tendsto u Filter.atTop (nhds 0))
    (hu_pos : ∀ᶠ n in Filter.atTop, 0 < u n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, optimalThetaLP C κ R - δ <
      optimalThetaLP C (fun χ ↦ (κ χ + u n) / (1 + u n)) R := by
  classical
  by_cases hpos : ∃ χ : AddChar C ℂ, 0 < κ χ
  · let Splus : Finset (AddChar C ℂ) := (dualChars C).filter (fun χ ↦ 0 < κ χ)
    have hS : Splus.Nonempty :=
      let ⟨χ₀, hχ₀⟩ := hpos; ⟨χ₀, Finset.mem_filter.mpr ⟨mem_dualChars χ₀, hχ₀⟩⟩
    let lam : ℝ → ℝ := fun ε ↦
      min 1 (Splus.inf' hS (fun χ ↦ ((κ χ + ε) / (1 + ε)) / κ χ))
    have hfin_tendsto : Filter.Tendsto
        (fun n ↦ Splus.inf' hS (fun χ ↦ ((κ χ + u n) / (1 + u n)) / κ χ))
        Filter.atTop (nhds 1) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · have hall : ∀ χ ∈ Splus, ∀ᶠ n in Filter.atTop, a < ((κ χ + u n) / (1 + u n)) / κ χ :=
          fun χ hχ ↦ (tendsto_pertRatio (Finset.mem_filter.mp hχ).2 hu0).eventually
            (lt_mem_nhds ha)
        exact (eventually_forall_finset hall).mono fun n hn ↦ (Finset.lt_inf'_iff hS).mpr hn
      · obtain ⟨χ₀, hχ₀⟩ := hS
        exact ((tendsto_pertRatio (Finset.mem_filter.mp hχ₀).2 hu0).eventually
          (gt_mem_nhds hb)).mono fun n hn ↦ lt_of_le_of_lt (Finset.inf'_le _ hχ₀) hn
    have hlam_tendsto : Filter.Tendsto (fun n ↦ lam (u n)) Filter.atTop (nhds 1) := by
      simpa [lam] using (tendsto_const_nhds (x := (1 : ℝ))).min hfin_tendsto
    obtain ⟨θStar, hθStar_feas, hθStar_opt⟩ := exists_optimal_thetaLP hκ R
    have hlow_tendsto : Filter.Tendsto (fun n ↦ lam (u n) * optimalThetaLP C κ R)
        Filter.atTop (nhds (optimalThetaLP C κ R)) := by
      simpa using hlam_tendsto.mul tendsto_const_nhds
    have hev_lt := hlow_tendsto.eventually
      (Ioi_mem_nhds (by linarith : optimalThetaLP C κ R - δ < optimalThetaLP C κ R))
    filter_upwards [hu_pos, hev_lt] with n hn hlt
    have hlam_nonneg : 0 ≤ lam (u n) := le_min zero_le_one <| Finset.le_inf' hS _ fun χ hχ ↦
      div_nonneg (div_nonneg (add_nonneg (hκ χ) hn.le) (by linarith))
        (Finset.mem_filter.mp hχ).2.le
    let θn : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ :=
      fun V m ↦ lam (u n) * θStar V m
    have hθn_feas : IsThetaLPFeasible C (fun χ ↦ (κ χ + u n) / (1 + u n)) θn := by
      have hθStar' := (isThetaLPFeasible_def C κ θStar).mp hθStar_feas
      rw [isThetaLPFeasible_def]
      refine ⟨fun V hV m hm ↦ mul_nonneg hlam_nonneg (hθStar'.1 V hV m hm), fun χ hχ ↦ ?_⟩
      by_cases hχp : 0 < κ χ
      · have hlam_le : lam (u n) ≤ ((κ χ + u n) / (1 + u n)) / κ χ :=
          (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hχ, hχp⟩))
        have hsum_eq : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
            if χ ∈ dualCosetFinset V m then θn V m else 0) =
            lam (u n) * ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
              if χ ∈ dualCosetFinset V m then θStar V m else 0 := by
          simp_rw [θn, ← mul_ite_zero, ← Finset.mul_sum]
        rw [hsum_eq]
        calc lam (u n) * ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
              (if χ ∈ dualCosetFinset V m then θStar V m else 0)
            ≤ lam (u n) * κ χ := mul_le_mul_of_nonneg_left (hθStar'.2 χ hχ) hlam_nonneg
          _ ≤ (((κ χ + u n) / (1 + u n)) / κ χ) * κ χ :=
              mul_le_mul_of_nonneg_right hlam_le hχp.le
          _ = (κ χ + u n) / (1 + u n) := div_mul_cancel₀ _ hχp.ne'
      · have hκ0 : κ χ = 0 := le_antisymm (not_lt.mp hχp) (hκ χ)
        have hzero : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
            if χ ∈ dualCosetFinset V m then θn V m else 0) = 0 :=
          Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun m hm ↦ by
            split_ifs with hmem
            · dsimp only [θn]
              rw [theta_eq_zero_of_mem_dualCosetFinset_of_kappa_eq_zero hθStar_feas hV hm
                hmem hκ0, mul_zero]
            · rfl
        rw [hzero, hκ0, zero_add]
        exact div_nonneg hn.le (by linarith)
    have hobj_eq : thetaLPObj C R θn = lam (u n) * optimalThetaLP C κ R := by
      rw [← hθStar_opt, thetaLPObj_def, thetaLPObj_def]
      simp_rw [θn, mul_assoc, ← Finset.mul_sum]
    have hle_opt : thetaLPObj C R θn ≤ optimalThetaLP C (fun χ ↦ (κ χ + u n) / (1 + u n)) R := by
      rw [optimalThetaLP_def]
      exact le_csSup (bddAbove_image_thetaLPObj C _ R) ⟨θn, hθn_feas, rfl⟩
    linarith
  · push Not at hpos
    have hκ0 : ∀ χ : AddChar C ℂ, κ χ = 0 := fun χ ↦ le_antisymm (hpos χ) (hκ χ)
    rw [optimalThetaLP_eq_zero_of_forall_kappa_zero hκ0 R]
    filter_upwards [hu_pos] with n hn
    have hκn : ∀ χ : AddChar C ℂ, 0 ≤ (κ χ + u n) / (1 + u n) := fun χ ↦
      div_nonneg (add_nonneg (hκ χ) hn.le) (by linarith)
    linarith [optimalThetaLP_nonneg hκn R]

private lemma eventually_upper_optimalThetaLP_perturbed {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) (R : Submodule (ZMod q) C → ℝ)
    {u : ℕ → ℝ} (hu0 : Filter.Tendsto u Filter.atTop (nhds 0))
    (hu_pos : ∀ᶠ n in Filter.atTop, 0 < u n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, optimalThetaLP C (fun χ ↦ (κ χ + u n) / (1 + u n)) R <
      optimalThetaLP C κ R + δ := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  let _ : ∀ V : Submodule (ZMod q) C, Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : ∀ V : Submodule (ZMod q) C, Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Fintype.ofFinite _
  by_contra! hfreq
  have hfreq' : ∃ᶠ n in Filter.atTop,
      0 < u n ∧ optimalThetaLP C κ R + δ ≤ optimalThetaLP C (fun χ ↦ (κ χ + u n) / (1 + u n)) R :=
    (hfreq.and_eventually hu_pos).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq'
  let K : Set (TwoLevelProperIdx C → ℝ) :=
    Set.univ.pi fun _ ↦ Set.Icc 0 ((∑ χ ∈ dualChars C, κ χ) + ((codewords C).card : ℝ))
  have hopt_seq : ∀ k : ℕ, ∃ x : TwoLevelProperIdx C → ℝ, x ∈ K ∧
      IsThetaLPFeasible C (fun χ ↦ (κ χ + u (φ k)) / (1 + u (φ k)))
        (pertProperDualToTheta C x) ∧
      thetaLPObj C R (pertProperDualToTheta C x) =
        optimalThetaLP C (fun χ ↦ (κ χ + u (φ k)) / (1 + u (φ k))) R := by
    intro k
    have hεk : 0 < u (φ k) := (hφ_prop k).1
    have hκk : ∀ χ : AddChar C ℂ, 0 ≤ (κ χ + u (φ k)) / (1 + u (φ k)) := fun χ ↦
      div_nonneg (add_nonneg (hκ χ) hεk.le) (by linarith)
    obtain ⟨θk, hθk_feas, hθk_opt⟩ := exists_optimal_thetaLP hκk R
    let xk : TwoLevelProperIdx C → ℝ := fun p ↦ θk p.1.1 p.2
    have hxk_feas : IsThetaLPFeasible C (fun χ ↦ (κ χ + u (φ k)) / (1 + u (φ k)))
        (pertProperDualToTheta C xk) := by
      have hθk' := (isThetaLPFeasible_def C _ θk).mp hθk_feas
      rw [isThetaLPFeasible_def]
      refine ⟨fun V hV m hm ↦ (pertProperDualToTheta_pos xk hV m).symm ▸ hθk'.1 V hV m hm,
        fun χ hχ ↦ ?_⟩
      refine (Finset.sum_congr rfl fun V hV ↦ Finset.sum_congr rfl fun m _ ↦ ?_).trans_le
        (hθk'.2 χ hχ)
      split_ifs <;> simp [pertProperDualToTheta_pos xk hV m, xk]
    have hxk_K : xk ∈ K := fun p _ ↦ by
      have hxk' := (isThetaLPFeasible_def C _ (pertProperDualToTheta C xk)).mp hxk_feas
      have h0 : 0 ≤ xk p := by
        simpa only [pertProperDualToTheta_pos xk p.1.2] using
          hxk'.1 p.1.1 p.1.2 p.2 (mem_dualCosets p.2)
      have hle_sum : xk p ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          pertProperDualToTheta C xk V m :=
        (pertProperDualToTheta_pos xk p.1.2 p.2).symm.le.trans <|
          (Finset.single_le_sum (fun m hm ↦ hxk'.1 p.1.1 p.1.2 m hm) (mem_dualCosets p.2)).trans
            (Finset.single_le_sum (fun V hV ↦ Finset.sum_nonneg fun m hm ↦ hxk'.1 V hV m hm)
              p.1.2)
      have hsum_ub : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          pertProperDualToTheta C xk V m) ≤ ∑ χ ∈ dualChars C, (κ χ + u (φ k)) / (1 + u (φ k)) := by
        calc ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, pertProperDualToTheta C xk V m
            ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, ∑ χ ∈ dualChars C,
                if χ ∈ dualCosetFinset V m then pertProperDualToTheta C xk V m else 0 :=
              Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun m hm ↦ by
                have hpos_card : (1 : ℝ) ≤ (dualCosetFinset V m).card :=
                  Nat.one_le_cast.mpr (Finset.card_pos.mpr (dualCosetFinset_nonempty V m))
                have hfilt : (∑ χ ∈ dualChars C,
                    if χ ∈ dualCosetFinset V m then pertProperDualToTheta C xk V m else 0) =
                    (dualCosetFinset V m).card * pertProperDualToTheta C xk V m := by
                  rw [← Finset.sum_filter, show (dualChars C).filter (· ∈ dualCosetFinset V m) =
                    dualCosetFinset V m from by ext χ; simp, Finset.sum_const, nsmul_eq_mul]
                rw [hfilt]
                exact (one_mul _).symm.trans_le
                  (mul_le_mul_of_nonneg_right hpos_card (hxk'.1 V hV m hm))
          _ = ∑ χ ∈ dualChars C, ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
                if χ ∈ dualCosetFinset V m then pertProperDualToTheta C xk V m else 0 := by
              simp_rw [Finset.sum_comm (s := dualCosets _)]; exact Finset.sum_comm
          _ ≤ ∑ χ ∈ dualChars C, (κ χ + u (φ k)) / (1 + u (φ k)) :=
              Finset.sum_le_sum fun χ hχ ↦ hxk'.2 χ hχ
      exact ⟨h0, hle_sum.trans (hsum_ub.trans (sum_pertKappa_le_bound hκ hεk.le))⟩
    have hxk_obj : thetaLPObj C R (pertProperDualToTheta C xk) =
        optimalThetaLP C (fun χ ↦ (κ χ + u (φ k)) / (1 + u (φ k))) R := by
      rw [← hθk_opt, thetaLPObj_def, thetaLPObj_def]
      exact Finset.sum_congr rfl fun V hV ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [pertProperDualToTheta_pos xk hV m]
    exact ⟨xk, hxk_K, hxk_feas, hxk_obj⟩
  choose x hx_K hx_feas hx_obj using hopt_seq
  obtain ⟨xbar, hxbar_K, ψsub, hψ_mono, hx_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hx_K
  have hxbar_feas : IsThetaLPFeasible C κ (pertProperDualToTheta C xbar) := by
    rw [isThetaLPFeasible_def]
    refine ⟨fun V hV m _ ↦ (pertProperDualToTheta_pos xbar hV m).symm ▸
      (hxbar_K ⟨⟨V, hV⟩, m⟩ (Set.mem_univ _)).1, fun χ hχ ↦ ?_⟩
    have hu_sub := hu0.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hrhs_tendsto : Filter.Tendsto
        (fun k ↦ (κ χ + u (φ (ψsub k))) / (1 + u (φ (ψsub k)))) Filter.atTop (nhds (κ χ)) := by
      have hl : Filter.Tendsto
          (fun k ↦ (κ χ + u (φ (ψsub k))) / (1 + u (φ (ψsub k)))) Filter.atTop
          (nhds ((κ χ + 0) / (1 + 0))) :=
        (tendsto_const_nhds.add hu_sub).div (tendsto_const_nhds.add hu_sub) (by norm_num)
      simpa using hl
    have heq_f : ∀ y : TwoLevelProperIdx C → ℝ,
        (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          if χ ∈ dualCosetFinset V m then pertProperDualToTheta C y V m else 0) =
        ∑ p : TwoLevelProperIdx C, if χ ∈ dualCosetFinset p.1.1 p.2 then y p else 0 := fun y ↦ by
      rw [← sum_sigma_twoLevelProper C
        (fun V m ↦ if χ ∈ dualCosetFinset V m then pertProperDualToTheta C y V m else 0)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [pertProperDualToTheta_pos y p.1.2 p.2]
    have hlhs_tendsto : Filter.Tendsto
        (fun k ↦ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          if χ ∈ dualCosetFinset V m then pertProperDualToTheta C (x (ψsub k)) V m else 0)
        Filter.atTop
        (nhds (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          if χ ∈ dualCosetFinset V m then pertProperDualToTheta C xbar V m else 0)) := by
      simp_rw [heq_f]
      refine tendsto_finset_sum_fun Finset.univ _ _ fun p _ ↦ ?_
      by_cases hmem : χ ∈ dualCosetFinset p.1.1 p.2
      · simp only [hmem, ↓reduceIte]
        exact tendsto_pi_nhds.mp hx_tendsto p
      · simp only [hmem, ↓reduceIte]
        exact tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hlhs_tendsto hrhs_tendsto fun k ↦
      ((isThetaLPFeasible_def C _ _).mp (hx_feas (ψsub k))).2 χ hχ
  have hobj_tendsto : Filter.Tendsto
      (fun k ↦ optimalThetaLP C (fun χ ↦ (κ χ + u (φ (ψsub k))) / (1 + u (φ (ψsub k)))) R)
      Filter.atTop (nhds (thetaLPObj C R (pertProperDualToTheta C xbar))) := by
    have heq_obj : ∀ y : TwoLevelProperIdx C → ℝ,
        thetaLPObj C R (pertProperDualToTheta C y) =
          ∑ p : TwoLevelProperIdx C, y p *
            (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) p.1.1) : ℕ) : ℝ) /
              ((codewords C).card : ℝ)) * R p.1.1 := fun y ↦ by
      rw [thetaLPObj_def, ← sum_sigma_twoLevelProper C]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [pertProperDualToTheta_pos y p.1.2 p.2]
    simp_rw [← hx_obj, heq_obj]
    exact tendsto_finset_sum_fun Finset.univ _ _ fun p _ ↦
      ((tendsto_pi_nhds.mp hx_tendsto p).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hbar_le : thetaLPObj C R (pertProperDualToTheta C xbar) ≤ optimalThetaLP C κ R := by
    rw [optimalThetaLP_def]
    exact le_csSup (bddAbove_image_thetaLPObj C κ R) ⟨pertProperDualToTheta C xbar, hxbar_feas, rfl⟩
  have hlt_eps : thetaLPObj C R (pertProperDualToTheta C xbar) < optimalThetaLP C κ R + δ := by
    linarith
  obtain ⟨k, hk⟩ := (hobj_tendsto.eventually (Iio_mem_nhds hlt_eps)).exists
  linarith [(hφ_prop (ψsub k)).2]

/-- Lemma `lem:non-fullrank Gram` (`θ`-LP convergence): as `ε → 0⁺`, the optimal value of the
perturbed `θ`-LP converges to `optimalThetaLP C κ R` for any nonnegative spectrum `0 ≤ κ`. -/
theorem tendsto_optimalThetaLP_perturbed {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) (R : Submodule (ZMod q) C → ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ optimalThetaLP C (fun χ ↦ (κ χ + ε) / (1 + ε)) R)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (optimalThetaLP C κ R)) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  rw [tendsto_nhdsWithin_iff] at hu
  obtain ⟨hu0, hu_pos⟩ := hu
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hev : ∀ᶠ n in Filter.atTop,
      dist (optimalThetaLP C (fun χ ↦ (κ χ + u n) / (1 + u n)) R) (optimalThetaLP C κ R) < δ := by
    filter_upwards [eventually_lower_optimalThetaLP_perturbed hκ R hu0 hu_pos hδ,
      eventually_upper_optimalThetaLP_perturbed hκ R hu0 hu_pos hδ] with n hn1 hn2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact Filter.eventually_atTop.mp hev

end LimitingLP

/-- Lemma `lem:non-fullrank Gram` (SDP convergence): as `ε → 0⁺`, the optimal affine filtering
SDP value for the full-rank perturbed seed `perturbedSeed ψ ε` converges to the limiting `θ`-LP
value `optimalThetaLP C (gramEigenvalue C ψ) R`. -/
theorem tendsto_optimalAffineFilteringSDP_perturbedSeed {q : ℕ} [Fact q.Prime] {I : Type*}
    [Fintype I] [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ optimalAffineFilteringSDP C (perturbedSeed ψ ε) R)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (optimalThetaLP C (gramEigenvalue C ψ) R)) := by
  refine (tendsto_optimalThetaLP_perturbed (C := C) (gramEigenvalue_nonneg C ψ) R).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  rw [(optimalAffineFilteringSDP_perturbedSeed_eq C ψ R hε_pos).1]
  congr 1; ext χ; exact (gramEigenvalue_perturbedSeed C ψ hε_pos.le χ).symm

/-- Lemma `lem:non-fullrank Gram` (`β`-LP convergence): as `ε → 0⁺`, the optimal `β`-LP value
for the full-rank perturbed seed `perturbedSeed ψ ε` converges to the limiting `θ`-LP value
`optimalThetaLP C (gramEigenvalue C ψ) R`. -/
theorem tendsto_optimalBetaLP_perturbedSeed {q : ℕ} [Fact q.Prime] {I : Type*}
    [Fintype I] [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ optimalBetaLP C (gramEigenvalue C (perturbedSeed ψ ε)) R)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (optimalThetaLP C (gramEigenvalue C ψ) R)) := by
  refine (tendsto_optimalAffineFilteringSDP_perturbedSeed C ψ R).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact optimalAffineFilteringSDP_eq_optimalBetaLP (gramEigenvalue_perturbedSeed_pos C ψ hε) R

end Perturbation

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete 2-dimensional binary single parity-check code `C ⊂ 𝔽₂³` (`[3, 2, 2]_2` SPC). -/
abbrev witnessCode : TauCeti.LinearCode (ZMod 2) (Fin 3) :=
  TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)

/-- Biased product seed state `ψ(x) = ∏_{i=0}^2 (if x_i = 0 then √(4/5) else √(1/5))` on `𝔽₂³`. -/
def witnessSeed (x : Fin 3 → ZMod 2) : ℂ :=
  ∏ i : Fin 3, if x i = 0 then (Real.sqrt (4 / 5) : ℂ) else (Real.sqrt (1 / 5) : ℂ)

theorem witnessSeed_def (x : Fin 3 → ZMod 2) :
    witnessSeed x =
      ∏ i : Fin 3, if x i = 0 then (Real.sqrt (4 / 5) : ℂ) else (Real.sqrt (1 / 5) : ℂ) := by
  rfl

/-- Dimension of `witnessCode` over `ZMod 2` is `2`. -/
theorem finrank_witnessCode : Module.finrank (ZMod 2) witnessCode = 2 := by
  have hcard1 : Nat.card witnessCode = 2 ^ Module.finrank (ZMod 2) witnessCode :=
    natCard_code_eq_pow_finrank
  have hcard2 : Nat.card witnessCode = 2 ^ 2 := by
    rw [TauCeti.natCard_singleParityCheckCode, Nat.card_zmod, Fintype.card_fin]
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (hcard1.symm.trans hcard2)

/-- A concrete 1-dimensional proper intermediate subspace `⊥ < witnessLine < ⊤` of `witnessCode`. -/
def witnessLine : Submodule (ZMod 2) witnessCode :=
  Submodule.span (ZMod 2)
    {(⟨![1, 1, 0], (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide)⟩ :
      witnessCode)}

theorem witnessLine_proper_nontrivial :
    ⊥ < witnessLine ∧ witnessLine < ⊤ ∧
      (⊥ : Submodule (ZMod 2) witnessCode) ∈ properCodeSubspaces witnessCode ∧
      witnessLine ∈ properCodeSubspaces witnessCode := by
  let w : witnessCode :=
    ⟨![1, 1, 0], (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide)⟩
  have hw0 : w ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun c : witnessCode ↦ c.1 0) h; revert h0; decide
  have hbot : ⊥ < witnessLine := by
    rw [bot_lt_iff_ne_bot]; intro h
    have hmem : w ∈ (⊥ : Submodule (ZMod 2) witnessCode) :=
      h ▸ Submodule.subset_span (Set.mem_singleton w)
    rw [Submodule.mem_bot] at hmem; exact hw0 hmem
  have hdim1 : Module.finrank (ZMod 2) witnessLine = 1 := finrank_span_singleton hw0
  have hlt : witnessLine < ⊤ := by
    rw [lt_top_iff_ne_top]; intro h
    have hdim_top : Module.finrank (ZMod 2) witnessLine = 2 := by
      rw [h, finrank_top, finrank_witnessCode]
    omega
  exact ⟨hbot, hlt, bot_mem_properCodeSubspaces_iff.mpr (by rw [finrank_witnessCode]; norm_num),
    mem_properCodeSubspaces_iff.mpr hlt⟩

private lemma univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

/-- Normalization of `witnessSeed`: `∑ x, ‖witnessSeed x‖^2 = 1`. -/
theorem sum_norm_sq_witnessSeed : ∑ x : Fin 3 → ZMod 2, ‖witnessSeed x‖ ^ 2 = 1 := by
  have hterm : ∀ x : Fin 3 → ZMod 2,
      ‖witnessSeed x‖ ^ 2 = ∏ i : Fin 3, if x i = 0 then (4 / 5 : ℝ) else 1 / 5 := fun x ↦ by
    rw [witnessSeed_def, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;>
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin 3) (b : ZMod 2) ↦ if b = 0 then (4 / 5 : ℝ) else 1 / 5)]
  have hsingle : (∑ b : ZMod 2, if b = 0 then (4 / 5 : ℝ) else 1 / 5) = 1 := by
    rw [univ_zmod_two, Finset.sum_pair (by decide)]; norm_num
  rw [Finset.prod_congr rfl fun _ _ ↦ hsingle]
  simp

private lemma rootOfUnity_zmod_two (b : ZMod 2) :
    WeylHeisenberg.rootOfUnity b = if b = 0 then 1 else -1 := by
  have hsum := sum_rootOfUnity_mul (1 : ZMod 2)
  change (∑ x ∈ (Finset.univ : Finset (ZMod 2)), WeylHeisenberg.rootOfUnity (x * 1)) = _ at hsum
  rw [univ_zmod_two, Finset.sum_pair (by decide)] at hsum
  simp only [zero_mul, one_mul, WeylHeisenberg.rootOfUnity_zero, one_ne_zero, ↓reduceIte] at hsum
  have h1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := eq_neg_of_add_eq_zero_right hsum
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl <;> simp [h1]

/-- Exact codeword correlation of `witnessSeed` on `witnessCode`:
`g(0) = 1` and `g(c) = 9 / 25` for `c ≠ 0`. -/
theorem gramCorr_witnessSeed (c : witnessCode) :
    gramCorr witnessSeed c.1 = if c = 0 then 1 else (9 / 25 : ℂ) := by
  rw [gramCorr_def, inner_codewordState_eq_sum]
  have hprod : ∀ x : Fin 3 → ZMod 2,
      (‖witnessSeed x‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (x ⬝ᵥ (0 - c.1)) =
        ∏ i : Fin 3,
          (if x i = 0 then (4 / 5 : ℂ) else (1 / 5 : ℂ)) *
            WeylHeisenberg.rootOfUnity (x i * (-c.1 i)) := fun x ↦ by
    have hnorm : (‖witnessSeed x‖ ^ 2 : ℂ) =
        ∏ i : Fin 3, if x i = 0 then (4 / 5 : ℂ) else (1 / 5 : ℂ) := by
      rw [witnessSeed_def, norm_prod, Complex.ofReal_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;>
        · rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (by norm_num)]
          norm_num
    have hroot : WeylHeisenberg.rootOfUnity (x ⬝ᵥ (0 - c.1)) =
        ∏ i : Fin 3, WeylHeisenberg.rootOfUnity (x i * (-c.1 i)) := by
      rw [zero_sub, dotProduct_neg]
      simpa [dotProduct, mul_neg] using
        (WeylHeisenberg.rootOfUnity_prod Finset.univ (fun i ↦ x i * (-c.1 i))).symm
    rw [hnorm, hroot, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : ZMod 2) ↦
    (if b = 0 then (4 / 5 : ℂ) else (1 / 5 : ℂ)) * WeylHeisenberg.rootOfUnity (b * (-c.1 i)))]
  have hZ2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hfac : ∀ i : Fin 3,
      (∑ b : ZMod 2,
        (if b = 0 then (4 / 5 : ℂ) else (1 / 5 : ℂ)) *
          WeylHeisenberg.rootOfUnity (b * (-c.1 i))) =
      if c.1 i = 0 then 1 else (3 / 5 : ℂ) := fun i ↦ by
    rw [univ_zmod_two, Finset.sum_pair (by decide)]
    rcases hZ2 (c.1 i) with h0' | h1'
    · simp [h0', rootOfUnity_zmod_two]; norm_num
    · have hneg1 : -(1 : ZMod 2) = 1 := by decide
      simp [h1', hneg1, rootOfUnity_zmod_two]; norm_num
  simp_rw [hfac, Fin.prod_univ_three]
  have hc_mem : c.1 0 + c.1 1 + c.1 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using
      (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin 3)).mp c.2
  rcases hZ2 (c.1 0) with h0 | h0 <;> rcases hZ2 (c.1 1) with h1 | h1 <;>
    rcases hZ2 (c.1 2) with h2 | h2
  · have hc0 : c = 0 := Subtype.ext (funext fun i ↦ by
      match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
    simp [hc0]
  · exfalso; simp [h0, h1, h2] at hc_mem
  · exfalso; simp [h0, h1, h2] at hc_mem
  · have hne : c ≠ 0 := fun hc ↦ by simp [hc] at h1
    simp [hne, h0, h1, h2]; norm_num
  · exfalso; simp [h0, h1, h2] at hc_mem
  · have hne : c ≠ 0 := fun hc ↦ by simp [hc] at h0
    simp [hne, h0, h1, h2]; norm_num
  · have hne : c ≠ 0 := fun hc ↦ by simp [hc] at h0
    simp [hne, h0, h1, h2]; norm_num
  · exfalso; rw [h0, h1, h2] at hc_mem; revert hc_mem; decide

/-- Exact two-level Gram spectrum of `witnessSeed` on `witnessCode`:
`κ_1 = 52 / 25` and `κ_χ = 16 / 25` for all `χ ≠ 1`. -/
theorem gramEigenvalue_witnessSeed (χ : AddChar witnessCode ℂ) :
    gramEigenvalue witnessCode witnessSeed χ = if χ = 1 then (52 / 25 : ℝ) else 16 / 25 := by
  classical
  have hsum : (∑ c ∈ codewords witnessCode, gramCorr witnessSeed c.1 * χ c) =
      ((if χ = 1 then (52 / 25 : ℂ) else 16 / 25 : ℂ)) := by
    have hterm : ∀ c ∈ codewords witnessCode,
        gramCorr witnessSeed c.1 * χ c =
          (if c = 0 then (16 / 25 : ℂ) * χ c else 0) +
            (9 / 25 : ℂ) * ((1 : AddChar witnessCode ℂ)⁻¹ c * χ c) := fun c _ ↦ by
      rw [gramCorr_witnessSeed c]
      simp only [AddChar.inv_apply, one_apply, one_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_codewords (0 : witnessCode)) h),
      AddChar.map_zero_eq_one, mul_one, ← Finset.mul_sum,
      sum_addChar_inv_mul (1 : AddChar witnessCode ℂ) χ]
    have hcard : ((codewords witnessCode).card : ℂ) = 4 := by
      rw [card_codewords, finrank_witnessCode]; norm_num
    rw [hcard]
    by_cases h1 : χ = 1
    · simp [h1]; norm_num
    · have h1' : (1 : AddChar witnessCode ℂ) ≠ χ := Ne.symm h1
      simp [h1, h1']
  rw [gramEigenvalue_def, hsum]
  split_ifs <;> simp

/-- Joint intended-domain non-vacuity witness: `witnessCode` (`dim = 2`, nontrivial 1-D subspace
`witnessLine`) and normalized `witnessSeed` have strictly positive Gram eigenvalues (`PosDef` Gram
matrix) and attain `OPT_SDP = OPT_β = OPT_θ = OPT_dual = 32 / 25` via both an optimal
coset-symmetric `AffineFilteringPOVM` and an optimal `CodewordFilteringPOVM`. -/
theorem witness_nonvacuity_attains_optimalAffineFilteringSDP :
    0 < Module.finrank (ZMod 2) witnessCode ∧
    (∑ x : Fin 3 → ZMod 2, ‖witnessSeed x‖ ^ 2 = 1) ∧
    (∀ χ : AddChar witnessCode ℂ, 0 < gramEigenvalue witnessCode witnessSeed χ) ∧
    (codewordGram witnessCode witnessSeed).PosDef ∧
    optimalAffineFilteringSDP witnessCode witnessSeed (canonicalReward witnessCode) = 32 / 25 ∧
    optimalBetaLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 ∧
    optimalThetaLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 ∧
    optimalDualLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 ∧
    (∃ M : AffineFilteringPOVM (Fin 3) witnessCode,
      M.IsFeasible witnessSeed ∧
      IsCosetSymmetric M ∧
      (∀ V ∈ properCodeSubspaces witnessCode, ∀ s ∈ syndromeCosets V,
        ActsOnSubspace
          ((notCosetCodewordSpan witnessCode witnessSeed V s)ᗮ ⊓
            codewordSpan witnessCode witnessSeed)
          (M.«Π» V s)) ∧
      affineFilteringSDPObj witnessCode witnessSeed (canonicalReward witnessCode) M = 32 / 25) ∧
    (let _ : Fintype witnessCode := Fintype.ofFinite witnessCode
     ∃ Mcw : CodewordFilteringPOVM witnessCode,
      Mcw.IsFeasibleForSeed witnessSeed ∧
      Mcw.toAffineFilteringPOVM.IsFeasible witnessSeed ∧
      affineFilteringSDPObj witnessCode witnessSeed (canonicalReward witnessCode)
        Mcw.toAffineFilteringPOVM = 32 / 25 ∧
      usdInconclusiveProb
        (codewordPureStateChannel witnessCode witnessSeed sum_norm_sq_witnessSeed) Mcw =
        9 / 25) := by
  let _ : Fintype witnessCode := Fintype.ofFinite witnessCode
  have hdim : 0 < Module.finrank (ZMod 2) witnessCode := by rw [finrank_witnessCode]; norm_num
  have hκ_one : gramEigenvalue witnessCode witnessSeed 1 = 52 / 25 := by
    simp [gramEigenvalue_witnessSeed]
  have hκ_nontriv : ∀ χ : AddChar witnessCode ℂ, χ ≠ 1 →
      gramEigenvalue witnessCode witnessSeed χ = 16 / 25 := fun χ hχ ↦ by
    simp [gramEigenvalue_witnessSeed, hχ]
  have hκ_pos : ∀ χ : AddChar witnessCode ℂ, 0 < gramEigenvalue witnessCode witnessSeed χ :=
    fun χ ↦ by rw [gramEigenvalue_witnessSeed]; split_ifs <;> norm_num
  have hposDef : (codewordGram witnessCode witnessSeed).PosDef :=
    (posDef_codewordGram_iff_forall_gramEigenvalue_pos witnessCode witnessSeed).mpr hκ_pos
  have hsdp : optimalAffineFilteringSDP witnessCode witnessSeed (canonicalReward witnessCode) =
      32 / 25 := by
    rw [optimalAffineFilteringSDP_eq_of_twoLevelSpectrum (κ_min := 16 / 25) (κ_max := 52 / 25)
      (by norm_num) (by norm_num) hκ_one hκ_nontriv, finrank_witnessCode]
    norm_num
  have hβ : optimalBetaLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 := by
    rw [← optimalAffineFilteringSDP_eq_optimalBetaLP hκ_pos, hsdp]
  have hθ : optimalThetaLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 := by
    rw [← optimalAffineFilteringSDP_eq_optimalThetaLP hκ_pos, hsdp]
  have hdual : optimalDualLP witnessCode (gramEigenvalue witnessCode witnessSeed)
      (canonicalReward witnessCode) = 32 / 25 := by
    rw [← optimalAffineFilteringSDP_eq_optimalDualLP hκ_pos, hsdp]
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ :=
    exists_optimal_affineFilteringPOVM hκ_pos (canonicalReward witnessCode)
  obtain ⟨Mcw, hMcw1, hMcw2, hMcw3, hMcw4⟩ :=
    exists_codewordFilteringPOVM_attains_optimalAffineFilteringSDP (κ_min := 16 / 25)
      (κ_max := 52 / 25) (by norm_num) (by norm_num) hκ_one hκ_nontriv
  refine ⟨hdim, sum_norm_sq_witnessSeed, hκ_pos, hposDef, hsdp, hβ, hθ, hdual,
    ⟨M, hM1, hM2, hM3, hM4.trans hsdp⟩,
    ⟨Mcw, hMcw1, hMcw2, hMcw3.trans hsdp, ?_⟩⟩
  rw [hMcw4 hdim sum_norm_sq_witnessSeed]
  norm_num

end NonVacuityWitness

end

end Papers.arxiv_2606_07852
