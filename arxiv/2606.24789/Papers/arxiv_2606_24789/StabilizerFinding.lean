module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juul Sanders, Sebastiaan Brand, Arend-Jan
   Quist, Tim Coopmans, "Faster algorithm for achieving minimal-size quantum decision diagrams",
   arXiv:2606.24789, https://arxiv.org/abs/2606.24789. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24789.Zassenhaus

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Stabilizer-Finding Algorithm and REF Preservation (`arXiv:2606.24789`)

This module formalizes Section 3.3 (`sec:stabilizerfindingalgo`, `main.tex` lines 635–744) of
*Faster algorithm for achieving minimal-size quantum decision diagrams* (`arXiv:2606.24789`):
the leaf base case, the $P_1 \in \{I, Z\}$ derivation (`eq:iz-derivation`, `eq:zcase`) reusing
the zero-left rows of the Zassenhaus matrix from Section 3.2, the $P_1 \in \{X, Y\}$ derivation
(`eq:y-derivation`, `eq:y-derivation-two`, `eq:xcase`) yielding at most one extra generator when
$\phi_0 = \phi_1$ and $\alpha \in \{\pm 1, \pm i\}$, the $\alpha = 0$ case, REF preservation
for both $\alpha = 0$ and the single-child `eq:zcase` rows (`main.tex` lines 740–742), and the
$O(n^2)$ / $O(n^3)$ step-count bounds.

## Main definitions

* `Papers.arxiv_2606_24789.zCaseLift`: constructs the $P_1 \in \{I, Z\}$ stabilizer generator
  $\mathrm{diag}(1, \sigma(g, A)\gamma_g) \otimes g$ from Eq. (5) (`eq:zcase`).
* `Papers.arxiv_2606_24789.xCaseGenOption`: constructs the single $P_1 \in \{X, Y\}$ generator
  $\begin{pmatrix}0 & \alpha^* \\ \alpha & 0\end{pmatrix} \otimes A$ from Eq. (8) (`eq:xcase`)
  when $\alpha \in \{\pm 1, \pm i\}$.
* `Papers.arxiv_2606_24789.findStabGensTwoChild`, `Papers.arxiv_2606_24789.findStabGensTwoChildRef`,
  `Papers.arxiv_2606_24789.findStabGensSingleChildRef`,
  `Papers.arxiv_2606_24789.findStabGensSingleChild`: recursive stabilizer-generating-set
  algorithms for two-child and single-child reduced nodes, plus single-row REF insertion
  `Papers.arxiv_2606_24789.insertRefRow`.
* `Papers.arxiv_2606_24789.shiftRevbinCol`: strictly monotone column shift showing REF
  preservation (`main.tex` lines 740–742).

## Main results

* `Papers.arxiv_2606_24789.stateStabilizer_zero_qubits`: leaf node ($n = 0$) stabilizer group
  is trivial (`{1}`).
* `Papers.arxiv_2606_24789.stateStabilizer_zero_high` (`main.tex:663–664`): exact
  generating set $\{Z \otimes I_n\} \cup \{I \otimes s \mid s \in S_0\}$ when $\alpha = 0$, plus
  `zero_high_ref_preserved` (`main.tex:742`).
* `Papers.arxiv_2606_24789.findStabGensTwoChild_correct`,
  `Papers.arxiv_2606_24789.findStabGensTwoChildRef_correct`,
  `Papers.arxiv_2606_24789.findStabGensSingleChildRef_correct`, and
  `Papers.arxiv_2606_24789.findStabGensSingleChild_correct`: soundness, completeness, and REF
  preservation of Section 3.3's stabilizer-finding algorithm, reusing the Zassenhaus matrix for
  distinct children and updating only the single appended `eq:xcase` row in $O(n\lvert S_0\rvert)
  \le O(n^2)$ operations in the single-child case (`main.tex:737–743`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding

namespace Papers.arxiv_2606_24789

/-! ### 1. Base case (`n = 0`, leaf node) and basic helpers -/

private lemma zmod2_cases_sf (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self_sf (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma negOne_mul_negOne {n : ℕ} :
    (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
      zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero,
      PauliOp.phase_one]
    decide
  · simp
  · simp

private lemma negOne_toLin_apply {n : ℕ} (ψ : QubitHilbert (Fin n)) :
    (PauliOp.negOne (ι := Fin n)).toLin ψ = -ψ := by
  have hm : (PauliOp.negOne (ι := Fin n)).toLin = (-1 : ℂ) • LinearMap.id := by
    rw [PauliOp.toLin_def, PauliOp.toMatrix_negOne, ← neg_one_smul ℂ (1 : Matrix _ _ ℂ), map_smul,
      ← PauliOp.toMatrix_one (ι := Fin n), ← PauliOp.toLin_def, PauliOp.toLin_one]
  rw [hm, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul]

/-- **Base case (`main.tex` line 650)**: any nonzero $0$-qubit state (in particular the terminal
leaf node representing scalar $1$) has trivial stabilizer group `{1}`. -/
theorem stateStabilizer_zero_qubits (ψ : QubitHilbert (Fin 0)) (hψ : ψ ≠ 0) :
    stateStabilizer ψ = ⊥ := by
  ext P
  simp only [Subgroup.mem_bot]
  constructor
  · intro hP
    have h0 : P.symplecticVec = 0 := by ext q <;> exact Fin.elim0 q
    exact (stateStabilizerCode ψ hψ).eq_one_of_symplecticVec_eq_zero
      (by rwa [stateStabilizerCode_stabilizer]) h0
  · rintro rfl; exact (stateStabilizer ψ).one_mem

/-! ### 2. Column-shift REF preservation lemmas (`main.tex` lines 740–742) -/

/-- Strictly monotone column map sending `revbinZMod` columns of an $n$-qubit Pauli word to the
corresponding columns of `I ⊗ s` or `Z ⊗ s` on $n + 1$ qubits:
`x`-columns `0, ..., n - 1` stay at `0, ..., n - 1` (skipping `x_1` at column `n`), and
`z`-columns `n, ..., 2n - 1` shift by `+1` to `n + 1, ..., 2n` (leaving `z_1` at `2n + 1`). -/
def shiftRevbinCol (n : ℕ) (c : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if h : c.val < n then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩

theorem shiftRevbinCol_eq (n : ℕ) (c : Fin (2 * n)) :
    shiftRevbinCol n c = if _ : c.val < n then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩ :=
  by rfl

theorem strictMono_shiftRevbinCol (n : ℕ) : StrictMono (shiftRevbinCol n) := by
  intro c₁ c₂ hlt
  change (shiftRevbinCol n c₁).val < (shiftRevbinCol n c₂).val
  unfold shiftRevbinCol
  split_ifs <;> simp_all <;> omega

theorem shiftRevbinCol_lt_last (n : ℕ) (c : Fin (2 * n)) :
    shiftRevbinCol n c < ⟨2 * n + 1, by omega⟩ := by
  change (shiftRevbinCol n c).val < 2 * n + 1
  unfold shiftRevbinCol
  split_ifs <;> simp

private lemma revbinZMod_cons_zero_x {n : ℕ} (z₁ : ZMod 2) (P : PauliWord n)
    (j : Fin (2 * (n + 1))) :
    (PauliWord.cons 0 z₁ P).revbinZMod j =
      if h1 : j.val < n then
        P.revbinZMod ⟨j.val, by omega⟩
      else if h2 : j.val = n then
        0
      else if h3 : j.val < 2 * n + 1 then
        P.revbinZMod ⟨j.val - 1, by omega⟩
      else
        z₁ := by
  rw [PauliWord.revbinZMod_apply]
  split_ifs with hlt h1 h2 h3
  · rw [PauliWord.revbinZMod_apply]
    simp only [h1, ↓reduceDIte]
    have hidx : (⟨n + 1 - 1 - j.val, by omega⟩ : Fin (n + 1)) =
        (⟨n - 1 - j.val, by omega⟩ : Fin n).succ := by apply Fin.ext; dsimp; omega
    rw [hidx, PauliWord.cons_xVec_succ]
  · have hidx : (⟨n + 1 - 1 - j.val, by omega⟩ : Fin (n + 1)) = 0 := by
      apply Fin.ext; dsimp; omega
    rw [hidx, PauliWord.cons_xVec_zero]
  · omega
  · omega
  · omega
  · omega
  · rw [PauliWord.revbinZMod_apply]
    have hge : ¬ (j.val - 1 < n) := by omega
    simp only [hge, ↓reduceDIte]
    have hidx : (⟨2 * (n + 1) - 1 - j.val, by omega⟩ : Fin (n + 1)) =
        (⟨2 * n - 1 - (j.val - 1), by omega⟩ : Fin n).succ := by apply Fin.ext; dsimp; omega
    rw [hidx, PauliWord.cons_zVec_succ]
  · have hidx : (⟨2 * (n + 1) - 1 - j.val, by omega⟩ : Fin (n + 1)) = 0 := by
      apply Fin.ext; dsimp; omega
    rw [hidx, PauliWord.cons_zVec_zero]

/-- Prefixing `I` or `Z` (`x₁ = 0`) onto `P` shifts its leading column from `c` to
`shiftRevbinCol n c` (`main.tex` lines 740 and 742). -/
theorem isLeadingCol_cons_zero_x {n : ℕ} (z₁ : ZMod 2) {P : PauliOp (Fin n)} {c : Fin (2 * n)}
    (hlead : IsLeadingCol (PauliWord.ofPauliOp P).revbinZMod c) :
    IsLeadingCol (PauliWord.ofPauliOp (consPauliOp 0 z₁ P)).revbinZMod (shiftRevbinCol n c) := by
  rw [ofPauliOp_consPauliOp, isLeadingCol_iff]
  rw [isLeadingCol_iff] at hlead
  constructor
  · rw [revbinZMod_cons_zero_x]
    unfold shiftRevbinCol
    by_cases hc : c.val < n
    · simp only [hc, ↓reduceDIte]
      exact hlead.1
    · simp only [hc, ↓reduceDIte]
      have h1 : ¬ (c.val + 1 < n) := by omega
      have h2 : ¬ (c.val + 1 = n) := by omega
      have h3 : c.val + 1 < 2 * n + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have heq : (⟨c.val + 1 - 1, by omega⟩ : Fin (2 * n)) = c := Fin.ext (by simp)
      rw [heq]; exact hlead.1
  · intro j hj
    rw [revbinZMod_cons_zero_x]
    change j.val < (shiftRevbinCol n c).val at hj
    unfold shiftRevbinCol at hj
    split_ifs with h1 h2 h3
    · apply hlead.2 ⟨j.val, by omega⟩
      change j.val < c.val
      split_ifs at hj <;> (dsimp at hj; omega)
    · rfl
    · apply hlead.2 ⟨j.val - 1, by omega⟩
      change j.val - 1 < c.val
      split_ifs at hj <;> (dsimp at hj; omega)
    · exfalso; split_ifs at hj <;> (dsimp at hj; omega)

/-- `Z ⊗ I_n` has leading column `2 * n + 1` (the very last column, `main.tex` line 742). -/
theorem isLeadingCol_Z_tensor_I (n : ℕ) :
    IsLeadingCol (PauliWord.ofPauliOp (consPauliOp 0 1 (1 : PauliOp (Fin n)))).revbinZMod
      ⟨2 * n + 1, by omega⟩ := by
  rw [ofPauliOp_consPauliOp, PauliWord.ofPauliOp_one, isLeadingCol_iff]
  constructor
  · rw [revbinZMod_cons_zero_x]
    have h1 : ¬ (2 * n + 1 < n) := by omega
    have h2 : ¬ (2 * n + 1 = n) := by omega
    simp [h1, h2]
  · intro j hj
    rw [revbinZMod_cons_zero_x]
    change j.val < 2 * n + 1 at hj
    split_ifs <;> simp [PauliWord.revbinZMod_zero]

/-! ### 3. Case 1 ($P_1 \in \{I, Z\}$) and Case 2 ($P_1 \in \{X, Y\}$) characterizations -/

/-- **Eq. (4) (`eq:iz-derivation`, `main.tex` lines 657–662)**:
`P₁ ⊗ P' ∈ Stab(|0⟩⊗|φ₀⟩ + |1⟩⊗α A|φ₁⟩)` for `P₁ = diag(1, (-1)^{z₁})` iff
`P' |φ₀⟩ = |φ₀⟩` and `P' (α A |φ₁⟩) = (-1)^{z₁} (α A |φ₁⟩)`. -/
theorem mem_stateStabilizer_IZ_iff {n : ℕ} (φ₀ φ₁ : QubitHilbert (Fin n)) (α : ℂ)
    (A : PauliWord n) (z₁ : ZMod 2) (P' : PauliOp (Fin n)) :
    consPauliOp 0 z₁ P' ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)) ↔
      P' ∈ stateStabilizer φ₀ ∧
        P'.toLin ((⟨α, A⟩ : PauliLim n).toLin φ₁) =
          (if z₁ = 0 then (1 : ℂ) else -1) • ((⟨α, A⟩ : PauliLim n).toLin φ₁) := by
  rw [mem_stateStabilizer_iff, mem_stateStabilizer_iff]
  rcases zmod2_cases_sf z₁ with rfl | rfl
  · rw [consPauliOp_I_toLin_shannon]
    constructor
    · intro h; rcases shannonVec_inj h with ⟨h0, h1⟩; exact ⟨h0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩; rw [h0]; simpa using congrArg (shannonVec φ₀) h1
  · rw [consPauliOp_Z_toLin_shannon]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, neg_one_smul]
    constructor
    · intro h
      rcases shannonVec_inj h with ⟨h0, h1⟩
      exact ⟨h0, neg_eq_iff_eq_neg.mp h1⟩
    · rintro ⟨h0, h1⟩
      rw [h0, h1, neg_neg]

/-- **Eq. (6) (`eq:y-derivation`, `main.tex` lines 696–702)**:
`P₁ ⊗ P' ∈ Stab(|0⟩⊗|φ₀⟩ + |1⟩⊗α A|φ₁⟩)` for `P₁ ∈ {X, Y}` (`y = 1` if `z₁ = 0`, `y = i` if
`z₁ = 1`) iff `y* α P' A |φ₁⟩ = |φ₀⟩` and `y P' |φ₀⟩ = α A |φ₁⟩`. -/
theorem mem_stateStabilizer_XY_iff {n : ℕ} (φ₀ φ₁ : QubitHilbert (Fin n)) (α : ℂ)
    (A : PauliWord n) (z₁ : ZMod 2) (P' : PauliOp (Fin n)) :
    consPauliOp 1 z₁ P' ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)) ↔
      (if z₁ = 0 then (1 : ℂ) else -Complex.I) • P'.toLin ((⟨α, A⟩ : PauliLim n).toLin φ₁) = φ₀ ∧
      (if z₁ = 0 then (1 : ℂ) else Complex.I) • P'.toLin φ₀ = (⟨α, A⟩ : PauliLim n).toLin φ₁ := by
  rw [mem_stateStabilizer_iff]
  rcases zmod2_cases_sf z₁ with rfl | rfl
  · rw [consPauliOp_X_toLin_shannon]
    constructor
    · intro h; rcases shannonVec_inj h with ⟨h0, h1⟩; exact ⟨by simpa using h0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩; simp only [↓reduceIte, one_smul] at h0 h1; rw [h0, h1]
  · rw [consPauliOp_Y_toLin_shannon]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    constructor
    · intro h; exact shannonVec_inj h
    · rintro ⟨h0, h1⟩; rw [h0, h1]

/-! ### 4. Zero high-edge case ($\alpha = 0$, `main.tex` lines 663–664, 703, 742) -/

/-- **Zero high-edge stabilizer characterization (`main.tex` lines 663–664 & 703)**:
When $\alpha = 0$ and $\lvert\phi_0\rangle \neq 0$, no $P_1 \in \{X, Y\}$ stabilizer exists, and
$\{Z \otimes I_n\} \cup \{I \otimes s \mid s \in S_0\}$ generates
$\mathrm{Stab}(\lvert 0\rangle \otimes \lvert\phi_0\rangle)$. -/
theorem stateStabilizer_zero_high {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)} (hφ₀ : φ₀ ≠ 0)
    (A : PauliWord n) {S₀ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {s | s ∈ S₀} = stateStabilizer φ₀) :
    Subgroup.closure
      ({consPauliOp 0 1 (1 : PauliOp (Fin n))} ∪ {P | ∃ s ∈ S₀, P = consPauliOp 0 0 s}) =
      stateStabilizer (shannonVec φ₀ ((⟨0, A⟩ : PauliLim n).toLin φ₁)) := by
  have hzero_act : (⟨(0 : ℂ), A⟩ : PauliLim n).toLin φ₁ = 0 := by
    rw [PauliLim.toLin_eq_smul]; simp
  ext P
  constructor
  · intro hP
    refine Subgroup.closure_induction (p := fun Q _ ↦ Q ∈
      stateStabilizer (shannonVec φ₀ ((⟨0, A⟩ : PauliLim n).toLin φ₁))) ?_ ?_ ?_ ?_ hP
    · intro Q hQ
      rcases hQ with rfl | ⟨s, hs, rfl⟩
      · rw [mem_stateStabilizer_IZ_iff, hzero_act]
        exact ⟨(stateStabilizer φ₀).one_mem, by simp⟩
      · rw [mem_stateStabilizer_IZ_iff, hzero_act]
        exact ⟨hgen₀ ▸ Subgroup.subset_closure hs, by simp⟩
    · exact (stateStabilizer _).one_mem
    · intro _ _ _ _ h1 h2; exact (stateStabilizer _).mul_mem h1 h2
    · intro _ _ h1; exact (stateStabilizer _).inv_mem h1
  · intro hP
    rw [pauliOp_eq_cons P] at hP ⊢
    set P' : PauliOp (Fin n) :=
      ⟨P.phase - ((P.xVec 0 * P.zVec 0).val : ZMod 4), Fin.tail P.xVec, Fin.tail P.zVec⟩
    rcases zmod2_cases_sf (P.xVec 0) with hx | hx
    · rw [hx] at hP ⊢
      have hP'_mem : P' ∈ stateStabilizer φ₀ :=
        ((mem_stateStabilizer_IZ_iff φ₀ φ₁ 0 A _ P').mp hP).1
      have hI_mem : consPauliOp 0 0 P' ∈
          Subgroup.closure ({consPauliOp 0 1 (1 : PauliOp (Fin n))} ∪
            {Q | ∃ s ∈ S₀, Q = consPauliOp 0 0 s}) := by
        rw [← hgen₀] at hP'_mem
        refine Subgroup.closure_induction (p := fun s _ ↦ consPauliOp 0 0 s ∈
          Subgroup.closure ({consPauliOp 0 1 (1 : PauliOp (Fin n))} ∪
            {Q | ∃ s ∈ S₀, Q = consPauliOp 0 0 s})) ?_ ?_ ?_ ?_ hP'_mem
        · intro s hs; exact Subgroup.subset_closure (Or.inr ⟨s, hs, rfl⟩)
        · have h1 : consPauliOp 0 0 (1 : PauliOp (Fin n)) = 1 := by
            ext q
            · simp
            · refine Fin.cases ?_ ?_ q <;> simp
            · refine Fin.cases ?_ ?_ q <;> simp
          rw [h1]; exact Subgroup.one_mem _
        · intro s₁ s₂ _ _ ih₁ ih₂
          have hmul : consPauliOp 0 0 (s₁ * s₂) = consPauliOp 0 0 s₁ * consPauliOp 0 0 s₂ := by
            ext q
            · simp [Fin.sum_univ_succ]
            · refine Fin.cases ?_ ?_ q <;> simp
            · refine Fin.cases ?_ ?_ q <;> simp
          rw [hmul]; exact Subgroup.mul_mem _ ih₁ ih₂
        · intro s _ ih
          have hinv : consPauliOp 0 0 s⁻¹ = (consPauliOp 0 0 s)⁻¹ := by
            ext q
            · simp [Fin.sum_univ_succ]
            · refine Fin.cases ?_ ?_ q <;> simp
            · refine Fin.cases ?_ ?_ q <;> simp
          rw [hinv]; exact Subgroup.inv_mem _ ih
      rcases zmod2_cases_sf (P.zVec 0) with hz | hz
      · rwa [hz]
      · rw [hz]
        have hfact : consPauliOp 0 1 P' =
            consPauliOp 0 1 (1 : PauliOp (Fin n)) * consPauliOp 0 0 P' := by
          ext q
          · simp [Fin.sum_univ_succ]
          · refine Fin.cases ?_ ?_ q <;> simp
          · refine Fin.cases ?_ ?_ q <;> simp
        rw [hfact]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl)) hI_mem
    · exfalso
      rw [hx] at hP
      have hxy := (mem_stateStabilizer_XY_iff φ₀ φ₁ 0 A _ P').mp hP |>.1
      rw [hzero_act, map_zero, smul_zero] at hxy
      exact hφ₀ hxy.symm

/-- **REF preservation when $\alpha = 0$ (`main.tex` line 742)**:
Appending `(2n + 1, Z ⊗ I_n)` to `(shiftRevbinCol n c, I ⊗ s)` preserves strict REF order. -/
theorem zero_high_ref_preserved {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (hstrict : (S₀.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) :
    let out := (S₀.map fun p ↦ (shiftRevbinCol n p.1, consPauliOp 0 0 p.2)) ++
      [(⟨2 * n + 1, by omega⟩, consPauliOp 0 1 (1 : PauliOp (Fin n)))]
    (out.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ out, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 := by
  dsimp only
  constructor
  · rw [List.map_append, List.map_map, List.map_singleton, List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · have hmap : List.map (Prod.fst ∘ fun p : Fin (2 * n) × PauliOp (Fin n) ↦
          (shiftRevbinCol n p.1, consPauliOp 0 0 p.2)) S₀ =
          (S₀.map Prod.fst).map (shiftRevbinCol n) := by
        simp [List.map_map]
      rw [hmap]
      exact List.Pairwise.map (shiftRevbinCol n)
        (fun _ _ h ↦ strictMono_shiftRevbinCol n h) hstrict
    · intro c hc c' hc'
      rw [List.mem_singleton] at hc'; subst hc'
      rcases List.mem_map.mp hc with ⟨q, _, rfl⟩
      exact shiftRevbinCol_lt_last n q.1
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_map.mp h with ⟨q, hq, rfl⟩
      exact isLeadingCol_cons_zero_x 0 (hlead q hq)
    · rw [List.mem_singleton] at h; subst h
      exact isLeadingCol_Z_tensor_I n

/-! ### 5. Nonzero $\alpha$: `eq:zcase` lift and `eq:xcase` generator -/

/-- Lift a stabilizer `g ∈ Stab(φ₀)` with `γ : Bool` (`false` = `+1`, `true` = `-1`, indicating
`g |φ₁⟩ = (-1)^γ |φ₁⟩`) to its `P₁ ∈ {I, Z}` parent stabilizer (`eq:zcase`, `main.tex:668–671`):
`diag(1, σ(g, A) · γ_g) ⊗ g`. -/
def zCaseLift {n : ℕ} (A : PauliWord n) (g : PauliOp (Fin n)) (γ : Bool) :
    PauliOp (Fin (n + 1)) :=
  consPauliOp 0 (if xor (commBit g A.toPauliOp) γ then 1 else 0) g

theorem zCaseLift_eq {n : ℕ} (A : PauliWord n) (g : PauliOp (Fin n)) (γ : Bool) :
    zCaseLift A g γ = consPauliOp 0 (if xor (commBit g A.toPauliOp) γ then 1 else 0) g := by rfl

private lemma zCaseLift_mem {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)} (α : ℂ) (A : PauliWord n)
    {g : PauliOp (Fin n)} {γ : Bool}
    (hg₀ : g ∈ stateStabilizer φ₀)
    (hg₁ : (if γ then PauliOp.negOne else 1) * g ∈ stateStabilizer φ₁) :
    zCaseLift A g γ ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)) := by
  rw [zCaseLift, mem_stateStabilizer_IZ_iff]
  refine ⟨hg₀, ?_⟩
  rw [PauliLim.toLin_eq_smul, LinearMap.smul_apply, map_smul, smul_comm]
  congr 1
  dsimp only
  rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, toLin_mul_commSign g A.toPauliOp,
    LinearMap.smul_apply, PauliOp.toLin_mul, LinearMap.comp_apply]
  have hg₁_act : g.toLin φ₁ = (if γ then (-1 : ℂ) else 1) • φ₁ := by
    have hfix : ((if γ then PauliOp.negOne else 1) * g).toLin φ₁ = φ₁ :=
      mem_stateStabilizer_iff.mp hg₁
    cases γ
    · simpa using hfix
    · simp only [↓reduceIte, PauliOp.toLin_mul, LinearMap.comp_apply, negOne_toLin_apply] at hfix
      simpa using neg_eq_iff_eq_neg.mp hfix
  rw [hg₁_act, map_smul, smul_smul]
  congr 1
  rw [commSign_eq_ite, commBit_eq_decide]
  by_cases hcomm : PauliOp.symplecticInner g.symplecticVec A.toPauliOp.symplecticVec = 0
  · cases γ <;> simp [hcomm]
  · cases γ <;> simp [hcomm]

private lemma zCaseLift_mul {n : ℕ} (A : PauliWord n) (g₁ g₂ : PauliOp (Fin n)) (γ₁ γ₂ : Bool) :
    zCaseLift A (g₁ * g₂) (xor γ₁ γ₂) = zCaseLift A g₁ γ₁ * zCaseLift A g₂ γ₂ := by
  have hcb : commBit (g₁ * g₂) A.toPauliOp =
      xor (commBit g₁ A.toPauliOp) (commBit g₂ A.toPauliOp) :=
    commBit_mul_left g₁ g₂ A.toPauliOp
  have hzadd : (if xor (commBit (g₁ * g₂) A.toPauliOp) (xor γ₁ γ₂) then (1 : ZMod 2) else 0) =
      (if xor (commBit g₁ A.toPauliOp) γ₁ then 1 else 0) +
        (if xor (commBit g₂ A.toPauliOp) γ₂ then 1 else 0) := by
    rw [hcb]
    cases commBit g₁ A.toPauliOp <;> cases commBit g₂ A.toPauliOp <;> cases γ₁ <;> cases γ₂ <;>
      decide
  unfold zCaseLift
  ext q
  · simp [Fin.sum_univ_succ]
  · refine Fin.cases ?_ ?_ q <;> simp
  · refine Fin.cases ?_ ?_ q
    · simpa using hzadd
    · intro i; simp

/-- Every `P ∈ stateStabilizer φ` with `P.xVec 0 = 0` (and `α ≠ 0`) equals `zCaseLift A g γ` for
some `g ∈ Stab(φ₀)` and `γ : Bool` with `(-1)^γ g ∈ Stab(φ₁)`. -/
theorem eq_zCaseLift_of_xVec_zero {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)} {α : ℂ} (hα : α ≠ 0)
    (A : PauliWord n) {P : PauliOp (Fin (n + 1))}
    (hP : P ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)))
    (hx0 : P.xVec 0 = 0) :
    ∃ (g : PauliOp (Fin n)) (γ : Bool),
      g ∈ stateStabilizer φ₀ ∧
      (if γ then PauliOp.negOne else 1) * g ∈ stateStabilizer φ₁ ∧
      P = zCaseLift A g γ := by
  have hcons := pauliOp_eq_cons P
  rw [hx0] at hcons
  set g : PauliOp (Fin n) :=
    ⟨P.phase - ((0 * P.zVec 0).val : ZMod 4), Fin.tail P.xVec, Fin.tail P.zVec⟩
  rw [hcons] at hP
  obtain ⟨hg₀, hact⟩ := (mem_stateStabilizer_IZ_iff φ₀ φ₁ α A (P.zVec 0) g).mp hP
  rw [PauliLim.toLin_eq_smul, LinearMap.smul_apply, map_smul, smul_comm] at hact
  have hact' : g.toLin (A.toPauliOp.toLin φ₁) =
      (if P.zVec 0 = 0 then (1 : ℂ) else -1) • A.toPauliOp.toLin φ₁ :=
    smul_right_injective _ hα hact
  have hgA : (A.toPauliOp * g * A.toPauliOp).toLin φ₁ =
      (if P.zVec 0 = 0 then (1 : ℂ) else -1) • φ₁ := by
    calc (A.toPauliOp * g * A.toPauliOp).toLin φ₁
        = A.toPauliOp.toLin (g.toLin (A.toPauliOp.toLin φ₁)) := by
          simp [PauliOp.toLin_mul]
      _ = A.toPauliOp.toLin ((if P.zVec 0 = 0 then (1 : ℂ) else -1) • A.toPauliOp.toLin φ₁) := by
          rw [hact']
      _ = (if P.zVec 0 = 0 then (1 : ℂ) else -1) •
            (A.toPauliOp * A.toPauliOp).toLin φ₁ := by
          rw [map_smul, PauliOp.toLin_mul, LinearMap.comp_apply]
      _ = (if P.zVec 0 = 0 then (1 : ℂ) else -1) • φ₁ := by
          rw [A.toPauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]
  have hcomm : (A.toPauliOp * g * A.toPauliOp).toLin φ₁ = commSign g A.toPauliOp • g.toLin φ₁ := by
    have h1 : (A.toPauliOp * g).toLin = commSign g A.toPauliOp • (g * A.toPauliOp).toLin := by
      rw [commSign_symm]; exact toLin_mul_commSign A.toPauliOp g
    calc (A.toPauliOp * g * A.toPauliOp).toLin φ₁
        = ((A.toPauliOp * g).toLin ∘ₗ A.toPauliOp.toLin) φ₁ := by rw [PauliOp.toLin_mul]
      _ = commSign g A.toPauliOp • (g * (A.toPauliOp * A.toPauliOp)).toLin φ₁ := by
          rw [h1, LinearMap.smul_comp, LinearMap.smul_apply, ← PauliOp.toLin_mul, mul_assoc]
      _ = commSign g A.toPauliOp • g.toLin φ₁ := by rw [A.toPauliOp_mul_self, mul_one]
  rw [hcomm] at hgA
  let γ : Bool := xor (commBit g A.toPauliOp) (decide (P.zVec 0 = 1))
  have hγ_eq : (if γ then PauliOp.negOne else 1) * g ∈ stateStabilizer φ₁ := by
    rw [mem_stateStabilizer_iff, PauliOp.toLin_mul, LinearMap.comp_apply]
    have hcs := commSign_eq_one_or_neg_one g A.toPauliOp
    have hmul : g.toLin φ₁ =
        (commSign g A.toPauliOp * if P.zVec 0 = 0 then (1 : ℂ) else -1) • φ₁ := by
      calc g.toLin φ₁
          = commSign g A.toPauliOp • (commSign g A.toPauliOp • g.toLin φ₁) := by
            rw [smul_smul]; rcases hcs with h | h <;> simp [h]
        _ = (commSign g A.toPauliOp * if P.zVec 0 = 0 then (1 : ℂ) else -1) • φ₁ := by
            rw [hgA, smul_smul]
    rw [hmul]
    simp only [γ, commBit_eq_decide, commSign_eq_ite]
    rcases zmod2_cases_sf (P.zVec 0) with hz | hz <;>
      by_cases hc : PauliOp.symplecticInner g.symplecticVec A.toPauliOp.symplecticVec = 0
    · simp [hz, hc]
    · simp [hz, hc, negOne_toLin_apply]
    · simp [hz, hc, negOne_toLin_apply]
    · simp [hz, hc]
  refine ⟨g, γ, hg₀, hγ_eq, ?_⟩
  rw [hcons, zCaseLift]
  congr 1
  simp only [γ, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  rcases zmod2_cases_sf (P.zVec 0) with hz | hz <;> simp [hz]

/-- **Eq. (8) (`eq:xcase`, `main.tex` lines 717–721)**:
The single $P_1 \in \{X, Y\}$ stabilizer generator
$\begin{pmatrix}0 & \alpha^* \\ \alpha & 0\end{pmatrix} \otimes A$ when
$\alpha \in \{\pm 1, \pm i\}$, and `none` otherwise. -/
def xCaseGenOption {n : ℕ} (α : ℂ) (A : PauliWord n) : Option (PauliOp (Fin (n + 1))) :=
  if α = 1 then some (consPauliOp 1 0 A.toPauliOp)
  else if α = -1 then some (consPauliOp 1 0 (PauliOp.negOne * A.toPauliOp))
  else if α = Complex.I then some (consPauliOp 1 1 A.toPauliOp)
  else if α = -Complex.I then some (consPauliOp 1 1 (PauliOp.negOne * A.toPauliOp))
  else none

theorem xCaseGenOption_eq {n : ℕ} (α : ℂ) (A : PauliWord n) :
    xCaseGenOption α A =
      if α = 1 then some (consPauliOp 1 0 A.toPauliOp)
      else if α = -1 then some (consPauliOp 1 0 (PauliOp.negOne * A.toPauliOp))
      else if α = Complex.I then some (consPauliOp 1 1 A.toPauliOp)
      else if α = -Complex.I then some (consPauliOp 1 1 (PauliOp.negOne * A.toPauliOp))
      else none := by rfl

/-- When $\phi_0 = \phi_1$ and $\alpha \in \{\pm 1, \pm i\}$, `xCaseGenOption α A` returns a
genuine stabilizer of $\lvert 0\rangle \otimes \lvert\phi_0\rangle +
\lvert 1\rangle \otimes \alpha A\lvert\phi_0\rangle$ with `xVec 0 = 1`. -/
theorem xCaseGenOption_mem {n : ℕ} (φ₀ : QubitHilbert (Fin n)) (α : ℂ) (A : PauliWord n)
    {Q : PauliOp (Fin (n + 1))} (hQ : xCaseGenOption α A = some Q) :
    Q ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀)) ∧ Q.xVec 0 = 1 := by
  have hAA : A.toPauliOp.toLin (A.toPauliOp.toLin φ₀) = φ₀ := by
    change (A.toPauliOp.toLin ∘ₗ A.toPauliOp.toLin) φ₀ = φ₀
    rw [← PauliOp.toLin_mul, A.toPauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]
  unfold xCaseGenOption at hQ
  split_ifs at hQ with h1 h2 h3 h4
  · injection hQ with hQ; subst hQ; subst h1
    refine ⟨?_, by simp⟩
    rw [mem_stateStabilizer_XY_iff]
    simp [PauliLim.toLin_eq_smul, hAA]
  · injection hQ with hQ; subst hQ; subst h2
    refine ⟨?_, by simp⟩
    rw [mem_stateStabilizer_XY_iff]
    simp [PauliLim.toLin_eq_smul, PauliOp.toLin_mul, negOne_toLin_apply, hAA]
  · injection hQ with hQ; subst hQ; subst h3
    refine ⟨?_, by simp⟩
    rw [mem_stateStabilizer_XY_iff]
    simp [PauliLim.toLin_eq_smul, hAA, smul_smul]
  · injection hQ with hQ; subst hQ; subst h4
    refine ⟨?_, by simp⟩
    rw [mem_stateStabilizer_XY_iff]
    simp [PauliLim.toLin_eq_smul, PauliOp.toLin_mul, negOne_toLin_apply, hAA, smul_smul]

/-- **Necessity for Case 2 (`main.tex` lines 703–714)**:
If `P ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩).toLin φ₁))` has `P.xVec 0 = 1`, then:
1. `α ≠ 0` and `PauliLim.PauliEquiv φ₀ φ₁`, and
2. if `φ₀ = φ₁`, then `α ∈ {1, -1, I, -I}` (and hence `xCaseGenOption α A` is `some Q`). -/
theorem xy_stabilizer_necessary {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)} (hφ₀ : φ₀ ≠ 0)
    {α : ℂ} (A : PauliWord n) {P : PauliOp (Fin (n + 1))}
    (hP : P ∈ stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)))
    (hx1 : P.xVec 0 = 1) :
    α ≠ 0 ∧ PauliLim.PauliEquiv φ₀ φ₁ ∧
      (φ₀ = φ₁ → α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) := by
  have hcons := pauliOp_eq_cons P
  rw [hx1] at hcons
  set P' : PauliOp (Fin n) :=
    ⟨P.phase - ((1 * P.zVec 0).val : ZMod 4), Fin.tail P.xVec, Fin.tail P.zVec⟩
  rw [hcons] at hP
  obtain ⟨h1, h2⟩ := (mem_stateStabilizer_XY_iff φ₀ φ₁ α A (P.zVec 0) P').mp hP
  have hα : α ≠ 0 := by
    intro h0; subst h0
    rw [PauliLim.toLin_eq_smul] at h1
    simp at h1
    exact hφ₀ h1.symm
  have heq : PauliLim.PauliEquiv φ₀ φ₁ := by
    rw [PauliLim.pauliEquiv_iff]
    set y : ℂ := if P.zVec 0 = 0 then 1 else Complex.I
    have hy : y ≠ 0 := by unfold y; split_ifs <;> [exact one_ne_zero; exact Complex.I_ne_zero]
    let L : PauliLim n := (α⁻¹ * y) • (PauliLim.ofWord A * PauliLim.ofPauliOp P')
    have hL : L.scalar ≠ 0 := by
      rw [PauliLim.scalar_smul]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hα) hy)
        (PauliLim.scalar_mul_ne_zero (by rw [PauliLim.scalar_ofWord]; exact one_ne_zero)
          (PauliLim.scalar_ofPauliOp_ne_zero P'))
    refine ⟨L, hL, ?_⟩
    have hA_toLin : (PauliLim.ofWord A).toLin = A.toPauliOp.toLin := by
      rw [PauliLim.toLin_eq_smul, PauliLim.scalar_ofWord, PauliLim.word_ofWord, one_smul]
    calc L.toLin φ₀
        = (α⁻¹ * y) • A.toPauliOp.toLin (P'.toLin φ₀) := by
          simp [L, PauliLim.toLin_smul, PauliLim.toLin_mul, hA_toLin, PauliLim.toLin_ofPauliOp]
      _ = α⁻¹ • A.toPauliOp.toLin (y • P'.toLin φ₀) := by rw [map_smul, smul_smul]
      _ = α⁻¹ • A.toPauliOp.toLin ((⟨α, A⟩ : PauliLim n).toLin φ₁) := by rw [h2]
      _ = (α⁻¹ * α) • (A.toPauliOp * A.toPauliOp).toLin φ₁ := by
          rw [PauliLim.toLin_eq_smul, LinearMap.smul_apply, map_smul, smul_smul, PauliOp.toLin_mul,
            LinearMap.comp_apply]
      _ = φ₁ := by
          rw [inv_mul_cancel₀ hα, one_smul, A.toPauliOp_mul_self, PauliOp.toLin_one,
            LinearMap.id_apply]
  refine ⟨hα, heq, ?_⟩
  intro hsame
  subst hsame
  -- Eq. (7) (`eq:y-derivation-two`, line 711): y* α P' A |φ₀⟩ = |φ₀⟩
  set ystar : ℂ := if P.zVec 0 = 0 then 1 else -Complex.I
  have hLfix : ((ystar * α) • PauliLim.ofPauliOp (P' * A.toPauliOp)).toLin φ₀ = φ₀ := by
    rw [PauliLim.toLin_smul, LinearMap.smul_apply, PauliLim.toLin_ofPauliOp, PauliOp.toLin_mul,
      LinearMap.comp_apply, mul_smul]
    simpa [ystar, PauliLim.toLin_eq_smul, map_smul] using h1
  have hsc := PauliLim.scalar_eq_one_or_neg_one_of_toLin_eq_self hφ₀ hLfix
  rw [PauliLim.scalar_smul, PauliLim.scalar_ofPauliOp] at hsc
  set μ : ℂ := Complex.I ^ (PauliWord.localPhase (P' * A.toPauliOp)).val
  have hμ_cases : μ = 1 ∨ μ = Complex.I ∨ μ = -1 ∨ μ = -Complex.I := by
    dsimp only [μ]
    have h1v : (1 : ZMod 4).val = 1 := rfl
    have h2v : (2 : ZMod 4).val = 2 := rfl
    have h3v : (3 : ZMod 4).val = 3 := rfl
    rcases (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3)
        (PauliWord.localPhase (P' * A.toPauliOp)) with h | h | h | h
    · rw [h]; left; simp
    · rw [h, h1v]; right; left; simp
    · rw [h, h2v]; right; right; left; simp [Complex.I_sq]
    · rw [h, h3v]; right; right; right
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one, neg_one_mul]
  have hy_cases : ystar = 1 ∨ ystar = -Complex.I := by
    unfold ystar; split_ifs <;> simp
  rcases hy_cases with hy | hy <;> rcases hμ_cases with hμ | hμ | hμ | hμ <;>
    rcases hsc with h | h <;> rw [hy, hμ] at h
  · left; linear_combination h
  · right; left; linear_combination h
  · right; right; right; linear_combination -Complex.I * h + α * Complex.I_sq
  · right; right; left; linear_combination -Complex.I * h + α * Complex.I_sq
  · right; left; linear_combination -h
  · left; linear_combination -h
  · right; right; left; linear_combination Complex.I * h + α * Complex.I_sq
  · right; right; right; linear_combination Complex.I * h + α * Complex.I_sq
  · right; right; left; linear_combination Complex.I * h + α * Complex.I_sq
  · right; right; right; linear_combination Complex.I * h + α * Complex.I_sq
  · left; linear_combination h + α * Complex.I_sq
  · right; left; linear_combination h + α * Complex.I_sq
  · right; right; right; linear_combination -Complex.I * h + α * Complex.I_sq
  · right; right; left; linear_combination -Complex.I * h + α * Complex.I_sq
  · right; left; linear_combination -h + α * Complex.I_sq
  · left; linear_combination -h + α * Complex.I_sq

/-! ### 6. Full recursive stabilizer-finding algorithms (two-child & single-child) -/

/-- Two-child stabilizer-finding algorithm (`main.tex` Section 3.3):
reuses the zero-left rows of `zassenhausElim (initZassenhaus S₀ S₁)` to produce a generating set
for $\mathrm{Stab}(\lvert 0\rangle\otimes\lvert\phi_0\rangle +
\lvert 1\rangle\otimes\alpha A\lvert\phi_1\rangle)$. -/
def findStabGensTwoChild {n : ℕ} (S₀ S₁ : List (PauliOp (Fin n))) (α : ℂ) (A : PauliWord n)
    (sameChild : Bool) : List (PauliOp (Fin (n + 1))) :=
  if α = 0 then
    (S₀.map fun s ↦ consPauliOp 0 0 s) ++ [consPauliOp 0 1 (1 : PauliOp (Fin n))]
  else
    let zeros := (zassenhausElim (initZassenhaus S₀ S₁)).2
    let zGens := zeros.map fun r ↦ zCaseLift A r.mid (decide (r.right ≠ r.mid))
    if sameChild then
      match xCaseGenOption α A with
      | some q => zGens ++ [q]
      | none => zGens
    else
      zGens

/-- Single-child REF stabilizer-finding algorithm (`main.tex` lines 674, 717–722, 739–743):
given an REF generating list `S₀` for `φ₀`, outputs `(zRefGens, optXGen)` where `zRefGens` is
already in REF (`≤ n` rows) and `optXGen` is at most one `eq:xcase` generator. -/
def findStabGensSingleChildRef {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (α : ℂ) (A : PauliWord n) :
    List (Fin (2 * (n + 1)) × PauliOp (Fin (n + 1))) × Option (PauliOp (Fin (n + 1))) :=
  if α = 0 then
    ((S₀.map fun p ↦ (shiftRevbinCol n p.1, consPauliOp 0 0 p.2)) ++
      [(⟨2 * n + 1, by omega⟩, consPauliOp 0 1 (1 : PauliOp (Fin n)))], none)
  else
    (S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false), xCaseGenOption α A)

theorem findStabGensSingleChildRef_eq {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (α : ℂ) (A : PauliWord n) :
    findStabGensSingleChildRef S₀ α A =
      if α = 0 then
        ((S₀.map fun p ↦ (shiftRevbinCol n p.1, consPauliOp 0 0 p.2)) ++
          [(⟨2 * n + 1, by omega⟩, consPauliOp 0 1 (1 : PauliOp (Fin n)))], none)
      else
        (S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false), xCaseGenOption α A) :=
  by rfl

private lemma xCaseGenOption_isSome_of_unitPhase {n : ℕ} {α : ℂ} (A : PauliWord n)
    (h : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) :
    ∃ Q, xCaseGenOption α A = some Q := by
  unfold xCaseGenOption
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_, by simp only [↓reduceIte] ; rfl⟩
  · have h1 : (-1 : ℂ) ≠ 1 := by norm_num
    exact ⟨_, by simp only [h1, ↓reduceIte] ; rfl⟩
  · have h1 : (Complex.I : ℂ) ≠ 1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    have h2 : (Complex.I : ℂ) ≠ -1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    exact ⟨_, by simp only [h1, h2, ↓reduceIte] ; rfl⟩
  · have h1 : (-Complex.I : ℂ) ≠ 1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    have h2 : (-Complex.I : ℂ) ≠ -1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    have h3 : (-Complex.I : ℂ) ≠ Complex.I := fun hc ↦ by
      have := congrArg Complex.im hc; norm_num at this
    exact ⟨_, by simp only [h1, h2, h3, ↓reduceIte] ; rfl⟩

/-- **Main correctness theorem (two-child case, Section 3.3)**:
For nonzero canonical children `φ₀, φ₁` (`PauliLim.PauliEquiv φ₀ φ₁ → φ₀ = φ₁`) with generating
lists `S₀, S₁`, `findStabGensTwoChild S₀ S₁ α A (decide (φ₀ = φ₁))` generates the exact stabilizer
group $\mathrm{Stab}(\lvert 0\rangle\otimes\lvert\phi_0\rangle +
\lvert 1\rangle\otimes\alpha A\lvert\phi_1\rangle)$. -/
theorem findStabGensTwoChild_correct {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)}
    (hφ₀ : φ₀ ≠ 0) (hφ₁ : φ₁ ≠ 0) (hcan : PauliLim.PauliEquiv φ₀ φ₁ → φ₀ = φ₁)
    (α : ℂ) (A : PauliWord n) {S₀ S₁ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {s | s ∈ S₀} = stateStabilizer φ₀)
    (hgen₁ : Subgroup.closure {s | s ∈ S₁} = stateStabilizer φ₁) :
    let out := findStabGensTwoChild S₀ S₁ α A (decide (φ₀ = φ₁))
    Subgroup.closure {P | P ∈ out} =
      stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)) := by
  classical
  dsimp only
  set φ := shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)
  have hφ_ne : φ ≠ 0 := (shannonVec_ne_zero_iff _ _).mpr (Or.inl hφ₀)
  by_cases hα : α = 0
  · subst hα
    have hset : {P | P ∈ findStabGensTwoChild S₀ S₁ 0 A (decide (φ₀ = φ₁))} =
        {consPauliOp 0 1 (1 : PauliOp (Fin n))} ∪ {P | ∃ s ∈ S₀, P = consPauliOp 0 0 s} := by
      ext P
      simp only [findStabGensTwoChild, ↓reduceIte, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map, List.mem_singleton, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨s, hs, rfl⟩ | rfl)
        · exact Or.inr ⟨s, hs, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl ⟨s, hs, rfl⟩
    rw [hset]
    exact stateStabilizer_zero_high hφ₀ A hgen₀
  · set G₀ := stateStabilizerCode φ₀ hφ₀
    set G₁ := stateStabilizerCode φ₁ hφ₁
    have hG₀ : G₀.stabilizer = stateStabilizer φ₀ := stateStabilizerCode_stabilizer φ₀ hφ₀
    have hG₁ : G₁.stabilizer = stateStabilizer φ₁ := stateStabilizerCode_stabilizer φ₁ hφ₁
    have hgen₀' : Subgroup.closure {s | s ∈ S₀} = G₀.stabilizer := hgen₀.trans hG₀.symm
    have hgen₁' : Subgroup.closure {s | s ∈ S₁} = G₁.stabilizer := hgen₁.trans hG₁.symm
    have hS₀ : ∀ x ∈ S₀, x ∈ G₀.stabilizer := fun x hx ↦ hgen₀' ▸ Subgroup.subset_closure hx
    have hS₁ : ∀ x ∈ S₁, x ∈ G₁.stabilizer := fun x hx ↦ hgen₁' ▸ Subgroup.subset_closure hx
    have hinit_v := isValid_initZassenhaus hS₀ hS₁
    set zeros := (zassenhausElim (initZassenhaus S₀ S₁)).2
    set zGens := zeros.map fun r ↦ zCaseLift A r.mid (decide (r.right ≠ r.mid))
    set out := findStabGensTwoChild S₀ S₁ α A (decide (φ₀ = φ₁))
    have hzGens_sub : ∀ P ∈ zGens, P ∈ out := by
      intro P hP
      simp only [out, findStabGensTwoChild, hα, ↓reduceIte]
      split_ifs
      · cases hopt : xCaseGenOption α A
        · exact hP
        · exact List.mem_append_left _ hP
      · exact hP
    -- First show every element of `out` lies in `stateStabilizer φ`
    have hout_le : Subgroup.closure {P | P ∈ out} ≤ stateStabilizer φ := by
      rw [Subgroup.closure_le]
      intro P hP
      simp only [Set.mem_ofPred_eq, out, findStabGensTwoChild, hα, ↓reduceIte] at hP
      have hz_mem : ∀ Q ∈ zGens, Q ∈ stateStabilizer φ := by
        intro Q hQ
        rcases List.mem_map.mp hQ with ⟨r, hr, rfl⟩
        obtain ⟨hm, hr_mem, hsign⟩ := zassenhausElim_zero_row_sign hinit_v hr
        rw [hG₀] at hm
        rw [hG₁] at hr_mem
        apply zCaseLift_mem α A hm
        by_cases hneq : r.right = r.mid
        · have hdec : decide (r.right ≠ r.mid) = false := decide_eq_false (not_not.mpr hneq)
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← hneq]
          exact hr_mem
        · have hneg : r.right = PauliOp.negOne * r.mid := hsign.resolve_left hneq
          have hdec : decide (r.right ≠ r.mid) = true := decide_eq_true hneq
          rw [hdec]
          simp only [↓reduceIte, ← hneg]
          exact hr_mem
      by_cases hsame : φ₀ = φ₁
      · simp only [hsame, decide_true, ↓reduceIte] at hP
        cases hopt : xCaseGenOption α A with
        | none =>
          simp only [hopt] at hP; exact hz_mem P hP
        | some q =>
          simp only [hopt, List.mem_append, List.mem_singleton] at hP
          rcases hP with h | rfl
          · exact hz_mem P h
          · have hφ_eq : φ = shannonVec φ₁ ((⟨α, A⟩ : PauliLim n).toLin φ₁) := by
              simp [φ, hsame]
            rw [hφ_eq]
            exact (xCaseGenOption_mem φ₁ α A hopt).1
      · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte] at hP
        exact hz_mem P hP
    -- Helper: every `P ∈ stateStabilizer φ` with `P.xVec 0 = 0` lies in closure of `zGens`
    have hIZ_mem : ∀ P ∈ stateStabilizer φ, P.xVec 0 = 0 →
        P ∈ Subgroup.closure {Q | Q ∈ out} := by
      intro P hP hx0
      obtain ⟨g, γ, hg₀, hg₁, rfl⟩ := eq_zCaseLift_of_xVec_zero hα A hP hx0
      set h := (if γ then PauliOp.negOne else 1) * g
      have hword : PauliWord.ofPauliOp g = PauliWord.ofPauliOp h := by
        cases γ <;> simp [h]
      have hspan := zassenhausElim_zeros_generate_inter (G₀ := G₀) (G₁ := G₁)
        hgen₀' hgen₁' (hG₀.symm ▸ hg₀) (hG₁.symm ▸ hg₁) hword
      have hgen_z : ∀ r : ZassenhausRow n, InRowSpan zeros r →
          ∃ γr : Bool, r.right = (if γr then PauliOp.negOne else 1) * r.mid ∧
            zCaseLift A r.mid γr ∈ Subgroup.closure {Q | Q ∈ out} := by
        intro r hr
        induction hr with
        | zero =>
          refine ⟨false, by simp, ?_⟩
          have h1 : zCaseLift A (1 : PauliOp (Fin n)) false = 1 := by
            unfold zCaseLift
            rw [commBit_one_left]
            ext q
            · simp
            · refine Fin.cases ?_ ?_ q <;> simp
            · refine Fin.cases ?_ ?_ q <;> simp
          rw [ZassenhausRow.mid_zero, h1]; exact Subgroup.one_mem _
        | @mem r' hmem =>
          obtain ⟨_, _, hsign⟩ := zassenhausElim_zero_row_sign hinit_v hmem
          refine ⟨decide (r'.right ≠ r'.mid), ?_, ?_⟩
          · by_cases heq : r'.right = r'.mid
            · simp [heq]
            · have hdec : decide (r'.right ≠ r'.mid) = true := decide_eq_true heq
              simp only [hdec, ↓reduceIte]
              exact hsign.resolve_left heq
          · exact Subgroup.subset_closure (hzGens_sub _ (List.mem_map.mpr ⟨r', hmem, rfl⟩))
        | @add r₁ r₂ h₁ h₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨γ₁, heq₁, hcl₁⟩
          rcases ih₂ with ⟨γ₂, heq₂, hcl₂⟩
          refine ⟨xor γ₂ γ₁, ?_, ?_⟩
          · simp only [ZassenhausRow.mid_add, ZassenhausRow.right_add, heq₁, heq₂]
            have hcomm : ∀ (x : PauliOp (Fin n)), PauliOp.negOne * x = x * PauliOp.negOne :=
              fun x ↦ by ext q <;> simp [add_comm]
            have hmid_in_G0 : ∀ x, InRowSpan zeros x → x.mid ∈ G₀.stabilizer := by
              intro x hx
              induction hx with
              | zero => rw [ZassenhausRow.mid_zero]; exact G₀.stabilizer.one_mem
              | mem hmem' => exact (zassenhausElim_zero_row_sign hinit_v hmem').1
              | add _ _ iha ihb => rw [ZassenhausRow.mid_add]; exact G₀.stabilizer.mul_mem ihb iha
            have hcomm_mid : r₁.mid * r₂.mid = r₂.mid * r₁.mid :=
              (G₀.comm_stabilizer (hmid_in_G0 r₁ h₁) (hmid_in_G0 r₂ h₂)).eq
            cases γ₁ <;> cases γ₂
            · simp [hcomm_mid]
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_mul]
              rw [← mul_assoc, ← hcomm r₁.mid, mul_assoc, hcomm_mid]
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, one_mul]
              rw [mul_assoc, hcomm_mid]
            · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true, one_mul]
              rw [mul_assoc, ← mul_assoc r₁.mid PauliOp.negOne, ← hcomm r₁.mid, ← mul_assoc,
                ← mul_assoc, negOne_mul_negOne, one_mul, hcomm_mid]
          · rw [ZassenhausRow.mid_add, zCaseLift_mul]
            exact Subgroup.mul_mem _ hcl₂ hcl₁
      obtain ⟨γ', heq', hcl'⟩ := hgen_z ⟨0, g, h⟩ hspan
      have hγγ' : γ = γ' := by
        by_contra hne
        have hneg_eq : PauliOp.negOne * g = g := by
          cases γ <;> cases γ'
          · exact (hne rfl).elim
          · simpa [h] using heq'.symm
          · simpa [h] using heq'
          · exact (hne rfl).elim
        have hneg1 : (PauliOp.negOne (ι := Fin n)) = 1 :=
          mul_right_cancel (b := g) (by simpa using hneg_eq)
        exact PauliOp.negOne_ne_one hneg1
      rwa [hγγ']
    -- Now prove equality
    apply le_antisymm hout_le
    intro P hP
    rcases zmod2_cases_sf (P.xVec 0) with hx0 | hx1
    · exact hIZ_mem P hP hx0
    · obtain ⟨_, hequiv, hunit⟩ := xy_stabilizer_necessary hφ₀ A hP hx1
      have hsame : φ₀ = φ₁ := hcan hequiv
      obtain ⟨Q, hQ_opt⟩ := xCaseGenOption_isSome_of_unitPhase A (hunit hsame)
      have hQ_mem_out : Q ∈ out := by
        simp only [out, findStabGensTwoChild, hα, hsame, decide_true, ↓reduceIte, hQ_opt]
        exact List.mem_append_right _ List.mem_cons_self
      have hQ_stab : Q ∈ stateStabilizer φ := by
        have hφ_eq : φ = shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀) := by simp [φ, hsame]
        rw [hφ_eq]
        exact (xCaseGenOption_mem φ₀ α A hQ_opt).1
      have hQ_x1 : Q.xVec 0 = 1 := (xCaseGenOption_mem φ₀ α A hQ_opt).2
      have hPQ_stab : P * Q ∈ stateStabilizer φ := (stateStabilizer φ).mul_mem hP hQ_stab
      have hPQ_x0 : (P * Q).xVec 0 = 0 := by
        simp [PauliOp.xVec_mul, hx1, hQ_x1, zmod2_add_self_sf]
      have hPQ_cl : P * Q ∈ Subgroup.closure {R | R ∈ out} := hIZ_mem (P * Q) hPQ_stab hPQ_x0
      have hQ2 : Q * Q = 1 :=
        (stateStabilizerCode φ hφ_ne).mul_self_eq_one
          (by rwa [stateStabilizerCode_stabilizer])
      have hP_eq : P = (P * Q) * Q := by rw [mul_assoc, hQ2, mul_one]
      rw [hP_eq]
      exact Subgroup.mul_mem _ hPQ_cl (Subgroup.subset_closure hQ_mem_out)

/-- **Single-child REF preservation and correctness (`main.tex` lines 674, 717–722, 739–743)**:
When $\phi_0 = \phi_1$ and `S₀` is an REF generating list for `Stab(φ₀)`:
1. The `eq:zcase` rows output by `findStabGensSingleChildRef` are **already in REF** (strictly
   increasing leading columns) with length `≤ n` (or `≤ n + 1` when `α = 0`), and
2. Together with the at most one appended `eq:xcase` generator, they generate the exact
   stabilizer group $\mathrm{Stab}(\lvert 0\rangle\otimes\lvert\phi_0\rangle +
   \lvert 1\rangle\otimes\alpha A\lvert\phi_0\rangle)$. -/
theorem findStabGensSingleChildRef_correct {n : ℕ} {φ₀ : QubitHilbert (Fin n)} (hφ₀ : φ₀ ≠ 0)
    (α : ℂ) (A : PauliWord n) (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (hstrict : (S₀.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hgen₀ : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = stateStabilizer φ₀) :
    let res := findStabGensSingleChildRef S₀ α A
    (res.1.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ res.1, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
    (α ≠ 0 → res.1.length ≤ n) ∧
    Subgroup.closure
      ({P | ∃ p ∈ res.1, p.2 = P} ∪ {P | res.2 = some P}) =
      stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀)) := by
  dsimp only
  set φ := shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀)
  have hφ_ne : φ ≠ 0 := (shannonVec_ne_zero_iff _ _).mpr (Or.inl hφ₀)
  by_cases hα : α = 0
  · subst hα
    simp only [findStabGensSingleChildRef, ↓reduceIte]
    obtain ⟨href_pw, href_ld⟩ := zero_high_ref_preserved S₀ hstrict hlead
    refine ⟨href_pw, href_ld, fun h ↦ (h rfl).elim, ?_⟩
    have hgen₀' : Subgroup.closure {s | s ∈ S₀.map Prod.snd} = stateStabilizer φ₀ := by
      convert hgen₀ using 2
      ext g; simp
    have hset : ({P | ∃ p ∈ (S₀.map fun p ↦ (shiftRevbinCol n p.1, consPauliOp 0 0 p.2)) ++
        [(⟨2 * n + 1, by omega⟩, consPauliOp 0 1 (1 : PauliOp (Fin n)))], p.2 = P} ∪
        {P | (none : Option (PauliOp (Fin (n + 1)))) = some P}) =
        {consPauliOp 0 1 (1 : PauliOp (Fin n))} ∪
          {P | ∃ s ∈ S₀.map Prod.snd, P = consPauliOp 0 0 s} := by
      ext P
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_map,
        List.mem_singleton, reduceCtorEq, Set.mem_singleton_iff, or_false]
      constructor
      · rintro ⟨p, (⟨q, hq, rfl⟩ | rfl), rfl⟩
        · exact Or.inr ⟨q.2, ⟨q, hq, rfl⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨s, ⟨q, hq, rfl⟩, rfl⟩)
        · exact ⟨_, Or.inr rfl, rfl⟩
        · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    rw [hset]
    exact stateStabilizer_zero_high hφ₀ A hgen₀'
  · simp only [findStabGensSingleChildRef, hα, ↓reduceIte]
    have hpw :
        ((S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false)).map Prod.fst).Pairwise
          (· < ·) := by
      have hmap : ((S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false)).map Prod.fst) =
          (S₀.map Prod.fst).map (shiftRevbinCol n) := by simp [List.map_map]
      rw [hmap]
      exact List.Pairwise.map (shiftRevbinCol n)
        (fun _ _ h ↦ strictMono_shiftRevbinCol n h) hstrict
    have hld : ∀ p ∈ S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false),
        IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact isLeadingCol_cons_zero_x _ (hlead q hq)
    have hlen : (S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false)).length ≤ n := by
      rw [List.length_map]
      have hgen₀_code : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} =
          (stateStabilizerCode φ₀ hφ₀).stabilizer :=
        hgen₀.trans (stateStabilizerCode_stabilizer φ₀ hφ₀).symm
      exact (singleChildMinimize_correct (G₀ := stateStabilizerCode φ₀ hφ₀) S₀ 0 hstrict hlead
        hgen₀_code).2.2.1
    refine ⟨hpw, hld, fun _ ↦ hlen, ?_⟩
    set Sgen := {P | ∃ p ∈ S₀.map fun p ↦ (shiftRevbinCol n p.1, zCaseLift A p.2 false),
      p.2 = P} ∪ {P | xCaseGenOption α A = some P}
    have hle : Subgroup.closure Sgen ≤ stateStabilizer φ := by
      rw [Subgroup.closure_le]
      rintro P (⟨p, hp, rfl⟩ | hopt)
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hq_mem : q.2 ∈ stateStabilizer φ₀ := hgen₀ ▸ Subgroup.subset_closure ⟨q, hq, rfl⟩
        exact zCaseLift_mem α A hq_mem (by simpa using hq_mem)
      · exact (xCaseGenOption_mem φ₀ α A hopt).1
    have hIZ_mem : ∀ P ∈ stateStabilizer φ, P.xVec 0 = 0 → P ∈ Subgroup.closure Sgen := by
      intro P hP hx0
      obtain ⟨g, γ, hg₀, hg₁, rfl⟩ := eq_zCaseLift_of_xVec_zero hα A hP hx0
      have hγ_false : γ = false := by
        cases γ
        · rfl
        · exfalso
          simp only [↓reduceIte] at hg₁
          have hneg : PauliOp.negOne ∈ stateStabilizer φ₀ := by
            have h1 := (stateStabilizer φ₀).mul_mem hg₁ ((stateStabilizer φ₀).inv_mem hg₀)
            simpa [mul_assoc] using h1
          exact (stateStabilizerCode φ₀ hφ₀).negOne_notMem
            (by rwa [stateStabilizerCode_stabilizer])
      rw [hγ_false]
      rw [← hgen₀] at hg₀
      refine Subgroup.closure_induction (p := fun x _ ↦ zCaseLift A x false ∈ Subgroup.closure Sgen)
        ?_ ?_ ?_ ?_ hg₀
      · rintro x ⟨q, hq, rfl⟩
        exact Subgroup.subset_closure (Or.inl ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
      · have h1 : zCaseLift A (1 : PauliOp (Fin n)) false = 1 := by
          unfold zCaseLift
          rw [commBit_one_left]
          ext q
          · simp
          · refine Fin.cases ?_ ?_ q <;> simp
          · refine Fin.cases ?_ ?_ q <;> simp
        rw [h1]; exact Subgroup.one_mem _
      · intro x y _ _ ihx ihy
        have hmul := zCaseLift_mul A x y false false
        simp only [Bool.xor_self] at hmul
        rw [hmul]; exact Subgroup.mul_mem _ ihx ihy
      · intro x hx ih
        have hx_stab : x ∈ stateStabilizer φ₀ := hgen₀ ▸ hx
        have hinv : x⁻¹ = x :=
          (stateStabilizerCode φ₀ hφ₀).inv_eq_self (by rwa [stateStabilizerCode_stabilizer])
        rwa [hinv]
    apply le_antisymm hle
    intro P hP
    rcases zmod2_cases_sf (P.xVec 0) with hx0 | hx1
    · exact hIZ_mem P hP hx0
    · obtain ⟨_, _, hunit⟩ := xy_stabilizer_necessary hφ₀ A hP hx1
      obtain ⟨Q, hQ_opt⟩ := xCaseGenOption_isSome_of_unitPhase A (hunit rfl)
      have hQ_stab : Q ∈ stateStabilizer φ := (xCaseGenOption_mem φ₀ α A hQ_opt).1
      have hQ_x1 : Q.xVec 0 = 1 := (xCaseGenOption_mem φ₀ α A hQ_opt).2
      have hPQ_cl : P * Q ∈ Subgroup.closure Sgen :=
        hIZ_mem (P * Q) ((stateStabilizer φ).mul_mem hP hQ_stab)
          (by simp [PauliOp.xVec_mul, hx1, hQ_x1, zmod2_add_self_sf])
      have hQ2 : Q * Q = 1 :=
        (stateStabilizerCode φ hφ_ne).mul_self_eq_one
          (by rwa [stateStabilizerCode_stabilizer])
      have hP_eq : P = (P * Q) * Q := by rw [mul_assoc, hQ2, mul_one]
      rw [hP_eq]
      exact Subgroup.mul_mem _ hPQ_cl (Subgroup.subset_closure (Or.inr hQ_opt))

/-! ### 7. Single-row REF insertion and wrapped REF-returning algorithms (`main.tex:737–743`) -/

/-- Leftmost nonzero column index of a binary vector `v : Fin d → ZMod 2`, or `none` if `v = 0`.
-/
def firstLeadingCol {d : ℕ} (v : Fin d → ZMod 2) : Option (Fin d) :=
  (List.finRange d).find? fun j ↦ decide (v j = 1)

theorem firstLeadingCol_none_iff {d : ℕ} (v : Fin d → ZMod 2) :
    firstLeadingCol v = none ↔ v = 0 := by
  unfold firstLeadingCol
  rw [List.find?_eq_none]
  constructor
  · intro h; ext j
    have hj := h j (List.mem_finRange j)
    rcases zmod2_cases_sf (v j) with h0 | h1
    · exact h0
    · exfalso; exact hj (by simp [h1])
  · intro hv j _; simp [hv]

private lemma isLeadingCol_of_find?_some {d : ℕ} {v : Fin d → ZMod 2} {c : Fin d}
    (h : (List.finRange d).find? (fun j ↦ decide (v j = 1)) = some c) :
    IsLeadingCol v c := by
  obtain ⟨hc, bef, aft, hsplit, hbef⟩ := List.find?_eq_some_iff_append.mp h
  rw [isLeadingCol_iff]
  refine ⟨of_decide_eq_true hc, fun j hj ↦ ?_⟩
  rcases List.mem_append.mp (hsplit ▸ List.mem_finRange j) with hjb | hjc
  · have hne : v j ≠ 1 := by simpa using hbef j hjb
    rcases zmod2_cases_sf (v j) with h0 | h1 <;> [exact h0; exact (hne h1).elim]
  · rcases List.mem_cons.mp hjc with rfl | hja
    · exact (lt_irrefl _ hj).elim
    · have hpw : (List.finRange d).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun i j _ _ hlt ↦ by simpa using hlt
      rw [hsplit] at hpw
      exact (lt_asymm hj ((List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 j hja)).elim

theorem firstLeadingCol_some_iff {d : ℕ} (v : Fin d → ZMod 2) (c : Fin d) :
    firstLeadingCol v = some c ↔ IsLeadingCol v c := by
  unfold firstLeadingCol
  constructor
  · exact isLeadingCol_of_find?_some
  · intro hlead
    rw [isLeadingCol_iff] at hlead
    cases h : (List.finRange d).find? (fun j ↦ decide (v j = 1)) with
    | none => have hvc := hlead.1; simp [(firstLeadingCol_none_iff v).mp h] at hvc
    | some c' =>
      have hc' := isLeadingCol_of_find?_some h
      rw [isLeadingCol_iff] at hc'
      rcases lt_trichotomy c c' with hlt | rfl | hlt
      · exact (one_ne_zero (hlead.1.symm.trans (hc'.2 c hlt))).elim
      · rfl
      · exact (one_ne_zero (hc'.1.symm.trans (hlead.2 c' hlt))).elim

/-- Single-row REF insertion pass (`main.tex` lines 737 & 741): inserts a single stabilizer `q`
into an already-REF list `L`, reducing `q` by row multiplication against each pivot row whose
leading column matches `q`'s current leading column. -/
def insertRefRow {k : ℕ} :
    List (Fin (2 * k) × PauliOp (Fin k)) → PauliOp (Fin k) →
    List (Fin (2 * k) × PauliOp (Fin k))
  | [], q =>
    match firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => []
    | some c => [(c, q)]
  | (c, r) :: rest, q =>
    match firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => (c, r) :: rest
    | some cq =>
      if cq < c then (cq, q) :: (c, r) :: rest
      else if cq = c then (c, r) :: insertRefRow rest (r * q)
      else (c, r) :: insertRefRow rest q

/-- Exact count of row multiplications performed by `insertRefRow L q`. -/
def insertRefRowOps {k : ℕ} :
    List (Fin (2 * k) × PauliOp (Fin k)) → PauliOp (Fin k) → ℕ
  | [], _ => 0
  | (c, r) :: rest, q =>
    match firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => 0
    | some cq =>
      if cq < c then 0
      else if cq = c then 1 + insertRefRowOps rest (r * q)
      else insertRefRowOps rest q

theorem insertRefRow_cons_of_lt {k : ℕ} (c : Fin (2 * k)) (r : PauliOp (Fin k))
    (rest : List (Fin (2 * k) × PauliOp (Fin k))) (q : PauliOp (Fin k))
    {cq : Fin (2 * k)} (hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod = some cq)
    (hlt : cq < c) :
    insertRefRow ((c, r) :: rest) q = (cq, q) :: (c, r) :: rest := by
  simp [insertRefRow, hfc, hlt]

theorem insertRefRowOps_cons_of_lt {k : ℕ} (c : Fin (2 * k)) (r : PauliOp (Fin k))
    (rest : List (Fin (2 * k) × PauliOp (Fin k))) (q : PauliOp (Fin k))
    {cq : Fin (2 * k)} (hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod = some cq)
    (hlt : cq < c) :
    insertRefRowOps ((c, r) :: rest) q = 0 := by
  simp [insertRefRowOps, hfc, hlt]

/-- Complexity bound (`main.tex` line 741): `insertRefRow L q` performs at most `L.length` row
multiplications (hence `≤ n` when `L.length ≤ n`, i.e., `O(n · |S₀|) ≤ O(n²)` bit operations). -/
theorem insertRefRowOps_le {k : ℕ} (L : List (Fin (2 * k) × PauliOp (Fin k)))
    (q : PauliOp (Fin k)) : insertRefRowOps L q ≤ L.length := by
  induction L generalizing q with
  | nil => simp [insertRefRowOps]
  | cons hd rest ih =>
    rcases hd with ⟨c, r⟩
    simp only [insertRefRowOps, List.length_cons]
    cases firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => simp
    | some cq =>
      dsimp only; split_ifs
      · simp
      · have h := ih (r * q); omega
      · have h := ih q; omega

theorem insertRefRow_length_le {k : ℕ} (L : List (Fin (2 * k) × PauliOp (Fin k)))
    (q : PauliOp (Fin k)) : (insertRefRow L q).length ≤ L.length + 1 := by
  induction L generalizing q with
  | nil =>
    simp only [insertRefRow, List.length_nil]
    cases firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod <;> simp
  | cons hd rest ih =>
    rcases hd with ⟨c, r⟩
    simp only [insertRefRow, List.length_cons]
    cases firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => simp
    | some cq =>
      dsimp only; split_ifs
      · simp
      · have h := ih (r * q); simp; omega
      · have h := ih q; simp; omega

private lemma leadingCol_mul_gt {k : ℕ} {r q : PauliOp (Fin k)} {c cq' : Fin (2 * k)}
    (hr : IsLeadingCol (PauliWord.ofPauliOp r).revbinZMod c)
    (hq : IsLeadingCol (PauliWord.ofPauliOp q).revbinZMod c)
    (hrq : firstLeadingCol (PauliWord.ofPauliOp (r * q)).revbinZMod = some cq') :
    c < cq' := by
  have hlead' := (firstLeadingCol_some_iff _ _).mp hrq
  rw [isLeadingCol_iff] at hr hq hlead'
  by_contra hle
  rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
  · have h0 : (PauliWord.ofPauliOp (r * q)).revbinZMod cq' = 0 := by
      simp [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add, hr.2 cq' hlt, hq.2 cq' hlt]
    exact one_ne_zero (hlead'.1.symm.trans h0)
  · have h0 : (PauliWord.ofPauliOp (r * q)).revbinZMod cq' = 0 := by
      simp [PauliWord.ofPauliOp_mul, PauliWord.revbinZMod_add, hr.1, hq.1, zmod2_add_self_sf]
    exact one_ne_zero (hlead'.1.symm.trans h0)

private lemma insertRefRow_fst_gt {k : ℕ} (L : List (Fin (2 * k) × PauliOp (Fin k)))
    (q : PauliOp (Fin k)) (c₀ : Fin (2 * k)) (hL : ∀ p ∈ L, c₀ < p.1)
    (hlead : ∀ p ∈ L, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hq : ∀ cq, firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod = some cq → c₀ < cq) :
    ∀ p ∈ insertRefRow L q, c₀ < p.1 := by
  induction L generalizing q with
  | nil =>
    intro p hp; simp only [insertRefRow] at hp
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => simp [hfc] at hp
    | some cq => rw [hfc, List.mem_singleton] at hp; subst hp; exact hq cq hfc
  | cons hd rest ih =>
    rcases hd with ⟨c, r⟩
    have hc_gt : c₀ < c := hL (c, r) List.mem_cons_self
    have hrest_gt : ∀ p ∈ rest, c₀ < p.1 := fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    have hr_lead := hlead (c, r) List.mem_cons_self
    have hrest_lead : ∀ p ∈ rest, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 :=
      fun p hp ↦ hlead p (List.mem_cons_of_mem _ hp)
    intro p hp; simp only [insertRefRow] at hp
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => rw [hfc] at hp; exact hL p hp
    | some cq =>
      rw [hfc] at hp; dsimp only at hp
      split_ifs at hp with hlt heq
      · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hq cq hfc; exact hL p hp']
      · subst heq
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hc_gt
        · exact ih (r * q) hrest_gt hrest_lead (fun cq' hrq ↦
            lt_trans hc_gt (leadingCol_mul_gt hr_lead ((firstLeadingCol_some_iff _ _).mp hfc) hrq))
            p hp'
      · rcases List.mem_cons.mp hp with rfl | hp' <;>
          [exact hc_gt; exact ih q hrest_gt hrest_lead hq p hp']

/-- `insertRefRow` preserves strict REF ordering and the leading-column invariant. -/
theorem insertRefRow_ref {k : ℕ} (L : List (Fin (2 * k) × PauliOp (Fin k)))
    (q : PauliOp (Fin k)) (hstrict : (L.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ L, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) :
    ((insertRefRow L q).map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ insertRefRow L q, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 := by
  induction L generalizing q with
  | nil =>
    simp only [insertRefRow]
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => simp
    | some cq =>
      exact ⟨List.pairwise_singleton _ _, fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact (firstLeadingCol_some_iff _ _).mp hfc⟩
  | cons hd rest ih =>
    rcases hd with ⟨c, r⟩
    have hr_lead := hlead (c, r) List.mem_cons_self
    have hrest_lead : ∀ p ∈ rest, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 :=
      fun p hp ↦ hlead p (List.mem_cons_of_mem _ hp)
    have hpw := List.pairwise_cons.mp hstrict
    have hrest_gt : ∀ p ∈ rest, c < p.1 := fun p hp ↦ hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only [insertRefRow]
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none => exact ⟨hstrict, hlead⟩
    | some cq =>
      dsimp only
      have hq_lead := (firstLeadingCol_some_iff _ _).mp hfc
      split_ifs with hlt heq
      · refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hstrict⟩, fun p hp ↦ ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlt
          · rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩; exact lt_trans hlt (hrest_gt p hp)
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hq_lead; exact hlead p hp']
      · subst heq
        obtain ⟨ih_pw, ih_ld⟩ := ih (r * q) hpw.2 hrest_lead
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih_pw⟩, fun p hp ↦ ?_⟩
        · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact insertRefRow_fst_gt rest (r * q) cq hrest_gt hrest_lead
            (fun cq' hrq ↦ leadingCol_mul_gt hr_lead hq_lead hrq) p hp
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hr_lead; exact ih_ld p hp']
      · obtain ⟨ih_pw, ih_ld⟩ := ih q hpw.2 hrest_lead
        have hlt_cq : c < cq := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih_pw⟩, fun p hp ↦ ?_⟩
        · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact insertRefRow_fst_gt rest q c hrest_gt hrest_lead
            (fun cq' hfc' ↦ by rw [hfc] at hfc'; cases hfc'; exact hlt_cq) p hp
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hr_lead; exact ih_ld p hp']

private lemma eq_one_of_firstLeadingCol_none {k : ℕ} {G : StabilizerCode (Fin k)}
    {q : PauliOp (Fin k)} (hq : q ∈ G.stabilizer)
    (hnone : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod = none) : q = 1 := by
  have hword0 : PauliWord.ofPauliOp q = 0 :=
    PauliWord.revbinZMod_injective k
      (((firstLeadingCol_none_iff _).mp hnone).trans (PauliWord.revbinZMod_zero k).symm)
  have hsigned : PauliWord.IsSignedWord q :=
    (PauliWord.isSignedWord_iff_mul_self_eq_one q).mpr (G.mul_self_eq_one hq)
  rw [PauliWord.isSignedWord_iff] at hsigned
  have hqeq := PauliWord.eq_phase_mul_word q
  rw [hword0, PauliWord.toPauliOp_zero, mul_one] at hqeq
  rcases hsigned with h0 | h2
  · rw [hqeq, h0]; ext <;> simp
  · exfalso; exact G.negOne_notMem (by rwa [hqeq, h2, ← PauliOp.negOne_def] at hq)

/-- `insertRefRow` preserves membership in a stabilizer code `G` and the generated subgroup. -/
theorem insertRefRow_closure {k : ℕ} {G : StabilizerCode (Fin k)}
    (L : List (Fin (2 * k) × PauliOp (Fin k))) (q : PauliOp (Fin k))
    (hL : ∀ p ∈ L, p.2 ∈ G.stabilizer) (hq : q ∈ G.stabilizer) :
    (∀ p ∈ insertRefRow L q, p.2 ∈ G.stabilizer) ∧
      Subgroup.closure {P | ∃ p ∈ insertRefRow L q, p.2 = P} =
        Subgroup.closure ({P | ∃ p ∈ L, p.2 = P} ∪ {q}) := by
  induction L generalizing q with
  | nil =>
    simp only [insertRefRow]
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none =>
      have hq1 := eq_one_of_firstLeadingCol_none hq hfc; subst hq1
      refine ⟨(fun _ h ↦ by cases h), le_antisymm
        ((Subgroup.closure_le _).mpr fun _ ⟨_, h, _⟩ ↦ by cases h)
        ((Subgroup.closure_le _).mpr fun P hP ↦ ?_)⟩
      rcases hP with ⟨_, hp, _⟩ | h1
      · cases hp
      · rw [Set.mem_singleton_iff.mp h1]; exact Subgroup.one_mem _
    | some cq =>
      refine ⟨fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hq, ?_⟩
      congr 1; ext P; simp [eq_comm]
  | cons hd rest ih =>
    rcases hd with ⟨c, r⟩
    have hr_mem : r ∈ G.stabilizer := hL (c, r) List.mem_cons_self
    have hrest_mem : ∀ p ∈ rest, p.2 ∈ G.stabilizer :=
      fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    simp only [insertRefRow]
    cases hfc : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod with
    | none =>
      have hq1 := eq_one_of_firstLeadingCol_none hq hfc; subst hq1
      refine ⟨hL, le_antisymm (Subgroup.closure_mono Set.subset_union_left) ?_⟩
      rw [Subgroup.closure_le]; rintro P (hP | h1)
      · exact Subgroup.subset_closure hP
      · rw [Set.mem_singleton_iff.mp h1]; exact Subgroup.one_mem _
    | some cq =>
      dsimp only
      split_ifs with hlt heq
      · refine ⟨fun p hp ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hq; exact hL p hp']
        · congr 1; ext P
          simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨p, rfl | hp', rfl⟩ <;> [exact Or.inr rfl; exact Or.inl ⟨p, hp', rfl⟩],
            by rintro (⟨p, hp', rfl⟩ | rfl) <;>
              [exact ⟨p, Or.inr hp', rfl⟩; exact ⟨_, Or.inl rfl, rfl⟩]⟩
      · obtain ⟨ih_mem, ih_cl⟩ := ih (r * q) hrest_mem (G.stabilizer.mul_mem hr_mem hq)
        refine ⟨fun p hp ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hr_mem; exact ih_mem p hp']
        · have hset_ins : {P | ∃ p ∈ (c, r) :: insertRefRow rest (r * q), p.2 = P} =
              {r} ∪ {P | ∃ p ∈ insertRefRow rest (r * q), p.2 = P} := by ext P; simp [eq_comm]
          have hset_L : ({P | ∃ p ∈ (c, r) :: rest, p.2 = P} ∪ {q}) =
              {r} ∪ ({P | ∃ p ∈ rest, p.2 = P} ∪ {q}) := by ext P; simp [eq_comm]
          rw [hset_ins, hset_L]
          refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
          · rintro P (rfl | hP); · exact Subgroup.subset_closure (Or.inl rfl)
            have hsub : Subgroup.closure ({P | ∃ p ∈ rest, p.2 = P} ∪ {r * q}) ≤
                Subgroup.closure ({r} ∪ ({P | ∃ p ∈ rest, p.2 = P} ∪ {q})) := by
              rw [Subgroup.closure_le]; rintro X (hX | hX)
              · exact Subgroup.subset_closure (Or.inr (Or.inl hX))
              · rw [Set.mem_singleton_iff.mp hX]
                exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
                  (Subgroup.subset_closure (Or.inr (Or.inr rfl)))
            exact hsub (ih_cl ▸ Subgroup.subset_closure hP)
          · rintro P (rfl | hP | hq_eq)
            · exact Subgroup.subset_closure (Or.inl rfl)
            · exact Subgroup.closure_mono Set.subset_union_right
                (ih_cl.symm ▸ Subgroup.subset_closure (Or.inl hP))
            · rw [Set.mem_singleton_iff.mp hq_eq]
              have hrq' := Subgroup.closure_mono (Set.subset_union_right (s := {r}))
                (ih_cl.symm ▸ Subgroup.subset_closure (Or.inr rfl))
              have hprod := Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl)) hrq'
              rwa [← mul_assoc, G.mul_self_eq_one hr_mem, one_mul] at hprod
      · obtain ⟨ih_mem, ih_cl⟩ := ih q hrest_mem hq
        refine ⟨fun p hp ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp' <;> [exact hr_mem; exact ih_mem p hp']
        · have hset_ins : {P | ∃ p ∈ (c, r) :: insertRefRow rest q, p.2 = P} =
              {r} ∪ {P | ∃ p ∈ insertRefRow rest q, p.2 = P} := by ext P; simp [eq_comm]
          have hset_L : ({P | ∃ p ∈ (c, r) :: rest, p.2 = P} ∪ {q}) =
              {r} ∪ ({P | ∃ p ∈ rest, p.2 = P} ∪ {q}) := by ext P; simp [eq_comm]
          rw [hset_ins, hset_L]
          refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
          · rintro P (rfl | hP); · exact Subgroup.subset_closure (Or.inl rfl)
            exact Subgroup.closure_mono Set.subset_union_right (ih_cl ▸ Subgroup.subset_closure hP)
          · rintro P (rfl | hP); · exact Subgroup.subset_closure (Or.inl rfl)
            exact Subgroup.closure_mono Set.subset_union_right
              (ih_cl.symm ▸ Subgroup.subset_closure hP)

/-- **Full single-child REF stabilizer-finding algorithm (`main.tex` lines 674, 717–722, 737–743)**:
wraps `findStabGensSingleChildRef` with a final single-row REF insertion pass (`insertRefRow`)
for the at most one `eq:xcase` generator, returning a single REF generating list. -/
def findStabGensSingleChild {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (α : ℂ) (A : PauliWord n) : List (Fin (2 * (n + 1)) × PauliOp (Fin (n + 1))) :=
  let res := findStabGensSingleChildRef S₀ α A
  match res.2 with | none => res.1 | some q => insertRefRow res.1 q

/-- Exact number of row multiplications in the REF insertion pass of `findStabGensSingleChild`. -/
def findStabGensSingleChildInsertOps {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (α : ℂ) (A : PauliWord n) : ℕ :=
  let res := findStabGensSingleChildRef S₀ α A
  match res.2 with | none => 0 | some q => insertRefRowOps res.1 q

/-- Equation lemma for `findStabGensSingleChild` when a second generator is returned. -/
theorem findStabGensSingleChild_of_some {n : ℕ} (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (α : ℂ) (A : PauliWord n) {q : PauliOp (Fin (n + 1))}
    (hq : (findStabGensSingleChildRef S₀ α A).2 = some q) :
    findStabGensSingleChild S₀ α A = insertRefRow (findStabGensSingleChildRef S₀ α A).1 q := by
  cases A; simp [findStabGensSingleChild, hq]

/-- Equation lemma for `findStabGensSingleChildInsertOps` when a second generator is returned. -/
theorem findStabGensSingleChildInsertOps_of_some {n : ℕ}
    (S₀ : List (Fin (2 * n) × PauliOp (Fin n))) (α : ℂ) (A : PauliWord n)
    {q : PauliOp (Fin (n + 1))} (hq : (findStabGensSingleChildRef S₀ α A).2 = some q) :
    findStabGensSingleChildInsertOps S₀ α A =
      insertRefRowOps (findStabGensSingleChildRef S₀ α A).1 q := by
  cases A; simp [findStabGensSingleChildInsertOps, hq]

/-- **Full correctness & complexity of `findStabGensSingleChild` (`main.tex` lines 739–743)**:
returns an REF generating list `out` of length `≤ n + 1` for `Stab(|0⟩⊗|φ₀⟩ + |1⟩⊗α A|φ₀⟩)`,
performing `≤ S₀.length ≤ n` row multiplications ($O(n \lvert S_0\rvert) \le O(n^2)$ bit ops). -/
theorem findStabGensSingleChild_correct {n : ℕ} {φ₀ : QubitHilbert (Fin n)} (hφ₀ : φ₀ ≠ 0)
    (α : ℂ) (A : PauliWord n) (S₀ : List (Fin (2 * n) × PauliOp (Fin n)))
    (hstrict : (S₀.map Prod.fst).Pairwise (· < ·))
    (hlead : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hgen₀ : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = stateStabilizer φ₀) :
    let out := findStabGensSingleChild S₀ α A
    (out.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ out, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
    out.length ≤ n + 1 ∧ findStabGensSingleChildInsertOps S₀ α A ≤ n ∧
    Subgroup.closure {P | ∃ p ∈ out, p.2 = P} =
      stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀)) := by
  dsimp only
  set φ := shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₀)
  have hφ_ne : φ ≠ 0 := (shannonVec_ne_zero_iff _ _).mpr (Or.inl hφ₀)
  obtain ⟨href_pw, href_ld, hlen_nz, hgen_ref⟩ :=
    findStabGensSingleChildRef_correct hφ₀ α A S₀ hstrict hlead hgen₀
  have hS₀_le : S₀.length ≤ n :=
    (singleChildMinimize_correct (G₀ := stateStabilizerCode φ₀ hφ₀) S₀ 0 hstrict hlead
      (hgen₀.trans (stateStabilizerCode_stabilizer φ₀ hφ₀).symm)).2.2.1
  by_cases hα : α = 0
  · subst hα
    have hres_fst : (findStabGensSingleChildRef S₀ 0 A).1.length = S₀.length + 1 := by
      simp [findStabGensSingleChildRef]
    have hres_snd : (findStabGensSingleChildRef S₀ 0 A).2 = none := by
      simp [findStabGensSingleChildRef]
    simp only [findStabGensSingleChild, findStabGensSingleChildInsertOps, hres_snd]
    exact ⟨href_pw, href_ld, by omega, Nat.zero_le n, by simpa [hres_snd] using hgen_ref⟩
  · have hres1_le : (findStabGensSingleChildRef S₀ α A).1.length ≤ n := hlen_nz hα
    cases hopt : (findStabGensSingleChildRef S₀ α A).2 with
    | none =>
      simp only [findStabGensSingleChild, findStabGensSingleChildInsertOps, hopt]
      exact ⟨href_pw, href_ld, by omega, Nat.zero_le n, by simpa [hopt] using hgen_ref⟩
    | some q =>
      simp only [findStabGensSingleChild, findStabGensSingleChildInsertOps, hopt]
      have hG_code : stateStabilizer φ = (stateStabilizerCode φ hφ_ne).stabilizer :=
        (stateStabilizerCode_stabilizer φ hφ_ne).symm
      have hres1_mem : ∀ p ∈ (findStabGensSingleChildRef S₀ α A).1,
          p.2 ∈ (stateStabilizerCode φ hφ_ne).stabilizer := fun p hp ↦
        hG_code ▸ hgen_ref ▸ Subgroup.subset_closure (Or.inl ⟨p, hp, rfl⟩)
      have hq_mem : q ∈ (stateStabilizerCode φ hφ_ne).stabilizer :=
        hG_code ▸ hgen_ref ▸ Subgroup.subset_closure (Or.inr hopt)
      obtain ⟨hins_pw, hins_ld⟩ := insertRefRow_ref _ q href_pw href_ld
      obtain ⟨_, hins_cl⟩ := insertRefRow_closure _ q hres1_mem hq_mem
      have hins_len := insertRefRow_length_le (findStabGensSingleChildRef S₀ α A).1 q
      have hops_le := insertRefRowOps_le (findStabGensSingleChildRef S₀ α A).1 q
      refine ⟨hins_pw, hins_ld, le_trans hins_len (by omega), le_trans hops_le hres1_le, ?_⟩
      rw [hins_cl, ← hgen_ref]; congr 1; ext P; simp [hopt]

/-- Convert any list `L` of stabilizers of a stabilizer code `G` into REF using `insertRefRow`
(`main.tex` line 737). -/
def listToRef {k : ℕ} (L : List (PauliOp (Fin k))) : List (Fin (2 * k) × PauliOp (Fin k)) :=
  L.foldl insertRefRow []

theorem listToRef_correct {k : ℕ} {G : StabilizerCode (Fin k)} (L : List (PauliOp (Fin k)))
    (hL : ∀ P ∈ L, P ∈ G.stabilizer) :
    ((listToRef L).map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ listToRef L, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
    Subgroup.closure {P | ∃ p ∈ listToRef L, p.2 = P} = Subgroup.closure {P | P ∈ L} := by
  have hfold : ∀ (acc : List (Fin (2 * k) × PauliOp (Fin k))) (l : List (PauliOp (Fin k))),
      (acc.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ acc, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) →
      (∀ p ∈ acc, p.2 ∈ G.stabilizer) → (∀ P ∈ l, P ∈ G.stabilizer) →
      ((l.foldl insertRefRow acc).map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ l.foldl insertRefRow acc, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
      Subgroup.closure {P | ∃ p ∈ l.foldl insertRefRow acc, p.2 = P} =
        Subgroup.closure ({P | ∃ p ∈ acc, p.2 = P} ∪ {P | P ∈ l}) := by
    intro acc l
    induction l generalizing acc with
    | nil => intro hpw hld _ _; exact ⟨hpw, hld, by simp⟩
    | cons a t ih =>
      intro hpw hld hacc hl
      obtain ⟨hpw', hld'⟩ := insertRefRow_ref acc a hpw hld
      obtain ⟨hmem', hcl'⟩ := insertRefRow_closure acc a hacc (hl a List.mem_cons_self)
      obtain ⟨ih_pw, ih_ld, ih_cl⟩ := ih (insertRefRow acc a) hpw' hld' hmem'
        fun P hP ↦ hl P (List.mem_cons_of_mem _ hP)
      refine ⟨ih_pw, ih_ld, ?_⟩
      rw [List.foldl_cons, ih_cl]
      refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
      · rintro P (hP | hP)
        · exact Subgroup.closure_mono (Set.union_subset_union_right _ fun X hX ↦
              Set.mem_singleton_iff.mp hX ▸ List.mem_cons_self) (hcl' ▸ Subgroup.subset_closure hP)
        · exact Subgroup.subset_closure (Or.inr (List.mem_cons_of_mem _ hP))
      · rintro P (hP | hP)
        · exact Subgroup.closure_mono Set.subset_union_left
            (hcl'.symm ▸ Subgroup.subset_closure (Or.inl hP))
        · rcases List.mem_cons.mp hP with rfl | hPt
          · exact Subgroup.closure_mono Set.subset_union_left
              (hcl'.symm ▸ Subgroup.subset_closure (Or.inr rfl))
          · exact Subgroup.subset_closure (Or.inr hPt)
  simpa [listToRef] using hfold [] L List.Pairwise.nil (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) hL

/-- **Two-child REF stabilizer-finding algorithm (`main.tex` line 737)**:
reduces the output of `findStabGensTwoChild` to row-echelon form (`listToRef`). -/
def findStabGensTwoChildRef {n : ℕ} (S₀ S₁ : List (PauliOp (Fin n))) (α : ℂ)
    (A : PauliWord n) (sameChild : Bool) :
    List (Fin (2 * (n + 1)) × PauliOp (Fin (n + 1))) :=
  listToRef (findStabGensTwoChild S₀ S₁ α A sameChild)

theorem findStabGensTwoChildRef_correct {n : ℕ} {φ₀ φ₁ : QubitHilbert (Fin n)}
    (hφ₀ : φ₀ ≠ 0) (hφ₁ : φ₁ ≠ 0) (hcan : PauliLim.PauliEquiv φ₀ φ₁ → φ₀ = φ₁)
    (α : ℂ) (A : PauliWord n) {S₀ S₁ : List (PauliOp (Fin n))}
    (hgen₀ : Subgroup.closure {s | s ∈ S₀} = stateStabilizer φ₀)
    (hgen₁ : Subgroup.closure {s | s ∈ S₁} = stateStabilizer φ₁) :
    let out := findStabGensTwoChildRef S₀ S₁ α A (decide (φ₀ = φ₁))
    (out.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ out, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
    Subgroup.closure {P | ∃ p ∈ out, p.2 = P} =
      stateStabilizer (shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)) := by
  dsimp only
  set φ := shannonVec φ₀ ((⟨α, A⟩ : PauliLim n).toLin φ₁)
  have hφ_ne : φ ≠ 0 := (shannonVec_ne_zero_iff _ _).mpr (Or.inl hφ₀)
  have h2 := findStabGensTwoChild_correct hφ₀ hφ₁ hcan α A hgen₀ hgen₁
  have hmem : ∀ P ∈ findStabGensTwoChild S₀ S₁ α A (decide (φ₀ = φ₁)),
      P ∈ (stateStabilizerCode φ hφ_ne).stabilizer := fun P hP ↦
    (stateStabilizerCode_stabilizer φ hφ_ne).symm ▸ h2 ▸ Subgroup.subset_closure hP
  obtain ⟨hpw, hld, hcl⟩ := listToRef_correct _ hmem
  exact ⟨hpw, hld, hcl.trans h2⟩

end Papers.arxiv_2606_24789
