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

public import Papers.arxiv_2606_24789.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# High Determinism Minimization, Appendix A, and Pauli Equivalence (`arXiv:2606.24789`)

This module formalizes Section 3.1 (`sec:hd-problem-statement`), the single-child simplification of
Section 3.2 (`main.tex` lines 628–632), and Appendix A (`sec:gbh-proof`, `main.tex` lines 881–918)
of *Faster algorithm for achieving minimal-size quantum decision diagrams* (`arXiv:2606.24789`).

## Main definitions

* `Papers.arxiv_2606_24789.ucanTerm`: the candidate high edge label
  `(-1)^s · β^{(-1)^x} · g B h` in Eq. (1) (`eq:ucan`).
* `Papers.arxiv_2606_24789.IsUcanMinimizer`: optimality predicate for `(g, h, s, x)` attaining
  the minimum in Eq. (1) (`eq:ucan`).

## Main results

* `Papers.arxiv_2606_24789.gbh_eq_pm_of_word_eq` and
  `Papers.arxiv_2606_24789.gbh_eq_pm_of_isUcanMinimizer` (Appendix A, `sec:gbh-proof`):
  any two tuples with the same Pauli word (in particular any two Eq. (1) minimizers) satisfy
  $g B h = \pm g' B h'$.
* `Papers.arxiv_2606_24789.greedy_minimization_achieves_ucan` (Section 3.1, lines 538–545):
  minimizing $\mathsf{word}(g B h)$ first and then minimizing the scalar over $(s, x)$ achieves
  the exact global minimum of Eq. (1).
* `Papers.arxiv_2606_24789.shannonVec_eq_pauli_mul_ucan` and
  `Papers.arxiv_2606_24789.ucan_eq_pauli_mul_shannonVec` (Eq. (2), `eq:xzgmin`, repaired):
  $\lvert u\rangle = (X \otimes \beta B)^x (Z^s \otimes g) \lvert u_{\mathrm{can}}\rangle$ and
  $\lvert u_{\mathrm{can}}\rangle = (Z^s \otimes g) (X \otimes \beta^{-1} B)^x \lvert u\rangle$.
* `Papers.arxiv_2606_24789.eq_xzgmin_literal_counterexample`: concrete 1-qubit counterexample
  showing that the literal swapped direction in printed Eq. (2) (`main.tex:493`) fails when
  $x = 1$ and $\lvert\beta\rvert \neq 1$.
* `Papers.arxiv_2606_24789.singleChild_min_word_iff` (Section 3.2, lines 628–632):
  when $G_0 = G_1$, minimizing $\mathsf{word}(g B h)$ over $g, h \in G_0$ reduces to minimizing
  $\mathsf{word}(B h)$ over $h \in G_0$.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding

namespace Papers.arxiv_2606_24789

/-! ### 1. High determinism candidate set and minimizers (Eq. (1), `eq:ucan`) -/

/-- Candidate high edge label `(-1)^s · β^{(-1)^x} · g B h` in Eq. (1) (`eq:ucan`, `main.tex:487`).
-/
def ucanTerm {n : ℕ} (β : ℂ) (B : PauliWord n) (g h : PauliOp (Fin n)) (s x : Bool) :
    PauliLim n :=
  ((if s then (-1 : ℂ) else 1) * (if x then β⁻¹ else β)) •
    PauliLim.ofPauliOp (g * B.toPauliOp * h)

theorem ucanTerm_eq {n : ℕ} (β : ℂ) (B : PauliWord n) (g h : PauliOp (Fin n)) (s x : Bool) :
    ucanTerm β B g h s x =
      ((if s then (-1 : ℂ) else 1) * (if x then β⁻¹ else β)) •
        PauliLim.ofPauliOp (g * B.toPauliOp * h) := by rfl

@[simp] theorem word_ucanTerm {n : ℕ} (β : ℂ) (B : PauliWord n) (g h : PauliOp (Fin n))
    (s x : Bool) :
    (ucanTerm β B g h s x).word = PauliWord.ofPauliOp (g * B.toPauliOp * h) := by
  cases B; rw [ucanTerm, PauliLim.word_smul, PauliLim.word_ofPauliOp]

@[simp] theorem scalar_ucanTerm {n : ℕ} (β : ℂ) (B : PauliWord n) (g h : PauliOp (Fin n))
    (s x : Bool) :
    (ucanTerm β B g h s x).scalar =
      ((if s then (-1 : ℂ) else 1) * (if x then β⁻¹ else β)) *
        Complex.I ^ (PauliWord.localPhase (g * B.toPauliOp * h)).val := by
  cases B; rw [ucanTerm, PauliLim.scalar_smul, PauliLim.scalar_ofPauliOp]

theorem ucanTerm_negOne_mul {n : ℕ} (β : ℂ) (B : PauliWord n) (g h g' h' : PauliOp (Fin n))
    (s x : Bool) (hneg : g * B.toPauliOp * h = PauliOp.negOne * (g' * B.toPauliOp * h')) :
    ucanTerm β B g h s x = ucanTerm β B g' h' (!s) x := by
  have hL : PauliLim.ofPauliOp (g * B.toPauliOp * h) =
      (-1 : ℂ) • PauliLim.ofPauliOp (g' * B.toPauliOp * h') := by
    apply PauliLim.eq_of_toMatrix_eq
    · exact PauliLim.scalar_ofPauliOp_ne_zero _
    · rw [PauliLim.scalar_smul]
      exact mul_ne_zero (by norm_num) (PauliLim.scalar_ofPauliOp_ne_zero _)
    · rw [PauliLim.toMatrix_ofPauliOp, PauliLim.toMatrix_smul, PauliLim.toMatrix_ofPauliOp,
        hneg, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, neg_one_smul, neg_mul, one_mul]
  unfold ucanTerm
  rw [hL, PauliLim.smul_smul_pauliLim]
  congr 1
  cases s <;> cases x <;> simp

/-- Predicate asserting that `(g, h, s, x)` attains the minimum of Eq. (1) (`eq:ucan`,
`main.tex:487`) over stabilizer groups `G₀, G₁`, with `x = false` enforced when
`sameChild = false`. -/
def IsUcanMinimizer {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) (β : ℂ) (B : PauliWord n)
    (sameChild : Bool) (g h : PauliOp (Fin n)) (s x : Bool) : Prop :=
  g ∈ G₀.stabilizer ∧ h ∈ G₁.stabilizer ∧ (sameChild = false → x = false) ∧
    ∀ g' ∈ G₀.stabilizer, ∀ h' ∈ G₁.stabilizer, ∀ s' x' : Bool,
      (sameChild = false → x' = false) →
      ucanTerm β B g h s x ≤ ucanTerm β B g' h' s' x'

theorem isUcanMinimizer_iff {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) (β : ℂ) (B : PauliWord n)
    (sameChild : Bool) (g h : PauliOp (Fin n)) (s x : Bool) :
    IsUcanMinimizer G₀ G₁ β B sameChild g h s x ↔
      g ∈ G₀.stabilizer ∧ h ∈ G₁.stabilizer ∧ (sameChild = false → x = false) ∧
        ∀ g' ∈ G₀.stabilizer, ∀ h' ∈ G₁.stabilizer, ∀ s' x' : Bool,
          (sameChild = false → x' = false) →
          ucanTerm β B g h s x ≤ ucanTerm β B g' h' s' x' := ⟨id, id⟩

/-- Existence of a minimizer for Eq. (1) (`eq:ucan`), since the search space is finite and
nonempty (containing `(1, 1, false, false)`). -/
theorem exists_isUcanMinimizer {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) (β : ℂ)
    (B : PauliWord n) (sameChild : Bool) :
    ∃ g h s x, IsUcanMinimizer G₀ G₁ β B sameChild g h s x := by
  classical
  let dom : Finset (PauliOp (Fin n) × PauliOp (Fin n) × Bool × Bool) :=
    Finset.univ.filter fun t ↦
      t.1 ∈ G₀.stabilizer ∧ t.2.1 ∈ G₁.stabilizer ∧ (sameChild = false → t.2.2.2 = false)
  have hne : dom.Nonempty := by
    refine ⟨(1, 1, false, false), ?_⟩
    simp [dom, G₀.stabilizer.one_mem, G₁.stabilizer.one_mem]
  obtain ⟨t, ht_mem, ht_min⟩ :=
    Finset.exists_min_image dom (fun t ↦ ucanTerm β B t.1 t.2.1 t.2.2.1 t.2.2.2) hne
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
  refine ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, ht_mem.1, ht_mem.2.1, ht_mem.2.2, ?_⟩
  intro g' hg' h' hh' s' x' hx'
  exact ht_min (g', h', s', x') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg', hh', hx'⟩)

/-- Any two minimizers of Eq. (1) achieve the exact same Pauli-LIM value. -/
theorem ucanTerm_eq_of_isUcanMinimizer {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {β : ℂ}
    {B : PauliWord n} {sameChild : Bool} {g h g' h' : PauliOp (Fin n)} {s x s' x' : Bool}
    (h1 : IsUcanMinimizer G₀ G₁ β B sameChild g h s x)
    (h2 : IsUcanMinimizer G₀ G₁ β B sameChild g' h' s' x') :
    ucanTerm β B g h s x = ucanTerm β B g' h' s' x' :=
  le_antisymm (h1.2.2.2 g' h2.1 h' h2.2.1 s' x' h2.2.2.1)
    (h2.2.2.2 g h1.1 h h1.2.1 s x h1.2.2.1)

/-! ### 2. Appendix A (`sec:gbh-proof`): Minimizer form $g B h = \pm g' B h'$ -/

private lemma scalar_mul_comm {n : ℕ} (α : ZMod 4) (P : PauliOp (Fin n)) :
    PauliOp.mk α 0 0 * P = P * PauliOp.mk α 0 0 := by
  ext q <;> simp [add_comm]

private lemma scalar_mul_scalar {n : ℕ} (α β : ZMod 4) :
    (PauliOp.mk (ι := Fin n) α 0 0) * PauliOp.mk β 0 0 = PauliOp.mk (α + β) 0 0 := by
  ext q <;> simp

private lemma pauliOp_mk_zero_eq_one {n : ℕ} : (PauliOp.mk (ι := Fin n) 0 0 0) = 1 := by
  ext q <;> simp

private lemma ofPauliOp_mk_scalar {n : ℕ} (c : ZMod 4) :
    PauliWord.ofPauliOp (PauliOp.mk (ι := Fin n) c 0 0) = 0 := by
  ext q <;> simp

/-- **Appendix A (`sec:gbh-proof`, `main.tex` lines 884–918)**: For any stabilizer groups
$G_0, G_1$, Pauli word $B$, and elements $g, g' \in G_0$, $h, h' \in G_1$ with
$\mathsf{word}(g B h) = \mathsf{word}(g' B h')$, we have $g B h = \pm g' B h'$. -/
theorem gbh_eq_pm_of_word_eq {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n)) (B : PauliWord n)
    {g g' h h' : PauliOp (Fin n)} (hg : g ∈ G₀.stabilizer) (hg' : g' ∈ G₀.stabilizer)
    (hh : h ∈ G₁.stabilizer) (hh' : h' ∈ G₁.stabilizer)
    (hword : PauliWord.ofPauliOp (g * B.toPauliOp * h) =
      PauliWord.ofPauliOp (g' * B.toPauliOp * h')) :
    g * B.toPauliOp * h = g' * B.toPauliOp * h' ∨
      g * B.toPauliOp * h = PauliOp.negOne * (g' * B.toPauliOp * h') := by
  set P := g * B.toPauliOp * h
  set Q := g' * B.toPauliOp * h'
  set α : ZMod 4 := P.phase - Q.phase
  have hPQ : P = PauliOp.mk α 0 0 * Q := by
    ext q
    · simp [α]
    · have hx := congrFun (congrArg PauliWord.xVec hword) q
      simpa using hx
    · have hz := congrFun (congrArg PauliWord.zVec hword) q
      simpa using hz
  -- Multiply on left by g' and right by h' * B, using g'^2 = h'^2 = B^2 = 1
  have hg'2 : g' * g' = 1 := G₀.mul_self_eq_one hg'
  have hh'2 : h' * h' = 1 := G₁.mul_self_eq_one hh'
  have hB2 : B.toPauliOp * B.toPauliOp = 1 := B.toPauliOp_mul_self
  have hstep1 : (g' * g) * B.toPauliOp * (h * h') * B.toPauliOp = PauliOp.mk α 0 0 := by
    calc (g' * g) * B.toPauliOp * (h * h') * B.toPauliOp
        = g' * P * h' * B.toPauliOp := by simp only [P, mul_assoc]
      _ = g' * (PauliOp.mk α 0 0 * Q) * h' * B.toPauliOp := by rw [hPQ]
      _ = PauliOp.mk α 0 0 * (g' * (g' * B.toPauliOp * h') * h' * B.toPauliOp) := by
          simp only [Q, mul_assoc]
          rw [← mul_assoc g' (PauliOp.mk α 0 0), ← scalar_mul_comm α g', mul_assoc]
      _ = PauliOp.mk α 0 0 := by
          have hcancel : g' * (g' * B.toPauliOp * h') * h' * B.toPauliOp = 1 := by
            calc g' * (g' * B.toPauliOp * h') * h' * B.toPauliOp
                = (g' * g') * B.toPauliOp * (h' * h') * B.toPauliOp := by simp only [mul_assoc]
              _ = B.toPauliOp * B.toPauliOp := by rw [hg'2, hh'2, one_mul, mul_one]
              _ = 1 := hB2
          rw [hcancel, mul_one]
  -- Commute B past (h * h') up to sign σ ∈ {1, -1} (Eq. (6), eq:pmgprimeg)
  set σ : ZMod 4 := if PauliOp.symplecticInner B.toPauliOp.symplecticVec
      (h * h').symplecticVec = 0 then 0 else 2
  have hσ_cases : σ = 0 ∨ σ = 2 := by unfold σ; split_ifs <;> simp
  have hcommB : B.toPauliOp * (h * h') = PauliOp.mk σ 0 0 * ((h * h') * B.toPauliOp) := by
    have hc := pauliOp_mul_comm_sign B.toPauliOp (h * h')
    unfold σ
    split_ifs at hc ⊢
    · rw [pauliOp_mk_zero_eq_one, one_mul]; simpa using hc
    · rw [← PauliOp.negOne_def]; exact hc
  have hstep2 : PauliOp.mk σ 0 0 * ((g' * g) * (h * h')) = PauliOp.mk α 0 0 := by
    calc PauliOp.mk σ 0 0 * ((g' * g) * (h * h'))
        = PauliOp.mk σ 0 0 * ((g' * g) * ((h * h') * (B.toPauliOp * B.toPauliOp))) := by
          rw [hB2, mul_one]
      _ = (g' * g) * (PauliOp.mk σ 0 0 * ((h * h') * B.toPauliOp)) * B.toPauliOp := by
          rw [← mul_assoc (PauliOp.mk σ 0 0) (g' * g), scalar_mul_comm σ (g' * g)]
          simp only [mul_assoc]
      _ = (g' * g) * B.toPauliOp * (h * h') * B.toPauliOp := by
          rw [← hcommB]; simp only [mul_assoc]
      _ = PauliOp.mk α 0 0 := hstep1
  -- Hence word(g' * g) = word(h * h')
  have hW_eq : PauliWord.ofPauliOp (g' * g) = PauliWord.ofPauliOp (h * h') := by
    have h0 : PauliWord.ofPauliOp (PauliOp.mk σ 0 0 * ((g' * g) * (h * h'))) =
        PauliWord.ofPauliOp (PauliOp.mk α 0 0) := congrArg PauliWord.ofPauliOp hstep2
    have hsum0 : PauliWord.ofPauliOp (g' * g) + PauliWord.ofPauliOp (h * h') = 0 := by
      simpa [PauliWord.ofPauliOp_mul, ofPauliOp_mk_scalar] using h0
    calc PauliWord.ofPauliOp (g' * g)
        = PauliWord.ofPauliOp (g' * g) + PauliWord.ofPauliOp (h * h') +
            PauliWord.ofPauliOp (h * h') := by
          rw [add_assoc, PauliWord.add_self, add_zero]
      _ = PauliWord.ofPauliOp (h * h') := by rw [hsum0, zero_add]
  -- Both g' * g and h * h' are stabilizers, so their localPhase is 0 or 2
  have hgg_sign : PauliWord.localPhase (g' * g) = 0 ∨ PauliWord.localPhase (g' * g) = 2 :=
    (PauliWord.isSignedWord_iff _).mp <|
      (PauliWord.isSignedWord_iff_mul_self_eq_one _).mpr
        (G₀.mul_self_eq_one (G₀.stabilizer.mul_mem hg' hg))
  have hhh_sign : PauliWord.localPhase (h * h') = 0 ∨ PauliWord.localPhase (h * h') = 2 :=
    (PauliWord.isSignedWord_iff _).mp <|
      (PauliWord.isSignedWord_iff_mul_self_eq_one _).mpr
        (G₁.mul_self_eq_one (G₁.stabilizer.mul_mem hh hh'))
  set W := PauliWord.ofPauliOp (g' * g)
  set β₀ := PauliWord.localPhase (g' * g)
  set β₁ := PauliWord.localPhase (h * h')
  have hgg_eq : g' * g = PauliOp.mk β₀ 0 0 * W.toPauliOp := PauliWord.eq_phase_mul_word (g' * g)
  have hhh_eq : h * h' = PauliOp.mk β₁ 0 0 * W.toPauliOp := by
    have h0 := PauliWord.eq_phase_mul_word (h * h')
    rw [← hW_eq] at h0
    exact h0
  have hprod : (g' * g) * (h * h') = PauliOp.mk (β₀ + β₁) 0 0 := by
    calc (g' * g) * (h * h')
        = (PauliOp.mk β₀ 0 0 * W.toPauliOp) * (PauliOp.mk β₁ 0 0 * W.toPauliOp) := by
          rw [hgg_eq, hhh_eq]
      _ = (PauliOp.mk β₀ 0 0 * PauliOp.mk β₁ 0 0) * (W.toPauliOp * W.toPauliOp) := by
          rw [mul_assoc, ← mul_assoc W.toPauliOp, ← scalar_mul_comm β₁ W.toPauliOp, mul_assoc,
            ← mul_assoc]
      _ = PauliOp.mk (β₀ + β₁) 0 0 := by
          rw [W.toPauliOp_mul_self, mul_one, scalar_mul_scalar]
  rw [hprod, scalar_mul_scalar] at hstep2
  have hα_eq : α = σ + β₀ + β₁ := by
    have hph := congrArg PauliOp.phase hstep2
    simpa [add_assoc] using hph.symm
  have hα_cases : α = 0 ∨ α = 2 := by
    rw [hα_eq]
    rcases hσ_cases with hσ | hσ <;> rcases hgg_sign with h1 | h1 <;>
      rcases hhh_sign with h2 | h2 <;> rw [hσ, h1, h2] <;> decide
  rcases hα_cases with h0 | h2
  · left; rw [hPQ, h0, pauliOp_mk_zero_eq_one, one_mul]
  · right; rw [hPQ, h2, ← PauliOp.negOne_def]

/-- **Appendix A corollary (`sec:gbh-proof`, `main.tex` lines 886–887)**:
Any two Eq. (1) minimizers `(g, h, s, x)` and `(g', h', s', x')` satisfy $g B h = \pm g' B h'$. -/
theorem gbh_eq_pm_of_isUcanMinimizer {n : ℕ} {G₀ G₁ : StabilizerCode (Fin n)} {β : ℂ}
    {B : PauliWord n} {sameChild : Bool} {g h g' h' : PauliOp (Fin n)} {s x s' x' : Bool}
    (h1 : IsUcanMinimizer G₀ G₁ β B sameChild g h s x)
    (h2 : IsUcanMinimizer G₀ G₁ β B sameChild g' h' s' x') :
    g * B.toPauliOp * h = g' * B.toPauliOp * h' ∨
      g * B.toPauliOp * h = PauliOp.negOne * (g' * B.toPauliOp * h') := by
  have heq : ucanTerm β B g h s x = ucanTerm β B g' h' s' x' :=
    ucanTerm_eq_of_isUcanMinimizer h1 h2
  have hword : PauliWord.ofPauliOp (g * B.toPauliOp * h) =
      PauliWord.ofPauliOp (g' * B.toPauliOp * h') := by
    simpa [word_ucanTerm] using congrArg PauliLim.word heq
  exact gbh_eq_pm_of_word_eq G₀ G₁ B h1.1 h2.1 h1.2.1 h2.2.1 hword

/-! ### 3. Greedy two-step minimization theorem (Section 3.1, lines 538–545) -/

/-- **Greedy minimization theorem (`main.tex` lines 538–545)**:
If `(g₀, h₀)` minimizes `toLex (ofPauliOp (g * B * h)).revbin` over `g ∈ G₀, h ∈ G₁`, and
`(s₀, x₀)` minimizes `ucanTerm β B g₀ h₀ s x` over `s` and allowed `x`, then `(g₀, h₀, s₀, x₀)`
attains the global minimum of Eq. (1) (`eq:ucan`). -/
theorem greedy_minimization_achieves_ucan {n : ℕ} (G₀ G₁ : StabilizerCode (Fin n))
    (β : ℂ) (B : PauliWord n) (sameChild : Bool)
    {g₀ h₀ : PauliOp (Fin n)} (hg₀ : g₀ ∈ G₀.stabilizer) (hh₀ : h₀ ∈ G₁.stabilizer)
    (hword_min : ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₁.stabilizer,
      toLex (PauliWord.ofPauliOp (g₀ * B.toPauliOp * h₀)).revbin ≤
        toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin)
    {s₀ x₀ : Bool} (hx₀ : sameChild = false → x₀ = false)
    (hscalar_min : ∀ s x : Bool, (sameChild = false → x = false) →
      ucanTerm β B g₀ h₀ s₀ x₀ ≤ ucanTerm β B g₀ h₀ s x) :
    IsUcanMinimizer G₀ G₁ β B sameChild g₀ h₀ s₀ x₀ := by
  refine ⟨hg₀, hh₀, hx₀, ?_⟩
  intro g hg h hh s x hx
  have hle := hword_min g hg h hh
  by_cases heq : toLex (PauliWord.ofPauliOp (g₀ * B.toPauliOp * h₀)).revbin =
      toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin
  · have hweq : PauliWord.ofPauliOp (g₀ * B.toPauliOp * h₀) =
        PauliWord.ofPauliOp (g * B.toPauliOp * h) :=
      PauliWord.revbin_injective n (congrArg ofLex heq)
    rcases gbh_eq_pm_of_word_eq G₀ G₁ B hg₀ hg hh₀ hh hweq with hsame | hneg
    · have hterm : ucanTerm β B g h s x = ucanTerm β B g₀ h₀ s x := by
        unfold ucanTerm; rw [hsame]
      rw [hterm]
      exact hscalar_min s x hx
    · have hneg' : g * B.toPauliOp * h = PauliOp.negOne * (g₀ * B.toPauliOp * h₀) := by
        rw [hneg, ← mul_assoc]
        have hnn : (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
          ext q
          · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
              Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
              add_zero, PauliOp.phase_one]
            decide
          · simp
          · simp
        rw [hnn, one_mul]
      rw [ucanTerm_negOne_mul β B g h g₀ h₀ s x hneg']
      exact hscalar_min (!s) x hx
  · apply PauliLim.le_of_components
    · simpa [word_ucanTerm] using hle
    · intro hweq'; exfalso; exact heq (by simpa [word_ucanTerm] using hweq')
    · intro hweq' _; exfalso; exact heq (by simpa [word_ucanTerm] using hweq')

/-! ### 4. Pauli equivalence of $u$ and $u_{\mathrm{can}}$ (Eq. (2), `eq:xzgmin`) -/

/-- Exact Pauli-equivalence identity connecting `u` and `u_can` (repaired Eq. (2), `main.tex:493`):
$\lvert u\rangle = (X \otimes \beta B)^x \cdot (Z^s \otimes g) \lvert u_{\mathrm{can}}\rangle$. -/
theorem shannonVec_eq_pauli_mul_ucan {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) (β : ℂ)
    (B : PauliWord n) {g h : PauliOp (Fin n)} (hg : g ∈ stateStabilizer ψ₀)
    (hh : h ∈ stateStabilizer ψ₁) (hψ₀ : ψ₀ ≠ 0) (s x : Bool)
    (hx : x = true → ψ₀ = ψ₁ ∧ β ≠ 0) :
    shannonVec ψ₀ ((⟨β, B⟩ : PauliLim n).toLin ψ₁) =
      (if x then consPauliLim 1 0 ⟨β, B⟩ else 1).toLin
        ((consPauliOp 0 (if s then 1 else 0) g).toLin
          (shannonVec ψ₀ ((ucanTerm β B g h s x).toLin ψ₁))) := by
  have hg_fix : g.toLin ψ₀ = ψ₀ := mem_stateStabilizer_iff.mp hg
  have hh_fix : h.toLin ψ₁ = ψ₁ := mem_stateStabilizer_iff.mp hh
  have hg2 : g * g = 1 :=
    (stateStabilizerCode ψ₀ hψ₀).mul_self_eq_one
      (by rwa [stateStabilizerCode_stabilizer])
  have hg_inv : g.toLin (g.toLin (B.toPauliOp.toLin ψ₁)) = B.toPauliOp.toLin ψ₁ := by
    change (g.toLin ∘ₗ g.toLin) (B.toPauliOp.toLin ψ₁) = B.toPauliOp.toLin ψ₁
    rw [← PauliOp.toLin_mul, hg2, PauliOp.toLin_one, LinearMap.id_apply]
  have hucan_act : (ucanTerm β B g h s x).toLin ψ₁ =
      ((if s then (-1 : ℂ) else 1) * (if x then β⁻¹ else β)) • g.toLin (B.toPauliOp.toLin ψ₁) := by
    simp only [ucanTerm, PauliLim.toLin_smul, PauliLim.toLin_ofPauliOp, LinearMap.smul_apply,
      PauliOp.toLin_mul, LinearMap.comp_apply, hh_fix]
  have hz_act : (consPauliOp 0 (if s then 1 else 0) g).toLin
      (shannonVec ψ₀ ((ucanTerm β B g h s x).toLin ψ₁)) =
      shannonVec ψ₀ ((if x then β⁻¹ else β) • B.toPauliOp.toLin ψ₁) := by
    rw [hucan_act]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, consPauliOp_I_toLin_shannon, hg_fix, one_mul,
        map_smul, hg_inv]
    · simp only [↓reduceIte, consPauliOp_Z_toLin_shannon, hg_fix, neg_one_mul, neg_smul, map_neg,
        map_smul, neg_neg, hg_inv]
  rw [hz_act]
  cases x
  · simp [PauliLim.toLin_eq_smul]
  · obtain ⟨hψ_eq, hβ⟩ := hx rfl
    simp only [↓reduceIte, consPauliLim_X_toLin_shannon]
    rw [← hψ_eq]
    congr 1
    · rw [PauliLim.toLin_eq_smul, LinearMap.smul_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hβ, one_smul]
      symm
      change (B.toPauliOp.toLin ∘ₗ B.toPauliOp.toLin) ψ₀ = ψ₀
      rw [← PauliOp.toLin_mul, B.toPauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]

/-- Inverse direction of repaired Eq. (2):
$\lvert u_{\mathrm{can}}\rangle = (Z^s \otimes g) \cdot (X \otimes \beta^{-1} B)^x \lvert u\rangle$.
-/
theorem ucan_eq_pauli_mul_shannonVec {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) (β : ℂ)
    (B : PauliWord n) {g h : PauliOp (Fin n)} (hg : g ∈ stateStabilizer ψ₀)
    (hh : h ∈ stateStabilizer ψ₁) (s x : Bool)
    (hx : x = true → ψ₀ = ψ₁ ∧ β ≠ 0) :
    shannonVec ψ₀ ((ucanTerm β B g h s x).toLin ψ₁) =
      (consPauliOp 0 (if s then 1 else 0) g).toLin
        ((if x then consPauliLim 1 0 ⟨β⁻¹, B⟩ else 1).toLin
          (shannonVec ψ₀ ((⟨β, B⟩ : PauliLim n).toLin ψ₁))) := by
  have hg_fix : g.toLin ψ₀ = ψ₀ := mem_stateStabilizer_iff.mp hg
  have hh_fix : h.toLin ψ₁ = ψ₁ := mem_stateStabilizer_iff.mp hh
  have hucan_act : (ucanTerm β B g h s x).toLin ψ₁ =
      ((if s then (-1 : ℂ) else 1) * (if x then β⁻¹ else β)) • g.toLin (B.toPauliOp.toLin ψ₁) := by
    simp only [ucanTerm, PauliLim.toLin_smul, PauliLim.toLin_ofPauliOp, LinearMap.smul_apply,
      PauliOp.toLin_mul, LinearMap.comp_apply, hh_fix]
  have hx_act : (if x then consPauliLim 1 0 ⟨β⁻¹, B⟩ else 1).toLin
      (shannonVec ψ₀ ((⟨β, B⟩ : PauliLim n).toLin ψ₁)) =
      shannonVec ψ₀ ((if x then β⁻¹ else β) • B.toPauliOp.toLin ψ₁) := by
    cases x
    · simp [PauliLim.toLin_eq_smul]
    · obtain ⟨hψ_eq, hβ⟩ := hx rfl
      simp only [↓reduceIte, consPauliLim_X_toLin_shannon, ← hψ_eq]
      congr 1
      · simp only [PauliLim.toLin_eq_smul, LinearMap.smul_apply, map_smul, smul_smul,
          mul_inv_cancel₀ hβ, one_smul]
        change (B.toPauliOp.toLin ∘ₗ B.toPauliOp.toLin) ψ₀ = ψ₀
        rw [← PauliOp.toLin_mul, B.toPauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]
      · simp [PauliLim.toLin_eq_smul]
  rw [hx_act, hucan_act]
  cases s <;> cases x <;>
    simp [consPauliOp_I_toLin_shannon, consPauliOp_Z_toLin_shannon, hg_fix]

/-- Pauli-equivalence of `u` and `u_can` for every valid candidate `(g, h, s, x)`. -/
theorem pauliEquiv_ucan {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) (β : ℂ) (B : PauliWord n)
    {g h : PauliOp (Fin n)} (hg : g ∈ stateStabilizer ψ₀) (hh : h ∈ stateStabilizer ψ₁)
    (s x : Bool) (hx : x = true → ψ₀ = ψ₁ ∧ β ≠ 0) :
    PauliLim.PauliEquiv
      (shannonVec ψ₀ ((⟨β, B⟩ : PauliLim n).toLin ψ₁))
      (shannonVec ψ₀ ((ucanTerm β B g h s x).toLin ψ₁)) := by
  have h1 := ucan_eq_pauli_mul_shannonVec ψ₀ ψ₁ β B hg hh s x hx
  set Lz : PauliLim (n + 1) := PauliLim.ofPauliOp (consPauliOp 0 (if s then 1 else 0) g)
  set Lx : PauliLim (n + 1) := if x then consPauliLim 1 0 ⟨β⁻¹, B⟩ else 1
  have hLz : Lz.scalar ≠ 0 := PauliLim.scalar_ofPauliOp_ne_zero _
  have hLx : Lx.scalar ≠ 0 := by
    cases x
    · exact one_ne_zero
    · simp only [Lx, ↓reduceIte, consPauliLim_scalar]
      exact inv_ne_zero (hx rfl).2
  rw [PauliLim.pauliEquiv_iff]
  refine ⟨Lz * Lx, PauliLim.scalar_mul_ne_zero hLz hLx, ?_⟩
  rw [PauliLim.toLin_mul, LinearMap.comp_apply, PauliLim.toLin_ofPauliOp]
  exact h1.symm

/-- Computational basis state $\lvert 0 \rangle$ on 1 qubit. -/
def ketZeroOne : QubitHilbert (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1 → ZMod 2) ℂ).symm fun x ↦ if x 0 = 0 then 1 else 0

@[simp] theorem ketZeroOne_apply (x : Fin 1 → ZMod 2) :
    ketZeroOne x = if x 0 = 0 then 1 else 0 := by
  simp [ketZeroOne]

theorem ketZeroOne_ne_zero : ketZeroOne ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : QubitHilbert (Fin 1) ↦ v 0) h
  simp [ketZeroOne] at h0

/-- **Formalization note counterexample (`main.tex:493`, Eq. (2) `eq:xzgmin`)**:
For $n = 1$, $\lvert v_0\rangle = \lvert v_1\rangle = \lvert 0\rangle$, $\beta = 2$, $B = I$,
the tuple $(g_{\min}, h_{\min}, s, x) = (I, I, 0, 1)$ attains the exact minimum of Eq. (1)
($\alpha A = \frac{1}{2} I$), yet the literal printed equation
$\lvert u_{\mathrm{can}}\rangle = (X \otimes \beta B)^x (Z^s \otimes g) \lvert u\rangle$ fails
for every $g \in \mathrm{Stab}(\lvert 0\rangle)$ (the LHS has $\lvert 00\rangle$-amplitude $1$
while the RHS has $\lvert 00\rangle$-amplitude $4$). -/
theorem eq_xzgmin_literal_counterexample :
    let G0 := stateStabilizerCode ketZeroOne ketZeroOne_ne_zero
    let u := shannonVec ketZeroOne ((⟨(2 : ℂ), (0 : PauliWord 1)⟩ : PauliLim 1).toLin ketZeroOne)
    let uCan := shannonVec ketZeroOne ((ucanTerm (2 : ℂ) 0 1 1 false true).toLin ketZeroOne)
    IsUcanMinimizer G0 G0 (2 : ℂ) 0 true 1 1 false true ∧
      ∀ g ∈ G0.stabilizer,
        uCan ≠ (consPauliLim 1 0 ⟨(2 : ℂ), (0 : PauliWord 1)⟩).toLin
          ((consPauliOp 0 0 g).toLin u) := by
  dsimp only
  set G0 := stateStabilizerCode ketZeroOne ketZeroOne_ne_zero
  set u := shannonVec ketZeroOne ((⟨(2 : ℂ), (0 : PauliWord 1)⟩ : PauliLim 1).toLin ketZeroOne)
  set uCan := shannonVec ketZeroOne ((ucanTerm (2 : ℂ) 0 1 1 false true).toLin ketZeroOne)
  have hmin : IsUcanMinimizer G0 G0 (2 : ℂ) 0 true 1 1 false true := by
    refine ⟨G0.stabilizer.one_mem, G0.stabilizer.one_mem, by decide, ?_⟩
    intro g' _ h' _ s' x' _
    apply PauliLim.le_of_components
    · have hw0 : (ucanTerm (n := 1) (2 : ℂ) 0 1 1 false true).word = 0 := by simp
      rw [hw0, PauliWord.revbin_zero]
      exact bot_le
    · intro _
      have hnormL : ‖(ucanTerm (n := 1) (2 : ℂ) 0 1 1 false true).scalar‖ = 2⁻¹ := by
        simp [scalar_ucanTerm]
      have hnormR : ‖(ucanTerm (n := 1) (2 : ℂ) 0 g' h' s' x').scalar‖ =
          if x' then 2⁻¹ else 2 := by
        rw [scalar_ucanTerm]
        cases s' <;> cases x' <;> simp
      rw [hnormL, hnormR]; cases x' <;> norm_num
    · intro _ _
      have hsc : (ucanTerm (n := 1) (2 : ℂ) 0 1 1 false true).scalar = ((2⁻¹ : ℝ) : ℂ) := by
        simp [scalar_ucanTerm]
      rw [hsc, polarArg_ofReal_pos (by norm_num)]
      exact polarArg_nonneg _
  refine ⟨hmin, ?_⟩
  intro g hg heq
  have hg_fix : g.toLin ketZeroOne = ketZeroOne := by
    rw [stateStabilizerCode_stabilizer, mem_stateStabilizer_iff] at hg
    exact hg
  have hRHS_val :
      ((consPauliLim 1 0 ⟨(2 : ℂ), (0 : PauliWord 1)⟩).toLin
        ((consPauliOp 0 0 g).toLin u)) (Fin.cons 0 0) = 4 := by
    have h1 : (consPauliOp 0 0 g).toLin u = u := by
      simp only [u, consPauliOp_I_toLin_shannon, hg_fix, PauliLim.toLin_eq_smul,
        PauliWord.toPauliOp_zero, PauliOp.toLin_one, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul]
    rw [h1]
    dsimp only [u]
    rw [consPauliLim_X_toLin_shannon, shannonVec_apply_cons_zero]
    simp only [PauliLim.toLin_eq_smul, PauliWord.toPauliOp_zero, PauliOp.toLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
    have hk0 : ketZeroOne 0 = 1 := by simp [ketZeroOne]
    rw [hk0]
    norm_num
  have hLHS_val : uCan (Fin.cons 0 0) = 1 := by
    simp [uCan, ketZeroOne]
  have h14 : (1 : ℂ) = 4 := by
    have h := congrArg (fun v : QubitHilbert (Fin 2) ↦ v (Fin.cons 0 0)) heq
    rw [hLHS_val, hRHS_val] at h
    exact h
  norm_num at h14

/-! ### 5. Single-child word minimization reduction (Section 3.2, lines 628–632) -/

/-- **Single-child reduction (`main.tex` lines 628–630)**:
When $G_0 = G_1$, the set of Pauli words $\mathsf{word}(g B h)$ for $g, h \in G_0$ coincides with
the set of Pauli words $\mathsf{word}(B h)$ for $h \in G_0$. -/
theorem singleChild_word_set_eq {n : ℕ} (G₀ : StabilizerCode (Fin n)) (B : PauliWord n) :
    {w : PauliWord n | ∃ g ∈ G₀.stabilizer, ∃ h ∈ G₀.stabilizer,
        w = PauliWord.ofPauliOp (g * B.toPauliOp * h)} =
      {w : PauliWord n | ∃ h ∈ G₀.stabilizer, w = PauliWord.ofPauliOp (B.toPauliOp * h)} := by
  ext w
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    refine ⟨g * h, G₀.stabilizer.mul_mem hg hh, ?_⟩
    simp only [PauliWord.ofPauliOp_mul]
    abel
  · rintro ⟨h, hh, rfl⟩
    exact ⟨1, G₀.stabilizer.one_mem, h, hh, by simp⟩

/-- When $G_0 = G_1$, `h₀` minimizes `revbin (word (B * h))` over `h ∈ G₀` iff `(1, h₀)` minimizes
`revbin (word (g * B * h))` over `g, h ∈ G₀`. -/
theorem singleChild_min_word_iff {n : ℕ} (G₀ : StabilizerCode (Fin n)) (B : PauliWord n)
    (h₀ : PauliOp (Fin n)) :
    (∀ h ∈ G₀.stabilizer,
      toLex (PauliWord.ofPauliOp (B.toPauliOp * h₀)).revbin ≤
        toLex (PauliWord.ofPauliOp (B.toPauliOp * h)).revbin) ↔
    (∀ g ∈ G₀.stabilizer, ∀ h ∈ G₀.stabilizer,
      toLex (PauliWord.ofPauliOp ((1 : PauliOp (Fin n)) * B.toPauliOp * h₀)).revbin ≤
        toLex (PauliWord.ofPauliOp (g * B.toPauliOp * h)).revbin) := by
  constructor
  · intro hmin g hg h hh
    have hw : PauliWord.ofPauliOp (g * B.toPauliOp * h) =
        PauliWord.ofPauliOp (B.toPauliOp * (g * h)) := by
      simp only [PauliWord.ofPauliOp_mul]; abel
    rw [one_mul, hw]
    exact hmin (g * h) (G₀.stabilizer.mul_mem hg hh)
  · intro hmin h hh
    simpa using hmin 1 G₀.stabilizer.one_mem h hh

end Papers.arxiv_2606_24789
