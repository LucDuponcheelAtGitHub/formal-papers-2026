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

public import Papers.arxiv_2606_24789.StabilizerFinding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Max-Reduced Pauli-LIMDD Canonicity (`arXiv:2606.24789`)

This module formalizes Section 2.2 (`sec:prelims-limdds`) and Appendix B (`app:max_precedence`,
`main.tex` lines 920–1009) of *Faster algorithm for achieving minimal-size quantum decision
diagrams* (`arXiv:2606.24789`).

## Main definitions

* `Papers.arxiv_2606_24789.PauliLIMDD`: inductive $n$-qubit Pauli-LIMDD structure (`leaf` and
  `node lowLabel low highLabel high`) with vector semantics `PauliLIMDD.eval`.
* `Papers.arxiv_2606_24789.MergedDAG`: finite graded DAG representation verifying that the
  *merge rule* (`main.tex` lines 448, 947, 964) corresponds bijectively to structural equality on
  `PauliLIMDD`.
* `Papers.arxiv_2606_24789.SatisfiesMaxPrecedence` (`def:max-precedence`, `main.tex:929–941`):
  $u = w \lor \lvert\beta\rvert < 1 \lor (u \prec w \land \lvert\beta\rvert = 1)$.
* `Papers.arxiv_2606_24789.IsHighDeterministic` (`main.tex:444–445`),
  `Papers.arxiv_2606_24789.IsReduced` (`main.tex:448`),
  `Papers.arxiv_2606_24789.IsSemiReduced` (`main.tex:449`), and
  `Papers.arxiv_2606_24789.IsMaxReduced` (`def:max-reduced`, `main.tex:945–948`).
* `Papers.arxiv_2606_24789.toMaxReduced`: bottom-up translation of any nonzero-eval Pauli-LIMDD
  (in particular any reduced Pauli-LIMDD) into its unique max-reduced representative
  (`main.tex` lines 959–966).

## Main results

* `Papers.arxiv_2606_24789.MergedDAG.unfold_injective_of_merged`: a graded DAG satisfies the
  merge rule iff unfolding vertices to `PauliLIMDD` trees is injective.
* `Papers.arxiv_2606_24789.pauliEquiv_shannon_iff_exists_ucanTerm`: exact characterization of
  all Pauli-equivalent high labels via Eq. (1) (`eq:ucan`, Vinkhuijzen et al. Cor. 15).
* `Papers.arxiv_2606_24789.max_reduced_canonical` (**Appendix B Main Theorem**,
  `main.tex:953–955`): for every $n$-qubit nonzero state $\lvert\phi\rangle$ and every total node
  order $\preceq$, there exists a **unique** max-reduced Pauli-LIMDD $v$ with
  $\lvert v\rangle \simeq_{\mathrm{Pauli}} \lvert\phi\rangle$ (plus unit-norm corollary
  `max_reduced_canonical_of_norm_one`).
* `Papers.arxiv_2606_24789.reduced_canonical`: full unconditional canonicity of standard reduced
  Pauli-LIMDDs (`main.tex:450`, Vinkhuijzen et al. Thm. 9).
* `Papers.arxiv_2606_24789.toMaxReduced_spec`: correctness of the bottom-up translation
  (`main.tex:960–966`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding

namespace Papers.arxiv_2606_24789

/-! ### 1. Pauli-LIMDD syntax, semantics, and merged-DAG correspondence -/

/-- An $n$-qubit Pauli-LIMDD node (`main.tex` Section 2.2 & Appendix B): either the terminal `leaf`
at level `0` (representing scalar `1`) or an internal node `node lowLabel low highLabel high` on
`n + 1` qubits. By `MergedDAG.unfold_injective_of_merged`, structural equality on `PauliLIMDD n`
is canonically equivalent to vertex equality in any hash-consed DAG satisfying the merge rule. -/
inductive PauliLIMDD : ℕ → Type
  | leaf : PauliLIMDD 0
  | node {n : ℕ} (lowLabel : PauliLim n) (low : PauliLIMDD n)
      (highLabel : PauliLim n) (high : PauliLIMDD n) : PauliLIMDD (n + 1)

namespace PauliLIMDD

/-- Vector semantics $\lvert v\rangle \in \mathbb{C}^{2^n}$ of a Pauli-LIMDD node (`main.tex`
lines 368–371 & 982). -/
def eval : {n : ℕ} → PauliLIMDD n → QubitHilbert (Fin n)
  | 0, .leaf => (EuclideanSpace.equiv (Fin 0 → ZMod 2) ℂ).symm fun _ ↦ 1
  | _ + 1, .node lowL u highL w => shannonVec (lowL.toLin u.eval) (highL.toLin w.eval)

@[simp] theorem eval_node {n : ℕ} (lowL : PauliLim n) (u : PauliLIMDD n)
    (highL : PauliLim n) (w : PauliLIMDD n) :
    (node lowL u highL w).eval = shannonVec (lowL.toLin u.eval) (highL.toLin w.eval) := by rfl

theorem eval_leaf_ne_zero : (leaf).eval ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : QubitHilbert (Fin 0) ↦ v Fin.elim0) h
  simp [eval] at h0

end PauliLIMDD

/-- A graded Pauli-LIMDD DAG over vertex type `V` with explicit level function `lvl : V → ℕ`,
leaf uniqueness, and child-edge maps for internal vertices (`main.tex` lines 448, 947, 964). -/
structure MergedDAG (V : Type*) where
  /-- Qubit level of each DAG vertex (`0` = terminal leaf). -/
  lvl : V → ℕ
  /-- Outgoing low and high edge labels and children at every level `n + 1`. -/
  children : ∀ (v : V) (n : ℕ), lvl v = n + 1 →
    PauliLim n × {u : V // lvl u = n} × PauliLim n × {w : V // lvl w = n}
  /-- Unique terminal leaf at level `0`. -/
  leaf_unique : ∀ v₁ v₂ : V, lvl v₁ = 0 → lvl v₂ = 0 → v₁ = v₂
  /-- **Merge rule** (`main.tex` lines 448 & 947): no two distinct vertices at level `n + 1` share
  the same low label, low child, high label, and high child. -/
  merge_rule : ∀ (v₁ v₂ : V) (n : ℕ) (h₁ : lvl v₁ = n + 1) (h₂ : lvl v₂ = n + 1),
    children v₁ n h₁ = children v₂ n h₂ → v₁ = v₂

/-- Unfold a vertex `v` of level `n` in a `MergedDAG` into its `PauliLIMDD n` tree. -/
def MergedDAG.unfold {V : Type*} (D : MergedDAG V) : (n : ℕ) → (v : V) → D.lvl v = n → PauliLIMDD n
  | 0, _, _ => .leaf
  | n + 1, v, hv =>
    let (lowL, ⟨u, hu⟩, highL, ⟨w, hw⟩) := D.children v n hv
    .node lowL (D.unfold n u hu) highL (D.unfold n w hw)

/-- **Merge-rule correspondence (`main.tex` lines 448, 947, 964)**: in any `MergedDAG`, two vertices
at level `n` are equal iff their unfolded `PauliLIMDD n` trees are equal. -/
theorem MergedDAG.unfold_injective_of_merged {V : Type*} (D : MergedDAG V) :
    ∀ (n : ℕ) (v₁ v₂ : V) (h₁ : D.lvl v₁ = n) (h₂ : D.lvl v₂ = n),
      D.unfold n v₁ h₁ = D.unfold n v₂ h₂ → v₁ = v₂ := by
  intro n
  induction n with
  | zero =>
    intro v₁ v₂ h₁ h₂ _
    exact D.leaf_unique v₁ v₂ h₁ h₂
  | succ n ih =>
    intro v₁ v₂ h₁ h₂ heq
    unfold MergedDAG.unfold at heq
    rcases hc₁ : D.children v₁ n h₁ with ⟨l₁, ⟨u₁, hu₁⟩, r₁, ⟨w₁, hw₁⟩⟩
    rcases hc₂ : D.children v₂ n h₂ with ⟨l₂, ⟨u₂, hu₂⟩, r₂, ⟨w₂, hw₂⟩⟩
    rw [hc₁, hc₂] at heq
    dsimp only at heq
    injection heq with _ hl hu hr hw
    have hu_eq : u₁ = u₂ := ih u₁ u₂ hu₁ hu₂ hu
    have hw_eq : w₁ = w₂ := ih w₁ w₂ hw₁ hw₂ hw
    apply D.merge_rule v₁ v₂ n h₁ h₂
    rw [hc₁, hc₂]
    subst hl hr hu_eq hw_eq
    rfl

/-! ### 2. Reduction rules: Max precedence, Low precedence, High determinism, Max-reduced -/

/-- **Definition `def:max-precedence` (`main.tex` lines 929–941)**:
A Pauli-LIMDD node $\lnode{I_n}{u}{\beta B}{w}$ satisfies *max precedence* under a total order
`ord` on `PauliLIMDD n` iff $u = w$, or $\lvert\beta\rvert < 1$, or
($u \prec w$ and $\lvert\beta\rvert = 1$). -/
def SatisfiesMaxPrecedence {n : ℕ} (ord : LinearOrder (PauliLIMDD n))
    (u : PauliLIMDD n) (highL : PauliLim n) (w : PauliLIMDD n) : Prop :=
  u = w ∨ ‖highL.scalar‖ < 1 ∨ (ord.lt u w ∧ ‖highL.scalar‖ = 1)

theorem satisfiesMaxPrecedence_iff {n : ℕ} (ord : LinearOrder (PauliLIMDD n))
    (u : PauliLIMDD n) (highL : PauliLim n) (w : PauliLIMDD n) :
    SatisfiesMaxPrecedence ord u highL w ↔
      u = w ∨ ‖highL.scalar‖ < 1 ∨ (ord.lt u w ∧ ‖highL.scalar‖ = 1) := ⟨id, id⟩

/-- **Low precedence (`main.tex` line 442)**: $u \preceq w$ under a total node order `ord`. -/
def SatisfiesLowPrecedence {n : ℕ} (ord : LinearOrder (PauliLIMDD n))
    (u w : PauliLIMDD n) : Prop :=
  ord.le u w

/-- **High determinism (`main.tex` lines 444–445)**:
`highL` is the minimum Pauli-LIM (under Definition 1, `def:vectorization`) among all `L'` yielding
a Pauli-equivalent node $\lnode{I_n}{u}{L'}{w}$. -/
def IsHighDeterministic {n : ℕ} (u : PauliLIMDD n) (highL : PauliLim n)
    (w : PauliLIMDD n) : Prop :=
  ∀ L' : PauliLim n,
    PauliLim.PauliEquiv
      (shannonVec u.eval (highL.toLin w.eval))
      (shannonVec u.eval (L'.toLin w.eval)) →
    highL ≤ L'

/-- **Definition `def:max-reduced` (`main.tex` lines 945–948)**:
A Pauli-LIMDD node is *max-reduced* (with respect to a levelwise total node order `ord`) if every
node recursively satisfies Zero edges, Low factoring (`lowLabel = 1`), Max precedence
(`def:max-precedence`), and High determinism (`main.tex:444–445`). (The Merge rule holds
structurally by `MergedDAG.unfold_injective_of_merged`, and nonzero semantics follows
automatically by `IsMaxReduced.eval_ne_zero`.) -/
def IsMaxReduced (ord : ∀ k, LinearOrder (PauliLIMDD k)) : {n : ℕ} → PauliLIMDD n → Prop
  | 0, .leaf => True
  | n + 1, .node lowL u highL w =>
    IsMaxReduced ord u ∧
    IsMaxReduced ord w ∧
    lowL = 1 ∧
    (highL.scalar = 0 → u = w) ∧
    SatisfiesMaxPrecedence (ord n) u highL w ∧
    IsHighDeterministic u highL w

/-- **Standard reduced Pauli-LIMDD (`main.tex` lines 440–450)**:
Same normalization rules as `IsMaxReduced`, using Low precedence ($u \preceq w$) in place of Max
precedence. -/
def IsReduced (ord : ∀ k, LinearOrder (PauliLIMDD k)) : {n : ℕ} → PauliLIMDD n → Prop
  | 0, .leaf => True
  | n + 1, .node lowL u highL w =>
    IsReduced ord u ∧
    IsReduced ord w ∧
    lowL = 1 ∧
    (highL.scalar = 0 → u = w) ∧
    SatisfiesLowPrecedence (ord n) u w ∧
    IsHighDeterministic u highL w

/-- **Semi-reduced Pauli-LIMDD (`main.tex` line 449)**: satisfies Zero edges, Low factoring, and
Low precedence, omitting High determinism. -/
def IsSemiReduced (ord : ∀ k, LinearOrder (PauliLIMDD k)) : {n : ℕ} → PauliLIMDD n → Prop
  | 0, .leaf => True
  | n + 1, .node lowL u highL w =>
    IsSemiReduced ord u ∧
    IsSemiReduced ord w ∧
    lowL = 1 ∧
    (highL.scalar = 0 → u = w) ∧
    SatisfiesLowPrecedence (ord n) u w

theorem IsMaxReduced.eval_ne_zero {ord : ∀ k, LinearOrder (PauliLIMDD k)} :
    ∀ {n : ℕ} {v : PauliLIMDD n}, IsMaxReduced ord v → v.eval ≠ 0
  | 0, .leaf, _ => PauliLIMDD.eval_leaf_ne_zero
  | _ + 1, .node lowL u highL w, h => by
    rcases h with ⟨hu, _, hlow, _, _, _⟩
    rw [PauliLIMDD.eval_node, hlow, PauliLim.toLin_one, LinearMap.id_apply]
    exact (shannonVec_ne_zero_iff _ _).mpr (Or.inl hu.eval_ne_zero)

theorem IsReduced.eval_ne_zero {ord : ∀ k, LinearOrder (PauliLIMDD k)} :
    ∀ {n : ℕ} {v : PauliLIMDD n}, IsReduced ord v → v.eval ≠ 0
  | 0, .leaf, _ => PauliLIMDD.eval_leaf_ne_zero
  | _ + 1, .node lowL u highL w, h => by
    rcases h with ⟨hu, _, hlow, _, _, _⟩
    rw [PauliLIMDD.eval_node, hlow, PauliLim.toLin_one, LinearMap.id_apply]
    exact (shannonVec_ne_zero_iff _ _).mpr (Or.inl hu.eval_ne_zero)

/-! ### 3. Algebraic helpers for Pauli-LIM actions and Corollary 15 (`eq:ucan`) -/

private lemma zmod2_cases_mr (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma pauliLim_mul_assoc {n : ℕ} {L₁ L₂ L₃ : PauliLim n}
    (h₁ : L₁.scalar ≠ 0) (h₂ : L₂.scalar ≠ 0) (h₃ : L₃.scalar ≠ 0) :
    (L₁ * L₂) * L₃ = L₁ * (L₂ * L₃) := by
  apply PauliLim.eq_of_toMatrix_eq
  · exact PauliLim.scalar_mul_ne_zero (PauliLim.scalar_mul_ne_zero h₁ h₂) h₃
  · exact PauliLim.scalar_mul_ne_zero h₁ (PauliLim.scalar_mul_ne_zero h₂ h₃)
  · simp [PauliLim.toMatrix_mul, Matrix.mul_assoc]

private lemma pauliLim_one_mul {n : ℕ} {L : PauliLim n} (hL : L.scalar ≠ 0) :
    (1 : PauliLim n) * L = L := by
  apply PauliLim.eq_of_toMatrix_eq
  · exact PauliLim.scalar_mul_ne_zero one_ne_zero hL
  · exact hL
  · simp [PauliLim.toMatrix_mul]

private lemma pauliLim_smul_mul {n : ℕ} {c : ℂ} {L₁ L₂ : PauliLim n}
    (hc : c ≠ 0) (h₁ : L₁.scalar ≠ 0) (h₂ : L₂.scalar ≠ 0) :
    (c • L₁) * L₂ = c • (L₁ * L₂) := by
  apply PauliLim.eq_of_toMatrix_eq
  · exact PauliLim.scalar_mul_ne_zero (by rw [PauliLim.scalar_smul]; exact mul_ne_zero hc h₁) h₂
  · rw [PauliLim.scalar_smul]; exact mul_ne_zero hc (PauliLim.scalar_mul_ne_zero h₁ h₂)
  · simp [PauliLim.toMatrix_mul]

private lemma pauliLim_mul_smul {n : ℕ} {c : ℂ} {L₁ L₂ : PauliLim n}
    (hc : c ≠ 0) (h₁ : L₁.scalar ≠ 0) (h₂ : L₂.scalar ≠ 0) :
    L₁ * (c • L₂) = c • (L₁ * L₂) := by
  apply PauliLim.eq_of_toMatrix_eq
  · exact PauliLim.scalar_mul_ne_zero h₁ (by rw [PauliLim.scalar_smul]; exact mul_ne_zero hc h₂)
  · rw [PauliLim.scalar_smul]; exact mul_ne_zero hc (PauliLim.scalar_mul_ne_zero h₁ h₂)
  · simp [PauliLim.toMatrix_mul]

private lemma pauliLim_eq_ofPauliOp_of_fix {n : ℕ} {L : PauliLim n} {ψ : QubitHilbert (Fin n)}
    (hψ : ψ ≠ 0) (hfix : L.toLin ψ = ψ) :
    ∃ g ∈ stateStabilizer ψ, L = PauliLim.ofPauliOp g := by
  rcases PauliLim.scalar_eq_one_or_neg_one_of_toLin_eq_self hψ hfix with h1 | hm1
  · refine ⟨L.word.toPauliOp, ?_, ?_⟩
    · rw [mem_stateStabilizer_iff]
      have hL : L.toLin = L.word.toPauliOp.toLin := by
        rw [PauliLim.toLin_eq_smul, h1, one_smul]
      rwa [← hL]
    · apply PauliLim.ext <;> simp [h1]
  · have hL : L = PauliLim.ofPauliOp (PauliOp.negOne * L.word.toPauliOp) := by
      apply PauliLim.eq_of_toMatrix_eq
      · rw [hm1]; norm_num
      · exact PauliLim.scalar_ofPauliOp_ne_zero _
      · rw [PauliLim.toMatrix_eq_smul, hm1, neg_one_smul, PauliLim.toMatrix_ofPauliOp,
          PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, neg_one_mul]
    refine ⟨PauliOp.negOne * L.word.toPauliOp, ?_, hL⟩
    rw [mem_stateStabilizer_iff, ← PauliLim.toLin_ofPauliOp, ← hL]
    exact hfix

private lemma pauliLim_toLin_zero_iff {n : ℕ} {L : PauliLim n} {ψ : QubitHilbert (Fin n)}
    (hψ : ψ ≠ 0) : L.toLin ψ = 0 ↔ L.scalar = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact PauliLim.toLin_ne_zero_of_ne_zero hne hψ h0
  · intro h0
    rw [PauliLim.toLin_eq_smul, h0, zero_smul, LinearMap.zero_apply]

private lemma isHighDeterministic_zero_of_scalar_zero {n : ℕ} {u w : PauliLIMDD n}
    {L : PauliLim n} (hhd : IsHighDeterministic u L w) (h0 : L.scalar = 0) : L = 0 := by
  have hact : L.toLin w.eval = (0 : PauliLim n).toLin w.eval := by
    rw [PauliLim.toLin_eq_smul, h0, zero_smul, PauliLim.toLin_zero]
  have hle : L ≤ 0 := hhd 0 (by rw [hact]; exact PauliLim.pauliEquiv_refl _)
  exact le_antisymm hle (PauliLim.zero_le L)

private lemma isHighDeterministic_zero {n : ℕ} (u w : PauliLIMDD n) :
    IsHighDeterministic u (0 : PauliLim n) w :=
  fun L' _ ↦ PauliLim.zero_le L'

private lemma pauliLim_eq_mul_of_inv_mul_eq_op {n : ℕ} {L' M : PauliLim n} {h : PauliOp (Fin n)}
    (hL' : L'.scalar ≠ 0) (hM : M.scalar ≠ 0) (hh2 : h * h = 1)
    (hH : L'⁻¹ * M = PauliLim.ofPauliOp h) : L' = M * PauliLim.ofPauliOp h := by
  have hinv : L'⁻¹ * M * (L'⁻¹ * M) = 1 := by
    rw [hH, ← PauliLim.ofPauliOp_mul, hh2]; apply PauliLim.ext <;> simp
  apply PauliLim.eq_of_toMatrix_eq hL'
    (PauliLim.scalar_mul_ne_zero hM (PauliLim.scalar_ofPauliOp_ne_zero h))
  rw [← hH, PauliLim.toMatrix_mul, PauliLim.toMatrix_mul]
  have hm := congrArg (L'.toMatrix * ·) (congrArg PauliLim.toMatrix hinv)
  simp only [PauliLim.toMatrix_mul, PauliLim.toMatrix_one, Matrix.mul_one] at hm
  have hLL : L'.toMatrix * L'⁻¹.toMatrix = 1 := by
    rw [← PauliLim.toMatrix_mul, PauliLim.mul_inv_cancel_of_ne_zero hL', PauliLim.toMatrix_one]
  calc L'.toMatrix
      = L'.toMatrix * (L'⁻¹.toMatrix * M.toMatrix * (L'⁻¹.toMatrix * M.toMatrix)) := hm.symm
    _ = (L'.toMatrix * L'⁻¹.toMatrix) * M.toMatrix * (L'⁻¹.toMatrix * M.toMatrix) := by
        simp only [Matrix.mul_assoc]
    _ = M.toMatrix * (L'⁻¹.toMatrix * M.toMatrix) := by rw [hLL, Matrix.one_mul]

/-- **Exact characterization of Pauli-equivalent high labels (Vinkhuijzen et al. Cor. 15,
`main.tex` lines 484–489)**:
Given nonzero canonical children `u, w` (`PauliEquiv u.eval w.eval → u = w`) and `β ≠ 0`, a
Pauli-LIM `L'` satisfies `PauliEquiv (node 1 u ⟨β, B⟩ w).eval (node 1 u L' w).eval` iff
`L' = ucanTerm β B g h s x` for some `g ∈ Stab(u.eval)`, `h ∈ Stab(w.eval)`, and `s, x : Bool`
with `u ≠ w → x = false`. -/
theorem pauliEquiv_shannon_iff_exists_ucanTerm {n : ℕ} {u w : PauliLIMDD n}
    (hu : u.eval ≠ 0) (hw : w.eval ≠ 0) (hcan : PauliLim.PauliEquiv u.eval w.eval → u = w)
    {β : ℂ} (hβ : β ≠ 0) (B : PauliWord n) (L' : PauliLim n) :
    PauliLim.PauliEquiv
      (shannonVec u.eval ((⟨β, B⟩ : PauliLim n).toLin w.eval))
      (shannonVec u.eval (L'.toLin w.eval)) ↔
    ∃ (g h : PauliOp (Fin n)) (s x : Bool),
      g ∈ stateStabilizer u.eval ∧
      h ∈ stateStabilizer w.eval ∧
      (u ≠ w → x = false) ∧
      L' = ucanTerm β B g h s x := by
  constructor
  · intro heqK
    rw [PauliLim.pauliEquiv_iff] at heqK
    rcases heqK with ⟨K, hK_ne, hK_eq⟩
    rw [pauliLim_eq_cons K] at hK_eq hK_ne
    set P : PauliLim n := ⟨K.scalar, ⟨Fin.tail K.word.xVec, Fin.tail K.word.zVec⟩⟩
    have hP_ne : P.scalar ≠ 0 := by simpa [P] using hK_ne
    set L : PauliLim n := ⟨β, B⟩
    have hL_ne : L.scalar ≠ 0 := hβ
    rcases zmod2_cases_mr (K.word.xVec 0) with hx0 | hx1
    · -- Case x₁ = 0: P_top ∈ {I, Z}
      rw [hx0] at hK_eq
      rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
      · -- P_top = I (s = false)
        rw [hz0, consPauliLim_I_toLin_shannon] at hK_eq
        obtain ⟨h0, h1⟩ := shannonVec_inj hK_eq
        obtain ⟨g, hg, hPg⟩ := pauliLim_eq_ofPauliOp_of_fix hu h0
        have hL'_ne : L'.scalar ≠ 0 := by
          intro hzero
          have hlhs : P.toLin (L.toLin w.eval) ≠ 0 :=
            PauliLim.toLin_ne_zero_of_ne_zero hP_ne (PauliLim.toLin_ne_zero_of_ne_zero hL_ne hw)
          rw [h1, (pauliLim_toLin_zero_iff hw).mpr hzero] at hlhs
          exact hlhs rfl
        have hfix_w : (L'⁻¹ * (P * L)).toLin w.eval = w.eval := by
          rw [PauliLim.toLin_mul, PauliLim.toLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
            h1, ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
            PauliLim.inv_mul_cancel_of_ne_zero hL'_ne, PauliLim.toLin_one, LinearMap.id_apply]
        obtain ⟨h, hh, hH⟩ := pauliLim_eq_ofPauliOp_of_fix hw hfix_w
        have hL'_eq : L' = ucanTerm β B g h false false := by
          have hh2 : h * h = 1 := (stateStabilizerCode w.eval hw).mul_self_eq_one
            (by rwa [stateStabilizerCode_stabilizer])
          have hL'_mul : L' = (P * L) * PauliLim.ofPauliOp h :=
            pauliLim_eq_mul_of_inv_mul_eq_op hL'_ne (PauliLim.scalar_mul_ne_zero hP_ne hL_ne)
              hh2 hH
          rw [hL'_mul, hPg]
          have hL_smul : L = β • PauliLim.ofPauliOp B.toPauliOp := by
            apply PauliLim.ext <;> simp [L]
          rw [hL_smul, pauliLim_mul_smul hβ (PauliLim.scalar_ofPauliOp_ne_zero g)
            (PauliLim.scalar_ofPauliOp_ne_zero _),
            pauliLim_smul_mul hβ
              (PauliLim.scalar_mul_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero g)
                (PauliLim.scalar_ofPauliOp_ne_zero _))
              (PauliLim.scalar_ofPauliOp_ne_zero h),
            ← PauliLim.ofPauliOp_mul, ← PauliLim.ofPauliOp_mul, ucanTerm_eq]
          simp
        exact ⟨g, h, false, false, hg, hh, fun _ ↦ rfl, hL'_eq⟩
      · -- P_top = Z (s = true)
        rw [hz1, consPauliLim_Z_toLin_shannon] at hK_eq
        obtain ⟨h0, h1⟩ := shannonVec_inj hK_eq
        obtain ⟨g, hg, hPg⟩ := pauliLim_eq_ofPauliOp_of_fix hu h0
        have h1' : ((-1 : ℂ) • (P * L)).toLin w.eval = L'.toLin w.eval := by
          rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply, LinearMap.comp_apply,
            neg_one_smul, h1]
        have hPL_ne : ((-1 : ℂ) • (P * L)).scalar ≠ 0 := by
          rw [PauliLim.scalar_smul]
          exact mul_ne_zero (by norm_num) (PauliLim.scalar_mul_ne_zero hP_ne hL_ne)
        have hL'_ne : L'.scalar ≠ 0 := by
          intro hzero
          have hlhs := PauliLim.toLin_ne_zero_of_ne_zero hPL_ne hw
          rw [h1', (pauliLim_toLin_zero_iff hw).mpr hzero] at hlhs
          exact hlhs rfl
        have hfix_w : (L'⁻¹ * ((-1 : ℂ) • (P * L))).toLin w.eval = w.eval := by
          rw [PauliLim.toLin_mul, LinearMap.comp_apply, h1', ← LinearMap.comp_apply,
            ← PauliLim.toLin_mul, PauliLim.inv_mul_cancel_of_ne_zero hL'_ne, PauliLim.toLin_one,
            LinearMap.id_apply]
        obtain ⟨h, hh, hH⟩ := pauliLim_eq_ofPauliOp_of_fix hw hfix_w
        have hL'_eq : L' = ucanTerm β B g h true false := by
          have hh2 : h * h = 1 := (stateStabilizerCode w.eval hw).mul_self_eq_one
            (by rwa [stateStabilizerCode_stabilizer])
          set M := (-1 : ℂ) • (P * L)
          have hL'_mul : L' = M * PauliLim.ofPauliOp h :=
            pauliLim_eq_mul_of_inv_mul_eq_op hL'_ne hPL_ne hh2 hH
          rw [hL'_mul]
          dsimp only [M]
          rw [hPg]
          have hL_smul : L = β • PauliLim.ofPauliOp B.toPauliOp := by
            apply PauliLim.ext <;> simp [L]
          rw [hL_smul, pauliLim_mul_smul hβ (PauliLim.scalar_ofPauliOp_ne_zero g)
            (PauliLim.scalar_ofPauliOp_ne_zero _), PauliLim.smul_smul_pauliLim,
            pauliLim_smul_mul (mul_ne_zero (by norm_num) hβ)
              (PauliLim.scalar_mul_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero g)
                (PauliLim.scalar_ofPauliOp_ne_zero _))
              (PauliLim.scalar_ofPauliOp_ne_zero h),
            ← PauliLim.ofPauliOp_mul, ← PauliLim.ofPauliOp_mul, ucanTerm_eq]
          simp
        exact ⟨g, h, true, false, hg, hh, fun _ ↦ rfl, hL'_eq⟩
    · -- Case x₁ = 1: P_top ∈ {X, Y}, hence u = w and x = true
      rw [hx1] at hK_eq
      set y : ℂ := if K.word.zVec 0 = 0 then 1 else Complex.I
      set ystar : ℂ := if K.word.zVec 0 = 0 then 1 else -Complex.I
      have hy_ne : y ≠ 0 := by unfold y; split_ifs <;> [exact one_ne_zero; exact Complex.I_ne_zero]
      have hys_ne : ystar ≠ 0 := by
        unfold ystar; split_ifs <;> [exact one_ne_zero; exact neg_ne_zero.mpr Complex.I_ne_zero]
      have hy_mul : y * ystar = 1 := by unfold y ystar; split_ifs <;> simp
      have hbranches : ystar • P.toLin (L.toLin w.eval) = u.eval ∧
          y • P.toLin u.eval = L'.toLin w.eval := by
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · rw [hz0, consPauliLim_X_toLin_shannon] at hK_eq
          obtain ⟨h0, h1⟩ := shannonVec_inj hK_eq
          simp [y, ystar, hz0, h0, h1]
        · rw [hz1, consPauliLim_Y_toLin_shannon] at hK_eq
          obtain ⟨h0, h1⟩ := shannonVec_inj hK_eq
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [y, ystar, hz1, h10, h0, h1]
      have hequiv_wu : PauliLim.PauliEquiv w.eval u.eval := by
        rw [PauliLim.pauliEquiv_iff]
        refine ⟨ystar • (P * L), ?_, ?_⟩
        · rw [PauliLim.scalar_smul]
          exact mul_ne_zero hys_ne (PauliLim.scalar_mul_ne_zero hP_ne hL_ne)
        · rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply, LinearMap.comp_apply]
          exact hbranches.1
      have huw : u = w := hcan (PauliLim.pauliEquiv_symm hequiv_wu)
      subst huw
      have hfix_g : (ystar • (P * L)).toLin u.eval = u.eval := by
        rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply, LinearMap.comp_apply]
        exact hbranches.1
      obtain ⟨g, hg, hG⟩ := pauliLim_eq_ofPauliOp_of_fix hu hfix_g
      have hyP_eq : y • P = (y * y) • (PauliLim.ofPauliOp g * L⁻¹) := by
        apply PauliLim.eq_of_toMatrix_eq
        · rw [PauliLim.scalar_smul]; exact mul_ne_zero hy_ne hP_ne
        · rw [PauliLim.scalar_smul]
          exact mul_ne_zero (mul_ne_zero hy_ne hy_ne)
            (PauliLim.scalar_mul_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero g) (inv_ne_zero hL_ne))
        · rw [← hG, PauliLim.toMatrix_smul, PauliLim.toMatrix_smul, PauliLim.toMatrix_mul,
            PauliLim.toMatrix_smul, PauliLim.toMatrix_mul, Matrix.smul_mul, Matrix.mul_assoc,
            ← PauliLim.toMatrix_mul, PauliLim.mul_inv_cancel_of_ne_zero hL_ne,
            PauliLim.toMatrix_one, Matrix.mul_one, smul_smul]
          congr 1
          calc y = y * (y * ystar) := by rw [hy_mul, mul_one]
            _ = y * y * ystar := by ring
      set M : PauliLim n := (y * y) • (PauliLim.ofPauliOp g * L⁻¹)
      have hM_ne : M.scalar ≠ 0 := by
        rw [PauliLim.scalar_smul]
        exact mul_ne_zero (mul_ne_zero hy_ne hy_ne)
          (PauliLim.scalar_mul_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero g) (inv_ne_zero hL_ne))
      have hM_eq : M.toLin u.eval = L'.toLin u.eval := by
        rw [← hyP_eq, PauliLim.toLin_smul, LinearMap.smul_apply]
        exact hbranches.2
      have hL'_ne : L'.scalar ≠ 0 := by
        intro hzero
        have hlhs := PauliLim.toLin_ne_zero_of_ne_zero hM_ne hu
        rw [hM_eq, (pauliLim_toLin_zero_iff hu).mpr hzero] at hlhs
        exact hlhs rfl
      have hfix_h : (L'⁻¹ * M).toLin u.eval = u.eval := by
        rw [PauliLim.toLin_mul, LinearMap.comp_apply, hM_eq, ← LinearMap.comp_apply,
          ← PauliLim.toLin_mul, PauliLim.inv_mul_cancel_of_ne_zero hL'_ne, PauliLim.toLin_one,
          LinearMap.id_apply]
      obtain ⟨h, hh, hH⟩ := pauliLim_eq_ofPauliOp_of_fix hu hfix_h
      have hh2 : h * h = 1 := (stateStabilizerCode u.eval hu).mul_self_eq_one
        (by rwa [stateStabilizerCode_stabilizer])
      have hL'_mul : L' = M * PauliLim.ofPauliOp h :=
        pauliLim_eq_mul_of_inv_mul_eq_op hL'_ne hM_ne hh2 hH
      set s : Bool := decide (K.word.zVec 0 = 1)
      have hy2 : y * y = if s then (-1 : ℂ) else 1 := by
        unfold y s
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · simp [hz0]
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [hz1, h10]
      have hL'_eq : L' = ucanTerm β B g h s true := by
        rw [hL'_mul]
        dsimp only [M]
        have hLinv_smul : L⁻¹ = β⁻¹ • PauliLim.ofPauliOp B.toPauliOp := by
          apply PauliLim.ext <;> simp [L]
        rw [hLinv_smul, pauliLim_mul_smul (inv_ne_zero hβ) (PauliLim.scalar_ofPauliOp_ne_zero g)
          (PauliLim.scalar_ofPauliOp_ne_zero _), PauliLim.smul_smul_pauliLim,
          pauliLim_smul_mul (mul_ne_zero (mul_ne_zero hy_ne hy_ne) (inv_ne_zero hβ))
            (PauliLim.scalar_mul_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero g)
              (PauliLim.scalar_ofPauliOp_ne_zero _))
            (PauliLim.scalar_ofPauliOp_ne_zero h),
          ← PauliLim.ofPauliOp_mul, ← PauliLim.ofPauliOp_mul, hy2, ucanTerm_eq]
        simp
      exact ⟨g, h, s, true, hg, hh, fun hne ↦ (hne rfl).elim, hL'_eq⟩
  · rintro ⟨g, h, s, x, hg, hh, hx, rfl⟩
    refine pauliEquiv_ucan u.eval w.eval β B hg hh s x ?_
    intro hx1
    have huw : u = w := by
      by_contra hne
      exact Bool.false_ne_true ((hx hne).symm.trans hx1)
    exact ⟨congrArg PauliLIMDD.eval huw, hβ⟩

/-- Existence of a high-deterministic label `L_min` for any canonical children `u, w` and nonzero
high label `L = ⟨β, B⟩`, preserving `‖L_min.scalar‖ = ‖L.scalar‖` whenever `u ≠ w`. -/
theorem exists_highDeterministic_label {n : ℕ} {u w : PauliLIMDD n}
    (hu : u.eval ≠ 0) (hw : w.eval ≠ 0) (hcan : PauliLim.PauliEquiv u.eval w.eval → u = w)
    (L : PauliLim n) (hL : L.scalar ≠ 0) :
    ∃ Lmin : PauliLim n,
      Lmin.scalar ≠ 0 ∧
      (u ≠ w → ‖Lmin.scalar‖ = ‖L.scalar‖) ∧
      PauliLim.PauliEquiv
        (shannonVec u.eval (L.toLin w.eval))
        (shannonVec u.eval (Lmin.toLin w.eval)) ∧
      IsHighDeterministic u Lmin w := by
  classical
  set G₀ := stateStabilizerCode u.eval hu
  set G₁ := stateStabilizerCode w.eval hw
  obtain ⟨g, h, s, x, hmin⟩ := exists_isUcanMinimizer G₀ G₁ L.scalar L.word (decide (u = w))
  rw [isUcanMinimizer_iff] at hmin
  set Lmin := ucanTerm L.scalar L.word g h s x
  have hg : g ∈ stateStabilizer u.eval := (stateStabilizerCode_stabilizer u.eval hu) ▸ hmin.1
  have hh : h ∈ stateStabilizer w.eval := (stateStabilizerCode_stabilizer w.eval hw) ▸ hmin.2.1
  have hx : u ≠ w → x = false := fun hne ↦ hmin.2.2.1 (decide_eq_false hne)
  have hLmin_ne : Lmin.scalar ≠ 0 := by
    rw [scalar_ucanTerm]
    have h1 : (if s then (-1 : ℂ) else 1) ≠ 0 := by cases s <;> norm_num
    have h2 : (if x then L.scalar⁻¹ else L.scalar) ≠ 0 := by
      cases x
      · exact hL
      · exact inv_ne_zero hL
    exact mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ Complex.I_ne_zero)
  have hnorm : u ≠ w → ‖Lmin.scalar‖ = ‖L.scalar‖ := by
    intro hne
    rw [scalar_ucanTerm, hx hne]
    cases s <;> simp
  have hequiv : PauliLim.PauliEquiv
      (shannonVec u.eval (L.toLin w.eval))
      (shannonVec u.eval (Lmin.toLin w.eval)) := by
    have hL_eq : L = ⟨L.scalar, L.word⟩ := rfl
    rw [hL_eq, pauliEquiv_shannon_iff_exists_ucanTerm hu hw hcan hL L.word]
    exact ⟨g, h, s, x, hg, hh, hx, rfl⟩
  have hhd : IsHighDeterministic u Lmin w := by
    intro L' hL'
    have hL'_from_L : PauliLim.PauliEquiv
        (shannonVec u.eval ((⟨L.scalar, L.word⟩ : PauliLim n).toLin w.eval))
        (shannonVec u.eval (L'.toLin w.eval)) :=
      PauliLim.pauliEquiv_trans hequiv hL'
    rw [pauliEquiv_shannon_iff_exists_ucanTerm hu hw hcan hL L.word] at hL'_from_L
    rcases hL'_from_L with ⟨g', h', s', x', hg', hh', hx', rfl⟩
    exact hmin.2.2.2 g' ((stateStabilizerCode_stabilizer u.eval hu).symm ▸ hg')
      h' ((stateStabilizerCode_stabilizer w.eval hw).symm ▸ hh') s' x'
      (fun hdec ↦ hx' (of_decide_eq_false hdec))
  exact ⟨Lmin, hLmin_ne, hnorm, hequiv, hhd⟩

/-! ### 4. Appendix B uniqueness (`main.tex:968–1009`) -/

/-- **Uniqueness part of Appendix B (`main.tex` lines 968–1009)**:
Any two max-reduced Pauli-LIMDDs representing Pauli-equivalent states are equal. -/
theorem max_reduced_unique (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    ∀ {n : ℕ} {v₁ v₂ : PauliLIMDD n},
      IsMaxReduced ord v₁ → IsMaxReduced ord v₂ →
      PauliLim.PauliEquiv v₁.eval v₂.eval → v₁ = v₂
  | 0, .leaf, .leaf, _, _, _ => rfl
  | n + 1, .node low₁ u₁ L₁ w₁, .node low₂ u₂ L₂ w₂, h₁, h₂, hequiv => by
    rcases h₁ with ⟨hu₁, hw₁, rfl, hzero₁, hmax₁, hhd₁⟩
    rcases h₂ with ⟨hu₂, hw₂, rfl, hzero₂, hmax₂, hhd₂⟩
    have hu₁_ne : u₁.eval ≠ 0 := hu₁.eval_ne_zero
    have hw₁_ne : w₁.eval ≠ 0 := hw₁.eval_ne_zero
    have hu₂_ne : u₂.eval ≠ 0 := hu₂.eval_ne_zero
    have hw₂_ne : w₂.eval ≠ 0 := hw₂.eval_ne_zero
    rw [PauliLim.pauliEquiv_iff] at hequiv
    rcases hequiv with ⟨K, hK_ne, hK_eq⟩
    simp only [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply] at hK_eq
    have hK_eq' := hK_eq
    have hK_ne' := hK_ne
    rw [pauliLim_eq_cons K] at hK_eq hK_ne
    set P : PauliLim n := ⟨K.scalar, ⟨Fin.tail K.word.xVec, Fin.tail K.word.zVec⟩⟩
    have hP_ne : P.scalar ≠ 0 := by simpa [P] using hK_ne
    rcases zmod2_cases_mr (K.word.xVec 0) with hx0 | hx1
    · -- Case 1: P_top ∈ {I, Z}
      rw [hx0] at hK_eq
      have hbranches : P.toLin u₁.eval = u₂.eval ∧
          (if K.word.zVec 0 = 0 then (1 : ℂ) else -1) • P.toLin (L₁.toLin w₁.eval) =
            L₂.toLin w₂.eval := by
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · rw [hz0, consPauliLim_I_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          exact ⟨ha, by simp [hz0, hb]⟩
        · rw [hz1, consPauliLim_Z_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          exact ⟨ha, by simp [hz1, h10, hb]⟩
      have hu_eq : u₁ = u₂ :=
        max_reduced_unique ord hu₁ hu₂ (PauliLim.pauliEquiv_iff.mpr ⟨P, hP_ne, hbranches.1⟩)
      by_cases hL₁ : L₁.scalar = 0
      · have hL₁_zero : L₁ = 0 := isHighDeterministic_zero_of_scalar_zero hhd₁ hL₁
        have hL₂ : L₂.scalar = 0 := by
          have hrhs : L₂.toLin w₂.eval = 0 := by
            rw [← hbranches.2, (pauliLim_toLin_zero_iff hw₁_ne).mpr hL₁, map_zero, smul_zero]
          exact (pauliLim_toLin_zero_iff hw₂_ne).mp hrhs
        have hL₂_zero : L₂ = 0 := isHighDeterministic_zero_of_scalar_zero hhd₂ hL₂
        have hw_eq : w₁ = w₂ := by rw [← hzero₁ hL₁, ← hzero₂ hL₂, hu_eq]
        subst hu_eq hw_eq hL₁_zero hL₂_zero
        rfl
      · have hL₂ : L₂.scalar ≠ 0 := by
          intro h0
          have hlhs : (if K.word.zVec 0 = 0 then (1 : ℂ) else -1) •
              P.toLin (L₁.toLin w₁.eval) ≠ 0 := by
            apply smul_ne_zero
            · split_ifs <;> norm_num
            · exact PauliLim.toLin_ne_zero_of_ne_zero hP_ne
                (PauliLim.toLin_ne_zero_of_ne_zero hL₁ hw₁_ne)
          rw [hbranches.2, (pauliLim_toLin_zero_iff hw₂_ne).mpr h0] at hlhs
          exact hlhs rfl
        have hw_equiv : PauliLim.PauliEquiv w₁.eval w₂.eval := by
          set c : ℂ := if K.word.zVec 0 = 0 then 1 else -1
          have hc : c ≠ 0 := by unfold c; split_ifs <;> norm_num
          have hsc : (L₂⁻¹ * (c • (P * L₁))).scalar ≠ 0 := by
            apply PauliLim.scalar_mul_ne_zero (inv_ne_zero hL₂)
            rw [PauliLim.scalar_smul]
            exact mul_ne_zero hc (PauliLim.scalar_mul_ne_zero hP_ne hL₁)
          rw [PauliLim.pauliEquiv_iff]
          refine ⟨L₂⁻¹ * (c • (P * L₁)), hsc, ?_⟩
          rw [PauliLim.toLin_mul, PauliLim.toLin_smul, PauliLim.toLin_mul,
            LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hbranches.2,
            ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
            PauliLim.inv_mul_cancel_of_ne_zero hL₂, PauliLim.toLin_one, LinearMap.id_apply]
        have hw_eq : w₁ = w₂ := max_reduced_unique ord hw₁ hw₂ hw_equiv
        subst hu_eq hw_eq
        have hpeq : PauliLim.PauliEquiv
            (shannonVec u₁.eval (L₁.toLin w₁.eval))
            (shannonVec u₁.eval (L₂.toLin w₁.eval)) :=
          PauliLim.pauliEquiv_iff.mpr ⟨K, hK_ne', hK_eq'⟩
        have hL_eq : L₁ = L₂ := le_antisymm (hhd₁ L₂ hpeq) (hhd₂ L₁ (PauliLim.pauliEquiv_symm hpeq))
        subst hL_eq
        rfl
    · -- Case 2: P_top ∈ {X, Y} (`main.tex` lines 991–1008)
      rw [hx1] at hK_eq
      set y : ℂ := if K.word.zVec 0 = 0 then 1 else Complex.I
      set ystar : ℂ := if K.word.zVec 0 = 0 then 1 else -Complex.I
      have hy_norm : ‖y‖ = 1 := by unfold y; split_ifs <;> simp
      have hys_norm : ‖ystar‖ = 1 := by unfold ystar; split_ifs <;> simp
      have hy_ne : y ≠ 0 := by unfold y; split_ifs <;> [exact one_ne_zero; exact Complex.I_ne_zero]
      have hys_ne : ystar ≠ 0 := by
        unfold ystar; split_ifs <;> [exact one_ne_zero; exact neg_ne_zero.mpr Complex.I_ne_zero]
      have hbranches : ystar • P.toLin (L₁.toLin w₁.eval) = u₂.eval ∧
          y • P.toLin u₁.eval = L₂.toLin w₂.eval := by
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · rw [hz0, consPauliLim_X_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          simp [y, ystar, hz0, ha, hb]
        · rw [hz1, consPauliLim_Y_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [y, ystar, hz1, h10, ha, hb]
      have hL₁ : L₁.scalar ≠ 0 := by
        intro h0
        have hzero : u₂.eval = 0 := by
          rw [← hbranches.1, (pauliLim_toLin_zero_iff hw₁_ne).mpr h0, map_zero, smul_zero]
        exact hu₂_ne hzero
      have hL₂ : L₂.scalar ≠ 0 := by
        intro h0
        have hlhs : y • P.toLin u₁.eval ≠ 0 :=
          smul_ne_zero hy_ne (PauliLim.toLin_ne_zero_of_ne_zero hP_ne hu₁_ne)
        rw [hbranches.2, (pauliLim_toLin_zero_iff hw₂_ne).mpr h0] at hlhs
        exact hlhs rfl
      have hwu : w₁ = u₂ := max_reduced_unique ord hw₁ hu₂ <| PauliLim.pauliEquiv_iff.mpr
        ⟨ystar • (P * L₁),
          by rw [PauliLim.scalar_smul]; exact mul_ne_zero hys_ne
              (PauliLim.scalar_mul_ne_zero hP_ne hL₁),
          by rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply,
              LinearMap.comp_apply]; exact hbranches.1⟩
      have huw : u₁ = w₂ := max_reduced_unique ord hu₁ hw₂ <| PauliLim.pauliEquiv_iff.mpr
        ⟨L₂⁻¹ * (y • P),
          PauliLim.scalar_mul_ne_zero (inv_ne_zero hL₂)
            (by rw [PauliLim.scalar_smul]; exact mul_ne_zero hy_ne hP_ne),
          by rw [PauliLim.toLin_mul, PauliLim.toLin_smul, LinearMap.comp_apply,
              LinearMap.smul_apply, hbranches.2, ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
              PauliLim.inv_mul_cancel_of_ne_zero hL₂, PauliLim.toLin_one, LinearMap.id_apply]⟩
      by_cases hsame : u₁ = w₁
      · have hu_eq : u₁ = u₂ := hsame.trans hwu
        have hw_eq : w₁ = w₂ := hsame.symm.trans huw
        subst hu_eq hw_eq
        have hpeq : PauliLim.PauliEquiv
            (shannonVec u₁.eval (L₁.toLin w₁.eval))
            (shannonVec u₁.eval (L₂.toLin w₁.eval)) :=
          PauliLim.pauliEquiv_iff.mpr ⟨K, hK_ne', hK_eq'⟩
        have hL_eq : L₁ = L₂ := le_antisymm (hhd₁ L₂ hpeq) (hhd₂ L₁ (PauliLim.pauliEquiv_symm hpeq))
        subst hL_eq
        rfl
      · exfalso
        have hsame₂ : u₂ ≠ w₂ := fun heq ↦ hsame (huw.trans (heq.symm.trans hwu.symm))
        have hfix1 : (ystar • (P * L₁)).toLin w₁.eval = w₁.eval := by
          rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply, LinearMap.comp_apply,
            hbranches.1, hwu]
        have hnorm1 : ‖P.scalar‖ * ‖L₁.scalar‖ = 1 := by
          have h := PauliLim.norm_scalar_eq_one_of_toLin_eq_self hw₁_ne hfix1
          rw [PauliLim.scalar_smul, norm_mul, hys_norm, one_mul, PauliLim.norm_scalar_mul] at h
          exact h
        have hfix2 : (L₂⁻¹ * (y • P)).toLin u₁.eval = u₁.eval := by
          rw [PauliLim.toLin_mul, PauliLim.toLin_smul, LinearMap.comp_apply, LinearMap.smul_apply,
            hbranches.2, ← huw, ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
            PauliLim.inv_mul_cancel_of_ne_zero hL₂, PauliLim.toLin_one, LinearMap.id_apply]
        have hnorm2 : ‖L₂.scalar‖⁻¹ * ‖P.scalar‖ = 1 := by
          have h := PauliLim.norm_scalar_eq_one_of_toLin_eq_self hu₁_ne hfix2
          rw [PauliLim.norm_scalar_mul, PauliLim.scalar_inv, norm_inv, PauliLim.scalar_smul,
            norm_mul, hy_norm, one_mul] at h
          exact h
        have hP_eq_L₂ : ‖P.scalar‖ = ‖L₂.scalar‖ := by
          have hL₂_pos : ‖L₂.scalar‖ ≠ 0 := norm_ne_zero_iff.mpr hL₂
          calc ‖P.scalar‖ = ‖L₂.scalar‖ * (‖L₂.scalar‖⁻¹ * ‖P.scalar‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ hL₂_pos, one_mul]
            _ = ‖L₂.scalar‖ := by rw [hnorm2, mul_one]
        have hprod1 : ‖L₂.scalar‖ * ‖L₁.scalar‖ = 1 := by rwa [← hP_eq_L₂]
        have hle1 : ‖L₁.scalar‖ ≤ 1 := by
          rcases hmax₁ with h | h | ⟨_, h⟩
          · exact (hsame h).elim
          · exact le_of_lt h
          · exact le_of_eq h
        have hle2 : ‖L₂.scalar‖ ≤ 1 := by
          rcases hmax₂ with h | h | ⟨_, h⟩
          · exact (hsame₂ h).elim
          · exact le_of_lt h
          · exact le_of_eq h
        have h1_nonneg : 0 ≤ ‖L₁.scalar‖ := norm_nonneg _
        have h2_nonneg : 0 ≤ ‖L₂.scalar‖ := norm_nonneg _
        have hnormL1 : ‖L₁.scalar‖ = 1 := by nlinarith
        have hnormL2 : ‖L₂.scalar‖ = 1 := by nlinarith
        have hlt1 : (ord n).lt u₁ w₁ := by
          rcases hmax₁ with h | h | ⟨hlt, _⟩
          · exact (hsame h).elim
          · linarith
          · exact hlt
        have hlt2 : (ord n).lt u₂ w₂ := by
          rcases hmax₂ with h | h | ⟨hlt, _⟩
          · exact (hsame₂ h).elim
          · linarith
          · exact hlt
        rw [← hwu, ← huw] at hlt2
        let : LinearOrder (PauliLIMDD n) := ord n
        exact lt_asymm hlt1 hlt2

/-! ### 5. Constructive `toMaxReduced` (`main.tex:959–966`) & Appendix B canonicity -/

/-- Pick `(s, x) ∈ Bool × Bool` minimizing `f s x` (restricting to `x = false` when
`allowX = false`). -/
def pickMinBool2 {n : ℕ} (f : Bool → Bool → PauliLim n) (allowX : Bool) : Bool × Bool :=
  let best0 := if f true false ≤ f false false then (true, false) else (false, false)
  if allowX then
    let best1 := if f true true ≤ f false true then (true, true) else (false, true)
    if f best1.1 best1.2 ≤ f best0.1 best0.2 then best1 else best0
  else best0

private lemma pickMinBool2_spec {n : ℕ} (f : Bool → Bool → PauliLim n) (allowX : Bool) :
    (allowX = false → (pickMinBool2 f allowX).2 = false) ∧
    ∀ s x : Bool, (allowX = false → x = false) →
      f (pickMinBool2 f allowX).1 (pickMinBool2 f allowX).2 ≤ f s x := by
  set b0 := if f true false ≤ f false false then (true, false) else (false, false)
  have hb0_snd : b0.2 = false := by by_cases h : f true false ≤ f false false <;> simp [b0, h]
  have h0 : ∀ t : Bool, f b0.1 b0.2 ≤ f t false := fun t ↦ by
    by_cases h : f true false ≤ f false false <;> dsimp only [b0]
    · simp only [h, ↓reduceIte]; cases t <;> [exact h; exact le_rfl]
    · simp only [h, ↓reduceIte]; cases t <;> [exact le_rfl; exact le_of_not_ge h]
  cases ha : allowX
  · refine ⟨fun _ ↦ ?_, fun s x hx ↦ ?_⟩
    · simp only [pickMinBool2, Bool.false_eq_true, ↓reduceIte]
      exact hb0_snd
    · rw [hx rfl]
      simpa only [pickMinBool2, Bool.false_eq_true, ↓reduceIte] using h0 s
  · set b1 := if f true true ≤ f false true then (true, true) else (false, true)
    have h1 : ∀ t : Bool, f b1.1 b1.2 ≤ f t true := fun t ↦ by
      by_cases h : f true true ≤ f false true <;> dsimp only [b1]
      · simp only [h, ↓reduceIte]; cases t <;> [exact h; exact le_rfl]
      · simp only [h, ↓reduceIte]; cases t <;> [exact le_rfl; exact le_of_not_ge h]
    refine ⟨by simp, fun s x _ ↦ ?_⟩
    simp only [pickMinBool2, ↓reduceIte]
    change f (if f b1.1 b1.2 ≤ f b0.1 b0.2 then b1 else b0).1
        (if f b1.1 b1.2 ≤ f b0.1 b0.2 then b1 else b0).2 ≤ f s x
    by_cases h2 : f b1.1 b1.2 ≤ f b0.1 b0.2
    · simp only [h2, ↓reduceIte]; cases x <;> [exact le_trans h2 (h0 s); exact h1 s]
    · simp only [h2, ↓reduceIte]; cases x <;> [exact h0 s; exact le_trans (le_of_not_ge h2) (h1 s)]

/-- Constructive High Determinism step (`main.tex` Sections 3.1–3.2 & line 963):
given REF stabilizer generating lists `S₀, S₁` for canonical children `u, w` and nonzero high
label `L`, runs `singleChildMinimize` (when `sameChild = true`) or `zassenhausMinimize` (when
`sameChild = false`), then minimizes over `(s, x) ∈ Bool × Bool`, returning `(edgeUpdate, L_min)`.
-/
def highDetStep {n : ℕ} (S₀ S₁ : List (Fin (2 * n) × PauliOp (Fin n))) (L : PauliLim n)
    (sameChild : Bool) : PauliLim (n + 1) × PauliLim n :=
  let (g, h) :=
    if sameChild then
      ((1 : PauliOp (Fin n)), (singleChildMinimize S₀ L.word).right)
    else
      let r := zassenhausMinimize (S₀.map Prod.snd) (S₁.map Prod.snd) L.word
      (r.mid, r.right)
  let (s, x) := pickMinBool2 (fun s x ↦ ucanTerm L.scalar L.word g h s x) sameChild
  let Lmin := ucanTerm L.scalar L.word g h s x
  let edgeUpd :=
    (if x then consPauliLim 1 0 L else 1) *
      PauliLim.ofPauliOp (consPauliOp 0 (if s then 1 else 0) g)
  (edgeUpd, Lmin)

private lemma highDetStep_spec {n : ℕ} {u w : PauliLIMDD n} (hu : u.eval ≠ 0) (hw : w.eval ≠ 0)
    (hcan : PauliLim.PauliEquiv u.eval w.eval → u = w)
    {L : PauliLim n} (hL : L.scalar ≠ 0)
    {S₀ S₁ : List (Fin (2 * n) × PauliOp (Fin n))}
    (hS₀_strict : (S₀.map Prod.fst).Pairwise (· < ·))
    (hS₀_lead : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hS₀_gen : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = stateStabilizer u.eval)
    (hS₁_gen : Subgroup.closure {h | ∃ p ∈ S₁, p.2 = h} = stateStabilizer w.eval)
    (sameChild : Bool) (hsame : sameChild = true ↔ u = w) :
    let res := highDetStep S₀ S₁ L sameChild
    res.1.scalar ≠ 0 ∧
    res.2.scalar ≠ 0 ∧
    (u ≠ w → ‖res.2.scalar‖ = ‖L.scalar‖) ∧
    res.1.toLin (shannonVec u.eval (res.2.toLin w.eval)) =
      shannonVec u.eval (L.toLin w.eval) ∧
    IsHighDeterministic u res.2 w := by
  classical
  set G₀ := stateStabilizerCode u.eval hu
  set G₁ := stateStabilizerCode w.eval hw
  have hG₀ : G₀.stabilizer = stateStabilizer u.eval := stateStabilizerCode_stabilizer u.eval hu
  have hG₁ : G₁.stabilizer = stateStabilizer w.eval := stateStabilizerCode_stabilizer w.eval hw
  have hS₀_code : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = G₀.stabilizer :=
    hS₀_gen.trans hG₀.symm
  have hS₀_map : Subgroup.closure {g | g ∈ S₀.map Prod.snd} = G₀.stabilizer := by
    simpa [Set.mem_ofPred_eq] using hS₀_code
  have hS₁_map : Subgroup.closure {h | h ∈ S₁.map Prod.snd} = G₁.stabilizer := by
    simpa [Set.mem_ofPred_eq] using (hS₁_gen.trans hG₁.symm)
  let pair : PauliOp (Fin n) × PauliOp (Fin n) :=
    if sameChild then ((1 : PauliOp (Fin n)), (singleChildMinimize S₀ L.word).right)
    else let r := zassenhausMinimize (S₀.map Prod.snd) (S₁.map Prod.snd) L.word
      (r.mid, r.right)
  have hpair_spec : pair.1 ∈ G₀.stabilizer ∧ pair.2 ∈ G₁.stabilizer ∧
      ∀ g ∈ G₀.stabilizer, ∀ h ∈ G₁.stabilizer,
        toLex (PauliWord.ofPauliOp (pair.1 * L.word.toPauliOp * pair.2)).revbin ≤
          toLex (PauliWord.ofPauliOp (g * L.word.toPauliOp * h)).revbin := by
    by_cases hsc : sameChild = true
    · have huw : u = w := hsame.mp hsc
      subst huw
      have hsc_min := singleChildMinimize_correct (G₀ := G₀) S₀ L.word hS₀_strict hS₀_lead
        hS₀_code
      have hp_eq : pair = (1, (singleChildMinimize S₀ L.word).right) := by simp [pair, hsc]
      rw [hp_eq]
      refine ⟨G₀.stabilizer.one_mem, hG₁.symm ▸ hG₀ ▸ hsc_min.2.1, fun g hg h hh ↦ ?_⟩
      simpa [hsc_min.1] using hsc_min.2.2.2 g hg h (hG₀ ▸ hG₁ ▸ hh)
    · have hsc_f : sameChild = false := Bool.eq_false_iff.mpr hsc
      have hz := zassenhausMinimize_correct (G₀ := G₀) (G₁ := G₁) L.word hS₀_map hS₁_map
      simpa [pair, hsc_f] using hz
  obtain ⟨hg_mem, hh_mem, hword_min⟩ := hpair_spec
  set sx := pickMinBool2 (fun s x ↦ ucanTerm L.scalar L.word pair.1 pair.2 s x) sameChild
  obtain ⟨hsx_x, hsx_min⟩ :=
    pickMinBool2_spec (fun s x ↦ ucanTerm L.scalar L.word pair.1 pair.2 s x) sameChild
  have hucan_min := greedy_minimization_achieves_ucan G₀ G₁ L.scalar L.word sameChild
    hg_mem hh_mem hword_min hsx_x hsx_min
  rw [isUcanMinimizer_iff] at hucan_min
  have hg_stab : pair.1 ∈ stateStabilizer u.eval := hG₀ ▸ hg_mem
  have hh_stab : pair.2 ∈ stateStabilizer w.eval := hG₁ ▸ hh_mem
  have hx_imp : sx.2 = true → u.eval = w.eval ∧ L.scalar ≠ 0 := by
    intro hx1
    have hsc : sameChild = true := by
      by_contra hne
      exact Bool.false_ne_true ((hsx_x (Bool.eq_false_iff.mpr hne)).symm.trans hx1)
    exact ⟨congrArg PauliLIMDD.eval (hsame.mp hsc), hL⟩
  have hLmin_ne : (ucanTerm L.scalar L.word pair.1 pair.2 sx.1 sx.2).scalar ≠ 0 := by
    rw [scalar_ucanTerm]
    have h1 : (if sx.1 then (-1 : ℂ) else 1) ≠ 0 := by cases sx.1 <;> norm_num
    have h2 : (if sx.2 then L.scalar⁻¹ else L.scalar) ≠ 0 := by
      cases sx.2 <;> [exact hL; exact inv_ne_zero hL]
    exact mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ Complex.I_ne_zero)
  have hnorm : u ≠ w → ‖(ucanTerm L.scalar L.word pair.1 pair.2 sx.1 sx.2).scalar‖ =
      ‖L.scalar‖ := by
    intro hne
    have hsf : sameChild = false := Bool.eq_false_iff.mpr (fun h ↦ hne (hsame.mp h))
    rw [scalar_ucanTerm, hsx_x hsf]
    cases sx.1 <;> simp
  have hedge_ne : ((if sx.2 then consPauliLim 1 0 L else 1) *
      PauliLim.ofPauliOp (consPauliOp 0 (if sx.1 then 1 else 0) pair.1)).scalar ≠ 0 := by
    apply PauliLim.scalar_mul_ne_zero _ (PauliLim.scalar_ofPauliOp_ne_zero _)
    cases sx.2 <;> [exact one_ne_zero; simpa using hL]
  have heq_vec : ((if sx.2 then consPauliLim 1 0 L else 1) *
      PauliLim.ofPauliOp (consPauliOp 0 (if sx.1 then 1 else 0) pair.1)).toLin
        (shannonVec u.eval ((ucanTerm L.scalar L.word pair.1 pair.2 sx.1 sx.2).toLin w.eval)) =
      shannonVec u.eval (L.toLin w.eval) := by
    rw [PauliLim.toLin_mul, LinearMap.comp_apply, PauliLim.toLin_ofPauliOp]
    have hL_eta : (⟨L.scalar, L.word⟩ : PauliLim n) = L := rfl
    have heq := shannonVec_eq_pauli_mul_ucan u.eval w.eval L.scalar L.word hg_stab hh_stab hu
      sx.1 sx.2 hx_imp
    rw [hL_eta] at heq; exact heq.symm
  have hhd : IsHighDeterministic u (ucanTerm L.scalar L.word pair.1 pair.2 sx.1 sx.2) w := by
    intro L' hL'
    have hL_eta : (⟨L.scalar, L.word⟩ : PauliLim n) = L := rfl
    have hequiv := pauliEquiv_ucan u.eval w.eval L.scalar L.word hg_stab hh_stab sx.1 sx.2 hx_imp
    have hL'_from_L : PauliLim.PauliEquiv
        (shannonVec u.eval ((⟨L.scalar, L.word⟩ : PauliLim n).toLin w.eval))
        (shannonVec u.eval (L'.toLin w.eval)) := by
      rw [hL_eta]; exact PauliLim.pauliEquiv_trans hequiv hL'
    rw [pauliEquiv_shannon_iff_exists_ucanTerm hu hw hcan hL L.word] at hL'_from_L
    rcases hL'_from_L with ⟨g', h', s', x', hg', hh', hx', rfl⟩
    exact hucan_min.2.2.2 g' (hG₀.symm ▸ hg') h' (hG₁.symm ▸ hh') s' x'
      (fun hsf ↦ hx' (fun heq ↦ Bool.false_ne_true (hsf.symm.trans (hsame.mpr heq))))
  exact ⟨hedge_ne, hLmin_ne, hnorm, heq_vec, hhd⟩

private def maxRedFinishNode {n : ℕ} (u' w' : PauliLIMDD n)
    (S₀' S₁' : List (Fin (2 * n) × PauliOp (Fin n))) (L' : PauliLim n)
    (C'' : PauliLim (n + 1)) (sameChild : Bool) :
    PauliLim (n + 1) × PauliLIMDD (n + 1) × List (Fin (2 * (n + 1)) × PauliOp (Fin (n + 1))) :=
  let hd := highDetStep S₀' S₁' L' sameChild
  let S_new :=
    if sameChild then
      findStabGensSingleChild S₀' hd.2.scalar hd.2.word
    else
      findStabGensTwoChildRef (S₀'.map Prod.snd) (S₁'.map Prod.snd) hd.2.scalar hd.2.word false
  (C'' * hd.1, .node 1 u' hd.2 w', S_new)

private lemma maxRedFinishNode_spec {n : ℕ} (ord : ∀ k, LinearOrder (PauliLIMDD k))
    {u' w' : PauliLIMDD n} (hu'_mr : IsMaxReduced ord u') (hw'_mr : IsMaxReduced ord w')
    {S₀' S₁' : List (Fin (2 * n) × PauliOp (Fin n))} {L' : PauliLim n} {C'' : PauliLim (n + 1)}
    (sameChild : Bool) (hsame : sameChild = true ↔ u' = w')
    (hL'_ne : L'.scalar ≠ 0) (hC''_ne : C''.scalar ≠ 0)
    (hmp' : SatisfiesMaxPrecedence (ord n) u' L' w')
    (hS₀'_pw : (S₀'.map Prod.fst).Pairwise (· < ·))
    (hS₀'_ld : ∀ p ∈ S₀', IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1)
    (hS₀'_gen : Subgroup.closure {g | ∃ p ∈ S₀', p.2 = g} = stateStabilizer u'.eval)
    (hS₁'_gen : Subgroup.closure {h | ∃ p ∈ S₁', p.2 = h} = stateStabilizer w'.eval)
    {target : QubitHilbert (Fin (n + 1))}
    (hC''_eq : C''.toLin (shannonVec u'.eval (L'.toLin w'.eval)) = target) :
    let res := maxRedFinishNode u' w' S₀' S₁' L' C'' sameChild
    res.1.scalar ≠ 0 ∧
    IsMaxReduced ord res.2.1 ∧
    res.1.toLin res.2.1.eval = target ∧
    (res.2.2.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ res.2.2, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
    Subgroup.closure {P | ∃ p ∈ res.2.2, p.2 = P} = stateStabilizer res.2.1.eval := by
  classical
  have hcan' : PauliLim.PauliEquiv u'.eval w'.eval → u' = w' :=
    fun h ↦ max_reduced_unique ord hu'_mr hw'_mr h
  obtain ⟨hedge_ne, hLmin_ne, hnorm_eq, heq_hd, hhd⟩ :=
    highDetStep_spec hu'_mr.eval_ne_zero hw'_mr.eval_ne_zero hcan' hL'_ne
      hS₀'_pw hS₀'_ld hS₀'_gen hS₁'_gen sameChild hsame
  let edgeUpd := (highDetStep S₀' S₁' L' sameChild).1
  let L_min := (highDetStep S₀' S₁' L' sameChild).2
  have hmp_min : SatisfiesMaxPrecedence (ord n) u' L_min w' := by
    dsimp only [L_min]
    by_cases heq : u' = w'
    · exact Or.inl heq
    · have hne_norm := hnorm_eq heq
      rcases hmp' with h | h | ⟨hlt, h1⟩
      · exact (heq h).elim
      · exact Or.inr (Or.inl (by rwa [hne_norm]))
      · exact Or.inr (Or.inr ⟨hlt, by rwa [hne_norm]⟩)
  let S_new := if sameChild then findStabGensSingleChild S₀' L_min.scalar L_min.word
    else findStabGensTwoChildRef (S₀'.map Prod.snd) (S₁'.map Prod.snd) L_min.scalar L_min.word false
  have hS_new_ok : (S_new.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ S_new, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
      Subgroup.closure {P | ∃ p ∈ S_new, p.2 = P} =
        stateStabilizer (shannonVec u'.eval (L_min.toLin w'.eval)) := by
    have hLmin_eta : (⟨L_min.scalar, L_min.word⟩ : PauliLim n) = L_min := rfl
    by_cases hsc : sameChild = true
    · have huw : u' = w' := hsame.mp hsc
      obtain ⟨hpw, hld, _, _, hcl⟩ := findStabGensSingleChild_correct
        hu'_mr.eval_ne_zero L_min.scalar L_min.word S₀' hS₀'_pw hS₀'_ld hS₀'_gen
      simp only [S_new, hsc, ↓reduceIte]
      exact ⟨hpw, hld, by rw [hcl, hLmin_eta, huw]⟩
    · have hsc_f : sameChild = false := Bool.eq_false_iff.mpr hsc
      have huw_ne : u' ≠ w' := fun h ↦ hsc (hsame.mpr h)
      have hS₀_set : {g | g ∈ S₀'.map Prod.snd} = {g | ∃ p ∈ S₀', p.2 = g} := by ext g; simp
      have hS₁_set : {h | h ∈ S₁'.map Prod.snd} = {h | ∃ p ∈ S₁', p.2 = h} := by ext h; simp
      have h2 := findStabGensTwoChildRef_correct hu'_mr.eval_ne_zero hw'_mr.eval_ne_zero
        (fun h ↦ congrArg PauliLIMDD.eval (hcan' h)) L_min.scalar L_min.word
        (by rw [hS₀_set, hS₀'_gen]) (by rw [hS₁_set, hS₁'_gen])
      have hdec_f : decide (u'.eval = w'.eval) = false := decide_eq_false fun hev ↦
        huw_ne (hcan' (by rw [hev]; exact PauliLim.pauliEquiv_refl _))
      simp only [S_new, hsc_f, Bool.false_eq_true, ↓reduceIte]
      rw [hdec_f] at h2
      simpa [hLmin_eta] using h2
  dsimp only [maxRedFinishNode]
  refine ⟨PauliLim.scalar_mul_ne_zero hC''_ne hedge_ne,
    ⟨hu'_mr, hw'_mr, rfl, fun h0 ↦ (hLmin_ne h0).elim, hmp_min, hhd⟩, ?_,
    hS_new_ok.1, hS_new_ok.2.1, ?_⟩
  · rw [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply,
      PauliLim.toLin_mul, LinearMap.comp_apply, heq_hd, hC''_eq]
  · simpa [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply] using hS_new_ok.2.2

/-- Constructive bottom-up translation (`main.tex` lines 959–966):
recursively translates child nodes, applies low factoring, enforces max precedence (swapping
children when needed), minimizes the high label via `highDetStep` (`singleChildMinimize` /
`zassenhausMinimize`), and propagates the REF stabilizer generating list bottom-up. Returns
`(incomingEdge, maxReducedNode, stabRef)`. -/
def toMaxReducedWithEdge (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    {n : ℕ} → (v : PauliLIMDD n) →
    PauliLim n × PauliLIMDD n × List (Fin (2 * n) × PauliOp (Fin n))
  | 0, .leaf => (1, .leaf, [])
  | n + 1, .node lowL u highL w =>
    if lowL.scalar = 0 ∨ u.eval = 0 then
      let (L₁, w_mr, S₁) := toMaxReducedWithEdge ord w
      let L_high := highL * L₁
      (consPauliLim 1 0 L_high, .node 1 w_mr 0 w_mr, findStabGensSingleChild S₁ 0 0)
    else if highL.scalar = 0 ∨ w.eval = 0 then
      let (L₀, u_mr, S₀) := toMaxReducedWithEdge ord u
      let L_low := lowL * L₀
      (consPauliLim 0 0 L_low, .node 1 u_mr 0 u_mr, findStabGensSingleChild S₀ 0 0)
    else
      let (L₀, u_mr, S₀) := toMaxReducedWithEdge ord u
      let (L₁, w_mr, S₁) := toMaxReducedWithEdge ord w
      -- Low factoring (main.tex:962)
      let L_low := lowL * L₀
      let L_high := highL * L₁
      let C' := consPauliLim 0 0 L_low
      let L_fact := L_low⁻¹ * L_high
      -- Max precedence (main.tex:963)
      let sameChild := @decide (u_mr = w_mr) (Classical.propDecidable _)
      let swap := u_mr ≠ w_mr ∧
        (1 < ‖L_fact.scalar‖ ∨ (‖L_fact.scalar‖ = 1 ∧ (ord n).lt w_mr u_mr))
      if swap then
        maxRedFinishNode w_mr u_mr S₁ S₀ L_fact⁻¹ (C' * consPauliLim 1 0 L_fact) sameChild
      else
        maxRedFinishNode u_mr w_mr S₀ S₁ L_fact C' sameChild

theorem toMaxReducedWithEdge_spec (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    ∀ {n : ℕ} (v : PauliLIMDD n), v.eval ≠ 0 →
      let res := toMaxReducedWithEdge ord v
      res.1.scalar ≠ 0 ∧
      IsMaxReduced ord res.2.1 ∧
      res.1.toLin res.2.1.eval = v.eval ∧
      (res.2.2.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ res.2.2, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1) ∧
      Subgroup.closure {P | ∃ p ∈ res.2.2, p.2 = P} = stateStabilizer res.2.1.eval
  | 0, .leaf, _ => by
    refine ⟨one_ne_zero, trivial, by simp [toMaxReducedWithEdge], List.Pairwise.nil,
      (fun _ h ↦ by cases h), ?_⟩
    simpa [toMaxReducedWithEdge] using
      (stateStabilizer_zero_qubits PauliLIMDD.leaf.eval PauliLIMDD.eval_leaf_ne_zero).symm
  | n + 1, .node lowL u highL w, hv => by
    classical
    dsimp only
    have h0_eq : (⟨0, 0⟩ : PauliLim n) = 0 := rfl
    by_cases hlow0 : lowL.scalar = 0 ∨ u.eval = 0
    · have hlow_zero : lowL.toLin u.eval = 0 := by
        rcases hlow0 with h | h
        · rw [PauliLim.toLin_eq_smul, h, zero_smul, LinearMap.zero_apply]
        · rw [h, map_zero]
      have hhigh_ne : highL.toLin w.eval ≠ 0 := by
        intro h0; apply hv
        rw [PauliLIMDD.eval_node, hlow_zero, h0]; ext x
        have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
        rcases zmod2_cases_mr (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp
      have hhigh_sc : highL.scalar ≠ 0 := fun h0 ↦
        hhigh_ne (by rw [PauliLim.toLin_eq_smul, h0, zero_smul, LinearMap.zero_apply])
      have hw_ne : w.eval ≠ 0 := fun h0 ↦ hhigh_ne (by rw [h0, map_zero])
      obtain ⟨hL₁_ne, hw_mr, hL₁_eq, hS₁_pw, hS₁_ld, hS₁_gen⟩ :=
        toMaxReducedWithEdge_spec ord w hw_ne
      set L₁ := (toMaxReducedWithEdge ord w).1
      set w_mr := (toMaxReducedWithEdge ord w).2.1
      set S₁ := (toMaxReducedWithEdge ord w).2.2
      obtain ⟨hS_pw, hS_ld, _, _, hS_gen⟩ :=
        findStabGensSingleChild_correct hw_mr.eval_ne_zero 0 0 S₁ hS₁_pw hS₁_ld hS₁_gen
      rw [h0_eq, PauliLim.toLin_zero, LinearMap.zero_apply] at hS_gen
      have hres_eq : toMaxReducedWithEdge ord (.node lowL u highL w) =
          (consPauliLim 1 0 (highL * L₁), .node 1 w_mr 0 w_mr,
            findStabGensSingleChild S₁ 0 0) := by
        simp [toMaxReducedWithEdge, hlow0, L₁, w_mr, S₁]
      rw [hres_eq]
      refine ⟨?_, ⟨hw_mr, hw_mr, rfl, fun _ ↦ rfl, Or.inl rfl, isHighDeterministic_zero w_mr w_mr⟩,
        ?_, hS_pw, hS_ld, ?_⟩
      · simpa using PauliLim.scalar_mul_ne_zero hhigh_sc hL₁_ne
      · rw [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply, PauliLim.toLin_zero,
          LinearMap.zero_apply, consPauliLim_X_toLin_shannon, map_zero, PauliLim.toLin_mul,
          LinearMap.comp_apply, hL₁_eq, PauliLIMDD.eval_node, hlow_zero]
      · simpa [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply] using hS_gen
    · have hlow_sc : lowL.scalar ≠ 0 := fun h ↦ hlow0 (Or.inl h)
      have hu_ne : u.eval ≠ 0 := fun h ↦ hlow0 (Or.inr h)
      by_cases hhigh0 : highL.scalar = 0 ∨ w.eval = 0
      · have hhigh_zero : highL.toLin w.eval = 0 := by
          rcases hhigh0 with h | h
          · rw [PauliLim.toLin_eq_smul, h, zero_smul, LinearMap.zero_apply]
          · rw [h, map_zero]
        obtain ⟨hL₀_ne, hu_mr, hL₀_eq, hS₀_pw, hS₀_ld, hS₀_gen⟩ :=
          toMaxReducedWithEdge_spec ord u hu_ne
        set L₀ := (toMaxReducedWithEdge ord u).1
        set u_mr := (toMaxReducedWithEdge ord u).2.1
        set S₀ := (toMaxReducedWithEdge ord u).2.2
        obtain ⟨hS_pw, hS_ld, _, _, hS_gen⟩ :=
          findStabGensSingleChild_correct hu_mr.eval_ne_zero 0 0 S₀ hS₀_pw hS₀_ld hS₀_gen
        rw [h0_eq, PauliLim.toLin_zero, LinearMap.zero_apply] at hS_gen
        have hres_eq : toMaxReducedWithEdge ord (.node lowL u highL w) =
            (consPauliLim 0 0 (lowL * L₀), .node 1 u_mr 0 u_mr,
              findStabGensSingleChild S₀ 0 0) := by
          simp [toMaxReducedWithEdge, hlow0, hhigh0, L₀, u_mr, S₀]
        rw [hres_eq]
        refine ⟨?_, ⟨hu_mr, hu_mr, rfl, fun _ ↦ rfl, Or.inl rfl,
          isHighDeterministic_zero u_mr u_mr⟩, ?_, hS_pw, hS_ld, ?_⟩
        · simpa using PauliLim.scalar_mul_ne_zero hlow_sc hL₀_ne
        · rw [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply, PauliLim.toLin_zero,
            LinearMap.zero_apply, consPauliLim_I_toLin_shannon, map_zero, PauliLim.toLin_mul,
            LinearMap.comp_apply, hL₀_eq, PauliLIMDD.eval_node, hhigh_zero]
        · simpa [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply] using hS_gen
      · have hhigh_sc : highL.scalar ≠ 0 := fun h ↦ hhigh0 (Or.inl h)
        have hw_ne : w.eval ≠ 0 := fun h ↦ hhigh0 (Or.inr h)
        obtain ⟨hL₀_ne, hu_mr, hL₀_eq, hS₀_pw, hS₀_ld, hS₀_gen⟩ :=
          toMaxReducedWithEdge_spec ord u hu_ne
        obtain ⟨hL₁_ne, hw_mr, hL₁_eq, hS₁_pw, hS₁_ld, hS₁_gen⟩ :=
          toMaxReducedWithEdge_spec ord w hw_ne
        set L₀ := (toMaxReducedWithEdge ord u).1
        set u_mr := (toMaxReducedWithEdge ord u).2.1
        set S₀ := (toMaxReducedWithEdge ord u).2.2
        set L₁ := (toMaxReducedWithEdge ord w).1
        set w_mr := (toMaxReducedWithEdge ord w).2.1
        set S₁ := (toMaxReducedWithEdge ord w).2.2
        set L_low := lowL * L₀
        set L_high := highL * L₁
        have hL_low_ne : L_low.scalar ≠ 0 := PauliLim.scalar_mul_ne_zero hlow_sc hL₀_ne
        have hL_high_ne : L_high.scalar ≠ 0 := PauliLim.scalar_mul_ne_zero hhigh_sc hL₁_ne
        set C' := consPauliLim 0 0 L_low
        set L_fact := L_low⁻¹ * L_high
        have hC'_ne : C'.scalar ≠ 0 := by simpa [C'] using hL_low_ne
        have hL_fact_ne : L_fact.scalar ≠ 0 :=
          PauliLim.scalar_mul_ne_zero (inv_ne_zero hL_low_ne) hL_high_ne
        have hfact_eq : C'.toLin (shannonVec u_mr.eval (L_fact.toLin w_mr.eval)) =
            (PauliLIMDD.node lowL u highL w).eval := by
          rw [consPauliLim_I_toLin_shannon, PauliLIMDD.eval_node]
          congr 1
          · rw [← hL₀_eq, ← LinearMap.comp_apply, ← PauliLim.toLin_mul]
          · change (L_low.toLin ∘ₗ L_fact.toLin) w_mr.eval = highL.toLin w.eval
            rw [← PauliLim.toLin_mul, ← pauliLim_mul_assoc hL_low_ne (inv_ne_zero hL_low_ne)
                hL_high_ne, PauliLim.mul_inv_cancel_of_ne_zero hL_low_ne,
                pauliLim_one_mul hL_high_ne, PauliLim.toLin_mul, LinearMap.comp_apply, hL₁_eq]
        set sameChild := @decide (u_mr = w_mr) (Classical.propDecidable _)
        set swap := u_mr ≠ w_mr ∧
          (1 < ‖L_fact.scalar‖ ∨ (‖L_fact.scalar‖ = 1 ∧ (ord n).lt w_mr u_mr))
        have hsame_id : sameChild = true ↔ u_mr = w_mr :=
          ⟨@of_decide_eq_true _ (Classical.propDecidable _),
            @decide_eq_true _ (Classical.propDecidable _)⟩
        have hbase : toMaxReducedWithEdge ord (PauliLIMDD.node lowL u highL w) =
            if swap then
              maxRedFinishNode w_mr u_mr S₁ S₀ L_fact⁻¹ (C' * consPauliLim 1 0 L_fact) sameChild
            else maxRedFinishNode u_mr w_mr S₀ S₁ L_fact C' sameChild := by
          simp only [toMaxReducedWithEdge, hlow0, hhigh0, ↓reduceIte]
          rfl
        by_cases hsw : swap
        · rw [hbase]; simp only [hsw, ↓reduceIte]
          refine maxRedFinishNode_spec ord hw_mr hu_mr sameChild (hsame_id.trans eq_comm)
            (inv_ne_zero hL_fact_ne)
            (PauliLim.scalar_mul_ne_zero hC'_ne (by simpa using hL_fact_ne)) ?_
            hS₁_pw hS₁_ld hS₁_gen hS₀_gen ?_
          · rcases hsw.2 with hgt | ⟨heq1, hlt⟩
            · right; left; rw [PauliLim.scalar_inv, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
            · right; right; exact ⟨hlt, by rw [PauliLim.scalar_inv, norm_inv, heq1, inv_one]⟩
          · rw [PauliLim.toLin_mul, LinearMap.comp_apply, consPauliLim_X_toLin_shannon,
              ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
              PauliLim.mul_inv_cancel_of_ne_zero hL_fact_ne, PauliLim.toLin_one,
              LinearMap.id_apply, hfact_eq]
        · rw [hbase]; simp only [hsw, ↓reduceIte]
          refine maxRedFinishNode_spec ord hu_mr hw_mr sameChild hsame_id hL_fact_ne hC'_ne ?_
            hS₀_pw hS₀_ld hS₀_gen hS₁_gen hfact_eq
          by_contra hnot
          rw [satisfiesMaxPrecedence_iff] at hnot
          push Not at hnot
          rcases lt_or_eq_of_le hnot.2.1 with hgt1 | heq1
          · exact hsw ⟨hnot.1, Or.inl hgt1⟩
          · let : LinearOrder (PauliLIMDD n) := ord n
            rcases lt_trichotomy u_mr w_mr with hlt | heq | hlt
            · exact hnot.2.2 hlt heq1.symm
            · exact hnot.1 heq
            · exact hsw ⟨hnot.1, Or.inr ⟨heq1.symm, hlt⟩⟩

/-- Constructive bottom-up translation of any nonzero-eval Pauli-LIMDD (in particular any
reduced Pauli-LIMDD) into its unique max-reduced representative (`main.tex` lines 960–966),
using low factoring, max precedence, Zassenhaus/single-child high determinism, and recursive
REF stabilizer finding. -/
def toMaxReduced (ord : ∀ k, LinearOrder (PauliLIMDD k))
    {n : ℕ} (v : PauliLIMDD n) (_hv : v.eval ≠ 0) : PauliLIMDD n :=
  (toMaxReducedWithEdge ord v).2.1

/-- Correctness of `toMaxReduced` (`main.tex` lines 960–966): for any nonzero Pauli-LIMDD `v`,
`toMaxReduced ord v hv` is max-reduced and Pauli-equivalent to `v` (and hence the unique such
node by `max_reduced_unique`). -/
theorem toMaxReduced_spec {n : ℕ} (ord : ∀ k, LinearOrder (PauliLIMDD k))
    (v : PauliLIMDD n) (hv : v.eval ≠ 0) :
    IsMaxReduced ord (toMaxReduced ord v hv) ∧
      PauliLim.PauliEquiv (toMaxReduced ord v hv).eval v.eval := by
  obtain ⟨hC_ne, hv_mr, hC_eq, _⟩ := toMaxReducedWithEdge_spec ord v hv
  exact ⟨hv_mr, PauliLim.pauliEquiv_iff.mpr ⟨(toMaxReducedWithEdge ord v).1, hC_ne, hC_eq⟩⟩

private def ofVec : {n : ℕ} → QubitHilbert (Fin n) → PauliLim n × PauliLIMDD n
  | 0, φ => (⟨φ Fin.elim0, 0⟩, .leaf)
  | _ + 1, φ =>
    let r₀ := ofVec (lowBranch φ)
    let r₁ := ofVec (highBranch φ)
    (1, .node r₀.1 r₀.2 r₁.1 r₁.2)

private lemma ofVec_spec : ∀ {n : ℕ} (φ : QubitHilbert (Fin n)),
    (ofVec φ).1.toLin (ofVec φ).2.eval = φ ∧
      (φ ≠ 0 → (ofVec φ).1.scalar ≠ 0 ∧ (ofVec φ).2.eval ≠ 0)
  | 0, φ => by
    have heq : (⟨φ Fin.elim0, 0⟩ : PauliLim 0).toLin PauliLIMDD.leaf.eval = φ := by
      ext x
      have hx : x = Fin.elim0 := funext fun q ↦ Fin.elim0 q
      rw [hx, PauliLim.toLin_eq_smul, PauliWord.toPauliOp_zero, PauliOp.toLin_one]
      simp [PauliLIMDD.eval]
    refine ⟨heq, fun hφ ↦ ⟨?_, PauliLIMDD.eval_leaf_ne_zero⟩⟩
    intro h0; apply hφ; ext x
    have hx : x = Fin.elim0 := funext fun q ↦ Fin.elim0 q
    change φ x = 0; rw [hx]; simpa [ofVec] using h0
  | n + 1, φ => by
    have ih₀ := (ofVec_spec (lowBranch φ)).1
    have ih₁ := (ofVec_spec (highBranch φ)).1
    have heq : (ofVec φ).1.toLin (ofVec φ).2.eval = φ := by
      simp only [ofVec, PauliLim.toLin_one, LinearMap.id_apply, PauliLIMDD.eval_node, ih₀, ih₁]
      exact (shannon_decomp φ).symm
    refine ⟨heq, fun hφ ↦ ⟨by simp [ofVec], fun h0 ↦ hφ ?_⟩⟩
    rw [h0, map_zero] at heq; exact heq.symm

/-- **Existence part of Appendix B (`main.tex` lines 959–966)**:
Every nonzero $n$-qubit state vector $\lvert\phi\rangle$ is Pauli-equivalent to some max-reduced
Pauli-LIMDD node $v$. -/
theorem max_reduced_exists (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    ∀ {n : ℕ} (φ : QubitHilbert (Fin n)), φ ≠ 0 →
      ∃ v : PauliLIMDD n, IsMaxReduced ord v ∧ PauliLim.PauliEquiv v.eval φ := by
  intro n φ hφ
  obtain ⟨hL_ne, hv_ne⟩ := (ofVec_spec φ).2 hφ
  obtain ⟨hC_ne, hv_mr, hC_eq, _⟩ := toMaxReducedWithEdge_spec ord (ofVec φ).2 hv_ne
  refine ⟨_, hv_mr, PauliLim.pauliEquiv_iff.mpr
    ⟨(ofVec φ).1 * (toMaxReducedWithEdge ord (ofVec φ).2).1,
      PauliLim.scalar_mul_ne_zero hL_ne hC_ne, ?_⟩⟩
  rw [PauliLim.toLin_mul, LinearMap.comp_apply, hC_eq, (ofVec_spec φ).1]

/-- **Main Theorem of Appendix B (`main.tex` lines 953–955): Max-reduced Pauli-LIMDDs are
canonical**:
For every $n$-qubit nonzero state $\lvert\phi\rangle$ and every total node order `ord`, there
exists a unique max-reduced Pauli-LIMDD $v$ such that $\lvert v\rangle$ is Pauli-equivalent to
$\lvert\phi\rangle$. -/
theorem max_reduced_canonical {n : ℕ} (ord : ∀ k, LinearOrder (PauliLIMDD k))
    (φ : QubitHilbert (Fin n)) (hφ : φ ≠ 0) :
    ∃! v : PauliLIMDD n, IsMaxReduced ord v ∧ PauliLim.PauliEquiv v.eval φ := by
  obtain ⟨v, hv_mr, hv_eq⟩ := max_reduced_exists ord φ hφ
  refine ⟨v, ⟨hv_mr, hv_eq⟩, ?_⟩
  rintro v' ⟨hv'_mr, hv'_eq⟩
  exact max_reduced_unique ord hv'_mr hv_mr
    (PauliLim.pauliEquiv_trans hv'_eq (PauliLim.pauliEquiv_symm hv_eq))

/-- Unit-norm quantum-state specialization of `max_reduced_canonical` (`main.tex:953–955`). -/
theorem max_reduced_canonical_of_norm_one {n : ℕ} (ord : ∀ k, LinearOrder (PauliLIMDD k))
    (φ : QubitHilbert (Fin n)) (hnorm : ‖φ‖ = 1) :
    ∃! v : PauliLIMDD n, IsMaxReduced ord v ∧ PauliLim.PauliEquiv v.eval φ :=
  max_reduced_canonical ord φ (fun h0 ↦ by simp [h0] at hnorm)

/-! ### 6. Standard reduced Pauli-LIMDD canonicity (`main.tex:450`, Vinkhuijzen et al. Thm. 9) -/

/-- **Standard reduced Pauli-LIMDD uniqueness (`main.tex` line 450, Vinkhuijzen et al. Thm. 9)**:
Unconditionally proved under standard Lean axioms. -/
theorem reduced_unique (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    ∀ {n : ℕ} {v₁ v₂ : PauliLIMDD n},
      IsReduced ord v₁ → IsReduced ord v₂ →
      PauliLim.PauliEquiv v₁.eval v₂.eval → v₁ = v₂
  | 0, .leaf, .leaf, _, _, _ => rfl
  | n + 1, .node low₁ u₁ L₁ w₁, .node low₂ u₂ L₂ w₂, h₁, h₂, hequiv => by
    rcases h₁ with ⟨hu₁, hw₁, rfl, hzero₁, hlow₁, hhd₁⟩
    rcases h₂ with ⟨hu₂, hw₂, rfl, hzero₂, hlow₂, hhd₂⟩
    have hu₁_ne : u₁.eval ≠ 0 := hu₁.eval_ne_zero
    have hw₁_ne : w₁.eval ≠ 0 := hw₁.eval_ne_zero
    have hu₂_ne : u₂.eval ≠ 0 := hu₂.eval_ne_zero
    have hw₂_ne : w₂.eval ≠ 0 := hw₂.eval_ne_zero
    rw [PauliLim.pauliEquiv_iff] at hequiv
    rcases hequiv with ⟨K, hK_ne, hK_eq⟩
    simp only [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply] at hK_eq
    have hK_eq' := hK_eq
    have hK_ne' := hK_ne
    rw [pauliLim_eq_cons K] at hK_eq hK_ne
    set P : PauliLim n := ⟨K.scalar, ⟨Fin.tail K.word.xVec, Fin.tail K.word.zVec⟩⟩
    have hP_ne : P.scalar ≠ 0 := by simpa [P] using hK_ne
    rcases zmod2_cases_mr (K.word.xVec 0) with hx0 | hx1
    · rw [hx0] at hK_eq
      have hbranches : P.toLin u₁.eval = u₂.eval ∧
          (if K.word.zVec 0 = 0 then (1 : ℂ) else -1) • P.toLin (L₁.toLin w₁.eval) =
            L₂.toLin w₂.eval := by
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · rw [hz0, consPauliLim_I_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          exact ⟨ha, by simp [hz0, hb]⟩
        · rw [hz1, consPauliLim_Z_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          exact ⟨ha, by simp [hz1, h10, hb]⟩
      have hu_eq : u₁ = u₂ :=
        reduced_unique ord hu₁ hu₂ (PauliLim.pauliEquiv_iff.mpr ⟨P, hP_ne, hbranches.1⟩)
      by_cases hL₁ : L₁.scalar = 0
      · have hL₁_zero : L₁ = 0 := isHighDeterministic_zero_of_scalar_zero hhd₁ hL₁
        have hL₂ : L₂.scalar = 0 := (pauliLim_toLin_zero_iff hw₂_ne).mp <| by
          rw [← hbranches.2, (pauliLim_toLin_zero_iff hw₁_ne).mpr hL₁, map_zero, smul_zero]
        have hL₂_zero : L₂ = 0 := isHighDeterministic_zero_of_scalar_zero hhd₂ hL₂
        have hw_eq : w₁ = w₂ := by rw [← hzero₁ hL₁, ← hzero₂ hL₂, hu_eq]
        subst hu_eq hw_eq hL₁_zero hL₂_zero; rfl
      · have hL₂ : L₂.scalar ≠ 0 := by
          intro h0
          have hlhs : (if K.word.zVec 0 = 0 then (1 : ℂ) else -1) •
              P.toLin (L₁.toLin w₁.eval) ≠ 0 :=
            smul_ne_zero (by split_ifs <;> norm_num)
              (PauliLim.toLin_ne_zero_of_ne_zero hP_ne
                (PauliLim.toLin_ne_zero_of_ne_zero hL₁ hw₁_ne))
          rw [hbranches.2, (pauliLim_toLin_zero_iff hw₂_ne).mpr h0] at hlhs
          exact hlhs rfl
        have hw_equiv : PauliLim.PauliEquiv w₁.eval w₂.eval := by
          set c : ℂ := if K.word.zVec 0 = 0 then 1 else -1
          have hc : c ≠ 0 := by unfold c; split_ifs <;> norm_num
          have hsc : (L₂⁻¹ * (c • (P * L₁))).scalar ≠ 0 := by
            apply PauliLim.scalar_mul_ne_zero (inv_ne_zero hL₂)
            rw [PauliLim.scalar_smul]
            exact mul_ne_zero hc (PauliLim.scalar_mul_ne_zero hP_ne hL₁)
          rw [PauliLim.pauliEquiv_iff]
          refine ⟨L₂⁻¹ * (c • (P * L₁)), hsc, ?_⟩
          rw [PauliLim.toLin_mul, PauliLim.toLin_smul, PauliLim.toLin_mul,
            LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hbranches.2,
            ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
            PauliLim.inv_mul_cancel_of_ne_zero hL₂, PauliLim.toLin_one, LinearMap.id_apply]
        have hw_eq : w₁ = w₂ := reduced_unique ord hw₁ hw₂ hw_equiv
        subst hu_eq hw_eq
        have hpeq : PauliLim.PauliEquiv
            (shannonVec u₁.eval (L₁.toLin w₁.eval))
            (shannonVec u₁.eval (L₂.toLin w₁.eval)) :=
          PauliLim.pauliEquiv_iff.mpr ⟨K, hK_ne', hK_eq'⟩
        have hL_eq : L₁ = L₂ := le_antisymm (hhd₁ L₂ hpeq) (hhd₂ L₁ (PauliLim.pauliEquiv_symm hpeq))
        subst hL_eq; rfl
    · rw [hx1] at hK_eq
      set y : ℂ := if K.word.zVec 0 = 0 then 1 else Complex.I
      set ystar : ℂ := if K.word.zVec 0 = 0 then 1 else -Complex.I
      have hy_ne : y ≠ 0 := by unfold y; split_ifs <;> [exact one_ne_zero; exact Complex.I_ne_zero]
      have hys_ne : ystar ≠ 0 := by
        unfold ystar; split_ifs <;> [exact one_ne_zero; exact neg_ne_zero.mpr Complex.I_ne_zero]
      have hbranches : ystar • P.toLin (L₁.toLin w₁.eval) = u₂.eval ∧
          y • P.toLin u₁.eval = L₂.toLin w₂.eval := by
        rcases zmod2_cases_mr (K.word.zVec 0) with hz0 | hz1
        · rw [hz0, consPauliLim_X_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          simp [y, ystar, hz0, ha, hb]
        · rw [hz1, consPauliLim_Y_toLin_shannon] at hK_eq
          obtain ⟨ha, hb⟩ := shannonVec_inj hK_eq
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [y, ystar, hz1, h10, ha, hb]
      have hL₁ : L₁.scalar ≠ 0 := by
        intro h0
        exact hu₂_ne (by rw [← hbranches.1, (pauliLim_toLin_zero_iff hw₁_ne).mpr h0, map_zero,
          smul_zero])
      have hL₂ : L₂.scalar ≠ 0 := by
        intro h0
        have hlhs := smul_ne_zero hy_ne (PauliLim.toLin_ne_zero_of_ne_zero hP_ne hu₁_ne)
        rw [hbranches.2, (pauliLim_toLin_zero_iff hw₂_ne).mpr h0] at hlhs
        exact hlhs rfl
      have hwu : w₁ = u₂ := reduced_unique ord hw₁ hu₂ <| PauliLim.pauliEquiv_iff.mpr
        ⟨ystar • (P * L₁),
          by rw [PauliLim.scalar_smul]; exact mul_ne_zero hys_ne
              (PauliLim.scalar_mul_ne_zero hP_ne hL₁),
          by rw [PauliLim.toLin_smul, PauliLim.toLin_mul, LinearMap.smul_apply,
              LinearMap.comp_apply]; exact hbranches.1⟩
      have huw : u₁ = w₂ := reduced_unique ord hu₁ hw₂ <| PauliLim.pauliEquiv_iff.mpr
        ⟨L₂⁻¹ * (y • P),
          PauliLim.scalar_mul_ne_zero (inv_ne_zero hL₂)
            (by rw [PauliLim.scalar_smul]; exact mul_ne_zero hy_ne hP_ne),
          by rw [PauliLim.toLin_mul, PauliLim.toLin_smul, LinearMap.comp_apply,
              LinearMap.smul_apply, hbranches.2, ← LinearMap.comp_apply, ← PauliLim.toLin_mul,
              PauliLim.inv_mul_cancel_of_ne_zero hL₂, PauliLim.toLin_one, LinearMap.id_apply]⟩
      let : LinearOrder (PauliLIMDD n) := ord n
      have hsame : u₁ = w₁ := le_antisymm hlow₁ (by rw [hwu, huw]; exact hlow₂)
      have hu_eq : u₁ = u₂ := hsame.trans hwu
      have hw_eq : w₁ = w₂ := hsame.symm.trans huw
      subst hu_eq hw_eq
      have hpeq : PauliLim.PauliEquiv
          (shannonVec u₁.eval (L₁.toLin w₁.eval))
          (shannonVec u₁.eval (L₂.toLin w₁.eval)) :=
        PauliLim.pauliEquiv_iff.mpr ⟨K, hK_ne', hK_eq'⟩
      have hL_eq : L₁ = L₂ := le_antisymm (hhd₁ L₂ hpeq) (hhd₂ L₁ (PauliLim.pauliEquiv_symm hpeq))
      subst hL_eq; rfl

theorem reduced_exists (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    ∀ {n : ℕ} (φ : QubitHilbert (Fin n)), φ ≠ 0 →
      ∃ v : PauliLIMDD n, IsReduced ord v ∧ PauliLim.PauliEquiv v.eval φ
  | 0, φ, hφ => by
    refine ⟨.leaf, trivial, ?_⟩
    have hval : φ Fin.elim0 ≠ 0 := by
      intro h0; apply hφ; ext x
      have hx : x = Fin.elim0 := funext fun q ↦ Fin.elim0 q
      rw [hx, h0]; rfl
    rw [PauliLim.pauliEquiv_iff]
    refine ⟨⟨φ Fin.elim0, 0⟩, hval, ?_⟩
    ext x
    have hx : x = Fin.elim0 := funext fun q ↦ Fin.elim0 q
    rw [hx, PauliLim.toLin_eq_smul, PauliWord.toPauliOp_zero, PauliOp.toLin_one]
    simp [PauliLIMDD.eval]
  | n + 1, φ, hφ => by
    have hbuild_low_ne : ∀ (ψ₀ ψ₁ : QubitHilbert (Fin n)), ψ₀ ≠ 0 →
        ∃ v : PauliLIMDD (n + 1), IsReduced ord v ∧
          PauliLim.PauliEquiv v.eval (shannonVec ψ₀ ψ₁) := by
      intro ψ₀ ψ₁ hψ₀
      obtain ⟨u, hu_r, hu_peq⟩ := reduced_exists ord ψ₀ hψ₀
      rw [PauliLim.pauliEquiv_iff] at hu_peq
      rcases hu_peq with ⟨L₀, hL₀_ne, hL₀_eq⟩
      by_cases hψ₁ : ψ₁ = 0
      · let : LinearOrder (PauliLIMDD n) := ord n
        refine ⟨.node 1 u 0 u, ⟨hu_r, hu_r, rfl, fun _ ↦ rfl, le_refl u,
          isHighDeterministic_zero u u⟩, ?_⟩
        rw [PauliLim.pauliEquiv_iff]
        refine ⟨consPauliLim 0 0 L₀, by simpa using hL₀_ne, ?_⟩
        rw [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply, PauliLim.toLin_zero,
          LinearMap.zero_apply, consPauliLim_I_toLin_shannon, hL₀_eq, map_zero, hψ₁]
      · obtain ⟨w, hw_r, hw_peq⟩ := reduced_exists ord ψ₁ hψ₁
        rw [PauliLim.pauliEquiv_iff] at hw_peq
        rcases hw_peq with ⟨L₁, hL₁_ne, hL₁_eq⟩
        set L : PauliLim n := L₀⁻¹ * L₁
        have hL_ne : L.scalar ≠ 0 := PauliLim.scalar_mul_ne_zero (inv_ne_zero hL₀_ne) hL₁_ne
        have hfact : PauliLim.PauliEquiv
            (shannonVec u.eval (L.toLin w.eval)) (shannonVec ψ₀ ψ₁) := by
          rw [PauliLim.pauliEquiv_iff]
          refine ⟨consPauliLim 0 0 L₀, by simpa using hL₀_ne, ?_⟩
          rw [consPauliLim_I_toLin_shannon, hL₀_eq]
          congr 1
          change (L₀.toLin ∘ₗ L.toLin) w.eval = ψ₁
          rw [← PauliLim.toLin_mul, ← pauliLim_mul_assoc hL₀_ne (inv_ne_zero hL₀_ne) hL₁_ne,
            PauliLim.mul_inv_cancel_of_ne_zero hL₀_ne, pauliLim_one_mul hL₁_ne, hL₁_eq]
        have hswap : ∃ (u' w' : PauliLIMDD n) (L' : PauliLim n),
            IsReduced ord u' ∧ IsReduced ord w' ∧ L'.scalar ≠ 0 ∧
            SatisfiesLowPrecedence (ord n) u' w' ∧
            PauliLim.PauliEquiv
              (shannonVec u'.eval (L'.toLin w'.eval)) (shannonVec u.eval (L.toLin w.eval)) := by
          let : LinearOrder (PauliLIMDD n) := ord n
          by_cases hle : u ≤ w
          · exact ⟨u, w, L, hu_r, hw_r, hL_ne, hle, PauliLim.pauliEquiv_refl _⟩
          · refine ⟨w, u, L⁻¹, hw_r, hu_r, inv_ne_zero hL_ne, le_of_not_ge hle, ?_⟩
            rw [PauliLim.pauliEquiv_iff]
            refine ⟨consPauliLim 1 0 L, by simpa using hL_ne, ?_⟩
            rw [consPauliLim_X_toLin_shannon]
            congr 1
            change (L.toLin ∘ₗ L⁻¹.toLin) u.eval = u.eval
            rw [← PauliLim.toLin_mul, PauliLim.mul_inv_cancel_of_ne_zero hL_ne,
              PauliLim.toLin_one, LinearMap.id_apply]
        rcases hswap with ⟨u', w', L', hu'_r, hw'_r, hL'_ne, hlp', heq_swap⟩
        have hcan' : PauliLim.PauliEquiv u'.eval w'.eval → u' = w' :=
          fun h ↦ reduced_unique ord hu'_r hw'_r h
        obtain ⟨Lmin, hLmin_ne, _, heq_hd, hhd⟩ :=
          exists_highDeterministic_label hu'_r.eval_ne_zero hw'_r.eval_ne_zero hcan' L' hL'_ne
        refine ⟨.node 1 u' Lmin w',
          ⟨hu'_r, hw'_r, rfl, fun h0 ↦ (hLmin_ne h0).elim, hlp', hhd⟩, ?_⟩
        rw [PauliLIMDD.eval_node, PauliLim.toLin_one, LinearMap.id_apply]
        exact PauliLim.pauliEquiv_trans (PauliLim.pauliEquiv_symm heq_hd)
          (PauliLim.pauliEquiv_trans heq_swap hfact)
    have hdecomp := shannon_decomp φ
    by_cases hlow : lowBranch φ ≠ 0
    · obtain ⟨v, hv_r, hv_eq⟩ := hbuild_low_ne (lowBranch φ) (highBranch φ) hlow
      exact ⟨v, hv_r, by rwa [← hdecomp] at hv_eq⟩
    · push Not at hlow
      have hhigh : highBranch φ ≠ 0 := by
        intro h0
        apply hφ
        rw [hdecomp, hlow, h0]
        ext x
        have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
        rcases zmod2_cases_mr (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp
      obtain ⟨v, hv_r, hv_eq⟩ := hbuild_low_ne (highBranch φ) 0 hhigh
      refine ⟨v, hv_r, PauliLim.pauliEquiv_trans hv_eq ?_⟩
      rw [PauliLim.pauliEquiv_iff]
      refine ⟨consPauliLim 1 0 1, by simp, ?_⟩
      rw [consPauliLim_X_toLin_shannon, PauliLim.toLin_one, LinearMap.id_apply, LinearMap.id_apply,
        ← hlow, ← hdecomp]

/-- **Standard reduced Pauli-LIMDD canonicity (`main.tex` line 450)**:
For every $n$-qubit nonzero state $\lvert\phi\rangle$, there exists a unique reduced Pauli-LIMDD
$v$ such that $\lvert v\rangle \simeq_{\mathrm{Pauli}} \lvert\phi\rangle$. -/
theorem reduced_canonical {n : ℕ} (ord : ∀ k, LinearOrder (PauliLIMDD k))
    (φ : QubitHilbert (Fin n)) (hφ : φ ≠ 0) :
    ∃! v : PauliLIMDD n, IsReduced ord v ∧ PauliLim.PauliEquiv v.eval φ := by
  obtain ⟨v, hv_r, hv_eq⟩ := reduced_exists ord φ hφ
  refine ⟨v, ⟨hv_r, hv_eq⟩, ?_⟩
  rintro v' ⟨hv'_r, hv'_eq⟩
  exact reduced_unique ord hv'_r hv_r
    (PauliLim.pauliEquiv_trans hv'_eq (PauliLim.pauliEquiv_symm hv_eq))

end Papers.arxiv_2606_24789
