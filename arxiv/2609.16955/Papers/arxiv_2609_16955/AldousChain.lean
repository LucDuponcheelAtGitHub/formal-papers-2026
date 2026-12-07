module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PhylogeneticTree.Cladogram
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# The Aldous Markov Chain on Cladograms

This module formalizes the state space $\mathcal{C}_n$ of unrooted cladograms on $\{1, \dots, n\}$,
the two-half-step Aldous leaf-relocation Markov chain on $\mathcal{C}_n$, its ergodic properties
(row-stochasticity, symmetry, irreducibility, aperiodicity, primitivity, reversibility and unique
stationarity of the uniform distribution $\pi_n$), and its worst-case total-variation distance
$\mathrm{d}^{(n)}(t)$ and discrete mixing time $t_{\mathrm{mix}}^{(n)}$ at threshold $1 / 4$.

## Main declarations

- `CladogramN`: state space $\mathcal{C}_n$ of cladograms on `Finset.Icc 1 n`,
  with `nonempty_cladogramN`, `subsingleton_cladogramN_three`, `card_cladogramN`, and
  `nontrivial_cladogramN`.
- `aldousStepProb`, `aldousMatrix`: single-step transition probabilities and transition matrix on
  $\mathcal{C}_n$, with `aldousMatrix_apply_eq_card_filter` and `aldousMatrix_pos_iff`.
- `isStochasticMatrix_aldousMatrix`, `aldousMatrix_symm`, `isSymm_aldousMatrix`,
  `aldousMatrix_diag`, `aldousMatrix_diag_pos`, `isIrreducible_aldousMatrix`,
  `isAperiodic_aldousMatrix`, `isPrimitive_aldousMatrix`: structural and ergodic properties of
  `aldousMatrix`.
- `uniformCladogramDist`, `isProbDist_uniformCladogramDist`, `isReversibleMeasure_aldousMatrix`,
  `isStationaryMeasure_aldousMatrix`, `eq_uniformCladogramDist_of_isStationaryMeasure`: the uniform
  distribution $\pi_n$ on $\mathcal{C}_n$ and its reversibility and unique stationarity.
- `aldousTransitionProb`, `aldousTvDist`, `aldousTvDist_eq_sup'`,
  `tvDistVec_aldousTransitionProb_eq_sup'_finset`, `aldousMixingTime`,
  `aldousMixingTime_le_of_le`, `aldousTvDist_aldousMixingTime_le`, `aldousMixingTime_three`,
  `aldousMixingTime_four`: $t$-step transition probabilities, worst-case TV distance
  $\mathrm{d}^{(n)}(t)$, mixing time $t_{\mathrm{mix}}^{(n)}$, and values at $n = 3, 4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`):
- Section 1.2 (`\label{s: the model}`, lines 319–695): `CladogramN`, `aldousStepProb`,
  `aldousMatrix`, `isStochasticMatrix_aldousMatrix`, `isSymm_aldousMatrix`,
  `isIrreducible_aldousMatrix`, `isAperiodic_aldousMatrix`, `isPrimitive_aldousMatrix`,
  `uniformCladogramDist`, `isReversibleMeasure_aldousMatrix`, `isStationaryMeasure_aldousMatrix`,
  `eq_uniformCladogramDist_of_isStationaryMeasure`, `aldousTransitionProb`.
- Section 1.3 (`\label{eq: def d n t}`, lines 701–713): `aldousTvDist`, `aldousTvDist_eq_sup'`,
  `tvDistVec_aldousTransitionProb_eq_sup'_finset`, `aldousMixingTime`,
  `aldousMixingTime_le_of_le`, `aldousTvDist_aldousMixingTime_le`, `aldousMixingTime_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Nat Topology
open Finset Filter PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Cladogram State Space $\mathcal{C}_n$ -/

/-- The state space $\mathcal{C}_n$ of unrooted cladograms with leaves $\{1, \dots, n\}$. -/
abbrev CladogramN (n : ℕ) : Type := Cladogram (Finset.Icc 1 n)

private lemma card_icc_one (n : ℕ) : #(Finset.Icc 1 n) = n := by simp

private lemma card_univ_icc_one (n : ℕ) :
    #(Finset.univ : Finset {a : ℕ // a ∈ Finset.Icc 1 n}) = n := by
  have huniv : (Finset.univ : Finset {a : ℕ // a ∈ Finset.Icc 1 n}) = (Finset.Icc 1 n).attach := by
    ext x; simp
  rw [huniv, Finset.card_attach, card_icc_one]

/-- For every $n \ge 2$, the cladogram state space $\mathcal{C}_n$ is nonempty. -/
theorem nonempty_cladogramN {n : ℕ} (hn : 2 ≤ n) : Nonempty (CladogramN n) :=
  Cladogram.nonempty_of_two_le_card (by simpa using hn)

/-- For $n = 3$, there is at most one cladogram on $\{1, 2, 3\}$. -/
theorem subsingleton_cladogramN_three : Subsingleton (CladogramN 3) :=
  Cladogram.subsingleton_of_card_le_three (by simp)

/-- For every $n \ge 3$, the number of cladograms in $\mathcal{C}_n$ is $(2n - 5)!!$. -/
theorem card_cladogramN {n : ℕ} (hn : 3 ≤ n) : Fintype.card (CladogramN n) = (2 * n - 5)‼ := by
  simpa using Cladogram.card_eq_two_mul_sub_five_doubleFactorial
    (L := Finset.Icc 1 n) (by simpa using hn)

/-- For every $n \ge 4$, the state space $\mathcal{C}_n$ contains at least two cladograms. -/
theorem nontrivial_cladogramN {n : ℕ} (hn : 4 ≤ n) : Nontrivial (CladogramN n) := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [card_cladogramN (by omega), show 2 * n - 5 = (2 * n - 7) + 2 by omega,
    Nat.doubleFactorial_add_two]
  have hpos : 1 ≤ (2 * n - 7)‼ := Nat.doubleFactorial_pos _
  have hcoef : 3 ≤ (2 * n - 7) + 2 := by omega
  nlinarith

/-! ### 2. Two-Half-Step Aldous Markov Chain on $\mathcal{C}_n$ -/

/-- Single-step transition probability from $x$ to $y$ in Aldous' Markov chain on $\mathcal{C}_n$
($n \ge 3$), defined directly from the two half-steps: choose a leaf $\ell \in \{1, \dots, n\}$
uniformly with weight $1 / n$, remove $\ell$ to form $x'$, and choose an edge $e$ of $x'$ uniformly
with weight $1 / |E(x')|$ onto which $\ell$ is reinserted. -/
noncomputable def aldousStepProb {n : ℕ} (hn : 3 ≤ n) (x y : CladogramN n) : ℝ :=
  ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
    (1 / (n : ℝ)) *
      let x' := x.removeLeaf (by simpa using hn) ℓ
      ∑ e : x'.Edge,
        (1 / (Fintype.card x'.Edge : ℝ)) * if Cladogram.reinsertLeaf ℓ.2 x' e = y then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2609_16955.aldousStepProb`. -/
theorem aldousStepProb_def {n : ℕ} (hn : 3 ≤ n) (x y : CladogramN n) :
    aldousStepProb hn x y =
      ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
        (1 / (n : ℝ)) *
          let x' := x.removeLeaf (by simpa using hn) ℓ
          ∑ e : x'.Edge, (1 / (Fintype.card x'.Edge : ℝ)) *
            if Cladogram.reinsertLeaf ℓ.2 x' e = y then 1 else 0 := rfl

private lemma card_edge_removeLeaf_cladogramN {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    Fintype.card (x.removeLeaf (by simpa using hn) ℓ).Edge = 2 * n - 5 := by
  rw [Cladogram.card_edge, Finset.card_erase_of_mem ℓ.2, card_icc_one]; omega

private lemma cast_card_edge_removeLeaf_cladogramN {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    (Fintype.card (x.removeLeaf (by simpa using hn) ℓ).Edge : ℝ) = 2 * (n : ℝ) - 5 := by
  rw [card_edge_removeLeaf_cladogramN hn x ℓ, Nat.cast_sub (by omega)]; push_cast; ring

/-- For a fixed leaf $\ell \in L$ ($|L| \ge 3$) and $z' : \mathrm{Cladogram}(L \setminus \{\ell\})$,
there is a unique edge $e$ of $z'$ whose leaf-reinsertion produces $y$ if and only if $z'$ equals
$y$ with $\ell$ removed. -/
theorem existsUnique_reinsertLeaf_eq_iff {L : Finset ℕ} (hL : 3 ≤ #L) (ℓ : {a : ℕ // a ∈ L})
    (z' : Cladogram (L.erase ℓ.1)) (y : Cladogram L) :
    (∃! e : z'.Edge, Cladogram.reinsertLeaf ℓ.2 z' e = y) ↔ z' = y.removeLeaf hL ℓ := by
  refine ⟨fun ⟨e, h, _⟩ ↦ h ▸ (Cladogram.removeLeaf_reinsertLeaf hL ℓ z' e).symm, ?_⟩
  rintro rfl
  refine ⟨y.removedEdge hL ℓ, Cladogram.reinsertLeaf_removeLeaf_removedEdge y hL ℓ, fun e he ↦ ?_⟩
  have hsymm : (Cladogram.equivSigmaEdge hL ℓ).symm ⟨y.removeLeaf hL ℓ, e⟩ =
      (Cladogram.equivSigmaEdge hL ℓ).symm ⟨y.removeLeaf hL ℓ, y.removedEdge hL ℓ⟩ := by
    simpa only [Cladogram.equivSigmaEdge_symm_apply] using
      he.trans (Cladogram.reinsertLeaf_removeLeaf_removedEdge y hL ℓ).symm
  exact eq_of_heq ((Sigma.mk.inj_iff.mp ((Cladogram.equivSigmaEdge hL ℓ).symm.injective hsymm)).2)

private lemma sum_reinsertLeaf_eq_ite {L : Finset ℕ} (hL : 3 ≤ #L) (ℓ : {a : ℕ // a ∈ L})
    (z' : Cladogram (L.erase ℓ.1)) (y : Cladogram L) :
    (∑ e : z'.Edge, if Cladogram.reinsertLeaf ℓ.2 z' e = y then (1 : ℝ) else 0) =
      if z' = y.removeLeaf hL ℓ then 1 else 0 := by
  split_ifs with hz
  · subst hz
    obtain ⟨e₀, he₀, huniq⟩ :=
      (existsUnique_reinsertLeaf_eq_iff hL ℓ (y.removeLeaf hL ℓ) y).mpr rfl
    have hiff : ∀ e : (y.removeLeaf hL ℓ).Edge,
        Cladogram.reinsertLeaf ℓ.2 (y.removeLeaf hL ℓ) e = y ↔ e = e₀ :=
      fun e ↦ ⟨fun h ↦ huniq e h, fun h ↦ h ▸ he₀⟩
    simp [hiff]
  · refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun he ↦ (hz ?_).elim
    rw [← he, Cladogram.removeLeaf_reinsertLeaf]

/-- Transition matrix of Aldous' Markov chain on $\mathcal{C}_n$, given by `aldousStepProb` for
$n \ge 3$ and the identity matrix otherwise. -/
noncomputable def aldousMatrix (n : ℕ) : Matrix (CladogramN n) (CladogramN n) ℝ :=
  if hn : 3 ≤ n then Matrix.of (aldousStepProb hn) else 1

/-- Definitional unfolding of `Papers.arxiv_2609_16955.aldousMatrix`. -/
theorem aldousMatrix_def (n : ℕ) :
    aldousMatrix n = if hn : 3 ≤ n then Matrix.of (aldousStepProb hn) else 1 := rfl

/-- Entrywise evaluation of `aldousMatrix n` for $n \ge 3$. -/
@[grind =]
theorem aldousMatrix_apply_of_three_le {n : ℕ} (hn : 3 ≤ n) (x y : CladogramN n) :
    aldousMatrix n x y = aldousStepProb hn x y := by simp [aldousMatrix, hn]

/-- Closed-form transition probability formula: for $n \ge 3$ and $x, y \in \mathcal{C}_n$,
$P_n(x, y)$ equals the number of leaves $\ell \in \{1, \dots, n\}$ whose removal makes $x$ and $y$
coincide, divided by $n(2n - 5)$. -/
theorem aldousMatrix_apply_eq_card_filter {n : ℕ} (hn : 3 ≤ n) (x y : CladogramN n) :
    aldousMatrix n x y =
      (#((Finset.univ : Finset {a : ℕ // a ∈ Finset.Icc 1 n}).filter fun ℓ ↦
        x.removeLeaf (by simpa using hn) ℓ = y.removeLeaf (by simpa using hn) ℓ) : ℝ) /
        ((n : ℝ) * (2 * (n : ℝ) - 5)) := by
  rw [aldousMatrix_apply_of_three_le hn, aldousStepProb_def]
  have hterm : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
      (1 / (n : ℝ)) *
          (let x' := x.removeLeaf (by simpa using hn) ℓ
          ∑ e : x'.Edge, (1 / (Fintype.card x'.Edge : ℝ)) *
            if Cladogram.reinsertLeaf ℓ.2 x' e = y then 1 else 0) =
        ((1 / (n : ℝ)) * (1 / (2 * (n : ℝ) - 5))) *
          if x.removeLeaf (by simpa using hn) ℓ = y.removeLeaf (by simpa using hn) ℓ
            then (1 : ℝ) else 0 := fun ℓ ↦ by
    dsimp only
    rw [← Finset.mul_sum, cast_card_edge_removeLeaf_cladogramN hn x ℓ,
      sum_reinsertLeaf_eq_ite (by simpa using hn) ℓ (x.removeLeaf (by simpa using hn) ℓ) y]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_boole]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n_ne : 2 * (n : ℝ) - 5 ≠ 0 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

private lemma denom_aldous_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) * (2 * (n : ℝ) - 5) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma aldousMatrix_nonneg (n : ℕ) (x y : CladogramN n) : 0 ≤ aldousMatrix n x y := by
  by_cases hn : 3 ≤ n
  · rw [aldousMatrix_apply_eq_card_filter hn]
    exact div_nonneg (Nat.cast_nonneg _) (denom_aldous_pos hn).le
  · simp only [aldousMatrix, hn, ↓reduceDIte, Matrix.one_apply]; split_ifs <;> norm_num

/-- For $n \ge 3$, a single step of the Aldous chain moves from $x$ to $y$ with strictly positive
probability if and only if there exists a leaf $\ell \in \{1, \dots, n\}$ whose removal yields the
same cladogram from $x$ and from $y$. -/
theorem aldousMatrix_pos_iff {n : ℕ} (hn : 3 ≤ n) {x y : CladogramN n} :
    0 < aldousMatrix n x y ↔
      ∃ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
        x.removeLeaf (by simpa using hn) ℓ = y.removeLeaf (by simpa using hn) ℓ := by
  rw [aldousMatrix_apply_eq_card_filter hn, div_pos_iff_of_pos_right (denom_aldous_pos hn),
    Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- For every $n \ge 3$, `aldousMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_aldousMatrix {n : ℕ} (hn : 3 ≤ n) :
    IsStochasticMatrix (aldousMatrix n) := by
  refine ⟨aldousMatrix_nonneg n, fun x ↦ ?_⟩
  simp_rw [aldousMatrix_apply_of_three_le hn, aldousStepProb_def]
  rw [Finset.sum_comm]
  have hleaf : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
      (∑ y : CladogramN n, (1 / (n : ℝ)) *
          let x' := x.removeLeaf (by simpa using hn) ℓ
          ∑ e : x'.Edge, (1 / (Fintype.card x'.Edge : ℝ)) *
            if Cladogram.reinsertLeaf ℓ.2 x' e = y then 1 else 0) = 1 / (n : ℝ) := fun ℓ ↦ by
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hedge_ne : (Fintype.card (x.removeLeaf (by simpa using hn) ℓ).Edge : ℝ) ≠ 0 := by
      rw [cast_card_edge_removeLeaf_cladogramN hn x ℓ]
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have inner : ∀ e : (x.removeLeaf (by simpa using hn) ℓ).Edge,
        (∑ y : CladogramN n,
          (1 / (Fintype.card (x.removeLeaf (by simpa using hn) ℓ).Edge : ℝ)) *
            if Cladogram.reinsertLeaf ℓ.2 (x.removeLeaf (by simpa using hn) ℓ) e = y
              then (1 : ℝ) else 0) =
          1 / (Fintype.card (x.removeLeaf (by simpa using hn) ℓ).Edge : ℝ) := fun e ↦ by
      rw [← Finset.mul_sum, Finset.sum_ite_eq, mul_ite, mul_one, mul_zero]; simp
    simp_rw [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hedge_ne]
    exact mul_one _
  simp_rw [hleaf, Finset.sum_const, card_univ_icc_one, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  exact mul_one_div_cancel hn_ne

/-- Entrywise symmetry of `aldousMatrix n`. -/
theorem aldousMatrix_symm (n : ℕ) (x y : CladogramN n) :
    aldousMatrix n x y = aldousMatrix n y x := by
  by_cases hn : 3 ≤ n
  · rw [aldousMatrix_apply_eq_card_filter hn, aldousMatrix_apply_eq_card_filter hn]
    simp only [eq_comm]
  · simp [aldousMatrix, hn, Matrix.one_apply, eq_comm]

/-- For every $n$, the transition matrix `aldousMatrix n` is symmetric. -/
theorem isSymm_aldousMatrix (n : ℕ) : (aldousMatrix n).IsSymm :=
  Matrix.IsSymm.ext fun x y ↦ aldousMatrix_symm n y x

/-- For $n \ge 3$ and every cladogram $x \in \mathcal{C}_n$, the holding probability of staying at
$x$ in one step of the Aldous chain is $1 / (2n - 5)$. -/
@[simp, grind =]
theorem aldousMatrix_diag {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n) :
    aldousMatrix n x x = 1 / (2 * (n : ℝ) - 5) := by
  rw [aldousMatrix_apply_eq_card_filter hn, Finset.filter_true_of_mem (fun _ _ ↦ rfl),
    card_univ_icc_one]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n_ne : (2 * (n : ℝ) - 5) ≠ 0 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

/-- Every state in $\mathcal{C}_n$ ($n \ge 3$) has strictly positive holding probability. -/
theorem aldousMatrix_diag_pos {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n) :
    0 < aldousMatrix n x x := by
  rw [aldousMatrix_diag hn]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos zero_lt_one (by linarith)

/-! #### Disjoint-edge leaf insertion commutation and irreducibility -/

section IrreducibilityHelpers

private def doubleInsertRel {V : Type*} (G₀ : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    (V ⊕ Bool) ⊕ Bool → (V ⊕ Bool) ⊕ Bool → Prop
  | .inl (.inl u), .inl (.inl v) => (G₀.Adj u v ∧ s(u, v) ≠ e₁) ∧ s(u, v) ≠ e₂
  | .inl (.inl u), .inl (.inr s) => s = false ∧ u ∈ e₁
  | .inl (.inr s), .inl (.inl v) => s = false ∧ v ∈ e₁
  | .inl (.inr s₁), .inl (.inr s₂) => s₁ ≠ s₂
  | .inl (.inl u), .inr t => t = false ∧ u ∈ e₂
  | .inr t, .inl (.inl v) => t = false ∧ v ∈ e₂
  | .inl (.inr _), .inr _ => False
  | .inr _, .inl (.inr _) => False
  | .inr t₁, .inr t₂ => t₁ ≠ t₂

private lemma doubleInsertRel_comm {V : Type*} (G₀ : SimpleGraph V) (e₁ e₂ : Sym2 V)
    (p q : (V ⊕ Bool) ⊕ Bool) :
    doubleInsertRel G₀ e₁ e₂ p q ↔ doubleInsertRel G₀ e₁ e₂ q p := by
  rcases p with ((u | s₁) | t₁) <;> rcases q with ((v | s₂) | t₂) <;>
    simp [doubleInsertRel, adj_comm, Sym2.eq_swap, ne_comm]

private def swapInsertedBools {V : Type*} : (V ⊕ Bool) ⊕ Bool ≃ (V ⊕ Bool) ⊕ Bool where
  toFun | .inl (.inl u) => .inl (.inl u) | .inl (.inr s) => .inr s | .inr t => .inl (.inr t)
  invFun | .inl (.inl u) => .inl (.inl u) | .inl (.inr t) => .inr t | .inr s => .inl (.inr s)
  left_inv x := by rcases x with ((u | s) | t) <;> rfl
  right_inv x := by rcases x with ((u | t) | s) <;> rfl

private lemma doubleInsertRel_swapInsertedBools {V : Type*} (G₀ : SimpleGraph V) (e₁ e₂ : Sym2 V)
    (p q : (V ⊕ Bool) ⊕ Bool) :
    doubleInsertRel G₀ e₂ e₁ (swapInsertedBools p) (swapInsertedBools q) ↔
      doubleInsertRel G₀ e₁ e₂ p q := by
  rcases p with ((u | s₁) | t₁) <;> rcases q with ((v | s₂) | t₂) <;>
    simp only [doubleInsertRel, swapInsertedBools, Equiv.coe_fn_mk, and_assoc]
  exact and_congr_right fun _ ↦ and_comm

private lemma mem_edgeSet_insertLeafGraph_old {L' : Finset ℕ}
    {G' : SimpleGraph (CladogramVert L')} {c : ℕ} (hc : c ∉ L')
    (e_sub e_other : G'.edgeSet) (hne : e_other.1 ≠ e_sub.1) :
    Sym2.map (insertLeafOldVert hc) e_other.1 ∈ (insertLeafGraph G' hc e_sub).edgeSet := by
  rcases e_other with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | h u v => exact (insertLeafGraph_adj_old_old G' hc e_sub u v).mpr ⟨he₀, hne⟩

private noncomputable def liftOldEdge {L' : Finset ℕ} {G' : SimpleGraph (CladogramVert L')}
    {c : ℕ} (hc : c ∉ L') (e_sub e_other : G'.edgeSet) (hne : e_other.1 ≠ e_sub.1) :
    (insertLeafGraph G' hc e_sub).edgeSet :=
  ⟨Sym2.map (insertLeafOldVert hc) e_other.1, mem_edgeSet_insertLeafGraph_old hc e_sub e_other hne⟩

private lemma not_mem_map_insertLeafOldVert_of_inr {L₀ : Finset ℕ} (hL₀ : 2 ≤ #L₀)
    {a : ℕ} (ha : a ∉ L₀) (s : Bool) (e : Sym2 (CladogramVert L₀)) :
    insertLeafVertEquiv hL₀ ha (.inr s) ∉ Sym2.map (insertLeafOldVert ha) e := by
  intro hmem
  obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hmem
  rw [← insertLeafVertEquiv_inl hL₀ ha z] at hz
  exact nomatch (insertLeafVertEquiv hL₀ ha).injective hz

private lemma sym2_ne_liftOldEdge_right {L₀ : Finset ℕ} (hL₀ : 2 ≤ #L₀)
    {G₀ : SimpleGraph (CladogramVert L₀)} {a : ℕ} (ha : a ∉ L₀)
    {e₁ e₂ : G₀.edgeSet} (hne : e₂.1 ≠ e₁.1) (w : CladogramVert (insert a L₀)) (s : Bool) :
    s(w, insertLeafVertEquiv hL₀ ha (.inr s)) ≠ (liftOldEdge ha e₁ e₂ hne).1 := fun h ↦
  not_mem_map_insertLeafOldVert_of_inr hL₀ ha s e₂.1
    (by change insertLeafVertEquiv hL₀ ha (.inr s) ∈ (liftOldEdge ha e₁ e₂ hne).1
        rw [← h]; exact Sym2.mem_mk_right _ _)

private lemma adj_double_insertLeafGraph {L₀ : Finset ℕ}
    {G₀ : SimpleGraph (CladogramVert L₀)} (hG₀ : IsCladogramGraph L₀ G₀)
    {a b : ℕ} (ha : a ∉ L₀) (hb : b ∉ insert a L₀)
    {e₁ e₂ : G₀.edgeSet} (hne : e₂.1 ≠ e₁.1) (p q : (CladogramVert L₀ ⊕ Bool) ⊕ Bool) :
    let hL₀ := hG₀.two_le_card
    let hL₁ := (isCladogramGraph_insertLeafGraph hG₀ ha e₁).two_le_card
    let eqv := (Equiv.sumCongr (insertLeafVertEquiv hL₀ ha) (Equiv.refl Bool)).trans
      (insertLeafVertEquiv hL₁ hb)
    (insertLeafGraph (insertLeafGraph G₀ ha e₁) hb (liftOldEdge ha e₁ e₂ hne)).Adj (eqv p) (eqv q) ↔
      doubleInsertRel G₀ e₁.1 e₂.1 p q := by
  intro hL₀ hL₁ eqv
  let eqv₁ := insertLeafVertEquiv hL₀ ha
  let G₁ := insertLeafGraph G₀ ha e₁
  let e₂' := liftOldEdge ha e₁ e₂ hne
  let G₁₂ := insertLeafGraph G₁ hb e₂'
  have hinl_inr : ∀ (u : CladogramVert L₀) (s : Bool),
      G₁₂.Adj (eqv (.inl (.inl u))) (eqv (.inl (.inr s))) ↔
        doubleInsertRel G₀ e₁.1 e₂.1 (.inl (.inl u)) (.inl (.inr s)) := fun u s ↦ by
    change G₁₂.Adj (insertLeafOldVert hb (insertLeafOldVert ha u))
      (insertLeafOldVert hb (eqv₁ (.inr s))) ↔ _
    rw [insertLeafGraph_adj_old_old,
      and_iff_left (sym2_ne_liftOldEdge_right hL₀ ha hne (insertLeafOldVert ha u) s)]
    cases s
    · simp [eqv₁, G₁, insertLeafGraph_adj_old_newInternal hL₀, doubleInsertRel]
    · simp only [eqv₁, G₁, insertLeafVertEquiv_inr_true, insertLeafGraph_adj_newLeaf_left hL₀,
        doubleInsertRel, Bool.true_eq_false, false_and, iff_false]
      intro h
      rw [← insertLeafVertEquiv_inl hL₀ ha u, ← insertLeafVertEquiv_inr_false hL₀ ha] at h
      exact nomatch eqv₁.injective h
  have hinl_top : ∀ (u : CladogramVert L₀) (t : Bool),
      G₁₂.Adj (eqv (.inl (.inl u))) (eqv (.inr t)) ↔
        doubleInsertRel G₀ e₁.1 e₂.1 (.inl (.inl u)) (.inr t) := fun u t ↦ by
    cases t
    · change G₁₂.Adj (insertLeafOldVert hb (insertLeafOldVert ha u))
        (insertLeafNewInternal hL₁ hb) ↔ _
      rw [insertLeafGraph_adj_old_newInternal hL₁]
      change insertLeafOldVert ha u ∈ Sym2.map (insertLeafOldVert ha) e₂.1 ↔
        false = false ∧ u ∈ e₂.1
      simp only [Sym2.mem_map, (insertLeafOldVert ha).injective.eq_iff, exists_eq_right, true_and]
    · change G₁₂.Adj (insertLeafOldVert hb (insertLeafOldVert ha u))
        (insertLeafNewLeaf (insert a L₀) b) ↔ _
      rw [insertLeafGraph_adj_newLeaf_left hL₁]
      change eqv (.inl (.inl u)) = eqv (.inr false) ↔ true = false ∧ u ∈ e₂.1
      simp [eqv.injective.eq_iff]
  have hinr_top : ∀ s t : Bool,
      G₁₂.Adj (eqv (.inl (.inr s))) (eqv (.inr t)) ↔
        doubleInsertRel G₀ e₁.1 e₂.1 (.inl (.inr s)) (.inr t) := fun s t ↦ by
    cases t
    · change G₁₂.Adj (insertLeafOldVert hb (eqv₁ (.inr s))) (insertLeafNewInternal hL₁ hb) ↔ False
      rw [insertLeafGraph_adj_old_newInternal hL₁, iff_false]
      exact not_mem_map_insertLeafOldVert_of_inr hL₀ ha s e₂.1
    · change G₁₂.Adj (insertLeafOldVert hb (eqv₁ (.inr s))) (insertLeafNewLeaf _ b) ↔ False
      rw [insertLeafGraph_adj_newLeaf_left hL₁]
      change eqv (.inl (.inr s)) = eqv (.inr false) ↔ False
      simp [eqv.injective.eq_iff]
  rcases p with ((u | s₁) | t₁) <;> rcases q with ((v | s₂) | t₂)
  · change G₁₂.Adj (insertLeafOldVert hb (insertLeafOldVert ha u))
      (insertLeafOldVert hb (insertLeafOldVert ha v)) ↔ _
    rw [insertLeafGraph_adj_old_old, insertLeafGraph_adj_old_old]
    have hsym : s(insertLeafOldVert ha u, insertLeafOldVert ha v) ≠ e₂'.1 ↔ s(u, v) ≠ e₂.1 := by
      change s(insertLeafOldVert ha u, insertLeafOldVert ha v) ≠
        Sym2.map (insertLeafOldVert ha) e₂.1 ↔ _
      rw [← Sym2.map_mk]
      exact (Sym2.map.injective (insertLeafOldVert ha).injective).ne_iff
    rw [hsym]; rfl
  · exact hinl_inr u s₂
  · exact hinl_top u t₂
  · rw [adj_comm, doubleInsertRel_comm]; exact hinl_inr v s₁
  · change G₁₂.Adj (insertLeafOldVert hb (eqv₁ (.inr s₁)))
      (insertLeafOldVert hb (eqv₁ (.inr s₂))) ↔ _
    rw [insertLeafGraph_adj_old_old,
      and_iff_left (sym2_ne_liftOldEdge_right hL₀ ha hne (eqv₁ (.inr s₁)) s₂)]
    cases s₁ <;> cases s₂ <;>
      simp [eqv₁, G₁, insertLeafGraph_adj_newLeaf_left hL₀, insertLeafGraph_adj_newLeaf_right hL₀,
        doubleInsertRel]
  · exact hinr_top s₁ t₂
  · rw [adj_comm, doubleInsertRel_comm]; exact hinl_top v t₁
  · rw [adj_comm, doubleInsertRel_comm]; exact hinr_top s₂ t₁
  · cases t₁ <;> cases t₂ <;>
      simp [eqv, insertLeafGraph_adj_newLeaf_left hL₁, insertLeafGraph_adj_newLeaf_right hL₁,
        doubleInsertRel]

private lemma cast_mk_double_insertLeafGraph {L₀ : Finset ℕ}
    {G₀ : SimpleGraph (CladogramVert L₀)} (hG₀ : IsCladogramGraph L₀ G₀)
    {a b : ℕ} (ha : a ∉ L₀) (hb : b ∉ L₀) (hab : a ≠ b) {e₁ e₂ : G₀.edgeSet} (he : e₁.1 ≠ e₂.1) :
    let hb_a : b ∉ insert a L₀ := by simp [hab.symm, hb]
    let ha_b : a ∉ insert b L₀ := by simp [hab, ha]
    let hG₁ := isCladogramGraph_insertLeafGraph hG₀ ha e₁
    let hG₂ := isCladogramGraph_insertLeafGraph hG₀ hb e₂
    let G₁₂ := insertLeafGraph (insertLeafGraph G₀ ha e₁) hb_a (liftOldEdge ha e₁ e₂ he.symm)
    let G₂₁ := insertLeafGraph (insertLeafGraph G₀ hb e₂) ha_b (liftOldEdge hb e₂ e₁ he)
    (Cladogram.mk G₁₂ (isCladogramGraph_insertLeafGraph hG₁ hb_a _)).cast
        (Finset.insert_comm b a L₀) =
      Cladogram.mk G₂₁ (isCladogramGraph_insertLeafGraph hG₂ ha_b _) := by
  intro hb_a ha_b hG₁ hG₂ G₁₂ G₂₁
  let hcomm := Finset.insert_comm b a L₀
  rw [Cladogram.cast_mk, Cladogram.mk_eq_mk_iff]
  let eqv₁₂ := (Equiv.sumCongr (insertLeafVertEquiv hG₀.two_le_card ha) (Equiv.refl Bool)).trans
    (insertLeafVertEquiv hG₁.two_le_card hb_a)
  let eqv₂₁ := (Equiv.sumCongr (insertLeafVertEquiv hG₀.two_le_card hb) (Equiv.refl Bool)).trans
    (insertLeafVertEquiv hG₂.two_le_card ha_b)
  let ψEquiv := eqv₁₂.symm.trans (swapInsertedBools.trans eqv₂₁)
  have hψ_adj : ∀ {w₁ w₂}, G₂₁.Adj (ψEquiv w₁) (ψEquiv w₂) ↔ G₁₂.Adj w₁ w₂ := fun {w₁ w₂} ↦ by
    obtain ⟨p, rfl⟩ := eqv₁₂.surjective w₁; obtain ⟨q, rfl⟩ := eqv₁₂.surjective w₂
    change G₂₁.Adj (eqv₂₁ (swapInsertedBools (eqv₁₂.symm (eqv₁₂ p))))
      (eqv₂₁ (swapInsertedBools (eqv₁₂.symm (eqv₁₂ q)))) ↔ G₁₂.Adj (eqv₁₂ p) (eqv₁₂ q)
    rw [eqv₁₂.symm_apply_apply, eqv₁₂.symm_apply_apply]
    exact (adj_double_insertLeafGraph hG₀ hb ha_b he (swapInsertedBools p)
      (swapInsertedBools q)).trans ((doubleInsertRel_swapInsertedBools G₀ e₁.1 e₂.1 p q).trans
      (adj_double_insertLeafGraph hG₀ ha hb_a he.symm p q).symm)
  have hleaf : ∀ (p : (CladogramVert L₀ ⊕ Bool) ⊕ Bool) (c : ℕ) (hc : c ∈ insert a (insert b L₀)),
      eqv₁₂ p = .inl ⟨c, hcomm.symm ▸ hc⟩ → eqv₂₁ (swapInsertedBools p) = .inl ⟨c, hc⟩ →
      ψEquiv (.inl ⟨c, hcomm.symm ▸ hc⟩) = .inl ⟨c, hc⟩ := fun p c hc h1 h2 ↦ by
    rw [← h1]
    exact (congrArg (fun z ↦ eqv₂₁ (swapInsertedBools z)) (eqv₁₂.symm_apply_apply p)).trans h2
  refine ⟨⟨(SimpleGraph.Iso.map (cladogramVertCast hcomm) G₁₂).symm.trans ⟨ψEquiv, hψ_adj⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩⟩
  change ψEquiv (.inl ⟨c, hcomm.symm ▸ hc⟩) = .inl ⟨c, hc⟩
  by_cases hcb : c = b
  · refine hleaf (.inr true) c hc
      (by simp only [eqv₁₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
            insertLeafVertEquiv_inr_true]; exact congrArg Sum.inl (Subtype.ext hcb.symm))
      (by simp only [swapInsertedBools, Equiv.coe_fn_mk, eqv₂₁, Equiv.trans_apply,
            Equiv.sumCongr_apply, Sum.map_inl, insertLeafVertEquiv_inr_true,
            insertLeafVertEquiv_inl]; exact congrArg Sum.inl (Subtype.ext hcb.symm))
  · by_cases hca : c = a
    · refine hleaf (.inl (.inr true)) c hc
        (by simp only [eqv₁₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              insertLeafVertEquiv_inr_true, insertLeafVertEquiv_inl]
            exact congrArg Sum.inl (Subtype.ext hca.symm))
        (by simp only [swapInsertedBools, Equiv.coe_fn_mk, eqv₂₁, Equiv.trans_apply,
              Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, insertLeafVertEquiv_inr_true]
            exact congrArg Sum.inl (Subtype.ext hca.symm))
    · have hc₀ : c ∈ L₀ :=
        (Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left hca)).resolve_left hcb
      refine hleaf (.inl (.inl (.inl ⟨c, hc₀⟩))) c hc
        (by simp only [eqv₁₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              insertLeafVertEquiv_inl]; exact congrArg Sum.inl (Subtype.ext rfl))
        (by simp only [swapInsertedBools, Equiv.coe_fn_mk, eqv₂₁, Equiv.trans_apply,
              Equiv.sumCongr_apply, Sum.map_inl, insertLeafVertEquiv_inl]
            exact congrArg Sum.inl (Subtype.ext rfl))

private lemma erase_insert_insert_right {L₀ : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (hb : b ∉ L₀) :
    insert a L₀ = (insert a (insert b L₀)).erase b := by
  have hb_a : b ∉ insert a L₀ := by simp [hab.symm, hb]
  rw [Finset.insert_comm a b L₀, Finset.erase_insert hb_a]

private lemma exists_cladogram_removeLeaf_pair {L₀ : Finset ℕ} (T : Cladogram L₀)
    {a b : ℕ} (ha : a ∉ L₀) (hb : b ∉ L₀) (hab : a ≠ b)
    (f₁ f₃ : T.Edge) (hf : f₁ ≠ f₃) (hLab : 3 ≤ #(insert a (insert b L₀))) :
    let ha_b : a ∉ insert b L₀ := by simp [hab, ha]
    ∃ W : Cladogram (insert a (insert b L₀)),
      W.removeLeaf hLab ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b L₀)⟩ =
        (T.insertLeaf ha f₁).cast (erase_insert_insert_right hab hb) ∧
      W.removeLeaf hLab ⟨a, Finset.mem_insert_self a (insert b L₀)⟩ =
        (T.insertLeaf hb f₃).cast (Finset.erase_insert ha_b).symm := by
  intro ha_b
  let hb_a : b ∉ insert a L₀ := by simp [hab.symm, hb]
  induction T using Cladogram.ind with
  | h G₀ hG₀ =>
    obtain ⟨e₁, rfl⟩ := (Cladogram.edgeEquivOfMk (rfl : Cladogram.mk G₀ hG₀ = _)).surjective f₁
    obtain ⟨e₃, rfl⟩ := (Cladogram.edgeEquivOfMk (rfl : Cladogram.mk G₀ hG₀ = _)).surjective f₃
    have he₁₃ : e₁.1 ≠ e₃.1 := fun h ↦ hf (congrArg _ (Subtype.ext h))
    let hG₁ := isCladogramGraph_insertLeafGraph hG₀ ha e₁
    let hG₂ := isCladogramGraph_insertLeafGraph hG₀ hb e₃
    let W₁₂ : Cladogram (insert b (insert a L₀)) :=
      (Cladogram.mk (insertLeafGraph G₀ ha e₁) hG₁).insertLeaf hb_a
        (Cladogram.edgeEquivOfMk rfl (liftOldEdge ha e₁ e₃ he₁₃.symm))
    let W₂₁ : Cladogram (insert a (insert b L₀)) :=
      (Cladogram.mk (insertLeafGraph G₀ hb e₃) hG₂).insertLeaf ha_b
        (Cladogram.edgeEquivOfMk rfl (liftOldEdge hb e₃ e₁ he₁₃))
    have hW_eq : W₁₂.cast (Finset.insert_comm b a L₀) = W₂₁ := by
      simpa only [W₁₂, W₂₁, Cladogram.insertLeaf_edgeEquivOfMk] using
        cast_mk_double_insertLeafGraph hG₀ ha hb hab he₁₃
    have hLba : 3 ≤ #(insert b (insert a L₀)) := by rwa [Finset.insert_comm b a L₀]
    refine ⟨W₂₁, ?_, ?_⟩
    · rw [← hW_eq, Cladogram.removeLeaf_cast (Finset.insert_comm b a L₀) W₁₂ hLba hLab
        ⟨b, Finset.mem_insert_self b (insert a L₀)⟩
        ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b L₀)⟩ rfl]
      dsimp only [W₁₂]
      rw [Cladogram.removeLeaf_insertLeaf _ hb_a _ hLba, Cladogram.cast_cast,
        Cladogram.insertLeaf_edgeEquivOfMk]
    · dsimp only [W₂₁]
      rw [Cladogram.removeLeaf_insertLeaf _ ha_b _ hLab, Cladogram.insertLeaf_edgeEquivOfMk]

private lemma erase_icc_succ (n : ℕ) : (Finset.Icc 1 (n + 1)).erase (n + 1) = Finset.Icc 1 n := by
  ext k; simp

private noncomputable def projSucc {n : ℕ} (hn : 2 ≤ n) (w : CladogramN (n + 1)) : CladogramN n :=
  (w.removeLeaf (by simp; omega) ⟨n + 1, by simp⟩).cast (erase_icc_succ n)

private lemma hasAccess_of_projSucc_eq {n : ℕ} (hn : 2 ≤ n) {w₁ w₂ : CladogramN (n + 1)}
    (h : projSucc hn w₁ = projSucc hn w₂) :
    Matrix.HasAccess (aldousMatrix (n + 1)) w₁ w₂ :=
  Matrix.hasAccess_of_pos ((aldousMatrix_pos_iff (by omega)).mpr
    ⟨⟨n + 1, by simp⟩, (Cladogram.cast (erase_icc_succ n)).injective h⟩)

private lemma exists_bridge_step_succ {n : ℕ} (hn : 4 ≤ n) {z₁ z₂ : CladogramN n}
    (hz : 0 < aldousMatrix n z₁ z₂) :
    ∃ w₁ w₂ : CladogramN (n + 1),
      projSucc (by omega) w₁ = z₁ ∧ projSucc (by omega) w₂ = z₂ ∧
        0 < aldousMatrix (n + 1) w₁ w₂ := by
  classical
  obtain ⟨a, ha_eq⟩ := (aldousMatrix_pos_iff (by omega)).mp hz
  have hLn : 3 ≤ #(Finset.Icc 1 n) := by simp; omega
  let L₀ : Finset ℕ := (Finset.Icc 1 n).erase a.1
  let T : Cladogram L₀ := z₁.removeLeaf hLn a
  let f₁ : T.Edge := z₁.removedEdge hLn a
  have hz₁ : Cladogram.reinsertLeaf a.2 T f₁ = z₁ :=
    Cladogram.reinsertLeaf_removeLeaf_removedEdge z₁ hLn a
  obtain ⟨f₂, hz₂⟩ : ∃ f₂ : T.Edge, Cladogram.reinsertLeaf a.2 T f₂ = z₂ := by
    dsimp only [T]; rw [ha_eq]
    exact ⟨z₂.removedEdge hLn a, Cladogram.reinsertLeaf_removeLeaf_removedEdge z₂ hLn a⟩
  have hcard_edge : 3 ≤ Fintype.card T.Edge := by
    rw [Cladogram.card_edge]
    have hcardL₀ : #L₀ = n - 1 := by simp [L₀, Finset.card_erase_of_mem a.2]
    omega
  have hpair_lt : #({f₁, f₂} : Finset T.Edge) < #(Finset.univ : Finset T.Edge) := by
    have hle : #({f₁, f₂} : Finset T.Edge) ≤ 2 := (Finset.card_insert_le f₁ {f₂}).trans (by simp)
    rw [Finset.card_univ]; omega
  obtain ⟨f₃, _, hf₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf₃
  have ha_not : a.1 ∉ L₀ := Finset.notMem_erase a.1 _
  have hb_not : n + 1 ∉ L₀ := by simp only [L₀, Finset.mem_erase, Finset.mem_Icc, not_and]; omega
  have hab : a.1 ≠ n + 1 := by have := (Finset.mem_Icc.mp a.2).2; omega
  have hset : insert a.1 (insert (n + 1) L₀) = Finset.Icc 1 (n + 1) := by
    have ha_mem := Finset.mem_Icc.mp a.2
    ext k; simp only [L₀, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
  have hLab : 3 ≤ #(insert a.1 (insert (n + 1) L₀)) := by rw [hset, card_icc_one]; omega
  obtain ⟨W₁, hW₁_b, hW₁_a⟩ := exists_cladogram_removeLeaf_pair T ha_not hb_not hab
    f₁ f₃ (Ne.symm hf₃.1) hLab
  obtain ⟨W₂, hW₂_b, hW₂_a⟩ := exists_cladogram_removeLeaf_pair T ha_not hb_not hab
    f₂ f₃ (Ne.symm hf₃.2) hLab
  have hproj : ∀ (W : Cladogram (insert a.1 (insert (n + 1) L₀))) (f : T.Edge),
      W.removeLeaf hLab ⟨n + 1, Finset.mem_insert_of_mem (Finset.mem_insert_self (n + 1) L₀)⟩ =
        (T.insertLeaf ha_not f).cast (erase_insert_insert_right hab hb_not) →
      projSucc (by omega) (W.cast hset) = Cladogram.reinsertLeaf a.2 T f := fun W f hWb ↦ by
    dsimp only [projSucc]
    rw [Cladogram.removeLeaf_cast hset W hLab (by simp; omega)
      ⟨n + 1, Finset.mem_insert_of_mem (Finset.mem_insert_self (n + 1) L₀)⟩
      ⟨n + 1, by simp⟩ rfl, hWb, Cladogram.cast_cast, Cladogram.cast_cast,
      Cladogram.reinsertLeaf_def]
  refine ⟨W₁.cast hset, W₂.cast hset, (hproj W₁ f₁ hW₁_b).trans hz₁,
    (hproj W₂ f₂ hW₂_b).trans hz₂, ?_⟩
  refine (aldousMatrix_pos_iff (by omega)).mpr ⟨⟨a.1, by
    have := Finset.mem_Icc.mp a.2; simp; omega⟩, ?_⟩
  rw [Cladogram.removeLeaf_cast hset W₁ hLab (by simp; omega) ⟨a.1, Finset.mem_insert_self a.1 _⟩ _
      rfl, Cladogram.removeLeaf_cast hset W₂ hLab (by simp; omega)
      ⟨a.1, Finset.mem_insert_self a.1 _⟩ _ rfl, hW₁_a, hW₂_a]

private lemma lift_pow_pos_succ {n : ℕ} (hn : 4 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {z₁ z₂ : CladogramN n}, 0 < (aldousMatrix n ^ k) z₁ z₂ →
      ∀ {x y : CladogramN (n + 1)}, projSucc (by omega) x = z₁ → projSucc (by omega) y = z₂ →
        Matrix.HasAccess (aldousMatrix (n + 1)) x y
  | 1, _, _, _, hpos, _, _, hx, hy => by
    rw [pow_one] at hpos
    obtain ⟨w₁, w₂, hw₁, hw₂, hw₁₂⟩ := exists_bridge_step_succ hn hpos
    exact ((hasAccess_of_projSucc_eq (by omega) (hx.trans hw₁.symm)).trans (aldousMatrix_nonneg _)
      (Matrix.hasAccess_of_pos hw₁₂)).trans (aldousMatrix_nonneg _)
      (hasAccess_of_projSucc_eq (by omega) (hw₂.trans hy.symm))
  | k + 2, _, z₁, z₃, hpos, _, _, hx, hy => by
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨z₂, _, hmul⟩ : ∃ z₂ ∈ (Finset.univ : Finset (CladogramN n)),
        0 < (aldousMatrix n ^ (k + 1)) z₁ z₂ * aldousMatrix n z₂ z₃ := by
      by_contra! hle; linarith [Finset.sum_nonpos hle]
    have ha := Matrix.pow_apply_nonneg (aldousMatrix_nonneg n) (k + 1) z₁ z₂
    have hb := aldousMatrix_nonneg n z₂ z₃
    have hz₁₂ : 0 < (aldousMatrix n ^ (k + 1)) z₁ z₂ := by
      by_contra! h; rw [le_antisymm h ha, zero_mul] at hmul; exact lt_irrefl 0 hmul
    have hz₂₃ : 0 < aldousMatrix n z₂ z₃ := by
      by_contra! h; rw [le_antisymm h hb, mul_zero] at hmul; exact lt_irrefl 0 hmul
    obtain ⟨w₂, w₃, hw₂, hw₃, hw₂₃⟩ := exists_bridge_step_succ hn hz₂₃
    exact ((lift_pow_pos_succ hn (by omega) hz₁₂ hx hw₂).trans (aldousMatrix_nonneg _)
      (Matrix.hasAccess_of_pos hw₂₃)).trans (aldousMatrix_nonneg _)
      (hasAccess_of_projSucc_eq (by omega) (hw₃.trans hy.symm))

end IrreducibilityHelpers

/-- For every $n \ge 3$, `aldousMatrix n` on $\mathcal{C}_n$ is irreducible. -/
theorem isIrreducible_aldousMatrix {n : ℕ} (hn : 3 ≤ n) : (aldousMatrix n).IsIrreducible := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Matrix.isIrreducible_iff_forall_hasAccess (aldousMatrix_nonneg 3)]
    intro x y
    obtain rfl : x = y := subsingleton_cladogramN_three.elim x y
    exact Matrix.hasAccess_of_pos (aldousMatrix_diag_pos (le_refl 3) x)
  | succ m hm ih =>
    rw [Matrix.isIrreducible_iff_forall_hasAccess (aldousMatrix_nonneg (m + 1))]
    intro x y
    rcases eq_or_lt_of_le hm with rfl | hm4
    · exact hasAccess_of_projSucc_eq (by omega) (subsingleton_cladogramN_three.elim _ _)
    · obtain ⟨k, hk1, hk_pos⟩ := ih.hasAccess (projSucc (by omega) x) (projSucc (by omega) y)
      exact lift_pow_pos_succ hm4 hk1 hk_pos rfl rfl

private lemma pow_diag_pos_of_diag_pos {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < (aldousMatrix n ^ k) x x
  | 1, _ => by simpa using aldousMatrix_diag_pos hn x
  | k + 2, _ =>
    Matrix.pow_apply_add_pos_of_pos (m := k + 1) (n := 1) (aldousMatrix_nonneg n)
      (pow_diag_pos_of_diag_pos hn x (k := k + 1) (by omega))
      (by simpa using aldousMatrix_diag_pos hn x)

/-- For every $n \ge 3$, the Aldous transition matrix `aldousMatrix n` is aperiodic. -/
theorem isAperiodic_aldousMatrix {n : ℕ} (hn : 3 ≤ n) : (aldousMatrix n).IsAperiodic :=
  fun x ↦ ⟨1, fun _ hk ↦ pow_diag_pos_of_diag_pos hn x hk⟩

/-- For every $n \ge 3$, the Aldous transition matrix `aldousMatrix n` is primitive. -/
theorem isPrimitive_aldousMatrix {n : ℕ} (hn : 3 ≤ n) : (aldousMatrix n).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (aldousMatrix n)).mpr
    ⟨isIrreducible_aldousMatrix hn, isAperiodic_aldousMatrix hn⟩

/-! #### Uniform stationary measure $\pi_n$ and uniqueness -/

/-- The uniform probability distribution $\pi_n$ on the cladogram state space $\mathcal{C}_n$. -/
noncomputable def uniformCladogramDist (n : ℕ) : CladogramN n → ℝ :=
  fun _ ↦ 1 / (Fintype.card (CladogramN n) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_16955.uniformCladogramDist`. -/
theorem uniformCladogramDist_def (n : ℕ) :
    uniformCladogramDist n = fun _ ↦ 1 / (Fintype.card (CladogramN n) : ℝ) := rfl

/-- Pointwise evaluation of `uniformCladogramDist n`. -/
@[simp, grind =]
theorem uniformCladogramDist_apply (n : ℕ) (x : CladogramN n) :
    uniformCladogramDist n x = 1 / (Fintype.card (CladogramN n) : ℝ) := rfl

/-- For $n \ge 3$, every cladogram in $\mathcal{C}_n$ has uniform probability $1 / (2n - 5)!!$. -/
theorem uniformCladogramDist_eq_doubleFactorial {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n) :
    uniformCladogramDist n x = 1 / ((2 * n - 5)‼ : ℝ) := by
  rw [uniformCladogramDist_apply, card_cladogramN hn]

/-- For every $n \ge 2$, the uniform measure $\pi_n$ on $\mathcal{C}_n$ is a probability law. -/
theorem isProbDist_uniformCladogramDist {n : ℕ} (hn : 2 ≤ n) :
    IsProbDist (uniformCladogramDist n) := by
  have _ : Nonempty (CladogramN n) := nonempty_cladogramN hn
  exact ⟨fun _ ↦ by rw [uniformCladogramDist_apply]; positivity,
    by simp [uniformCladogramDist_apply]⟩

/-- For every $n \ge 3$, `aldousMatrix n` is reversible with respect to $\pi_n$. -/
theorem isReversibleMeasure_aldousMatrix {n : ℕ} (hn : 3 ≤ n) :
    IsReversibleMeasure (aldousMatrix n) (uniformCladogramDist n) := by
  intro x y
  rw [uniformCladogramDist_apply, uniformCladogramDist_apply,
    aldousMatrix_apply_eq_card_filter hn, aldousMatrix_apply_eq_card_filter hn]
  simp only [eq_comm]

/-- For every $n \ge 3$, the uniform distribution $\pi_n$ is stationary for `aldousMatrix n`. -/
theorem isStationaryMeasure_aldousMatrix {n : ℕ} (hn : 3 ≤ n) :
    IsStationaryMeasure (aldousMatrix n) (uniformCladogramDist n) :=
  (isReversibleMeasure_aldousMatrix hn).isStationaryMeasure (isStochasticMatrix_aldousMatrix hn)

/-- Uniqueness of the stationary probability distribution: for $n \ge 3$, every probability
distribution $\mu$ on $\mathcal{C}_n$ that is stationary for `aldousMatrix n` equals $\pi_n$. -/
theorem eq_uniformCladogramDist_of_isStationaryMeasure {n : ℕ} (hn : 3 ≤ n)
    {μ : CladogramN n → ℝ} (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure (aldousMatrix n) μ) : μ = uniformCladogramDist n := by
  by_contra hne
  have hpos : 0 < tvDistVec μ (uniformCladogramDist n) :=
    lt_of_le_of_ne (tvDistVec_nonneg _ _) (Ne.symm (tvDistVec_eq_zero_iff.not.mpr hne))
  obtain ⟨t, ht⟩ := (isPrimitive_aldousMatrix hn).exists_forall_tvDistVec_vecMul_pow_le
    (isStochasticMatrix_aldousMatrix hn) (isStationaryMeasure_aldousMatrix hn)
    (isProbDist_uniformCladogramDist (by omega)) (half_pos hpos)
  have hbd := ht μ hμ
  rw [(isStationaryMeasure_iff _ _).mp (hstat.pow t)] at hbd
  linarith

/-! ### 3. $t$-Step Transition Probabilities, Worst-Case TV Distance, and Mixing Time -/

/-- The $t$-step transition probability $p_t(x, y) = \mathbb{P}(X_t = y \mid X_0 = x)$ of Aldous'
Markov chain on $\mathcal{C}_n$. -/
noncomputable def aldousTransitionProb (n t : ℕ) (x y : CladogramN n) : ℝ :=
  (aldousMatrix n ^ t) x y

/-- Definitional unfolding of `Papers.arxiv_2609_16955.aldousTransitionProb`. -/
theorem aldousTransitionProb_def (n t : ℕ) (x y : CladogramN n) :
    aldousTransitionProb n t x y = (aldousMatrix n ^ t) x y := rfl

/-- At time $t = 0$, $p_0(x, y)$ is the Dirac indicator $\mathbf{1}_{x=y}$. -/
@[simp, grind =]
theorem aldousTransitionProb_zero (n : ℕ) (x y : CladogramN n) :
    aldousTransitionProb n 0 x y = if x = y then 1 else 0 := by
  simp [aldousTransitionProb, Matrix.one_apply]

/-- At time $t = 1$, $p_1(x, y)$ equals `aldousMatrix n x y`. -/
@[simp, grind =]
theorem aldousTransitionProb_one (n : ℕ) (x y : CladogramN n) :
    aldousTransitionProb n 1 x y = aldousMatrix n x y := by simp [aldousTransitionProb]

/-- For $n \ge 3$, every $t$-step row $p_t(x, \cdot)$ is a probability distribution. -/
theorem isProbDist_aldousTransitionProb {n : ℕ} (hn : 3 ≤ n) (t : ℕ) (x : CladogramN n) :
    IsProbDist (aldousTransitionProb n t x) := by
  have hP := (isStochasticMatrix_aldousMatrix hn).pow t
  exact ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩

/-- Worst-case total-variation distance to stationarity after $t$ steps of the Aldous chain on
$\mathcal{C}_n$: $\mathrm{d}^{(n)}(t) = \max_{x \in \mathcal{C}_n} d_{\mathrm{TV}}(p_t(x, \cdot),
\pi_n)$. -/
noncomputable def aldousTvDist (n t : ℕ) : ℝ :=
  (aldousMatrix n).maxTvDist (uniformCladogramDist n) t

/-- Definitional unfolding of `Papers.arxiv_2609_16955.aldousTvDist`. -/
theorem aldousTvDist_def (n t : ℕ) :
    aldousTvDist n t = (aldousMatrix n).maxTvDist (uniformCladogramDist n) t := rfl

/-- For $n \ge 3$, `aldousTvDist n t` equals $\max_{x \in \mathcal{C}_n}
d_{\mathrm{TV}}(p_t(x, \cdot), \pi_n)$ expressed as a `Finset.sup'` over $\mathcal{C}_n$. -/
theorem aldousTvDist_eq_sup' {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    aldousTvDist n t =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (nonempty_cladogramN (by omega)))
        (fun x : CladogramN n ↦
          tvDistVec (aldousTransitionProb n t x) (uniformCladogramDist n)) := by
  have _ : Nonempty (CladogramN n) := nonempty_cladogramN (by omega)
  exact Matrix.maxTvDist_eq_sup' (aldousMatrix n) (uniformCladogramDist n) t

/-- Variational subset characterization: for $n \ge 3$, $t \ge 0$, and $x \in \mathcal{C}_n$,
$d_{\mathrm{TV}}(p_t(x, \cdot), \pi_n) = \max_{A \subseteq \mathcal{C}_n}
|\sum_{y \in A} p_t(x, y) - \sum_{y \in A} \pi_n(y)|$. -/
theorem tvDistVec_aldousTransitionProb_eq_sup'_finset {n : ℕ} (hn : 3 ≤ n) (t : ℕ)
    (x : CladogramN n) :
    tvDistVec (aldousTransitionProb n t x) (uniformCladogramDist n) =
      Finset.univ.sup' Finset.univ_nonempty (fun A : Finset (CladogramN n) ↦
        |(∑ y ∈ A, aldousTransitionProb n t x y) - ∑ y ∈ A, uniformCladogramDist n y|) := by
  have heq : ∑ y : CladogramN n, aldousTransitionProb n t x y =
      ∑ y : CladogramN n, uniformCladogramDist n y := by
    rw [(isProbDist_aldousTransitionProb hn t x).sum_eq_one,
      (isProbDist_uniformCladogramDist (by omega)).sum_eq_one]
  rw [tvDistVec_eq_sup' heq]
  simp only [Finset.sum_sub_distrib]

/-- For $n \ge 3$, $t \mapsto \mathrm{d}^{(n)}(t)$ is nonincreasing in $t$. -/
theorem aldousTvDist_antitone {n : ℕ} (hn : 3 ≤ n) : Antitone (aldousTvDist n) :=
  Matrix.maxTvDist_antitone (isStochasticMatrix_aldousMatrix hn)
    (isStationaryMeasure_aldousMatrix hn)

/-- For $n \ge 3$, $\mathrm{d}^{(n)}(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_aldousTvDist {n : ℕ} (hn : 3 ≤ n) : Tendsto (aldousTvDist n) atTop (𝓝 0) :=
  (isPrimitive_aldousMatrix hn).tendsto_maxTvDist (isStochasticMatrix_aldousMatrix hn)
    (isStationaryMeasure_aldousMatrix hn) (isProbDist_uniformCladogramDist (by omega))

/-- The total-variation mixing time $t_{\mathrm{mix}}^{(n)} = \min \{t \ge 0 \mid
\mathrm{d}^{(n)}(t) \le 1 / 4\}$ of Aldous' Markov chain on $\mathcal{C}_n$. -/
noncomputable def aldousMixingTime (n : ℕ) : ℕ :=
  (aldousMatrix n).mixingTime (uniformCladogramDist n) (1 / 4)

/-- Definitional unfolding of `Papers.arxiv_2609_16955.aldousMixingTime`. -/
theorem aldousMixingTime_def (n : ℕ) :
    aldousMixingTime n = (aldousMatrix n).mixingTime (uniformCladogramDist n) (1 / 4) := rfl

/-- Characterization of $t_{\mathrm{mix}}^{(n)}$ as $\inf \{t \in \mathbb{N} \mid
\mathrm{d}^{(n)}(t) \le 1 / 4\}$. -/
theorem aldousMixingTime_eq_sInf (n : ℕ) :
    aldousMixingTime n = sInf {t : ℕ | aldousTvDist n t ≤ 1 / 4} :=
  Matrix.mixingTime_def (aldousMatrix n) (uniformCladogramDist n) (1 / 4)

/-- If $\mathrm{d}^{(n)}(t) \le 1 / 4$, then $t_{\mathrm{mix}}^{(n)} \le t$. -/
theorem aldousMixingTime_le_of_le {n t : ℕ} (ht : aldousTvDist n t ≤ 1 / 4) :
    aldousMixingTime n ≤ t := Matrix.mixingTime_le_of_le ht

/-- Attainment of threshold $1 / 4$: for $n \ge 3$,
$\mathrm{d}^{(n)}(t_{\mathrm{mix}}^{(n)}) \le 1 / 4$. -/
theorem aldousTvDist_aldousMixingTime_le {n : ℕ} (hn : 3 ≤ n) :
    aldousTvDist n (aldousMixingTime n) ≤ 1 / 4 :=
  (isPrimitive_aldousMatrix hn).maxTvDist_mixingTime_le (isStochasticMatrix_aldousMatrix hn)
    (isStationaryMeasure_aldousMatrix hn) (isProbDist_uniformCladogramDist (by omega)) (by norm_num)

/-- On $\mathcal{C}_3$, the worst-case total-variation distance is identically $0$ for all $t$. -/
@[simp, grind =]
theorem aldousTvDist_three (t : ℕ) : aldousTvDist 3 t = 0 := by
  rw [aldousTvDist_eq_sup' (le_refl 3) t]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_)
    (by rw [← aldousTvDist_eq_sup' (le_refl 3) t]; exact Matrix.maxTvDist_nonneg _ _ _)
  have heq : aldousTransitionProb 3 t x = uniformCladogramDist 3 := by
    have hp1 := (isProbDist_aldousTransitionProb (le_refl 3) t x).sum_eq_one
    have hp2 := (isProbDist_uniformCladogramDist (by decide : 2 ≤ 3)).sum_eq_one
    ext y
    have huniv : (Finset.univ : Finset (CladogramN 3)) = {y} := by
      ext z; simp [subsingleton_cladogramN_three.elim z y]
    rw [huniv, Finset.sum_singleton] at hp1 hp2
    exact hp1.trans hp2.symm
  rw [heq, tvDistVec_self]

/-- Since $|\mathcal{C}_3| = 1$, the mixing time on $3$ leaves is $t_{\mathrm{mix}}^{(3)} = 0$. -/
@[simp, grind =]
theorem aldousMixingTime_three : aldousMixingTime 3 = 0 :=
  Nat.eq_zero_of_le_zero (aldousMixingTime_le_of_le (by simp))

/-- On $\mathcal{C}_4$ ($|\mathcal{C}_4| = 3$), every single-step transition probability equals
$1 / 3$. -/
theorem aldousMatrix_four_apply (x y : CladogramN 4) : aldousMatrix 4 x y = 1 / 3 := by
  rw [aldousMatrix_apply_eq_card_filter (by decide : 3 ≤ 4)]
  have hsub : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 4},
      x.removeLeaf (by decide) ℓ = y.removeLeaf (by decide) ℓ := fun ℓ ↦
    (Cladogram.subsingleton_of_card_le_three
      (by rw [Finset.card_erase_of_mem ℓ.2, card_icc_one])).elim _ _
  rw [Finset.filter_true_of_mem fun ℓ _ ↦ hsub ℓ, card_univ_icc_one]; norm_num

/-- Non-degenerate benchmark on $4$ leaves ($|\mathcal{C}_4| = 3$): the Aldous chain reaches the
uniform distribution in $1$ step while $\mathrm{d}^{(4)}(0) = 2 / 3 > 1 / 4$, so
$t_{\mathrm{mix}}^{(4)} = 1$. -/
@[simp, grind =]
theorem aldousMixingTime_four : aldousMixingTime 4 = 1 := by
  have hcard : Fintype.card (CladogramN 4) = 3 := by rw [card_cladogramN (by decide)]; decide
  have hle1 : aldousMixingTime 4 ≤ 1 := by
    refine aldousMixingTime_le_of_le ?_
    rw [aldousTvDist_eq_sup' (by decide) 1]
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have heq : aldousTransitionProb 4 1 x = uniformCladogramDist 4 := by
      ext y; rw [aldousTransitionProb_one, aldousMatrix_four_apply, uniformCladogramDist_apply,
        hcard]; norm_num
    rw [heq, tvDistVec_self]; norm_num
  have hne0 : aldousMixingTime 4 ≠ 0 := by
    intro h0
    have hbd := aldousTvDist_aldousMixingTime_le (by decide : 3 ≤ 4)
    rw [h0, aldousTvDist_eq_sup' (by decide) 0] at hbd
    obtain ⟨x₀⟩ := nonempty_cladogramN (by decide : 2 ≤ 4)
    have hx₀ := (Finset.le_sup' (f := fun x : CladogramN 4 ↦
      tvDistVec (aldousTransitionProb 4 0 x) (uniformCladogramDist 4)) (Finset.mem_univ x₀)).trans
      hbd
    have hval : tvDistVec (aldousTransitionProb 4 0 x₀) (uniformCladogramDist 4) = 2 / 3 := by
      rw [tvDistVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      have h1 : |aldousTransitionProb 4 0 x₀ x₀ - uniformCladogramDist 4 x₀| = 2 / 3 := by
        simp only [aldousTransitionProb_zero, ↓reduceIte, uniformCladogramDist_apply, hcard]
        norm_num
      have hcongr : ∀ y ∈ Finset.univ.erase x₀,
          |aldousTransitionProb 4 0 x₀ y - uniformCladogramDist 4 y| = 1 / 3 := fun y hy ↦ by
        simp only [aldousTransitionProb_zero, (Finset.ne_of_mem_erase hy).symm, ↓reduceIte,
          uniformCladogramDist_apply, hcard]; norm_num
      rw [h1, Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcard]; norm_num
    linarith
  omega

end Papers.arxiv_2609_16955
