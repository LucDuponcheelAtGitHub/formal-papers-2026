module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v1), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07575.BasicProperties

/-!
# Outer Branch Indexing, Ambient Open Separation, and Disjointness for $K_l$

This module develops the two central branches $\psi_l, \psi_{l + 1}$ of $\Psi_l$, the indexing
`Papers.arxiv_2603_07575.OuterPieceIndex l` of the $2l$ outer affine pieces at each depth
$n \in \mathbb{N}$, their contracting similarity maps
`Papers.arxiv_2603_07575.cantorvalOuterMap`, and the open ambient interval
`Papers.arxiv_2603_07575.cantorvalAmbientOpen` ($V_l \supseteq H_l$) whose outer piece images
$\phi_p(V_l)$ are pairwise disjoint subsets of $V_l \setminus I_l$, from Section 3 of
Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar sets*
(`arXiv:2603.07575v2`).

## Main declarations

- `Papers.arxiv_2603_07575.cantorvalMidLeft`, `Papers.arxiv_2603_07575.cantorvalMidRight`,
  `Papers.arxiv_2603_07575.iterate_cantorvalIFS_midLeft_apply`,
  `Papers.arxiv_2603_07575.iterate_cantorvalIFS_midRight_apply`: central branches $\psi_l$,
  $\psi_{l + 1}$, closed-form $n$-fold iterates, fixed points, and core absorption.
- `Papers.arxiv_2603_07575.OuterPieceIndex`, `Papers.arxiv_2603_07575.cantorvalOuterBranch`,
  `Papers.arxiv_2603_07575.cantorvalOuterWord`, `Papers.arxiv_2603_07575.cantorvalOuterMap`,
  `Papers.arxiv_2603_07575.cantorvalOuterHomeomorph`: outer piece indexing, finite words,
  contracting similarities of ratio $(2l + 2)^{-(n + 1)}$, and ambient homeomorphisms.
- `Papers.arxiv_2603_07575.cantorvalAmbientOpen`,
  `Papers.arxiv_2603_07575.mapsTo_cantorvalOuterMap_ambientOpen`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_ambientOpen`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_cantorvalHull`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_cantorvalSet`: ambient open separation and
  pairwise disjointness of outer piece images.

## Source correspondence

- `arXiv:2603.07575v2`, Section 3, `\label{LM3}`:
  `Papers.arxiv_2603_07575.cantorvalOuterMap`,
  `Papers.arxiv_2603_07575.cantorvalOuterMap_apply_eq_div_add`,
  `Papers.arxiv_2603_07575.cantorvalAmbientOpen`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_ambientOpen`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_cantorvalHull`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_image_cantorvalSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Central Branches, Closed-Form Iterates, and Core Absorption -/

section CentralBranches

/-- Lower central branch index $l \in \mathrm{Fin}(2l + 2)$ ($1$-based index $l + 1$), with digit
$2l$ and fixed point $2l / (2l + 1)$. -/
def cantorvalMidLeft (l : ℕ) : Fin (2 * l + 2) := ⟨l, by omega⟩

lemma cantorvalMidLeft_def (l : ℕ) : cantorvalMidLeft l = ⟨l, by omega⟩ := by rfl

@[simp]
lemma val_cantorvalMidLeft (l : ℕ) : (cantorvalMidLeft l).1 = l := by rfl

/-- Upper central branch index $l + 1 \in \mathrm{Fin}(2l + 2)$ ($1$-based index $l + 2$), with
digit $2l + 1$ and fixed point $1$. -/
def cantorvalMidRight (l : ℕ) : Fin (2 * l + 2) := ⟨l + 1, by omega⟩

lemma cantorvalMidRight_def (l : ℕ) : cantorvalMidRight l = ⟨l + 1, by omega⟩ := by rfl

@[simp]
lemma val_cantorvalMidRight (l : ℕ) : (cantorvalMidRight l).1 = l + 1 := by rfl

@[simp]
lemma cantorvalDigit_midLeft (l : ℕ) : cantorvalDigit l (cantorvalMidLeft l) = 2 * l := by
  rw [cantorvalDigit_of_le (by simp), val_cantorvalMidLeft]

@[simp]
lemma cantorvalDigit_midRight (l : ℕ) : cantorvalDigit l (cantorvalMidRight l) = 2 * l + 1 := by
  rw [cantorvalDigit_of_gt (by simp), val_cantorvalMidRight]
  omega

/-- Closed-form $n$-fold iterate of the lower central branch $\psi_l$:
$\psi_l^{[n]}(x) = \frac{2l}{2l + 1} + \frac{x - 2l / (2l + 1)}{(2l + 2)^n}$. -/
theorem iterate_cantorvalIFS_midLeft_apply (l n : ℕ) (x : ℝ) :
    (cantorvalIFS l (cantorvalMidLeft l))^[n] x =
      (2 * l : ℝ) / (2 * l + 1 : ℝ) +
        (x - (2 * l : ℝ) / (2 * l + 1 : ℝ)) / ((2 * l + 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * l + 2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n h2
    rw [Function.iterate_succ_apply', ih, cantorvalIFS_apply, cantorvalDigit_midLeft, pow_succ]
    push_cast
    field_simp
    ring

/-- Closed-form $n$-fold iterate of the upper central branch $\psi_{l + 1}$:
$\psi_{l + 1}^{[n]}(x) = 1 + \frac{x - 1}{(2l + 2)^n}$. -/
theorem iterate_cantorvalIFS_midRight_apply (l n : ℕ) (x : ℝ) :
    (cantorvalIFS l (cantorvalMidRight l))^[n] x =
      1 + (x - 1) / ((2 * l + 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * l + 2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n h2
    rw [Function.iterate_succ_apply', ih, cantorvalIFS_apply, cantorvalDigit_midRight, pow_succ]
    push_cast
    field_simp
    ring

/-- Coding value of the constant lower-central sequence equals $2l / (2l + 1)$. -/
theorem simCodingMap_const_midLeft (l : ℕ) :
    simCodingMap (cantorvalIFS l) (fun _ ↦ cantorvalMidLeft l) =
      (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
  have hprep : seqPrepend (cantorvalMidLeft l) (fun _ ↦ cantorvalMidLeft l) =
      fun _ ↦ cantorvalMidLeft l := by ext k; cases k <;> rfl
  have hfix := simCodingMap_seqPrepend (isContractingSimilarity_cantorvalIFS l)
    (cantorvalMidLeft l) (fun _ ↦ cantorvalMidLeft l)
  rw [hprep, cantorvalIFS_apply, cantorvalDigit_midLeft] at hfix
  have h2l1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
  have h2l2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
  push_cast at hfix
  field_simp at hfix ⊢
  linarith

/-- Coding value of the constant upper-central sequence equals $1$. -/
theorem simCodingMap_const_midRight (l : ℕ) :
    simCodingMap (cantorvalIFS l) (fun _ ↦ cantorvalMidRight l) = 1 := by
  have hprep : seqPrepend (cantorvalMidRight l) (fun _ ↦ cantorvalMidRight l) =
      fun _ ↦ cantorvalMidRight l := by ext k; cases k <;> rfl
  have hfix := simCodingMap_seqPrepend (isContractingSimilarity_cantorvalIFS l)
    (cantorvalMidRight l) (fun _ ↦ cantorvalMidRight l)
  rw [hprep, cantorvalIFS_apply, cantorvalDigit_midRight] at hfix
  have h2l1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
  have h2l2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
  push_cast at hfix
  field_simp at hfix
  nlinarith

/-- The lower central branch maps $I_l$ into $I_l$. -/
theorem mapsTo_midLeft_coreInterval (l : ℕ) :
    MapsTo (cantorvalIFS l (cantorvalMidLeft l))
      (cantorvalCoreInterval l) (cantorvalCoreInterval l) := by
  intro x hx
  rw [mem_cantorvalCoreInterval_iff] at hx ⊢
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hval := iterate_cantorvalIFS_midLeft_apply l 1 x
  simp only [Function.iterate_one, pow_one] at hval
  rw [hval]
  refine ⟨le_add_of_nonneg_right (div_nonneg (by linarith [hx.1]) h2l2.le), ?_⟩
  have hle : (x - (2 * l : ℝ) / (2 * l + 1 : ℝ)) / (2 * l + 2 : ℝ) ≤
      (1 - (2 * l : ℝ) / (2 * l + 1 : ℝ)) / (2 * l + 2 : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hx.2]) h2l2.le
  have hsum : (2 * l : ℝ) / (2 * l + 1 : ℝ) +
      (1 - (2 * l : ℝ) / (2 * l + 1 : ℝ)) / (2 * l + 2 : ℝ) ≤ 1 := by
    rw [show (1 : ℝ) - (2 * l : ℝ) / (2 * l + 1 : ℝ) = 1 / (2 * l + 1 : ℝ) by
      field_simp; ring, div_div]
    have hlt : 1 / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) ≤ 1 / (2 * l + 1 : ℝ) :=
      div_le_div_of_nonneg_left (zero_le_one' ℝ) h2l1 (by nlinarith)
    linarith [show (2 * l : ℝ) / (2 * l + 1 : ℝ) + 1 / (2 * l + 1 : ℝ) = 1 by field_simp]
  linarith

/-- The upper central branch maps $I_l$ into $I_l$. -/
theorem mapsTo_midRight_coreInterval (l : ℕ) :
    MapsTo (cantorvalIFS l (cantorvalMidRight l))
      (cantorvalCoreInterval l) (cantorvalCoreInterval l) := by
  intro x hx
  rw [mem_cantorvalCoreInterval_iff] at hx ⊢
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hval := iterate_cantorvalIFS_midRight_apply l 1 x
  simp only [Function.iterate_one, pow_one] at hval
  rw [hval]
  refine ⟨?_, add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) h2l2.le)⟩
  have hge : (x - 1) / (2 * l + 2 : ℝ) ≥
      ((2 * l : ℝ) / (2 * l + 1 : ℝ) - 1) / (2 * l + 2 : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hx.1]) h2l2.le
  have hbd : (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤
      1 + ((2 * l : ℝ) / (2 * l + 1 : ℝ) - 1) / (2 * l + 2 : ℝ) := by
    rw [show (2 * l : ℝ) / (2 * l + 1 : ℝ) - 1 = -(1 / (2 * l + 1 : ℝ)) by field_simp; ring,
      neg_div, div_div]
    have hle : 1 / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) ≤ 1 / (2 * l + 1 : ℝ) :=
      div_le_div_of_nonneg_left (zero_le_one' ℝ) h2l1 (by nlinarith)
    linarith [show (1 : ℝ) - 1 / (2 * l + 1 : ℝ) = (2 * l : ℝ) / (2 * l + 1 : ℝ) by
      field_simp; ring]
  linarith

/-- For $l + 1 \le j$, $\psi_l(\psi_j(H_l)) \subseteq I_l$. -/
theorem cantorvalIFS_midLeft_mem_coreInterval_of_ge {l : ℕ} {j : Fin (2 * l + 2)}
    (hj : l + 1 ≤ j.1) {x : ℝ} (hx : x ∈ cantorvalHull l) :
    cantorvalIFS l (cantorvalMidLeft l) (cantorvalIFS l j x) ∈ cantorvalCoreInterval l := by
  have hy_hull : cantorvalIFS l j x ∈ cantorvalHull l :=
    mapsTo_cantorvalIFS_cantorvalHull l j hx
  rw [mem_cantorvalHull_iff] at hx hy_hull
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hd : 2 * l + 1 ≤ cantorvalDigit l j := by
    rw [← cantorvalDigit_midRight l]
    exact (strictMono_cantorvalDigit l).monotone hj
  have hd_real : (2 * l + 1 : ℝ) ≤ (cantorvalDigit l j : ℝ) := by exact_mod_cast hd
  have hy_ge : (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤ cantorvalIFS l j x := by
    rw [cantorvalIFS_apply, div_le_div_iff₀ h2l1 h2l2]
    nlinarith
  rw [mem_cantorvalCoreInterval_iff]
  have hval := iterate_cantorvalIFS_midLeft_apply l 1 (cantorvalIFS l j x)
  simp only [Function.iterate_one, pow_one] at hval
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) h2l2.le)
  · rw [cantorvalIFS_apply, cantorvalDigit_midLeft, div_le_one h2l2]
    push_cast
    have := (le_div_iff₀ h2l1).mp hy_hull.2
    nlinarith

/-- For $j \le l$, $\psi_{l + 1}(\psi_j(H_l)) \subseteq I_l$. -/
theorem cantorvalIFS_midRight_mem_coreInterval_of_le {l : ℕ} {j : Fin (2 * l + 2)}
    (hj : j.1 ≤ l) {x : ℝ} (hx : x ∈ cantorvalHull l) :
    cantorvalIFS l (cantorvalMidRight l) (cantorvalIFS l j x) ∈ cantorvalCoreInterval l := by
  rw [mem_cantorvalHull_iff] at hx
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hd : cantorvalDigit l j ≤ 2 * l := by rw [cantorvalDigit_of_le hj]; omega
  have hd_real : (cantorvalDigit l j : ℝ) ≤ 2 * l := by exact_mod_cast hd
  have hy_nonneg : 0 ≤ cantorvalIFS l j x := by
    rw [cantorvalIFS_apply]
    exact div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) h2l2.le
  have hy_le1 : cantorvalIFS l j x ≤ 1 := by
    rw [cantorvalIFS_apply, div_le_one h2l2]
    have := (le_div_iff₀ h2l1).mp hx.2
    nlinarith
  rw [mem_cantorvalCoreInterval_iff, cantorvalIFS_apply, cantorvalDigit_midRight]
  push_cast
  exact ⟨by rw [div_le_div_iff₀ h2l1 h2l2]; nlinarith, by rw [div_le_one h2l2]; linarith⟩

end CentralBranches

/-! ### Section 2: Outer Piece Indexing, Words, Affine Similarities, and Homeomorphisms -/

section OuterPieces

/-- Index type $\mathbb{N} \times (\mathrm{Fin}\,l \oplus \mathrm{Fin}\,l)$ parameterizing the $2l$
outer affine pieces at each depth $n \in \mathbb{N}$. -/
abbrev OuterPieceIndex (l : ℕ) : Type := ℕ × (Fin l ⊕ Fin l)

/-- Embedding of the $2l$ non-central branch indices into `Fin (2 * l + 2)`: `Sum.inl a` maps to
$a \in \{0, \dots, l - 1\}$ ($1$-based $\{1, \dots, l\}$) and `Sum.inr b` maps to
$l + 2 + b \in \{l + 2, \dots, 2l + 1\}$ ($1$-based $\{l + 3, \dots, 2l + 2\}$). -/
def cantorvalOuterBranch (l : ℕ) : Fin l ⊕ Fin l → Fin (2 * l + 2)
  | Sum.inl a => ⟨a.1, by omega⟩
  | Sum.inr b => ⟨l + 2 + b.1, by omega⟩

lemma cantorvalOuterBranch_inl (l : ℕ) (a : Fin l) :
    cantorvalOuterBranch l (Sum.inl a) = ⟨a.1, by omega⟩ := by rfl

lemma cantorvalOuterBranch_inr (l : ℕ) (b : Fin l) :
    cantorvalOuterBranch l (Sum.inr b) = ⟨l + 2 + b.1, by omega⟩ := by rfl

lemma injective_cantorvalOuterBranch (l : ℕ) :
    Function.Injective (cantorvalOuterBranch l) := by
  rintro (a₁ | b₁) (a₂ | b₂) h
  · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj h))
  · have := Fin.mk.inj h; omega
  · have := Fin.mk.inj h; omega
  · exact congrArg Sum.inr (Fin.ext (by have := Fin.mk.inj h; omega))

@[simp]
lemma cantorvalDigit_outerBranch_inl (l : ℕ) (a : Fin l) :
    cantorvalDigit l (cantorvalOuterBranch l (Sum.inl a)) = 2 * a.1 := by
  rw [cantorvalOuterBranch_inl, cantorvalDigit_of_le (by dsimp; omega)]

@[simp]
lemma cantorvalDigit_outerBranch_inr (l : ℕ) (b : Fin l) :
    cantorvalDigit l (cantorvalOuterBranch l (Sum.inr b)) = 2 * l + 3 + 2 * b.1 := by
  rw [cantorvalOuterBranch_inr, cantorvalDigit_of_gt (by dsimp; omega)]
  dsimp
  omega

/-- Finite word of length $n + 1$ generating the outer piece
`p : Papers.arxiv_2603_07575.OuterPieceIndex l`. -/
def cantorvalOuterWord (l : ℕ) (p : OuterPieceIndex l) : Word (Fin (2 * l + 2)) :=
  match p.2 with
  | Sum.inl a => List.replicate p.1 (cantorvalMidLeft l) ++ [cantorvalOuterBranch l (Sum.inl a)]
  | Sum.inr b => List.replicate p.1 (cantorvalMidRight l) ++ [cantorvalOuterBranch l (Sum.inr b)]

lemma cantorvalOuterWord_def (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterWord l p =
      match p.2 with
      | Sum.inl a =>
          List.replicate p.1 (cantorvalMidLeft l) ++ [cantorvalOuterBranch l (Sum.inl a)]
      | Sum.inr b =>
          List.replicate p.1 (cantorvalMidRight l) ++ [cantorvalOuterBranch l (Sum.inr b)] := by
  rfl

@[simp]
lemma length_cantorvalOuterWord (l : ℕ) (p : OuterPieceIndex l) :
    (cantorvalOuterWord l p).length = p.1 + 1 := by
  rcases p with ⟨n, a | b⟩ <;> simp [cantorvalOuterWord]

/-- The affine similarity map $\phi_p : \mathbb{R} \to \mathbb{R}$ associated with
`p : Papers.arxiv_2603_07575.OuterPieceIndex l`, equal to $\psi_l^{[n]} \circ \psi_a$ on left
pieces and $\psi_{l + 1}^{[n]} \circ \psi_{l + 2 + b}$ on right pieces. -/
noncomputable def cantorvalOuterMap (l : ℕ) (p : OuterPieceIndex l) (x : ℝ) : ℝ :=
  wordMap (cantorvalIFS l) (cantorvalOuterWord l p) x

lemma cantorvalOuterMap_def (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterMap l p = wordMap (cantorvalIFS l) (cantorvalOuterWord l p) := by rfl

lemma wordMap_replicate_append_singleton {ι α : Type*} (S : ι → α → α)
    (m b : ι) (n : ℕ) (x : α) :
    wordMap S (List.replicate n m ++ [b]) x = (S m)^[n] (S b x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, wordMap_cons, Function.comp_apply, ih,
      Function.iterate_succ_apply']

@[simp, grind =]
lemma cantorvalOuterMap_inl (l n : ℕ) (a : Fin l) (x : ℝ) :
    cantorvalOuterMap l (n, Sum.inl a) x =
      (cantorvalIFS l (cantorvalMidLeft l))^[n]
        (cantorvalIFS l (cantorvalOuterBranch l (Sum.inl a)) x) :=
  wordMap_replicate_append_singleton _ _ _ _ _

@[simp, grind =]
lemma cantorvalOuterMap_inr (l n : ℕ) (b : Fin l) (x : ℝ) :
    cantorvalOuterMap l (n, Sum.inr b) x =
      (cantorvalIFS l (cantorvalMidRight l))^[n]
        (cantorvalIFS l (cantorvalOuterBranch l (Sum.inr b)) x) :=
  wordMap_replicate_append_singleton _ _ _ _ _

lemma cantorvalOuterMap_succ_inl (l n : ℕ) (a : Fin l) (x : ℝ) :
    cantorvalOuterMap l (n + 1, Sum.inl a) x =
      cantorvalIFS l (cantorvalMidLeft l) (cantorvalOuterMap l (n, Sum.inl a) x) := by
  rw [cantorvalOuterMap_inl, cantorvalOuterMap_inl, Function.iterate_succ_apply']

lemma cantorvalOuterMap_succ_inr (l n : ℕ) (b : Fin l) (x : ℝ) :
    cantorvalOuterMap l (n + 1, Sum.inr b) x =
      cantorvalIFS l (cantorvalMidRight l) (cantorvalOuterMap l (n, Sum.inr b) x) := by
  rw [cantorvalOuterMap_inr, cantorvalOuterMap_inr, Function.iterate_succ_apply']

lemma wordProd_cantorvalOuterWord (l : ℕ) (p : OuterPieceIndex l) :
    wordProd (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ)) (cantorvalOuterWord l p) =
      (1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1) := by
  have hconst : ∀ w : Word (Fin (2 * l + 2)),
      wordProd (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ)) w =
        (1 / (2 * l + 2 : ℝ)) ^ w.length := fun w ↦ by
    induction w with
    | nil => simp
    | cons i u ih => rw [wordProd_cons, List.length_cons, pow_succ', ih]
  rw [hconst, length_cantorvalOuterWord]

/-- Orientation-preserving affine form $\phi_p(x) = x / (2l + 2)^{n + 1} + \phi_p(0)$ of each outer
piece map. -/
theorem cantorvalOuterMap_apply_eq_div_add (l : ℕ) (p : OuterPieceIndex l) (x : ℝ) :
    cantorvalOuterMap l p x =
      x / ((2 * l + 2 : ℝ) ^ (p.1 + 1)) + cantorvalOuterMap l p 0 := by
  have h2l2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
  rcases p with ⟨n, a | b⟩
  · rw [cantorvalOuterMap_inl, cantorvalOuterMap_inl, iterate_cantorvalIFS_midLeft_apply,
      iterate_cantorvalIFS_midLeft_apply, cantorvalIFS_apply, cantorvalIFS_apply, pow_succ]
    field_simp; ring
  · rw [cantorvalOuterMap_inr, cantorvalOuterMap_inr, iterate_cantorvalIFS_midRight_apply,
      iterate_cantorvalIFS_midRight_apply, cantorvalIFS_apply, cantorvalIFS_apply, pow_succ]
    field_simp; ring

/-- Each `Papers.arxiv_2603_07575.cantorvalOuterMap l p` is a contracting similarity of ratio
$(1 / (2l + 2))^{n + 1}$. -/
theorem isContractingSimilarity_cantorvalOuterMap (l : ℕ) (p : OuterPieceIndex l) :
    IsContractingSimilarity ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) (cantorvalOuterMap l p) := by
  have hr0 : (0 : ℝ) < 1 / (2 * l + 2 : ℝ) :=
    (isContractingSimilarity_cantorvalIFS l (cantorvalMidLeft l)).pos
  have hr1 : 1 / (2 * l + 2 : ℝ) < 1 :=
    (isContractingSimilarity_cantorvalIFS l (cantorvalMidLeft l)).lt_one
  refine ⟨pow_pos hr0 _, pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero p.1), fun x y ↦ ?_⟩
  rw [cantorvalOuterMap_def,
    IsContractingSimilarity.dist_wordMap (isContractingSimilarity_cantorvalIFS l),
    wordProd_cantorvalOuterWord]

/-- Lebesgue measure scaling
$\mathrm{volume}(\phi_p(U)) = (2l + 2)^{-(n + 1)} \mathrm{volume}(U)$. -/
theorem volume_cantorvalOuterMap_image (l : ℕ) (p : OuterPieceIndex l) (U : Set ℝ) :
    volume (cantorvalOuterMap l p '' U) =
      ENNReal.ofReal ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) * volume U := by
  rw [cantorvalOuterMap_def,
    IsContractingSimilarity.volume_wordMap_image (isContractingSimilarity_cantorvalIFS l),
    wordProd_cantorvalOuterWord]

/-- Each outer piece maps `Papers.arxiv_2603_07575.cantorvalSet l` into itself. -/
theorem image_cantorvalOuterMap_subset_cantorvalSet (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterMap l p '' cantorvalSet l ⊆ cantorvalSet l := by
  suffices hword : ∀ w : Word (Fin (2 * l + 2)),
      wordMap (cantorvalIFS l) w '' cantorvalSet l ⊆ cantorvalSet l from
    hword (cantorvalOuterWord l p)
  intro w
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordMap_cons, image_comp]
    exact (image_mono ih).trans (image_cantorvalIFS_subset l i)

/-- Ambient affine homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ induced by
`Papers.arxiv_2603_07575.cantorvalOuterMap l p`. -/
noncomputable def cantorvalOuterHomeomorph (l : ℕ) (p : OuterPieceIndex l) : ℝ ≃ₜ ℝ where
  toFun := cantorvalOuterMap l p
  invFun y := (y - cantorvalOuterMap l p 0) * ((2 * l + 2 : ℝ) ^ (p.1 + 1))
  left_inv x := by
    have hpow : ((2 * l + 2 : ℝ) ^ (p.1 + 1)) ≠ 0 := by positivity
    rw [cantorvalOuterMap_apply_eq_div_add l p x]; field_simp; ring
  right_inv y := by
    have hpow : ((2 * l + 2 : ℝ) ^ (p.1 + 1)) ≠ 0 := by positivity
    rw [cantorvalOuterMap_apply_eq_div_add l p]; field_simp; ring
  continuous_toFun := (isContractingSimilarity_cantorvalOuterMap l p).continuous
  continuous_invFun := (continuous_id.sub continuous_const).mul continuous_const

@[simp]
lemma coe_cantorvalOuterHomeomorph (l : ℕ) (p : OuterPieceIndex l) :
    (cantorvalOuterHomeomorph l p : ℝ → ℝ) = cantorvalOuterMap l p := by rfl

end OuterPieces

/-! ### Section 3: Ambient Open Separation and Pairwise Disjointness -/

section AmbientOpenSeparation

/-- Open bounded interval $V_l = (-1 / (3(2l + 1)), (4l + 1) / (2l + 1) + 1 / (3(2l + 1)))$
strictly enclosing the convex hull $H_l$. -/
noncomputable def cantorvalAmbientOpen (l : ℕ) : Set ℝ :=
  Set.Ioo (-1 / (3 * (2 * l + 1 : ℝ)))
    ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ)))

lemma cantorvalAmbientOpen_def (l : ℕ) :
    cantorvalAmbientOpen l = Set.Ioo (-1 / (3 * (2 * l + 1 : ℝ)))
      ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ))) := by rfl

lemma isOpen_cantorvalAmbientOpen (l : ℕ) : IsOpen (cantorvalAmbientOpen l) := isOpen_Ioo

lemma isBounded_cantorvalAmbientOpen (l : ℕ) : Bornology.IsBounded (cantorvalAmbientOpen l) :=
  Metric.isBounded_Ioo _ _

lemma cantorvalHull_subset_ambientOpen (l : ℕ) :
    cantorvalHull l ⊆ cantorvalAmbientOpen l := by
  intro x hx
  rw [mem_cantorvalHull_iff] at hx
  rw [cantorvalAmbientOpen_def, mem_Ioo]
  have hd : -1 / (3 * (2 * l + 1 : ℝ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hp : (0 : ℝ) < 1 / (3 * (2 * l + 1 : ℝ)) := by positivity
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Left separation point $(12l^2 + 6l - 1) / (3(2l + 1)(2l + 2))$ separating depth-$0$ left
outer pieces $\phi_{(0, \mathrm{inl}\,a)}(V_l)$ from deeper left outer pieces. -/
noncomputable def leftSplitPoint (l : ℕ) : ℝ :=
  (12 * (l : ℝ) ^ 2 + 6 * (l : ℝ) - 1) / (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))

lemma leftSplitPoint_def (l : ℕ) :
    leftSplitPoint l =
      (12 * (l : ℝ) ^ 2 + 6 * (l : ℝ) - 1) / (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) := by rfl

private noncomputable def rightSplitPoint (l : ℕ) : ℝ :=
  (12 * (l : ℝ) ^ 2 + 24 * (l : ℝ) + 7) / (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))

private lemma image_outerMap_succ_inl (l n : ℕ) (a : Fin l) (U : Set ℝ) :
    cantorvalOuterMap l (n + 1, Sum.inl a) '' U =
      cantorvalIFS l (cantorvalMidLeft l) '' (cantorvalOuterMap l (n, Sum.inl a) '' U) := by
  rw [← image_comp]; rfl

private lemma image_outerMap_succ_inr (l n : ℕ) (b : Fin l) (U : Set ℝ) :
    cantorvalOuterMap l (n + 1, Sum.inr b) '' U =
      cantorvalIFS l (cantorvalMidRight l) '' (cantorvalOuterMap l (n, Sum.inr b) '' U) := by
  rw [← image_comp]; rfl

private lemma not_eq_of_mem_ambientOpen_add {l : ℕ} {x₁ x₂ d₁ d₂ : ℝ}
    (hx₁ : x₁ ∈ cantorvalAmbientOpen l) (hx₂ : x₂ ∈ cantorvalAmbientOpen l)
    (hd : d₁ + 2 ≤ d₂) (hEq : (x₁ + d₁) / (2 * l + 2 : ℝ) = (x₂ + d₂) / (2 * l + 2 : ℝ)) :
    False := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  rw [cantorvalAmbientOpen_def, mem_Ioo] at hx₁ hx₂
  have hlin : x₁ + d₁ = x₂ + d₂ := by
    have := congrArg (fun z ↦ z * (2 * l + 2 : ℝ)) hEq
    field_simp at this
    linarith
  have hgap : (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 2 / (3 * (2 * l + 1 : ℝ)) < 2 := by
    rw [div_add_div _ _ h2l1.ne' (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  have hx₂_neg : -(1 / (3 * (2 * l + 1 : ℝ))) < x₂ := by simpa [neg_div] using hx₂.1
  have h12 : (1 : ℝ) / (3 * (2 * l + 1 : ℝ)) + 1 / (3 * (2 * l + 1 : ℝ)) =
      2 / (3 * (2 * l + 1 : ℝ)) := by ring
  linarith [hx₁.2, hx₂_neg]

private lemma image_add_div_Ioo (a b c d : ℝ) (hd : 0 < d) :
    (fun x ↦ (x + c) / d) '' Set.Ioo a b = Set.Ioo ((a + c) / d) ((b + c) / d) := by
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨div_lt_div_of_pos_right (by linarith) hd, div_lt_div_of_pos_right (by linarith) hd⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨y * d - c, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [div_lt_iff₀ hd] at hy1; linarith
    · rw [lt_div_iff₀ hd] at hy2; linarith

lemma image_inl_zero_ambientOpen_subset {l : ℕ} (a : Fin l) :
    cantorvalOuterMap l (0, Sum.inl a) '' cantorvalAmbientOpen l ⊆
      Set.Ioo (-1 / (3 * (2 * l + 1 : ℝ))) (leftSplitPoint l) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hden : (0 : ℝ) < 3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg a.1
  have ha_le : (a.1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (a.1 : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast a.2
    linarith
  have hfn : cantorvalOuterMap l (0, Sum.inl a) =
      fun x ↦ (x + 2 * (a.1 : ℝ)) / (2 * l + 2 : ℝ) := by ext x; simp
  rw [hfn, cantorvalAmbientOpen_def, image_add_div_Ioo _ _ _ _ h2l2]
  refine Ioo_subset_Ioo ?_ ?_
  · rw [le_div_iff₀ h2l2, neg_div]
    have hpos : (0 : ℝ) < 1 / (3 * (2 * l + 1 : ℝ)) := by positivity
    nlinarith
  · rw [leftSplitPoint_def, show
      ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ)) + 2 * (a.1 : ℝ)) /
        (2 * l + 2 : ℝ) =
        (12 * (l : ℝ) + 4 + 6 * (a.1 : ℝ) * (2 * l + 1 : ℝ)) /
          (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le

private lemma disjoint_image_inl_zero_ambientOpen {l : ℕ} {a₁ a₂ : Fin l} (hne : a₁ ≠ a₂) :
    Disjoint (cantorvalOuterMap l (0, Sum.inl a₁) '' cantorvalAmbientOpen l)
      (cantorvalOuterMap l (0, Sum.inl a₂) '' cantorvalAmbientOpen l) := by
  wlog hlt : a₁ < a₂ generalizing a₁ a₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have ha12 : (a₁.1 : ℝ) + 1 ≤ (a₂.1 : ℝ) := by exact_mod_cast (show a₁.1 + 1 ≤ a₂.1 from hlt)
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  simp only [cantorvalOuterMap_inl, Function.iterate_zero, id_eq, cantorvalIFS_apply,
    cantorvalDigit_outerBranch_inl, Nat.cast_mul, Nat.cast_ofNat] at hEq
  exact not_eq_of_mem_ambientOpen_add hx₁ hx₂ (by linarith) hEq.symm

lemma image_midLeft_Ioo_eq (l : ℕ) :
    cantorvalIFS l (cantorvalMidLeft l) ''
      Set.Ioo (-1 / (3 * (2 * l + 1 : ℝ))) ((2 * l : ℝ) / (2 * l + 1 : ℝ)) =
      Set.Ioo (leftSplitPoint l) ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  simp only [cantorvalIFS_apply, cantorvalDigit_midLeft, Nat.cast_mul, Nat.cast_ofNat]
  rw [image_add_div_Ioo _ _ _ _ (by positivity), leftSplitPoint_def]
  congr 1 <;> · field_simp; ring

lemma image_inl_ambientOpen_subset (l n : ℕ) (a : Fin l) :
    cantorvalOuterMap l (n, Sum.inl a) '' cantorvalAmbientOpen l ⊆
      Set.Ioo (-1 / (3 * (2 * l + 1 : ℝ))) ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
  have hl1 : 1 ≤ l := by have := a.2; omega
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hsplit_lt : leftSplitPoint l < (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
    rw [leftSplitPoint_def, div_lt_div_iff₀ (by positivity) h2l1]
    nlinarith
  have hsplit_gt : -1 / (3 * (2 * l + 1 : ℝ)) < leftSplitPoint l := by
    rw [leftSplitPoint_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    nlinarith
  induction n with
  | zero =>
    exact (image_inl_zero_ambientOpen_subset a).trans (Ioo_subset_Ioo_right hsplit_lt.le)
  | succ n ih =>
    rw [image_outerMap_succ_inl]
    exact (image_mono ih).trans
      ((image_midLeft_Ioo_eq l).subset.trans (Ioo_subset_Ioo_left hsplit_gt.le))

private lemma image_inr_zero_ambientOpen_subset {l : ℕ} (b : Fin l) :
    cantorvalOuterMap l (0, Sum.inr b) '' cantorvalAmbientOpen l ⊆
      Set.Ioo (rightSplitPoint l)
        ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ))) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hden : (0 : ℝ) < 3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ) := by positivity
  have hb0 : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg b.1
  have hb_le : (b.1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (b.1 : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast b.2
    linarith
  have hfn : cantorvalOuterMap l (0, Sum.inr b) =
      fun x ↦ (x + (2 * (l : ℝ) + 3 + 2 * (b.1 : ℝ))) / (2 * l + 2 : ℝ) := by ext x; simp
  rw [hfn, cantorvalAmbientOpen_def, image_add_div_Ioo _ _ _ _ h2l2]
  refine Ioo_subset_Ioo ?_ ?_
  · rw [rightSplitPoint, show
      (-1 / (3 * (2 * l + 1 : ℝ)) + (2 * (l : ℝ) + 3 + 2 * (b.1 : ℝ))) / (2 * l + 2 : ℝ) =
        (12 * (l : ℝ) ^ 2 + 24 * (l : ℝ) + 8 + 6 * (b.1 : ℝ) * (2 * l + 1 : ℝ)) /
          (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  · rw [show ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ)) +
        (2 * (l : ℝ) + 3 + 2 * (b.1 : ℝ))) / (2 * l + 2 : ℝ) =
        (12 * (l : ℝ) ^ 2 + 36 * (l : ℝ) + 13 + 6 * (b.1 : ℝ) * (2 * l + 1 : ℝ)) /
          (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) by field_simp; ring,
      show (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ)) =
        ((12 * (l : ℝ) + 4) * (2 * l + 2 : ℝ)) /
          (3 * (2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le

private lemma disjoint_image_inr_zero_ambientOpen {l : ℕ} {b₁ b₂ : Fin l} (hne : b₁ ≠ b₂) :
    Disjoint (cantorvalOuterMap l (0, Sum.inr b₁) '' cantorvalAmbientOpen l)
      (cantorvalOuterMap l (0, Sum.inr b₂) '' cantorvalAmbientOpen l) := by
  wlog hlt : b₁ < b₂ generalizing b₁ b₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hb12 : (b₁.1 : ℝ) + 1 ≤ (b₂.1 : ℝ) := by exact_mod_cast (show b₁.1 + 1 ≤ b₂.1 from hlt)
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  simp only [cantorvalOuterMap_inr, Function.iterate_zero, id_eq, cantorvalIFS_apply,
    cantorvalDigit_outerBranch_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hEq
  exact not_eq_of_mem_ambientOpen_add hx₁ hx₂ (by linarith) hEq.symm

private lemma image_midRight_Ioo_eq (l : ℕ) :
    cantorvalIFS l (cantorvalMidRight l) ''
      Set.Ioo 1 ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ))) =
      Set.Ioo 1 (rightSplitPoint l) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  simp only [cantorvalIFS_apply, cantorvalDigit_midRight, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  rw [image_add_div_Ioo _ _ _ _ (by positivity), rightSplitPoint]
  congr 1 <;> · field_simp; ring

lemma image_inr_ambientOpen_subset (l n : ℕ) (b : Fin l) :
    cantorvalOuterMap l (n, Sum.inr b) '' cantorvalAmbientOpen l ⊆
      Set.Ioo 1 ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ))) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hsplit_gt : 1 < rightSplitPoint l := by
    rw [rightSplitPoint, one_lt_div (by positivity)]
    nlinarith
  have hsplit_lt : rightSplitPoint l <
      (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + 1 / (3 * (2 * l + 1 : ℝ)) := by
    rw [rightSplitPoint, div_add_div _ _ h2l1.ne' (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  induction n with
  | zero =>
    exact (image_inr_zero_ambientOpen_subset b).trans (Ioo_subset_Ioo_left hsplit_gt.le)
  | succ n ih =>
    rw [image_outerMap_succ_inr]
    exact (image_mono ih).trans
      ((image_midRight_Ioo_eq l).subset.trans (Ioo_subset_Ioo_right hsplit_lt.le))

/-- Every outer piece maps `Papers.arxiv_2603_07575.cantorvalAmbientOpen l` into
`Papers.arxiv_2603_07575.cantorvalAmbientOpen l \
Papers.arxiv_2603_07575.cantorvalCoreInterval l`. -/
theorem image_ambientOpen_subset_diff_coreInterval (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterMap l p '' cantorvalAmbientOpen l ⊆
      cantorvalAmbientOpen l \ cantorvalCoreInterval l := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  rcases p with ⟨n, a | b⟩
  · intro y hy
    have hmem := image_inl_ambientOpen_subset l n a hy
    rw [mem_Ioo] at hmem
    refine ⟨?_, fun hc ↦ by rw [mem_cantorvalCoreInterval_iff] at hc; linarith [hmem.2, hc.1]⟩
    rw [cantorvalAmbientOpen_def, mem_Ioo]
    have hle : (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤ (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) h2l1.le
    exact ⟨hmem.1, by linarith [hmem.2, show (0 : ℝ) < 1 / (3 * (2 * l + 1 : ℝ)) by positivity]⟩
  · intro y hy
    have hmem := image_inr_ambientOpen_subset l n b hy
    rw [mem_Ioo] at hmem
    refine ⟨?_, fun hc ↦ by rw [mem_cantorvalCoreInterval_iff] at hc; linarith [hmem.1, hc.2]⟩
    rw [cantorvalAmbientOpen_def, mem_Ioo]
    have hd : -1 / (3 * (2 * l + 1 : ℝ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact ⟨lt_trans (by linarith) hmem.1, hmem.2⟩

/-- Every outer piece maps `Papers.arxiv_2603_07575.cantorvalAmbientOpen l` into itself. -/
theorem mapsTo_cantorvalOuterMap_ambientOpen (l : ℕ) (p : OuterPieceIndex l) :
    MapsTo (cantorvalOuterMap l p) (cantorvalAmbientOpen l) (cantorvalAmbientOpen l) :=
  fun _ hx ↦ (image_ambientOpen_subset_diff_coreInterval l p (mem_image_of_mem _ hx)).1

/-- Every outer piece image of `Papers.arxiv_2603_07575.cantorvalAmbientOpen l` is disjoint from
$I_l$. -/
theorem disjoint_image_ambientOpen_coreInterval (l : ℕ) (p : OuterPieceIndex l) :
    Disjoint (cantorvalOuterMap l p '' cantorvalAmbientOpen l) (cantorvalCoreInterval l) :=
  Set.disjoint_left.mpr fun _ hy hc ↦ (image_ambientOpen_subset_diff_coreInterval l p hy).2 hc

private lemma pairwise_disjoint_iter_set {α β : Type*} (f : ℕ → α → Set β) (g : β → β)
    (hinj : Function.Injective g) (hsucc : ∀ n i, f (n + 1) i = g '' f n i)
    (h00 : ∀ {i₁ i₂}, i₁ ≠ i₂ → Disjoint (f 0 i₁) (f 0 i₂))
    (h0s : ∀ i₁ n₂ i₂, Disjoint (f 0 i₁) (f (n₂ + 1) i₂)) :
    ∀ (n₁ n₂ : ℕ) (i₁ i₂ : α), (n₁, i₁) ≠ (n₂, i₂) → Disjoint (f n₁ i₁) (f n₂ i₂) := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ i₁ i₂ hne
    cases n₂ with
    | zero => exact h00 fun hi ↦ hne (congrArg (0, ·) hi)
    | succ m => exact h0s i₁ m i₂
  | succ n₁ ih =>
    intro n₂ i₁ i₂ hne
    cases n₂ with
    | zero => exact (h0s i₂ n₁ i₁).symm
    | succ n₂ =>
      rw [hsucc n₁ i₁, hsucc n₂ i₂]
      exact Set.disjoint_image_of_injective hinj
        (ih n₂ i₁ i₂ fun h ↦
          hne (Prod.ext (congrArg Nat.succ (Prod.mk.inj h).1) (Prod.mk.inj h).2))

/-- Images of `Papers.arxiv_2603_07575.cantorvalAmbientOpen l` under distinct outer piece maps
are pairwise disjoint. -/
theorem pairwise_disjoint_image_ambientOpen (l : ℕ) :
    Pairwise fun p q : OuterPieceIndex l ↦
      Disjoint (cantorvalOuterMap l p '' cantorvalAmbientOpen l)
        (cantorvalOuterMap l q '' cantorvalAmbientOpen l) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hlt1 : (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤ 1 := (div_le_one h2l1).mpr (by linarith)
  have hinjL : Function.Injective (cantorvalIFS l (cantorvalMidLeft l)) :=
    IsContractingSimilarity.injective_wordMap (isContractingSimilarity_cantorvalIFS l)
      [cantorvalMidLeft l]
  have hinjR : Function.Injective (cantorvalIFS l (cantorvalMidRight l)) :=
    IsContractingSimilarity.injective_wordMap (isContractingSimilarity_cantorvalIFS l)
      [cantorvalMidRight l]
  have hleft := pairwise_disjoint_iter_set
    (fun n a ↦ cantorvalOuterMap l (n, Sum.inl a) '' cantorvalAmbientOpen l)
    (cantorvalIFS l (cantorvalMidLeft l)) hinjL
    (fun n a ↦ image_outerMap_succ_inl l n a _)
    disjoint_image_inl_zero_ambientOpen fun a₁ m a₂ ↦ by
      rw [image_outerMap_succ_inl]
      exact Disjoint.mono (image_inl_zero_ambientOpen_subset a₁)
        ((image_mono (image_inl_ambientOpen_subset l m a₂)).trans (image_midLeft_Ioo_eq l).subset)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1))
  have hright := pairwise_disjoint_iter_set
    (fun n b ↦ cantorvalOuterMap l (n, Sum.inr b) '' cantorvalAmbientOpen l)
    (cantorvalIFS l (cantorvalMidRight l)) hinjR
    (fun n b ↦ image_outerMap_succ_inr l n b _)
    disjoint_image_inr_zero_ambientOpen fun b₁ m b₂ ↦ by
      rw [image_outerMap_succ_inr]
      exact Disjoint.mono (image_inr_zero_ambientOpen_subset b₁)
        ((image_mono (image_inr_ambientOpen_subset l m b₂)).trans (image_midRight_Ioo_eq l).subset)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl _ (h2.2.trans h1.1))
  rintro ⟨n₁, a₁ | b₁⟩ ⟨n₂, a₂ | b₂⟩ hne
  · exact hleft n₁ n₂ a₁ a₂ fun h ↦
      hne (Prod.ext (Prod.mk.inj h).1 (congrArg Sum.inl (Prod.mk.inj h).2))
  · exact Disjoint.mono (image_inl_ambientOpen_subset l n₁ a₁)
      (image_inr_ambientOpen_subset l n₂ b₂)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
  · exact Disjoint.mono (image_inr_ambientOpen_subset l n₁ b₁)
      (image_inl_ambientOpen_subset l n₂ a₂)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2])
  · exact hright n₁ n₂ b₁ b₂ fun h ↦
      hne (Prod.ext (Prod.mk.inj h).1 (congrArg Sum.inr (Prod.mk.inj h).2))

/-- Convex hull images $\phi_p(H_l)$ are pairwise disjoint across all
`p : Papers.arxiv_2603_07575.OuterPieceIndex l`. -/
theorem pairwise_disjoint_image_cantorvalHull (l : ℕ) :
    Pairwise fun p q : OuterPieceIndex l ↦
      Disjoint (cantorvalOuterMap l p '' cantorvalHull l)
        (cantorvalOuterMap l q '' cantorvalHull l) :=
  fun _ _ hne ↦ Disjoint.mono
    (image_mono (cantorvalHull_subset_ambientOpen l))
    (image_mono (cantorvalHull_subset_ambientOpen l))
    (pairwise_disjoint_image_ambientOpen l hne)

/-- Outer affine copies $\phi_p(K_l)$ of `Papers.arxiv_2603_07575.cantorvalSet l` are pairwise
disjoint. -/
theorem pairwise_disjoint_image_cantorvalSet (l : ℕ) :
    Pairwise fun p q : OuterPieceIndex l ↦
      Disjoint (cantorvalOuterMap l p '' cantorvalSet l)
        (cantorvalOuterMap l q '' cantorvalSet l) :=
  fun _ _ hne ↦ Disjoint.mono
    (image_mono (cantorvalSet_subset_cantorvalHull l))
    (image_mono (cantorvalSet_subset_cantorvalHull l))
    (pairwise_disjoint_image_cantorvalHull l hne)

end AmbientOpenSeparation

end Papers.arxiv_2603_07575
