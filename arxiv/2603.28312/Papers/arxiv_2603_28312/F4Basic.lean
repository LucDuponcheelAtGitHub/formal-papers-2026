module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Shen, Zhiyang Tan, "Coxeter Graphs
   for Super Weyl Groups of Exceptional Classical Lie Superalgebras", arXiv:2603.28312,
   https://arxiv.org/abs/2603.28312v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.SuperWeylGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.GroupTheory.Coxeter.Graph
import Mathlib.Tactic.LinearCombination

/-!
# Weight Space, Root System, and Fundamental Systems of $F(4)$

First part of the formalization of Section 3 of Yuhui Shen and Zhiyang Tan, *Coxeter Graphs for
Super Weyl Groups of Exceptional Classical Lie Superalgebras* (`arXiv:2603.28312v2`), defining
the $F(4)$ weight space, invariant symmetric bilinear form, 36-element root system
$\Phi = \Phi_{\bar{0}} \cup \Phi_{\bar{1}}$, and the 576 fundamental systems partitioned into
6 parametric families.

## Main declarations

- `Papers.arxiv_2603_28312.ε₁F4`, `Papers.arxiv_2603_28312.ε₂F4`,
  `Papers.arxiv_2603_28312.ε₃F4`, `Papers.arxiv_2603_28312.δF4`,
  `Papers.arxiv_2603_28312.bilinFormF4`: weight space `Fin 4 → K` and invariant symmetric
  bilinear form with $(\varepsilon_i, \varepsilon_i) = 1$ and $(\delta, \delta) = -3$.
- `Papers.arxiv_2603_28312.evenRootsF4`, `Papers.arxiv_2603_28312.oddRootsF4`,
  `Papers.arxiv_2603_28312.rootsF4`: the 20 even roots, 16 isotropic odd roots, and 36 roots
  of $F(4)$.
- `Papers.arxiv_2603_28312.stdPiF4`, `Papers.arxiv_2603_28312.extStdPiF4`,
  `Papers.arxiv_2603_28312.fundamentalSystemCase1F4` through
  `Papers.arxiv_2603_28312.fundamentalSystemCase6F4`,
  `Papers.arxiv_2603_28312.fundamentalSystemsF4`: the 576 fundamental systems of $F(4)$ in 6
  parametric families.
- `Papers.arxiv_2603_28312.case4_source_typo_linear_dependent`,
  `Papers.arxiv_2603_28312.case4_source_typo_not_linearIndependent`: witness and rational
  counterexample for the index typo in Case 4 of Section 3.2.
-/

public section

namespace Papers.arxiv_2603_28312

/-! ### Weight space and symmetric bilinear form for $F(4)$ -/

section WeightSpace

variable (K : Type*) [Field K]

/-- First basis vector $\varepsilon_1$ of the $F(4)$ weight space `Fin 4 → K`. -/
@[expose] def ε₁F4 : Fin 4 → K := ![1, 0, 0, 0]

/-- Second basis vector $\varepsilon_2$ of the $F(4)$ weight space `Fin 4 → K`. -/
@[expose] def ε₂F4 : Fin 4 → K := ![0, 1, 0, 0]

/-- Third basis vector $\varepsilon_3$ of the $F(4)$ weight space `Fin 4 → K`. -/
@[expose] def ε₃F4 : Fin 4 → K := ![0, 0, 1, 0]

/-- Fourth basis vector $\delta$ of the $F(4)$ weight space `Fin 4 → K`. -/
@[expose] def δF4 : Fin 4 → K := ![0, 0, 0, 1]

@[simp] theorem ε₁F4_zero : ε₁F4 K 0 = 1 := rfl
@[simp] theorem ε₁F4_one : ε₁F4 K 1 = 0 := rfl
@[simp] theorem ε₁F4_two : ε₁F4 K 2 = 0 := rfl
@[simp] theorem ε₁F4_three : ε₁F4 K 3 = 0 := rfl

@[simp] theorem ε₂F4_zero : ε₂F4 K 0 = 0 := rfl
@[simp] theorem ε₂F4_one : ε₂F4 K 1 = 1 := rfl
@[simp] theorem ε₂F4_two : ε₂F4 K 2 = 0 := rfl
@[simp] theorem ε₂F4_three : ε₂F4 K 3 = 0 := rfl

@[simp] theorem ε₃F4_zero : ε₃F4 K 0 = 0 := rfl
@[simp] theorem ε₃F4_one : ε₃F4 K 1 = 0 := rfl
@[simp] theorem ε₃F4_two : ε₃F4 K 2 = 1 := rfl
@[simp] theorem ε₃F4_three : ε₃F4 K 3 = 0 := rfl

@[simp] theorem δF4_zero : δF4 K 0 = 0 := rfl
@[simp] theorem δF4_one : δF4 K 1 = 0 := rfl
@[simp] theorem δF4_two : δF4 K 2 = 0 := rfl
@[simp] theorem δF4_three : δF4 K 3 = 1 := rfl

/-- Coordinate expansion of any weight vector in the basis $\{\varepsilon_1, \varepsilon_2,
\varepsilon_3, \delta\}$. -/
theorem vecF4_eq (v : Fin 4 → K) :
    v = v 0 • ε₁F4 K + v 1 • ε₂F4 K + v 2 • ε₃F4 K + v 3 • δF4 K := by
  ext i
  fin_cases i <;> simp

/-- The invariant symmetric bilinear form on the $F(4)$ weight space `Fin 4 → K` with
$(\varepsilon_i, \varepsilon_i) = 1$ ($i = 1, 2, 3$) and $(\delta, \delta) = -3$. -/
noncomputable def bilinFormF4 : LinearMap.BilinForm K (Fin 4 → K) :=
  Matrix.toBilin' (Matrix.diagonal ![1, 1, 1, -3])

/-- Explicit coordinate formula for `bilinFormF4`. -/
theorem bilinFormF4_apply (u v : Fin 4 → K) :
    bilinFormF4 K u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - 3 * u 3 * v 3 := by
  have hd2 : (![1, 1, 1, -3] : Fin 4 → K) 2 = 1 := rfl
  have hd3 : (![1, 1, 1, -3] : Fin 4 → K) 3 = -3 := rfl
  simp only [bilinFormF4, Matrix.toBilin'_apply', Matrix.mulVec_diagonal,
    Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    hd2, hd3, dotProduct]
  ring

/-- `bilinFormF4` is symmetric. -/
theorem bilinFormF4_isSymm : (bilinFormF4 K).IsSymm where
  eq u v := by
    simp only [bilinFormF4_apply]
    ring

@[simp]
theorem bilinFormF4_ε₁_ε₁ : bilinFormF4 K (ε₁F4 K) (ε₁F4 K) = 1 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_ε₂_ε₂ : bilinFormF4 K (ε₂F4 K) (ε₂F4 K) = 1 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_ε₃_ε₃ : bilinFormF4 K (ε₃F4 K) (ε₃F4 K) = 1 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_δ_δ : bilinFormF4 K (δF4 K) (δF4 K) = -3 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_ε₁_ε₂ : bilinFormF4 K (ε₁F4 K) (ε₂F4 K) = 0 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_ε₁_ε₃ : bilinFormF4 K (ε₁F4 K) (ε₃F4 K) = 0 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_ε₂_ε₃ : bilinFormF4 K (ε₂F4 K) (ε₃F4 K) = 0 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_δ_ε₁ : bilinFormF4 K (δF4 K) (ε₁F4 K) = 0 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_δ_ε₂ : bilinFormF4 K (δF4 K) (ε₂F4 K) = 0 := by
  simp [bilinFormF4_apply]

@[simp]
theorem bilinFormF4_δ_ε₃ : bilinFormF4 K (δF4 K) (ε₃F4 K) = 0 := by
  simp [bilinFormF4_apply]

end WeightSpace

/-! ### Root system $\Phi = \Phi_{\bar{0}} \cup \Phi_{\bar{1}}$ of $F(4)$ -/

section RootSystem

variable (K : Type*) [Field K]

/-- Indexed family of the three orthogonal unit basis vectors $\varepsilon_1, \varepsilon_2,
\varepsilon_3$. -/
@[expose] def εVecF4 (i : Fin 3) : Fin 4 → K := ![ε₁F4 K, ε₂F4 K, ε₃F4 K] i

@[simp] theorem εVecF4_zero : εVecF4 K 0 = ε₁F4 K := rfl
@[simp] theorem εVecF4_one : εVecF4 K 1 = ε₂F4 K := rfl
@[simp] theorem εVecF4_two : εVecF4 K 2 = ε₃F4 K := rfl

/-- Odd root $\frac{1}{2}(t_1\varepsilon_1 + t_2\varepsilon_2 + t_3\varepsilon_3 + s\delta)$
determined by signs $s, t_1, t_2, t_3 \in \{1, -1\}$. -/
@[expose] def oddRootOfSigns (s t₁ t₂ t₃ : K) : Fin 4 → K :=
  ((1 / 2 : K)) • (t₁ • ε₁F4 K + t₂ • ε₂F4 K + t₃ • ε₃F4 K + s • δF4 K)

theorem oddRootOfSigns_def (s t₁ t₂ t₃ : K) :
    oddRootOfSigns K s t₁ t₂ t₃ =
      ((1 / 2 : K)) • (t₁ • ε₁F4 K + t₂ • ε₂F4 K + t₃ • ε₃F4 K + s • δF4 K) := rfl

@[simp] theorem oddRootOfSigns_zero (s t₁ t₂ t₃ : K) :
    oddRootOfSigns K s t₁ t₂ t₃ 0 = (1 / 2 : K) * t₁ := by
  simp [oddRootOfSigns]

@[simp] theorem oddRootOfSigns_one (s t₁ t₂ t₃ : K) :
    oddRootOfSigns K s t₁ t₂ t₃ 1 = (1 / 2 : K) * t₂ := by
  simp [oddRootOfSigns]

@[simp] theorem oddRootOfSigns_two (s t₁ t₂ t₃ : K) :
    oddRootOfSigns K s t₁ t₂ t₃ 2 = (1 / 2 : K) * t₃ := by
  simp [oddRootOfSigns]

@[simp] theorem oddRootOfSigns_three (s t₁ t₂ t₃ : K) :
    oddRootOfSigns K s t₁ t₂ t₃ 3 = (1 / 2 : K) * s := by
  simp [oddRootOfSigns]

section FinsetRoots

variable [DecidableEq K]

/-- The two-element sign set $\{1, -1\} \subset K$. -/
def signSetF4 : Finset K := {1, -1}

theorem mem_signSetF4 {x : K} : x ∈ signSetF4 K ↔ x = 1 ∨ x = -1 := by
  simp [signSetF4]

/-- The 12 long even roots $\{\pm\varepsilon_i \pm \varepsilon_j \mid i \ne j\}$ of $F(4)$. -/
def longEvenRootsF4 : Finset (Fin 4 → K) :=
  ((Finset.univ.offDiag ×ˢ signSetF4 K ×ˢ signSetF4 K).image fun p ↦
    p.2.1 • εVecF4 K p.1.1 + p.2.2 • εVecF4 K p.1.2)

/-- The 6 short $\varepsilon$-roots $\{\pm\varepsilon_i \mid i = 1, 2, 3\}$ of $F(4)$. -/
def shortEpsRootsF4 : Finset (Fin 4 → K) :=
  ((Finset.univ ×ˢ signSetF4 K).image fun p ↦ p.2 • εVecF4 K p.1)

/-- The 2 $\delta$-roots $\{\pm\delta\}$ of $F(4)$. -/
def deltaRootsF4 : Finset (Fin 4 → K) := {δF4 K, -δF4 K}

/-- The 20 even roots $\Phi_{\bar{0}} = \{\pm\varepsilon_i \pm \varepsilon_j, \pm\varepsilon_i,
\pm\delta\}$ of $F(4)$. -/
def evenRootsF4 : Finset (Fin 4 → K) :=
  longEvenRootsF4 K ∪ shortEpsRootsF4 K ∪ deltaRootsF4 K

/-- The 16 isotropic odd roots $\Phi_{\bar{1}} = \{\frac{1}{2}(\pm\varepsilon_1 \pm \varepsilon_2
\pm \varepsilon_3 \pm \delta)\}$ of $F(4)$. -/
def oddRootsF4 : Finset (Fin 4 → K) :=
  ((signSetF4 K ×ˢ signSetF4 K ×ˢ signSetF4 K ×ˢ signSetF4 K).image fun p ↦
    oddRootOfSigns K p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- The full root system $\Phi = \Phi_{\bar{0}} \cup \Phi_{\bar{1}}$ of $F(4)$ (36 roots). -/
def rootsF4 : Finset (Fin 4 → K) :=
  evenRootsF4 K ∪ oddRootsF4 K

/-- Every odd root in $\Phi_{\bar{1}}$ is isotropic with respect to `bilinFormF4`. -/
theorem oddRootsF4_isotropic {β : Fin 4 → K} (hβ : β ∈ oddRootsF4 K) :
    bilinFormF4 K β β = 0 := by
  simp only [oddRootsF4, Finset.mem_image, Finset.mem_product, mem_signSetF4] at hβ
  rcases hβ with ⟨⟨s, t₁, t₂, t₃⟩, ⟨hs, ht₁, ht₂, ht₃⟩, rfl⟩
  simp only [bilinFormF4_apply, oddRootOfSigns_zero, oddRootOfSigns_one,
    oddRootOfSigns_two, oddRootOfSigns_three]
  rcases hs with rfl | rfl <;> rcases ht₁ with rfl | rfl <;>
    rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl <;> ring

private lemma longEvenRootsF4_bilin_self {α : Fin 4 → K} (hα : α ∈ longEvenRootsF4 K) :
    bilinFormF4 K α α = 2 := by
  simp only [longEvenRootsF4, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag,
    Finset.mem_univ, true_and, mem_signSetF4] at hα
  rcases hα with ⟨⟨⟨i, j⟩, s₁, s₂⟩, ⟨hij, hs₁, hs₂⟩, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      simp [bilinFormF4_apply] <;> norm_num

private lemma shortEpsRootsF4_bilin_self {α : Fin 4 → K} (hα : α ∈ shortEpsRootsF4 K) :
    bilinFormF4 K α α = 1 := by
  simp only [shortEpsRootsF4, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, mem_signSetF4] at hα
  rcases hα with ⟨⟨i, s⟩, hs, rfl⟩
  fin_cases i <;> rcases hs with rfl | rfl <;> simp [bilinFormF4_apply]

private lemma deltaRootsF4_bilin_self {α : Fin 4 → K} (hα : α ∈ deltaRootsF4 K) :
    bilinFormF4 K α α = -3 := by
  simp only [deltaRootsF4, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl <;> simp [bilinFormF4_apply]

variable [CharZero K]

theorem signSetF4_card : (signSetF4 K).card = 2 :=
  Finset.card_pair (by norm_num)

/-- Every even root in $\Phi_{\bar{0}}$ is non-isotropic with respect to `bilinFormF4`. -/
theorem evenRootsF4_nonisotropic {α : Fin 4 → K} (hα : α ∈ evenRootsF4 K) :
    bilinFormF4 K α α ≠ 0 := by
  simp only [evenRootsF4, Finset.mem_union] at hα
  rcases hα with (hlong | hshort) | hdelta
  · rw [longEvenRootsF4_bilin_self K hlong]; norm_num
  · rw [shortEpsRootsF4_bilin_self K hshort]; norm_num
  · rw [deltaRootsF4_bilin_self K hdelta]; norm_num

/-- Even and odd root sets of $F(4)$ are disjoint. -/
theorem disjoint_evenRootsF4_oddRootsF4 : Disjoint (evenRootsF4 K) (oddRootsF4 K) := by
  refine Finset.disjoint_left.mpr fun α heven hodd ↦ ?_
  exact evenRootsF4_nonisotropic K heven (oddRootsF4_isotropic K hodd)

/-- The odd root system $\Phi_{\bar{1}}$ of $F(4)$ has cardinality 16. -/
theorem oddRootsF4_card : (oddRootsF4 K).card = 16 := by
  have hinj : Set.InjOn
      (fun p : K × K × K × K ↦ oddRootOfSigns K p.1 p.2.1 p.2.2.1 p.2.2.2)
      (signSetF4 K ×ˢ signSetF4 K ×ˢ signSetF4 K ×ˢ signSetF4 K :
        Finset (K × K × K × K)) := by
    intro ⟨s, t₁, t₂, t₃⟩ _ ⟨s', t'₁, t'₂, t'₃⟩ _ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h3 := congrFun heq 3
    simp only [oddRootOfSigns_zero, oddRootOfSigns_one, oddRootOfSigns_two,
      oddRootOfSigns_three] at h0 h1 h2 h3
    have hs : s = s' := by linear_combination 2 * h3
    have ht₁ : t₁ = t'₁ := by linear_combination 2 * h0
    have ht₂ : t₂ = t'₂ := by linear_combination 2 * h1
    have ht₃ : t₃ = t'₃ := by linear_combination 2 * h2
    simp [hs, ht₁, ht₂, ht₃]
  rw [oddRootsF4, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_product, Finset.card_product, signSetF4_card]

private lemma longEvenRootsF4_card : (longEvenRootsF4 K).card = 12 := by
  let S : Finset ((Fin 3 × Fin 3) × K × K) :=
    ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) ×ˢ signSetF4 K ×ˢ signSetF4 K)
  have heq : longEvenRootsF4 K = S.image fun p ↦
      p.2.1 • εVecF4 K p.1.1 + p.2.2 • εVecF4 K p.1.2 := by
    ext v
    simp only [longEvenRootsF4, S, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_signSetF4]
    refine ⟨?_, fun ⟨⟨⟨i, j⟩, s₁, s₂⟩, ⟨hlt, hs₁, hs₂⟩, hv⟩ ↦
      ⟨⟨⟨i, j⟩, s₁, s₂⟩, ⟨ne_of_lt hlt, hs₁, hs₂⟩, hv⟩⟩
    rintro ⟨⟨⟨i, j⟩, s₁, s₂⟩, ⟨hij, hs₁, hs₂⟩, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨⟨⟨i, j⟩, s₁, s₂⟩, ⟨hlt, hs₁, hs₂⟩, rfl⟩
    · exact (hij rfl).elim
    · exact ⟨⟨⟨j, i⟩, s₂, s₁⟩, ⟨hgt, hs₂, hs₁⟩, add_comm _ _⟩
  have hinj : Set.InjOn
      (fun p : (Fin 3 × Fin 3) × K × K ↦ p.2.1 • εVecF4 K p.1.1 + p.2.2 • εVecF4 K p.1.2) S := by
    intro ⟨⟨i, j⟩, s₁, s₂⟩ hp1 ⟨⟨i', j'⟩, s'₁, s'₂⟩ hp2 h
    rw [Finset.mem_coe] at hp1 hp2
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_signSetF4] at hp1 hp2
    rcases hp1 with ⟨hij, hs₁, hs₂⟩; rcases hp2 with ⟨hij', hs'₁, hs'₂⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      (first | exact absurd hij (by decide) | clear hij) <;>
    fin_cases i' <;> fin_cases j' <;> dsimp at hij' ⊢ <;>
      (first | exact absurd hij' (by decide) | clear hij') <;>
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      rcases hs'₁ with rfl | rfl <;> rcases hs'₂ with rfl | rfl <;>
      first
      | rfl
      | {
        exfalso
        dsimp at h
        have hc0 := congrFun h 0
        have hc1 := congrFun h 1
        have hc2 := congrFun h 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ε₁F4, ε₂F4, ε₃F4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc0 hc1 hc2
        have hall := And.intro hc0 (And.intro hc1 hc2)
        norm_num at hall
      }
  rw [heq, Finset.card_image_of_injOn hinj]
  simp only [S, Finset.card_product, signSetF4_card]
  have hlt_card : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2).card = 3 := by decide
  rw [hlt_card]

private lemma shortEpsRootsF4_card : (shortEpsRootsF4 K).card = 6 := by
  have hinj : Set.InjOn (fun p : Fin 3 × K ↦ p.2 • εVecF4 K p.1)
      (Finset.univ ×ˢ signSetF4 K) := by
    intro ⟨i, s⟩ hp1 ⟨i', s'⟩ hp2 h
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and] at hp1 hp2
    have hs1 := (mem_signSetF4 K).mp hp1
    have hs2 := (mem_signSetF4 K).mp hp2
    fin_cases i <;> fin_cases i' <;> dsimp at h ⊢ <;>
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      first
      | rfl
      | {
        exfalso
        have hc0 := congrFun h 0
        have hc1 := congrFun h 1
        have hc2 := congrFun h 2
        simp only [Pi.smul_apply, smul_eq_mul, ε₁F4, ε₂F4, ε₃F4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc0 hc1 hc2
        have hall := And.intro hc0 (And.intro hc1 hc2)
        norm_num at hall
      }
  rw [shortEpsRootsF4, Finset.card_image_of_injOn (by simpa [Finset.coe_product] using hinj),
    Finset.card_product, Finset.card_univ, Fintype.card_fin, signSetF4_card]

private lemma deltaRootsF4_card : (deltaRootsF4 K).card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have hc3 := congrFun h 3
  simp at hc3
  norm_num at hc3

/-- The even root system $\Phi_{\bar{0}}$ of $F(4)$ has cardinality 20. -/
theorem evenRootsF4_card : (evenRootsF4 K).card = 20 := by
  have hd1 : Disjoint (longEvenRootsF4 K) (shortEpsRootsF4 K) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    have hb1 := longEvenRootsF4_bilin_self K h1
    have hb2 := shortEpsRootsF4_bilin_self K h2
    rw [hb1] at hb2
    norm_num at hb2
  have hd2 : Disjoint (longEvenRootsF4 K ∪ shortEpsRootsF4 K) (deltaRootsF4 K) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    have hb2 := deltaRootsF4_bilin_self K h2
    rcases Finset.mem_union.mp h1 with hlong | hshort
    · rw [longEvenRootsF4_bilin_self K hlong] at hb2; norm_num at hb2
    · rw [shortEpsRootsF4_bilin_self K hshort] at hb2; norm_num at hb2
  rw [evenRootsF4, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    longEvenRootsF4_card, shortEpsRootsF4_card, deltaRootsF4_card]

/-- The full root system $\Phi = \Phi_{\bar{0}} \cup \Phi_{\bar{1}}$ of $F(4)$ has cardinality
36. -/
theorem rootsF4_card : (rootsF4 K).card = 36 := by
  rw [rootsF4, Finset.card_union_of_disjoint (disjoint_evenRootsF4_oddRootsF4 K),
    evenRootsF4_card, oddRootsF4_card]

end FinsetRoots

end RootSystem

/-! ### Standard fundamental system and the 576 fundamental systems in 6 families -/

section FundamentalSystems

variable (K : Type*) [Field K]

/-- The isotropic odd simple root $\gamma = \frac{1}{2}(\delta + \varepsilon_1 + \varepsilon_2 +
\varepsilon_3)$ in the standard fundamental system of $F(4)$. -/
@[expose] def γF4 : Fin 4 → K := oddRootOfSigns K 1 1 1 1

theorem γF4_def : γF4 K = oddRootOfSigns K 1 1 1 1 := rfl

theorem γF4_eq :
    γF4 K = ((1 / 2 : K)) • (δF4 K + ε₁F4 K + ε₂F4 K + ε₃F4 K) := by
  ext i
  fin_cases i <;> simp [γF4, oddRootOfSigns]

@[simp] theorem γF4_zero : γF4 K 0 = 1 / 2 := by simp [γF4]
@[simp] theorem γF4_one : γF4 K 1 = 1 / 2 := by simp [γF4]
@[simp] theorem γF4_two : γF4 K 2 = 1 / 2 := by simp [γF4]
@[simp] theorem γF4_three : γF4 K 3 = 1 / 2 := by simp [γF4]

@[simp]
theorem bilinFormF4_γ_γ : bilinFormF4 K (γF4 K) (γF4 K) = 0 := by
  simp [bilinFormF4_apply]
  ring

/-- The 5 reflection roots indexing the vertices $r_1, r_2, r_3, r_4, r_5$ of the $F(4)$ Coxeter
graph in Theorem 3.1:
`0 ↦ ε₁ - ε₂`, `1 ↦ ε₃ - ε₁`, `2 ↦ ε₃`, `3 ↦ γ`, `4 ↦ -δ`. -/
@[expose] def extStdPiF4 : Fin 5 → (Fin 4 → K) :=
  ![ε₁F4 K - ε₂F4 K, ε₃F4 K - ε₁F4 K, ε₃F4 K, γF4 K, -δF4 K]

@[simp] theorem extStdPiF4_zero : extStdPiF4 K 0 = ε₁F4 K - ε₂F4 K := rfl
@[simp] theorem extStdPiF4_one : extStdPiF4 K 1 = ε₃F4 K - ε₁F4 K := rfl
@[simp] theorem extStdPiF4_two : extStdPiF4 K 2 = ε₃F4 K := rfl
@[simp] theorem extStdPiF4_three : extStdPiF4 K 3 = γF4 K := rfl
@[simp] theorem extStdPiF4_four : extStdPiF4 K 4 = -δF4 K := rfl

/-- Signed permuted basis vector $t_{\sigma(r)} \varepsilon_{\sigma(r)}$ for $r \in \{0, 1, 2\}$. -/
@[expose] def signedEpsF4 (t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) (r : Fin 3) : Fin 4 → K :=
  ![t₁, t₂, t₃] (σ r) • εVecF4 K (σ r)

theorem signedEpsF4_def (t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) (r : Fin 3) :
    signedEpsF4 K t₁ t₂ t₃ σ r = ![t₁, t₂, t₃] (σ r) • εVecF4 K (σ r) := rfl

/-- Witness that the literal expression printed for Case 4 in line 550 of `Exceptional.tex`
(with $t_i\varepsilon_i - t_j\varepsilon_j$) has the third root equal to the sum of the first
two roots and hence is linearly dependent. -/
theorem case4_source_typo_linear_dependent [CharZero K] (d e₁ e₂ e₃ : Fin 4 → K) :
    ((1 / 2 : K)) • (d + e₁ - e₂ - e₃) + ((1 / 2 : K)) • (-d + e₁ - e₂ + e₃) = e₁ - e₂ := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  norm_num
  ring

/-- Concrete counterexample over `ℚ` showing that the literal Case 4 quadruple printed at
line 550 of `Exceptional.tex` is not linearly independent. -/
theorem case4_source_typo_not_linearIndependent :
    ¬ LinearIndependent ℚ
      ![((1 / 2 : ℚ)) • (δF4 ℚ + ε₁F4 ℚ - ε₂F4 ℚ - ε₃F4 ℚ),
        ((1 / 2 : ℚ)) • (-δF4 ℚ + ε₁F4 ℚ - ε₂F4 ℚ + ε₃F4 ℚ),
        ε₁F4 ℚ - ε₂F4 ℚ,
        ((1 / 2 : ℚ)) • (δF4 ℚ - ε₁F4 ℚ + ε₂F4 ℚ + ε₃F4 ℚ)] := by
  rw [Fintype.linearIndependent_iff]
  intro h
  have h0 := h ![1, 1, -1, 0] (by
    ext j
    fin_cases j <;> norm_num [Fin.sum_univ_four, δF4, ε₁F4, ε₂F4, ε₃F4])
  have h2 : (![1, 1, -1, 0] : Fin 4 → ℚ) 2 = 0 := h0 2
  norm_num at h2

section FinsetFundamentalSystems

variable [DecidableEq K]

/-- The standard fundamental system $\Pi = \{\frac{1}{2}(\delta + \varepsilon_1 + \varepsilon_2 +
\varepsilon_3), -\varepsilon_3, \varepsilon_3 - \varepsilon_1, \varepsilon_1 - \varepsilon_2\}$
of $F(4)$. -/
def stdPiF4 : Finset (Fin 4 → K) :=
  {γF4 K, -ε₃F4 K, ε₃F4 K - ε₁F4 K, ε₁F4 K - ε₂F4 K}

/-- The extended standard fundamental system $\widetilde{\Pi} = \{-\delta\} \cup \Pi$ of
$F(4)$. -/
def extStdPiFinsetF4 : Finset (Fin 4 → K) :=
  insert (-δF4 K) (stdPiF4 K)

/-- Parametric fundamental system template in terms of $d = s\delta$ and signed permuted
$\varepsilon$-basis vectors $(e_1, e_2, e_3)$.

In Case 4 (`c = 3`), the unique even root is $e_2 - e_3 = t_j\varepsilon_j - t_k\varepsilon_k$
(correcting the index typo $t_i\varepsilon_i - t_j\varepsilon_j$ at line 550 of
`Exceptional.tex`). -/
@[expose] def caseSetF4 (c : Fin 6) (d e₁ e₂ e₃ : Fin 4 → K) : Finset (Fin 4 → K) :=
  match c with
  | 0 => {((1 / 2 : K)) • (d + e₁ + e₂ + e₃), -e₁, e₁ - e₂, e₂ - e₃}
  | 1 => {((1 / 2 : K)) • (d - e₁ - e₂ + e₃), ((1 / 2 : K)) • (-d + e₁ + e₂ + e₃),
          e₁ - e₂, e₂ - e₃}
  | 2 => {((1 / 2 : K)) • (d - e₁ + e₂ - e₃), ((1 / 2 : K)) • (-d + e₁ + e₂ - e₃),
          e₁ - e₂, e₃}
  | 3 => {((1 / 2 : K)) • (d + e₁ - e₂ - e₃), ((1 / 2 : K)) • (-d + e₁ - e₂ + e₃),
          e₂ - e₃, ((1 / 2 : K)) • (d - e₁ + e₂ + e₃)}
  | 4 => {((1 / 2 : K)) • (-d + e₁ - e₂ - e₃), d, e₂ - e₃, e₃}
  | 5 => {((1 / 2 : K)) • (-d - e₁ + e₂ + e₃), d, e₁ - e₂, e₂ - e₃}

@[simp] theorem caseSetF4_zero (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 0 d e₁ e₂ e₃ = {((1 / 2 : K)) • (d + e₁ + e₂ + e₃), -e₁, e₁ - e₂, e₂ - e₃} := rfl

@[simp] theorem caseSetF4_one (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 1 d e₁ e₂ e₃ = {((1 / 2 : K)) • (d - e₁ - e₂ + e₃),
      ((1 / 2 : K)) • (-d + e₁ + e₂ + e₃), e₁ - e₂, e₂ - e₃} := rfl

@[simp] theorem caseSetF4_two (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 2 d e₁ e₂ e₃ = {((1 / 2 : K)) • (d - e₁ + e₂ - e₃),
      ((1 / 2 : K)) • (-d + e₁ + e₂ - e₃), e₁ - e₂, e₃} := rfl

@[simp] theorem caseSetF4_three (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 3 d e₁ e₂ e₃ = {((1 / 2 : K)) • (d + e₁ - e₂ - e₃),
      ((1 / 2 : K)) • (-d + e₁ - e₂ + e₃), e₂ - e₃, ((1 / 2 : K)) • (d - e₁ + e₂ + e₃)} := rfl

@[simp] theorem caseSetF4_four (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 4 d e₁ e₂ e₃ = {((1 / 2 : K)) • (-d + e₁ - e₂ - e₃), d, e₂ - e₃, e₃} := rfl

@[simp] theorem caseSetF4_five (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K 5 d e₁ e₂ e₃ = {((1 / 2 : K)) • (-d - e₁ + e₂ + e₃), d, e₁ - e₂, e₂ - e₃} := rfl

/-- First family of fundamental systems of $F(4)$ (96 systems). -/
def fundamentalSystemCase1F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 0 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Second family of fundamental systems of $F(4)$ (96 systems). -/
def fundamentalSystemCase2F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 1 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Third family of fundamental systems of $F(4)$ (96 systems). -/
def fundamentalSystemCase3F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 2 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Fourth family of fundamental systems of $F(4)$ (96 systems, with corrected even root
$t_j\varepsilon_j - t_k\varepsilon_k$). -/
def fundamentalSystemCase4F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 3 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Fifth family of fundamental systems of $F(4)$ (96 systems). -/
def fundamentalSystemCase5F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 4 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Sixth family of fundamental systems of $F(4)$ (96 systems). -/
def fundamentalSystemCase6F4 (s t₁ t₂ t₃ : K) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 4 → K) :=
  caseSetF4 K 5 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Parameter type indexing the $6 \times 2^4 \times 3! = 576$ fundamental systems of $F(4)$. -/
abbrev FundSysParamF4 := Fin 6 × (Bool × Bool × Bool × Bool × Equiv.Perm (Fin 3))

/-- Sign scalar $\pm 1 \in K$ corresponding to a Boolean parameter. -/
@[expose] def boolSignF4 (b : Bool) : K := if b then 1 else -1

omit [DecidableEq K] in
@[simp] theorem boolSignF4_true : boolSignF4 K true = 1 := rfl

omit [DecidableEq K] in
@[simp] theorem boolSignF4_false : boolSignF4 K false = -1 := rfl

/-- Every sign scalar `boolSignF4 K b` lies in `signSetF4 K`. -/
theorem boolSignF4_mem (b : Bool) : boolSignF4 K b ∈ signSetF4 K := by
  cases b <;> simp [boolSignF4, signSetF4]

/-- Map from the 576-element parameter space to fundamental systems of $F(4)$. -/
@[expose] def paramToFundSysF4 (p : FundSysParamF4) : Finset (Fin 4 → K) :=
  let s := boolSignF4 K p.2.1
  let t₁ := boolSignF4 K p.2.2.1
  let t₂ := boolSignF4 K p.2.2.2.1
  let t₃ := boolSignF4 K p.2.2.2.2.1
  let σ := p.2.2.2.2.2
  caseSetF4 K p.1 (s • δF4 K) (signedEpsF4 K t₁ t₂ t₃ σ 0)
    (signedEpsF4 K t₁ t₂ t₃ σ 1) (signedEpsF4 K t₁ t₂ t₃ σ 2)

/-- Explicit evaluation of `paramToFundSysF4` on a parameter tuple. -/
@[simp] theorem paramToFundSysF4_apply (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool)
    (τ : Equiv.Perm (Fin 3)) :
    paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ =
      caseSetF4 K c (boolSignF4 K u₀ • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) := rfl

/-- The finite set of all 576 fundamental systems of $F(4)$ across the 6 parametric families. -/
@[expose] def fundamentalSystemsF4 : Finset (Finset (Fin 4 → K)) :=
  Finset.univ.image (paramToFundSysF4 K)

/-- Every parameterized fundamental system `paramToFundSysF4 K p` belongs to
`fundamentalSystemsF4 K`. -/
theorem paramToFundSysF4_mem_fundamentalSystemsF4 (p : FundSysParamF4) :
    paramToFundSysF4 K p ∈ fundamentalSystemsF4 K :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

/-- Characterization of membership in `fundamentalSystemsF4 K`. -/
theorem mem_fundamentalSystemsF4 {F : Finset (Fin 4 → K)} :
    F ∈ fundamentalSystemsF4 K ↔ ∃ p : FundSysParamF4, paramToFundSysF4 K p = F := by
  simp [fundamentalSystemsF4]

/-- The standard fundamental system $\Pi$ belongs to `fundamentalSystemsF4` (Case 1 with
$s = t_1 = t_2 = t_3 = 1$ and permutation $(1, 2, 3) \mapsto (3, 1, 2)$). -/
theorem stdPiF4_mem_fundamentalSystemsF4 : stdPiF4 K ∈ fundamentalSystemsF4 K := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  refine Finset.mem_image.mpr ⟨⟨0, true, true, true, true, σ⟩, Finset.mem_univ _, ?_⟩
  have he1 : signedEpsF4 K (boolSignF4 K true) (boolSignF4 K true) (boolSignF4 K true) σ 0 =
      ε₃F4 K := by simp [signedEpsF4, boolSignF4, σ]
  have he2 : signedEpsF4 K (boolSignF4 K true) (boolSignF4 K true) (boolSignF4 K true) σ 1 =
      ε₁F4 K := by simp [signedEpsF4, boolSignF4, σ]
  have he3 : signedEpsF4 K (boolSignF4 K true) (boolSignF4 K true) (boolSignF4 K true) σ 2 =
      ε₂F4 K := by simp [signedEpsF4, boolSignF4, σ]
  have hd : boolSignF4 K true • δF4 K = δF4 K := by simp [boolSignF4]
  dsimp only [paramToFundSysF4]
  rw [hd, he1, he2, he3]
  simp only [caseSetF4, stdPiF4]
  have hγ : ((1 / 2 : K)) • (δF4 K + ε₃F4 K + ε₁F4 K + ε₂F4 K) = γF4 K := by
    rw [γF4_eq]; congr 1; abel
  rw [hγ]

/-- Every element of a fundamental system in `fundamentalSystemsF4` is a root in `rootsF4`. -/
theorem fundamentalSystemsF4_subset_roots {F : Finset (Fin 4 → K)}
    (hF : F ∈ fundamentalSystemsF4 K) : F ⊆ rootsF4 K := by
  rcases Finset.mem_image.mp hF with ⟨⟨c, b₀, b₁, b₂, b₃, σ⟩, _, rfl⟩
  have hodd_mem : ∀ u₀ u₁ u₂ u₃ : K, u₀ ∈ signSetF4 K → u₁ ∈ signSetF4 K →
      u₂ ∈ signSetF4 K → u₃ ∈ signSetF4 K →
      ((1 / 2 : K)) • (u₀ • δF4 K + u₁ • ε₁F4 K + u₂ • ε₂F4 K + u₃ • ε₃F4 K) ∈ rootsF4 K := by
    intro u₀ u₁ u₂ u₃ hu₀ hu₁ hu₂ hu₃
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨⟨u₀, u₁, u₂, u₃⟩,
      Finset.mem_product.mpr ⟨hu₀, Finset.mem_product.mpr ⟨hu₁,
        Finset.mem_product.mpr ⟨hu₂, hu₃⟩⟩⟩, ?_⟩
    simp only [oddRootOfSigns]
    congr 1; abel
  have hlong_mem : ∀ (i j : Fin 3) (u₁ u₂ : K), i ≠ j → u₁ ∈ signSetF4 K → u₂ ∈ signSetF4 K →
      u₁ • εVecF4 K i - u₂ • εVecF4 K j ∈ rootsF4 K := by
    intro i j u₁ u₂ hij hu₁ hu₂
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    have hneg : -u₂ ∈ signSetF4 K := by
      simp only [mem_signSetF4] at hu₂ ⊢
      rcases hu₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1)
    refine Finset.mem_image.mpr ⟨⟨⟨i, j⟩, u₁, -u₂⟩,
      Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩,
        Finset.mem_product.mpr ⟨hu₁, hneg⟩⟩, ?_⟩
    simp only [neg_smul, sub_eq_add_neg]
  have hshort_mem : ∀ (i : Fin 3) (u : K), u ∈ signSetF4 K → u • εVecF4 K i ∈ rootsF4 K := by
    intro i u hu
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨⟨i, u⟩, Finset.mem_product.mpr ⟨Finset.mem_univ i, hu⟩, rfl⟩
  have hdelta_mem : ∀ u : K, u ∈ signSetF4 K → u • δF4 K ∈ rootsF4 K := by
    intro u hu
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp only [mem_signSetF4] at hu
    rcases hu with rfl | rfl <;> simp [deltaRootsF4]
  have hneg_sign : ∀ u : K, u ∈ signSetF4 K → -u ∈ signSetF4 K := by
    intro u hu
    simp only [mem_signSetF4] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  let s := boolSignF4 K b₀
  let t₁ := boolSignF4 K b₁
  let t₂ := boolSignF4 K b₂
  let t₃ := boolSignF4 K b₃
  have hs : s ∈ signSetF4 K := boolSignF4_mem K b₀
  have ht₁ : t₁ ∈ signSetF4 K := boolSignF4_mem K b₁
  have ht₂ : t₂ ∈ signSetF4 K := boolSignF4_mem K b₂
  have ht₃ : t₃ ∈ signSetF4 K := boolSignF4_mem K b₃
  have htr_sign : ∀ r : Fin 3, ![t₁, t₂, t₃] (σ r) ∈ signSetF4 K := by
    intro r
    generalize σ r = idx
    fin_cases idx <;> simp [ht₁, ht₂, ht₃]
  have hodd_perm : ∀ (v : Fin 4 → K) (u₀ a₁ a₂ a₃ : K),
      u₀ ∈ signSetF4 K → a₁ ∈ signSetF4 K → a₂ ∈ signSetF4 K → a₃ ∈ signSetF4 K →
      v = ((1 / 2 : K)) • (u₀ • δF4 K + a₁ • signedEpsF4 K t₁ t₂ t₃ σ 0 +
        a₂ • signedEpsF4 K t₁ t₂ t₃ σ 1 + a₃ • signedEpsF4 K t₁ t₂ t₃ σ 2) → v ∈ rootsF4 K := by
    intro v u₀ a₁ a₂ a₃ hu₀ ha₁ ha₂ ha₃ hv
    have hmul_sign : ∀ (a : K) (r : Fin 3), a ∈ signSetF4 K →
        a * ![t₁, t₂, t₃] (σ r) ∈ signSetF4 K := by
      intro a r ha
      have htr := htr_sign r
      simp only [mem_signSetF4] at ha htr ⊢
      rcases ha with rfl | rfl <;> rcases htr with h | h <;> rw [h] <;> simp
    have hsum : a₁ • signedEpsF4 K t₁ t₂ t₃ σ 0 + a₂ • signedEpsF4 K t₁ t₂ t₃ σ 1 +
        a₃ • signedEpsF4 K t₁ t₂ t₃ σ 2 =
        (![a₁, a₂, a₃] (σ.symm 0) * ![t₁, t₂, t₃] 0) • ε₁F4 K +
          (![a₁, a₂, a₃] (σ.symm 1) * ![t₁, t₂, t₃] 1) • ε₂F4 K +
          (![a₁, a₂, a₃] (σ.symm 2) * ![t₁, t₂, t₃] 2) • ε₃F4 K := by
      have h1 : (∑ r : Fin 3, (![a₁, a₂, a₃] r * ![t₁, t₂, t₃] (σ r)) • εVecF4 K (σ r)) =
          ∑ i : Fin 3, (![a₁, a₂, a₃] (σ.symm i) * ![t₁, t₂, t₃] i) • εVecF4 K i := by
        refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
        simp
      simpa [signedEpsF4, smul_smul, Fin.sum_univ_three] using h1
    have hsym_mem : ∀ i : Fin 3, ![a₁, a₂, a₃] (σ.symm i) * ![t₁, t₂, t₃] i ∈ signSetF4 K := by
      intro i
      have h := hmul_sign (![a₁, a₂, a₃] (σ.symm i)) (σ.symm i) (by
        generalize σ.symm i = r; fin_cases r <;> simp [ha₁, ha₂, ha₃])
      simpa using h
    rw [hv]
    have hgoal : ((1 / 2 : K)) • (u₀ • δF4 K + a₁ • signedEpsF4 K t₁ t₂ t₃ σ 0 +
        a₂ • signedEpsF4 K t₁ t₂ t₃ σ 1 + a₃ • signedEpsF4 K t₁ t₂ t₃ σ 2) =
        ((1 / 2 : K)) • (u₀ • δF4 K +
          (![a₁, a₂, a₃] (σ.symm 0) * ![t₁, t₂, t₃] 0) • ε₁F4 K +
          (![a₁, a₂, a₃] (σ.symm 1) * ![t₁, t₂, t₃] 1) • ε₂F4 K +
          (![a₁, a₂, a₃] (σ.symm 2) * ![t₁, t₂, t₃] 2) • ε₃F4 K) := by
      calc _ = ((1 / 2 : K)) • (u₀ • δF4 K + (a₁ • signedEpsF4 K t₁ t₂ t₃ σ 0 +
            a₂ • signedEpsF4 K t₁ t₂ t₃ σ 1 + a₃ • signedEpsF4 K t₁ t₂ t₃ σ 2)) := by
            congr 1; abel
        _ = _ := by rw [hsum]; congr 1; abel
    rw [hgoal]
    exact hodd_mem u₀ _ _ _ hu₀ (hsym_mem 0) (hsym_mem 1) (hsym_mem 2)
  have h1 : (1 : K) ∈ signSetF4 K := by simp [signSetF4]
  have hm1 : (-1 : K) ∈ signSetF4 K := by simp [signSetF4]
  fin_cases c <;>
    simp only [paramToFundSysF4, caseSetF4, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  · refine ⟨hodd_perm _ s 1 1 1 hs h1 h1 h1 (by dsimp only [s, t₁, t₂, t₃]; simp), ?_, ?_, ?_⟩
    · simpa [signedEpsF4, neg_smul] using hshort_mem (σ 0) (-![t₁, t₂, t₃] (σ 0))
        (hneg_sign _ (htr_sign 0))
    · exact hlong_mem (σ 0) (σ 1) _ _ (σ.injective.ne (by decide)) (htr_sign 0) (htr_sign 1)
    · exact hlong_mem (σ 1) (σ 2) _ _ (σ.injective.ne (by decide)) (htr_sign 1) (htr_sign 2)
  · refine ⟨hodd_perm _ s (-1) (-1) 1 hs hm1 hm1 h1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hodd_perm _ (-s) 1 1 1 (hneg_sign s hs) h1 h1 h1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp),
      hlong_mem (σ 0) (σ 1) _ _ (σ.injective.ne (by decide)) (htr_sign 0) (htr_sign 1),
      hlong_mem (σ 1) (σ 2) _ _ (σ.injective.ne (by decide)) (htr_sign 1) (htr_sign 2)⟩
  · refine ⟨hodd_perm _ s (-1) 1 (-1) hs hm1 h1 hm1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hodd_perm _ (-s) 1 1 (-1) (hneg_sign s hs) h1 h1 hm1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hlong_mem (σ 0) (σ 1) _ _ (σ.injective.ne (by decide)) (htr_sign 0) (htr_sign 1),
      hshort_mem (σ 2) _ (htr_sign 2)⟩
  · refine ⟨hodd_perm _ s 1 (-1) (-1) hs h1 hm1 hm1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hodd_perm _ (-s) 1 (-1) 1 (hneg_sign s hs) h1 hm1 h1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hlong_mem (σ 1) (σ 2) _ _ (σ.injective.ne (by decide)) (htr_sign 1) (htr_sign 2),
      hodd_perm _ s (-1) 1 1 hs hm1 h1 h1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg])⟩
  · refine ⟨hodd_perm _ (-s) 1 (-1) (-1) (hneg_sign s hs) h1 hm1 hm1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hdelta_mem s hs,
      hlong_mem (σ 1) (σ 2) _ _ (σ.injective.ne (by decide)) (htr_sign 1) (htr_sign 2),
      hshort_mem (σ 2) _ (htr_sign 2)⟩
  · refine ⟨hodd_perm _ (-s) (-1) 1 1 (hneg_sign s hs) hm1 h1 h1
        (by dsimp only [s, t₁, t₂, t₃]; ext i; fin_cases i <;> simp [sub_eq_add_neg]),
      hdelta_mem s hs,
      hlong_mem (σ 0) (σ 1) _ _ (σ.injective.ne (by decide)) (htr_sign 0) (htr_sign 1),
      hlong_mem (σ 1) (σ 2) _ _ (σ.injective.ne (by decide)) (htr_sign 1) (htr_sign 2)⟩

end FinsetFundamentalSystems

private lemma signedEpsF4_inj [CharZero K] {b₁ b₂ b₃ b'₁ b'₂ b'₃ : Bool} {σ σ' : Equiv.Perm (Fin 3)}
    (h0 : signedEpsF4 K (boolSignF4 K b₁) (boolSignF4 K b₂) (boolSignF4 K b₃) σ 0 =
      signedEpsF4 K (boolSignF4 K b'₁) (boolSignF4 K b'₂) (boolSignF4 K b'₃) σ' 0)
    (h1 : signedEpsF4 K (boolSignF4 K b₁) (boolSignF4 K b₂) (boolSignF4 K b₃) σ 1 =
      signedEpsF4 K (boolSignF4 K b'₁) (boolSignF4 K b'₂) (boolSignF4 K b'₃) σ' 1)
    (h2 : signedEpsF4 K (boolSignF4 K b₁) (boolSignF4 K b₂) (boolSignF4 K b₃) σ 2 =
      signedEpsF4 K (boolSignF4 K b'₁) (boolSignF4 K b'₂) (boolSignF4 K b'₃) σ' 2) :
    b₁ = b'₁ ∧ b₂ = b'₂ ∧ b₃ = b'₃ ∧ σ = σ' := by
  have hcoord : ∀ (r : Fin 3) (hr : signedEpsF4 K (boolSignF4 K b₁) (boolSignF4 K b₂)
      (boolSignF4 K b₃) σ r = signedEpsF4 K (boolSignF4 K b'₁) (boolSignF4 K b'₂)
      (boolSignF4 K b'₃) σ' r),
      σ r = σ' r ∧ ![boolSignF4 K b₁, boolSignF4 K b₂, boolSignF4 K b₃] (σ r) =
      ![boolSignF4 K b'₁, boolSignF4 K b'₂, boolSignF4 K b'₃] (σ' r) := by
    intro r hr
    have h0' := congrFun hr 0
    have h1' := congrFun hr 1
    have h2' := congrFun hr 2
    simp only [signedEpsF4, Pi.smul_apply, smul_eq_mul] at h0' h1' h2'
    have hs1 : ∀ b : Bool, boolSignF4 K b ≠ 0 := by intro b; cases b <;> simp [boolSignF4]
    generalize σ r = idx, σ' r = idx' at h0' h1' h2'
    fin_cases idx <;> fin_cases idx' <;>
      norm_num [εVecF4, ε₁F4, ε₂F4, ε₃F4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0' h1' h2'
    all_goals first
      | exact ⟨rfl, h0'⟩
      | exact ⟨rfl, h1'⟩
      | exact ⟨rfl, h2'⟩
      | exact (hs1 _ h0').elim
      | exact (hs1 _ h1').elim
      | exact (hs1 _ h2').elim
  obtain ⟨hσ0, ht0⟩ := hcoord 0 h0
  obtain ⟨hσ1, ht1⟩ := hcoord 1 h1
  obtain ⟨hσ2, ht2⟩ := hcoord 2 h2
  have hσ : σ = σ' := by
    ext r
    fin_cases r
    · exact congrArg Fin.val hσ0
    · exact congrArg Fin.val hσ1
    · exact congrArg Fin.val hσ2
  subst hσ
  have hinj_b : ∀ x y : Bool, boolSignF4 K x = boolSignF4 K y → x = y := by
    intro x y hxy; cases x <;> cases y <;> simp [boolSignF4] at hxy ⊢ <;> norm_num at hxy
  have hb_at : ∀ i : Fin 3, ![b₁, b₂, b₃] i = ![b'₁, b'₂, b'₃] i := by
    intro i; obtain ⟨r, rfl⟩ := σ.surjective i
    have htr : ![boolSignF4 K b₁, boolSignF4 K b₂, boolSignF4 K b₃] (σ r) =
        ![boolSignF4 K b'₁, boolSignF4 K b'₂, boolSignF4 K b'₃] (σ r) := by
      fin_cases r
      · exact ht0
      · exact ht1
      · exact ht2
    generalize σ r = j at htr ⊢
    fin_cases j <;>
      norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at htr ⊢ <;>
      exact hinj_b _ _ htr
  exact ⟨hb_at 0, hb_at 1, hb_at 2, rfl⟩

/-- Linear combination $a_0 d + a_1 e_1 + a_2 e_2 + a_3 e_3$ in the $F(4)$ weight space. -/
@[expose] def linCombF4 (d e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ : K) : Fin 4 → K :=
  a₀ • d + a₁ • e₁ + a₂ • e₂ + a₃ • e₃

theorem linCombF4_def (d e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ : K) :
    linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ = a₀ • d + a₁ • e₁ + a₂ • e₂ + a₃ • e₃ := rfl

/-- Negation of `linCombF4` negates all four scalar coefficients. -/
theorem linCombF4_neg (d e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ : K) :
    -linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ = linCombF4 K d e₁ e₂ e₃ (-a₀) (-a₁) (-a₂) (-a₃) := by
  ext i; simp [linCombF4]; ring

/-- Addition of two `linCombF4` vectors adds their coefficients componentwise. -/
theorem linCombF4_add (d e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K) :
    linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ + linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃ =
      linCombF4 K d e₁ e₂ e₃ (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  ext i; simp [linCombF4]; ring

/-- Subtraction of two `linCombF4` vectors subtracts their coefficients componentwise. -/
theorem linCombF4_sub (d e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K) :
    linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ - linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃ =
      linCombF4 K d e₁ e₂ e₃ (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := by
  ext i; simp [linCombF4]; ring

/-- Scalar multiplication on `linCombF4` scales all four coefficients. -/
theorem linCombF4_smul (d e₁ e₂ e₃ : Fin 4 → K) (c a₀ a₁ a₂ a₃ : K) :
    c • linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ =
      linCombF4 K d e₁ e₂ e₃ (c * a₀) (c * a₁) (c * a₂) (c * a₃) := by
  ext i; simp [linCombF4]; ring

/-- Standard coordinate vectors recover the four basis elements `(d, e₁, e₂, e₃)`. -/
theorem linCombF4_basis (d e₁ e₂ e₃ : Fin 4 → K) :
    linCombF4 K d e₁ e₂ e₃ 1 0 0 0 = d ∧ linCombF4 K d e₁ e₂ e₃ 0 1 0 0 = e₁ ∧
    linCombF4 K d e₁ e₂ e₃ 0 0 1 0 = e₂ ∧ linCombF4 K d e₁ e₂ e₃ 0 0 0 1 = e₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> simp [linCombF4]

private lemma param_basis_gram (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
    let e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
    let e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
    bilinFormF4 K (δF4 K) (δF4 K) = -3 ∧ bilinFormF4 K e₁ e₁ = 1 ∧
    bilinFormF4 K e₂ e₂ = 1 ∧ bilinFormF4 K e₃ e₃ = 1 ∧
    bilinFormF4 K e₁ e₂ = 0 ∧ bilinFormF4 K e₁ e₃ = 0 ∧ bilinFormF4 K e₂ e₃ = 0 ∧
    bilinFormF4 K (δF4 K) e₁ = 0 ∧ bilinFormF4 K (δF4 K) e₂ = 0 ∧ bilinFormF4 K (δF4 K) e₃ = 0 := by
  dsimp only
  have hbi_e : ∀ r : Fin 3,
      let er := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ r
      bilinFormF4 K er er = 1 := by
    intro r; dsimp only; simp only [signedEpsF4, bilinFormF4_apply]
    have hmem : ![boolSignF4 K u₁, boolSignF4 K u₂, boolSignF4 K u₃] (τ r) = 1 ∨
        ![boolSignF4 K u₁, boolSignF4 K u₂, boolSignF4 K u₃] (τ r) = -1 := by
      generalize τ r = idx
      fin_cases idx <;> [cases u₁; cases u₂; cases u₃] <;> simp [boolSignF4]
    rcases hmem with h | h <;> rw [h] <;>
      (generalize τ r = idx; fin_cases idx <;> simp [εVecF4, ε₁F4, ε₂F4, ε₃F4])
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  refine ⟨bilinFormF4_δ_δ K, hbi_e 0, hbi_e 1, hbi_e 2, ?_⟩
  simp only [signedEpsF4, bilinFormF4_apply]
  generalize τ 0 = i₀, τ 1 = i₁, τ 2 = i₂ at h01 h02 h12
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first
    | exact absurd h01 (by decide)
    | exact absurd h02 (by decide)
    | exact absurd h12 (by decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [εVecF4, ε₁F4, ε₂F4, ε₃F4, δF4])

/-- Bilinear form evaluation on two `linCombF4` vectors in a signed permuted frame. -/
theorem linCombF4_bilin (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3))
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K) :
    let d := boolSignF4 K u₀ • δF4 K
    let e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
    let e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
    let e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
    bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) =
      -3 * a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  obtain ⟨hd, he1, he2, he3, h12, h13, h23, hd1, hd2, hd3⟩ := param_basis_gram K u₁ u₂ u₃ τ
  have hsym := bilinFormF4_isSymm K
  have hsq0 : boolSignF4 K u₀ ^ 2 = 1 := by cases u₀ <;> simp [boolSignF4]
  dsimp only [linCombF4]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hd, he1, he2, he3, h12, h13, h23, hd1, hd2, hd3,
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0) (δF4 K),
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1) (δF4 K),
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) (δF4 K),
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0),
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0),
    hsym.eq (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)]
  linear_combination (-3 * a₀ * b₀) * hsq0

/-- Two `linCombF4` vectors in a signed permuted frame are equal iff their coefficients match. -/
theorem linCombF4_eq_iff [CharZero K] (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3))
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K) :
    let d := boolSignF4 K u₀ • δF4 K
    let e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
    let e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
    let e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
    linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ = linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  dsimp only
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ by subst h0 h1 h2 h3; rfl⟩
  have hbi : ∀ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : K,
      bilinFormF4 K
        (linCombF4 K (boolSignF4 K u₀ • δF4 K)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) x₀ x₁ x₂ x₃)
        (linCombF4 K (boolSignF4 K u₀ • δF4 K)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) y₀ y₁ y₂ y₃) =
      -3 * x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := linCombF4_bilin K u₀ u₁ u₂ u₃ τ
  set d := boolSignF4 K u₀ • δF4 K
  set e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
  set e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
  set e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
  have p0 : bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ 1 0 0 0) =
      bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) (linCombF4 K d e₁ e₂ e₃ 1 0 0 0) :=
    by rw [h]
  have p1 : bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ 0 1 0 0) =
      bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) (linCombF4 K d e₁ e₂ e₃ 0 1 0 0) :=
    by rw [h]
  have p2 : bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ 0 0 1 0) =
      bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) (linCombF4 K d e₁ e₂ e₃ 0 0 1 0) :=
    by rw [h]
  have p3 : bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ 0 0 0 1) =
      bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) (linCombF4 K d e₁ e₂ e₃ 0 0 0 1) :=
    by rw [h]
  simp only [d, e₁, e₂, e₃, hbi] at p0 p1 p2 p3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 : (-3 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h3 (by linear_combination p0)
  · linear_combination p1
  · linear_combination p2
  · linear_combination p3

section FinsetFundamentalSystems

variable [DecidableEq K]

/-- Coordinate representation of each of the 6 fundamental system templates `caseSetF4` in terms
of `linCombF4`. -/
theorem caseSetF4_eq_linComb (c : Fin 6) (d e₁ e₂ e₃ : Fin 4 → K) :
    caseSetF4 K c d e₁ e₂ e₃ =
      match c with
      | 0 => {linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (1/2) (1/2),
              linCombF4 K d e₁ e₂ e₃ 0 (-1) 0 0,
              linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
              linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)}
      | 1 => {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (-1/2) (1/2),
              linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (1/2),
              linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
              linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)}
      | 2 => {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (-1/2),
              linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (-1/2),
              linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
              linCombF4 K d e₁ e₂ e₃ 0 0 0 1}
      | 3 => {linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (-1/2) (-1/2),
              linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (1/2),
              linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1),
              linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (1/2)}
      | 4 => {linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (-1/2),
              linCombF4 K d e₁ e₂ e₃ 1 0 0 0,
              linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1),
              linCombF4 K d e₁ e₂ e₃ 0 0 0 1}
      | 5 => {linCombF4 K d e₁ e₂ e₃ (-1/2) (-1/2) (1/2) (1/2),
              linCombF4 K d e₁ e₂ e₃ 1 0 0 0,
              linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
              linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)} := by
  fin_cases c <;> simp only [caseSetF4, linCombF4] <;>
    refine congrArg₂ insert ?_
      (congrArg₂ insert ?_ (congrArg₂ insert ?_ (congrArg singleton ?_))) <;>
    ext i <;> simp [sub_eq_add_neg] <;> ring

variable [CharZero K]

private noncomputable def recoverCaseF4 (k : Fin 6) (S : Finset (Fin 4 → K)) :
    (Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K) := by
  classical
  exact match k with
  | 0 =>
      let re1 := -(∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 1), x)
      let re3 := re1 - ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x
      let rde2 := (2 : K) • (∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x) - re1 - re3
      let rd := (rde2 3) • δF4 K
      (rd, re1, rde2 - rd, re3)
  | 1 =>
      let re3 := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x
      let re1 := re3 + ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x
      let re1me2 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 2)).filter
        (fun x ↦ bilinFormF4 K x re3 = 0), x
      let re2 := re1 - re1me2
      let rb1 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 0)).filter
        (fun x ↦ bilinFormF4 K x re1 = -(1 / 2 : K)), x
      let rd := (2 : K) • rb1 + re1 + re2 - re3
      (rd, re1, re2, re3)
  | 2 =>
      let re3 := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 1), x
      let re2 := re3 + ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x
      let re1 := re2 + ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x
      let rb1 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 0)).filter
        (fun x ↦ bilinFormF4 K x re1 = -(1 / 2 : K)), x
      let rd := (2 : K) • rb1 + re1 - re2 + re3
      (rd, re1, re2, re3)
  | 3 =>
      let re2me3 := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x
      let rb2 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 0)).filter
        (fun x ↦ bilinFormF4 K x re2me3 = -1), x
      let rb1 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 0)).filter
        (fun x ↦ bilinFormF4 K x rb2 = (1 / 2 : K)), x
      let rb3 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 0)).filter
        (fun x ↦ bilinFormF4 K x rb2 = 1), x
      let rd := rb1 + rb3
      let re3 := rb1 + rb2
      let re2 := re2me3 + re3
      let re1 := rb3 + rb2 + re2
      (rd, re1, re2, re3)
  | 4 =>
      let rd := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = -3), x
      let re3 := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 1), x
      let re2 := (∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x) + re3
      let re1 := (2 : K) • (∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x) + rd + re2 + re3
      (rd, re1, re2, re3)
  | 5 =>
      let rb := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x
      let rd := ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = -3), x
      let re1me2 := ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 2)).filter
        (fun x ↦ bilinFormF4 K x rb = -1), x
      let re3 := (2 : K) • rb + rd + re1me2
      let re2 := (∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x) - re1me2 + re3
      let re1 := re1me2 + re2
      (rd, re1, re2, re3)

private lemma param_bilin_fibers (p : FundSysParamF4) :
    let F := paramToFundSysF4 K p
    let s := boolSignF4 K p.2.1
    let e₁ := signedEpsF4 K (boolSignF4 K p.2.2.1) (boolSignF4 K p.2.2.2.1)
      (boolSignF4 K p.2.2.2.2.1) p.2.2.2.2.2 0
    let e₂ := signedEpsF4 K (boolSignF4 K p.2.2.1) (boolSignF4 K p.2.2.2.1)
      (boolSignF4 K p.2.2.2.2.1) p.2.2.2.2.2 1
    let e₃ := signedEpsF4 K (boolSignF4 K p.2.2.1) (boolSignF4 K p.2.2.2.1)
      (boolSignF4 K p.2.2.2.2.1) p.2.2.2.2.2 2
    (F.filter (fun x ↦ bilinFormF4 K x x = 0)).card = ![1, 2, 2, 3, 1, 1] p.1 ∧
    (F.filter (fun x ↦ bilinFormF4 K x x = 1)).card = ![1, 0, 1, 0, 1, 0] p.1 ∧
    (F.filter (fun x ↦ bilinFormF4 K x x = 2)).card = ![2, 2, 1, 1, 1, 2] p.1 ∧
    (F.filter (fun x ↦ bilinFormF4 K x x = -3)).card = ![0, 0, 0, 0, 1, 1] p.1 ∧
    (∀ x ∈ F, -x ∉ F) ∧
    recoverCaseF4 K p.1 F = (s • δF4 K, e₁, e₂, e₃) := by
  classical
  rcases p with ⟨k, u₀, u₁, u₂, u₃, τ⟩
  dsimp only [paramToFundSysF4]
  rw [caseSetF4_eq_linComb]
  set d := boolSignF4 K u₀ • δF4 K
  set e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
  set e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
  set e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
  have hbi : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      bilinFormF4 K (linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃) (linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃) =
        -3 * a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ :=
    linCombF4_bilin K u₀ u₁ u₂ u₃ τ
  have heq : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ = linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃ ↔
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ :=
    linCombF4_eq_iff K u₀ u₁ u₂ u₃ τ
  have hneg := linCombF4_neg K d e₁ e₂ e₃
  have hadd := linCombF4_add K d e₁ e₂ e₃
  have hsub := linCombF4_sub K d e₁ e₂ e₃
  have hsmul := linCombF4_smul K d e₁ e₂ e₃
  obtain ⟨hbd, hbe1, hbe2, hbe3⟩ := linCombF4_basis K d e₁ e₂ e₃
  fin_cases k
  · -- Case 1
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (1/2) (1/2),
      linCombF4 K d e₁ e₂ e₃ 0 (-1) 0 0, linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
      linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)}
    have hne : linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 ≠ linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1) := by
      simp only [ne_eq, heq]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · have hf2 : S.filter (fun x ↦ bilinFormF4 K x x = 2) =
          {linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0, linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)} := by
        simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
      rw [hf2, Finset.card_pair hne]; dsimp only; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
      norm_num
      rw [Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [hneg, hadd, hsub, hsmul]; norm_num
      have he3_zero : ∀ r : Fin 3, εVecF4 K r 3 = 0 := by intro r; fin_cases r <;> rfl
      have h3 : 2 * linCombF4 K d e₁ e₂ e₃ (1 / 2) (1 / 2) (1 / 2) (1 / 2) 3 +
          linCombF4 K d e₁ e₂ e₃ 0 (-1) 0 0 3 - (-linCombF4 K d e₁ e₂ e₃ 0 (-1) 0 0 3 -
            (linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 3 + linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1) 3)) =
          boolSignF4 K u₀ := by
        simp only [linCombF4, d, e₁, e₂, e₃, signedEpsF4, δF4, he3_zero,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
        simp
      rw [h3]
      refine ⟨by simp [d], hbe1, ?_, hbe3⟩
      ext i; simp [linCombF4, d]
  · -- Case 2
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (-1/2) (1/2),
      linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (1/2), linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
      linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)}
    have hneb : linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (-1/2) (1/2) ≠
        linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (1/2) := by simp only [ne_eq, heq]; norm_num
    have hnel : linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 ≠ linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1) := by
      simp only [ne_eq, heq]; norm_num
    have hf0 : S.filter (fun x ↦ bilinFormF4 K x x = 0) =
        {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (-1/2) (1/2),
         linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (1/2)} := by
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    have hf2 : S.filter (fun x ↦ bilinFormF4 K x x = 2) =
        {linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0, linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)} := by
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf0, Finset.card_pair hneb]; dsimp only; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · rw [hf2, Finset.card_pair hnel]; dsimp only; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      rw [hf0, hf2, Finset.sum_pair hneb, Finset.sum_pair hnel]
      simp only [Finset.filter_insert, Finset.filter_singleton, hadd, hbi]
      norm_num
      simp only [hadd, hsub, hsmul]; norm_num
      simp only [hbd, hbe1, hbe2, hbe3, and_self]
  · -- Case 3
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (-1/2),
      linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (-1/2), linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
      linCombF4 K d e₁ e₂ e₃ 0 0 0 1}
    have hneb : linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (-1/2) ≠
        linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (-1/2) := by simp only [ne_eq, heq]; norm_num
    have hf0 : S.filter (fun x ↦ bilinFormF4 K x x = 0) =
        {linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (-1/2),
         linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (1/2) (-1/2)} := by
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf0, Finset.card_pair hneb]; dsimp only; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      rw [hf0, Finset.sum_pair hneb]
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
      norm_num
      simp only [hadd, hbi]
      norm_num
      simp only [hadd, hsub, hsmul]; norm_num
      simp only [hbd, hbe1, hbe2, hbe3, and_self]
  · -- Case 4
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (-1/2) (-1/2),
      linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (1/2), linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1),
      linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (1/2)}
    have hne12 : linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (-1/2) (-1/2) ≠
        linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (1/2) := by simp only [ne_eq, heq]; norm_num
    have hne13 : linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (-1/2) (-1/2) ≠
        linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (1/2) := by simp only [ne_eq, heq]; norm_num
    have hne23 : linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (1/2) ≠
        linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (1/2) := by simp only [ne_eq, heq]; norm_num
    have hf0 : S.filter (fun x ↦ bilinFormF4 K x x = 0) =
        {linCombF4 K d e₁ e₂ e₃ (1/2) (1/2) (-1/2) (-1/2),
         linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (1/2),
         linCombF4 K d e₁ e₂ e₃ (1/2) (-1/2) (1/2) (1/2)} := by
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf0, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, hne12, hne13, or_self,
            not_false_eq_true]),
        Finset.card_pair hne23]
      dsimp only; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      rw [hf0]
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
      norm_num
      simp only [hbi]
      norm_num
      simp only [hbi]
      norm_num
      simp only [hadd]; norm_num
      simp only [hbd, hbe1, hbe2, hbe3, and_self]
  · -- Case 5
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (-1/2) (1/2) (-1/2) (-1/2),
      linCombF4 K d e₁ e₂ e₃ 1 0 0 0, linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1),
      linCombF4 K d e₁ e₂ e₃ 0 0 0 1}
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
      norm_num
      simp only [hadd, hsmul]; norm_num
      simp only [hbd, hbe1, hbe2, hbe3, and_self]
  · -- Case 6
    set S : Finset (Fin 4 → K) := {linCombF4 K d e₁ e₂ e₃ (-1/2) (-1/2) (1/2) (1/2),
      linCombF4 K d e₁ e₂ e₃ 1 0 0 0, linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0,
      linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)}
    have hne : linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 ≠ linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1) := by
      simp only [ne_eq, heq]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · have hf2 : S.filter (fun x ↦ bilinFormF4 K x x = 2) =
          {linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0, linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)} := by
        simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
      rw [hf2, Finset.card_pair hne]; rfl
    · simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
    · intro x hx hnx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hnx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [hneg, heq] at hnx <;> norm_num at hnx
    · dsimp only [recoverCaseF4]
      have hrb : ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 0), x =
          linCombF4 K d e₁ e₂ e₃ (-1/2) (-1/2) (1/2) (1/2) := by
        simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
        norm_num
      have hrd : ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = -3), x =
          linCombF4 K d e₁ e₂ e₃ 1 0 0 0 := by
        simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
        norm_num
      have hsum2 : ∑ x ∈ S.filter (fun x ↦ bilinFormF4 K x x = 2), x =
          linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 + linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1) := by
        simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]
        norm_num
        exact Finset.sum_pair hne
      have hre1me2 : ∑ x ∈ (S.filter (fun x ↦ bilinFormF4 K x x = 2)).filter
          (fun x ↦ bilinFormF4 K x (linCombF4 K d e₁ e₂ e₃ (-1/2) (-1/2) (1/2) (1/2)) = -1), x =
          linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0 := by
        have hf2' : S.filter (fun x ↦ bilinFormF4 K x x = 2) =
            {linCombF4 K d e₁ e₂ e₃ 0 1 (-1) 0, linCombF4 K d e₁ e₂ e₃ 0 0 1 (-1)} := by
          simp only [S, Finset.filter_insert, Finset.filter_singleton, hbi]; norm_num
        rw [hf2']
        simp only [Finset.filter_insert, Finset.filter_singleton, hbi]
        norm_num
      rw [hrb, hrd, hsum2, hre1me2]
      simp only [hadd, hsub, hsmul]; norm_num
      simp only [hbd, hbe1, hbe2, hbe3, and_self]

/-- Distinct parameter tuples in `FundSysParamF4` yield distinct fundamental systems. -/
theorem paramToFundSysF4_injective : Function.Injective (paramToFundSysF4 K) := by
  intro p₁ p₂ heq
  have h1 := param_bilin_fibers K p₁
  have h2 := param_bilin_fibers K p₂
  have hc0 : (![1, 2, 2, 3, 1, 1] : Fin 6 → ℕ) p₁.1 = ![1, 2, 2, 3, 1, 1] p₂.1 := by
    rw [← h1.1, heq, h2.1]
  have hc1 : (![1, 0, 1, 0, 1, 0] : Fin 6 → ℕ) p₁.1 = ![1, 0, 1, 0, 1, 0] p₂.1 := by
    rw [← h1.2.1, heq, h2.2.1]
  have hcm3 : (![0, 0, 0, 0, 1, 1] : Fin 6 → ℕ) p₁.1 = ![0, 0, 0, 0, 1, 1] p₂.1 := by
    rw [← h1.2.2.2.1, heq, h2.2.2.2.1]
  rcases p₁ with ⟨c₁, b₀, b₁, b₂, b₃, σ⟩
  rcases p₂ with ⟨c₂, b'₀, b'₁, b'₂, b'₃, σ'⟩
  have hc : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> simp at hc0 hc1 hcm3 ⊢
  subst hc
  have hrec := h1.2.2.2.2.2
  rw [heq, h2.2.2.2.2.2] at hrec
  have hd_eq := congrArg Prod.fst hrec
  have he1_eq := congrArg (fun x ↦ x.2.1) hrec
  have he2_eq := congrArg (fun x ↦ x.2.2.1) hrec
  have he3_eq := congrArg (fun x ↦ x.2.2.2) hrec
  have hb₀ : b₀ = b'₀ := by
    have h3 := congrFun hd_eq 3
    cases b₀ <;> cases b'₀ <;> simp [boolSignF4] at h3 ⊢ <;> norm_num at h3
  obtain ⟨hb₁, hb₂, hb₃, hσ⟩ := signedEpsF4_inj K he1_eq he2_eq he3_eq
  subst hb₀; subst hb₁; subst hb₂; subst hb₃; subst hσ; rfl

/-- There are exactly 576 fundamental systems of $F(4)$ across the 6 parametric families. -/
theorem fundamentalSystemsF4_card : (fundamentalSystemsF4 K).card = 576 := by
  rw [fundamentalSystemsF4, Finset.card_image_of_injective _ (paramToFundSysF4_injective K),
    Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  decide

/-- Every fundamental system in `fundamentalSystemsF4` has cardinality 4. -/
theorem fundamentalSystemsF4_card_elem {F : Finset (Fin 4 → K)}
    (hF : F ∈ fundamentalSystemsF4 K) : F.card = 4 := by
  rcases Finset.mem_image.mp hF with ⟨⟨c, u₀, u₁, u₂, u₃, τ⟩, _, rfl⟩
  dsimp only [paramToFundSysF4]
  rw [caseSetF4_eq_linComb]
  set d := boolSignF4 K u₀ • δF4 K
  set e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
  set e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
  set e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
  have heq : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₁ e₂ e₃ a₀ a₁ a₂ a₃ = linCombF4 K d e₁ e₂ e₃ b₀ b₁ b₂ b₃ ↔
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ :=
    linCombF4_eq_iff K u₀ u₁ u₂ u₃ τ
  fin_cases c <;>
    (rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, heq] <;>
      norm_num)

/-- Every fundamental system in `fundamentalSystemsF4` contains no opposite roots (`-x ∉ F`). -/
theorem fundamentalSystemsF4_no_opp {F : Finset (Fin 4 → K)}
    (hF : F ∈ fundamentalSystemsF4 K) : ∀ x ∈ F, -x ∉ F := by
  rcases Finset.mem_image.mp hF with ⟨p, _, rfl⟩
  exact (param_bilin_fibers K p).2.2.2.2.1

end FinsetFundamentalSystems

end FundamentalSystems

end Papers.arxiv_2603_28312
