module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Jialuo Wang, Zixiang Xu,
   "Improvement on the Erdős-Kleitman conjecture via the KKL theorem", arXiv:2603.18948v1,
   https://arxiv.org/abs/2603.18948v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18948.Basic
public import PaperLib.Analysis.BooleanFunction.Influence
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Boolean-Cube Indicator Polynomials and the Algebraic Lower Bound (Theorem 1.1)

Formalization of the threshold parameter $g(n,s)$ from Section 1 and the polynomial-space
orthogonality and linear-independence machinery from Section 4 of Ge, Wang, and Xu
(`arXiv:2603.18948v1`), including Proposition 4.2 (Lemma 8 of Bucič–Letzter–Sudakov–Tran 2018),
Claims 4.3–4.5, and the sharp Theorem 1.1, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_18948.binomialThreshold`,
  `Papers.arxiv_2603_18948.mem_binomialThreshold_filter_iff_real`: the integer threshold $g(n,s)$
  and equivalence between its natural-number filter condition and the Section 1 real inequality.
- `Papers.arxiv_2603_18948.indicatorPoly`,
  `Papers.arxiv_2603_18948.linearIndependent_indicatorPoly`: Boolean-cube indicator polynomials
  $p_S(\bm{x}) = \prod_{i \in S} x_i$ and their linear independence over $\mathbb{R}$.
- `Papers.arxiv_2603_18948.cubeInnerProd`,
  `Papers.arxiv_2603_18948.cubeInnerProd_def`,
  `Papers.arxiv_2603_18948.cubeInnerProd_eq_two_pow_mul_cubeInner`,
  `Papers.arxiv_2603_18948.cubeInnerProd_self_nonneg`,
  `Papers.arxiv_2603_18948.cubeInnerProd_self_eq_zero_iff`: unnormalized Euclidean inner
  product $\langle f, g \rangle = 2^{|V|} \cdot \mathrm{cubeInner}\,f\,g$ connecting to
  `BooleanFunction.cubeInner`.
- `Papers.arxiv_2603_18948.decomposedPoly`, `Papers.arxiv_2603_18948.familyPolyLevel`,
  `Papers.arxiv_2603_18948.familyPolyOfSet`,
  `Papers.arxiv_2603_18948.encard_familyPolyOfSet_inter_familyPolyLevel_ge`,
  `Papers.arxiv_2603_18948.encard_familyPolyOfSet_ge`: decomposed-set polynomials $w(\bm{x})$,
  the collections $\mathcal{W}_k$ and $\mathcal{W}_G$, and their cardinality lower bounds.
- `Papers.arxiv_2603_18948.decomposedPoly_innerProd_eq_zero_of_card_lt`,
  `Papers.arxiv_2603_18948.sum_finrank_span_familyPolyLevel_le`: pairwise orthogonality of
  $\mathcal{W}_{k_1}$ and $\mathcal{W}_{k_2}$ ($k_1 < k_2$) and the dimension bound
  $\sum_{k=0}^{s-1} \dim(\mathrm{span}(\mathcal{W}_k)) \le 2^n$.
- `Papers.arxiv_2603_18948.disjoint_familyPolyOfSet`,
  `Papers.arxiv_2603_18948.linearIndependent_chosen_decomposedPoly`,
  `Papers.arxiv_2603_18948.card_iterDisjointOcc_mul_le_two_pow`: disjointness of
  $\mathcal{W}_{G_1}$ and $\mathcal{W}_{G_2}$, linear independence of representatives
  $\{w_{k,G}\}$, and the bound $s \cdot |\mathcal{G}| \le 2^n$.
- `Papers.arxiv_2603_18948.card_ge_blst_2018`,
  `not_card_ge_blst_2018_of_two_pow_lt`: sharp Theorem 1.1, $|\mathcal{F}| \ge (1 - 1/s) \cdot
  2^n$ for all $s$-saturated
  families with $2 \le s \le 2^n$, and the matching converse counterexample for $s > 2^n$.

## Source correspondence

- `Improved_bound_on_s-saturated_families.tex`
  (`arXiv:2603.18948v1`):
  - Section 1 ($g(n,s)$ definition): `Papers.arxiv_2603_18948.binomialThreshold`,
    `Papers.arxiv_2603_18948.mem_binomialThreshold_filter_iff_real`.
  - Theorem 1.1 (`Improved_bound_on_s-saturated_families.tex:143-148`):
    `Papers.arxiv_2603_18948.card_ge_blst_2018`.
  - Proposition 4.2 (`Improved_bound_on_s-saturated_families.tex:643-645`):
    `Papers.arxiv_2603_18948.linearIndependent_indicatorPoly`.
  - Section 4 (`|\mathcal{W}_k \cap \mathcal{W}_G| \ge \binom{s-1}{k}` and
    `|\mathcal{W}_G| \ge 2^{s-1}`):
    `Papers.arxiv_2603_18948.encard_familyPolyOfSet_inter_familyPolyLevel_ge`,
    `Papers.arxiv_2603_18948.encard_familyPolyOfSet_ge`.
  - Section 4 ($\langle f, g \rangle = \sum_{\bm{x} \in \{0,1\}^n} f(\bm{x}) g(\bm{x})$):
    `Papers.arxiv_2603_18948.cubeInnerProd`.
  - Claim 4.3 (`Improved_bound_on_s-saturated_families.tex:662-664`):
    `Papers.arxiv_2603_18948.decomposedPoly_innerProd_eq_zero_of_card_lt`.
  - Equation (8) (`Improved_bound_on_s-saturated_families.tex:682`):
    `Papers.arxiv_2603_18948.sum_finrank_span_familyPolyLevel_le`.
  - Claim 4.4 (`\mathcal{W}_{G_1} \cap \mathcal{W}_{G_2} = \emptyset`):
    `Papers.arxiv_2603_18948.disjoint_familyPolyOfSet`.
  - Claim 4.5 (`Improved_bound_on_s-saturated_families.tex:718-720`):
    `Papers.arxiv_2603_18948.linearIndependent_chosen_decomposedPoly`.
  - Section 4 (`s \cdot |\mathcal{G}| \le 2^n`):
    `Papers.arxiv_2603_18948.card_iterDisjointOcc_mul_le_two_pow`.

## Formalization notes

- Under the standard Erdős–Kleitman convention $\mathcal{F} \subseteq 2^V \setminus \{\emptyset\}$,
  Theorem 1.1 holds sharply for all $2 \le s \le 2^{|V|}$ (extending
  beyond Section 4's $s \le |V| + 1$ regime via $\mathcal{F} = 2^V \setminus \{\emptyset\}$ when
  $s \ge |V| + 2$) and fails whenever $s > 2^{|V|}$ (`not_card_ge_blst_2018_of_two_pow_lt`),
  since $\mathcal{F} = 2^V \setminus \{\emptyset\}$ is $s$-saturated of size $2^{|V|} - 1 <
  (1 - 1/s) \cdot 2^{|V|}$.
-/

public section

namespace Papers.arxiv_2603_18948

open scoped FinsetFamily

/-! ### Threshold Function $g(n, s)$ -/

section Threshold

lemma le_two_pow_pred_of_two_le {s : ℕ} (hs : 2 ≤ s) : s ≤ 2 ^ (s - 1) := by
  have := Nat.lt_two_pow_self (n := s - 1)
  omega

/-- The threshold parameter $g(n,s)$ from Section 1:
$$g(n,s) := \max\left\{t \in \{0, 1, \dots, n\} :
  \sum_{i=0}^t \binom{n}{i} \le \frac{2^n - (2^{s-1} - s)\,2^t}{s}\right\},$$
formulated equivalently in natural numbers as
$s \sum_{i=0}^t \binom{n}{i} + (2^{s-1} - s)\,2^t \le 2^n$. -/
@[nolint defsWithUnderscore, expose] def binomialThreshold (n s : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦
    s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t ≤ 2 ^ n).sup id

lemma binomialThreshold_def (n s : ℕ) :
    binomialThreshold n s =
      ((Finset.range (n + 1)).filter fun t ↦
        s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t ≤ 2 ^ n).sup
        id := rfl

/-- Equivalence between the natural-number filter condition in `binomialThreshold` and the
real-valued inequality $\sum_{i=0}^t \binom{n}{i} \le \frac{2^n - (2^{s-1} - s)\,2^t}{s}$ from
Section 1 (for $s \ge 2$). -/
lemma mem_binomialThreshold_filter_iff_real {n s t : ℕ} (hs : 2 ≤ s) :
    s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t ≤ 2 ^ n ↔
      (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤
        ((2 : ℝ) ^ n - ((2 : ℝ) ^ (s - 1) - (s : ℝ)) * (2 : ℝ) ^ t) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_le : s ≤ 2 ^ (s - 1) := le_two_pow_pred_of_two_le hs
  have hcast :
      (s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t ≤ 2 ^ n) ↔
        ((s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t : ℕ) : ℝ) ≤
          ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.symm
  rw [hcast]
  push_cast [Nat.cast_sub hs_le]
  rw [le_div_iff₀ hs_pos]
  constructor <;> intro h <;> linarith

lemma binomialThreshold_le_self (n s : ℕ) : binomialThreshold n s ≤ n := by
  rw [binomialThreshold_def, Finset.sup_le_iff]
  intro t ht
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)

lemma binomialThreshold_spec {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n + 1) :
    s * (∑ i ∈ Finset.range (binomialThreshold n s + 1), n.choose i) +
      (2 ^ (s - 1) - s) * 2 ^ binomialThreshold n s ≤ 2 ^ n := by
  let P : ℕ → Prop := fun t ↦
    s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t ≤ 2 ^ n
  let S : Finset ℕ := (Finset.range (n + 1)).filter P
  have hsle : s ≤ 2 ^ (s - 1) := le_two_pow_pred_of_two_le hs
  have h0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    dsimp [P]
    simp only [Finset.sum_singleton, Nat.choose_zero_right, mul_one]
    have hpow : 2 ^ (s - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmem : ∀ A : Finset ℕ, A.Nonempty → (∀ t ∈ A, P t) → A.sup id ∈ A := by
    intro A hAne hPA
    induction A using Finset.induction_on with
    | empty => exact absurd hAne Finset.not_nonempty_empty
    | @insert a B _ ih =>
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp
      · have hBsup := ih hBne (fun t ht ↦ hPA t (Finset.mem_insert_of_mem ht))
        rw [Finset.sup_insert]
        rcases le_total a (B.sup id) with hle | hge
        · simpa [max_eq_right hle] using Finset.mem_insert_of_mem hBsup
        · simp [max_eq_left hge]
  exact (Finset.mem_filter.mp (hmem S ⟨0, h0⟩ (fun t ht ↦ (Finset.mem_filter.mp ht).2))).2

lemma binomialThreshold_maximal {n s t : ℕ} (htn : t ≤ n)
    (hlt : binomialThreshold n s < t) :
    2 ^ n < s * (∑ i ∈ Finset.range (t + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ t := by
  by_contra hle
  push Not at hle
  have htmem : t ∈ (Finset.range (n + 1)).filter fun u ↦
      s * (∑ i ∈ Finset.range (u + 1), n.choose i) + (2 ^ (s - 1) - s) * 2 ^ u ≤ 2 ^ n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htn), hle⟩
  have hsup : t ≤ binomialThreshold n s := Finset.le_sup (f := id) htmem
  omega

end Threshold

/-! ### Boolean-Cube Indicator Polynomials (Proposition 4.2) -/

section IndicatorPolynomials

/-- Real-valued coordinate projection $x_j \in \{0, 1\} \subset \mathbb{R}$ on the Boolean
hypercube $V \to \mathrm{Bool}$. -/
@[nolint defsWithUnderscore, expose] def boolCoord {α : Type*} (j : α) (x : α → Bool) : ℝ :=
  if x j then 1 else 0

lemma boolCoord_def {α : Type*} (j : α) (x : α → Bool) :
    boolCoord j x = if x j then 1 else 0 := rfl

@[simp]
lemma boolCoord_true {α : Type*} {j : α} {x : α → Bool} (hx : x j = true) :
    boolCoord j x = 1 := by
  simp [boolCoord_def, hx]

@[simp]
lemma boolCoord_false {α : Type*} {j : α} {x : α → Bool} (hx : x j = false) :
    boolCoord j x = 0 := by
  simp [boolCoord_def, hx]

lemma boolCoord_mul_one_sub {α : Type*} (j : α) (x : α → Bool) :
    boolCoord j x * (1 - boolCoord j x) = 0 := by
  cases x j <;> simp [boolCoord_def]

/-- Indicator polynomial $p_S(\bm{x}) := \prod_{i \in S} x_i : (V \to \mathrm{Bool}) \to
\mathbb{R}$ associated with a subset $S \subseteq V$. -/
@[nolint defsWithUnderscore, expose]
def indicatorPoly {α : Type*} (S : Finset α) (x : α → Bool) : ℝ :=
  ∏ j ∈ S, boolCoord j x

lemma indicatorPoly_apply {α : Type*} (S : Finset α) (x : α → Bool) :
    indicatorPoly S x = ∏ j ∈ S, boolCoord j x := rfl

lemma indicatorPoly_eq_ite {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (x : α → Bool) :
    indicatorPoly S x = if S ⊆ BooleanFunction.boolSupport x then 1 else 0 := by
  rw [indicatorPoly_apply]
  split_ifs with hsub
  · exact Finset.prod_eq_one fun j hj ↦
      boolCoord_true (BooleanFunction.mem_boolSupport_iff.mp (hsub hj))
  · obtain ⟨j, hjS, hjnot⟩ := Finset.not_subset.mp hsub
    have hxf : x j = false := by
      cases hxj : x j
      · rfl
      · exact absurd (BooleanFunction.mem_boolSupport_iff.mpr hxj) hjnot
    exact Finset.prod_eq_zero hjS (boolCoord_false hxf)

/-- **Proposition 4.2** (`Improved_bound_on_s-saturated_families.tex:643-645`, Lemma 8 of
Bucič–Letzter–Sudakov–Tran 2018): the indicator polynomials $\{p_S\}_{S \subseteq V}$ are
linearly independent in $\mathbb{R}^{2^V}$. -/
theorem linearIndependent_indicatorPoly {α : Type*} :
    LinearIndependent ℝ (indicatorPoly (α := α)) := by
  classical
  rw [linearIndependent_iff]
  intro l hsum
  by_contra hne
  have hsupp_ne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image l.support Finset.card hsupp_ne
  have hcS₀ : l S₀ ≠ 0 := Finsupp.mem_support_iff.mp hS₀_mem
  let x₀ : α → Bool := fun j ↦ decide (j ∈ S₀)
  have heval := congrFun hsum x₀
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at heval
  have hterm : ∀ S ∈ l.support, l S * indicatorPoly S x₀ = if S = S₀ then l S₀ else 0 := by
    intro S hS
    split_ifs with hEq
    · subst S
      rw [indicatorPoly_apply, Finset.prod_eq_one fun j hj ↦ boolCoord_true (by simp [x₀, hj]),
        mul_one]
    · have hnotSub : ¬S ⊆ S₀ := fun hsub ↦
        hEq (Finset.eq_of_subset_of_card_le hsub (hS₀_min S hS))
      obtain ⟨j, hjS, hjnot⟩ := Finset.not_subset.mp hnotSub
      rw [indicatorPoly_apply, Finset.prod_eq_zero hjS (boolCoord_false (by simp [x₀, hjnot])),
        mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hS₀_mem] at heval
  exact hcS₀ heval

/-- Mixed polynomial $\prod_{j \in A} x_j \prod_{j \in B} (1 - x_j)$ for disjoint sets
$A, B \subseteq V$. -/
@[nolint defsWithUnderscore, expose]
def mixedProd {α : Type*} (A B : Finset α) (x : α → Bool) : ℝ :=
  (∏ j ∈ A, boolCoord j x) * (∏ j ∈ B, (1 - boolCoord j x))

lemma mixedProd_apply {α : Type*} (A B : Finset α) (x : α → Bool) :
    mixedProd A B x = (∏ j ∈ A, boolCoord j x) * (∏ j ∈ B, (1 - boolCoord j x)) := rfl

lemma mixedProd_eq_sum_powerset {α : Type*} [DecidableEq α]
    {A B : Finset α} (hdisj : Disjoint A B) (x : α → Bool) :
    mixedProd A B x =
      ∑ T ∈ B.powerset, (-1 : ℝ) ^ T.card * indicatorPoly (A ∪ T) x := by
  induction B using Finset.induction_on with
  | empty => simp [mixedProd, indicatorPoly]
  | @insert b B' hb ih =>
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self b B')
    have hdisj' : Disjoint A B' := hdisj.mono_right (Finset.subset_insert b B')
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ T ∈ B'.powerset.image (insert b),
          (-1 : ℝ) ^ T.card * indicatorPoly (A ∪ T) x =
          -(boolCoord b x *
            ∑ T ∈ B'.powerset, (-1 : ℝ) ^ T.card * indicatorPoly (A ∪ T) x) := by
        rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)]
        · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hbT : b ∉ T := fun hbT ↦ hb (Finset.mem_powerset.mp hT hbT)
          have hbAT : b ∉ A ∪ T := by simp [hbA, hbT]
          rw [Finset.card_insert_of_notMem hbT, pow_succ, Finset.union_insert,
            indicatorPoly, Finset.prod_insert hbAT]
          change (-1 : ℝ) ^ T.card * -1 * (boolCoord b x * indicatorPoly (A ∪ T) x) = _
          ring
        · have hb₁ : b ∉ T₁ := fun hb₁ ↦ hb (Finset.mem_powerset.mp hT₁ hb₁)
          have hb₂ : b ∉ T₂ := fun hb₂ ↦ hb (Finset.mem_powerset.mp hT₂ hb₂)
          simpa [Finset.erase_insert hb₁, Finset.erase_insert hb₂] using
            congrArg (fun S : Finset α ↦ S.erase b) hEq
      rw [himg, ← ih hdisj']
      dsimp [mixedProd]
      rw [Finset.prod_insert hb]
      ring
    · rw [Finset.disjoint_left]
      rintro _ hU1 hU2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hb (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self b T))

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (g : ι → (Finset α →₀ ℝ))
    (x : Finset α) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Any collection of mixed polynomials $\prod_{j \in X_G} x_j \prod_{j \in Y_G} (1 - x_j)$
indexed by distinct sets $G = X_G \sqcup Y_G$ ($X_G \cap Y_G = \emptyset$) is linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_mixedProd_of_disjoint {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} {X Y : Finset α → Finset α}
    (hdisj : ∀ G ∈ 𝒢, Disjoint (X G) (Y G))
    (hunion : ∀ G ∈ 𝒢, X G ∪ Y G = G) :
    LinearIndependent ℝ (fun G : 𝒢 ↦ mixedProd (X G.1) (Y G.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  let supp : Finset 𝒢 := Finset.univ.filter fun G ↦ c G ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨G, hG⟩ := hne
    exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
  obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image supp (fun G : 𝒢 ↦ G.1.card) hsupp_ne
  have hcH : c H ≠ 0 := (Finset.mem_filter.mp hH_mem).2
  let l : Finset α →₀ ℝ :=
    ∑ G : 𝒢, ∑ T ∈ (Y G.1).powerset,
      Finsupp.single (X G.1 ∪ T) (c G * (-1 : ℝ) ^ T.card)
  have hl_eval : Finsupp.linearCombination ℝ (indicatorPoly (α := α)) l = 0 := by
    dsimp [l]
    simp only [map_sum, Finsupp.linearCombination_single]
    calc ∑ G : 𝒢, ∑ T ∈ (Y G.1).powerset,
            (c G * (-1 : ℝ) ^ T.card) • indicatorPoly (X G.1 ∪ T)
        = ∑ G : 𝒢, c G • ∑ T ∈ (Y G.1).powerset,
            (-1 : ℝ) ^ T.card • indicatorPoly (X G.1 ∪ T) :=
          Finset.sum_congr rfl fun G _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun T _ ↦ mul_smul _ _ _
      _ = ∑ G : 𝒢, c G • mixedProd (X G.1) (Y G.1) :=
          Finset.sum_congr rfl fun G _ ↦ by
            congr 1; ext x; simp [mixedProd_eq_sum_powerset (hdisj G.1 G.2) x]
      _ = 0 := hsum
  have hl_zero : l = 0 := linearIndependent_iff.mp linearIndependent_indicatorPoly l hl_eval
  have hlH : ∑ G : 𝒢, ∑ T ∈ (Y G.1).powerset,
      (if X G.1 ∪ T = H.1 then c G * (-1 : ℝ) ^ T.card else 0) = 0 := by
    have h0 : l H.1 = 0 := by simp [hl_zero]
    dsimp [l] at h0
    rw [finsupp_finset_sum_apply] at h0
    simp_rw [finsupp_finset_sum_apply, Finsupp.single_apply] at h0
    exact h0
  have hinj : Set.InjOn (fun T ↦ X H.1 ∪ T) (Y H.1).powerset := by
    intro T₁ hT₁ T₂ hT₂ hEqT
    dsimp only at hEqT
    have hd₁ := (hdisj H.1 H.2).mono_right (Finset.mem_powerset.mp hT₁)
    have hd₂ := (hdisj H.1 H.2).mono_right (Finset.mem_powerset.mp hT₂)
    calc T₁ = (X H.1 ∪ T₁) \ X H.1 := (Finset.union_sdiff_cancel_left hd₁).symm
      _ = (X H.1 ∪ T₂) \ X H.1 := by rw [hEqT]
      _ = T₂ := Finset.union_sdiff_cancel_left hd₂
  have htermG : ∀ G ∈ (Finset.univ : Finset 𝒢),
      (∑ T ∈ (Y G.1).powerset,
        if X G.1 ∪ T = H.1 then c G * (-1 : ℝ) ^ T.card else 0) =
      if G = H then c H * (-1 : ℝ) ^ (Y H.1).card else 0 := by
    intro G _
    split_ifs with hGH
    · subst G
      have htermT : ∀ T ∈ (Y H.1).powerset,
          (if X H.1 ∪ T = H.1 then c H * (-1 : ℝ) ^ T.card else 0) =
          if T = Y H.1 then c H * (-1 : ℝ) ^ (Y H.1).card else 0 := by
        intro T hT
        split_ifs with hEq1 hEq2 hEq2
        · subst T; rfl
        · exact absurd (hinj hT (Finset.mem_powerset.mpr Finset.Subset.rfl)
            (hEq1.trans (hunion H.1 H.2).symm)) hEq2
        · subst T; exact absurd (hunion H.1 H.2) hEq1
        · rfl
      rw [Finset.sum_congr rfl htermT, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_powerset.mpr Finset.Subset.rfl)]
    · by_cases hcG : c G = 0
      · simp [hcG]
      · have hnotSub : ¬H.1 ⊆ G.1 := fun hsub ↦ hGH (Subtype.ext
          (Finset.eq_of_subset_of_card_le hsub
            (hH_max G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hcG⟩))).symm)
        refine Finset.sum_eq_zero fun T hT ↦
          ite_eq_right_iff.mpr fun hEqT ↦ False.elim (hnotSub ?_)
        calc H.1 = X G.1 ∪ T := hEqT.symm
          _ ⊆ X G.1 ∪ Y G.1 := Finset.union_subset_union_right (Finset.mem_powerset.mp hT)
          _ = G.1 := hunion G.1 G.2
  rw [Finset.sum_congr rfl htermG, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ H)] at hlH
  exact mul_ne_zero hcH (pow_ne_zero _ (by norm_num)) hlH

end IndicatorPolynomials

/-! ### Decomposed-Set Polynomials, Orthogonality, and Theorem 1.1 -/

section PolynomialFamilies

/-- Polynomial $w(\bm{x}) = \prod_{j \in \bigsqcup_{h \in S} A_h} x_j \cdot
\prod_{j \in \bigsqcup_{h \in T} A_h} (1 - x_j)$ (Equation (7),
`Improved_bound_on_s-saturated_families.tex:627`) associated with a tuple
$A_1, \dots, A_{s-1}$ and index subset $S \subseteq [s - 1]$ ($T = [s - 1] \setminus S$). -/
@[nolint defsWithUnderscore, expose]
def decomposedPoly {α : Type*} [DecidableEq α] {s : ℕ}
    (A : Fin (s - 1) → Finset α) (S : Finset (Fin (s - 1))) (x : α → Bool) : ℝ :=
  mixedProd (S.biUnion A) ((Finset.univ \ S).biUnion A) x

@[simp]
lemma decomposedPoly_apply {α : Type*} [DecidableEq α] {s : ℕ}
    (A : Fin (s - 1) → Finset α) (S : Finset (Fin (s - 1))) (x : α → Bool) :
    decomposedPoly A S x =
      (∏ j ∈ S.biUnion A, boolCoord j x) *
        ∏ j ∈ (Finset.univ \ S).biUnion A, (1 - boolCoord j x) := rfl

lemma decomposedPoly_partition {α : Type*} [DecidableEq α] {s : ℕ}
    (A : Fin (s - 1) → Finset α) (S : Finset (Fin (s - 1)))
    (hAdisj : Pairwise (Function.onFun Disjoint A)) :
    Disjoint (S.biUnion A) ((Finset.univ \ S).biUnion A) ∧
      S.biUnion A ∪ (Finset.univ \ S).biUnion A = Finset.univ.biUnion A := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨i, hi, ha_i⟩ := Finset.mem_biUnion.mp ha1
    obtain ⟨j, hj, ha_j⟩ := Finset.mem_biUnion.mp ha2
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact Finset.disjoint_left.mp (hAdisj hij) ha_i ha_j
  · ext a
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨i, _, ha⟩ | ⟨i, _, ha⟩) <;> exact ⟨i, ha⟩
    · rintro ⟨i, ha⟩
      by_cases hi : i ∈ S
      · exact Or.inl ⟨i, hi, ha⟩
      · exact Or.inr ⟨i, hi, ha⟩

lemma decomposedPoly_injective {α : Type*} [DecidableEq α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    {A : Fin (s - 1) → Finset α} (hA : ∀ i, A i ∈ ℱ)
    (hAdisj : Pairwise (Function.onFun Disjoint A)) :
    Function.Injective (decomposedPoly A) := by
  have hsep : ∀ {S₁ S₂ : Finset (Fin (s - 1))} {i : Fin (s - 1)},
      i ∈ S₁ → i ∉ S₂ → decomposedPoly A S₁ ≠ decomposedPoly A S₂ := by
    intro S₁ S₂ i hi₁ hi₂ hEq
    let x₀ : α → Bool := fun j ↦ decide (j ∈ S₁.biUnion A)
    have h1 : decomposedPoly A S₁ x₀ = 1 := by
      rw [decomposedPoly_apply,
        Finset.prod_eq_one fun j hj ↦ boolCoord_true (by dsimp [x₀]; exact decide_eq_true hj),
        Finset.prod_eq_one fun j hj ↦ ?_, one_mul]
      have hjnot : j ∉ S₁.biUnion A :=
        Finset.disjoint_right.mp (decomposedPoly_partition A S₁ hAdisj).1 hj
      rw [boolCoord_false (by dsimp [x₀]; exact decide_eq_false hjnot), sub_zero]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (hℱ.ne_empty_of_mem (hA i))
    have ha1 : a ∈ S₁.biUnion A := Finset.mem_biUnion.mpr ⟨i, hi₁, ha⟩
    have ha2 : a ∈ (Finset.univ \ S₂).biUnion A :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi₂⟩, ha⟩
    have h2 : decomposedPoly A S₂ x₀ = 0 := by
      rw [decomposedPoly_apply,
        Finset.prod_eq_zero ha2
          (by rw [boolCoord_true (by dsimp [x₀]; exact decide_eq_true ha1), sub_self]),
        mul_zero]
    have hval := congrFun hEq x₀
    linarith
  intro S₁ S₂ hEq
  by_contra hne
  by_cases hsub : S₁ ⊆ S₂
  · obtain ⟨j, hj₂, hj₁⟩ := Finset.not_subset.mp
      fun hsub' ↦ hne (Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hsub'))
    exact hsep hj₂ hj₁ hEq.symm
  · obtain ⟨i, hi₁, hi₂⟩ := Finset.not_subset.mp hsub
    exact hsep hi₁ hi₂ hEq

/-- Standard Euclidean inner product $\langle f, g \rangle = \sum_{\bm{x} \in \{0,1\}^V}
f(\bm{x}) g(\bm{x}) = 2^{|V|} \cdot \mathrm{cubeInner}\,f\,g$ on $\mathbb{R}^{2^V}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def cubeInnerProd {α : Type*} [Fintype α] (f g : (α → Bool) → ℝ) : ℝ :=
  (2 : ℝ) ^ Fintype.card α * BooleanFunction.cubeInner f g

lemma cubeInnerProd_eq_two_pow_mul_cubeInner {α : Type*} [Fintype α]
    (f g : (α → Bool) → ℝ) :
    cubeInnerProd f g = (2 : ℝ) ^ Fintype.card α * BooleanFunction.cubeInner f g := rfl

lemma cubeInnerProd_def {α : Type*} [Fintype α] (f g : (α → Bool) → ℝ) :
    cubeInnerProd f g =
      let _ : Fintype (α → Bool) := BooleanFunction.instFintypeBoolCube
      ∑ x : α → Bool, f x * g x := by
  rw [cubeInnerProd_eq_two_pow_mul_cubeInner, BooleanFunction.cubeInner_def,
    BooleanFunction.cubeExpect_def]
  exact mul_div_cancel₀ _ (by positivity)

lemma cubeInnerProd_self_nonneg {α : Type*} [Fintype α] (f : (α → Bool) → ℝ) :
    0 ≤ cubeInnerProd f f := by
  rw [cubeInnerProd_eq_two_pow_mul_cubeInner]
  exact mul_nonneg (by positivity) (BooleanFunction.cubeInner_self_nonneg f)

lemma cubeInnerProd_self_eq_zero_iff {α : Type*} [Fintype α] (f : (α → Bool) → ℝ) :
    cubeInnerProd f f = 0 ↔ f = 0 := by
  rw [cubeInnerProd_eq_two_pow_mul_cubeInner, mul_eq_zero]
  have hpow : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  simp only [hpow, false_or]
  exact BooleanFunction.cubeInner_self_eq_zero_iff

/-- The collection $\mathcal{W}_k$ of decomposed-set polynomials with $|S| = k$. -/
@[nolint defsWithUnderscore, expose]
def familyPolyLevel {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s k : ℕ) : Set ((α → Bool) → ℝ) :=
  {f | ∃ (A : Fin (s - 1) → Finset α) (S : Finset (Fin (s - 1))),
    (∀ i, A i ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint A) ∧ S.card = k ∧
      f = decomposedPoly A S}

/-- The collection $\mathcal{W}_G$ of decomposed-set polynomials whose underlying tuple partitions
$G \subseteq V$. -/
@[nolint defsWithUnderscore, expose]
def familyPolyOfSet {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (s : ℕ) (G : Finset α) : Set ((α → Bool) → ℝ) :=
  {f | ∃ (A : Fin (s - 1) → Finset α) (S : Finset (Fin (s - 1))),
    (∀ i, A i ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint A) ∧
      Finset.univ.biUnion A = G ∧ f = decomposedPoly A S}

/-- **Observation (Section 4)**: for $2 \le s$, $k \le s - 1$, and
$G \in \mathcal{F}^{\Box (s -
  1)}$, we have $|\mathcal{W}_G \cap \mathcal{W}_k| \ge \binom{s-1}{k}$. -/
theorem encard_familyPolyOfSet_inter_familyPolyLevel_ge {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (k : ℕ) {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) {G : Finset α} (hG : G ∈ iterDisjointOcc ℱ (s - 1)) :
    (((s - 1).choose k : ℕ) : ℕ∞) ≤
      (familyPolyOfSet ℱ s G ∩ familyPolyLevel ℱ s k).encard := by
  obtain ⟨A, hA, hAdisj, hAG⟩ := (mem_iterDisjointOcc_iff (by omega : 1 ≤ s - 1)).mp hG
  let 𝒮 : Finset (Finset (Fin (s - 1))) := Finset.univ.powersetCard k
  have hsub : (decomposedPoly A) '' (𝒮 : Set (Finset (Fin (s - 1)))) ⊆
      familyPolyOfSet ℱ s G ∩ familyPolyLevel ℱ s k := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨⟨A, S, hA, hAdisj, hAG, rfl⟩,
      ⟨A, S, hA, hAdisj, (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2, rfl⟩⟩
  calc (((s - 1).choose k : ℕ) : ℕ∞) = (𝒮.card : ℕ∞) := by
        simp [𝒮, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = ((decomposedPoly A) '' (𝒮 : Set (Finset (Fin (s - 1))))).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard,
          (decomposedPoly_injective hℱ hA hAdisj).encard_image]
    _ ≤ (familyPolyOfSet ℱ s G ∩ familyPolyLevel ℱ s k).encard := Set.encard_le_encard hsub

lemma familyPolyOfSet_inter_familyPolyLevel_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} {ℱ : Finset (Finset α)}
    (hs : 2 ≤ s) (hk : k ≤ s - 1) {G : Finset α} (hG : G ∈ iterDisjointOcc ℱ (s - 1)) :
    (familyPolyOfSet ℱ s G ∩ familyPolyLevel ℱ s k).Nonempty := by
  obtain ⟨A, hA, hAdisj, hAG⟩ := (mem_iterDisjointOcc_iff (by omega : 1 ≤ s - 1)).mp hG
  obtain ⟨S, _, hScard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (s - 1)))) (n := k)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  exact ⟨decomposedPoly A S, ⟨A, S, hA, hAdisj, hAG, rfl⟩, ⟨A, S, hA, hAdisj, hScard, rfl⟩⟩

/-- **Observation (Section 4)**: for $2 \le s$ and $G \in \mathcal{F}^{\Box (s - 1)}$,
we have $|\mathcal{W}_G| \ge 2^{s-1}$. -/
theorem encard_familyPolyOfSet_ge {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) {G : Finset α} (hG : G ∈ iterDisjointOcc ℱ (s - 1)) :
    ((2 ^ (s - 1) : ℕ) : ℕ∞) ≤ (familyPolyOfSet ℱ s G).encard := by
  obtain ⟨A, hA, hAdisj, hAG⟩ := (mem_iterDisjointOcc_iff (by omega : 1 ≤ s - 1)).mp hG
  have hsub : Set.range (decomposedPoly A) ⊆ familyPolyOfSet ℱ s G := by
    rintro _ ⟨S, rfl⟩; exact ⟨A, S, hA, hAdisj, hAG, rfl⟩
  calc ((2 ^ (s - 1) : ℕ) : ℕ∞) = (Set.univ : Set (Finset (Fin (s - 1)))).encard := by simp
    _ = (Set.range (decomposedPoly A)).encard := by
        rw [← Set.image_univ, (decomposedPoly_injective hℱ hA hAdisj).encard_image]
    _ ≤ (familyPolyOfSet ℱ s G).encard := Set.encard_le_encard hsub

/-- **Claim 4.3**: if $\mathcal{F}$ has no matching
of size $s$ and $k_1 < k_2 \le s - 1$, then any $f \in \mathcal{W}_{k_1}$ and
$g \in \mathcal{W}_{k_2}$ satisfy $f \cdot g = 0$ pointwise. -/
theorem decomposedPoly_mul_eq_zero_of_card_lt {α : Type*} [DecidableEq α]
    {s k₁ k₂ : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hk : k₁ < k₂)
    {f g : (α → Bool) → ℝ} (hf : f ∈ familyPolyLevel ℱ s k₁)
    (hg : g ∈ familyPolyLevel ℱ s k₂) (x : α → Bool) :
    f x * g x = 0 := by
  obtain ⟨A, S₁, hA, hAdisj, hS₁, rfl⟩ := hf
  obtain ⟨B, S₂, hB, hBdisj, hS₂, rfl⟩ := hg
  let T₁ : Finset (Fin (s - 1)) := Finset.univ \ S₁
  have hT₁_card : T₁.card = (s - 1) - k₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ,
      Fintype.card_fin, hS₁]
  have hS₂_le : k₂ ≤ s - 1 := by
    rw [← hS₂]; exact le_trans (Finset.card_le_univ S₂) (by simp)
  have hex : ∃ i ∈ T₁, ∃ j ∈ S₂, ¬Disjoint (A i) (B j) := by
    by_contra hall
    push Not at hall
    have hinj_of : ∀ {C : Fin (s - 1) → Finset α},
        (∀ r, C r ∈ ℱ) → Pairwise (Function.onFun Disjoint C) → Function.Injective C := by
      intro C hC hCdisj i₁ i₂ hEq
      by_contra hne
      have hd : Disjoint (C i₁) (C i₂) := hCdisj hne
      rw [hEq, Finset.disjoint_self_iff_empty] at hd
      exact hℱ.ne_empty_of_mem (hC i₂) hd
    have hdisj_img : Disjoint (T₁.image A) (S₂.image B) :=
      Finset.disjoint_left.mpr fun _ hXA hXB ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hXA
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hXB
        have hd := hall i hi j hj
        rw [← hEq, Finset.disjoint_self_iff_empty] at hd
        exact hℱ.ne_empty_of_mem (hB j) hd
    let M : Finset (Finset α) := T₁.image A ∪ S₂.image B
    have hM : Finset.IsSetMatching M ℱ := by
      rw [Finset.isSetMatching_iff]
      refine ⟨fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩
      · rcases Finset.mem_union.mp hX with hXA | hXB
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXA; exact hA i
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hXB; exact hB j
      · rcases Finset.mem_union.mp hX with hXA | hXB <;>
          rcases Finset.mem_union.mp hY with hYA | hYB
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hXA
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hYA
          exact hAdisj (fun h ↦ hXY (congrArg A h))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hXA
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hYB
          exact hall i hi j hj
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hXB
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hYA
          exact (hall i hi j hj).symm
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hXB
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hYB
          exact hBdisj (fun h ↦ hXY (congrArg B h))
    have hMcard : s ≤ M.card := by
      rw [Finset.card_union_of_disjoint hdisj_img,
        Finset.card_image_of_injective _ (hinj_of hA hAdisj),
        Finset.card_image_of_injective _ (hinj_of hB hBdisj), hT₁_card, hS₂]
      omega
    have := Finset.le_setMatchingNum_of_isSetMatching hM
    have := hℱ.setMatchingNum_lt
    omega
  obtain ⟨i, hiT₁, j, hjS₂, hnotDisj⟩ := hex
  obtain ⟨a, haA, haB⟩ := Finset.not_disjoint_iff.mp hnotDisj
  have ha1 : a ∈ T₁.biUnion A := Finset.mem_biUnion.mpr ⟨i, hiT₁, haA⟩
  have ha2 : a ∈ S₂.biUnion B := Finset.mem_biUnion.mpr ⟨j, hjS₂, haB⟩
  rw [decomposedPoly_apply, decomposedPoly_apply,
    ← Finset.mul_prod_erase _ _ ha1, ← Finset.mul_prod_erase _ _ ha2]
  have hzero := boolCoord_mul_one_sub a x
  linear_combination (∏ j ∈ S₁.biUnion A, boolCoord j x) *
      (∏ j ∈ (T₁.biUnion A).erase a, (1 - boolCoord j x)) *
      (∏ j ∈ (S₂.biUnion B).erase a, boolCoord j x) *
      (∏ j ∈ (Finset.univ \ S₂).biUnion B, (1 - boolCoord j x)) * hzero

/-- **Claim 4.3 (Inner-Product Form)**:
for $k_1 < k_2$, $\mathcal{W}_{k_1}$ and $\mathcal{W}_{k_2}$ are orthogonal under
$\langle f, g \rangle = \sum_{\bm{x}} f(\bm{x}) g(\bm{x})$. -/
theorem decomposedPoly_innerProd_eq_zero_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {s k₁ k₂ : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hk : k₁ < k₂)
    {f g : (α → Bool) → ℝ} (hf : f ∈ familyPolyLevel ℱ s k₁)
    (hg : g ∈ familyPolyLevel ℱ s k₂) :
    cubeInnerProd f g = 0 := by
  rw [cubeInnerProd_def]
  exact Finset.sum_eq_zero fun x _ ↦ decomposedPoly_mul_eq_zero_of_card_lt hℱ hk hf hg x

private lemma span_innerProd_eq_zero {α : Type*} [Fintype α]
    {U V : Set ((α → Bool) → ℝ)}
    (hUV : ∀ f ∈ U, ∀ g ∈ V, cubeInnerProd f g = 0)
    {f : (α → Bool) → ℝ} (hf : f ∈ Submodule.span ℝ U)
    {g : (α → Bool) → ℝ} (hg : g ∈ Submodule.span ℝ V) :
    cubeInnerProd f g = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    induction hg using Submodule.span_induction with
    | mem v hv => exact hUV u hu v hv
    | zero => simp [cubeInnerProd_def]
    | add _ _ _ _ ih₁ ih₂ =>
      rw [cubeInnerProd_def] at ih₁ ih₂ ⊢
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
    | smul _ _ _ ih =>
      rw [cubeInnerProd_def] at ih ⊢
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ih, mul_zero]
  | zero => simp [cubeInnerProd_def]
  | add _ _ _ _ ih₁ ih₂ =>
    rw [cubeInnerProd_def] at ih₁ ih₂ ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
  | smul _ _ _ ih =>
    rw [cubeInnerProd_def] at ih ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]

private def spanUpTo {α : Type*} (U : ℕ → Submodule ℝ ((α → Bool) → ℝ)) :
    ℕ → Submodule ℝ ((α → Bool) → ℝ)
  | 0 => ⊥
  | m + 1 => spanUpTo U m ⊔ U m

/-- **Equation (6)**:
$$\sum_{k=0}^{s-1} \dim(\mathrm{span}(\mathcal{W}_k)) \le 2^{|V|}.$$ -/
theorem sum_finrank_span_familyPolyLevel_le {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) :
    ∑ k ∈ Finset.range s,
      Module.finrank ℝ (Submodule.span ℝ (familyPolyLevel ℱ s k)) ≤ 2 ^ Fintype.card α := by
  let U : ℕ → Submodule ℝ ((α → Bool) → ℝ) := fun k ↦ Submodule.span ℝ (familyPolyLevel ℱ s k)
  have horth : ∀ i j, i ≠ j → ∀ f ∈ U i, ∀ g ∈ U j, cubeInnerProd f g = 0 := by
    intro i j hij f hf g hg
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact span_innerProd_eq_zero
        (fun u hu v hv ↦ decomposedPoly_innerProd_eq_zero_of_card_lt hℱ hlt hu hv) hf hg
    · have h0 := span_innerProd_eq_zero
        (fun u hu v hv ↦ decomposedPoly_innerProd_eq_zero_of_card_lt hℱ hgt hu hv) hg hf
      simpa only [cubeInnerProd_def, mul_comm] using h0
  have hsum_eq : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, Module.finrank ℝ (U k) = Module.finrank ℝ (spanUpTo U m) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, spanUpTo]
      exact (finrank_bot ℝ ((α → Bool) → ℝ)).symm
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, spanUpTo]
      have hdisj : Disjoint (spanUpTo U m) (U m) := by
        rw [Submodule.disjoint_def]
        intro f hf1 hf2
        have hmem : ∀ r : ℕ, r ≤ m → ∀ x ∈ spanUpTo U r, cubeInnerProd x f = 0 := by
          intro r
          induction r with
          | zero =>
            intro _ x hx
            simp only [spanUpTo, Submodule.mem_bot] at hx
            subst hx
            simp [cubeInnerProd_def]
          | succ r ihr =>
            intro hrm x hx
            rw [spanUpTo, Submodule.mem_sup] at hx
            obtain ⟨y, hy, z, hz, rfl⟩ := hx
            have h1 := ihr (by omega) y hy
            have h2 := horth r m (by omega) z hz f hf2
            rw [cubeInnerProd_def] at h1 h2 ⊢
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
        exact (cubeInnerProd_self_eq_zero_iff f).mp (hmem m le_rfl f hf1)
      let φ : (spanUpTo U m × U m) →ₗ[ℝ] ↥(spanUpTo U m ⊔ U m) :=
        { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun _ _ ↦ by ext; dsimp; ring
          map_smul' := fun _ _ ↦ by ext; dsimp; ring }
      have hbij : Function.Bijective φ :=
        ⟨fun p q hEq ↦ by
          have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hEq
          have hsub : p.1.1 - q.1.1 = q.2.1 - p.2.1 :=
            sub_eq_sub_iff_add_eq_add.mpr (hval.trans (add_comm _ _))
          have h0 : p.1.1 - q.1.1 = 0 := Submodule.disjoint_def.mp hdisj _
            (Submodule.sub_mem _ p.1.2 q.1.2) (hsub ▸ Submodule.sub_mem _ q.2.2 p.2.2)
          exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
            (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm),
         fun y ↦ let ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp y.2;
           ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩⟩
      simpa [Module.finrank_prod] using (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [hsum_eq s]
  calc Module.finrank ℝ (spanUpTo U s)
      ≤ Module.finrank ℝ (⊤ : Submodule ℝ ((α → Bool) → ℝ)) := Submodule.finrank_mono le_top
    _ = Module.finrank ℝ ((α → Bool) → ℝ) := finrank_top ℝ _
    _ = Fintype.card (α → Bool) := Module.finrank_pi ℝ
    _ = 2 ^ Fintype.card α := by simp

/-- **Claim 4.4**: for distinct $G_1, G_2 \in \mathcal{G}$,
$\mathcal{W}_{G_1} \cap \mathcal{W}_{G_2} = \emptyset$. -/
theorem disjoint_familyPolyOfSet {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {s : ℕ} {G₁ G₂ : Finset α} (hG : G₁ ≠ G₂) :
    Disjoint (familyPolyOfSet ℱ s G₁) (familyPolyOfSet ℱ s G₂) := by
  rw [Set.disjoint_left]
  rintro f ⟨A₁, S₁, _, hA₁disj, hG₁, rfl⟩ ⟨A₂, S₂, _, hA₂disj, hG₂, hEq⟩
  obtain ⟨hd₁, hu₁⟩ := decomposedPoly_partition A₁ S₁ hA₁disj
  obtain ⟨hd₂, hu₂⟩ := decomposedPoly_partition A₂ S₂ hA₂disj
  let X : Finset α → Finset α := fun G ↦ if G = G₁ then S₁.biUnion A₁ else S₂.biUnion A₂
  let Y : Finset α → Finset α := fun G ↦
    if G = G₁ then (Finset.univ \ S₁).biUnion A₁ else (Finset.univ \ S₂).biUnion A₂
  have hli := linearIndependent_mixedProd_of_disjoint (𝒢 := ({G₁, G₂} : Finset (Finset α)))
    (X := X) (Y := Y)
    (fun G hGmem ↦ by
      rcases Finset.mem_insert.mp hGmem with rfl | hG₂mem
      · simp [X, Y, hd₁]
      · rw [Finset.mem_singleton.mp hG₂mem]; simp [X, Y, hG.symm, hd₂])
    (fun G hGmem ↦ by
      rcases Finset.mem_insert.mp hGmem with rfl | hG₂mem
      · simp [X, Y, hu₁, hG₁]
      · rw [Finset.mem_singleton.mp hG₂mem]; simp [X, Y, hG.symm, hu₂, hG₂])
  let g₁ : ({G₁, G₂} : Finset (Finset α)) := ⟨G₁, Finset.mem_insert_self G₁ {G₂}⟩
  let g₂ : ({G₁, G₂} : Finset (Finset α)) :=
    ⟨G₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self G₂)⟩
  have hprod_eq : mixedProd (X g₁.1) (Y g₁.1) = mixedProd (X g₂.1) (Y g₂.1) := by
    simp only [g₁, g₂, X, Y, ↓reduceIte, hG.symm]; exact hEq
  exact hG (congrArg Subtype.val (hli.injective hprod_eq))

/-- **Claim 4.5**: choosing one polynomial
$w_{k, G} \in \mathcal{W}_G \cap \mathcal{W}_k$ for each $G \in \mathcal{G}$ and
$k \in \{0, 1, \dots, s - 1\}$, the resulting collection $\{w_{k, G}\}$ is linearly independent. -/
theorem linearIndependent_chosen_decomposedPoly {α : Type*} [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (𝒢 : Finset (Finset α))
    (w : Fin s → 𝒢 → (α → Bool) → ℝ)
    (hw_mem : ∀ (k : Fin s) (G : 𝒢),
      w k G ∈ familyPolyOfSet ℱ s G.1 ∩ familyPolyLevel ℱ s k.1) :
    LinearIndependent ℝ (fun p : Fin s × 𝒢 ↦ w p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have horth_pt : ∀ (k₁ k₂ : Fin s), k₁ ≠ k₂ → ∀ (G₁ G₂ : 𝒢) (x : α → Bool),
      w k₁ G₁ x * w k₂ G₂ x = 0 := by
    intro k₁ k₂ hk G₁ G₂ x
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
    · exact decomposedPoly_mul_eq_zero_of_card_lt hℱ hlt (hw_mem k₁ G₁).2 (hw_mem k₂ G₂).2 x
    · rw [mul_comm]
      exact decomposedPoly_mul_eq_zero_of_card_lt hℱ hgt (hw_mem k₂ G₂).2 (hw_mem k₁ G₁).2 x
  have hlevel_zero : ∀ k : Fin s, ∑ G : 𝒢, c (k, G) • w k G = 0 := by
    intro k₀
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hx := congrFun hsum x
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hx
    let S₀ : ℝ := ∑ G : 𝒢, c (k₀, G) * w k₀ G x
    have hmul0 : S₀ * (∑ k : Fin s, ∑ G : 𝒢, c (k, G) * w k G x) = 0 := by rw [hx, mul_zero]
    have hcross : ∀ k ∈ (Finset.univ : Finset (Fin s)),
        S₀ * (∑ G : 𝒢, c (k, G) * w k G x) = if k = k₀ then S₀ ^ 2 else 0 := by
      intro k _
      split_ifs with hkk₀
      · subst hkk₀; ring
      · dsimp [S₀]; rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun G₁ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun G₂ _ ↦ ?_
        have h0 := horth_pt k₀ k (Ne.symm hkk₀) G₁ G₂ x
        linear_combination c (k₀, G₁) * c (k, G₂) * h0
    rw [Finset.mul_sum, Finset.sum_congr rfl hcross, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ k₀)] at hmul0
    exact sq_eq_zero_iff.mp hmul0
  rintro ⟨k, G⟩
  have hex : ∀ H : 𝒢, ∃ p : Finset α × Finset α,
      Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = H.1 ∧ w k H = mixedProd p.1 p.2 := fun H ↦ by
    obtain ⟨A, S, _, hAdisj, hH, hw⟩ := (hw_mem k H).1
    obtain ⟨hd, hu⟩ := decomposedPoly_partition A S hAdisj
    exact ⟨⟨S.biUnion A, (Finset.univ \ S).biUnion A⟩, hd, hu.trans hH, hw⟩
  let p : Finset α → Finset α × Finset α :=
    fun H ↦ if h : H ∈ 𝒢 then Classical.choose (hex ⟨H, h⟩) else ⟨∅, ∅⟩
  have hp : ∀ H : 𝒢, p H.1 = Classical.choose (hex H) := fun H ↦ dite_eq_left H.2
  have hli_G := linearIndependent_mixedProd_of_disjoint (𝒢 := 𝒢)
    (X := fun H ↦ (p H).1) (Y := fun H ↦ (p H).2)
    (fun H hH ↦ hp ⟨H, hH⟩ ▸ (Classical.choose_spec (hex ⟨H, hH⟩)).1)
    (fun H hH ↦ hp ⟨H, hH⟩ ▸ (Classical.choose_spec (hex ⟨H, hH⟩)).2.1)
  have hsum_G : ∑ H : 𝒢, c (k, H) • mixedProd (p H.1).1 (p H.1).2 = 0 := by
    simp_rw [fun H : 𝒢 ↦ hp H ▸ (Classical.choose_spec (hex H)).2.2.symm]
    exact hlevel_zero k
  exact Fintype.linearIndependent_iff.mp hli_G (fun H ↦ c (k, H)) hsum_G G

/-- **Observation (Section 4)**: for any $s$-saturated family $\mathcal{F} \subseteq 2^V$
($s \ge 1$), the family $\mathcal{G} = \mathcal{F}^{\Box (s - 1)}$ satisfies
$s \cdot |\mathcal{G}| \le 2^{|V|}$. -/
theorem card_iterDisjointOcc_mul_le_two_pow {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 1 ≤ s) :
    s * (iterDisjointOcc ℱ (s - 1)).card ≤ 2 ^ Fintype.card α := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs2
  · simp [iterDisjointOcc_zero]
  · let 𝒢 : Finset (Finset α) := iterDisjointOcc ℱ (s - 1)
    have hex_rep : ∀ (k : Fin s) (G : 𝒢),
        ∃ w : (α → Bool) → ℝ, w ∈ familyPolyOfSet ℱ s G.1 ∩ familyPolyLevel ℱ s k.1 :=
      fun k G ↦ familyPolyOfSet_inter_familyPolyLevel_nonempty (by omega) (by omega) G.2
    let w : Fin s → 𝒢 → (α → Bool) → ℝ := fun k G ↦ Classical.choose (hex_rep k G)
    have hli := linearIndependent_chosen_decomposedPoly hℱ 𝒢 w
      (fun k G ↦ Classical.choose_spec (hex_rep k G))
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Module.finrank_pi,
      Fintype.card_fun, Fintype.card_bool] using hli.fintype_card_le_finrank

private lemma card_le_card_ground_of_isSetMatching {α : Type*} [Fintype α]
    {ℳ ℱ : Finset (Finset α)} (hempty : ∅ ∉ ℱ) (hℳ : Finset.IsSetMatching ℳ ℱ) :
    ℳ.card ≤ Fintype.card α := by
  classical
  rw [Finset.isSetMatching_iff] at hℳ
  have hbi : (ℳ.biUnion id).card = ∑ A ∈ ℳ, A.card :=
    Finset.card_biUnion fun A hA B hB hne ↦ hℳ.2 A hA B hB hne
  have hge : ℳ.card ≤ ∑ A ∈ ℳ, A.card := by
    calc ℳ.card = ∑ _ ∈ ℳ, 1 := by simp
      _ ≤ ∑ A ∈ ℳ, A.card := Finset.sum_le_sum fun A hA ↦
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
              fun h0 ↦ hempty (h0 ▸ hℳ.1 hA))
  exact hge.trans (hbi ▸ Finset.card_le_univ _)

private lemma eq_univ_erase_empty_of_isMatchingSaturated {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hsn : Fintype.card α + 2 ≤ s) :
    ℱ = Finset.univ.erase ∅ := by
  ext A
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun hA ↦ hℱ.ne_empty_of_mem hA, fun hAne ↦ ?_⟩
  by_contra hAnot
  obtain ⟨M, hM, hMcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum (insert A ℱ)
  have hle : s ≤ M.card := hMcard ▸ (isMatchingSaturated_iff.mp hℱ).2.2 A hAne hAnot
  have hMle : M.card ≤ Fintype.card α :=
    card_le_card_ground_of_isSetMatching (by simp [hAne.symm, hℱ.empty_notMem]) hM
  omega

/-- **Theorem 1.1** (`Improved_bound_on_s-saturated_families.tex:143-148`,
Bucič–Letzter–Sudakov–Tran 2018): every
$s$-saturated set family $\mathcal{F} \subseteq 2^V$ with $2 \le s \le 2^{|V|}$ satisfies
$$|\mathcal{F}| \ge \left(1 - \frac{1}{s}\right) \cdot 2^{|V|}.$$ -/
theorem card_ge_blst_2018 {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) (hsn : s ≤ 2 ^ Fintype.card α) :
    (1 - 1 / (s : ℝ)) * (2 : ℝ) ^ Fintype.card α ≤ (ℱ.card : ℝ) := by
  by_cases hsn1 : s ≤ Fintype.card α + 1
  · let 𝒢 : Finset (Finset α) := iterDisjointOcc ℱ (s - 1)
    have hcard_le : (s : ℝ) * (𝒢.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
      exact_mod_cast card_iterDisjointOcc_mul_le_two_pow hℱ (by omega)
    have hF_add_𝒢 : (ℱ.card : ℝ) + (𝒢.card : ℝ) = (2 : ℝ) ^ Fintype.card α := by
      exact_mod_cast show ℱ.card + 𝒢.card = 2 ^ Fintype.card α by
        dsimp [𝒢]
        rw [← hℱ.compls_compl_eq hs hsn1, Finset.card_compls, Finset.compl_eq_univ_sdiff,
          Finset.card_sdiff_of_subset (Finset.subset_univ ℱ), Finset.card_univ,
          Fintype.card_finset, add_comm, Nat.sub_add_cancel (by simpa using ℱ.card_le_univ)]
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have h1 : (1 - 1 / (s : ℝ)) * (s : ℝ) = (s : ℝ) - 1 := by field_simp
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    nlinarith
  · have hsn2 : Fintype.card α + 2 ≤ s := by omega
    have hFeq : ℱ = Finset.univ.erase ∅ := eq_univ_erase_empty_of_isMatchingSaturated hℱ hsn2
    have hcard : ℱ.card = 2 ^ Fintype.card α - 1 := by
      rw [hFeq, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]
    have hpow_ge : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_pow _ _ (by norm_num)
    have hcard_real : (ℱ.card : ℝ) = (2 : ℝ) ^ Fintype.card α - 1 := by
      rw [hcard, Nat.cast_sub hpow_ge]
      push_cast
      rfl
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hdiv_ge : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card α / (s : ℝ) :=
      (one_le_div hs_pos).mpr (by exact_mod_cast hsn)
    rw [hcard_real, sub_mul, one_mul, one_div_mul_eq_div]
    linarith

/-- Sharp converse to `card_ge_blst_2018`: whenever $2^{|V|} < s$, the family
$\mathcal{F} = 2^V \setminus \{\emptyset\}$ is $s$-saturated yet strictly violates
$|\mathcal{F}| \ge (1 - 1/s) \cdot 2^{|V|}$. -/
theorem not_card_ge_blst_2018_of_two_pow_lt {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 2 ^ Fintype.card α < s) :
    let ℱ : Finset (Finset α) := Finset.univ.erase ∅
    IsMatchingSaturated s ℱ ∧
      (ℱ.card : ℝ) < (1 - 1 / (s : ℝ)) * (2 : ℝ) ^ Fintype.card α := by
  intro ℱ
  refine ⟨?_, ?_⟩
  · rw [isMatchingSaturated_iff]
    refine ⟨Finset.notMem_erase ∅ _, ?_, ?_⟩
    · obtain ⟨ℳ, hℳmatch, hℳcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum ℱ
      have hle := card_le_card_ground_of_isSetMatching (Finset.notMem_erase ∅ _) hℳmatch
      have hlt : Fintype.card α < 2 ^ Fintype.card α := Nat.lt_two_pow_self
      omega
    · intro A hAne hAnot
      exact False.elim (hAnot (Finset.mem_erase.mpr ⟨hAne, Finset.mem_univ A⟩))
  · have hcard : ℱ.card = 2 ^ Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]
    have hpow_ge : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_pow _ _ (by norm_num)
    have hcard_real : (ℱ.card : ℝ) = (2 : ℝ) ^ Fintype.card α - 1 := by
      rw [hcard, Nat.cast_sub hpow_ge]
      push_cast
      rfl
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hdiv_lt : (2 : ℝ) ^ Fintype.card α / (s : ℝ) < 1 :=
      (div_lt_one hs_pos).mpr (by exact_mod_cast hs)
    rw [hcard_real, sub_mul, one_mul, one_div_mul_eq_div]
    linarith

end PolynomialFamilies

end Papers.arxiv_2603_18948
