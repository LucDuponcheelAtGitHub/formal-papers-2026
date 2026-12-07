module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele and Vicent Pérez-Calabuig,
   "On a Cauchy theorem for finite skew braces", arXiv:2602.22080 (arXiv:2602.22080v2),
   https://arxiv.org/abs/2602.22080v2 (2026). Public domain dedication under CC0 1.0 Universal
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (Section 4(b)
   of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.SkewBrace.TwoSided
public import Papers.arxiv_2602_22080.Preliminaries

/-!
# Cauchy's Theorem for Finite Two-Sided Skew Braces

This module formalizes Section 3 and Theorem A of Marco Damele and Vicent Pérez-Calabuig,
*"On a Cauchy theorem for finite skew braces"*, `arXiv:2602.22080v2` (2026),
`https://arxiv.org/abs/2602.22080v2`.

Working in `namespace Papers.arxiv_2602_22080`, we establish:

1. **Multiplicative centralizer and center subbraces**: in any (not necessarily finite) two-sided
   skew left brace $B$, for each $a \in B$ the multiplicative centralizer
   $\mathrm{C}_{(B, \cdot)}(a)$ forms a subbrace `centralizerSubbrace a`, and their intersection
   $\mathrm{Z}(B, \cdot) = \bigcap_{a \in B} \mathrm{C}_{(B, \cdot)}(a)$ forms the multiplicative
   center subbrace `mulCenterSubbrace B`.
2. **Two-sided sum-product expansions and mutual centralization**: for all $a, b, c, d \in B$ in a
   two-sided skew left brace $B$,
   $(a + b)(c + d) = a c + (b \ast^{\mathrm{opp}} c) + (a \ast d) + b d
     = a c + (a \ast d) + (b \ast^{\mathrm{opp}} c) + b d$,
   whence $B^2$ (`SkewLeftBrace.squareIdeal B`) and $(B^{\mathrm{opp}})^2$
   (`SkewLeftBrace.oppSquareIdeal B`) centralize each other in $(B, +)$.
3. **Simplicity dichotomy for finite two-sided skew braces**: every finite simple two-sided skew
   left brace is either trivial or almost trivial.
4. **Star-square ideal of $B^2 \cap (B^{\mathrm{opp}})^2$**: for $I = B^2 \cap (B^{\mathrm{opp}})^2$
   in any two-sided skew left brace $B$, the star subgroup $I \ast I$ underlies a two-sided ideal
   `interSquareStarIdeal B` contained in $I$.
5. **Cauchy's theorem for finite two-sided skew braces**: every finite two-sided skew left brace $B$
   satisfies `HasCauchyProperty`—for every prime divisor $p$ of $|B|$ there exists a subbrace
   $S \le B$ of cardinality $|S| = p$.
6. **Non-vacuity witness**: the product two-sided skew brace
   `ZMod8TwoSidedBrace × TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))` of order $48$ is
   finite, nontrivial, neither trivial nor almost trivial, non-abelian in both $(B, +)$ and
   $(B, \cdot)$, and possesses subbraces of prime orders $2$ and $3$.

## Main declarations

- `Papers.arxiv_2602_22080.centralizerSubbrace`,
  `Papers.arxiv_2602_22080.exists_subbrace_toSubgroup_eq_centralizer`,
  `Papers.arxiv_2602_22080.mulCenterSubbrace`: multiplicative centralizer and center subbraces in
  a two-sided skew brace.
- `Papers.arxiv_2602_22080.add_mul_add_eq_add_starOpp_add_star_add`,
  `Papers.arxiv_2602_22080.add_mul_add_eq_add_star_add_starOpp_add`,
  `Papers.arxiv_2602_22080.starOpp_add_star_eq_star_add_starOpp`,
  `Papers.arxiv_2602_22080.add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal`: two-sided
  sum-product expansions and mutual centralization of $B^2$ and $(B^{\mathrm{opp}})^2$.
- `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_isTwoSided`: simplicity
  dichotomy for finite two-sided skew braces.
- `Papers.arxiv_2602_22080.interSquareStarIdeal`,
  `Papers.arxiv_2602_22080.exists_ideal_toAddSubgroup_eq_starSubgroup_interSquare`: ideal
  structure of $I \ast I$ for $I = B^2 \cap (B^{\mathrm{opp}})^2$.
- `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isTwoSided`,
  `Papers.arxiv_2602_22080.hasCauchyProperty_of_isTwoSided`,
  `Papers.arxiv_2602_22080.exists_nontrivial_nonAbelian_isTwoSided_cauchy_witness`: Cauchy's
  theorem for finite two-sided skew braces and order-$48$ non-abelian witness.

## Source correspondence

- `main2.tex` (`arXiv:2602.22080v2`, Section 1 and Section 3):
  - `\label{lema:centralsubbrace}` (Lemma 3.1):
    `Papers.arxiv_2602_22080.mul_sub_eq_sub_mul_of_comm`,
    `Papers.arxiv_2602_22080.centralizerSubbrace`,
    `Papers.arxiv_2602_22080.centralizerSubbrace_def`,
    `Papers.arxiv_2602_22080.mem_centralizerSubbrace_iff`,
    `Papers.arxiv_2602_22080.toSubgroup_centralizerSubbrace`,
    `Papers.arxiv_2602_22080.exists_subbrace_toSubgroup_eq_centralizer`,
    `Papers.arxiv_2602_22080.mulCenterSubbrace`,
    `Papers.arxiv_2602_22080.mulCenterSubbrace_def`,
    `Papers.arxiv_2602_22080.mem_mulCenterSubbrace_iff`,
    `Papers.arxiv_2602_22080.toSubgroup_mulCenterSubbrace`.
  - `\label{eq:int-aut-mult}` (Equation (7) and ideal promotion of characteristic additive
    subgroups): `SkewLeftBrace.conj_add`, `SkewLeftBrace.conjEquiv`,
    `SkewLeftBrace.Subbrace.isIdeal_ofCharacteristicAddSubgroup`,
    `SkewLeftBrace.Ideal.ofCharacteristicAddSubgroup` (imported from
    `PaperLib.Algebra.SkewBrace.TwoSided`).
  - `\label{eq:dist1}` (Equation (8)):
    `Papers.arxiv_2602_22080.add_mul_add_eq_add_starOpp_add_star_add`.
  - `\label{eq:dist2}` (Equation (9)):
    `Papers.arxiv_2602_22080.add_mul_add_eq_add_star_add_starOpp_add`,
    `Papers.arxiv_2602_22080.starOpp_add_star_eq_star_add_starOpp`,
    `Papers.arxiv_2602_22080.add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal`.
  - `\label{lema:simplicity}` (Lemma 3.2):
    `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_isTwoSided`.
  - `\label{Lemma: M*M}` (Lemma 3.3):
    `Papers.arxiv_2602_22080.lambdaFun_mem_starSubgroup_interSquare`,
    `Papers.arxiv_2602_22080.isIdeal_ofLambdaInvariant_starSubgroup_interSquare`,
    `Papers.arxiv_2602_22080.interSquareStarIdeal`,
    `Papers.arxiv_2602_22080.interSquareStarIdeal_def`,
    `Papers.arxiv_2602_22080.toAddSubgroup_interSquareStarIdeal`,
    `Papers.arxiv_2602_22080.mem_interSquareStarIdeal_iff`,
    `Papers.arxiv_2602_22080.interSquareStarIdeal_le`,
    `Papers.arxiv_2602_22080.exists_ideal_toAddSubgroup_eq_starSubgroup_interSquare`.
  - `\label{teo:two-sided}` (Theorem A):
    `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isTwoSided`,
    `Papers.arxiv_2602_22080.hasCauchyProperty_of_isTwoSided`,
    `Papers.arxiv_2602_22080.exists_nontrivial_nonAbelian_isTwoSided_cauchy_witness`.

## Formalization Notes

None (note only a minor typographical slip in the proof of Lemma 3.3 on lines 317–318 of
`main2.tex`, where $b^{-1}(a \ast c)b$ is written on the left-hand side and $b(\cdots)b^{-1}$ on
the right-hand side; multiplicative normality holds for every $b \in B$ via `conjEquiv b`).
-/

@[expose] public section

namespace Papers.arxiv_2602_22080

open SkewLeftBrace PaperLib PaperLib.SkewLeftBrace

/-! ### 1. Multiplicative Centralizer and Center Subbraces -/

section CentralizerAndCenter

variable {B : Type*} [SkewLeftBrace B]

/-- In a two-sided skew left brace $B$, if $b$ and $c$ commute multiplicatively with $a$, then
$b - c$ commutes multiplicatively with $a$. -/
theorem mul_sub_eq_sub_mul_of_comm [IsTwoSided B] {a b c : B}
    (hb : a * b = b * a) (hc : a * c = c * a) :
    a * (b - c) = (b - c) * a := by
  rw [SkewLeftBrace.mul_sub, hb, hc, SkewLeftBrace.sub_mul]

/-- In a two-sided skew left brace $B$, the multiplicative centralizer
$\mathrm{C}_{(B, \cdot)}(a) = \{x \in B \mid a \cdot x = x \cdot a\}$ of an element $a \in B$
forms a subbrace of $B$. -/
def centralizerSubbrace [IsTwoSided B] (a : B) : Subbrace B where
  carrier := {x : B | a * x = x * a}
  zero_mem' := by rw [Set.mem_ofPred_eq, SkewLeftBrace.mul_zero, SkewLeftBrace.zero_mul]
  add_mem' {b c} hb hc := by
    rw [Set.mem_ofPred_eq] at hb hc ⊢
    have hneg : a * (-c) = (-c) * a := by
      have h0 := mul_sub_eq_sub_mul_of_comm (a := a) (b := 0) (c := c)
        (by rw [SkewLeftBrace.mul_zero, SkewLeftBrace.zero_mul]) hc
      rwa [zero_sub] at h0
    have hsub := mul_sub_eq_sub_mul_of_comm hb hneg
    rwa [sub_neg_eq_add] at hsub
  neg_mem' {b} hb := by
    rw [Set.mem_ofPred_eq] at hb ⊢
    have h0 := mul_sub_eq_sub_mul_of_comm (a := a) (b := 0) (c := b)
      (by rw [SkewLeftBrace.mul_zero, SkewLeftBrace.zero_mul]) hb
    rwa [zero_sub] at h0
  mul_mem' {b c} hb hc := by
    rw [Set.mem_ofPred_eq] at hb hc ⊢
    rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]
  inv_mem' {b} hb := by
    rw [Set.mem_ofPred_eq] at hb ⊢
    calc
      a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by group
      _ = b⁻¹ * (a * b) * b⁻¹ := by rw [hb]
      _ = b⁻¹ * a := by group

/-- Definitional expansion of `centralizerSubbrace`. -/
theorem centralizerSubbrace_def [IsTwoSided B] (a : B) :
    centralizerSubbrace a =
      { carrier := {x : B | a * x = x * a}
        zero_mem' := (centralizerSubbrace a).zero_mem'
        add_mem' := (centralizerSubbrace a).add_mem'
        neg_mem' := (centralizerSubbrace a).neg_mem'
        mul_mem' := (centralizerSubbrace a).mul_mem'
        inv_mem' := (centralizerSubbrace a).inv_mem' } :=
  rfl

/-- An element $x \in B$ belongs to `centralizerSubbrace a` if and only if $a \cdot x = x \cdot a$.
-/
@[simp, grind =]
theorem mem_centralizerSubbrace_iff [IsTwoSided B] {a x : B} :
    x ∈ centralizerSubbrace a ↔ a * x = x * a :=
  Iff.rfl

/-- The underlying multiplicative subgroup of `centralizerSubbrace a` is
`Subgroup.centralizer {a}`. -/
@[simp, grind =]
theorem toSubgroup_centralizerSubbrace [IsTwoSided B] (a : B) :
    (centralizerSubbrace a).toSubgroup = Subgroup.centralizer {a} := by
  ext x
  rw [Subbrace.mem_toSubgroup, mem_centralizerSubbrace_iff, Subgroup.mem_centralizer_iff]
  simp

/-- In any two-sided skew left brace $B$, the multiplicative centralizer `Subgroup.centralizer {a}`
is the underlying multiplicative subgroup of a subbrace of $B$. -/
theorem exists_subbrace_toSubgroup_eq_centralizer [IsTwoSided B] (a : B) :
    ∃ S : Subbrace B, S.toSubgroup = Subgroup.centralizer {a} :=
  ⟨centralizerSubbrace a, toSubgroup_centralizerSubbrace a⟩

variable (B) in
/-- The **multiplicative center subbrace** $\mathrm{Z}(B, \cdot) = \bigcap_{a \in B}
\mathrm{C}_{(B, \cdot)}(a)$ of a two-sided skew left brace $B$. -/
def mulCenterSubbrace [IsTwoSided B] : Subbrace B :=
  ⨅ a : B, centralizerSubbrace a

variable (B) in
/-- Definitional expansion of `mulCenterSubbrace`. -/
theorem mulCenterSubbrace_def [IsTwoSided B] :
    mulCenterSubbrace B = ⨅ a : B, centralizerSubbrace a :=
  rfl

/-- Membership in `mulCenterSubbrace B` coincides with membership in `Subgroup.center B`. -/
@[simp, grind =]
theorem mem_mulCenterSubbrace_iff [IsTwoSided B] {x : B} :
    x ∈ mulCenterSubbrace B ↔ x ∈ Subgroup.center B := by
  rw [mulCenterSubbrace_def, ← sInf_range, Subbrace.mem_sInf, Set.forall_mem_range]
  simp only [mem_centralizerSubbrace_iff, Subgroup.mem_center_iff]

/-- The underlying multiplicative subgroup of `mulCenterSubbrace B` is `Subgroup.center B`. -/
@[simp, grind =]
theorem toSubgroup_mulCenterSubbrace [IsTwoSided B] :
    (mulCenterSubbrace B).toSubgroup = Subgroup.center B := by
  ext x
  rw [Subbrace.mem_toSubgroup, mem_mulCenterSubbrace_iff]

end CentralizerAndCenter

/-! ### 2. Sum-Product Identities and Mutual Additive Centralization -/

section SumProductAndCentralization

variable {B : Type*} [SkewLeftBrace B]

/-- First two-sided sum-product expansion: in a two-sided skew left brace $B$, expanding first on
the left and then on the right gives
$(a + b) \cdot (c + d) = a \cdot c + (b \ast^{\mathrm{opp}} c) + (a \ast d) + b \cdot d$. -/
theorem add_mul_add_eq_add_starOpp_add_star_add [IsTwoSided B] (a b c d : B) :
    (a + b) * (c + d) = a * c + starOpp b c + star a d + b * d := by
  rw [SkewLeftBrace.mul_add, SkewLeftBrace.add_mul, SkewLeftBrace.add_mul, starOpp_apply,
    star_apply]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc]

/-- Second two-sided sum-product expansion: in a two-sided skew left brace $B$, expanding first on
the right and then on the left gives
$(a + b) \cdot (c + d) = a \cdot c + (a \ast d) + (b \ast^{\mathrm{opp}} c) + b \cdot d$. -/
theorem add_mul_add_eq_add_star_add_starOpp_add [IsTwoSided B] (a b c d : B) :
    (a + b) * (c + d) = a * c + star a d + starOpp b c + b * d := by
  rw [SkewLeftBrace.add_mul, SkewLeftBrace.mul_add, SkewLeftBrace.mul_add, star_apply,
    starOpp_apply]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc]

/-- In a two-sided skew left brace $B$, every opposite star product $b \ast^{\mathrm{opp}} c$
commutes additively with every star product $a \ast d$. -/
theorem starOpp_add_star_eq_star_add_starOpp [IsTwoSided B] (a b c d : B) :
    starOpp b c + star a d = star a d + starOpp b c := by
  have h := (add_mul_add_eq_add_starOpp_add_star_add a b c d).symm.trans
    (add_mul_add_eq_add_star_add_starOpp_add a b c d)
  have h1 := add_right_cancel h
  rw [add_assoc, add_assoc] at h1
  exact add_left_cancel h1

private def addCentralizerSubgroup (z : B) : AddSubgroup B where
  carrier := {w : B | w + z = z + w}
  zero_mem' := by rw [Set.mem_ofPred_eq, zero_add, add_zero]
  add_mem' {u v} hu hv := by
    change u + v + z = z + (u + v)
    rw [add_assoc, hv, ← add_assoc, hu, add_assoc]
  neg_mem' {u} hu := by
    rw [Set.mem_ofPred_eq] at hu
    change -u + z = z + -u
    apply add_left_cancel (a := u)
    rw [← add_assoc, add_neg_cancel, zero_add, ← add_assoc, hu, add_assoc, add_neg_cancel,
      add_zero]

/-- In any two-sided skew left brace $B$, the ideals $B^2$ (`SkewLeftBrace.squareIdeal B`) and
$(B^{\mathrm{opp}})^2$ (`SkewLeftBrace.oppSquareIdeal B`) centralize each other in $(B, +)$. -/
theorem add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal [IsTwoSided B] {x y : B}
    (hx : x ∈ squareIdeal B) (hy : y ∈ oppSquareIdeal B) : x + y = y + x := by
  have hopp_comm : ∀ a d : B, y + star a d = star a d + y := fun a d ↦ by
    have hle : (oppSquareIdeal B).toAddSubgroup ≤ addCentralizerSubgroup (star a d) := by
      rw [toAddSubgroup_oppSquareIdeal, starOppSubgroup_le_iff]
      intro b _ c _
      exact starOpp_add_star_eq_star_add_starOpp a b c d
    exact hle hy
  have hsq_le : (squareIdeal B).toAddSubgroup ≤ addCentralizerSubgroup y := by
    rw [toAddSubgroup_squareIdeal, starSubgroup_le_iff]
    intro a _ d _
    exact (hopp_comm a d).symm
  exact hsq_le hx

end SumProductAndCentralization

/-! ### 3. Simplicity Dichotomy for Finite Two-Sided Skew Braces -/

section Simplicity

variable {B : Type*} [SkewLeftBrace B]

/-- Every finite simple two-sided skew left brace is either trivial or almost trivial. -/
theorem isTrivial_or_isAlmostTrivial_of_isSimple_of_isTwoSided [Finite B] [IsTwoSided B]
    (hB : IsSimple B) : IsTrivial B ∨ IsAlmostTrivial B := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnotT, hnotAT⟩
  have hsq_ne : squareIdeal B ≠ ⊥ := mt isTrivial_iff_squareIdeal_eq_bot.mpr hnotT
  have hopp_ne : oppSquareIdeal B ≠ ⊥ := mt isAlmostTrivial_iff_oppSquareIdeal_eq_bot.mpr hnotAT
  have hsq_top : squareIdeal B = ⊤ := (hB.eq_bot_or_eq_top (squareIdeal B)).resolve_left hsq_ne
  have hopp_top : oppSquareIdeal B = ⊤ :=
    (hB.eq_bot_or_eq_top (oppSquareIdeal B)).resolve_left hopp_ne
  have hcomm : ∀ x y : B, x + y = y + x := fun x y ↦
    add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal
      (hsq_top.symm ▸ Ideal.mem_top x) (hopp_top.symm ▸ Ideal.mem_top y)
  have : Nontrivial B := hB.nontrivial
  exact (squareIdeal_lt_top_of_isTwoSided_of_addComm hcomm).ne hsq_top

end Simplicity

/-! ### 4. Star-Square Ideal of $B^2 \cap (B^{\mathrm{opp}})^2$ -/

section InterSquareStarIdeal

variable {B : Type*} [SkewLeftBrace B]

/-- For $I = B^2 \cap (B^{\mathrm{opp}})^2$ in any skew left brace $B$, the star subgroup
$I \ast I$ is invariant under $\lambda_b$ for every $b \in B$. -/
theorem lambdaFun_mem_starSubgroup_interSquare (b : B) {x : B}
    (hx : x ∈ starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
      ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)) :
    lambdaFun b x ∈ starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
      ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B) := by
  let I : Ideal B := squareIdeal B ⊓ oppSquareIdeal B
  let L : AddSubgroup B := starSubgroup (I : Set B) (I : Set B)
  have hle : L ≤ L.comap (lambdaAddAut b).toAddMonoidHom := by
    rw [starSubgroup_le_iff]
    intro a ha c hc
    change lambdaFun b (star a c) ∈ L
    rw [lambdaFun_star]
    exact star_mem_starSubgroup (I.mul_conj_mem ha b) (I.lambdaFun_mem b hc)
  exact hle hx

/-- For $I = B^2 \cap (B^{\mathrm{opp}})^2$ in a two-sided skew left brace $B$, the subbrace
associated to the $\lambda$-invariant star subgroup $I \ast I$ is a two-sided ideal of $B$. -/
theorem isIdeal_ofLambdaInvariant_starSubgroup_interSquare [IsTwoSided B] :
    (Subbrace.ofLambdaInvariant
      (starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
        ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B))
      lambdaFun_mem_starSubgroup_interSquare).IsIdeal := by
  let I : Ideal B := squareIdeal B ⊓ oppSquareIdeal B
  let L : AddSubgroup B := starSubgroup (I : Set B) (I : Set B)
  have hcommI : ∀ {u v : B}, u ∈ I → v ∈ I → u + v = v + u := fun hu hv ↦
    add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal hu.1 hv.2
  have haddNorm : L.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    let Ng : AddSubgroup B :=
      { carrier := {w : B | g + w + -g ∈ L}
        zero_mem' := by
          change g + 0 + -g ∈ L
          rw [add_zero, add_neg_cancel]
          exact L.zero_mem
        add_mem' := fun {u v} hu hv ↦ by
          change g + (u + v) + -g ∈ L
          have heq : g + (u + v) + -g = (g + u + -g) + (g + v + -g) := by
            simp only [add_assoc, neg_add_cancel_left]
          exact heq ▸ L.add_mem hu hv
        neg_mem' := fun {u} hu ↦ by
          change g + -u + -g ∈ L
          have heq : g + -u + -g = -(g + u + -g) := by
            simp only [neg_add_rev, neg_neg, add_assoc]
          exact heq ▸ L.neg_mem hu }
    have hle : L ≤ Ng := by
      rw [starSubgroup_le_iff]
      intro a ha c hc
      change g + star a c + -g ∈ L
      have hc_conj : g + c + -g ∈ I := I.add_conj_mem hc g
      have hmem : star a (g + c + -g) ∈ L := star_mem_starSubgroup ha hc_conj
      have hab_g : star a (-g) ∈ I := I.star_mem_right ha (-g)
      have hac : star a c ∈ I := I.star_mem_right ha c
      have hcalc : star a (g + c + -g) = g + star a c + -g := by
        have hsplit : g + c + -g = -(-g) + (c + -g) := by rw [neg_neg, add_assoc]
        rw [hsplit, star_add a (-(-g)) (c + -g), star_neg a (-g), star_add a c (-g)]
        have hmid1 : c + star a (-g) - c = star a (-g) := by
          rw [hcommI hc hab_g, add_sub_cancel_right]
        have hmid2 : -star a (-g) + (star a c + star a (-g)) = star a c := by
          rw [hcommI hac hab_g, ← add_assoc, neg_add_cancel, zero_add]
        simp only [neg_neg]
        have hassoc :
            g - star a (-g) + -g + g + (star a c + c + star a (-g) - c) - g =
              g + (-star a (-g) + (star a c + (c + star a (-g) - c))) + -g := by
          simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]
        rw [hassoc, hmid1, hmid2]
      rwa [hcalc] at hmem
    exact hle hx
  have hmulNorm :
      (Subbrace.ofLambdaInvariant L lambdaFun_mem_starSubgroup_interSquare).toSubgroup.Normal := by
    refine ⟨fun x hx b ↦ ?_⟩
    have hle : L ≤ L.comap (conjEquiv b).toSkewLeftBraceHom.toAddMonoidHom := by
      rw [starSubgroup_le_iff]
      intro a ha c hc
      change conjEquiv b (star a c) ∈ L
      rw [(conjEquiv b).map_star, conjEquiv_apply, conjEquiv_apply]
      exact star_mem_starSubgroup (I.mul_conj_mem ha b) (I.mul_conj_mem hc b)
    exact hle hx
  exact ⟨⟨Subbrace.isLeftIdeal_ofLambdaInvariant L _, haddNorm⟩, hmulNorm⟩

variable (B) in
/-- For a two-sided skew left brace $B$ and $I = B^2 \cap (B^{\mathrm{opp}})^2$, the **intersection
square star ideal** `interSquareStarIdeal B` is the ideal of $B$ with underlying additive subgroup
$I \ast I$. -/
def interSquareStarIdeal [IsTwoSided B] : Ideal B :=
  Ideal.ofSubbrace
    (Subbrace.ofLambdaInvariant
      (starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
        ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B))
      lambdaFun_mem_starSubgroup_interSquare)
    isIdeal_ofLambdaInvariant_starSubgroup_interSquare

variable (B) in
/-- Definitional expansion of `interSquareStarIdeal`. -/
theorem interSquareStarIdeal_def [IsTwoSided B] :
    interSquareStarIdeal B =
      Ideal.ofSubbrace
        (Subbrace.ofLambdaInvariant
          (starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
            ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B))
          lambdaFun_mem_starSubgroup_interSquare)
        isIdeal_ofLambdaInvariant_starSubgroup_interSquare :=
  rfl

variable (B) in
/-- The underlying additive subgroup of `interSquareStarIdeal B` is
$(B^2 \cap (B^{\mathrm{opp}})^2) \ast (B^2 \cap (B^{\mathrm{opp}})^2)$. -/
@[simp, grind =]
theorem toAddSubgroup_interSquareStarIdeal [IsTwoSided B] :
    (interSquareStarIdeal B).toAddSubgroup =
      starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
        ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B) :=
  rfl

/-- Membership in `interSquareStarIdeal B` coincides with membership in the star subgroup
$(B^2 \cap (B^{\mathrm{opp}})^2) \ast (B^2 \cap (B^{\mathrm{opp}})^2)$. -/
@[simp, grind =]
theorem mem_interSquareStarIdeal_iff [IsTwoSided B] {x : B} :
    x ∈ interSquareStarIdeal B ↔
      x ∈ starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
        ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B) :=
  Iff.rfl

variable (B) in
/-- The ideal `interSquareStarIdeal B` is contained in $B^2 \cap (B^{\mathrm{opp}})^2$. -/
theorem interSquareStarIdeal_le [IsTwoSided B] :
    interSquareStarIdeal B ≤ squareIdeal B ⊓ oppSquareIdeal B := by
  change (interSquareStarIdeal B).toAddSubgroup ≤
    (squareIdeal B ⊓ oppSquareIdeal B : Ideal B).toAddSubgroup
  rw [toAddSubgroup_interSquareStarIdeal, starSubgroup_le_iff]
  intro a ha c _
  exact (squareIdeal B ⊓ oppSquareIdeal B).star_mem_right ha c

variable (B) in
/-- For $I = B^2 \cap (B^{\mathrm{opp}})^2$ in any two-sided skew left brace $B$, the additive
subgroup $I \ast I$ is the underlying additive subgroup of an ideal of $B$. -/
theorem exists_ideal_toAddSubgroup_eq_starSubgroup_interSquare [IsTwoSided B] :
    ∃ K : Ideal B,
      K.toAddSubgroup =
        starSubgroup ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B)
          ((squareIdeal B ⊓ oppSquareIdeal B : Ideal B) : Set B) :=
  ⟨interSquareStarIdeal B, toAddSubgroup_interSquareStarIdeal B⟩

end InterSquareStarIdeal

/-! ### 5. Cauchy's Theorem for Finite Two-Sided Skew Braces -/

section CauchyTwoSided

private lemma isNilpotent_of_mul_comm {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a) :
    Group.IsNilpotent G :=
  ⟨⟨1, by
    rw [Subgroup.upperCentralSeries_one, eq_top_iff]
    exact fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦ hcomm y x⟩⟩

private lemma isNilpotent_addGroup_of_add_comm {G : Type*} [AddGroup G]
    (hcomm : ∀ a b : G, a + b = b + a) :
    Group.IsNilpotent (Multiplicative G) :=
  isNilpotent_of_mul_comm fun a b ↦ Multiplicative.toAdd.injective (hcomm a.toAdd b.toAdd)

private lemma mul_decomp_of_not_mem_prime_quotient {C : Type*} [SkewLeftBrace C]
    {M : Ideal C} {p : ℕ} (hp : p.Prime) (hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p)
    {y : C} (hy : y ∉ M) (b : C) :
    ∃ m ∈ M, ∃ k : ℤ, b = m * y ^ k := by
  let π := Ideal.Quotient.mk M
  have hπy_ne : π y ≠ 1 := mt (Ideal.Quotient.mk_eq_one_iff M).mp hy
  have hord : orderOf (π y) = p :=
    (hp.eq_one_or_self_of_dvd _ (hcardQ ▸ orderOf_dvd_natCard (π y))).resolve_left
      (mt orderOf_eq_one_iff.mp hπy_ne)
  let Y : Subgroup (C ⧸ M.toAddSubgroup) := Subgroup.zpowers (π y)
  have hY_card : Nat.card Y = Nat.card (C ⧸ M.toAddSubgroup) := by
    rw [Nat.card_zpowers, hord, hcardQ]
  have hY_idx : Y.index = 1 := by
    have hmul := Y.card_mul_index
    rw [hY_card] at hmul
    exact mul_left_cancel₀ (hcardQ ▸ hp.ne_zero) (hmul.trans (mul_one _).symm)
  have hY_top : Y = ⊤ := Subgroup.index_eq_one.mp hY_idx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hY_top.symm ▸ Subgroup.mem_top (π b))
  have hm_mem : b * (y ^ k)⁻¹ ∈ M := by
    apply (Ideal.Quotient.mk_eq_one_iff M).mp
    rw [π.map_mul, π.map_inv, map_zpow, hk, mul_inv_cancel]
  exact ⟨b * (y ^ k)⁻¹, hm_mem, k, by group⟩

private lemma add_decomp_of_not_mem_prime_quotient {C : Type*} [SkewLeftBrace C]
    {M : Ideal C} {p : ℕ} (hp : p.Prime) (hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p)
    {y : C} (hy : y ∉ M) (b : C) :
    ∃ m ∈ M, ∃ k : ℤ, b = m + k • y := by
  let π := Ideal.Quotient.mk M
  have hπy_ne : π y ≠ 0 := mt (Ideal.Quotient.mk_eq_zero_iff M).mp hy
  have hord : addOrderOf (π y) = p := by
    refine (hp.eq_one_or_self_of_dvd _ (hcardQ ▸ addOrderOf_dvd_natCard (π y))).resolve_left
      fun h1 ↦ hπy_ne ?_
    have h0 := addOrderOf_nsmul_eq_zero (π y)
    rwa [h1, one_nsmul] at h0
  let Y : AddSubgroup (C ⧸ M.toAddSubgroup) := AddSubgroup.zmultiples (π y)
  have hY_card : Nat.card Y = Nat.card (C ⧸ M.toAddSubgroup) := by
    rw [Nat.card_zmultiples, hord, hcardQ]
  have hY_idx : Y.index = 1 := by
    have hmul := Y.card_mul_index
    rw [hY_card] at hmul
    exact mul_left_cancel₀ (hcardQ ▸ hp.ne_zero) (hmul.trans (mul_one _).symm)
  have hY_top : Y = ⊤ := AddSubgroup.index_eq_one.mp hY_idx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hY_top.symm ▸ AddSubgroup.mem_top (π b))
  have hm_mem : b + -(k • y) ∈ M := by
    apply (Ideal.Quotient.mk_eq_zero_iff M).mp
    rw [π.map_add, π.map_neg, map_zsmul, hk, add_neg_cancel]
  exact ⟨b + -(k • y), hm_mem, k, by rw [add_assoc, neg_add_cancel, add_zero]⟩

private lemma subgroup_le_ideal_of_not_dvd_natCard {C : Type*} [SkewLeftBrace C]
    {M : Ideal C} {p : ℕ} (hp : p.Prime) (hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p)
    {H : Subgroup C} (hnot_dvd : ¬ p ∣ Nat.card H) :
    ∀ z ∈ H, z ∈ M := fun z hz ↦ by
  let u : H := ⟨z, hz⟩
  have hd_dvd_H : orderOf u ∣ Nat.card H := orderOf_dvd_natCard u
  have hzd : z ^ orderOf u = 1 := congrArg Subtype.val (pow_orderOf_eq_one u)
  let π := Ideal.Quotient.mk M
  have hπz_pow : (π z) ^ orderOf u = 1 := by rw [← map_pow, hzd, map_one]
  have hord_dvd_d : orderOf (π z) ∣ orderOf u := orderOf_dvd_of_pow_eq_one hπz_pow
  have hord_dvd_p : orderOf (π z) ∣ p := hcardQ ▸ orderOf_dvd_natCard (π z)
  rcases hp.eq_one_or_self_of_dvd _ hord_dvd_p with h1 | hp_eq
  · exact (Ideal.Quotient.mk_eq_one_iff M).mp (orderOf_eq_one_iff.mp h1)
  · exact False.elim (hnot_dvd ((hp_eq ▸ hord_dvd_d).trans hd_dvd_H))

private lemma add_comm_of_ideal_comm_of_central {C : Type*} [SkewLeftBrace C]
    {M : Ideal C} (hcommM : ∀ {u v : C}, u ∈ M → v ∈ M → u + v = v + u)
    {p : ℕ} (hp : p.Prime) (hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p)
    {z : C} (hz_not_M : z ∉ M) (hz_cent : z ∈ AddSubgroup.center C) :
    ∀ a b : C, a + b = b + a := fun a b ↦ by
  obtain ⟨m₁, hm₁, k₁, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hz_not_M a
  obtain ⟨m₂, hm₂, k₂, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hz_not_M b
  have hk₁_cent : k₁ • z ∈ AddSubgroup.center C := (AddSubgroup.center C).zsmul_mem hz_cent k₁
  have hk₂_cent : k₂ • z ∈ AddSubgroup.center C := (AddSubgroup.center C).zsmul_mem hz_cent k₂
  have hc₁ : ∀ x : C, x + k₁ • z = k₁ • z + x := AddSubgroup.mem_center_iff.mp hk₁_cent
  have hc₂ : ∀ x : C, x + k₂ • z = k₂ • z + x := AddSubgroup.mem_center_iff.mp hk₂_cent
  calc
    (m₁ + k₁ • z) + (m₂ + k₂ • z)
      = m₁ + (k₁ • z + m₂) + k₂ • z := by simp only [add_assoc]
    _ = m₁ + (m₂ + k₁ • z) + k₂ • z := by rw [← hc₁ m₂]
    _ = (m₁ + m₂) + (k₁ • z + k₂ • z) := by simp only [add_assoc]
    _ = (m₂ + m₁) + (k₂ • z + k₁ • z) := by rw [hcommM hm₁ hm₂, ← hc₂ (k₁ • z)]
    _ = m₂ + (m₁ + k₂ • z) + k₁ • z := by simp only [add_assoc]
    _ = m₂ + (k₂ • z + m₁) + k₁ • z := by rw [hc₂ m₁]
    _ = (m₂ + k₂ • z) + (m₁ + k₁ • z) := by simp only [add_assoc]

private lemma mul_comm_of_ideal_comm_of_central {C : Type*} [SkewLeftBrace C]
    {M : Ideal C} (hcommM : ∀ {u v : C}, u ∈ M → v ∈ M → u * v = v * u)
    {p : ℕ} (hp : p.Prime) (hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p)
    {z : C} (hz_not_M : z ∉ M) (hz_cent : z ∈ Subgroup.center C) :
    ∀ a b : C, a * b = b * a := fun a b ↦ by
  obtain ⟨m₁, hm₁, k₁, rfl⟩ := mul_decomp_of_not_mem_prime_quotient hp hcardQ hz_not_M a
  obtain ⟨m₂, hm₂, k₂, rfl⟩ := mul_decomp_of_not_mem_prime_quotient hp hcardQ hz_not_M b
  have hk₁_cent : z ^ k₁ ∈ Subgroup.center C := (Subgroup.center C).zpow_mem hz_cent k₁
  have hk₂_cent : z ^ k₂ ∈ Subgroup.center C := (Subgroup.center C).zpow_mem hz_cent k₂
  have hc₁ : ∀ x : C, x * z ^ k₁ = z ^ k₁ * x := Subgroup.mem_center_iff.mp hk₁_cent
  have hc₂ : ∀ x : C, x * z ^ k₂ = z ^ k₂ * x := Subgroup.mem_center_iff.mp hk₂_cent
  calc
    (m₁ * z ^ k₁) * (m₂ * z ^ k₂)
      = m₁ * (z ^ k₁ * m₂) * z ^ k₂ := by simp only [mul_assoc]
    _ = m₁ * (m₂ * z ^ k₁) * z ^ k₂ := by rw [← hc₁ m₂]
    _ = (m₁ * m₂) * (z ^ k₁ * z ^ k₂) := by simp only [mul_assoc]
    _ = (m₂ * m₁) * (z ^ k₂ * z ^ k₁) := by rw [hcommM hm₁ hm₂, ← hc₂ (z ^ k₁)]
    _ = m₂ * (m₁ * z ^ k₂) * z ^ k₁ := by simp only [mul_assoc]
    _ = m₂ * (z ^ k₂ * m₁) * z ^ k₁ := by rw [hc₂ m₁]
    _ = (m₂ * z ^ k₂) * (m₁ * z ^ k₁) := by simp only [mul_assoc]

universe u

variable {B : Type u} [SkewLeftBrace B]

/-- **Cauchy's theorem for finite two-sided skew braces**: in a finite two-sided skew left brace
$B$, for every prime $p$ dividing $|B|$ there exists a subbrace $S \le B$ of cardinality $p$. -/
theorem exists_subbrace_prime_card_of_isTwoSided [Finite B] [IsTwoSided B] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card B) : ∃ S : Subbrace B, Nat.card S = p := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ (k : ℕ) (C : Type u) [SkewLeftBrace C] [Finite C] [IsTwoSided C],
      Nat.card C = k → p ∣ Nat.card C → ∃ S : Subbrace C, Nat.card S = p from
    h (Nat.card B) B rfl hdvd
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C _ _ _ hk hdvdC
    by_contra hno
    -- Subbrace minimality from the strong induction hypothesis:
    have hsub_eq_top : ∀ (S : Subbrace C), p ∣ Nat.card S → S = ⊤ := fun S hpS ↦ by
      have hle : Nat.card S ≤ Nat.card C := Subgroup.card_le_card_group S.toSubgroup
      by_cases hlt : Nat.card S < Nat.card C
      · exact False.elim (hno (exists_subbrace_natCard_of_subbrace S
          (ih (Nat.card S) (hk ▸ hlt) S rfl hpS)))
      · have heq : Nat.card S.toSubgroup = Nat.card C := le_antisymm hle (not_lt.mp hlt)
        have hidx : S.toSubgroup.index = 1 := by
          have hmul := S.toSubgroup.card_mul_index
          rw [heq] at hmul
          exact mul_left_cancel₀ Nat.card_pos.ne' (hmul.trans (mul_one _).symm)
        exact Subbrace.toSubgroup_injective (Subgroup.index_eq_one.mp hidx)
    -- Step 1: C is nontrivial, neither trivial nor almost trivial, and not simple.
    have hntC : Nontrivial C :=
      Finite.one_lt_card_iff_nontrivial.mp
        (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvdC))
    have hnot_TA : ¬ (IsTrivial C ∨ IsAlmostTrivial C) := fun hTA ↦
      hno (exists_subbrace_prime_card_of_isTrivial_or_isAlmostTrivial hTA hp hdvdC)
    have hnotT : ¬ IsTrivial C := fun hT ↦ hnot_TA (Or.inl hT)
    have hnotAT : ¬ IsAlmostTrivial C := fun hAT ↦ hnot_TA (Or.inr hAT)
    have hnotSimple : ¬ IsSimple C := fun hS ↦
      hnot_TA (isTrivial_or_isAlmostTrivial_of_isSimple_of_isTwoSided hS)
    -- Step 2: Minimal proper ideal M < ⊤, ¬ p ∣ |M|, |C| = p * |M|, |C / M| = p.
    obtain ⟨M, hM, hM_lt⟩ := Ideal.exists_isMinimal_lt_top hnotSimple
    have hp_not_M : ¬ p ∣ Nat.card M := fun hpM ↦
      hM_lt.ne (Ideal.toSubbrace_inj.mp (hsub_eq_top M.toSubbrace hpM))
    have hntM : Nontrivial M := by
      by_contra hsubM
      rw [not_nontrivial_iff_subsingleton] at hsubM
      refine hM.ne_bot (Ideal.ext fun a ↦ ⟨fun ha ↦ Ideal.mem_bot.mpr ?_,
        fun ha ↦ (Ideal.mem_bot.mp ha).symm ▸ M.zero_mem'⟩)
      exact congrArg Subtype.val (hsubM.elim ⟨a, ha⟩ ⟨0, M.zero_mem'⟩)
    have hcardM_gt : 1 < Nat.card M := Finite.one_lt_card_iff_nontrivial.mpr hntM
    have hmul_quot : Nat.card M * Nat.card (C ⧸ M.toAddSubgroup) = Nat.card C := by
      rw [Ideal.natCard_quotient]
      exact M.toSubgroup.card_mul_index
    have hpQ : p ∣ Nat.card (C ⧸ M.toAddSubgroup) :=
      (hp.dvd_mul.mp (hmul_quot.symm ▸ hdvdC)).resolve_left hp_not_M
    have hQ_lt : Nat.card (C ⧸ M.toAddSubgroup) < k := by
      rw [← hk, ← hmul_quot]
      exact lt_mul_of_one_lt_left Nat.card_pos hcardM_gt
    obtain ⟨Q_sub, hQ_card⟩ := ih _ hQ_lt (C ⧸ M.toAddSubgroup) rfl hpQ
    let P_sub : Subbrace C := Q_sub.comap (Ideal.Quotient.mk M)
    have hP_card : Nat.card P_sub = p * Nat.card M := by
      rw [natCard_comap_quotient_mk M Q_sub, hQ_card]
    have hP_top : P_sub = ⊤ := hsub_eq_top P_sub (hP_card ▸ dvd_mul_right p (Nat.card M))
    have hP_sub_top : P_sub.toSubgroup = ⊤ := by rw [hP_top, Subbrace.toSubgroup_top]
    have hcardC_eq : Nat.card C = p * Nat.card M := by
      calc
        Nat.card C = Nat.card (⊤ : Subgroup C) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        _ = Nat.card P_sub.toSubgroup := by rw [hP_sub_top]
        _ = p * Nat.card M := hP_card
    have hcardQ : Nat.card (C ⧸ M.toAddSubgroup) = p := by
      have hm := hmul_quot
      rw [hcardC_eq, mul_comm p (Nat.card M)] at hm
      exact mul_left_cancel₀ (Nat.zero_lt_of_lt hcardM_gt).ne' hm
    have habQ : IsAbelian (C ⧸ M.toAddSubgroup) := isAbelian_of_prime_natCard (hcardQ.symm ▸ hp)
    -- Step 3: C^2 = (C^opp)^2 = M and C^2 ⊓ (C^opp)^2 = M.
    obtain ⟨hsq_le, hopp_le⟩ :=
      squareIdeal_le_and_oppSquareIdeal_le_of_prime_natCard_quotient (I := M) (hcardQ.symm ▸ hp)
    have hsq_eq : squareIdeal C = M :=
      (hM.eq_bot_or_eq_self hsq_le).resolve_left (mt isTrivial_iff_squareIdeal_eq_bot.mpr hnotT)
    have hopp_eq : oppSquareIdeal C = M :=
      (hM.eq_bot_or_eq_self hopp_le).resolve_left
        (mt isAlmostTrivial_iff_oppSquareIdeal_eq_bot.mpr hnotAT)
    have hinter_eq : squareIdeal C ⊓ oppSquareIdeal C = M := by rw [hsq_eq, hopp_eq, inf_idem]
    -- Step 4: (M, +) is commutative, interSquareStarIdeal C = ⊥, and M is abelian.
    have hadd_comm_M : ∀ {u v : C}, u ∈ M → v ∈ M → u + v = v + u := fun hu hv ↦
      add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal (hsq_eq ▸ hu) (hopp_eq ▸ hv)
    have hcommM_sub : ∀ x y : M, x + y = y + x := fun x y ↦ Subtype.ext (hadd_comm_M x.2 y.2)
    have hsqM_lt : squareIdeal M < ⊤ := squareIdeal_lt_top_of_isTwoSided_of_addComm hcommM_sub
    have hinterStar_le : interSquareStarIdeal C ≤ M := hinter_eq ▸ interSquareStarIdeal_le C
    have hinterStar_ne_M : interSquareStarIdeal C ≠ M := fun heq ↦ by
      apply hsqM_lt.ne
      rw [eq_top_iff]
      intro u _
      have hu_mem : u.1 ∈ starSubgroup (M : Set C) (M : Set C) := by
        have hm : u.1 ∈ interSquareStarIdeal C := heq ▸ u.2
        rw [mem_interSquareStarIdeal_iff, hinter_eq] at hm
        exact hm
      have himg : M.subtype '' (Set.univ : Set M) = (M : Set C) := by
        ext z
        simp only [Set.mem_image, Set.mem_univ, true_and, Ideal.subtype_apply, SetLike.mem_coe]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
      have hmap : ((squareIdeal M).toAddSubgroup).map M.subtype.toAddMonoidHom =
          starSubgroup (M : Set C) (M : Set C) := by
        rw [toAddSubgroup_squareIdeal, M.subtype.map_starSubgroup, himg]
      rw [← hmap] at hu_mem
      obtain ⟨v, hv, hvu⟩ := hu_mem
      have hv_eq : v = u := Subtype.ext hvu
      exact hv_eq ▸ hv
    have hinterStar_bot : interSquareStarIdeal C = ⊥ :=
      (hM.eq_bot_or_eq_self hinterStar_le).resolve_right hinterStar_ne_M
    have htrivM : IsTrivial M := by
      rw [isTrivial_iff_star_eq_zero]
      intro x y
      apply Subtype.ext
      have hmem : star x.1 y.1 ∈ interSquareStarIdeal C := by
        rw [mem_interSquareStarIdeal_iff, hinter_eq]
        exact star_mem_starSubgroup x.2 y.2
      rw [← M.subtype_apply x, ← M.subtype_apply y, ← M.subtype.map_star] at hmem
      exact Ideal.mem_bot.mp (hinterStar_bot ▸ hmem)
    have habM : IsAbelian M := by
      rw [isAbelian_iff_socle_eq_top, eq_top_iff]
      intro x _
      exact mem_socle_iff_mul_eq_add.mpr fun y ↦ ⟨htrivM x y, hcommM_sub x y⟩
    have hmul_add_M : ∀ {u v : C}, u ∈ M → v ∈ M → u * v = u + v := fun {u v} hu hv ↦
      congrArg Subtype.val (htrivM ⟨u, hu⟩ ⟨v, hv⟩)
    have hmul_comm_M : ∀ {u v : C}, u ∈ M → v ∈ M → u * v = v * u := fun hu hv ↦ by
      rw [hmul_add_M hu hv, hmul_add_M hv hu, hadd_comm_M hu hv]
    -- Step 5: C is a soluble skew brace.
    have : SkewLeftBrace.IsSolvable (C ⧸ M.toAddSubgroup) := habQ.isSolvable
    have : SkewLeftBrace.IsSolvable C :=
      SkewLeftBrace.IsSolvable.of_isAbelian_ideal_of_quotient M habM
    -- Step 6: The additive center AddSubgroup.center C is trivial.
    let Z_add : Ideal C := Ideal.ofCharacteristicAddSubgroup (AddSubgroup.center C)
    have hcard_Zadd : Nat.card Z_add = Nat.card (AddSubgroup.center C) :=
      Nat.card_congr (Equiv.refl _)
    have hp_not_Zadd : ¬ p ∣ Nat.card Z_add := fun hpZ ↦ by
      rw [hcard_Zadd] at hpZ
      obtain ⟨u, hu_ord⟩ := exists_prime_addOrderOf_dvd_card' (G := AddSubgroup.center C) p hpZ
      have hz_ord : addOrderOf u.1 = p := (AddSubgroup.addOrderOf_coe u).trans hu_ord
      have hz_not_M : u.1 ∉ M := fun hzM ↦ by
        let uM : M.toAddSubgroup := ⟨u.1, hzM⟩
        have hdvdM : addOrderOf uM ∣ Nat.card M.toAddSubgroup := addOrderOf_dvd_natCard uM
        rw [← AddSubgroup.addOrderOf_coe uM, hz_ord] at hdvdM
        exact hp_not_M hdvdM
      have hcommC_add : ∀ a b : C, a + b = b + a :=
        add_comm_of_ideal_comm_of_central hadd_comm_M hp hcardQ hz_not_M u.2
      have : Group.IsNilpotent (Multiplicative C) := isNilpotent_addGroup_of_add_comm hcommC_add
      exact hno (exists_subbrace_prime_card_of_isNilpotent_addGroup hp hdvdC)
    have hZadd_le_M : Z_add ≤ M :=
      subgroup_le_ideal_of_not_dvd_natCard hp hcardQ (H := Z_add.toSubgroup) hp_not_Zadd
    have hZadd_ne_M : Z_add ≠ M := fun heq ↦ by
      have hex_not_M : ∃ w : C, w ∉ M := by
        by_contra hall
        push Not at hall
        exact hM_lt.ne (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨w, hw_not_M⟩ := hex_not_M
      have hcommC_add : ∀ a b : C, a + b = b + a := fun a b ↦ by
        obtain ⟨m₁, hm₁, k₁, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hw_not_M a
        obtain ⟨m₂, hm₂, k₂, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hw_not_M b
        have hm₁Z : m₁ ∈ Z_add := heq.symm ▸ hm₁
        have hm₂Z : m₂ ∈ Z_add := heq.symm ▸ hm₂
        have hc₁ : ∀ x : C, x + m₁ = m₁ + x :=
          AddSubgroup.mem_center_iff.mp (Ideal.mem_ofCharacteristicAddSubgroup _ |>.mp hm₁Z)
        have hc₂ : ∀ x : C, x + m₂ = m₂ + x :=
          AddSubgroup.mem_center_iff.mp (Ideal.mem_ofCharacteristicAddSubgroup _ |>.mp hm₂Z)
        have hkw : k₁ • w + k₂ • w = k₂ • w + k₁ • w := by
          rw [← add_zsmul, add_comm k₁ k₂, add_zsmul]
        calc
          (m₁ + k₁ • w) + (m₂ + k₂ • w) = (m₁ + m₂) + (k₁ • w + k₂ • w) := by
            rw [add_assoc m₁, ← add_assoc (k₁ • w), hc₂ (k₁ • w), add_assoc m₂, ← add_assoc m₁]
          _ = (m₂ + m₁) + (k₂ • w + k₁ • w) := by rw [← hc₁ m₂, hkw]
          _ = (m₂ + k₂ • w) + (m₁ + k₁ • w) := by
            rw [add_assoc m₂, ← add_assoc m₁, ← hc₁ (k₂ • w), add_assoc (k₂ • w), ← add_assoc m₂]
      have : Group.IsNilpotent (Multiplicative C) := isNilpotent_addGroup_of_add_comm hcommC_add
      exact hno (exists_subbrace_prime_card_of_isNilpotent_addGroup hp hdvdC)
    have hZadd_bot : Z_add = ⊥ := (hM.eq_bot_or_eq_self hZadd_le_M).resolve_right hZadd_ne_M
    -- Step 7: Pick y ∈ C of multiplicative order p; deduce y ∉ M and addOrderOf y = p.
    obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' (G := C) p hdvdC
    have hy_not_M : y ∉ M := fun hyM ↦ by
      let yM : M.toSubgroup := ⟨y, hyM⟩
      have hdvdM : orderOf yM ∣ Nat.card M.toSubgroup := orderOf_dvd_natCard yM
      rw [← Subgroup.orderOf_coe yM, hy_ord] at hdvdM
      exact hp_not_M hdvdM
    have hpy_M : p • y ∈ M := by
      apply (Ideal.Quotient.mk_eq_zero_iff M).mp
      obtain ⟨c, hc⟩ := addOrderOf_dvd_natCard (Ideal.Quotient.mk M y)
      rw [map_nsmul, ← hcardQ, hc, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero]
    have hpy_Zadd : p • y ∈ Z_add := by
      rw [Ideal.mem_ofCharacteristicAddSubgroup, AddSubgroup.mem_center_iff]
      intro b
      obtain ⟨m, hm, j, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M b
      have hpy_jy : j • y + p • y = p • y + j • y := by
        rw [← natCast_zsmul, ← add_zsmul, add_comm j (p : ℤ), add_zsmul]
      calc
        (m + j • y) + p • y = m + (j • y + p • y) := add_assoc m (j • y) (p • y)
        _ = m + (p • y + j • y) := by rw [hpy_jy]
        _ = (m + p • y) + j • y := (add_assoc m (p • y) (j • y)).symm
        _ = (p • y + m) + j • y := by rw [hadd_comm_M hm hpy_M]
        _ = p • y + (m + j • y) := add_assoc (p • y) m (j • y)
    have hpy_zero : p • y = 0 := Ideal.mem_bot.mp (hZadd_bot ▸ hpy_Zadd)
    have haddOrd_y : addOrderOf y = p := by
      refine (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hpy_zero)).resolve_left
        fun h1 ↦ hy_not_M ?_
      have h0 := addOrderOf_nsmul_eq_zero y
      rw [h1, one_nsmul] at h0
      exact h0.symm ▸ M.zero_mem'
    -- Step 8: The multiplicative center subbrace mulCenterSubbrace C is contained in M.
    let Z_mul : Subbrace C := mulCenterSubbrace C
    have hcard_Zmul : Nat.card Z_mul = Nat.card (Subgroup.center C) := by
      change Nat.card Z_mul.toSubgroup = Nat.card (Subgroup.center C)
      rw [toSubgroup_mulCenterSubbrace]
    have hp_not_Zmul : ¬ p ∣ Nat.card Z_mul := fun hpZ ↦ by
      rw [hcard_Zmul] at hpZ
      obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center C) p hpZ
      have hz_ord : orderOf u.1 = p := (Subgroup.orderOf_coe u).trans hu_ord
      have hz_not_M : u.1 ∉ M := fun hzM ↦ by
        let uM : M.toSubgroup := ⟨u.1, hzM⟩
        have hdvdM : orderOf uM ∣ Nat.card M.toSubgroup := orderOf_dvd_natCard uM
        rw [← Subgroup.orderOf_coe uM, hz_ord] at hdvdM
        exact hp_not_M hdvdM
      have hcommC_mul : ∀ a b : C, a * b = b * a :=
        mul_comm_of_ideal_comm_of_central hmul_comm_M hp hcardQ hz_not_M u.2
      have : Group.IsNilpotent C := isNilpotent_of_mul_comm hcommC_mul
      exact hno (exists_subbrace_prime_card_of_isSolvable_of_isNilpotent hp hdvdC)
    have hZmul_le_M : ∀ a ∈ Z_mul, a ∈ M :=
      subgroup_le_ideal_of_not_dvd_natCard hp hcardQ (H := Z_mul.toSubgroup) hp_not_Zmul
    -- Step 9: mulCenterSubbrace C is a two-sided ideal of C.
    have hmem_Zmul_of_M_centralizer :
        ∀ {u : C}, u ∈ M → u ∈ centralizerSubbrace y → u ∈ Z_mul := fun {u} huM huCy ↦ by
      rw [mem_mulCenterSubbrace_iff, Subgroup.mem_center_iff]
      intro b
      obtain ⟨m, hm, j, rfl⟩ := mul_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M b
      have hy_cu : y ∈ (centralizerSubbrace u).toSubgroup :=
        mem_centralizerSubbrace_iff.mpr (mem_centralizerSubbrace_iff.mp huCy).symm
      have hyj_cu : u * y ^ j = y ^ j * u :=
        mem_centralizerSubbrace_iff.mp ((centralizerSubbrace u).toSubgroup.zpow_mem hy_cu j)
      calc
        (m * y ^ j) * u = m * (y ^ j * u) := mul_assoc m (y ^ j) u
        _ = m * (u * y ^ j) := by rw [← hyj_cu]
        _ = (m * u) * y ^ j := (mul_assoc m u (y ^ j)).symm
        _ = (u * m) * y ^ j := by rw [hmul_comm_M hm huM]
        _ = u * (m * y ^ j) := mul_assoc u m (y ^ j)
    have hy_mem_Cy : y ∈ centralizerSubbrace y := mem_centralizerSubbrace_iff.mpr rfl
    have hZmul_leftIdeal : Z_mul.IsLeftIdeal := by
      rw [Subbrace.isLeftIdeal_iff]
      intro b a ha
      have haM : a ∈ M := hZmul_le_M a ha
      have haCy : a ∈ centralizerSubbrace y :=
        mem_centralizerSubbrace_iff.mpr (Subgroup.mem_center_iff.mp
          (mem_mulCenterSubbrace_iff.mp ha) y)
      obtain ⟨m, hm, j, rfl⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M b
      have hjy_Cy : j • y ∈ centralizerSubbrace y :=
        (centralizerSubbrace y).toAddSubgroup.zsmul_mem hy_mem_Cy j
      have hlam_eq : lambdaFun (m + j • y) a = -(j • y) + (j • y) * a := by
        rw [lambdaFun_apply, neg_add_rev, SkewLeftBrace.add_mul, hmul_add_M hm haM]
        simp only [sub_eq_add_neg, add_assoc, add_neg_cancel_left, neg_add_cancel_left]
      have hlam_Cy : lambdaFun (m + j • y) a ∈ centralizerSubbrace y := by
        rw [hlam_eq]
        exact (centralizerSubbrace y).add_mem' ((centralizerSubbrace y).neg_mem' hjy_Cy)
          ((centralizerSubbrace y).mul_mem' hjy_Cy haCy)
      exact hmem_Zmul_of_M_centralizer (M.lambdaFun_mem (m + j • y) haM) hlam_Cy
    have hZmul_addNorm : Z_mul.toAddSubgroup.Normal := by
      refine ⟨fun a ha g ↦ ?_⟩
      have haM : a ∈ M := hZmul_le_M a ha
      have haCy : a ∈ centralizerSubbrace y :=
        mem_centralizerSubbrace_iff.mpr (Subgroup.mem_center_iff.mp
          (mem_mulCenterSubbrace_iff.mp ha) y)
      obtain ⟨m, hm, j, hng⟩ := add_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M (-g)
      have hg_eq : g = -(j • y) + -m := by
        have h1 := congrArg Neg.neg hng
        rw [neg_neg, neg_add_rev] at h1
        exact h1
      have hconj_eq : g + a + -g = -(j • y) + a + j • y := by
        rw [hng, hg_eq]
        have hmid : -m + (a + m) = a := by
          rw [hadd_comm_M haM hm, ← add_assoc, neg_add_cancel, zero_add]
        calc
          (-(j • y) + -m) + a + (m + j • y)
            = -(j • y) + (-m + (a + m)) + j • y := by simp only [add_assoc]
          _ = -(j • y) + a + j • y := by rw [hmid]
      have hjy_Cy : j • y ∈ centralizerSubbrace y :=
        (centralizerSubbrace y).toAddSubgroup.zsmul_mem hy_mem_Cy j
      have hconj_Cy : g + a + -g ∈ centralizerSubbrace y := by
        rw [hconj_eq]
        exact (centralizerSubbrace y).add_mem'
          ((centralizerSubbrace y).add_mem' ((centralizerSubbrace y).neg_mem' hjy_Cy) haCy) hjy_Cy
      exact hmem_Zmul_of_M_centralizer (M.add_conj_mem haM g) hconj_Cy
    have hZmul_mulNorm : Z_mul.toSubgroup.Normal := by
      refine ⟨fun a ha g ↦ ?_⟩
      rw [Subbrace.mem_toSubgroup, mem_mulCenterSubbrace_iff] at ha ⊢
      rw [Subgroup.mem_center_iff.mp ha g, mul_assoc, mul_inv_cancel, mul_one]
      exact ha
    -- Step 10: Promote Z_mul to an ideal ≤ M and deduce Subgroup.center C = ⊥.
    let Z_mul_ideal : Ideal C :=
      Ideal.ofSubbrace Z_mul ⟨⟨hZmul_leftIdeal, hZmul_addNorm⟩, hZmul_mulNorm⟩
    have hZmul_ideal_le : Z_mul_ideal ≤ M := hZmul_le_M
    have hZmul_ne_M : Z_mul_ideal ≠ M := fun heq ↦ by
      have hcommC_mul : ∀ a b : C, a * b = b * a := fun a b ↦ by
        obtain ⟨m₁, hm₁, k₁, rfl⟩ := mul_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M a
        obtain ⟨m₂, hm₂, k₂, rfl⟩ := mul_decomp_of_not_mem_prime_quotient hp hcardQ hy_not_M b
        have hm₁Z : m₁ ∈ Z_mul_ideal := heq.symm ▸ hm₁
        have hm₂Z : m₂ ∈ Z_mul_ideal := heq.symm ▸ hm₂
        have hc₁ : ∀ x : C, x * m₁ = m₁ * x := Subgroup.mem_center_iff.mp
          (mem_mulCenterSubbrace_iff.mp (Ideal.mem_ofSubbrace _ _ |>.mp hm₁Z))
        have hc₂ : ∀ x : C, x * m₂ = m₂ * x := Subgroup.mem_center_iff.mp
          (mem_mulCenterSubbrace_iff.mp (Ideal.mem_ofSubbrace _ _ |>.mp hm₂Z))
        have hky : y ^ k₁ * y ^ k₂ = y ^ k₂ * y ^ k₁ := by
          rw [← zpow_add, add_comm k₁ k₂, zpow_add]
        calc
          (m₁ * y ^ k₁) * (m₂ * y ^ k₂) = (m₁ * m₂) * (y ^ k₁ * y ^ k₂) := by
            rw [mul_assoc m₁, ← mul_assoc (y ^ k₁), hc₂ (y ^ k₁), mul_assoc m₂, ← mul_assoc m₁]
          _ = (m₂ * m₁) * (y ^ k₂ * y ^ k₁) := by rw [← hc₁ m₂, hky]
          _ = (m₂ * y ^ k₂) * (m₁ * y ^ k₁) := by
            rw [mul_assoc m₂, ← mul_assoc m₁, ← hc₁ (y ^ k₂), mul_assoc (y ^ k₂), ← mul_assoc m₂]
      have : Group.IsNilpotent C := isNilpotent_of_mul_comm hcommC_mul
      exact hno (exists_subbrace_prime_card_of_isSolvable_of_isNilpotent hp hdvdC)
    have hZmul_ideal_bot : Z_mul_ideal = ⊥ :=
      (hM.eq_bot_or_eq_self hZmul_ideal_le).resolve_right hZmul_ne_M
    -- Step 11: p ∣ |centralizerSubbrace y| forces centralizerSubbrace y = ⊤, so y ∈ Z(C, ·) = ⊥.
    have hp_Cy : p ∣ Nat.card (centralizerSubbrace y) := by
      let yCy : (centralizerSubbrace y).toSubgroup := ⟨y, hy_mem_Cy⟩
      have hdvd_Cy : orderOf yCy ∣ Nat.card (centralizerSubbrace y).toSubgroup :=
        orderOf_dvd_natCard yCy
      rwa [← Subgroup.orderOf_coe yCy, hy_ord] at hdvd_Cy
    have hCy_top : centralizerSubbrace y = ⊤ := hsub_eq_top (centralizerSubbrace y) hp_Cy
    have hy_Zmul : y ∈ Z_mul_ideal := by
      change y ∈ mulCenterSubbrace C
      rw [mem_mulCenterSubbrace_iff, Subgroup.mem_center_iff]
      intro x
      exact (mem_centralizerSubbrace_iff.mp (hCy_top.symm ▸ Subbrace.mem_top x)).symm
    have hy_zero : y = 0 := Ideal.mem_bot.mp (hZmul_ideal_bot ▸ hy_Zmul)
    rw [hy_zero, addOrderOf_zero] at haddOrd_y
    exact hp.ne_one haddOrd_y.symm

/-- Every finite two-sided skew left brace satisfies the Cauchy property. -/
theorem hasCauchyProperty_of_isTwoSided [Finite B] [IsTwoSided B] : HasCauchyProperty B :=
  hasCauchyProperty_iff.mpr fun _ hp hdvd ↦ exists_subbrace_prime_card_of_isTwoSided hp hdvd

end CauchyTwoSided

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma swap_fin3_not_comm :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  decide

/-- Concrete finite two-sided skew brace witness of cardinality $48$
(`ZMod8TwoSidedBrace × TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`) that is nontrivial,
neither trivial nor almost trivial, non-abelian in both $(B, +)$ and $(B, \cdot)$, and satisfies
`HasCauchyProperty` with subbraces of prime orders $2$ and $3$. -/
theorem exists_nontrivial_nonAbelian_isTwoSided_cauchy_witness :
    ∃ (B : Type) (_ : SkewLeftBrace B) (_ : Finite B),
      Nat.card B = 48 ∧ Nontrivial B ∧ IsTwoSided B ∧ ¬ IsTrivial B ∧ ¬ IsAlmostTrivial B ∧
        (∃ x y : B, x + y ≠ y + x) ∧ (∃ x y : B, x * y ≠ y * x) ∧ HasCauchyProperty B ∧
        (∃ S₂ S₃ : Subbrace B, Nat.card S₂ = 2 ∧ Nat.card S₃ = 3) := by
  let S3 := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  let W := ZMod8TwoSidedBrace × S3
  have : IsTwoSided S3 := TrivialSkewLeftBrace.isTrivial.isTwoSided
  have hcardS3 : Nat.card S3 = 6 := by
    rw [Nat.card_congr (TrivialSkewLeftBrace.equiv _), Nat.card_congr Additive.toMul,
      Nat.card_perm, Nat.card_fin]
    rfl
  have hcardW : Nat.card W = 48 := by
    rw [Nat.card_prod, ZMod8TwoSidedBrace.natCard_eq, hcardS3]
  have hnotT : ¬ IsTrivial W := fun hT ↦
    ZMod8TwoSidedBrace.not_isTrivial
      (hT.of_surjective (SkewLeftBraceHom.fst ZMod8TwoSidedBrace S3) fun a ↦ ⟨(a, 0), rfl⟩)
  have hnotAT : ¬ IsAlmostTrivial W := fun hAT ↦
    ZMod8TwoSidedBrace.not_isAlmostTrivial
      (hAT.of_surjective (SkewLeftBraceHom.fst ZMod8TwoSidedBrace S3) fun a ↦ ⟨(a, 0), rfl⟩)
  let x : W := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (0 : Fin 3) 1)))
  let y : W := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (1 : Fin 3) 2)))
  have hadd_ne : x + y ≠ y + x := fun heq ↦
    swap_fin3_not_comm (congrArg (fun p : W ↦ Additive.toMul p.2.toAdd) heq)
  have hmul_ne : x * y ≠ y * x := fun heq ↦
    swap_fin3_not_comm (congrArg (fun p : W ↦ Additive.toMul p.2.toAdd) heq)
  obtain ⟨S₂, hS₂⟩ := exists_subbrace_prime_card_of_isTwoSided (B := W) Nat.prime_two
    (hcardW ▸ ⟨24, rfl⟩)
  obtain ⟨S₃, hS₃⟩ := exists_subbrace_prime_card_of_isTwoSided (B := W) Nat.prime_three
    (hcardW ▸ ⟨16, rfl⟩)
  exact ⟨W, inferInstance, inferInstance, hcardW, inferInstance, inferInstance, hnotT, hnotAT,
    ⟨x, y, hadd_ne⟩, ⟨x, y, hmul_ne⟩, hasCauchyProperty_of_isTwoSided, ⟨S₂, S₃, hS₂, hS₃⟩⟩

end Witness

end Papers.arxiv_2602_22080
