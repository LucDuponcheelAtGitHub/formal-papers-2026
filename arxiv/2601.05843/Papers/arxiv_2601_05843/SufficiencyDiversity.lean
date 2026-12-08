module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Ewa Orłowska, "Discrete
   dualities for some algebras from rough sets", arXiv:2601.05843 (v1),
   https://arxiv.org/abs/2601.05843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05843.Prerequisites.Logic.NonClassical.SufficiencyAlgebra
public import Papers.arxiv_2601_05843.ApproximationSpace

/-!
# Sufficiency Algebras, Diversity Algebras, and Discrete Duality

This module formalizes relational sufficiency operators $[[R]](Y)$, co-normality and
co-additivity, Boolean complement duality between sufficiency and possibility operators, canonical
ultrafilter sufficiency frames and discrete duality for sufficiency algebras, co-transitivity and
diversity relations (complements of equivalence relations), diversity algebras, discrete duality
for diversity frames, and the characterization of $[[R]](Y)$ as the lower approximation of
$Y^{\mathrm{c}}$ with respect to $\theta = X^2 \setminus R$.

## Main declarations

- `relSuff`, `relSuff_empty`, `relSuff_union`, `relSuff_eq_boxRel_compl`,
  `relSuff_eq_compl_diamond`: relational sufficiency operator
  $[[R]](Y) = \{x \mid \forall y \in Y,\, x \mathrel{R} y\}$, co-normality, co-additivity, and
  complement identities.
- `suffDualOp`, `isSufficiencyOp_iff_possibilityOp`: complement duality
  $g^\star(a) = (g(a))^{\mathrm{c}}$ characterizing sufficiency operators via possibility
  operators.
- `suffComplexAlgebra_isSufficiencyAlgebra`, `canonicalSuffFrame_nonempty`,
  `suffAlgebra_stone_embedding`, `suffFrame_embedding`: discrete duality theorems for sufficiency
  algebras and sufficiency frames.
- `cotransitive_iff_compl_trans`, `diversityRel_iff_compl_equivalence`,
  `ApproximationSpace.complRel_isDiversityRel`, `ApproximationSpace.ofDiversityRel`,
  `diversityAlgebra_axioms`: co-transitivity, diversity relations as complements of equivalence
  relations, and diversity algebra axioms.
- `diversityComplexAlgebra_isDiversityAlgebra`, `canonicalDiversityFrame_isDiversityRel`,
  `diversityAlgebra_stone_embedding`, `diversityFrame_embedding`: discrete duality theorems for
  diversity algebras and diversity frames.
- `relSuff_compl_eq_lowerApprox_compl`: identity $[[X^2 \setminus \theta]](Y) =
  \underline{Y^{\mathrm{c}}}_\theta$ for an approximation space $\langle X, \theta \rangle$.
- `exists_nontrivial_diversityAlgebra`: nontriviality witness for diversity algebras on `Fin 2`.

## Source correspondence

Corresponds to
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`), Section 3 (pp. 4–6):

- Eqs. `(3.1)`–`(3.5)` (`\label{def:suff}`): `relSuff`, `relSuff_empty`, `relSuff_union`.
- Theorem `\label{thm:necsuff}`: `suffDualOp`, `isSufficiencyOp_iff_possibilityOp`.
- Eq. `(3.6)` (`\label{def:CfSuff}`): `SufficiencyAlgebra.ultrafilterSuffRel`.
- Theorem `\label{thm: repsuff1}`: `suffComplexAlgebra_isSufficiencyAlgebra`,
  `canonicalSuffFrame_nonempty`.
- Theorem `\label{thm: repsuff2}`: `suffAlgebra_stone_embedding`, `suffFrame_embedding`.
- Eq. `(3.7)` (`\label{necsuff}`): `relSuff_eq_boxRel_compl`, `relSuff_eq_compl_diamond`.
- Co-transitivity and diversity relations (`FDiv1`–`FDiv3`, `Div1`–`Div3`):
  `cotransitive_iff_compl_trans`, `diversityRel_iff_compl_equivalence`,
  `ApproximationSpace.complRel_isDiversityRel`, `ApproximationSpace.ofDiversityRel`,
  `diversityAlgebra_axioms`.
- Theorem `\label{thm: repdiv1}`: `diversityComplexAlgebra_isDiversityAlgebra`,
  `canonicalDiversityFrame_isDiversityRel`.
- Theorem `\label{thm: repdiv2}`: `diversityAlgebra_stone_embedding`,
  `diversityFrame_embedding`.
- Line 368: `relSuff_compl_eq_lowerApprox_compl`.
-/

namespace Papers.arxiv_2601_05843

@[expose] public section

/-! ### Relational sufficiency operator and complement duality -/

/-- The relational sufficiency operator
$[[R]](Y) = \{x \in X \mid \forall y \in Y,\, x \mathrel{R} y\}$ associated with a binary
relation `R` on `X` (`\label{def:suff}`, eq. `(3.1)`). -/
def relSuff {X : Type*} (R : X → X → Prop) (Y : Set X) : Set X :=
  KripkeFrame.suffRel R Y

/-- Definitional unfolding of `relSuff`. -/
lemma relSuff_def {X : Type*} (R : X → X → Prop) (Y : Set X) :
    relSuff R Y = KripkeFrame.suffRel R Y := rfl

/-- Membership characterization for `relSuff R Y`. -/
@[simp, grind =]
lemma mem_relSuff_iff {X : Type*} {R : X → X → Prop} {Y : Set X} {x : X} :
    x ∈ relSuff R Y ↔ ∀ y ∈ Y, R x y := Iff.rfl

/-- Co-normality of relational sufficiency: $[[R]](\emptyset) = X$ (eq. `(3.2)`). -/
@[simp, grind =]
theorem relSuff_empty {X : Type*} (R : X → X → Prop) :
    relSuff R ∅ = Set.univ :=
  KripkeFrame.suffRel_empty R

/-- Co-additivity of relational sufficiency: $[[R]](Y \cup Z) = [[R]](Y) \cap [[R]](Z)$
(eq. `(3.3)`). -/
@[simp, grind =]
theorem relSuff_union {X : Type*} (R : X → X → Prop) (Y Z : Set X) :
    relSuff R (Y ∪ Z) = relSuff R Y ∩ relSuff R Z :=
  KripkeFrame.suffRel_union R Y Z

/-- Complement identity `\label{necsuff}`: $[[R]](Y) = [X^2 \setminus R](-Y)$. -/
theorem relSuff_eq_boxRel_compl {X : Type*} (R : X → X → Prop) (Y : Set X) :
    relSuff R Y = KripkeFrame.boxRel (fun x y ↦ ¬ R x y) Yᶜ :=
  KripkeFrame.suffRel_eq_boxRel_compl R Y

/-- Equivalent diamond complement form:
$[[R]](Y) = (\langle X^2 \setminus R \rangle(Y))^{\mathrm{c}}$. -/
theorem relSuff_eq_compl_diamond {X : Type*} (R : X → X → Prop) (Y : Set X) :
    relSuff R Y = (KripkeFrame.diamondRel (fun x y ↦ ¬ R x y) Y)ᶜ := by
  rw [relSuff_def, ← KripkeFrame.compl_suffRel, compl_compl]

/-- The dual operator $g^\star(a) \coloneqq -g(a)$ on a Boolean algebra `B`. -/
def suffDualOp {B : Type*} [BooleanAlgebra B] (g : B → B) (a : B) : B :=
  SufficiencyAlgebra.suffStar g a

/-- Definitional unfolding of `suffDualOp`. -/
lemma suffDualOp_def {B : Type*} [BooleanAlgebra B] (g : B → B) (a : B) :
    suffDualOp g a = SufficiencyAlgebra.suffStar g a := rfl

/-- Pointwise evaluation of `suffDualOp`. -/
@[simp, grind =]
lemma suffDualOp_apply {B : Type*} [BooleanAlgebra B] (g : B → B) (a : B) :
    suffDualOp g a = (g a)ᶜ := rfl

/-- Theorem `\label{thm:necsuff}`: an operator $g \colon B \to B$ on a Boolean algebra `B` is a
sufficiency operator if and only if $g^\star(a) = -g(a)$ is a possibility operator. -/
theorem isSufficiencyOp_iff_possibilityOp {B : Type*} [BooleanAlgebra B] (g : B → B) :
    (g ⊥ = ⊤ ∧ ∀ a b : B, g (a ⊔ b) = g a ⊓ g b) ↔
      (suffDualOp g ⊥ = ⊥ ∧ ∀ a b : B, suffDualOp g (a ⊔ b) = suffDualOp g a ⊔ suffDualOp g b) :=
  SufficiencyAlgebra.isSufficiencyOp_iff_possibility g

/-! ### Discrete duality for sufficiency algebras and sufficiency frames -/

/-- Theorem `\label{thm: repsuff1}(1)`: the complex algebra $\mathsf{Cm}(X) =
\langle 2^X, [[R]] \rangle$ of a sufficiency frame $\langle X, R \rangle$ is a sufficiency
algebra. -/
@[instance_reducible]
def suffComplexAlgebra_isSufficiencyAlgebra {X : Type*} (R : X → X → Prop) :
    SufficiencyAlgebra (KripkeFrame.SuffComplexAlgebra R) :=
  KripkeFrame.SuffComplexAlgebra.instSufficiencyAlgebra R

/-- Theorem `\label{thm: repsuff1}(2)`: for any nontrivial sufficiency algebra `B`, the canonical
structure $\mathsf{Cs}(\mathcal{B}) = \langle \Ult(B), R_g \rangle$ has a nonempty universe of
ultrafilters and hence is a sufficiency frame. -/
theorem canonicalSuffFrame_nonempty (B : Type*) [SufficiencyAlgebra B] [Nontrivial B] :
    Nonempty (ModalAlgebra.PrimeFilter B) := by
  have hnot : ¬ ((⊤ : B) ≤ ⊥) := not_le_of_gt bot_lt_top
  obtain ⟨P, hP, -, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact ⟨⟨P, hP⟩⟩

/-- Theorem `\label{thm: repsuff2}(1)`: every sufficiency algebra `B` embeds injectively into the
complex algebra $\mathsf{Cm}(\mathsf{Cs}(B))$ of its canonical structure via the Stone map
$h(b) = \{F \in \Ult(B) \mid b \in F\}$. -/
theorem suffAlgebra_stone_embedding (B : Type*) [SufficiencyAlgebra B] :
    Function.Injective (SufficiencyAlgebra.stoneSufficiencyHom B) :=
  SufficiencyAlgebra.stoneSufficiencyHom_injective

/-- Theorem `\label{thm: repsuff2}(2)`: every sufficiency frame $\langle X, R \rangle$ embeds
into the canonical structure $\mathsf{Cs}(\mathsf{Cm}(X))$ of its complex algebra via
$k(x) = {\uparrow_{\subseteq}\{x\}}$. -/
theorem suffFrame_embedding {X : Type*} (R : X → X → Prop) :
    IsFrameEmbedding R
      (SufficiencyAlgebra.ultrafilterSuffRel (B := KripkeFrame.SuffComplexAlgebra R))
      (KripkeFrame.SuffComplexAlgebra.principalPrimeFilter (R := R)) :=
  ⟨KripkeFrame.SuffComplexAlgebra.principalPrimeFilter_injective R,
    fun x y ↦ (KripkeFrame.principalPrimeFilter_ultrafilterSuffRel_iff x y).symm⟩

/-! ### Co-transitivity, diversity relations, and diversity algebras -/

/-- A binary relation `R` on `X` is co-transitive if and only if its complement $\neg R$ is
transitive. -/
theorem cotransitive_iff_compl_trans {X : Type*} (R : X → X → Prop) :
    IsCotransitive R ↔ IsTrans X (fun x y ↦ ¬ R x y) :=
  isCotransitive_iff_isTrans_compl R

/-- A binary relation `R` on `X` is a diversity relation (`FDiv1`–`FDiv3`) if and only if its
complement $\neg R$ is an equivalence relation on `X`. -/
theorem diversityRel_iff_compl_equivalence {X : Type*} (R : X → X → Prop) :
    IsDiversityRel R ↔ Equivalence (fun x y ↦ ¬ R x y) :=
  isDiversityRel_iff_equivalence_compl R

/-- The complement $\neg \theta$ of the equivalence relation of an approximation space
`A : ApproximationSpace X` is a diversity relation on `X`. -/
theorem ApproximationSpace.complRel_isDiversityRel {X : Type*} (A : ApproximationSpace X) :
    IsDiversityRel (fun x y ↦ ¬ A.rel x y) :=
  isDiversityRel_compl_equivalence A.equiv

/-- Every diversity relation `R` on `X` determines an approximation space on `X` with
equivalence relation $\theta = X^2 \setminus R$. -/
def ApproximationSpace.ofDiversityRel {X : Type*} {R : X → X → Prop} (hR : IsDiversityRel R) :
    ApproximationSpace X where
  rel x y := ¬ R x y
  equiv := (isDiversityRel_iff_equivalence_compl R).mp hR

/-- Unfolding `ApproximationSpace.rel` on `ApproximationSpace.ofDiversityRel hR`. -/
@[simp, grind =]
lemma ApproximationSpace.ofDiversityRel_rel {X : Type*} {R : X → X → Prop}
    (hR : IsDiversityRel R) (x y : X) :
    (ApproximationSpace.ofDiversityRel hR).rel x y ↔ ¬ R x y := Iff.rfl

/-- Every diversity algebra satisfies the three defining axioms `(Div1)` $g(a) \le -a$,
`(Div2)` $a \le g(g(a))$, and `(Div3)` $g(a) \le g(-g(a))$. -/
theorem diversityAlgebra_axioms {B : Type*} [DiversityAlgebra B] (a : B) :
    SufficiencyAlgebra.suff a ≤ aᶜ ∧
      a ≤ SufficiencyAlgebra.suff (SufficiencyAlgebra.suff a) ∧
      SufficiencyAlgebra.suff a ≤ SufficiencyAlgebra.suff (SufficiencyAlgebra.suff a)ᶜ :=
  ⟨DiversityAlgebra.suff_le_compl a, DiversityAlgebra.le_suff_suff a,
    DiversityAlgebra.suff_le_suff_compl a⟩

/-! ### Discrete duality for diversity algebras and diversity frames -/

/-- Theorem `\label{thm: repdiv1}(1)`: the complex algebra of a diversity frame
$\langle X, R \rangle$ is a diversity algebra. -/
@[instance_reducible]
def diversityComplexAlgebra_isDiversityAlgebra {X : Type*} (R : X → X → Prop)
    (hR : IsDiversityRel R) :
    DiversityAlgebra (KripkeFrame.SuffComplexAlgebra R) :=
  KripkeFrame.SuffComplexAlgebra.instDiversityAlgebra R hR

/-- Theorem `\label{thm: repdiv1}(2)`: for any nontrivial diversity algebra `B`, the canonical
structure $\mathsf{Cs}(\mathcal{B}) = \langle \Ult(B), R_g \rangle$ is a diversity frame
(nonempty universe with a diversity relation). -/
theorem canonicalDiversityFrame_isDiversityRel (B : Type*) [DiversityAlgebra B] [Nontrivial B] :
    Nonempty (ModalAlgebra.PrimeFilter B) ∧
      IsDiversityRel (SufficiencyAlgebra.ultrafilterSuffRel (B := B)) :=
  ⟨canonicalSuffFrame_nonempty B, DiversityAlgebra.isDiversityRel_ultrafilterSuffRel B⟩

/-- Theorem `\label{thm: repdiv2}(1)`: every diversity algebra `B` embeds injectively into the
complex algebra of its canonical structure via the Stone map $h$. -/
theorem diversityAlgebra_stone_embedding (B : Type*) [DiversityAlgebra B] :
    Function.Injective (SufficiencyAlgebra.stoneSufficiencyHom B) :=
  DiversityAlgebra.stoneSufficiencyHom_injective B

/-- Theorem `\label{thm: repdiv2}(2)`: every diversity frame $\langle X, R \rangle$ embeds into
the canonical structure of its complex algebra via $k(x) = {\uparrow_{\subseteq}\{x\}}$. -/
theorem diversityFrame_embedding {X : Type*} (R : X → X → Prop) (hR : IsDiversityRel R) :
    IsDiversityRel
        (SufficiencyAlgebra.ultrafilterSuffRel (B := KripkeFrame.SuffComplexAlgebra R)) ∧
      IsFrameEmbedding R
        (SufficiencyAlgebra.ultrafilterSuffRel (B := KripkeFrame.SuffComplexAlgebra R))
        (KripkeFrame.SuffComplexAlgebra.principalPrimeFilter (R := R)) := by
  obtain ⟨hDiv, hinj, hrel⟩ := KripkeFrame.principalPrimeFilter_diversity_embedding R hR
  exact ⟨hDiv, hinj, fun x y ↦ (hrel x y).symm⟩

/-- Section 3 (p. 6): when $R = X^2 \setminus \theta$ is the diversity relation complementary to
the equivalence relation $\theta$ of an approximation space `A`, the relational sufficiency
operator $[[R]](Y)$ coincides with the Pawlak lower approximation
$\underline{Y^{\mathrm{c}}}_\theta$. -/
theorem relSuff_compl_eq_lowerApprox_compl {X : Type*} (A : ApproximationSpace X) (Y : Set X) :
    relSuff (fun x y ↦ ¬ A.rel x y) Y = A.lowerApprox Yᶜ := by
  ext x
  simp only [mem_relSuff_iff, ApproximationSpace.mem_lowerApprox_iff, Set.mem_compl_iff]
  exact ⟨fun h y hxy hyY ↦ h y hyY hxy, fun h y hyY hxy ↦ h y hxy hyY⟩

/-- Nontriviality witness: there exists a nontrivial diversity algebra on `Fin 2` whose
sufficiency operator is neither the identity nor constant top. -/
theorem exists_nontrivial_diversityAlgebra :
    ∃ (B : Type) (_ : DiversityAlgebra B) (_ : Nontrivial B),
      ∃ a : B, SufficiencyAlgebra.suff a ≠ a ∧ SufficiencyAlgebra.suff a ≠ ⊤ :=
  DiversityAlgebra.exists_nontrivial

end

end Papers.arxiv_2601_05843
