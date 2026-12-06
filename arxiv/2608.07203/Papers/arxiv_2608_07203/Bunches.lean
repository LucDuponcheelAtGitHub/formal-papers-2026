module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.Defs
public import Papers.arxiv_2608_07203.Embedding
public import Papers.arxiv_2608_07203.BBICompleteness

/-!
# Bunched Assumption Calculus HBBI* for Boolean Bunched Implications

This module formalizes the bunched assumption calculus **HBBI*** from Section 4 and Appendix A.1
of Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of Bunched
Implications" (`arXiv:2608.07203v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

We formalize both:
1. The raw bunched calculus `HBBIBunchRawDerives` matching the printed rules of Section 4,
   together with resource-model counterexamples refuting soundness of unrestricted magic-wand
   export, derivability of the multiplicative unit under $\varnothing_{Mult}$, and the
   multiplicative deduction theorem at $\Gamma = \varnothing_{Mult}$.
2. The repaired bunched calculus `HBBIBunchDerives`, which restricts the global magic-wand
   import/export rules to the empty additive context $\varnothing_{Add}$ (uniformly with
   separating monotonicity) and includes the multiplicative unit rule
   $\varnothing_{Mult} \vdash I$, matching $\mathcal{T}(\varnothing_{Mult}) = I$. For
   `HBBIBunchDerives`, all translation, weakening, contraction, deduction, detachment,
   equivalence, and relational resource-frame completeness results of Section 4 and Appendix A.1
   hold unconditionally.

## Main declarations

- Bunches, contexts, equivalence, and formula translation: `Bunch`, `BunchContext`,
  `BunchContext.plug`, `BunchEquiv`, `bunchTranslate`, `bunchTranslate_iff_of_bunchEquiv`.
- Raw bunched calculus and counterexamples: `HBBIBunchRawDerives`, `Bunch.hasFormulaLeaf`,
  `hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false`, `not_bbiDerives_unitI`,
  `not_hbbiBunchRawDerives_emptyMult_unitI`, `not_hbbiBunchRawDerives_deduction_mult`,
  `not_hbbiBunchRawDerives_wand2_sound`.
- Repaired bunched calculus and metatheorems: `HBBIBunchDerives`, `lemma_HBBI_star_a`,
  `HBBI_Weakening_lemma`, `HBBI_Contraction_lemma`, `HBBI_star_Completeness_b1`,
  `hbbiBunchDerives_self_translate`, `HBBI_star_Completeness_b2`,
  `hbbiBunchDerives_iff_bbiDerives`, `deduction_theorem_hbbi_star_add`,
  `deduction_theorem_hbbi_star_mult`, `detachment_hbbi_star_add`,
  `detachment_hbbi_star_mp_mult`, `detachment_hbbi_star_mult`, `hbbi_star_complete`.

## Source correspondence

- `main_archive_version.tex` (Section 4, L513–526): `Bunch`, `BunchContext`, `BunchEquiv`.
- `main_archive_version.tex` (Section 4, L589–660): `HBBIBunchRawDerives` and `HBBIBunchDerives`.
- `main_archive_version.tex` (Section 4, Def. 4.9, L672–682): `bunchTranslate`.
- `main_archive_version.tex` (Section 4, Lemma 4.8, L662, App. L1051–1070): `lemma_HBBI_star_a`.
- `main_archive_version.tex` (Appendix A.1, Lemma A.1, L1075–1100): `HBBI_Weakening_lemma`,
  `HBBI_Contraction_lemma`.
- `main_archive_version.tex` (Section 4, Lemma 4.10, L685, App. L1134–1156):
  `HBBI_star_Completeness_b1`.
- `main_archive_version.tex` (Section 4, Theorem 4.11(b)–(c), L696–706, App. L1196–1252):
  `deduction_theorem_hbbi_star_add`, `deduction_theorem_hbbi_star_mult`.
- `main_archive_version.tex` (Section 4, Theorem 4.12(b)–(c), L708–722, App. L1255–1259):
  `detachment_hbbi_star_add`, `detachment_hbbi_star_mp_mult`, `detachment_hbbi_star_mult`.
- `main_archive_version.tex` (Section 4, Lemma 4.13, L724–731, App. L1263–1280):
  `HBBI_star_Completeness_b2`, `hbbiBunchDerives_iff_bbiDerives`.
- `main_archive_version.tex` (Observation 4.14, L733–735): `hbbi_star_complete`.

## Formalization Notes

In `arXiv:2608.07203v1` (Section 4, L589–660), Rules 7 and 8 of **HBBI*** allow arbitrary
assumption bunches $\Gamma$ in the premise of $[\mathrel{-\mkern-6mu*} 1]$ and
$[\mathrel{-\mkern-6mu*} 2]$ (rather than $\varnothing_{Add}$ as in Rule 6), and no axiom rule is
given for the multiplicative empty bunch $\varnothing_{Mult}$ (whose translation is
$\mathcal{T}(\varnothing_{Mult}) = I$). As formalized below:
- Unrestricted Rule 8 derives $p_0 \vdash \top \mathrel{-\mkern-6mu*} p_0$ from $p_0 \vdash p_0$,
  whereas $\not\vdash_{\mathbf{BBI}} p_0 \to (\top \mathrel{-\mkern-6mu*} p_0)$
  (`not_hbbiBunchRawDerives_wand2_sound`), refuting Lemma 4.10 for raw **HBBI***.
- Every bunch derivable in raw **HBBI*** without formula leaves is already a theorem of **BBI**
  (`hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false`); since $\not\vdash_{\mathbf{BBI}} I$
  and $\not\vdash_{\mathbf{BBI}} p_0 \mathrel{-\mkern-6mu*} p_0$ on a 2-element resource frame,
  raw **HBBI*** derives neither $\varnothing_{Mult} \vdash I$
  (`not_hbbiBunchRawDerives_emptyMult_unitI`, refuting Lemma 4.13) nor
  $\varnothing_{Mult} \vdash p_0 \mathrel{-\mkern-6mu*} p_0$ despite
  $p_0, \varnothing_{Mult} \vdash p_0$ (`not_hbbiBunchRawDerives_deduction_mult`, refuting
  Theorem 4.11(c)).
Restricting Rules 7 and 8 to premise bunch $\varnothing_{Add}$ and adding
$\varnothing_{Mult} \vdash I$ in `HBBIBunchDerives` restores all results of Section 4 and
Appendix A.1.
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section BunchesAndTranslation

/-- Trees of BBI assumptions built from formula leaves, additive unit $\varnothing_{Add}$ and
combination `add` ($\Gamma_1 ; \Gamma_2$), and multiplicative unit $\varnothing_{Mult}$ and
combination `mult` ($\Gamma_1 , \Gamma_2$). -/
inductive Bunch (K : Type u) : Type u
  /-- Formula leaf $\varphi$. -/
  | form (φ : BBIFormula K) : Bunch K
  /-- Additive empty bunch $\varnothing_{Add}$. -/
  | emptyAdd : Bunch K
  /-- Multiplicative empty bunch $\varnothing_{Mult}$. -/
  | emptyMult : Bunch K
  /-- Additive combination $\Gamma_1 ; \Gamma_2$. -/
  | add (Γ₁ Γ₂ : Bunch K) : Bunch K
  /-- Multiplicative combination $\Gamma_1 , \Gamma_2$. -/
  | mult (Γ₁ Γ₂ : Bunch K) : Bunch K

namespace Bunch

/-- Default bunch $\varnothing_{Add}$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) : Inhabited (Bunch K) := ⟨.emptyAdd⟩

/-- `Bunch K` has distinct additive and multiplicative units. -/
instance instNontrivial (K : Type u) : Nontrivial (Bunch K) :=
  ⟨⟨.emptyAdd, .emptyMult, by rintro ⟨⟩⟩⟩

/-- Boolean predicate testing whether a bunch contains at least one formula leaf. -/
@[expose, nolint defsWithUnderscore]
def hasFormulaLeaf {K : Type u} : Bunch K → Bool
  | .form _ => true
  | .emptyAdd => false
  | .emptyMult => false
  | .add Γ₁ Γ₂ => Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf
  | .mult Γ₁ Γ₂ => Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf

/-- Definitional expansion of `Bunch.hasFormulaLeaf`. -/
lemma hasFormulaLeaf_def {K : Type u} (Γ : Bunch K) :
    Γ.hasFormulaLeaf = match Γ with
      | .form _ => true
      | .emptyAdd => false
      | .emptyMult => false
      | .add Γ₁ Γ₂ => Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf
      | .mult Γ₁ Γ₂ => Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf := by
  cases Γ <;> rfl

/-- `hasFormulaLeaf` on formula leaves. -/
@[simp] lemma hasFormulaLeaf_form {K : Type u} (φ : BBIFormula K) :
    (form φ).hasFormulaLeaf = true := rfl

/-- `hasFormulaLeaf` on $\varnothing_{Add}$. -/
@[simp] lemma hasFormulaLeaf_emptyAdd {K : Type u} :
    (emptyAdd : Bunch K).hasFormulaLeaf = false := rfl

/-- `hasFormulaLeaf` on $\varnothing_{Mult}$. -/
@[simp] lemma hasFormulaLeaf_emptyMult {K : Type u} :
    (emptyMult : Bunch K).hasFormulaLeaf = false := rfl

/-- `hasFormulaLeaf` on additive combinations. -/
@[simp] lemma hasFormulaLeaf_add {K : Type u} (Γ₁ Γ₂ : Bunch K) :
    (add Γ₁ Γ₂).hasFormulaLeaf = (Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf) := rfl

/-- `hasFormulaLeaf` on multiplicative combinations. -/
@[simp] lemma hasFormulaLeaf_mult {K : Type u} (Γ₁ Γ₂ : Bunch K) :
    (mult Γ₁ Γ₂).hasFormulaLeaf = (Γ₁.hasFormulaLeaf || Γ₂.hasFormulaLeaf) := rfl

end Bunch

/-- One-hole contexts $\Gamma[-]$ for sub-bunch replacement inside a `Bunch K`. -/
inductive BunchContext (K : Type u) : Type u
  /-- The empty context $[-]$. -/
  | hole : BunchContext K
  /-- Left additive context $C[-] ; \Delta$. -/
  | addL (C : BunchContext K) (Δ : Bunch K) : BunchContext K
  /-- Right additive context $\Delta ; C[-]$. -/
  | addR (Δ : Bunch K) (C : BunchContext K) : BunchContext K
  /-- Left multiplicative context $C[-] , \Delta$. -/
  | multL (C : BunchContext K) (Δ : Bunch K) : BunchContext K
  /-- Right multiplicative context $\Delta , C[-]$. -/
  | multR (Δ : Bunch K) (C : BunchContext K) : BunchContext K

namespace BunchContext

/-- Default bunch context `hole`. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) : Inhabited (BunchContext K) := ⟨.hole⟩

variable {K : Type u}

/-- Plugging a sub-bunch $\Delta$ into the hole of a context $C[-]$ to form $C[\Delta]$. -/
@[expose, nolint defsWithUnderscore]
def plug : BunchContext K → Bunch K → Bunch K
  | .hole, Γ => Γ
  | .addL C Δ, Γ => .add (C.plug Γ) Δ
  | .addR Δ C, Γ => .add Δ (C.plug Γ)
  | .multL C Δ, Γ => .mult (C.plug Γ) Δ
  | .multR Δ C, Γ => .mult Δ (C.plug Γ)

/-- Definitional expansion of `BunchContext.plug`. -/
lemma plug_def (C : BunchContext K) (Γ : Bunch K) :
    C.plug Γ = match C with
      | .hole => Γ
      | .addL C' Δ => .add (C'.plug Γ) Δ
      | .addR Δ C' => .add Δ (C'.plug Γ)
      | .multL C' Δ => .mult (C'.plug Γ) Δ
      | .multR Δ C' => .mult Δ (C'.plug Γ) := by
  cases C <;> rfl

/-- Plugging into `hole`. -/
@[simp] lemma plug_hole (Γ : Bunch K) : (hole : BunchContext K).plug Γ = Γ := rfl

/-- Plugging into `addL`. -/
@[simp] lemma plug_addL (C : BunchContext K) (Δ Γ : Bunch K) :
    (addL C Δ).plug Γ = .add (C.plug Γ) Δ := rfl

/-- Plugging into `addR`. -/
@[simp] lemma plug_addR (Δ : Bunch K) (C : BunchContext K) (Γ : Bunch K) :
    (addR Δ C).plug Γ = .add Δ (C.plug Γ) := rfl

/-- Plugging into `multL`. -/
@[simp] lemma plug_multL (C : BunchContext K) (Δ Γ : Bunch K) :
    (multL C Δ).plug Γ = .mult (C.plug Γ) Δ := rfl

/-- Plugging into `multR`. -/
@[simp] lemma plug_multR (Δ : Bunch K) (C : BunchContext K) (Γ : Bunch K) :
    (multR Δ C).plug Γ = .mult Δ (C.plug Γ) := rfl

/-- Boolean predicate testing whether the side-bunches of a context contain a formula leaf. -/
@[expose, nolint defsWithUnderscore]
def hasFormulaLeaf : BunchContext K → Bool
  | .hole => false
  | .addL C Δ => C.hasFormulaLeaf || Δ.hasFormulaLeaf
  | .addR Δ C => Δ.hasFormulaLeaf || C.hasFormulaLeaf
  | .multL C Δ => C.hasFormulaLeaf || Δ.hasFormulaLeaf
  | .multR Δ C => Δ.hasFormulaLeaf || C.hasFormulaLeaf

/-- Definitional expansion of `BunchContext.hasFormulaLeaf`. -/
lemma hasFormulaLeaf_def (C : BunchContext K) :
    C.hasFormulaLeaf = match C with
      | .hole => false
      | .addL C' Δ => C'.hasFormulaLeaf || Δ.hasFormulaLeaf
      | .addR Δ C' => Δ.hasFormulaLeaf || C'.hasFormulaLeaf
      | .multL C' Δ => C'.hasFormulaLeaf || Δ.hasFormulaLeaf
      | .multR Δ C' => Δ.hasFormulaLeaf || C'.hasFormulaLeaf := by
  cases C <;> rfl

/-- `hasFormulaLeaf` on `hole`. -/
@[simp] lemma hasFormulaLeaf_hole : (hole : BunchContext K).hasFormulaLeaf = false := rfl

/-- `hasFormulaLeaf` on `addL`. -/
@[simp] lemma hasFormulaLeaf_addL (C : BunchContext K) (Δ : Bunch K) :
    (addL C Δ).hasFormulaLeaf = (C.hasFormulaLeaf || Δ.hasFormulaLeaf) := rfl

/-- `hasFormulaLeaf` on `addR`. -/
@[simp] lemma hasFormulaLeaf_addR (Δ : Bunch K) (C : BunchContext K) :
    (addR Δ C).hasFormulaLeaf = (Δ.hasFormulaLeaf || C.hasFormulaLeaf) := rfl

/-- `hasFormulaLeaf` on `multL`. -/
@[simp] lemma hasFormulaLeaf_multL (C : BunchContext K) (Δ : Bunch K) :
    (multL C Δ).hasFormulaLeaf = (C.hasFormulaLeaf || Δ.hasFormulaLeaf) := rfl

/-- `hasFormulaLeaf` on `multR`. -/
@[simp] lemma hasFormulaLeaf_multR (Δ : Bunch K) (C : BunchContext K) :
    (multR Δ C).hasFormulaLeaf = (Δ.hasFormulaLeaf || C.hasFormulaLeaf) := rfl

/-- Formula-leaf characterization for `C.plug Δ`. -/
@[simp] theorem hasFormulaLeaf_plug (C : BunchContext K) (Δ : Bunch K) :
    (C.plug Δ).hasFormulaLeaf = (C.hasFormulaLeaf || Δ.hasFormulaLeaf) := by
  induction C with
  | hole =>
    simp only [plug_hole, hasFormulaLeaf_hole]
    cases Δ.hasFormulaLeaf <;> rfl
  | addL C' E ih =>
    simp only [plug_addL, Bunch.hasFormulaLeaf_add, hasFormulaLeaf_addL, ih]
    cases C'.hasFormulaLeaf <;> cases Δ.hasFormulaLeaf <;> cases E.hasFormulaLeaf <;> rfl
  | addR E C' ih =>
    simp only [plug_addR, Bunch.hasFormulaLeaf_add, hasFormulaLeaf_addR, ih]
    cases E.hasFormulaLeaf <;> cases C'.hasFormulaLeaf <;> cases Δ.hasFormulaLeaf <;> rfl
  | multL C' E ih =>
    simp only [plug_multL, Bunch.hasFormulaLeaf_mult, hasFormulaLeaf_multL, ih]
    cases C'.hasFormulaLeaf <;> cases Δ.hasFormulaLeaf <;> cases E.hasFormulaLeaf <;> rfl
  | multR E C' ih =>
    simp only [plug_multR, Bunch.hasFormulaLeaf_mult, hasFormulaLeaf_multR, ih]
    cases E.hasFormulaLeaf <;> cases C'.hasFormulaLeaf <;> cases Δ.hasFormulaLeaf <;> rfl

end BunchContext

/-- Bunch equivalence $\Gamma \equiv \Delta$ generated by the commutative monoid equations for
$(\varnothing_{Add}, ;)$ and $(\varnothing_{Mult}, ,)$ together with congruence under
`BunchContext.plug`. -/
inductive BunchEquiv {K : Type u} : Bunch K → Bunch K → Prop
  /-- Reflexivity $\Gamma \equiv \Gamma$. -/
  | refl (Γ : Bunch K) : BunchEquiv Γ Γ
  /-- Symmetry: if $\Gamma \equiv \Delta$, then $\Delta \equiv \Gamma$. -/
  | symm {Γ Δ : Bunch K} : BunchEquiv Γ Δ → BunchEquiv Δ Γ
  /-- Transitivity: if $\Gamma \equiv \Delta$ and $\Delta \equiv E$, then $\Gamma \equiv E$. -/
  | trans {Γ Δ E : Bunch K} : BunchEquiv Γ Δ → BunchEquiv Δ E → BunchEquiv Γ E
  /-- Left additive unit $\varnothing_{Add} ; \Gamma \equiv \Gamma$. -/
  | add_empty_left (Γ : Bunch K) : BunchEquiv (.add .emptyAdd Γ) Γ
  /-- Right additive unit $\Gamma ; \varnothing_{Add} \equiv \Gamma$. -/
  | add_empty_right (Γ : Bunch K) : BunchEquiv (.add Γ .emptyAdd) Γ
  /-- Additive commutativity $\Gamma ; \Delta \equiv \Delta ; \Gamma$. -/
  | add_comm (Γ Δ : Bunch K) : BunchEquiv (.add Γ Δ) (.add Δ Γ)
  /-- Additive associativity $(\Gamma ; \Delta) ; E \equiv \Gamma ; (\Delta ; E)$. -/
  | add_assoc (Γ Δ E : Bunch K) : BunchEquiv (.add (.add Γ Δ) E) (.add Γ (.add Δ E))
  /-- Left multiplicative unit $\varnothing_{Mult} , \Gamma \equiv \Gamma$. -/
  | mult_empty_left (Γ : Bunch K) : BunchEquiv (.mult .emptyMult Γ) Γ
  /-- Right multiplicative unit $\Gamma , \varnothing_{Mult} \equiv \Gamma$. -/
  | mult_empty_right (Γ : Bunch K) : BunchEquiv (.mult Γ .emptyMult) Γ
  /-- Multiplicative commutativity $\Gamma , \Delta \equiv \Delta , \Gamma$. -/
  | mult_comm (Γ Δ : Bunch K) : BunchEquiv (.mult Γ Δ) (.mult Δ Γ)
  /-- Multiplicative associativity $(\Gamma , \Delta) , E \equiv \Gamma , (\Delta , E)$. -/
  | mult_assoc (Γ Δ E : Bunch K) : BunchEquiv (.mult (.mult Γ Δ) E) (.mult Γ (.mult Δ E))
  /-- Sub-bunch congruence: if $\Delta \equiv \Delta'$, then $C[\Delta] \equiv C[\Delta']$. -/
  | plug_cong (C : BunchContext K) {Δ Δ' : Bunch K} :
      BunchEquiv Δ Δ' → BunchEquiv (C.plug Δ) (C.plug Δ')

namespace BunchEquiv

variable {K : Type u}

/-- Congruence of `BunchEquiv` across both arguments of `Bunch.add`. -/
theorem add_cong {Γ₁ Γ₂ Δ₁ Δ₂ : Bunch K}
    (h₁ : BunchEquiv Γ₁ Γ₂) (h₂ : BunchEquiv Δ₁ Δ₂) :
    BunchEquiv (.add Γ₁ Δ₁) (.add Γ₂ Δ₂) :=
  .trans (.plug_cong (.addL .hole Δ₁) h₁) (.plug_cong (.addR Γ₂ .hole) h₂)

/-- Congruence of `BunchEquiv` across both arguments of `Bunch.mult`. -/
theorem mult_cong {Γ₁ Γ₂ Δ₁ Δ₂ : Bunch K}
    (h₁ : BunchEquiv Γ₁ Γ₂) (h₂ : BunchEquiv Δ₁ Δ₂) :
    BunchEquiv (.mult Γ₁ Δ₁) (.mult Γ₂ Δ₂) :=
  .trans (.plug_cong (.multL .hole Δ₁) h₁) (.plug_cong (.multR Γ₂ .hole) h₂)

/-- `Bunch.hasFormulaLeaf` is invariant under `BunchEquiv`. -/
theorem hasFormulaLeaf_eq {Γ Δ : Bunch K} (h : BunchEquiv Γ Δ) :
    Γ.hasFormulaLeaf = Δ.hasFormulaLeaf := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_empty_left b =>
    simp only [Bunch.hasFormulaLeaf_add, Bunch.hasFormulaLeaf_emptyAdd]
    cases b.hasFormulaLeaf <;> rfl
  | add_empty_right b =>
    simp only [Bunch.hasFormulaLeaf_add, Bunch.hasFormulaLeaf_emptyAdd]
    cases b.hasFormulaLeaf <;> rfl
  | add_comm a b =>
    simp only [Bunch.hasFormulaLeaf_add]
    cases a.hasFormulaLeaf <;> cases b.hasFormulaLeaf <;> rfl
  | add_assoc a b c =>
    simp only [Bunch.hasFormulaLeaf_add]
    cases a.hasFormulaLeaf <;> cases b.hasFormulaLeaf <;> cases c.hasFormulaLeaf <;> rfl
  | mult_empty_left b =>
    simp only [Bunch.hasFormulaLeaf_mult, Bunch.hasFormulaLeaf_emptyMult]
    cases b.hasFormulaLeaf <;> rfl
  | mult_empty_right b =>
    simp only [Bunch.hasFormulaLeaf_mult, Bunch.hasFormulaLeaf_emptyMult]
    cases b.hasFormulaLeaf <;> rfl
  | mult_comm a b =>
    simp only [Bunch.hasFormulaLeaf_mult]
    cases a.hasFormulaLeaf <;> cases b.hasFormulaLeaf <;> rfl
  | mult_assoc a b c =>
    simp only [Bunch.hasFormulaLeaf_mult]
    cases a.hasFormulaLeaf <;> cases b.hasFormulaLeaf <;> cases c.hasFormulaLeaf <;> rfl
  | plug_cong C _ ih =>
    simp only [BunchContext.hasFormulaLeaf_plug, ih]

end BunchEquiv

/-- Formula translation $\mathcal{T}(-)$ from bunches into `BBIFormula K`, mapping
$\varnothing_{Add}$ to $\top$, $\varnothing_{Mult}$ to $I$, `;` to $\land$, and `,` to $*$. -/
@[expose, nolint defsWithUnderscore]
def bunchTranslate {K : Type u} : Bunch K → BBIFormula K
  | .form φ => φ
  | .emptyAdd => .top
  | .emptyMult => .unitI
  | .add Γ₁ Γ₂ => (bunchTranslate Γ₁).and (bunchTranslate Γ₂)
  | .mult Γ₁ Γ₂ => (bunchTranslate Γ₁).sepConj (bunchTranslate Γ₂)

/-- Definitional expansion of `bunchTranslate`. -/
lemma bunchTranslate_def {K : Type u} (Γ : Bunch K) :
    bunchTranslate Γ = match Γ with
      | .form φ => φ
      | .emptyAdd => .top
      | .emptyMult => .unitI
      | .add Γ₁ Γ₂ => (bunchTranslate Γ₁).and (bunchTranslate Γ₂)
      | .mult Γ₁ Γ₂ => (bunchTranslate Γ₁).sepConj (bunchTranslate Γ₂) := by
  cases Γ <;> rfl

/-- `bunchTranslate` on formula leaves. -/
@[simp] lemma bunchTranslate_form {K : Type u} (φ : BBIFormula K) :
    bunchTranslate (.form φ) = φ := rfl

/-- `bunchTranslate` on $\varnothing_{Add}$. -/
@[simp] lemma bunchTranslate_emptyAdd {K : Type u} :
    bunchTranslate (.emptyAdd : Bunch K) = .top := rfl

/-- `bunchTranslate` on $\varnothing_{Mult}$. -/
@[simp] lemma bunchTranslate_emptyMult {K : Type u} :
    bunchTranslate (.emptyMult : Bunch K) = .unitI := rfl

/-- `bunchTranslate` on additive combinations. -/
@[simp] lemma bunchTranslate_add {K : Type u} (Γ₁ Γ₂ : Bunch K) :
    bunchTranslate (.add Γ₁ Γ₂) = (bunchTranslate Γ₁).and (bunchTranslate Γ₂) := rfl

/-- `bunchTranslate` on multiplicative combinations. -/
@[simp] lemma bunchTranslate_mult {K : Type u} (Γ₁ Γ₂ : Bunch K) :
    bunchTranslate (.mult Γ₁ Γ₂) = (bunchTranslate Γ₁).sepConj (bunchTranslate Γ₂) := rfl

private lemma bbi_and_iff_cong {K : Type u} {α₁ α₂ β₁ β₂ : BBIFormula K}
    (h₁ : BBIDerives (α₁.iff α₂)) (h₂ : BBIDerives (β₁.iff β₂)) :
    BBIDerives ((α₁.and β₁).iff (α₂.and β₂)) := by
  have step : BBIDerives ((α₁.iff α₂).imp ((β₁.iff β₂).imp ((α₁.and β₁).iff (α₂.and β₂)))) :=
    BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_iff,
        BBIExtDerives.eval_toPropForm_and]
      cases (BBIExtDerives.toPropForm α₁).eval v <;>
        cases (BBIExtDerives.toPropForm α₂).eval v <;>
        cases (BBIExtDerives.toPropForm β₁).eval v <;>
        cases (BBIExtDerives.toPropForm β₂).eval v <;> rfl)
  exact .mp (.mp step h₁) h₂

private lemma bbi_sep_iff_cong {K : Type u} {α₁ α₂ β₁ β₂ : BBIFormula K}
    (h₁ : BBIDerives (α₁.iff α₂)) (h₂ : BBIDerives (β₁.iff β₂)) :
    BBIDerives ((α₁.sepConj β₁).iff (α₂.sepConj β₂)) :=
  BBIExtDerives.iff_intro
    (.sep_mono (BBIExtDerives.iff_left h₁) (BBIExtDerives.iff_left h₂))
    (.sep_mono (BBIExtDerives.iff_right h₁) (BBIExtDerives.iff_right h₂))

/-- Equivalent bunches translate to provably equivalent formulas in `BBIDerives`. -/
theorem bunchTranslate_iff_of_bunchEquiv {K : Type u} {Γ Δ : Bunch K}
    (h : BunchEquiv Γ Δ) : BBIDerives ((bunchTranslate Γ).iff (bunchTranslate Δ)) := by
  induction h with
  | refl _ => exact BBIExtDerives.iff_refl _
  | symm _ ih => exact BBIExtDerives.iff_symm ih
  | trans _ _ ih1 ih2 => exact BBIExtDerives.iff_trans ih1 ih2
  | add_empty_left B =>
    simp only [bunchTranslate_add, bunchTranslate_emptyAdd]
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_iff, BBIExtDerives.eval_toPropForm_and,
        BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (bunchTranslate B)).eval v <;> rfl)
  | add_empty_right B =>
    simp only [bunchTranslate_add, bunchTranslate_emptyAdd]
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_iff, BBIExtDerives.eval_toPropForm_and,
        BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (bunchTranslate B)).eval v <;> rfl)
  | add_comm A B =>
    simp only [bunchTranslate_add]
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_iff, BBIExtDerives.eval_toPropForm_and]
      cases (BBIExtDerives.toPropForm (bunchTranslate A)).eval v <;>
        cases (BBIExtDerives.toPropForm (bunchTranslate B)).eval v <;> rfl)
  | add_assoc A B C =>
    simp only [bunchTranslate_add]
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_iff, BBIExtDerives.eval_toPropForm_and]
      cases (BBIExtDerives.toPropForm (bunchTranslate A)).eval v <;>
        cases (BBIExtDerives.toPropForm (bunchTranslate B)).eval v <;>
        cases (BBIExtDerives.toPropForm (bunchTranslate C)).eval v <;> rfl)
  | mult_empty_left B =>
    simp only [bunchTranslate_mult, bunchTranslate_emptyMult]
    exact BBIExtDerives.iff_intro (.b2 (bunchTranslate B)) (.b1 (bunchTranslate B))
  | mult_empty_right B =>
    simp only [bunchTranslate_mult, bunchTranslate_emptyMult]
    let A := bunchTranslate B
    exact BBIExtDerives.iff_intro
      (BBIExtDerives.imp_trans (.b3 A .unitI) (.b2 A))
      (BBIExtDerives.imp_trans (.b1 A) (.b3 .unitI A))
  | mult_comm A B =>
    simp only [bunchTranslate_mult]
    exact BBIExtDerives.iff_intro
      (.b3 (bunchTranslate A) (bunchTranslate B))
      (.b3 (bunchTranslate B) (bunchTranslate A))
  | mult_assoc A B C =>
    simp only [bunchTranslate_mult]
    exact BBIExtDerives.iff_intro
      (BBIExtDerives.sep_assoc_rev (bunchTranslate A) (bunchTranslate B) (bunchTranslate C))
      (.b4 (bunchTranslate A) (bunchTranslate B) (bunchTranslate C))
  | plug_cong C _ ih =>
    induction C with
    | hole => exact ih
    | addL C' E ihC =>
      simp only [BunchContext.plug_addL, bunchTranslate_add]
      exact bbi_and_iff_cong ihC (BBIExtDerives.iff_refl _)
    | addR E C' ihC =>
      simp only [BunchContext.plug_addR, bunchTranslate_add]
      exact bbi_and_iff_cong (BBIExtDerives.iff_refl _) ihC
    | multL C' E ihC =>
      simp only [BunchContext.plug_multL, bunchTranslate_mult]
      exact bbi_sep_iff_cong ihC (BBIExtDerives.iff_refl _)
    | multR E C' ihC =>
      simp only [BunchContext.plug_multR, bunchTranslate_mult]
      exact bbi_sep_iff_cong (BBIExtDerives.iff_refl _) ihC

end BunchesAndTranslation

section RawHBBIBunchCalculusAndRefutations

/-- Raw bunched assumption calculus reproducing the nine printed inference rules modulo
`BunchEquiv`, with unrestricted bunch contexts $\Gamma$ in `wand1` and `wand2` and without a
unit rule for $\varnothing_{Mult}$. -/
inductive HBBIBunchRawDerives {K : Type u} : Bunch K → BBIFormula K → Prop
  /-- Identity rule $\alpha \vdash \alpha$. -/
  | hyp (α : BBIFormula K) : HBBIBunchRawDerives (.form α) α
  /-- Additive weakening $C[\Gamma'] \vdash \alpha \implies
  C[\Gamma' ; \Gamma''] \vdash \alpha$. -/
  | weaken (C : BunchContext K) {Γ' : Bunch K} (Γ'' : Bunch K) {α : BBIFormula K} :
      HBBIBunchRawDerives (C.plug Γ') α → HBBIBunchRawDerives (C.plug (.add Γ' Γ'')) α
  /-- Additive contraction $C[\Gamma' ; \Gamma'] \vdash \alpha \implies
  C[\Gamma'] \vdash \alpha$. -/
  | contract (C : BunchContext K) {Γ' : Bunch K} {α : BBIFormula K} :
      HBBIBunchRawDerives (C.plug (.add Γ' Γ')) α → HBBIBunchRawDerives (C.plug Γ') α
  /-- Classical propositional axiom instance under arbitrary $\Gamma$. -/
  | cpc {Γ : Bunch K} {φ : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or φ → HBBIBunchRawDerives Γ φ
  /-- Multiplicative unit introduction axiom $\varphi \to (I * \varphi)$ under $\Gamma$. -/
  | b1 {Γ : Bunch K} (φ : BBIFormula K) :
      HBBIBunchRawDerives Γ (φ.imp (.sepConj .unitI φ))
  /-- Multiplicative unit elimination axiom $(I * \varphi) \to \varphi$ under $\Gamma$. -/
  | b2 {Γ : Bunch K} (φ : BBIFormula K) :
      HBBIBunchRawDerives Γ ((BBIFormula.sepConj .unitI φ).imp φ)
  /-- Multiplicative commutativity axiom $(\varphi * \psi) \to (\psi * \varphi)$ under
  $\Gamma$. -/
  | b3 {Γ : Bunch K} (φ ψ : BBIFormula K) :
      HBBIBunchRawDerives Γ ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- Multiplicative associativity axiom under $\Gamma$. -/
  | b4 {Γ : Bunch K} (φ ψ χ : BBIFormula K) :
      HBBIBunchRawDerives Γ ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Additive modus ponens combining $\Gamma \vdash \alpha$ and $\Delta \vdash \alpha \to \beta$
  into $\Gamma ; \Delta \vdash \beta$. -/
  | mp {Γ Δ : Bunch K} {α β : BBIFormula K} :
      HBBIBunchRawDerives Γ α → HBBIBunchRawDerives Δ (α.imp β) →
        HBBIBunchRawDerives (.add Γ Δ) β
  /-- Separating conjunction monotonicity from void additive premises. -/
  | sep_mono {Γ : Bunch K} {α β γ δ : BBIFormula K} :
      HBBIBunchRawDerives .emptyAdd (α.imp γ) → HBBIBunchRawDerives .emptyAdd (β.imp δ) →
        HBBIBunchRawDerives Γ ((α.sepConj β).imp (γ.sepConj δ))
  /-- Raw magic-wand import rule under unrestricted $\Gamma$. -/
  | wand1 {Γ : Bunch K} {α β γ : BBIFormula K} :
      HBBIBunchRawDerives Γ (α.imp (β.magicWand γ)) →
        HBBIBunchRawDerives Γ ((α.sepConj β).imp γ)
  /-- Raw magic-wand export rule under unrestricted $\Gamma$. -/
  | wand2 {Γ : Bunch K} {α β γ : BBIFormula K} :
      HBBIBunchRawDerives Γ ((α.sepConj β).imp γ) →
        HBBIBunchRawDerives Γ (α.imp (β.magicWand γ))
  /-- Multiplicative pairing $\Gamma \vdash \alpha, \Delta \vdash \beta \implies
  \Gamma , \Delta \vdash \alpha * \beta$. -/
  | sep_intro {Γ Δ : Bunch K} {α β : BBIFormula K} :
      HBBIBunchRawDerives Γ α → HBBIBunchRawDerives Δ β →
        HBBIBunchRawDerives (.mult Γ Δ) (α.sepConj β)
  /-- Congruence along `BunchEquiv`. -/
  | equiv {Γ Δ : Bunch K} {α : BBIFormula K} :
      BunchEquiv Γ Δ → HBBIBunchRawDerives Γ α → HBBIBunchRawDerives Δ α

private lemma bbi_sepConj_of_derives {K : Type u} {α β : BBIFormula K}
    (hα : BBIDerives α) (hβ : BBIDerives β) : BBIDerives (α.sepConj β) := by
  have htop_α : BBIDerives ((.top : BBIFormula K).imp α) :=
    .mp (BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm α).eval v <;> rfl)) hα
  have htop_β : BBIDerives ((.top : BBIFormula K).imp β) :=
    .mp (BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm β).eval v <;> rfl)) hβ
  have hsep_top : BBIDerives (BBIFormula.sepConj (.top : BBIFormula K) .top) :=
    .mp BBIExtDerives.top_imp_sep_top_top BBIExtDerives.top_intro
  exact .mp (.sep_mono htop_α htop_β) hsep_top

/-- Any formula derivable in `HBBIBunchRawDerives` from a bunch containing no formula leaves is
already derivable in `BBIDerives`. -/
theorem hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false {K : Type u}
    {Γ : Bunch K} {φ : BBIFormula K}
    (h : HBBIBunchRawDerives Γ φ) (hleaf : Γ.hasFormulaLeaf = false) :
    BBIDerives φ := by
  induction h with
  | hyp _ => exact Bool.noConfusion hleaf
  | @weaken C Γ' Γ'' _ _ ih =>
    rw [BunchContext.hasFormulaLeaf_plug, Bunch.hasFormulaLeaf_add] at hleaf
    have hC : (C.plug Γ').hasFormulaLeaf = false := by
      rw [BunchContext.hasFormulaLeaf_plug]
      revert hleaf
      cases C.hasFormulaLeaf <;> cases Γ'.hasFormulaLeaf <;>
        cases Γ''.hasFormulaLeaf <;> intro h <;> first | rfl | exact Bool.noConfusion h
    exact ih hC
  | @contract C Γ' _ _ ih =>
    rw [BunchContext.hasFormulaLeaf_plug] at hleaf
    have hC : (C.plug (.add Γ' Γ')).hasFormulaLeaf = false := by
      rw [BunchContext.hasFormulaLeaf_plug, Bunch.hasFormulaLeaf_add]
      revert hleaf
      cases C.hasFormulaLeaf <;> cases Γ'.hasFormulaLeaf <;>
        intro h <;> first | rfl | exact Bool.noConfusion h
    exact ih hC
  | cpc hc => exact .cpc hc
  | b1 φ => exact .b1 φ
  | b2 φ => exact .b2 φ
  | b3 φ ψ => exact .b3 φ ψ
  | b4 φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 =>
    rw [Bunch.hasFormulaLeaf_add, Bool.or_eq_false_iff] at hleaf
    exact .mp (ih2 hleaf.2) (ih1 hleaf.1)
  | sep_mono _ _ ih1 ih2 =>
    exact .sep_mono (ih1 rfl) (ih2 rfl)
  | wand1 _ ih =>
    exact .wand1 (ih hleaf)
  | wand2 _ ih =>
    exact .wand2 (ih hleaf)
  | sep_intro _ _ ih1 ih2 =>
    rw [Bunch.hasFormulaLeaf_mult, Bool.or_eq_false_iff] at hleaf
    exact bbi_sepConj_of_derives (ih1 hleaf.1) (ih2 hleaf.2)
  | equiv heq _ ih =>
    exact ih ((BunchEquiv.hasFormulaLeaf_eq heq).trans hleaf)

/-- Embedding of `BBIDerives` into `HBBIBunchRawDerives .emptyAdd`. -/
theorem hbbiBunchRawDerives_of_bbiDerives {K : Type u} {α : BBIFormula K}
    (h : BBIDerives α) : HBBIBunchRawDerives .emptyAdd α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact False.elim hm
  | b1 φ => exact .b1 φ
  | b2 φ => exact .b2 φ
  | b3 φ ψ => exact .b3 φ ψ
  | b4 φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 => exact .equiv (.add_empty_left .emptyAdd) (.mp ih2 ih1)
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- The multiplicative unit $I$ is not a theorem of `BBIDerives`. -/
theorem not_bbiDerives_unitI {K : Type u} : ¬ BBIDerives (.unitI : BBIFormula K) := by
  intro h
  have hval := (BBIDerives.validInModel (F := twoElemXorFrame) (v := fun _ ↦ ∅) h) true
  rw [BBIFormula.forces_unitI] at hval
  exact Bool.noConfusion hval

/-- In raw `HBBIBunchRawDerives`, $\varnothing_{Mult} \not\vdash I$ for every variable type
`K`. -/
theorem not_hbbiBunchRawDerives_emptyMult_unitI_univ {K : Type u} :
    ¬ HBBIBunchRawDerives (.emptyMult : Bunch K) .unitI :=
  fun h ↦ not_bbiDerives_unitI (hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false h rfl)

/-- Refutation of completeness of raw `HBBIBunchRawDerives` at $\Gamma = \varnothing_{Mult}$,
$\alpha = I$: although $\vdash_{\mathbf{BBI}} \mathcal{T}(\varnothing_{Mult}) \to I$,
`¬ HBBIBunchRawDerives .emptyMult .unitI`. -/
theorem not_hbbiBunchRawDerives_emptyMult_unitI :
    ¬ HBBIBunchRawDerives (.emptyMult : Bunch ℕ) .unitI :=
  not_hbbiBunchRawDerives_emptyMult_unitI_univ

/-- Universe-polymorphic refutation of the multiplicative deduction theorem in raw
`HBBIBunchRawDerives` at $\Gamma = \varnothing_{Mult}$. -/
theorem not_hbbiBunchRawDerives_deduction_mult_of_var {K : Type u} (k : K) :
    HBBIBunchRawDerives (.mult (.form (.var k)) .emptyMult) (.var k) ∧
      ¬ HBBIBunchRawDerives (.emptyMult : Bunch K) ((BBIFormula.var k).magicWand (.var k)) := by
  refine ⟨.equiv (.symm (.mult_empty_right (.form (.var k)))) (.hyp (.var k)), fun h ↦ ?_⟩
  have hbbi := hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false h rfl
  let v : K → Set Bool := fun _ ↦ {false}
  have hval := (BBIDerives.validInModel (F := twoElemXorFrame) (v := v) hbbi) true
  rw [BBIFormula.forces_magicWand] at hval
  have hfalse : (BBIFormula.var k).Forces twoElemXorFrame v false := rfl
  have hrel : twoElemXorFrame.rel true false true := rfl
  have htrue : (BBIFormula.var k).Forces twoElemXorFrame v true :=
    hval false true hrel hfalse
  exact Bool.noConfusion htrue

/-- Refutation of the multiplicative deduction theorem in raw `HBBIBunchRawDerives`:
$p_0, \varnothing_{Mult} \vdash p_0$ holds, whereas
$\varnothing_{Mult} \not\vdash p_0 \mathrel{-\mkern-6mu*} p_0$. -/
theorem not_hbbiBunchRawDerives_deduction_mult :
    HBBIBunchRawDerives (.mult (.form (.var 0)) .emptyMult) (.var 0) ∧
      ¬ HBBIBunchRawDerives (.emptyMult : Bunch ℕ) ((BBIFormula.var 0).magicWand (.var 0)) :=
  not_hbbiBunchRawDerives_deduction_mult_of_var 0

/-- Universe-polymorphic refutation of translation soundness for raw `HBBIBunchRawDerives` via
unrestricted magic-wand export. -/
theorem not_hbbiBunchRawDerives_wand2_sound_of_var {K : Type u} (k : K) :
    HBBIBunchRawDerives (.form (.var k)) (toBBI (ModalFormula.var k).box) ∧
      ¬ BBIDerives ((bunchTranslate (.form (.var k))).imp (toBBI (ModalFormula.var k).box)) := by
  refine ⟨?_, ?_⟩
  · let p : BBIFormula K := .var k
    have hweak_bbi : BBIDerives (p.imp ((BBIFormula.sepConj .top .top).imp p)) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp]
        cases (BBIExtDerives.toPropForm p).eval v <;>
          cases (BBIExtDerives.toPropForm (BBIFormula.sepConj .top .top)).eval v <;> rfl)
    have hsep_p : HBBIBunchRawDerives (.form p) ((BBIFormula.sepConj .top .top).imp p) :=
      .equiv (.add_empty_right (.form p))
        (.mp (.hyp p) (hbbiBunchRawDerives_of_bbiDerives hweak_bbi))
    have hwand : HBBIBunchRawDerives (.form p) (BBIFormula.top.imp (.magicWand .top p)) :=
      .wand2 hsep_p
    have htop : HBBIBunchRawDerives .emptyAdd (.top : BBIFormula K) :=
      hbbiBunchRawDerives_of_bbiDerives BBIExtDerives.top_intro
    simpa only [toBBI_box, toBBI_var] using
      HBBIBunchRawDerives.equiv (.add_empty_left (.form p)) (.mp htop hwand)
  · intro hbbi
    let v : K → Set Bool := fun _ ↦ {false}
    have hval := (BBIDerives.validInModel (F := twoElemXorFrame) (v := v) hbbi) false
    simp only [bunchTranslate_form, toBBI_box, toBBI_var, BBIFormula.forces_imp,
      BBIFormula.forces_var, BBIFormula.forces_magicWand, BBIFormula.forces_top] at hval
    have hrel : twoElemXorFrame.rel false true true := rfl
    exact Bool.noConfusion (hval rfl true true hrel trivial)

/-- Refutation of translation soundness for raw `HBBIBunchRawDerives`:
$p_0 \vdash t(\Box p_0)$ is derivable using unrestricted `wand2`, whereas
$\not\vdash_{\mathbf{BBI}} \mathcal{T}(p_0) \to t(\Box p_0)$. -/
theorem not_hbbiBunchRawDerives_wand2_sound :
    HBBIBunchRawDerives (.form (.var 0)) (toBBI (ModalFormula.var 0).box) ∧
      ¬ BBIDerives ((bunchTranslate (.form (.var 0))).imp (toBBI (ModalFormula.var 0).box)) :=
  not_hbbiBunchRawDerives_wand2_sound_of_var 0

end RawHBBIBunchCalculusAndRefutations

section RepairedHBBIBunchCalculus

/-- Repaired bunched assumption calculus **HBBI*** modulo `BunchEquiv`, restricting global
magic-wand import/export premises to $\varnothing_{Add}$ (uniformly with `sep_mono`) and adding
the multiplicative unit rule $\varnothing_{Mult} \vdash I$. -/
inductive HBBIBunchDerives {K : Type u} : Bunch K → BBIFormula K → Prop
  /-- Identity rule $\alpha \vdash \alpha$. -/
  | hyp (α : BBIFormula K) : HBBIBunchDerives (.form α) α
  /-- Multiplicative empty-bunch unit rule $\varnothing_{Mult} \vdash I$. -/
  | emptyMult_unitI : HBBIBunchDerives .emptyMult .unitI
  /-- Additive weakening $C[\Gamma'] \vdash \alpha \implies
  C[\Gamma' ; \Gamma''] \vdash \alpha$. -/
  | weaken (C : BunchContext K) {Γ' : Bunch K} (Γ'' : Bunch K) {α : BBIFormula K} :
      HBBIBunchDerives (C.plug Γ') α → HBBIBunchDerives (C.plug (.add Γ' Γ'')) α
  /-- Additive contraction $C[\Gamma' ; \Gamma'] \vdash \alpha \implies
  C[\Gamma'] \vdash \alpha$. -/
  | contract (C : BunchContext K) {Γ' : Bunch K} {α : BBIFormula K} :
      HBBIBunchDerives (C.plug (.add Γ' Γ')) α → HBBIBunchDerives (C.plug Γ') α
  /-- Classical propositional axiom instance under arbitrary $\Gamma$. -/
  | cpc {Γ : Bunch K} {φ : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or φ → HBBIBunchDerives Γ φ
  /-- Multiplicative unit introduction axiom $\varphi \to (I * \varphi)$ under $\Gamma$. -/
  | b1 {Γ : Bunch K} (φ : BBIFormula K) :
      HBBIBunchDerives Γ (φ.imp (.sepConj .unitI φ))
  /-- Multiplicative unit elimination axiom $(I * \varphi) \to \varphi$ under $\Gamma$. -/
  | b2 {Γ : Bunch K} (φ : BBIFormula K) :
      HBBIBunchDerives Γ ((BBIFormula.sepConj .unitI φ).imp φ)
  /-- Multiplicative commutativity axiom $(\varphi * \psi) \to (\psi * \varphi)$ under
  $\Gamma$. -/
  | b3 {Γ : Bunch K} (φ ψ : BBIFormula K) :
      HBBIBunchDerives Γ ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- Multiplicative associativity axiom under $\Gamma$. -/
  | b4 {Γ : Bunch K} (φ ψ χ : BBIFormula K) :
      HBBIBunchDerives Γ ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Additive modus ponens combining $\Gamma \vdash \alpha$ and $\Delta \vdash \alpha \to \beta$
  into $\Gamma ; \Delta \vdash \beta$. -/
  | mp {Γ Δ : Bunch K} {α β : BBIFormula K} :
      HBBIBunchDerives Γ α → HBBIBunchDerives Δ (α.imp β) →
        HBBIBunchDerives (.add Γ Δ) β
  /-- Separating conjunction monotonicity from void additive premises. -/
  | sep_mono {Γ : Bunch K} {α β γ δ : BBIFormula K} :
      HBBIBunchDerives .emptyAdd (α.imp γ) → HBBIBunchDerives .emptyAdd (β.imp δ) →
        HBBIBunchDerives Γ ((α.sepConj β).imp (γ.sepConj δ))
  /-- Repaired magic-wand import rule from void additive premise $\varnothing_{Add}$. -/
  | wand1 {Γ : Bunch K} {α β γ : BBIFormula K} :
      HBBIBunchDerives .emptyAdd (α.imp (β.magicWand γ)) →
        HBBIBunchDerives Γ ((α.sepConj β).imp γ)
  /-- Repaired magic-wand export rule from void additive premise $\varnothing_{Add}$. -/
  | wand2 {Γ : Bunch K} {α β γ : BBIFormula K} :
      HBBIBunchDerives .emptyAdd ((α.sepConj β).imp γ) →
        HBBIBunchDerives Γ (α.imp (β.magicWand γ))
  /-- Multiplicative pairing $\Gamma \vdash \alpha, \Delta \vdash \beta \implies
  \Gamma , \Delta \vdash \alpha * \beta$. -/
  | sep_intro {Γ Δ : Bunch K} {α β : BBIFormula K} :
      HBBIBunchDerives Γ α → HBBIBunchDerives Δ β →
        HBBIBunchDerives (.mult Γ Δ) (α.sepConj β)
  /-- Congruence along `BunchEquiv`. -/
  | equiv {Γ Δ : Bunch K} {α : BBIFormula K} :
      BunchEquiv Γ Δ → HBBIBunchDerives Γ α → HBBIBunchDerives Δ α

/-- Every formula derivable in `BBIDerives` is derivable from $\varnothing_{Add}$ in
`HBBIBunchDerives`. -/
theorem lemma_HBBI_star_a {K : Type u} {α : BBIFormula K}
    (h : BBIDerives α) : HBBIBunchDerives .emptyAdd α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact False.elim hm
  | b1 φ => exact .b1 φ
  | b2 φ => exact .b2 φ
  | b3 φ ψ => exact .b3 φ ψ
  | b4 φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 => exact .equiv (.add_empty_left .emptyAdd) (.mp ih2 ih1)
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Every theorem of `BBIDerives` is derivable under any bunch $\Gamma$ in `HBBIBunchDerives`. -/
theorem HBBIBunchDerives.of_bbiDerives {K : Type u} (Γ : Bunch K) {α : BBIFormula K}
    (h : BBIDerives α) : HBBIBunchDerives Γ α :=
  .equiv (.add_empty_left Γ) (.weaken .hole Γ (lemma_HBBI_star_a h))

private lemma bbi_weaken_imp {K : Type u} (φ : BBIFormula K) {α : BBIFormula K}
    (h : BBIDerives α) : BBIDerives (φ.imp α) :=
  .mp (BBIExtDerives.of_propTaut (fun v ↦ by
    simp only [BBIExtDerives.eval_toPropForm_imp]
    cases (BBIExtDerives.toPropForm α).eval v <;>
      cases (BBIExtDerives.toPropForm φ).eval v <;> rfl)) h

private lemma bbi_and_comm {K : Type u} (A B : BBIFormula K) :
    BBIDerives ((A.and B).imp (B.and A)) :=
  BBIExtDerives.of_propTaut (fun v ↦ by
    simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
    cases (BBIExtDerives.toPropForm A).eval v <;>
      cases (BBIExtDerives.toPropForm B).eval v <;> rfl)

private lemma bbi_curry_left {K : Type u} {A B α : BBIFormula K}
    (h : BBIDerives ((A.and B).imp α)) : BBIDerives (A.imp (B.imp α)) :=
  .mp (BBIExtDerives.of_propTaut (fun v ↦ by
    simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
    cases (BBIExtDerives.toPropForm A).eval v <;>
      cases (BBIExtDerives.toPropForm B).eval v <;>
      cases (BBIExtDerives.toPropForm α).eval v <;> rfl)) h

private lemma bbi_uncurry_left {K : Type u} {A B α : BBIFormula K}
    (h : BBIDerives (A.imp (B.imp α))) : BBIDerives ((A.and B).imp α) :=
  .mp (BBIExtDerives.of_propTaut (fun v ↦ by
    simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
    cases (BBIExtDerives.toPropForm A).eval v <;>
      cases (BBIExtDerives.toPropForm B).eval v <;>
      cases (BBIExtDerives.toPropForm α).eval v <;> rfl)) h

private lemma bbi_curry_right {K : Type u} {A B α : BBIFormula K}
    (h : BBIDerives ((A.and B).imp α)) : BBIDerives (B.imp (A.imp α)) :=
  bbi_curry_left (BBIExtDerives.imp_trans (bbi_and_comm B A) h)

private lemma bbi_uncurry_right {K : Type u} {A B α : BBIFormula K}
    (h : BBIDerives (B.imp (A.imp α))) : BBIDerives ((A.and B).imp α) :=
  BBIExtDerives.imp_trans (bbi_and_comm A B) (bbi_uncurry_left h)

/-- Sub-bunch weakening under `bunchTranslate`: if
$\vdash_{\mathbf{BBI}} \mathcal{T}(C[\Gamma']) \to \alpha$, then
$\vdash_{\mathbf{BBI}} \mathcal{T}(C[\Gamma' ; \Gamma'']) \to \alpha$. -/
theorem HBBI_Weakening_lemma {K : Type u} {C : BunchContext K} {Γ' Γ'' : Bunch K}
    {α : BBIFormula K}
    (h : BBIDerives ((bunchTranslate (C.plug Γ')).imp α)) :
    BBIDerives ((bunchTranslate (C.plug (.add Γ' Γ''))).imp α) := by
  induction C generalizing α with
  | hole =>
    simp only [BunchContext.plug_hole, bunchTranslate_add] at h ⊢
    have hproj : BBIDerives (((bunchTranslate Γ').and (bunchTranslate Γ'')).imp
        (bunchTranslate Γ')) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm (bunchTranslate Γ')).eval v <;>
          cases (BBIExtDerives.toPropForm (bunchTranslate Γ'')).eval v <;> rfl)
    exact BBIExtDerives.imp_trans hproj h
  | addL C₁ Δ ih =>
    simp only [BunchContext.plug_addL, bunchTranslate_add] at h ⊢
    exact bbi_uncurry_left (ih (bbi_curry_left h))
  | addR Δ C₁ ih =>
    simp only [BunchContext.plug_addR, bunchTranslate_add] at h ⊢
    exact bbi_uncurry_right (ih (bbi_curry_right h))
  | multL C₁ Δ ih =>
    simp only [BunchContext.plug_multL, bunchTranslate_mult] at h ⊢
    exact .wand1 (ih (.wand2 h))
  | multR Δ C₁ ih =>
    simp only [BunchContext.plug_multR, bunchTranslate_mult] at h ⊢
    have hcomm1 :=
      BBIExtDerives.imp_trans (.b3 (bunchTranslate (C₁.plug Γ')) (bunchTranslate Δ)) h
    have hstep := BBIExtDerives.wand1 (ih (.wand2 hcomm1))
    exact BBIExtDerives.imp_trans
      (.b3 (bunchTranslate Δ) (bunchTranslate (C₁.plug (.add Γ' Γ'')))) hstep

/-- Sub-bunch contraction under `bunchTranslate`: if
$\vdash_{\mathbf{BBI}} \mathcal{T}(C[\Gamma' ; \Gamma']) \to \alpha$, then
$\vdash_{\mathbf{BBI}} \mathcal{T}(C[\Gamma']) \to \alpha$. -/
theorem HBBI_Contraction_lemma {K : Type u} {C : BunchContext K} {Γ' : Bunch K}
    {α : BBIFormula K}
    (h : BBIDerives ((bunchTranslate (C.plug (.add Γ' Γ'))).imp α)) :
    BBIDerives ((bunchTranslate (C.plug Γ')).imp α) := by
  induction C generalizing α with
  | hole =>
    simp only [BunchContext.plug_hole, bunchTranslate_add] at h ⊢
    have hdiag : BBIDerives ((bunchTranslate Γ').imp
        ((bunchTranslate Γ').and (bunchTranslate Γ'))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm (bunchTranslate Γ')).eval v <;> rfl)
    exact BBIExtDerives.imp_trans hdiag h
  | addL C₁ Δ ih =>
    simp only [BunchContext.plug_addL, bunchTranslate_add] at h ⊢
    exact bbi_uncurry_left (ih (bbi_curry_left h))
  | addR Δ C₁ ih =>
    simp only [BunchContext.plug_addR, bunchTranslate_add] at h ⊢
    exact bbi_uncurry_right (ih (bbi_curry_right h))
  | multL C₁ Δ ih =>
    simp only [BunchContext.plug_multL, bunchTranslate_mult] at h ⊢
    exact .wand1 (ih (.wand2 h))
  | multR Δ C₁ ih =>
    simp only [BunchContext.plug_multR, bunchTranslate_mult] at h ⊢
    have hcomm1 := BBIExtDerives.imp_trans
      (.b3 (bunchTranslate (C₁.plug (.add Γ' Γ'))) (bunchTranslate Δ)) h
    have hstep := BBIExtDerives.wand1 (ih (.wand2 hcomm1))
    exact BBIExtDerives.imp_trans (.b3 (bunchTranslate Δ) (bunchTranslate (C₁.plug Γ'))) hstep

/-- Soundness of repaired `HBBIBunchDerives` with respect to formula translation into
`BBIDerives`: if $\Gamma \vdash_{\mathbf{HBBI*}} \alpha$, then
$\vdash_{\mathbf{BBI}} \mathcal{T}(\Gamma) \to \alpha$. -/
theorem HBBI_star_Completeness_b1 {K : Type u} {Γ : Bunch K} {α : BBIFormula K}
    (h : HBBIBunchDerives Γ α) : BBIDerives ((bunchTranslate Γ).imp α) := by
  induction h with
  | hyp α =>
    simp only [bunchTranslate_form]
    exact BBIExtDerives.id_imp α
  | emptyMult_unitI =>
    simp only [bunchTranslate_emptyMult]
    exact BBIExtDerives.id_imp .unitI
  | weaken _ _ _ ih => exact HBBI_Weakening_lemma ih
  | contract _ _ ih => exact HBBI_Contraction_lemma ih
  | @cpc Γ φ hc => exact bbi_weaken_imp (bunchTranslate Γ) (.cpc hc)
  | @b1 Γ φ => exact bbi_weaken_imp (bunchTranslate Γ) (.b1 φ)
  | @b2 Γ φ => exact bbi_weaken_imp (bunchTranslate Γ) (.b2 φ)
  | @b3 Γ φ ψ => exact bbi_weaken_imp (bunchTranslate Γ) (.b3 φ ψ)
  | @b4 Γ φ ψ χ => exact bbi_weaken_imp (bunchTranslate Γ) (.b4 φ ψ χ)
  | @mp Γ Δ α β _ _ ih1 ih2 =>
    simp only [bunchTranslate_add]
    have hcomb : BBIDerives
        (((bunchTranslate Γ).imp α).imp
          (((bunchTranslate Δ).imp (α.imp β)).imp
            (((bunchTranslate Γ).and (bunchTranslate Δ)).imp β))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm (bunchTranslate Γ)).eval v <;>
          cases (BBIExtDerives.toPropForm (bunchTranslate Δ)).eval v <;>
          cases (BBIExtDerives.toPropForm α).eval v <;>
          cases (BBIExtDerives.toPropForm β).eval v <;> rfl)
    exact .mp (.mp hcomb ih1) ih2
  | @sep_mono Γ _ _ _ _ _ _ ih1 ih2 =>
    simp only [bunchTranslate_emptyAdd] at ih1 ih2
    exact bbi_weaken_imp (bunchTranslate Γ)
      (.sep_mono (.mp ih1 BBIExtDerives.top_intro) (.mp ih2 BBIExtDerives.top_intro))
  | @wand1 Γ _ _ _ _ ih =>
    simp only [bunchTranslate_emptyAdd] at ih
    exact bbi_weaken_imp (bunchTranslate Γ) (.wand1 (.mp ih BBIExtDerives.top_intro))
  | @wand2 Γ _ _ _ _ ih =>
    simp only [bunchTranslate_emptyAdd] at ih
    exact bbi_weaken_imp (bunchTranslate Γ) (.wand2 (.mp ih BBIExtDerives.top_intro))
  | sep_intro _ _ ih1 ih2 =>
    simp only [bunchTranslate_mult]
    exact .sep_mono ih1 ih2
  | equiv heq _ ih =>
    exact BBIExtDerives.imp_trans (BBIExtDerives.iff_right (bunchTranslate_iff_of_bunchEquiv heq))
      ih

/-- Every bunch $\Gamma$ derives its own formula translation $\mathcal{T}(\Gamma)$ in
`HBBIBunchDerives`. -/
theorem hbbiBunchDerives_self_translate {K : Type u} (Γ : Bunch K) :
    HBBIBunchDerives Γ (bunchTranslate Γ) := by
  induction Γ with
  | form φ => exact .hyp φ
  | emptyAdd => exact lemma_HBBI_star_a BBIExtDerives.top_intro
  | emptyMult => exact .emptyMult_unitI
  | add Γ₁ Γ₂ ih₁ ih₂ =>
    simp only [bunchTranslate_add]
    have hand : HBBIBunchDerives .emptyAdd
        ((bunchTranslate Γ₁).imp
          ((bunchTranslate Γ₂).imp ((bunchTranslate Γ₁).and (bunchTranslate Γ₂)))) :=
      .cpc (.and_intro (bunchTranslate Γ₁) (bunchTranslate Γ₂))
    have h₁ : HBBIBunchDerives Γ₁
        ((bunchTranslate Γ₂).imp ((bunchTranslate Γ₁).and (bunchTranslate Γ₂))) :=
      .equiv (.add_empty_right Γ₁) (.mp ih₁ hand)
    exact .equiv (.add_comm Γ₂ Γ₁) (.mp ih₂ h₁)
  | mult Γ₁ Γ₂ ih₁ ih₂ =>
    simp only [bunchTranslate_mult]
    exact .sep_intro ih₁ ih₂

/-- Reverse translation completeness for `HBBIBunchDerives`: if
$\vdash_{\mathbf{BBI}} \mathcal{T}(\Gamma) \to \alpha$, then
$\Gamma \vdash_{\mathbf{HBBI*}} \alpha$. -/
theorem HBBI_star_Completeness_b2 {K : Type u} {Γ : Bunch K} {α : BBIFormula K}
    (h : BBIDerives ((bunchTranslate Γ).imp α)) : HBBIBunchDerives Γ α :=
  .equiv (.add_empty_right Γ) (.mp (hbbiBunchDerives_self_translate Γ) (lemma_HBBI_star_a h))

/-- Equivalence between derivability in `HBBIBunchDerives` and derivability of the translated
implication $\mathcal{T}(\Gamma) \to \alpha$ in `BBIDerives`. -/
theorem hbbiBunchDerives_iff_bbiDerives {K : Type u} {Γ : Bunch K} {α : BBIFormula K} :
    HBBIBunchDerives Γ α ↔ BBIDerives ((bunchTranslate Γ).imp α) :=
  ⟨HBBI_star_Completeness_b1, HBBI_star_Completeness_b2⟩

/-- Premise equivalence between a bunch $\Gamma$ and its translated formula leaf
$\mathcal{T}(\Gamma)$ in `HBBIBunchDerives`. -/
theorem hbbiBunchDerives_form_bunchTranslate_iff {K : Type u} (Γ : Bunch K) (α : BBIFormula K) :
    HBBIBunchDerives (.form (bunchTranslate Γ)) α ↔ HBBIBunchDerives Γ α := by
  simp only [hbbiBunchDerives_iff_bbiDerives, bunchTranslate_form]

/-- Additive deduction theorem for `HBBIBunchDerives`: if $\alpha ; \Gamma \vdash \beta$, then
$\Gamma \vdash \alpha \to \beta$. -/
theorem deduction_theorem_hbbi_star_add {K : Type u} {α : BBIFormula K} {Γ : Bunch K}
    {β : BBIFormula K}
    (h : HBBIBunchDerives (.add (.form α) Γ) β) : HBBIBunchDerives Γ (α.imp β) := by
  have hbbi := HBBI_star_Completeness_b1 h
  simp only [bunchTranslate_add, bunchTranslate_form] at hbbi
  exact HBBI_star_Completeness_b2 (bbi_curry_right hbbi)

/-- Multiplicative deduction theorem for `HBBIBunchDerives`: if $\alpha , \Gamma \vdash \beta$,
then $\Gamma \vdash \alpha \mathrel{-\mkern-6mu*} \beta$. -/
theorem deduction_theorem_hbbi_star_mult {K : Type u} {α : BBIFormula K} {Γ : Bunch K}
    {β : BBIFormula K}
    (h : HBBIBunchDerives (.mult (.form α) Γ) β) : HBBIBunchDerives Γ (α.magicWand β) := by
  have hbbi := HBBI_star_Completeness_b1 h
  simp only [bunchTranslate_mult, bunchTranslate_form] at hbbi
  have hcomm := BBIExtDerives.imp_trans (.b3 (bunchTranslate Γ) α) hbbi
  exact HBBI_star_Completeness_b2 (.wand2 hcomm)

/-- Additive detachment theorem for `HBBIBunchDerives`: if $\Gamma \vdash \alpha \to \beta$, then
$\alpha ; \Gamma \vdash \beta$. -/
theorem detachment_hbbi_star_add {K : Type u} {Γ : Bunch K} {α β : BBIFormula K}
    (h : HBBIBunchDerives Γ (α.imp β)) : HBBIBunchDerives (.add (.form α) Γ) β :=
  .mp (.hyp α) h

/-- Admissibility of multiplicative modus ponens in `HBBIBunchDerives`: if
$\Gamma \vdash \alpha \mathrel{-\mkern-6mu*} \beta$ and $\Delta \vdash \alpha$, then
$\Gamma , \Delta \vdash \beta$. -/
theorem detachment_hbbi_star_mp_mult {K : Type u} {Γ Δ : Bunch K} {α β : BBIFormula K}
    (h₁ : HBBIBunchDerives Γ (α.magicWand β)) (h₂ : HBBIBunchDerives Δ α) :
    HBBIBunchDerives (.mult Γ Δ) β := by
  have hid : HBBIBunchDerives .emptyAdd ((α.magicWand β).imp (α.magicWand β)) :=
    lemma_HBBI_star_a (BBIExtDerives.id_imp (α.magicWand β))
  have heval : HBBIBunchDerives .emptyAdd (((α.magicWand β).sepConj α).imp β) :=
    .wand1 hid
  exact .equiv (.add_empty_right (.mult Γ Δ)) (.mp (.sep_intro h₁ h₂) heval)

/-- Multiplicative detachment theorem for `HBBIBunchDerives`: if
$\Gamma \vdash \alpha \mathrel{-\mkern-6mu*} \beta$, then $\Gamma , \alpha \vdash \beta$. -/
theorem detachment_hbbi_star_mult {K : Type u} {Γ : Bunch K} {α β : BBIFormula K}
    (h : HBBIBunchDerives Γ (α.magicWand β)) : HBBIBunchDerives (.mult Γ (.form α)) β :=
  detachment_hbbi_star_mp_mult h (.hyp α)

/-- Two-way additive deduction-detachment equivalence in `HBBIBunchDerives`. -/
theorem hbbiBunchDerives_add_form_iff {K : Type u} (α : BBIFormula K) (Γ : Bunch K)
    (β : BBIFormula K) :
    HBBIBunchDerives (.add (.form α) Γ) β ↔ HBBIBunchDerives Γ (α.imp β) :=
  ⟨deduction_theorem_hbbi_star_add, detachment_hbbi_star_add⟩

/-- Two-way left multiplicative deduction-detachment equivalence in `HBBIBunchDerives`. -/
theorem hbbiBunchDerives_mult_form_left_iff {K : Type u} (α : BBIFormula K) (Γ : Bunch K)
    (β : BBIFormula K) :
    HBBIBunchDerives (.mult (.form α) Γ) β ↔ HBBIBunchDerives Γ (α.magicWand β) :=
  ⟨deduction_theorem_hbbi_star_mult,
    fun h ↦ .equiv (.mult_comm Γ (.form α)) (detachment_hbbi_star_mult h)⟩

/-- Two-way right multiplicative deduction-detachment equivalence in `HBBIBunchDerives`. -/
theorem hbbiBunchDerives_mult_form_right_iff {K : Type u} (Γ : Bunch K)
    (α β : BBIFormula K) :
    HBBIBunchDerives (.mult Γ (.form α)) β ↔ HBBIBunchDerives Γ (α.magicWand β) :=
  ⟨fun h ↦ deduction_theorem_hbbi_star_mult (.equiv (.mult_comm Γ (.form α)) h),
    detachment_hbbi_star_mult⟩

/-- Soundness of `HBBIBunchDerives` at any resource in any relational resource model. -/
theorem HBBIBunchDerives.forces_of_forces_bunchTranslate {K : Type u} {M : Type w}
    {F : ResourceFrame M} {v : K → Set M} {r : M} {Γ : Bunch K} {α : BBIFormula K}
    (h : HBBIBunchDerives Γ α) (hΓ : (bunchTranslate Γ).Forces F v r) :
    α.Forces F v r := by
  have hval := (BBIDerives.validInModel (F := F) (v := v) (HBBI_star_Completeness_b1 h)) r
  exact (BBIFormula.forces_imp F v r _ _).mp hval hΓ

/-- Soundness and completeness of `HBBIBunchDerives` with respect to relational resource-frame
semantics. -/
theorem hbbi_star_complete {K : Type u} {Γ : Bunch K} {α : BBIFormula K} :
    (∀ (M : Type u) (F : ResourceFrame M) (v : K → Set M) (r : M),
      (bunchTranslate Γ).Forces F v r → α.Forces F v r) ↔
      HBBIBunchDerives Γ α := by
  constructor
  · intro hsem
    refine HBBI_star_Completeness_b2 (bbi_complete_of_validInModel (fun M F v r ↦ ?_))
    rw [BBIFormula.forces_imp]
    exact hsem M F v r
  · intro hder M F v r hΓ
    exact hder.forces_of_forces_bunchTranslate hΓ

/-- Positive witness in repaired `HBBIBunchDerives`: $\varnothing_{Mult} \vdash
\varphi \mathrel{-\mkern-6mu*} \varphi$ holds for every formula $\varphi$, in contrast to raw
`HBBIBunchRawDerives`. -/
theorem hbbiBunchDerives_emptyMult_magicWand_self {K : Type u} (φ : BBIFormula K) :
    HBBIBunchDerives .emptyMult (φ.magicWand φ) :=
  deduction_theorem_hbbi_star_mult
    (.equiv (.symm (.mult_empty_right (.form φ))) (.hyp φ))

/-- Negative witness in repaired `HBBIBunchDerives`: $p_k \not\vdash t(\Box p_k)$, confirming that
restricting `wand2` to $\varnothing_{Add}$ blocks the unsound export of raw
`HBBIBunchRawDerives`. -/
theorem not_hbbiBunchDerives_form_box_var {K : Type u} (k : K) :
    ¬ HBBIBunchDerives (.form (.var k)) (toBBI (ModalFormula.var k).box) :=
  fun h ↦ (not_hbbiBunchRawDerives_wand2_sound_of_var k).2 (HBBI_star_Completeness_b1 h)

end RepairedHBBIBunchCalculus

end Papers.arxiv_2608_07203
