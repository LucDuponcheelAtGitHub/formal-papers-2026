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

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Papers.arxiv_2601_05843.ApproximationSpace

/-!
# Monadic Algebras and Discrete Duality for Approximation Spaces

This module formalizes possibility algebras, monadic algebras, the algebraic properties of
monadic operators (Euclidean axiom **5**, adjunction, self-conjugacy, and the cylindric axiom),
canonical ultrafilter frames of monadic algebras, the complex monadic algebra of a Pawlak
approximation space, and the discrete duality theorem between monadic algebras and approximation
spaces.

## Main declarations

- `PossibilityAlgebra`, `PossibilityAlgebra.nec`: Boolean algebras equipped with a normal
  additive possibility operator $f$ and dual necessity operator
  $f^\partial(a) = (f(a^{\mathrm{c}}))^{\mathrm{c}}$.
- `PossibilityAlgebra.toModalAlgebra`, `ModalAlgebra.toPossibilityAlgebra`: mutual conversion
  between possibility algebras and normal modal algebras.
- `MonadicAlgebra`: possibility algebras satisfying the **S5** axioms **T**, **4**, and **B**.
- `MonadicAlgebra.le_nec_poss`, `MonadicAlgebra.poss_le_iff_le_nec`,
  `MonadicAlgebra.inf_poss_eq_bot_iff`, `MonadicAlgebra.poss_inf_poss`: Euclidean axiom **5**,
  adjunction, self-conjugacy, and the cylindric axiom.
- `MonadicAlgebra.canonicalRel`, `MonadicAlgebra.canonicalRel_equivalence`,
  `MonadicAlgebra.canonicalFrame`: canonical ultrafilter equivalence relation and approximation
  space of a monadic algebra.
- `ApproximationSpace.complexMonadicAlgebra`: full complex monadic algebra on `Set X`.
- `MonadicAlgebra.monadic_stone_embedding`, `ApproximationSpace.monadic_frame_embedding`:
  discrete duality representation theorems for monadic algebras and approximation spaces.

## Source correspondence

Corresponds to
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`), Section 2 (`\label{sec:modal}`, pp. 3–4):

- Eqs. `(2.3)`–`(2.4)` (`\label{K1}`, `\label{K2}`): `PossibilityAlgebra`,
  `PossibilityAlgebra.nec`.
- Eqs. `(2.5)`–`(2.7)` (`\label{T}`, `\label{4}`, `\label{B}`): `MonadicAlgebra`.
- Lemma (`\label{A5,Adj,conj,df1}`, eqs. `(2.8)`–`(2.11)`): `MonadicAlgebra.le_nec_poss`,
  `MonadicAlgebra.poss_le_iff_le_nec`, `MonadicAlgebra.inf_poss_eq_bot_iff`,
  `MonadicAlgebra.poss_inf_poss`.
- Eq. `(2.12)` (`\label{def:Rf}`): `MonadicAlgebra.canonicalRel`.
- Lemma `\label{lem:equiv}`: `MonadicAlgebra.canonicalRel_equivalence`,
  `MonadicAlgebra.canonicalFrame`.
- Lemma `\label{lem:monadic}`: `ApproximationSpace.complexMonadicAlgebra`.
- Theorem `\label{thm:monad}`: `MonadicAlgebra.monadic_stone_embedding`,
  `ApproximationSpace.monadic_frame_embedding`.
-/

namespace Papers.arxiv_2601_05843

@[expose] public section

/-! ### Possibility algebras and duality with normal modal algebras -/

/-- A **possibility algebra** $\langle B, +, \cdot, -, \mathbf{0}, \mathbf{1}, f \rangle$ is a
Boolean algebra `B` augmented by a unary operator `poss : B → B` satisfying normality (`K1`) and
binary additivity (`K2`). -/
class PossibilityAlgebra (B : Type*) extends BooleanAlgebra B where
  /-- The unary possibility operator $f : B \to B$. -/
  poss : B → B
  /-- Normality axiom `(K1)`: $f(\mathbf{0}) = \mathbf{0}$. -/
  poss_bot : poss ⊥ = ⊥
  /-- Additivity axiom `(K2)`: $f(a + b) = f(a) + f(b)$. -/
  poss_sup (a b : B) : poss (a ⊔ b) = poss a ⊔ poss b

/-- Two `PossibilityAlgebra` instances on `B` coincide when their Boolean algebra structures and
possibility operators agree. -/
@[ext]
theorem PossibilityAlgebra.ext {B : Type*} {p₁ p₂ : PossibilityAlgebra B}
    (h_bool : p₁.toBooleanAlgebra = p₂.toBooleanAlgebra)
    (h_poss : ∀ a : B, p₁.poss a = p₂.poss a) : p₁ = p₂ := by
  cases p₁
  cases p₂
  cases h_bool
  have hf : _ = _ := funext h_poss
  cases hf
  rfl

namespace PossibilityAlgebra

section Basic

variable {B : Type*} [PossibilityAlgebra B]

attribute [local simp, local grind =] poss_bot poss_sup

/-- The dual necessity operator $f^\partial(a) \coloneqq -f(-a)$ on a possibility algebra. -/
def nec (a : B) : B := (poss aᶜ)ᶜ

/-- Definitional unfolding of `PossibilityAlgebra.nec`. -/
lemma nec_def (a : B) : nec a = (poss aᶜ)ᶜ := rfl

/-- Complement of possibility pushed inward to necessity: `(poss a)ᶜ = nec aᶜ`. -/
@[simp, grind =]
lemma compl_poss (a : B) : (poss a)ᶜ = nec aᶜ := by
  rw [nec_def, compl_compl]

/-- Complement of necessity pushed inward to possibility: `(nec a)ᶜ = poss aᶜ`. -/
@[simp, grind =]
lemma compl_nec (a : B) : (nec a)ᶜ = poss aᶜ := by
  rw [nec_def, compl_compl]

/-- Dual normality for necessity: $f^\partial(\mathbf{1}) = \mathbf{1}$. -/
@[simp, grind =]
lemma nec_top : nec (⊤ : B) = ⊤ := by
  rw [nec_def, compl_top, poss_bot, compl_bot]

/-- Dual multiplicativity for necessity: $f^\partial(a \cdot b) = f^\partial(a) \cdot
f^\partial(b)$. -/
@[simp, grind =]
lemma nec_inf (a b : B) : nec (a ⊓ b) = nec a ⊓ nec b := by
  rw [nec_def, compl_inf, poss_sup, compl_sup, nec_def, nec_def]

/-- Possibility `poss : B → B` is monotone on any possibility algebra. -/
theorem poss_mono : Monotone (poss : B → B) := by
  intro a b hab
  have h : poss b = poss a ⊔ poss b := by
    rw [← poss_sup, sup_eq_right.mpr hab]
  exact sup_eq_right.mp h.symm

/-- Congruence monotonicity lemma for `PossibilityAlgebra.poss`. -/
@[gcongr]
lemma poss_le_poss {a b : B} (h : a ≤ b) : poss a ≤ poss b := poss_mono h

/-- Dual necessity `nec : B → B` is monotone on any possibility algebra. -/
theorem nec_mono : Monotone (nec : B → B) := by
  intro a b hab
  rw [nec_def, nec_def, compl_le_compl_iff_le]
  exact poss_mono (compl_le_compl hab)

/-- Congruence monotonicity lemma for `PossibilityAlgebra.nec`. -/
@[gcongr]
lemma nec_le_nec {a b : B} (h : a ≤ b) : nec a ≤ nec b := nec_mono h

end Basic

/-- View a `PossibilityAlgebra B` as a normal `ModalAlgebra B` with $\Box = f^\partial$. -/
@[instance_reducible]
def toModalAlgebra (B : Type*) [PossibilityAlgebra B] : ModalAlgebra B where
  box := nec
  box_top := nec_top
  box_inf := nec_inf

/-- Unfolding `ModalAlgebra.box` on `PossibilityAlgebra.toModalAlgebra B`. -/
@[simp, grind =]
lemma toModalAlgebra_box {B : Type*} [PossibilityAlgebra B] (a : B) :
    @ModalAlgebra.box B (toModalAlgebra B) a = nec a := rfl

/-- On `PossibilityAlgebra.toModalAlgebra B`, `ModalAlgebra.diamond` agrees with `poss`. -/
@[simp, grind =]
theorem toModalAlgebra_diamond {B : Type*} [PossibilityAlgebra B] (a : B) :
    @ModalAlgebra.diamond B (toModalAlgebra B) a = poss a := by
  change (nec aᶜ)ᶜ = poss a
  rw [compl_nec, compl_compl]

end PossibilityAlgebra

/-- View a normal `ModalAlgebra B` as a `PossibilityAlgebra B` with $f = \Diamond$. -/
@[instance_reducible]
def ModalAlgebra.toPossibilityAlgebra (B : Type*) [ModalAlgebra B] : PossibilityAlgebra B where
  poss := ModalAlgebra.diamond
  poss_bot := ModalAlgebra.diamond_bot
  poss_sup := ModalAlgebra.diamond_sup

/-- Unfolding `PossibilityAlgebra.poss` on `ModalAlgebra.toPossibilityAlgebra B`. -/
@[simp, grind =]
lemma ModalAlgebra.toPossibilityAlgebra_poss {B : Type*} [ModalAlgebra B] (a : B) :
    @PossibilityAlgebra.poss B (toPossibilityAlgebra B) a = ModalAlgebra.diamond a := rfl

/-- On `ModalAlgebra.toPossibilityAlgebra B`, `PossibilityAlgebra.nec` agrees with
`ModalAlgebra.box`. -/
@[simp, grind =]
theorem ModalAlgebra.toPossibilityAlgebra_nec {B : Type*} [ModalAlgebra B] (a : B) :
    @PossibilityAlgebra.nec B (toPossibilityAlgebra B) a = ModalAlgebra.box a := by
  change (ModalAlgebra.diamond aᶜ)ᶜ = ModalAlgebra.box a
  rw [ModalAlgebra.compl_diamond_compl]

/-- Converting a `PossibilityAlgebra` to a `ModalAlgebra` and back recovers the original
instance. -/
@[simp]
theorem PossibilityAlgebra.toPossibilityAlgebra_toModalAlgebra (B : Type*)
    [p : PossibilityAlgebra B] :
    @ModalAlgebra.toPossibilityAlgebra B (toModalAlgebra B) = p := by
  ext a
  · rfl
  · exact toModalAlgebra_diamond a

/-- Converting a `ModalAlgebra` to a `PossibilityAlgebra` and back recovers the original
instance. -/
@[simp]
theorem ModalAlgebra.toModalAlgebra_toPossibilityAlgebra (B : Type*)
    [m : ModalAlgebra B] :
    @PossibilityAlgebra.toModalAlgebra B (toPossibilityAlgebra B) = m := by
  cases m with
  | mk box htop hinf =>
    dsimp only [PossibilityAlgebra.toModalAlgebra, ModalAlgebra.toPossibilityAlgebra]
    congr 1
    exact funext fun a ↦
      @ModalAlgebra.compl_diamond_compl B ⟨box, htop, hinf⟩ a

/-! ### Monadic algebras and characteristic identities -/

/-- A **monadic algebra** is a possibility algebra $\langle B, f \rangle$ satisfying axioms `(T)`
($a \le f(a)$), `(4)` ($f(f(a)) \le f(a)$), and `(B)` ($f(a) = f^\partial(f(a))$). -/
class MonadicAlgebra (B : Type*) extends PossibilityAlgebra B where
  /-- Reflexivity axiom `(T)`: $a \le f(a)$. -/
  le_poss (a : B) : a ≤ PossibilityAlgebra.poss a
  /-- Transitivity axiom `(4)`: $f(f(a)) \le f(a)$. -/
  poss_poss_le (a : B) : PossibilityAlgebra.poss (PossibilityAlgebra.poss a) ≤
    PossibilityAlgebra.poss a
  /-- Symmetry axiom `(B)`: $f(a) = f^\partial(f(a))$. -/
  poss_eq_nec_poss (a : B) : PossibilityAlgebra.poss a =
    PossibilityAlgebra.nec (PossibilityAlgebra.poss a)

/-- Two `MonadicAlgebra` instances on `B` coincide when their underlying possibility algebras
agree. -/
@[ext]
theorem MonadicAlgebra.ext {B : Type*} {m₁ m₂ : MonadicAlgebra B}
    (h : m₁.toPossibilityAlgebra = m₂.toPossibilityAlgebra) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases h
  rfl

namespace MonadicAlgebra

section Properties

open PossibilityAlgebra

variable {B : Type*} [MonadicAlgebra B]

private lemma inf_eq_bot_iff_le_compl' {a b : B} : a ⊓ b = ⊥ ↔ a ≤ bᶜ :=
  ⟨fun h ↦ by
      calc a = a ⊓ (b ⊔ bᶜ) := by simp
        _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
        _ ≤ bᶜ := by simp [h],
    fun h ↦ le_bot_iff.mp ((inf_le_inf_right b h).trans (by simp))⟩

/-- Idempotence of possibility in a monadic algebra: $f(f(a)) = f(a)$. -/
@[simp, grind =]
theorem poss_poss (a : B) : poss (poss a) = poss a :=
  le_antisymm (poss_poss_le a) (le_poss (poss a))

/-- Dual reflexivity for necessity: $f^\partial(a) \le a$. -/
theorem nec_le (a : B) : nec a ≤ a := by
  rw [nec_def, compl_le_iff_compl_le]
  exact le_poss aᶜ

/-- Idempotence of dual necessity in a monadic algebra: $f^\partial(f^\partial(a)) =
f^\partial(a)$. -/
@[simp, grind =]
theorem nec_nec (a : B) : nec (nec a) = nec a := by
  rw [nec_def, nec_def, compl_compl, poss_poss]

/-- The Euclidean axiom **5**: $a \le f^\partial(f(a))$ (`\label{A5}`, eq. `(2.8)`). -/
theorem le_nec_poss (a : B) : a ≤ nec (poss a) :=
  (le_poss a).trans_eq (poss_eq_nec_poss a)

/-- Adjunction between $f$ and $f^\partial$: $f(a) \le b \iff a \le f^\partial(b)$
(`\label{Adj}`, eq. `(2.9)`). -/
theorem poss_le_iff_le_nec (a b : B) : poss a ≤ b ↔ a ≤ nec b := by
  refine ⟨fun h ↦ (le_nec_poss a).trans (nec_le_nec h), fun h ↦ ?_⟩
  have h1 : poss a ≤ poss (nec b) := poss_le_poss h
  have h2 : poss (nec b) = nec b := by
    rw [nec_def, ← compl_nec, ← poss_eq_nec_poss, compl_poss]
  exact h1.trans ((le_of_eq h2).trans (nec_le b))

/-- Self-conjugacy of $f$: $a \cdot f(b) = \mathbf{0} \iff f(a) \cdot b = \mathbf{0}$
(`\label{conj}`, eq. `(2.10)`). -/
theorem inf_poss_eq_bot_iff (a b : B) : a ⊓ poss b = ⊥ ↔ poss a ⊓ b = ⊥ := by
  rw [inf_eq_bot_iff_le_compl', compl_poss, ← poss_le_iff_le_nec, ← inf_eq_bot_iff_le_compl']

/-- The cylindric axiom: $f(a \cdot f(b)) = f(a) \cdot f(b)$
(`\label{df1}`, eq. `(2.11)`). -/
theorem poss_inf_poss (a b : B) : poss (a ⊓ poss b) = poss a ⊓ poss b := by
  refine le_antisymm
    (le_inf (poss_le_poss inf_le_left) ((poss_le_poss inf_le_right).trans (poss_poss_le b))) ?_
  set c := poss (a ⊓ poss b)
  have hc_fix : poss (poss b ⊓ cᶜ) = poss b ⊓ cᶜ := by
    refine le_antisymm ?_ (le_poss _)
    refine le_inf ((poss_le_poss inf_le_left).trans (poss_poss_le b)) ?_
    rw [poss_le_iff_le_nec]
    have hcc : nec cᶜ = cᶜ := by
      dsimp only [c]
      rw [compl_poss, nec_nec]
    rw [hcc]
    exact inf_le_right
  have hdisj : poss a ⊓ (poss b ⊓ cᶜ) = ⊥ := by
    rw [← inf_poss_eq_bot_iff, hc_fix, ← inf_assoc, inf_eq_bot_iff_le_compl', compl_compl]
    exact le_poss (a ⊓ poss b)
  rw [← inf_assoc, inf_eq_bot_iff_le_compl', compl_compl] at hdisj
  exact hdisj

end Properties

/-! ### Canonical structure of a monadic algebra -/

/-- The canonical binary relation $\theta_f$ on ultrafilters `ModalAlgebra.PrimeFilter B` of a
monadic algebra `B`, defined by $F \mathrel{\theta_f} G \iff f[G] \subseteq F$
(`\label{def:Rf}`, eq. `(2.12)`). -/
def canonicalRel (B : Type*) [MonadicAlgebra B] (F G : ModalAlgebra.PrimeFilter B) : Prop :=
  PossibilityAlgebra.poss '' (G.1 : Set B) ⊆ (F.1 : Set B)

/-- Definitional unfolding of `MonadicAlgebra.canonicalRel`. -/
lemma canonicalRel_def (B : Type*) [MonadicAlgebra B] (F G : ModalAlgebra.PrimeFilter B) :
    canonicalRel B F G = (PossibilityAlgebra.poss '' (G.1 : Set B) ⊆ (F.1 : Set B)) := rfl

/-- Elementwise characterization of `MonadicAlgebra.canonicalRel B F G`. -/
@[simp, grind =]
lemma canonicalRel_iff {B : Type*} [MonadicAlgebra B] {F G : ModalAlgebra.PrimeFilter B} :
    canonicalRel B F G ↔ ∀ a : B, a ∈ G.1 → PossibilityAlgebra.poss a ∈ F.1 := by
  simp only [canonicalRel_def, Set.image_subset_iff]
  rfl

/-- Equivalence between `canonicalRel B F G` ($f[G] \subseteq F$) and the Kripke canonical
accessibility relation `ModalAlgebra.ultrafilterRel` ($\forall b,\, f^\partial(b) \in F \to
b \in G$). -/
theorem canonicalRel_iff_ultrafilterRel (B : Type*) [MonadicAlgebra B]
    (F G : ModalAlgebra.PrimeFilter B) :
    canonicalRel B F G ↔
      @ModalAlgebra.ultrafilterRel B (PossibilityAlgebra.toModalAlgebra B) F G := by
  rw [canonicalRel_iff, @ModalAlgebra.ultrafilterRel_iff B (PossibilityAlgebra.toModalAlgebra B)]
  refine ⟨fun h b hbF ↦ ?_, fun h a haG ↦ ?_⟩
  · by_contra hbG
    have hbcG : bᶜ ∈ G.1 := Order.PFilter.compl_mem_iff_notMem.mpr hbG
    have hpbcF : PossibilityAlgebra.poss bᶜ ∈ F.1 := h bᶜ hbcG
    have hnec : PossibilityAlgebra.nec b ∈ F.1 := hbF
    rw [PossibilityAlgebra.nec_def, Order.PFilter.compl_mem_iff_notMem] at hnec
    exact hnec hpbcF
  · by_contra hpaF
    have hpacF : (PossibilityAlgebra.poss a)ᶜ ∈ F.1 :=
      Order.PFilter.compl_mem_iff_notMem.mpr hpaF
    rw [PossibilityAlgebra.compl_poss] at hpacF
    have hacG : aᶜ ∈ G.1 := h aᶜ hpacF
    exact Order.PFilter.compl_mem_iff_notMem.mp hacG haG

/-- Lemma `\label{lem:equiv}`: for any monadic algebra `B`, the canonical relation $\theta_f$ is
an equivalence relation on $\Ult(B)$. -/
theorem canonicalRel_equivalence (B : Type*) [MonadicAlgebra B] :
    Equivalence (canonicalRel B) where
  refl F := canonicalRel_iff.mpr fun a haF ↦ F.1.mem_of_le (le_poss a) haF
  symm {F G} hFG := by
    rw [canonicalRel_iff]
    intro b hbF
    have hnec : PossibilityAlgebra.nec (PossibilityAlgebra.poss b) ∈ F.1 :=
      F.1.mem_of_le (le_nec_poss b) hbF
    exact (canonicalRel_iff_ultrafilterRel B F G).mp hFG (PossibilityAlgebra.poss b) hnec
  trans {F G H} hFG hGH := by
    rw [canonicalRel_iff] at hFG hGH ⊢
    intro a haH
    exact F.1.mem_of_le (poss_poss_le a) (hFG _ (hGH a haH))

/-- The canonical approximation space $\mathsf{Cs}(B) = \langle \Ult(B), \theta_f \rangle$ of a
monadic algebra `B`. -/
def canonicalFrame (B : Type*) [MonadicAlgebra B] :
    ApproximationSpace (ModalAlgebra.PrimeFilter B) where
  rel := canonicalRel B
  equiv := canonicalRel_equivalence B

/-- Unfolding `ApproximationSpace.rel` on `MonadicAlgebra.canonicalFrame B`. -/
@[simp, grind =]
lemma canonicalFrame_rel (B : Type*) [MonadicAlgebra B] :
    (canonicalFrame B).rel = canonicalRel B := rfl

end MonadicAlgebra

/-! ### Complex monadic algebra of an approximation space -/

namespace ApproximationSpace

/-- Lemma `\label{lem:monadic}`: the complex algebra $\mathsf{Cm}(X) = \langle 2^X,
\langle \theta \rangle \rangle$ of an approximation space `A : ApproximationSpace X` is a
monadic algebra with possibility `A.upperApprox` and dual necessity `A.lowerApprox`. -/
@[instance_reducible]
def complexMonadicAlgebra {X : Type*} (A : ApproximationSpace X) : MonadicAlgebra (Set X) where
  poss := A.upperApprox
  poss_bot := A.upperApprox_empty
  poss_sup := A.upperApprox_union
  le_poss := A.subset_upperApprox
  poss_poss_le Y := (A.upperApprox_upperApprox Y).le
  poss_eq_nec_poss Y := by
    change A.upperApprox Y = (A.upperApprox (A.upperApprox Y)ᶜ)ᶜ
    rw [A.upperApprox_compl, compl_compl, A.lowerApprox_upperApprox]

/-- Unfolding `PossibilityAlgebra.poss` on `A.complexMonadicAlgebra`. -/
lemma complexMonadicAlgebra_poss {X : Type*} (A : ApproximationSpace X) (Y : Set X) :
    @PossibilityAlgebra.poss (Set X) A.complexMonadicAlgebra.toPossibilityAlgebra Y =
      A.upperApprox Y := rfl

/-- On `A.complexMonadicAlgebra`, `PossibilityAlgebra.nec` coincides with `A.lowerApprox`. -/
theorem complexMonadicAlgebra_nec {X : Type*} (A : ApproximationSpace X) (Y : Set X) :
    @PossibilityAlgebra.nec (Set X) A.complexMonadicAlgebra.toPossibilityAlgebra Y =
      A.lowerApprox Y := by
  change (A.upperApprox Yᶜ)ᶜ = A.lowerApprox Y
  rw [A.upperApprox_compl, compl_compl]

end ApproximationSpace

/-! ### Discrete duality for monadic algebras and approximation spaces -/

namespace MonadicAlgebra

/-- The Stone map $h \colon B \to 2^{\Ult(B)}$ defined by
$h(a) = \{F \in \Ult(B) \mid a \in F\}$. -/
def stoneEmbedding (B : Type*) [MonadicAlgebra B] (a : B) :
    Set (ModalAlgebra.PrimeFilter B) :=
  {F : ModalAlgebra.PrimeFilter B | a ∈ F.1}

/-- Definitional unfolding of `MonadicAlgebra.stoneEmbedding`. -/
lemma stoneEmbedding_def (B : Type*) [MonadicAlgebra B] (a : B) :
    stoneEmbedding B a = {F : ModalAlgebra.PrimeFilter B | a ∈ F.1} := rfl

/-- Membership characterization for `MonadicAlgebra.stoneEmbedding B a`. -/
@[simp, grind =]
lemma mem_stoneEmbedding_iff {B : Type*} [MonadicAlgebra B] {a : B}
    {F : ModalAlgebra.PrimeFilter B} :
    F ∈ stoneEmbedding B a ↔ a ∈ F.1 := Iff.rfl

/-- Theorem `\label{thm:monad}(1)`: for any monadic algebra `B`, the complex algebra
$\mathsf{Cm}(\mathsf{Cs}(B))$ is a monadic algebra, and $h \colon B \to 2^{\Ult(B)}$ defined by
$h(a) = \{F \in \Ult(B) \mid a \in F\}$ is an injective Boolean and monadic algebra
homomorphism. -/
theorem monadic_stone_embedding (B : Type*) [MonadicAlgebra B] :
    Function.Injective (stoneEmbedding B) ∧
      stoneEmbedding B ⊥ = ∅ ∧
      stoneEmbedding B ⊤ = Set.univ ∧
      (∀ a b : B, stoneEmbedding B (a ⊔ b) = stoneEmbedding B a ∪ stoneEmbedding B b) ∧
      (∀ a b : B, stoneEmbedding B (a ⊓ b) = stoneEmbedding B a ∩ stoneEmbedding B b) ∧
      (∀ a : B, stoneEmbedding B aᶜ = (stoneEmbedding B a)ᶜ) ∧
      (∀ a : B, stoneEmbedding B (PossibilityAlgebra.poss a) =
        (canonicalFrame B).upperApprox (stoneEmbedding B a)) ∧
      (∀ a : B, stoneEmbedding B (PossibilityAlgebra.nec a) =
        (canonicalFrame B).lowerApprox (stoneEmbedding B a)) := by
  let m : ModalAlgebra B := PossibilityAlgebra.toModalAlgebra B
  have hinj : Function.Injective (stoneEmbedding B) := by
    intro a b hab
    have hhom : @ModalAlgebra.stoneModalHom B m a = @ModalAlgebra.stoneModalHom B m b := by
      ext F
      exact Set.ext_iff.mp hab F
    exact @ModalAlgebra.stoneModalHom_injective B m _ _ hhom
  refine ⟨hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext F; simp
  · ext F; simp
  · intro a b; ext F; simp
  · intro a b; ext F; simp
  · intro a; ext F; simp
  · intro a
    ext F
    simp only [mem_stoneEmbedding_iff, ApproximationSpace.mem_upperApprox_iff, canonicalFrame_rel]
    have hdiam :=
      @ModalAlgebra.diamond_mem_iff_exists_ultrafilterRel B m F a
    rw [PossibilityAlgebra.toModalAlgebra_diamond] at hdiam
    rw [hdiam]
    refine ⟨fun ⟨G, hFG, haG⟩ ↦ ⟨G, haG, (canonicalRel_iff_ultrafilterRel B F G).mpr hFG⟩,
      fun ⟨G, haG, hFG⟩ ↦ ⟨G, (canonicalRel_iff_ultrafilterRel B F G).mp hFG, haG⟩⟩
  · intro a
    ext F
    simp only [mem_stoneEmbedding_iff, ApproximationSpace.mem_lowerApprox_iff, canonicalFrame_rel]
    have hbox :=
      @ModalAlgebra.box_mem_iff_forall_ultrafilterRel B m F a
    rw [PossibilityAlgebra.toModalAlgebra_box] at hbox
    rw [hbox]
    refine ⟨fun h G hFG ↦ h G ((canonicalRel_iff_ultrafilterRel B F G).mp hFG),
      fun h G hFG ↦ h G ((canonicalRel_iff_ultrafilterRel B F G).mpr hFG)⟩

end MonadicAlgebra

namespace ApproximationSpace

/-- The principal ultrafilter $k(x) = {\uparrow_{\subseteq}\{x\}} = \{Y \subseteq X \mid x \in Y\}$
in `Set X`. -/
def principalUltrafilter (X : Type*) (x : X) : ModalAlgebra.PrimeFilter (Set X) :=
  ⟨Order.PFilter.principal {x},
    { compl_ideal :=
        { IsLowerSet := fun {Y Z} hZY hY hZ ↦
            hY (Order.PFilter.mem_principal.mpr ((Order.PFilter.mem_principal.mp hZ).trans hZY))
          Nonempty := ⟨∅, fun h ↦ by
            have hx : x ∈ (∅ : Set X) :=
              Set.singleton_subset_iff.mp (Order.PFilter.mem_principal.mp h)
            exact hx⟩
          Directed := fun Y hY Z hZ ↦ ⟨Y ∪ Z, fun hYZ ↦ by
            have hx : x ∈ Y ∨ x ∈ Z :=
              Set.singleton_subset_iff.mp (Order.PFilter.mem_principal.mp hYZ)
            exact hx.elim
              (fun hxY ↦ hY (Order.PFilter.mem_principal.mpr
                (Set.singleton_subset_iff.mpr hxY)))
              (fun hxZ ↦ hZ (Order.PFilter.mem_principal.mpr
                (Set.singleton_subset_iff.mpr hxZ))),
            le_sup_left, le_sup_right⟩ } }⟩

/-- Membership characterization for `ApproximationSpace.principalUltrafilter X x`. -/
@[simp, grind =]
lemma mem_principalUltrafilter_iff {X : Type*} {x : X} {Y : Set X} :
    Y ∈ (principalUltrafilter X x).1 ↔ x ∈ Y :=
  Order.PFilter.mem_principal.trans Set.singleton_subset_iff

/-- Theorem `\label{thm:monad}(2)`: for any approximation space `A : ApproximationSpace X`, the
canonical structure $\mathsf{Cs}(\mathsf{Cm}(X))$ is an approximation space and
$k(x) = {\uparrow_{\subseteq}\{x\}}$ is a relational frame embedding from `A` into
$\mathsf{Cs}(\mathsf{Cm}(X))$. -/
theorem monadic_frame_embedding {X : Type*} (A : ApproximationSpace X) :
    IsFrameEmbedding A.rel (@MonadicAlgebra.canonicalRel (Set X) A.complexMonadicAlgebra)
      (principalUltrafilter X) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hy : ({y} : Set X) ∈ (principalUltrafilter X x).1 := by
      rw [hxy, mem_principalUltrafilter_iff]
      rfl
    exact mem_principalUltrafilter_iff.mp hy
  · rw [@MonadicAlgebra.canonicalRel_iff (Set X) A.complexMonadicAlgebra]
    refine ⟨fun hxy Y hyY ↦ ?_, fun h ↦ ?_⟩
    · rw [mem_principalUltrafilter_iff, complexMonadicAlgebra_poss, mem_upperApprox_iff]
      exact ⟨y, mem_principalUltrafilter_iff.mp hyY, hxy⟩
    · have hmem : @PossibilityAlgebra.poss (Set X)
          A.complexMonadicAlgebra.toPossibilityAlgebra {y} ∈ (principalUltrafilter X x).1 :=
        h {y} (mem_principalUltrafilter_iff.mpr rfl)
      rw [mem_principalUltrafilter_iff, complexMonadicAlgebra_poss, mem_upperApprox_iff] at hmem
      obtain ⟨z, hz, hxz⟩ := hmem
      rw [Set.mem_singleton_iff] at hz
      rwa [hz] at hxz

/-! ### Nontrivial finite monadic algebra witness -/

/-- The universal approximation space on `Fin 2`. -/
def univFin2 : ApproximationSpace (Fin 2) where
  rel _ _ := True
  equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Nontriviality witness: `univFin2.complexMonadicAlgebra` is a nontrivial `MonadicAlgebra` on
`Set (Fin 2)` whose possibility operator is neither trivial nor identity. -/
theorem exists_nontrivial_monadicAlgebra :
    ∃ (B : Type) (_ : MonadicAlgebra B) (_ : Nontrivial B),
      ∃ a : B, PossibilityAlgebra.poss a ≠ a ∧ PossibilityAlgebra.poss a ≠ ⊥ := by
  refine ⟨Set (Fin 2), univFin2.complexMonadicAlgebra, inferInstance, {⟨0, by decide⟩},
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⟨1, by decide⟩ : Fin 2) ∈
        @PossibilityAlgebra.poss (Set (Fin 2))
          univFin2.complexMonadicAlgebra.toPossibilityAlgebra {⟨0, by decide⟩} :=
      ⟨⟨0, by decide⟩, rfl, trivial⟩
    rw [h] at hmem
    exact absurd hmem (by decide)
  · have hmem : (⟨0, by decide⟩ : Fin 2) ∈
        @PossibilityAlgebra.poss (Set (Fin 2))
          univFin2.complexMonadicAlgebra.toPossibilityAlgebra {⟨0, by decide⟩} :=
      ⟨⟨0, by decide⟩, rfl, trivial⟩
    rw [h] at hmem
    exact hmem

end ApproximationSpace

end

end Papers.arxiv_2601_05843
