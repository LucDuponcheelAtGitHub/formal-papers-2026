module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "A Schur--Zassenhaus Theorem
   for Finite Skew Braces", arXiv:2606.29295, https://arxiv.org/abs/2606.29295. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.Algebra.SkewBrace.Trifactorized
public import Papers.arxiv_2606_29295.Counterexample
public import Papers.arxiv_2606_29295.GroupPiTheory

/-!
# Schur--Zassenhaus Theorem for Finite Skew Braces

This module formalizes the definition of ideal complements (`main__12_.tex:149-152`) and the main
theorem (Theorem A, `main__12_.tex:161-164`, proved in `lines 270-375`) of
Marco Damele, *"A Schur--Zassenhaus Theorem for Finite Skew Braces"* (`arXiv:2606.29295v2`):

1. **Complement of an ideal** (`IdealIsComplement`): a subbrace `H` of a skew left brace `B` is a
   complement of an ideal `I` in `B` if `I ∩ H = {0}`, `(B, +) = I + H`, and `(B, ·) = I H`,
   together with equivalences to `AddSubgroup.IsComplement'`, `Subgroup.IsComplement'`, and
   lattice complement conditions (`idealIsComplement_iff_isComplement'`,
   `idealIsComplement_iff_sup_eq_top`).
2. **Functorial semidirect product quotient** (`semidirectMap`, `semidirectQuotientHom`): the
   group homomorphism `G_A →* G_B` induced by a `SkewLeftBraceHom A B`, and the surjective quotient
   homomorphism `G_B →* G_{B/I}` whose kernel is `N = (I, +) ⋊_λ (I, ·)`, giving `N ◁ G_B`,
   `|N| = |I|^2`, and `[G_B : N] = |B/I|^2`.
3. **$D_\pi$-property for $G_B$, $C$, and $D$**: applying Lemma 2.2
   (`hasDPiProperty_of_normal_isHallPiSubgroup_compl`) to `N ◁ G_B`, `C_I ◁ C`, and `D_I ◁ D` for
   `π = {p | p.Prime ∧ p ∣ |B/I|}`.
4. **Theorem A (`mainTheorem`)**: if `B` is a finite skew left brace and `I` is an ideal of `B`
   such that `|I|` and `|B/I|` are coprime, then `I` admits a complement `H` in `B`.
5. **Domain-authentic non-vacuity witness** (`s3C2Brace_alternatingIdeal_witness`): the order-$3$
   ideal `A_3 × {0}` in the non-trivial, non-abelian order-$12$ skew left brace `S3C2Brace` is
   proper, nontrivial, coprime to its order-$4$ quotient, and complemented.

## Axioms

Uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the allowlisted
`PaperLib` pillar `Group.isSolvable_of_odd_natCard` (Feit–Thompson odd-order solvability, via
`GroupPiTheory`).
-/

public section

namespace Papers.arxiv_2606_29295

open PaperLib
open scoped Pointwise

/-! ### 1. Ideal Complements in Skew Left Braces -/

section IdealComplementDef

variable {B : Type*} [SkewLeftBrace B]

/-- A subbrace `H` of a skew left brace `B` is a **complement** of an ideal `I` in `B` if
`I ∩ H = {0}`, `(B, +) = I + H`, and `(B, ·) = I H`. -/
@[expose]
def IdealIsComplement (I : SkewLeftBrace.Ideal B) (H : SkewLeftBrace.Subbrace B) : Prop :=
  I.toSubbrace ⊓ H = ⊥ ∧
    (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B) = Set.univ ∧
    (I.toSubgroup : Set B) * (H.toSubgroup : Set B) = Set.univ

/-- Definitional equality for `IdealIsComplement`. -/
theorem idealIsComplement_def (I : SkewLeftBrace.Ideal B) (H : SkewLeftBrace.Subbrace B) :
    IdealIsComplement I H =
      (I.toSubbrace ⊓ H = ⊥ ∧
        (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B) = Set.univ ∧
        (I.toSubgroup : Set B) * (H.toSubgroup : Set B) = Set.univ) :=
  rfl

/-- Logical characterization of `IdealIsComplement`. -/
@[simp, grind =]
theorem idealIsComplement_iff (I : SkewLeftBrace.Ideal B) (H : SkewLeftBrace.Subbrace B) :
    IdealIsComplement I H ↔
      I.toSubbrace ⊓ H = ⊥ ∧
        (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B) = Set.univ ∧
        (I.toSubgroup : Set B) * (H.toSubgroup : Set B) = Set.univ :=
  Iff.rfl

/-- Characterization of `IdealIsComplement` via subgroup complements in both `(B, +)` and
`(B, ·)`. -/
theorem idealIsComplement_iff_isComplement' (I : SkewLeftBrace.Ideal B)
    (H : SkewLeftBrace.Subbrace B) :
    IdealIsComplement I H ↔
      I.toAddSubgroup.IsComplement' H.toAddSubgroup ∧
        I.toSubgroup.IsComplement' H.toSubgroup := by
  constructor
  · rintro ⟨hinf, hadd, hmul⟩
    have hdisj_mul : Disjoint I.toSubgroup H.toSubgroup := by
      rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxI, hxH⟩
      have hx : x ∈ I.toSubbrace ⊓ H := ⟨hxI, hxH⟩
      rw [hinf, SkewLeftBrace.Subbrace.mem_bot, ← SkewLeftBrace.one_eq_zero] at hx
      exact hx
    have hdisj_add : Disjoint I.toAddSubgroup H.toAddSubgroup := by
      rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxI, hxH⟩
      have hx : x ∈ I.toSubbrace ⊓ H := ⟨hxI, hxH⟩
      rw [hinf, SkewLeftBrace.Subbrace.mem_bot] at hx
      exact hx
    refine ⟨?_, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj_mul hmul⟩
    refine ⟨AddSubgroup.add_injective_of_disjoint hdisj_add, fun g ↦ ?_⟩
    obtain ⟨i, hi, h, hh, hig⟩ := Set.eq_univ_iff_forall.mp hadd g
    exact ⟨(⟨i, hi⟩, ⟨h, hh⟩), hig⟩
  · rintro ⟨hadd, hmul⟩
    have hinf : I.toSubbrace ⊓ H = ⊥ := by
      ext x
      rw [SkewLeftBrace.Subbrace.mem_inf, SkewLeftBrace.Subbrace.mem_bot]
      refine ⟨fun ⟨hxI, hxH⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨I.zero_mem', H.zero_mem'⟩⟩
      have h1 : x = 1 := (disjoint_iff.mp hmul.disjoint).le ⟨hxI, hxH⟩
      exact h1.trans SkewLeftBrace.one_eq_zero
    have hadd_set : (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun b ↦ ?_
      obtain ⟨⟨i, h⟩, hib⟩ := hadd.2 b
      exact ⟨i.1, i.2, h.1, h.2, hib⟩
    have hmul_set : (I.toSubgroup : Set B) * (H.toSubgroup : Set B) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun b ↦ ?_
      obtain ⟨⟨i, h⟩, hib⟩ := hmul.2 b
      exact ⟨i.1, i.2, h.1, h.2, hib⟩
    exact ⟨hinf, hadd_set, hmul_set⟩

/-- Characterization of `IdealIsComplement` via lattice joins `I + H = ⊤` and `I ⊔ H = ⊤`. -/
theorem idealIsComplement_iff_sup_eq_top (I : SkewLeftBrace.Ideal B)
    (H : SkewLeftBrace.Subbrace B) :
    IdealIsComplement I H ↔
      I.toSubbrace ⊓ H = ⊥ ∧
        I.toAddSubgroup ⊔ H.toAddSubgroup = ⊤ ∧
        I.toSubgroup ⊔ H.toSubgroup = ⊤ := by
  constructor
  · rintro ⟨hinf, hadd, hmul⟩
    refine ⟨hinf, eq_top_iff.mpr fun b _ ↦ ?_, eq_top_iff.mpr fun b _ ↦ ?_⟩
    · obtain ⟨i, hi, h, hh, rfl⟩ := Set.eq_univ_iff_forall.mp hadd b
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hi) (AddSubgroup.mem_sup_right hh)
    · obtain ⟨i, hi, h, hh, rfl⟩ := Set.eq_univ_iff_forall.mp hmul b
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hi) (Subgroup.mem_sup_right hh)
  · rintro ⟨hinf, hadd, hmul⟩
    refine ⟨hinf, ?_, ?_⟩
    · have hset : (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B) =
          (I.toAddSubgroup ⊔ H.toAddSubgroup : AddSubgroup B) := by
        let S : AddSubgroup B :=
          { carrier := (I.toAddSubgroup : Set B) + (H.toAddSubgroup : Set B)
            zero_mem' := ⟨0, I.zero_mem', 0, H.zero_mem', zero_add 0⟩
            add_mem' := by
              rintro _ _ ⟨i₁, hi₁, h₁, hh₁, rfl⟩ ⟨i₂, hi₂, h₂, hh₂, rfl⟩
              refine ⟨i₁ + (h₁ + i₂ + -h₁),
                I.add_mem' hi₁ (I.add_normal' i₂ hi₂ h₁),
                h₁ + h₂, H.add_mem' hh₁ hh₂, ?_⟩
              simp only [add_assoc, neg_add_cancel_left]
            neg_mem' := by
              rintro _ ⟨i, hi, h, hh, rfl⟩
              have hnorm : -h + -i + h ∈ I := by
                simpa [neg_neg] using I.add_conj_mem (neg_mem hi) (-h)
              refine ⟨-h + -i + h, hnorm, -h, H.neg_mem' hh, ?_⟩
              simp only [neg_add_rev, add_assoc, add_neg_cancel, add_zero] }
        have hEq : S = I.toAddSubgroup ⊔ H.toAddSubgroup := by
          refine le_antisymm ?_ (sup_le ?_ ?_)
          · rintro _ ⟨i, hi, h, hh, rfl⟩
            exact AddSubgroup.add_mem _
              (AddSubgroup.mem_sup_left hi) (AddSubgroup.mem_sup_right hh)
          · exact fun i hi ↦ ⟨i, hi, 0, H.zero_mem', add_zero i⟩
          · exact fun h hh ↦ ⟨0, I.zero_mem', h, hh, zero_add h⟩
        change (S : Set B) = (I.toAddSubgroup ⊔ H.toAddSubgroup : AddSubgroup B)
        rw [hEq]
      rw [hset, hadd]
      rfl
    · rw [← Subgroup.normal_mul, hmul]
      rfl

end IdealComplementDef

/-! ### 2. Functorial Semidirect Product Quotient Homomorphism -/

section SemidirectFunctoriality

/-- Group homomorphism `G_A →* G_B` induced on associated semidirect products by a skew left
brace homomorphism `f : SkewLeftBraceHom A B`. -/
@[expose]
def semidirectMap {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B] (f : SkewLeftBraceHom A B) :
    SkewLeftBrace.SemidirectGroup A →* SkewLeftBrace.SemidirectGroup B where
  toFun x := ⟨Multiplicative.ofAdd (f x.left.toAdd), f x.right⟩
  map_one' := by
    ext
    · exact congrArg Multiplicative.ofAdd f.map_zero
    · exact f.map_one
  map_mul' x y := by
    ext
    · change Multiplicative.ofAdd
          (f (x.left.toAdd + SkewLeftBrace.lambdaFun x.right y.left.toAdd)) =
        Multiplicative.ofAdd
          (f x.left.toAdd + SkewLeftBrace.lambdaFun (f x.right) (f y.left.toAdd))
      rw [f.map_add, f.map_lambdaFun]
    · exact f.map_mul x.right y.right

/-- Definitional evaluation of `semidirectMap`. -/
theorem semidirectMap_def {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (x : SkewLeftBrace.SemidirectGroup A) :
    semidirectMap f x = ⟨Multiplicative.ofAdd (f x.left.toAdd), f x.right⟩ :=
  rfl

/-- Left coordinate of `semidirectMap f x`. -/
@[simp, grind =]
theorem left_semidirectMap {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (x : SkewLeftBrace.SemidirectGroup A) :
    (semidirectMap f x).left = Multiplicative.ofAdd (f x.left.toAdd) :=
  rfl

/-- Right coordinate of `semidirectMap f x`. -/
@[simp, grind =]
theorem right_semidirectMap {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (x : SkewLeftBrace.SemidirectGroup A) :
    (semidirectMap f x).right = f x.right :=
  rfl

/-- `semidirectMap f` is surjective whenever `f` is surjective. -/
theorem semidirectMap_surjective {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) :
    Function.Surjective (semidirectMap f) := by
  rintro ⟨a, b⟩
  obtain ⟨a₀, ha₀⟩ := hf a.toAdd
  obtain ⟨b₀, hb₀⟩ := hf b
  refine ⟨⟨Multiplicative.ofAdd a₀, b₀⟩, ?_⟩
  ext
  · exact congrArg Multiplicative.ofAdd ha₀
  · exact hb₀

/-- Surjective quotient homomorphism `G_B →* G_{B/I}` induced by `Ideal.Quotient.mk I`. -/
@[expose]
def semidirectQuotientHom {B : Type*} [SkewLeftBrace B] (I : SkewLeftBrace.Ideal B) :
    SkewLeftBrace.SemidirectGroup B →*
      SkewLeftBrace.SemidirectGroup (B ⧸ I.toAddSubgroup) :=
  semidirectMap (SkewLeftBrace.Ideal.Quotient.mk I)

/-- Definitional equality for `semidirectQuotientHom`. -/
theorem semidirectQuotientHom_def {B : Type*} [SkewLeftBrace B] (I : SkewLeftBrace.Ideal B) :
    semidirectQuotientHom I = semidirectMap (SkewLeftBrace.Ideal.Quotient.mk I) :=
  rfl

/-- `semidirectQuotientHom I` is surjective. -/
theorem semidirectQuotientHom_surjective {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) :
    Function.Surjective (semidirectQuotientHom I) :=
  semidirectMap_surjective (SkewLeftBrace.Ideal.Quotient.mk_surjective I)

/-- The kernel of `semidirectQuotientHom I` is `N = (I, +) ⋊_λ (I, ·)`
(`SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace`). -/
theorem ker_semidirectQuotientHom {B : Type*} [SkewLeftBrace B] (I : SkewLeftBrace.Ideal B) :
    (semidirectQuotientHom I).ker =
      SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace := by
  ext x
  rw [MonoidHom.mem_ker, SkewLeftBrace.SemidirectGroup.mem_subbraceProdSubgroup_iff,
    SkewLeftBrace.Ideal.mem_toSubbrace]
  constructor
  · intro hx
    have h1 : SkewLeftBrace.Ideal.Quotient.mk I x.left.toAdd = 0 :=
      congrArg (fun z ↦ z.left.toAdd) hx
    have h2 : SkewLeftBrace.Ideal.Quotient.mk I x.right = 1 :=
      congrArg SemidirectProduct.right hx
    exact ⟨(SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff I).mp h1,
      (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff I).mp h2⟩
  · rintro ⟨hl, hr⟩
    ext
    · exact congrArg Multiplicative.ofAdd
        ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff I).mpr hl)
    · exact (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff I).mpr hr

/-- For an ideal `I` of `B`, the subgroup `N = (I, +) ⋊_λ (I, ·)` is normal in `G_B`. -/
theorem normal_subbraceProdSubgroup_of_ideal {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) :
    (SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace).Normal := by
  rw [← ker_semidirectQuotientHom I]
  infer_instance

/-- Cardinality of `N = (I, +) ⋊_λ (I, ·)`: `|N| = |I|^2`. -/
theorem natCard_subbraceProdSubgroup_of_ideal {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) :
    Nat.card (SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace) =
      Nat.card I * Nat.card I := by
  let e : SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace ≃ I × I :=
    { toFun := fun x ↦ (⟨x.1.left.toAdd, x.2.1⟩, ⟨x.1.right, x.2.2⟩)
      invFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
      left_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _, _⟩; rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Quotient of `G_B` by `N = (I, +) ⋊_λ (I, ·)` is isomorphic to `G_{B/I}`. -/
noncomputable def quotientSubbraceProdEquiv {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) :
    have := normal_subbraceProdSubgroup_of_ideal I
    (SkewLeftBrace.SemidirectGroup B ⧸
        SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace) ≃*
      SkewLeftBrace.SemidirectGroup (B ⧸ I.toAddSubgroup) :=
  have := normal_subbraceProdSubgroup_of_ideal I
  (QuotientGroup.quotientMulEquivOfEq (ker_semidirectQuotientHom I).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (semidirectQuotientHom I)
      (semidirectQuotientHom_surjective I))

/-- Index of `N = (I, +) ⋊_λ (I, ·)` in `G_B`: `[G_B : N] = |B/I|^2`. -/
theorem index_subbraceProdSubgroup_of_ideal {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) :
    (SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace).index =
      Nat.card (B ⧸ I.toAddSubgroup) * Nat.card (B ⧸ I.toAddSubgroup) := by
  have := normal_subbraceProdSubgroup_of_ideal I
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientSubbraceProdEquiv I).toEquiv,
    SkewLeftBrace.SemidirectGroup.natCard_eq]

end SemidirectFunctoriality

/-! ### 3. Normal Hall $\pi'$-Subgroups and $D_\pi$-Property for $G$, $C$, and $D$ -/

section DPiCriteriaForIdeal

private lemma isHallPiSubgroup_compl_of_pow_cards {X : Type*} [Group X] [Finite X]
    {M : Subgroup X} {a b k : ℕ} (hcop : a.Coprime b)
    (hcard : Nat.card M = a ^ k) (hidx : M.index = b ^ k) :
    M.IsHallPiSubgroup ({p : ℕ | p.Prime ∧ p ∣ b}ᶜ : Set ℕ) := by
  let π : Set ℕ := {p : ℕ | p.Prime ∧ p ∣ b}
  rw [Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
  refine ⟨fun p hp hdvd hpπ ↦ ?_, fun p hp hpπ hdvd ↦ hpπ ?_⟩
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow (hcard ▸ hdvd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpπ.2⟩) hcop
  · have hpb : p ∣ b := hp.dvd_of_dvd_pow (hidx ▸ hdvd)
    exact ⟨hp, hpb⟩

private lemma hallPiSubgroup_natCard_eq_of_mul_coprime {X : Type*} [Group X] [Finite X]
    {P : Subgroup X} {a b : ℕ} (hcop : a.Coprime b) (hX : Nat.card X = a * b)
    (hP : P.IsHallPiSubgroup {p : ℕ | p.Prime ∧ p ∣ b}) :
    Nat.card P = b := by
  let π : Set ℕ := {p : ℕ | p.Prime ∧ p ∣ b}
  have hmul : Nat.card P * P.index = a * b := by
    rw [P.card_mul_index, hX]
  have hcop_Pa : (Nat.card P).Coprime a := by
    by_contra hncop
    obtain ⟨p, hp, hdvdP, hdvda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hpπ : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hP.isPiGroup) p hp hdvdP
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdvda, hpπ.2⟩) hcop
  have hcop_bn : b.Coprime P.index := by
    by_contra hncop
    obtain ⟨p, hp, hdvdb, hdvdn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    exact hP.not_dvd_index hp ⟨hp, hdvdb⟩ hdvdn
  have hP_dvd_b : Nat.card P ∣ b := hcop_Pa.dvd_of_dvd_mul_left ⟨P.index, hmul.symm⟩
  have hb_dvd_P : b ∣ Nat.card P :=
    hcop_bn.dvd_of_dvd_mul_right ⟨a, (mul_comm a b ▸ hmul)⟩
  exact Nat.dvd_antisymm hP_dvd_b hb_dvd_P

/-- Claim 1 (`main__12_.tex:282-290`): if `I` is an ideal of a finite skew brace `B` with
`|I|` and `|B/I|` coprime, then `G_B = (B, +) ⋊_λ (B, ·)` satisfies `HasDPiProperty π` for
`π = {p | p.Prime ∧ p ∣ |B/I|}`. -/
theorem hasDPiProperty_semidirectGroup_of_coprime {B : Type*} [SkewLeftBrace B] [Finite B]
    (I : SkewLeftBrace.Ideal B)
    (hcop : (Nat.card I).Coprime (Nat.card (B ⧸ I.toAddSubgroup))) :
    HasDPiProperty {p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)}
      (SkewLeftBrace.SemidirectGroup B) := by
  have : (SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace).Normal :=
    normal_subbraceProdSubgroup_of_ideal I
  have hhall : (SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup I.toSubbrace).IsHallPiSubgroup
      ({p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)}ᶜ : Set ℕ) :=
    isHallPiSubgroup_compl_of_pow_cards (k := 2) hcop
      (by rw [natCard_subbraceProdSubgroup_of_ideal, sq])
      (by rw [index_subbraceProdSubgroup_of_ideal, sq])
  exact hasDPiProperty_of_normal_isHallPiSubgroup_compl _ hhall

private theorem hasDPiProperty_of_mulEquiv_coprime {B C : Type*} [SkewLeftBrace B]
    [Group C] [Finite C] (I : SkewLeftBrace.Ideal B) (e : C ≃* B)
    (hcop : (Nat.card I).Coprime (Nat.card (B ⧸ I.toAddSubgroup))) :
    HasDPiProperty {p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)} C := by
  let M : Subgroup C := I.toSubgroup.comap e.toMonoidHom
  have : M.Normal := Subgroup.Normal.comap (H := I.toSubgroup) inferInstance e.toMonoidHom
  have hcard : Nat.card M = Nat.card I := by
    let eM : M ≃ I :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by change e (e.symm y.1) ∈ I.toSubgroup; simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    exact Nat.card_congr eM
  have hidx : M.index = Nat.card (B ⧸ I.toAddSubgroup) := by
    rw [SkewLeftBrace.Ideal.natCard_quotient]
    exact Subgroup.index_comap_of_surjective I.toSubgroup e.surjective
  have hhall : M.IsHallPiSubgroup
      ({p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)}ᶜ : Set ℕ) :=
    isHallPiSubgroup_compl_of_pow_cards (k := 1) hcop
      (by simpa [pow_one] using hcard) (by simpa [pow_one] using hidx)
  exact hasDPiProperty_of_normal_isHallPiSubgroup_compl _ hhall

/-- Claim 2 (`main__12_.tex:294-298`): `C = SkewLeftBrace.SemidirectGroup.compSubgroup B`
satisfies `HasDPiProperty π` for `π = {p | p.Prime ∧ p ∣ |B/I|}`. -/
theorem hasDPiProperty_compSubgroup_of_coprime {B : Type*} [SkewLeftBrace B] [Finite B]
    (I : SkewLeftBrace.Ideal B)
    (hcop : (Nat.card I).Coprime (Nat.card (B ⧸ I.toAddSubgroup))) :
    HasDPiProperty {p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)}
      (SkewLeftBrace.SemidirectGroup.compSubgroup B) :=
  hasDPiProperty_of_mulEquiv_coprime I (SkewLeftBrace.SemidirectGroup.compEquiv B).symm hcop

/-- Claim 3 (`main__12_.tex:300-304`): `D = SkewLeftBrace.SemidirectGroup.diagSubgroup B`
satisfies `HasDPiProperty π` for `π = {p | p.Prime ∧ p ∣ |B/I|}`. -/
theorem hasDPiProperty_diagSubgroup_of_coprime {B : Type*} [SkewLeftBrace B] [Finite B]
    (I : SkewLeftBrace.Ideal B)
    (hcop : (Nat.card I).Coprime (Nat.card (B ⧸ I.toAddSubgroup))) :
    HasDPiProperty {p : ℕ | p.Prime ∧ p ∣ Nat.card (B ⧸ I.toAddSubgroup)}
      (SkewLeftBrace.SemidirectGroup.diagSubgroup B) :=
  hasDPiProperty_of_mulEquiv_coprime I (SkewLeftBrace.SemidirectGroup.diagEquiv B).symm hcop

end DPiCriteriaForIdeal

/-! ### 4. Theorem A: Schur--Zassenhaus Theorem for Finite Skew Braces -/

section MainTheoremProof

private lemma set_eq_of_subset_of_natCard_eq {α : Type*} [Finite α] {S T : Set α}
    (hsub : S ⊆ T) (hcard : Nat.card S = Nat.card T) : S = T := by
  have := Fintype.ofFinite α
  classical
  have hS : S.toFinset.card = Nat.card S := by
    have e : S.toFinset ≃ S :=
      ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩, fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe S.toFinset, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have hT : T.toFinset.card = Nat.card T := by
    have e : T.toFinset ≃ T :=
      ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩, fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe T.toFinset, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have hfin_sub : S.toFinset ⊆ T.toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hx))
  have heq : S.toFinset = T.toFinset := Finset.eq_of_subset_of_card_le hfin_sub (by omega)
  ext x
  rw [← Set.mem_toFinset, heq, Set.mem_toFinset]

/-- **Theorem A (`\label{MainTheorem}`)**: Let `B` be a finite skew left brace and let `I` be an
ideal of `B`. If `|I|` and `|B/I|` are coprime, then `I` admits a complement `H` in `B`. -/
theorem mainTheorem {B : Type*} [SkewLeftBrace B] [Finite B] (I : SkewLeftBrace.Ideal B)
    (hcop : (Nat.card I).Coprime (Nat.card (B ⧸ I.toAddSubgroup))) :
    ∃ H : SkewLeftBrace.Subbrace B, IdealIsComplement I H := by
  let a : ℕ := Nat.card I
  let b : ℕ := Nat.card (B ⧸ I.toAddSubgroup)
  let π : Set ℕ := {p : ℕ | p.Prime ∧ p ∣ b}
  let K := SkewLeftBrace.SemidirectGroup.kerSubgroup B
  let C := SkewLeftBrace.SemidirectGroup.compSubgroup B
  let D := SkewLeftBrace.SemidirectGroup.diagSubgroup B
  have hKCD : K.IsTrifactorization C D :=
    ⟨SkewLeftBrace.SemidirectGroup.isFactorization_kerSubgroup_compSubgroup B,
      SkewLeftBrace.SemidirectGroup.isFactorization_kerSubgroup_diagSubgroup B,
      SkewLeftBrace.SemidirectGroup.isFactorization_diagSubgroup_compSubgroup B⟩
  have hG_DPi : HasDPiProperty π (SkewLeftBrace.SemidirectGroup B) :=
    hasDPiProperty_semidirectGroup_of_coprime I hcop
  have hC_DPi : HasDPiProperty π C := hasDPiProperty_compSubgroup_of_coprime I hcop
  have hD_DPi : HasDPiProperty π D := hasDPiProperty_diagSubgroup_of_coprime I hcop
  obtain ⟨G_π, K_π, C_π, D_π, _, hKπ_le, hKπ, hCπ_le, hCπ, hDπ_le, hDπ, hTrifac⟩ :=
    exists_hallPiSubgroups_of_isTrifactorization π hKCD hG_DPi hC_DPi hD_DPi
  let H_K : Set B := {h : B | SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd h) ∈ K_π}
  let H_C : Set B := {h : B | SkewLeftBrace.SemidirectGroup.inr B h ∈ C_π}
  let H_D : Set B := {h : B | SkewLeftBrace.SemidirectGroup.diagHom B h ∈ D_π}
  have hHD_sub_HK : H_D ⊆ H_K := by
    intro h hh
    have hDπG : D_π ≤ G_π := hTrifac.kd.right_le
    have hhG : SkewLeftBrace.SemidirectGroup.diagHom B h ∈ G_π := hDπG hh
    obtain ⟨k, hk, c, hc, hkc⟩ := hTrifac.kc.exists_mul_eq hhG
    have hk_eq : k = SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd h) := by
      ext
      · have h1 := congrArg SemidirectProduct.left hkc
        have hc1 : c.left = 1 :=
          SkewLeftBrace.SemidirectGroup.mem_compSubgroup_iff.mp (hCπ_le hc)
        have h1' : k.left = Multiplicative.ofAdd h := by
          simpa [SemidirectProduct.mul_left, hc1] using h1
        exact congrArg Multiplicative.toAdd h1'
      · exact SkewLeftBrace.SemidirectGroup.mem_kerSubgroup_iff.mp (hKπ_le hk)
    change SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd h) ∈ K_π
    exact hk_eq ▸ hk
  have hHD_sub_HC : H_D ⊆ H_C := by
    intro h hh
    have hDπG : D_π ≤ G_π := hTrifac.kd.right_le
    have hhG : SkewLeftBrace.SemidirectGroup.diagHom B h ∈ G_π := hDπG hh
    obtain ⟨k, hk, c, hc, hkc⟩ := hTrifac.kc.exists_mul_eq hhG
    have hc_eq : c = SkewLeftBrace.SemidirectGroup.inr B h := by
      ext
      · exact SkewLeftBrace.SemidirectGroup.mem_compSubgroup_iff.mp (hCπ_le hc)
      · have h2 := congrArg SemidirectProduct.right hkc
        have hk1 : k.right = 1 :=
          SkewLeftBrace.SemidirectGroup.mem_kerSubgroup_iff.mp (hKπ_le hk)
        simpa [SemidirectProduct.mul_right, hk1] using h2
    change SkewLeftBrace.SemidirectGroup.inr B h ∈ C_π
    exact hc_eq ▸ hc
  have hB_card : Nat.card B = a * b := by
    change Nat.card B = Nat.card I * Nat.card (B ⧸ I.toAddSubgroup)
    rw [SkewLeftBrace.Ideal.natCard_quotient]
    exact I.toSubgroup.card_mul_index.symm
  have hK_card : Nat.card K = a * b := by
    rw [SkewLeftBrace.SemidirectGroup.natCard_kerSubgroup, hB_card]
  have hC_card : Nat.card C = a * b := by
    rw [SkewLeftBrace.SemidirectGroup.natCard_compSubgroup, hB_card]
  have hD_card : Nat.card D = a * b := by
    rw [SkewLeftBrace.SemidirectGroup.natCard_diagSubgroup, hB_card]
  have hKπ_card : Nat.card K_π = b := by
    have h1 := hallPiSubgroup_natCard_eq_of_mul_coprime hcop hK_card hKπ
    have h2 : Nat.card ↥(K_π.subgroupOf K) = Nat.card K_π :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKπ_le).toEquiv
    exact h2.symm.trans h1
  have hCπ_card : Nat.card C_π = b := by
    have h1 := hallPiSubgroup_natCard_eq_of_mul_coprime hcop hC_card hCπ
    have h2 : Nat.card ↥(C_π.subgroupOf C) = Nat.card C_π :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCπ_le).toEquiv
    exact h2.symm.trans h1
  have hDπ_card : Nat.card D_π = b := by
    have h1 := hallPiSubgroup_natCard_eq_of_mul_coprime hcop hD_card hDπ
    have h2 : Nat.card ↥(D_π.subgroupOf D) = Nat.card D_π :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDπ_le).toEquiv
    exact h2.symm.trans h1
  have hHK_card : Nat.card H_K = b := by
    let eK : H_K ≃ K_π :=
      { toFun := fun h ↦ ⟨SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd h.1), h.2⟩
        invFun := fun x ↦ ⟨x.1.left.toAdd, by
          have hx : SkewLeftBrace.SemidirectGroup.inl B
              (Multiplicative.ofAdd x.1.left.toAdd) = x.1 :=
            SemidirectProduct.ext rfl
              (SkewLeftBrace.SemidirectGroup.mem_kerSubgroup_iff.mp (hKπ_le x.2)).symm
          exact hx.symm ▸ x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext (SemidirectProduct.ext rfl
          (SkewLeftBrace.SemidirectGroup.mem_kerSubgroup_iff.mp (hKπ_le x.2)).symm) }
    exact (Nat.card_congr eK).trans hKπ_card
  have hHC_card : Nat.card H_C = b := by
    let eC : H_C ≃ C_π :=
      { toFun := fun h ↦ ⟨SkewLeftBrace.SemidirectGroup.inr B h.1, h.2⟩
        invFun := fun x ↦ ⟨x.1.right, by
          have hx : SkewLeftBrace.SemidirectGroup.inr B x.1.right = x.1 :=
            SemidirectProduct.ext
              (SkewLeftBrace.SemidirectGroup.mem_compSubgroup_iff.mp (hCπ_le x.2)).symm rfl
          exact hx.symm ▸ x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext (SemidirectProduct.ext
          (SkewLeftBrace.SemidirectGroup.mem_compSubgroup_iff.mp (hCπ_le x.2)).symm rfl) }
    exact (Nat.card_congr eC).trans hCπ_card
  have hHD_card : Nat.card H_D = b := by
    let eD : H_D ≃ D_π :=
      { toFun := fun h ↦ ⟨SkewLeftBrace.SemidirectGroup.diagHom B h.1, h.2⟩
        invFun := fun x ↦ ⟨x.1.right, by
          have hx : SkewLeftBrace.SemidirectGroup.diagHom B x.1.right = x.1 :=
            SemidirectProduct.ext
              (SkewLeftBrace.SemidirectGroup.mem_diagSubgroup_iff.mp (hDπ_le x.2)).symm rfl
          exact hx.symm ▸ x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext (SemidirectProduct.ext
          (SkewLeftBrace.SemidirectGroup.mem_diagSubgroup_iff.mp (hDπ_le x.2)).symm rfl) }
    exact (Nat.card_congr eD).trans hDπ_card
  have hHD_eq_HK : H_D = H_K :=
    set_eq_of_subset_of_natCard_eq hHD_sub_HK (hHD_card.trans hHK_card.symm)
  have hHD_eq_HC : H_D = H_C :=
    set_eq_of_subset_of_natCard_eq hHD_sub_HC (hHD_card.trans hHC_card.symm)
  have hHC_eq_HK : H_C = H_K := hHD_eq_HC.symm.trans hHD_eq_HK
  let H : SkewLeftBrace.Subbrace B :=
    { carrier := H_C
      zero_mem' := by
        change SkewLeftBrace.SemidirectGroup.inr B (0 : B) ∈ C_π
        rw [← SkewLeftBrace.one_eq_zero, map_one]
        exact C_π.one_mem
      add_mem' := fun {x y} hx hy ↦ by
        rw [hHC_eq_HK] at hx hy ⊢
        change SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd (x + y)) ∈ K_π
        rw [ofAdd_add, map_mul]
        exact K_π.mul_mem hx hy
      neg_mem' := fun {x} hx ↦ by
        rw [hHC_eq_HK] at hx ⊢
        change SkewLeftBrace.SemidirectGroup.inl B (Multiplicative.ofAdd (-x)) ∈ K_π
        rw [ofAdd_neg, map_inv]
        exact K_π.inv_mem hx
      mul_mem' := fun {x y} hx hy ↦ by
        change SkewLeftBrace.SemidirectGroup.inr B (x * y) ∈ C_π
        rw [map_mul]
        exact C_π.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by
        change SkewLeftBrace.SemidirectGroup.inr B x⁻¹ ∈ C_π
        rw [map_inv]
        exact C_π.inv_mem hx }
  have hH_card : Nat.card H = b := hHC_card
  have hcop_IH : (Nat.card I.toSubgroup).Coprime (Nat.card H.toSubgroup) := by
    change a.Coprime (Nat.card H)
    rw [hH_card]
    exact hcop
  have hmul_comp : I.toSubgroup.IsComplement' H.toSubgroup :=
    Subgroup.isComplement'_of_coprime
      (by change Nat.card I * Nat.card H = Nat.card B; rw [hH_card, hB_card])
      hcop_IH
  have hadd_comp : I.toAddSubgroup.IsComplement' H.toAddSubgroup := by
    have hmul_toSub : I.toAddSubgroup.toSubgroup.IsComplement' H.toAddSubgroup.toSubgroup := by
      refine Subgroup.isComplement'_of_coprime ?_ ?_
      · change Nat.card I * Nat.card H = Nat.card B
        rw [hH_card, hB_card]
      · exact hcop_IH
    exact hmul_toSub
  exact ⟨H, (idealIsComplement_iff_isComplement' I H).mpr ⟨hadd_comp, hmul_comp⟩⟩

end MainTheoremProof

/-! ### 5. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- The order-$3$ alternating ideal `I_A3 = {(g, 0) | g ∈ A_3}` inside the non-trivial,
non-abelian order-$12$ skew left brace `S3C2Brace`. -/
def alternatingIdeal : SkewLeftBrace.Ideal S3C2Brace where
  carrier := {x : S3C2Brace | x.g ∈ alternatingGroup (Fin 3) ∧ x.i = 0}
  zero_mem' := ⟨Subgroup.one_mem _, rfl⟩
  add_mem' {x y} hx hy := ⟨(alternatingGroup (Fin 3)).mul_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  neg_mem' {x} hx := ⟨(alternatingGroup (Fin 3)).inv_mem hx.1, by simp [hx.2]⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(alternatingGroup (Fin 3)).mul_mem hx.1 ?_, by simp [hx.2, hy.2]⟩
    simpa [hx.2] using hy.1
  inv_mem' {x} hx := by
    refine ⟨?_, by simp [hx.2]⟩
    simpa [hx.2] using (alternatingGroup (Fin 3)).inv_mem hx.1
  add_normal' {n} hn g := by
    have hnorm : (alternatingGroup (Fin 3)).Normal := inferInstance
    refine ⟨?_, ?_⟩
    · change g.g * n.g * g.g⁻¹ ∈ alternatingGroup (Fin 3)
      exact hnorm.conj_mem n.g hn.1 g.g
    · change g.i + n.i + -g.i = 0
      rw [hn.2, add_zero, add_neg_cancel]
  lambda_mem' a {x} hx := by
    have hnorm : (alternatingGroup (Fin 3)).Normal := inferInstance
    rw [lambdaFun_eq_thetaAut]
    split_ifs
    · exact hx
    · rw [thetaAut_apply]
      refine ⟨?_, hx.2⟩
      exact hnorm.conj_mem x.g hx.1 swapTransposition
  star_right_mem' {u} hu a := by
    rw [SkewLeftBrace.star_eq_lambdaFun_sub, lambdaFun_eq_thetaAut,
      ite_eq_left_iff.mpr fun hne ↦ absurd hu.2 hne, sub_self]
    exact ⟨Subgroup.one_mem _, rfl⟩

/-- Membership characterization for `alternatingIdeal`. -/
@[simp]
theorem mem_alternatingIdeal_iff (x : S3C2Brace) :
    x ∈ alternatingIdeal ↔ x.g ∈ alternatingGroup (Fin 3) ∧ x.i = 0 :=
  Iff.rfl

/-- Cardinality of `alternatingIdeal` is `3`. -/
theorem natCard_alternatingIdeal : Nat.card alternatingIdeal = 3 := by
  let e : alternatingIdeal ≃ alternatingGroup (Fin 3) :=
    { toFun := fun x ↦ ⟨x.1.g, x.2.1⟩
      invFun := fun y ↦ ⟨⟨y.1, 0⟩, y.2, rfl⟩
      left_inv := fun x ↦ Subtype.ext (S3C2Brace.ext rfl x.2.2.symm)
      right_inv := fun y ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]
  have hmul := (alternatingGroup (Fin 3)).card_mul_index
  have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  rw [alternatingGroup.index_eq_two, hS3] at hmul
  omega

/-- Domain-authentic non-vacuity witness for `mainTheorem`: `S3C2Brace` is a finite non-trivial
skew left brace with non-abelian additive and multiplicative groups, containing a nontrivial proper
ideal `alternatingIdeal` of order `3` with quotient order `4` (coprime), which admits a complement
by `mainTheorem`. -/
theorem s3C2Brace_alternatingIdeal_witness :
    Nontrivial S3C2Brace ∧
      ¬ SkewLeftBrace.IsTrivial S3C2Brace ∧
      alternatingIdeal ≠ ⊥ ∧
      alternatingIdeal ≠ ⊤ ∧
      (Nat.card alternatingIdeal).Coprime
        (Nat.card (S3C2Brace ⧸ alternatingIdeal.toAddSubgroup)) ∧
      ∃ H : SkewLeftBrace.Subbrace S3C2Brace, IdealIsComplement alternatingIdeal H := by
  have hnt : Nontrivial S3C2Brace := inferInstance
  have hnot_triv : ¬ SkewLeftBrace.IsTrivial S3C2Brace := by
    intro htriv
    rw [SkewLeftBrace.isTrivial_iff] at htriv
    have hmul := htriv ⟨1, 1⟩ ⟨otherTransposition, 0⟩
    have hg := congrArg S3C2Brace.g hmul
    have h1 : (⟨1, 1⟩ * ⟨otherTransposition, 0⟩ : S3C2Brace).g =
        swapTransposition * otherTransposition * swapTransposition⁻¹ := by
      simp [conjByS_one]
    have h2 : (⟨1, 1⟩ + ⟨otherTransposition, 0⟩ : S3C2Brace).g = otherTransposition := by
      simp
    rw [h1, h2, swapTransposition_def, otherTransposition_def] at hg
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hg
    revert h0
    decide
  have hcardI : Nat.card alternatingIdeal = 3 := natCard_alternatingIdeal
  have hne_bot : alternatingIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcardI
    have h1 : Nat.card (⊥ : SkewLeftBrace.Ideal S3C2Brace) = 1 := by
      let e : (⊥ : SkewLeftBrace.Ideal S3C2Brace) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨0, (SkewLeftBrace.Ideal.mem_bot).mpr rfl⟩,
          fun x ↦ Subtype.ext ((SkewLeftBrace.Ideal.mem_bot).mp x.2).symm, fun _ ↦ rfl⟩
      exact (Nat.card_congr e).trans Nat.card_unique
    omega
  have hcardQ : Nat.card (S3C2Brace ⧸ alternatingIdeal.toAddSubgroup) = 4 := by
    rw [SkewLeftBrace.Ideal.natCard_quotient]
    have hmul := alternatingIdeal.toSubgroup.card_mul_index
    have hcard_sub : Nat.card alternatingIdeal.toSubgroup = 3 := hcardI
    rw [hcard_sub, natCard_s3C2Brace] at hmul
    omega
  have hne_top : alternatingIdeal ≠ ⊤ := by
    intro htop
    have hidx : alternatingIdeal.toSubgroup.index = 1 := by
      rw [htop, SkewLeftBrace.Ideal.toSubgroup_top, Subgroup.index_top]
    rw [SkewLeftBrace.Ideal.natCard_quotient, hidx] at hcardQ
    omega
  have hcop : (Nat.card alternatingIdeal).Coprime
      (Nat.card (S3C2Brace ⧸ alternatingIdeal.toAddSubgroup)) := by
    rw [hcardI, hcardQ]
    decide
  exact ⟨hnt, hnot_triv, hne_bot, hne_top, hcop, mainTheorem alternatingIdeal hcop⟩

end Witness

end Papers.arxiv_2606_29295
