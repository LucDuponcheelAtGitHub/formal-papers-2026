module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "A Schur--Zassenhaus Theorem
   for Finite Skew Braces", arXiv:2606.29295v2, https://arxiv.org/abs/2606.29295. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2606_29295.MainTheorem

/-!
# Supersoluble Skew Braces and the Lagrangian Property

This module formalizes Section 3 (`main__12_.tex:447-534`) of Marco Damele, *"A Schur--Zassenhaus
Theorem for Finite Skew Braces"* (`arXiv:2606.29295v2`):

1. **Supersoluble skew braces** (`IsSupersoluble`): a skew left brace `B` is supersoluble if it
   admits a series of ideals `0 = B_0 ≤ B_1 ≤ ⋯ ≤ B_n = B` such that every quotient `B_i / B_{i-1}`
   has prime order, together with closure under quotients by ideals (`IsSupersoluble.quotient`).
2. **Lemma 3.1** (`prime_natCard_of_isAtom`): in a finite supersoluble skew left brace `B`, every
   minimal non-zero ideal `I` of `B` has prime order.
3. **Definition 3.2** (`IsLagrangian`): a skew left brace `B` is Lagrangian if for every divisor
   `d` of `|B|`, there exists a subbrace `H` of `B` of order `d`.
4. **Corollary 3.3** (`isLagrangian_of_isSupersoluble`): every finite supersoluble skew left brace
   is Lagrangian, proved by induction on `|B|` using Lemma 3.1 and Theorem A (`mainTheorem`).
5. **Domain-authentic non-vacuity witness** (`s3C2Brace_supersoluble_lagrangian_witness`): the
   nontrivial, non-trivial-skew-brace, non-abelian order-$12$ skew left brace `S3C2Brace` is
   supersoluble (with series `⊥ ≤ A_3 × {0} ≤ S_3 × {0} ≤ ⊤` of prime factor orders `3, 2, 2`),
   has minimal non-zero ideal `alternatingIdeal` of prime order `3`, and is Lagrangian.

## Axioms

Uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the allowlisted
`PaperLib` pillar `Group.isSolvable_of_odd_natCard` (Feit–Thompson odd-order solvability, via
`MainTheorem`).
-/

public section

namespace Papers.arxiv_2606_29295

open PaperLib

/-! ### 1. Supersoluble Skew Left Braces and Quotients -/

section SupersolubleDef

variable (B : Type*) [SkewLeftBrace B]

/-- A skew left brace `B` is **supersoluble** (`IsSupersoluble B`) if it admits a finite chain of
ideals `⊥ = B_0 ≤ B_1 ≤ ⋯ ≤ B_n = ⊤` such that every factor `B_i / B_{i-1}` has prime order. -/
@[expose]
def IsSupersoluble : Prop :=
  ∃ (n : ℕ) (s : Fin (n + 1) → SkewLeftBrace.Ideal B),
    s 0 = ⊥ ∧
    s (Fin.last n) = ⊤ ∧
    (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
    (∀ i : Fin n,
      (Nat.card (↥(s i.succ) ⧸
        ((s i.castSucc).comap (s i.succ).subtype).toAddSubgroup)).Prime)

/-- Definitional equality for `IsSupersoluble`. -/
theorem isSupersoluble_def :
    IsSupersoluble B =
      (∃ (n : ℕ) (s : Fin (n + 1) → SkewLeftBrace.Ideal B),
        s 0 = ⊥ ∧
        s (Fin.last n) = ⊤ ∧
        (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
        (∀ i : Fin n,
          (Nat.card (↥(s i.succ) ⧸
            ((s i.castSucc).comap (s i.succ).subtype).toAddSubgroup)).Prime)) :=
  rfl

/-- Logical characterization of `IsSupersoluble`. -/
@[simp, grind =]
theorem isSupersoluble_iff :
    IsSupersoluble B ↔
      ∃ (n : ℕ) (s : Fin (n + 1) → SkewLeftBrace.Ideal B),
        s 0 = ⊥ ∧
        s (Fin.last n) = ⊤ ∧
        (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
        (∀ i : Fin n,
          (Nat.card (↥(s i.succ) ⧸
            ((s i.castSucc).comap (s i.succ).subtype).toAddSubgroup)).Prime) :=
  Iff.rfl

end SupersolubleDef

section IdealCardinalityHelpers

private lemma natCard_bot_subbrace {B : Type*} [SkewLeftBrace B] :
    Nat.card (⊥ : SkewLeftBrace.Subbrace B) = 1 := by
  let e : (⊥ : SkewLeftBrace.Subbrace B) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨0, SkewLeftBrace.Subbrace.mem_bot.mpr rfl⟩,
      fun x ↦ Subtype.ext (SkewLeftBrace.Subbrace.mem_bot.mp x.2).symm, fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_unique

private lemma natCard_bot_ideal {B : Type*} [SkewLeftBrace B] :
    Nat.card (⊥ : SkewLeftBrace.Ideal B) = 1 :=
  natCard_bot_subbrace

private lemma natCard_top_ideal {B : Type*} [SkewLeftBrace B] :
    Nat.card (⊤ : SkewLeftBrace.Ideal B) = Nat.card B := by
  let e : (⊤ : SkewLeftBrace.Ideal B) ≃ B :=
    ⟨fun x ↦ x.1, fun b ↦ ⟨b, SkewLeftBrace.Ideal.mem_top b⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Nat.card_congr e

private lemma prime_quotient_congr {B : Type*} [SkewLeftBrace B]
    {J₁ J₂ K₁ K₂ : SkewLeftBrace.Ideal B} (hJ : J₁ = J₂) (hK : K₁ = K₂)
    (h : (Nat.card (↥K₁ ⧸ (J₁.comap K₁.subtype).toAddSubgroup)).Prime) :
    (Nat.card (↥K₂ ⧸ (J₂.comap K₂.subtype).toAddSubgroup)).Prime := by
  subst hJ
  subst hK
  exact h

private lemma natCard_ne_one_of_ne_bot_ideal {B : Type*} [SkewLeftBrace B]
    {I : SkewLeftBrace.Ideal B} (hI : I ≠ ⊥) : Nat.card I ≠ 1 := by
  intro h1
  apply hI
  ext x
  rw [SkewLeftBrace.Ideal.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ I.zero_mem'⟩
  have hsub : Subsingleton I := (Nat.card_eq_one_iff_unique.mp h1).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : I) ⟨0, I.zero_mem'⟩)

private lemma natCard_ideal_mul_quotient {B : Type*} [SkewLeftBrace B]
    {J K : SkewLeftBrace.Ideal B} (hJK : J ≤ K) :
    Nat.card J * Nat.card (↥K ⧸ (J.comap K.subtype).toAddSubgroup) = Nat.card K := by
  rw [SkewLeftBrace.Ideal.natCard_quotient]
  have hmul := (J.comap K.subtype).toSubgroup.card_mul_index
  have heq : Nat.card (J.comap K.subtype).toSubgroup = Nat.card J := by
    let e : (J.comap K.subtype).toSubgroup ≃ J :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hJK y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  rwa [heq] at hmul

private lemma ideal_eq_of_le_of_natCard_eq {B : Type*} [SkewLeftBrace B] [Finite B]
    {J K : SkewLeftBrace.Ideal B} (hJK : J ≤ K) (hcard : Nat.card J = Nat.card K) : J = K := by
  have hle : J.toSubgroup ≤ K.toSubgroup := hJK
  have heq : J.toSubgroup = K.toSubgroup := Subgroup.eq_of_le_of_card_ge hle hcard.ge
  ext x
  exact SetLike.ext_iff.mp heq x

private lemma natCard_dvd_of_surjective_hom {A C : Type*} [SkewLeftBrace A] [SkewLeftBrace C]
    (f : SkewLeftBraceHom A C) (hf : Function.Surjective f) :
    Nat.card C ∣ Nat.card A := by
  have hmul := f.toMonoidHom.ker.card_mul_index
  have hidx : f.toMonoidHom.ker.index = Nat.card C := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf).toEquiv
  rw [hidx] at hmul
  exact ⟨Nat.card f.toMonoidHom.ker, by rw [mul_comm, hmul]⟩

private lemma natCard_dvd_of_injective_hom {A C : Type*} [SkewLeftBrace A] [SkewLeftBrace C]
    (f : SkewLeftBraceHom A C) (hf : Function.Injective f) :
    Nat.card A ∣ Nat.card C := by
  have heq : Nat.card A = Nat.card f.toMonoidHom.range :=
    Nat.card_congr (Equiv.ofBijective (fun a ↦ (⟨f a, ⟨a, rfl⟩⟩ : f.toMonoidHom.range))
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)
  rw [heq]
  exact Subgroup.card_subgroup_dvd_card f.toMonoidHom.range

private lemma natCard_comap_quotientMk {B : Type*} [SkewLeftBrace B]
    (I : SkewLeftBrace.Ideal B) (S : SkewLeftBrace.Subbrace (B ⧸ I.toAddSubgroup)) :
    Nat.card (S.comap (SkewLeftBrace.Ideal.Quotient.mk I)) = Nat.card I * Nat.card S := by
  let H := S.comap (SkewLeftBrace.Ideal.Quotient.mk I)
  let φ : H.toSubgroup →* S.toSubgroup :=
    { toFun := fun x ↦ ⟨SkewLeftBrace.Ideal.Quotient.mk I x.1, x.2⟩
      map_one' := Subtype.ext (SkewLeftBrace.Ideal.Quotient.mk I).map_one
      map_mul' := fun x y ↦ Subtype.ext ((SkewLeftBrace.Ideal.Quotient.mk I).map_mul x.1 y.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨b, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective I q
    exact ⟨⟨b, hq⟩, rfl⟩
  have hker_card : Nat.card φ.ker = Nat.card I := by
    let e : φ.ker ≃ I :=
      { toFun := fun x ↦
          ⟨x.1.1, (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff I).mp (congrArg Subtype.val x.2)⟩
        invFun := fun y ↦
          ⟨⟨y.1, by
            change SkewLeftBrace.Ideal.Quotient.mk I y.1 ∈ S
            rw [(SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff I).mpr y.2]
            exact S.zero_mem'⟩,
            Subtype.ext ((SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff I).mpr y.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  have hidx : φ.ker.index = Nat.card S := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  have hmul := φ.ker.card_mul_index
  rw [hker_card, hidx] at hmul
  exact hmul.symm

end IdealCardinalityHelpers

section SupersolubleClosure

/-- Every subsingleton (order-$1$) skew left brace is supersoluble. -/
theorem isSupersoluble_of_subsingleton {B : Type*} [SkewLeftBrace B] [Subsingleton B] :
    IsSupersoluble B := by
  refine ⟨0, fun _ ↦ ⊥, rfl, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  ext x
  simp [Subsingleton.elim x 0]

private lemma exists_prime_series_to_ideal {Q : Type*} [SkewLeftBrace Q] :
    ∀ (m : ℕ) (M : SkewLeftBrace.Ideal Q) (t : Fin (m + 1) → SkewLeftBrace.Ideal Q),
      t 0 = ⊥ →
      t (Fin.last m) = M →
      (∀ i : Fin m, t i.castSucc ≤ t i.succ) →
      (∀ i : Fin m,
        t i.castSucc = t i.succ ∨
          (Nat.card (↥(t i.succ) ⧸
            ((t i.castSucc).comap (t i.succ).subtype).toAddSubgroup)).Prime) →
      ∃ (n : ℕ) (s : Fin (n + 1) → SkewLeftBrace.Ideal Q),
        s 0 = ⊥ ∧
        s (Fin.last n) = M ∧
        (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
        (∀ i : Fin n,
          (Nat.card (↥(s i.succ) ⧸
            ((s i.castSucc).comap (s i.succ).subtype).toAddSubgroup)).Prime) := by
  intro m
  induction m with
  | zero =>
    intro M t ht0 htm _ _
    exact ⟨0, t, ht0, htm, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro M t ht0 htm hmono hstep
    let t' : Fin (m + 1) → SkewLeftBrace.Ideal Q := fun k ↦ t k.castSucc
    have ht'0 : t' 0 = ⊥ := ht0
    have ht'mono : ∀ i : Fin m, t' i.castSucc ≤ t' i.succ := fun i ↦ hmono i.castSucc
    have ht'step : ∀ i : Fin m,
        t' i.castSucc = t' i.succ ∨
          (Nat.card (↥(t' i.succ) ⧸
            ((t' i.castSucc).comap (t' i.succ).subtype).toAddSubgroup)).Prime :=
      fun i ↦ hstep i.castSucc
    obtain ⟨n, s, hs0, hsn, hsmono, hsprime⟩ :=
      ih (t (Fin.last m).castSucc) t' ht'0 rfl ht'mono ht'step
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rcases hstep (Fin.last m) with heq | hpr
    · refine ⟨n, s, hs0, ?_, hsmono, hsprime⟩
      rw [hsn, heq, hlast_eq, htm]
    · let s' : Fin (n + 2) → SkewLeftBrace.Ideal Q := Fin.snoc s M
      have hs'0 : s' 0 = ⊥ := by
        rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from Fin.castSucc_zero.symm]
        simpa [s'] using hs0
      have hs'last : s' (Fin.last (n + 1)) = M := by simp [s']
      have hs'cast : ∀ k : Fin (n + 1), s' k.castSucc = s k := fun k ↦ by simp [s']
      refine ⟨n + 1, s', hs'0, hs'last, fun i ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hs'cast (Fin.last n), hsn, Fin.succ_last n, hs'last, ← htm, ← hlast_eq]
          exact hmono (Fin.last m)
        · rw [Fin.succ_castSucc, hs'cast j.castSucc, hs'cast j.succ]
          exact hsmono j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact prime_quotient_congr
            (hsn.symm.trans (hs'cast (Fin.last n)).symm)
            ((congrArg t hlast_eq).trans (htm.trans hs'last.symm))
            hpr
        · exact prime_quotient_congr
            (hs'cast j.castSucc).symm
            (by rw [Fin.succ_castSucc]; exact (hs'cast j.succ).symm)
            (hsprime j)

/-- Every quotient of a finite supersoluble skew left brace by an ideal is supersoluble. -/
theorem IsSupersoluble.quotient {B : Type*} [SkewLeftBrace B] [Finite B]
    (hB : IsSupersoluble B) (I : SkewLeftBrace.Ideal B) :
    IsSupersoluble (B ⧸ I.toAddSubgroup) := by
  obtain ⟨n, s, hs0, hsn, hmono, hprime⟩ := hB
  let π := SkewLeftBrace.Ideal.Quotient.mk I
  have hπ : Function.Surjective π := SkewLeftBrace.Ideal.Quotient.mk_surjective I
  let t : Fin (n + 1) → SkewLeftBrace.Ideal (B ⧸ I.toAddSubgroup) := fun k ↦ (s k).map hπ
  have ht0 : t 0 = ⊥ := by
    ext q
    simp only [t, hs0, SkewLeftBrace.Ideal.mem_map, SkewLeftBrace.Ideal.mem_bot]
    exact ⟨fun ⟨a, ha, hq⟩ ↦ hq ▸ ha ▸ π.map_zero, fun hq ↦ ⟨0, rfl, hq ▸ π.map_zero⟩⟩
  have htn : t (Fin.last n) = ⊤ := by
    ext q
    simp only [t, hsn, SkewLeftBrace.Ideal.mem_map, SkewLeftBrace.Ideal.mem_top, true_and,
      iff_true]
    exact hπ q
  have htmono : ∀ i : Fin n, t i.castSucc ≤ t i.succ := by
    rintro i q ⟨a, ha, rfl⟩
    exact ⟨a, hmono i ha, rfl⟩
  have htstep : ∀ i : Fin n,
      t i.castSucc = t i.succ ∨
        (Nat.card (↥(t i.succ) ⧸
          ((t i.castSucc).comap (t i.succ).subtype).toAddSubgroup)).Prime := by
    intro i
    let J := s i.castSucc
    let K := s i.succ
    let J' := t i.castSucc
    let K' := t i.succ
    let fK : SkewLeftBraceHom K K' :=
      { toFun := fun x ↦ ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
        map_zero' := Subtype.ext π.map_zero
        map_add' := fun x y ↦ Subtype.ext (π.map_add x.1 y.1)
        map_one' := Subtype.ext π.map_one
        map_mul' := fun x y ↦ Subtype.ext (π.map_mul x.1 y.1) }
    let ψ : SkewLeftBraceHom K (↥K' ⧸ (J'.comap K'.subtype).toAddSubgroup) :=
      (SkewLeftBrace.Ideal.Quotient.mk (J'.comap K'.subtype)).comp fK
    have hψ_ker : ∀ x ∈ J.comap K.subtype, ψ x = 0 := by
      intro x hx
      change SkewLeftBrace.Ideal.Quotient.mk (J'.comap K'.subtype) (fK x) = 0
      rw [SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff]
      exact ⟨x.1, hx, rfl⟩
    let φ := SkewLeftBrace.Ideal.Quotient.lift (J.comap K.subtype) ψ hψ_ker
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, a, ha, rfl⟩, rfl⟩ :=
        SkewLeftBrace.Ideal.Quotient.mk_surjective (J'.comap K'.subtype) q
      exact ⟨SkewLeftBrace.Ideal.Quotient.mk (J.comap K.subtype) ⟨a, ha⟩, rfl⟩
    have hdvd : Nat.card (↥K' ⧸ (J'.comap K'.subtype).toAddSubgroup) ∣
        Nat.card (↥K ⧸ (J.comap K.subtype).toAddSubgroup) :=
      natCard_dvd_of_surjective_hom φ hφ_surj
    rcases (Nat.dvd_prime (hprime i)).mp hdvd with h1 | hEq
    · left
      have hmul := natCard_ideal_mul_quotient (htmono i)
      rw [h1, mul_one] at hmul
      exact ideal_eq_of_le_of_natCard_eq (htmono i) hmul
    · right
      rw [hEq]
      exact hprime i
  exact exists_prime_series_to_ideal n ⊤ t ht0 htn htmono htstep

end SupersolubleClosure

/-! ### 2. Lemma 3.1: Minimal Non-Zero Ideals Have Prime Order -/

section Lemma3_1

/-- Lattice characterization of minimal non-zero ideals (`IsAtom`) in `SkewLeftBrace.Ideal B`. -/
theorem isAtom_ideal_iff {B : Type*} [SkewLeftBrace B] (I : SkewLeftBrace.Ideal B) :
    IsAtom I ↔ I ≠ ⊥ ∧ ∀ J : SkewLeftBrace.Ideal B, J ≤ I → J ≠ ⊥ → J = I := by
  rw [IsAtom]
  refine and_congr_right fun _ ↦ ⟨fun h J hJI hJne ↦ ?_, fun h J hJlt ↦ ?_⟩
  · by_contra hne
    exact hJne (h J (lt_of_le_of_ne hJI hne))
  · by_contra hJne
    exact hJlt.ne (h J hJlt.le hJne)

/-- **Lemma 3.1 (`main__12_.tex:460-485`)**: Let `B` be a finite supersoluble skew left brace.
Then every minimal non-zero ideal `I` of `B` (`IsAtom I`) has prime order. -/
theorem prime_natCard_of_isAtom {B : Type*} [SkewLeftBrace B]
    (hB : IsSupersoluble B) {I : SkewLeftBrace.Ideal B} (hI : IsAtom I) :
    (Nat.card I).Prime := by
  obtain ⟨n, s, hs0, hsn, hmono, hprime⟩ := hB
  classical
  have hex : ∃ k : ℕ, ∃ hk : k ≤ n, I ⊓ s ⟨k, Nat.lt_succ_of_le hk⟩ ≠ ⊥ := by
    refine ⟨n, le_rfl, ?_⟩
    change I ⊓ s (Fin.last n) ≠ ⊥
    rw [hsn, inf_top_eq]
    exact hI.1
  set k := Nat.find hex with hk_def
  obtain ⟨hk_le, hk_ne⟩ := Nat.find_spec hex
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    have hfin : (⟨Nat.find hex, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (hk_def.symm.trans h0)
    rw [hfin, hs0, inf_bot_eq] at hk_ne
    exact hk_ne rfl
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  let idx : Fin n := ⟨j, by omega⟩
  have hfin_succ : (⟨Nat.find hex, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)) = idx.succ :=
    Fin.ext (by simp [idx, ← hk_def, hj])
  have hprev : I ⊓ s idx.castSucc = ⊥ := by
    by_contra hne
    have hlt : j < Nat.find hex := by omega
    exact Nat.find_min hex hlt ⟨Nat.le_of_lt idx.2, hne⟩
  have hcurr_ne : I ⊓ s idx.succ ≠ ⊥ := hfin_succ ▸ hk_ne
  let J : SkewLeftBrace.Ideal B := I ⊓ s idx.succ
  let K : SkewLeftBrace.Ideal B := s idx.succ
  let L : SkewLeftBrace.Ideal B := s idx.castSucc
  let φ : SkewLeftBraceHom J (↥K ⧸ (L.comap K.subtype).toAddSubgroup) :=
    { toFun := fun x ↦ SkewLeftBrace.Ideal.Quotient.mk (L.comap K.subtype) ⟨x.1, x.2.2⟩
      map_zero' := (SkewLeftBrace.Ideal.Quotient.mk (L.comap K.subtype)).map_zero
      map_add' := fun x y ↦ (SkewLeftBrace.Ideal.Quotient.mk (L.comap K.subtype)).map_add
        ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
      map_one' := (SkewLeftBrace.Ideal.Quotient.mk (L.comap K.subtype)).map_one
      map_mul' := fun x y ↦ (SkewLeftBrace.Ideal.Quotient.mk (L.comap K.subtype)).map_mul
        ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ }
  have hφ_inj : Function.Injective φ := by
    rw [← SkewLeftBraceHom.ker_eq_bot_iff]
    ext x
    rw [SkewLeftBraceHom.mem_ker, SkewLeftBrace.Ideal.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ φ.map_zero⟩
    have hxL : x.1 ∈ L := (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (L.comap K.subtype)).mp hx
    have hxIL : x.1 ∈ I ⊓ L := ⟨x.2.1, hxL⟩
    rw [hprev, SkewLeftBrace.Ideal.mem_bot] at hxIL
    exact Subtype.ext hxIL
  have hdvd : Nat.card J ∣ Nat.card (↥K ⧸ (L.comap K.subtype).toAddSubgroup) :=
    natCard_dvd_of_injective_hom φ hφ_inj
  have hJ_card_ne1 : Nat.card J ≠ 1 := natCard_ne_one_of_ne_bot_ideal hcurr_ne
  have hJ_card_eq : Nat.card J = Nat.card (↥K ⧸ (L.comap K.subtype).toAddSubgroup) :=
    ((Nat.dvd_prime (hprime idx)).mp hdvd).resolve_left hJ_card_ne1
  have hJ_eq_I : J = I := ((isAtom_ideal_iff I).mp hI).2 J inf_le_left hcurr_ne
  rw [← hJ_eq_I, hJ_card_eq]
  exact hprime idx

end Lemma3_1

/-! ### 3. Definition 3.2 and Corollary 3.3: Finite Supersoluble Skew Braces Are Lagrangian -/

section Lagrangian

variable (B : Type*) [SkewLeftBrace B]

/-- **Definition 3.2 (`main__12_.tex:489-493`)**: A skew left brace `B` is **Lagrangian**
(`IsLagrangian B`) if for every divisor `d` of `|B|`, there exists a subbrace `H` of `B` of order
`d`. -/
@[expose]
def IsLagrangian : Prop :=
  ∀ d : ℕ, d ∣ Nat.card B → ∃ H : SkewLeftBrace.Subbrace B, Nat.card H = d

/-- Definitional equality for `IsLagrangian`. -/
theorem isLagrangian_def :
    IsLagrangian B =
      (∀ d : ℕ, d ∣ Nat.card B → ∃ H : SkewLeftBrace.Subbrace B, Nat.card H = d) :=
  rfl

/-- Logical characterization of `IsLagrangian`. -/
@[simp, grind =]
theorem isLagrangian_iff :
    IsLagrangian B ↔
      ∀ d : ℕ, d ∣ Nat.card B → ∃ H : SkewLeftBrace.Subbrace B, Nat.card H = d :=
  Iff.rfl

end Lagrangian

section Corollary3_3

private lemma exists_isAtom_ideal {B : Type*} [SkewLeftBrace B] [Finite B]
    (hcard : 1 < Nat.card B) : ∃ I : SkewLeftBrace.Ideal B, IsAtom I := by
  have hne : (⊤ : SkewLeftBrace.Ideal B) ≠ ⊥ := by
    intro h
    have h1 : Nat.card (⊤ : SkewLeftBrace.Ideal B) = 1 := h ▸ natCard_bot_ideal
    rw [natCard_top_ideal] at h1
    omega
  have hfin : Finite (SkewLeftBrace.Ideal B) :=
    Finite.of_injective (fun I : SkewLeftBrace.Ideal B ↦ (I : Set B)) SetLike.coe_injective
  have hS_fin : ({I : SkewLeftBrace.Ideal B | I ≠ ⊥}).Finite := Set.toFinite _
  obtain ⟨I, hI_min⟩ := hS_fin.exists_minimal ⟨⊤, hne⟩
  refine ⟨I, (isAtom_ideal_iff I).mpr ⟨hI_min.prop, fun J hJI hJne ↦ ?_⟩⟩
  exact le_antisymm hJI (hI_min.le_of_le hJne hJI)

/-- **Corollary 3.3 (`main__12_.tex:497-534`)**: Every finite supersoluble skew left brace is
Lagrangian. -/
theorem isLagrangian_of_isSupersoluble.{u} {B : Type u} [SkewLeftBrace B] [Finite B]
    (hB : IsSupersoluble B) : IsLagrangian B := by
  suffices ∀ n : ℕ, ∀ (A : Type u) [SkewLeftBrace A] [Finite A],
      Nat.card A = n → IsSupersoluble A → IsLagrangian A from
    this (Nat.card B) B rfl hB
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A _ _ hcardA hA d hd
    have hposA : 0 < Nat.card A := Nat.card_pos
    by_cases h1 : Nat.card A = 1
    · have hd1 : d = 1 := Nat.eq_one_of_dvd_one (h1 ▸ hd)
      refine ⟨⊥, ?_⟩
      rw [hd1]
      exact natCard_bot_ideal (B := A)
    · have hgt1 : 1 < Nat.card A := by omega
      obtain ⟨I, hI_atom⟩ := exists_isAtom_ideal hgt1
      have hp : (Nat.card I).Prime := prime_natCard_of_isAtom hA hI_atom
      let p : ℕ := Nat.card I
      have hQ_supersol : IsSupersoluble (A ⧸ I.toAddSubgroup) := hA.quotient I
      have hmulA : p * Nat.card (A ⧸ I.toAddSubgroup) = Nat.card A := by
        change Nat.card I * Nat.card (A ⧸ I.toAddSubgroup) = Nat.card A
        rw [SkewLeftBrace.Ideal.natCard_quotient]
        exact I.toSubgroup.card_mul_index
      have hposQ : 0 < Nat.card (A ⧸ I.toAddSubgroup) := Nat.card_pos
      have hltQ : Nat.card (A ⧸ I.toAddSubgroup) < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hlt : Nat.card (A ⧸ I.toAddSubgroup) < p * Nat.card (A ⧸ I.toAddSubgroup) :=
          lt_mul_of_one_lt_left hposQ (by omega)
        omega
      have hQ_lag : IsLagrangian (A ⧸ I.toAddSubgroup) :=
        ih (Nat.card (A ⧸ I.toAddSubgroup)) hltQ (A ⧸ I.toAddSubgroup) rfl hQ_supersol
      by_cases hpd : p ∣ d
      · obtain ⟨q, rfl⟩ := hpd
        have hqdvd : q ∣ Nat.card (A ⧸ I.toAddSubgroup) := by
          rw [← hmulA] at hd
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        obtain ⟨Hbar, hHbar⟩ := hQ_lag q hqdvd
        refine ⟨Hbar.comap (SkewLeftBrace.Ideal.Quotient.mk I), ?_⟩
        rw [natCard_comap_quotientMk, hHbar]
      · have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
        have hddvd : d ∣ Nat.card (A ⧸ I.toAddSubgroup) := by
          rw [← hmulA] at hd
          exact hcop.symm.dvd_of_dvd_mul_left hd
        obtain ⟨Kbar, hKbar⟩ := hQ_lag d hddvd
        let K : SkewLeftBrace.Subbrace A := Kbar.comap (SkewLeftBrace.Ideal.Quotient.mk I)
        have hK_card : Nat.card K = p * d := by
          rw [natCard_comap_quotientMk, hKbar]
        have hIK : I.toSubbrace ≤ K := fun x hx ↦ by
          change SkewLeftBrace.Ideal.Quotient.mk I x ∈ Kbar
          rw [(SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff I).mpr hx]
          exact Kbar.zero_mem'
        let I_K : SkewLeftBrace.Ideal K := I.comap K.subtype
        have hIK_card : Nat.card I_K = p := by
          let e : I_K ≃ I :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, hIK y.2⟩, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Nat.card_congr e
        have hKI_quot_card : Nat.card (↥K ⧸ I_K.toAddSubgroup) = d := by
          have hmulK : Nat.card I_K * Nat.card (↥K ⧸ I_K.toAddSubgroup) = Nat.card K := by
            rw [SkewLeftBrace.Ideal.natCard_quotient]
            exact I_K.toSubgroup.card_mul_index
          rw [hIK_card, hK_card] at hmulK
          exact mul_left_cancel₀ hp.ne_zero hmulK
        have hcop_K : (Nat.card I_K).Coprime (Nat.card (↥K ⧸ I_K.toAddSubgroup)) := by
          rw [hIK_card, hKI_quot_card]
          exact hcop
        obtain ⟨L, hL_comp⟩ := mainTheorem I_K hcop_K
        have hL_card : Nat.card L = d := by
          have hmul_comp := ((idealIsComplement_iff_isComplement' I_K L).mp hL_comp).2.card_mul_card
          have hI' : Nat.card I_K.toSubgroup = p := hIK_card
          have hL' : Nat.card L.toSubgroup = Nat.card L := rfl
          rw [hI', hL', hK_card] at hmul_comp
          exact mul_left_cancel₀ hp.ne_zero hmul_comp
        refine ⟨L.map K.subtype, ?_⟩
        have hbij : Function.Bijective (fun x : L ↦
            (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : L.map K.subtype)) :=
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : L.map K.subtype → A) h)),
            fun ⟨_, z, hzL, hz⟩ ↦ ⟨⟨z, hzL⟩, Subtype.ext hz⟩⟩
        rw [← Nat.card_congr (Equiv.ofBijective _ hbij), hL_card]

end Corollary3_3

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- The order-$6$ ideal `S_3 × {0}` inside the non-trivial, non-abelian order-$12$ skew left brace
`S3C2Brace`. -/
def s3Ideal : SkewLeftBrace.Ideal S3C2Brace where
  carrier := {x : S3C2Brace | x.i = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    have hx' : x.i = 0 := hx
    have hy' : y.i = 0 := hy
    change x.i + y.i = 0
    rw [hx', hy', add_zero]
  neg_mem' {x} hx := by
    have hx' : x.i = 0 := hx
    change -x.i = 0
    rw [hx', neg_zero]
  mul_mem' {x y} hx hy := by
    have hx' : x.i = 0 := hx
    have hy' : y.i = 0 := hy
    change x.i + y.i = 0
    rw [hx', hy', add_zero]
  inv_mem' {x} hx := by
    have hx' : x.i = 0 := hx
    change -x.i = 0
    rw [hx', neg_zero]
  add_normal' {n} hn g := by
    have hn' : n.i = 0 := hn
    change g.i + n.i + -g.i = 0
    rw [hn', add_zero, add_neg_cancel]
  lambda_mem' a {x} hx := by
    have hx' : x.i = 0 := hx
    rw [lambdaFun_eq_thetaAut]
    split_ifs
    · exact hx'
    · rw [thetaAut_apply]
      exact hx'
  star_right_mem' {u} hu a := by
    have hu' : u.i = 0 := hu
    rw [SkewLeftBrace.star_eq_lambdaFun_sub, lambdaFun_eq_thetaAut,
      ite_eq_left_iff.mpr fun hne ↦ absurd hu' hne, sub_self]
    rfl

/-- Cardinality of `s3Ideal` is `6`. -/
theorem natCard_s3Ideal : Nat.card s3Ideal = 6 := by
  let e : s3Ideal ≃ Equiv.Perm (Fin 3) :=
    { toFun := fun x ↦ x.1.g
      invFun := fun g ↦ ⟨⟨g, 0⟩, rfl⟩
      left_inv := fun x ↦ Subtype.ext (S3C2Brace.ext rfl x.2.symm)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- `S3C2Brace` is supersoluble via the ideal series `⊥ ≤ A_3 × {0} ≤ S_3 × {0} ≤ ⊤` with prime
factor orders `3`, `2`, `2`. -/
theorem isSupersoluble_s3C2Brace : IsSupersoluble S3C2Brace := by
  let s : Fin 4 → SkewLeftBrace.Ideal S3C2Brace :=
    ![⊥, alternatingIdeal, s3Ideal, ⊤]
  have hle01 : s 0 ≤ s 1 := bot_le
  have hle12 : s 1 ≤ s 2 := fun x hx ↦ ((mem_alternatingIdeal_iff x).mp hx).2
  have hle23 : s 2 ≤ s 3 := le_top
  refine ⟨3, s, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact hle01
    · exact hle12
    · exact hle23
  · fin_cases i
    · have hmul := natCard_ideal_mul_quotient hle01
      change Nat.card (⊥ : SkewLeftBrace.Ideal S3C2Brace) *
          Nat.card (↥alternatingIdeal ⧸
            ((⊥ : SkewLeftBrace.Ideal S3C2Brace).comap alternatingIdeal.subtype).toAddSubgroup) =
          Nat.card alternatingIdeal at hmul
      rw [natCard_bot_ideal, one_mul, natCard_alternatingIdeal] at hmul
      change (Nat.card (↥alternatingIdeal ⧸
        ((⊥ : SkewLeftBrace.Ideal S3C2Brace).comap alternatingIdeal.subtype).toAddSubgroup)).Prime
      rw [hmul]
      exact Nat.prime_three
    · have hmul := natCard_ideal_mul_quotient hle12
      change Nat.card alternatingIdeal *
          Nat.card (↥s3Ideal ⧸
            (alternatingIdeal.comap s3Ideal.subtype).toAddSubgroup) =
          Nat.card s3Ideal at hmul
      rw [natCard_alternatingIdeal, natCard_s3Ideal] at hmul
      have h2 : Nat.card (↥s3Ideal ⧸
          (alternatingIdeal.comap s3Ideal.subtype).toAddSubgroup) = 2 := by omega
      change (Nat.card (↥s3Ideal ⧸
        (alternatingIdeal.comap s3Ideal.subtype).toAddSubgroup)).Prime
      rw [h2]
      exact Nat.prime_two
    · have hmul := natCard_ideal_mul_quotient hle23
      change Nat.card s3Ideal *
          Nat.card (↥(⊤ : SkewLeftBrace.Ideal S3C2Brace) ⧸
            (s3Ideal.comap (⊤ : SkewLeftBrace.Ideal S3C2Brace).subtype).toAddSubgroup) =
          Nat.card (⊤ : SkewLeftBrace.Ideal S3C2Brace) at hmul
      rw [natCard_s3Ideal, natCard_top_ideal, natCard_s3C2Brace] at hmul
      have h2 : Nat.card (↥(⊤ : SkewLeftBrace.Ideal S3C2Brace) ⧸
          (s3Ideal.comap (⊤ : SkewLeftBrace.Ideal S3C2Brace).subtype).toAddSubgroup) = 2 := by
        omega
      change (Nat.card (↥(⊤ : SkewLeftBrace.Ideal S3C2Brace) ⧸
        (s3Ideal.comap (⊤ : SkewLeftBrace.Ideal S3C2Brace).subtype).toAddSubgroup)).Prime
      rw [h2]
      exact Nat.prime_two

/-- `alternatingIdeal` is a minimal non-zero ideal (`IsAtom`) of `S3C2Brace`. -/
theorem isAtom_alternatingIdeal : IsAtom alternatingIdeal := by
  rw [isAtom_ideal_iff]
  refine ⟨?_, fun J hJI hJne ↦ ?_⟩
  · intro hbot
    have h1 := natCard_alternatingIdeal
    rw [hbot, natCard_bot_ideal] at h1
    omega
  · have hdvd : Nat.card J ∣ Nat.card alternatingIdeal := by
      have hmul := natCard_ideal_mul_quotient hJI
      exact ⟨_, hmul.symm⟩
    rw [natCard_alternatingIdeal] at hdvd
    have hcardJ : Nat.card J = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
        (natCard_ne_one_of_ne_bot_ideal hJne)
    exact ideal_eq_of_le_of_natCard_eq hJI (hcardJ.trans natCard_alternatingIdeal.symm)

/-- Domain-authentic non-vacuity witness for Section 3 (Lemma 3.1 and Corollary 3.3):
`S3C2Brace` is a nontrivial, non-trivial-skew-brace finite skew left brace of order `12` that is
supersoluble, possesses minimal non-zero ideal `alternatingIdeal` of prime order `3`, and is
Lagrangian. -/
theorem s3C2Brace_supersoluble_lagrangian_witness :
    Nontrivial S3C2Brace ∧
      ¬ SkewLeftBrace.IsTrivial S3C2Brace ∧
      IsSupersoluble S3C2Brace ∧
      IsAtom alternatingIdeal ∧
      (Nat.card alternatingIdeal).Prime ∧
      IsLagrangian S3C2Brace :=
  ⟨inferInstance,
    s3C2Brace_alternatingIdeal_witness.2.1,
    isSupersoluble_s3C2Brace,
    isAtom_alternatingIdeal,
    prime_natCard_of_isAtom isSupersoluble_s3C2Brace isAtom_alternatingIdeal,
    isLagrangian_of_isSupersoluble isSupersoluble_s3C2Brace⟩

end Witness

end Papers.arxiv_2606_29295
