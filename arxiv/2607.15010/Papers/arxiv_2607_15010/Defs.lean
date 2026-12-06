module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zeng, Hangyang Meng, "Hall complement
   numbers", arXiv:2607.15010 (v1), https://arxiv.org/abs/2607.15010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Hall.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Hall Divisors, Hall Numbers, and Hall Complement Numbers

Core definitions and elementary arithmetic/group-theoretic properties for
`Papers.arxiv_2607_15010` (*Hall complement numbers*, Yu Zeng and Hangyang Meng,
`arXiv:2607.15010v1`):

- **Hall divisor (`IsHallDivisor`)**: a positive divisor $m$ of a positive integer $n$ such that
  $\gcd(m, n / m) = 1$.
- **Hall number (`IsHallNumber`)**: a positive integer $m$ such that every finite group $G$ for
  which $m$ is a Hall divisor of $|G|$ possesses a Hall subgroup of order $m$.
- **Hall complement number (`IsHallComplementNumber`)**: a positive integer $m$ such that every
  finite group $G$ for which $m$ is a Hall divisor of $|G|$ admits a Hall subgroup of order
  $|G| / m$.

## Main declarations

- `Papers.arxiv_2607_15010.IsHallDivisor`, `isHallDivisor_def`, `isHallDivisor_iff`
- `Papers.arxiv_2607_15010.IsHallNumber`, `isHallNumber_def`, `isHallNumber_iff_forall`
- `Papers.arxiv_2607_15010.IsHallComplementNumber`, `isHallComplementNumber_def`,
  `isHallComplementNumber_iff_forall`, `isHallComplementNumber_iff_forall_universe`,
  `IsHallComplementNumber.exists_isHallSubgroup`, `isHallComplementNumber_one`

## Source correspondence

- `Hall_complement_number.tex` (`arXiv:2607.15010v1`):
  - Section 1 (Introduction): definitions of Hall divisor, Hall number, and Hall complement
    number; base case $m = 1$ in the proof of Theorem A.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_15010

/-! ### 1. Hall divisors -/

/-- A positive integer $m$ is a *Hall divisor* of a positive integer $n$ (`IsHallDivisor m n`)
if $m \mid n$ and $\gcd(m, n / m) = 1$. -/
@[expose] def IsHallDivisor (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ m ∣ n ∧ Nat.Coprime m (n / m)

/-- Definitional expansion of `IsHallDivisor`. -/
theorem isHallDivisor_def (m n : ℕ) :
    IsHallDivisor m n = (0 < m ∧ 0 < n ∧ m ∣ n ∧ Nat.Coprime m (n / m)) :=
  rfl

/-- Logical characterization of `IsHallDivisor`. -/
@[simp, grind =]
theorem isHallDivisor_iff {m n : ℕ} :
    IsHallDivisor m n ↔ 0 < m ∧ 0 < n ∧ m ∣ n ∧ Nat.Coprime m (n / m) :=
  Iff.rfl

/-- If $m$ is a Hall divisor of $n$, then $0 < m$. -/
theorem IsHallDivisor.pos_left {m n : ℕ} (h : IsHallDivisor m n) : 0 < m := h.1

/-- If $m$ is a Hall divisor of $n$, then $0 < n$. -/
theorem IsHallDivisor.pos_right {m n : ℕ} (h : IsHallDivisor m n) : 0 < n := h.2.1

/-- If $m$ is a Hall divisor of $n$, then $m \mid n$. -/
theorem IsHallDivisor.dvd {m n : ℕ} (h : IsHallDivisor m n) : m ∣ n := h.2.2.1

/-- If $m$ is a Hall divisor of $n$, then $\gcd(m, n / m) = 1$. -/
theorem IsHallDivisor.coprime_div {m n : ℕ} (h : IsHallDivisor m n) : Nat.Coprime m (n / m) :=
  h.2.2.2

/-- If $m$ is a Hall divisor of $n$, then $m \le n$. -/
theorem IsHallDivisor.le {m n : ℕ} (h : IsHallDivisor m n) : m ≤ n :=
  Nat.le_of_dvd h.pos_right h.dvd

/-- For any positive integer $n$, $1$ is a Hall divisor of $n$. -/
theorem isHallDivisor_one_left {n : ℕ} (hn : 0 < n) : IsHallDivisor 1 n :=
  ⟨one_pos, hn, one_dvd n, Nat.coprime_one_left _⟩

/-- Every positive integer $n$ is a Hall divisor of itself. -/
theorem isHallDivisor_self {n : ℕ} (hn : 0 < n) : IsHallDivisor n n :=
  ⟨hn, hn, dvd_refl n, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩

/-- If $m$ is a Hall divisor of $a$ and $\gcd(m, b) = 1$ with $0 < b$, then $m$ is a Hall divisor
of $a \cdot b$. -/
theorem IsHallDivisor.mul_right {m a b : ℕ} (ha : IsHallDivisor m a) (hb : 0 < b)
    (hcop : Nat.Coprime m b) : IsHallDivisor m (a * b) := by
  refine ⟨ha.pos_left, Nat.mul_pos ha.pos_right hb, dvd_mul_of_dvd_left ha.dvd b, ?_⟩
  rw [Nat.mul_div_right_comm ha.dvd b]
  exact ha.coprime_div.mul_right hcop

/-- If $m$ is a Hall divisor of $n$ and $k \mid (n / m)$, then $\gcd(m, k) = 1$. -/
theorem IsHallDivisor.coprime_of_dvd_div {m n k : ℕ} (h : IsHallDivisor m n) (hk : k ∣ n / m) :
    Nat.Coprime m k :=
  h.coprime_div.coprime_dvd_right hk

/-! ### 2. Hall numbers and Hall complement numbers -/

/-- A positive integer $m$ is a *Hall number* (`IsHallNumber m`) if every finite group $G$ for
which $m$ is a Hall divisor of $|G|$ possesses a Hall subgroup of order $m$. -/
@[expose] def IsHallNumber (m : ℕ) : Prop :=
  0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
    IsHallDivisor m (Nat.card G) →
    ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = m

/-- Definitional expansion of `IsHallNumber`. -/
theorem isHallNumber_def (m : ℕ) :
    IsHallNumber m =
      (0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
        IsHallDivisor m (Nat.card G) →
        ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = m) :=
  rfl

/-- Logical characterization of `IsHallNumber`. -/
theorem isHallNumber_iff_forall {m : ℕ} :
    IsHallNumber m ↔
      0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
        IsHallDivisor m (Nat.card G) →
        ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = m :=
  Iff.rfl

/-- A positive integer $m$ is a *Hall complement number* (`IsHallComplementNumber m`) if every
finite group $G$ for which $m$ is a Hall divisor of $|G|$ admits a Hall subgroup of order
$|G| / m$. -/
@[expose] def IsHallComplementNumber (m : ℕ) : Prop :=
  0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
    IsHallDivisor m (Nat.card G) →
    ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m

/-- Definitional expansion of `IsHallComplementNumber`. -/
theorem isHallComplementNumber_def (m : ℕ) :
    IsHallComplementNumber m =
      (0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
        IsHallDivisor m (Nat.card G) →
        ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m) :=
  rfl

/-- Logical characterization of `IsHallComplementNumber`. -/
theorem isHallComplementNumber_iff_forall {m : ℕ} :
    IsHallComplementNumber m ↔
      0 < m ∧ ∀ (G : Type) [Group G] [Finite G],
        IsHallDivisor m (Nat.card G) →
        ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m :=
  Iff.rfl

/-- If $m$ is a Hall divisor of $|G|$ for a finite group $G$ and $H \le G$ has order
$|G| / m$, then $H$ is automatically a Hall subgroup of $G$. -/
theorem isHallSubgroup_of_isHallDivisor_of_card_eq {G : Type*} [Group G] [Finite G]
    {m : ℕ} (hm : IsHallDivisor m (Nat.card G)) {H : Subgroup G}
    (hcard : Nat.card H = Nat.card G / m) : H.IsHallSubgroup := by
  rw [Subgroup.isHallSubgroup_iff_of_finite]
  have hmul : Nat.card H * H.index = Nat.card G := H.card_mul_index
  have hdiv_pos : 0 < Nat.card G / m := Nat.div_pos hm.le hm.pos_left
  have hmul' : Nat.card G = (Nat.card G / m) * H.index := by
    rw [← hcard, hmul]
  have hmul'' : (Nat.card G / m) * H.index = (Nat.card G / m) * m :=
    hmul'.symm.trans (Nat.div_mul_cancel hm.dvd).symm
  have hidx : H.index = m := Nat.eq_of_mul_eq_mul_left hdiv_pos hmul''
  rw [hcard, hidx]
  exact hm.coprime_div.symm

/-- Transport of a Hall subgroup of order $|G| / m$ along a group isomorphism `e : G ≃* G'`. -/
theorem exists_isHallSubgroup_card_div_of_mulEquiv {G G' : Type*} [Group G]
    [Group G'] [Finite G'] (e : G ≃* G') {m : ℕ}
    (h : ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m) :
    ∃ H' : Subgroup G', H'.IsHallSubgroup ∧ Nat.card H' = Nat.card G' / m := by
  have : Finite G := Finite.of_equiv G' e.symm.toEquiv
  obtain ⟨H, hH, hcard⟩ := h
  let H' : Subgroup G' := H.map e.toMonoidHom
  have heH : H ≃ H' :=
    (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toEquiv
  have hcardH' : Nat.card H' = Nat.card H := (Nat.card_congr heH).symm
  have hcardG' : Nat.card G' = Nat.card G := (Nat.card_congr e.toEquiv).symm
  have hidxH' : H'.index = H.index := H.index_map_equiv e
  have hHall' : H'.IsHallSubgroup := by
    rw [Subgroup.isHallSubgroup_iff_of_finite, hcardH', hidxH']
    exact hH.2.2
  exact ⟨H', hHall', by rw [hcardH', hcardG', hcard]⟩

universe u

/-- Universe invariance of `IsHallComplementNumber`: quantifying over finite groups in `Type` is
equivalent to quantifying over finite groups in any universe `Type u`. -/
theorem isHallComplementNumber_iff_forall_universe {m : ℕ} :
    IsHallComplementNumber m ↔
      0 < m ∧ ∀ (G : Type u) [Group G] [Finite G],
        IsHallDivisor m (Nat.card G) →
        ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m := by
  constructor
  · rintro ⟨hm_pos, hfor⟩
    refine ⟨hm_pos, fun G _ _ hdiv ↦ ?_⟩
    classical
    let _ : Fintype G := Fintype.ofFinite G
    let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
      eG.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
    have hinj : Function.Injective φ := by
      intro x y hxy
      have hperm : MulAction.toPermHom G G x = MulAction.toPermHom G G y :=
        eG.permCongrHom.injective hxy
      simpa using DFunLike.congr_fun hperm 1
    let e : G ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    have hdiv' : IsHallDivisor m (Nat.card φ.range) := by
      rwa [← Nat.card_congr e.toEquiv]
    exact exists_isHallSubgroup_card_div_of_mulEquiv e.symm (hfor φ.range hdiv')
  · rintro ⟨hm_pos, hfor⟩
    exact ⟨hm_pos, fun G _ _ hdiv ↦ hfor (ULift G) (by simpa using hdiv) |>
      exists_isHallSubgroup_card_div_of_mulEquiv MulEquiv.ulift⟩

/-- Eliminator for `IsHallComplementNumber` into any universe `Type u`. -/
theorem IsHallComplementNumber.exists_isHallSubgroup {m : ℕ} (hm : IsHallComplementNumber m)
    (G : Type u) [Group G] [Finite G] (hdiv : IsHallDivisor m (Nat.card G)) :
    ∃ H : Subgroup G, H.IsHallSubgroup ∧ Nat.card H = Nat.card G / m :=
  (isHallComplementNumber_iff_forall_universe.{u}.mp hm).2 G hdiv

/-- $m = 1$ is a Hall complement number: every finite group $G$ admits $G$ itself (`⊤`) as a
Hall subgroup of order $|G| / 1 = |G|$. -/
theorem isHallComplementNumber_one : IsHallComplementNumber 1 := by
  refine ⟨one_pos, fun G _ _ _ ↦ ⟨⊤, ?_, ?_⟩⟩
  · rw [Subgroup.isHallSubgroup_iff_of_finite, Subgroup.index_top]
    exact Nat.coprime_one_right _
  · rw [Nat.div_one, Subgroup.card_top]

end Papers.arxiv_2607_15010
