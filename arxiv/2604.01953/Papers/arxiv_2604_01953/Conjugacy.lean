module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ClassSize

/-!
# Conjugacy Classes of $\mathrm{GL}_2(q)$ in the Normal Forms $c_1, c_2, c_3, c_4$

Complete classification, within-family conjugacy criteria, pairwise disjointness, class sizes,
and class counts for the four conjugacy normal-form families $c_1(x)$, $c_2(x)$, $c_3(x, y)$, and
$c_4(z)$ of $\mathrm{GL}_2(\mathbb{F}_q)$ over a finite field of odd cardinality.

## Main declarations

- **Symmetries and within-family conjugacy criteria**: `Papers.«arxiv-2604.01953».isConj_c3_swap`,
  `Papers.«arxiv-2604.01953».isConj_c4_pow_card`, `Papers.«arxiv-2604.01953».isConj_c1_iff`,
  `Papers.«arxiv-2604.01953».isConj_c2_iff`, `Papers.«arxiv-2604.01953».isConj_c3_iff`,
  `Papers.«arxiv-2604.01953».isConj_c4_iff`.
- **Pairwise disjointness of the four families**: `Papers.«arxiv-2604.01953».not_isConj_c1_c2`,
  `Papers.«arxiv-2604.01953».not_isConj_c1_c3`, `Papers.«arxiv-2604.01953».not_isConj_c1_c4`,
  `Papers.«arxiv-2604.01953».not_isConj_c2_c3`, `Papers.«arxiv-2604.01953».not_isConj_c2_c4`,
  `Papers.«arxiv-2604.01953».not_isConj_c3_c4`.
- **Individual conjugacy class sizes (`1`, `q^2 - 1`, `q^2 + q`, `q^2 - q`)**:
  `Papers.«arxiv-2604.01953».ncard_carrier_mk_c1`,
  `Papers.«arxiv-2604.01953».ncard_carrier_mk_c2`,
  `Papers.«arxiv-2604.01953».ncard_carrier_mk_c3`,
  `Papers.«arxiv-2604.01953».ncard_carrier_mk_c4`.
- **Numbers of conjugacy classes in each family (`q - 1`, `q - 1`, `(q - 1)(q - 2)/2`,
  `q(q - 1)/2`)**: `Papers.«arxiv-2604.01953».ncard_conjClasses_c1`,
  `Papers.«arxiv-2604.01953».ncard_conjClasses_c2`,
  `Papers.«arxiv-2604.01953».ncard_conjClasses_c3`,
  `Papers.«arxiv-2604.01953».ncard_conjClasses_c4`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.2, Lemma `\label{conjugacy_class}` (lines 311–332): class sizes and numbers of
    conjugacy classes in the four families $c_1, c_2, c_3, c_4$.
  - Section 4.2, Remark (lines 334–338): $c_3(x, y) \sim c_3(y, x)$ and $c_4(z) \sim c_4(z^q)$.
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

section ConjugacyCriteria

variable {F : Type*} [Field F]

/-- Conjugacy symmetry of the split semisimple family: `c3 x y` and `c3 y x` are conjugate in
`GL (Fin 2) F`. -/
theorem isConj_c3_swap (x y : Fˣ) : IsConj (c3 x y) (c3 y x) := by
  rw [c3_def, c3_def, TauCeti.isConj_diagGL_iff]
  exact Or.inr ⟨rfl, rfl⟩

/-- Two central representatives `c1 x` and `c1 y` are conjugate iff `x = y`. -/
theorem isConj_c1_iff (x y : Fˣ) : IsConj (c1 x) (c1 y) ↔ x = y := by
  rw [c1_def, c1_def, TauCeti.isConj_scalar_iff]

/-- Two Jordan-block representatives `c2 x` and `c2 y` are conjugate iff `x = y`. -/
theorem isConj_c2_iff (x y : Fˣ) : IsConj (c2 x) (c2 y) ↔ x = y := by
  constructor
  · intro h
    exact (TauCeti.isConj_jordanGL_one_iff x y).mp
      ((isConj_c2_jordanGL x).symm.trans (h.trans (isConj_c2_jordanGL y)))
  · rintro rfl; exact IsConj.refl _

/-- Two split semisimple representatives `c3 x₁ y₁` and `c3 x₂ y₂` are conjugate iff
`{x₁, y₁} = {x₂, y₂}` as unordered pairs. -/
theorem isConj_c3_iff (x₁ y₁ x₂ y₂ : Fˣ) :
    IsConj (c3 x₁ y₁) (c3 x₂ y₂) ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  rw [c3_def, c3_def, TauCeti.isConj_diagGL_iff]

/-- Central elements `c1 x` and Jordan-block elements `c2 y` are never conjugate. -/
theorem not_isConj_c1_c2 (x y : Fˣ) : ¬ IsConj (c1 x) (c2 y) := by
  intro h
  exact TauCeti.not_isConj_scalar_jordanGL_one x y (h.trans (isConj_c2_jordanGL y))

/-- Central elements `c1 x` and split semisimple elements `c3 y z` (`y ≠ z`) are never
conjugate. -/
theorem not_isConj_c1_c3 (x : Fˣ) {y z : Fˣ} (hyz : y ≠ z) : ¬ IsConj (c1 x) (c3 y z) := by
  rw [c1_def, c3_def]
  exact TauCeti.not_isConj_scalar_diagGL x hyz

/-- Split semisimple elements `c3 x y` and Jordan-block elements `c2 w` are never conjugate. -/
theorem not_isConj_c3_c2 (x y w : Fˣ) : ¬ IsConj (c3 x y) (c2 w) := by
  intro h
  exact TauCeti.not_isConj_diagGL_jordanGL_one x y w (h.trans (isConj_c2_jordanGL w))

/-- Jordan-block elements `c2 w` and split semisimple elements `c3 x y` are never conjugate. -/
theorem not_isConj_c2_c3 (w x y : Fˣ) : ¬ IsConj (c2 w) (c3 x y) :=
  fun h ↦ not_isConj_c3_c2 x y w h.symm

section Elliptic

/-- Central elements `c1 x` and elliptic elements `c4 ε z` (`z ∉ F`) are never conjugate. -/
theorem not_isConj_c1_c4 {ε : Fˣ} (x : Fˣ) {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] : ¬ IsConj (c1 x) (c4 ε z) := by
  intro h
  exact TauCeti.not_isConj_scalar_gl2NonSplitTorusHom x hz
    (h.trans (isConj_thetaHom_gl2NonSplitTorusHom hz))

/-- Jordan-block elements `c2 x` and elliptic elements `c4 ε z` are never conjugate. -/
theorem not_isConj_c2_c4 {ε : Fˣ} (x : Fˣ) (z : (Kq F ε)ˣ)
    [Fact (¬ IsSquare (ε : F))] : ¬ IsConj (c2 x) (c4 ε z) := by
  intro h
  by_cases hz : (z : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε))
  · obtain ⟨a, ha⟩ := (TauCeti.mem_range_iff_exists_units_map_eq
      (algebraMap F (Kq F ε)) z).mp hz
    rw [← ha, c4_def, thetaHom_unitsMap_algebraMap] at h
    exact not_isConj_c1_c2 a x h.symm
  · exact TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom x z
      ((isConj_c2_jordanGL x).symm.trans (h.trans (isConj_thetaHom_gl2NonSplitTorusHom hz)))

/-- Split semisimple elements `c3 x y` and elliptic elements `c4 ε z` (`z ∉ F`) are never
conjugate. -/
theorem not_isConj_c3_c4 {ε : Fˣ} (x y : Fˣ) {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] : ¬ IsConj (c3 x y) (c4 ε z) := by
  intro h
  exact TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom x y hz
    (h.trans (isConj_thetaHom_gl2NonSplitTorusHom hz))

/-- `Fintype.card` version of `isConj_c4_pow_card`: `c4 ε z` and `c4 ε (z ^ Fintype.card F)` are
conjugate. -/
theorem isConj_c4_pow_fintypeCard [Fintype F] {ε : Fˣ} {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] :
    IsConj (c4 ε z) (c4 ε (z ^ Fintype.card F)) := by
  have h1 : IsConj (c4 ε z) (c4 ε (z ^ Nat.card F)) := by
    have hzpow : ((z ^ Nat.card F : (Kq F ε)ˣ) : Kq F ε) ∉
        Set.range (algebraMap F (Kq F ε)) := by
      rw [Units.val_pow_eq_pow_val]
      exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz
    have htor := (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff (F := F) (E := Kq F ε)
      (u := z) (v := z ^ Nat.card F) hz).mpr (Or.inr rfl)
    exact (isConj_thetaHom_gl2NonSplitTorusHom hz).trans
      (htor.trans (isConj_thetaHom_gl2NonSplitTorusHom hzpow).symm)
  simpa only [← Nat.card_eq_fintype_card] using h1

section FiniteElliptic

variable [Finite F]

/-- Conjugacy symmetry of the elliptic family: `c4 ε z` and `c4 ε (z ^ Nat.card F)` are
conjugate in `GL (Fin 2) F`. -/
theorem isConj_c4_pow_card {ε : Fˣ} {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] :
    IsConj (c4 ε z) (c4 ε (z ^ Nat.card F)) := by
  have hzpow : ((z ^ Nat.card F : (Kq F ε)ˣ) : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := by
    rw [Units.val_pow_eq_pow_val]
    exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz
  have htor := (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff (F := F) (E := Kq F ε)
    (u := z) (v := z ^ Nat.card F) hz).mpr (Or.inr rfl)
  exact (isConj_thetaHom_gl2NonSplitTorusHom hz).trans
    (htor.trans (isConj_thetaHom_gl2NonSplitTorusHom hzpow).symm)

/-- Two elliptic representatives `c4 ε z` (with `z ∉ F`) and `c4 ε w` are conjugate iff
`w = z` or `w = z ^ Nat.card F`. -/
theorem isConj_c4_iff {ε : Fˣ} {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] (w : (Kq F ε)ˣ) :
    IsConj (c4 ε z) (c4 ε w) ↔ w = z ∨ w = z ^ Nat.card F := by
  rw [← TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff (F := F) (E := Kq F ε)
    (u := z) (v := w) hz]
  constructor
  · intro h
    by_cases hw : (w : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε))
    · obtain ⟨a, ha⟩ := (TauCeti.mem_range_iff_exists_units_map_eq
        (algebraMap F (Kq F ε)) w).mp hw
      rw [← ha] at h
      simp only [c4_def, thetaHom_unitsMap_algebraMap] at h
      exact absurd h.symm (not_isConj_c1_c4 a hz)
    · exact (isConj_thetaHom_gl2NonSplitTorusHom hz).symm.trans
        (h.trans (isConj_thetaHom_gl2NonSplitTorusHom hw))
  · intro h
    have hw : (w : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := by
      rcases (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff
        (F := F) (E := Kq F ε) (u := z) (v := w) hz).mp h with rfl | rfl
      · exact hz
      · rw [Units.val_pow_eq_pow_val]
        exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz
    exact (isConj_thetaHom_gl2NonSplitTorusHom hz).trans
      (h.trans (isConj_thetaHom_gl2NonSplitTorusHom hw).symm)

end FiniteElliptic

end Elliptic

end ConjugacyCriteria

section ClassSizesAndCounts

variable (F : Type*) [Field F]

/-- Every central conjugacy class `ConjClasses.mk (c1 x)` has size `1`. -/
@[simp]
theorem ncard_carrier_mk_c1 (x : Fˣ) :
    (ConjClasses.mk (c1 x)).carrier.ncard = 1 :=
  TauCeti.ncard_carrier_mk_scalar x

section FiniteCounts

variable [Fintype F]

/-- Every non-semisimple Jordan conjugacy class `ConjClasses.mk (c2 x)` has size `q^2 - 1`. -/
@[simp]
theorem ncard_carrier_mk_c2 (x : Fˣ) :
    (ConjClasses.mk (c2 x)).carrier.ncard = Fintype.card F ^ 2 - 1 := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_c2_jordanGL x)]
  exact TauCeti.ncard_carrier_mk_jordanGL (one_ne_zero (α := F))

/-- Every split semisimple conjugacy class `ConjClasses.mk (c3 x y)` (`x ≠ y`) has size
`q^2 + q = q * (q + 1)`. -/
@[simp]
theorem ncard_carrier_mk_c3 {x y : Fˣ} (hxy : x ≠ y) :
    (ConjClasses.mk (c3 x y)).carrier.ncard = Fintype.card F ^ 2 + Fintype.card F := by
  rw [c3_def, TauCeti.ncard_carrier_mk_diagGL (by simpa using hxy), sq]
  ring

/-- Every elliptic conjugacy class `ConjClasses.mk (c4 ε z)` (`z ∉ F`) has size
`q^2 - q = q * (q - 1)`. -/
@[simp]
theorem ncard_carrier_mk_c4 {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))) :
    (ConjClasses.mk (c4 ε z)).carrier.ncard = Fintype.card F ^ 2 - Fintype.card F := by
  rw [c4_def, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_thetaHom_gl2NonSplitTorusHom hz),
    TauCeti.GL2NonSplitTorus.ncard_carrier_mk_gl2NonSplitTorusHom hz, sq]
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [h1, show Fintype.card F ≤ Fintype.card F * Fintype.card F from
    Nat.le_mul_self (Fintype.card F)]
  ring

/-- There are `q - 1` central conjugacy classes `{c1 x | x ∈ Fˣ}`. -/
@[simp]
theorem ncard_conjClasses_c1 :
    (Set.range fun x : Fˣ ↦ ConjClasses.mk (c1 x)).ncard = Fintype.card F - 1 := by
  have hinj : Function.Injective fun x : Fˣ ↦ ConjClasses.mk (c1 x) := by
    intro x y h
    exact (isConj_c1_iff x y).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [Set.ncard_range_of_injective hinj, ← Nat.card_eq_fintype_card, Nat.card_units]

/-- There are `q - 1` Jordan-block conjugacy classes `{c2 x | x ∈ Fˣ}`. -/
@[simp]
theorem ncard_conjClasses_c2 :
    (Set.range fun x : Fˣ ↦ ConjClasses.mk (c2 x)).ncard = Fintype.card F - 1 := by
  have hinj : Function.Injective fun x : Fˣ ↦ ConjClasses.mk (c2 x) := by
    intro x y h
    exact (isConj_c2_iff x y).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [Set.ncard_range_of_injective hinj, ← Nat.card_eq_fintype_card, Nat.card_units]

/-- There are `(q - 1).choose 2 = (q - 1) * (q - 2) / 2` split semisimple conjugacy classes
`{c3 x y | x ≠ y}`. -/
@[simp]
theorem ncard_conjClasses_c3 :
    ((fun p : Fˣ × Fˣ ↦ ConjClasses.mk (c3 p.1 p.2)) '' {p : Fˣ × Fˣ | p.1 ≠ p.2}).ncard =
      (Fintype.card F - 1).choose 2 := by
  classical
  let f : Fˣ × Fˣ → ConjClasses (GL (Fin 2) F) := fun p ↦ ConjClasses.mk (c3 p.1 p.2)
  let s : Finset (Fˣ × Fˣ) := (Finset.univ : Finset Fˣ).offDiag
  have hs : ({p : Fˣ × Fˣ | p.1 ≠ p.2} : Set (Fˣ × Fˣ)) = (s : Set (Fˣ × Fˣ)) := by
    ext p; simp [s]
  rw [hs, ← Finset.coe_image, Set.ncard_coe_finset]
  have hfib : ∀ C ∈ s.image f, (s.filter (fun p ↦ f p = C)).card = 2 := by
    intro C hC
    obtain ⟨⟨x, y⟩, hxy_mem, rfl⟩ := Finset.mem_image.mp hC
    have hne : x ≠ y := (Finset.mem_offDiag.mp hxy_mem).2.2
    have hfilt : s.filter (fun p ↦ f p = f (x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, s, f,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_c3_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt]
    exact Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))
  have hcard : s.card = (s.image f).card * 2 := by
    rw [Finset.card_eq_sum_card_image f, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hs_card : s.card = (Fintype.card F - 1) * (Fintype.card F - 2) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_units]
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hle : Fintype.card F - 1 ≤ (Fintype.card F - 1) * (Fintype.card F - 1) :=
      Nat.le_mul_self _
    zify [hle, show 1 ≤ Fintype.card F by omega, hq2]
    ring
  rw [hs_card] at hcard
  have hdiv : (s.image f).card = (Fintype.card F - 1) * (Fintype.card F - 2) / 2 := by
    omega
  rw [hdiv, Nat.choose_two_right]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsub : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
  rw [hsub]

/-- There are `q.choose 2 = q * (q - 1) / 2` elliptic conjugacy classes `{c4 ε z | z ∉ F}`. -/
theorem ncard_conjClasses_c4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))] :
    ((fun z : (Kq F ε)ˣ ↦ ConjClasses.mk (c4 ε z)) ''
      {z : (Kq F ε)ˣ | (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))}).ncard =
      (Fintype.card F).choose 2 := by
  classical
  let f : (Kq F ε)ˣ → ConjClasses (GL (Fin 2) F) := fun z ↦ ConjClasses.mk (c4 ε z)
  let s : Finset (Kq F ε)ˣ :=
    Finset.univ.filter fun z : (Kq F ε)ˣ ↦ (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))
  have hs : ({z : (Kq F ε)ˣ | (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))} :
      Set (Kq F ε)ˣ) = (s : Set (Kq F ε)ˣ) := by
    ext z; simp [s]
  rw [hs, ← Finset.coe_image, Set.ncard_coe_finset]
  have hfib : ∀ C ∈ s.image f, (s.filter (fun z ↦ f z = C)).card = 2 := by
    intro C hC
    obtain ⟨z, hz_mem, rfl⟩ := Finset.mem_image.mp hC
    have hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := (Finset.mem_filter.mp hz_mem).2
    have hpow_ne : z ^ Nat.card F ≠ z := by
      intro heq
      have hfix : (z : Kq F ε) ^ Fintype.card F = (z : Kq F ε) := by
        rw [← Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card, heq]
      have hin : (z : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε)) :=
        (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
          (K := F) (L := Kq F ε) (z : Kq F ε)).mp hfix
      exact hz hin
    have hzpow : ((z ^ Nat.card F : (Kq F ε)ˣ) : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := by
      rw [Units.val_pow_eq_pow_val]
      exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz
    have hfilt : s.filter (fun w ↦ f w = f z) = {z, z ^ Nat.card F} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, s, f, ConjClasses.mk_eq_mk_iff_isConj]
      have hiff : IsConj (c4 ε w) (c4 ε z) ↔ w = z ∨ w = z ^ Nat.card F := by
        rw [isConj_comm, isConj_c4_iff hz w]
      rw [hiff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (rfl | rfl)
        · exact ⟨hz, Or.inl rfl⟩
        · exact ⟨hzpow, Or.inr rfl⟩
    rw [hfilt]
    exact Finset.card_pair hpow_ne.symm
  have hcard : s.card = (s.image f).card * 2 := by
    rw [Finset.card_eq_sum_card_image f, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hs_card : s.card = Fintype.card F * (Fintype.card F - 1) := by
    let emb : Fˣ ↪ (Kq F ε)ˣ :=
      ⟨Units.map (algebraMap F (Kq F ε) : F →* Kq F ε),
        Units.map_injective (algebraMap F (Kq F ε)).injective⟩
    have hcompl : Finset.univ.filter
        (fun z : (Kq F ε)ˣ ↦ (z : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε))) =
        Finset.univ.map emb := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, emb]
      exact TauCeti.mem_range_iff_exists_units_map_eq (algebraMap F (Kq F ε)) z
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Kq F ε)ˣ))
      (p := fun z : (Kq F ε)ˣ ↦ (z : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε)))
    rw [hcompl, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_units,
      Fintype.card_units, card_kq] at hadd
    change Fintype.card F - 1 + s.card = Fintype.card F ^ 2 - 1 at hadd
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow _ _ h1
    zify [h1, h2, show Fintype.card F ≤ Fintype.card F * Fintype.card F from
      Nat.le_mul_self (Fintype.card F)] at hadd ⊢
    linear_combination hadd
  rw [hs_card] at hcard
  have hdiv : (s.image f).card = Fintype.card F * (Fintype.card F - 1) / 2 := by omega
  rw [hdiv, Nat.choose_two_right]

end FiniteCounts

end ClassSizesAndCounts

end Papers.arxiv_2604_01953
