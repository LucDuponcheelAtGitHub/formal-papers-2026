module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Presentation.Length
public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.FreeGroup.Linear

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Sanov Congruence Quotients of Free Groups

Effective finite congruence quotients $q_t : \mathbb{F}_2 \twoheadrightarrow Q_t$ obtained by
reducing Sanov's faithful transvection representation $\mathbb{F}_2 \hookrightarrow
\mathrm{SL}_2(\mathbb{Z})$ modulo $3^{2t + 2}$ (`RD.tex`, `arXiv:2610.05990v1`, lines 313–316):

1. **Sanov's representation and entry growth bound**: `sanovHom`, `sanovHom_injective`, and
   `abs_sanovHom_entry_le` bounding $|(\mathrm{sanovHom}(w))_{i,j}| \le 3^{|w|}$.
2. **Modular finite quotients $Q_t$ and ball injectivity**: `sanovModHom`, `FiniteQuotientF2`,
   `finiteQuotientHom`, `finiteQuotientHom_surjective`,
   `eq_one_of_finiteQuotientHom_eq_one_of_wordLength_le`,
   `eq_of_finiteQuotientHom_eq_of_wordLength_le`, and uniform primitive-recursive / computable
   kernel decision `primrecPred_finiteQuotientHom_eq_one`,
   `computablePred_finiteQuotientHom_eq_one`.

## Main declarations

- `Papers.arxiv_2610_05990.sanovHom`, `sanovHom_def`, `sanovHom_injective`,
  `abs_sanovHom_entry_le`.
- `Papers.arxiv_2610_05990.sanovModHom`, `sanovModHom_def`, `FiniteQuotientF2`,
  `finiteQuotientHom`, `finiteQuotientHom_def`, `finiteQuotientHom_surjective`.
- `Papers.arxiv_2610_05990.eq_one_of_finiteQuotientHom_eq_one_of_wordLength_le`,
  `eq_of_finiteQuotientHom_eq_of_wordLength_le`, `primrecPred_finiteQuotientHom_eq_one`,
  `computablePred_finiteQuotientHom_eq_one`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 313–316).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05990

/-! ### 1. Sanov Congruence Finite Quotients $q_t : \mathbb{F}_2 \twoheadrightarrow Q_t$ -/

section SanovFiniteQuotients

/-- Sanov's injective homomorphism `FreeGroup (Fin 2) →* SL(2, ℤ)` sending the free generators
$a, b$ to the elementary transvections $\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ and
$\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$. -/
def sanovHom : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift
    ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]

/-- Definitional unfolding of `sanovHom`. -/
theorem sanovHom_def :
    sanovHom =
      FreeGroup.lift
        ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
          Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)] := by
  rw [sanovHom]

@[simp, grind =]
theorem sanovHom_of_zero :
    sanovHom (FreeGroup.of 0) =
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) := by
  simp [sanovHom]

@[simp, grind =]
theorem sanovHom_of_one :
    sanovHom (FreeGroup.of 1) =
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) := by
  simp [sanovHom]

/-- `sanovHom` is injective (Sanov's theorem). -/
theorem sanovHom_injective : Function.Injective sanovHom :=
  TauCeti.injective_freeGroup_lift_transvection_two

private lemma sanovHom_mk_singleton (s : Fin 2 × Bool) :
    sanovHom (FreeGroup.mk [s]) =
      match s.1, s.2 with
      | 0, true =>
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ)
      | 0, false =>
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-2 : ℤ)
      | 1, true =>
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)
      | 1, false =>
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-2 : ℤ) := by
  rcases s with ⟨i, b⟩
  fin_cases i <;> dsimp only <;> cases b
  · have hmk : FreeGroup.mk [((0 : Fin 2), false)] = (FreeGroup.of 0)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    change sanovHom (FreeGroup.mk [((0 : Fin 2), false)]) =
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-2 : ℤ)
    rw [hmk, map_inv, sanovHom_of_zero]
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
        Fin.sum_univ_two]
  · exact sanovHom_of_zero
  · have hmk : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of 1)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    change sanovHom (FreeGroup.mk [((1 : Fin 2), false)]) =
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-2 : ℤ)
    rw [hmk, map_inv, sanovHom_of_one]
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
        Fin.sum_univ_two]
  · exact sanovHom_of_one

private lemma row_abs_sum_sanovHom_singleton_le (s : Fin 2 × Bool) (i : Fin 2) :
    |(sanovHom (FreeGroup.mk [s])).1 i 0| + |(sanovHom (FreeGroup.mk [s])).1 i 1| ≤ 3 := by
  rw [sanovHom_mk_singleton]
  rcases s with ⟨a, b⟩
  fin_cases a <;> dsimp only <;> cases b <;> fin_cases i <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]

private lemma sanovHom_mul_entry (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma abs_sanovHom_mk_entry_le (L : List (Fin 2 × Bool)) (i j : Fin 2) :
    |(sanovHom (FreeGroup.mk L)).1 i j| ≤ (3 : ℤ) ^ L.length := by
  induction L generalizing i with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
    rw [h1, map_one, List.length_nil, pow_zero]
    fin_cases i <;> fin_cases j <;> simp
  | cons s tl ih =>
    have hmul : FreeGroup.mk (s :: tl) = FreeGroup.mk [s] * FreeGroup.mk tl := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk]
    rw [hmul, map_mul, sanovHom_mul_entry, List.length_cons, pow_succ']
    have h0 := ih 0
    have h1 := ih 1
    have hrow := row_abs_sum_sanovHom_singleton_le s i
    have htri := abs_add_le
      ((sanovHom (FreeGroup.mk [s])).1 i 0 * (sanovHom (FreeGroup.mk tl)).1 0 j)
      ((sanovHom (FreeGroup.mk [s])).1 i 1 * (sanovHom (FreeGroup.mk tl)).1 1 j)
    rw [abs_mul, abs_mul] at htri
    have hm0 :
        |(sanovHom (FreeGroup.mk [s])).1 i 0| * |(sanovHom (FreeGroup.mk tl)).1 0 j| ≤
          |(sanovHom (FreeGroup.mk [s])).1 i 0| * (3 : ℤ) ^ tl.length :=
      mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    have hm1 :
        |(sanovHom (FreeGroup.mk [s])).1 i 1| * |(sanovHom (FreeGroup.mk tl)).1 1 j| ≤
          |(sanovHom (FreeGroup.mk [s])).1 i 1| * (3 : ℤ) ^ tl.length :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hpow_nn : (0 : ℤ) ≤ (3 : ℤ) ^ tl.length := by positivity
    nlinarith

/-- Exponential entry bound for `sanovHom`: every matrix entry of `sanovHom w` has absolute value
at most $3^{|w|}$, where $|w|$ is the reduced word length `FreeGroup.wordLength w`. -/
theorem abs_sanovHom_entry_le (w : FreeGroup (Fin 2)) (i j : Fin 2) :
    |(sanovHom w).1 i j| ≤ (3 : ℤ) ^ FreeGroup.wordLength w := by
  rw [FreeGroup.wordLength_def]
  simpa only [FreeGroup.mk_toWord] using abs_sanovHom_mk_entry_le w.toWord i j

private instance instNeZeroThreePow (t : ℕ) : NeZero (3 ^ (2 * t + 2)) :=
  ⟨by positivity⟩

/-- Reduction of `sanovHom` modulo $3^{2t+2}$ into $\mathrm{SL}_2(\mathbb{Z}/3^{2t+2}\mathbb{Z})$.
-/
def sanovModHom (t : ℕ) :
    FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (3 ^ (2 * t + 2))) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (3 ^ (2 * t + 2))))).comp sanovHom

/-- Definitional unfolding of `sanovModHom`. -/
theorem sanovModHom_def (t : ℕ) :
    sanovModHom t =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (3 ^ (2 * t + 2))))).comp sanovHom := by
  rw [sanovModHom]

/-- The finite congruence quotient $Q_t \le \mathrm{SL}_2(\mathbb{Z}/3^{2t+2}\mathbb{Z})$, defined
as the subgroup range of `sanovModHom t`. -/
@[expose] def FiniteQuotientF2 (t : ℕ) : Type :=
  (sanovModHom t).range

/-- Group structure on `FiniteQuotientF2 t` inherited from the subgroup range of `sanovModHom t`. -/
instance instGroupFiniteQuotientF2 (t : ℕ) : Group (FiniteQuotientF2 t) :=
  inferInstanceAs (Group (sanovModHom t).range)

/-- Decidable equality on `FiniteQuotientF2 t`. -/
instance instDecidableEqFiniteQuotientF2 (t : ℕ) : DecidableEq (FiniteQuotientF2 t) :=
  inferInstanceAs (DecidableEq (sanovModHom t).range)

/-- `Finite` instance on `FiniteQuotientF2 t` inherited from the ambient finite special linear
group $\mathrm{SL}_2(\mathbb{Z}/3^{2t+2}\mathbb{Z})$. -/
instance instFiniteFiniteQuotientF2 (t : ℕ) : Finite (FiniteQuotientF2 t) :=
  inferInstanceAs (Finite (sanovModHom t).range)

/-- `Fintype` instance on `FiniteQuotientF2 t`. -/
noncomputable instance instFintypeFiniteQuotientF2 (t : ℕ) : Fintype (FiniteQuotientF2 t) :=
  Fintype.ofFinite (FiniteQuotientF2 t)

/-- The canonical surjective quotient homomorphism $q_t : \mathbb{F}_2 \twoheadrightarrow Q_t$ onto
`FiniteQuotientF2 t`. -/
def finiteQuotientHom (t : ℕ) : FreeGroup (Fin 2) →* FiniteQuotientF2 t :=
  (sanovModHom t).rangeRestrict

/-- Definitional unfolding of `finiteQuotientHom`. -/
theorem finiteQuotientHom_def (t : ℕ) :
    finiteQuotientHom t = (sanovModHom t).rangeRestrict := by
  rw [finiteQuotientHom]

/-- `finiteQuotientHom t` is surjective onto `FiniteQuotientF2 t`. -/
theorem finiteQuotientHom_surjective (t : ℕ) : Function.Surjective (finiteQuotientHom t) :=
  (sanovModHom t).rangeRestrict_surjective

private lemma finiteQuotientHom_eq_one_iff_sanovModHom {t : ℕ} {w : FreeGroup (Fin 2)} :
    finiteQuotientHom t w = 1 ↔ sanovModHom t w = 1 :=
  Subtype.ext_iff

private lemma sanovModHom_eq_one_iff_dvd (t : ℕ) (w : FreeGroup (Fin 2)) :
    sanovModHom t w = 1 ↔
      ∀ i j : Fin 2,
        ((3 ^ (2 * t + 2) : ℕ) : ℤ) ∣
          ((sanovHom w).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  rw [Matrix.SpecialLinearGroup.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  change ((sanovHom w).1 i j : ZMod (3 ^ (2 * t + 2))) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (2 * t + 2)))) i j ↔ _
  have hone :
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (2 * t + 2)))) i j =
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (3 ^ (2 * t + 2))) := by
    fin_cases i <;> fin_cases j <;> simp
  rw [hone, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Any word $w \in \mathbb{F}_2$ of reduced length at most $2t$ in the kernel of
`finiteQuotientHom t` is trivial. -/
theorem eq_one_of_finiteQuotientHom_eq_one_of_wordLength_le {t : ℕ} {w : FreeGroup (Fin 2)}
    (hw : FreeGroup.wordLength w ≤ 2 * t) (hq : finiteQuotientHom t w = 1) : w = 1 := by
  have hmod : sanovModHom t w = 1 := finiteQuotientHom_eq_one_iff_sanovModHom.mp hq
  have hdvd := (sanovModHom_eq_one_iff_dvd t w).mp hmod
  suffices hsanov : sanovHom w = 1 from sanovHom_injective (hsanov.trans sanovHom.map_one.symm)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hdiff_zero : (sanovHom w).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 := by
    set d : ℤ := (sanovHom w).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    by_contra hne
    have hdvd_abs : ((3 ^ (2 * t + 2) : ℕ) : ℤ) ∣ |d| := by
      rcases abs_choice d with hd | hd
      · rw [hd]; exact hdvd i j
      · rw [hd]; exact (hdvd i j).neg_right
    have hle_m : ((3 ^ (2 * t + 2) : ℕ) : ℤ) ≤ |d| :=
      Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    have h_entry := abs_sanovHom_entry_le w i j
    have h_pow_mono : (3 : ℤ) ^ FreeGroup.wordLength w ≤ (3 : ℤ) ^ (2 * t) :=
      pow_le_pow_right₀ (by norm_num) hw
    have h_one_le : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    have h_abs_d : |d| ≤ (3 : ℤ) ^ (2 * t) + 1 := by
      have htri := abs_sub ((sanovHom w).1 i j) ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
      linarith
    have h_pow_pos : (1 : ℤ) ≤ (3 : ℤ) ^ (2 * t) := one_le_pow₀ (by norm_num)
    have h_mod_val : ((3 ^ (2 * t + 2) : ℕ) : ℤ) = 9 * (3 : ℤ) ^ (2 * t) := by
      push_cast; ring
    linarith
  exact sub_eq_zero.mp hdiff_zero

/-- **Ball injectivity of `finiteQuotientHom t`**: $q_t : \mathbb{F}_2 \twoheadrightarrow Q_t$ is
injective on the reduced-word ball $\{u \in \mathbb{F}_2 : |u| \le t\}$. -/
theorem eq_of_finiteQuotientHom_eq_of_wordLength_le {t : ℕ} {u v : FreeGroup (Fin 2)}
    (hu : FreeGroup.wordLength u ≤ t) (hv : FreeGroup.wordLength v ≤ t)
    (huv : finiteQuotientHom t u = finiteQuotientHom t v) : u = v := by
  have hw_len : FreeGroup.wordLength (u⁻¹ * v) ≤ 2 * t := by
    have htri := FreeGroup.wordLength_mul_le u⁻¹ v
    rw [FreeGroup.wordLength_inv] at htri
    omega
  have hw_ker : finiteQuotientHom t (u⁻¹ * v) = 1 := by
    rw [map_mul, map_inv, huv, inv_mul_cancel]
  exact inv_mul_eq_one.mp (eq_one_of_finiteQuotientHom_eq_one_of_wordLength_le hw_len hw_ker)

private def sanovStep (s : Fin 2 × Bool) (q : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if s.1 = 0 then
    if s.2 then ((q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2), q.2)
    else ((q.1.1 - 2 * q.2.1, q.1.2 - 2 * q.2.2), q.2)
  else
    if s.2 then (q.1, (q.2.1 + 2 * q.1.1, q.2.2 + 2 * q.1.2))
    else (q.1, (q.2.1 - 2 * q.1.1, q.2.2 - 2 * q.1.2))

private def sanovTuple (L : List (Fin 2 × Bool)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  L.foldr sanovStep ((1, 0), (0, 1))

private lemma sanovTuple_eq_entries (L : List (Fin 2 × Bool)) :
    sanovTuple L =
      (((sanovHom (FreeGroup.mk L)).1 0 0, (sanovHom (FreeGroup.mk L)).1 0 1),
        ((sanovHom (FreeGroup.mk L)).1 1 0, (sanovHom (FreeGroup.mk L)).1 1 1)) := by
  induction L with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
    simp [sanovTuple, h1]
  | cons s tl ih =>
    have hmul : FreeGroup.mk (s :: tl) = FreeGroup.mk [s] * FreeGroup.mk tl := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk]
    rw [sanovTuple, List.foldr_cons, ← sanovTuple, ih, hmul, map_mul,
      sanovHom_mul_entry _ _ 0 0, sanovHom_mul_entry _ _ 0 1,
      sanovHom_mul_entry _ _ 1 0, sanovHom_mul_entry _ _ 1 1]
    have hE (i a k : Fin 2) (b : Bool) : (sanovHom (FreeGroup.mk [(i, b)])).1 a k =
        if i = 0 then (if a = 0 ∧ k = 1 then (if b then 2 else -2) else if a = k then 1 else 0)
        else (if a = 1 ∧ k = 0 then (if b then 2 else -2) else if a = k then 1 else 0) := by
      fin_cases i <;> cases b <;> fin_cases a <;> fin_cases k <;>
        simp [sanovHom_mk_singleton, Matrix.SpecialLinearGroup.transvection_coe]
    let m := (sanovHom (FreeGroup.mk tl)).1
    rcases s with ⟨i, b⟩
    fin_cases i <;> cases b
    · rw [Fin.zero_eta, hE, hE, hE, hE]
      change ((m 0 0 - 2 * m 1 0, m 0 1 - 2 * m 1 1), (m 1 0, m 1 1)) =
        ((1 * m 0 0 + (-2) * m 1 0, 1 * m 0 1 + (-2) * m 1 1),
          (0 * m 0 0 + 1 * m 1 0, 0 * m 0 1 + 1 * m 1 1))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring
    · rw [Fin.zero_eta, hE, hE, hE, hE]
      change ((m 0 0 + 2 * m 1 0, m 0 1 + 2 * m 1 1), (m 1 0, m 1 1)) =
        ((1 * m 0 0 + 2 * m 1 0, 1 * m 0 1 + 2 * m 1 1),
          (0 * m 0 0 + 1 * m 1 0, 0 * m 0 1 + 1 * m 1 1))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring
    · rw [Fin.mk_one, hE, hE, hE, hE]
      change ((m 0 0, m 0 1), (m 1 0 - 2 * m 0 0, m 1 1 - 2 * m 0 1)) =
        ((1 * m 0 0 + 0 * m 1 0, 1 * m 0 1 + 0 * m 1 1),
          ((-2) * m 0 0 + 1 * m 1 0, (-2) * m 0 1 + 1 * m 1 1))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring
    · rw [Fin.mk_one, hE, hE, hE, hE]
      change ((m 0 0, m 0 1), (m 1 0 + 2 * m 0 0, m 1 1 + 2 * m 0 1)) =
        ((1 * m 0 0 + 0 * m 1 0, 1 * m 0 1 + 0 * m 1 1),
          (2 * m 0 0 + 1 * m 1 0, 2 * m 0 1 + 1 * m 1 1))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring

private lemma primrec_sanovTuple : Primrec sanovTuple := by
  have h2_0 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
      (2 : ℤ) * p.2.2.1 :=
    Computability.primrec_int_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have h2_1 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
      (2 : ℤ) * p.2.2.2 :=
    Computability.primrec_int_mul.comp (Primrec.const 2)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h2_0' : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
      (2 : ℤ) * p.2.1.1 :=
    Computability.primrec_int_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have h2_1' : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
      (2 : ℤ) * p.2.1.2 :=
    Computability.primrec_int_mul.comp (Primrec.const 2)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have q00 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have q01 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have q10 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have q11 : Primrec fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0t := ((Computability.primrec_int_add.comp q00 h2_0).pair
    (Computability.primrec_int_add.comp q01 h2_1)).pair (Primrec.snd.comp Primrec.snd)
  have h0f := ((Computability.primrec_int_sub.comp q00 h2_0).pair
    (Computability.primrec_int_sub.comp q01 h2_1)).pair (Primrec.snd.comp Primrec.snd)
  have h1t := (Primrec.fst.comp Primrec.snd).pair
    ((Computability.primrec_int_add.comp q10 h2_0').pair
      (Computability.primrec_int_add.comp q11 h2_1'))
  have h1f := (Primrec.fst.comp Primrec.snd).pair
    ((Computability.primrec_int_sub.comp q10 h2_0').pair
      (Computability.primrec_int_sub.comp q11 h2_1'))
  have hb : PrimrecPred fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.1.2 = true :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true)
  have hi : PrimrecPred fun p : (Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.1.1 = 0 :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const (0 : Fin 2))
  have hstep : Primrec fun p : List (Fin 2 × Bool) × ((Fin 2 × Bool) × ((ℤ × ℤ) × (ℤ × ℤ))) ↦
      sanovStep p.2.1 p.2.2 :=
    ((Primrec.ite hi (Primrec.ite hb h0t h0f) (Primrec.ite hb h1t h1f)).comp Primrec.snd).of_eq
      fun _ ↦ rfl
  exact Primrec.list_foldr Primrec.id (Primrec.const ((1, 0), (0, 1))) hstep.to₂

private lemma primrec_threePowMod : Primrec fun t : ℕ ↦ 3 ^ (2 * t + 2) := by
  have hbound : Primrec fun t : ℕ ↦ 2 * t + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)
  refine (Primrec.finset_prod_range hbound (Primrec.const 3).to₂).of_eq fun t ↦ ?_
  simp

/-- Uniform primitive recursiveness of the kernel predicate $(t, w) \mapsto q_t(w) = 1$ on
`ℕ × FreeGroup (Fin 2)`. -/
theorem primrecPred_finiteQuotientHom_eq_one :
    PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦ finiteQuotientHom p.1 p.2 = 1 := by
  have hM : Primrec fun p : ℕ × FreeGroup (Fin 2) ↦ 3 ^ (2 * p.1 + 2) :=
    primrec_threePowMod.comp Primrec.fst
  have hT : Primrec fun p : ℕ × FreeGroup (Fin 2) ↦ sanovTuple p.2.primToWord :=
    primrec_sanovTuple.comp (FreeGroup.primrec_primToWord.comp Primrec.snd)
  have hd00 : PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦
      3 ^ (2 * p.1 + 2) ∣ ((sanovTuple p.2.primToWord).1.1 - 1).natAbs :=
    Primrec.nat_dvd.comp hM (Computability.primrec_int_natAbs.comp
      (Computability.primrec_int_sub.comp (Primrec.fst.comp (Primrec.fst.comp hT))
        (Primrec.const 1)))
  have hd01 : PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦
      3 ^ (2 * p.1 + 2) ∣ (sanovTuple p.2.primToWord).1.2.natAbs :=
    Primrec.nat_dvd.comp hM (Computability.primrec_int_natAbs.comp
      (Primrec.snd.comp (Primrec.fst.comp hT)))
  have hd10 : PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦
      3 ^ (2 * p.1 + 2) ∣ (sanovTuple p.2.primToWord).2.1.natAbs :=
    Primrec.nat_dvd.comp hM (Computability.primrec_int_natAbs.comp
      (Primrec.fst.comp (Primrec.snd.comp hT)))
  have hd11 : PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦
      3 ^ (2 * p.1 + 2) ∣ ((sanovTuple p.2.primToWord).2.2 - 1).natAbs :=
    Primrec.nat_dvd.comp hM (Computability.primrec_int_natAbs.comp
      (Computability.primrec_int_sub.comp (Primrec.snd.comp (Primrec.snd.comp hT))
        (Primrec.const 1)))
  refine ((hd00.and hd01).and (hd10.and hd11)).of_eq fun ⟨t, w⟩ ↦ ?_
  rw [finiteQuotientHom_eq_one_iff_sanovModHom, sanovModHom_eq_one_iff_dvd]
  have hTw := sanovTuple_eq_entries w.primToWord
  rw [FreeGroup.mk_primToWord] at hTw
  rw [hTw, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, sub_zero, ← Int.ofNat_dvd_left]

/-- Uniform computability of the kernel predicate $(t, w) \mapsto q_t(w) = 1$ on
`ℕ × FreeGroup (Fin 2)`. -/
theorem computablePred_finiteQuotientHom_eq_one :
    ComputablePred fun p : ℕ × FreeGroup (Fin 2) ↦ finiteQuotientHom p.1 p.2 = 1 :=
  primrecPred_finiteQuotientHom_eq_one.computablePred

end SanovFiniteQuotients

end Papers.arxiv_2610_05990

end
