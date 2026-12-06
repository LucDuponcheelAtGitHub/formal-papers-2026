module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.IntegralQuadratics

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bengoechea's Sums and Power-Signed Quadratic Functions

Formalizes the Bengoechea application in Section 4 (`sec:applications`, `\subsection*{Bengoechea's
result}`) of Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon*
(`arXiv:2609.24469`):

1. **Bengoechea sums and bijection**: defines `BengoecheaTarget D x`, `bengoecheaSum D m x`
   (`A_{m+1, D}(x)`), `bengoecheaSim D` (`S_D^{Sim}`), the continued-fraction Möbius subset
   `Γ_cf x` (`Γ(x)`), admissibility `IsBengoecheaAdmissible x S γ`, and proves Bengoechea's
   bijection `bengoecheaEquiv` and representation `bengoecheaSum_eq_admissible_sum`.
2. **Power-signed quadratic forms**: defines `powSign m u = u * |u| ^ (m - 1)` and proves that
   `P_j = powSign m ∘ quadFun Q_j` satisfies `IsTwoRootPiecewisePoly m`, shares the `PGL₂(ℤ)`
   stabilizer and `ε`-sign of `quadFun Q_j`, and satisfies `IsCompatibleCosetWeight`,
   `HasCosetProp1`, and `HasCosetProp3` for constant weight `1`.
3. **Analytic properties of `A_{m+1, D}`**: partitions integral quadratics of discriminant `D`
   with `a < 0` into finite normalized orbits `bengoecheaOrbitReps`, identifies `bengoecheaSum`
   with `∑ Q, cosetTsum ...` and `bengoecheaRsum` with `∑ Q, cosetRsum ...`, and deduces
   summability, boundedness, evenness, `1`-periodicity, continuity, and the reciprocal functional
   equation under standard Lean axioms.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex`
(`sec:applications`, subsection *Bengoechea's result*).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology TauCeti
open scoped MatrixGroups

/-! ### Bengoechea Sums, `S_D^{Sim}`, and Signed Powers `u |u|^{m - 1}` -/

/-- Integral binary quadratic forms of discriminant `D` with `R.a < 0 < R(x)`. -/
abbrev BengoecheaTarget (D : ℤ) (x : ℝ) : Type :=
  {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0 ∧ 0 < quadFun R x}

/-- Bengoechea's sum `A_{m+1, D}(x) = ∑_{disc(R)=D, R(∞) < 0 < R(x)} R(x)^m`. -/
noncomputable def bengoecheaSum (D : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑' R : BengoecheaTarget D x, (quadFun R.1 x) ^ m

theorem bengoecheaSum_def (D : ℤ) (m : ℕ) (x : ℝ) :
    bengoecheaSum D m x = ∑' R : BengoecheaTarget D x, (quadFun R.1 x) ^ m := by rfl

/-- The set `S_D^{Sim} = {S : BinaryQuadraticForm ℤ | S.discrim = D ∧ S.c < 0 ∧ 0 < S.a}`. -/
def bengoecheaSim (D : ℤ) : Set (BinaryQuadraticForm ℤ) :=
  {S : BinaryQuadraticForm ℤ | S.discrim = D ∧ S.c < 0 ∧ 0 < S.a}

@[simp]
theorem mem_bengoecheaSim_iff (D : ℤ) (S : BinaryQuadraticForm ℤ) :
    S ∈ bengoecheaSim D ↔ S.discrim = D ∧ S.c < 0 ∧ 0 < S.a := Iff.rfl

/-- Oddified power function `u ↦ u * |u| ^ (m - 1)`, equal to `u ^ m` for odd `m` and
`u |u|^{m - 1}` in general. -/
noncomputable def powSign (m : ℕ) (u : ℝ) : ℝ := u * |u| ^ (m - 1)

theorem powSign_def (m : ℕ) (u : ℝ) : powSign m u = u * |u| ^ (m - 1) := by rfl
@[simp] theorem powSign_zero (m : ℕ) : powSign m 0 = 0 := by simp [powSign_def]
@[simp] theorem powSign_neg (m : ℕ) (u : ℝ) : powSign m (-u) = -powSign m u := by
  simp [powSign_def, abs_neg]

theorem powSign_of_nonneg {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    powSign m u = u ^ m := by
  rw [powSign_def, abs_of_nonneg hu, ← pow_succ', Nat.sub_add_cancel hm]

theorem powSign_odd {m : ℕ} (hm : Odd m) (u : ℝ) : powSign m u = u ^ m := by
  obtain ⟨k, rfl⟩ := hm
  rw [powSign_def, Nat.add_sub_cancel, pow_mul, sq_abs, ← pow_mul, ← pow_succ']

@[simp]
theorem powSign_pos_iff {m : ℕ} (u : ℝ) : 0 < powSign m u ↔ 0 < u := by
  rw [powSign_def]; rcases le_or_gt u 0 with hu | hu
  · exact iff_of_false (mul_nonpos_of_nonpos_of_nonneg hu (by positivity)).not_gt hu.not_gt
  · exact iff_of_true (mul_pos hu (pow_pos (abs_pos.mpr hu.ne') _)) hu
@[simp]
theorem powSign_neg_iff {m : ℕ} (u : ℝ) : powSign m u < 0 ↔ u < 0 := by
  have h := powSign_pos_iff (m := m) (-u); rwa [powSign_neg, neg_pos, neg_pos] at h
@[simp]
theorem powSign_eq_zero_iff {m : ℕ} (u : ℝ) : powSign m u = 0 ↔ u = 0 := by
  rw [powSign_def, mul_eq_zero, pow_eq_zero_iff', abs_eq_zero]
  exact ⟨fun h ↦ h.elim id (·.1), Or.inl⟩

theorem strictMono_powSign (m : ℕ) : StrictMono (powSign m) := by
  intro u v huv
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa [powSign_def] using huv
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hnn : ∀ {a b : ℝ}, 0 ≤ a → a < b → powSign m a < powSign m b := fun ha hab ↦ by
      rw [powSign_of_nonneg hm1 ha, powSign_of_nonneg hm1 (ha.trans hab.le)]
      exact pow_lt_pow_left₀ hab ha hm0
    rcases le_or_gt 0 u with hu | hu
    · exact hnn hu huv
    · rcases lt_or_ge 0 v with hv | hv
      · exact ((powSign_neg_iff u).mpr hu).trans ((powSign_pos_iff v).mpr hv)
      · have hpos := hnn (neg_nonneg.mpr hv) (neg_lt_neg huv)
        rw [powSign_neg, powSign_neg] at hpos; linarith

theorem powSign_injective (m : ℕ) : Function.Injective (powSign m) :=
  (strictMono_powSign m).injective

theorem continuous_powSign (m : ℕ) : Continuous (powSign m) := by
  rw [show powSign m = fun u : ℝ ↦ u * |u| ^ (m - 1) from funext (powSign_def m)]
  exact continuous_id.mul (continuous_abs.pow (m - 1))

theorem max_powSign_zero {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    max (powSign m u) 0 = (max u 0) ^ m := by
  rcases le_or_gt 0 u with hu | hu
  · rw [powSign_of_nonneg hm hu, max_eq_left (pow_nonneg hu m), max_eq_left hu]
  · rw [max_eq_right ((powSign_neg_iff u).mpr hu).le, max_eq_right hu.le, zero_pow (by omega)]

theorem powSign_sq_mul {m : ℕ} (hm : 1 ≤ m) (c u : ℝ) :
    powSign m (c ^ 2 * u) = c ^ (2 * m) * powSign m u := by
  rw [powSign_def, powSign_def, abs_mul, abs_sq, mul_pow, ← pow_mul c 2 (m - 1),
    show 2 * m = 2 + 2 * (m - 1) by omega, pow_add]; ring

/-- Remainder sum appearing in the reciprocal functional equation for `bengoecheaSum D m`. -/
noncomputable def bengoecheaRsum (D : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑' R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0 ∧ 0 < R.c},
    powSign m (quadFun R.1 x)

theorem bengoecheaRsum_def (D : ℤ) (m : ℕ) (x : ℝ) :
    bengoecheaRsum D m x =
      ∑' R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0 ∧ 0 < R.c},
        powSign m (quadFun R.1 x) := by rfl

theorem bengoecheaRsum_odd (D : ℤ) {m : ℕ} (hm : Odd m) (x : ℝ) :
    bengoecheaRsum D m x =
      ∑' R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0 ∧ 0 < R.c},
        (quadFun R.1 x) ^ m := by
  rw [bengoecheaRsum_def]; exact tsum_congr fun _ ↦ powSign_odd hm _

/-! ### Continued-Fraction Convergents, `Γ(x)`, and Bengoechea's Bijection -/

/-- Shifted convergent numerator `p_{k - 1}` (`p_{-1} = 1`, `p_k = cfNumSeqInt a₀ d k`). -/
def cfNumPrev (a₀ : ℤ) (d : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => GenContFract.cfNumSeqInt a₀ d k

theorem cfNumPrev_def (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) : cfNumPrev a₀ d k =
    match k with | 0 => 1 | k + 1 => GenContFract.cfNumSeqInt a₀ d k := by cases k <;> rfl
@[simp] theorem cfNumPrev_zero (a₀ : ℤ) (d : ℕ → ℕ) : cfNumPrev a₀ d 0 = 1 := by rfl
@[simp] theorem cfNumPrev_succ (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) :
    cfNumPrev a₀ d (k + 1) = GenContFract.cfNumSeqInt a₀ d k := by rfl

/-- Shifted convergent denominator `q_{k - 1}` (`q_{-1} = 0`, `q_k = cfDenSeq d k`). -/
def cfDenPrev' (d : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (GenContFract.cfDenSeq d k : ℤ)

theorem cfDenPrev'_def (d : ℕ → ℕ) (k : ℕ) : cfDenPrev' d k =
    match k with | 0 => 0 | k + 1 => (GenContFract.cfDenSeq d k : ℤ) := by cases k <;> rfl
@[simp] theorem cfDenPrev'_zero (d : ℕ → ℕ) : cfDenPrev' d 0 = 0 := by rfl
@[simp] theorem cfDenPrev'_succ (d : ℕ → ℕ) (k : ℕ) :
    cfDenPrev' d (k + 1) = (GenContFract.cfDenSeq d k : ℤ) := by rfl

/-- Convergent numerator `p_k = cfNumSeqInt a₀ d k`. -/
def cfNum (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) : ℤ := GenContFract.cfNumSeqInt a₀ d k

theorem cfNum_def (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) :
    cfNum a₀ d k = GenContFract.cfNumSeqInt a₀ d k := by rfl
@[simp] theorem cfNum_zero (a₀ : ℤ) (d : ℕ → ℕ) : cfNum a₀ d 0 = a₀ := by
  rw [cfNum_def, GenContFract.cfNumSeqInt_zero]
@[simp] theorem cfNum_one (a₀ : ℤ) (d : ℕ → ℕ) : cfNum a₀ d 1 = a₀ * (d 1 : ℤ) + 1 := by
  rw [cfNum_def, GenContFract.cfNumSeqInt_one]
@[simp] theorem cfNum_add_two (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) :
    cfNum a₀ d (k + 2) = (d (k + 2) : ℤ) * cfNum a₀ d (k + 1) + cfNum a₀ d k := by
  simp only [cfNum_def, GenContFract.cfNumSeqInt_add_two]

/-- Convergent denominator `q_k = (cfDenSeq d k : ℤ)`. -/
def cfDen (d : ℕ → ℕ) (k : ℕ) : ℤ := (GenContFract.cfDenSeq d k : ℤ)

theorem cfDen_def (d : ℕ → ℕ) (k : ℕ) : cfDen d k = (GenContFract.cfDenSeq d k : ℤ) := by rfl
@[simp] theorem cfDen_zero (d : ℕ → ℕ) : cfDen d 0 = 1 := by
  rw [cfDen_def, GenContFract.cfDenSeq_zero, Nat.cast_one]
@[simp] theorem cfDen_one (d : ℕ → ℕ) : cfDen d 1 = (d 1 : ℤ) := by
  rw [cfDen_def, GenContFract.cfDenSeq_one]
@[simp] theorem cfDen_add_two (d : ℕ → ℕ) (k : ℕ) :
    cfDen d (k + 2) = (d (k + 2) : ℤ) * cfDen d (k + 1) + cfDen d k := by
  rw [cfDen_def, cfDen_def, cfDen_def, GenContFract.cfDenSeq_add_two]; push_cast; ring

/-- Cassini's identity shifted down one index: `p_{k-1} q_k - p_k q_{k-1} = (-1)^k`. -/
theorem cfNumPrev_mul_cfDen_sub (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) :
    cfNumPrev a₀ d k * cfDen d k - cfNum a₀ d k * cfDenPrev' d k = (-1 : ℤ) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [cfNumPrev_succ, cfDen_def, cfNum_def, cfDenPrev'_succ]
    exact GenContFract.cfNumSeqInt_mul_cfDenSeq_sub a₀ d m

private lemma cfNum_mul_add_prev (a₀ : ℤ) (d : ℕ → ℕ) (k : ℕ) :
    cfNum a₀ d k * (d (k + 1) : ℤ) + cfNumPrev a₀ d k = cfNum a₀ d (k + 1) := by
  cases k with | zero => simp | succ m => rw [cfNumPrev_succ, ← cfNum_def, cfNum_add_two]; ring
private lemma cfDen_mul_add_prev (d : ℕ → ℕ) (k : ℕ) :
    cfDen d k * (d (k + 1) : ℤ) + cfDenPrev' d k = cfDen d (k + 1) := by
  cases k with | zero => simp | succ m => rw [cfDenPrev'_succ, ← cfDen_def, cfDen_add_two]; ring
private lemma cfNum_eq_add_cfNumSeq (a₀ : ℤ) {d : ℕ → ℕ} (hd0 : d 0 = 0) (k : ℕ) :
    cfNum a₀ d k = a₀ * cfDen d k + (GenContFract.cfNumSeq d k : ℤ) := by
  rw [cfNum_def, GenContFract.cfNumSeqInt_def, cfDen_def, GenContFract.cfNumSeq_def, hd0,
    zero_mul, zero_add]

/-- A natural index `k` is valid for the regular continued fraction of `x` if all partial
quotients `d₁, …, dₖ` are at least `1`. -/
def IsValidCFIndex (x : ℝ) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → 1 ≤ GenContFract.cfDigit (Int.fract x) j

theorem isValidCFIndex_def (x : ℝ) (k : ℕ) :
    IsValidCFIndex x k ↔ ∀ j, 1 ≤ j → j ≤ k → 1 ≤ GenContFract.cfDigit (Int.fract x) j :=
  Iff.rfl
@[simp] theorem isValidCFIndex_zero (x : ℝ) : IsValidCFIndex x 0 := fun _ h1 h2 ↦ by omega
theorem isValidCFIndex_mono {x : ℝ} {m k : ℕ} (hmk : m ≤ k) (hk : IsValidCFIndex x k) :
    IsValidCFIndex x m := fun j hj1 hjm ↦ hk j hj1 (hjm.trans hmk)

theorem isValidCFIndex_iff_zero_or (x : ℝ) (k : ℕ) :
    IsValidCFIndex x k ↔ k = 0 ∨ 1 ≤ GenContFract.cfDigit (Int.fract x) k := by
  refine ⟨fun h ↦ if hk : k = 0 then Or.inl hk else Or.inr (h k (by omega) le_rfl), ?_⟩
  rintro (rfl | hk); · exact isValidCFIndex_zero x
  rcases k with _ | m; · exact isValidCFIndex_zero x
  have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hm_pos := (GenContFract.one_le_cfDigit_succ_iff hIco m).mp hk
  intro j hj1 hjm; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [GenContFract.one_le_cfDigit_succ_iff hIco i]
  refine lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hIco i).1 fun h0 ↦ ?_
  have hz := congrArg (GenContFract.gaussMap^[m - i]) h0.symm
  rw [← Function.iterate_add_apply, show m - i + i = m by omega,
    Function.iterate_fixed GenContFract.gaussMap_zero] at hz
  linarith

private lemma cfDen_pos_of_valid {x : ℝ} {k : ℕ} (hk : IsValidCFIndex x k) :
    1 ≤ cfDen (GenContFract.cfDigit (Int.fract x)) k := by
  rw [cfDen_def]; exact_mod_cast GenContFract.one_le_cfDenSeq hk
private lemma cfDen_pos_real {x : ℝ} {k : ℕ} (hk : IsValidCFIndex x k) :
    (0 : ℝ) < cfDen (GenContFract.cfDigit (Int.fract x)) k := by
  have := cfDen_pos_of_valid hk; exact_mod_cast (by omega : (0 : ℤ) < _)
private lemma cfDenPrev'_nonneg (d : ℕ → ℕ) (k : ℕ) : (0 : ℝ) ≤ cfDenPrev' d k := by
  cases k with | zero => simp | succ m => simp [Nat.cast_nonneg]

private noncomputable def cfMobiusGL (x : ℝ) (k : ℕ) : GL (Fin 2) ℤ :=
  let a₀ := ⌊x⌋; let d := GenContFract.cfDigit (Int.fract x)
  glOfMat (-cfDenPrev' d k) (cfNumPrev a₀ d k) (cfDen d k) (-cfNum a₀ d k) (by
    have h := cfNumPrev_mul_cfDen_sub a₀ d k
    rcases neg_one_pow_eq_or ℤ k with he | he <;> [right; left] <;> linarith)

private noncomputable def cfMobiusInvGL (x : ℝ) (k : ℕ) : GL (Fin 2) ℤ :=
  let a₀ := ⌊x⌋; let d := GenContFract.cfDigit (Int.fract x)
  glOfMat (cfNum a₀ d k) (cfNumPrev a₀ d k) (cfDen d k) (cfDenPrev' d k) (by
    have h := cfNumPrev_mul_cfDen_sub a₀ d k
    rcases neg_one_pow_eq_or ℤ k with he | he <;> [right; left] <;> linarith)

/-- The `k`-th Möbius transformation `γ_k` associated with the regular continued fraction of `x`,
acting as `γ_k(z) = (-q_{k-1} z + p_{k-1}) / (q_k z - p_k)`. -/
noncomputable def cfMobius (x : ℝ) (k : ℕ) : PGL2Z :=
  Matrix.ProjGenLinGroup.mk (cfMobiusGL x k)

theorem cfMobius_def (x : ℝ) (k : ℕ) :
    cfMobius x k =
      let a₀ := ⌊x⌋; let d := GenContFract.cfDigit (Int.fract x)
      Matrix.ProjGenLinGroup.mk
        (glOfMat (-cfDenPrev' d k) (cfNumPrev a₀ d k) (cfDen d k) (-cfNum a₀ d k)
          (by have h := cfNumPrev_mul_cfDen_sub a₀ d k
              rcases neg_one_pow_eq_or ℤ k with he | he <;> [right; left] <;> linarith)) := by
  rfl

private lemma cfMobius_eq_mk (x : ℝ) (k : ℕ) :
    cfMobius x k = Matrix.ProjGenLinGroup.mk (cfMobiusGL x k) := rfl

private lemma cfMobius_inv_eq (x : ℝ) (k : ℕ) :
    (cfMobius x k)⁻¹ = Matrix.ProjGenLinGroup.mk (cfMobiusInvGL x k) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [cfMobius_eq_mk, ← map_mul]
  have hcas := cfNumPrev_mul_cfDen_sub ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k
  rcases neg_one_pow_eq_or ℤ k with he | he <;>
    [refine (Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨1, ?_⟩).symm;
     refine (Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨-1, ?_⟩).symm] <;>
  · apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cfMobiusGL, cfMobiusInvGL, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.coe_scalar] <;> linarith

private lemma lt_not_cfMobius_eq {x : ℝ} {a b : ℕ} (hb : IsValidCFIndex x b) (hlt : a < b)
    (hd : cfDen (GenContFract.cfDigit (Int.fract x)) a =
      cfDen (GenContFract.cfDigit (Int.fract x)) b)
    (hp : cfDenPrev' (GenContFract.cfDigit (Int.fract x)) a =
      cfDenPrev' (GenContFract.cfDigit (Int.fract x)) b) : False := by
  cases a with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have := cfDen_pos_of_valid (isValidCFIndex_mono (Nat.le_succ m) hb)
    rw [cfDenPrev'_zero, cfDenPrev'_succ, ← cfDen_def] at hp; omega
  | succ m =>
    have := GenContFract.cfDenSeq_strictMono_of_pos hb (by omega) hlt
    rw [cfDen_def, cfDen_def] at hd; omega

theorem cfMobius_injOn (x : ℝ) : Set.InjOn (cfMobius x) {k : ℕ | IsValidCFIndex x k} := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [cfMobius_eq_mk, cfMobius_eq_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at heq
  obtain ⟨u, hu⟩ := heq
  have hd1 := cfDen_pos_of_valid hk₁; have hd2 := cfDen_pos_of_valid hk₂
  have hm10 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) hu
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [map_one, mul_one, cfMobiusGL, glOfMat_one_zero] at hm10
    have hm00 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hu
    simp only [map_one, mul_one, cfMobiusGL, glOfMat_zero_zero, neg_inj] at hm00
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd hm00 (fun hp ↦ lt_not_cfMobius_eq hk₂ hlt hm10 hp)
    · rfl
    · exact absurd hm00.symm (fun hp ↦ lt_not_cfMobius_eq hk₁ hgt hm10.symm hp)
  · simp [cfMobiusGL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar] at hm10; omega

/-- The set `Γ(x) ⊆ PGL₂(ℤ)` of Möbius transformations arising from the regular continued
fraction of `x`. -/
noncomputable def Γ_cf (x : ℝ) : Set PGL2Z :=
  Set.range fun k : {k : ℕ // IsValidCFIndex x k} ↦ cfMobius x k.1

theorem mem_Γ_cf_iff (x : ℝ) (γ : PGL2Z) :
    γ ∈ Γ_cf x ↔ ∃ k : ℕ, IsValidCFIndex x k ∧ cfMobius x k = γ := by simp [Γ_cf]

/-- Bengoechea's admissibility condition on `(S, γ) ∈ S_D^{Sim} × Γ(x)` at `x`:
`S(γ(∞)) < 0 < S(⌊γ(x)⌋)`, with the terminal convention when `γ(x) = ∞`. -/
def IsBengoecheaAdmissible (x : ℝ) (S : BinaryQuadraticForm ℤ) (γ : PGL2Z) : Prop :=
  ∃ k : ℕ, IsValidCFIndex x k ∧ γ = cfMobius x k ∧ (pglBQFAction γ S).a < 0 ∧
    ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
        (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) = 0 ∨
      0 < quadFun S
        (⌊(-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x +
            (cfNumPrev ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)) /
          ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
            (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ))⌋ : ℝ))

theorem isBengoecheaAdmissible_def (x : ℝ) (S : BinaryQuadraticForm ℤ) (γ : PGL2Z) :
    IsBengoecheaAdmissible x S γ ↔
      ∃ k : ℕ, IsValidCFIndex x k ∧ γ = cfMobius x k ∧ (pglBQFAction γ S).a < 0 ∧
        ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
            (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) = 0 ∨
          0 < quadFun S
            (⌊(-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x +
                (cfNumPrev ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)) /
              ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
                (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ))⌋ : ℝ)) := Iff.rfl

/-- Type of Bengoechea-admissible pairs `(S, γ) ∈ S_D^{Sim} × Γ(x)`. -/
abbrev BengoecheaAdmissible (D : ℤ) (x : ℝ) : Type :=
  {p : bengoecheaSim D × Γ_cf x // IsBengoecheaAdmissible x p.1.1 p.2.1}

private noncomputable def cfC (x : ℝ) (k : ℕ) : ℝ :=
  (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) /
    (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ)

private lemma cfC_def (x : ℝ) (k : ℕ) : cfC x k =
    (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) /
      (cfDen (GenContFract.cfDigit (Int.fract x)) k) := rfl

private noncomputable def cfRem (x : ℝ) (k : ℕ) : ℝ :=
  (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
    (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)

private lemma cfRem_def (x : ℝ) (k : ℕ) : cfRem x k =
    (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
      (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) := rfl

private lemma pglBQFAction_cfMobius_a (x : ℝ) (S : BinaryQuadraticForm ℤ) {k : ℕ}
    (hk : IsValidCFIndex x k) :
    ((pglBQFAction (cfMobius x k) S).a : ℝ) =
      (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) ^ 2 *
        quadFun S (-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) /
          (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ)) := by
  have hne : cfDen (GenContFract.cfDigit (Int.fract x)) k ≠ 0 :=
    Int.cast_ne_zero.mp (cfDen_pos_real hk).ne'
  rw [← pglAsymp_quadFun, cfMobius_eq_mk, pglAsymp_mk, glAsymp_def]; simp [cfMobiusGL, hne]

private lemma pglBQFAction_cfMobius_inv_a (x : ℝ) (R : BinaryQuadraticForm ℤ) {k : ℕ}
    (hk : IsValidCFIndex x k) :
    ((pglBQFAction (cfMobius x k)⁻¹ R).a : ℝ) =
      (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) ^ 2 * quadFun R (cfC x k) := by
  have hne : cfDen (GenContFract.cfDigit (Int.fract x)) k ≠ 0 :=
    Int.cast_ne_zero.mp (cfDen_pos_real hk).ne'
  rw [← pglAsymp_quadFun, cfMobius_inv_eq, pglAsymp_mk, glAsymp_def, cfC_def]
  simp [cfMobiusInvGL, hne]

private lemma pglBQFAction_cfMobius_inv_c_zero (x : ℝ) (R : BinaryQuadraticForm ℤ) :
    (pglBQFAction (cfMobius x 0)⁻¹ R).c = R.a := by
  apply Int.cast_injective (α := ℝ)
  rw [show ((pglBQFAction (cfMobius x 0)⁻¹ R).c : ℝ) =
        pglAction 1 (quadFun R) (R.a : ℝ) (cfMobius x 0)⁻¹ 0 from
      by rw [pglAction_quadFun]; simp [quadFun_def], cfMobius_inv_eq, pglAction_mk_of_eq] <;>
    simp [cfMobiusInvGL]

private lemma pglBQFAction_cfMobius_inv_c_succ (x : ℝ) (R : BinaryQuadraticForm ℤ) {k : ℕ}
    (hk : IsValidCFIndex x k) :
    ((pglBQFAction (cfMobius x (k + 1))⁻¹ R).c : ℝ) =
      (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) ^ 2 * quadFun R (cfC x k) := by
  rw [show ((pglBQFAction (cfMobius x (k + 1))⁻¹ R).c : ℝ) =
        pglAction 1 (quadFun R) (R.a : ℝ) (cfMobius x (k + 1))⁻¹ 0 from
      by rw [pglAction_quadFun]; simp [quadFun_def], cfMobius_inv_eq, pglAction_mk_of_ne]
  · simp [cfMobiusInvGL, ← cfNum_def, ← cfDen_def, cfC_def]
  · simp [cfMobiusInvGL, ← cfDen_def, (cfDen_pos_real hk).ne']

private lemma quadFun_pglBQFAction_cfMobius_inv_digit (x : ℝ) (R : BinaryQuadraticForm ℤ) {k : ℕ}
    (hk1 : IsValidCFIndex x (k + 1)) :
    quadFun (pglBQFAction (cfMobius x k)⁻¹ R)
        (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ) =
      (cfDen (GenContFract.cfDigit (Int.fract x)) (k + 1) : ℝ) ^ 2 *
        quadFun R (cfC x (k + 1)) := by
  set a₀ := ⌊x⌋; set d := GenContFract.cfDigit (Int.fract x)
  have hnum : (cfNum a₀ d k : ℝ) * (d (k + 1) : ℝ) + (cfNumPrev a₀ d k : ℝ) =
      (cfNum a₀ d (k + 1) : ℝ) := by exact_mod_cast cfNum_mul_add_prev a₀ d k
  have hden : (cfDen d k : ℝ) * (d (k + 1) : ℝ) + (cfDenPrev' d k : ℝ) =
      (cfDen d (k + 1) : ℝ) := by exact_mod_cast cfDen_mul_add_prev d k
  rw [← pglAction_quadFun, cfMobius_inv_eq, pglAction_mk_of_ne]
  · simp only [cfMobiusInvGL, glOfMat_zero_zero, glOfMat_zero_one, glOfMat_one_zero,
      glOfMat_one_one, pow_mul, pow_one]; rw [hnum, hden, cfC_def]
  · simp only [cfMobiusInvGL, glOfMat_one_zero, glOfMat_one_one]; rw [hden]
    exact (cfDen_pos_real hk1).ne'

private lemma x_eq_cfMobius_gaussMap (x : ℝ) {k : ℕ} (hk : IsValidCFIndex x k) :
    x = ((cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) +
          GenContFract.gaussMap^[k] (Int.fract x) *
            (cfNumPrev ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)) /
        ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) +
          GenContFract.gaussMap^[k] (Int.fract x) *
            (cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ)) := by
  have hx_split : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  cases k with
  | zero =>
    simp only [Function.iterate_zero_apply, cfNum_zero, cfDen_zero, cfNumPrev_zero,
      cfDenPrev'_zero, Int.cast_one, Int.cast_zero, mul_zero, add_zero, div_one, mul_one]
    exact hx_split
  | succ m =>
    have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hmob := GenContFract.eq_mobius_gaussMap hIco (n := m + 1) (by omega) hk
    rw [Nat.add_sub_cancel] at hmob
    set d := GenContFract.cfDigit (Int.fract x)
    have hden_pos : (0 : ℝ) < (GenContFract.cfDenSeq d (m + 1) : ℝ) +
        GenContFract.gaussMap^[m + 1] (Int.fract x) * (GenContFract.cfDenSeq d m : ℝ) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hk))
        (mul_nonneg (GenContFract.iterate_gaussMap_mem_Ico hIco (m + 1)).1 (Nat.cast_nonneg _))
    conv_lhs => rw [hx_split, hmob]
    rw [cfNumPrev_succ, cfDenPrev'_succ,
      cfNum_eq_add_cfNumSeq ⌊x⌋ (GenContFract.cfDigit_zero (Int.fract x)) (m + 1),
      ← cfNum_def, cfNum_eq_add_cfNumSeq ⌊x⌋ (GenContFract.cfDigit_zero (Int.fract x)) m,
      cfDen_def, cfDen_def]
    dsimp only [d] at *; push_cast; field_simp [hden_pos.ne']; ring

private lemma cf_mobius_num_den_alg {p p' q q' t e x : ℝ}
    (hx : x = (p + t * p') / (q + t * q')) (hden : q + t * q' ≠ 0) (hcas : p' * q - p * q' = e) :
    (q * x - p = e * t / (q + t * q')) ∧ (-q' * x + p' = e / (q + t * q')) := by
  have hden' : q + q' * t ≠ 0 := fun h ↦ hden (by linear_combination h)
  exact ⟨by rw [hx]; field_simp [hden]; linear_combination t * hcas,
    by rw [hx]; field_simp [hden']; linear_combination hcas⟩

private lemma cfMobius_den_num_eq_gaussMap (x : ℝ) {k : ℕ} (hk : IsValidCFIndex x k) :
    let d := GenContFract.cfDigit (Int.fract x)
    let den := (cfDen d k : ℝ) + GenContFract.gaussMap^[k] (Int.fract x) * (cfDenPrev' d k : ℝ)
    0 < den ∧ (cfRem x k = (-1 : ℝ) ^ k * GenContFract.gaussMap^[k] (Int.fract x) / den) ∧
      (-(cfDenPrev' d k : ℝ) * x + (cfNumPrev ⌊x⌋ d k : ℝ) = (-1 : ℝ) ^ k / den) := by
  set d := GenContFract.cfDigit (Int.fract x)
  have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hden_pos : 0 < (cfDen d k : ℝ) + GenContFract.gaussMap^[k] (Int.fract x) *
      (cfDenPrev' d k : ℝ) := add_pos_of_pos_of_nonneg (cfDen_pos_real hk)
    (mul_nonneg (GenContFract.iterate_gaussMap_mem_Ico hIco k).1 (cfDenPrev'_nonneg _ k))
  have hcas : (cfNumPrev ⌊x⌋ d k : ℝ) * (cfDen d k : ℝ) -
      (cfNum ⌊x⌋ d k : ℝ) * (cfDenPrev' d k : ℝ) = (-1 : ℝ) ^ k := by
    exact_mod_cast cfNumPrev_mul_cfDen_sub ⌊x⌋ d k
  rw [cfRem_def]
  exact ⟨hden_pos, cf_mobius_num_den_alg (x_eq_cfMobius_gaussMap x hk) hden_pos.ne' hcas⟩

private lemma cfMobius_apply_eq_inv_gaussMap (x : ℝ) {k : ℕ} (hk : IsValidCFIndex x k)
    (hne : cfRem x k ≠ 0) :
    0 < GenContFract.gaussMap^[k] (Int.fract x) ∧
      1 ≤ GenContFract.cfDigit (Int.fract x) (k + 1) ∧
      (-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x +
          (cfNumPrev ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)) / cfRem x k =
        (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ) +
          GenContFract.gaussMap^[k + 1] (Int.fract x) := by
  have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  obtain ⟨hden_pos, hden_eq, hnum_eq⟩ := cfMobius_den_num_eq_gaussMap x hk
  have ht_pos : 0 < GenContFract.gaussMap^[k] (Int.fract x) :=
    lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hIco k).1
      fun h0 ↦ hne (by rw [hden_eq, ← h0, mul_zero, zero_div])
  have hratio : (-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x +
        (cfNumPrev ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ)) / cfRem x k =
      (GenContFract.gaussMap^[k] (Int.fract x))⁻¹ := by
    rw [hnum_eq, hden_eq]
    field_simp [hden_pos.ne', pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0), ht_pos.ne']
  refine ⟨ht_pos, (GenContFract.one_le_cfDigit_succ_iff hIco k).mpr ht_pos, hratio.trans ?_⟩
  rw [GenContFract.inv_eq_gaussDigit_add_gaussMap _, ← GenContFract.cfDigit_succ_cast_real hIco k,
    Function.iterate_succ_apply']

theorem isBengoecheaAdmissible_cfMobius_iff (x : ℝ) (S : BinaryQuadraticForm ℤ)
    {k : ℕ} (hk : IsValidCFIndex x k) :
    IsBengoecheaAdmissible x S (cfMobius x k) ↔
      quadFun S (-(cfDenPrev' (GenContFract.cfDigit (Int.fract x)) k : ℝ) /
        (cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ)) < 0 ∧
      ((cfDen (GenContFract.cfDigit (Int.fract x)) k : ℝ) * x -
          (cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k : ℝ) = 0 ∨
        0 < quadFun S (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ)) := by
  set d := GenContFract.cfDigit (Int.fract x)
  have ha_iff : (pglBQFAction (cfMobius x k) S).a < 0 ↔
      quadFun S (-(cfDenPrev' d k : ℝ) / (cfDen d k : ℝ)) < 0 := by
    have hq := sq_pos_of_pos (cfDen_pos_real hk)
    rw [← Int.cast_lt (R := ℝ), Int.cast_zero, pglBQFAction_cfMobius_a x S hk]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hq h⟩
  have hterm_iff : (cfRem x k = 0 ∨ 0 < quadFun S (⌊(-(cfDenPrev' d k : ℝ) * x +
        (cfNumPrev ⌊x⌋ d k : ℝ)) / cfRem x k⌋ : ℝ)) ↔
      (cfRem x k = 0 ∨ 0 < quadFun S (d (k + 1) : ℝ)) := by
    by_cases hz : cfRem x k = 0; · simp [hz]
    simp only [hz, false_or]
    have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hfl : ⌊(-(cfDenPrev' d k : ℝ) * x + (cfNumPrev ⌊x⌋ d k : ℝ)) / cfRem x k⌋ =
        (d (k + 1) : ℤ) := by
      rw [(cfMobius_apply_eq_inv_gaussMap x hk hz).2.2, ← Int.cast_natCast (R := ℝ),
        Int.floor_intCast_add,
        Int.floor_eq_zero_iff.mpr (GenContFract.iterate_gaussMap_mem_Ico hIco (k + 1)), add_zero]
    rw [hfl, Int.cast_natCast]
  refine ⟨fun ⟨j, hj, hj_eq, hja, hterm⟩ ↦ ?_, fun ⟨ha, hterm⟩ ↦ ⟨k, hk, rfl, ha_iff.mpr ha,
    by rw [← cfRem_def]; exact hterm_iff.mpr (by rwa [← cfRem_def] at hterm)⟩⟩
  obtain rfl := cfMobius_injOn x hj hk hj_eq.symm
  exact ⟨ha_iff.mp hja, by rw [← cfRem_def]; exact hterm_iff.mp (by rwa [← cfRem_def] at hterm)⟩

private lemma conv_two_step_lt (x : ℝ) {n : ℕ} (hn : IsValidCFIndex x (n + 2)) :
    (Even n → cfC x n < cfC x (n + 2)) ∧ (Odd n → cfC x (n + 2) < cfC x n) := by
  set d := GenContFract.cfDigit (Int.fract x)
  have hdiff := GenContFract.cfNumSeqInt_div_sub_add_two ⌊x⌋ (a := d) (n := n) hn
  simp_rw [show ∀ j, (GenContFract.cfNumSeqInt ⌊x⌋ d j : ℝ) / GenContFract.cfDenSeq d j =
    cfC x j from fun j ↦ by rw [cfC_def, cfNum_def, cfDen_def, Int.cast_natCast]] at hdiff
  have hpos : (0 : ℝ) < (d (n + 2) : ℝ) / ((GenContFract.cfDenSeq d (n + 2) : ℝ) *
      (GenContFract.cfDenSeq d n : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (hn (n + 2) (by omega) le_rfl)) (mul_pos (Nat.cast_pos.mpr
      (GenContFract.cfDenSeq_pos hn)) (Nat.cast_pos.mpr
      (GenContFract.cfDenSeq_pos (isValidCFIndex_mono (by omega) hn))))
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · rw [pow_succ, he.neg_one_pow, mul_neg_one, neg_one_mul, neg_div] at hdiff; linarith
  · rw [pow_succ, ho.neg_one_pow, mul_neg_one, neg_neg, one_mul] at hdiff; linarith

private lemma conv_even_mono (x : ℝ) {k m : ℕ} (hk : Even k) (hm : Even m) (hkm : k ≤ m)
    (hvalid : IsValidCFIndex x m) : cfC x k ≤ cfC x m := by
  obtain ⟨s, rfl⟩ : ∃ s, m = k + 2 * s :=
    ⟨(m - k) / 2, by obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hm; omega⟩
  induction s with
  | zero => simp
  | succ t ih => exact (ih (hk.add (even_two_mul t)) (by omega) (isValidCFIndex_mono (by omega)
      hvalid)).trans ((conv_two_step_lt x (n := k + 2 * t) hvalid).1 (hk.add (even_two_mul t))).le

private lemma conv_odd_anti (x : ℝ) {k m : ℕ} (hk : Odd k) (hm : Odd m) (hkm : k ≤ m)
    (hvalid : IsValidCFIndex x m) : cfC x m ≤ cfC x k := by
  obtain ⟨s, rfl⟩ : ∃ s, m = k + 2 * s :=
    ⟨(m - k) / 2, by obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hm; omega⟩
  induction s with
  | zero => simp
  | succ t ih =>
    exact ((conv_two_step_lt x (n := k + 2 * t) hvalid).2
      (hk.add_even (even_two_mul t))).le.trans
      (ih (hk.add_even (even_two_mul t)) (by omega) (isValidCFIndex_mono (by omega) hvalid))

private lemma conv_bracket_x (x : ℝ) {j : ℕ} (hj : IsValidCFIndex x j) :
    (Even j → cfC x j ≤ x) ∧ (Odd j → x ≤ cfC x j) := by
  set d := GenContFract.cfDigit (Int.fract x)
  have ht0 := (GenContFract.iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ j).1
  have hq_pos := cfDen_pos_real hj; obtain ⟨hden_pos, h1, _⟩ := cfMobius_den_num_eq_gaussMap x hj
  have hdiff : x - cfC x j = (-1 : ℝ) ^ j * GenContFract.gaussMap^[j] (Int.fract x) /
      ((cfDen d j : ℝ) * ((cfDen d j : ℝ) +
        GenContFract.gaussMap^[j] (Int.fract x) * (cfDenPrev' d j : ℝ))) := by
    rw [show x - cfC x j = cfRem x j / (cfDen d j : ℝ) from by
      rw [cfC_def, cfRem_def]; dsimp only [d]; field_simp [hq_pos.ne'], h1, div_div]; ring
  have hnn := div_nonneg ht0 (mul_pos hq_pos hden_pos).le
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · linarith [show 0 ≤ x - cfC x j by rw [hdiff, he.neg_one_pow, one_mul]; exact hnn]
  · linarith [show x - cfC x j ≤ 0 by
      rw [hdiff, ho.neg_one_pow, neg_one_mul, neg_div]; exact neg_nonpos.mpr hnn]

private lemma gaussMap_eq_zero_of_cfRem_zero {x : ℝ} {k : ℕ} (hk : IsValidCFIndex x k)
    (hterm : cfRem x k = 0) : GenContFract.gaussMap^[k] (Int.fract x) = 0 := by
  obtain ⟨hden_pos, hden, _⟩ := cfMobius_den_num_eq_gaussMap x hk
  rw [hterm, eq_comm, div_eq_zero_iff] at hden
  rcases hden with hnum | hden0
  · exact (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero k (by norm_num))
  · linarith

private lemma tail_in_Ioo_of_adj {x α β : ℝ} {k : ℕ} (hk : IsValidCFIndex x k)
    (hck : cfC x k ∈ Set.Ioo α β)
    (hnext : cfRem x k = 0 ∨ (IsValidCFIndex x (k + 1) ∧ cfC x (k + 1) ∈ Set.Ioo α β)) :
    ∀ m : ℕ, IsValidCFIndex x m → k ≤ m → cfC x m ∈ Set.Ioo α β := by
  intro m hm hkm
  rcases hnext with hterm | ⟨hk1, hck1⟩
  · have ht0 := gaussMap_eq_zero_of_cfRem_zero hk hterm
    have hnot : ¬ IsValidCFIndex x (k + 1) := fun hk1 ↦ by
      have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      linarith [(GenContFract.one_le_cfDigit_succ_iff hIco k).mp (hk1 (k + 1) (by omega) le_rfl)]
    obtain rfl : m = k := by by_contra hne; exact hnot (isValidCFIndex_mono (by omega) hm)
    exact hck
  · by_cases hmk : m = k; · subst hmk; exact hck
    have hkm1 : k + 1 ≤ m := by omega
    rcases Nat.even_or_odd k with hek | hok <;> rcases Nat.even_or_odd m with hem | hom
    · exact ⟨hck.1.trans_le (conv_even_mono x hek hem hkm hm),
        (((conv_bracket_x x hm).1 hem).trans ((conv_bracket_x x hk1).2 hek.add_one)).trans_lt
          hck1.2⟩
    · exact ⟨(hck.1.trans_le ((conv_bracket_x x hk).1 hek)).trans_le
          ((conv_bracket_x x hm).2 hom),
        (conv_odd_anti x hek.add_one hom hkm1 hm).trans_lt hck1.2⟩
    · exact ⟨hck1.1.trans_le (conv_even_mono x hok.add_one hem hkm1 hm),
        (((conv_bracket_x x hm).1 hem).trans ((conv_bracket_x x hk).2 hok)).trans_lt hck.2⟩
    · exact ⟨(hck1.1.trans_le ((conv_bracket_x x hk1).1 hok.add_one)).trans_le
        ((conv_bracket_x x hm).2 hom), (conv_odd_anti x hok hom hkm hm).trans_lt hck.2⟩

private lemma exists_tail_in_Ioo {x α β : ℝ} (hx : x ∈ Set.Ioo α β) :
    ∃ k : ℕ, IsValidCFIndex x k ∧
      ∀ m : ℕ, IsValidCFIndex x m → k ≤ m → cfC x m ∈ Set.Ioo α β := by
  set d := GenContFract.cfDigit (Int.fract x)
  have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  by_cases hall : ∀ n, 1 ≤ n → 1 ≤ d n
  · have hconv : cfC x = GenContFract.finEvalInt ⌊x⌋ d := funext fun m ↦ by
      rw [cfC_def, cfNum_def, cfDen_def,
        GenContFract.finEvalInt_eq_div ⌊x⌋ (fun j hj _ ↦ hall j hj)]; push_cast; rfl
    have hx_inf : x = GenContFract.infEvalInt ⌊x⌋ d := by
      conv_lhs =>
        rw [← Int.floor_add_fract x, GenContFract.eq_infEvalInt_of_one_le_cfDigit hIco hall]
      rw [GenContFract.infEvalInt_eq_add ⌊x⌋ hall]
    have hlim : Tendsto (cfC x) atTop (𝓝 x) := by
      have h := GenContFract.tendsto_finEvalInt ⌊x⌋ hall; rwa [← hconv, ← hx_inf] at h
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim (isOpen_Ioo.mem_nhds hx))
    exact ⟨K, fun j hj _ ↦ hall j hj, fun m _ hm ↦ hK m hm⟩
  · push Not at hall; obtain ⟨n, hn1, hn0⟩ := hall
    have hex : ∃ N : ℕ, GenContFract.gaussMap^[N] (Int.fract x) = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      have hnot : ¬ 1 ≤ d (r + 1) := by omega
      rw [GenContFract.one_le_cfDigit_succ_iff hIco r] at hnot
      exact ⟨r, le_antisymm (not_lt.mp hnot) (GenContFract.iterate_gaussMap_mem_Ico hIco r).1⟩
    classical
    let N := Nat.find hex
    have hN_valid : IsValidCFIndex x N := fun j hj1 hjN ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [GenContFract.one_le_cfDigit_succ_iff hIco i]
      exact lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hIco i).1
        (Ne.symm (Nat.find_min hex (m := i) (by omega)))
    have hN_eq : cfC x N = x := by
      have h := (x_eq_cfMobius_gaussMap x hN_valid).symm
      rw [Nat.find_spec hex] at h; simpa [cfC_def] using h
    refine ⟨N, hN_valid, fun m hm hNm ↦ ?_⟩
    have hm_le : m ≤ N := by
      by_contra hgt
      linarith [(GenContFract.one_le_cfDigit_succ_iff hIco N).mp
        (hm (N + 1) (by omega) (by omega)), Nat.find_spec hex]
    obtain rfl : m = N := le_antisymm hm_le hNm; rwa [hN_eq]

private theorem bengoechea_index_unique {x α β : ℝ} (hx : x ∈ Set.Ioo α β) :
    ∃! k : ℕ, IsValidCFIndex x k ∧ (k = 0 ∨ cfC x (k - 1) ∉ Set.Ioo α β) ∧
      cfC x k ∈ Set.Ioo α β ∧
      (cfRem x k = 0 ∨ (IsValidCFIndex x (k + 1) ∧ cfC x (k + 1) ∈ Set.Ioo α β)) := by
  classical
  have hex := exists_tail_in_Ioo hx
  let kstar : ℕ := Nat.find hex; have hkstar := Nat.find_spec hex
  refine ⟨kstar, ⟨hkstar.1, ?_, hkstar.2 kstar hkstar.1 le_rfl, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos kstar with hk0 | hkpos; · exact Or.inl hk0
    right; intro hmem
    exact Nat.find_min hex (m := kstar - 1) (by omega)
      ⟨isValidCFIndex_mono (by omega) hkstar.1,
        fun r hr hmr ↦ if hrm : r = kstar - 1 then hrm ▸ hmem else hkstar.2 r hr (by omega)⟩
  · by_cases hz : cfRem x kstar = 0; · exact Or.inl hz
    right; have hd1 := (cfMobius_apply_eq_inv_gaussMap x hkstar.1 hz).2.1
    have hk1 : IsValidCFIndex x (kstar + 1) := fun j hj1 hjk ↦
      if hj : j = kstar + 1 then hj ▸ hd1 else hkstar.1 j hj1 (by omega)
    exact ⟨hk1, hkstar.2 (kstar + 1) hk1 (by omega)⟩
  · rintro k ⟨hk_valid, hprev, hck, hnext⟩
    have hkstar_le := Nat.find_min' hex ⟨hk_valid, tail_in_Ioo_of_adj hk_valid hck hnext⟩
    by_contra hne; have hlt : kstar < k := lt_of_le_of_ne hkstar_le (Ne.symm hne)
    rcases hprev with rfl | hnot_prev
    · exact absurd hlt (Nat.not_lt_zero kstar)
    · exact hnot_prev (hkstar.2 (k - 1) (isValidCFIndex_mono (by omega) hk_valid) (by omega))

private lemma bengoechea_forward_quadFun_pos (S : BinaryQuadraticForm ℤ)
    (hSa : 0 < S.a) (hSc : S.c < 0) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hSu : 0 < quadFun S u) : 0 < quadFun S v := by
  have hid : u * quadFun S v = v * quadFun S u + (v - u) * ((S.a : ℝ) * u * v - (S.c : ℝ)) := by
    rw [quadFun_def, quadFun_def]; ring
  have ha0 : (0 : ℝ) < S.a := by exact_mod_cast hSa
  have hc0 : (S.c : ℝ) < 0 := by exact_mod_cast hSc
  have h2 : 0 ≤ (v - u) * ((S.a : ℝ) * u * v - (S.c : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr huv) (by linarith [mul_pos (mul_pos ha0 hu) (hu.trans_le huv)])
  exact (mul_pos_iff_of_pos_left hu).mp (by linarith [mul_pos (hu.trans_le huv) hSu])

private lemma bengoechea_toFun_mem {D : ℤ} (x : ℝ) (p : BengoecheaAdmissible D x) :
    (pglBQFAction p.1.2.1 p.1.1.1).discrim = D ∧
      (pglBQFAction p.1.2.1 p.1.1.1).a < 0 ∧
      0 < quadFun (pglBQFAction p.1.2.1 p.1.1.1) x := by
  have hS := (mem_bengoecheaSim_iff D p.1.1.1).mp p.1.1.2
  obtain ⟨k, hk_valid, hγ_eq, hRa, _⟩ := (isBengoecheaAdmissible_def x _ _).mp p.2
  refine ⟨(discrim_pglBQFAction p.1.2.1 p.1.1.1).trans hS.1, hRa, ?_⟩
  set d := GenContFract.cfDigit (Int.fract x)
  have hq : (cfDen d k : ℝ) ≠ 0 := (cfDen_pos_real hk_valid).ne'
  have hmat : (((cfMobiusGL x k : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      (((cfMobiusGL x k : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) = cfRem x k := by
    simp [cfMobiusGL, cfRem_def]; ring
  rw [← pglAction_quadFun, hγ_eq, cfMobius_eq_mk]
  by_cases hz : cfRem x k = 0
  · rw [pglAction_mk_of_eq 1 (quadFun p.1.1.1) (p.1.1.1.a : ℝ) _ (by rw [hmat, hz])]
    simp only [cfMobiusGL, glOfMat_one_zero, pow_mul, pow_one]
    exact div_pos (by exact_mod_cast hS.2.2) (sq_pos_of_ne_zero hq)
  · have hSu : 0 < quadFun p.1.1.1 (d (k + 1) : ℝ) :=
      ((isBengoecheaAdmissible_cfMobius_iff x p.1.1.1 hk_valid).mp
        (hγ_eq ▸ p.2)).2.resolve_left (by rwa [← cfRem_def])
    have hgm := cfMobius_apply_eq_inv_gaussMap x hk_valid hz
    have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hSv : 0 < quadFun p.1.1.1
        ((-(cfDenPrev' d k : ℝ) * x + (cfNumPrev ⌊x⌋ d k : ℝ)) / cfRem x k) := by
      rw [hgm.2.2]
      exact bengoechea_forward_quadFun_pos p.1.1.1 hS.2.2 hS.2.1 (Nat.cast_pos.mpr hgm.2.1)
        (le_add_of_nonneg_right (GenContFract.iterate_gaussMap_mem_Ico hIco (k + 1)).1) hSu
    rw [pglAction_mk_of_ne 1 (quadFun p.1.1.1) (p.1.1.1.a : ℝ) _ (by rwa [hmat])]
    simp only [cfMobiusGL, glOfMat_zero_zero, glOfMat_zero_one, glOfMat_one_zero,
      glOfMat_one_one, Int.cast_neg, mul_one]
    rw [show (cfDen d k : ℝ) * x + -(cfNum ⌊x⌋ d k : ℝ) = cfRem x k from by
      dsimp only [d]; rw [cfRem_def]; ring]
    exact mul_pos (sq_pos_of_ne_zero hz) hSv

private lemma bengoecheaInvFun_mem_and_adm {D : ℤ} (x : ℝ) (R : BengoecheaTarget D x)
    (hR : IsTwoRootPiecewisePoly 1 (quadFun R.1)) {k : ℕ}
    (hk_spec : IsValidCFIndex x k ∧ (k = 0 ∨ cfC x (k - 1) ∉ Set.Ioo hR.alpha hR.beta) ∧
      cfC x k ∈ Set.Ioo hR.alpha hR.beta ∧
      (cfRem x k = 0 ∨ (IsValidCFIndex x (k + 1) ∧ cfC x (k + 1) ∈ Set.Ioo hR.alpha hR.beta))) :
    pglBQFAction (cfMobius x k)⁻¹ R.1 ∈ bengoecheaSim D ∧ cfMobius x k ∈ Γ_cf x ∧
      IsBengoecheaAdmissible x (pglBQFAction (cfMobius x k)⁻¹ R.1) (cfMobius x k) := by
  set γ := cfMobius x k; set S := pglBQFAction γ⁻¹ R.1
  have hact_R : pglBQFAction γ S = R.1 := by
    dsimp [S]; rw [← pglBQFAction_mul, inv_mul_cancel, pglBQFAction_one]
  have hSa : 0 < S.a := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_zero, pglBQFAction_cfMobius_inv_a x R.1 hk_spec.1]
    exact mul_pos (sq_pos_of_pos (cfDen_pos_real hk_spec.1)) ((hR.pos_iff _).mpr hk_spec.2.2.1)
  have hSc : S.c < 0 := by
    cases k with
    | zero => dsimp [S, γ]; rw [pglBQFAction_cfMobius_inv_c_zero]; exact R.2.2.1
    | succ m =>
      have hm_valid : IsValidCFIndex x m := isValidCFIndex_mono (by omega) hk_spec.1
      have hnot : cfC x m ∉ Set.Ioo hR.alpha hR.beta := by
        simpa using hk_spec.2.1.resolve_left (Nat.succ_ne_zero m)
      have hne_z : quadFun R.1 (cfC x m) ≠ 0 := by
        simpa [cfC_def] using hR.ne_zero_of_rat
          ((cfNum ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) m : ℚ) /
            (cfDen (GenContFract.cfDigit (Int.fract x)) m : ℚ))
      rw [← Int.cast_lt (R := ℝ), Int.cast_zero,
        pglBQFAction_cfMobius_inv_c_succ x R.1 hm_valid]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (cfDen_pos_real hm_valid))
        (lt_of_le_of_ne (not_lt.mp fun hp ↦ hnot ((hR.pos_iff _).mp hp)) hne_z)
  refine ⟨(mem_bengoecheaSim_iff D S).mpr ⟨(discrim_pglBQFAction γ⁻¹ R.1).trans R.2.1, hSc, hSa⟩,
    (mem_Γ_cf_iff x γ).mpr ⟨k, hk_spec.1, rfl⟩,
    (isBengoecheaAdmissible_cfMobius_iff x S hk_spec.1).mpr ⟨?_, ?_⟩⟩
  · have hr : ((pglBQFAction (cfMobius x k) S).a : ℝ) < 0 := by
      rw [show cfMobius x k = γ from rfl, hact_R]; exact_mod_cast R.2.2.1
    rw [pglBQFAction_cfMobius_a x S hk_spec.1] at hr
    nlinarith [sq_pos_of_pos (cfDen_pos_real hk_spec.1)]
  · rcases hk_spec.2.2.2 with hz | ⟨hk1, hck1⟩
    · exact Or.inl (by rwa [← cfRem_def])
    · right; dsimp [S, γ]; rw [quadFun_pglBQFAction_cfMobius_inv_digit x R.1 hk1]
      exact mul_pos (sq_pos_of_pos (cfDen_pos_real hk1)) ((hR.pos_iff _).mpr hck1)

private noncomputable def bengoecheaInvFun {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (x : ℝ) (R : BengoecheaTarget D x) : BengoecheaAdmissible D x :=
  let hR := isTwoRoot_quadFun (by rw [R.2.1]; exact hDpos) (by rw [R.2.1]; exact hDns) R.2.2.1
  let hex := bengoechea_index_unique ((hR.pos_iff x).mp R.2.2.2)
  let k := Classical.choose hex
  let h := bengoecheaInvFun_mem_and_adm x R hR (Classical.choose_spec hex).1
  ⟨(⟨pglBQFAction (cfMobius x k)⁻¹ R.1, h.1⟩, ⟨cfMobius x k, h.2.1⟩), h.2.2⟩

private lemma bengoechea_left_inv {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (x : ℝ) (p : BengoecheaAdmissible D x) :
    bengoecheaInvFun hDpos hDns x
      ⟨pglBQFAction p.1.2.1 p.1.1.1, bengoechea_toFun_mem x p⟩ = p := by
  rcases p with ⟨⟨⟨S, hS⟩, ⟨γ, hγ⟩⟩, hadm⟩
  have hS' := (mem_bengoecheaSim_iff D S).mp hS
  obtain ⟨k, hk_valid, hγ_eq, _, _⟩ := (isBengoecheaAdmissible_def x S γ).mp hadm
  let R : BengoecheaTarget D x :=
    ⟨pglBQFAction γ S, bengoechea_toFun_mem x ⟨(⟨S, hS⟩, ⟨γ, hγ⟩), hadm⟩⟩
  let hR := isTwoRoot_quadFun (by rw [R.2.1]; exact hDpos) (by rw [R.2.1]; exact hDns) R.2.2.1
  let hex := bengoechea_index_unique ((hR.pos_iff x).mp R.2.2.2)
  have hS_inv : S = pglBQFAction (cfMobius x k)⁻¹ R.1 := by
    dsimp [R]; rw [hγ_eq, ← pglBQFAction_mul, mul_inv_cancel, pglBQFAction_one]
  have huniq : k = Classical.choose hex := by
    refine (Classical.choose_spec hex).2 k ⟨hk_valid, ?_, ?_, ?_⟩
    · cases k with
      | zero => exact Or.inl rfl
      | succ m =>
        right; have hm_valid : IsValidCFIndex x m := isValidCFIndex_mono (by omega) hk_valid
        have hSc_real : (S.c : ℝ) < 0 := by exact_mod_cast hS'.2.1
        rw [hS_inv, pglBQFAction_cfMobius_inv_c_succ x R.1 hm_valid] at hSc_real
        intro hmem; simp only [Nat.add_sub_cancel] at hmem
        nlinarith [sq_pos_of_pos (cfDen_pos_real hm_valid), (hR.pos_iff _).mpr hmem]
    · have hSa_real : (0 : ℝ) < S.a := by exact_mod_cast hS'.2.2
      rw [hS_inv, pglBQFAction_cfMobius_inv_a x R.1 hk_valid] at hSa_real
      exact (hR.pos_iff _).mp (by nlinarith [sq_pos_of_pos (cfDen_pos_real hk_valid)])
    · rcases ((isBengoecheaAdmissible_cfMobius_iff x S hk_valid).mp (hγ_eq ▸ hadm)).2 with
          hz | hpos
      · exact Or.inl (by rwa [cfRem_def])
      · right
        have hne : cfRem x k ≠ 0 := fun hz' ↦ by
          have hIco : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
          have hd_nz : GenContFract.cfDigit (Int.fract x) (k + 1) ≠ 0 := fun h0 ↦ by
            have hSc_neg : quadFun S 0 < 0 := by
              rw [quadFun_def]; norm_num; exact_mod_cast hS'.2.1
            rw [h0, Nat.cast_zero] at hpos; linarith
          linarith [(GenContFract.one_le_cfDigit_succ_iff hIco k).mp (by omega),
            gaussMap_eq_zero_of_cfRem_zero hk_valid hz']
        have hd1 := (cfMobius_apply_eq_inv_gaussMap x hk_valid hne).2.1
        have hk1 : IsValidCFIndex x (k + 1) := fun j hj1 hjk ↦
          if hj : j = k + 1 then hj ▸ hd1 else hk_valid j hj1 (by omega)
        rw [hS_inv, quadFun_pglBQFAction_cfMobius_inv_digit x R.1 hk1] at hpos
        exact ⟨hk1, (hR.pos_iff _).mp (by nlinarith [sq_pos_of_pos (cfDen_pos_real hk1)])⟩
  have hγ_res : cfMobius x (Classical.choose hex) = γ := by rw [← huniq, hγ_eq]
  have hS_res : pglBQFAction (cfMobius x (Classical.choose hex))⁻¹ R.1 = S := by
    rw [← huniq, ← hS_inv]
  dsimp only [bengoecheaInvFun]; ext1; exact Prod.ext (Subtype.ext hS_res) (Subtype.ext hγ_res)

/-- **Bengoechea's bijection** between admissible pairs `(S, γ) ∈ S_D^{Sim} × Γ(x)` and integral
binary quadratic forms `R` of discriminant `D` with `R.a < 0 < R(x)`. -/
noncomputable def bengoecheaEquiv {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) (x : ℝ) :
    BengoecheaAdmissible D x ≃ BengoecheaTarget D x where
  toFun p := ⟨pglBQFAction p.1.2.1 p.1.1.1, bengoechea_toFun_mem x p⟩
  invFun := bengoecheaInvFun hDpos hDns x
  left_inv := bengoechea_left_inv hDpos hDns x
  right_inv R := by
    dsimp [bengoecheaInvFun]; ext1; dsimp only
    rw [← pglBQFAction_mul, inv_mul_cancel, pglBQFAction_one]

theorem bengoecheaEquiv_apply {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) (x : ℝ)
    (p : BengoecheaAdmissible D x) :
    (bengoecheaEquiv hDpos hDns x p).1 = pglBQFAction p.1.2.1 p.1.1.1 := by rfl

/-- Representation of `A_{m+1, D}(x)` via Bengoechea's bijection over `S_D^{Sim} × Γ(x)`. -/
theorem bengoecheaSum_eq_admissible_sum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (m : ℕ) (x : ℝ) :
    bengoecheaSum D m x =
      ∑' p : BengoecheaAdmissible D x, (quadFun (pglBQFAction p.1.2.1 p.1.1.1) x) ^ m := by
  rw [bengoecheaSum_def]
  exact ((bengoecheaEquiv hDpos hDns x).tsum_eq
    (fun R : BengoecheaTarget D x ↦ (quadFun R.1 x) ^ m)).symm

/-! ### Power-Signed Quadratic Forms and `main_coset_thm` Bridge -/

private lemma preconnected_quadFun_sign {Q : BinaryQuadraticForm ℤ}
    (hDpos : 0 < Q.discrim) (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hdisj : Disjoint I ({(isTwoRoot_quadFun hDpos hDns ha).alpha,
      (isTwoRoot_quadFun hDpos hDns ha).beta} : Set ℝ)) :
    (∀ x ∈ I, 0 ≤ quadFun Q x) ∨ (∀ x ∈ I, quadFun Q x ≤ 0) := by
  let hQ := isTwoRoot_quadFun hDpos hDns ha
  have hα : hQ.alpha ∉ I := fun h ↦ hdisj.le_bot ⟨h, by simp⟩
  have hβ : hQ.beta ∉ I := fun h ↦ hdisj.le_bot ⟨h, by simp⟩
  by_cases hex : ∃ x₀ ∈ I, x₀ ∈ Set.Ioo hQ.alpha hQ.beta
  · obtain ⟨x₀, hx₀I, hx₀⟩ := hex
    refine Or.inl fun x hx ↦ (hQ.pos_between x ⟨?_, ?_⟩).le <;> by_contra hle
    · exact hα (hI.ordConnected.out hx hx₀I ⟨not_lt.mp hle, hx₀.1.le⟩)
    · exact hβ (hI.ordConnected.out hx₀I hx ⟨hx₀.2.le, not_lt.mp hle⟩)
  · refine Or.inr fun x hx ↦ (hQ.neg_outside x fun hcc ↦ ?_).le
    rcases eq_or_lt_of_le hcc.1 with h1 | h1; · exact hα (h1 ▸ hx)
    rcases eq_or_lt_of_le hcc.2 with h2 | h2; · exact hβ (h2.symm ▸ hx)
    exact hex ⟨x, hx, h1, h2⟩

private lemma tendsto_powSign_quadFun_div_aux {Q : BinaryQuadraticForm ℤ} {m : ℕ} (hm : 1 ≤ m)
    {l : Filter ℝ} (hl_ne : ∀ᶠ x : ℝ in l, x ≠ 0)
    (ht : Tendsto (fun x ↦ quadFun Q x / x ^ 2) l (𝓝 (Q.a : ℝ))) :
    Tendsto (fun x ↦ powSign m (quadFun Q x) / x ^ (2 * m)) l (𝓝 (powSign m (Q.a : ℝ))) := by
  have hev : (fun x ↦ powSign m (quadFun Q x) / x ^ (2 * m)) =ᶠ[l]
      fun x ↦ powSign m (quadFun Q x / x ^ 2) := by
    filter_upwards [hl_ne] with x hx
    have hps := powSign_sq_mul hm x (quadFun Q x / x ^ 2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hx)] at hps
    rw [hps, mul_div_cancel_left₀ _ (pow_ne_zero (2 * m) hx)]
  exact (((continuous_powSign m).continuousAt.tendsto).comp ht).congr' hev.symm

/-- Any power-signed integral quadratic `x ↦ powSign m (quadFun Q x)` (`m ≥ 1`, `Q.a < 0`,
positive nonsquare discriminant) satisfies `IsTwoRootPiecewisePoly m`. -/
theorem isTwoRoot_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    IsTwoRootPiecewisePoly m (fun x ↦ powSign m (quadFun Q x)) := by
  let hQ := isTwoRoot_quadFun hDpos hDns ha
  have hpoly : IsPiecewisePolyDegLe (2 * m) (fun x ↦ powSign m (quadFun Q x)) := by
    rw [isPiecewisePolyDegLe_def]
    let p₀ : Polynomial ℝ := Polynomial.C (Q.c : ℝ) + Polynomial.C (Q.b : ℝ) * Polynomial.X +
      Polynomial.C (Q.a : ℝ) * Polynomial.X ^ 2
    have hp₀_deg : p₀.natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hp₀_eval : ∀ x : ℝ, p₀.eval x = quadFun Q x := fun x ↦ by simp [quadFun_def, p₀]; ring
    refine ⟨{hQ.alpha, hQ.beta}, fun I hI hdisj ↦ ?_⟩
    rcases preconnected_quadFun_sign hDpos hDns ha hI (by simpa using hdisj) with hnn | hnp
    · exact ⟨p₀ ^ m, Polynomial.natDegree_pow_le.trans (by nlinarith), fun x hx ↦ by
        simp [Polynomial.eval_pow, hp₀_eval, powSign_of_nonneg hm (hnn x hx)]⟩
    · refine ⟨Polynomial.C (-1 : ℝ) * (-p₀) ^ m, (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_neg]; nlinarith)),
        fun x hx ↦ ?_⟩
      have hps : powSign m (quadFun Q x) = -((-quadFun Q x) ^ m) := by
        rw [← neg_neg (quadFun Q x), powSign_neg, neg_neg,
          powSign_of_nonneg hm (neg_nonneg.mpr (hnp x hx))]
      simp [Polynomial.eval_pow, Polynomial.eval_neg, hp₀_eval, hps]
  refine ⟨hm, (continuous_powSign m).comp (continuous_quadFun Q), hpoly,
    ⟨hQ.alpha, hQ.beta, hQ.alpha_lt_beta, hQ.irrational_alpha, hQ.irrational_beta,
      fun x hx ↦ (powSign_pos_iff _).mpr (hQ.pos_between x hx),
      fun x hx ↦ (powSign_neg_iff _).mpr (hQ.neg_outside x hx),
      by rw [hQ.zero_alpha, powSign_zero], by rw [hQ.zero_beta, powSign_zero]⟩,
    ⟨powSign m (Q.a : ℝ), (powSign_neg_iff _).mpr (by exact_mod_cast ha),
      tendsto_powSign_quadFun_div_aux hm (eventually_ne_atTop 0)
        (quadFun_tendsto_div_pow_atTop Q),
      tendsto_powSign_quadFun_div_aux hm (eventually_ne_atBot 0)
        (quadFun_tendsto_div_pow_atBot Q)⟩⟩

theorem asympLimit_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    (isTwoRoot_powSign_quadFun hDpos hDns ha hm).asympLimit = powSign m (Q.a : ℝ) :=
  (isTwoRoot_powSign_quadFun hDpos hDns ha hm).asympLimit_eq_of_tendsto
    (tendsto_powSign_quadFun_div_aux hm (eventually_ne_atTop 0) (quadFun_tendsto_div_pow_atTop Q))

theorem pglAction_powSign_quadFun (Q : BinaryQuadraticForm ℤ) {m : ℕ} (hm : 1 ≤ m)
    (γ : PGL2Z) (x : ℝ) :
    pglAction m (fun t ↦ powSign m (quadFun Q t)) (powSign m (Q.a : ℝ)) γ x =
      powSign m (pglAction 1 (quadFun Q) (Q.a : ℝ) γ x) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  set c : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ)
  set d : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  by_cases hden : c * x + d = 0
  · have hc0 : c ≠ 0 := fun hc ↦ by
      have hd : d = 0 := by linarith [show c * x = 0 by rw [hc, zero_mul]]
      have hdet : IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) := by simp
      rw [Matrix.det_fin_two, Int.cast_eq_zero.mp hc, Int.cast_eq_zero.mp hd] at hdet
      simp at hdet
    rw [pglAction_mk_of_eq m _ _ g hden, pglAction_mk_of_eq 1 _ _ g hden]
    have hps := powSign_sq_mul hm c ((Q.a : ℝ) / c ^ 2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hc0)] at hps
    rw [mul_one, hps, mul_div_cancel_left₀ _ (pow_ne_zero (2 * m) hc0)]
  · rw [pglAction_mk_of_ne m _ _ g hden, pglAction_mk_of_ne 1 _ _ g hden]
    simp only [mul_one]; exact (powSign_sq_mul hm (c * x + d) _).symm

theorem pglAsymp_powSign_quadFun (Q : BinaryQuadraticForm ℤ) {m : ℕ} (hm : 1 ≤ m) (γ : PGL2Z) :
    pglAsymp m (fun t ↦ powSign m (quadFun Q t)) (powSign m (Q.a : ℝ)) γ =
      powSign m (pglAsymp 1 (quadFun Q) (Q.a : ℝ) γ) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [pglAsymp_mk, pglAsymp_mk, glAsymp_def, glAsymp_def]; dsimp only; split_ifs
  · rfl
  · rw [mul_one, ← powSign_sq_mul hm (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) _]

theorem epsSign_powSign_quadFun (Q : BinaryQuadraticForm ℤ) {m : ℕ} (hm : 1 ≤ m) (γ : PGL2Z) :
    epsSign m (fun t ↦ powSign m (quadFun Q t)) (powSign m (Q.a : ℝ)) γ =
      epsSign 1 (quadFun Q) (Q.a : ℝ) γ := by
  simp only [epsSign_def, pglAsymp_powSign_quadFun Q hm γ, powSign_neg_iff]

theorem normTransform_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) (γ : PGL2Z) (x : ℝ) :
    normTransform m (fun t ↦ powSign m (quadFun Q t))
        (isTwoRoot_powSign_quadFun hDpos hDns ha hm).asympLimit γ x =
      powSign m (quadFun (normBQF γ Q) x) := by
  have hnt := normTransform_quadFun hDpos hDns ha γ x
  rw [asympLimit_quadFun hDpos hDns ha, normTransform_def] at hnt
  rw [asympLimit_powSign_quadFun hDpos hDns ha hm, normTransform_def,
    epsSign_powSign_quadFun Q hm γ, pglAction_powSign_quadFun Q hm γ x, ← hnt, epsSign_def]
  split_ifs <;> simp

theorem stabSubgroup_powSign_eq {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    stabSubgroup (isTwoRoot_powSign_quadFun hDpos hDns ha hm) =
      stabSubgroup (isTwoRoot_quadFun hDpos hDns ha) := by
  ext δ; rw [mem_stabSubgroup_iff, mem_stabSubgroup_iff]
  constructor <;> intro h <;> funext x <;> have hx := congrFun h x <;>
    rw [normTransform_powSign_quadFun hDpos hDns ha hm δ x,
      normTransform_quadFun hDpos hDns ha δ x] at *
  · exact powSign_injective m hx
  · rw [hx]

private lemma surjInv_toCoset_roundtrip {r₁ r₂ : ℕ} {P₁ P₂ : ℝ → ℝ}
    (h₁ : IsTwoRootPiecewisePoly r₁ P₁) (h₂ : IsTwoRootPiecewisePoly r₂ P₂)
    (hstab : stabSubgroup h₁ = stabSubgroup h₂) (c : RightCoset h₁) :
    toCoset h₁ (Function.surjInv (toCoset_surjective h₂)
      (toCoset h₂ (Function.surjInv (toCoset_surjective h₁) c))) = c := by
  let γ := Function.surjInv (toCoset_surjective h₁) c
  have hmem := (toCoset_eq_iff h₂ (Function.surjInv (toCoset_surjective h₂) (toCoset h₂ γ)) γ).mp
    (Function.surjInv_eq (toCoset_surjective h₂) _)
  rw [← hstab] at hmem
  exact ((toCoset_eq_iff h₁ _ γ).mpr hmem).trans (Function.surjInv_eq (toCoset_surjective h₁) c)

/-- Canonical bijection between stabilizer cosets for `powSign m ∘ quadFun Q` and `quadFun Q`. -/
noncomputable def rightCosetPowSignEquiv {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    RightCoset (isTwoRoot_powSign_quadFun hDpos hDns ha hm) ≃
      RightCoset (isTwoRoot_quadFun hDpos hDns ha) where
  toFun c := toCoset (isTwoRoot_quadFun hDpos hDns ha)
    (Function.surjInv (toCoset_surjective (isTwoRoot_powSign_quadFun hDpos hDns ha hm)) c)
  invFun c := toCoset (isTwoRoot_powSign_quadFun hDpos hDns ha hm)
    (Function.surjInv (toCoset_surjective (isTwoRoot_quadFun hDpos hDns ha)) c)
  left_inv := surjInv_toCoset_roundtrip _ _ (stabSubgroup_powSign_eq hDpos hDns ha hm)
  right_inv := surjInv_toCoset_roundtrip _ _ (stabSubgroup_powSign_eq hDpos hDns ha hm).symm

@[simp]
theorem rightCosetPowSignEquiv_toCoset {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) (γ : PGL2Z) :
    rightCosetPowSignEquiv hDpos hDns ha hm
        (toCoset (isTwoRoot_powSign_quadFun hDpos hDns ha hm) γ) =
      toCoset (isTwoRoot_quadFun hDpos hDns ha) γ := by
  let hPm := isTwoRoot_powSign_quadFun hDpos hDns ha hm
  let hQ := isTwoRoot_quadFun hDpos hDns ha
  have hmem := (toCoset_eq_iff hPm _ γ).mp
    (Function.surjInv_eq (toCoset_surjective hPm) (toCoset hPm γ))
  rw [stabSubgroup_powSign_eq hDpos hDns ha hm] at hmem; exact (toCoset_eq_iff hQ _ γ).mpr hmem

theorem cosetNormTransform_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m)
    (c : RightCoset (isTwoRoot_powSign_quadFun hDpos hDns ha hm)) (x : ℝ) :
    cosetNormTransform (isTwoRoot_powSign_quadFun hDpos hDns ha hm) c x =
      powSign m (cosetNormTransform (isTwoRoot_quadFun hDpos hDns ha)
        (rightCosetPowSignEquiv hDpos hDns ha hm c) x) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective (isTwoRoot_powSign_quadFun hDpos hDns ha hm) c
  rw [rightCosetPowSignEquiv_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset,
    normTransform_powSign_quadFun hDpos hDns ha hm γ x, normTransform_quadFun hDpos hDns ha γ x]

theorem isCompatibleCosetWeight_const {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    IsCompatibleCosetWeight hP (fun _ _ ↦ 1) := by
  rw [isCompatibleCosetWeight_def]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem hasCosetProp1_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    HasCosetProp1 (isTwoRoot_powSign_quadFun hDpos hDns ha hm) (fun _ _ ↦ 1) := by
  rw [hasCosetProp1_def]; intro c; simp only [one_mul]
  exact continuous_cosetNormTransform (isTwoRoot_powSign_quadFun hDpos hDns ha hm) c

theorem hasCosetProp3_powSign_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) {m : ℕ} (hm : 1 ≤ m) :
    HasCosetProp3 (isTwoRoot_powSign_quadFun hDpos hDns ha hm) := by
  change HasProp3 _; rw [hasProp3_def]
  have hsub : {c : RightCoset (isTwoRoot_powSign_quadFun hDpos hDns ha hm) |
        0 < cosetNormTransform (isTwoRoot_powSign_quadFun hDpos hDns ha hm) c 0} =
      (rightCosetPowSignEquiv hDpos hDns ha hm) ⁻¹'
        {c' : RightCoset (isTwoRoot_quadFun hDpos hDns ha) |
          0 < cosetNormTransform (isTwoRoot_quadFun hDpos hDns ha) c' 0} := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [cosetNormTransform_powSign_quadFun hDpos hDns ha hm c 0, powSign_pos_iff]
  rw [hsub]
  exact ((hasProp3_def _).mp (hasProp3_quadFun hDpos hDns ha)).preimage
    (rightCosetPowSignEquiv hDpos hDns ha hm).injective.injOn

/-! ### Finite Distinct-Orbit Partition and Main Theorems for `bengoecheaSum` -/

private noncomputable def bengoecheaSeedReps (D : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  ((BinaryQuadraticForm.gaussReducedForms D).image
    fun f ↦ if f.a < 0 then f else ModularGroup.S • f).filter fun q ↦ q.discrim = D ∧ q.a < 0

private lemma normBQF_eq_pglBQFAction_of_neg {Q : BinaryQuadraticForm ℤ}
    (hDpos : 0 < Q.discrim) (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    {γ : PGL2Z} (hneg : (pglBQFAction γ Q).a < 0) : normBQF γ Q = pglBQFAction γ Q := by
  apply quadFun_injective; funext x
  have heps : epsSign 1 (quadFun Q) (isTwoRoot_quadFun hDpos hDns ha).asympLimit γ = 1 := by
    rw [epsSign_def, asympLimit_quadFun hDpos hDns ha, pglAsymp_quadFun]
    simp [show ((pglBQFAction γ Q).a : ℝ) < 0 by exact_mod_cast hneg]
  rw [← normTransform_quadFun hDpos hDns ha γ x, normTransform_def, heps, one_mul,
    asympLimit_quadFun hDpos hDns ha, pglAction_quadFun]

private lemma normBQF_one_of_neg {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) : normBQF 1 Q = Q := by
  apply quadFun_injective; funext x
  rw [← normTransform_quadFun hDpos hDns ha 1 x, normTransform_one]

private lemma normBQF_normBQF {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) (γ σ : PGL2Z) :
    normBQF σ (normBQF γ Q) = normBQF (γ * σ) Q := by
  let Q₁ := normBQF γ Q
  have hD₁ : 0 < Q₁.discrim := (discrim_normBQF γ Q).symm ▸ hDpos
  have hns₁ : ¬ IsSquare Q₁.discrim := (discrim_normBQF γ Q).symm ▸ hDns
  have ha₁ : Q₁.a < 0 := normBQF_a_neg hDns γ
  let hQ := isTwoRoot_quadFun hDpos hDns ha; let hQ₁ := isTwoRoot_quadFun hD₁ hns₁ ha₁
  have hnt : normTransform 1 (quadFun Q) hQ.asympLimit γ = quadFun Q₁ :=
    funext (normTransform_quadFun hDpos hDns ha γ)
  have hlim : epsSign 1 (quadFun Q) hQ.asympLimit γ *
      pglAsymp 1 (quadFun Q) hQ.asympLimit γ = hQ₁.asympLimit :=
    tendsto_nhds_unique (show Tendsto (fun x ↦ quadFun Q₁ x / x ^ 2) atTop _ from by
      simpa [← hnt, normTransform_def, mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hQ γ).const_mul _)
      (by simpa using hQ₁.tendsto_div_pow_atTop)
  apply quadFun_injective; funext x
  rw [← normTransform_quadFun hD₁ hns₁ ha₁ σ x, ← hlim, ← hnt,
    normTransform_normTransform hQ γ σ x, normTransform_quadFun hDpos hDns ha (γ * σ) x]

private lemma exists_bengoecheaSeedRep {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {R : BinaryQuadraticForm ℤ} (hdisc : R.discrim = D) (ha : R.a < 0) :
    ∃ q ∈ bengoecheaSeedReps D, ∃ γ : PGL2Z, normBQF γ q = R := by
  obtain ⟨g, hg⟩ := BinaryQuadraticForm.exists_smul_mem_gaussReducedForms R
    (hdisc ▸ hDpos) (hdisc ▸ hDns)
  rw [hdisc] at hg
  have hac := (BinaryQuadraticForm.isGaussReduced_iff.mp
    (BinaryQuadraticForm.mem_gaussReducedForms.mp hg).2).1
  let g' : SL(2, ℤ) := if (g • R).a < 0 then g else ModularGroup.S * g
  have hmem : g' • R ∈ bengoecheaSeedReps D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g • R, hg, ?_⟩,
      (BinaryQuadraticForm.discrim_smul g' R).trans hdisc, ?_⟩
    · dsimp only [g']; split_ifs <;> simp [mul_smul]
    · dsimp only [g']; split_ifs with hga; · exact hga
      simpa [mul_smul, BinaryQuadraticForm.S_smul] using (by nlinarith : (g • R).c < 0)
  have hq := (Finset.mem_filter.mp hmem).2
  have hact : pglBQFAction (Matrix.SpecialLinearGroup.toPGL g') (g' • R) = R := by
    rw [← inv_inv g', pglBQFAction_toPGL_inv, inv_inv, inv_smul_smul]
  refine ⟨g' • R, hmem, Matrix.SpecialLinearGroup.toPGL g', ?_⟩
  rw [normBQF_eq_pglBQFAction_of_neg (by rwa [hq.1]) (by rwa [hq.1]) hq.2 (by rwa [hact]), hact]

private noncomputable def bengoecheaOrbitSetoid {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    Setoid {q : BinaryQuadraticForm ℤ // q ∈ bengoecheaSeedReps D} where
  r x y := ∃ γ : PGL2Z, normBQF γ x.1 = y.1
  iseqv :=
    { refl := fun x ↦ have hx := (Finset.mem_filter.mp x.2).2
        ⟨1, normBQF_one_of_neg (by rwa [hx.1]) (by rwa [hx.1]) hx.2⟩
      symm := fun {x y} ⟨γ, hγ⟩ ↦ have hx := (Finset.mem_filter.mp x.2).2
        ⟨γ⁻¹, by rw [← hγ, normBQF_normBQF (by rwa [hx.1]) (by rwa [hx.1]) hx.2, mul_inv_cancel,
          normBQF_one_of_neg (by rwa [hx.1]) (by rwa [hx.1]) hx.2]⟩
      trans := fun {x y z} ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ ↦ have hx := (Finset.mem_filter.mp x.2).2
        ⟨γ₁ * γ₂, by rw [← normBQF_normBQF (by rwa [hx.1]) (by rwa [hx.1]) hx.2, hγ₁, hγ₂]⟩ }

/-- Finite set of normalized `PGL₂(ℤ)`-orbit representatives of discriminant `D` with negative
leading coefficient. -/
noncomputable def bengoecheaOrbitReps {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    Finset (BinaryQuadraticForm ℤ) := by
  classical
  exact Finset.univ.image fun c : Quotient (bengoecheaOrbitSetoid hDpos hDns) ↦ c.out.1

theorem bengoecheaOrbitReps_mem {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ bengoecheaOrbitReps hDpos hDns) :
    Q.discrim = D ∧ Q.a < 0 := by
  classical
  rw [bengoecheaOrbitReps, Finset.mem_image] at hQ
  obtain ⟨c, _, rfl⟩ := hQ; exact (Finset.mem_filter.mp c.out.2).2

theorem bengoecheaOrbitReps_distinct {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q₁ Q₂ : BinaryQuadraticForm ℤ}
    (hQ₁ : Q₁ ∈ bengoecheaOrbitReps hDpos hDns) (hQ₂ : Q₂ ∈ bengoecheaOrbitReps hDpos hDns)
    {γ : PGL2Z} (hγ : normBQF γ Q₁ = Q₂) : Q₁ = Q₂ := by
  classical
  rw [bengoecheaOrbitReps, Finset.mem_image] at hQ₁ hQ₂
  obtain ⟨c₁, _, rfl⟩ := hQ₁; obtain ⟨c₂, _, rfl⟩ := hQ₂
  have hq : Quotient.mk (bengoecheaOrbitSetoid hDpos hDns) c₁.out =
      Quotient.mk (bengoecheaOrbitSetoid hDpos hDns) c₂.out := Quotient.sound ⟨γ, hγ⟩
  rw [Quotient.out_eq c₁, Quotient.out_eq c₂] at hq; rw [hq]

theorem exists_bengoecheaOrbitRep {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {R : BinaryQuadraticForm ℤ} (hdisc : R.discrim = D) (ha : R.a < 0) :
    ∃ Q ∈ bengoecheaOrbitReps hDpos hDns, ∃ γ : PGL2Z, normBQF γ Q = R := by
  classical
  obtain ⟨q, hq, γ, hγ⟩ := exists_bengoecheaSeedRep hDpos hDns hdisc ha
  let c : Quotient (bengoecheaOrbitSetoid hDpos hDns) := Quotient.mk _ ⟨q, hq⟩
  obtain ⟨σ, hσ⟩ := Quotient.exact (Quotient.out_eq c)
  have hc := (Finset.mem_filter.mp c.out.2).2
  refine ⟨c.out.1, ?_, σ * γ, by
    rw [← normBQF_normBQF (by rwa [hc.1]) (by rwa [hc.1]) hc.2 σ γ, hσ, hγ]⟩
  rw [bengoecheaOrbitReps, Finset.mem_image]; exact ⟨c, Finset.mem_univ c, rfl⟩

private abbrev BengRep (D : ℤ) (hDpos : 0 < D) (hDns : ¬ IsSquare D) :=
  {q : BinaryQuadraticForm ℤ // q ∈ bengoecheaOrbitReps hDpos hDns}

private lemma rep_spec {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ bengoecheaOrbitReps hDpos hDns) :
    0 < Q.discrim ∧ ¬ IsSquare Q.discrim ∧ Q.a < 0 :=
  let h := bengoecheaOrbitReps_mem hDpos hDns hQ; ⟨h.1 ▸ hDpos, h.1 ▸ hDns, h.2⟩

private lemma repPowTwoRoot {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (Q : BengRep D hDpos hDns) :
    IsTwoRootPiecewisePoly m (fun x ↦ powSign m (quadFun Q.1 x)) :=
  let s := rep_spec hDpos hDns Q.2; isTwoRoot_powSign_quadFun s.1 s.2.1 s.2.2 hm

private noncomputable def cosetBQF {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    (c : RightCoset (isTwoRoot_quadFun hDpos hDns ha)) : BinaryQuadraticForm ℤ :=
  normBQF (Function.surjInv (toCoset_surjective (isTwoRoot_quadFun hDpos hDns ha)) c) Q

private lemma cosetBQF_toCoset {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) (γ : PGL2Z) :
    cosetBQF hDpos hDns ha (toCoset (isTwoRoot_quadFun hDpos hDns ha) γ) = normBQF γ Q := by
  let hQ := isTwoRoot_quadFun hDpos hDns ha; apply quadFun_injective; funext x
  rw [cosetBQF, ← normTransform_quadFun hDpos hDns ha, ← cosetNormTransform_toCoset hQ,
    Function.surjInv_eq (toCoset_surjective hQ), cosetNormTransform_toCoset,
    normTransform_quadFun hDpos hDns ha]

private lemma cosetBQF_injective {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) :
    Function.Injective (cosetBQF hDpos hDns ha) := by
  let hQ := isTwoRoot_quadFun hDpos hDns ha; intro c₁ c₂ h; apply cosetNormTransform_injective hQ
  rw [← Function.surjInv_eq (toCoset_surjective hQ) c₁,
    ← Function.surjInv_eq (toCoset_surjective hQ) c₂]
  funext x; rw [cosetNormTransform_toCoset, cosetNormTransform_toCoset,
    normTransform_quadFun hDpos hDns ha, normTransform_quadFun hDpos hDns ha]
  exact congrArg (fun q ↦ quadFun q x) h

private lemma cosetBQF_mem {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    (c : RightCoset (isTwoRoot_quadFun hDpos hDns ha)) :
    (cosetBQF hDpos hDns ha c).discrim = Q.discrim ∧ (cosetBQF hDpos hDns ha c).a < 0 :=
  ⟨discrim_normBQF _ _, normBQF_a_neg hDns _⟩

private noncomputable def bengoecheaOrbitSigmaEquiv {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) :
    (Q : BengRep D hDpos hDns) × RightCoset (repPowTwoRoot hDpos hDns hm Q) ≃
      {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0} :=
  let s := fun Q : BengRep D hDpos hDns ↦ rep_spec hDpos hDns Q.2
  let eR := fun Q : BengRep D hDpos hDns ↦ rightCosetPowSignEquiv (s Q).1 (s Q).2.1 (s Q).2.2 hm
  let toR : (Q : BengRep D hDpos hDns) × RightCoset (repPowTwoRoot hDpos hDns hm Q) →
      {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0} := fun p ↦
    let hcm := cosetBQF_mem (s p.1).1 (s p.1).2.1 (s p.1).2.2 (eR p.1 p.2)
    ⟨cosetBQF (s p.1).1 (s p.1).2.1 (s p.1).2.2 (eR p.1 p.2),
      ⟨hcm.1.trans (bengoecheaOrbitReps_mem hDpos hDns p.1.2).1, hcm.2⟩⟩
  let fromR : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0} → _ := fun R ↦
    let hex := exists_bengoecheaOrbitRep hDpos hDns R.2.1 R.2.2
    let Q' : BengRep D hDpos hDns := ⟨hex.choose, hex.choose_spec.1⟩
    ⟨Q', (eR Q').symm
      (toCoset (isTwoRoot_quadFun (s Q').1 (s Q').2.1 (s Q').2.2) hex.choose_spec.2.choose)⟩
  have hinj : Function.Injective toR := fun ⟨Q₁, u₁⟩ ⟨Q₂, u₂⟩ h ↦ by
    have heq : (toR ⟨Q₁, u₁⟩).1 = (toR ⟨Q₂, u₂⟩).1 := congrArg Subtype.val h
    let g := fun Q u ↦ Function.surjInv
      (toCoset_surjective (isTwoRoot_quadFun (s Q).1 (s Q).2.1 (s Q).2.2)) (eR Q u)
    have hnorm : normBQF (g Q₁ u₁ * (g Q₂ u₂)⁻¹) Q₁.1 = Q₂.1 := by
      rw [← normBQF_normBQF (s Q₁).1 (s Q₁).2.1 (s Q₁).2.2,
        show normBQF (g Q₁ u₁) Q₁.1 = normBQF (g Q₂ u₂) Q₂.1 from heq,
        normBQF_normBQF (s Q₂).1 (s Q₂).2.1 (s Q₂).2.2, mul_inv_cancel,
        normBQF_one_of_neg (s Q₂).1 (s Q₂).2.1 (s Q₂).2.2]
    obtain rfl : Q₁ = Q₂ := Subtype.ext (bengoecheaOrbitReps_distinct hDpos hDns Q₁.2 Q₂.2 hnorm)
    obtain rfl := (eR Q₁).injective (cosetBQF_injective (s Q₁).1 (s Q₁).2.1 (s Q₁).2.2 heq)
    rfl
  have hright : ∀ R, toR (fromR R) = R := fun R ↦ by
    dsimp only [toR, fromR]; ext1; dsimp only; rw [Equiv.apply_symm_apply, cosetBQF_toCoset]
    exact (exists_bengoecheaOrbitRep hDpos hDns R.2.1 R.2.2).choose_spec.2.choose_spec
  ⟨toR, fromR, fun p ↦ hinj (hright (toR p)), hright⟩

private lemma bengoecheaOrbitSigma_normTransform {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m)
    (p : (Q : BengRep D hDpos hDns) × RightCoset (repPowTwoRoot hDpos hDns hm Q)) (x : ℝ) :
    cosetNormTransform (repPowTwoRoot hDpos hDns hm p.1) p.2 x =
      powSign m (quadFun (bengoecheaOrbitSigmaEquiv hDpos hDns hm p).1 x) := by
  have hs := rep_spec hDpos hDns p.1.2
  change cosetNormTransform (isTwoRoot_powSign_quadFun hs.1 hs.2.1 hs.2.2 hm) p.2 x = _
  rw [cosetNormTransform_powSign_quadFun hs.1 hs.2.1 hs.2.2 hm p.2 x,
    ← Function.surjInv_eq (toCoset_surjective (isTwoRoot_quadFun hs.1 hs.2.1 hs.2.2))
      (rightCosetPowSignEquiv hs.1 hs.2.1 hs.2.2 hm p.2),
    cosetNormTransform_toCoset, normTransform_quadFun hs.1 hs.2.1 hs.2.2]; rfl

private lemma rep_coset_all {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) {m : ℕ} (hm : 1 ≤ m)
    (Q : BengRep D hDpos hDns) :
    let hP := repPowTwoRoot hDpos hDns hm Q; let lam : RightCoset hP → ℝ → ℝ := fun _ _ ↦ 1
    (∀ x : ℝ, Summable (fun c : RightCoset hP ↦ 1 * max (cosetNormTransform hP c x) 0)) ∧
      (∃ C : ℝ, ∀ x : ℝ, |cosetTsum hP lam x| ≤ C) ∧
      (∀ x : ℝ, cosetTsum hP lam (-x) = cosetTsum hP lam x) ∧
      (∀ x : ℝ, cosetTsum hP lam (x + 1) = cosetTsum hP lam x) ∧
      Continuous (cosetTsum hP lam) ∧
      (∀ {x : ℝ}, x ≠ 0 →
        x ^ (2 * m) * cosetTsum hP lam (1 / x) - cosetTsum hP lam x = -cosetRsum hP lam x) :=
  let s := rep_spec hDpos hDns Q.2
  main_coset_thm (repPowTwoRoot hDpos hDns hm Q) (fun _ _ ↦ zero_le_one)
    (isCompatibleCosetWeight_const _) (hasCosetProp1_powSign_quadFun s.1 s.2.1 s.2.2 hm)
    (hasCosetProp3_powSign_quadFun s.1 s.2.1 s.2.2 hm)

private lemma bengoechea_sigma_summable {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable (fun p : (Q : BengRep D hDpos hDns) × RightCoset (repPowTwoRoot hDpos hDns hm Q) ↦
      max (cosetNormTransform (repPowTwoRoot hDpos hDns hm p.1) p.2 x) 0) ∧
      ∀ Q : BengRep D hDpos hDns, Summable (fun c : RightCoset (repPowTwoRoot hDpos hDns hm Q) ↦
        max (cosetNormTransform (repPowTwoRoot hDpos hDns hm Q) c x) 0) :=
  let hrow := fun Q ↦ by simpa only [one_mul] using (rep_coset_all hDpos hDns hm Q).1 x
  ⟨(summable_sigma_of_nonneg fun _ ↦ le_max_right _ _).mpr ⟨hrow, Summable.of_finite⟩, hrow⟩

private lemma bengoecheaTarget_inj (D : ℤ) (x : ℝ) :
    Function.Injective (fun R : BengoecheaTarget D x ↦
      (⟨R.1, R.2.1, R.2.2.1⟩ : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0})) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h

/-- Partition of `A_{m+1, D}(x)` as a finite sum over normalized orbit representatives
`Q ∈ bengoecheaOrbitReps` of the aggregated Zagier-type sums `cosetTsum`. -/
theorem bengoecheaSum_eq_sum_cosetTsum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bengoecheaSum D m x =
      ∑ Q : {q : BinaryQuadraticForm ℤ // q ∈ bengoecheaOrbitReps hDpos hDns},
        cosetTsum (isTwoRoot_powSign_quadFun
          (by rw [(bengoecheaOrbitReps_mem hDpos hDns Q.2).1]; exact hDpos)
          (by rw [(bengoecheaOrbitReps_mem hDpos hDns Q.2).1]; exact hDns)
          (bengoecheaOrbitReps_mem hDpos hDns Q.2).2 hm) (fun _ _ ↦ 1) x := by
  have hsig := bengoechea_sigma_summable hDpos hDns hm x
  have htsum_eq : (∑' Q : BengRep D hDpos hDns,
        cosetTsum (repPowTwoRoot hDpos hDns hm Q) (fun _ _ ↦ 1) x) =
      ∑' R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0},
        max (powSign m (quadFun R.1 x)) 0 := by
    simp_rw [cosetTsum_def, one_mul, ← hsig.1.tsum_sigma' hsig.2]
    simp_rw [bengoecheaOrbitSigma_normTransform hDpos hDns hm]
    exact (bengoecheaOrbitSigmaEquiv hDpos hDns hm).tsum_eq
      (fun R ↦ max (powSign m (quadFun R.1 x)) 0)
  have htarget : bengoecheaSum D m x =
      ∑' R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0},
        max (powSign m (quadFun R.1 x)) 0 := by
    rw [bengoecheaSum_def, tsum_congr fun R ↦ by
      rw [← max_eq_left R.2.2.2.le, ← max_powSign_zero hm]]
    exact (bengoecheaTarget_inj D x).tsum_eq
      (f := fun R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0} ↦
        max (powSign m (quadFun R.1 x)) 0)
      (Function.support_subset_iff'.mpr fun R hR ↦ by
        have hnp : ¬ 0 < quadFun R.1 x := fun hp ↦ hR ⟨⟨R.1, R.2.1, R.2.2, hp⟩, rfl⟩
        rw [max_powSign_zero hm, max_eq_right (not_lt.mp hnp), zero_pow (by omega)])
  rw [htarget, ← htsum_eq, tsum_fintype]

/-- Orbit partition identity for the remainder sum `bengoecheaRsum D m x`. -/
theorem bengoecheaRsum_eq_sum_cosetRsum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bengoecheaRsum D m x =
      ∑ Q : {q : BinaryQuadraticForm ℤ // q ∈ bengoecheaOrbitReps hDpos hDns},
        cosetRsum (isTwoRoot_powSign_quadFun
          (by rw [(bengoecheaOrbitReps_mem hDpos hDns Q.2).1]; exact hDpos)
          (by rw [(bengoecheaOrbitReps_mem hDpos hDns Q.2).1]; exact hDns)
          (bengoecheaOrbitReps_mem hDpos hDns Q.2).2 hm) (fun _ _ ↦ 1) x := by
  let S₁ := (Q : BengRep D hDpos hDns) × {c : RightCoset (repPowTwoRoot hDpos hDns hm Q) //
    0 < cosetNormTransform (repPowTwoRoot hDpos hDns hm Q) c 0}
  have hfin : ∀ Q, Finite {c : RightCoset (repPowTwoRoot hDpos hDns hm Q) //
      0 < cosetNormTransform (repPowTwoRoot hDpos hDns hm Q) c 0} := fun Q ↦
    let s := rep_spec hDpos hDns Q.2
    ((hasProp3_def _).mp (hasCosetProp3_powSign_quadFun s.1 s.2.1 s.2.2 hm)).to_subtype
  have hc_iff : ∀ p : (Q : BengRep D hDpos hDns) × RightCoset (repPowTwoRoot hDpos hDns hm Q),
      0 < cosetNormTransform (repPowTwoRoot hDpos hDns hm p.1) p.2 0 ↔
        0 < (bengoecheaOrbitSigmaEquiv hDpos hDns hm p).1.c := fun p ↦ by
    rw [bengoecheaOrbitSigma_normTransform hDpos hDns hm p 0, powSign_pos_iff, quadFun_def]
    simp only [zero_pow two_ne_zero, mul_zero, zero_add, Int.cast_pos]
  let T := {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0 ∧ 0 < R.c}
  let e₀ := bengoecheaOrbitSigmaEquiv hDpos hDns hm
  let hrt : ∀ R : T, (e₀ (e₀.symm ⟨R.1, R.2.1, R.2.2.1⟩)).1 = R.1 := fun R ↦
    congrArg Subtype.val (e₀.apply_symm_apply ⟨R.1, R.2.1, R.2.2.1⟩)
  let toT : S₁ → T := fun p ↦ ⟨(e₀ ⟨p.1, p.2.1⟩).1, (e₀ ⟨p.1, p.2.1⟩).2.1,
    (e₀ ⟨p.1, p.2.1⟩).2.2, (hc_iff ⟨p.1, p.2.1⟩).mp p.2.2⟩
  let fromT : T → S₁ := fun R ↦ ⟨(e₀.symm ⟨R.1, R.2.1, R.2.2.1⟩).1,
    ⟨(e₀.symm ⟨R.1, R.2.1, R.2.2.1⟩).2, (hc_iff _).mpr (by rw [hrt R]; exact R.2.2.2)⟩⟩
  have hright : ∀ R, toT (fromT R) = R := fun R ↦ Subtype.ext (hrt R)
  have hinj : Function.Injective toT := fun ⟨Q₁, c₁, hc₁⟩ ⟨Q₂, c₂, hc₂⟩ h ↦ by
    have heq : (toT ⟨Q₁, ⟨c₁, hc₁⟩⟩).1 = (toT ⟨Q₂, ⟨c₂, hc₂⟩⟩).1 := congrArg Subtype.val h
    obtain ⟨rfl, hceq⟩ := Sigma.mk.inj_iff.mp (e₀.injective (Subtype.ext heq))
    obtain rfl := eq_of_heq hceq; rfl
  let e : S₁ ≃ T := ⟨toT, fromT, fun p ↦ hinj (hright (toT p)), hright⟩
  have hfun : (fun p : S₁ ↦ powSign m (quadFun (e p).1 x)) = fun p : S₁ ↦
      cosetNormTransform (repPowTwoRoot hDpos hDns hm p.1) p.2.1 x :=
    funext fun p ↦ (bengoecheaOrbitSigma_normTransform hDpos hDns hm ⟨p.1, p.2.1⟩ x).symm
  rw [bengoecheaRsum_def, ← e.tsum_eq, hfun,
    Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) Summable.of_finite, tsum_fintype]
  exact Finset.sum_congr rfl fun Q _ ↦ by
    rw [cosetRsum_def]; exact tsum_congr fun _ ↦ (one_mul _).symm

/-- Every Bengoechea series `bengoecheaSum D m x` is summable for all `x ∈ ℝ`. -/
theorem bengoecheaSum_summable {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable (fun R : BengoecheaTarget D x ↦ (quadFun R.1 x) ^ m) := by
  have hs' : Summable ((fun R : {R : BinaryQuadraticForm ℤ // R.discrim = D ∧ R.a < 0} ↦
      max (powSign m (quadFun R.1 x)) 0) ∘ bengoecheaOrbitSigmaEquiv hDpos hDns hm) :=
    (bengoechea_sigma_summable hDpos hDns hm x).1.congr fun p ↦
      congrArg (max · 0) (bengoecheaOrbitSigma_normTransform hDpos hDns hm p x)
  exact (((bengoecheaOrbitSigmaEquiv hDpos hDns hm).summable_iff.mp hs').comp_injective
    (bengoecheaTarget_inj D x)).congr fun R ↦ by
      simp [max_powSign_zero hm, max_eq_left R.2.2.2.le]

/-- Uniform boundedness of `bengoecheaSum D m` on `ℝ`. -/
theorem bengoecheaSum_bdd {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |bengoecheaSum D m x| ≤ C := by
  classical
  have hQ : ∀ Q : BengRep D hDpos hDns, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |cosetTsum (repPowTwoRoot hDpos hDns hm Q) (fun _ _ ↦ 1) x| ≤ C := fun Q ↦
    let ⟨C, hC⟩ := (rep_coset_all hDpos hDns hm Q).2.1
    ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  refine ⟨∑ Q, (hQ Q).choose, Finset.sum_nonneg fun Q _ ↦ (hQ Q).choose_spec.1, fun x ↦ ?_⟩
  rw [bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm x]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ ↦ (hQ Q).choose_spec.2 x)

/-- Evenness of `bengoecheaSum D m`: `A_{m+1, D}(-x) = A_{m+1, D}(x)`. -/
theorem bengoecheaSum_neg {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : bengoecheaSum D m (-x) = bengoecheaSum D m x := by
  rw [bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm (-x),
    bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm x]
  exact Finset.sum_congr rfl fun Q _ ↦ (rep_coset_all hDpos hDns hm Q).2.2.1 x

/-- Periodicity of `bengoecheaSum D m`: `A_{m+1, D}(x + 1) = A_{m+1, D}(x)`. -/
theorem bengoecheaSum_add_one {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : bengoecheaSum D m (x + 1) = bengoecheaSum D m x := by
  rw [bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm (x + 1),
    bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm x]
  exact Finset.sum_congr rfl fun Q _ ↦ (rep_coset_all hDpos hDns hm Q).2.2.2.1 x

/-- Global continuity of `bengoecheaSum D m` on `ℝ`. -/
theorem continuous_bengoecheaSum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) : Continuous (bengoecheaSum D m) := by
  rw [show bengoecheaSum D m = fun x ↦ ∑ Q : BengRep D hDpos hDns,
      cosetTsum (repPowTwoRoot hDpos hDns hm Q) (fun _ _ ↦ 1) x from
    funext (bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm)]
  exact continuous_finsetSum Finset.univ fun Q _ ↦ (rep_coset_all hDpos hDns hm Q).2.2.2.2.1

/-- Reciprocal functional equation for `bengoecheaSum D m`:
`x^{2m} A_{m+1, D}(1/x) - A_{m+1, D}(x) = -bengoecheaRsum D m x` for `x ≠ 0`. -/
theorem bengoecheaSum_inv_sub {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * m) * bengoecheaSum D m (1 / x) - bengoecheaSum D m x = -bengoecheaRsum D m x := by
  rw [bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm (1 / x),
    bengoecheaSum_eq_sum_cosetTsum hDpos hDns hm x,
    bengoecheaRsum_eq_sum_cosetRsum hDpos hDns hm x, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun Q _ ↦ (rep_coset_all hDpos hDns hm Q).2.2.2.2.2 hx

/-- Combined Section 4 conclusion for Bengoechea's sum `A_{m+1, D}(x)`: well-definedness,
boundedness, evenness, `1`-periodicity, continuity, and the reciprocal functional equation. -/
theorem bengoecheaSum_main {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ x : ℝ, Summable (fun R : BengoecheaTarget D x ↦ (quadFun R.1 x) ^ m)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |bengoecheaSum D m x| ≤ C) ∧
      (∀ x : ℝ, bengoecheaSum D m (-x) = bengoecheaSum D m x) ∧
      (∀ x : ℝ, bengoecheaSum D m (x + 1) = bengoecheaSum D m x) ∧
      Continuous (bengoecheaSum D m) ∧
      (∀ {x : ℝ}, x ≠ 0 →
        x ^ (2 * m) * bengoecheaSum D m (1 / x) - bengoecheaSum D m x = -bengoecheaRsum D m x) :=
  ⟨bengoecheaSum_summable hDpos hDns hm, bengoecheaSum_bdd hDpos hDns hm,
   bengoecheaSum_neg hDpos hDns hm, bengoecheaSum_add_one hDpos hDns hm,
   continuous_bengoecheaSum hDpos hDns hm, fun hx ↦ bengoecheaSum_inv_sub hDpos hDns hm hx⟩

end Papers.arxiv_2609_24469
