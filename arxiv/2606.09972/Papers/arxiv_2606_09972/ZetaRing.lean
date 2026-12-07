module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Graded Zeta Ring, Real Evaluation, $\pi$-Degree, and Odd-Zeta Hilbert Series

Formalization of $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots]$, its transcendental-weight
grading, real evaluation, $\pi$-degree $\deg_\pi$, $\partial_{\log 2}$ derivation, and the odd-zeta
Hilbert series from Evgeny Sobko, *Maximal Transcendentality of the Double-Scaled PCM*
(`arXiv:2606.09972v2`, `MTDSPCM.tex:188, 211-214, 296-307, 338-342`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09972

open PaperLib.DirichletEta

/-! ### 1. Generators, Weights, and Weighted Homogeneity -/

section ZetaPolySections

open MvPolynomial (X C degreeOf pderiv IsWeightedHomogeneous NonTorsionWeight)

/-- Indeterminate generators of $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots]$. -/
inductive ZetaVar : Type | logTwo | piSq | oddZeta (k : ℕ) deriving DecidableEq, Repr

/-- Transcendental weight assignment: $w(\log 2)=1$, $w(\pi^2)=2$, $w(\zeta(2k+3))=2k+3$. -/
def zetaWeight : ZetaVar → ℕ | .logTwo => 1 | .piSq => 2 | .oddZeta k => 2 * k + 3
theorem zetaWeight_def (v : ZetaVar) : zetaWeight v =
    match v with | .logTwo => 1 | .piSq => 2 | .oddZeta k => 2 * k + 3 := by rfl
@[simp, grind =] theorem zetaWeight_logTwo : zetaWeight .logTwo = 1 := by rfl
@[simp, grind =] theorem zetaWeight_piSq : zetaWeight .piSq = 2 := by rfl
@[simp, grind =] theorem zetaWeight_oddZeta (k : ℕ) : zetaWeight (.oddZeta k) = 2 * k + 3 := by rfl
theorem zetaWeight_pos (v : ZetaVar) : 0 < zetaWeight v := by cases v <;> simp
theorem zetaWeight_ne_zero (v : ZetaVar) : zetaWeight v ≠ 0 := (zetaWeight_pos v).ne'
/-- `zetaWeight` is a non-torsion weight function. -/
theorem nonTorsionWeight_zetaWeight : NonTorsionWeight zetaWeight :=
  MvPolynomial.nonTorsionWeight_of zetaWeight_ne_zero

/-- The symbolic polynomial ring $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots]$. -/
abbrev ZetaPoly : Type := MvPolynomial ZetaVar ℚ
/-- Symbolic generator for $\log 2$. -/
noncomputable def symLogTwo : ZetaPoly := X .logTwo
theorem symLogTwo_def : symLogTwo = X .logTwo := by rfl
/-- Symbolic generator for $\pi^2$. -/
noncomputable def symPiSq : ZetaPoly := X .piSq
theorem symPiSq_def : symPiSq = X .piSq := by rfl
/-- Symbolic generator for $\zeta(2k + 3)$. -/
noncomputable def symOddZeta (k : ℕ) : ZetaPoly := X (.oddZeta k)
theorem symOddZeta_def (k : ℕ) : symOddZeta k = X (.oddZeta k) := by rfl

/-- Symbolic expression for $\zeta(2k)$ ($k \ge 1$) as a rational multiple of $(\pi^2)^k$. -/
noncomputable def symEvenZeta (k : ℕ) : ZetaPoly :=
  if k = 0 then 0 else algebraMap ℚ ZetaPoly ((-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) /
    (2 * ((2 * k).factorial : ℚ)) * (4 : ℚ) ^ k) * symPiSq ^ k
theorem symEvenZeta_def (k : ℕ) : symEvenZeta k = if k = 0 then 0 else algebraMap ℚ ZetaPoly
    ((-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) / (2 * ((2 * k).factorial : ℚ)) * (4 : ℚ) ^ k) *
    symPiSq ^ k := by rfl
@[simp, grind =] theorem symEvenZeta_zero : symEvenZeta 0 = 0 := by simp [symEvenZeta]
theorem symEvenZeta_of_ne_zero {k : ℕ} (hk : k ≠ 0) : symEvenZeta k = algebraMap ℚ ZetaPoly
    ((-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) / (2 * ((2 * k).factorial : ℚ)) * (4 : ℚ) ^ k) *
    symPiSq ^ k := by simp [symEvenZeta, hk]

/-- Symbolic representation of $\zeta(n)$ in `ZetaPoly` for $n \ge 2$ (and $0$ for $n \le 1$). -/
noncomputable def symZeta (n : ℕ) : ZetaPoly :=
  if n ≤ 1 then 0 else if Even n then symEvenZeta (n / 2) else symOddZeta ((n - 3) / 2)
theorem symZeta_def (n : ℕ) : symZeta n = if n ≤ 1 then 0 else
    if Even n then symEvenZeta (n / 2) else symOddZeta ((n - 3) / 2) := by rfl
@[simp, grind =] theorem symZeta_zero : symZeta 0 = 0 := by simp [symZeta]
@[simp, grind =] theorem symZeta_one : symZeta 1 = 0 := by simp [symZeta]
@[simp] theorem symZeta_two_mul (k : ℕ) : symZeta (2 * k) = symEvenZeta k := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  · simp [symZeta, show ¬ 2 * k ≤ 1 by omega, even_two_mul k]
@[simp] theorem symZeta_two_mul_add_three (k : ℕ) : symZeta (2 * k + 3) = symOddZeta k := by
  simp [symZeta, show ¬ 2 * k + 3 ≤ 1 by omega, show ¬ Even (2 * k + 3) by rintro ⟨_, h⟩; omega]

/-- Symbolic representation of $\eta(n)$: $0$ at $0$, $\log 2$ at $1$,
$(1 - 2^{1-n})\zeta(n)$ for $n \ge 2$. -/
noncomputable def symEta (n : ℕ) : ZetaPoly :=
  if n = 0 then 0 else if n = 1 then symLogTwo
  else algebraMap ℚ ZetaPoly (1 - (2 : ℚ) ^ (1 - (n : ℤ))) * symZeta n
theorem symEta_def (n : ℕ) : symEta n = if n = 0 then 0 else if n = 1 then symLogTwo else
    algebraMap ℚ ZetaPoly (1 - (2 : ℚ) ^ (1 - (n : ℤ))) * symZeta n := by rfl
@[simp, grind =] theorem symEta_zero : symEta 0 = 0 := by simp [symEta]
@[simp, grind =] theorem symEta_one : symEta 1 = symLogTwo := by simp [symEta]
theorem symEta_of_two_le {n : ℕ} (hn : 2 ≤ n) : symEta n =
    algebraMap ℚ ZetaPoly (1 - (2 : ℚ) ^ (1 - (n : ℤ))) * symZeta n := by
  simp [symEta, show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem isWeightedHomogeneous_symLogTwo : IsWeightedHomogeneous zetaWeight symLogTwo 1 := by
  simpa [symLogTwo_def] using MvPolynomial.isWeightedHomogeneous_X ℚ zetaWeight .logTwo
theorem isWeightedHomogeneous_symPiSq : IsWeightedHomogeneous zetaWeight symPiSq 2 := by
  simpa [symPiSq_def] using MvPolynomial.isWeightedHomogeneous_X ℚ zetaWeight .piSq
theorem isWeightedHomogeneous_symOddZeta (k : ℕ) :
    IsWeightedHomogeneous zetaWeight (symOddZeta k) (2 * k + 3) := by
  simpa [symOddZeta_def] using MvPolynomial.isWeightedHomogeneous_X ℚ zetaWeight (.oddZeta k)
theorem isWeightedHomogeneous_symEvenZeta (k : ℕ) :
    IsWeightedHomogeneous zetaWeight (symEvenZeta k) (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight 0
  · rw [symEvenZeta_of_ne_zero hk, MvPolynomial.algebraMap_eq]
    have h := isWeightedHomogeneous_symPiSq.pow k; rw [smul_eq_mul, mul_comm] at h; exact h.C_mul _
theorem isWeightedHomogeneous_symZeta (n : ℕ) : IsWeightedHomogeneous zetaWeight (symZeta n) n := by
  by_cases hn : n ≤ 1; · rw [symZeta_def]; simp [hn, MvPolynomial.isWeightedHomogeneous_zero]
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, symZeta_two_mul]; exact isWeightedHomogeneous_symEvenZeta k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, symZeta_two_mul_add_three]
      exact isWeightedHomogeneous_symOddZeta m
theorem isWeightedHomogeneous_symEta (n : ℕ) : IsWeightedHomogeneous zetaWeight (symEta n) n := by
  by_cases hn0 : n = 0
  · subst hn0; simpa using MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight 0
  · by_cases hn1 : n = 1; · subst hn1; rw [symEta_one]; exact isWeightedHomogeneous_symLogTwo
    · rw [symEta_of_two_le (by omega), MvPolynomial.algebraMap_eq]
      exact (isWeightedHomogeneous_symZeta n).C_mul _

/-! ### 2. Real Evaluation Homomorphism and Subrings -/

/-- For every `n : ℕ`, `riemannZeta (n : ℂ)` is real-valued. -/
theorem riemannZeta_nat_im_eq_zero (n : ℕ) : (riemannZeta (n : ℂ)).im = 0 := by
  have h := riemannZeta_conj (n : ℂ)
  rw [Complex.conj_natCast] at h; exact Complex.conj_eq_iff_im.mp h.symm
/-- For every `n : ℕ`, `dirichletEta (n : ℂ)` is real-valued. -/
theorem dirichletEta_nat_im_eq_zero (n : ℕ) : (dirichletEta (n : ℂ)).im = 0 := by
  simpa using dirichletEta_ofReal_im (n : ℝ)
/-- For every `k ≠ 0`, `bernoulli (2 * k) ≠ 0`. -/
theorem bernoulli_two_mul_ne_zero {k : ℕ} (hk : k ≠ 0) : bernoulli (2 * k) ≠ 0 := by
  intro hzero; have hzeta := riemannZeta_two_mul_nat hk
  rw [hzero, Rat.cast_zero, mul_zero, zero_div] at hzeta
  have hk1 : (1 : ℝ) ≤ 2 * (k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  exact riemannZeta_ne_zero_of_one_le_re (s := (2 * (k : ℕ) : ℂ)) (by simpa using hk1) hzeta

/-- Real numerical value assigned to each generator in `ZetaVar`. -/
noncomputable def realZetaVal : ZetaVar → ℝ
  | .logTwo => Real.log 2 | .piSq => Real.pi ^ 2
  | .oddZeta k => (riemannZeta (2 * k + 3 : ℕ)).re
theorem realZetaVal_def (v : ZetaVar) : realZetaVal v = match v with
    | .logTwo => Real.log 2 | .piSq => Real.pi ^ 2
    | .oddZeta k => (riemannZeta (2 * k + 3 : ℕ)).re := by rfl
@[simp, grind =] theorem realZetaVal_logTwo : realZetaVal .logTwo = Real.log 2 := by rfl
@[simp, grind =] theorem realZetaVal_piSq : realZetaVal .piSq = Real.pi ^ 2 := by rfl
@[simp, grind =] theorem realZetaVal_oddZeta (k : ℕ) :
    realZetaVal (.oddZeta k) = (riemannZeta (2 * k + 3 : ℕ)).re := by rfl

/-- Ring homomorphism evaluating `ZetaPoly` into `ℝ`. -/
noncomputable def zetaEval : ZetaPoly →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) realZetaVal
theorem zetaEval_def : zetaEval = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) realZetaVal := by rfl
theorem zetaEval_apply (p : ZetaPoly) :
    zetaEval p = MvPolynomial.eval₂ (algebraMap ℚ ℝ) realZetaVal p := by rfl
@[simp] theorem zetaEval_X (v : ZetaVar) : zetaEval (X v) = realZetaVal v := by simp [zetaEval]
@[simp] theorem zetaEval_C (q : ℚ) : zetaEval (C q) = (q : ℝ) := by simp [zetaEval]
theorem zetaEval_algebraMap (q : ℚ) : zetaEval (algebraMap ℚ ZetaPoly q) = (q : ℝ) := by
  rw [MvPolynomial.algebraMap_eq, zetaEval_C]
@[simp] theorem zetaEval_symLogTwo : zetaEval symLogTwo = Real.log 2 := by simp [symLogTwo_def]
@[simp] theorem zetaEval_symPiSq : zetaEval symPiSq = Real.pi ^ 2 := by simp [symPiSq_def]
@[simp] theorem zetaEval_symOddZeta (k : ℕ) :
    zetaEval (symOddZeta k) = (riemannZeta (2 * k + 3 : ℕ)).re := by simp [symOddZeta_def]

/-- Real evaluation of `symEvenZeta k` equals `(riemannZeta (2 * k : ℕ)).re` when `k ≠ 0`. -/
theorem zetaEval_symEvenZeta {k : ℕ} (hk : k ≠ 0) :
    zetaEval (symEvenZeta k) = (riemannZeta (2 * k : ℕ)).re := by
  rw [symEvenZeta_of_ne_zero hk, map_mul, map_pow, zetaEval_algebraMap, zetaEval_symPiSq]
  have hre : (riemannZeta (2 * k : ℕ)).re = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) *
      Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
    rw [show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; rfl, riemannZeta_two_mul_nat hk,
      show ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
      (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) = (((-1 : ℝ) ^ (k + 1) *
      (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) /
      ((2 * k).factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have h2pow : (2 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k / 2 := by
    rw [eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega),
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [hre, h2pow]; push_cast; rw [← pow_mul, mul_comm 2 k]; ring

/-- Real evaluation of `symZeta n` equals `(riemannZeta n).re` when `2 ≤ n`. -/
theorem zetaEval_symZeta {n : ℕ} (hn : 2 ≤ n) : zetaEval (symZeta n) = (riemannZeta n).re := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, symZeta_two_mul, zetaEval_symEvenZeta (by omega)]
  · rw [show 2 * k + 1 = 2 * (k - 1) + 3 by omega, symZeta_two_mul_add_three, zetaEval_symOddZeta]

/-- Real evaluation of `symEta n` equals `(dirichletEta n).re` for all `n ≥ 1`. -/
theorem zetaEval_symEta {n : ℕ} (hn : 1 ≤ n) : zetaEval (symEta n) = (dirichletEta n).re := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [symEta_one, zetaEval_symLogTwo, Nat.cast_one, dirichletEta_one_re]
  · rw [symEta_of_two_le (by omega), map_mul, zetaEval_algebraMap, zetaEval_symZeta (by omega),
      dirichletEta_eq_of_ne_one (by exact_mod_cast hn1), show (1 - (2 : ℂ) ^ (1 - (n : ℂ))) =
        ((1 - (2 : ℝ) ^ (1 - (n : ℤ)) : ℝ) : ℂ) by
      rw [show (1 : ℂ) - (n : ℂ) = ((1 - (n : ℤ) : ℤ) : ℂ) by push_cast; rfl,
        Complex.cpow_intCast]; push_cast; rfl, Complex.re_ofReal_mul]; push_cast; rfl

/-- The subring $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots] \subseteq \mathbb{R}$. -/
noncomputable def zetaSubring : Subring ℝ := zetaEval.range
theorem zetaSubring_def : zetaSubring = zetaEval.range := by rfl
@[simp] theorem mem_zetaSubring_iff {x : ℝ} :
    x ∈ zetaSubring ↔ ∃ p : ZetaPoly, zetaEval p = x := by rfl
theorem ratCast_mem_zetaSubring (q : ℚ) : (q : ℝ) ∈ zetaSubring := ⟨C q, zetaEval_C q⟩
theorem log_two_mem_zetaSubring : Real.log 2 ∈ zetaSubring := ⟨symLogTwo, zetaEval_symLogTwo⟩
theorem pi_sq_mem_zetaSubring : Real.pi ^ 2 ∈ zetaSubring := ⟨symPiSq, zetaEval_symPiSq⟩
theorem riemannZeta_re_mem_zetaSubring {n : ℕ} (hn : 2 ≤ n) :
    (riemannZeta n).re ∈ zetaSubring := ⟨symZeta n, zetaEval_symZeta hn⟩
theorem dirichletEta_re_mem_zetaSubring {n : ℕ} (hn : 1 ≤ n) :
    (dirichletEta n).re ∈ zetaSubring := ⟨symEta n, zetaEval_symEta hn⟩

/-- The $\mathbb{Q}$-subalgebra of `ZetaPoly` generated by odd-zeta variables. -/
noncomputable def oddZetaSubalgebra : Subalgebra ℚ ZetaPoly :=
  Algebra.adjoin ℚ (Set.range symOddZeta)
theorem oddZetaSubalgebra_def :
    oddZetaSubalgebra = Algebra.adjoin ℚ (Set.range symOddZeta) := by rfl
private theorem oddZetaSubalgebra_eq_supported :
    oddZetaSubalgebra = MvPolynomial.supported ℚ (Set.range ZetaVar.oddZeta) := by
  rw [oddZetaSubalgebra_def, MvPolynomial.supported_eq_adjoin_X, ← Set.range_comp]; rfl
theorem mem_oddZetaSubalgebra_iff_vars_subset {p : ZetaPoly} :
    p ∈ oddZetaSubalgebra ↔ (p.vars : Set ZetaVar) ⊆ Set.range ZetaVar.oddZeta := by
  rw [oddZetaSubalgebra_eq_supported, MvPolynomial.mem_supported]

/-- The subring $\mathbb{Q}[\zeta(3), \zeta(5), \ldots] \subseteq \mathbb{R}$. -/
noncomputable def oddZetaSubring : Subring ℝ := oddZetaSubalgebra.toSubring.map zetaEval
theorem oddZetaSubring_def : oddZetaSubring = oddZetaSubalgebra.toSubring.map zetaEval := by rfl
theorem mem_oddZetaSubring_iff {x : ℝ} :
    x ∈ oddZetaSubring ↔ ∃ p ∈ oddZetaSubalgebra, zetaEval p = x := by
  rw [oddZetaSubring_def, Subring.mem_map]; rfl
theorem oddZetaSubring_le_zetaSubring : oddZetaSubring ≤ zetaSubring := by
  rintro x hx; obtain ⟨p, _, rfl⟩ := mem_oddZetaSubring_iff.mp hx; exact ⟨p, rfl⟩
theorem ratCast_mem_oddZetaSubring (q : ℚ) : (q : ℝ) ∈ oddZetaSubring :=
  mem_oddZetaSubring_iff.mpr ⟨_, oddZetaSubalgebra.algebraMap_mem q, zetaEval_algebraMap q⟩
theorem oddZeta_re_mem_oddZetaSubring (k : ℕ) :
    (riemannZeta (2 * k + 3 : ℕ)).re ∈ oddZetaSubring := mem_oddZetaSubring_iff.mpr
  ⟨symOddZeta k, Algebra.subset_adjoin ⟨k, rfl⟩, zetaEval_symOddZeta k⟩

/-! ### 3. $\pi$-Degree, Purity Predicates, and $\log 2$-Derivative -/

variable {p q : ZetaPoly}

/-- The $\pi$-degree $\deg_\pi(p) = 2 \cdot \deg_{\pi^2}(p)$ of `p : ZetaPoly`. -/
noncomputable def piDeg (p : ZetaPoly) : ℕ := 2 * degreeOf .piSq p
theorem piDeg_def (p : ZetaPoly) : piDeg p = 2 * degreeOf .piSq p := by rfl
@[simp] theorem piDeg_zero : piDeg 0 = 0 := by simp [piDeg]
@[simp] theorem piDeg_C (q : ℚ) : piDeg (C q) = 0 := by simp [piDeg]
@[simp] theorem piDeg_X (v : ZetaVar) : piDeg (X v) = if v = .piSq then 2 else 0 := by
  classical rw [piDeg_def, MvPolynomial.degreeOf_X]; by_cases hv : v = .piSq <;> simp [hv, eq_comm]
@[simp] theorem piDeg_X_logTwo : piDeg symLogTwo = 0 := by simp [symLogTwo_def]
@[simp] theorem piDeg_X_oddZeta (k : ℕ) : piDeg (symOddZeta k) = 0 := by simp [symOddZeta_def]
@[simp] theorem piDeg_X_piSq : piDeg symPiSq = 2 := by simp [symPiSq_def]

private theorem degreeOf_C_mul_X_piSq_pow {c : ℚ} (hc : c ≠ 0) (k : ℕ) :
    degreeOf .piSq (C c * symPiSq ^ k) = k := by
  rw [symPiSq_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.degreeOf_monomial_eq _ ZetaVar.piSq hc, Finsupp.single_eq_same]
private theorem evenZeta_coeff_ne_zero {k : ℕ} (hk : k ≠ 0) :
    (-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) / (2 * ((2 * k).factorial : ℚ)) * (4 : ℚ) ^ k ≠ 0 := by
  simp [bernoulli_two_mul_ne_zero hk, Nat.factorial_ne_zero]

theorem piDeg_symEvenZeta (k : ℕ) : piDeg (symEvenZeta k) = 2 * k := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  · rw [symEvenZeta_of_ne_zero hk, MvPolynomial.algebraMap_eq, piDeg_def,
      degreeOf_C_mul_X_piSq_pow (evenZeta_coeff_ne_zero hk) k]
theorem piDeg_symEta_even (k : ℕ) : piDeg (symEta (2 * k)) = 2 * k := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  · have hd : 1 - (2 : ℚ) ^ (1 - ((2 * k : ℕ) : ℤ)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt
      (zpow_lt_one_of_neg₀ (a := (2 : ℚ)) one_lt_two (by omega)))
    rw [symEta_of_two_le (by omega), symZeta_two_mul, symEvenZeta_of_ne_zero hk,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, piDeg_def,
      degreeOf_C_mul_X_piSq_pow (mul_ne_zero hd (evenZeta_coeff_ne_zero hk)) k]
theorem piDeg_symEta_odd (k : ℕ) : piDeg (symEta (2 * k + 1)) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  · rw [symEta_of_two_le (by omega), show 2 * k + 1 = 2 * (k - 1) + 3 by omega,
      symZeta_two_mul_add_three, MvPolynomial.algebraMap_eq, piDeg_def]
    exact Nat.mul_eq_zero.mpr (Or.inr (Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        (by rw [symOddZeta_def, MvPolynomial.degreeOf_X_of_ne (by simp)]))))

theorem piDeg_add_le (p q : ZetaPoly) : piDeg (p + q) ≤ max (piDeg p) (piDeg q) := by
  rw [piDeg_def, piDeg_def, piDeg_def]; have := MvPolynomial.degreeOf_add_le ZetaVar.piSq p q; omega
@[simp] theorem piDeg_neg (p : ZetaPoly) : piDeg (-p) = piDeg p := by
  simp [piDeg_def, MvPolynomial.degreeOf_eq_sup]
theorem piDeg_mul_le (p q : ZetaPoly) : piDeg (p * q) ≤ piDeg p + piDeg q := by
  rw [piDeg_def, piDeg_def, piDeg_def, ← mul_add]
  exact Nat.mul_le_mul_left 2 (MvPolynomial.degreeOf_mul_le ZetaVar.piSq p q)
theorem piDeg_smul_le (c : ℚ) (p : ZetaPoly) : piDeg (c • p) ≤ piDeg p := by
  rw [MvPolynomial.smul_eq_C_mul, piDeg_def, piDeg_def]
  exact Nat.mul_le_mul_left 2 (MvPolynomial.degreeOf_C_mul_le p ZetaVar.piSq c)
theorem piDeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → ZetaPoly) :
    piDeg (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ piDeg (f i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sup_insert]
    exact (piDeg_add_le _ _).trans (max_le_max_left _ ih)

/-- If `p` is weighted homogeneous of weight `w`, then `piDeg p ≤ w`. -/
theorem piDeg_le_of_isWeightedHomogeneous {w : ℕ} (hp : p.IsWeightedHomogeneous zetaWeight w) :
    piDeg p ≤ w := by
  rw [piDeg_def, MvPolynomial.degreeOf_eq_sup]
  have hle : (p.support.sup fun d ↦ d .piSq) ≤ w / 2 := Finset.sup_le fun d hd ↦ by
    have hw : Finsupp.weight zetaWeight d = w := hp (MvPolynomial.mem_support_iff.mp hd)
    have h2 : 2 * d .piSq ≤ Finsupp.weight zetaWeight d := by
      classical by_cases h0 : d .piSq = 0; · simp [h0]
      · simpa [Finsupp.weight_apply, Finsupp.sum, zetaWeight_piSq, smul_eq_mul, mul_comm] using
          Finset.single_le_sum (f := fun v ↦ d v • zetaWeight v) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
    omega
  omega
theorem piDeg_eq_zero_iff_degreeOf_piSq_eq_zero (p : ZetaPoly) :
    piDeg p = 0 ↔ degreeOf .piSq p = 0 := by rw [piDeg_def, mul_eq_zero]; simp

/-- Predicate expressing that `p : ZetaPoly` is free of `.piSq`. -/
def IsPiFree (p : ZetaPoly) : Prop := degreeOf .piSq p = 0
theorem isPiFree_def (p : ZetaPoly) : IsPiFree p ↔ degreeOf .piSq p = 0 := by rfl
theorem isPiFree_iff_piDeg_eq_zero (p : ZetaPoly) : IsPiFree p ↔ piDeg p = 0 :=
  (piDeg_eq_zero_iff_degreeOf_piSq_eq_zero p).symm
@[simp] theorem isPiFree_zero : IsPiFree 0 := by simp [IsPiFree]
@[simp] theorem isPiFree_C (q : ℚ) : IsPiFree (C q) := by simp [IsPiFree]
theorem isPiFree_algebraMap (q : ℚ) : IsPiFree (algebraMap ℚ ZetaPoly q) := by
  rw [MvPolynomial.algebraMap_eq]; exact isPiFree_C q
@[simp] theorem isPiFree_symLogTwo : IsPiFree symLogTwo := by simp [isPiFree_iff_piDeg_eq_zero]
@[simp] theorem isPiFree_symOddZeta (k : ℕ) : IsPiFree (symOddZeta k) := by
  simp [isPiFree_iff_piDeg_eq_zero]
theorem isPiFree_symEta_odd (k : ℕ) : IsPiFree (symEta (2 * k + 1)) := by
  rw [isPiFree_iff_piDeg_eq_zero, piDeg_symEta_odd]
theorem IsPiFree.add (hp : IsPiFree p) (hq : IsPiFree q) : IsPiFree (p + q) := by
  have := MvPolynomial.degreeOf_add_le ZetaVar.piSq p q; rw [isPiFree_def] at *; omega
theorem IsPiFree.neg (hp : IsPiFree p) : IsPiFree (-p) := by
  rwa [isPiFree_iff_piDeg_eq_zero, piDeg_neg, ← isPiFree_iff_piDeg_eq_zero]
theorem IsPiFree.sub (hp : IsPiFree p) (hq : IsPiFree q) : IsPiFree (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
theorem IsPiFree.mul (hp : IsPiFree p) (hq : IsPiFree q) : IsPiFree (p * q) := by
  have := MvPolynomial.degreeOf_mul_le ZetaVar.piSq p q; rw [isPiFree_def] at *; omega
theorem IsPiFree.sum {ι : Type*} (s : Finset ι) (f : ι → ZetaPoly)
    (hf : ∀ i ∈ s, IsPiFree (f i)) : IsPiFree (∑ i ∈ s, f i) := by
  rw [isPiFree_iff_piDeg_eq_zero]; exact Nat.eq_zero_of_le_zero ((piDeg_sum_le s f).trans
    (Finset.sup_le fun i hi ↦ le_of_eq ((isPiFree_iff_piDeg_eq_zero _).mp (hf i hi))))

/-- Predicate expressing that `p : ZetaPoly` is free of `.logTwo`. -/
def IsLogTwoFree (p : ZetaPoly) : Prop := degreeOf .logTwo p = 0
theorem isLogTwoFree_def (p : ZetaPoly) : IsLogTwoFree p ↔ degreeOf .logTwo p = 0 := by rfl
@[simp] theorem isLogTwoFree_zero : IsLogTwoFree 0 := by simp [IsLogTwoFree]
@[simp] theorem isLogTwoFree_C (q : ℚ) : IsLogTwoFree (C q) := by simp [IsLogTwoFree]
theorem isLogTwoFree_algebraMap (q : ℚ) : IsLogTwoFree (algebraMap ℚ ZetaPoly q) := by
  rw [MvPolynomial.algebraMap_eq]; exact isLogTwoFree_C q
@[simp] theorem isLogTwoFree_symPiSq : IsLogTwoFree symPiSq := by
  rw [isLogTwoFree_def, symPiSq_def, MvPolynomial.degreeOf_X_of_ne (by simp)]
@[simp] theorem isLogTwoFree_symOddZeta (k : ℕ) : IsLogTwoFree (symOddZeta k) := by
  rw [isLogTwoFree_def, symOddZeta_def, MvPolynomial.degreeOf_X_of_ne (by simp)]
theorem IsLogTwoFree.add (hp : IsLogTwoFree p) (hq : IsLogTwoFree q) : IsLogTwoFree (p + q) := by
  have := MvPolynomial.degreeOf_add_le ZetaVar.logTwo p q; rw [isLogTwoFree_def] at *; omega
theorem IsLogTwoFree.neg (hp : IsLogTwoFree p) : IsLogTwoFree (-p) := by
  simpa [isLogTwoFree_def, MvPolynomial.degreeOf_eq_sup] using hp
theorem IsLogTwoFree.sub (hp : IsLogTwoFree p) (hq : IsLogTwoFree q) : IsLogTwoFree (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
theorem IsLogTwoFree.mul (hp : IsLogTwoFree p) (hq : IsLogTwoFree q) : IsLogTwoFree (p * q) := by
  have := MvPolynomial.degreeOf_mul_le ZetaVar.logTwo p q; rw [isLogTwoFree_def] at *; omega
theorem IsLogTwoFree.pow (hp : IsLogTwoFree p) (n : ℕ) : IsLogTwoFree (p ^ n) := by
  induction n with | zero => simp [IsLogTwoFree] | succ n ih => rw [pow_succ]; exact ih.mul hp
theorem IsLogTwoFree.sum {ι : Type*} (s : Finset ι) (f : ι → ZetaPoly)
    (hf : ∀ i ∈ s, IsLogTwoFree (f i)) : IsLogTwoFree (∑ i ∈ s, f i) := by
  rw [isLogTwoFree_def]; exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ s f).trans
    (Finset.sup_le fun i hi ↦ le_of_eq ((isLogTwoFree_def _).mp (hf i hi))))
theorem isLogTwoFree_symZeta (n : ℕ) : IsLogTwoFree (symZeta n) := by
  by_cases hn : n ≤ 1; · rw [symZeta_def]; simp [hn]
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, symZeta_two_mul, symEvenZeta_of_ne_zero (by omega), MvPolynomial.algebraMap_eq]
      exact (isLogTwoFree_C _).mul (isLogTwoFree_symPiSq.pow k)
    · rw [show 2 * k + 1 = 2 * (k - 1) + 3 by omega, symZeta_two_mul_add_three]
      exact isLogTwoFree_symOddZeta (k - 1)
theorem isLogTwoFree_symEta_of_ne_one {n : ℕ} (hn : n ≠ 1) : IsLogTwoFree (symEta n) := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  · rw [symEta_of_two_le (by omega), MvPolynomial.algebraMap_eq]
    exact (isLogTwoFree_C _).mul (isLogTwoFree_symZeta n)

/-- Predicate expressing that `p : ZetaPoly` lies in $\mathbb{Q}[\zeta(3), \zeta(5), \ldots]$. -/
def IsPureOddZeta (p : ZetaPoly) : Prop := IsPiFree p ∧ IsLogTwoFree p
theorem isPureOddZeta_def (p : ZetaPoly) : IsPureOddZeta p ↔ IsPiFree p ∧ IsLogTwoFree p := by rfl
theorem IsPureOddZeta.mem_oddZetaSubalgebra (hp : IsPureOddZeta p) : p ∈ oddZetaSubalgebra := by
  rw [mem_oddZetaSubalgebra_iff_vars_subset]; rintro (_ | _ | k) hv
  · exact False.elim (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv hp.2)
  · exact False.elim (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv hp.1)
  · exact ⟨k, rfl⟩
/-- Any polynomial satisfying `IsPureOddZeta p` evaluates into `oddZetaSubring`. -/
theorem IsPureOddZeta.zetaEval_mem_oddZetaSubring (hp : IsPureOddZeta p) :
    zetaEval p ∈ oddZetaSubring := mem_oddZetaSubring_iff.mpr ⟨p, hp.mem_oddZetaSubalgebra, rfl⟩

/-- Formal derivation $\partial_{\log 2}$ on `ZetaPoly`. -/
noncomputable def dLogTwo : Derivation ℚ ZetaPoly ZetaPoly := pderiv .logTwo
theorem dLogTwo_def : dLogTwo = pderiv .logTwo := by rfl
theorem dLogTwo_apply (p : ZetaPoly) : dLogTwo p = pderiv .logTwo p := by rfl
theorem dLogTwo_C (q : ℚ) : dLogTwo (C q) = 0 := by
  rw [dLogTwo_apply, MvPolynomial.pderiv_C]
@[simp] theorem dLogTwo_symLogTwo : dLogTwo symLogTwo = 1 := by
  rw [dLogTwo_apply, symLogTwo_def, MvPolynomial.pderiv_X_self]
@[simp] theorem dLogTwo_symPiSq : dLogTwo symPiSq = 0 := by
  rw [dLogTwo_apply, symPiSq_def, MvPolynomial.pderiv_X_of_ne (by simp)]
@[simp] theorem dLogTwo_symOddZeta (k : ℕ) : dLogTwo (symOddZeta k) = 0 := by
  rw [dLogTwo_apply, symOddZeta_def, MvPolynomial.pderiv_X_of_ne (by simp)]
theorem dLogTwo_eq_zero_of_isLogTwoFree (hp : IsLogTwoFree p) : dLogTwo p = 0 := by
  rw [dLogTwo_apply]; apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  simpa [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, isLogTwoFree_def] using hp
theorem dLogTwo_eq_zero_of_isWeightedHomogeneous_zero
    (hp : IsWeightedHomogeneous zetaWeight p 0) : dLogTwo p = 0 := by
  rw [← hp.weightedHomogeneousComponent_same,
    MvPolynomial.weightedHomogeneousComponent_zero p zetaWeight_ne_zero, dLogTwo_C]
/-- `dLogTwo` lowers weight by `1` (sending weight-`0` polynomials to `0`). -/
theorem isWeightedHomogeneous_dLogTwo {w : ℕ} (hp : IsWeightedHomogeneous zetaWeight p w) :
    IsWeightedHomogeneous zetaWeight (dLogTwo p) (w - 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dLogTwo_eq_zero_of_isWeightedHomogeneous_zero hp]
    exact MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight 0
  · rw [dLogTwo_apply]; exact IsWeightedHomogeneous.pderiv hp (by rw [zetaWeight_logTwo]; omega)
theorem degreeOf_dLogTwo_le (v : ZetaVar) (p : ZetaPoly) :
    degreeOf v (dLogTwo p) ≤ degreeOf v p := by
  rw [MvPolynomial.degreeOf_le_iff]; intro m hm
  have hm0 : (dLogTwo p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [dLogTwo_apply, MvPolynomial.coeff_pderiv] at hm0
  exact le_trans (Nat.le_add_right _ _) (MvPolynomial.le_degreeOf_of_mem_support v
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm0)))
theorem piDeg_dLogTwo_le (p : ZetaPoly) : piDeg (dLogTwo p) ≤ piDeg p :=
  Nat.mul_le_mul_left 2 (degreeOf_dLogTwo_le .piSq p)
theorem IsPiFree.dLogTwo (hp : IsPiFree p) : IsPiFree (dLogTwo p) := by
  have := degreeOf_dLogTwo_le .piSq p; rw [isPiFree_def] at hp ⊢; omega

end ZetaPolySections

/-! ### 4. Hilbert Series for Odd-Zeta Monomials -/

open scoped PowerSeries PowerSeries.WithPiTopology
open PowerSeries (invOfUnit invOneSubPow expand)

/-- Total transcendental weight of an odd-zeta exponent vector `e : ℕ →₀ ℕ`. -/
noncomputable def oddZetaExpWeight (e : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun k ↦ 2 * k + 3) e
theorem oddZetaExpWeight_def (e : ℕ →₀ ℕ) :
    oddZetaExpWeight e = Finsupp.weight (fun k ↦ 2 * k + 3) e := by rfl
theorem oddZetaExpWeight_eq_sum (e : ℕ →₀ ℕ) :
    oddZetaExpWeight e = ∑ k ∈ e.support, (2 * k + 3) * e k := by
  simp only [oddZetaExpWeight_def, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm]

private noncomputable def oddZetaExpsUpTo : ℕ → ℕ → Finset (ℕ →₀ ℕ)
  | 0, w => if w = 0 then {0} else ∅
  | M + 1, w => (Finset.range (w / (2 * M + 3) + 1)).biUnion fun c ↦
      (oddZetaExpsUpTo M (w - (2 * M + 3) * c)).image (· + Finsupp.single M c)

private theorem oddZetaExpWeight_add_single (e : ℕ →₀ ℕ) (k c : ℕ) :
    oddZetaExpWeight (e + Finsupp.single k c) = oddZetaExpWeight e + (2 * k + 3) * c := by
  simp [oddZetaExpWeight_def, Finsupp.weight_single, smul_eq_mul, mul_comm c]

private theorem mem_oddZetaExpsUpTo {M w : ℕ} {e : ℕ →₀ ℕ} :
    e ∈ oddZetaExpsUpTo M w ↔ (e.support : Set ℕ) ⊆ Finset.range M ∧ oddZetaExpWeight e = w := by
  induction M generalizing w e with
  | zero =>
    rw [oddZetaExpsUpTo, Finset.range_zero, Finset.coe_empty, Set.subset_empty_iff,
      Finset.coe_eq_empty, Finsupp.support_eq_empty]
    split_ifs with hw
    · subst hw; exact ⟨fun h ↦ ⟨Finset.mem_singleton.mp h, by simp [Finset.mem_singleton.mp h,
        oddZetaExpWeight_def]⟩, fun h ↦ Finset.mem_singleton.mpr h.1⟩
    · exact ⟨fun h ↦ absurd h (Finset.notMem_empty _),
        fun ⟨h1, h2⟩ ↦ False.elim (hw (by simp [h1, oddZetaExpWeight_def] at h2; exact h2.symm))⟩
  | succ M ihM =>
    rw [oddZetaExpsUpTo, Finset.mem_biUnion]; constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he; obtain ⟨hsub, hw0⟩ := ihM.mp he₀
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega), mul_comm] at hc
      refine ⟨fun k hk ↦ ?_, by rw [oddZetaExpWeight_add_single, hw0, Nat.sub_add_cancel hc]⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hk
      rcases eq_or_ne k M with rfl | hkM; · simp
      · exact Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ M))
          (hsub (by simpa [Finsupp.single_eq_of_ne hkM] using hk))
    · rintro ⟨hsub, hw⟩; let e₀ := e - Finsupp.single M (e M)
      have heq : e₀ + Finsupp.single M (e M) = e := by
        ext k; rcases eq_or_ne k M with rfl | hkM <;> simp [e₀, *]
      have hcw : oddZetaExpWeight e₀ + (2 * M + 3) * e M = w :=
        (oddZetaExpWeight_add_single e₀ M (e M)).symm.trans (by rw [heq, hw])
      refine ⟨e M, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [mul_comm]; omega))), Finset.mem_image.mpr ⟨e₀, ihM.mpr ⟨fun k hk ↦ ?_, by omega⟩,
        heq⟩⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hk
      have hkM : k ≠ M := by rintro rfl; simp [e₀] at hk
      have hklt := Finset.mem_range.mp (hsub (Finset.mem_coe.mpr
        (Finsupp.mem_support_iff.mpr fun (h0 : e k = 0) ↦ hk (by simp [e₀, h0]))))
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

private def oddZetaDimUpTo : ℕ → ℕ → ℕ
  | 0, w => if w = 0 then 1 else 0
  | M + 1, w => ∑ c ∈ Finset.range (w / (2 * M + 3) + 1), oddZetaDimUpTo M (w - (2 * M + 3) * c)

private theorem oddZetaDimUpTo_succ_eq (M w : ℕ) : oddZetaDimUpTo (M + 1) w =
    oddZetaDimUpTo M w + if 2 * M + 3 ≤ w then oddZetaDimUpTo (M + 1) (w - (2 * M + 3)) else 0 := by
  rw [oddZetaDimUpTo, Finset.sum_range_succ', Nat.mul_zero, Nat.sub_zero, add_comm]; congr 1
  split_ifs with hle
  · rw [oddZetaDimUpTo, show w / (2 * M + 3) = (w - (2 * M + 3)) / (2 * M + 3) + 1 by
      rw [← Nat.add_div_right _ (by omega : 0 < 2 * M + 3), Nat.sub_add_cancel hle]]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [mul_add, mul_one, add_comm ((2 * M + 3) * c) (2 * M + 3), ← Nat.sub_sub]
  · simp [Nat.div_eq_of_lt (by omega : w < 2 * M + 3)]

private theorem card_oddZetaExpsUpTo_eq (M w : ℕ) :
    (oddZetaExpsUpTo M w).card = oddZetaDimUpTo M w := by
  induction M generalizing w with
  | zero => rw [oddZetaExpsUpTo, oddZetaDimUpTo]; split_ifs <;> simp
  | succ M ihM =>
    rw [oddZetaExpsUpTo, oddZetaDimUpTo, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun c _ ↦ by
        rw [Finset.card_image_of_injective _ (add_left_injective _), ihM]
    · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
      obtain ⟨e₁, h1, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨e₂, h2, heq⟩ := Finset.mem_image.mp he₂
      have hm : ∀ {u c}, u ∈ oddZetaExpsUpTo M c → u M = 0 := fun hu ↦ Finsupp.notMem_support_iff.mp
        fun h ↦ absurd (Finset.mem_range.mp ((mem_oddZetaExpsUpTo.mp hu).1 h)) (Nat.lt_irrefl M)
      have := congrArg (· M) heq
      simp only [Finsupp.add_apply, hm h1, hm h2, zero_add, Finsupp.single_eq_same] at this
      exact hne this.symm

private theorem support_subset_range_of_weight_eq {e : ℕ →₀ ℕ} {M w : ℕ}
    (hw : oddZetaExpWeight e = w) (hM : w ≤ 2 * M + 2) : (e.support : Set ℕ) ⊆ Finset.range M := by
  intro k hk; have hk0 : e k ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hk)
  have hle : (2 * k + 3) * e k ≤ w := hw ▸ oddZetaExpWeight_eq_sum e ▸
    Finset.single_le_sum (f := fun j ↦ (2 * j + 3) * e j) (fun _ _ ↦ Nat.zero_le _) hk
  have h2k : 2 * k + 3 ≤ w := le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)) hle
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

private noncomputable def oddZetaExps (w : ℕ) : Finset (ℕ →₀ ℕ) := oddZetaExpsUpTo w w
private theorem mem_oddZetaExps {w : ℕ} {e : ℕ →₀ ℕ} :
    e ∈ oddZetaExps w ↔ oddZetaExpWeight e = w := by
  rw [oddZetaExps, mem_oddZetaExpsUpTo]
  exact ⟨fun h ↦ h.2, fun hw ↦ ⟨support_subset_range_of_weight_eq hw (by omega), hw⟩⟩

/-- Dimension $d_w$ of the space of odd-zeta monomials of transcendental weight $w$. -/
noncomputable def oddZetaMonomialDim (w : ℕ) : ℕ := (oddZetaExps w).card
theorem oddZetaMonomialDim_eq_natCard (w : ℕ) :
    oddZetaMonomialDim w = Nat.card {e : ℕ →₀ ℕ // oddZetaExpWeight e = w} := by
  rw [oddZetaMonomialDim, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun e ↦ ⟨e.1, mem_oddZetaExps.mp e.2⟩,
    fun e ↦ ⟨e.1, mem_oddZetaExps.mpr e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private theorem card_oddZetaExpsUpTo_eq_dim {M w : ℕ} (hw : w ≤ 2 * M + 2) :
    (oddZetaExpsUpTo M w).card = oddZetaMonomialDim w := by
  rw [oddZetaMonomialDim]; congr 1; ext e; rw [mem_oddZetaExpsUpTo, mem_oddZetaExps]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨support_subset_range_of_weight_eq h hw, h⟩⟩
theorem oddZetaMonomialDim_zero : oddZetaMonomialDim 0 = 1 := by
  rw [← card_oddZetaExpsUpTo_eq_dim (M := 0) (by omega), card_oddZetaExpsUpTo_eq]; decide
theorem oddZetaMonomialDim_three : oddZetaMonomialDim 3 = 1 := by
  rw [← card_oddZetaExpsUpTo_eq_dim (M := 1) (by omega), card_oddZetaExpsUpTo_eq]; decide
theorem oddZetaMonomialDim_six : oddZetaMonomialDim 6 = 1 := by
  rw [← card_oddZetaExpsUpTo_eq_dim (M := 2) (by omega), card_oddZetaExpsUpTo_eq]; decide
theorem oddZetaMonomialDim_nine : oddZetaMonomialDim 9 = 2 := by
  rw [← card_oddZetaExpsUpTo_eq_dim (M := 4) (by omega), card_oddZetaExpsUpTo_eq]; decide
theorem oddZetaMonomialDim_twelve : oddZetaMonomialDim 12 = 3 := by
  rw [← card_oddZetaExpsUpTo_eq_dim (M := 5) (by omega), card_oddZetaExpsUpTo_eq]; decide

/-- The Hilbert series $H(t) = \sum_{w \ge 0} d_w t^w \in R\llbracket X \rrbracket$. -/
noncomputable def oddZetaHilbertSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun w ↦ (oddZetaMonomialDim w : R)
theorem oddZetaHilbertSeries_def (R : Type*) [CommRing R] :
    oddZetaHilbertSeries R = PowerSeries.mk fun w ↦ (oddZetaMonomialDim w : R) := by rfl
@[simp] theorem coeff_oddZetaHilbertSeries (R : Type*) [CommRing R] (w : ℕ) :
    (oddZetaHilbertSeries R).coeff w = (oddZetaMonomialDim w : R) := by
  rw [oddZetaHilbertSeries_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_oddZetaHilbertSeries (R : Type*) [CommRing R] :
    (oddZetaHilbertSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddZetaHilbertSeries,
    oddZetaMonomialDim_zero, Nat.cast_one]

private noncomputable def oddZetaUpToSeries (R : Type*) [CommRing R] (M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun w ↦ ((oddZetaExpsUpTo M w).card : R)

private theorem expand_invOneSubPow_eq_invOfUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (invOneSubPow R 1).val.expand m hm = invOfUnit (1 - PowerSeries.X ^ m : R⟦X⟧) 1 := by
  have h1 : (invOneSubPow R 1).val.expand m hm * (1 - PowerSeries.X ^ m) = 1 := by
    have hv := (invOneSubPow R 1).val_inv
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hv
    simpa [PowerSeries.expand_X] using congrArg (expand m hm) hv
  have hc : (1 - PowerSeries.X ^ m : R⟦X⟧).constantCoeff = (1 : Rˣ) := by simp [zero_pow hm]
  have h2 := congrArg (· * invOfUnit (1 - PowerSeries.X ^ m : R⟦X⟧) 1) h1
  rwa [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hc, mul_one, one_mul] at h2

private theorem oddZetaUpToSeries_eq_prod_range (R : Type*) [CommRing R] (M : ℕ) :
    oddZetaUpToSeries R M =
      ∏ k ∈ Finset.range M, invOfUnit (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧) 1 := by
  induction M with
  | zero => ext w; simp [oddZetaUpToSeries, card_oddZetaExpsUpTo_eq, oddZetaDimUpTo,
      PowerSeries.coeff_one]
  | succ M ih =>
    have hc : (1 - PowerSeries.X ^ (2 * M + 3) : R⟦X⟧).constantCoeff = (1 : Rˣ) := by
      simp [zero_pow (by omega : 2 * M + 3 ≠ 0)]
    have hmul : (1 - PowerSeries.X ^ (2 * M + 3)) * oddZetaUpToSeries R (M + 1) =
        oddZetaUpToSeries R M := by
      ext w; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      simp only [oddZetaUpToSeries, PowerSeries.coeff_mk, card_oddZetaExpsUpTo_eq,
        oddZetaDimUpTo_succ_eq M w]; split_ifs <;> simp
    rw [Finset.prod_range_succ, ← ih, ← hmul, mul_comm _ (invOfUnit _ 1), ← mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 hc, one_mul]

/-- Truncated product formula: `∏ n ∈ Icc 1 M, invOfUnit (1 - X^(2n+1)) 1` agrees with
`oddZetaHilbertSeries R` on all coefficients `w ≤ 2 * M + 2`. -/
theorem coeff_prod_invOfUnit_eq_oddZetaMonomialDim (R : Type*) [CommRing R] {M w : ℕ}
    (hw : w ≤ 2 * M + 2) :
    (∏ n ∈ Finset.Icc 1 M, invOfUnit (1 - PowerSeries.X ^ (2 * n + 1) : R⟦X⟧) 1).coeff w =
      (oddZetaMonomialDim w : R) := by
  have hIcc : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.prod_image (by simp), Finset.prod_congr rfl fun k _ ↦
    by rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega], ← oddZetaUpToSeries_eq_prod_range]
  simp [oddZetaUpToSeries, card_oddZetaExpsUpTo_eq_dim hw]

/-- Truncated product formula via `PowerSeries.invOneSubPow` and `PowerSeries.expand`. -/
theorem coeff_prod_expand_invOneSubPow_eq_oddZetaMonomialDim (R : Type*) [CommRing R] {M w : ℕ}
    (hw : w ≤ 2 * M + 2) : (∏ n ∈ Finset.Icc 1 M,
        (invOneSubPow R 1).val.expand (2 * n + 1) (Nat.succ_ne_zero _)).coeff w =
      (oddZetaMonomialDim w : R) := by
  rw [show (∏ n ∈ Finset.Icc 1 M, (invOneSubPow R 1).val.expand (2 * n + 1) (Nat.succ_ne_zero _)) =
      ∏ n ∈ Finset.Icc 1 M, invOfUnit (1 - PowerSeries.X ^ (2 * n + 1) : R⟦X⟧) 1 from
    Finset.prod_congr rfl fun n _ ↦ expand_invOneSubPow_eq_invOfUnit R (2 * n + 1) (by omega)]
  exact coeff_prod_invOfUnit_eq_oddZetaMonomialDim R hw

private theorem inv_one_sub_X_pow_eq_invOfUnit (K : Type*) [Field K] {m : ℕ} (hm : m ≠ 0) :
    (1 - PowerSeries.X ^ m : K⟦X⟧)⁻¹ = invOfUnit (1 - PowerSeries.X ^ m : K⟦X⟧) 1 :=
  (PowerSeries.invOfUnit_eq' _ 1 (by simp [zero_pow hm])).symm

/-- Truncated product formula over a field `K` using `(1 - X^(2n+1))⁻¹`. -/
theorem coeff_prod_inv_eq_oddZetaMonomialDim (K : Type*) [Field K] {M w : ℕ}
    (hw : w ≤ 2 * M + 2) :
    (∏ n ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (2 * n + 1) : K⟦X⟧)⁻¹).coeff w =
      (oddZetaMonomialDim w : K) := by
  rw [show (∏ n ∈ Finset.Icc 1 M, (1 - PowerSeries.X ^ (2 * n + 1) : K⟦X⟧)⁻¹) =
      ∏ n ∈ Finset.Icc 1 M, invOfUnit (1 - PowerSeries.X ^ (2 * n + 1) : K⟦X⟧) 1 from
    Finset.prod_congr rfl fun n _ ↦ inv_one_sub_X_pow_eq_invOfUnit K (by omega)]
  exact coeff_prod_invOfUnit_eq_oddZetaMonomialDim K hw

private theorem coeff_mul_invOfUnit_of_lt {R : Type*} [CommRing R] (A : R⟦X⟧) {k w : ℕ}
    (hk : w < 2 * k + 3) :
    (A * invOfUnit (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧) 1).coeff w = A.coeff w := by
  set f : R⟦X⟧ := invOfUnit (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧) 1
  have hsub : f = 1 + PowerSeries.X ^ (2 * k + 3) * f := by
    have hc : (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧).constantCoeff = (1 : Rˣ) := by
      simp [zero_pow (by omega : 2 * k + 3 ≠ 0)]
    exact eq_add_of_sub_eq (by rw [← PowerSeries.mul_invOfUnit _ 1 hc]; ring)
  rw [hsub, mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_X_pow_mul']
  simp [not_le.mpr hk]

/-- Infinite product identity $\prod_{k=0}^\infty (1 - X^{2k+3})^{-1} = \sum_{w \ge 0} d_w X^w$. -/
theorem hasProd_oddZetaHilbertSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ invOfUnit (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧) 1)
      (oddZetaHilbertSeries R) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro w
  refine tendsto_nhds_of_eventually_eq ?_
  simp only [SummationFilter.unconditional_filter, Filter.eventually_atTop]
  refine ⟨Finset.range w, fun s hs ↦ ?_⟩
  have hind : ∀ t : Finset ℕ, (∀ k ∈ t, w ≤ k) → ∀ A : R⟦X⟧,
      (A * ∏ k ∈ t, invOfUnit (1 - PowerSeries.X ^ (2 * k + 3) : R⟦X⟧) 1).coeff w =
        A.coeff w := by
    intro t ht A; classical induction t using Finset.induction_on generalizing A with
    | empty => simp
    | insert k t hkt ih =>
      rw [Finset.prod_insert hkt, ← mul_assoc, ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)]
      exact coeff_mul_invOfUnit_of_lt A (by have := ht k (Finset.mem_insert_self k t); omega)
  rw [← Finset.union_sdiff_of_subset hs, Finset.prod_union disjoint_sdiff_self_right,
    hind (s \ Finset.range w) (fun k hk ↦ by simpa using (Finset.mem_sdiff.mp hk).2),
    ← oddZetaUpToSeries_eq_prod_range]
  simp [oddZetaUpToSeries, card_oddZetaExpsUpTo_eq_dim (by omega : w ≤ 2 * w + 2)]

/-- Infinite product identity over a field `K` using `(1 - X^(2k+3))⁻¹`. -/
theorem hasProd_oddZetaHilbertSeries_inv (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun k : ℕ ↦ (1 - PowerSeries.X ^ (2 * k + 3) : K⟦X⟧)⁻¹)
      (oddZetaHilbertSeries K) :=
  (hasProd_oddZetaHilbertSeries K).congr_fun fun k ↦ inv_one_sub_X_pow_eq_invOfUnit K (by omega)

/-- `tprod` equality $\sum_{w \ge 0} d_w X^w = \prod'_{k \ge 0} (1 - X^{2k+3})^{-1}$ over `K`. -/
theorem oddZetaHilbertSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    oddZetaHilbertSeries K = ∏' k : ℕ, (1 - PowerSeries.X ^ (2 * k + 3) : K⟦X⟧)⁻¹ :=
  (hasProd_oddZetaHilbertSeries_inv K).tprod_eq.symm

end Papers.arxiv_2606_09972
