module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "On the Natural
   Density of Monic Integer Polynomials with Roots in a Fixed Number Field", arXiv:2605.21513,
   https://arxiv.org/abs/2605.21513. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2605_21513.Defs
public import TauCeti.Analysis.Polynomial.SupNorm.Basic
public import TauCeti.Analysis.Polynomial.SupNorm.Roots
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

/-!
# Algebraic, Analytic, and Arithmetic Preliminaries (Section 2)

This module formalizes the preliminary results of Section 2 of Amirali Fatehizadeh,
*"On the Natural Density of Monic Integer Polynomials with Roots in a Fixed Number Field"*
(`arXiv:2605.21513`):

* Integrality of roots $\alpha \in K$ of $P \in \mathcal{P}_n$ ($\alpha \in \mathcal{O}_K$),
  minimal polynomial properties over $\mathbb{Z}$ and $\mathbb{Q}$, and Gauss's Lemma
  factorization $P(x) = m_\alpha(x) \cdot Q(x)$ in $\mathbb{Z}[X]$ (Section 2, p. 3, ll. 114–115).
* Mahler measure inequalities $H(P) 2^{-n} \le M(P) \le H(P) \sqrt{n+1}$ (Section 2, p. 3, l. 118):
  `supNorm_div_two_pow_le_intMahlerMeasure`, `supNorm_le_two_pow_mul_intMahlerMeasure`, and
  `intMahlerMeasure_le_supNorm_mul_sqrt`.
* **Lemma 2.1 (`lem:landau`, Landau-Mignotte Bound, Section 2, p. 3, ll. 122–128)**:
  `landauMignotteConst n` ($C_n = 2^n \sqrt{n+1}$), `one_le_landauMignotteConst`,
  `four_le_landauMignotteConst`, and `landau_mignotte_bound`:
  $H(m) \cdot H(Q) \le C_n H(P)$ for any factorization $P = m \cdot Q$ in $\mathbb{Z}[X]$ with
  $\deg P = n \ge 1$ and $m, Q \ne 0$.
* Dedekind zeta residue / class number formula $\kappa_K = \lim_{s \to 1^+} (s - 1)\zeta_K(s)$
  (`dedekindZeta_residue_formula`) and the Weber-Landau ideal counting asymptotic
  $I_K(X) = \kappa_K X + O(X^{1 - 1/[K:\mathbb{Q}]})$
  (`isBigO_idealCountLE_sub_dedekindZeta_residue`, `exists_idealCountLE_le_add_rpow`)
  (Section 2, p. 4, ll. 132–145).
* Cauchy root bound $|\sigma(\alpha)| \le 1 + H \le 2H$, conjugate product lower bound
  $(2H)^{-(n-1)} \le w(\alpha) \le 2H$, and logarithmic hypercube bound
  $-(n-1)\log(2H) \le \log w(\alpha) \le \log(2H)$ (Section 2, p. 4, ll. 158–172).
-/

public section

namespace Papers.arxiv_2605_21513

open Asymptotics Filter IntermediateField NumberField NumberField.InfinitePlace Polynomial Set
open scoped BigOperators nonZeroDivisors Topology

/-! ### Integrality of Roots and Gauss's Lemma Factorization (Section 2, p. 3, ll. 114–115) -/

/-- If a monic integer polynomial $P \in \mathcal{P}_n$ has a root $\alpha \in K$, then $\alpha$
is integral over $\mathbb{Z}$, i.e., $\alpha \in \mathcal{O}_K$ (Section 2, p. 3, l. 114). -/
theorem isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero {K : Type*} [Field K] {n : ℕ}
    {P : ℤ[X]} (hP : P ∈ monicIntPolys n) {α : K} (hα : Polynomial.aeval α P = 0) :
    IsIntegral ℤ α := by
  exact ⟨P, (mem_monicIntPolys.mp hP).1, hα⟩

/-- Gauss's Lemma factorization (Section 2, p. 3, ll. 114–115): if $P \in \mathcal{P}_n$ has a
root $\alpha \in K$, then $\alpha \in \mathcal{O}_K$, its minimal polynomial $m = \mathrm{minpoly}\,
\mathbb{Z}\,\alpha \in \mathbb{Z}[X]$ is monic and irreducible over $\mathbb{Q}$ with
$1 \le \deg m \le \min(n, [K:\mathbb{Q}])$, and there exists a monic quotient $Q \in
\mathcal{P}_{n - \deg m}$ such that $P = m \cdot Q$ in $\mathbb{Z}[X]$. -/
theorem exists_minpoly_factorization_of_mem_polysWithRootIn {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {P : ℤ[X]} (hP : P ∈ polysWithRootIn K n) :
    ∃ (α : 𝓞 K) (Q : ℤ[X]),
      let m := minpoly ℤ (α : K)
      Polynomial.aeval (α : K) P = 0 ∧
      m.Monic ∧
      Irreducible (m.map (algebraMap ℤ ℚ)) ∧
      1 ≤ m.natDegree ∧
      m.natDegree ≤ n ∧
      m.natDegree ≤ Module.finrank ℚ K ∧
      Q ∈ monicIntPolys (n - m.natDegree) ∧
      P = m * Q := by
  rcases mem_polysWithRootIn.mp hP with ⟨hPmon, α, hroot⟩
  have hPmon' := mem_monicIntPolys.mp hPmon
  have hint : IsIntegral ℤ α := isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero hPmon hroot
  let α₀ : 𝓞 K := ⟨α, hint⟩
  have hα₀ : (α₀ : K) = α := rfl
  have hm_monic : (minpoly ℤ α).Monic := minpoly.monic hint
  have hm_rat : minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hint
  have hm_irr : Irreducible ((minpoly ℤ α).map (algebraMap ℤ ℚ)) := by
    rw [← hm_rat]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  have hdvd : minpoly ℤ α ∣ P := minpoly.isIntegrallyClosed_dvd hint hroot
  rcases hdvd with ⟨Q, hPQ⟩
  have hQ_monic : Q.Monic := by
    have hPm : (minpoly ℤ α * Q).Monic := hPQ ▸ hPmon'.1
    exact hm_monic.of_mul_monic_left hPm
  have hdeg_add : (minpoly ℤ α).natDegree + Q.natDegree = n := by
    rw [← hm_monic.natDegree_mul hQ_monic, ← hPQ, hPmon'.2]
  have hm_pos : 1 ≤ (minpoly ℤ α).natDegree := by
    have hpos : 0 < (minpoly ℚ α).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) α)
    rw [hm_rat, hm_monic.natDegree_map] at hpos
    omega
  have hm_le_D : (minpoly ℤ α).natDegree ≤ Module.finrank ℚ K := by
    have hdeg_eq : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
      rw [hm_rat, hm_monic.natDegree_map]
    rw [← hdeg_eq, ← IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := ℚ) α)]
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) K
    have hpos : 0 < Module.finrank (IntermediateField.adjoin ℚ ({α} : Set K)) K :=
      Module.finrank_pos
    nlinarith
  refine ⟨α₀, Q, ?_⟩
  dsimp only
  rw [hα₀]
  exact ⟨hroot, hm_monic, hm_irr, hm_pos, by omega, hm_le_D,
    mem_monicIntPolys.mpr ⟨hQ_monic, by omega⟩, hPQ⟩

/-- If $P \in \mathrm{red}_n(H)$ is reducible over $\mathbb{Q}$, then the minimal polynomial factor
$m = \mathrm{minpoly}\,\mathbb{Z}\,\alpha$ in $P = m \cdot Q$ has degree $1 \le \deg m \le
\min(n - 1, [K : \mathbb{Q}])$ (Section 3, p. 5, l. 194). -/
theorem exists_minpoly_factorization_of_mem_redPolys {K : Type*} [Field K] [NumberField K]
    {n H : ℕ} {P : ℤ[X]} (hP : P ∈ redPolys K n H) :
    ∃ (α : 𝓞 K) (Q : ℤ[X]),
      let m := minpoly ℤ (α : K)
      Polynomial.aeval (α : K) P = 0 ∧
      m.Monic ∧
      Irreducible (m.map (algebraMap ℤ ℚ)) ∧
      1 ≤ m.natDegree ∧
      m.natDegree ≤ min (n - 1) (Module.finrank ℚ K) ∧
      Q ∈ monicIntPolys (n - m.natDegree) ∧
      P = m * Q := by
  rcases mem_redPolys.mp hP with ⟨hPt, hP_red⟩
  rcases mem_targetPolys.mp hPt with ⟨hP_root, _⟩
  obtain ⟨α, Q, hroot, hm_monic, hm_irr, hm_pos, hm_le_n, hm_le_D, hQ, hPQ⟩ :=
    exists_minpoly_factorization_of_mem_polysWithRootIn hP_root
  have hQ' := mem_monicIntPolys.mp hQ
  have hm_ne_n : (minpoly ℤ (α : K)).natDegree ≠ n := by
    intro heq
    have hQ_deg : Q.natDegree = 0 := by
      have := hQ'.2
      omega
    have hQ_eq_one : Q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, ← hQ_deg, ← Polynomial.leadingCoeff,
        hQ'.1.leadingCoeff, map_one]
    rw [hPQ, hQ_eq_one, mul_one] at hP_red
    exact hP_red hm_irr
  refine ⟨α, Q, hroot, hm_monic, hm_irr, hm_pos, ?_, hQ, hPQ⟩
  exact le_min (by omega) hm_le_D

/-! ### Mahler Measure and the Landau-Mignotte Bound (Section 2, p. 3, ll. 116–128) -/

/-- The complex Mahler measure $M(P)$ of an integer polynomial $P \in \mathbb{Z}[X]$
(Section 2, p. 3, l. 116). -/
noncomputable def intMahlerMeasure (P : ℤ[X]) : ℝ :=
  (P.map (Int.castRingHom ℂ)).mahlerMeasure

theorem intMahlerMeasure_def (P : ℤ[X]) :
    intMahlerMeasure P = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rfl

@[simp]
theorem intMahlerMeasure_mul (P Q : ℤ[X]) :
    intMahlerMeasure (P * Q) = intMahlerMeasure P * intMahlerMeasure Q := by
  simp [intMahlerMeasure, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]

theorem intMahlerMeasure_nonneg (P : ℤ[X]) : 0 ≤ intMahlerMeasure P := by
  exact Polynomial.mahlerMeasure_nonneg _

private instance instRingHomIsometricIntCastComplex :
    RingHomIsometric (Int.castRingHom ℂ) :=
  ⟨fun {x} => by simp [Int.norm_eq_abs]⟩

private theorem supNorm_map_intCast_complex (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).supNorm = P.supNorm := by
  exact Polynomial.supNorm_map P (Int.castRingHom ℂ)

private theorem natDegree_map_intCast_complex (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree := by
  exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective P

/-- Lower and upper inequalities relating polynomial height $H(P)$ and Mahler measure $M(P)$:
$H(P) 2^{-n} \le M(P) \le H(P) \sqrt{n+1}$ for $P \in \mathbb{Z}[X]$ of degree $n$
(Section 2, p. 3, l. 118). -/
theorem supNorm_div_two_pow_le_intMahlerMeasure (P : ℤ[X]) :
    P.supNorm * (2 : ℝ)⁻¹ ^ P.natDegree ≤ intMahlerMeasure P := by
  have h1 := Polynomial.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
    (P.map (Int.castRingHom ℂ))
  rw [supNorm_map_intCast_complex, natDegree_map_intCast_complex] at h1
  have h2 : (P.natDegree.choose (P.natDegree / 2) : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow P.natDegree (P.natDegree / 2)
  have h3 : P.supNorm ≤ (2 : ℝ) ^ P.natDegree * intMahlerMeasure P :=
    le_trans h1 (mul_le_mul_of_nonneg_right h2 (intMahlerMeasure_nonneg P))
  have hpow : (0 : ℝ) < (2 : ℝ) ^ P.natDegree := by positivity
  calc P.supNorm * (2 : ℝ)⁻¹ ^ P.natDegree
      = P.supNorm / (2 : ℝ) ^ P.natDegree := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ ((2 : ℝ) ^ P.natDegree * intMahlerMeasure P) / (2 : ℝ) ^ P.natDegree :=
        div_le_div_of_nonneg_right h3 hpow.le
    _ = intMahlerMeasure P := mul_div_cancel_left₀ _ hpow.ne'

theorem supNorm_le_two_pow_mul_intMahlerMeasure (P : ℤ[X]) :
    P.supNorm ≤ (2 : ℝ) ^ P.natDegree * intMahlerMeasure P := by
  have h1 := Polynomial.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
    (P.map (Int.castRingHom ℂ))
  rw [supNorm_map_intCast_complex, natDegree_map_intCast_complex] at h1
  have h2 : (P.natDegree.choose (P.natDegree / 2) : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow P.natDegree (P.natDegree / 2)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (intMahlerMeasure_nonneg P))

theorem intMahlerMeasure_le_supNorm_mul_sqrt (P : ℤ[X]) :
    intMahlerMeasure P ≤ P.supNorm * Real.sqrt (P.natDegree + 1) := by
  have h := Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    (P.map (Int.castRingHom ℂ))
  rw [supNorm_map_intCast_complex, natDegree_map_intCast_complex, mul_comm] at h
  exact h

/-- The explicit Landau-Mignotte constant $C_n = 2^n \sqrt{n+1}$
(Section 2, Lemma 2.1, p. 3, l. 127). -/
noncomputable def landauMignotteConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt (n + 1)

theorem landauMignotteConst_def (n : ℕ) :
    landauMignotteConst n = (2 : ℝ) ^ n * Real.sqrt (n + 1) := by
  rfl

theorem one_le_landauMignotteConst (n : ℕ) : 1 ≤ landauMignotteConst n := by
  rw [landauMignotteConst]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Nat.le_add_left 1 n
  nlinarith

theorem four_le_landauMignotteConst {n : ℕ} (hn : 2 ≤ n) : 4 ≤ landauMignotteConst n := by
  rw [landauMignotteConst]
  have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2 : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Nat.le_add_left 1 n
  nlinarith

/-- **Lemma 2.1 (Landau-Mignotte Bound)** (`lem:landau`, Section 2, p. 3, ll. 122–128):
Let $P \in \mathbb{Z}[X]$ be a polynomial of degree $n \ge 1$ and $P = m \cdot Q$ be a
factorization in $\mathbb{Z}[X]$ where $m, Q$ have non-zero leading coefficients ($m \ne 0,
Q \ne 0$). Then $H(m) \cdot H(Q) \le C_n H(P)$ with $C_n = 2^n \sqrt{n+1}$. -/
theorem landau_mignotte_bound {n : ℕ} {P m Q : ℤ[X]}
    (hdeg : P.natDegree = n) (hfac : P = m * Q) (hm : m ≠ 0) (hQ : Q ≠ 0) :
    m.supNorm * Q.supNorm ≤ landauMignotteConst n * P.supNorm := by
  have hdeg_add : m.natDegree + Q.natDegree = n := by
    rw [← Polynomial.natDegree_mul hm hQ, ← hfac, hdeg]
  have hm_bound := supNorm_le_two_pow_mul_intMahlerMeasure m
  have hQ_bound := supNorm_le_two_pow_mul_intMahlerMeasure Q
  have hP_bound := intMahlerMeasure_le_supNorm_mul_sqrt P
  calc m.supNorm * Q.supNorm
      ≤ ((2 : ℝ) ^ m.natDegree * intMahlerMeasure m) *
          ((2 : ℝ) ^ Q.natDegree * intMahlerMeasure Q) :=
        mul_le_mul hm_bound hQ_bound (Polynomial.supNorm_nonneg _)
          (mul_nonneg (by positivity) (intMahlerMeasure_nonneg m))
    _ = (2 : ℝ) ^ (m.natDegree + Q.natDegree) * (intMahlerMeasure m * intMahlerMeasure Q) := by
        rw [pow_add]
        ring
    _ = (2 : ℝ) ^ n * intMahlerMeasure P := by
        rw [hdeg_add, ← intMahlerMeasure_mul, ← hfac]
    _ ≤ (2 : ℝ) ^ n * (P.supNorm * Real.sqrt (P.natDegree + 1)) :=
        mul_le_mul_of_nonneg_left hP_bound (by positivity)
    _ = landauMignotteConst n * P.supNorm := by
        rw [hdeg, landauMignotteConst]
        ring

/-! ### Dedekind Zeta Residue and Ideal Counting Asymptotics (Section 2, p. 4, ll. 132–145) -/

/-- The number of non-zero integral ideals $I_K(X)$ of $\mathcal{O}_K$ with norm at most $X$
(Section 2, p. 4, l. 142). -/
noncomputable def idealCountLE (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X}

theorem idealCountLE_def (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    idealCountLE K X =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} := by
  rfl

/-- The class number formula for the residue $\kappa_K = \lim_{s \to 1^+} (s - 1)\zeta_K(s)$
of the Dedekind zeta function at $s = 1$ (Section 2, p. 4, ll. 138–140). -/
theorem dedekindZeta_residue_formula (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) ∧
    dedekindZeta_residue K =
      (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * Units.regulator K *
        classNumber K) / (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|) := by
  exact ⟨tendsto_sub_one_mul_dedekindZeta_nhdsGT K, dedekindZeta_residue_def K⟩

/-- Equivalence between non-zero integral ideals of $\mathcal{O}_K$ and integral ideals prime to
the trivial modulus `Modulus.one K`. -/
private def nonZeroIdealsEquivPrimeToOne (K : Type*) [Field K] [NumberField K] :
    (Ideal (𝓞 K))⁰ ≃
      TauCeti.GlobalNumberFields.integralIdealsPrimeTo
        (TauCeti.GlobalNumberFields.Modulus.one K) where
  toFun I := ⟨I.1, by
    rw [TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo,
      TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top,
      TauCeti.GlobalNumberFields.Modulus.one_finitePart]
    exact ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2, sup_top_eq I.1⟩⟩
  invFun I := ⟨I.1, mem_nonZeroDivisors_of_ne_zero
    ((TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mp I.2)).1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem idealCountLE_eq_sum_rayClass_one (K : Type*) [Field K] [NumberField K]
    [Fintype (TauCeti.GlobalNumberFields.RayClassGroup
      (TauCeti.GlobalNumberFields.Modulus.one K))] (X : ℝ) :
    idealCountLE K X =
      ∑ c : TauCeti.GlobalNumberFields.RayClassGroup (TauCeti.GlobalNumberFields.Modulus.one K),
        TauCeti.GlobalNumberFields.rayClassIdealCountingFunction
          (TauCeti.GlobalNumberFields.Modulus.one K) c X := by
  rw [TauCeti.GlobalNumberFields.sum_rayClassIdealCountingFunction, idealCountLE]
  refine Nat.card_congr ?_
  exact Equiv.subtypeEquiv (nonZeroIdealsEquivPrimeToOne K) (fun _ => Iff.rfl)

theorem idealCountLE_mono (K : Type*) [Field K] [NumberField K] {x y : ℝ} (h : x ≤ y) :
    idealCountLE K x ≤ idealCountLE K y := by
  let 𝔪 := TauCeti.GlobalNumberFields.Modulus.one K
  have heq : ∀ z : ℝ, idealCountLE K z =
      Nat.card {I : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 |
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ z} := fun z =>
    Nat.card_congr (Equiv.subtypeEquiv (nonZeroIdealsEquivPrimeToOne K) (fun _ => Iff.rfl))
  rw [heq x, heq y]
  have hfin : ({I : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 |
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y}).Finite := by
    change Finite {I : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y}
    infer_instance
  exact Nat.card_mono hfin (fun _ hI => le_trans hI h)

/-- **Weber-Landau Ideal Counting Asymptotic** (Section 2, p. 4, ll. 142–145):
$I_K(X) = \kappa_K X + O(X^{1 - 1/[K:\mathbb{Q}]})$ as $X \to \infty$. -/
theorem isBigO_idealCountLE_sub_dedekindZeta_residue (K : Type*) [Field K] [NumberField K] :
    (fun X : ℝ => (idealCountLE K X : ℝ) - dedekindZeta_residue K * X) =O[atTop]
      fun X : ℝ => X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  let 𝔪 := TauCeti.GlobalNumberFields.Modulus.one K
  let _ : Fintype (TauCeti.GlobalNumberFields.RayClassGroup 𝔪) := Fintype.ofFinite _
  have hsupp : 𝔪.support = ∅ := by
    ext v
    simp only [TauCeti.GlobalNumberFields.Modulus.mem_support_iff,
      Finset.notMem_empty, iff_false]
    rw [show 𝔪.finitePart = ⊤ from TauCeti.GlobalNumberFields.Modulus.one_finitePart,
      ← Ideal.one_eq_top]
    exact v.prime.not_dvd_one
  have hsum_main :
      (∑ _c : TauCeti.GlobalNumberFields.RayClassGroup 𝔪,
        TauCeti.GlobalNumberFields.rayClassIdealMainTerm 𝔪) = dedekindZeta_residue K := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      TauCeti.GlobalNumberFields.rayClassIdealMainTerm_eq, ← Nat.card_eq_fintype_card,
      hsupp, Finset.prod_empty, mul_one, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hbigO :
      (∑ c ∈ (Finset.univ : Finset (TauCeti.GlobalNumberFields.RayClassGroup 𝔪)),
        fun X : ℝ => (TauCeti.GlobalNumberFields.rayClassIdealCountingFunction 𝔪 c X : ℝ) -
          TauCeti.GlobalNumberFields.rayClassIdealMainTerm 𝔪 * X) =O[atTop]
        fun X : ℝ => X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
    IsBigO.sum fun c _ =>
      TauCeti.GlobalNumberFields.isBigO_rayClassIdealCountingFunction_sub 𝔪 c
  refine hbigO.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [Finset.sum_apply, idealCountLE_eq_sum_rayClass_one K X, Nat.cast_sum, ← hsum_main,
    Finset.sum_mul, ← Finset.sum_sub_distrib]

/-- Explicit upper bound form of the ideal counting theorem (Section 2, p. 4, l. 144 &
Section 4, Corollary 4.3, p. 6, l. 269): there exists a constant $C_{1,K} \ge 0$ such that for all
$X \ge 1$, $I_K(X) \le \kappa_K X + C_{1,K} X^{1 - 1/[K:\mathbb{Q}]}$. -/
theorem exists_idealCountLE_le_add_rpow (K : Type*) [Field K] [NumberField K] :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℝ, 1 ≤ X →
      (idealCountLE K X : ℝ) ≤
        dedekindZeta_residue K * X + C₁ * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hO := isBigO_idealCountLE_sub_dedekindZeta_residue K
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨c, hc⟩
  rw [Filter.eventually_atTop] at hc
  rcases hc with ⟨X₀, hX₀⟩
  let M : ℕ := idealCountLE K (max 1 X₀)
  refine ⟨max 0 c + (M : ℝ), by positivity, fun X hX => ?_⟩
  have hrpow_pos : (1 : ℝ) ≤ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
    refine Real.one_le_rpow hX ?_
    have hpos : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have hinv : (Module.finrank ℚ K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
    linarith
  by_cases hge : X₀ ≤ X
  · have hbound := hX₀ X hge
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbound
    have hle : (idealCountLE K X : ℝ) - dedekindZeta_residue K * X ≤
        c * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := (abs_le.mp hbound).2
    have hcle : c ≤ max 0 c + (M : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith [le_max_right (0 : ℝ) c]
    have hmul : c * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) ≤
        (max 0 c + (M : ℝ)) * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right hcle (by linarith)
    linarith
  · have hmono : idealCountLE K X ≤ M :=
      idealCountLE_mono K (le_max_of_le_right (le_of_not_ge hge))
    have h1 : (idealCountLE K X : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmono
    have h2 : (M : ℝ) ≤ (max 0 c + (M : ℝ)) * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (max 0 c + (M : ℝ)) * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
          mul_le_mul (by linarith [le_max_left (0 : ℝ) c]) hrpow_pos zero_le_one (by positivity)
    have h3 : 0 ≤ dedekindZeta_residue K * X :=
      mul_nonneg (dedekindZeta_residue_pos K).le (by linarith)
    linarith

/-! ### Cauchy Root Bound and Logarithmic Hypercube (Section 2, p. 4, ll. 158–172) -/

/-- If $P \in \mathcal{B}_n(H)$ ($H \ge 1$) has a root $\alpha \in K$, then for every complex
embedding $\sigma : K \to+* \mathbb{C}$, $|\sigma(\alpha)| \le 1 + H \le 2H$
(Section 2, p. 4, l. 162). -/
theorem norm_embedding_le_of_mem_paramBox {K : Type*} [Field K] {n H : ℕ} (hH : 1 ≤ H)
    {P : ℤ[X]} (hP : P ∈ paramBox n H) {α : K} (hroot : Polynomial.aeval α P = 0)
    (σ : K →+* ℂ) :
    ‖σ α‖ ≤ 1 + (H : ℝ) ∧ 1 + (H : ℝ) ≤ 2 * (H : ℝ) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_monicIntPolys (mem_paramBox.mp hP).1
  have hrootC : Polynomial.aeval (σ α) P = 0 := by
    have := congrArg σ hroot
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have hlt : ‖σ α‖ < P.supNorm + 1 :=
    Polynomial.norm_lt_supNorm_add_one_of_aeval_eq_zero P hP0 hrootC
  have hsup : P.supNorm ≤ (H : ℝ) := ((mem_paramBox_iff_supNorm_le hH).mp hP).2
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  exact ⟨by linarith, by linarith⟩

/-- For any infinite place $w$ of a field $F$ and any root $\alpha \in F$ of
$P \in \mathcal{B}_n(H)$ ($H \ge 1$), $w(\alpha) \le 1 + H \le 2H$
(Section 2, p. 4, l. 162). -/
theorem place_le_of_mem_paramBox {F : Type*} [Field F] {n H : ℕ} (hH : 1 ≤ H)
    {P : ℤ[X]} (hP : P ∈ paramBox n H) {α : F} (hroot : Polynomial.aeval α P = 0)
    (w : InfinitePlace F) :
    w α ≤ 1 + (H : ℝ) ∧ 1 + (H : ℝ) ≤ 2 * (H : ℝ) := by
  have h := norm_embedding_le_of_mem_paramBox hH hP hroot w.embedding
  rwa [← InfinitePlace.norm_embedding_eq w α]

/-- Lower and upper conjugate bounds (Section 2, p. 4, l. 166): if $[F : \mathbb{Q}] = n \ge 1$,
$H \ge 1$, and $\alpha \in \mathcal{O}_F \setminus \{0\}$ is a root of $P \in \mathcal{B}_n(H)$,
then for every infinite place $w$ of $F$:
$$\frac{1}{(2H)^{n-1}} \le w(\alpha) \le 2H.$$ -/
theorem inv_two_mul_pow_le_place_and_place_le {F : Type*} [Field F] [NumberField F]
    {n H : ℕ} (hH : 1 ≤ H) (hdeg : Module.finrank ℚ F = n)
    {P : ℤ[X]} (hP : P ∈ paramBox n H) {α : 𝓞 F} (hα0 : α ≠ 0)
    (hroot : Polynomial.aeval (α : F) P = 0) (w : InfinitePlace F) :
    ((2 * (H : ℝ)) ^ (n - 1))⁻¹ ≤ w (α : F) ∧ w (α : F) ≤ 2 * (H : ℝ) := by
  classical
  have hupper : ∀ v : InfinitePlace F, v (α : F) ≤ 2 * (H : ℝ) := fun v => by
    have hv := place_le_of_mem_paramBox hH hP hroot v
    linarith
  refine ⟨?_, hupper w⟩
  have hH_pos : (0 : ℝ) < 2 * (H : ℝ) := by positivity
  have hnorm_ge_one : (1 : ℝ) ≤ |(Algebra.norm ℚ (α : F) : ℝ)| := by
    have hnorm_eq : (Algebra.norm ℚ (α : F) : ℝ) = ((Algebra.norm ℤ α : ℤ) : ℝ) := by
      have hq : Algebra.norm ℚ (algebraMap (𝓞 F) F α) = algebraMap ℤ ℚ (Algebra.norm ℤ α) :=
        Algebra.norm_localization ℤ ℤ⁰ α
      exact_mod_cast hq
    rw [hnorm_eq, ← Int.cast_abs]
    have hne : Algebra.norm ℤ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα0
    have hpos : (1 : ℤ) ≤ |Algebra.norm ℤ α| := Int.one_le_abs hne
    exact_mod_cast hpos
  have hprod : ∏ v : InfinitePlace F, v (α : F) ^ mult v = |(Algebra.norm ℚ (α : F) : ℝ)| := by
    exact_mod_cast InfinitePlace.prod_eq_abs_norm (α : F)
  have hw_mult_pos : 1 ≤ mult w := by
    have := w.mult_ne_zero
    omega
  have hsum_mult : ∑ v : InfinitePlace F, mult v = n := by
    rw [InfinitePlace.sum_mult_eq, hdeg]
  have hsplit : ∏ v : InfinitePlace F, v (α : F) ^ mult v =
      w (α : F) ^ mult w * ∏ v ∈ Finset.univ.erase w, v (α : F) ^ mult v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  have hw_pow_le : w (α : F) ^ mult w ≤ w (α : F) * (2 * (H : ℝ)) ^ (mult w - 1) := by
    have hsplit_m : mult w = 1 + (mult w - 1) := by omega
    conv_lhs => rw [hsplit_m, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (apply_nonneg w _) (hupper w) _)
      (apply_nonneg w _)
  have herase_le : ∏ v ∈ Finset.univ.erase w, v (α : F) ^ mult v ≤
      (2 * (H : ℝ)) ^ (∑ v ∈ Finset.univ.erase w, mult v) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact hupper v
  have hsum_erase : (mult w - 1) + ∑ v ∈ Finset.univ.erase w, mult v = n - 1 := by
    have := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => mult v)
      (Finset.mem_univ w)
    omega
  have hprod_le : ∏ v : InfinitePlace F, v (α : F) ^ mult v ≤
      w (α : F) * (2 * (H : ℝ)) ^ (n - 1) := by
    calc ∏ v : InfinitePlace F, v (α : F) ^ mult v
        = w (α : F) ^ mult w * ∏ v ∈ Finset.univ.erase w, v (α : F) ^ mult v := hsplit
      _ ≤ (w (α : F) * (2 * (H : ℝ)) ^ (mult w - 1)) *
            (2 * (H : ℝ)) ^ (∑ v ∈ Finset.univ.erase w, mult v) :=
          mul_le_mul hw_pow_le herase_le
            (Finset.prod_nonneg fun v _ => pow_nonneg (apply_nonneg v _) _)
            (mul_nonneg (apply_nonneg w _) (by positivity))
      _ = w (α : F) * (2 * (H : ℝ)) ^ ((mult w - 1) + ∑ v ∈ Finset.univ.erase w, mult v) := by
          rw [pow_add]
          ring
      _ = w (α : F) * (2 * (H : ℝ)) ^ (n - 1) := by rw [hsum_erase]
  have h1 : (1 : ℝ) ≤ w (α : F) * (2 * (H : ℝ)) ^ (n - 1) := by
    linarith
  rwa [inv_le_iff_one_le_mul₀ (by positivity)]

/-- Logarithmic hypercube confinement (Section 2, p. 4, ll. 168–172): for any root
$\alpha \in \mathcal{O}_F \setminus \{0\}$ of $P \in \mathcal{B}_n(H)$ ($[F : \mathbb{Q}] = n$,
$H \ge 1$) and any infinite place $w$ of $F$:
$$-(n - 1)\log(2H) \le \log w(\alpha) \le \log(2H).$$ -/
theorem neg_sub_one_mul_log_le_log_place_and_le {F : Type*} [Field F] [NumberField F]
    {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) (hdeg : Module.finrank ℚ F = n)
    {P : ℤ[X]} (hP : P ∈ paramBox n H) {α : 𝓞 F} (hα0 : α ≠ 0)
    (hroot : Polynomial.aeval (α : F) P = 0) (w : InfinitePlace F) :
    -((n : ℝ) - 1) * Real.log (2 * (H : ℝ)) ≤ Real.log (w (α : F)) ∧
      Real.log (w (α : F)) ≤ Real.log (2 * (H : ℝ)) := by
  obtain ⟨hlow, hhigh⟩ := inv_two_mul_pow_le_place_and_place_le hH hdeg hP hα0 hroot w
  have hH_pos : (0 : ℝ) < 2 * (H : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < ((2 * (H : ℝ)) ^ (n - 1))⁻¹ := by positivity
  have hw_pos : (0 : ℝ) < w (α : F) := lt_of_lt_of_le hpow_pos hlow
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  constructor
  · have hlog := Real.log_le_log hpow_pos hlow
    rw [Real.log_inv, Real.log_pow, hcast] at hlog
    linarith
  · exact Real.log_le_log hw_pos hhigh

end Papers.arxiv_2605_21513
