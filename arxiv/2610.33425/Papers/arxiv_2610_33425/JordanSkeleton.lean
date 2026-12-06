module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Papers.arxiv_2610_33425.RationalMapDim

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2610_33425.SylvesterBlocks

/-!
# Jordan Canonical Form Skeletons, Orbit Strata, and Rational Jacobian Bounds

Formalizes Jordan canonical form skeletons $\mathcal{J}$, $\mathcal{J}_m$, and
$\mathcal{J}_m^{(q)}$ (Section 3, lines 161–188) and the finite combinatorial orbit
stratification and rational parametrization Jacobian rank bounds (Section 4, lines 281–425) of
Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds* (`arXiv:2610.33425v1`):

* `jordanCanonicalForms`, `qCoveredBy`, `qJordanSkeleton`, `jordanSkeleton`, and the $d = 2$
  disjoint partition `jordanCanonicalForms_fin_two_eq_union` /
  `jordanSkeleton_fin_two_pairwiseDisjoint`.
* `JordanOrbitStratum`, `exists_orbitTag_of_eig`, `stratumRatNum`, `stratumRatDen`,
  `rank_ratJacobiMatrixAt_stratum_le`, and `topologicalKrullDim_zariskiClosure_stratumImage_le`.
-/

public section
open AlgebraicGeometry Finset Matrix MvPolynomial Set TopologicalSpace Topology
namespace Papers.arxiv_2610_33425

/-! ### 1. Jordan Canonical Forms and Skeletons -/
section JordanSkeletonDefs

/-- The set $\mathcal{J}$ of $d \times d$ complex Jordan canonical forms with strictly positive
Jordan block sizes. -/
@[expose] def jordanCanonicalForms (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {J | ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
    (∀ i, 0 < r i) ∧ J = Matrix.jordanNormalMatrix r μ hsum}
/-- Membership characterization for `jordanCanonicalForms`. -/
@[simp, grind =]
theorem mem_jordanCanonicalForms_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    J ∈ jordanCanonicalForms d ↔
      ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
        (∀ i, 0 < r i) ∧ J = Matrix.jordanNormalMatrix r μ hsum :=
  Iff.rfl
/-- Every complex $d \times d$ matrix is similar to an element of `jordanCanonicalForms d`. -/
theorem exists_isSimilar_jordanCanonicalForm {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) :
    ∃ J ∈ jordanCanonicalForms d, Y.IsSimilar J := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix Y
  exact ⟨Matrix.jordanNormalMatrix r μ hsum, ⟨p, r, μ, hsum, hr, rfl⟩, hsim⟩

/-- Predicate asserting that every eigenvalue of $J \in M_d(\mathbb{C})$ is either $0$ or lies in
the union of forward $q$-orbits $\bigcup_{i=0}^{m-1} \{q^s \lambda_i \mid s \in \mathbb{N}\}$ for
some $\lambda : \mathrm{Fin}\, m \to \mathbb{C}$. -/
@[expose] def qCoveredBy (q : ℂ) (d m : ℕ) (J : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ lam : Fin m → ℂ, ∀ ν : ℂ, Module.End.HasEigenvalue J.mulVecLin ν →
    ν = 0 ∨ ∃ (i : Fin m) (s : ℕ), ν = q ^ s * lam i
/-- Unfolded characterization of `qCoveredBy`. -/
@[simp, grind =]
theorem qCoveredBy_iff {q : ℂ} {d m : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    qCoveredBy q d m J ↔
      ∃ lam : Fin m → ℂ, ∀ ν : ℂ, Module.End.HasEigenvalue J.mulVecLin ν →
        ν = 0 ∨ ∃ (i : Fin m) (s : ℕ), ν = q ^ s * lam i :=
  Iff.rfl
/-- Monotonicity of `qCoveredBy` in the number of orbit generators $m$. -/
theorem qCoveredBy_mono {q : ℂ} {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {J : Matrix (Fin d) (Fin d) ℂ} (h : qCoveredBy q d m₁ J) :
    qCoveredBy q d m₂ J := by
  obtain ⟨lam, hlam⟩ := h
  refine ⟨fun i : Fin m₂ ↦ if hi : (i : ℕ) < m₁ then lam ⟨i.1, hi⟩ else 0, fun ν hν ↦ ?_⟩
  rcases hlam ν hν with rfl | ⟨i, s, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨i.1, lt_of_lt_of_le i.isLt hm⟩, s, by simp [i.isLt]⟩
/-- The $m$-th $q$-Jordan skeleton $\mathcal{J}_m^{(q)}$: $d \times d$ Jordan canonical forms
whose nonzero spectrum is minimally covered by $m$ forward $q$-orbits. -/
@[expose] def qJordanSkeleton (q : ℂ) (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {J ∈ jordanCanonicalForms d | qCoveredBy q d m J ∧ ∀ m' < m, ¬ qCoveredBy q d m' J}
/-- Membership characterization for `qJordanSkeleton`. -/
@[simp, grind =]
theorem mem_qJordanSkeleton_iff {q : ℂ} {d m : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    J ∈ qJordanSkeleton q d m ↔
      J ∈ jordanCanonicalForms d ∧ qCoveredBy q d m J ∧ ∀ m' < m, ¬ qCoveredBy q d m' J :=
  Iff.rfl
/-- The $m$-th Jordan skeleton $\mathcal{J}_m := \mathcal{J}_m^{(-1)}$ (Section 3, Definition 3.2):
$d \times d$ Jordan canonical forms for which $m$ is the smallest integer with
$\sigma(J) \subseteq \bigcup_{i=1}^m \{\lambda_i, -\lambda_i\} \cup \{0\}$. -/
@[expose] def jordanSkeleton (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  qJordanSkeleton (-1) d m
/-- Membership characterization for `jordanSkeleton`. -/
@[simp, grind =]
theorem mem_jordanSkeleton_iff {d m : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    J ∈ jordanSkeleton d m ↔
      J ∈ jordanCanonicalForms d ∧ qCoveredBy (-1) d m J ∧ ∀ m' < m, ¬ qCoveredBy (-1) d m' J :=
  Iff.rfl
/-- Every $J \in \mathcal{J}$ lies in a unique skeleton $\mathcal{J}_m^{(q)}$ with $m \le d$. -/
theorem exists_mem_qJordanSkeleton {q : ℂ} {d : ℕ} {J : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J ∈ jordanCanonicalForms d) :
    ∃ m ≤ d, J ∈ qJordanSkeleton q d m := by
  classical
  obtain ⟨p, r, μ, hsum, hr, rfl⟩ := hJ
  have hp_le : p ≤ d := by
    calc p = ∑ _ : Fin p, 1 := by simp
      _ ≤ ∑ i : Fin p, r i := Finset.sum_le_sum fun i _ ↦ hr i
      _ = d := hsum
  have hcov_p : qCoveredBy q d p (Matrix.jordanNormalMatrix r μ hsum) := by
    refine ⟨μ, fun ν hν ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr ν).mp hν
    exact Or.inr ⟨i, 0, by simp⟩
  have hex : ∃ m : ℕ, qCoveredBy q d m (Matrix.jordanNormalMatrix r μ hsum) := ⟨p, hcov_p⟩
  let m₀ := Nat.find hex
  refine ⟨m₀, (Nat.find_min' hex hcov_p).trans hp_le,
    ⟨p, r, μ, hsum, hr, rfl⟩, Nat.find_spec hex, fun m' hm' ↦ Nat.find_min hex hm'⟩

/-! ### 2. Explicit $d = 2$ Decomposition into $\mathcal{J}_0, \mathcal{J}_1, \mathcal{J}_2$ -/

private lemma jordanNormalMatrix_two_diag (a b : ℂ) :
    Matrix.jordanNormalMatrix ![1, 1] ![a, b]
      (by decide : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2) = Matrix.diagonal ![a, b] := by
  have h0 : (⟨0, by decide⟩ : Fin 2) =
      Fin.cast (by decide : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2)
        (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have h1 : (⟨1, by decide⟩ : Fin 2) =
      Fin.cast (by decide : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2)
        (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only
  · nth_rw 1 [h0]; nth_rw 1 [h0]
    rw [Matrix.jordanNormalMatrix_apply_same]; simp [Matrix.upperJordanBlock_apply]
  · nth_rw 1 [h0]; nth_rw 1 [h1]
    rw [Matrix.jordanNormalMatrix_apply_ne (r := ![1, 1]) (μ := ![a, b]) (k₁ := 0) (k₂ := 1)
      (by decide)] <;> simp
  · nth_rw 1 [h1]; nth_rw 1 [h0]
    rw [Matrix.jordanNormalMatrix_apply_ne (r := ![1, 1]) (μ := ![a, b]) (k₁ := 1) (k₂ := 0)
      (by decide)] <;> simp
  · nth_rw 1 [h1]; nth_rw 1 [h1]
    rw [Matrix.jordanNormalMatrix_apply_same]; simp [Matrix.upperJordanBlock_apply]

/-- Explicit characterization of $2 \times 2$ Jordan canonical forms $\mathcal{J}$
(Section 3, line 167). -/
theorem mem_jordanCanonicalForms_fin_two_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    J ∈ jordanCanonicalForms 2 ↔
      (∃ a b : ℂ, J = Matrix.diagonal ![a, b]) ∨ (∃ c : ℂ, J = Matrix.upperJordanBlock 2 c) := by
  constructor
  · rintro ⟨p, r, μ, hsum, hr, rfl⟩
    have hp_le : p ≤ 2 := by
      calc p = ∑ _ : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, r i := Finset.sum_le_sum fun i _ ↦ hr i
        _ = 2 := hsum
    interval_cases p
    · simp at hsum
    · exact Or.inr ⟨μ 0, Matrix.jordanNormalMatrix_fin_one r μ hsum⟩
    · have hr01 : r 0 + r 1 = 2 := by simpa [Fin.sum_univ_two] using hsum
      have h0 := hr 0; have h1 := hr 1
      have hr_eq : r = ![1, 1] := by ext i; fin_cases i <;> simp <;> omega
      have hμ_eq : μ = ![μ 0, μ 1] := by ext i; fin_cases i <;> rfl
      subst hr_eq; rw [hμ_eq, jordanNormalMatrix_two_diag]; exact Or.inl ⟨μ 0, μ 1, rfl⟩
  · rintro (⟨a, b, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨2, ![1, 1], ![a, b], by decide, fun i ↦ by fin_cases i <;> decide,
        (jordanNormalMatrix_two_diag a b).symm⟩
    · exact ⟨1, ![2], ![c], by decide, fun i ↦ by fin_cases i; decide,
        (Matrix.jordanNormalMatrix_fin_one (n := 2) ![2] ![c] (by decide)).symm⟩

private lemma hasEigenvalue_diagonal_fin_two_iff (a b ν : ℂ) :
    Module.End.HasEigenvalue (Matrix.diagonal ![a, b]).mulVecLin ν ↔ ν = a ∨ ν = b := by
  rw [← jordanNormalMatrix_two_diag,
    Matrix.hasEigenvalue_jordanNormalMatrix_iff ![1, 1] ![a, b] (by decide)
      (fun i ↦ by fin_cases i <;> decide)]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [hi.symm],
    fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

private lemma hasEigenvalue_upperJordanBlock_fin_two_iff (c ν : ℂ) :
    Module.End.HasEigenvalue (Matrix.upperJordanBlock 2 c).mulVecLin ν ↔ ν = c := by
  have h1 : Matrix.jordanNormalMatrix ![2] ![c] (by decide) = Matrix.upperJordanBlock 2 c :=
    Matrix.jordanNormalMatrix_fin_one (n := 2) ![2] ![c] (by decide)
  rw [← h1, Matrix.hasEigenvalue_jordanNormalMatrix_iff ![2] ![c] (by decide)
    (fun i ↦ by fin_cases i; decide)]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩

private lemma neg_one_pow_mul_eq_iff (x y : ℂ) :
    (∃ s : ℕ, x = (-1 : ℂ) ^ s * y) ↔ x = y ∨ x = -y := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [hs, pow_add, ← mul_pow]

private lemma qCoveredBy_neg_one_fin_two_zero_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    qCoveredBy (-1) 2 0 J ↔ ∀ ν : ℂ, Module.End.HasEigenvalue J.mulVecLin ν → ν = 0 :=
  ⟨fun ⟨_, hlam⟩ ν hν ↦ (hlam ν hν).elim id fun ⟨i, _⟩ ↦ Fin.elim0 i,
   fun hall ↦ ⟨Fin.elim0, fun ν hν ↦ Or.inl (hall ν hν)⟩⟩

private lemma qCoveredBy_neg_one_fin_two_one_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    qCoveredBy (-1) 2 1 J ↔
      ∃ a : ℂ, ∀ ν : ℂ, Module.End.HasEigenvalue J.mulVecLin ν → ν = 0 ∨ ν = a ∨ ν = -a := by
  refine ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam 0, fun ν hν ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, fun ν hν ↦ ?_⟩⟩
  · rcases hlam ν hν with rfl | ⟨i, s, rfl⟩
    · exact Or.inl rfl
    · fin_cases i; exact Or.inr ((neg_one_pow_mul_eq_iff _ _).mp ⟨s, rfl⟩)
  · rcases ha ν hν with rfl | hpm
    · exact Or.inl rfl
    · obtain ⟨s, hs⟩ := (neg_one_pow_mul_eq_iff ν a).mpr hpm; exact Or.inr ⟨0, s, hs⟩

private lemma diagonal_fin_two_zero :
    Matrix.diagonal ![(0 : ℂ), 0] = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit characterization of $\mathcal{J}_0$ for $d = 2$ (Section 3, line 174). -/
theorem mem_jordanSkeleton_fin_two_zero_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    J ∈ jordanSkeleton 2 0 ↔ J = 0 ∨ J = Matrix.upperJordanBlock 2 0 := by
  rw [mem_jordanSkeleton_iff, mem_jordanCanonicalForms_fin_two_iff,
    qCoveredBy_neg_one_fin_two_zero_iff]
  constructor
  · rintro ⟨(⟨a, b, rfl⟩ | ⟨c, rfl⟩), hzero, _⟩
    · have ha := hzero a ((hasEigenvalue_diagonal_fin_two_iff a b a).mpr (Or.inl rfl))
      have hb := hzero b ((hasEigenvalue_diagonal_fin_two_iff a b b).mpr (Or.inr rfl))
      subst ha hb; exact Or.inl diagonal_fin_two_zero
    · have hc := hzero c ((hasEigenvalue_upperJordanBlock_fin_two_iff c c).mpr rfl)
      subst hc; exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl ⟨0, 0, diagonal_fin_two_zero.symm⟩, ?_, fun m' hm' ↦ by omega⟩
      rw [← diagonal_fin_two_zero]; intro ν hν
      rcases (hasEigenvalue_diagonal_fin_two_iff 0 0 ν).mp hν with rfl | rfl <;> rfl
    · refine ⟨Or.inr ⟨0, rfl⟩, ?_, fun m' hm' ↦ by omega⟩
      exact fun ν hν ↦ (hasEigenvalue_upperJordanBlock_fin_two_iff 0 ν).mp hν

/-- Explicit characterization of $\mathcal{J}_1$ for $d = 2$ (Section 3, lines 181–183). -/
theorem mem_jordanSkeleton_fin_two_one_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    J ∈ jordanSkeleton 2 1 ↔
      ∃ a : ℂ, a ≠ 0 ∧
        (J = Matrix.diagonal ![a, a] ∨ J = Matrix.diagonal ![a, -a] ∨
          J = Matrix.diagonal ![a, 0] ∨ J = Matrix.diagonal ![0, a] ∨
          J = Matrix.upperJordanBlock 2 a) := by
  rw [mem_jordanSkeleton_iff, mem_jordanCanonicalForms_fin_two_iff,
    qCoveredBy_neg_one_fin_two_one_iff]
  constructor
  · rintro ⟨(⟨a, b, rfl⟩ | ⟨c, rfl⟩), ⟨u, hu⟩, hnot0⟩
    · have h0 := hnot0 0 (by omega); rw [qCoveredBy_neg_one_fin_two_zero_iff] at h0
      have ha_cov := hu a ((hasEigenvalue_diagonal_fin_two_iff a b a).mpr (Or.inl rfl))
      have hb_cov := hu b ((hasEigenvalue_diagonal_fin_two_iff a b b).mpr (Or.inr rfl))
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : b ≠ 0 := fun hb0 ↦ h0 fun ν hν ↦ by
          subst hb0; rcases (hasEigenvalue_diagonal_fin_two_iff 0 0 ν).mp hν with rfl | rfl <;> rfl
        exact ⟨b, hb0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · by_cases hb0 : b = 0
        · subst hb0; exact ⟨a, ha0, Or.inr (Or.inr (Or.inl rfl))⟩
        · rcases ha_cov with rfl | ha_eq | ha_eq <;> rcases hb_cov with rfl | hb_eq | hb_eq
          all_goals try (first | exact False.elim (ha0 rfl) | exact False.elim (hb0 rfl))
          · exact ⟨a, ha0, Or.inl (by rw [ha_eq, hb_eq])⟩
          · exact ⟨a, ha0, Or.inr (Or.inl (by rw [ha_eq, hb_eq]))⟩
          · exact ⟨a, ha0, Or.inr (Or.inl (by rw [ha_eq, hb_eq, neg_neg]))⟩
          · exact ⟨a, ha0, Or.inl (by rw [ha_eq, hb_eq])⟩
    · have h0 := hnot0 0 (by omega); rw [qCoveredBy_neg_one_fin_two_zero_iff] at h0
      have hc0 : c ≠ 0 := fun hc0 ↦ h0 fun ν hν ↦ by
        subst hc0; exact (hasEigenvalue_upperJordanBlock_fin_two_iff 0 ν).mp hν
      exact ⟨c, hc0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨a, ha0, hJ⟩
    have hnot0 : ∀ m' < 1, ¬ qCoveredBy (-1) 2 m' J := by
      intro m' hm'; interval_cases m'; rw [qCoveredBy_neg_one_fin_two_zero_iff]
      intro hall; apply ha0
      rcases hJ with rfl | rfl | rfl | rfl | rfl
      · exact hall a ((hasEigenvalue_diagonal_fin_two_iff a a a).mpr (Or.inl rfl))
      · exact hall a ((hasEigenvalue_diagonal_fin_two_iff a (-a) a).mpr (Or.inl rfl))
      · exact hall a ((hasEigenvalue_diagonal_fin_two_iff a 0 a).mpr (Or.inl rfl))
      · exact hall a ((hasEigenvalue_diagonal_fin_two_iff 0 a a).mpr (Or.inr rfl))
      · exact hall a ((hasEigenvalue_upperJordanBlock_fin_two_iff a a).mpr rfl)
    refine ⟨?_, ⟨a, fun ν hν ↦ ?_⟩, hnot0⟩
    · rcases hJ with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨a, a, rfl⟩, Or.inl ⟨a, -a, rfl⟩, Or.inl ⟨a, 0, rfl⟩,
        Or.inl ⟨0, a, rfl⟩, Or.inr ⟨a, rfl⟩]
    · rcases hJ with rfl | rfl | rfl | rfl | rfl
      · rcases (hasEigenvalue_diagonal_fin_two_iff a a ν).mp hν with rfl | rfl <;>
          exact Or.inr (Or.inl rfl)
      · rcases (hasEigenvalue_diagonal_fin_two_iff a (-a) ν).mp hν with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · rcases (hasEigenvalue_diagonal_fin_two_iff a 0 ν).mp hν with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inl rfl]
      · rcases (hasEigenvalue_diagonal_fin_two_iff 0 a ν).mp hν with rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
      · rw [(hasEigenvalue_upperJordanBlock_fin_two_iff a ν).mp hν]; exact Or.inr (Or.inl rfl)

/-- Decomposition $\mathcal{J} = \mathcal{J}_0 \cup \mathcal{J}_1 \cup \mathcal{J}_2$ in dimension
$d = 2$ (Section 3, line 186). -/
theorem jordanCanonicalForms_fin_two_eq_union :
    jordanCanonicalForms 2 = jordanSkeleton 2 0 ∪ jordanSkeleton 2 1 ∪ jordanSkeleton 2 2 := by
  ext J; constructor
  · intro hJ; obtain ⟨m, hm, hJm⟩ := exists_mem_qJordanSkeleton (q := -1) hJ
    interval_cases m
    exacts [Or.inl (Or.inl hJm), Or.inl (Or.inr hJm), Or.inr hJm]
  · rintro ((h0 | h1) | h2); exacts [h0.1, h1.1, h2.1]

/-- Pairwise disjointness of $\mathcal{J}_0, \mathcal{J}_1, \mathcal{J}_2$ in dimension $d = 2$
(Section 3, line 188). -/
theorem jordanSkeleton_fin_two_pairwiseDisjoint :
    Disjoint (jordanSkeleton 2 0) (jordanSkeleton 2 1) ∧
      Disjoint (jordanSkeleton 2 0) (jordanSkeleton 2 2) ∧
      Disjoint (jordanSkeleton 2 1) (jordanSkeleton 2 2) :=
  ⟨Set.disjoint_left.mpr fun _ h0 h1 ↦ h1.2.2 0 (by omega) h0.2.1,
   Set.disjoint_left.mpr fun _ h0 h2 ↦ h2.2.2 0 (by omega) h0.2.1,
   Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 1 (by omega) h1.2.1⟩

/-- Explicit characterization of $\mathcal{J}_2$ for $d = 2$ (Section 3, line 186). -/
theorem mem_jordanSkeleton_fin_two_two_iff (J : Matrix (Fin 2) (Fin 2) ℂ) :
    J ∈ jordanSkeleton 2 2 ↔
      ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ b ≠ a ∧ b ≠ -a ∧ J = Matrix.diagonal ![a, b] := by
  have hcompl :
      J ∈ jordanSkeleton 2 2 ↔
        J ∈ jordanCanonicalForms 2 ∧ J ∉ jordanSkeleton 2 0 ∧ J ∉ jordanSkeleton 2 1 := by
    obtain ⟨_, hd02, hd12⟩ := jordanSkeleton_fin_two_pairwiseDisjoint
    refine ⟨fun h2 ↦ ⟨h2.1, fun h0 ↦ Set.disjoint_left.mp hd02 h0 h2,
      fun h1 ↦ Set.disjoint_left.mp hd12 h1 h2⟩, fun ⟨hJ, hn0, hn1⟩ ↦ ?_⟩
    rw [jordanCanonicalForms_fin_two_eq_union] at hJ
    rcases hJ with (h0 | h1) | h2
    exacts [False.elim (hn0 h0), False.elim (hn1 h1), h2]
  rw [hcompl, mem_jordanCanonicalForms_fin_two_iff, mem_jordanSkeleton_fin_two_zero_iff,
    mem_jordanSkeleton_fin_two_one_iff]
  constructor
  · rintro ⟨⟨a, b, rfl⟩ | ⟨c, rfl⟩, hn0, hn1⟩
    · have ha0 : a ≠ 0 := fun ha ↦ by
        subst ha; by_cases hb0 : b = 0
        · subst hb0; exact hn0 (Or.inl diagonal_fin_two_zero)
        · exact hn1 ⟨b, hb0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      exact ⟨a, b, ha0, fun h ↦ hn1 ⟨a, ha0, Or.inr (Or.inr (Or.inl (h ▸ rfl)))⟩,
        fun h ↦ hn1 ⟨a, ha0, Or.inl (h ▸ rfl)⟩,
        fun h ↦ hn1 ⟨a, ha0, Or.inr (Or.inl (h ▸ rfl))⟩, rfl⟩
    · by_cases hc0 : c = 0
      · subst hc0; exact False.elim (hn0 (Or.inr rfl))
      · exact False.elim (hn1 ⟨c, hc0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
  · rintro ⟨a, b, ha0, hb0, hba, hbna, rfl⟩
    refine ⟨Or.inl ⟨a, b, rfl⟩, ?_, ?_⟩
    · rintro (h0 | hu)
      · exact ha0 (by simpa using congr_fun₂ h0 0 0)
      · exact absurd (congr_fun₂ hu 0 1) (by simp [Matrix.upperJordanBlock_apply])
    · rintro ⟨u, _, h1 | h2 | h3 | h4 | h5⟩
      · have hau : a = u := by simpa using congr_fun₂ h1 0 0
        subst hau; exact hba (by simpa using congr_fun₂ h1 1 1)
      · have hau : a = u := by simpa using congr_fun₂ h2 0 0
        subst hau; exact hbna (by simpa using congr_fun₂ h2 1 1)
      · exact hb0 (by simpa using congr_fun₂ h3 1 1)
      · exact ha0 (by simpa using congr_fun₂ h4 0 0)
      · exact absurd (congr_fun₂ h5 0 1) (by simp [Matrix.upperJordanBlock_apply])

end JordanSkeletonDefs

/-! ### 3. Combinatorial Orbit-Stratum Data and Covering of Eigenvalue Tuples -/

section OrbitStrata

/-- Finite combinatorial data parametrizing a Jordan-block and $q$-orbit stratum in dimension $d$:
a partition of $d$ into $p$ positive Jordan block sizes `r : Fin p → ℕ`, together with $m \le p$
nonzero $q$-orbit chains and an assignment `tag : Fin p → Option (Fin m × Fin p)` placing each
block either at eigenvalue $0$ (`none`) or at position $s$ along orbit $i$ (`some (i, s)`). -/
structure JordanOrbitStratum (d : ℕ) where
  /-- Number of Jordan blocks. -/ p : ℕ
  hp : p ≤ d
  /-- Jordan block sizes. -/ r : Fin p → ℕ
  hr_pos : ∀ a : Fin p, 0 < r a
  hsum : ∑ a : Fin p, r a = d
  /-- Number of nonzero `q`-orbits. -/ m : ℕ
  hm : m ≤ p
  /-- Orbit-chain tag per block (`none` for `0`). -/ tag : Fin p → Option (Fin m × Fin p)

/-- Finiteness of the set of combinatorial Jordan-orbit strata in dimension $d$. -/
instance instFiniteJordanOrbitStratum (d : ℕ) : Finite (JordanOrbitStratum d) := by
  let Pack :=
    Σ (p : Fin (d + 1)) (m : Fin (p.1 + 1)),
      (Fin p.1 → Fin (d + 1)) × (Fin p.1 → Option (Fin m.1 × Fin p.1))
  let encode : JordanOrbitStratum d → Pack := fun S ↦
    ⟨⟨S.p, Nat.lt_succ_of_le S.hp⟩, ⟨S.m, Nat.lt_succ_of_le S.hm⟩,
      fun a ↦ ⟨S.r a, Nat.lt_succ_of_le (by
        calc S.r a ≤ ∑ b : Fin S.p, S.r b :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          _ = d := S.hsum)⟩,
      S.tag⟩
  refine Finite.of_injective encode fun S₁ S₂ h ↦ ?_
  cases S₁ with
  | mk p₁ hp₁ r₁ hr₁ hs₁ m₁ hm₁ t₁ =>
    cases S₂ with
    | mk p₂ hp₂ r₂ hr₂ hs₂ m₂ hm₂ t₂ =>
      dsimp only [encode] at h
      injection h with hp_fin h1
      have hp_eq : p₁ = p₂ := congrArg Fin.val hp_fin
      subst hp_eq
      injection h1 with hm_fin h2
      have hm_eq : m₁ = m₂ := congrArg Fin.val hm_fin
      subst hm_eq
      injection h2 with hr_fun ht_eq
      have hr_eq : r₁ = r₂ := funext fun a ↦ congrArg Fin.val (congr_fun hr_fun a)
      subst hr_eq ht_eq; rfl

/-- Block eigenvalue assignment induced by `tag : Fin p → Option (Fin m × Fin p)` and orbit
generators `lam : Fin m → ℂ`. -/
@[expose] def eigOfTag {p m : ℕ} (q : ℂ) (tag : Fin p → Option (Fin m × Fin p))
    (lam : Fin m → ℂ) (a : Fin p) : ℂ :=
  match tag a with
  | none => 0
  | some (i, s) => q ^ (s : ℕ) * lam i

/-- Definitional expansion of `eigOfTag`. -/
theorem eigOfTag_def {p m : ℕ} (q : ℂ) (tag : Fin p → Option (Fin m × Fin p))
    (lam : Fin m → ℂ) (a : Fin p) :
    eigOfTag q tag lam a =
      match tag a with
      | none => 0
      | some (i, s) => q ^ (s : ℕ) * lam i :=
  rfl

@[simp, grind =]
theorem eigOfTag_none {p m : ℕ} (q : ℂ) (tag : Fin p → Option (Fin m × Fin p))
    (lam : Fin m → ℂ) {a : Fin p} (ha : tag a = none) :
    eigOfTag q tag lam a = 0 := by
  simp [eigOfTag_def, ha]

/-- Evaluation of `eigOfTag` at a block tagged with `some (i, s)`. -/
theorem eigOfTag_some {p m : ℕ} (q : ℂ) (tag : Fin p → Option (Fin m × Fin p))
    (lam : Fin m → ℂ) {a : Fin p} {i : Fin m} {s : Fin p} (ha : tag a = some (i, s)) :
    eigOfTag q tag lam a = q ^ (s : ℕ) * lam i := by
  simp [eigOfTag_def, ha]

/-- Generic Zariski-open domain $U_{\mathrm{gen}} \subseteq (\mathrm{Fin}\, S.m \to \mathbb{C})$
where all orbit generators $\lambda_i$ are nonzero, distinct tag pairs $(i, s)$ produce distinct
eigenvalues $q^s \lambda_i$, and distinct orbits $i_1 \ne i_2$ do not collide under multiplication
by $q$. -/
@[expose] def stratumGenericDomain {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Set (Fin S.m → ℂ) :=
  {lam | (∀ i : Fin S.m, lam i ≠ 0) ∧
    (∀ (a b : Fin S.p) (i₁ : Fin S.m) (s₁ : Fin S.p) (i₂ : Fin S.m) (s₂ : Fin S.p),
      S.tag a = some (i₁, s₁) → S.tag b = some (i₂, s₂) → (i₁, s₁) ≠ (i₂, s₂) →
        q ^ (s₁ : ℕ) * lam i₁ ≠ q ^ (s₂ : ℕ) * lam i₂) ∧
    ∀ (a b : Fin S.p) (i₁ : Fin S.m) (s₁ : Fin S.p) (i₂ : Fin S.m) (s₂ : Fin S.p),
      S.tag a = some (i₁, s₁) → S.tag b = some (i₂, s₂) → i₁ ≠ i₂ →
        q ^ (s₂ : ℕ) * lam i₂ ≠ q ^ ((s₁ : ℕ) + 1) * lam i₁}

/-- `stratumGenericDomain q S` is Zariski-open in `Fin S.m → ℂ`. -/
theorem isOpen_stratumGenericDomain {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    @IsOpen (Fin S.m → ℂ) (affineZariskiTopology ℂ (Fin S.m)) (stratumGenericDomain q S) := by
  let _ : TopologicalSpace (Fin S.m → ℂ) := affineZariskiTopology ℂ (Fin S.m)
  let U₁ : Set (Fin S.m → ℂ) :=
    ⋂ i : Fin S.m, {lam | MvPolynomial.aeval lam (X i : MvPolynomial (Fin S.m) ℂ) ≠ 0}
  let polyPair₁ : Fin S.p × Fin S.p → MvPolynomial (Fin S.m) ℂ := fun ab ↦
    match S.tag ab.1, S.tag ab.2 with
    | some (i₁, s₁), some (i₂, s₂) =>
        if (i₁, s₁) ≠ (i₂, s₂) then
          C (q ^ (s₁ : ℕ)) * X i₁ - C (q ^ (s₂ : ℕ)) * X i₂
        else 1
    | _, _ => 1
  let polyPair₂ : Fin S.p × Fin S.p → MvPolynomial (Fin S.m) ℂ := fun ab ↦
    match S.tag ab.1, S.tag ab.2 with
    | some (i₁, s₁), some (i₂, s₂) =>
        if i₁ ≠ i₂ then
          C (q ^ (s₂ : ℕ)) * X i₂ - C (q ^ ((s₁ : ℕ) + 1)) * X i₁
        else 1
    | _, _ => 1
  let U₂ : Set (Fin S.m → ℂ) :=
    ⋂ ab : Fin S.p × Fin S.p, {lam | MvPolynomial.aeval lam (polyPair₁ ab) ≠ 0}
  let U₃ : Set (Fin S.m → ℂ) :=
    ⋂ ab : Fin S.p × Fin S.p, {lam | MvPolynomial.aeval lam (polyPair₂ ab) ≠ 0}
  have heq : stratumGenericDomain q S = U₁ ∩ (U₂ ∩ U₃) := by
    ext lam
    simp only [stratumGenericDomain, U₁, U₂, U₃, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, MvPolynomial.aeval_X]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ⟨fun ⟨a, b⟩ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩⟩
      · dsimp only [polyPair₁]
        rcases ha : S.tag a with _ | ⟨i₁, s₁⟩ <;> rcases hb : S.tag b with _ | ⟨i₂, s₂⟩
        · simp
        · simp
        · simp
        · dsimp only
          split_ifs with hne
          · simp only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              sub_ne_zero]
            exact h2 a b i₁ s₁ i₂ s₂ ha hb hne
          · simp
      · dsimp only [polyPair₂]
        rcases ha : S.tag a with _ | ⟨i₁, s₁⟩ <;> rcases hb : S.tag b with _ | ⟨i₂, s₂⟩
        · simp
        · simp
        · simp
        · dsimp only
          split_ifs with hne
          · simp only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              sub_ne_zero]
            exact h3 a b i₁ s₁ i₂ s₂ ha hb hne
          · simp
    · rintro ⟨h1, ⟨h2, h3⟩⟩
      refine ⟨h1, fun a b i₁ s₁ i₂ s₂ ha hb hne ↦ ?_, fun a b i₁ s₁ i₂ s₂ ha hb hne ↦ ?_⟩
      · have hab := h2 (a, b)
        dsimp only [polyPair₁] at hab
        rw [ha, hb] at hab
        dsimp only at hab
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hne))] at hab
        simpa [sub_ne_zero] using hab
      · have hab := h3 (a, b)
        dsimp only [polyPair₂] at hab
        rw [ha, hb] at hab
        dsimp only at hab
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hne))] at hab
        simpa [sub_ne_zero] using hab
  rw [heq]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i ↦
      isOpen_affineZariski_basicOpen (X i : MvPolynomial (Fin S.m) ℂ)
  · exact isOpen_iInter_of_finite fun ab ↦ isOpen_affineZariski_basicOpen (polyPair₁ ab)
  · exact isOpen_iInter_of_finite fun ab ↦ isOpen_affineZariski_basicOpen (polyPair₂ ab)

private lemma pow_mul_inj_of_no_period {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) {B : ℕ}
    (hno : ∀ d, 0 < d → d < B → r ^ d ≠ 1) {a b : ℕ} (ha : a < B) (hb : b < B)
    (hab : r ^ a * z = r ^ b * z) : a = b := by
  have hstep : ∀ {x y : ℕ}, x < B → y < B → r ^ x * z = r ^ y * z → x < y → False := by
    intro x y _ hy hxy hlt
    have hcancel : r ^ x * (r ^ (y - x) * z) = r ^ x * z := by
      calc r ^ x * (r ^ (y - x) * z) = (r ^ x * r ^ (y - x)) * z := by ring
        _ = r ^ (x + (y - x)) * z := by rw [← pow_add]
        _ = r ^ y * z := by congr 2; omega
        _ = r ^ x * z := hxy.symm
    have hr1 : r ^ (y - x) = 1 :=
      mul_right_cancel₀ hz (by simpa using mul_left_cancel₀ (pow_ne_zero x hr) hcancel)
    exact hno (y - x) (by omega) (by omega) hr1
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim (hstep ha hb hab hlt)
  · rfl
  · exact False.elim (hstep hb ha hab.symm hgt)

private lemma exists_contiguous_orbit_component {q : ℂ} (hq : q ≠ 0) {S : Finset ℂ}
    (h0 : (0 : ℂ) ∉ S) (hne : S.Nonempty) :
    ∃ (lam₀ : ℂ) (B : ℕ),
      0 < B ∧ B ≤ S.card ∧
      (∀ s < B, q ^ s * lam₀ ∈ S) ∧
      (∀ s₁ < B, ∀ s₂ < B, q ^ s₁ * lam₀ = q ^ s₂ * lam₀ → s₁ = s₂) ∧
      (∀ z ∈ S, (∃ s < B, q * z = q ^ s * lam₀) → ∃ s < B, z = q ^ s * lam₀) ∧
      (∀ s < B, q * (q ^ s * lam₀) ∈ S → ∃ s' < B, q * (q ^ s * lam₀) = q ^ s' * lam₀) := by
  classical
  by_cases hhead : ∃ lam₀ ∈ S, q⁻¹ * lam₀ ∉ S
  · obtain ⟨lam₀, hlam₀_S, ht₀_not⟩ := hhead
    have hlam₀_ne : lam₀ ≠ 0 := fun h ↦ h0 (h ▸ hlam₀_S)
    have hno_per_all : ∀ (N : ℕ), (∀ s < N, q ^ s * lam₀ ∈ S) → ∀ d, 0 < d → d < N → q ^ d ≠ 1 := by
      intro N hall d hd0 hdN hqd1
      have heq_inv : q ^ (d - 1) * lam₀ = q⁻¹ * lam₀ := mul_left_cancel₀ hq (by
        calc q * (q ^ (d - 1) * lam₀) = q ^ ((d - 1) + 1) * lam₀ := by rw [pow_succ']; ring
          _ = q ^ d * lam₀ := by congr 2; omega
          _ = q * (q⁻¹ * lam₀) := by rw [hqd1, one_mul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul])
      exact ht₀_not (heq_inv ▸ hall (d - 1) (by omega))
    have hex_stop : ∃ B : ℕ, 0 < B ∧ q ^ B * lam₀ ∉ S := by
      by_contra hnone; push Not at hnone
      have hall : ∀ s : ℕ, q ^ s * lam₀ ∈ S := fun s ↦ by
        rcases Nat.eq_zero_or_pos s with rfl | hs; · simpa using hlam₀_S
        · exact hnone s hs
      let f : Fin (S.card + 1) → {y : ℂ // y ∈ S} := fun s ↦ ⟨q ^ s.1 * lam₀, hall s.1⟩
      obtain ⟨s₁, s₂, hsne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      exact hsne (Fin.ext (pow_mul_inj_of_no_period hq hlam₀_ne
        (hno_per_all (S.card + 1) fun s _ ↦ hall s) s₁.isLt s₂.isLt (congrArg Subtype.val hfeq)))
    let B := Nat.find hex_stop
    have hB_pos : 0 < B := (Nat.find_spec hex_stop).1
    have hB_not : q ^ B * lam₀ ∉ S := (Nat.find_spec hex_stop).2
    have hB_in : ∀ s < B, q ^ s * lam₀ ∈ S := fun s hsB ↦ by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · simpa using hlam₀_S
      · by_contra hnot; exact Nat.find_min hex_stop hsB ⟨hs_pos, hnot⟩
    have hB_inj : ∀ s₁ < B, ∀ s₂ < B, q ^ s₁ * lam₀ = q ^ s₂ * lam₀ → s₁ = s₂ :=
      fun a ha b hb hab ↦ pow_mul_inj_of_no_period hq hlam₀_ne (hno_per_all B hB_in) ha hb hab
    have hB_le : B ≤ S.card := by
      let g : Fin B → {y : ℂ // y ∈ S} := fun s ↦ ⟨q ^ s.1 * lam₀, hB_in s.1 s.isLt⟩
      simpa using Fintype.card_le_of_injective g fun s₁ s₂ h ↦
        Fin.ext (hB_inj s₁.1 s₁.isLt s₂.1 s₂.isLt (congrArg Subtype.val h))
    refine ⟨lam₀, B, hB_pos, hB_le, hB_in, hB_inj, ?_, ?_⟩
    · rintro z hz ⟨s, hsB, hqz⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact False.elim (ht₀_not ((mul_left_cancel₀ hq (by
          rw [hqz, pow_zero, one_mul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]) :
          z = q⁻¹ * lam₀) ▸ hz))
      · refine ⟨s - 1, by omega, mul_left_cancel₀ hq ?_⟩
        calc q * z = q ^ ((s - 1) + 1) * lam₀ := by rw [hqz]; congr 2; omega
          _ = q * (q ^ (s - 1) * lam₀) := by rw [pow_succ']; ring
    · intro s hsB hqzS
      by_cases hs1 : s + 1 < B
      · exact ⟨s + 1, hs1, by rw [pow_succ']; ring⟩
      · have hs_eq : s + 1 = B := by omega
        exact False.elim (hB_not ((by rw [← hs_eq, pow_succ']; ring :
          q ^ B * lam₀ = q * (q ^ s * lam₀)) ▸ hqzS))
  · push Not at hhead
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0 (h ▸ hx₀)
    have hinv_pow_mem : ∀ t : ℕ, (q⁻¹) ^ t * x₀ ∈ S := fun t ↦ by
      induction t with
      | zero => simpa using hx₀
      | succ t ih => rw [pow_succ', mul_assoc]; exact hhead _ ih
    have hper : ∃ L : ℕ, 0 < L ∧ L ≤ S.card ∧ q ^ L = 1 := by
      let f : Fin (S.card + 1) → {y : ℂ // y ∈ S} := fun t ↦ ⟨(q⁻¹) ^ t.1 * x₀, hinv_pow_mem t.1⟩
      obtain ⟨t₁, t₂, htne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have hweq : (q⁻¹) ^ t₁.1 * x₀ = (q⁻¹) ^ t₂.1 * x₀ := congrArg Subtype.val hfeq
      have hdiff_pow : ∀ {a b : ℕ}, a ≤ S.card → b ≤ S.card → a < b →
          (q⁻¹) ^ a * x₀ = (q⁻¹) ^ b * x₀ → 0 < b - a ∧ b - a ≤ S.card ∧ q ^ (b - a) = 1 := by
        intro a b _ hb hlt hab
        have hc : (q⁻¹) ^ a * ((q⁻¹) ^ (b - a) * x₀) = (q⁻¹) ^ a * x₀ := by
          calc (q⁻¹) ^ a * ((q⁻¹) ^ (b - a) * x₀)
              = (q⁻¹) ^ (a + (b - a)) * x₀ := by rw [pow_add]; ring
            _ = (q⁻¹) ^ b * x₀ := by congr 2; omega
            _ = (q⁻¹) ^ a * x₀ := hab.symm
        have hinv1 : (q⁻¹) ^ (b - a) = 1 := mul_right_cancel₀ hx₀_ne
          (by simpa using mul_left_cancel₀ (pow_ne_zero a (inv_ne_zero hq)) hc)
        refine ⟨by omega, by omega, ?_⟩
        calc q ^ (b - a) = (q * q⁻¹) ^ (b - a) := by rw [mul_pow, hinv1, mul_one]
          _ = 1 := by rw [mul_inv_cancel₀ hq, one_pow]
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
      · exact ⟨t₂.1 - t₁.1, hdiff_pow (Nat.le_of_lt_succ t₁.isLt)
          (Nat.le_of_lt_succ t₂.isLt) hlt hweq⟩
      · exact False.elim (htne (Fin.ext heq))
      · exact ⟨t₁.1 - t₂.1, hdiff_pow (Nat.le_of_lt_succ t₂.isLt)
          (Nat.le_of_lt_succ t₁.isLt) hgt hweq.symm⟩
    let L := Nat.find hper
    obtain ⟨hL_pos, hL_le, hL_pow⟩ := Nat.find_spec hper
    have hL_min : ∀ d, 0 < d → d < L → q ^ d ≠ 1 := fun d hd0 hdL hd1 ↦
      Nat.find_min hper hdL ⟨hd0, hdL.le.trans hL_le, hd1⟩
    have hall_in : ∀ s < L, q ^ s * x₀ ∈ S := fun s hsL ↦ by
      have heq : (q⁻¹) ^ (L - s) * x₀ = q ^ s * x₀ := mul_left_cancel₀ (pow_ne_zero (L - s) hq) (by
        calc q ^ (L - s) * ((q⁻¹) ^ (L - s) * x₀)
            = (q * q⁻¹) ^ (L - s) * x₀ := by rw [mul_pow]; ring
          _ = q ^ L * x₀ := by rw [mul_inv_cancel₀ hq, one_pow, hL_pow]
          _ = q ^ (L - s) * (q ^ s * x₀) := by rw [← mul_assoc, ← pow_add]; congr 2; omega)
      exact heq ▸ hinv_pow_mem (L - s)
    refine ⟨x₀, L, hL_pos, hL_le, hall_in,
      fun a ha b hb hab ↦ pow_mul_inj_of_no_period hq hx₀_ne hL_min ha hb hab, ?_, ?_⟩
    · rintro z _ ⟨s, hsL, hqz⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · refine ⟨L - 1, by omega, mul_left_cancel₀ hq ?_⟩
        calc q * z = q ^ ((L - 1) + 1) * x₀ := by rw [hqz, pow_zero, ← hL_pow]; congr 2; omega
          _ = q * (q ^ (L - 1) * x₀) := by rw [pow_succ']; ring
      · refine ⟨s - 1, by omega, mul_left_cancel₀ hq ?_⟩
        calc q * z = q ^ ((s - 1) + 1) * x₀ := by rw [hqz]; congr 2; omega
          _ = q * (q ^ (s - 1) * x₀) := by rw [pow_succ']; ring
    · intro s hsL _
      by_cases hs1 : s + 1 < L
      · exact ⟨s + 1, hs1, by rw [pow_succ']; ring⟩
      · have hs_eq : s + 1 = L := by omega
        refine ⟨0, hL_pos, ?_⟩
        calc q * (q ^ s * x₀) = q ^ (s + 1) * x₀ := by rw [pow_succ']; ring
          _ = q ^ 0 * x₀ := by rw [hs_eq, hL_pow, pow_zero]

private lemma exists_orbitChain_cover (q : ℂ) (hq : q ≠ 0) :
    ∀ (n : ℕ) (S : Finset ℂ), (0 : ℂ) ∉ S → S.card ≤ n →
      ∃ (m : ℕ), m ≤ S.card ∧ ∃ (bound : Fin m → ℕ) (lam : Fin m → ℂ),
        (∀ i : Fin m, 0 < bound i) ∧ (∀ i : Fin m, bound i ≤ S.card) ∧
        (∀ i : Fin m, lam i ∈ S) ∧
        (∀ (i : Fin m) (s : ℕ), s < bound i → q ^ s * lam i ∈ S) ∧
        (∀ y ∈ S, ∃ (i : Fin m) (s : ℕ), s < bound i ∧ y = q ^ s * lam i) ∧
        (∀ (i₁ i₂ : Fin m) (s₁ s₂ : ℕ), s₁ < bound i₁ → s₂ < bound i₂ →
          q ^ s₁ * lam i₁ = q ^ s₂ * lam i₂ → i₁ = i₂ ∧ s₁ = s₂) ∧
        (∀ (i₁ i₂ : Fin m) (s₁ s₂ : ℕ), s₁ < bound i₁ → s₂ < bound i₂ →
          q ^ s₂ * lam i₂ = q ^ (s₁ + 1) * lam i₁ → i₁ = i₂)
  | 0, S, _, hcard => by
    have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hempty
    exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ hy ↦ by simp at hy,
      fun i₁ ↦ Fin.elim0 i₁, fun i₁ ↦ Fin.elim0 i₁⟩
  | n + 1, S, h0, hcard => by
    classical
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ hy ↦ by simp at hy,
        fun i₁ ↦ Fin.elim0 i₁, fun i₁ ↦ Fin.elim0 i₁⟩
    · obtain ⟨lam₀, B, hB_pos, hB_le, hB_in, hB_inj, hB_back, hB_fwd⟩ :=
        exists_contiguous_orbit_component hq h0 hne
      have hlam₀_S : lam₀ ∈ S := by simpa using hB_in 0 hB_pos
      let C₀ : Finset ℂ := S.filter (fun y ↦ ∃ s < B, y = q ^ s * lam₀)
      have hlam₀_C₀ : lam₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hlam₀_S, ⟨0, hB_pos, by simp⟩⟩
      let S' : Finset ℂ := S \ C₀
      have hS'_card_lt : S'.card < S.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨lam₀, hlam₀_C₀⟩)
      obtain ⟨m', hm', bound', lam', hbound'_pos, hbound', hlam'_mem, hlam'_pow, hlam'_cov,
          hlam'_inj, hlam'_step⟩ :=
        exists_orbitChain_cover q hq n S' (fun h ↦ h0 (Finset.sdiff_subset h)) (by omega)
      let lam : Fin (m' + 1) → ℂ := Fin.cons lam₀ lam'
      let bound : Fin (m' + 1) → ℕ := Fin.cons B bound'
      have hdisj : ∀ (j : Fin m') (s : ℕ), s < bound' j → q ^ s * lam' j ∉ C₀ :=
        fun j s hs ↦ (Finset.mem_sdiff.mp (hlam'_pow j s hs)).2
      refine ⟨m' + 1, by omega, bound, lam, Fin.cases hB_pos hbound'_pos,
        Fin.cases hB_le fun j ↦ (hbound' j).trans hS'_card_lt.le,
        Fin.cases hlam₀_S fun j ↦ Finset.sdiff_subset (hlam'_mem j), ?_, ?_, ?_, ?_⟩
      · intro i s hs; induction i using Fin.cases with
        | zero => exact hB_in s (by simpa [bound] using hs)
        | succ j => exact Finset.sdiff_subset (hlam'_pow j s (by simpa [bound] using hs))
      · intro y hy; by_cases hyC₀ : y ∈ C₀
        · obtain ⟨_, s, hsB, rfl⟩ := Finset.mem_filter.mp hyC₀; exact ⟨0, s, hsB, rfl⟩
        · obtain ⟨j, s, hsb, rfl⟩ := hlam'_cov y (Finset.mem_sdiff.mpr ⟨hy, hyC₀⟩)
          exact ⟨j.succ, s, hsb, rfl⟩
      · intro i₁ i₂ s₁ s₂ hs₁ hs₂ heq
        induction i₁ using Fin.cases with
        | zero => induction i₂ using Fin.cases with
          | zero =>
            simp only [bound, lam, Fin.cons_zero] at hs₁ hs₂ heq
            exact ⟨rfl, hB_inj s₁ hs₁ s₂ hs₂ heq⟩
          | succ j₂ =>
            simp only [bound, lam, Fin.cons_zero, Fin.cons_succ] at hs₁ hs₂ heq
            exact False.elim (hdisj j₂ s₂ hs₂
              (Finset.mem_filter.mpr ⟨heq ▸ hB_in s₁ hs₁, ⟨s₁, hs₁, heq.symm⟩⟩))
        | succ j₁ => induction i₂ using Fin.cases with
          | zero =>
            simp only [bound, lam, Fin.cons_zero, Fin.cons_succ] at hs₁ hs₂ heq
            exact False.elim (hdisj j₁ s₁ hs₁
              (Finset.mem_filter.mpr ⟨heq.symm ▸ hB_in s₂ hs₂, ⟨s₂, hs₂, heq⟩⟩))
          | succ j₂ =>
            simp only [bound, lam, Fin.cons_succ] at hs₁ hs₂ heq
            obtain ⟨hj, hs⟩ := hlam'_inj j₁ j₂ s₁ s₂ hs₁ hs₂ heq
            exact ⟨congrArg Fin.succ hj, hs⟩
      · intro i₁ i₂ s₁ s₂ hs₁ hs₂ heq
        induction i₁ using Fin.cases with
        | zero => induction i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ =>
            simp only [bound, lam, Fin.cons_zero, Fin.cons_succ] at hs₁ hs₂ heq
            have hstep : q * (q ^ s₁ * lam₀) = q ^ s₂ * lam' j₂ := by
              calc q * (q ^ s₁ * lam₀) = q ^ (s₁ + 1) * lam₀ := by rw [pow_succ']; ring
                _ = q ^ s₂ * lam' j₂ := heq.symm
            obtain ⟨s', hs'B, hstep'⟩ :=
              hB_fwd s₁ hs₁ (hstep ▸ Finset.sdiff_subset (hlam'_pow j₂ s₂ hs₂))
            exact False.elim (hdisj j₂ s₂ hs₂ (Finset.mem_filter.mpr
              ⟨Finset.sdiff_subset (hlam'_pow j₂ s₂ hs₂), ⟨s', hs'B, hstep.symm.trans hstep'⟩⟩))
        | succ j₁ => induction i₂ using Fin.cases with
          | zero =>
            simp only [bound, lam, Fin.cons_zero, Fin.cons_succ] at hs₁ hs₂ heq
            have hstep : q * (q ^ s₁ * lam' j₁) = q ^ s₂ * lam₀ := by
              calc q * (q ^ s₁ * lam' j₁) = q ^ (s₁ + 1) * lam' j₁ := by rw [pow_succ']; ring
                _ = q ^ s₂ * lam₀ := heq.symm
            obtain ⟨s', hs'B, hback'⟩ :=
              hB_back _ (Finset.sdiff_subset (hlam'_pow j₁ s₁ hs₁)) ⟨s₂, hs₂, hstep⟩
            exact False.elim (hdisj j₁ s₁ hs₁ (Finset.mem_filter.mpr
              ⟨Finset.sdiff_subset (hlam'_pow j₁ s₁ hs₁), ⟨s', hs'B, hback'⟩⟩))
          | succ j₂ =>
            simp only [bound, lam, Fin.cons_succ] at hs₁ hs₂ heq
            exact congrArg Fin.succ (hlam'_step j₁ j₂ s₁ s₂ hs₁ hs₂ heq)

/-- Given any `q ≠ 0` and any complex eigenvalue tuple `μ : Fin p → ℂ` (`p ≤ d`), constructs a
combinatorial orbit stratum `S : JordanOrbitStratum d` and a generic parameter vector
`lam₀ ∈ stratumGenericDomain q S` realizing the same Jordan normal matrix. -/
theorem exists_orbitTag_of_eig {d p : ℕ} (hp : p ≤ d) (r : Fin p → ℕ)
    (hr_pos : ∀ a : Fin p, 0 < r a) (hsum : ∑ a : Fin p, r a = d)
    {q : ℂ} (hq : q ≠ 0) (μ : Fin p → ℂ) :
    ∃ (S : JordanOrbitStratum d) (lam₀ : Fin S.m → ℂ),
      (∀ i : Fin S.m, ∃ a s, S.tag a = some (i, s)) ∧
      lam₀ ∈ stratumGenericDomain q S ∧
      Matrix.jordanNormalMatrix S.r (eigOfTag q S.tag lam₀) S.hsum =
        Matrix.jordanNormalMatrix r μ hsum := by
  classical
  let E : Finset ℂ := (Finset.univ.image μ).erase 0
  have h0E : (0 : ℂ) ∉ E := Finset.notMem_erase 0 _
  have hE_le : E.card ≤ p := by
    calc E.card ≤ (Finset.univ.image μ).card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := Finset.card_fin p
  obtain ⟨m, hmE, bound, lam₀, hbound_pos, hbound_le, hlam₀_mem, _, hcov, hinj, hstep⟩ :=
    exists_orbitChain_cover q hq p E h0E hE_le
  have hm_le : m ≤ p := hmE.trans hE_le
  have hex_pair : ∀ y : ℂ, y ≠ 0 → y ∈ Finset.univ.image μ →
      ∃ pair : Fin m × Fin p,
        (pair.2 : ℕ) < bound pair.1 ∧ y = q ^ (pair.2 : ℕ) * lam₀ pair.1 := by
    intro y hy0 hyim
    obtain ⟨i, s, hsb, rfl⟩ := hcov y (Finset.mem_erase.mpr ⟨hy0, hyim⟩)
    exact ⟨(i, ⟨s, lt_of_lt_of_le hsb ((hbound_le i).trans hE_le)⟩), hsb, rfl⟩
  choose pickPair hpickPair_lt hpickPair_eq using hex_pair
  let tag : Fin p → Option (Fin m × Fin p) := fun a ↦
    if h0 : μ a = 0 then none
    else some (pickPair (μ a) h0 (Finset.mem_image_of_mem μ (Finset.mem_univ a)))
  refine ⟨⟨p, hp, r, hr_pos, hsum, m, hm_le, tag⟩, lam₀, ?_, ?_, ?_⟩
  · intro i
    have hiE : lam₀ i ∈ E := hlam₀_mem i
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hiE).2
    have ha0 : μ a ≠ 0 := ha_eq.symm ▸ (Finset.mem_erase.mp hiE).1
    let pair := pickPair (μ a) ha0 (Finset.mem_image_of_mem μ (Finset.mem_univ a))
    have hpair_lt : (pair.2 : ℕ) < bound pair.1 :=
      hpickPair_lt (μ a) ha0 (Finset.mem_image_of_mem μ (Finset.mem_univ a))
    have hpair_eq : lam₀ i = q ^ (pair.2 : ℕ) * lam₀ pair.1 := by
      rw [← ha_eq]; exact hpickPair_eq (μ a) ha0 (Finset.mem_image_of_mem μ (Finset.mem_univ a))
    have heq_is := hinj i pair.1 0 pair.2.1 (hbound_pos i) hpair_lt (by simpa using hpair_eq)
    have h0_lt_p : 0 < p := Nat.zero_lt_of_lt pair.2.isLt
    have hpair_val : pair = (i, ⟨0, h0_lt_p⟩) := Prod.ext heq_is.1.symm (Fin.ext heq_is.2.symm)
    refine ⟨a, ⟨0, h0_lt_p⟩, ?_⟩
    simp only [tag, ha0, ↓reduceDIte]; exact congrArg some hpair_val
  · have hpick_lt : ∀ (a : Fin p) (ha0 : μ a ≠ 0) (i : Fin m) (s : Fin p),
        tag a = some (i, s) → (s : ℕ) < bound i := by
      intro a ha0 i s ha; simp only [tag, ha0, ↓reduceDIte] at ha
      have h := hpickPair_lt (μ a) ha0 (Finset.mem_image_of_mem μ (Finset.mem_univ a))
      rwa [Option.some.inj ha] at h
    have hne_of_some : ∀ {a : Fin p} {p' : Fin m × Fin p}, tag a = some p' → μ a ≠ 0 := by
      intro a _ ha h0; simp [tag, h0] at ha
    refine ⟨fun i ↦ (Finset.mem_erase.mp (hlam₀_mem i)).1, ?_, ?_⟩
    · intro a b i₁ s₁ i₂ s₂ ha hb hne heq
      obtain ⟨hi, hs⟩ := hinj i₁ i₂ s₁.1 s₂.1
        (hpick_lt a (hne_of_some ha) i₁ s₁ ha) (hpick_lt b (hne_of_some hb) i₂ s₂ hb) heq
      exact hne (Prod.ext hi (Fin.ext hs))
    · intro a b i₁ s₁ i₂ s₂ ha hb hne heq
      exact hne (hstep i₁ i₂ s₁.1 s₂.1
        (hpick_lt a (hne_of_some ha) i₁ s₁ ha) (hpick_lt b (hne_of_some hb) i₂ s₂ hb) heq)
  · congr 1; ext a; dsimp only [tag, eigOfTag]; split_ifs with ha0
    · exact ha0.symm
    · exact (hpickPair_eq (μ a) ha0 (Finset.mem_image_of_mem μ (Finset.mem_univ a))).symm

end OrbitStrata

/-! ### 4. Rational Parametrizations and Jacobian Rank Bounds -/
section StratumRationalParam

/-- Combinatorial predicate on block pairs `(a, b)` characterizing equal eigenvalues on
`stratumGenericDomain q S`. -/
@[expose] def isCommBlockPair {d : ℕ} (S : JordanOrbitStratum d) (a b : Fin S.p) : Prop :=
  S.tag a = S.tag b

/-- Combinatorial predicate on block pairs `(a, b)` characterizing `eig b = q * eig a` on
`stratumGenericDomain q S`. -/
@[expose] def isQCommBlockPair {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) (a b : Fin S.p) : Prop :=
  (S.tag a = none ∧ S.tag b = none) ∨
    ∃ (i : Fin S.m) (s₁ s₂ : Fin S.p),
      S.tag a = some (i, s₁) ∧ S.tag b = some (i, s₂) ∧ q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1)

/-- Dimension of the commutant `{C | C * J(λ) = J(λ) * C}` for `λ ∈ stratumGenericDomain q S`. -/
noncomputable def stratumCommDim {d : ℕ} (S : JordanOrbitStratum d) : ℕ := by
  classical
  exact ∑ a : Fin S.p, ∑ b : Fin S.p, if isCommBlockPair S a b then min (S.r a) (S.r b) else 0

/-- Definitional expansion of `stratumCommDim`. -/
theorem stratumCommDim_def {d : ℕ} (S : JordanOrbitStratum d)
    [∀ a b, Decidable (isCommBlockPair S a b)] :
    stratumCommDim S =
      ∑ a : Fin S.p, ∑ b : Fin S.p, if isCommBlockPair S a b then min (S.r a) (S.r b) else 0 := by
  dsimp only [stratumCommDim]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> rfl

/-- Dimension of the `q`-commutant `{Q | Q * J(λ) = q • (J(λ) * Q)}` for
`λ ∈ stratumGenericDomain q S`. -/
noncomputable def stratumQCommDim {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) : ℕ := by
  classical
  exact ∑ a : Fin S.p, ∑ b : Fin S.p, if isQCommBlockPair q S a b then min (S.r a) (S.r b) else 0

/-- Definitional expansion of `stratumQCommDim`. -/
theorem stratumQCommDim_def {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d)
    [∀ a b, Decidable (isQCommBlockPair q S a b)] :
    stratumQCommDim q S = ∑ a : Fin S.p, ∑ b : Fin S.p,
      if isQCommBlockPair q S a b then min (S.r a) (S.r b) else 0 := by
  dsimp only [stratumQCommDim]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> rfl

/-- On `stratumGenericDomain q S`, two blocks have equal eigenvalues iff `isCommBlockPair S a b`. -/
theorem eigOfTag_eq_iff_isCommBlockPair {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (S : JordanOrbitStratum d) {lam : Fin S.m → ℂ} (hlam : lam ∈ stratumGenericDomain q S)
    (a b : Fin S.p) :
    eigOfTag q S.tag lam b = eigOfTag q S.tag lam a ↔ isCommBlockPair S a b := by
  rw [isCommBlockPair]
  constructor
  · intro heq
    rcases ha : S.tag a with _ | ⟨i₁, s₁⟩ <;> rcases hb : S.tag b with _ | ⟨i₂, s₂⟩
    · rfl
    · simp only [eigOfTag_none _ _ _ ha, eigOfTag_some _ _ _ hb] at heq
      exact False.elim (mul_ne_zero (pow_ne_zero _ hq) (hlam.1 i₂) heq)
    · simp only [eigOfTag_none _ _ _ hb, eigOfTag_some _ _ _ ha] at heq
      exact False.elim (mul_ne_zero (pow_ne_zero _ hq) (hlam.1 i₁) heq.symm)
    · simp only [eigOfTag_some _ _ _ ha, eigOfTag_some _ _ _ hb] at heq
      by_cases hne : (i₁, s₁) ≠ (i₂, s₂)
      · exact False.elim (hlam.2.1 a b i₁ s₁ i₂ s₂ ha hb hne heq.symm)
      · push Not at hne; rw [hne]
  · intro h; simp [eigOfTag, h]

/-- On `stratumGenericDomain q S` (`q ≠ 0`), `eig b = q * eig a` iff `isQCommBlockPair q S a b`. -/
theorem eigOfTag_eq_mul_iff_isQCommBlockPair {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (S : JordanOrbitStratum d) {lam : Fin S.m → ℂ} (hlam : lam ∈ stratumGenericDomain q S)
    (a b : Fin S.p) :
    eigOfTag q S.tag lam b = q * eigOfTag q S.tag lam a ↔ isQCommBlockPair q S a b := by
  rw [isQCommBlockPair]
  constructor
  · intro heq
    rcases ha : S.tag a with _ | ⟨i₁, s₁⟩ <;> rcases hb : S.tag b with _ | ⟨i₂, s₂⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · simp only [eigOfTag_none _ _ _ ha, eigOfTag_some _ _ _ hb, mul_zero] at heq
      exact False.elim (mul_ne_zero (pow_ne_zero _ hq) (hlam.1 i₂) heq)
    · simp only [eigOfTag_none _ _ _ hb, eigOfTag_some _ _ _ ha] at heq
      exact False.elim (mul_ne_zero hq (mul_ne_zero (pow_ne_zero _ hq) (hlam.1 i₁)) heq.symm)
    · simp only [eigOfTag_some _ _ _ ha, eigOfTag_some _ _ _ hb] at heq
      have hpow_eq : q ^ (s₂ : ℕ) * lam i₂ = q ^ ((s₁ : ℕ) + 1) * lam i₁ := by
        calc q ^ (s₂ : ℕ) * lam i₂ = q * (q ^ (s₁ : ℕ) * lam i₁) := heq
          _ = q ^ ((s₁ : ℕ) + 1) * lam i₁ := by rw [pow_succ']; ring
      by_cases hi : i₁ = i₂
      · subst hi; refine Or.inr ⟨i₁, s₁, s₂, rfl, rfl, mul_right_cancel₀ (hlam.1 i₁) hpow_eq⟩
      · exact False.elim (hlam.2.2 a b i₁ s₁ i₂ s₂ ha hb hi hpow_eq)
  · rintro (⟨ha, hb⟩ | ⟨i, s₁, s₂, ha, hb, hpow⟩)
    · simp [eigOfTag_none _ _ _ ha, eigOfTag_none _ _ _ hb]
    · simp only [eigOfTag_some _ _ _ ha, eigOfTag_some _ _ _ hb]; rw [hpow, pow_succ']; ring

private lemma twistedSylvesterKer_upperJordanBlock_eq_zero {m n : ℕ} (q μ : ℂ) :
    twistedSylvesterKer q (Matrix.upperJordanBlock m μ) (Matrix.upperJordanBlock n (q * μ)) =
      twistedSylvesterKer q (Matrix.upperJordanBlock m 0) (Matrix.upperJordanBlock n (q * 0)) := by
  ext Q
  simp only [mem_twistedSylvesterKer_iff, Matrix.upperJordanBlock_eq_algebraMap_add,
    Matrix.mul_add, Matrix.add_mul, smul_add, mul_zero, map_zero, zero_add]
  have hL : Q * algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (q * μ) = (q * μ) • Q := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  have hR : q • (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) μ * Q) = (q * μ) • Q := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, mul_assoc]
  rw [hL, hR, add_left_cancel_iff]

/-- Parameter index type for the `q`-commutant space `twistedSylvesterKer q (J lam) (J lam)` on
stratum `S`. -/
abbrev stratumQParamType {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) : Type :=
  Σ ab : {ab : Fin S.p × Fin S.p // isQCommBlockPair q S ab.1 ab.2},
    Fin (min (S.r ab.1.1) (S.r ab.1.2))

/-- Cardinality of `stratumQParamType q S` equals `stratumQCommDim q S`. -/
theorem card_stratumQParamType {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Nat.card (stratumQParamType q S) = stratumQCommDim q S := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, stratumQCommDim]
  simp only [Fintype.card_fin]
  refine (Finset.sum_bij (g := fun ab ↦ min (S.r ab.1) (S.r ab.2)) (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ab hab ↦ ⟨⟨ab, (Finset.mem_filter.mp hab).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).trans ?_
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- `ℂ`-linear parameterization of `twistedSylvesterKer q (J lam) (J lam)` independent of
`lam ∈ stratumGenericDomain q S`. -/
noncomputable def stratumQMat {d : ℕ} {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d) :
    (stratumQParamType q S → ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun w := by
    classical
    exact (matBlockEquiv S.r S.hsum).symm fun a b ↦
      if h : isQCommBlockPair q S a b then
        ((twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
          fun k ↦ w ⟨⟨(a, b), h⟩, k⟩).1
      else 0
  map_add' w₁ w₂ := by
    classical
    apply (matBlockEquiv S.r S.hsum).injective; ext a b i j
    rw [map_add (matBlockEquiv S.r S.hsum), Pi.add_apply, Pi.add_apply, Matrix.add_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    by_cases h : isQCommBlockPair q S a b
    · simp only [h, ↓reduceDIte, Pi.add_apply]
      exact congr_fun₂ (congrArg Subtype.val
        (map_add (twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
          (fun k ↦ w₁ ⟨⟨(a, b), h⟩, k⟩) (fun k ↦ w₂ ⟨⟨(a, b), h⟩, k⟩))) i j
    · simp [h]
  map_smul' c w := by
    classical
    apply (matBlockEquiv S.r S.hsum).injective; ext a b i j
    rw [map_smul (matBlockEquiv S.r S.hsum), Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    by_cases h : isQCommBlockPair q S a b
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      exact congr_fun₂ (congrArg Subtype.val
        (map_smul (twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
          c (fun k ↦ w ⟨⟨(a, b), h⟩, k⟩))) i j
    · simp [h]

/-- For every `lam ∈ stratumGenericDomain q S`, `stratumQMat hq S` maps
`(stratumQParamType q S → ℂ)` bijectively onto `{Q | Q * J = q • (J * Q)}`. -/
theorem stratumQMat_mem_and_surj {d : ℕ} {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d)
    {lam : Fin S.m → ℂ} (hlam : lam ∈ stratumGenericDomain q S) :
    let J := Matrix.jordanNormalMatrix S.r (eigOfTag q S.tag lam) S.hsum
    (∀ w, stratumQMat hq S w * J = q • (J * stratumQMat hq S w)) ∧
      ∀ Q, Q * J = q • (J * Q) → ∃ w, stratumQMat hq S w = Q := by
  classical
  intro J
  let μ := eigOfTag q S.tag lam
  have hiff : ∀ a b : Fin S.p, μ b = q * μ a ↔ isQCommBlockPair q S a b :=
    eigOfTag_eq_mul_iff_isQCommBlockPair hq S hlam
  have hblk_of_Q : ∀ (Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q ∈ twistedSylvesterKer q J J)
      (a b : Fin S.p), isQCommBlockPair q S a b →
      matBlockEquiv S.r S.hsum Q a b ∈
        twistedSylvesterKer q (Matrix.upperJordanBlock (S.r a) 0)
          (Matrix.upperJordanBlock (S.r b) (q * 0)) := by
    intro Q hQ a b h
    rw [← twistedSylvesterKer_upperJordanBlock_eq_zero q (μ a), ← (hiff a b).mpr h,
      ← twistedSylvesterKerJordanNormalEquiv_apply q S.r μ S.hsum ⟨Q, hQ⟩ a b]
    exact (twistedSylvesterKerJordanNormalEquiv q S.r μ S.hsum ⟨Q, hQ⟩ a b).2
  constructor
  · intro w
    rw [← mem_twistedSylvesterKer_iff]
    let M : ∀ a b : Fin S.p,
        twistedSylvesterKer q (Matrix.upperJordanBlock (S.r a) (μ a))
          (Matrix.upperJordanBlock (S.r b) (μ b)) := fun a b ↦
      ⟨matBlockEquiv S.r S.hsum (stratumQMat hq S w) a b, by
        dsimp only [stratumQMat, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearEquiv.apply_symm_apply]
        split_ifs with h
        · rw [(hiff a b).mpr h, twistedSylvesterKer_upperJordanBlock_eq_zero]
          exact ((twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
            fun k ↦ w ⟨⟨(a, b), h⟩, k⟩).2
        · exact Submodule.zero_mem _⟩
    have heq :
        ((twistedSylvesterKerJordanNormalEquiv q S.r μ S.hsum).symm M).1 = stratumQMat hq S w := by
      apply (matBlockEquiv S.r S.hsum).injective; ext a b i j
      have h1 := congr_fun₂ (twistedSylvesterKerJordanNormalEquiv_apply q S.r μ S.hsum
        ((twistedSylvesterKerJordanNormalEquiv q S.r μ S.hsum).symm M) a b) i j
      rw [LinearEquiv.apply_symm_apply] at h1; exact h1.symm
    rw [← heq]; exact ((twistedSylvesterKerJordanNormalEquiv q S.r μ S.hsum).symm M).2
  · intro Q hQ'
    have hQ : Q ∈ twistedSylvesterKer q J J := mem_twistedSylvesterKer_iff.mpr hQ'
    let w : stratumQParamType q S → ℂ := fun ⟨⟨(a, b), h⟩, k⟩ ↦
      twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0
        ⟨matBlockEquiv S.r S.hsum Q a b, hblk_of_Q Q hQ a b h⟩ k
    refine ⟨w, ?_⟩
    apply (matBlockEquiv S.r S.hsum).injective; ext a b i j
    dsimp only [stratumQMat, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply]
    split_ifs with h
    · exact congr_fun₂ (congrArg Subtype.val (LinearEquiv.symm_apply_apply
        (twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0)
        ⟨matBlockEquiv S.r S.hsum Q a b, hblk_of_Q Q hQ a b h⟩)) i j
    · have hbot := twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne (S.r a) (S.r b)
        (fun heq : q * μ a = μ b ↦ h ((hiff a b).mp heq.symm))
      have hblk_mem :
          matBlockEquiv S.r S.hsum Q a b ∈
            twistedSylvesterKer q (Matrix.upperJordanBlock (S.r a) (μ a))
              (Matrix.upperJordanBlock (S.r b) (μ b)) := by
        rw [← twistedSylvesterKerJordanNormalEquiv_apply q S.r μ S.hsum ⟨Q, hQ⟩ a b]
        exact (twistedSylvesterKerJordanNormalEquiv q S.r μ S.hsum ⟨Q, hQ⟩ a b).2
      rw [hbot, Submodule.mem_bot] at hblk_mem; exact (congr_fun₂ hblk_mem i j).symm

/-- Parameter coordinate type for the rational parametrization of stratum `S`. -/
abbrev stratumParamVar {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) : Type :=
  (Fin d × Fin d) ⊕ Fin S.m ⊕ stratumQParamType q S

/-- Classical `Fintype` instance on `stratumParamVar q S`. -/
noncomputable instance instFintypeStratumParamVar {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Fintype (stratumParamVar q S) := by
  classical exact inferInstance

private noncomputable def stratumPMatPoly {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Matrix (Fin d) (Fin d) (MvPolynomial (stratumParamVar q S) ℂ) :=
  Matrix.of fun i j ↦ X (Sum.inl (i, j))

private noncomputable def stratumJMatPoly {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Matrix (Fin d) (Fin d) (MvPolynomial (stratumParamVar q S) ℂ) :=
  Matrix.jordanNormalMatrix S.r (fun a ↦ match S.tag a with
    | none => 0 | some (i, s) => C (q ^ (s : ℕ)) * X (Sum.inr (Sum.inl i))) S.hsum

private noncomputable def stratumQMatPoly {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (S : JordanOrbitStratum d) : Matrix (Fin d) (Fin d) (MvPolynomial (stratumParamVar q S) ℂ) := by
  classical
  exact (matBlockEquiv S.r S.hsum).symm fun a b ↦
    if h : isQCommBlockPair q S a b then
      Matrix.of fun i j ↦ ∑ u : stratumQParamType q S,
        C (((stratumQMat hq S (Pi.single u 1)) (Fin.cast S.hsum (finSigmaFinEquiv ⟨a, i⟩))
          (Fin.cast S.hsum (finSigmaFinEquiv ⟨b, j⟩)))) * X (Sum.inr (Sum.inr u))
    else 0

/-- Numerator polynomials `(P * Q(w) * adjugate P, P * J(λ) * adjugate P)` for stratum `S`. -/
noncomputable def stratumRatNum {d : ℕ} {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d) :
    (Fin 2 × Fin d × Fin d) → MvPolynomial (stratumParamVar q S) ℂ
  | (0, i, j) => (stratumPMatPoly q S * stratumQMatPoly hq S * (stratumPMatPoly q S).adjugate) i j
  | (1, i, j) => (stratumPMatPoly q S * stratumJMatPoly q S * (stratumPMatPoly q S).adjugate) i j

/-- Common denominator polynomial `det(P)` for stratum `S`. -/
noncomputable def stratumRatDen {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    (Fin 2 × Fin d × Fin d) → MvPolynomial (stratumParamVar q S) ℂ :=
  fun _ ↦ (stratumPMatPoly q S).det

/-- Zariski-open domain `{det P ≠ 0} × U_gen × ℂ^{d_Q}` for stratum `S`. -/
@[expose] def stratumOpenDomain {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    Set (stratumParamVar q S → ℂ) :=
  {x | (Matrix.of fun i j ↦ x (Sum.inl (i, j))).det ≠ 0 ∧
    (fun i ↦ x (Sum.inr (Sum.inl i))) ∈ stratumGenericDomain q S}

/-- `stratumOpenDomain q S` is Zariski-open in `stratumParamVar q S → ℂ`. -/
theorem isOpen_stratumOpenDomain {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    @IsOpen (stratumParamVar q S → ℂ) (affineZariskiTopology ℂ (stratumParamVar q S))
      (stratumOpenDomain q S) := by
  let _ : TopologicalSpace (stratumParamVar q S → ℂ) := affineZariskiTopology ℂ _
  let _ : TopologicalSpace (Fin S.m → ℂ) := affineZariskiTopology ℂ (Fin S.m)
  let projLam : (stratumParamVar q S → ℂ) →ₗ[ℂ] (Fin S.m → ℂ) :=
    { toFun := fun x i ↦ x (Sum.inr (Sum.inl i)), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : stratumOpenDomain q S =
      {x | MvPolynomial.aeval x (stratumPMatPoly q S).det ≠ 0} ∩
        (projLam ⁻¹' stratumGenericDomain q S) := by
    ext x
    simp only [stratumOpenDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, projLam,
      LinearMap.coe_mk, AddHom.coe_mk, stratumPMatPoly]
    refine and_congr_left' ?_
    have hmat : (MvPolynomial.aeval x).toRingHom.mapMatrix (stratumPMatPoly q S) =
        Matrix.of fun i j ↦ x (Sum.inl (i, j)) := by ext i j; simp [stratumPMatPoly]
    change (Matrix.of fun i j ↦ x (Sum.inl (i, j))).det ≠ 0 ↔
      (MvPolynomial.aeval x).toRingHom (stratumPMatPoly q S).det ≠ 0
    rw [RingHom.map_det, hmat]
  rw [heq]
  exact (isOpen_affineZariski_basicOpen _).inter
    ((isOpen_stratumGenericDomain q S).preimage (LinearMap.continuous_affineZariski projLam))

private lemma ringHom_mapMatrix_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (A * B) = f.mapMatrix A * f.mapMatrix B := by
  ext i j; simp [Matrix.mul_apply, map_mul]

private lemma aeval_stratumPMatPoly {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d)
    (x : stratumParamVar q S → ℂ) :
    (MvPolynomial.aeval x).toRingHom.mapMatrix (stratumPMatPoly q S) =
      Matrix.of fun i j ↦ x (Sum.inl (i, j)) := by
  ext i j; simp [stratumPMatPoly]

private lemma aeval_stratumJMatPoly {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d)
    (x : stratumParamVar q S → ℂ) :
    (MvPolynomial.aeval x).toRingHom.mapMatrix (stratumJMatPoly q S) =
      Matrix.jordanNormalMatrix S.r
        (eigOfTag q S.tag (fun i ↦ x (Sum.inr (Sum.inl i)))) S.hsum := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, stratumJMatPoly,
    Matrix.jordanNormalMatrix_apply, eigOfTag]
  split_ifs
  · cases S.tag ((finSigmaFinEquiv.trans (finCongr S.hsum)).symm a).fst <;>
      simp [apply_ite (MvPolynomial.eval x)]
  · simp

private lemma aeval_stratumQMatPoly {d : ℕ} {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d)
    (x : stratumParamVar q S → ℂ) :
    (MvPolynomial.aeval x).toRingHom.mapMatrix (stratumQMatPoly hq S) =
      stratumQMat hq S (fun u ↦ x (Sum.inr (Sum.inr u))) := by
  classical
  apply (matBlockEquiv S.r S.hsum).injective; ext a b i j
  rw [matBlockEquiv_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    ← matBlockEquiv_apply S.r S.hsum (stratumQMatPoly hq S)]
  dsimp only [stratumQMatPoly]; rw [LinearEquiv.apply_symm_apply]
  split_ifs with h
  · simp only [Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hw : (fun u ↦ x (Sum.inr (Sum.inr u))) =
        ∑ u : stratumQParamType q S, x (Sum.inr (Sum.inr u)) • Pi.single u (1 : ℂ) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Matrix.sum_apply]
    simp only [Pi.smul_apply, LinearMap.map_smul, LinearEquiv.map_smul, Matrix.smul_apply,
      smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [matBlockEquiv_apply]
  · simp [stratumQMat, h]

/-- Evaluation of `(stratumRatNum, stratumRatDen)` at `x ∈ stratumOpenDomain q S` produces
`(P * Q(w) * P⁻¹, P * J(λ) * P⁻¹)` in coordinate space `Fin 2 × Fin d × Fin d → ℂ`. -/
theorem eval_stratumRat_eq {d : ℕ} {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d)
    {x : stratumParamVar q S → ℂ} (hx : x ∈ stratumOpenDomain q S) :
    let P₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ x (Sum.inl (i, j))
    let J₀ : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.jordanNormalMatrix S.r
        (eigOfTag q S.tag (fun i ↦ x (Sum.inr (Sum.inl i)))) S.hsum
    let Q₀ : Matrix (Fin d) (Fin d) ℂ := stratumQMat hq S (fun u ↦ x (Sum.inr (Sum.inr u)))
    (∀ idx, MvPolynomial.aeval x (stratumRatDen q S idx) ≠ 0) ∧
      (fun idx ↦ MvPolynomial.aeval x (stratumRatNum hq S idx) /
        MvPolynomial.aeval x (stratumRatDen q S idx)) =
        matPairEquivFun ℂ d (P₀ * Q₀ * P₀⁻¹, P₀ * J₀ * P₀⁻¹) := by
  intro P₀ J₀ Q₀
  have hdet : P₀.det ≠ 0 := hx.1
  have hden_eq : MvPolynomial.aeval x (stratumPMatPoly q S).det = P₀.det := by
    change (MvPolynomial.aeval x).toRingHom (stratumPMatPoly q S).det = P₀.det
    rw [RingHom.map_det, aeval_stratumPMatPoly]
  refine ⟨fun idx ↦ by dsimp only [stratumRatDen]; rw [hden_eq]; exact hdet, ?_⟩
  have hadj : P₀.adjugate = P₀.det • P₀⁻¹ := by
    calc P₀.adjugate = (P₀⁻¹ * P₀) * P₀.adjugate := by
          rw [Matrix.nonsing_inv_mul P₀ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
      _ = P₀⁻¹ * (P₀ * P₀.adjugate) := Matrix.mul_assoc _ _ _
      _ = P₀.det • P₀⁻¹ := by rw [Matrix.mul_adjugate]; simp
  have hconj : ∀ (M_poly : Matrix (Fin d) (Fin d) (MvPolynomial (stratumParamVar q S) ℂ))
      (M₀ : Matrix (Fin d) (Fin d) ℂ),
      (MvPolynomial.aeval x).toRingHom.mapMatrix M_poly = M₀ → ∀ i j,
      MvPolynomial.aeval x ((stratumPMatPoly q S * M_poly * (stratumPMatPoly q S).adjugate) i j) /
        MvPolynomial.aeval x (stratumPMatPoly q S).det = (P₀ * M₀ * P₀⁻¹) i j := by
    intro M_poly M₀ hM i j
    have hnum : MvPolynomial.aeval x
        ((stratumPMatPoly q S * M_poly * (stratumPMatPoly q S).adjugate) i j) =
        (P₀ * M₀ * P₀.adjugate) i j := congr_fun₂ (by
      change (MvPolynomial.aeval x).toRingHom.mapMatrix
          (stratumPMatPoly q S * M_poly * (stratumPMatPoly q S).adjugate) = P₀ * M₀ * P₀.adjugate
      rw [ringHom_mapMatrix_mul, ringHom_mapMatrix_mul, aeval_stratumPMatPoly, hM,
        RingHom.map_adjugate, aeval_stratumPMatPoly]) i j
    rw [hnum, hden_eq, hadj, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ hdet]
  ext ⟨k, i, j⟩; fin_cases k
  · simpa [stratumRatNum, stratumRatDen] using hconj _ Q₀ (aeval_stratumQMatPoly hq S x) i j
  · simpa [stratumRatNum, stratumRatDen] using hconj _ J₀ (aeval_stratumJMatPoly q S x) i j

private noncomputable def evalLinePoly {σ : Type*} (x₀ δx : σ → ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun j ↦ Polynomial.C (x₀ j) + Polynomial.C (δx j) * Polynomial.X

private lemma coeff_zero_evalLinePoly {σ : Type*} (x₀ δx : σ → ℂ) (F : MvPolynomial σ ℂ) :
    (evalLinePoly x₀ δx F).coeff 0 = MvPolynomial.eval x₀ F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [evalLinePoly]
  | add F₁ F₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X F₁ k ih =>
    rw [map_mul, Polynomial.mul_coeff_zero, ih]; simp [evalLinePoly, MvPolynomial.eval_X]

private lemma coeff_one_evalLinePoly {σ : Type*} [Fintype σ] (x₀ δx : σ → ℂ)
    (F : MvPolynomial σ ℂ) : (evalLinePoly x₀ δx F).coeff 1 =
      ∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j F) * δx j := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp [evalLinePoly]
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.coeff_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul_X F₁ k ih =>
    rw [map_mul]
    have hX : evalLinePoly x₀ δx (X k) =
        Polynomial.C (x₀ k) + Polynomial.C (δx k) * Polynomial.X := by simp [evalLinePoly]
    rw [hX, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
      ih, coeff_zero_evalLinePoly]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, Pi.single_apply, apply_ite (MvPolynomial.eval x₀),
      map_one (MvPolynomial.eval x₀), map_zero (MvPolynomial.eval x₀), add_mul,
      Finset.sum_add_distrib]
    have hsum₁ : (∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j F₁) * x₀ k * δx j) =
        (∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j F₁) * δx j) * x₀ k := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum₂ : (∑ j : σ, MvPolynomial.eval x₀ F₁ * (if k = j then 1 else 0) * δx j) =
        MvPolynomial.eval x₀ F₁ * δx k := by
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
    rw [hsum₁, hsum₂]

private lemma ratJacobiMatrixAt_mulVec_eq_zero_of_coeff_one {σ τ : Type*} [Fintype σ]
    (P D : τ → MvPolynomial σ ℂ) (x₀ δx : σ → ℂ)
    (hD : ∀ i : τ, MvPolynomial.eval x₀ (D i) ≠ 0)
    (hcoeff : ∀ i : τ,
      (evalLinePoly x₀ δx (P i)).coeff 1 =
        (MvPolynomial.eval x₀ (P i) / MvPolynomial.eval x₀ (D i)) *
          (evalLinePoly x₀ δx (D i)).coeff 1) :
    (ratJacobiMatrixAt P D x₀).mulVec δx = 0 := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, ratJacobiMatrixAt_apply, Pi.zero_apply]
  have hrew : (∑ j : σ, ((MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i)) *
      MvPolynomial.eval x₀ (D i) - MvPolynomial.eval x₀ (P i) *
      MvPolynomial.eval x₀ (MvPolynomial.pderiv j (D i))) / (MvPolynomial.eval x₀ (D i)) ^ 2) *
      δx j) = ((∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i)) * δx j) *
      MvPolynomial.eval x₀ (D i) - MvPolynomial.eval x₀ (P i) *
      (∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j (D i)) * δx j)) /
      (MvPolynomial.eval x₀ (D i)) ^ 2 := by
    simp_rw [div_mul_eq_mul_div, sub_mul]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, ← coeff_one_evalLinePoly, ← coeff_one_evalLinePoly, hcoeff i]
  have hD0 : MvPolynomial.eval x₀ (D i) ≠ 0 := hD i
  field_simp [hD0]; ring

private lemma map_polyC_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- **Pointwise Jacobian rank bound on stratum `S` (Section 4, lines 346–356 & 395–406)**:
at every point `x₀ ∈ stratumOpenDomain q S`, the Jacobian of `(stratumRatNum, stratumRatDen)`
has rank at most `d ^ 2 + S.m + stratumQCommDim q S - stratumCommDim S`. -/
theorem rank_ratJacobiMatrixAt_stratum_le {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (S : JordanOrbitStratum d) {x₀ : stratumParamVar q S → ℂ} (hx₀ : x₀ ∈ stratumOpenDomain q S) :
    (ratJacobiMatrixAt (stratumRatNum hq S) (stratumRatDen q S) x₀).rank ≤
      d ^ 2 + S.m + stratumQCommDim q S - stratumCommDim S := by
  classical
  let P₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ x₀ (Sum.inl (i, j))
  let lam₀ : Fin S.m → ℂ := fun i ↦ x₀ (Sum.inr (Sum.inl i))
  let w₀ : stratumQParamType q S → ℂ := fun u ↦ x₀ (Sum.inr (Sum.inr u))
  let J₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.jordanNormalMatrix S.r (eigOfTag q S.tag lam₀) S.hsum
  let Q₀ : Matrix (Fin d) (Fin d) ℂ := stratumQMat hq S w₀
  have hdet₀ : P₀.det ≠ 0 := hx₀.1
  have hQ₀_mem : Q₀ ∈ twistedSylvesterKer q J₀ J₀ :=
    mem_twistedSylvesterKer_iff.mpr ((stratumQMat_mem_and_surj hq S hx₀.2).1 w₀)
  have hcomm_finrank : Module.finrank ℂ (twistedSylvesterKer 1 J₀ J₀) = stratumCommDim S := by
    rw [finrank_twistedSylvesterKer_jordanNormalMatrix one_ne_zero S.r
      (eigOfTag q S.tag lam₀) S.hsum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [one_mul]
    by_cases h : isCommBlockPair S a b
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ((eigOfTag_eq_iff_isCommBlockPair hq S
          hx₀.2 a b).mpr h))), ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    · rw [ite_eq_right_iff.mpr (fun he ↦ False.elim (h ((eigOfTag_eq_iff_isCommBlockPair hq S
          hx₀.2 a b).mp he))), ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))]
  have hbracket_mem :
      ∀ C ∈ twistedSylvesterKer 1 J₀ J₀, C * Q₀ - Q₀ * C ∈ twistedSylvesterKer q J₀ J₀ := by
    intro C hC
    have hC' : C * J₀ = J₀ * C := by simpa using (mem_twistedSylvesterKer_iff (q := (1 : ℂ))).mp hC
    have hQ : Q₀ * J₀ = q • (J₀ * Q₀) := (mem_twistedSylvesterKer_iff (q := q)).mp hQ₀_mem
    rw [mem_twistedSylvesterKer_iff]
    calc (C * Q₀ - Q₀ * C) * J₀
        = C * (Q₀ * J₀) - Q₀ * (C * J₀) := by simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = C * (q • (J₀ * Q₀)) - Q₀ * (J₀ * C) := by rw [hQ, hC']
      _ = q • ((C * J₀) * Q₀) - (Q₀ * J₀) * C := by simp [Matrix.mul_assoc]
      _ = q • ((J₀ * C) * Q₀) - (q • (J₀ * Q₀)) * C := by rw [hC', hQ]
      _ = q • (J₀ * (C * Q₀ - Q₀ * C)) := by simp [Matrix.mul_sub, smul_sub, Matrix.mul_assoc]
  choose vOfC hvOfC using fun C : twistedSylvesterKer 1 J₀ J₀ ↦
    (stratumQMat_mem_and_surj hq S hx₀.2).2 (C.1 * Q₀ - Q₀ * C.1)
      (mem_twistedSylvesterKer_iff.mp (hbracket_mem C.1 C.2))
  let δOfC : twistedSylvesterKer 1 J₀ J₀ → (stratumParamVar q S → ℂ) := fun C ↦
    Sum.elim (fun ij ↦ (P₀ * C.1) ij.1 ij.2) (Sum.elim (fun _ ↦ 0) (fun u ↦ -vOfC C u))
  have hδ_ker :
      ∀ C : twistedSylvesterKer 1 J₀ J₀,
        (ratJacobiMatrixAt (stratumRatNum hq S) (stratumRatDen q S) x₀).mulVec (δOfC C) = 0 := by
    intro C
    let δx := δOfC C
    let φ := evalLinePoly x₀ δx
    let P_line := φ.toRingHom.mapMatrix (stratumPMatPoly q S)
    let J_line := φ.toRingHom.mapMatrix (stratumJMatPoly q S)
    let Q_line := φ.toRingHom.mapMatrix (stratumQMatPoly hq S)
    have hP_line : P_line = P₀.map Polynomial.C *
        ((1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • C.1.map Polynomial.C) := by
      refine Matrix.ext fun i j ↦ ?_
      have hL : P_line i j =
          Polynomial.C (P₀ i j) + Polynomial.C ((P₀ * C.1) i j) * Polynomial.X := by
        simp [P_line, φ, evalLinePoly, stratumPMatPoly, δx, δOfC, P₀]
      have hR : (P₀.map Polynomial.C *
          ((1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)) +
            (Polynomial.X : Polynomial ℂ) • C.1.map Polynomial.C)) i j =
          Polynomial.C (P₀ i j) +
            ∑ k, Polynomial.C (P₀ i k) * (Polynomial.X * Polynomial.C (C.1 k j)) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
        simp [Matrix.smul_apply, smul_eq_mul]
      rw [hL, hR, Matrix.mul_apply, map_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    have hJ_line : J_line = J₀.map Polynomial.C := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [J_line, φ, evalLinePoly, RingHom.mapMatrix_apply, Matrix.map_apply,
        stratumJMatPoly, J₀, Matrix.jordanNormalMatrix_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, δx, δOfC, eigOfTag, Matrix.upperJordanBlock_apply]
      split_ifs <;> simp
      cases S.tag (finSigmaFinEquiv.symm (Fin.cast S.hsum.symm a)).fst <;>
        dsimp only <;> simp [lam₀]
    have hQ_line : Q_line = Q₀.map Polynomial.C -
        (Polynomial.X : Polynomial ℂ) • (C.1 * Q₀ - Q₀ * C.1).map Polynomial.C := by
      rw [← hvOfC C]; apply (matBlockEquiv S.r S.hsum).injective
      refine funext fun a ↦ funext fun b ↦ Matrix.ext fun i j ↦ ?_
      dsimp only [Q_line]
      rw [matBlockEquiv_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        ← matBlockEquiv_apply S.r S.hsum (stratumQMatPoly hq S),
        map_sub (matBlockEquiv S.r S.hsum), map_smul (matBlockEquiv S.r S.hsum),
        Pi.sub_apply, Pi.sub_apply, Matrix.sub_apply, Pi.smul_apply, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul,
        matBlockEquiv_apply S.r S.hsum (Q₀.map Polynomial.C),
        matBlockEquiv_apply S.r S.hsum (((stratumQMat hq S) (vOfC C)).map Polynomial.C),
        Matrix.map_apply, Matrix.map_apply, ← matBlockEquiv_apply S.r S.hsum Q₀,
        ← matBlockEquiv_apply S.r S.hsum (stratumQMat hq S (vOfC C))]
      dsimp only [stratumQMatPoly, Q₀, stratumQMat, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      split_ifs with h
      · simp only [φ, evalLinePoly, Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, δx, δOfC, Sum.elim_inr]
        have hw₀ : (fun k ↦ w₀ ⟨⟨(a, b), h⟩, k⟩) = ∑ x : stratumQParamType q S,
            w₀ x • fun k ↦ Pi.single x (1 : ℂ) ⟨⟨(a, b), h⟩, k⟩ := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hvC : (fun k ↦ vOfC C ⟨⟨(a, b), h⟩, k⟩) = ∑ x : stratumQParamType q S,
            vOfC C x • fun k ↦ Pi.single x (1 : ℂ) ⟨⟨(a, b), h⟩, k⟩ := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hw₀, hvC, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum, Matrix.sum_apply,
          Matrix.sum_apply, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hblk : ((matBlockEquiv S.r S.hsum).symm fun a b ↦
            if h' : isQCommBlockPair q S a b then
              ((twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
                fun k ↦ (Pi.single x (1 : ℂ) : stratumQParamType q S → ℂ) ⟨⟨(a, b), h'⟩, k⟩).1
            else 0) (Fin.cast S.hsum (finSigmaFinEquiv ⟨a, i⟩))
            (Fin.cast S.hsum (finSigmaFinEquiv ⟨b, j⟩)) =
            ((twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm fun k ↦
              (Pi.single x (1 : ℂ) : stratumQParamType q S → ℂ) ⟨⟨(a, b), h⟩, k⟩).1 i j := by
          have h1 := congr_fun₂ (congr_fun₂ (LinearEquiv.apply_symm_apply (matBlockEquiv S.r S.hsum)
            (fun a b ↦ if h' : isQCommBlockPair q S a b then
              ((twistedSylvesterKerUpperJordanBlockEquiv hq (S.r a) (S.r b) 0).symm
                fun k ↦ (Pi.single x (1 : ℂ) : stratumQParamType q S → ℂ) ⟨⟨(a, b), h'⟩, k⟩).1
            else 0)) a b) i j
          rw [matBlockEquiv_apply] at h1; simp [h]
        rw [hblk]
        simp only [LinearEquiv.map_smul, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
          map_mul, map_neg, Polynomial.algebraMap_eq, w₀]; ring
      · simp
    have hC_comm : C.1 * J₀ = J₀ * C.1 := by
      simpa using (mem_twistedSylvesterKer_iff (q := (1 : ℂ))).mp C.2
    have hPinv : ∀ M : Matrix (Fin d) (Fin d) ℂ, (P₀ * M * P₀⁻¹) * P₀ = P₀ * M := fun M ↦ by
      rw [Matrix.mul_assoc (P₀ * M), Matrix.nonsing_inv_mul P₀ (isUnit_iff_ne_zero.mpr hdet₀),
        Matrix.mul_one]
    have hJ_poly_id :
        P_line * J_line * P_line.adjugate = P_line.det • (P₀ * J₀ * P₀⁻¹).map Polynomial.C := by
      have h1 : P_line * J_line = (P₀ * J₀ * P₀⁻¹).map Polynomial.C * P_line := by
        rw [hP_line, hJ_line, ← Matrix.mul_assoc ((P₀ * J₀ * P₀⁻¹).map Polynomial.C),
          ← map_polyC_mul, hPinv, map_polyC_mul]
        have hC_map : C.1.map Polynomial.C * J₀.map Polynomial.C =
            J₀.map Polynomial.C * C.1.map Polynomial.C := by
          rw [← map_polyC_mul, ← map_polyC_mul, hC_comm]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hC_map]
      rw [h1, Matrix.mul_assoc, Matrix.mul_adjugate]; simp
    let B₀ := C.1 * Q₀ - Q₀ * C.1
    have hQ_poly_id :
        P_line * Q_line * P_line.adjugate - P_line.det • (P₀ * Q₀ * P₀⁻¹).map Polynomial.C =
          -((Polynomial.X : Polynomial ℂ) ^ 2 •
            ((P₀ * C.1 * B₀).map Polynomial.C * P_line.adjugate)) := by
      have hmCB : B₀.map Polynomial.C = C.1.map Polynomial.C * Q₀.map Polynomial.C -
          Q₀.map Polynomial.C * C.1.map Polynomial.C := by
        ext i j; simp [B₀, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]
      have hcore : ((1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • C.1.map Polynomial.C) *
          (Q₀.map Polynomial.C - (Polynomial.X : Polynomial ℂ) • B₀.map Polynomial.C) -
          Q₀.map Polynomial.C * ((1 : Matrix (Fin d) (Fin d) (Polynomial ℂ)) +
            (Polynomial.X : Polynomial ℂ) • C.1.map Polynomial.C) =
          -((Polynomial.X : Polynomial ℂ) ^ 2 • (C.1.map Polynomial.C * B₀.map Polynomial.C)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        refine Matrix.ext fun i j ↦ ?_
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, hmCB]; ring
      have hdiff : P_line * Q_line - (P₀ * Q₀ * P₀⁻¹).map Polynomial.C * P_line =
          -((Polynomial.X : Polynomial ℂ) ^ 2 • ((P₀ * C.1 * B₀).map Polynomial.C)) := by
        rw [hP_line, hQ_line, ← Matrix.mul_assoc ((P₀ * Q₀ * P₀⁻¹).map Polynomial.C),
          ← map_polyC_mul, hPinv, map_polyC_mul, Matrix.mul_assoc (P₀.map Polynomial.C),
          Matrix.mul_assoc (P₀.map Polynomial.C), ← Matrix.mul_sub, hcore]
        simp only [Matrix.mul_neg, Matrix.mul_smul, map_polyC_mul, Matrix.mul_assoc]
      have hmul := congrArg (· * P_line.adjugate) hdiff
      simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hmul
      simpa only [Matrix.mul_assoc] using hmul
    have heval_den : ∀ idx, MvPolynomial.eval x₀ (stratumRatDen q S idx) ≠ 0 := fun idx ↦ by
      dsimp only [stratumRatDen]; rw [← MvPolynomial.coe_aeval_eq_eval]
      change (MvPolynomial.aeval x₀).toRingHom _ ≠ 0
      rw [RingHom.map_det, aeval_stratumPMatPoly]; exact hdet₀
    refine ratJacobiMatrixAt_mulVec_eq_zero_of_coeff_one
      (stratumRatNum hq S) (stratumRatDen q S) x₀ δx heval_den fun ⟨k, i, j⟩ ↦ ?_
    have heval_eq := (eval_stratumRat_eq hq S hx₀).2
    have hD_entry : ∀ idx, φ (stratumRatDen q S idx) = P_line.det := fun _ ↦ by
      dsimp only [stratumRatDen, P_line]; change φ.toRingHom _ = _; rw [RingHom.map_det]
    have hnum_eq : ∀ M : Matrix (Fin d) (Fin d) (MvPolynomial (stratumParamVar q S) ℂ),
        φ ((stratumPMatPoly q S * M * (stratumPMatPoly q S).adjugate) i j) =
          (P_line * φ.toRingHom.mapMatrix M * P_line.adjugate) i j := fun M ↦
      congr_fun₂ (by
        change φ.toRingHom.mapMatrix
            (stratumPMatPoly q S * M * (stratumPMatPoly q S).adjugate) =
          P_line * φ.toRingHom.mapMatrix M * P_line.adjugate
        rw [ringHom_mapMatrix_mul, ringHom_mapMatrix_mul, RingHom.map_adjugate]) i j
    fin_cases k
    · have hval : MvPolynomial.eval x₀ (stratumRatNum hq S (⟨0, by decide⟩, i, j)) /
          MvPolynomial.eval x₀ (stratumRatDen q S (⟨0, by decide⟩, i, j)) =
          (P₀ * Q₀ * P₀⁻¹) i j := by
        simpa [MvPolynomial.aeval_def, P₀, Q₀, matPairEquivFun_apply_zero] using
          congr_fun heval_eq (⟨0, by decide⟩, i, j)
      rw [hval, hD_entry]; dsimp only [stratumRatNum]; rw [hnum_eq]
      have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (congr_fun₂ hQ_poly_id i j)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply,
        smul_eq_mul, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_mul_C,
        Polynomial.coeff_X_pow_mul', Nat.not_le.mpr (by decide : 1 < 2), ↓reduceIte,
        neg_zero] at hc1
      rw [mul_comm] at hc1; exact sub_eq_zero.mp hc1
    · have hval : MvPolynomial.eval x₀ (stratumRatNum hq S (⟨1, by decide⟩, i, j)) /
          MvPolynomial.eval x₀ (stratumRatDen q S (⟨1, by decide⟩, i, j)) =
          (P₀ * J₀ * P₀⁻¹) i j := by
        simpa [MvPolynomial.aeval_def, P₀, J₀, matPairEquivFun_apply_one] using
          congr_fun heval_eq (⟨1, by decide⟩, i, j)
      rw [hval, hD_entry]; dsimp only [stratumRatNum]; rw [hnum_eq]
      have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (congr_fun₂ hJ_poly_id i j)
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.coeff_mul_C] at hc1
      rw [mul_comm] at hc1; exact hc1
  let V_ker : Submodule ℂ (stratumParamVar q S → ℂ) :=
    LinearMap.ker (ratJacobiMatrixAt (stratumRatNum hq S) (stratumRatDen q S) x₀).mulVecLin
  have hfinrank_le_ker : stratumCommDim S ≤ Module.finrank ℂ V_ker := by
    rw [← hcomm_finrank]
    let projP : V_ker →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun v ↦ P₀⁻¹ * Matrix.of fun i j ↦ v.1 (Sum.inl (i, j))
        map_add' := fun _ _ ↦ Matrix.mul_add _ _ _, map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
    have hrange_le : twistedSylvesterKer 1 J₀ J₀ ≤ LinearMap.range projP := fun C hC ↦
      ⟨⟨δOfC ⟨C, hC⟩, hδ_ker ⟨C, hC⟩⟩, by
        change P₀⁻¹ * (P₀ * C) = C
        rw [← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul P₀ (isUnit_iff_ne_zero.mpr hdet₀), Matrix.one_mul]⟩
    exact (Submodule.finrank_mono hrange_le).trans (LinearMap.finrank_range_le projP)
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (ratJacobiMatrixAt (stratumRatNum hq S) (stratumRatDen q S) x₀).mulVecLin
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, card_stratumQParamType, ← sq, ← add_assoc] at hrn
  change (ratJacobiMatrixAt _ _ x₀).rank + Module.finrank ℂ V_ker =
    d ^ 2 + S.m + stratumQCommDim q S at hrn; omega

/-- **Zariski Krull dimension upper bound on the image of stratum `S`**. -/
theorem topologicalKrullDim_zariskiClosure_stratumImage_le {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (S : JordanOrbitStratum d) (hne : (stratumOpenDomain q S).Nonempty) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure ℂ
      ((fun x idx ↦ MvPolynomial.aeval x (stratumRatNum hq S idx) /
        MvPolynomial.aeval x (stratumRatDen q S idx)) '' stratumOpenDomain q S)}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ _)) ≤
      ((d ^ 2 + S.m + stratumQCommDim q S - stratumCommDim S : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_zariskiClosure_image_rat_le (isOpen_stratumOpenDomain q S) hne
    (stratumRatNum hq S) (stratumRatDen q S) (fun _ hx ↦ (eval_stratumRat_eq hq S hx).1)
    (fun _ hx ↦ rank_ratJacobiMatrixAt_stratum_le hq S hx)

end StratumRationalParam

attribute [nolint defsWithUnderscore] jordanCanonicalForms qCoveredBy qJordanSkeleton
  jordanSkeleton JordanOrbitStratum.p JordanOrbitStratum.r JordanOrbitStratum.m
  JordanOrbitStratum.tag eigOfTag stratumGenericDomain isCommBlockPair isQCommBlockPair
  stratumCommDim stratumQCommDim stratumQParamType stratumQMat stratumParamVar
  instFintypeStratumParamVar stratumRatNum stratumRatDen stratumOpenDomain

end Papers.arxiv_2610_33425
