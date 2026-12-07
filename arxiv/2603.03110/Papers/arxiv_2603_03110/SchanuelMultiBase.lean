module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne M Lawton, "Joint distribution of
   leftmost digits in positional notation and Schanuels's conjecture", arXiv:2603.03110 (v2),
   https://arxiv.org/abs/2603.03110v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2603_03110.PositionalNotation
public import Papers.arxiv_2603_03110.TorusKronecker

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions
import Papers.arxiv_2603_03110.TwoBaseJoint

/-!
# Schanuel's Conjecture and Joint Leftmost-Digit Distribution for $n$ Bases

This module formalizes Sections 3 and 4 (`\label{sec3}` and `\label{sec4}`) of Wayne M. Lawton,
*Joint distribution of leftmost digits in positional notation and Schanuels's conjecture*
(`arXiv:2603.03110v2`).

## Main declarations

- `Papers.arxiv_2603_03110.PrimeLogAlgIndepConjecture`: Conjecture 1,
  asserting that $\ln p_1, \dots, \ln p_m$ are algebraically independent over $\mathbb{Q}$ for
  distinct primes $p_1, \dots, p_m$.
- `Papers.arxiv_2603_03110.primeLogRatFuncAlgHom`,
  `Papers.arxiv_2603_03110.primeLogRatFuncAlgEquiv`,
  `Papers.arxiv_2603_03110.algebraicIndependent_log_iff_exists_ratFuncEquiv`,
  `Papers.arxiv_2603_03110.primeLogAlgIndepConjecture_iff_ratFuncEquiv`: characterization of
  Conjecture 1 via the field isomorphism
  $\psi : \mathbb{Q}(z_1, \dots, z_m) \xrightarrow{\sim} \mathbb{Q}(\ln p_1, \dots, \ln p_m)$
  sending $z_j \mapsto \ln p_j$.
- `Papers.arxiv_2603_03110.linearIndependent_log_primes`,
  `primeLogAlgIndepConjecture_of_schanuelConjecture`: Lemma 3, deducing Conjecture 1 from
  `Complex.SchanuelConjecture` and unique prime
  factorization.
- `Papers.arxiv_2603_03110.PairwiseLogRatIndep`,
  `Papers.arxiv_2603_03110.InvLogLinearIndepConjecture`,
  `Papers.arxiv_2603_03110.invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture`:
  Conjecture 2 and Proposition 1 (`\label{prop1}`, Equations `\eqref{eq7}` and
  `\eqref{eq8}`), proving that Conjecture 1 implies $\mathbb{Q}$-linear independence of
  $(\ln b_1)^{-1}, \dots, (\ln b_n)^{-1}$ whenever $\{\ln b_1, \dots, \ln b_n\}$ has no
  rationally dependent pair.
- `Papers.arxiv_2603_03110.multiLeftmostDigitHom`,
  `Papers.arxiv_2603_03110.not_surjective_multiLeftmostDigitHom_of_not_pairwiseLogRatIndep`,
  `Papers.arxiv_2603_03110.surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture`,
  `Papers.arxiv_2603_03110.surjective_multiLeftmostDigitHom_of_primeLogAlgIndepConjecture`,
  `Papers.arxiv_2603_03110.surjective_multiLeftmostDigitHom_of_schanuelConjecture`:
  Theorem 2, characterizing and conditionally establishing surjectivity of the
  joint $n$-base leftmost-digit map
  $d_B : \mathbb{R}_+ \to \{1, \dots, b_1 - 1\} \times \cdots \times \{1, \dots, b_n - 1\}$.
- `Papers.arxiv_2603_03110.pairwiseLogRatIndep_three_four_five`,
  `Papers.arxiv_2603_03110.not_surjective_multiLeftmostDigitHom_three_four_eight`: unconditional
  intended-domain witnesses for Theorem 2 (`B = (3, 4, 5)` and `B = (3, 4, 8)`).

## Source correspondence

- `integers.tex`:
  `PrimeLogAlgIndepConjecture`, `PrimeLogAlgIndepConjecturePos`,
  `primeLogAlgIndepConjecture_iff_pos`, `primeLogRatFuncAlgHom`, `primeLogRatFuncAlgEquiv`,
  `algebraicIndependent_log_iff_exists_ratFuncEquiv`,
  `primeLogAlgIndepConjecture_iff_ratFuncEquiv`.
- `integers.tex`:
  `linearIndependent_log_primes`, `primeLogAlgIndepConjecture_of_schanuelConjecture`.
- `integers.tex`: `PairwiseLogRatIndep`, `InvLogLinearIndepConjecture`,
  `invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture`.
- `integers.tex`:
  `multiLeftmostDigitHom`,
  `not_surjective_multiLeftmostDigitHom_of_not_pairwiseLogRatIndep`,
  `surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture`,
  `surjective_multiLeftmostDigitHom_of_primeLogAlgIndepConjecture`,
  `surjective_multiLeftmostDigitHom_of_schanuelConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2603_03110

open AddCircle Filter Function Set Topology

/-! ### Conjecture 1 and Field Isomorphism Characterization -/

/-- **Conjecture 1**: for any $m$ distinct primes $p_1, \dots, p_m$, the
natural logarithms $\ln p_1, \dots, \ln p_m$ are algebraically independent over $\mathbb{Q}$. -/
def PrimeLogAlgIndepConjecture : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℕ), Function.Injective p → (∀ j, Nat.Prime (p j)) →
    AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))

/-- Definitional unfolding of `PrimeLogAlgIndepConjecture`. -/
lemma primeLogAlgIndepConjecture_def :
    PrimeLogAlgIndepConjecture =
      ∀ (m : ℕ) (p : Fin m → ℕ), Function.Injective p → (∀ j, Nat.Prime (p j)) →
        AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j)) :=
  rfl

/-- Unfolding equivalence for `PrimeLogAlgIndepConjecture`. -/
@[simp, grind =]
lemma primeLogAlgIndepConjecture_iff :
    PrimeLogAlgIndepConjecture ↔
      ∀ (m : ℕ) (p : Fin m → ℕ), Function.Injective p → (∀ j, Nat.Prime (p j)) →
        AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j)) :=
  Iff.rfl

/-- Positive-arity formulation of Conjecture 1 for $m \ge 1$. -/
def PrimeLogAlgIndepConjecturePos : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin m → ℕ), Function.Injective p → (∀ j, Nat.Prime (p j)) →
    AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))

/-- `PrimeLogAlgIndepConjecture` (all $m \in \mathbb{N}$) is equivalent to its restriction to
$m \ge 1$, since an empty family is vacuously algebraically independent over $\mathbb{Q}$. -/
theorem primeLogAlgIndepConjecture_iff_pos :
    PrimeLogAlgIndepConjecture ↔ PrimeLogAlgIndepConjecturePos := by
  constructor
  · intro h m _ p hinj hp
    exact h m p hinj hp
  · intro h m p hinj hp
    rcases m with _ | m
    · exact algebraicIndependent_empty_type
    · exact h (m + 1) (by omega) p hinj hp

/-- Evaluation $\mathbb{Q}$-algebra homomorphism $\mathbb{Q}[z_1, \dots, z_m] \to
\mathbb{Q}(\ln p_1, \dots, \ln p_m)$ sending $z_j \mapsto \ln p_j$. -/
noncomputable def primeLogPolyAlgHom {m : ℕ} (p : Fin m → ℕ) :
    MvPolynomial (Fin m) ℚ →ₐ[ℚ]
      IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j)) :=
  MvPolynomial.aeval fun j ↦
    ⟨Real.log (p j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

/-- When $\ln p_1, \dots, \ln p_m$ are algebraically independent over $\mathbb{Q}$, the
polynomial evaluation map `primeLogPolyAlgHom p` is injective. -/
lemma primeLogPolyAlgHom_injective {m : ℕ} {p : Fin m → ℕ}
    (hind : AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))) :
    Function.Injective (primeLogPolyAlgHom p) := by
  let K := IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j))
  have hcomp :
      K.val.comp (primeLogPolyAlgHom p) =
        MvPolynomial.aeval (fun j : Fin m ↦ Real.log (p j)) := by
    ext x
    simp [primeLogPolyAlgHom]
  intro a₁ a₂ h
  apply hind
  have h1 := congrArg (fun f ↦ f a₁) hcomp
  have h2 := congrArg (fun f ↦ f a₂) hcomp
  dsimp only [AlgHom.comp_apply] at h1 h2
  rw [← h1, ← h2, h]

/-- The canonical field homomorphism
$\psi : \mathbb{Q}(z_1, \dots, z_m) \to \mathbb{Q}(\ln p_1, \dots, \ln p_m)$ sending
$z_j \mapsto \ln p_j$, well-defined whenever $\ln p_1, \dots, \ln p_m$ are algebraically
independent over $\mathbb{Q}$. -/
noncomputable def primeLogRatFuncAlgHom {m : ℕ} (p : Fin m → ℕ)
    (hind : AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))) :
    FractionRing (MvPolynomial (Fin m) ℚ) →+*
      IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j)) :=
  IsFractionRing.lift (primeLogPolyAlgHom_injective hind)

@[simp]
lemma primeLogRatFuncAlgHom_algebraMap_X {m : ℕ} (p : Fin m → ℕ)
    (hind : AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))) (j : Fin m) :
    primeLogRatFuncAlgHom p hind (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X j)) =
      ⟨Real.log (p j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ := by
  simp [primeLogRatFuncAlgHom, primeLogPolyAlgHom]

@[simp]
lemma primeLogRatFuncAlgHom_algebraMap_C {m : ℕ} (p : Fin m → ℕ)
    (hind : AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))) (q : ℚ) :
    primeLogRatFuncAlgHom p hind (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.C q)) =
      algebraMap ℚ _ q := by
  rw [primeLogRatFuncAlgHom, IsFractionRing.lift_algebraMap]
  exact (primeLogPolyAlgHom p).commutes q

/-- When $\ln p_1, \dots, \ln p_m$ are algebraically independent over $\mathbb{Q}$, the
homomorphism `primeLogRatFuncAlgHom` is a field isomorphism
$\mathbb{Q}(z_1, \dots, z_m) \xrightarrow{\sim} \mathbb{Q}(\ln p_1, \dots, \ln p_m)$. -/
noncomputable def primeLogRatFuncAlgEquiv {m : ℕ} (p : Fin m → ℕ)
    (hind : AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j))) :
    FractionRing (MvPolynomial (Fin m) ℚ) ≃+*
      IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j)) := by
  refine RingEquiv.ofBijective (primeLogRatFuncAlgHom p hind) ⟨RingHom.injective _, ?_⟩
  let K := IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j))
  let ψ : FractionRing (MvPolynomial (Fin m) ℚ) →+* ℝ :=
    K.val.toRingHom.comp (primeLogRatFuncAlgHom p hind)
  let L : IntermediateField ℚ ℝ :=
    { (RingHom.fieldRange ψ) with
      algebraMap_mem' := fun q ↦
        ⟨algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.C q), by simp [ψ, K]⟩ }
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact ⟨algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X j), by simp [ψ, K]⟩
  intro y
  rcases hKL y.2 with ⟨z, hz⟩
  exact ⟨z, Subtype.ext hz⟩

private lemma smul_fractionRing_mvPolynomial_rat (m : ℕ) (r : ℚ)
    (x : FractionRing (MvPolynomial (Fin m) ℚ)) :
    r • x =
      algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
        (MvPolynomial.C r) * x := by
  induction x using Localization.induction_on with
  | H data =>
    rcases data with ⟨a, s⟩
    rw [Localization.smul_mk, MvPolynomial.smul_eq_C_mul, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, one_mul]

/-- The logarithms $\ln p_1, \dots, \ln p_m$ are algebraically independent over $\mathbb{Q}$ if
and only if there exists a ring isomorphism
$\psi : \mathbb{Q}(z_1, \dots, z_m) \xrightarrow{\sim} \mathbb{Q}(\ln p_1, \dots, \ln p_m)$
satisfying $\psi(z_j) = \ln p_j$ for every $j$. -/
theorem algebraicIndependent_log_iff_exists_ratFuncEquiv {m : ℕ} (p : Fin m → ℕ) :
    AlgebraicIndependent ℚ (fun j : Fin m ↦ Real.log (p j)) ↔
      ∃ e : FractionRing (MvPolynomial (Fin m) ℚ) ≃+*
        IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j)),
        ∀ j : Fin m,
          e (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X j)) =
            ⟨Real.log (p j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ := by
  constructor
  · intro hind
    exact ⟨primeLogRatFuncAlgEquiv p hind, primeLogRatFuncAlgHom_algebraMap_X p hind⟩
  · rintro ⟨e, he⟩
    let K := IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j))
    have heval : ∀ f : MvPolynomial (Fin m) ℚ,
        (e (algebraMap (MvPolynomial (Fin m) ℚ) _ f) : ℝ) =
          MvPolynomial.aeval (fun j : Fin m ↦ Real.log (p j)) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C q =>
        let φ : ℚ →+* ℝ :=
          (K.val.toRingHom.comp e.toRingHom).comp
            ((algebraMap (MvPolynomial (Fin m) ℚ)
              (FractionRing (MvPolynomial (Fin m) ℚ))).comp MvPolynomial.C)
        have hφ : (e (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.C q)) : ℝ) = φ q :=
          rfl
        have hq : φ q = (q : ℝ) := by simp
        rw [hφ, hq, MvPolynomial.aeval_C, eq_ratCast]
      | add f g hf hg =>
        rw [map_add, map_add, IntermediateField.coe_add, hf, hg, map_add]
      | mul_X f j hf =>
        rw [map_mul, map_mul, IntermediateField.coe_mul, hf, he j, map_mul, MvPolynomial.aeval_X]
    intro f₁ f₂ h
    have h1 : (e (algebraMap (MvPolynomial (Fin m) ℚ) _ f₁) : ℝ) =
        (e (algebraMap (MvPolynomial (Fin m) ℚ) _ f₂) : ℝ) := by
      rw [heval f₁, heval f₂, h]
    exact IsFractionRing.injective (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ)) (e.injective (Subtype.ext h1))

/-- Characterization of Conjecture 1: $\ln p_1, \dots, \ln p_m$ are
algebraically independent over $\mathbb{Q}$ for all distinct primes $p_1, \dots, p_m$ if and only
if the homomorphism $\psi : \mathbb{Q}(z_1, \dots, z_m) \to \mathbb{Q}(\ln p_1, \dots, \ln p_m)$
satisfying $\psi(z_j) = \ln p_j$ is an isomorphism for all distinct primes. -/
theorem primeLogAlgIndepConjecture_iff_ratFuncEquiv :
    PrimeLogAlgIndepConjecture ↔
      ∀ (m : ℕ) (p : Fin m → ℕ), Function.Injective p → (∀ j, Nat.Prime (p j)) →
        ∃ e : FractionRing (MvPolynomial (Fin m) ℚ) ≃+*
          IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j)),
          ∀ j : Fin m,
            e (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X j)) =
              ⟨Real.log (p j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ := by
  simp only [PrimeLogAlgIndepConjecture, algebraicIndependent_log_iff_exists_ratFuncEquiv]

/-! ### Lemma 3: Schanuel's Conjecture Implies Conjecture 1 -/

/-- Unique prime factorization implies that the natural logarithms $\ln p_1, \dots, \ln p_m$ of
distinct primes are linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_log_primes {ι : Type*} [Finite ι] {p : ι → ℕ}
    (hinj : Function.Injective p) (hp : ∀ j, Nat.Prime (p j)) :
    LinearIndependent ℚ (fun j ↦ Real.log (p j)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro q hq
  obtain ⟨N, hN_pos, hN_int⟩ : ∃ N : ℕ, 0 < N ∧ ∀ j : ι, ∃ m : ℤ, (N : ℚ) * q j = m := by
    refine ⟨∏ j : ι, (q j).den, Finset.prod_pos fun j _ ↦ (q j).den_pos, fun j ↦ ?_⟩
    rcases Finset.dvd_prod_of_mem (fun i : ι ↦ (q i).den) (Finset.mem_univ j) with ⟨k, hk⟩
    refine ⟨(q j).num * (k : ℤ), ?_⟩
    have hq_eq : ((q j).den : ℚ) * q j = ((q j).num : ℚ) := Rat.den_mul_eq_num (q j)
    calc ((∏ i : ι, (q i).den : ℕ) : ℚ) * q j
        = (k : ℚ) * (((q j).den : ℚ) * q j) := by rw [hk]; push_cast; ring
      _ = (k : ℚ) * ((q j).num : ℚ) := by rw [hq_eq]
      _ = (((q j).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose m hm using hN_int
  have hm_sum : ∑ j : ι, (m j : ℝ) * Real.log (p j) = 0 := by
    have hq_real : ∑ j : ι, (q j : ℝ) * Real.log (p j) = 0 := by
      simpa [Rat.smul_def] using hq
    have hq' : (N : ℝ) * ∑ j : ι, (q j : ℝ) * Real.log (p j) = 0 := by rw [hq_real, mul_zero]
    rw [Finset.mul_sum] at hq'
    have hterm : ∀ j : ι, (N : ℝ) * ((q j : ℝ) * Real.log (p j)) = (m j : ℝ) * Real.log (p j) := by
      intro j
      have hmj : (N : ℝ) * (q j : ℝ) = (m j : ℝ) := by exact_mod_cast hm j
      calc (N : ℝ) * ((q j : ℝ) * Real.log (p j))
          = ((N : ℝ) * (q j : ℝ)) * Real.log (p j) := by ring
        _ = (m j : ℝ) * Real.log (p j) := by rw [hmj]
    simpa only [hterm] using hq'
  let a : ι → ℕ := fun j ↦ if 0 ≤ m j then (m j).natAbs else 0
  let b : ι → ℕ := fun j ↦ if m j < 0 then (m j).natAbs else 0
  have hab_diff : ∀ j : ι, (m j : ℝ) = (a j : ℝ) - (b j : ℝ) := by
    intro j
    dsimp only [a, b]
    split_ifs with h1 h2
    · omega
    · have hm_eq : ((m j).natAbs : ℤ) = m j := Int.natAbs_of_nonneg h1
      have hm_r : ((m j).natAbs : ℝ) = (m j : ℝ) := by rw [← Int.cast_natCast, hm_eq]
      simp [hm_r]
    · have hm_eq : ((m j).natAbs : ℤ) = -m j := Int.ofNat_natAbs_of_nonpos (by omega)
      have hm_r : ((m j).natAbs : ℝ) = -(m j : ℝ) := by rw [← Int.cast_natCast, hm_eq, Int.cast_neg]
      simp [hm_r]
    · omega
  have hab_sum : ∑ j : ι, (a j : ℝ) * Real.log (p j) = ∑ j : ι, (b j : ℝ) * Real.log (p j) := by
    have hsub : ∑ j : ι, ((a j : ℝ) - (b j : ℝ)) * Real.log (p j) = 0 := by
      simpa only [hab_diff] using hm_sum
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  have hexp_eq :
      Real.exp (∑ j : ι, (a j : ℝ) * Real.log (p j)) =
        Real.exp (∑ j : ι, (b j : ℝ) * Real.log (p j)) :=
    congrArg Real.exp hab_sum
  have hexp_prod : ∀ c : ι → ℕ,
      Real.exp (∑ j : ι, (c j : ℝ) * Real.log (p j)) = ((∏ j : ι, (p j) ^ (c j) : ℕ) : ℝ) := by
    intro c
    rw [Real.exp_sum, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (hp j).pos), Nat.cast_pow]
  rw [hexp_prod a, hexp_prod b] at hexp_eq
  have hnat_prod : ∏ j : ι, (p j) ^ (a j) = ∏ j : ι, (p j) ^ (b j) :=
    Nat.cast_injective hexp_eq
  intro j₀
  have hfac_eq := congrArg (fun k : ℕ ↦ k.factorization (p j₀)) hnat_prod
  have hfac_prod : ∀ c : ι → ℕ,
      (∏ j : ι, (p j) ^ (c j)).factorization (p j₀) = c j₀ := by
    intro c
    rw [Nat.factorization_prod_apply (fun j _ ↦ pow_ne_zero _ (hp j).ne_zero)]
    rw [Finset.sum_eq_single j₀]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hp j₀).factorization_self,
        mul_one]
    · intro j _ hj
      have hzero : (p j).factorization (p j₀) = 0 := by
        by_contra hne
        exact hj (hinj ((hp j).eq_of_factorization_pos hne))
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hzero, mul_zero]
    · intro hj₀
      exact (hj₀ (Finset.mem_univ j₀)).elim
  rw [hfac_prod a, hfac_prod b] at hfac_eq
  have hmj₀_zero : m j₀ = 0 := by
    have hr : (m j₀ : ℝ) = 0 := by rw [hab_diff j₀, hfac_eq, sub_self]
    exact Int.cast_eq_zero.mp hr
  have hNq : (N : ℚ) * q j₀ = 0 := by rw [hm j₀, hmj₀_zero, Int.cast_zero]
  exact (mul_eq_zero.mp hNq).resolve_left (Nat.cast_ne_zero.mpr hN_pos.ne')

/-- **Lemma 3**: Schanuel's conjecture (`Complex.SchanuelConjecture`) implies
Conjecture 1 (`PrimeLogAlgIndepConjecture`). -/
theorem primeLogAlgIndepConjecture_of_schanuelConjecture
    (hS : Complex.SchanuelConjecture) : PrimeLogAlgIndepConjecture := by
  intro m p hinj hp
  let c : Fin m → ℂ := fun j ↦ (Real.log (p j) : ℂ)
  have hc_li : LinearIndependent ℚ c :=
    (linearIndependent_log_primes hinj hp).map'
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  have hc_mem : ∀ j : Fin m, c j ∈ Complex.expAddChar.algebraicLogs := by
    intro j
    rw [Complex.algebraicLogs_expAddChar, TauCeti.mem_algebraicLogs]
    have hexp : Complex.exp (c j) = algebraMap ℚ ℂ (p j : ℚ) := by
      dsimp only [c]
      rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hp j).pos)]
      simp
    rw [hexp]
    exact isAlgebraic_algebraMap (p j : ℚ)
  have hc_alg : AlgebraicIndependent ℚ c :=
    (Complex.schanuelConjecture_iff.mp hS).algebraicIndependent_rat_of_mem_algebraicLogs
      hc_mem hc_li
  have hcomp :
      (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ (fun j : Fin m ↦ Real.log (p j)) = c :=
    rfl
  rw [← hcomp] at hc_alg
  exact hc_alg.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)

/-! ### Conjecture 2 and Proposition 1 (`\label{prop1}`, `\eqref{eq7}`) -/

/-- Pairwise $\mathbb{Q}$-linear independence of the natural logarithms $\ln b_1, \dots, \ln b_n$
of an $n$-tuple of integer bases $b_1, \dots, b_n$. -/
def PairwiseLogRatIndep {n : ℕ} (b : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → LinearIndependent ℚ ![Real.log (b i), Real.log (b j)]

/-- Definitional unfolding of `PairwiseLogRatIndep`. -/
lemma pairwiseLogRatIndep_def {n : ℕ} (b : Fin n → ℕ) :
    PairwiseLogRatIndep b =
      ∀ i j : Fin n, i ≠ j → LinearIndependent ℚ ![Real.log (b i), Real.log (b j)] :=
  rfl

/-- Unfolding equivalence for `PairwiseLogRatIndep`. -/
@[simp, grind =]
lemma pairwiseLogRatIndep_iff {n : ℕ} {b : Fin n → ℕ} :
    PairwiseLogRatIndep b ↔
      ∀ i j : Fin n, i ≠ j → LinearIndependent ℚ ![Real.log (b i), Real.log (b j)] :=
  Iff.rfl

/-- **Conjecture 2**: if $b_1, \dots, b_n \ge 3$ are integers such that no two
distinct elements of $\{\ln b_1, \dots, \ln b_n\}$ are rationally dependent, then
$(\ln b_1)^{-1}, \dots, (\ln b_n)^{-1}$ are linearly independent over $\mathbb{Q}$. -/
def InvLogLinearIndepConjecture : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, 3 ≤ b i) → PairwiseLogRatIndep b →
    LinearIndependent ℚ (fun i : Fin n ↦ (Real.log (b i))⁻¹)

/-- Definitional unfolding of `InvLogLinearIndepConjecture`. -/
lemma invLogLinearIndepConjecture_def :
    InvLogLinearIndepConjecture =
      ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, 3 ≤ b i) → PairwiseLogRatIndep b →
        LinearIndependent ℚ (fun i : Fin n ↦ (Real.log (b i))⁻¹) :=
  rfl

/-- Unfolding equivalence for `InvLogLinearIndepConjecture`. -/
@[simp, grind =]
lemma invLogLinearIndepConjecture_iff :
    InvLogLinearIndepConjecture ↔
      ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, 3 ≤ b i) → PairwiseLogRatIndep b →
        LinearIndependent ℚ (fun i : Fin n ↦ (Real.log (b i))⁻¹) :=
  Iff.rfl

private lemma totalDegree_linearForm_eq_one {m : ℕ} {c : Fin m → ℚ} (hc : ∃ j, c j ≠ 0) :
    (∑ j : Fin m, MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree = 1 := by
  let L : MvPolynomial (Fin m) ℚ := ∑ j : Fin m, MvPolynomial.C (c j) * MvPolynomial.X j
  have hle : L.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc (MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree
        ≤ (MvPolynomial.C (c j)).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin m) ℚ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = 0 + 1 := by simp
      _ = 1 := zero_add 1
  rcases hc with ⟨j₀, hj₀⟩
  have hge : 1 ≤ L.totalDegree := by
    let u : Fin m →₀ ℕ := Finsupp.single j₀ 1
    have hcoeff : L.coeff u = c j₀ := by
      dsimp only [L, u]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
      · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · intro j _ hj
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hj]
      · intro hj₀_mem
        exact (hj₀_mem (Finset.mem_univ j₀)).elim
    have hne : L.coeff u ≠ 0 := hcoeff ▸ hj₀
    have hle_deg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    change (Finsupp.single j₀ 1).sum (fun _ e ↦ e) ≤ L.totalDegree at hle_deg
    rw [Finsupp.sum_single_index rfl] at hle_deg
    exact hle_deg
  exact Nat.le_antisymm hle hge

private lemma irreducible_of_totalDegree_eq_one {m : ℕ} {L : MvPolynomial (Fin m) ℚ}
    (hdeg : L.totalDegree = 1) : Irreducible L := by
  have hL_ne : L ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, huv⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      simp [hv0] at huv
    have h0 : (L * v).totalDegree = 0 := by simp [huv]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hL_ne hv_ne, hdeg] at h0
    omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hL_ne)
    have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hL_ne)
    have hsum : f.totalDegree + g.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hf_ne hg_ne, ← hfg, hdeg]
    have hor : f.totalDegree = 0 ∨ g.totalDegree = 0 := by omega
    rcases hor with hf0 | hg0
    · left
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0]
      have hc_ne : f.coeff 0 ≠ 0 := by
        intro hc0
        apply hf_ne
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0, hc0, map_zero]
      exact (Ne.isUnit hc_ne).map MvPolynomial.C
    · right
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0]
      have hc_ne : g.coeff 0 ≠ 0 := by
        intro hc0
        apply hg_ne
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0, hc0, map_zero]
      exact (Ne.isUnit hc_ne).map MvPolynomial.C

private lemma prime_dvd_finset_prod {R ι : Type*} [CommRing R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact False.elim (hp.not_isUnit (isUnit_of_dvd_one h))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **Proposition 1 (`\label{prop1}`, `\eqref{eq7}`, `\eqref{eq8}`)**: Conjecture 1
(`PrimeLogAlgIndepConjecture`) implies Conjecture 2 (`InvLogLinearIndepConjecture`). -/
theorem invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture
    (hC1 : PrimeLogAlgIndepConjecture) : InvLogLinearIndepConjecture := by
  classical
  intro n b hb hpair
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin n ↦ (b i).primeFactors
  let m : ℕ := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let p : Fin m → ℕ := fun j ↦ (e j).1
  have hinj : Function.Injective p := fun j₁ j₂ h ↦ e.injective (Subtype.ext h)
  have hp : ∀ j : Fin m, Nat.Prime (p j) := by
    intro j
    have hjS : p j ∈ S := (e j).2
    rcases Finset.mem_biUnion.mp hjS with ⟨i, _, hpi⟩
    exact Nat.prime_of_mem_primeFactors hpi
  have hb_ne : ∀ i : Fin n, b i ≠ 0 := fun i ↦ by have := hb i; omega
  have hb_prod : ∀ i : Fin n, b i = ∏ j : Fin m, p j ^ ((b i).factorization (p j)) := by
    intro i
    have h1 : ∏ q ∈ (b i).primeFactors, q ^ ((b i).factorization q) = b i :=
      Nat.prod_factorization_pow_eq_self (hb_ne i)
    have h2 : ∏ q ∈ S, q ^ ((b i).factorization q) = b i := by
      conv_rhs => rw [← h1]
      symm
      refine Finset.prod_subset (f := fun q ↦ q ^ ((b i).factorization q))
        (Finset.subset_biUnion_of_mem (fun k : Fin n ↦ (b k).primeFactors) (Finset.mem_univ i)) ?_
      intro q _ hq_not
      have hfac0 : (b i).factorization q = 0 :=
        Finsupp.notMem_support_iff.mp hq_not
      simp [hfac0]
    conv_lhs => rw [← h2]
    symm
    exact (Fintype.prod_equiv e (fun j : Fin m ↦ p j ^ ((b i).factorization (p j)))
      (fun q : S ↦ (q.1) ^ ((b i).factorization q.1)) (fun _ ↦ rfl)).trans
      (Finset.prod_attach S fun q ↦ q ^ ((b i).factorization q))
  have hb_log : ∀ i : Fin n,
      Real.log (b i) = ∑ j : Fin m, (((b i).factorization (p j) : ℚ) : ℝ) * Real.log (p j) := by
    intro i
    conv_lhs => rw [hb_prod i]
    have hpos : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        ((p j ^ ((b i).factorization (p j)) : ℕ) : ℝ) ≠ 0 := by
      intro j _
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp j).ne_zero)
    rw [Nat.cast_prod, Real.log_prod (s := (Finset.univ : Finset (Fin m))) hpos]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.cast_pow, Real.log_pow]
  let L : Fin n → MvPolynomial (Fin m) ℚ := fun i ↦
    ∑ j : Fin m, MvPolynomial.C (((b i).factorization (p j) : ℚ)) * MvPolynomial.X j
  have hL_eval : ∀ i : Fin n,
      MvPolynomial.aeval (fun j : Fin m ↦ Real.log (p j)) (L i) = Real.log (b i) := by
    intro i
    dsimp only [L]
    rw [map_sum, hb_log i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hL_ne : ∀ i : Fin n, L i ≠ 0 := by
    intro i h0
    have hlog_eq := hL_eval i
    rw [h0, map_zero] at hlog_eq
    have hlog_pos : 0 < Real.log (b i) :=
      Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))
    linarith
  have hL_deg : ∀ i : Fin n, (L i).totalDegree = 1 := by
    intro i
    apply totalDegree_linearForm_eq_one
    by_contra hall0
    push Not at hall0
    apply hL_ne i
    dsimp only [L]
    simp [hall0]
  have hL_prime : ∀ i : Fin n, Prime (L i) := fun i ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_totalDegree_eq_one (hL_deg i))
  have hL_not_dvd : ∀ i i' : Fin n, i ≠ i' → ¬ (L i ∣ L i') := by
    intro i i' hii' ⟨u, hu⟩
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hL_ne i'
      rw [hu, hu0, mul_zero]
    have hdeg_u : u.totalDegree = 0 := by
      have h1 := congrArg MvPolynomial.totalDegree hu
      rw [hL_deg i', MvPolynomial.totalDegree_mul_of_isDomain (hL_ne i) hu_ne, hL_deg i] at h1
      omega
    let q : ℚ := u.coeff 0
    have hu_eq : u = MvPolynomial.C q := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_u
    have hev := congrArg (MvPolynomial.aeval (fun j : Fin m ↦ Real.log (p j))) hu
    rw [hL_eval i', map_mul, hL_eval i, hu_eq, MvPolynomial.aeval_C] at hev
    have hrel : q • Real.log (b i) = Real.log (b i') := by
      rw [Rat.smul_def, mul_comm]
      simpa using hev.symm
    have hbi_ne : Real.log (b i) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))).ne'
    exact (LinearIndependent.pair_iff' hbi_ne).mp (hpair i i' hii') q hrel
  let K := FractionRing (MvPolynomial (Fin m) ℚ)
  let ζ : Fin n → K := fun i ↦ (algebraMap (MvPolynomial (Fin m) ℚ) K (L i))⁻¹
  have hζ_li : LinearIndependent ℚ ζ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    let P : K := ∏ k : Fin n, algebraMap (MvPolynomial (Fin m) ℚ) K (L k)
    have hmulP : (∑ i : Fin n, q i • ζ i) * P = 0 := by rw [hq, zero_mul]
    rw [Finset.sum_mul] at hmulP
    have hterm : ∀ i : Fin n,
        (q i • ζ i) * P =
          algebraMap (MvPolynomial (Fin m) ℚ) K
            (MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k) := by
      intro i
      have hLi_neK : algebraMap (MvPolynomial (Fin m) ℚ) K (L i) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _
          (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) K)
          (mem_nonZeroDivisors_of_ne_zero (hL_ne i))
      have hP_split :
          P = algebraMap (MvPolynomial (Fin m) ℚ) K (L i) *
            algebraMap (MvPolynomial (Fin m) ℚ) K (∏ k ∈ Finset.univ.erase i, L k) := by
        dsimp only [P]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ algebraMap (MvPolynomial (Fin m) ℚ) K (L k)) (Finset.mem_univ i),
          map_prod]
      have hq_smul : q i • ζ i =
          algebraMap (MvPolynomial (Fin m) ℚ) K (MvPolynomial.C (q i)) * ζ i :=
        smul_fractionRing_mvPolynomial_rat m (q i) (ζ i)
      rw [hq_smul, hP_split, mul_assoc, ← mul_assoc (ζ i), inv_mul_cancel₀ hLi_neK, one_mul,
        ← map_mul]
    simp only [hterm, ← map_sum] at hmulP
    have hpoly_zero :
        ∑ i : Fin n, MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin m) ℚ) K (hmulP.trans (map_zero _).symm)
    intro i₀
    have hdvd_rest :
        L i₀ ∣ ∑ i ∈ Finset.univ.erase i₀,
          MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hii₀.symm, Finset.mem_univ i₀⟩)) _
    have hsplit_sum :
        MvPolynomial.C (q i₀) * ∏ k ∈ Finset.univ.erase i₀, L k +
          ∑ i ∈ Finset.univ.erase i₀,
            MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k = 0 := by
      rwa [← Finset.add_sum_erase Finset.univ
        (fun i ↦ MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k)
        (Finset.mem_univ i₀)] at hpoly_zero
    have hdvd_i₀ : L i₀ ∣ MvPolynomial.C (q i₀) * ∏ k ∈ Finset.univ.erase i₀, L k := by
      have heq : MvPolynomial.C (q i₀) * ∏ k ∈ Finset.univ.erase i₀, L k =
          -(∑ i ∈ Finset.univ.erase i₀,
            MvPolynomial.C (q i) * ∏ k ∈ Finset.univ.erase i, L k) :=
        eq_neg_of_add_eq_zero_left hsplit_sum
      rw [heq]
      exact dvd_neg.mpr hdvd_rest
    rcases (hL_prime i₀).dvd_or_dvd hdvd_i₀ with hdvd_C | hdvd_prod
    · by_contra hqi₀
      have hu_C : IsUnit (MvPolynomial.C (q i₀) : MvPolynomial (Fin m) ℚ) :=
        (Ne.isUnit hqi₀).map MvPolynomial.C
      have hu_Li₀ : IsUnit (L i₀) := isUnit_of_dvd_unit hdvd_C hu_C
      exact (hL_prime i₀).not_isUnit hu_Li₀
    · rcases prime_dvd_finset_prod (hL_prime i₀) _ _ hdvd_prod with ⟨k, hk, hdvd_k⟩
      exact False.elim (hL_not_dvd i₀ k (Ne.symm (Finset.mem_erase.mp hk).left) hdvd_k)
  let ψ := primeLogRatFuncAlgHom p (hC1 m p hinj hp)
  let F := IntermediateField.adjoin ℚ (Set.range fun j : Fin m ↦ Real.log (p j))
  let ψLin : K →ₗ[ℚ] ℝ :=
    { toFun := fun z ↦ (ψ z : ℝ)
      map_add' := fun z₁ z₂ ↦ by simp
      map_smul' := fun q z ↦ by
        simp only [RingHom.id_apply]
        change ((ψ (q • (z : FractionRing (MvPolynomial (Fin m) ℚ))) : F) : ℝ) =
          (q : ℝ) * ((ψ z : F) : ℝ)
        rw [smul_fractionRing_mvPolynomial_rat m q z, map_mul,
          primeLogRatFuncAlgHom_algebraMap_C p (hC1 m p hinj hp) q]
        rfl }
  have hψLin_inj : Function.Injective ψLin := fun z₁ z₂ h ↦
    RingHom.injective ψ (Subtype.ext h)
  have hcomp :
      F.val.comp (primeLogPolyAlgHom p) =
        MvPolynomial.aeval (fun j : Fin m ↦ Real.log (p j)) := by
    ext x
    simp [primeLogPolyAlgHom]
  have hψLin_ζ : ∀ i : Fin n, ψLin (ζ i) = (Real.log (b i))⁻¹ := by
    intro i
    change ((ψ ((algebraMap (MvPolynomial (Fin m) ℚ) K (L i))⁻¹) : F) : ℝ) = (Real.log (b i))⁻¹
    rw [map_inv₀]
    refine congrArg Inv.inv ?_
    have hlift_L :
        ψ (algebraMap (MvPolynomial (Fin m) ℚ) K (L i)) = primeLogPolyAlgHom p (L i) :=
      IsFractionRing.lift_algebraMap (primeLogPolyAlgHom_injective (hC1 m p hinj hp)) (L i)
    rw [hlift_L]
    exact (congrArg (fun f ↦ f (L i)) hcomp).trans (hL_eval i)
  have hcomp_ζ : ψLin ∘ ζ = fun i : Fin n ↦ (Real.log (b i))⁻¹ := funext hψLin_ζ
  rw [← hcomp_ζ]
  exact hζ_li.map' ψLin (LinearMap.ker_eq_bot.mpr hψLin_inj)

/-! ### Joint Distribution for $n$ Bases -/

/-- The joint $n$-base leftmost-digit map
$d_B : \mathbb{R}_+ \to \{1, \dots, b_1 - 1\} \times \cdots \times \{1, \dots, b_n - 1\}$
sending $x > 0$ to $(d_{b_1}(x), \dots, d_{b_n}(x))$. -/
noncomputable def multiLeftmostDigitHom {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i)
    (x : Set.Ioi (0 : ℝ)) : ∀ i : Fin n, Finset.Icc 1 (b i - 1) :=
  fun i ↦ leftmostDigitHom (b i) (hb i) x

/-- Definitional unfolding of `multiLeftmostDigitHom`. -/
lemma multiLeftmostDigitHom_def {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i)
    (x : Set.Ioi (0 : ℝ)) :
    multiLeftmostDigitHom b hb x = fun i ↦ leftmostDigitHom (b i) (hb i) x :=
  rfl

/-- Coordinatewise evaluation of `multiLeftmostDigitHom`. -/
@[simp, grind =]
lemma multiLeftmostDigitHom_apply {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i)
    (x : Set.Ioi (0 : ℝ)) (i : Fin n) :
    multiLeftmostDigitHom b hb x i = leftmostDigitHom (b i) (hb i) x :=
  rfl

/-- **Theorem 2 (`\label{thm2}`, necessity)**: if some pair of distinct entries in
$\{\ln b_1, \dots, \ln b_n\}$ is rationally dependent, then $d_B$ is not surjective. -/
theorem not_surjective_multiLeftmostDigitHom_of_not_pairwiseLogRatIndep {n : ℕ}
    (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i) (hnot : ¬ PairwiseLogRatIndep b) :
    ¬ Function.Surjective (multiLeftmostDigitHom b hb) := by
  classical
  rw [pairwiseLogRatIndep_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨i₁, i₂, hi₁₂, hdep⟩
  intro hsurj
  by_cases hb_eq : b i₁ = b i₂
  · let y : ∀ i : Fin n, Finset.Icc 1 (b i - 1) := fun i ↦
      if i = i₁ then ⟨1, Finset.mem_Icc.mpr ⟨by omega, by have := hb i; omega⟩⟩
      else ⟨2, Finset.mem_Icc.mpr ⟨by omega, by have := hb i; omega⟩⟩
    rcases hsurj y with ⟨x, hx⟩
    have h1 : leftmostDigit (b i₁) x.1 = 1 := by
      have := congrArg Subtype.val (congrFun hx i₁)
      simpa [y] using this
    have h2 : leftmostDigit (b i₂) x.1 = 2 := by
      have := congrArg Subtype.val (congrFun hx i₂)
      simpa [y, hi₁₂.symm] using this
    rw [hb_eq, h2] at h1
    omega
  · have hns := not_surjective_jointLeftmostDigitHom2_of_not_linearIndependent_log
      (hb i₁) (hb i₂) hb_eq hdep
    rw [Function.Surjective] at hns
    push Not at hns
    rcases hns with ⟨⟨j₁, j₂⟩, hj⟩
    let y : ∀ i : Fin n, Finset.Icc 1 (b i - 1) := fun i ↦
      if hi₁ : i = i₁ then ⟨j₁.1, by rw [hi₁]; exact j₁.2⟩
      else if hi₂ : i = i₂ then ⟨j₂.1, by rw [hi₂]; exact j₂.2⟩
      else ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := hb i; omega⟩⟩
    rcases hsurj y with ⟨x, hx⟩
    have hx₁ : leftmostDigitHom (b i₁) (hb i₁) x = j₁ := Subtype.ext <| by
      have h := congrArg Subtype.val (congrFun hx i₁)
      simpa [y] using h
    have hx₂ : leftmostDigitHom (b i₂) (hb i₂) x = j₂ := Subtype.ext <| by
      have h := congrArg Subtype.val (congrFun hx i₂)
      simpa [y, hi₁₂.symm] using h
    exact hj x (Prod.ext hx₁ hx₂)

/-- **Theorem 2 (`\label{thm2}`, conditional sufficiency under Conjecture 2)**: if
$b_1, \dots, b_n \ge 3$ satisfy `PairwiseLogRatIndep b` and Conjecture 2
(`InvLogLinearIndepConjecture`) holds, then $d_B$ is surjective. -/
theorem surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture {n : ℕ}
    (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i) (hpair : PairwiseLogRatIndep b)
    (hC2 : InvLogLinearIndepConjecture) :
    Function.Surjective (multiLeftmostDigitHom b hb) := by
  let ω : Fin n → ℝ := fun i ↦ (Real.log (b i))⁻¹
  have hω : LinearIndependent ℚ ω := hC2 n b hb hpair
  have hdense := denseRange_torusLineHom_comp_log hω
  intro y
  let I : Fin n → Set ℝ := fun i ↦
    Set.Ioo (Real.logb (b i) (y i).1) (Real.logb (b i) ((y i).1 + 1))
  have hI_nonempty : ∀ i : Fin n, (I i).Nonempty := by
    intro i
    rw [Set.nonempty_Ioo]
    have hbi1 : (1 : ℝ) < (b i : ℝ) := by exact_mod_cast (show 1 < b i by have := hb i; omega)
    have hy_pos : (0 : ℝ) < ((y i).1 : ℝ) := by
      exact_mod_cast (show 0 < (y i).1 by have := (Finset.mem_Icc.mp (y i).2).1; omega)
    exact Real.logb_lt_logb hbi1 hy_pos (by linarith)
  let U_coord : Fin n → Set UnitAddCircle := fun i ↦ ((↑) : ℝ → UnitAddCircle) '' I i
  have hU_open : ∀ i : Fin n, IsOpen (U_coord i) := fun i ↦
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hU_nonempty : ∀ i : Fin n, (U_coord i).Nonempty := fun i ↦
    (hI_nonempty i).image _
  let U : Set (UnitAddTorus (Fin n)) := Set.univ.pi U_coord
  have hU_pi_open : IsOpen U := isOpen_pi_iff'.mpr fun f hf ↦
    ⟨U_coord, fun i ↦ ⟨hU_open i, hf i (Set.mem_univ i)⟩, Subset.rfl⟩
  have hU_pi_nonempty : U.Nonempty := Set.univ_pi_nonempty_iff.mpr hU_nonempty
  rcases hdense.exists_mem_open hU_pi_open hU_pi_nonempty with ⟨x, hxU⟩
  refine ⟨x, funext fun i ↦ ?_⟩
  rw [Subtype.ext_iff, multiLeftmostDigitHom_apply, val_leftmostDigitHom]
  have hxi : ((Real.log x.1 * ω i : ℝ) : UnitAddCircle) ∈ U_coord i := hxU i (Set.mem_univ i)
  have hlogb_eq : Real.logb (b i) x.1 = Real.log x.1 * ω i :=
    div_eq_mul_inv (Real.log x.1) (Real.log (b i))
  rw [leftmostDigit_eq_iff_unitAddCircle (by have := hb i; omega) x.2 (y i).2, hlogb_eq]
  rcases hxi with ⟨t, htI, hteq⟩
  exact ⟨t, Set.Ioo_subset_Ico_self htI, hteq⟩

/-- **Theorem 2 (`\label{thm2}`, conditional sufficiency under Conjecture 1)**: if
$b_1, \dots, b_n \ge 3$ satisfy `PairwiseLogRatIndep b` and Conjecture 1
(`PrimeLogAlgIndepConjecture`) holds, then $d_B$ is surjective. -/
theorem surjective_multiLeftmostDigitHom_of_primeLogAlgIndepConjecture {n : ℕ}
    (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i) (hpair : PairwiseLogRatIndep b)
    (hC1 : PrimeLogAlgIndepConjecture) :
    Function.Surjective (multiLeftmostDigitHom b hb) :=
  surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture b hb hpair
    (invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture hC1)

/-- **Theorem 2 (`\label{thm2}`, conditional sufficiency under Schanuel's conjecture)**: if
$b_1, \dots, b_n \ge 3$ satisfy `PairwiseLogRatIndep b` and `Complex.SchanuelConjecture` holds,
then $d_B$ is surjective. -/
theorem surjective_multiLeftmostDigitHom_of_schanuelConjecture {n : ℕ}
    (b : Fin n → ℕ) (hb : ∀ i, 3 ≤ b i) (hpair : PairwiseLogRatIndep b)
    (hS : Complex.SchanuelConjecture) :
    Function.Surjective (multiLeftmostDigitHom b hb) :=
  surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture b hb hpair
    (invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture
      (primeLogAlgIndepConjecture_of_schanuelConjecture hS))

/-- Intended-domain sanity check: the triple of distinct bases $B = (3, 4, 5)$ satisfies
`Function.Injective`, $b_i \ge 3$, and `PairwiseLogRatIndep ![3, 4, 5]` unconditionally. -/
theorem pairwiseLogRatIndep_three_four_five :
    Function.Injective (![3, 4, 5] : Fin 3 → ℕ) ∧
      (∀ i : Fin 3, 3 ≤ (![3, 4, 5] : Fin 3 → ℕ) i) ∧
      PairwiseLogRatIndep (![3, 4, 5] : Fin 3 → ℕ) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> rfl,
    fun i ↦ by fin_cases i <;> decide, ?_⟩
  have hpow_ne : ∀ (a c : ℕ), (a = 3 ∨ a = 4 ∨ a = 5) → (c = 3 ∨ c = 4 ∨ c = 5) → a ≠ c →
      ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v → a ^ u ≠ c ^ v := by
    intro a c ha hc hac u v hu hv heq
    have hpar : ∀ k : ℕ, 1 ≤ k → Even (4 ^ k) := fun k hk ↦
      (by decide : Even 4).pow_of_ne_zero (by omega)
    have hodd3 : ∀ k : ℕ, Odd (3 ^ k) := fun k ↦ (by decide : Odd 3).pow
    have hodd5 : ∀ k : ℕ, Odd (5 ^ k) := fun k ↦ (by decide : Odd 5).pow
    have hdvd3 : ∀ k : ℕ, 1 ≤ k → 3 ∣ 3 ^ k := fun k hk ↦ dvd_pow_self 3 (by omega)
    have hndvd3_5 : ∀ k : ℕ, ¬ (3 ∣ 5 ^ k) := fun k h ↦ by
      have hp : Nat.Prime 3 := by decide
      have : 3 ∣ 5 := hp.dvd_of_dvd_pow h
      omega
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact hac rfl
    · exact (Nat.not_even_iff_odd.mpr (hodd3 u)) (heq ▸ hpar v hv)
    · exact hndvd3_5 v (heq ▸ hdvd3 u hu)
    · exact (Nat.not_even_iff_odd.mpr (hodd3 v)) (heq.symm ▸ hpar u hu)
    · exact hac rfl
    · exact (Nat.not_even_iff_odd.mpr (hodd5 v)) (heq.symm ▸ hpar u hu)
    · exact hndvd3_5 u (heq.symm ▸ hdvd3 v hv)
    · exact (Nat.not_even_iff_odd.mpr (hodd5 u)) (heq ▸ hpar v hv)
    · exact hac rfl
  have hpair_aux : ∀ (a c : ℕ), (a = 3 ∨ a = 4 ∨ a = 5) → (c = 3 ∨ c = 4 ∨ c = 5) → a ≠ c →
      LinearIndependent ℚ ![Real.log a, Real.log c] := by
    intro a c ha hc hac
    have ha3 : 3 ≤ a := by omega
    have hc3 : 3 ≤ c := by omega
    have ha_pos : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
    have hc_pos : 0 < Real.log c := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
    rw [LinearIndependent.pair_iff' ha_pos.ne']
    intro q hq
    have hq_pos : 0 < q := by
      by_contra hq_le
      push Not at hq_le
      have hq_r : (q : ℝ) ≤ 0 := by exact_mod_cast hq_le
      rw [Rat.smul_def] at hq
      linarith [mul_nonpos_of_nonpos_of_nonneg hq_r ha_pos.le]
    let u : ℕ := q.num.natAbs
    let v : ℕ := q.den
    have hv_pos : 0 < v := q.den_pos
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hu_eq : (u : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    have hu_pos : 0 < u := by exact_mod_cast (hu_eq.symm ▸ hnum_pos)
    have hq_mul : (v : ℚ) * q = (u : ℚ) := by
      have h1 : (v : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
      rw [← hu_eq] at h1
      exact h1
    have hlog_eq : (v : ℝ) * Real.log c = (u : ℝ) * Real.log a := by
      have h1 : (v : ℝ) * ((q : ℝ) * Real.log a) = (v : ℝ) * Real.log c := by
        rw [← Rat.smul_def, hq]
      have h2 : (v : ℝ) * (q : ℝ) = (u : ℝ) := by exact_mod_cast hq_mul
      calc (v : ℝ) * Real.log c
          = (v : ℝ) * ((q : ℝ) * Real.log a) := h1.symm
        _ = ((v : ℝ) * (q : ℝ)) * Real.log a := by ring
        _ = (u : ℝ) * Real.log a := by rw [h2]
    have heq_pow : a ^ u = c ^ v := by
      have hexp := congrArg Real.exp hlog_eq
      rw [Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by exact_mod_cast (show 0 < c by omega)),
        Real.exp_log (by exact_mod_cast (show 0 < a by omega))] at hexp
      exact Nat.cast_injective (by norm_cast at hexp; exact hexp.symm)
    exact hpow_ne a c ha hc hac u v hu_pos hv_pos heq_pow
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hpair_aux 3 4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide)
  · exact hpair_aux 3 5 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide)
  · exact hpair_aux 4 3 (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide)
  · exact False.elim (hij rfl)
  · exact hpair_aux 4 5 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
  · exact hpair_aux 5 3 (Or.inr (Or.inr rfl)) (Or.inl rfl) (by decide)
  · exact hpair_aux 5 4 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by decide)
  · exact False.elim (hij rfl)

/-- Unconditional $n = 3$ intended-domain witness for the necessity clause of Theorem 2: $B =
(3, 4, 8)$ has distinct bases $\ge 3$, fails `PairwiseLogRatIndep`, and
its joint leftmost-digit map $d_{(3,4,8)}$ is not surjective. -/
theorem not_surjective_multiLeftmostDigitHom_three_four_eight :
    Function.Injective (![3, 4, 8] : Fin 3 → ℕ) ∧
      (∀ i : Fin 3, 3 ≤ (![3, 4, 8] : Fin 3 → ℕ) i) ∧
      ¬ PairwiseLogRatIndep (![3, 4, 8] : Fin 3 → ℕ) ∧
      ¬ Function.Surjective
          (multiLeftmostDigitHom (![3, 4, 8] : Fin 3 → ℕ) (fun i ↦ by fin_cases i <;> decide)) := by
  have hinj : Function.Injective (![3, 4, 8] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  have hb : ∀ i : Fin 3, 3 ≤ (![3, 4, 8] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hnot : ¬ PairwiseLogRatIndep (![3, 4, 8] : Fin 3 → ℕ) := by
    intro hpair
    have hli := hpair 1 2 (by decide)
    have h4_ne : Real.log ((![3, 4, 8] : Fin 3 → ℕ) 1) ≠ 0 :=
      (Real.log_pos (by norm_num)).ne'
    have hrel : ((3 / 2 : ℚ) • Real.log ((![3, 4, 8] : Fin 3 → ℕ) 1)) =
        Real.log ((![3, 4, 8] : Fin 3 → ℕ) 2) := by
      rw [Rat.smul_def]
      have h4 : Real.log ((![3, 4, 8] : Fin 3 → ℕ) 1) = 2 * Real.log 2 := by
        simp [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h8 : Real.log ((![3, 4, 8] : Fin 3 → ℕ) 2) = 3 * Real.log 2 := by
        simp [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      rw [h4, h8]
      push_cast
      ring
    exact (LinearIndependent.pair_iff' h4_ne).mp hli (3 / 2) hrel
  exact ⟨hinj, hb, hnot, not_surjective_multiLeftmostDigitHom_of_not_pairwiseLogRatIndep _ hb hnot⟩

end Papers.arxiv_2603_03110
