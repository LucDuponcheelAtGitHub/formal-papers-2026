module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Marcus-Minc Transform
   Inequality", arXiv:2609.29262, https://arxiv.org/abs/2609.29262v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_29262.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Global Permanent Lower Bound via Polynomial Capacity and Column Entropy

This module formalizes Section 2 of Yair Lavi's paper *"The Marcus–Minc Transform Inequality"*,
establishing the global exponential permanent lower bound
$$\mathrm{per}\,A \ge d_n \exp\!\left(a_n \|A - J_n\|_F^2\right)$$
for every $n \ge 2$ and every $n \times n$ doubly stochastic matrix $A \in \Omega_n$.

## Main declarations

- `Papers.arxiv_2609_29262.gurvits_coeff_bound`: Gurvits's coefficient inequality
  $(m! / m^m)\,\mathrm{Cap}(p) \le [x_1 \cdots x_m] p$ for homogeneous real-stable polynomials
  of degree $m$ in $m$ variables with nonnegative coefficients.
- `Papers.arxiv_2609_29262.permanent_ge_one_col_bound`: the one-column permanent lower bound
  $d_{n-1} \prod_{i=1}^n (1 - a_{ij})^{1 - a_{ij}} \le \mathrm{per}\,A$ for $n \ge 2$ and
  $A \in \Omega_n$.
- `Papers.arxiv_2609_29262.colEntropy`: the column entropy function
  $f(x) = (1 - x)\log(1 - x)$ with `colEntropy_one : colEntropy 1 = 0`.
- `Papers.arxiv_2609_29262.colSqDev`: the column squared $\ell^2$ deviation
  $F_j = \sum_{i=1}^n (a_{ij} - 1/n)^2$ with `sum_colSqDev_eq_frobNormSq`.
- `Papers.arxiv_2609_29262.sum_cube_sub_sq_inv_ge`: cubic column moment lower bound
  $2 F_j / n + F_j^2 \le \sum_{i=1}^n a_{ij}^3 - 1/n^2$.
- `Papers.arxiv_2609_29262.sum_colEntropy_sub_ge`: convexity lower bound
  $(1/2 + 1/(3n)) F_j + F_j^2 / 6 \le \sum_{i=1}^n f(a_{ij}) - n f(1/n)$.
- `Papers.arxiv_2609_29262.permanent_ge_vdwConstant_mul_exp`,
  `Papers.arxiv_2609_29262.exp_le_permanent_div_vdwConstant`,
  `Papers.arxiv_2609_29262.log_permanent_div_vdwConstant_ge`,
  `Papers.arxiv_2609_29262.permanent_pos_of_mem_doublyStochastic`: global exponential and
  logarithmic permanent lower bounds for $A \in \Omega_n$ ($n \ge 2$).

## Source correspondence

Corresponds to `marcus-minc-transform-inequality.tex`, Section 2:
- Subsection 2.1, Proposition 2.1 and equation `(2.2)`: `gurvits_coeff_bound`.
- Subsection 2.2, equation `(2.7)`: `permanent_ge_one_col_bound`.
- Subsection 2.3, equations `(2.8)`, `(2.10)`, `(2.11)`, and `(2.12)`: `colEntropy`, `colSqDev`,
  `log_permanent_div_vdwConstant_ge`, `sum_cube_sub_sq_inv_ge`, `sum_colEntropy_sub_ge`,
  `permanent_ge_vdwConstant_mul_exp`, and `exp_le_permanent_div_vdwConstant`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2609_29262

/-! ### 1. Gurvits's Coefficient Inequality -/

private lemma coeff_evalLastZero_aux {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (s : Fin m →₀ ℕ) :
    (MvPolynomial.evalLastZero p).coeff s =
      p.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc s 0)) := by
  let target : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc s 0)
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [MvPolynomial.evalLastZero_def, map_add, ← MvPolynomial.lcoeff_apply, map_add,
      MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
    conv_rhs =>
      rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply]
    exact congrArg₂ (· + ·) hp hq
  | monomial t a =>
    rw [MvPolynomial.evalLastZero_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
    by_cases ht0 : t (Fin.last m) = 0
    · simp only [ht0, pow_zero, mul_one]
      let u : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ t j.castSucc
      have hmon : MvPolynomial.C a * ∏ j : Fin m, MvPolynomial.X j ^ t j.castSucc =
          MvPolynomial.monomial u a := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      change (if u = s then a else 0) = if t = target then a else 0
      have hiff : u = s ↔ t = target := ⟨fun h ↦ by
        ext i; cases i using Fin.lastCases with
        | last => simp [target, ht0]
        | cast j => simpa [u, target] using DFunLike.congr_fun h j, fun h ↦ by
        ext j; simpa [u, target] using DFunLike.congr_fun h j.castSucc⟩
      exact if_congr hiff rfl rfl
    · rw [zero_pow ht0, mul_zero, mul_zero, ← MvPolynomial.lcoeff_apply, map_zero,
        MvPolynomial.coeff_monomial]
      change 0 = if t = target then a else 0
      split_ifs with h
      · have := DFunLike.congr_fun h (Fin.last m)
        simp [target, ht0] at this
      · rfl

private lemma coeff_pderivLastEvalZero_aux {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (s : Fin m →₀ ℕ) :
    (MvPolynomial.pderivLastEvalZero p).coeff s =
      p.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc s 1)) := by
  rw [MvPolynomial.pderivLastEvalZero_def, coeff_evalLastZero_aux, MvPolynomial.coeff_pderiv]
  have hlast : (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑s) 0)) (Fin.last m) = 0 := by simp
  simp only [hlast, Nat.cast_zero, zero_add, mul_one]
  congr 1
  ext i
  cases i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]

private lemma isHomogeneous_pderivLastEvalZero_aux {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsHomogeneous (m + 1)) : (MvPolynomial.pderivLastEvalZero p).IsHomogeneous m := by
  intro s hs
  rw [coeff_pderivLastEvalZero_aux] at hs
  let target : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc s 1)
  have hdeg : target.degree = m + 1 := by
    by_contra hne
    exact hs (hp.coeff_eq_zero hne)
  have hsum : target.degree = s.degree + 1 := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
    simp [target]
  have hs_deg : s.degree = m := by omega
  rwa [Finsupp.degree_eq_weight_one] at hs_deg

private theorem gurvits_coeff_bound_aux :
    ∀ {m : ℕ} (p : MvPolynomial (Fin m) ℝ),
      p.IsRealStable → p.IsHomogeneous m → (∀ s, 0 ≤ p.coeff s) →
      ((m.factorial : ℝ) / (m : ℝ) ^ m) * p.polyCapacity ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
  | 0, p, _, _, _ => by
    have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 ↦ (1 : ℕ))) = 0 := by
      ext i
      exact Fin.elim0 i
    rw [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, pow_zero, div_one, one_mul, h0]
    have hpC : p = MvPolynomial.C (p.coeff 0) := by
      ext s
      rw [show s = 0 from by ext i; exact Fin.elim0 i]
      simp
    have hset :
        ((fun x : Fin 0 → ℝ ↦ MvPolynomial.eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) =
          {p.coeff 0} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hr⟩ ↦ by rw [← hr, hpC]; simp,
        fun hr ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by rw [hpC, hr]; simp⟩⟩
    rw [MvPolynomial.polyCapacity_def, hset, csInf_singleton]
  | m + 1, p, hp_rs, hp_hom, hp_nonneg => by
    have ih := gurvits_coeff_bound_aux (MvPolynomial.pderivLastEvalZero p)
      hp_rs.pderivLastEvalZero (isHomogeneous_pderivLastEvalZero_aux hp_hom)
      (fun s ↦ by rw [coeff_pderivLastEvalZero_aux]; exact hp_nonneg _)
    have hcoeff :
        (MvPolynomial.pderivLastEvalZero p).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
          p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
      rw [coeff_pderivLastEvalZero_aux]
      congr 1
      ext i
      cases i using Fin.lastCases <;> simp
    rw [hcoeff] at ih
    have htel : ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
        ((m.factorial : ℝ) / (m : ℝ) ^ m) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ', div_pow]
        field_simp [hm_pos.ne']
    rw [htel, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (MvPolynomial.polyCapacity_pderivLastEvalZero_ge hp_rs hp_hom hp_nonneg)
      (by positivity)).trans ih

/-- **Gurvits's Coefficient Inequality**: if `p : MvPolynomial (Fin m) ℝ` is real-stable,
homogeneous of degree `m`, and has nonnegative coefficients, then
`((m! : ℝ) / (m : ℝ) ^ m) * p.polyCapacity ≤ p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)`. -/
theorem gurvits_coeff_bound {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (hp_rs : p.IsRealStable) (hp_hom : p.IsHomogeneous m)
    (hp_nonneg : ∀ s, 0 ≤ p.coeff s) :
    ((m.factorial : ℝ) / (m : ℝ) ^ m) * p.polyCapacity ≤
      p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) :=
  gurvits_coeff_bound_aux p hp_rs hp_hom hp_nonneg

/-! ### 2. The One-Column Permanent Lower Bound -/

private lemma rpow_self_eq_exp_mul_log {y : ℝ} (hy : 0 ≤ y) :
    y ^ y = Real.exp (y * Real.log y) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [Real.rpow_def_of_pos hy_pos, mul_comm]

private lemma prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (z : ℝ) :
    (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, f i ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def evalLastPoly {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (Fin (m + 1)) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (Fin.snoc (fun k ↦ Polynomial.C (x k)) Polynomial.X) p

private lemma eval_evalLastPoly {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (Fin (m + 1)) ℝ) (t : ℝ) :
    (evalLastPoly x p).eval t = MvPolynomial.eval (Fin.snoc x t) p := by
  have h : ((Polynomial.aeval t).restrictScalars ℝ).comp
      (MvPolynomial.aeval (Fin.snoc (fun k ↦ Polynomial.C (x k)) Polynomial.X) :
        MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] Polynomial ℝ) =
      MvPolynomial.aeval (Fin.snoc x t) :=
    MvPolynomial.algHom_ext fun i ↦ by cases i using Fin.lastCases <;> simp
  simpa [evalLastPoly, MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun h p

private lemma eval_derivative_evalLastPoly {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (Fin (m + 1)) ℝ) (t : ℝ) :
    (evalLastPoly x p).derivative.eval t =
      MvPolynomial.eval (Fin.snoc x t) (MvPolynomial.pderiv (Fin.last m) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalLastPoly]
  | add p q hp hq =>
    rw [evalLastPoly, map_add, Polynomial.derivative_add, Polynomial.eval_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    have hmul : evalLastPoly x (p * MvPolynomial.X i) =
        evalLastPoly x p *
          Fin.snoc (α := fun _ ↦ Polynomial ℝ) (fun k ↦ Polynomial.C (x k)) Polynomial.X i := by
      simp [evalLastPoly]
    rw [hmul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_evalLastPoly, MvPolynomial.pderiv_mul, map_add, map_mul,
      map_mul]
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp [MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last j)]

private lemma eval_pderivLastEvalZero {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderivLastEvalZero p) =
      (evalLastPoly x p).derivative.eval 0 := by
  rw [MvPolynomial.pderivLastEvalZero_def, MvPolynomial.eval_evalLastZero,
    eval_derivative_evalLastPoly]

private lemma eval_zero_derivative_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) :
    (∏ i ∈ s, f i).derivative.eval 0 =
      ∑ i ∈ s, (f i).derivative.eval 0 * ∏ k ∈ s.erase i, (f k).eval 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Polynomial.eval_prod, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma coeff_ones_prod_linear {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (∏ i : Fin m, ∑ j : Fin m, MvPolynomial.C (M i j) * MvPolynomial.X j).coeff
      (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = M.permanent := by
  classical
  rw [Finset.prod_sum, MvPolynomial.coeff_sum]
  let ones : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hprod : ∀ f : Fin m → Fin m,
      (∏ i : Fin m, MvPolynomial.C (M i (f i)) * MvPolynomial.X (f i)) =
        MvPolynomial.monomial (∑ i : Fin m, Finsupp.single (f i) 1) (∏ i : Fin m, M i (f i)) := by
    intro f
    have haux : ∀ S : Finset (Fin m),
        (∏ i ∈ S, MvPolynomial.C (M i (f i)) * MvPolynomial.X (f i)) =
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (f i) 1)
            (∏ i ∈ S, M i (f i)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a S ha ih =>
        rw [prod_insert ha, sum_insert ha, prod_insert ha, ih,
          show MvPolynomial.C (M a (f a)) * MvPolynomial.X (f a) =
            MvPolynomial.monomial (Finsupp.single (f a) 1) (M a (f a)) by
            rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one],
          MvPolynomial.monomial_mul_monomial]
    exact haux univ
  have hsum_eq : ∀ f : Fin m → Fin m,
      (∑ i : Fin m, Finsupp.single (f i) 1) = ones ↔ Function.Bijective f := fun f ↦ by
    constructor
    · intro h
      have hsurj : Function.Surjective f := fun j ↦ by
        have hj : (∑ i : Fin m, (Finsupp.single (f i) (1 : ℕ)) j) = 1 := by
          have := congrArg (Finsupp.applyAddHom j) h
          rw [map_sum] at this
          simpa [ones] using this
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by omega : ∑ i : Fin m, (Finsupp.single (f i) (1 : ℕ)) j ≠ 0)
        simp only [Finsupp.single_apply] at hi
        split_ifs at hi with hfi
        · exact ⟨i, hfi⟩
        · exact False.elim (hi rfl)
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    · intro hbij
      ext j
      change (Finsupp.applyAddHom j) (∑ i : Fin m, Finsupp.single (f i) 1) = ones j
      rw [map_sum]
      obtain ⟨i₀, hi₀⟩ := hbij.2 j
      rw [sum_eq_single i₀]
      · simp [ones, hi₀]
      · intro i _ hne
        exact Finsupp.single_eq_of_ne (fun hfi ↦ hne (hbij.1 (hfi.symm.trans hi₀.symm)))
      · intro hnot
        exact False.elim (hnot (mem_univ i₀))
  have hpi : (Finset.univ : Finset (Fin m)).pi (fun _ ↦ (Finset.univ : Finset (Fin m))) =
      Finset.univ.image
        (fun (f : Fin m → Fin m) (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ f i) := by
    ext g
    simp only [Finset.mem_pi, mem_univ, forall_true_left, mem_image, true_and]
    exact ⟨fun _ ↦ ⟨fun i ↦ g i (mem_univ i), rfl⟩, fun _ _ ↦ trivial⟩
  rw [hpi, Finset.sum_image (fun _ _ _ _ h ↦ funext fun i ↦ congrFun (congrFun h i) (mem_univ i))]
  have hterm : ∀ f : Fin m → Fin m,
      (∏ i : Fin m, MvPolynomial.C (M i (f i)) * MvPolynomial.X (f i)).coeff ones =
      if Function.Bijective f then ∏ i : Fin m, M i (f i) else 0 := fun f ↦ by
    rw [hprod f, MvPolynomial.coeff_monomial]
    change (if (∑ i : Fin m, Finsupp.single (f i) 1) = ones then ∏ i : Fin m, M i (f i) else 0) =
      if Function.Bijective f then ∏ i : Fin m, M i (f i) else 0
    exact if_congr (hsum_eq f) rfl rfl
  calc ∑ f : Fin m → Fin m,
        (∏ x ∈ (univ : Finset (Fin m)).attach,
          MvPolynomial.C (M x.1 (f x.1)) * MvPolynomial.X (f x.1)).coeff ones
      = ∑ f : Fin m → Fin m,
          (∏ i : Fin m, MvPolynomial.C (M i (f i)) * MvPolynomial.X (f i)).coeff ones :=
        sum_congr rfl fun f _ ↦ by
          rw [Finset.prod_attach (univ : Finset (Fin m))
            (fun i ↦ MvPolynomial.C (M i (f i)) * MvPolynomial.X (f i))]
    _ = ∑ f : Fin m → Fin m, if Function.Bijective f then ∏ i : Fin m, M i (f i) else 0 :=
        sum_congr rfl fun f _ ↦ hterm f
    _ = ∑ f ∈ univ.filter Function.Bijective, ∏ i : Fin m, M i (f i) :=
        (Finset.sum_filter _ _).symm
    _ = M.permanent := by
        rw [← permanent_transpose, permanent]
        exact (Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ (σ : Fin m → Fin m))
          (fun σ _ ↦ mem_filter.mpr ⟨mem_univ _, Equiv.bijective σ⟩)
          (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
          (fun f hf ↦ ⟨Equiv.ofBijective f (mem_filter.mp hf).2, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm

private lemma prod_linear_pow_le_sum_mul_erase {m : ℕ}
    (c L : Fin (m + 1) → ℝ) (hc_pos : ∀ i, 0 < c i) (hc_sum : ∑ i, c i = 1)
    (hL_pos : ∀ s, 0 < L s) :
    (∏ s : Fin (m + 1), L s ^ (1 - c s)) ≤
      ∑ i : Fin (m + 1), c i * ∏ s ∈ Finset.univ.erase i, L s := by
  have ham1 : ∏ i : Fin (m + 1), (∏ s ∈ Finset.univ.erase i, L s) ^ c i ≤
      ∑ i : Fin (m + 1), c i * ∏ s ∈ Finset.univ.erase i, L s :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ c
      (fun i ↦ ∏ s ∈ Finset.univ.erase i, L s) (fun i _ ↦ (hc_pos i).le) hc_sum
      (fun i _ ↦ Finset.prod_nonneg fun s _ ↦ (hL_pos s).le)
  have hprod_i : ∀ i : Fin (m + 1),
      (∏ s ∈ Finset.univ.erase i, L s) ^ c i =
        ∏ s : Fin (m + 1), L s ^ (if s = i then (0 : ℝ) else c i) := fun i ↦ by
    rw [prod_rpow_aux (Finset.univ.erase i) L (fun s _ ↦ (hL_pos s).le)]
    have huniv : (∏ s : Fin (m + 1), L s ^ (if s = i then (0 : ℝ) else c i)) =
        L i ^ (if i = i then (0 : ℝ) else c i) *
          ∏ s ∈ Finset.univ.erase i, L s ^ (if s = i then (0 : ℝ) else c i) :=
      (Finset.mul_prod_erase Finset.univ
        (fun s ↦ L s ^ (if s = i then (0 : ℝ) else c i)) (Finset.mem_univ i)).symm
    rw [huniv]
    split_ifs with h
    · rw [Real.rpow_zero, one_mul]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      split_ifs with hs_eq
      · exact absurd hs_eq (Finset.mem_erase.mp hs).1
      · rfl
    · exact absurd rfl h
  have hlhs1 : (∏ i : Fin (m + 1), (∏ s ∈ Finset.univ.erase i, L s) ^ c i) =
      ∏ s : Fin (m + 1), L s ^ (1 - c s) := by
    simp_rw [hprod_i]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hL_pos s)]
    congr 1
    have hsum_i : (∑ i : Fin (m + 1), if s = i then (0 : ℝ) else c i) =
        (if s = s then (0 : ℝ) else c s) +
          ∑ i ∈ Finset.univ.erase s, if s = i then (0 : ℝ) else c i :=
      (Finset.add_sum_erase Finset.univ
        (fun i ↦ if s = i then (0 : ℝ) else c i) (Finset.mem_univ s)).symm
    have herase : ∑ i ∈ Finset.univ.erase s, (if s = i then (0 : ℝ) else c i) =
        ∑ i ∈ Finset.univ.erase s, c i :=
      Finset.sum_congr rfl fun i hi ↦ by
        split_ifs with h
        · exact absurd h.symm (Finset.mem_erase.mp hi).1
        · rfl
    have htot : c s + ∑ i ∈ Finset.univ.erase s, c i = 1 :=
      (Finset.add_sum_erase Finset.univ c (Finset.mem_univ s)).trans hc_sum
    rw [hsum_i]
    split_ifs with h
    · rw [zero_add, herase]
      linarith
    · exact absurd rfl h
  exact hlhs1 ▸ ham1

private lemma prod_one_sub_mul_le_prod_linear_pow {m : ℕ} (hm : 1 ≤ m)
    (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA'_mem : A' ∈ doublyStochastic ℝ (Fin (m + 1)))
    (hA'_pos : ∀ i k, 0 < A' i k)
    (x : Fin m → ℝ) (hx : ∀ k, 0 < x k) :
    (∏ s : Fin (m + 1), (1 - A' s (Fin.last m)) ^ (1 - A' s (Fin.last m))) *
        (∏ k : Fin m, x k) ≤
      ∏ s : Fin (m + 1),
        (∑ k : Fin m, A' s k.castSucc * x k) ^ (1 - A' s (Fin.last m)) := by
  let c : Fin (m + 1) → ℝ := fun i ↦ A' i (Fin.last m)
  let L : Fin (m + 1) → ℝ := fun s ↦ ∑ k : Fin m, A' s k.castSucc * x k
  have hrow_split : ∀ s : Fin (m + 1), (∑ k : Fin m, A' s k.castSucc) = 1 - c s := fun s ↦ by
    have hs := sum_row_of_mem_doublyStochastic hA'_mem s
    rw [Fin.sum_univ_castSucc] at hs
    linarith
  have h1c_pos : ∀ s : Fin (m + 1), 0 < 1 - c s := fun s ↦ by
    let k₀ : Fin m := ⟨0, hm⟩
    have hle : A' s k₀.castSucc ≤ ∑ k : Fin m, A' s k.castSucc :=
      Finset.single_le_sum (fun k _ ↦ (hA'_pos s k.castSucc).le) (Finset.mem_univ k₀)
    linarith [hA'_pos s k₀.castSucc, hrow_split s]
  have hL_pos : ∀ s : Fin (m + 1), 0 < L s := fun s ↦ by
    let k₀ : Fin m := ⟨0, hm⟩
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hA'_pos s k.castSucc).le (hx k).le)
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hA'_pos s k₀.castSucc) (hx k₀)⟩
  have hrow_am : ∀ s : Fin (m + 1),
      (1 - c s) ^ (1 - c s) * ∏ k : Fin m, x k ^ A' s k.castSucc ≤ L s ^ (1 - c s) := fun s ↦ by
    have h1c_ne : 1 - c s ≠ 0 := (h1c_pos s).ne'
    have hw_sum : ∑ k : Fin m, A' s k.castSucc / (1 - c s) = 1 := by
      rw [← Finset.sum_div, hrow_split s, div_self h1c_ne]
    have ham2 := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun k : Fin m ↦ A' s k.castSucc / (1 - c s)) x
      (fun k _ ↦ div_nonneg (hA'_pos s k.castSucc).le (h1c_pos s).le)
      hw_sum (fun k _ ↦ (hx k).le)
    have hrpow := Real.rpow_le_rpow
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hx k).le _)
      ham2 (h1c_pos s).le
    have hlhs2 : (∏ k : Fin m, x k ^ (A' s k.castSucc / (1 - c s))) ^ (1 - c s) =
        ∏ k : Fin m, x k ^ A' s k.castSucc := by
      rw [prod_rpow_aux Finset.univ _ (fun k _ ↦ Real.rpow_nonneg (hx k).le _)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_mul (hx k).le, div_mul_cancel₀ _ h1c_ne]
    have hrhs2 : (∑ k : Fin m, (A' s k.castSucc / (1 - c s)) * x k) ^ (1 - c s) =
        L s ^ (1 - c s) / (1 - c s) ^ (1 - c s) := by
      have hsum_eq : (∑ k : Fin m, (A' s k.castSucc / (1 - c s)) * x k) = L s / (1 - c s) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum_eq, Real.div_rpow (hL_pos s).le (h1c_pos s).le]
    rw [hlhs2, hrhs2, le_div_iff₀ (Real.rpow_pos_of_pos (h1c_pos s) _)] at hrpow
    rwa [mul_comm] at hrpow
  have hle := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun s _ ↦ mul_nonneg (Real.rpow_nonneg (h1c_pos s).le _)
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hx k).le _))
    (fun s _ ↦ hrow_am s)
  rw [Finset.prod_mul_distrib] at hle
  have hswap : (∏ s : Fin (m + 1), ∏ k : Fin m, x k ^ A' s k.castSucc) = ∏ k : Fin m, x k := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hx k)]
    rw [sum_col_of_mem_doublyStochastic hA'_mem k.castSucc, Real.rpow_one]
  simpa only [c, L, hswap] using hle

private lemma permanent_ge_one_col_bound_succ_pos {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (m + 1))) (hpos : ∀ i k, 0 < A i k)
    (j : Fin (m + 1)) :
    vdwConstant m * ∏ i : Fin (m + 1), (1 - A i j) ^ (1 - A i j) ≤ A.permanent := by
  let σCol : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.submatrix id σCol
  have hA'_perm : A'.permanent = A.permanent := by
    rw [← Matrix.permanent_transpose A']
    have hT : A'ᵀ = Aᵀ.submatrix σCol id := rfl
    rw [hT, Matrix.permanent_permute_cols σCol Aᵀ, Matrix.permanent_transpose]
  have hA'_mem : A' ∈ doublyStochastic ℝ (Fin (m + 1)) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i k ↦ hA.1 i (σCol k), fun i ↦ ?_, fun k ↦ ?_⟩
    · simp only [A', Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp σCol (fun k ↦ A i k)).trans
        (sum_row_of_mem_doublyStochastic hA i)
    · simp only [A', Matrix.submatrix_apply, id_eq]
      exact sum_col_of_mem_doublyStochastic hA (σCol k)
  have hA'_pos : ∀ i k, 0 < A' i k := fun i k ↦ hpos i (σCol k)
  have hA'_last : ∀ i, A' i (Fin.last m) = A i j := fun i ↦ by
    simp [A', σCol]
  let p : MvPolynomial (Fin (m + 1)) ℝ :=
    ∏ i : Fin (m + 1), ∑ k : Fin (m + 1), MvPolynomial.C (A' i k) * MvPolynomial.X k
  let q : MvPolynomial (Fin m) ℝ := MvPolynomial.pderivLastEvalZero p
  have hp_rs : p.IsRealStable := MvPolynomial.isRealStable_prod Finset.univ _ fun i _ ↦
    MvPolynomial.isRealStable_linear_of_nonneg Finset.univ fun k _ ↦ (hA'_pos i k).le
  have hq_rs : q.IsRealStable := hp_rs.pderivLastEvalZero
  have hp_hom : p.IsHomogeneous (m + 1) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin (m + 1) ↦ ∑ k : Fin (m + 1), MvPolynomial.C (A' i k) * MvPolynomial.X k)
      (fun _ ↦ 1) fun i _ ↦ MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun k _ ↦
        MvPolynomial.isHomogeneous_C_mul_X (A' i k) k
  have hq_hom : q.IsHomogeneous m := isHomogeneous_pderivLastEvalZero_aux hp_hom
  have hp_nonneg : ∀ s, 0 ≤ p.coeff s := by
    have haux : ∀ S : Finset (Fin (m + 1)), ∀ s,
        0 ≤ (∏ i ∈ S, ∑ k : Fin (m + 1), MvPolynomial.C (A' i k) * MvPolynomial.X k).coeff s :=
      fun S ↦ by
        induction S using Finset.induction_on with
        | empty => intro s; rw [prod_empty, MvPolynomial.coeff_one]; split_ifs <;> positivity
        | insert a S ha ih =>
          intro s
          rw [prod_insert ha, MvPolynomial.coeff_mul]
          refine Finset.sum_nonneg fun p_idx _ ↦ mul_nonneg ?_ (ih p_idx.2)
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_nonneg fun k _ ↦ ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          split_ifs
          · exact mul_nonneg (hA'_pos a k).le zero_le_one
          · exact mul_nonneg (hA'_pos a k).le le_rfl
    exact haux Finset.univ
  have hq_nonneg : ∀ s, 0 ≤ q.coeff s := fun s ↦ by
    rw [coeff_pderivLastEvalZero_aux]
    exact hp_nonneg _
  have hq_coeff :
      q.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = A'.permanent := by
    rw [coeff_pderivLastEvalZero_aux]
    have hones :
        Finsupp.equivFunOnFinite.symm
          (Fin.snoc (⇑(Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℕ))) 1) =
          Finsupp.equivFunOnFinite.symm fun _ : Fin (m + 1) ↦ 1 := by
      ext i
      cases i using Fin.lastCases <;> simp
    rw [hones]
    exact coeff_ones_prod_linear A'
  let c : Fin (m + 1) → ℝ := fun i ↦ A' i (Fin.last m)
  have hc_pos : ∀ i, 0 < c i := fun i ↦ hA'_pos i (Fin.last m)
  have hc_sum : ∑ i : Fin (m + 1), c i = 1 :=
    sum_col_of_mem_doublyStochastic hA'_mem (Fin.last m)
  have hx_bound : ∀ x : Fin m → ℝ, (∀ k, 0 < x k) →
      (∏ i : Fin (m + 1), (1 - A i j) ^ (1 - A i j)) ≤
        MvPolynomial.eval x q / ∏ k : Fin m, x k := fun x hx ↦ by
    let L : Fin (m + 1) → ℝ := fun s ↦ ∑ k : Fin m, A' s k.castSucc * x k
    have hL_pos : ∀ s : Fin (m + 1), 0 < L s := fun s ↦ by
      let k₀ : Fin m := ⟨0, hm⟩
      exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hA'_pos s k.castSucc).le (hx k).le)
        ⟨k₀, Finset.mem_univ k₀, mul_pos (hA'_pos s k₀.castSucc) (hx k₀)⟩
    have hq_eval : MvPolynomial.eval x q =
        ∑ i : Fin (m + 1), c i * ∏ s ∈ Finset.univ.erase i, L s := by
      rw [eval_pderivLastEvalZero]
      let f : Fin (m + 1) → Polynomial ℝ := fun i ↦
        Polynomial.C (L i) + Polynomial.C (c i) * Polynomial.X
      have hev_poly : evalLastPoly x p = ∏ i : Fin (m + 1), f i := by
        simp only [p, evalLastPoly, map_prod, map_sum, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        simp only [f, L, c, ← map_mul, ← map_sum]
      rw [hev_poly, eval_zero_derivative_prod]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hderiv : (f i).derivative.eval 0 = c i := by
        have hd : (f i).derivative = Polynomial.C (c i) := by simp [f]
        rw [hd, Polynomial.eval_C]
      have herase : (∏ s ∈ Finset.univ.erase i, (f s).eval 0) =
          ∏ s ∈ Finset.univ.erase i, L s :=
        Finset.prod_congr rfl fun s _ ↦ by simp [f]
      rw [hderiv, herase]
    have hstep1 := prod_one_sub_mul_le_prod_linear_pow hm A' hA'_mem hA'_pos x hx
    have hstep2 := prod_linear_pow_le_sum_mul_erase c L hc_pos hc_sum hL_pos
    have hcombined :
        (∏ s : Fin (m + 1), (1 - c s) ^ (1 - c s)) * (∏ k : Fin m, x k) ≤
          MvPolynomial.eval x q := by
      rw [hq_eval]
      exact hstep1.trans hstep2
    have hprod_x_pos : 0 < ∏ k : Fin m, x k := Finset.prod_pos fun k _ ↦ hx k
    rw [le_div_iff₀ hprod_x_pos]
    simpa [c, hA'_last] using hcombined
  have hcap_le : (∏ i : Fin (m + 1), (1 - A i j) ^ (1 - A i j)) ≤ q.polyCapacity := by
    rw [MvPolynomial.polyCapacity_def]
    refine le_csInf ⟨_, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx_bound x hx
  have hgur := gurvits_coeff_bound q hq_rs hq_hom hq_nonneg
  rw [hq_coeff, hA'_perm, ← vdwConstant_def] at hgur
  exact (mul_le_mul_of_nonneg_left hcap_le (vdwConstant_pos m).le).trans hgur

private lemma permanent_ge_one_col_bound_pos {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (hpos : ∀ i k, 0 < A i k) (j : Fin n) :
    vdwConstant (n - 1) * ∏ i : Fin n, (1 - A i j) ^ (1 - A i j) ≤ A.permanent := by
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hnm : m + 1 = n := by omega
  let e : Fin (m + 1) ≃ Fin n := finCongr hnm
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.submatrix e e
  have hB : B ∈ doublyStochastic ℝ (Fin (m + 1)) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i k ↦ hA.1 (e i) (e k), fun i ↦ ?_, fun k ↦ ?_⟩
    · exact (Equiv.sum_comp e (fun k ↦ A (e i) k)).trans
        (sum_row_of_mem_doublyStochastic hA (e i))
    · exact (Equiv.sum_comp e (fun i ↦ A i (e k))).trans
        (sum_col_of_mem_doublyStochastic hA (e k))
  have hB_pos : ∀ i k, 0 < B i k := fun i k ↦ hpos (e i) (e k)
  have hB_perm : B.permanent = A.permanent := by
    rw [Matrix.permanent, Matrix.permanent]
    exact Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦
      Fintype.prod_equiv e _ _ fun k ↦ by simp [B]
  have hB_prod :
      (∏ i : Fin (m + 1), (1 - B i (e.symm j)) ^ (1 - B i (e.symm j))) =
        ∏ i : Fin n, (1 - A i j) ^ (1 - A i j) :=
    Fintype.prod_equiv e _ _ fun i ↦ by simp [B]
  have hbound := permanent_ge_one_col_bound_succ_pos hm hB hB_pos (e.symm j)
  rwa [hB_perm, hB_prod] at hbound

private lemma continuous_sum_aux {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_prod_aux {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **One-Column Permanent Lower Bound**: for `n ≥ 2`, every doubly stochastic matrix
`A ∈ doublyStochastic ℝ (Fin n)`, and every column index `j : Fin n`,
`vdwConstant (n - 1) * ∏ i : Fin n, (1 - A i j) ^ (1 - A i j) ≤ A.permanent` (using `0 ^ 0 = 1`). -/
theorem permanent_ge_one_col_bound {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    vdwConstant (n - 1) * ∏ i : Fin n, (1 - A i j) ^ (1 - A i j) ≤ A.permanent := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Aδ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun δ ↦ (1 - δ) • A + δ • uniformMatrix n
  let lhs : ℝ → ℝ := fun δ ↦
    vdwConstant (n - 1) * ∏ i : Fin n, Real.exp ((1 - Aδ δ i j) * Real.log (1 - Aδ δ i j))
  let rhs : ℝ → ℝ := fun δ ↦ (Aδ δ).permanent
  have h_entry_cont : ∀ i k : Fin n, Continuous fun δ : ℝ ↦ Aδ δ i k := fun i k ↦ by
    simp only [Aδ, Matrix.add_apply, Matrix.smul_apply, uniformMatrix_apply, smul_eq_mul]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hlhs_cont : Continuous lhs := by
    refine continuous_const.mul (continuous_prod_aux Finset.univ fun i _ ↦ ?_)
    exact Real.continuous_exp.comp
      (Real.continuous_mul_log.comp (continuous_const.sub (h_entry_cont i j)))
  have hrhs_cont : Continuous rhs := by
    simp only [rhs, Matrix.permanent]
    exact continuous_sum_aux Finset.univ fun σ _ ↦
      continuous_prod_aux Finset.univ fun i _ ↦ h_entry_cont (σ i) i
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have h_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), lhs δ ≤ rhs δ := by
    filter_upwards [hIoo_mem] with δ hδ
    have hAδ : Aδ δ ∈ doublyStochastic ℝ (Fin n) :=
      convex_doublyStochastic hA (uniformMatrix_mem_doublyStochastic (by omega))
        (by linarith [hδ.2]) hδ.1.le (by ring)
    have hAδ_pos : ∀ i k, 0 < Aδ δ i k := fun i k ↦ by
      simp only [Aδ, Matrix.add_apply, Matrix.smul_apply, uniformMatrix_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hδ.2]) (hA.1 i k))
        (mul_pos hδ.1 (one_div_pos.mpr hn_pos))
    have hbound := permanent_ge_one_col_bound_pos hn hAδ hAδ_pos j
    have hprod_eq :
        (∏ i : Fin n, (1 - Aδ δ i j) ^ (1 - Aδ δ i j)) =
          ∏ i : Fin n, Real.exp ((1 - Aδ δ i j) * Real.log (1 - Aδ δ i j)) :=
      Finset.prod_congr rfl fun i _ ↦
        rpow_self_eq_exp_mul_log (sub_nonneg.mpr (le_one_of_mem_doublyStochastic hAδ))
    simpa only [lhs, rhs, hprod_eq] using hbound
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim := le_of_tendsto_of_tendsto
    (hlhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h_ev
  have hA0 : Aδ 0 = A := by
    ext i k
    simp [Aδ]
  have hprod0 :
      (∏ i : Fin n, Real.exp ((1 - A i j) * Real.log (1 - A i j))) =
        ∏ i : Fin n, (1 - A i j) ^ (1 - A i j) :=
    Finset.prod_congr rfl fun i _ ↦
      (rpow_self_eq_exp_mul_log (sub_nonneg.mpr (le_one_of_mem_doublyStochastic hA))).symm
  simpa only [lhs, rhs, hA0, hprod0] using hlim

/-! ### 3. Column Entropy and the Global Exponential Lower Bound -/

/-- Column entropy function $f(x) = (1 - x) \log(1 - x)$, with `colEntropy 1 = 0`. -/
noncomputable def colEntropy (x : ℝ) : ℝ :=
  (1 - x) * Real.log (1 - x)

/-- Definitional expansion of `colEntropy`. -/
theorem colEntropy_def (x : ℝ) : colEntropy x = (1 - x) * Real.log (1 - x) :=
  rfl

@[simp, grind =]
theorem colEntropy_one : colEntropy 1 = 0 := by
  simp [colEntropy_def]

theorem continuous_colEntropy : Continuous colEntropy := by
  have heq : colEntropy = (fun y : ℝ ↦ y * Real.log y) ∘ (fun x : ℝ ↦ 1 - x) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact Real.continuous_mul_log.comp (continuous_const.sub continuous_id)

theorem exp_colEntropy {x : ℝ} (hx : x ≤ 1) :
    Real.exp (colEntropy x) = (1 - x) ^ (1 - x) := by
  rw [colEntropy_def, ← rpow_self_eq_exp_mul_log (sub_nonneg.mpr hx)]

/-- Squared $\ell^2$ deviation $F_j = \sum_{i=1}^n (a_{ij} - 1/n)^2$ of column `j` from the
uniform column. -/
noncomputable def colSqDev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, (A i j - (1 : ℝ) / (n : ℝ)) ^ 2

/-- Definitional expansion of `colSqDev`. -/
theorem colSqDev_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSqDev A j = ∑ i : Fin n, (A i j - (1 : ℝ) / (n : ℝ)) ^ 2 :=
  rfl

theorem colSqDev_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colSqDev A j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Summing `colSqDev A j` over all columns `j` recovers `(A - uniformMatrix n).frobNormSq`. -/
theorem sum_colSqDev_eq_frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j : Fin n, colSqDev A j = (A - uniformMatrix n).frobNormSq := by
  simp_rw [colSqDev_def]
  have hfrob : (A - uniformMatrix n).frobNormSq =
      ∑ i : Fin n, ∑ j : Fin n, ((A - uniformMatrix n) i j) ^ 2 :=
    PaperLib.Matrix.frobNormSq_def _
  rw [hfrob, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sub_apply, uniformMatrix_apply]

private lemma sum_sq_col_eq {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    ∑ i : Fin n, A i j ^ 2 = 1 / (n : ℝ) + colSqDev A j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcol : ∑ i : Fin n, A i j = 1 := sum_col_of_mem_doublyStochastic hA j
  have hexp : colSqDev A j =
      (∑ i : Fin n, A i j ^ 2) - 2 * (1 / (n : ℝ)) * (∑ i : Fin n, A i j) +
        (n : ℝ) * (1 / (n : ℝ)) ^ 2 := by
    rw [colSqDev_def]
    have hterm : ∀ i : Fin n, (A i j - (1 : ℝ) / (n : ℝ)) ^ 2 =
        A i j ^ 2 - 2 * (1 / (n : ℝ)) * A i j + (1 / (n : ℝ)) ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hcol] at hexp
  have halg : 2 * (1 / (n : ℝ)) * 1 - (n : ℝ) * (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    field_simp [hn_ne]
    ring
  linarith

/-- Cubic column moment lower bound:
`2 * colSqDev A j / n + colSqDev A j ^ 2 ≤ (∑ i, A i j ^ 3) - 1 / n ^ 2`. -/
theorem sum_cube_sub_sq_inv_ge {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    (2 : ℝ) * colSqDev A j / (n : ℝ) + colSqDev A j ^ 2 ≤
      (∑ i : Fin n, A i j ^ 3) - 1 / (n : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ Real.sqrt (A i j)) (fun i ↦ Real.sqrt (A i j) * A i j)
  have h1 : (∑ i : Fin n, Real.sqrt (A i j) * (Real.sqrt (A i j) * A i j)) =
      ∑ i : Fin n, A i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hA.1 i j), sq]
  have h2 : (∑ i : Fin n, Real.sqrt (A i j) ^ 2) = 1 := by
    rw [← sum_col_of_mem_doublyStochastic hA j]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hA.1 i j)
  have h3 : (∑ i : Fin n, (Real.sqrt (A i j) * A i j) ^ 2) = ∑ i : Fin n, A i j ^ 3 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hA.1 i j)]
    ring
  rw [h1, h2, h3, one_mul, sum_sq_col_eq hn hA j] at hcs
  have hexp : (1 / (n : ℝ) + colSqDev A j) ^ 2 =
      1 / (n : ℝ) ^ 2 + (2 : ℝ) * colSqDev A j / (n : ℝ) + colSqDev A j ^ 2 := by
    ring
  linarith

private lemma convexOn_colEntropy_sub_poly :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ colEntropy x + x - x ^ 2 / 2 - x ^ 3 / 6) := by
  let f : ℝ → ℝ := fun x ↦ colEntropy x + x - x ^ 2 / 2 - x ^ 3 / 6
  let f' : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 2
  let f'' : ℝ → ℝ := fun x ↦ x ^ 2 / (1 - x)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hcont : Continuous f := by
      dsimp [f]
      exact ((continuous_colEntropy.add continuous_id).sub
        ((continuous_pow 2).div_const 2)).sub ((continuous_pow 3).div_const 6)
    exact hcont.continuousOn
  have hf' : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt f (f' x) (interior (Set.Icc (0 : ℝ) 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using hid.const_sub (1 : ℝ)
    have hlog : HasDerivAt colEntropy (-Real.log (1 - x) - 1) x := by
      have hmul := (Real.hasDerivAt_mul_log h1x).comp x hsub
      have heq : colEntropy = (fun y : ℝ ↦ y * Real.log y) ∘ (fun y : ℝ ↦ 1 - y) :=
        funext fun y ↦ rfl
      rw [heq]
      convert hmul using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const (6 : ℝ) using 1
      ring
    have hsum : HasDerivAt f (f' x) x := by
      have hcomb := ((hlog.fun_add hid).fun_sub h2).fun_sub h3
      have hval : (-Real.log (1 - x) - 1 + 1 - x - x ^ 2 / 2) = f' x := by
        dsimp [f']
        ring
      exact hval ▸ hcomb
    exact hsum.hasDerivWithinAt
  have hf'' : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt f' (f'' x) (interior (Set.Icc (0 : ℝ) 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using hid.const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
      hsub.log h1x
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
      ring
    have hsum : HasDerivAt f' (f'' x) x := by
      have hcomb := (hlog.fun_neg.fun_sub hid).fun_sub h2
      have hval : (-(-1 / (1 - x)) - 1 - x) = f'' x := by
        dsimp [f'']
        field_simp [h1x]
        ring
      exact hval ▸ hcomb
    exact hsum.hasDerivWithinAt
  have hf''_nonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ f'' x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    exact div_nonneg (sq_nonneg x) h1x.le
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hf_cont hf' hf'' hf''_nonneg

/-- Column entropy convexity lower bound:
`(1 / 2 + 1 / (3 * n)) * colSqDev A j + colSqDev A j ^ 2 / 6 ≤`
`(∑ i, colEntropy (A i j)) - n * colEntropy (1 / n)`. -/
theorem sum_colEntropy_sub_ge {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    (1 / 2 + 1 / (3 * (n : ℝ))) * colSqDev A j + colSqDev A j ^ 2 / 6 ≤
      (∑ i : Fin n, colEntropy (A i j)) - (n : ℝ) * colEntropy (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let f : ℝ → ℝ := fun x ↦ colEntropy x + x - x ^ 2 / 2 - x ^ 3 / 6
  have hconv := convexOn_colEntropy_sub_poly
  have hjensen := hconv.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ)) (p := fun i : Fin n ↦ A i j)
    (fun _ _ ↦ by positivity)
    (by simp [hn_ne])
    (fun i _ ↦ ⟨hA.1 i j, le_one_of_mem_doublyStochastic hA⟩)
  have havg : (∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) • A i j) = 1 / (n : ℝ) := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, sum_col_of_mem_doublyStochastic hA j, mul_one]
  rw [havg] at hjensen
  have hmul_n : (n : ℝ) * f (1 / (n : ℝ)) ≤ ∑ i : Fin n, f (A i j) := by
    have h1 : (n : ℝ) * (∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * f (A i j)) =
        ∑ i : Fin n, f (A i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hn_ne]
    have h2 := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    simp_rw [smul_eq_mul] at h2
    rwa [h1] at h2
  have hlhs_f : (n : ℝ) * f (1 / (n : ℝ)) =
      (n : ℝ) * colEntropy (1 / (n : ℝ)) + 1 - 1 / (2 * (n : ℝ)) - (1 / (n : ℝ) ^ 2) / 6 := by
    dsimp [f]
    field_simp [hn_ne]
  have hrhs_f : (∑ i : Fin n, f (A i j)) =
      (∑ i : Fin n, colEntropy (A i j)) + 1 - (1 / (2 * (n : ℝ)) + colSqDev A j / 2) -
        (∑ i : Fin n, A i j ^ 3) / 6 := by
    have hterm : ∀ i : Fin n, f (A i j) =
        colEntropy (A i j) + A i j - A i j ^ 2 / 2 - A i j ^ 3 / 6 := fun _ ↦ rfl
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [sum_col_of_mem_doublyStochastic hA j, sum_sq_col_eq hn hA j]
    ring
  rw [hlhs_f, hrhs_f] at hmul_n
  have hcube := sum_cube_sub_sq_inv_ge hn hA j
  have hid : (1 / 2 + 1 / (3 * (n : ℝ))) * colSqDev A j =
      colSqDev A j / 2 + (2 * colSqDev A j / (n : ℝ)) / 6 := by
    ring
  linarith

private lemma vdwConstant_mul_exp_colEntropy {n : ℕ} (hn : 2 ≤ n) :
    vdwConstant (n - 1) * Real.exp ((n : ℝ) * colEntropy (1 / (n : ℝ))) = vdwConstant n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_pos, div_lt_one hn_pos]
    linarith
  have hexp : Real.exp ((n : ℝ) * colEntropy (1 / (n : ℝ))) =
      (1 - 1 / (n : ℝ)) ^ (n - 1) := by
    rw [colEntropy_def]
    have hmul : (n : ℝ) * ((1 - 1 / (n : ℝ)) * Real.log (1 - 1 / (n : ℝ))) =
        ((n - 1 : ℕ) : ℝ) * Real.log (1 - 1 / (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn_pos.ne']
    rw [hmul, mul_comm ((n - 1 : ℕ) : ℝ), ← Real.rpow_def_of_pos hsub_pos, Real.rpow_natCast]
  rw [hexp]
  have hrec := vdwConstant_mul_one_sub_inv_pow (n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  rwa [hcast, hnat] at hrec

/-- Exponential one-column entropy bound: for `n ≥ 2`, `A ∈ doublyStochastic ℝ (Fin n)`, and `j`,
`vdwConstant n * Real.exp ((∑ i, colEntropy (A i j)) - n * colEntropy (1 / n)) ≤ A.permanent`. -/
theorem permanent_ge_vdwConstant_mul_exp_colEntropy {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    vdwConstant n *
        Real.exp ((∑ i : Fin n, colEntropy (A i j)) - (n : ℝ) * colEntropy (1 / (n : ℝ))) ≤
      A.permanent := by
  have hcol := permanent_ge_one_col_bound hn hA j
  have hprod : (∏ i : Fin n, (1 - A i j) ^ (1 - A i j)) =
      Real.exp (∑ i : Fin n, colEntropy (A i j)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      (exp_colEntropy (le_one_of_mem_doublyStochastic hA)).symm
  rw [hprod] at hcol
  have hsplit : Real.exp (∑ i : Fin n, colEntropy (A i j)) =
      Real.exp ((n : ℝ) * colEntropy (1 / (n : ℝ))) *
        Real.exp ((∑ i : Fin n, colEntropy (A i j)) - (n : ℝ) * colEntropy (1 / (n : ℝ))) := by
    rw [← Real.exp_add, add_sub_cancel]
  rw [hsplit, ← mul_assoc, vdwConstant_mul_exp_colEntropy hn] at hcol
  exact hcol

/-- Positivity of the permanent of any `n × n` doubly stochastic matrix for `n ≥ 2`. -/
theorem permanent_pos_of_mem_doublyStochastic {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    0 < A.permanent := by
  have h := permanent_ge_vdwConstant_mul_exp_colEntropy hn hA ⟨0, by omega⟩
  exact lt_of_lt_of_le (mul_pos (vdwConstant_pos n) (Real.exp_pos _)) h

/-- Logarithmic one-column entropy bound: for `n ≥ 2`, `A ∈ doublyStochastic ℝ (Fin n)`, and `j`,
`(∑ i, colEntropy (A i j)) - n * colEntropy (1 / n) ≤ Real.log (A.permanent / vdwConstant n)`. -/
theorem log_permanent_div_vdwConstant_ge {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    (∑ i : Fin n, colEntropy (A i j)) - (n : ℝ) * colEntropy (1 / (n : ℝ)) ≤
      Real.log (A.permanent / vdwConstant n) := by
  have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
  have h := permanent_ge_vdwConstant_mul_exp_colEntropy hn hA j
  rw [mul_comm, ← le_div_iff₀ hd_pos] at h
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

/-- **Global Exponential Permanent Lower Bound**: for every `n ≥ 2` and every doubly stochastic
matrix `A ∈ doublyStochastic ℝ (Fin n)`,
`vdwConstant n * Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤ A.permanent`. -/
theorem permanent_ge_vdwConstant_mul_exp {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    vdwConstant n * Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤
      A.permanent := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (A - uniformMatrix n).frobNormSq / (n : ℝ) ≤ colSqDev A j := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
      (fun j _ ↦ hlt j)
    rw [sum_colSqDev_eq_frobNormSq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hcol_ent := sum_colEntropy_sub_ge (by omega) hA j
  have hsq_nonneg : 0 ≤ colSqDev A j ^ 2 / 6 := by positivity
  have hpos_c : 0 ≤ 1 / 2 + 1 / (3 * (n : ℝ)) := by positivity
  have hcoeff_eq :
      (1 / 2 + 1 / (3 * (n : ℝ))) * ((A - uniformMatrix n).frobNormSq / (n : ℝ)) =
        lowerCoeff n * (A - uniformMatrix n).frobNormSq := by
    rw [lowerCoeff_def]
    field_simp [hn_pos.ne']
  have h_exp_le :
      lowerCoeff n * (A - uniformMatrix n).frobNormSq ≤
        (∑ i : Fin n, colEntropy (A i j)) - (n : ℝ) * colEntropy (1 / (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hj hpos_c
    rw [hcoeff_eq] at h1
    linarith
  have hexp := Real.exp_le_exp.mpr h_exp_le
  exact (mul_le_mul_of_nonneg_left hexp (vdwConstant_pos n).le).trans
    (permanent_ge_vdwConstant_mul_exp_colEntropy hn hA j)

/-- **Normalized Global Exponential Permanent Lower Bound**: for every `n ≥ 2` and every doubly
stochastic matrix `A ∈ doublyStochastic ℝ (Fin n)`,
`Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤ A.permanent / vdwConstant n`. -/
theorem exp_le_permanent_div_vdwConstant {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤
      A.permanent / vdwConstant n := by
  rw [le_div_iff₀ (vdwConstant_pos n), mul_comm]
  exact permanent_ge_vdwConstant_mul_exp hn hA

end Papers.arxiv_2609_29262
