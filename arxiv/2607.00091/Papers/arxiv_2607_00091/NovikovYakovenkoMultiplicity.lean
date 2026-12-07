module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import PaperLib.Analysis.ODE.NovikovYakovenko
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Multiplicity-Counted Novikov–Yakovenko Hyperplane Intersection Bound

This module upgrades the distinct-root Novikov–Yakovenko bound
(`ODE.novikovYakovenko_hyperplane_intersections` and
`ODE.novikovYakovenko_compact_uniform_intersections` in `PaperLib.Analysis.ODE.NovikovYakovenko`)
to count intersections **with multiplicity**, matching Proposition `prop:novikov_yakovenko` of
`main_34_.tex` (lines 567–579) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_00091.intersectionMultiplicity`: order of vanishing of
  $t \mapsto a \cdot \Gamma(t) + b$ within $[t_0, t_1]$ at $t$.
- `Papers.arxiv_2607_00091.novikovYakovenko_hyperplane_intersections_multiplicity`:
  Proposition `prop:novikov_yakovenko` counting intersections with multiplicity:
  $\sum_{t \in Z} \mu(t) \le (2 + r)^B$ for an exponent $B = B(n, d)$ depending only on $n, d$.
- `Papers.arxiv_2607_00091.novikovYakovenko_compact_uniform_intersections_multiplicity`:
  uniform multiplicity-counted intersection bound on a compact invariant set $K$.

## Source correspondence

Corresponds to `main_34_.tex`, Proposition 11 (lines 567–579).

## Formalization Notes

- `ODE.novikovYakovenko_hyperplane_intersections` in `PaperLib` bounds the cardinality `Z.ncard`
  of distinct intersection times; this module combines that bound with a Hilbert-basis-theorem
  uniform upper bound $N_1(n, d)$ on the local vanishing order of $a \cdot \Gamma(t) + b$ to
  bound the total intersection count with multiplicity.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2607_00091

/-- Order of vanishing (intersection multiplicity) of the affine functional $t \mapsto a \cdot
\Gamma(t) + b$ within $[t_0, t_1]$ at $t$, defined as the least $k \in \mathbb{N}$ such that
the $k$-th within-interval derivative is nonzero. -/
@[expose] def intersectionMultiplicity {n : ℕ}
    (Γ : ℝ → Fin n → ℝ) (a : Fin n → ℝ) (b t₀ t₁ t : ℝ) : ℕ :=
  sInf {k : ℕ |
    iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Set.Icc t₀ t₁) t ≠ 0}

lemma intersectionMultiplicity_def {n : ℕ}
    (Γ : ℝ → Fin n → ℝ) (a : Fin n → ℝ) (b t₀ t₁ t : ℝ) :
    intersectionMultiplicity Γ a b t₀ t₁ t =
      sInf {k : ℕ |
        iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Set.Icc t₀ t₁) t ≠ 0} :=
  rfl

private abbrev MonomialIdx (n d : ℕ) : Type :=
  {f : Fin n → Fin (d + 1) // ∑ i : Fin n, (f i).val ≤ d}

private abbrev UniversalVar (n d : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ Unit ⊕ (Fin n × MonomialIdx n d))

private abbrev xVar {n d : ℕ} (i : Fin n) : UniversalVar n d := Sum.inl i
private abbrev aVar {n d : ℕ} (i : Fin n) : UniversalVar n d := Sum.inr (Sum.inl i)
private abbrev bVar {n d : ℕ} : UniversalVar n d := Sum.inr (Sum.inr (Sum.inl ()))
private abbrev cVar {n d : ℕ} (i : Fin n) (m : MonomialIdx n d) : UniversalVar n d :=
  Sum.inr (Sum.inr (Sum.inr (i, m)))

private def monomialIdxToFinsupp {n d : ℕ} (m : MonomialIdx n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (m.1 j).val

private lemma monomialIdxToFinsupp_injective (n d : ℕ) :
    Function.Injective (@monomialIdxToFinsupp n d) := by
  intro m₁ m₂ h
  ext j
  exact congr_fun (congr_arg DFunLike.coe h) j

private def polyGen (n d : ℕ) (i : Fin n) : MvPolynomial (UniversalVar n d) ℝ :=
  ∑ m : MonomialIdx n d,
    MvPolynomial.X (cVar i m) * ∏ j : Fin n, MvPolynomial.X (xVar j) ^ (m.1 j).val

private def lieDeriv (n d : ℕ) (q : MvPolynomial (UniversalVar n d) ℝ) :
    MvPolynomial (UniversalVar n d) ℝ :=
  ∑ i : Fin n, polyGen n d i * MvPolynomial.pderiv (xVar i) q

private def iterLie (n d : ℕ) : ℕ → MvPolynomial (UniversalVar n d) ℝ
  | 0 => (∑ i : Fin n, MvPolynomial.X (aVar i) * MvPolynomial.X (xVar i)) + MvPolynomial.X bVar
  | k + 1 => lieDeriv n d (iterLie n d k)

private lemma exists_lieDeriv_ideal_coeffs (n d : ℕ) :
    ∃ (N₁ : ℕ) (h : Fin N₁ → MvPolynomial (UniversalVar n d) ℝ),
      0 < N₁ ∧
      iterLie n d N₁ = ∑ j : Fin N₁, h j * iterLie n d j.val := by
  classical
  have hnoeth : IsNoetherianRing (MvPolynomial (UniversalVar n d) ℝ) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  let I : ℕ →o Ideal (MvPolynomial (UniversalVar n d) ℝ) :=
    ⟨fun k ↦ Ideal.span (iterLie n d '' Set.Iio k),
     fun _ _ h ↦ Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  obtain ⟨N₀, hstab⟩ := (monotone_stabilizes_iff_noetherian.mpr hnoeth) I
  let N₁ : ℕ := N₀ + 1
  have hmem_succ : iterLie n d N₁ ∈ I (N₁ + 1) :=
    Ideal.subset_span ⟨N₁, Nat.lt_succ_self N₁, rfl⟩
  have hIeq : I N₁ = I (N₁ + 1) :=
    (hstab N₁ (Nat.le_succ N₀)).symm.trans (hstab (N₁ + 1) (by omega))
  have hmem : iterLie n d N₁ ∈ I N₁ := hIeq.symm ▸ hmem_succ
  have hrange : iterLie n d '' Set.Iio N₁ = Set.range (fun j : Fin N₁ ↦ iterLie n d j.val) := by
    ext q
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨k, hk, hq⟩ ↦ ⟨⟨k, hk⟩, hq⟩, fun ⟨j, hq⟩ ↦ ⟨j.val, j.isLt, hq⟩⟩
  have hmem_range :
      iterLie n d N₁ ∈ Ideal.span (Set.range fun j : Fin N₁ ↦ iterLie n d j.val) := by
    rw [← hrange]
    exact hmem
  obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem_range
  refine ⟨N₁, h, Nat.succ_pos N₀, hh.symm⟩

private def evalEnv {n d : ℕ} (aN : Fin n → ℝ) (bN : ℝ)
    (cN : Fin n → MonomialIdx n d → ℝ) (x : Fin n → ℝ) : UniversalVar n d → ℝ
  | Sum.inl i => x i
  | Sum.inr (Sum.inl i) => aN i
  | Sum.inr (Sum.inr (Sum.inl ())) => bN
  | Sum.inr (Sum.inr (Sum.inr (i, m))) => cN i m

private lemma eval_eq_sum_monomialIdx {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    MvPolynomial.eval x p =
      ∑ m : MonomialIdx n d,
        p.coeff (monomialIdxToFinsupp m) * ∏ j : Fin n, x j ^ (m.1 j).val := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ Finset.univ.image (@monomialIdxToFinsupp n d) := by
    intro μ hμ
    have hdeg : μ.sum (fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hμ).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
    have hlt : ∀ i : Fin n, μ i < d + 1 := fun i ↦ by
      have hi : μ i ≤ ∑ j : Fin n, μ j :=
        Finset.single_le_sum (f := fun j : Fin n ↦ μ j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact Finset.mem_image.mpr ⟨⟨fun i ↦ ⟨μ i, hlt i⟩, hdeg⟩, Finset.mem_univ _, by ext i; rfl⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ monomialIdxToFinsupp_injective n d h)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · intro μ _ hμ
    rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]

private lemma hasDerivAt_eval_lieDeriv {n d : ℕ} (aN : Fin n → ℝ) (bN : ℝ)
    (cN : Fin n → MonomialIdx n d → ℝ) {γ : ℝ → Fin n → ℝ} {τ : ℝ}
    (hγ : ∀ i : Fin n,
      HasDerivAt (fun s ↦ γ s i)
        (MvPolynomial.eval (evalEnv aN bN cN (γ τ)) (polyGen n d i)) τ)
    (q : MvPolynomial (UniversalVar n d) ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) q)
      (MvPolynomial.eval (evalEnv aN bN cN (γ τ)) (lieDeriv n d q)) τ := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hL : lieDeriv n d (MvPolynomial.C r) = 0 := by simp [lieDeriv]
    simpa [hL] using hasDerivAt_const τ r
  | add p q hp hq =>
    have hL : lieDeriv n d (p + q) = lieDeriv n d p + lieDeriv n d q := by
      simp [lieDeriv, mul_add, Finset.sum_add_distrib]
    simpa [hL] using hp.fun_add hq
  | mul_X p v hp =>
    cases v with
    | inl j =>
      have hL : lieDeriv n d (p * MvPolynomial.X (xVar j)) =
          lieDeriv n d p * MvPolynomial.X (xVar j) + polyGen n d j * p := by
        unfold lieDeriv
        simp only [MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          mul_assoc]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.pderiv_X_self, mul_one]
        · intro i _ hij
          have hne : (xVar j : UniversalVar n d) ≠ xVar i := fun h ↦ hij (Sum.inl.inj h).symm
          rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hfn :
          (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) (p * MvPolynomial.X (xVar j))) =
          fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) p * γ s j := by
        funext s; simp [evalEnv, xVar]
      rw [hfn]
      refine (hp.fun_mul (hγ j)).congr_deriv ?_
      rw [hL, map_add, map_mul, map_mul, MvPolynomial.eval_X]
      dsimp only [evalEnv, xVar]; ring
    | inr w =>
      have hL : lieDeriv n d (p * MvPolynomial.X (Sum.inr w)) =
          lieDeriv n d p * MvPolynomial.X (Sum.inr w) := by
        unfold lieDeriv
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : (Sum.inr w : UniversalVar n d) ≠ xVar i := by simp [xVar]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne, mul_zero, add_zero, mul_assoc]
      have hfn_const : ∀ s, evalEnv aN bN cN (γ s) (Sum.inr w) =
          evalEnv aN bN cN (γ τ) (Sum.inr w) := fun s ↦ by
        rcases w with i | (⟨⟩ | ⟨i, m⟩) <;> rfl
      have hfn : (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s))
            (p * MvPolynomial.X (Sum.inr w))) =
          fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) p *
            evalEnv aN bN cN (γ τ) (Sum.inr w) := by
        funext s; rw [map_mul, MvPolynomial.eval_X, hfn_const s]
      rw [hfn]
      refine (hp.fun_mul (hasDerivAt_const τ _)).congr_deriv ?_
      rw [hL, map_mul, MvPolynomial.eval_X]; ring

private lemma energy_vanish_of_jet_zero_on {N₁ : ℕ} {M t₀ t₁ : ℝ} {φ : ℕ → ℝ → ℝ}
    (hN₁ : 0 < N₁)
    (hderiv : ∀ k < N₁, ∀ t ∈ Icc t₀ t₁, HasDerivAt (φ k) (φ (k + 1) t) t)
    (hbound : ∀ t ∈ Icc t₀ t₁, |φ N₁ t| ≤ M * ∑ j : Fin N₁, |φ j.val t|)
    {t_star : ℝ} (ht_star : t_star ∈ Icc t₀ t₁) (hjet : ∀ j : Fin N₁, φ j.val t_star = 0) :
    ∀ t ∈ Icc t₀ t₁, φ 0 t = 0 := by
  let E : ℝ → ℝ := fun t ↦ ∑ j : Fin N₁, (φ j.val t) ^ 2
  let E' : ℝ → ℝ := fun t ↦ ∑ j : Fin N₁, 2 * φ j.val t * φ (j.val + 1) t
  let K : ℝ := 2 + M ^ 2 * (N₁ : ℝ)
  have hE_nonneg : ∀ t, 0 ≤ E t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_zero : E t_star = 0 := by simp [E, hjet]
  have hE_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt E (E' t) t := fun t ht ↦
    HasDerivAt.fun_sum fun j _ ↦ ((hderiv j.val j.isLt t ht).pow 2).congr_deriv (by ring)
  have hE_bound : ∀ t ∈ Icc t₀ t₁, |E' t| ≤ K * E t := by
    intro t ht
    have hstep1 : |E' t| ≤ E t + ∑ j : Fin N₁, (φ (j.val + 1) t) ^ 2 := by
      calc |E' t|
          ≤ ∑ j : Fin N₁, |2 * φ j.val t * φ (j.val + 1) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N₁, ((φ j.val t) ^ 2 + (φ (j.val + 1) t) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              nlinarith [sq_nonneg (|φ j.val t| - |φ (j.val + 1) t|),
                sq_abs (φ j.val t), sq_abs (φ (j.val + 1) t)]
        _ = E t + ∑ j : Fin N₁, (φ (j.val + 1) t) ^ 2 := Finset.sum_add_distrib
    have hshift : ∑ j : Fin N₁, (φ (j.val + 1) t) ^ 2 ≤ E t + (φ N₁ t) ^ 2 := by
      have h1 := Finset.sum_range_succ' (fun k ↦ (φ k t) ^ 2) N₁
      have h2 := Finset.sum_range_succ (fun k ↦ (φ k t) ^ 2) N₁
      have hfin0 := Fin.sum_univ_eq_sum_range (fun k ↦ (φ k t) ^ 2) N₁
      have hfin1 := Fin.sum_univ_eq_sum_range (fun k ↦ (φ (k + 1) t) ^ 2) N₁
      dsimp only [E]; linarith [sq_nonneg (φ 0 t)]
    have hN_sq : (φ N₁ t) ^ 2 ≤ M ^ 2 * (N₁ : ℝ) * E t := by
      have hcs : (∑ j : Fin N₁, |φ j.val t|) ^ 2 ≤ (N₁ : ℝ) * E t := by
        simpa [E, sq_abs] using sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin N₁))) (f := fun j ↦ |φ j.val t|)
      have hle : (φ N₁ t) ^ 2 ≤ M ^ 2 * (∑ j : Fin N₁, |φ j.val t|) ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbound t ht) 2
      calc (φ N₁ t) ^ 2 ≤ M ^ 2 * (∑ j : Fin N₁, |φ j.val t|) ^ 2 := hle
        _ ≤ M ^ 2 * ((N₁ : ℝ) * E t) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ = M ^ 2 * (N₁ : ℝ) * E t := by ring
    dsimp only [K]; linarith
  have hexp_deriv : ∀ (c : ℝ), ∀ s ∈ Icc t₀ t₁,
      HasDerivAt (fun t ↦ Real.exp (c * t) * E t) (Real.exp (c * s) * (E' s + c * E s)) s := by
    intro c s hs
    have hlin : HasDerivAt (fun t ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
    refine (((Real.hasDerivAt_exp (c * s)).comp s hlin).fun_mul (hE_deriv s hs)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring
  have hE_all_zero : ∀ t ∈ Icc t₀ t₁, E t = 0 := by
    intro t ht
    rcases le_total t_star t with hle | hle
    · have hsub : Icc t_star t₁ ⊆ Icc t₀ t₁ := fun s hs ↦ ⟨ht_star.1.trans hs.1, hs.2⟩
      have hanti : AntitoneOn (fun s ↦ Real.exp (-K * s) * E s) (Icc t_star t₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t_star t₁)
          (fun s hs ↦ (hexp_deriv (-K) s (hsub hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hexp_deriv (-K) s (hsub (interior_subset hs))).hasDerivWithinAt)
          fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le <| by
            have := (abs_le.mp (hE_bound s (hsub (interior_subset hs)))).2; linarith
      have hg : Real.exp (-K * t) * E t = 0 := le_antisymm
        ((hanti ⟨le_refl t_star, ht_star.2⟩ ⟨hle, ht.2⟩ hle).trans_eq (by simp [hE_zero]))
        (mul_nonneg (Real.exp_pos _).le (hE_nonneg t))
      exact (mul_eq_zero.mp hg).resolve_left (Real.exp_ne_zero _)
    · have hsub : Icc t₀ t_star ⊆ Icc t₀ t₁ := fun s hs ↦ ⟨hs.1, hs.2.trans ht_star.2⟩
      have hmono : MonotoneOn (fun s ↦ Real.exp (K * s) * E s) (Icc t₀ t_star) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t_star)
          (fun s hs ↦ (hexp_deriv K s (hsub hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hexp_deriv K s (hsub (interior_subset hs))).hasDerivWithinAt)
          fun s hs ↦ mul_nonneg (Real.exp_pos _).le <| by
            have := (abs_le.mp (hE_bound s (hsub (interior_subset hs)))).1; linarith
      have hg : Real.exp (K * t) * E t = 0 := le_antisymm
        ((hmono ⟨ht.1, hle⟩ ⟨ht_star.1, le_refl t_star⟩ hle).trans_eq (by simp [hE_zero]))
        (mul_nonneg (Real.exp_pos _).le (hE_nonneg t))
      exact (mul_eq_zero.mp hg).resolve_left (Real.exp_ne_zero _)
  intro t ht
  have hsq_le : (φ 0 t) ^ 2 ≤ E t :=
    Finset.single_le_sum (f := fun j : Fin N₁ ↦ (φ j.val t) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hN₁⟩ : Fin N₁))
  exact sq_eq_zero_iff.mp (le_antisymm (hsq_le.trans_eq (hE_all_zero t ht)) (sq_nonneg _))

private lemma iteratedDerivWithin_eq_of_hasDerivAt_Icc {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    {φ : ℕ → ℝ → ℝ} (hderiv : ∀ k, ∀ t ∈ Icc t₀ t₁, HasDerivAt (φ k) (φ (k + 1) t) t) :
    ∀ k, ∀ t ∈ Icc t₀ t₁, iteratedDerivWithin k (φ 0) (Icc t₀ t₁) t = φ k t := by
  have huniq : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁
  intro k
  induction k with
  | zero =>
    intro t _
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    have hdw : HasDerivWithinAt (iteratedDerivWithin k (φ 0) (Icc t₀ t₁))
        (φ (k + 1) t) (Icc t₀ t₁) t :=
      (hderiv k t ht).hasDerivWithinAt.congr (fun s hs ↦ ih s hs) (ih t ht)
    exact hdw.derivWithin (huniq t ht)

/-- **Novikov–Yakovenko hyperplane intersection bound (counting multiplicities)**
(D. Novikov and S. Yakovenko, 1999, Theorem 1; `prop:novikov_yakovenko` of `main_34_.tex`):
For every dimension $n \in \mathbb{N}$ and degree bound $d \in \mathbb{N}$, there exists an exponent
$B \in \mathbb{N}$ such that for every $r \ge 0$, every polynomial vector field $P$ of total degree
at most $d$ with coefficients bounded by $r$, every trajectory
$\Gamma : [t_0, t_1] \to \mathbb{R}^n$ satisfying $\|\Gamma(t)\| \le r$ and $0 \le t_1 - t_0 \le r$,
and every affine functional
$x \mapsto a \cdot x + b$ not vanishing identically along $\Gamma$ on $[t_0, t_1]$, the zero set
$Z = \{t \in [t_0, t_1] : a \cdot \Gamma(t) + b = 0\}$ is finite, every $t \in Z$ has finite
intersection multiplicity $1 \le \mu(t)$, and the multiplicity-weighted intersection count satisfies
$\sum_{t \in Z} \mu(t) \le (2 + r)^B$. -/
theorem novikovYakovenko_hyperplane_intersections_multiplicity (n d : ℕ) :
    ∃ B : ℕ, ∀ {r : ℝ}, 0 ≤ r →
      ∀ (P : Fin n → MvPolynomial (Fin n) ℝ),
        (∀ i, (P i).totalDegree ≤ d) →
        (∀ i m, |(P i).coeff m| ≤ r) →
      ∀ {t₀ t₁ : ℝ} {Γ : ℝ → Fin n → ℝ},
        t₀ ≤ t₁ → t₁ - t₀ ≤ r →
        (∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
        (∀ t ∈ Set.Icc t₀ t₁, ‖Γ t‖ ≤ r) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ t₁, dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ t₁ | dotProduct a (Γ t) + b = 0}
        ∃ hZ : Z.Finite,
          (∀ t ∈ Z,
            1 ≤ intersectionMultiplicity Γ a b t₀ t₁ t ∧
            iteratedDerivWithin (intersectionMultiplicity Γ a b t₀ t₁ t)
              (fun s ↦ dotProduct a (Γ s) + b) (Set.Icc t₀ t₁) t ≠ 0 ∧
            ∀ k < intersectionMultiplicity Γ a b t₀ t₁ t,
              iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Set.Icc t₀ t₁) t = 0) ∧
          ((∑ t ∈ hZ.toFinset, (intersectionMultiplicity Γ a b t₀ t₁ t : ℝ)) ≤ (2 + r) ^ B) := by
  obtain ⟨B₀, hB₀⟩ := ODE.novikovYakovenko_hyperplane_intersections n d
  obtain ⟨N₁, hcoeffs, hN₁, hrel⟩ := exists_lieDeriv_ideal_coeffs n d
  refine ⟨B₀ + N₁, ?_⟩
  intro r hr P hdeg hcoeff t₀ t₁ Γ ht₀₁ hlen hΓ hnorm a b hne Z
  obtain ⟨hZ_fin, hZ_card⟩ := hB₀ hr P hdeg hcoeff ht₀₁ hlen hΓ hnorm a b hne
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁_lt
  · have hZempty : Z = ∅ := by
      ext t
      simp only [Z, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht hzero
      obtain ⟨t', ht', ht'_ne⟩ := hne
      have ht_eq : t = t₀ := le_antisymm ht.2 ht.1
      have ht'_eq : t' = t₀ := le_antisymm ht'.2 ht'.1
      exact ht'_ne (by rw [ht'_eq, ← ht_eq]; exact hzero)
    refine ⟨hZ_fin, fun t ht ↦ False.elim (by rw [hZempty] at ht; exact ht), ?_⟩
    have hfin_empty : hZ_fin.toFinset = ∅ := Set.Finite.toFinset_eq_empty.mpr hZempty
    rw [hfin_empty, Finset.sum_empty]
    positivity
  · let c : Fin n → MonomialIdx n d → ℝ := fun i m ↦ (P i).coeff (monomialIdxToFinsupp m)
    let φ : ℕ → ℝ → ℝ := fun k t ↦ MvPolynomial.eval (evalEnv a b c (Γ t)) (iterLie n d k)
    have hφ0 : ∀ t, φ 0 t = dotProduct a (Γ t) + b := fun t ↦ by
      simp [φ, iterLie, evalEnv, aVar, xVar, bVar, dotProduct]
    have hΓ_deriv : ∀ t ∈ Icc t₀ t₁, ∀ i : Fin n,
        HasDerivAt (fun s ↦ Γ s i)
          (MvPolynomial.eval (evalEnv a b c (Γ t)) (polyGen n d i)) t := by
      intro t ht i
      have hcoord := (hasDerivAt_pi.mp (hΓ t ht)) i
      refine hcoord.congr_deriv ?_
      rw [eval_eq_sum_monomialIdx (hdeg i) (Γ t)]
      simp only [polyGen, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_X, evalEnv,
        xVar, cVar, c]
    have hφ_deriv : ∀ k, ∀ t ∈ Icc t₀ t₁, HasDerivAt (φ k) (φ (k + 1) t) t := fun k t ht ↦
      hasDerivAt_eval_lieDeriv a b c (hΓ_deriv t ht) (iterLie n d k)
    have hΓ_cont : ContinuousOn Γ (Icc t₀ t₁) := fun t ht ↦
      (hΓ t ht).continuousAt.continuousWithinAt
    have hpoly_cont : ∀ j : Fin N₁, Continuous (fun x : Fin n → ℝ ↦
        MvPolynomial.eval (evalEnv a b c x) (hcoeffs j)) := fun j ↦ by
      induction (hcoeffs j) using MvPolynomial.induction_on with
      | C r => simpa only [MvPolynomial.eval_C] using continuous_const
      | add p q hp hq =>
        simpa only [map_add] using hp.fun_add hq
      | mul_X p v hp =>
        cases v with
        | inl i => simpa only [map_mul, MvPolynomial.eval_X, evalEnv] using
            hp.fun_mul (continuous_apply i)
        | inr w =>
          have hconst : Continuous (fun x : Fin n → ℝ ↦ evalEnv a b c x (Sum.inr w)) := by
            rcases w with i | (⟨⟩ | ⟨i, m⟩) <;> exact continuous_const
          simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hconst
    have hsum_cont : ∀ s : Finset (Fin N₁), ContinuousOn
        (fun t ↦ ∑ j ∈ s, |MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j)|)
        (Icc t₀ t₁) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hj ih =>
        have hterm : ContinuousOn
            (fun t ↦ |MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j)|)
            (Icc t₀ t₁) := fun t ht ↦
          ((hpoly_cont j).abs.continuousAt).comp_continuousWithinAt (hΓ_cont t ht)
        simpa only [Finset.sum_insert hj] using hterm.fun_add ih
    obtain ⟨tM, _, htM_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₀₁) (hsum_cont Finset.univ)
    let M_Γ : ℝ := ∑ j : Fin N₁, |MvPolynomial.eval (evalEnv a b c (Γ tM)) (hcoeffs j)|
    have hφ_bound : ∀ t ∈ Icc t₀ t₁, |φ N₁ t| ≤ M_Γ * ∑ j : Fin N₁, |φ j.val t| := by
      intro t ht
      have hev : φ N₁ t =
          ∑ j : Fin N₁, MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j) * φ j.val t := by
        dsimp only [φ]
        rw [hrel, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_mul _ _ _
      rw [hev]
      calc |∑ j : Fin N₁, MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j) * φ j.val t|
          ≤ ∑ j : Fin N₁,
              |MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j) * φ j.val t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N₁, M_Γ * |φ j.val t| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hle_sum :
                |MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs j)| ≤ M_Γ := by
              have hj := Finset.single_le_sum
                (f := fun k : Fin N₁ ↦ |MvPolynomial.eval (evalEnv a b c (Γ t)) (hcoeffs k)|)
                (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
              exact hj.trans (htM_max ht)
            exact mul_le_mul_of_nonneg_right hle_sum (abs_nonneg _)
        _ = M_Γ * ∑ j : Fin N₁, |φ j.val t| := (Finset.mul_sum ..).symm
    have hid : ∀ k, ∀ t ∈ Icc t₀ t₁,
        iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Icc t₀ t₁) t = φ k t := by
      intro k t ht
      have heq : (fun s ↦ dotProduct a (Γ s) + b) = φ 0 := funext fun s ↦ (hφ0 s).symm
      rw [heq]
      exact iteratedDerivWithin_eq_of_hasDerivAt_Icc ht₀₁_lt hφ_deriv k t ht
    have hvanish : ∀ t ∈ Z, ∃ j : Fin N₁,
        iteratedDerivWithin j.val (fun s ↦ dotProduct a (Γ s) + b) (Icc t₀ t₁) t ≠ 0 := by
      intro t htZ
      by_contra hnone
      push Not at hnone
      have hjet : ∀ j : Fin N₁, φ j.val t = 0 := fun j ↦ by
        rw [← hid j.val t htZ.1]
        exact hnone j
      obtain ⟨t', ht', ht'_ne⟩ := hne
      have hzero := energy_vanish_of_jet_zero_on hN₁ (fun k _ ↦ hφ_deriv k) hφ_bound htZ.1
        hjet t' ht'
      rw [hφ0 t'] at hzero
      exact ht'_ne hzero
    refine ⟨hZ_fin, fun t ht ↦ ?_, ?_⟩
    · let S : Set ℕ := {k : ℕ |
        iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Icc t₀ t₁) t ≠ 0}
      obtain ⟨j, hj⟩ := hvanish t ht
      have hS_ne : S.Nonempty := ⟨j.val, hj⟩
      have h0_not : (0 : ℕ) ∉ S := by
        simp only [S, Set.mem_ofPred_eq, iteratedDerivWithin_zero, ht.2, ne_eq, not_true_eq_false,
          not_false_eq_true]
      have hmin_mem : sInf S ∈ S := Nat.sInf_mem hS_ne
      have h1_le : 1 ≤ sInf S := Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hmin_mem)
      refine ⟨h1_le, ?_, fun k hk ↦ ?_⟩
      · simpa only [intersectionMultiplicity_def, S, Set.mem_ofPred_eq] using hmin_mem
      · rw [intersectionMultiplicity_def] at hk
        by_contra hk_ne
        exact absurd (Nat.sInf_le (s := S) hk_ne) (not_le_of_gt hk)
    · have hmult_le : ∀ t ∈ hZ_fin.toFinset, intersectionMultiplicity Γ a b t₀ t₁ t ≤ N₁ := by
        intro t ht
        obtain ⟨j, hj⟩ := hvanish t (hZ_fin.mem_toFinset.mp ht)
        have hle := Nat.sInf_le (s := {k : ℕ |
          iteratedDerivWithin k (fun s ↦ dotProduct a (Γ s) + b) (Icc t₀ t₁) t ≠ 0}) hj
        exact hle.trans j.isLt.le
      have hsum_le :
          (∑ t ∈ hZ_fin.toFinset, (intersectionMultiplicity Γ a b t₀ t₁ t : ℝ)) ≤
            (Z.ncard : ℝ) * (N₁ : ℝ) := by
        calc (∑ t ∈ hZ_fin.toFinset, (intersectionMultiplicity Γ a b t₀ t₁ t : ℝ))
            ≤ ∑ _t ∈ hZ_fin.toFinset, (N₁ : ℝ) :=
              Finset.sum_le_sum fun t ht ↦ by exact_mod_cast hmult_le t ht
          _ = (hZ_fin.toFinset.card : ℝ) * (N₁ : ℝ) := by simp
          _ = (Z.ncard : ℝ) * (N₁ : ℝ) := by rw [Set.ncard_eq_toFinset_card Z hZ_fin]
      have hN₁_pow : (N₁ : ℝ) ≤ (2 + r) ^ N₁ :=
        (by exact_mod_cast Nat.lt_two_pow_self.le : (N₁ : ℝ) ≤ (2 : ℝ) ^ N₁).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) N₁)
      calc (∑ t ∈ hZ_fin.toFinset, (intersectionMultiplicity Γ a b t₀ t₁ t : ℝ))
          ≤ (Z.ncard : ℝ) * (N₁ : ℝ) := hsum_le
        _ ≤ (2 + r) ^ B₀ * (2 + r) ^ N₁ :=
            mul_le_mul hZ_card hN₁_pow (Nat.cast_nonneg N₁) (by positivity)
        _ = (2 + r) ^ (B₀ + N₁) := by rw [← pow_add]

/-- **Compact-set uniform hyperplane intersection bound (counting multiplicities)**
(`prop:novikov_yakovenko`, `lem:intersect`): for any fixed polynomial vector field $P$,
compact set $K \subset \mathbb{R}^n$, and horizon $T_0 \ge 0$, there exists a uniform constant
$N \in \mathbb{N}$ bounding the multiplicity-weighted number of intersections of any trajectory
segment $\Gamma : [t_0, t_0 + T_0] \to K$ with any affine hyperplane not containing the segment. -/
theorem novikovYakovenko_compact_uniform_intersections_multiplicity
    {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ N : ℕ, ∀ {t₀ : ℝ} {Γ : ℝ → Fin n → ℝ},
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀),
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀), Γ t ∈ K) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (Γ t) + b = 0}
        ∃ hZ : Z.Finite,
          (∑ t ∈ hZ.toFinset, intersectionMultiplicity Γ a b t₀ (t₀ + T₀) t) ≤ N := by
  classical
  let d : ℕ := Finset.univ.sup fun i ↦ (P i).totalDegree
  have hdeg : ∀ i, (P i).totalDegree ≤ d := fun i ↦
    Finset.le_sup (f := fun j ↦ (P j).totalDegree) (Finset.mem_univ i)
  obtain ⟨R_K, hRK_bound⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℝ)
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ max R_K 0 := fun y hy ↦ by
    have hmem : y ∈ Metric.closedBall (0 : Fin n → ℝ) R_K := hRK_bound hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let R_coeff : ℝ := ∑ i : Fin n, ∑ m ∈ (P i).support, |(P i).coeff m|
  have hR_coeff_nonneg : 0 ≤ R_coeff :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hcoeff_bound : ∀ i m, |(P i).coeff m| ≤ R_coeff := by
    intro i m
    by_cases hm : m ∈ (P i).support
    · have hinner : |(P i).coeff m| ≤ ∑ m' ∈ (P i).support, |(P i).coeff m'| :=
        Finset.single_le_sum (f := fun m' ↦ |(P i).coeff m'|)
          (fun m' _ ↦ abs_nonneg _) hm
      have houter : (∑ m' ∈ (P i).support, |(P i).coeff m'|) ≤ R_coeff :=
        Finset.single_le_sum
          (f := fun j ↦ ∑ m' ∈ (P j).support, |(P j).coeff m'|)
          (fun j _ ↦ Finset.sum_nonneg fun m' _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact hinner.trans houter
    · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
      exact hR_coeff_nonneg
  let r : ℝ := max T₀ (max (max R_K 0) R_coeff)
  have hr_nonneg : 0 ≤ r := hT₀.trans (le_max_left _ _)
  have hT₀_le : T₀ ≤ r := le_max_left _ _
  have hRK_le : max R_K 0 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hRcoeff_le : R_coeff ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := novikovYakovenko_hyperplane_intersections_multiplicity n d
  refine ⟨Nat.floor ((2 + r) ^ B), ?_⟩
  intro t₀ Γ hΓ hΓK a b hne
  obtain ⟨hZ, _, hbound⟩ := hB hr_nonneg P hdeg
    (fun i m ↦ (hcoeff_bound i m).trans hRcoeff_le)
    (by linarith : t₀ ≤ t₀ + T₀)
    (by linarith : (t₀ + T₀) - t₀ ≤ r)
    hΓ
    (fun t ht ↦ (hK_norm (Γ t) (hΓK t ht)).trans hRK_le)
    a b hne
  refine ⟨hZ, Nat.le_floor (by simpa only [Nat.cast_sum] using hbound)⟩

end Papers.arxiv_2607_00091
