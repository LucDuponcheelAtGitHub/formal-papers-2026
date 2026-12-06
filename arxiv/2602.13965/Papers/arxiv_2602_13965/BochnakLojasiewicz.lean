module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bochnak–Łojasiewicz Inequality for Polynomials and Multilinear Taylor Sums

Proves the **Bochnak–Łojasiewicz gradient inequality** under standard Lean axioms for
real multivariate polynomials and finite sums of continuous multilinear monomials (including
arbitrary-order Taylor polynomials) on `EuclideanSpace ℝ (Fin n)`:
near any base point `xBar`, there exist `c₁ > 0` and `δ > 0` such that
`|T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖` for all `x ∈ Metric.closedBall xBar δ`.

The proof proceeds via definable Skolem curve selection (`exists_definableMap_skolem`) in the
canonical semialgebraic o-minimal structure `Real.semialgebraicOMinimalStructure` combined with
Miller's power-law valuation theorem (`exists_unique_power_asymptotics_of_isPolynomiallyBounded`)
and polynomial boundedness of semialgebraic sets
(`Real.isPolynomiallyBounded_semialgebraicOMinimalStructure`).

## Main declarations

- `Papers.arxiv_2602_13965.hasGradientAt_mvPolynomial_euclidean`,
  `Papers.arxiv_2602_13965.gradient_mvPolynomial_euclidean`: exact coordinate formula for the
  Euclidean gradient of a multivariate polynomial via `MvPolynomial.pderiv`.
- `Papers.arxiv_2602_13965.exists_mvPolynomial_of_continuousMultilinear_sum`,
  `Papers.arxiv_2602_13965.exists_mvPolynomial_of_continuousMultilinear_Icc`: polynomial
  representation of finite sums of continuous multilinear monomials on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2602_13965.exists_bochnak_lojasiewicz_mvPolynomial`: Bochnak–Łojasiewicz
  inequality for any `MvPolynomial (Fin n) ℝ` on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2602_13965.exists_bochnak_lojasiewicz_multilinear_sum`,
  `Papers.arxiv_2602_13965.exists_bochnak_lojasiewicz_multilinear_Icc`: Bochnak–Łojasiewicz
  inequality for finite multilinear monomial sums (such as Taylor polynomials) on
  `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- `TaylorPolynomial.tex` (arXiv:2602.13965, Section 3, proof of
  Theorem 3.2, lines 287–290, citing Bochnak & Łojasiewicz 1971).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MvPolynomial Real.OMinimalStructure InnerProductSpace
open scoped Topology Gradient

namespace Papers.arxiv_2602_13965

/-! ### Euclidean Gradients and Curves of Multivariate Polynomials -/

/-- Every multivariate polynomial `Q : MvPolynomial (Fin n) ℝ` evaluated on
`EuclideanSpace ℝ (Fin n)` has Euclidean gradient given coordinatewise by formal partial
derivatives `MvPolynomial.pderiv`. -/
theorem hasGradientAt_mvPolynomial_euclidean {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) Q)
      (WithLp.toLp 2 fun i : Fin n ↦ MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i Q))
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hz : (WithLp.toLp 2 fun i : Fin n ↦
        MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i (C a))) = 0 := by
      ext i
      simp
    rw [hz, map_zero]
    simpa only [eval_C] using hasFDerivAt_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) a x
  | add p q hp hq =>
    have hsum := hp.add hq
    have hfun : ((fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) +
        fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) q) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) (p + q) := by
      ext y
      simp
    rw [hfun] at hsum
    refine hsum.congr_fderiv ?_
    have hvec :
        (WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i p)) +
        (WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i q)) =
        WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i (p + q)) := by
      ext i
      simp
    rw [← map_add, hvec]
  | mul_X p k hp =>
    have hX : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hmul := hp.mul hX
    have hfun : ((fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) *
        fun y : EuclideanSpace ℝ (Fin n) ↦ y k) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) (p * X k) := by
      ext y
      simp
    rw [hfun] at hmul
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply,
      toDual_apply_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.inner_apply,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, RCLike.inner_apply, conj_trivial]
    have hsum :
        (∑ i : Fin n,
          v i *
            (MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i p) * x k +
              MvPolynomial.eval (fun j ↦ x j) p *
                MvPolynomial.eval (fun j ↦ x j)
                  (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k))) =
        (∑ i : Fin n, v i * (MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i p) * x k)) +
        ∑ i : Fin n,
          v i *
            (MvPolynomial.eval (fun j ↦ x j) p *
              MvPolynomial.eval (fun j ↦ x j)
                (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    have h1 :
        MvPolynomial.eval (fun j ↦ x j) p * v k =
        ∑ i : Fin n,
          v i *
            (MvPolynomial.eval (fun j ↦ x j) p *
              MvPolynomial.eval (fun j ↦ x j)
                (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k)) := by
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i _ hik
        simp [Pi.single_eq_of_ne hik.symm]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have h2 :
        x k * (∑ i : Fin n, v i * MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i p)) =
        ∑ i : Fin n, v i * (MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i p) * x k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith

/-- Explicit coordinate formula for the Euclidean gradient of a multivariate polynomial on
`EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_mvPolynomial_euclidean {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) Q) x =
      WithLp.toLp 2
        (fun i : Fin n ↦ MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i Q)) :=
  (hasGradientAt_mvPolynomial_euclidean Q x).gradient

private lemma hasDerivAt_mvPolynomial_comp {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    {γ γ' : ℝ → (Fin n → ℝ)} {u : ℝ} (hγ : ∀ i : Fin n, HasDerivAt (fun t ↦ γ t i) (γ' u i) u) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (γ t) Q)
      (∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q) * γ' u i) u := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i (C a)) * γ' u i) = 0 :=
      by simp
    rw [h0]
    simpa only [eval_C] using hasDerivAt_const u a
  | add p q hp hq =>
    have hadd := hp.add hq
    have hfun : ((fun t ↦ MvPolynomial.eval (γ t) p) + fun t ↦ MvPolynomial.eval (γ t) q) =
        fun t ↦ MvPolynomial.eval (γ t) (p + q) := by
      ext t
      simp
    rw [hfun] at hadd
    refine hadd.congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_mul]
  | mul_X p k hp =>
    have hmul := hp.mul (hγ k)
    have hfun : ((fun t ↦ MvPolynomial.eval (γ t) p) * fun t ↦ γ t k) =
        fun t ↦ MvPolynomial.eval (γ t) (p * X k) := by
      ext t
      simp
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X]
    have hsplit :
        (∑ i : Fin n,
          (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i p) * γ u k +
            MvPolynomial.eval (γ u) p *
              MvPolynomial.eval (γ u)
                (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k)) *
            γ' u i) =
        (∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i p) * γ u k * γ' u i) +
        ∑ i : Fin n,
          MvPolynomial.eval (γ u) p *
            MvPolynomial.eval (γ u)
              (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k) *
            γ' u i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit]
    have hsingle :
        (∑ i : Fin n,
          MvPolynomial.eval (γ u) p *
            MvPolynomial.eval (γ u)
              (Pi.single (M := fun _ : Fin n ↦ MvPolynomial (Fin n) ℝ) i 1 k) *
            γ' u i) =
        MvPolynomial.eval (γ u) p * γ' u k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [Pi.single_eq_of_ne hik.symm]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have hfactor :
        (∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i p) * γ' u i) * γ u k =
        ∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i p) * γ u k * γ' u i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith

/-! ### Polynomial Representation of Continuous Multilinear Sums -/

private lemma euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma continuousMultilinear_apply_eq_eval {n j : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n))
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      M (fun _ : Fin j ↦ x - xBar) = MvPolynomial.eval (fun i ↦ x i) P := by
  refine ⟨∑ σ : Fin j → Fin n,
      C (M (fun k : Fin j ↦ EuclideanSpace.single (σ k) (1 : ℝ))) *
        ∏ k : Fin j, (X (σ k) - C (xBar (σ k))), fun x ↦ ?_⟩
  have hsub : (fun _ : Fin j ↦ x - xBar) =
      fun _ : Fin j ↦ ∑ i : Fin n, (x i - xBar i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun _ ↦ euclidean_eq_sum_single (x - xBar)
  change M.toMultilinearMap (fun _ : Fin j ↦ x - xBar) = _
  rw [hsub, M.toMultilinearMap.map_sum]
  simp only [map_sum, map_mul, map_prod, map_sub, eval_C, eval_X]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul :
      M.toMultilinearMap (fun k : Fin j ↦ (x (σ k) - xBar (σ k)) •
          EuclideanSpace.single (σ k) (1 : ℝ)) =
        (∏ k : Fin j, (x (σ k) - xBar (σ k))) *
          M (fun k : Fin j ↦ EuclideanSpace.single (σ k) (1 : ℝ)) := by
    simpa [smul_eq_mul] using M.toMultilinearMap.map_smul_univ
      (fun k : Fin j ↦ x (σ k) - xBar (σ k))
      (fun k : Fin j ↦ EuclideanSpace.single (σ k) (1 : ℝ))
  rw [hsmul, mul_comm]

/-- Every finite sum `∑ j ∈ Finset.range (r + 1), L j (fun _ ↦ x - xBar)` of continuous multilinear
monomials on `EuclideanSpace ℝ (Fin n)` coincides with evaluation of an explicit multivariate
polynomial `Q : MvPolynomial (Fin n) ℝ`. -/
theorem exists_mvPolynomial_of_continuousMultilinear_sum {n r : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n))
    (L : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ Q : MvPolynomial (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ j ∈ Finset.range (r + 1), L j (fun _ : Fin j ↦ x - xBar)) =
        MvPolynomial.eval (fun i ↦ x i) Q := by
  choose P hP using fun j ↦ continuousMultilinear_apply_eq_eval xBar (L j)
  refine ⟨∑ j ∈ Finset.range (r + 1), P j, fun x ↦ ?_⟩
  simp [map_sum, hP]

/-- Every shifted finite sum `c₀ + ∑ j ∈ Finset.Icc 1 r, L j (fun _ ↦ x - xBar)` of continuous
multilinear monomials on `EuclideanSpace ℝ (Fin n)` coincides with evaluation of a multivariate
polynomial `Q : MvPolynomial (Fin n) ℝ`. -/
theorem exists_mvPolynomial_of_continuousMultilinear_Icc {n r : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (L : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ Q : MvPolynomial (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      c₀ + (∑ j ∈ Finset.Icc 1 r, L j (fun _ : Fin j ↦ x - xBar)) =
        MvPolynomial.eval (fun i ↦ x i) Q := by
  choose P hP using fun j ↦ continuousMultilinear_apply_eq_eval xBar (L j)
  refine ⟨C c₀ + ∑ j ∈ Finset.Icc 1 r, P j, fun x ↦ ?_⟩
  simp [map_add, map_sum, hP]

/-! ### O-Minimal Asymptotic Proof of the Bochnak–Łojasiewicz Inequality -/

private lemma exists_Ioo_disjoint_biUnion_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → Set ℝ} (hf : ∀ a ∈ s, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ f a = ∅) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ (⋃ a ∈ s, f a) = ∅ := by
  classical
  by_cases hne : hs.toFinset.Nonempty
  · choose δ hδ hdisj using fun a (ha : a ∈ s) ↦ hf a ha
    refine ⟨hs.toFinset.inf' hne (fun a ↦ if h : a ∈ s then δ a h else 1),
      (Finset.lt_inf'_iff hne).2 fun a ha ↦ by simp [hs.mem_toFinset.1 ha, hδ],
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hxu
    have hle := Finset.inf'_le (fun b ↦ if h : b ∈ s then δ b h else 1) (hs.mem_toFinset.2 ha)
    simp only [ha, ↓reduceDIte] at hle
    exact Set.notMem_empty x <| hdisj a ha ▸ ⟨⟨hx.1, hx.2.trans_le hle⟩, hxa⟩
  · refine ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun x ⟨_, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.1 hxu
    exact hne ⟨a, hs.mem_toFinset.2 ha⟩

private lemma exists_Ioo_disjoint_or_subset_of_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ S = ∅ ∨ Set.Ioo 0 δ ⊆ S := by
  obtain ⟨F, 𝒥, hF, h𝒥, hopen, hEq⟩ := Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion.1 hS
  by_cases hex : ∃ I ∈ 𝒥, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ⊆ I
  · rcases hex with ⟨I, hI, δ, hδ, hsub⟩
    exact ⟨δ, hδ, Or.inr (hsub.trans (hEq.symm ▸ (Set.subset_biUnion_of_mem (u := id) hI).trans
      Set.subset_union_right))⟩
  · push Not at hex
    have hI_disj : ∀ I ∈ 𝒥, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ I = ∅ := fun I hI ↦ by
      rcases hopen I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · exact ⟨1, one_pos, by simp⟩
      · exact False.elim (hex Set.univ hI 1 one_pos (subset_univ _))
      · have hb : b ≤ 0 := by by_contra! h; exact hex (Set.Iio b) hI b h fun _ ht ↦ ht.2
        exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : t < b := h2; linarith [h1.1]⟩
      · have ha : 0 < a := by
          by_contra! h; exact hex (Set.Ioi a) hI 1 one_pos fun _ ht ↦ h.trans_lt ht.1
        exact ⟨a, ha, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : a < t := h2; linarith [h1.2]⟩
      · by_cases ha : 0 < a
        · exact ⟨a, ha, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
        · push Not at ha
          have hb : b ≤ 0 := by
            by_contra! h; exact hex (Set.Ioo a b) hI b h fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2⟩
          exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
            linarith [h1.1, h2.2]⟩
    have hF_disj : ∀ c ∈ F, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ {c} = ∅ := fun c _ ↦ by
      by_cases hc : 0 < c
      · exact ⟨c, hc, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [Set.mem_singleton_iff] at h2; linarith [h1.2]⟩
      · exact ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [Set.mem_singleton_iff] at h2; linarith [h1.1]⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_Ioo_disjoint_biUnion_of_finite h𝒥 hI_disj
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_Ioo_disjoint_biUnion_of_finite hF hF_disj
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inl (Set.eq_empty_of_forall_notMem fun t ⟨ht, htS⟩ ↦ ?_)⟩
    rw [hEq] at htS
    rcases htS with htF | htJ
    · exact Set.notMem_empty t <|
        h2 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, Set.mem_iUnion₂.2 ⟨t, htF, rfl⟩⟩
    · exact Set.notMem_empty t <| h1 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htJ⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hdisj | hsub⟩ :=
    exists_Ioo_disjoint_or_subset_of_fupi hZ.isFiniteUnionOfPointsAndIntervals_fin_one
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    have hmem : u⁻¹ ∈ Set.Ioo 0 δ ∩ {t : ℝ | ![t] ∈ {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0}} := by
      refine ⟨⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 huδ⟩, ?_⟩
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩
    rw [hdisj] at hmem; exact hmem
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2

private lemma eventually_deriv_bound_of_semialgebraic_coord {g : ℝ → ℝ}
    (hg : Real.semialgebraicOMinimalStructure.IsEventuallyDefinableFun g) :
    ∃ a > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g' : ℝ → ℝ,
      (∀ u > a, HasDerivAt g (g' u) u) ∧
      ∀ u > a, |u * g' u| ≤ M * |g u| := by
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hg with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have ha_pos : 0 < a := by positivity
    refine ⟨a, ha_pos, 0, le_rfl, fun _ ↦ 0, fun u hu ↦ ?_, fun _ _ ↦ by simp⟩
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0])
  · obtain ⟨a₁, ha₁_pos, g', _, hg'_deriv, e, ⟨c, ⟨_, _, _, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded
        Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hg hne
    have hlim_abs : Tendsto (fun u ↦ |u * g' u / g u|) atTop (nhds |e|) :=
      (continuous_abs.tendsto e).comp hlog
    have hev_le : ∀ᶠ u in atTop, |u * g' u / g u| ≤ |e| + 1 :=
      hlim_abs.eventually (Iic_mem_nhds (lt_add_one |e|))
    obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp (hne.and hev_le)
    let a : ℝ := max a₁ B₂ + 1
    have ha_pos : 0 < a := ha₁_pos.trans ((le_max_left a₁ B₂).trans_lt (lt_add_one _))
    refine ⟨a, ha_pos, |e| + 1, by positivity, g',
      fun u hu ↦ hg'_deriv u (((le_max_left a₁ B₂).trans_lt (lt_add_one _)).trans hu),
      fun u hu ↦ ?_⟩
    have huB₂ : B₂ ≤ u := ((le_max_right a₁ B₂).trans_lt ((lt_add_one _).trans hu)).le
    obtain ⟨hgne, hgle⟩ := hB₂ u huB₂
    have hgpos : 0 < |g u| := abs_pos.mpr hgne
    rw [abs_div, div_le_iff₀ hgpos] at hgle
    exact hgle

private lemma continuous_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using continuous_const
  | add p q hp hq =>
    have h := hp.add hq
    exact h.congr fun v ↦ (map_add _ p q).symm
  | mul_X p k hp =>
    have h := hp.mul (continuous_apply k)
    exact h.congr fun v ↦ by simp

private lemma bochnak_lojasiewicz_mvPolynomial_at_zero {n : ℕ} (Q₀ : MvPolynomial (Fin n) ℝ)
    (hQ₀ : MvPolynomial.eval 0 Q₀ = 0) :
    ∃ c₁ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ δ →
      |MvPolynomial.eval (fun i ↦ y i) Q₀| ≤
        c₁ * ‖y‖ * ‖WithLp.toLp 2 (fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀))‖ := by
  by_contra hnot
  push Not at hnot
  let D := Real.semialgebraicOMinimalStructure
  let Psq : MvPolynomial (Fin (1 + n)) ℝ :=
    (MvPolynomial.rename (Fin.natAdd 1) Q₀) ^ 2
  let Ysq : MvPolynomial (Fin (1 + n)) ℝ :=
    ∑ i : Fin n, (X (Fin.natAdd 1 i)) ^ 2
  let Gsq : MvPolynomial (Fin (1 + n)) ℝ :=
    ∑ i : Fin n, (MvPolynomial.rename (Fin.natAdd 1) (MvPolynomial.pderiv i Q₀)) ^ 2
  let Ucoord : Fin (1 + n) := Fin.castAdd n 0
  let A : Set (Fin (1 + n) → ℝ) :=
    {z | 0 < z Ucoord ∧
      0 < MvPolynomial.eval z Ysq ∧
      MvPolynomial.eval z ((X Ucoord) ^ 2 * Ysq) ≤ 1 ∧
      MvPolynomial.eval z ((X Ucoord) ^ 2 * Ysq * Gsq) < MvPolynomial.eval z Psq}
  have hA_def : D.IsDefinable A := by
    have h1 : D.IsDefinable {z : Fin (1 + n) → ℝ | 0 < z Ucoord} :=
      IsDefinable.const_lt_coord D 0 Ucoord
    have h2 : D.IsDefinable {z : Fin (1 + n) → ℝ | 0 < MvPolynomial.eval z Ysq} :=
      (IsDefinable.poly_le D Ysq 0).compl.of_eq (by ext z; simp)
    have h3 : D.IsDefinable
        {z : Fin (1 + n) → ℝ | MvPolynomial.eval z ((X Ucoord) ^ 2 * Ysq) ≤ 1} :=
      (IsDefinable.poly_le D ((X Ucoord) ^ 2 * Ysq) 1).of_eq (by ext z; simp)
    have h4 : D.IsDefinable {z : Fin (1 + n) → ℝ |
        MvPolynomial.eval z ((X Ucoord) ^ 2 * Ysq * Gsq) < MvPolynomial.eval z Psq} :=
      (IsDefinable.poly_le D Psq ((X Ucoord) ^ 2 * Ysq * Gsq)).compl.of_eq (by ext z; simp)
    exact (h1.inter (h2.inter (h3.inter h4))).of_eq (by ext z; simp [A])
  have h_eval_Ysq : ∀ (u : ℝ) (v : Fin n → ℝ),
      MvPolynomial.eval (Fin.append ![u] v) Ysq = ∑ i : Fin n, (v i) ^ 2 := fun u v ↦ by
    simp [Ysq, map_sum, map_pow, eval_X, Fin.append_right]
  have h_eval_Psq : ∀ (u : ℝ) (v : Fin n → ℝ),
      MvPolynomial.eval (Fin.append ![u] v) Psq = (MvPolynomial.eval v Q₀) ^ 2 := fun u v ↦ by
    simp only [Psq, map_pow, eval_rename]
    congr 1
    exact congrArg (fun f ↦ MvPolynomial.eval f Q₀) (funext fun i ↦ Fin.append_right ![u] v i)
  have h_eval_Gsq : ∀ (u : ℝ) (v : Fin n → ℝ),
      MvPolynomial.eval (Fin.append ![u] v) Gsq =
        ∑ i : Fin n, (MvPolynomial.eval v (MvPolynomial.pderiv i Q₀)) ^ 2 := fun u v ↦ by
    simp only [Gsq, map_sum, map_pow, eval_rename]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact congrArg (fun f ↦ MvPolynomial.eval f (MvPolynomial.pderiv i Q₀))
      (funext fun j ↦ Fin.append_right ![u] v j)
  have h_eval_U : ∀ (u : ℝ) (v : Fin n → ℝ), Fin.append ![u] v Ucoord = u := fun u v ↦ by
    simp [Ucoord, Fin.append_left]
  have hA_nonempty : ∀ u : ℝ, 0 < u → ∃ v : Fin n → ℝ, Fin.append ![u] v ∈ A := fun u hu ↦ by
    obtain ⟨y, hy_norm, hy_gt⟩ := hnot u hu (1 / u) (one_div_pos.mpr hu)
    let v : Fin n → ℝ := fun i ↦ y i
    have hv_zero : v ≠ 0 := by
      intro hv0
      have hy0 : (fun i ↦ y i) = 0 := hv0
      have hev0 : MvPolynomial.eval (fun i ↦ y i) Q₀ = 0 := by rw [hy0, hQ₀]
      have hnn : 0 ≤ u * ‖y‖ * ‖WithLp.toLp 2 (fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀))‖ :=
        mul_nonneg (mul_nonneg hu.le (norm_nonneg y)) (norm_nonneg _)
      rw [hev0, abs_zero] at hy_gt
      linarith
    have hsum_pos : 0 < ∑ i : Fin n, (v i) ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv_zero
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := EuclideanSpace.real_norm_sq_eq y
    have hg_sq : ‖WithLp.toLp 2 (fun i : Fin n ↦
        MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀))‖ ^ 2 =
        ∑ i : Fin n, (MvPolynomial.eval v (MvPolynomial.pderiv i Q₀)) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq _
    have hu_le : u ^ 2 * (∑ i : Fin n, (v i) ^ 2) ≤ 1 := by
      have h1 : u * ‖y‖ ≤ 1 := (le_div_iff₀' hu).mp hy_norm
      have h2 : (u * ‖y‖) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hu.le (norm_nonneg y)) h1 2
      rw [mul_pow, hy_sq, one_pow] at h2
      exact h2
    have h_strict : u ^ 2 * (∑ i : Fin n, (v i) ^ 2) *
        (∑ i : Fin n, (MvPolynomial.eval v (MvPolynomial.pderiv i Q₀)) ^ 2) <
        (MvPolynomial.eval v Q₀) ^ 2 := by
      have hrhs_nn : 0 ≤ u * ‖y‖ * ‖WithLp.toLp 2 (fun i : Fin n ↦
          MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀))‖ :=
        mul_nonneg (mul_nonneg hu.le (norm_nonneg y)) (norm_nonneg _)
      have hsq_lt :
          (u * ‖y‖ * ‖WithLp.toLp 2 (fun i : Fin n ↦
            MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀))‖) ^ 2 <
          |MvPolynomial.eval v Q₀| ^ 2 :=
        pow_lt_pow_left₀ hy_gt hrhs_nn (by decide)
      rw [sq_abs, mul_pow, mul_pow, hy_sq, hg_sq] at hsq_lt
      exact hsq_lt
    refine ⟨v, ?_⟩
    simp only [A, mem_ofPred_eq, h_eval_U, h_eval_Ysq, h_eval_Psq, h_eval_Gsq,
      map_mul, map_pow, eval_X]
    exact ⟨hu, hsum_pos, hu_le, h_strict⟩
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (D := D) (p := 1) (m := n) hA_def
  let γ : ℝ → (Fin n → ℝ) := fun u ↦ s ![u]
  have hγ_mem : ∀ u > (0 : ℝ), Fin.append ![u] (γ u) ∈ A := fun u hu ↦
    hs_sel ![u] (hA_nonempty u hu)
  have hγ_spec : ∀ u > (0 : ℝ),
      0 < (∑ i : Fin n, (γ u i) ^ 2) ∧
      u ^ 2 * (∑ i : Fin n, (γ u i) ^ 2) ≤ 1 ∧
      u ^ 2 * (∑ i : Fin n, (γ u i) ^ 2) *
        (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2) <
        (MvPolynomial.eval (γ u) Q₀) ^ 2 := fun u hu ↦ by
    have hm := hγ_mem u hu
    simp only [A, mem_ofPred_eq, h_eval_U, h_eval_Ysq, h_eval_Psq, h_eval_Gsq,
      map_mul, map_pow, eval_X] at hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hγ_def_coord : ∀ i : Fin n, D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ γ (x 0) i) := by
    intro i
    refine (hs_map.2 i).congr fun x _ ↦ ?_
    have hx : (![x 0] : Fin 1 → ℝ) = x := by ext k; fin_cases k; rfl
    simp [γ, hx]
  have hγ_ev_coord : ∀ i : Fin n, D.IsEventuallyDefinableFun (fun u ↦ γ u i) := fun i ↦
    ⟨0, (hγ_def_coord i).mono (IsDefinable.const_lt_coord D 0 0) (subset_univ _)⟩
  have hγ_tendsto_zero : ∀ i : Fin n, Tendsto (fun u ↦ γ u i) atTop (nhds 0) := fun i ↦ by
    refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      tendsto_inv_atTop_zero
    have hle := (hγ_spec u hu).2.1
    have hi_sq : (γ u i) ^ 2 ≤ ∑ j : Fin n, (γ u j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (γ u j)) (Finset.mem_univ i)
    have hui_sq : (u * |γ u i|) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, sq_abs, one_pow]
      exact (mul_le_mul_of_nonneg_left hi_sq (sq_nonneg u)).trans hle
    have hui : u * |γ u i| ≤ 1 :=
      (sq_le_sq₀ (mul_nonneg hu.le (abs_nonneg _)) zero_le_one).mp hui_sq
    rw [Real.norm_eq_abs, ← one_div]
    exact (le_div_iff₀' hu).mpr hui
  let φ : ℝ → ℝ := fun u ↦ MvPolynomial.eval (γ u) Q₀
  have hφ_def : D.IsEventuallyDefinableFun φ := by
    refine ⟨0, ?_⟩
    have hmap : D.IsDefinableMap Set.univ (fun x : Fin 1 → ℝ ↦ γ (x 0)) :=
      ⟨IsDefinable.univ D 1, hγ_def_coord⟩
    have hpoly : D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ MvPolynomial.eval v Q₀) :=
      IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D n) Q₀
    exact (hpoly.comp_map hmap (mapsTo_univ _ _)).mono
      (IsDefinable.const_lt_coord D 0 0) (subset_univ _)
  have hφ_ne : ∀ u > (0 : ℝ), φ u ≠ 0 := fun u hu h0 ↦ by
    have hlt := (hγ_spec u hu).2.2
    have hnn : 0 ≤ u ^ 2 * (∑ i : Fin n, (γ u i) ^ 2) *
        (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg u) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [φ] at h0
    rw [h0, zero_pow two_ne_zero] at hlt
    linarith
  have hφ_tendsto_zero : Tendsto φ atTop (nhds 0) := by
    have hcont := continuous_eval_mvPolynomial Q₀
    have hγ_lim : Tendsto γ atTop (nhds (0 : Fin n → ℝ)) :=
      tendsto_pi_nhds.mpr hγ_tendsto_zero
    simpa only [φ, Function.comp_def, hQ₀] using (hcont.tendsto 0).comp hγ_lim
  obtain ⟨a_φ, ha_φ_pos, φ', _, hφ'_deriv, e_φ, ⟨c_φ, ⟨_, hc_φ_ne, hφ_pow, _, hφ_log⟩, _⟩, _⟩ :=
    exists_unique_power_asymptotics_of_isPolynomiallyBounded
      Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hφ_def
      ((eventually_gt_atTop (0 : ℝ)).mono hφ_ne)
  have he_φ_neg : e_φ < 0 := by
    by_contra hge
    have hnn : 0 ≤ e_φ := not_lt.mp hge
    rcases eq_or_lt_of_le hnn with rfl | hpos
    · have h1 : Tendsto (fun x ↦ φ x * x ^ (-(0 : ℝ))) atTop (nhds 0) := by
        simpa using hφ_tendsto_zero
      exact hc_φ_ne (tendsto_nhds_unique hφ_pow h1)
    · have hrpow0 : Tendsto (fun x : ℝ ↦ x ^ (-e_φ)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hpos
      have hprod0 : Tendsto (fun x ↦ φ x * x ^ (-e_φ)) atTop (nhds (0 * 0)) :=
        hφ_tendsto_zero.mul hrpow0
      rw [zero_mul] at hprod0
      exact hc_φ_ne (tendsto_nhds_unique hφ_pow hprod0)
  choose a_c _ M_c _ g'_c hg'_deriv hg'_bound using
    fun i : Fin n ↦ eventually_deriv_bound_of_semialgebraic_coord (hγ_ev_coord i)
  let A₀ : ℝ := max a_φ (∑ i : Fin n, a_c i)
  have hA₀_φ : a_φ ≤ A₀ := le_max_left _ _
  have hA₀_c : ∀ i : Fin n, a_c i ≤ A₀ := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (‹∀ j, a_c j > 0› j).le) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  have hA₀_pos : 0 < A₀ := ha_φ_pos.trans_le hA₀_φ
  let S_M : ℝ := ∑ i : Fin n, (M_c i) ^ 2
  let K : ℝ := Real.sqrt S_M + 1
  have hK_pos : 0 < K := by positivity
  have hlog_bound : ∀ u > A₀, |u * φ' u / φ u| ≤ K / u := fun u hu ↦ by
    have hu_pos : 0 < u := hA₀_pos.trans hu
    have hu_φ : a_φ < u := hA₀_φ.trans_lt hu
    have hu_c : ∀ i : Fin n, a_c i < u := fun i ↦ (hA₀_c i).trans_lt hu
    have hchain := hasDerivAt_mvPolynomial_comp Q₀ (γ' := fun t i ↦ g'_c i t)
      (fun i ↦ hg'_deriv i u (hu_c i))
    have hφ'_eq : φ' u = ∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀) *
        g'_c i u := (hφ'_deriv u hu_φ).unique hchain
    have h_cs : (u * φ' u) ^ 2 ≤
        (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2) *
          (∑ i : Fin n, (u * g'_c i u) ^ 2) := by
      rw [hφ'_eq, Finset.mul_sum]
      have hrew : (∑ i : Fin n, u * (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀) *
          g'_c i u)) =
          ∑ i : Fin n, MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀) * (u * g'_c i u) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀))
        (fun i ↦ u * g'_c i u)
    have h_coord_sum : (∑ i : Fin n, (u * g'_c i u) ^ 2) ≤
        S_M * (∑ j : Fin n, (γ u j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := hg'_bound i u (hu_c i)
      have hb_sq : (u * g'_c i u) ^ 2 ≤ (M_c i) ^ 2 * (γ u i) ^ 2 := by
        calc (u * g'_c i u) ^ 2 = |u * g'_c i u| ^ 2 := (sq_abs _).symm
          _ ≤ (M_c i * |γ u i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          _ = (M_c i) ^ 2 * |γ u i| ^ 2 := mul_pow _ _ 2
          _ = (M_c i) ^ 2 * (γ u i) ^ 2 := by rw [sq_abs]
      have hi_le : (γ u i) ^ 2 ≤ ∑ j : Fin n, (γ u j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (γ u j)) (Finset.mem_univ i)
      exact hb_sq.trans (mul_le_mul_of_nonneg_left hi_le (sq_nonneg (M_c i)))
    obtain ⟨_, _, h_strict⟩ := hγ_spec u hu_pos
    have h_prod_sq : u ^ 2 * (u * φ' u) ^ 2 ≤ S_M * (φ u) ^ 2 := by
      have h1 : (u * φ' u) ^ 2 ≤
          (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2) *
            (S_M * (∑ j : Fin n, (γ u j) ^ 2)) :=
        h_cs.trans (mul_le_mul_of_nonneg_left h_coord_sum
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have h2 : u ^ 2 * (u * φ' u) ^ 2 ≤
          S_M * (u ^ 2 * (∑ j : Fin n, (γ u j) ^ 2) *
            (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2)) := by
        calc u ^ 2 * (u * φ' u) ^ 2
            ≤ u ^ 2 * ((∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2) *
                (S_M * (∑ j : Fin n, (γ u j) ^ 2))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
          _ = S_M * (u ^ 2 * (∑ j : Fin n, (γ u j) ^ 2) *
                (∑ i : Fin n, (MvPolynomial.eval (γ u) (MvPolynomial.pderiv i Q₀)) ^ 2)) := by ring
      have hS_nn : 0 ≤ S_M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact h2.trans (mul_le_mul_of_nonneg_left h_strict.le hS_nn)
    have hK_sq : S_M ≤ K ^ 2 := by
      have hS_nn : 0 ≤ S_M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hleK : Real.sqrt S_M ≤ K := by dsimp [K]; linarith
      calc S_M = (Real.sqrt S_M) ^ 2 := (Real.sq_sqrt hS_nn).symm
        _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S_M) hleK 2
    have h_le_K : (u * |u * φ' u|) ^ 2 ≤ (K * |φ u|) ^ 2 := by
      have hlhs : (u * |u * φ' u|) ^ 2 = u ^ 2 * (u * φ' u) ^ 2 := by
        rw [mul_pow, sq_abs]
      have hrhs : (K * |φ u|) ^ 2 = K ^ 2 * (φ u) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [hlhs, hrhs]
      exact h_prod_sq.trans (mul_le_mul_of_nonneg_right hK_sq (sq_nonneg (φ u)))
    have h_abs_le : u * |u * φ' u| ≤ K * |φ u| :=
      (sq_le_sq₀ (mul_nonneg hu_pos.le (abs_nonneg _))
        (mul_nonneg hK_pos.le (abs_nonneg _))).mp h_le_K
    have hφ_pos : 0 < |φ u| := abs_pos.mpr (hφ_ne u hu_pos)
    rw [abs_div, div_le_iff₀ hφ_pos]
    calc |u * φ' u| = (u * |u * φ' u|) / u := by field_simp [hu_pos.ne']
      _ ≤ (K * |φ u|) / u := div_le_div_of_nonneg_right h_abs_le hu_pos.le
      _ = K / u * |φ u| := by ring
  have hlim_zero : Tendsto (fun u ↦ |u * φ' u / φ u|) atTop (nhds 0) := by
    refine squeeze_zero' ((eventually_gt_atTop A₀).mono fun _ _ ↦ abs_nonneg _)
      ((eventually_gt_atTop A₀).mono hlog_bound) ?_
    have hmul0 : Tendsto (fun u : ℝ ↦ K * u⁻¹) atTop (nhds (K * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hmul0
    exact hmul0.congr fun u ↦ (div_eq_mul_inv K u).symm
  have hlim_abs_e : Tendsto (fun u ↦ |u * φ' u / φ u|) atTop (nhds |e_φ|) :=
    (continuous_abs.tendsto e_φ).comp hφ_log
  have he_zero : |e_φ| = 0 := tendsto_nhds_unique hlim_abs_e hlim_zero
  exact he_φ_neg.ne (abs_eq_zero.mp he_zero)

/-- **Bochnak–Łojasiewicz Inequality for Multivariate Polynomials.**
For any multivariate polynomial `Q : MvPolynomial (Fin n) ℝ` and base point
`xBar : EuclideanSpace ℝ (Fin n)`, setting
`T (x : EuclideanSpace ℝ (Fin n)) := MvPolynomial.eval (fun i ↦ x i) Q`, there exist constants
`c₁ > 0` and `δ > 0` such that
`|T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖` for all `x ∈ Metric.closedBall xBar δ`. -/
theorem exists_bochnak_lojasiewicz_mvPolynomial {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    let T : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ x i) Q
    ∃ c₁ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖ := by
  intro T
  let shift : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ X i + C (xBar i)
  let Q₀ : MvPolynomial (Fin n) ℝ := MvPolynomial.bind₁ shift Q - C (T xBar)
  have heval_shift : ∀ y : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval (fun i ↦ y i) (MvPolynomial.bind₁ shift Q) = T (y + xBar) := fun y ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [T]
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      dsimp only [T] at hp hq ⊢
      rw [map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, bind₁_X_right, shift, map_add, eval_X, eval_C]
      dsimp only [T] at hp ⊢
      rw [map_mul, eval_X, hp, PiLp.add_apply]
  have hQ₀_eval : ∀ y : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval (fun i ↦ y i) Q₀ = T (y + xBar) - T xBar := fun y ↦ by
    rw [show Q₀ = MvPolynomial.bind₁ shift Q - C (T xBar) from rfl, map_sub, eval_C,
      heval_shift y]
  have hQ₀_zero : MvPolynomial.eval 0 Q₀ = 0 := by
    have h0 := hQ₀_eval 0
    have hzero : (fun i : Fin n ↦ (0 : EuclideanSpace ℝ (Fin n)) i) = 0 := rfl
    rw [hzero, zero_add, sub_self] at h0
    exact h0
  obtain ⟨c₁, hc₁, δ, hδ, hBL⟩ := bochnak_lojasiewicz_mvPolynomial_at_zero Q₀ hQ₀_zero
  refine ⟨c₁, hc₁, δ, hδ, fun x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := x - xBar
  have hy_norm : ‖y‖ ≤ δ := by simpa [y, dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hy_add : y + xBar = x := sub_add_cancel x xBar
  have hgrad_eq :
      WithLp.toLp 2 (fun i : Fin n ↦ MvPolynomial.eval (fun j ↦ y j) (MvPolynomial.pderiv i Q₀)) =
        gradient T x := by
    have h1 := hasGradientAt_mvPolynomial_euclidean Q₀ y
    have h2 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ T (z + xBar) - T xBar)
        (gradient T x) y := by
      rw [hasGradientAt_iff_isLittleO_nhds_zero]
      have hTx : HasGradientAt T (gradient T x) x :=
        (hasGradientAt_mvPolynomial_euclidean Q x).differentiableAt.hasGradientAt
      rw [hasGradientAt_iff_isLittleO_nhds_zero] at hTx
      refine hTx.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      have hzh : y + h + xBar = x + h := by
        rw [add_right_comm, hy_add]
      rw [hzh, hy_add]
      ring
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ z i) Q₀) =
        fun z : EuclideanSpace ℝ (Fin n) ↦ T (z + xBar) - T xBar := funext hQ₀_eval
    rw [hfun] at h1
    exact h1.unique h2
  have hinst := hBL y hy_norm
  rw [hQ₀_eval y, hy_add, hgrad_eq] at hinst
  exact hinst

/-- **Bochnak–Łojasiewicz Inequality for Continuous Multilinear Sums.**
For any finite sum `T x = ∑ j ∈ Finset.range (r + 1), L j (fun _ ↦ x - xBar)` of continuous
multilinear monomials on `EuclideanSpace ℝ (Fin n)` (such as the `r`-th Taylor polynomial of a
smooth function at `xBar`), there exist `c₁ > 0` and `δ > 0` such that
`|T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖` for all `x ∈ Metric.closedBall xBar δ`. -/
theorem exists_bochnak_lojasiewicz_multilinear_sum {n r : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n))
    (L : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    let T : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ∑ j ∈ Finset.range (r + 1), L j (fun _ : Fin j ↦ x - xBar)
    ∃ c₁ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖ := by
  intro T
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_of_continuousMultilinear_sum (r := r) xBar L
  have hT_eq : T = fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) Q :=
    funext hQ
  rw [hT_eq]
  exact exists_bochnak_lojasiewicz_mvPolynomial Q xBar

/-- **Bochnak–Łojasiewicz Inequality for Homogeneous Multilinear Taylor Sums (`1 ≤ j ≤ r`).**
For any constant `c₀ : ℝ` and finite sum
`T x = c₀ + ∑ j ∈ Finset.Icc 1 r, L j (fun _ ↦ x - xBar)` of continuous multilinear monomials on
`EuclideanSpace ℝ (Fin n)`, there exist `c₁ > 0` and `δ > 0` such that
`|T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖` for all `x ∈ Metric.closedBall xBar δ`. -/
theorem exists_bochnak_lojasiewicz_multilinear_Icc {n r : ℕ}
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (L : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    let T : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ c₀ + ∑ j ∈ Finset.Icc 1 r, L j (fun _ : Fin j ↦ x - xBar)
    ∃ c₁ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |T x - T xBar| ≤ c₁ * ‖x - xBar‖ * ‖gradient T x‖ := by
  intro T
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_of_continuousMultilinear_Icc (r := r) xBar c₀ L
  have hT_eq : T = fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) Q :=
    funext hQ
  rw [hT_eq]
  exact exists_bochnak_lojasiewicz_mvPolynomial Q xBar

end Papers.arxiv_2602_13965

end
