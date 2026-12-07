module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2601_17145.Defs

import PaperLib.Analysis.Matrix.LogDetDivergence.HermitianTrace
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Schatten-Norm Robustness Bounds and Optimal Randomization Designs

Formalizes Section 4.2 (Randomization) and Appendix J.1 of `arXiv:2601.17145v3`:
1. Rank-one Schatten-norm identity and worst-case deterministic bound (Proposition 3).
2. Conjugate Schatten-norm trace duality (Proposition 4, Bhatia Exercise IV.2.12) proved from
   Ruhe's trace inequality and Hölder's inequality, with marginal-variance (Corollary 5),
   Frobenius (Corollary 6), and cluster-design specializations.
3. Strict-convexity uniqueness of the Schatten-`q` minimizer (`q > 1`) for Bernoulli
   randomization (Proposition 7) and balanced complete randomization (Appendix J.1), with
   concrete witnessing probability measures.

## Formalization notes

None in this module (`arXiv:2601.17145v3`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

section Helpers

private lemma max_ge_avg_of_sum_eq {ι : Type*} {s : Finset ι} {f : ι → ℝ} {S M : ℝ}
    (hs : s.Nonempty) (hsum : ∑ i ∈ s, f i = S) (hle : ∀ i ∈ s, f i ≤ M) :
    S / (s.card : ℝ) ≤ M ∧ (M = S / (s.card : ℝ) → ∀ i ∈ s, f i = S / (s.card : ℝ)) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hle_sum : S ≤ (s.card : ℝ) * M := by
    calc S = ∑ i ∈ s, f i := hsum.symm
      _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hle
      _ = (s.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨(div_le_iff₀ hc).mpr (by linarith), fun hM i hi ↦ ?_⟩
  have hdiff : ∑ j ∈ s, (S / (s.card : ℝ) - f j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum,
      mul_div_cancel₀ _ hc.ne', sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    sub_nonneg.mpr (hM ▸ hle j hj)).mp hdiff i hi]

private lemma rpow_sum_min_of_sum_eq {ι : Type*} {s : Finset ι} {f : ι → ℝ} {S p : ℝ}
    (hs : s.Nonempty) (hp : 1 < p) (hf : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i = S) :
    (s.card : ℝ) * (S / (s.card : ℝ)) ^ p ≤ ∑ i ∈ s, (f i) ^ p ∧
      (∑ i ∈ s, (f i) ^ p = (s.card : ℝ) * (S / (s.card : ℝ)) ^ p →
        ∀ i ∈ s, f i = S / (s.card : ℝ)) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have havg : ∑ i ∈ s, (s.card : ℝ)⁻¹ • f i = S / (s.card : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, div_eq_inv_mul]
  have hj := (strictConvexOn_rpow hp).convexOn.map_sum_le (t := s)
    (w := fun _ : ι ↦ (s.card : ℝ)⁻¹) (p := f) (fun _ _ ↦ inv_nonneg.mpr hc.le) hw hf
  rw [havg] at hj; simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  refine ⟨?_, fun hEq i hi ↦ ?_⟩
  · have h := mul_le_mul_of_nonneg_left hj hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
  · have hjeq : (∑ j ∈ s, (s.card : ℝ)⁻¹ • f j) ^ p = ∑ j ∈ s, (s.card : ℝ)⁻¹ • (f j) ^ p := by
      rw [havg]; simp only [smul_eq_mul, ← Finset.mul_sum, hEq, ← mul_assoc,
        inv_mul_cancel₀ hc.ne', one_mul]
    have hiff := ((strictConvexOn_rpow hp).map_sum_eq_iff (t := s)
      (w := fun _ : ι ↦ (s.card : ℝ)⁻¹) (p := f) (fun _ _ ↦ inv_pos.mpr hc) hw hf).mp hjeq
    rw [havg] at hiff; exact hiff i hi

private lemma rpow_one_div_le_and_eq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (hle : a ≤ b) : a ^ (1 / p) ≤ b ^ (1 / p) ∧ (b ^ (1 / p) = a ^ (1 / p) → b = a) := by
  refine ⟨Real.rpow_le_rpow ha hle (by positivity), fun hEq ↦ ?_⟩
  have h := congrArg (fun x : ℝ ↦ x ^ p) hEq
  rwa [← Real.rpow_mul hb, ← Real.rpow_mul ha, one_div_mul_cancel hp.ne',
    Real.rpow_one, Real.rpow_one] at h

private lemma conjugate_exponent_cases {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)]
    (hconj : q⁻¹ + qStar⁻¹ = 1) :
    (q = ⊤ ∧ qStar = 1) ∨ (q = 1 ∧ qStar = ⊤) ∨
      (q ≠ ⊤ ∧ qStar ≠ ⊤ ∧ 1 < q.toReal ∧ 1 < qStar.toReal ∧
        Real.HolderConjugate q.toReal qStar.toReal) := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out; have hqs1 : (1 : ℝ≥0∞) ≤ qStar := Fact.out
  by_cases hqtop : q = ⊤
  · left; rw [hqtop, ENNReal.inv_top, zero_add] at hconj; exact ⟨hqtop, ENNReal.inv_eq_one.mp hconj⟩
  by_cases hqone : q = 1
  · right; left; rw [hqone, inv_one] at hconj
    exact ⟨hqone, ENNReal.inv_eq_zero.mp
      ((ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hconj))⟩
  right; right
  have hqgt : (1 : ℝ≥0∞) < q := lt_of_le_of_ne hq1 (Ne.symm hqone)
  have hqstop : qStar ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.inv_top, add_zero] at hconj; exact hqone (ENNReal.inv_eq_one.mp hconj)
  have hqsone : qStar ≠ 1 := fun h ↦ by
    rw [h, inv_one] at hconj
    exact hqtop (ENNReal.inv_eq_zero.mp
      ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hconj)))
  have hqsgt : (1 : ℝ≥0∞) < qStar := lt_of_le_of_ne hqs1 (Ne.symm hqsone)
  have hqr : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hqgt
  have hqsr : 1 < qStar.toReal := by simpa using ENNReal.toReal_strict_mono hqstop hqsgt
  have hinv : q.toReal⁻¹ + qStar.toReal⁻¹ = 1 := by
    have h3 := congrArg ENNReal.toReal hconj
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (one_pos.trans hqgt).ne')
      (ENNReal.inv_ne_top.mpr (one_pos.trans hqsgt).ne'), ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h3
  exact ⟨hqtop, hqstop, hqr, hqsr, Real.holderConjugate_iff.mpr ⟨hqr, hinv⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectral_theorem_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    star_eq_conjTranspose] using hA.spectral_theorem

private lemma sum_eigenvalues_eq_trace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i : ι, hA.eigenvalues i = A.trace := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues.symm

private lemma sum_eigenvalues₀_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    ∑ k : Fin (Fintype.card ι), f (hA.eigenvalues₀ k) = ∑ i : ι, f (hA.eigenvalues i) :=
  Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) _ _
    fun k ↦ by rw [hA.eigenvalues_apply_equivOfCardEq k]

private lemma trace_mul_spectral_diagonal {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (d : ι → ℝ) :
    (X * ((hX.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal d *
      (hX.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ)).trace = ∑ i, hX.eigenvalues i * d i := by
  have h := PaperLib.Matrix.re_trace_mul_diagonal_same_unitary
    hX.eigenvectorUnitary d hX.eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq, RCLike.re_to_real] at h
  rwa [← spectral_theorem_real hX] at h

private lemma dotProduct_eigenvectorBasis_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    dotProduct (⇑(hA.eigenvectorBasis i)) (⇑(hA.eigenvectorBasis i)) = 1 := by
  have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
  simpa only [dotProduct, sq] using hsq

private lemma sum_f_eigenvalues_conj_diagonal (U : Matrix.unitaryGroup ι ℝ) (d : ι → ℝ)
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hMeq : M = (U : Matrix ι ι ℝ) * Matrix.diagonal d * (U : Matrix ι ι ℝ)ᴴ) (f : ℝ → ℝ) :
    ∑ i : ι, f (hM.eigenvalues i) = ∑ i : ι, f (d i) := by
  have hU : (U : Matrix ι ι ℝ)ᴴ * (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
  have hchar : M.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hMeq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hroots : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hM.roots_charpoly_eq_eigenvalues
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · simpa [RCLike.ofReal_real_eq_id] using h1.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (fun m : Multiset ℝ ↦ (m.map f).sum) hroots

private lemma eigenvalues_le_schattenNorm_top [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (i : ι) : hA.isHermitian.eigenvalues i ≤ matrixSchattenNorm ⊤ A := by
  rw [matrixSchattenNorm_top_of_posSemidef hA]
  simpa [Matrix.IsHermitian.eigenvalues] using
    hA.isHermitian.eigenvalues₀_antitone (a := ⟨0, Fintype.card_pos⟩)
      (b := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i) (Fin.zero_le _)

private lemma matrixSchattenNorm_of_mul_self_eq_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hsq : A * A = c • A) :
    (∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], q ≠ ⊤ →
      matrixSchattenNorm q A = ((A.trace / c) * c ^ q.toReal) ^ (1 / q.toReal)) ∧
    (0 < A.trace → matrixSchattenNorm ⊤ A = c) := by
  have hdich : ∀ i, hA.isHermitian.eigenvalues i = 0 ∨ hA.isHermitian.eigenvalues i = c := fun i ↦
    by
      let v : ι → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
      have hv : A *ᵥ v = hA.isHermitian.eigenvalues i • v :=
        hA.isHermitian.mulVec_eigenvectorBasis i
      have h1 : (A * A) *ᵥ v = (hA.isHermitian.eigenvalues i ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
      have h2 : (A * A) *ᵥ v = (c * hA.isHermitian.eigenvalues i) • v := by
        rw [hsq, Matrix.smul_mulVec, hv, smul_smul]
      have hvne : v ≠ 0 := fun h0 ↦ by
        have := dotProduct_eigenvectorBasis_self hA.isHermitian i; simp [v, h0] at this
      have hcoeff : hA.isHermitian.eigenvalues i ^ 2 = c * hA.isHermitian.eigenvalues i :=
        sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_right
          hvne
      rcases mul_eq_zero.mp (show hA.isHermitian.eigenvalues i *
          (hA.isHermitian.eigenvalues i - c) = 0 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
  let S : Finset ι := Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i = c
  have hcard : (S.card : ℝ) = A.trace / c := by
    have htr : A.trace = (S.card : ℝ) * c := by
      rw [← sum_eigenvalues_eq_trace hA.isHermitian,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i ↦ hA.isHermitian.eigenvalues i = c)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.isHermitian.eigenvalues i = c),
          hA.isHermitian.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (hdich i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h0, add_zero, Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [htr, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨fun {q} _ hq ↦ ?_, fun htr_pos ↦ ?_⟩
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
    rw [matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hq hA, ← hcard]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ hA.isHermitian.eigenvalues i = c)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA.isHermitian.eigenvalues i = c),
        (hA.isHermitian.eigenvalues i) ^ q.toReal = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(hdich i).resolve_right (Finset.mem_filter.mp hi).2, Real.zero_rpow hqpos.ne']
    rw [h0, add_zero, Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]
  · have hSne : S.Nonempty := Finset.card_pos.mp <| by
      have : (0 : ℝ) < S.card := by rw [hcard]; exact div_pos htr_pos hc
      exact_mod_cast this
    obtain ⟨i₁, hi₁⟩ := hSne
    have _ : Nonempty ι := ⟨i₁⟩
    apply le_antisymm
    · rw [matrixSchattenNorm_top_of_posSemidef hA,
        ← hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
      rcases hdich (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
        ⟨0, Fintype.card_pos⟩) with h | h <;> linarith
    · simpa [(Finset.mem_filter.mp hi₁).2] using eigenvalues_le_schattenNorm_top hA i₁

end Helpers

/-! ### 1. Rank-One Schatten Norm Identity and Deterministic Bound -/

section DeterministicBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Trace identity `Tr(X ε εᵀ) = εᵀ X ε` (Section 4.2). -/
theorem trace_mul_vecMulVec_self (X : Matrix ι ι ℝ) (ε : ι → ℝ) :
    (X * Matrix.vecMulVec ε ε).trace = dotProduct ε (X *ᵥ ε) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one Schatten norm identity `‖ε εᵀ‖_q = ‖ε‖₂²` for all `1 ≤ q ≤ ∞` (Section 4.2). -/
theorem matrixSchattenNorm_vecMulVec_self (q : ℝ≥0∞) [Fact (1 ≤ q)] (ε : ι → ℝ) :
    matrixSchattenNorm q (Matrix.vecMulVec ε ε) = dotProduct ε ε := by
  set A : Matrix ι ι ℝ := Matrix.vecMulVec ε ε; set s : ℝ := dotProduct ε ε
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ε i)
  have hA : A.PosSemidef := by
    simpa only [A, star_trivial] using Matrix.posSemidef_vecMulVec_self_star ε
  rcases eq_or_lt_of_le hs_nn with hs0 | hspos
  · have hε0 : ε = 0 := by
      ext i
      have hsum : ∑ j, ε j ^ 2 = 0 := by simpa [s, dotProduct, sq] using hs0.symm
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
    have hA0 : A = 0 := by ext i j; simp [A, hε0]
    rw [hA0, matrixSchattenNorm_zero, ← hs0]
  · have hsq : A * A = s • A := by
      ext i k
      simp only [A, s, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htr : A.trace = s := by
      simp [A, s, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
    have hproj := matrixSchattenNorm_of_mul_self_eq_smul hA hspos hsq
    by_cases hq : q = ⊤
    · subst hq; exact hproj.2 (htr.symm ▸ hspos)
    · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
      rw [hproj.1 hq, htr, div_self hspos.ne', one_mul, ← Real.rpow_mul hspos.le,
        mul_one_div_cancel hqpos.ne', Real.rpow_one]

/-- Upper bound for Proposition 3 (Section 4.2) in quadratic form:
`εᵀ X ε ≤ ‖X‖_∞ κ` whenever `‖ε‖₂² ≤ κ`. -/
theorem det_schatten_bound_quad_le (X : Matrix ι ι ℝ) {ε : ι → ℝ} {κ : ℝ}
    (hε : dotProduct ε ε ≤ κ) :
    dotProduct ε (X *ᵥ ε) ≤ matrixSchattenNorm ⊤ X * κ :=
  (dotProduct_mulVec_le_opNorm X ε).trans
    (mul_le_mul_of_nonneg_left hε (matrixSchattenNorm_nonneg ⊤ X))

/-- Upper bound for Proposition 3 (Section 4.2) in trace form:
`Tr(X ε εᵀ) ≤ ‖X‖_∞ κ` whenever `‖ε‖₂² ≤ κ`. -/
theorem det_schatten_bound_le (X : Matrix ι ι ℝ) {ε : ι → ℝ} {κ : ℝ}
    (hε : dotProduct ε ε ≤ κ) :
    (X * Matrix.vecMulVec ε ε).trace ≤ matrixSchattenNorm ⊤ X * κ := by
  rw [trace_mul_vecMulVec_self]; exact det_schatten_bound_quad_le X hε

/-- Attainment for Proposition 3 (Section 4.2): for PSD `X` and `κ ≥ 0`, scaling the
top unit eigenvector by `√κ` attains `Tr(X ε εᵀ) = ‖X‖_∞ κ`. -/
theorem det_schatten_bound_exists [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ ε : ι → ℝ, dotProduct ε ε ≤ κ ∧
      (X * Matrix.vecMulVec ε ε).trace = matrixSchattenNorm ⊤ X * κ := by
  let i₀ : ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨0, Fintype.card_pos⟩
  refine ⟨Real.sqrt κ • ⇑(hX.isHermitian.eigenvectorBasis i₀), ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_eigenvectorBasis_self hX.isHermitian i₀,
      smul_eq_mul, smul_eq_mul, mul_one, Real.mul_self_sqrt hκ]
  · rw [trace_mul_vecMulVec_self, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      hX.isHermitian.mulVec_eigenvectorBasis i₀, dotProduct_smul,
      dotProduct_eigenvectorBasis_self hX.isHermitian i₀, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, hX.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩,
      ← matrixSchattenNorm_top_of_posSemidef hX]
    calc Real.sqrt κ * (Real.sqrt κ * matrixSchattenNorm ⊤ X)
        = matrixSchattenNorm ⊤ X * (Real.sqrt κ * Real.sqrt κ) := by ring
      _ = matrixSchattenNorm ⊤ X * κ := by rw [Real.mul_self_sqrt hκ]

/-- Proposition 3 (Section 4.2), trace form:
`sup_{‖ε‖₂² ≤ κ} Tr(X ε εᵀ) = ‖X‖_∞ κ`. -/
theorem det_schatten_bound_sSup [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ ε : ι → ℝ, dotProduct ε ε ≤ κ ∧
      r = (X * Matrix.vecMulVec ε ε).trace} = matrixSchattenNorm ⊤ X * κ := by
  obtain ⟨ε, hε, hEq⟩ := det_schatten_bound_exists hX hκ
  refine IsGreatest.csSup_eq ⟨⟨ε, hε, hEq.symm⟩, ?_⟩
  rintro r ⟨ε', hε', rfl⟩; exact det_schatten_bound_le X hε'

/-- Proposition 3 (Section 4.2), quadratic-form and
`λ_max(X)` form: `sup_{‖ε‖₂² ≤ κ} εᵀ X ε = λ_max(X) κ`. -/
theorem det_schatten_bound_quad_sSup [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ ε : ι → ℝ, dotProduct ε ε ≤ κ ∧ r = dotProduct ε (X *ᵥ ε)} =
      hX.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * κ := by
  rw [← matrixSchattenNorm_top_of_posSemidef hX, ← det_schatten_bound_sSup hX hκ]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, trace_mul_vecMulVec_self]

end DeterministicBound

/-! ### 2. General Conjugate Schatten-Norm Trace Duality and Corollaries -/

section GeneralSchattenBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix Hölder / Schatten trace inequality for PSD matrices (Proposition 4, Section 4.2,
upper bound): for conjugate exponents `q⁻¹ + qStar⁻¹ = 1` and PSD `X, S`,
`Tr(X S) ≤ ‖X‖_q ‖S‖_{q*}`. -/
theorem trace_mul_le_schattenNorm_mul {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)]
    (hconj : q⁻¹ + qStar⁻¹ = 1) {X S : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) :
    (X * S).trace ≤ matrixSchattenNorm q X * matrixSchattenNorm qStar S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim X 0]
  have hruhe : ∀ {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef),
      (A * B).trace ≤ ∑ k, hA.isHermitian.eigenvalues₀ k * hB.isHermitian.eigenvalues₀ k :=
    fun hA hB ↦ by simpa only [RCLike.re_to_real] using
      PaperLib.Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul hA.isHermitian hB.isHermitian
  have htop_one : ∀ {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef),
      (A * B).trace ≤ matrixSchattenNorm ⊤ A * matrixSchattenNorm 1 B := fun {A B} hA hB ↦ by
    calc (A * B).trace
        ≤ ∑ k, hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * hB.isHermitian.eigenvalues₀ k :=
          (hruhe hA hB).trans <| Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le k)) (hB.eigenvalues₀_nonneg k)
      _ = matrixSchattenNorm ⊤ A * matrixSchattenNorm 1 B := by
          rw [← Finset.mul_sum, matrixSchattenNorm_top_of_posSemidef hA,
            matrixSchattenNorm_one_of_posSemidef hB,
            sum_eigenvalues₀_eq_sum_eigenvalues hB.isHermitian (fun x ↦ x),
            sum_eigenvalues_eq_trace hB.isHermitian]
  rcases conjugate_exponent_cases hconj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq, hqs, _, _, hpq⟩
  · exact htop_one hX hS
  · rw [Matrix.trace_mul_comm, mul_comm]; exact htop_one hS hX
  · calc (X * S).trace
        ≤ (∑ k, hX.isHermitian.eigenvalues₀ k ^ q.toReal) ^ (1 / q.toReal) *
            (∑ k, hS.isHermitian.eigenvalues₀ k ^ qStar.toReal) ^ (1 / qStar.toReal) :=
          (hruhe hX hS).trans <| Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
            (fun k _ ↦ hX.eigenvalues₀_nonneg k) (fun k _ ↦ hS.eigenvalues₀_nonneg k)
      _ = matrixSchattenNorm q X * matrixSchattenNorm qStar S := by
          rw [matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hq hX,
            matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hqs hS,
            sum_eigenvalues₀_eq_sum_eigenvalues hX.isHermitian (fun x ↦ x ^ q.toReal),
            sum_eigenvalues₀_eq_sum_eigenvalues hS.isHermitian (fun x ↦ x ^ qStar.toReal)]

/-- Attainment for Proposition 4 (Section 4.2): for PSD `X`, `κ ≥ 0`, and
conjugate exponents `q⁻¹ + qStar⁻¹ = 1`, there exists PSD `S` with `‖S‖_{q*} ≤ κ` and
`Tr(X S) = ‖X‖_q κ`. -/
theorem general_schatten_p_bound_exists [Nonempty ι] {q qStar : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm qStar S ≤ κ ∧
      (X * S).trace = matrixSchattenNorm q X * κ := by
  by_cases hX0 : X = 0
  · exact ⟨0, Matrix.PosSemidef.zero, by simpa [matrixSchattenNorm_zero] using hκ, by simp [hX0]⟩
  by_cases hκ0 : κ = 0
  · exact ⟨0, Matrix.PosSemidef.zero, by simp [hκ0], by simp [hκ0]⟩
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  rcases conjugate_exponent_cases hconj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq, hqs, hqr, hqsr, hpq⟩
  · obtain ⟨ε, hε, htr⟩ := det_schatten_bound_exists hX hκ
    exact ⟨Matrix.vecMulVec ε ε, by simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star ε, by rwa [matrixSchattenNorm_vecMulVec_self], htr⟩
  · refine ⟨κ • (1 : Matrix ι ι ℝ), Matrix.PosSemidef.one.smul hκ, ?_, ?_⟩
    · rw [matrixSchattenNorm_smul, matrixSchattenNorm_top_one_matrix, abs_of_nonneg hκ, mul_one]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        matrixSchattenNorm_one_of_posSemidef hX, mul_comm]
  · set p : ℝ := q.toReal; set pStar : ℝ := qStar.toReal; set α : ℝ := matrixSchattenNorm q X
    have hαpos : 0 < α := lt_of_le_of_ne (matrixSchattenNorm_nonneg q X)
      (Ne.symm (mt (matrixSchattenNorm_eq_zero_iff q).mp hX0))
    have hp0 : 0 < p := by linarith
    have hps0 : 0 < pStar := by linarith
    have hconj_mul : (p - 1) * pStar = p := by
      have hinv := (Real.holderConjugate_iff.mp hpq).2
      field_simp [hp0.ne', hps0.ne'] at hinv; linarith
    have hsum_pow : ∑ i : ι, (hX.isHermitian.eigenvalues i) ^ p = α ^ p := by
      have hnn : 0 ≤ ∑ i : ι, (hX.isHermitian.eigenvalues i) ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hX.eigenvalues_nonneg i) p
      rw [show α = (∑ i, (hX.isHermitian.eigenvalues i) ^ p) ^ (1 / p) from
        matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hq hX, ← Real.rpow_mul hnn,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    set c : ℝ := κ / α ^ (p - 1)
    have hcpos : 0 < c := div_pos hκpos (Real.rpow_pos_of_pos hαpos (p - 1))
    let d : ι → ℝ := fun i ↦ c * (hX.isHermitian.eigenvalues i) ^ (p - 1)
    let U : Matrix.unitaryGroup ι ℝ := hX.isHermitian.eigenvectorUnitary
    let S : Matrix ι ι ℝ := (U : Matrix ι ι ℝ) * Matrix.diagonal d * (U : Matrix ι ι ℝ)ᴴ
    have hS : S.PosSemidef := by
      have hd : ∀ i, 0 ≤ d i := fun i ↦
        mul_nonneg hcpos.le (Real.rpow_nonneg (hX.eigenvalues_nonneg i) (p - 1))
      simpa only [S, Matrix.conjTranspose_conjTranspose] using
        (Matrix.posSemidef_diagonal_iff.mpr hd).conjTranspose_mul_mul_same (U : Matrix ι ι ℝ)ᴴ
    refine ⟨S, hS, ?_, ?_⟩
    · rw [matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hqs hS,
        sum_f_eigenvalues_conj_diagonal U d hS.isHermitian rfl (fun x ↦ x ^ pStar)]
      have hsum_d : ∑ i : ι, (d i) ^ pStar = κ ^ pStar := by
        calc ∑ i : ι, (c * (hX.isHermitian.eigenvalues i) ^ (p - 1)) ^ pStar
            = c ^ pStar * ∑ i : ι, (hX.isHermitian.eigenvalues i) ^ p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg (hX.eigenvalues_nonneg i) (p - 1)),
                ← Real.rpow_mul (hX.eigenvalues_nonneg i), hconj_mul]
          _ = κ ^ pStar / α ^ p * α ^ p := by
              rw [hsum_pow, Real.div_rpow hκpos.le (Real.rpow_nonneg hαpos.le _),
                ← Real.rpow_mul hαpos.le, hconj_mul]
          _ = κ ^ pStar := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hαpos p).ne'
      rw [hsum_d, ← Real.rpow_mul hκpos.le, mul_one_div_cancel hps0.ne', Real.rpow_one]
    · rw [trace_mul_spectral_diagonal hX.isHermitian d]
      have hsum_tr : ∑ i : ι, hX.isHermitian.eigenvalues i * d i = c * α ^ p := by
        rw [← hsum_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hX.eigenvalues_nonneg i) with h0 | hpos
        · simp only [d, ← h0, Real.zero_rpow hp0.ne']; ring
        · simp only [d]
          calc hX.isHermitian.eigenvalues i * (c * (hX.isHermitian.eigenvalues i) ^ (p - 1))
              = c * ((hX.isHermitian.eigenvalues i) ^ (1 : ℝ) *
                  (hX.isHermitian.eigenvalues i) ^ (p - 1)) := by rw [Real.rpow_one]; ring
            _ = c * (hX.isHermitian.eigenvalues i) ^ p := by
                rw [← Real.rpow_add hpos, add_sub_cancel]
      have hαsplit : α ^ p = α * α ^ (p - 1) := by
        calc α ^ p = α ^ (1 + (p - 1)) := by ring_nf
          _ = α ^ (1 : ℝ) * α ^ (p - 1) := Real.rpow_add hαpos 1 (p - 1)
          _ = α * α ^ (p - 1) := by rw [Real.rpow_one]
      rw [hsum_tr, hαsplit]; simp only [c]
      field_simp [(Real.rpow_pos_of_pos hαpos (p - 1)).ne']

/-- Proposition 4 (Section 4.2, Bhatia Exercise IV.2.12):
`sup_{S ⪰ 0, ‖S‖_{q*} ≤ κ} Tr(X S) = ‖X‖_q κ`. -/
theorem general_schatten_p_bound_sSup [Nonempty ι] {q qStar : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm qStar S ≤ κ ∧
      r = (X * S).trace} = matrixSchattenNorm q X * κ := by
  obtain ⟨S, hS, hnorm, htr⟩ := general_schatten_p_bound_exists hconj hX hκ
  refine IsGreatest.csSup_eq ⟨⟨S, hS, hnorm, htr.symm⟩, ?_⟩
  rintro r ⟨S', hS', hnorm', rfl⟩
  exact (trace_mul_le_schattenNorm_mul hconj hX hS').trans
    (mul_le_mul_of_nonneg_left hnorm' (matrixSchattenNorm_nonneg q X))

/-- Corollary 5 (Section 4.2), operator-norm form:
`sup_{S ⪰ 0, ‖S‖₁ ≤ κ} Tr(X S) = ‖X‖_∞ κ`. -/
theorem variance_schatten_bound_sSup [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm 1 S ≤ κ ∧
      r = (X * S).trace} = matrixSchattenNorm ⊤ X * κ :=
  general_schatten_p_bound_sSup (q := ⊤) (qStar := 1) (by simp) hX hκ

/-- Corollary 5 (Section 4.2), `λ_max(X)` form:
`sup_{S ⪰ 0, ‖S‖₁ ≤ κ} Tr(X S) = λ_max(X) κ`. -/
theorem variance_schatten_bound [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm 1 S ≤ κ ∧
      r = (X * S).trace} = hX.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * κ := by
  rw [variance_schatten_bound_sSup hX hκ, matrixSchattenNorm_top_of_posSemidef hX]

/-- For a symmetric real matrix `X`, `Tr(X²) = ∑ i, λ_i(X)²`. -/
theorem trace_sq_eq_sum_sq_eigenvalues {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    (X * X).trace = ∑ i : ι, (hX.eigenvalues i) ^ 2 := by
  have h := trace_mul_spectral_diagonal hX hX.eigenvalues
  rw [← spectral_theorem_real hX] at h; simpa only [sq] using h

/-- Corollary 6 (Section 4.2), Part 1:
`sup_{S ⪰ 0, ‖S‖₂ ≤ κ} Tr(X S) = κ ‖X‖₂`. -/
theorem covariance_schatten_bound_one [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm 2 S ≤ κ ∧
      r = (X * S).trace} = κ * matrixSchattenNorm 2 X := by
  have hconj : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [general_schatten_p_bound_sSup hconj hX hκ, mul_comm]

/-- Equivalent `√Tr(X²)` and `√(∑ λ_i²)` forms for `covariance_schatten_bound_one`
(Corollary 6, Section 4.2). -/
theorem covariance_schatten_bound_one_forms {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (κ : ℝ) :
    κ * matrixSchattenNorm 2 X = κ * Real.sqrt (X * X).trace ∧
      κ * Real.sqrt (X * X).trace = κ * Real.sqrt (∑ i, (hX.isHermitian.eigenvalues i) ^ 2) :=
  ⟨by rw [matrixSchattenNorm_two_of_isHermitian hX.isHermitian],
    by rw [trace_sq_eq_sum_sq_eigenvalues hX.isHermitian]⟩

/-- Corollary 6 (Section 4.2), Part 2:
`sup_{S ⪰ 0, ‖S‖₂ ≤ κ ‖X‖₂} Tr(X S) = κ Tr(X²)`. -/
theorem covariance_schatten_bound_two [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      matrixSchattenNorm 2 S ≤ κ * matrixSchattenNorm 2 X ∧
      r = (X * S).trace} = κ * (X * X).trace := by
  rw [covariance_schatten_bound_one hX (mul_nonneg hκ (matrixSchattenNorm_nonneg 2 X)),
    mul_assoc, ← sq, matrixSchattenNorm_two_sq_of_isHermitian hX.isHermitian]

/-- Eigenvalue-sum form of Corollary 6 (Section 4.2), Part 2:
`sup_{S ⪰ 0, ‖S‖₂ ≤ κ ‖X‖₂} Tr(X S) = κ ∑ i, λ_i(X)²`. -/
theorem covariance_schatten_bound_two_eigenvalues [Nonempty ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      matrixSchattenNorm 2 S ≤ κ * matrixSchattenNorm 2 X ∧
      r = (X * S).trace} = κ * ∑ i, (hX.isHermitian.eigenvalues i) ^ 2 := by
  rw [covariance_schatten_bound_two hX hκ, trace_sq_eq_sum_sq_eigenvalues hX.isHermitian]

omit [DecidableEq ι] in
/-- Cluster-level Bernoulli block-matrix trace identity (Section 4.2):
for `X_{ij} = 1[cluster i = cluster j]`, `Tr(X²) = ∑_c |C_c|²`. -/
theorem cluster_design_trace_sq {κ_c : Type*} [Fintype κ_c] [DecidableEq κ_c]
    (cluster : ι → κ_c) :
    let X : Matrix ι ι ℝ := Matrix.of fun i j ↦ if cluster i = cluster j then (1 : ℝ) else 0
    (X * X).trace = ∑ c : κ_c, ((Finset.univ.filter fun i ↦ cluster i = c).card : ℝ) ^ 2 := by
  intro X
  have htr : (X * X).trace =
      ∑ i : ι, ((Finset.univ.filter fun j ↦ cluster j = cluster i).card : ℝ) := by
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j : ι, (if cluster i = cluster j then (1 : ℝ) else 0) *
        (if cluster j = cluster i then (1 : ℝ) else 0) =
        if cluster j = cluster i then (1 : ℝ) else 0 := fun j ↦ by
      by_cases h : cluster j = cluster i <;> simp [h, Ne.symm]
    simp_rw [hinner, Finset.sum_boole]
  rw [htr, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset κ_c))
    (g := cluster) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  calc ∑ i ∈ Finset.univ.filter (fun i ↦ cluster i = c),
        ((Finset.univ.filter fun j ↦ cluster j = cluster i).card : ℝ)
      = ∑ _i ∈ Finset.univ.filter (fun i ↦ cluster i = c),
        ((Finset.univ.filter fun j ↦ cluster j = c).card : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ((Finset.univ.filter fun i ↦ cluster i = c).card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, sq]

/-- Opposite endpoint (`q* = ∞`, `q = 1`, Section 4.2):
`sup_{S ⪰ 0, ‖S‖_∞ ≤ κ} Tr(X S) = κ Tr(X)`. -/
theorem independent_schatten_bound_sSup [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm ⊤ S ≤ κ ∧
      r = (X * S).trace} = κ * X.trace := by
  rw [general_schatten_p_bound_sSup (q := 1) (qStar := ⊤) (by simp) hX hκ,
    matrixSchattenNorm_one_of_posSemidef hX, mul_comm]

/-- Design-invariance at `q* = ∞` (Section 4.2): for any unit-diagonal PSD matrix `X`,
`sup_{S ⪰ 0, ‖S‖_∞ ≤ κ} Tr(X S) = κ n`, independent of `X`. -/
theorem independent_schatten_bound_diag_one [Nonempty ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ i, X i i = 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    sSup {r : ℝ | ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ matrixSchattenNorm ⊤ S ≤ κ ∧
      r = (X * S).trace} = κ * (Fintype.card ι : ℝ) := by
  rw [independent_schatten_bound_sSup hX hκ]
  simp [Matrix.trace, Matrix.diag_apply, hdiag]

end GeneralSchattenBound

/-! ### 3. Schatten-Norm Minimization for Bernoulli Randomization -/

section BernoulliMinimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma schattenNorm_one_le_and_eq_of_diag_one [Nonempty ι] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q (1 : Matrix ι ι ℝ) ≤ matrixSchattenNorm q X ∧
      (matrixSchattenNorm q X = matrixSchattenNorm q (1 : Matrix ι ι ℝ) → X = 1) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, hX.isHermitian.eigenvalues i = (Fintype.card ι : ℝ) := by
    rw [sum_eigenvalues_eq_trace hX.isHermitian]; simp [Matrix.trace, Matrix.diag_apply, hdiag]
  have havg1 : (Fintype.card ι : ℝ) / ((Finset.univ : Finset ι).card : ℝ) = 1 := by
    rw [Finset.card_univ, div_self hn_pos.ne']
  have hfrom_all : (∀ i : ι, hX.isHermitian.eigenvalues i = 1) → X = 1 := fun hall ↦ by
    have hdiag1 : Matrix.diagonal hX.isHermitian.eigenvalues = (1 : Matrix ι ι ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hall]
    rw [spectral_theorem_real hX.isHermitian, hdiag1, Matrix.mul_one]
    exact Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  by_cases hqtop : q = ⊤
  · subst hqtop
    have hm := max_ge_avg_of_sum_eq Finset.univ_nonempty hsum
      (fun i _ ↦ eigenvalues_le_schattenNorm_top hX i)
    rw [havg1] at hm; rw [matrixSchattenNorm_top_one_matrix]
    exact ⟨hm.1, fun hEq ↦ hfrom_all fun i ↦ hm.2 hEq i (Finset.mem_univ i)⟩
  · have hp : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq
    have hr := rpow_sum_min_of_sum_eq Finset.univ_nonempty hp
      (fun i _ ↦ hX.eigenvalues_nonneg i) hsum
    rw [havg1, Finset.card_univ, Real.one_rpow, mul_one] at hr
    rw [matrixSchattenNorm_one_matrix hqtop,
      matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hqtop hX]
    have hpow := rpow_one_div_le_and_eq (p := q.toReal) hn_pos.le
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hX.eigenvalues_nonneg j) q.toReal)
      (by linarith) hr.1
    exact ⟨hpow.1, fun hEq ↦ hfrom_all fun i ↦ hr.2 (hpow.2 hEq) i (Finset.mem_univ i)⟩

/-- Proposition 7 (Section 4.2 and Appendix J.1), inequality:
for `q > 1`, `‖I‖_q ≤ ‖X‖_q` for every PSD matrix `X` with unit diagonal. -/
theorem schattenNorm_one_le_of_diag_one [Nonempty ι] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q (1 : Matrix ι ι ℝ) ≤ matrixSchattenNorm q X :=
  (schattenNorm_one_le_and_eq_of_diag_one hq hX hdiag).1

/-- Proposition 7 (Section 4.2 and Appendix J.1), uniqueness:
for `q > 1` and PSD `X` with unit diagonal, `‖X‖_q = ‖I‖_q ↔ X = I`. -/
theorem schattenNorm_eq_one_iff_of_diag_one [Nonempty ι] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q X = matrixSchattenNorm q (1 : Matrix ι ι ℝ) ↔ X = 1 :=
  ⟨(schattenNorm_one_le_and_eq_of_diag_one hq hX hdiag).2, fun h ↦ by rw [h]⟩

omit [Fintype ι] in
/-- Covariance matrix of a Bernoulli randomization design (Appendix J.1):
if `r ∈ {-1, 1}ⁿ` has mean `2p - 1` and zero off-diagonal covariances, `Cov(r) = 4p(1-p) I`. -/
theorem bernoulliDesign_covMatrix_eq [Finite ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} {r : Ω → ι → ℝ}
    (hr : ∀ ω, IsRademacherVec (r ω)) (hmeas : ∀ i, Measurable (fun ω ↦ r ω i))
    (hmean : ∀ i, ∫ ω, r ω i ∂P = 2 * p - 1)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (r ω i - (2 * p - 1)) * (r ω j - (2 * p - 1)) ∂P = 0) :
    designCovMatrix P r = (4 * p * (1 - p)) • (1 : Matrix ι ι ℝ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hr_meas : Measurable (fun ω ↦ WithLp.toLp 2 (r ω)) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp (Measurable.of_eval hmeas)
  ext i j
  rw [designCovMatrix_apply hr_meas.aemeasurable i j, covariance, hmean i, hmean j,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]
    have hint : Integrable (fun ω ↦ r ω i) P :=
      Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rcases hr ω i with h | h <;> simp [h])
    have hpt : ∀ ω, (r ω i - (2 * p - 1)) * (r ω i - (2 * p - 1)) =
        (1 + (2 * p - 1) ^ 2) + (-(2 * (2 * p - 1))) * r ω i := fun ω ↦ by
      rcases hr ω i with h | h <;> rw [h] <;> ring
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean i]; ring
  · rw [Matrix.one_apply_ne hij, mul_zero]; exact hcov i j hij

/-- Proposition 7 (Section 4.2 and Appendix J.1): for `p ∈ (0, 1)` and
`q > 1`, `(1 / (4p(1-p))) Cov(r)` uniquely minimizes `‖X‖_q` over unit-diagonal PSD matrices. -/
theorem bernoulliDesign_unique_minimizer [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : Ω → ι → ℝ} (hr : ∀ ω, IsRademacherVec (r ω)) (hmeas : ∀ i, Measurable (fun ω ↦ r ω i))
    (hmean : ∀ i, ∫ ω, r ω i ∂P = 2 * p - 1)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (r ω i - (2 * p - 1)) * (r ω j - (2 * p - 1)) ∂P = 0)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    let Xstar : Matrix ι ι ℝ := (1 / (4 * p * (1 - p))) • designCovMatrix P r
    matrixSchattenNorm q Xstar ≤ matrixSchattenNorm q X ∧
      (matrixSchattenNorm q X = matrixSchattenNorm q Xstar ↔ X = Xstar) := by
  intro Xstar
  have hXstar : Xstar = 1 := by
    simp only [Xstar, bernoulliDesign_covMatrix_eq hr hmeas hmean hcov, smul_smul,
      one_div_mul_cancel (by nlinarith : 4 * p * (1 - p) ≠ 0), one_smul]
  rw [hXstar]
  exact ⟨schattenNorm_one_le_of_diag_one hq hX hdiag,
    schattenNorm_eq_one_iff_of_diag_one hq hX hdiag⟩

/-- Product Bernoulli PMF on `ι → Bool` with treatment probability `p ∈ [0, 1]`. -/
@[expose] def bernoulliDesignPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF (ι → Bool) :=
  PMF.ofFintype (fun ω ↦ ∏ i : ι, ENNReal.ofReal (cond (ω i) p (1 - p))) <| by
    rw [← Fintype.prod_sum fun _ (b : Bool) ↦ ENNReal.ofReal (cond b p (1 - p))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Product Bernoulli randomization probability measure on `ι → Bool` for `p ∈ [0, 1]`. -/
@[expose] def bernoulliDesignMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Measure (ι → Bool) :=
  (bernoulliDesignPMF p hp).toMeasure

/-- Canonical Rademacher assignment `ω ↦ (if ω i then 1 else -1)` on `ι → Bool`. -/
@[expose] def bernoulliDesignRademacher (ω : ι → Bool) : ι → ℝ := fun i ↦ if ω i then 1 else -1

/-- `bernoulliDesignMeasure p hp` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliDesignMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliDesignMeasure (ι := ι) p hp) :=
  PMF.toMeasure.isProbabilityMeasure (bernoulliDesignPMF p hp)

/-- Product-function expectation formula under `bernoulliDesignMeasure p hp`. -/
theorem integral_prod_bernoulliDesignMeasure (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (g : ι → Bool → ℝ) :
    ∫ ω : ι → Bool, (∏ i : ι, g i (ω i)) ∂(bernoulliDesignMeasure p hp) =
      ∏ i : ι, (p * g i true + (1 - p) * g i false) := by
  rw [bernoulliDesignMeasure, PMF.integral_eq_sum]
  have hterm : ∀ ω : ι → Bool,
      ((bernoulliDesignPMF p hp ω).toReal • ∏ i : ι, g i (ω i)) =
        ∏ i : ι, (cond (ω i) p (1 - p) * g i (ω i)) := fun ω ↦ by
    simp only [bernoulliDesignPMF, PMF.ofFintype_apply, smul_eq_mul, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ω i <;> simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1]
  simp_rw [hterm]; rw [← Fintype.prod_sum fun i (b : Bool) ↦ cond b p (1 - p) * g i b]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Explicit Bernoulli measure witnesses all hypotheses of `bernoulliDesign_covMatrix_eq`
and yields `designCovMatrix = 4p(1-p) I`. -/
theorem bernoulliDesignMeasure_properties (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ ω : ι → Bool, IsRademacherVec (bernoulliDesignRademacher ω)) ∧
    (∀ i : ι, Measurable (fun ω : ι → Bool ↦ bernoulliDesignRademacher ω i)) ∧
    (∀ i : ι, ∫ ω, bernoulliDesignRademacher ω i ∂(bernoulliDesignMeasure p hp) = 2 * p - 1) ∧
    (∀ i j : ι, i ≠ j →
      ∫ ω, (bernoulliDesignRademacher ω i - (2 * p - 1)) *
        (bernoulliDesignRademacher ω j - (2 * p - 1)) ∂(bernoulliDesignMeasure p hp) = 0) ∧
    designCovMatrix (bernoulliDesignMeasure p hp) bernoulliDesignRademacher =
      (4 * p * (1 - p)) • (1 : Matrix ι ι ℝ) := by
  have hrad : ∀ ω : ι → Bool, IsRademacherVec (bernoulliDesignRademacher ω) := fun ω i ↦ by
    cases h : ω i <;> simp [bernoulliDesignRademacher, h]
  have hmeas : ∀ i : ι, Measurable (fun ω : ι → Bool ↦ bernoulliDesignRademacher ω i) :=
    fun _ ↦ Measurable.of_discrete
  have hmean : ∀ i : ι,
      ∫ ω, bernoulliDesignRademacher ω i ∂(bernoulliDesignMeasure p hp) = 2 * p - 1 := fun i ↦ by
    let g : ι → Bool → ℝ := fun k b ↦ if k = i then (if b then 1 else -1) else 1
    have hEq : (fun ω : ι → Bool ↦ bernoulliDesignRademacher ω i) = fun ω ↦ ∏ k, g k (ω k) := by
      ext ω; simp [g, bernoulliDesignRademacher]
    rw [hEq, integral_prod_bernoulliDesignMeasure, Finset.prod_eq_single i]
    · simp [g]; ring
    · intro k _ hk; simp [g, hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcov : ∀ i j : ι, i ≠ j →
      ∫ ω, (bernoulliDesignRademacher ω i - (2 * p - 1)) *
        (bernoulliDesignRademacher ω j - (2 * p - 1)) ∂(bernoulliDesignMeasure p hp) = 0 := by
    intro i j hij
    let g : ι → Bool → ℝ := fun k b ↦
      if k = i ∨ k = j then ((if b then 1 else -1) - (2 * p - 1)) else 1
    have hEq : (fun ω : ι → Bool ↦ (bernoulliDesignRademacher ω i - (2 * p - 1)) *
        (bernoulliDesignRademacher ω j - (2 * p - 1))) = fun ω ↦ ∏ k, g k (ω k) := by
      ext ω
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (ω k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
      simp [g, bernoulliDesignRademacher, hrest]
    rw [hEq, integral_prod_bernoulliDesignMeasure]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [g]; ring
  have _ := isProbabilityMeasure_bernoulliDesignMeasure (ι := ι) p hp
  exact ⟨hrad, hmeas, hmean, hcov, bernoulliDesign_covMatrix_eq hrad hmeas hmean hcov⟩

end BernoulliMinimization

/-! ### 4. Schatten-Norm Minimization for Complete Randomization -/

section CompleteMinimization

/-- Covariance matrix of balanced complete randomization:
`X* = (n / (n - 1)) I - (1 / (n - 1)) 1 1ᵀ`. -/
@[expose] def completeCovMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • (1 : Matrix ι ι ℝ) -
    (1 / ((Fintype.card ι : ℝ) - 1)) • onesMatrix ι

/-- Finset of balanced Boolean assignments with exactly `card ι / 2` treated (`true`) units. -/
@[expose] def balancedBoolFinset (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → Bool) :=
  Finset.univ.filter fun ω ↦ (Finset.univ.filter fun i ↦ ω i = true).card = Fintype.card ι / 2

/-- `balancedBoolFinset ι` is always nonempty. -/
theorem balancedBoolFinset_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (balancedBoolFinset ι).Nonempty := by
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι / 2) (by rw [Finset.card_univ]; exact Nat.div_le_self _ _)
  refine ⟨fun i ↦ decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [show (Finset.univ.filter fun i : ι ↦ decide (i ∈ S) = true) = S by ext i; simp, hScard]

/-- Uniform PMF on the subtype of balanced Boolean assignments `balancedBoolFinset ι`. -/
@[expose] def completeRandomizationPMF (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PMF {ω : ι → Bool // ω ∈ balancedBoolFinset ι} :=
  PMF.ofFintype (fun _ ↦ ((balancedBoolFinset ι).card : ℝ≥0∞)⁻¹) <| by
    have hpos : 0 < (balancedBoolFinset ι).card := balancedBoolFinset_nonempty.card_pos
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)]

/-- Uniform balanced complete randomization probability measure on balanced assignments. -/
@[expose] def completeRandomizationMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure {ω : ι → Bool // ω ∈ balancedBoolFinset ι} :=
  (completeRandomizationPMF ι).toMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal entries of `completeCovMatrix ι` equal `1` whenever `2 ≤ card ι`. -/
theorem completeCovMatrix_diag (hn : 2 ≤ Fintype.card ι) (i : ι) :
    completeCovMatrix ι i i = 1 := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  simp only [completeCovMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    onesMatrix_apply, smul_eq_mul, mul_one]
  field_simp [show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]

/-- Off-diagonal entries of `completeCovMatrix ι` equal `-1 / (n - 1)`. -/
theorem completeCovMatrix_offDiag {i j : ι} (hij : i ≠ j) :
    completeCovMatrix ι i j = -(1 / ((Fintype.card ι : ℝ) - 1)) := by
  simp [completeCovMatrix, Matrix.one_apply_ne hij, onesMatrix_apply]

/-- `completeCovMatrix ι` annihilates the constant all-ones vector. -/
theorem completeCovMatrix_mulVec_one (hn : 2 ≤ Fintype.card ι) :
    completeCovMatrix ι *ᵥ onesVec ι = 0 := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  rw [completeCovMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
    onesMatrix_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]; ring

private lemma completeCovMatrix_mul_self (hn : 2 ≤ Fintype.card ι) :
    completeCovMatrix ι * completeCovMatrix ι =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • completeCovMatrix ι := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hJJ : onesMatrix ι * onesMatrix ι = (Fintype.card ι : ℝ) • onesMatrix ι := by
    ext i j; simp [Matrix.mul_apply, onesMatrix_apply, Finset.sum_const, nsmul_eq_mul]
  ext i j
  simp only [completeCovMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    onesMatrix_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> field_simp [hn1] <;> ring

/-- `completeCovMatrix ι` is positive semidefinite whenever `2 ≤ card ι`. -/
theorem posSemidef_completeCovMatrix (hn : 2 ≤ Fintype.card ι) :
    (completeCovMatrix ι).PosSemidef := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hc_pos : 0 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have hsym : (completeCovMatrix ι)ᴴ = completeCovMatrix ι := by
    ext i j; simp [completeCovMatrix, Matrix.one_apply, onesMatrix_apply, eq_comm]
  have hsq : ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1))⁻¹ •
      ((completeCovMatrix ι)ᴴ * completeCovMatrix ι) = completeCovMatrix ι := by
    rw [hsym, completeCovMatrix_mul_self hn, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [← hsq]
  exact (Matrix.posSemidef_conjTranspose_mul_self (completeCovMatrix ι)).smul
    (inv_nonneg.mpr hc_pos.le)

/-- Operator norm of `completeCovMatrix ι` is `n / (n - 1)`. -/
theorem matrixSchattenNorm_completeCovMatrix_top (hn : 2 ≤ Fintype.card ι) :
    matrixSchattenNorm ⊤ (completeCovMatrix ι) =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have htr : (completeCovMatrix ι).trace = (Fintype.card ι : ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply, completeCovMatrix_diag hn]
  exact (matrixSchattenNorm_of_mul_self_eq_smul (posSemidef_completeCovMatrix hn)
    (div_pos (by linarith) (by linarith)) (completeCovMatrix_mul_self hn)).2 (by linarith)

/-- Finite Schatten `q`-norm of `completeCovMatrix ι`:
`‖X*‖_q = ((n - 1) * (n / (n - 1))^q)^(1/q)`. -/
theorem matrixSchattenNorm_completeCovMatrix_of_ne_top (hn : 2 ≤ Fintype.card ι)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    matrixSchattenNorm q (completeCovMatrix ι) =
      (((Fintype.card ι : ℝ) - 1) *
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) ^ q.toReal) ^ (1 / q.toReal) := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have htr : (completeCovMatrix ι).trace = (Fintype.card ι : ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply, completeCovMatrix_diag hn]
  rw [(matrixSchattenNorm_of_mul_self_eq_smul (posSemidef_completeCovMatrix hn)
    (div_pos (by linarith) (by linarith)) (completeCovMatrix_mul_self hn)).1 hq, htr]
  congr 2; field_simp [show (Fintype.card ι : ℝ) ≠ 0 by linarith]

private lemma schattenNorm_completeCovMatrix_le_and_eq (hn : 2 ≤ Fintype.card ι) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hX1 : X *ᵥ onesVec ι = 0) (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q (completeCovMatrix ι) ≤ matrixSchattenNorm q X ∧
      (matrixSchattenNorm q X = matrixSchattenNorm q (completeCovMatrix ι) →
        X = completeCovMatrix ι) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ); set c : ℝ := n / (n - 1)
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hc_pos : 0 < c := div_pos hn_pos hn1_pos
  let U : Matrix.unitaryGroup ι ℝ := hX.isHermitian.eigenvectorUnitary
  let y : ι → ℝ := (U : Matrix ι ι ℝ)ᴴ *ᵥ onesVec ι
  have hU1 : (U : Matrix ι ι ℝ)ᴴ * (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
  have hU2 : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hprod : ∀ i : ι, hX.isHermitian.eigenvalues i * y i = 0 := by
    have hdy : Matrix.diagonal hX.isHermitian.eigenvalues *ᵥ y = 0 := by
      calc Matrix.diagonal hX.isHermitian.eigenvalues *ᵥ y
          = ((U : Matrix ι ι ℝ)ᴴ * X) *ᵥ onesVec ι := by
            rw [Matrix.mulVec_mulVec]; conv_rhs => rw [spectral_theorem_real hX.isHermitian]
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
        _ = (U : Matrix ι ι ℝ)ᴴ *ᵥ (X *ᵥ onesVec ι) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hX1, Matrix.mulVec_zero]
    exact fun i ↦ by simpa [Matrix.mulVec_diagonal] using congrFun hdy i
  obtain ⟨i₀, hyi₀⟩ : ∃ i₀ : ι, y i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : onesVec ι = 0 := by
      calc onesVec ι = (U : Matrix ι ι ℝ) *ᵥ y := by
            rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
        _ = 0 := by rw [show y = 0 from funext hall, Matrix.mulVec_zero]
    obtain ⟨j⟩ := hne; have := congrFun h1 j; simp [onesVec_apply] at this
  have hi₀ : hX.isHermitian.eigenvalues i₀ = 0 := (mul_eq_zero.mp (hprod i₀)).resolve_right hyi₀
  have htr : ∑ i : ι, hX.isHermitian.eigenvalues i = n := by
    rw [sum_eigenvalues_eq_trace hX.isHermitian]; simp [n, Matrix.trace, Matrix.diag_apply, hdiag]
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have hs_ne : (Finset.univ.erase i₀).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega)
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, hX.isHermitian.eigenvalues i = n := by
    linarith [Finset.add_sum_erase Finset.univ hX.isHermitian.eigenvalues (Finset.mem_univ i₀)]
  have hfrom_other : (∀ i ∈ Finset.univ.erase i₀, hX.isHermitian.eigenvalues i = c) →
      X = completeCovMatrix ι := fun hother ↦ by
    let u₀ : ι → ℝ := ⇑(hX.isHermitian.eigenvectorBasis i₀)
    have hy_single : y = y i₀ • Pi.single i₀ 1 := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp
      · have hci := hother i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        simp [(mul_eq_zero.mp (by rw [← hci]; exact hprod i)).resolve_left hc_pos.ne',
          Pi.single_eq_of_ne hi]
    have h1_eq : onesVec ι = y i₀ • u₀ := by
      calc onesVec ι = (U : Matrix ι ι ℝ) *ᵥ y := by
            rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
        _ = (U : Matrix ι ι ℝ) *ᵥ (y i₀ • Pi.single i₀ 1) := by conv_lhs => rw [hy_single]
        _ = y i₀ • u₀ := by rw [Matrix.mulVec_smul, hX.isHermitian.eigenvectorUnitary_mulVec i₀]
    have hy_sq : y i₀ ^ 2 = n := by
      have hdot := congrArg (fun v : ι → ℝ ↦ dotProduct v v) h1_eq
      dsimp only [u₀] at hdot
      rw [smul_dotProduct, dotProduct_smul, dotProduct_eigenvectorBasis_self hX.isHermitian i₀,
        smul_eq_mul, smul_eq_mul, mul_one, ← sq] at hdot
      linarith [show dotProduct (onesVec ι) (onesVec ι) = n by simp [n, dotProduct, onesVec_apply]]
    have hu₀_mat : Matrix.vecMulVec u₀ u₀ = (1 / n) • onesMatrix ι := by
      ext a b
      have h1a : 1 = y i₀ * u₀ a := by simpa [onesVec_apply] using congrFun h1_eq a
      have h1b : 1 = y i₀ * u₀ b := by simpa [onesVec_apply] using congrFun h1_eq b
      have hmul : n * (u₀ a * u₀ b) = 1 := by
        rw [← hy_sq]; linear_combination (y i₀ * u₀ b) * (-h1a) + 1 * (-h1b)
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one]
      exact eq_one_div_of_mul_eq_one_right hmul
    have hdiag_eq : Matrix.diagonal hX.isHermitian.eigenvalues =
        c • (1 : Matrix ι ι ℝ) - c • Matrix.diagonal (Pi.single i₀ (1 : ℝ)) := by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases ha : a = i₀
        · subst ha; simp [hi₀]
        · simp [hother a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩), Pi.single_eq_of_ne ha]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hrank1 : (U : Matrix ι ι ℝ) * Matrix.diagonal (Pi.single i₀ (1 : ℝ)) *
        (U : Matrix ι ι ℝ)ᴴ = Matrix.vecMulVec u₀ u₀ := by
      ext a b; rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      rw [Finset.sum_eq_single i₀]
      · simp [u₀, U, Matrix.vecMulVec_apply]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [spectral_theorem_real hX.isHermitian, hdiag_eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2,
      hrank1, hu₀_mat, smul_smul, show c * (1 / n) = 1 / (n - 1) by
        simp only [c]; field_simp [hn_pos.ne', hn1_pos.ne']]; rfl
  by_cases hqtop : q = ⊤
  · subst hqtop
    have hm := max_ge_avg_of_sum_eq hs_ne hsum_erase
      (fun i _ ↦ eigenvalues_le_schattenNorm_top hX i)
    rw [hcard] at hm; rw [matrixSchattenNorm_completeCovMatrix_top hn]
    exact ⟨hm.1, fun hEq ↦ hfrom_other (hm.2 hEq)⟩
  · have hp : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq
    have hr := rpow_sum_min_of_sum_eq hs_ne hp (fun i _ ↦ hX.eigenvalues_nonneg i) hsum_erase
    rw [hcard] at hr
    have hsum_pow : ∑ i : ι, (hX.isHermitian.eigenvalues i) ^ q.toReal =
        ∑ i ∈ Finset.univ.erase i₀, (hX.isHermitian.eigenvalues i) ^ q.toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
        Real.zero_rpow (by linarith), zero_add]
    rw [matrixSchattenNorm_completeCovMatrix_of_ne_top hn hqtop,
      matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hqtop hX, hsum_pow]
    have hpow := rpow_one_div_le_and_eq (p := q.toReal)
      (mul_nonneg hn1_pos.le (Real.rpow_nonneg hc_pos.le _))
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hX.eigenvalues_nonneg i) q.toReal)
      (by linarith) hr.1
    exact ⟨hpow.1, fun hEq ↦ hfrom_other (hr.2 (hpow.2 hEq))⟩

/-- Complete-randomization Schatten minimizer (Appendix J.1), inequality:
for `2 ≤ card ι` and `q > 1`, `completeCovMatrix ι` minimizes `‖X‖_q` over PSD `X` with
`X 1 = 0` and unit diagonal. -/
theorem schattenNorm_completeCovMatrix_le (hn : 2 ≤ Fintype.card ι) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hX1 : X *ᵥ onesVec ι = 0)
    (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q (completeCovMatrix ι) ≤ matrixSchattenNorm q X :=
  (schattenNorm_completeCovMatrix_le_and_eq hn hq hX hX1 hdiag).1

/-- Complete-randomization Schatten minimizer (Appendix J.1), uniqueness:
`‖X‖_q = ‖completeCovMatrix ι‖_q ↔ X = completeCovMatrix ι` for `q > 1`, PSD `X` with
`X 1 = 0` and unit diagonal. -/
theorem schattenNorm_eq_completeCovMatrix_iff (hn : 2 ≤ Fintype.card ι) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hX1 : X *ᵥ onesVec ι = 0) (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q X = matrixSchattenNorm q (completeCovMatrix ι) ↔
      X = completeCovMatrix ι :=
  ⟨(schattenNorm_completeCovMatrix_le_and_eq hn hq hX hX1 hdiag).2, fun h ↦ by rw [h]⟩

/-- Covariance matrix of an exchangeable balanced complete randomization design
(Appendix J.1): `Cov(r) = completeCovMatrix ι`. -/
theorem completeRandomization_covMatrix_eq (hn : 2 ≤ Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : Ω → ι → ℝ} (hr : ∀ ω, IsRademacherVec (r ω))
    (hbal : ∀ ω, dotProduct (r ω) (onesVec ι) = 0)
    (hmeas : ∀ i, Measurable (fun ω ↦ r ω i)) (hmean : ∀ i, ∫ ω, r ω i ∂P = 0)
    (hexch : ∃ c : ℝ, ∀ i j, i ≠ j → ∫ ω, r ω i * r ω j ∂P = c) :
    designCovMatrix P r = completeCovMatrix ι := by
  have hr_meas : Measurable (fun ω ↦ WithLp.toLp 2 (r ω)) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp (Measurable.of_eval hmeas)
  have hentry : ∀ i j, designCovMatrix P r i j = ∫ ω, r ω i * r ω j ∂P := fun i j ↦ by
    rw [designCovMatrix_apply hr_meas.aemeasurable i j, covariance, hmean i, hmean j]; simp
  have hdiag : ∀ i, designCovMatrix P r i i = 1 := fun i ↦ by
    rw [hentry i i]
    have hpt : ∀ ω, r ω i * r ω i = 1 := fun ω ↦ by rcases hr ω i with h | h <;> rw [h] <;> norm_num
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  obtain ⟨c, hc⟩ := hexch; obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hint : ∀ j, Integrable (fun ω ↦ r ω i₀ * r ω j) P := fun j ↦
    Integrable.of_bound ((hmeas i₀).mul (hmeas j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases hr ω i₀ with h1 | h1 <;> rcases hr ω j with h2 | h2 <;> simp [h1, h2])
  have hrow0 : ∑ j : ι, ∫ ω, r ω i₀ * r ω j ∂P = 0 := by
    rw [← integral_finsetSum _ fun j _ ↦ hint j]
    have hpt : ∀ ω, ∑ j : ι, r ω i₀ * r ω j = 0 := fun ω ↦ by
      rw [← Finset.mul_sum, show ∑ j, r ω j = 0 by simpa [dotProduct, onesVec_apply] using hbal ω,
        mul_zero]
    simp_rw [hpt]; exact integral_zero Ω ℝ
  have hc_eq : c = -(1 / ((Fintype.card ι : ℝ) - 1)) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ω, r ω i₀ * r ω j ∂P)
      (Finset.mem_univ i₀)
    rw [hrow0, ← hentry i₀ i₀, hdiag i₀,
      Finset.sum_congr rfl fun j hj ↦ hc i₀ j (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at hsplit
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    field_simp [show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]; linarith
  ext i j; by_cases hij : i = j
  · subst hij; rw [hdiag i, completeCovMatrix_diag hn i]
  · rw [hentry i j, hc i j hij, hc_eq, completeCovMatrix_offDiag hij]

/-- Complete-randomization Schatten minimizer (Appendix J.1):
`Cov(r)` uniquely minimizes `‖X‖_q` (`q > 1`) over unit-diagonal PSD `X` with `X 1 = 0`. -/
theorem completeRandomization_unique_minimizer (hn : 2 ≤ Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : Ω → ι → ℝ} (hr : ∀ ω, IsRademacherVec (r ω))
    (hbal : ∀ ω, dotProduct (r ω) (onesVec ι) = 0)
    (hmeas : ∀ i, Measurable (fun ω ↦ r ω i)) (hmean : ∀ i, ∫ ω, r ω i ∂P = 0)
    (hexch : ∃ c : ℝ, ∀ i j, i ≠ j → ∫ ω, r ω i * r ω j ∂P = c)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hX1 : X *ᵥ onesVec ι = 0)
    (hdiag : ∀ i, X i i = 1) :
    matrixSchattenNorm q (designCovMatrix P r) ≤ matrixSchattenNorm q X ∧
      (matrixSchattenNorm q X = matrixSchattenNorm q (designCovMatrix P r) ↔
        X = designCovMatrix P r) := by
  rw [completeRandomization_covMatrix_eq hn hr hbal hmeas hmean hexch]
  exact ⟨schattenNorm_completeCovMatrix_le hn hq hX hX1 hdiag,
    schattenNorm_eq_completeCovMatrix_iff hn hq hX hX1 hdiag⟩

/-- Balanced Rademacher vector on `{ω : ι → Bool // ω ∈ balancedBoolFinset ι}`. -/
@[expose]
def completeRandomizationRademacher (ω : {ω : ι → Bool // ω ∈ balancedBoolFinset ι}) : ι → ℝ :=
  bernoulliDesignRademacher ω.1

/-- `completeRandomizationMeasure ι` is a probability measure. -/
theorem isProbabilityMeasure_completeRandomizationMeasure :
    IsProbabilityMeasure (completeRandomizationMeasure ι) :=
  PMF.toMeasure.isProbabilityMeasure (completeRandomizationPMF ι)

/-- When `card ι` is even and `2 ≤ card ι`, the explicit uniform complete randomization measure
witnesses every hypothesis of `completeRandomization_covMatrix_eq` and yields
`designCovMatrix = completeCovMatrix ι`. -/
theorem completeRandomizationMeasure_properties (hn : 2 ≤ Fintype.card ι)
    (heven : Even (Fintype.card ι)) :
    (∀ ω, IsRademacherVec (completeRandomizationRademacher (ι := ι) ω)) ∧
    (∀ ω, dotProduct (completeRandomizationRademacher (ι := ι) ω) (onesVec ι) = 0) ∧
    (∀ i, Measurable (fun ω ↦ completeRandomizationRademacher (ι := ι) ω i)) ∧
    (∀ i, ∫ ω, completeRandomizationRademacher ω i ∂(completeRandomizationMeasure ι) = 0) ∧
    (∃ c : ℝ, ∀ i j, i ≠ j →
      ∫ ω, completeRandomizationRademacher ω i * completeRandomizationRademacher ω j
        ∂(completeRandomizationMeasure ι) = c) ∧
    designCovMatrix (completeRandomizationMeasure ι) completeRandomizationRademacher =
      completeCovMatrix ι := by
  have hnot_mem : ∀ {ω : ι → Bool}, ω ∈ balancedBoolFinset ι →
      (fun k ↦ !ω k) ∈ balancedBoolFinset ι := fun {ω} hω ↦ by
    obtain ⟨m, hm⟩ := heven
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcard := (Finset.mem_filter.mp hω).2
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun k ↦ ω k = true)
    have heq : (Finset.univ.filter fun k : ι ↦ (!ω k) = true) =
        Finset.univ.filter fun k : ι ↦ ¬ω k = true := by ext k; cases ω k <;> simp
    rw [heq]; rw [Finset.card_univ, hcard] at htot; omega
  have hrad : ∀ ω, IsRademacherVec (completeRandomizationRademacher (ι := ι) ω) := fun ω i ↦ by
    cases h : ω.1 i <;> simp [completeRandomizationRademacher, bernoulliDesignRademacher, h]
  have hbal : ∀ ω, dotProduct (completeRandomizationRademacher (ι := ι) ω) (onesVec ι) = 0 := by
    intro ω
    have hcard : (Finset.univ.filter fun i : ι ↦ ω.1 i = true).card = Fintype.card ι / 2 :=
      (Finset.mem_filter.mp ω.2).2
    have hcomp : (Finset.univ.filter fun i : ι ↦ ω.1 i = false).card = Fintype.card ι / 2 := by
      have heq : (Finset.univ.filter fun i : ι ↦ ω.1 i = false) =
          Finset.univ.filter fun i : ι ↦ (!ω.1 i) = true := by ext i; cases ω.1 i <;> simp
      rw [heq]; exact (Finset.mem_filter.mp (hnot_mem ω.2)).2
    have hpt : ∀ i : ι, (if ω.1 i = true then (1 : ℝ) else -1) =
        (if ω.1 i = true then (1 : ℝ) else 0) - (if ω.1 i = false then (1 : ℝ) else 0) :=
      fun i ↦ by cases ω.1 i <;> norm_num
    simp only [dotProduct, completeRandomizationRademacher, bernoulliDesignRademacher,
      onesVec_apply, mul_one]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]; rw [hcard, hcomp, sub_self]
  have hmeas : ∀ i, Measurable (fun ω ↦ completeRandomizationRademacher (ι := ι) ω i) :=
    fun _ ↦ Measurable.of_discrete
  have hmean : ∀ i,
      ∫ ω, completeRandomizationRademacher ω i ∂(completeRandomizationMeasure ι) = 0 := fun i ↦ by
    rw [completeRandomizationMeasure, PMF.integral_eq_sum]
    simp only [completeRandomizationPMF, PMF.ofFintype_apply, smul_eq_mul, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    let flip : {ω : ι → Bool // ω ∈ balancedBoolFinset ι} ≃
        {ω : ι → Bool // ω ∈ balancedBoolFinset ι} :=
      { toFun := fun ω ↦ ⟨fun k ↦ !ω.1 k, hnot_mem ω.2⟩
        invFun := fun ω ↦ ⟨fun k ↦ !ω.1 k, hnot_mem ω.2⟩
        left_inv := fun ω ↦ Subtype.ext (funext fun k ↦ Bool.not_not _)
        right_inv := fun ω ↦ Subtype.ext (funext fun k ↦ Bool.not_not _) }
    have hneg : ∑ ω, completeRandomizationRademacher ω i =
        -(∑ ω, completeRandomizationRademacher ω i) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv flip _ _ fun ω ↦ ?_
      cases h : ω.1 i <;> simp [flip, completeRandomizationRademacher, bernoulliDesignRademacher, h]
    linarith
  have hexch : ∃ c : ℝ, ∀ i j, i ≠ j →
      ∫ ω, completeRandomizationRademacher ω i * completeRandomizationRademacher ω j
        ∂(completeRandomizationMeasure ι) = c := by
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    refine ⟨∫ ω, completeRandomizationRademacher ω i₀ * completeRandomizationRademacher ω j₀
      ∂(completeRandomizationMeasure ι), fun i j hij ↦ ?_⟩
    rw [completeRandomizationMeasure, PMF.integral_eq_sum, PMF.integral_eq_sum]
    simp only [completeRandomizationPMF, PMF.ofFintype_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    let σ : Equiv.Perm ι := (Equiv.swap i i₀).trans (Equiv.swap (Equiv.swap i i₀ j) j₀)
    have hσi : σ i = i₀ := by
      simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hij ((Equiv.swap i i₀).injective ((Equiv.swap_apply_left i i₀).trans h))) hij₀
    have hσj : σ j = j₀ := by simp [σ]
    have hperm : ∀ (τ : Equiv.Perm ι) (ω : ι → Bool),
        ω ∈ balancedBoolFinset ι → (ω ∘ τ) ∈ balancedBoolFinset ι := fun τ ω hω ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← (Finset.mem_filter.mp hω).2]
      refine Finset.card_bij (fun k _ ↦ τ k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h ↦ τ.injective h) (fun k hk ↦ ⟨τ.symm k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [Function.comp] using (Finset.mem_filter.mp hk).2⟩,
          τ.apply_symm_apply k⟩)
    let act : {ω : ι → Bool // ω ∈ balancedBoolFinset ι} ≃
        {ω : ι → Bool // ω ∈ balancedBoolFinset ι} :=
      { toFun := fun ω ↦ ⟨ω.1 ∘ σ, hperm σ ω.1 ω.2⟩
        invFun := fun ω ↦ ⟨ω.1 ∘ σ.symm, hperm σ.symm ω.1 ω.2⟩
        left_inv := fun ω ↦ Subtype.ext (funext fun k ↦ by simp [Function.comp])
        right_inv := fun ω ↦ Subtype.ext (funext fun k ↦ by simp [Function.comp]) }
    refine (Fintype.sum_equiv act _ _ fun ω ↦ ?_).symm
    simp [act, completeRandomizationRademacher, bernoulliDesignRademacher, Function.comp, hσi, hσj]
  have _ := isProbabilityMeasure_completeRandomizationMeasure (ι := ι)
  exact ⟨hrad, hbal, hmeas, hmean, hexch,
    completeRandomization_covMatrix_eq hn hrad hbal hmeas hmean hexch⟩

end CompleteMinimization

end Papers.arxiv_2601_17145
