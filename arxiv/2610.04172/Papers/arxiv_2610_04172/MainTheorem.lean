module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Unbounded
   log-concavity breaks in independence polynomials of spherically symmetric trees",
   arXiv:2610.04172 (v2), https://arxiv.org/abs/2610.04172. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04172.Defs
public import Papers.arxiv_2610_04172.SpherSymmTree
public import Papers.arxiv_2610_04172.DeformedJacobsthal
public import Papers.arxiv_2610_04172.GeometricSeries
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq

/-!
# Main Asymptotic Approximation Theorem and Unbounded Log-Concavity Breaks

This module formalizes Section 5 of César Bautista-Ramos, "Unbounded
log-concavity breaks in independence polynomials of spherically symmetric trees"
(`arXiv:2610.04172v2`):

1. **Canonical lift and Lemma `\label{l:2}`**: lifts of the reflected path independence
   polynomials `reversePathEvenSeries` and `reversePathOddSeries` and of the reflected tree
   independence polynomials `reverseTreeIndepSeries m`, together with the congruences
   `modXPowEq_reverse_pathGraph_even`, `modXPowEq_reverse_pathGraph_odd`,
   `modXPowEq_reverseTreeIndepSeries_zero`, and `modXPowEq_reverseTreeIndepSeries_one`.
2. **Main approximation theorem**: the reflected recurrence
   `reverseTreeIndepSeries_rec` and the Bourne-quotient congruence
   `modXPowEq_reverseTreeIndepSeries`:
   `R[t_{m, 2k+1}] ≡ p_m + K_m S (mod x^w)` for every `m ≥ 1` and `w ≥ 0`.
3. **Asymptotic log-concavity breaks**: the predicate
   `HasAsymptoticLogConcavityBreakAt` and `exists_finset_asymptoticLogConcavityBreaks` producing
   at least `J_{m - 3}` asymptotic breaks in `p_m` for every `m ≥ 3`.
4. **Corollary `\label{c:final}` and Galvin's Question 3.2**: transfer of asymptotic breaks to
   genuine breaks `IsStrictLogConvexAt` in both `(treeIndepPoly m n).reverse` and
   `treeIndepPoly m n` / `(sphericallySymmetricTree2m1n m n).indepSetCount`
   (`exists_breaks_logConcavity_treeIndepPoly`), and `bencs_galvin_question_3_2`.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Polynomial PowerSeries NNReal

namespace Papers.arxiv_2610_04172

/-! ### 1. Canonical Polynomial-Sequence Lift and Lemma `\label{l:2}` -/

/-- Canonical lift of a sequence of natural-coefficient polynomials `ℕ → ℕ[X]` into
`DioidSeries`. -/
noncomputable def polySeqTheta (q : ℕ → ℕ[X]) : DioidSeries :=
  Asymptotics.ThetaDioid.polySeqHom q

/-- Definitional unfolding of `polySeqTheta`. -/
theorem polySeqTheta_def (q : ℕ → ℕ[X]) :
    polySeqTheta q = Asymptotics.ThetaDioid.polySeqHom q := by
  rfl

/-- Coefficient `j` of `polySeqTheta q` is the `Θ`-equivalence class of `k ↦ (q k).coeff j`. -/
@[simp, grind =]
theorem coeff_polySeqTheta (q : ℕ → ℕ[X]) (j : ℕ) :
    (polySeqTheta q).coeff j =
      Asymptotics.ThetaDioid.mk (fun k ↦ ((q k).coeff j : ℝ≥0)) := by
  rw [polySeqTheta_def, Asymptotics.ThetaDioid.coeff_polySeqHom]

/-- Lift of the reflected independence polynomials `R[t_{m, 2k+1}]` into `DioidSeries`. -/
noncomputable def reverseTreeIndepSeries (m : ℕ) : DioidSeries :=
  polySeqTheta (fun k ↦ (treeIndepPoly m (2 * k + 1)).reverse)

/-- Definitional unfolding of `reverseTreeIndepSeries`. -/
theorem reverseTreeIndepSeries_def (m : ℕ) :
    reverseTreeIndepSeries m =
      polySeqTheta (fun k ↦ (treeIndepPoly m (2 * k + 1)).reverse) := by
  rfl

/-- Coefficient `j` of `reverseTreeIndepSeries m`. -/
@[simp, grind =]
theorem coeff_reverseTreeIndepSeries (m j : ℕ) :
    (reverseTreeIndepSeries m).coeff j =
      Asymptotics.ThetaDioid.mk
        (fun k ↦ (((treeIndepPoly m (2 * k + 1)).reverse.coeff j : ℕ) : ℝ≥0)) := by
  rw [reverseTreeIndepSeries_def, coeff_polySeqTheta]

/-- Lift of the reflected even path independence polynomials `R[I(P_{2k})]` into
`DioidSeries`. -/
noncomputable def reversePathEvenSeries : DioidSeries :=
  polySeqTheta (fun k ↦ (SimpleGraph.pathGraph (2 * k)).natIndependencePolynomial.reverse)

/-- Definitional unfolding of `reversePathEvenSeries`. -/
theorem reversePathEvenSeries_def :
    reversePathEvenSeries =
      polySeqTheta
        (fun k ↦ (SimpleGraph.pathGraph (2 * k)).natIndependencePolynomial.reverse) := by
  rfl

/-- Coefficient `j` of `reversePathEvenSeries`. -/
@[simp, grind =]
theorem coeff_reversePathEvenSeries (j : ℕ) :
    reversePathEvenSeries.coeff j =
      Asymptotics.ThetaDioid.mk
        (fun k ↦
          (((SimpleGraph.pathGraph (2 * k)).natIndependencePolynomial.reverse.coeff j : ℕ) :
            ℝ≥0)) := by
  rw [reversePathEvenSeries_def, coeff_polySeqTheta]

/-- Lift of the reflected odd path independence polynomials `R[I(P_{2k+1})]` into
`DioidSeries`. -/
noncomputable def reversePathOddSeries : DioidSeries :=
  polySeqTheta (fun k ↦ (SimpleGraph.pathGraph (2 * k + 1)).natIndependencePolynomial.reverse)

/-- Definitional unfolding of `reversePathOddSeries`. -/
theorem reversePathOddSeries_def :
    reversePathOddSeries =
      polySeqTheta
        (fun k ↦ (SimpleGraph.pathGraph (2 * k + 1)).natIndependencePolynomial.reverse) := by
  rfl

/-- Coefficient `j` of `reversePathOddSeries`. -/
@[simp, grind =]
theorem coeff_reversePathOddSeries (j : ℕ) :
    reversePathOddSeries.coeff j =
      Asymptotics.ThetaDioid.mk
        (fun k ↦
          (((SimpleGraph.pathGraph (2 * k + 1)).natIndependencePolynomial.reverse.coeff j : ℕ) :
            ℝ≥0)) := by
  rw [reversePathOddSeries_def, coeff_polySeqTheta]

/-- Lemma `\label{l:2}` (even paths): `R[I(P_{2k})] ≡ k S (mod x^w)` for every `w : ℕ`. -/
theorem modXPowEq_reverse_pathGraph_even (w : ℕ) :
    ModXPowEq w reversePathEvenSeries (kSeries * geomSeries) := by
  rw [modXPowEq_iff_coeff]
  intro j _
  rw [coeff_reversePathEvenSeries, ← pow_one kSeries, coeff_kSeries_pow_mul, coeff_geomSeries,
    pow_one, ← pow_succ']
  have hfun :
      (fun k ↦
        (((SimpleGraph.pathGraph (2 * k)).natIndependencePolynomial.reverse.coeff j : ℕ) :
          ℝ≥0)) =
        fun k ↦ ((1 * k + (j + 1)).choose (2 * j + 1) : ℝ≥0) := by
    ext k
    rw [SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_even]
    congr 1
    ring_nf
  rw [hfun]
  exact Asymptotics.ThetaDioid.mk_choose_linear le_rfl

/-- Lemma `\label{l:2}` (odd paths): `R[I(P_{2k+1})] ≡ S (mod x^w)` for every `w : ℕ`. -/
theorem modXPowEq_reverse_pathGraph_odd (w : ℕ) :
    ModXPowEq w reversePathOddSeries geomSeries := by
  rw [modXPowEq_iff_coeff]
  intro j _
  rw [coeff_reversePathOddSeries, coeff_geomSeries]
  have hfun :
      (fun k ↦
        (((SimpleGraph.pathGraph (2 * k + 1)).natIndependencePolynomial.reverse.coeff j : ℕ) :
          ℝ≥0)) =
        fun k ↦ ((1 * k + (j + 1)).choose (2 * j) : ℝ≥0) := by
    ext k
    rw [SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_odd]
    congr 1
    ring_nf
  rw [hfun]
  exact Asymptotics.ThetaDioid.mk_choose_linear le_rfl

/-- Base case `m = 0`: `R[t_{0, 2k+1}] = R[I(P_{2k+2})] ≡ k S (mod x^w)`. -/
theorem modXPowEq_reverseTreeIndepSeries_zero (w : ℕ) :
    ModXPowEq w (reverseTreeIndepSeries 0) (kSeries * geomSeries) := by
  rw [modXPowEq_iff_coeff]
  intro j _
  rw [coeff_reverseTreeIndepSeries, ← pow_one kSeries, coeff_kSeries_pow_mul, coeff_geomSeries,
    pow_one, ← pow_succ']
  have hfun :
      (fun k ↦ (((treeIndepPoly 0 (2 * k + 1)).reverse.coeff j : ℕ) : ℝ≥0)) =
        fun k ↦ ((1 * k + (j + 2)).choose (2 * j + 1) : ℝ≥0) := by
    ext k
    rw [treeIndepPoly_zero, show (2 * k + 1) + 1 = 2 * (k + 1) by omega,
      SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_even]
    congr 1
    ring_nf
  rw [hfun]
  exact Asymptotics.ThetaDioid.mk_choose_linear le_rfl

/-- Base case `m = 1`: `R[t_{1, 2k+1}] = R[I(P_{4k+5})] ≡ S (mod x^w)`. -/
theorem modXPowEq_reverseTreeIndepSeries_one (w : ℕ) :
    ModXPowEq w (reverseTreeIndepSeries 1) geomSeries := by
  rw [modXPowEq_iff_coeff]
  intro j _
  rw [coeff_reverseTreeIndepSeries, coeff_geomSeries]
  have hfun :
      (fun k ↦ (((treeIndepPoly 1 (2 * k + 1)).reverse.coeff j : ℕ) : ℝ≥0)) =
        fun k ↦ ((2 * k + (j + 3)).choose (2 * j) : ℝ≥0) := by
    ext k
    rw [treeIndepPoly_one, show 2 * (2 * k + 1) + 3 = 2 * (2 * k + 2) + 1 by omega,
      SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_odd]
    congr 1
    ring_nf
  rw [hfun]
  exact Asymptotics.ThetaDioid.mk_choose_linear (by omega)

/-! ### 2. Reflected Recurrence and Main Theorem -/

/-- Reflected recurrence in `DioidSeries`: for `m ≥ 2`,
`R[t_{m, 2k+1}] = x^{od(m)} R[t_{m-1, 2k+1}]^2 + x^{ev(m)} R[t_{m-2, 2k+1}]^4`. -/
theorem reverseTreeIndepSeries_rec {m : ℕ} (hm : 2 ≤ m) :
    reverseTreeIndepSeries m =
      PowerSeries.X ^ odParity m * reverseTreeIndepSeries (m - 1) ^ 2 +
        PowerSeries.X ^ evParity m * reverseTreeIndepSeries (m - 2) ^ 4 := by
  have hseq :
      (fun k ↦ (treeIndepPoly m (2 * k + 1)).reverse) =
        (fun _ ↦ Polynomial.X) ^ odParity m *
            (fun k ↦ (treeIndepPoly (m - 1) (2 * k + 1)).reverse) ^ 2 +
          (fun _ ↦ Polynomial.X) ^ evParity m *
            (fun k ↦ (treeIndepPoly (m - 2) (2 * k + 1)).reverse) ^ 4 := by
    funext k
    exact reverse_treeIndepPoly_rec hm ⟨k, rfl⟩
  simp only [reverseTreeIndepSeries_def, polySeqTheta_def]
  rw [hseq, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Asymptotics.ThetaDioid.polySeqHom_const_X]

private lemma deformedJacobsthal_one_add_K_one_mul_geomSeries :
    deformedJacobsthal 1 + jacobsthalMonomial 1 * geomSeries = geomSeries := by
  rw [deformedJacobsthal_one, jacobsthalMonomial_def, jacobsthalNum_one, pow_one, pow_one,
    one_add_kSeries_sq_mul_X_mul_geomSeries]

private lemma geomSeries_add_K_two_mul_geomSeries :
    geomSeries + jacobsthalMonomial 2 * geomSeries =
      deformedJacobsthal 2 + jacobsthalMonomial 2 * geomSeries := by
  rw [deformedJacobsthal_two, jacobsthalMonomial_def, jacobsthalNum_two, pow_one]
  norm_num only
  ext j
  rcases j with _ | j
  · rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mul_assoc, coeff_kSeries_pow_mul, ← pow_one (PowerSeries.X : DioidSeries),
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), mul_zero, add_zero,
      coeff_geomSeries, pow_zero, add_zero]
  · rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      mul_assoc, coeff_kSeries_pow_mul, ← pow_one (PowerSeries.X : DioidSeries),
      PowerSeries.coeff_X_pow_mul, coeff_geomSeries, coeff_geomSeries, ← pow_add]
    have hle : Asymptotics.ThetaDioid.scale ^ (2 * (j + 1)) ≤
        Asymptotics.ThetaDioid.scale ^ (4 + 2 * j) :=
      Asymptotics.ThetaDioid.scale_pow_le_scale_pow_iff.mpr (by omega)
    exact add_eq_right_iff_le.mpr hle

private lemma coeff_kSeries_pow_mul_X_pow (a b j : ℕ) :
    (kSeries ^ a * PowerSeries.X ^ b).coeff j =
      if j = b then Asymptotics.ThetaDioid.scale ^ a else 0 := by
  rw [coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

private lemma coeff_kSeries_pow_mul_X (a j : ℕ) :
    (kSeries ^ a * PowerSeries.X).coeff j =
      if j = 1 then Asymptotics.ThetaDioid.scale ^ a else 0 := by
  simpa using coeff_kSeries_pow_mul_X_pow a 1 j

private lemma coeff_kSeries_pow_mul_X_pow_mul_geomSeries (a b j : ℕ) :
    (kSeries ^ a * PowerSeries.X ^ b * geomSeries).coeff j =
      if b ≤ j then Asymptotics.ThetaDioid.scale ^ (a + 2 * (j - b)) else 0 := by
  rw [mul_assoc, coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [coeff_geomSeries, pow_add]
  · rw [mul_zero]

private lemma main_base_three_eq :
    PowerSeries.X * (deformedJacobsthal 2 + jacobsthalMonomial 2 * geomSeries) ^ 2 +
        geomSeries ^ 4 =
      deformedJacobsthal 3 + jacobsthalMonomial 3 * geomSeries := by
  have hsq :
      (deformedJacobsthal 2 + jacobsthalMonomial 2 * geomSeries) ^ 2 =
        1 + jacobsthalMonomial 2 + jacobsthalMonomial 2 ^ 2 * geomSeries := by
    rw [deformedJacobsthal_add_K_mul_geomSeries_pow (m := 2) (l := 2) le_rfl (by omega)]
    simp [Finset.sum_range_succ, deformedJacobsthal_two]
  have hK2 : jacobsthalMonomial 2 = kSeries ^ 4 * PowerSeries.X := by
    rw [jacobsthalMonomial_def, jacobsthalNum_two, pow_one]
    norm_num
  have hK2sq : jacobsthalMonomial 2 ^ 2 = kSeries ^ 8 * PowerSeries.X ^ 2 := by
    rw [hK2, mul_pow, ← pow_mul]
  have hK3 : jacobsthalMonomial 3 = kSeries ^ 8 * PowerSeries.X ^ 3 := by
    rw [jacobsthalMonomial_def, jacobsthalNum_three]
    norm_num
  rw [hsq, hK2sq, hK2, geomSeries_pow (by omega), hK3, deformedJacobsthal_three]
  ext j
  simp only [map_add, mul_add, mul_one]
  rw [show PowerSeries.X * (kSeries ^ 4 * PowerSeries.X) =
        kSeries ^ 4 * PowerSeries.X ^ 2 by ring,
    show PowerSeries.X * (kSeries ^ 8 * PowerSeries.X ^ 2 * geomSeries) =
      kSeries ^ 8 * PowerSeries.X ^ 3 * geomSeries by ring,
    PowerSeries.coeff_X, coeff_kSeries_pow_mul_X, coeff_kSeries_pow_mul_X_pow,
    coeff_kSeries_pow_mul_X_pow_mul_geomSeries, coeff_geomSeries, PowerSeries.coeff_one]
  rcases j with _ | _ | _ | j
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.not_ofNat_le_one, one_ne_zero, zero_add,
      add_zero]
    exact add_eq_right_iff_le.mpr (Asymptotics.ThetaDioid.one_le_scale_pow 2)
  · simp [add_idem]
  · simp only [show ¬ j + 3 = 1 by omega, show ¬ j + 3 = 2 by omega,
      show ¬ j + 3 = 0 by omega, show 3 ≤ j + 3 by omega, ↓reduceIte, zero_add]
    rw [add_comm]
    have hle : Asymptotics.ThetaDioid.scale ^ (2 * (j + 3)) ≤
        Asymptotics.ThetaDioid.scale ^ (8 + 2 * (j + 3 - 3)) :=
      Asymptotics.ThetaDioid.scale_pow_le_scale_pow_iff.mpr (by omega)
    exact add_eq_right_iff_le.mpr hle

private lemma main_step_series_eq {m : ℕ} (hm : 4 ≤ m) :
    PowerSeries.X ^ odParity m *
          (deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * geomSeries) ^ 2 +
        PowerSeries.X ^ evParity m *
          (deformedJacobsthal (m - 2) + jacobsthalMonomial (m - 2) * geomSeries) ^ 4 =
      deformedJacobsthal m + jacobsthalMonomial m * geomSeries := by
  have hm1 : 2 ≤ m - 1 := by omega
  have hm2 : 2 ≤ m - 2 := by omega
  rw [deformedJacobsthal_add_K_mul_geomSeries_pow hm1 (by omega : 1 ≤ 2),
    deformedJacobsthal_add_K_mul_geomSeries_pow hm2 (by omega : 1 ≤ 4)]
  have hs1 :
      (∑ j ∈ Finset.range 2,
          jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1) ^ (2 - j)) =
        ∑ j ∈ Finset.range 2, jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1) :=
    sum_K_pow_mul_deformedJacobsthal_pow 1 (m - 1)
  have hs2 :
      (∑ j ∈ Finset.range 4,
          jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2) ^ (4 - j)) =
        ∑ j ∈ Finset.range 4, jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2) :=
    sum_K_pow_mul_deformedJacobsthal_pow 3 (m - 2)
  rw [hs1, hs2]
  have hK_pair :
      PowerSeries.X ^ odParity m * (jacobsthalMonomial (m - 1) ^ 2 * geomSeries) +
          PowerSeries.X ^ evParity m * (jacobsthalMonomial (m - 2) ^ 4 * geomSeries) =
        jacobsthalMonomial m * geomSeries := by
    have h1 :
        PowerSeries.X ^ odParity m * jacobsthalMonomial (m - 1) ^ 2 =
          PowerSeries.X ^ evParity m * jacobsthalMonomial m :=
      (X_pow_evParity_mul_jacobsthalMonomial (by omega : 1 ≤ m)).symm
    have h2 :
        PowerSeries.X ^ evParity m * jacobsthalMonomial (m - 2) ^ 4 =
          PowerSeries.X ^ odParity m * jacobsthalMonomial m := by
      have hsub : m - 1 - 1 = m - 2 := by omega
      rcases Nat.even_or_odd m with hev | hod
      · have hod1 : Odd (m - 1) := Nat.Even.sub_odd (by omega) hev odd_one
        rw [evParity_of_even hev, odParity_of_even hev, pow_one, pow_zero, one_mul,
          jacobsthalMonomial_rec (by omega : 2 ≤ m),
          jacobsthalMonomial_of_odd (by omega : 1 ≤ m - 1) hod1, hsub]
        ring
      · have hev1 : Even (m - 1) := Nat.Odd.sub_odd hod odd_one
        have hx := X_mul_jacobsthalMonomial_of_even (by omega : 2 ≤ m - 1) hev1
        rw [hsub] at hx
        rw [evParity_of_odd hod, odParity_of_odd hod, pow_zero, pow_one, one_mul,
          jacobsthalMonomial_rec (by omega : 2 ≤ m),
          show PowerSeries.X * (jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) ^ 2) =
            (PowerSeries.X * jacobsthalMonomial (m - 1)) * jacobsthalMonomial (m - 2) ^ 2 by ring,
          hx]
        ring
    rw [← mul_assoc, ← mul_assoc, h1, h2]
    rcases Nat.even_or_odd m with hev | hod
    · rw [evParity_of_even hev, odParity_of_even hev, pow_one, pow_zero, one_mul,
        show PowerSeries.X * jacobsthalMonomial m * geomSeries =
          jacobsthalMonomial m * (PowerSeries.X * geomSeries) by ring]
      exact absorb_iff_add_eq.mp (mul_right_mono X_mul_geomSeries_le)
    · rw [evParity_of_odd hod, odParity_of_odd hod, pow_zero, pow_one, one_mul,
        show PowerSeries.X * jacobsthalMonomial m * geomSeries =
          jacobsthalMonomial m * (PowerSeries.X * geomSeries) by ring, add_comm]
      exact absorb_iff_add_eq.mp (mul_right_mono X_mul_geomSeries_le)
  have hdiv :
      kZPow (-4) * jacobsthalMonomial m + jacobsthalMonomial m * geomSeries =
        jacobsthalMonomial m * geomSeries := by
    refine absorb_iff_add_eq.mp ?_
    calc kZPow (-4) * jacobsthalMonomial m
        ≤ 1 * jacobsthalMonomial m := mul_left_mono (kZPow_le_one_of_nonpos (by decide))
      _ = jacobsthalMonomial m * 1 := mul_comm _ _
      _ ≤ jacobsthalMonomial m * geomSeries := mul_right_mono one_le_geomSeries
  calc PowerSeries.X ^ odParity m *
          ((∑ j ∈ Finset.range 2,
              jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1)) +
            jacobsthalMonomial (m - 1) ^ 2 * geomSeries) +
        PowerSeries.X ^ evParity m *
          ((∑ j ∈ Finset.range 4,
              jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2)) +
            jacobsthalMonomial (m - 2) ^ 4 * geomSeries)
      = (PowerSeries.X ^ odParity m *
            (∑ j ∈ Finset.range 2,
              jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1)) +
          PowerSeries.X ^ evParity m *
            (∑ j ∈ Finset.range 4,
              jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2))) +
        (PowerSeries.X ^ odParity m * (jacobsthalMonomial (m - 1) ^ 2 * geomSeries) +
          PowerSeries.X ^ evParity m * (jacobsthalMonomial (m - 2) ^ 4 * geomSeries)) := by
        ring
    _ = (deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m) +
          jacobsthalMonomial m * geomSeries := by
        rw [← deformedJacobsthal_add_K_div_k4_eq_sum hm, hK_pair]
    _ = deformedJacobsthal m + jacobsthalMonomial m * geomSeries := by
        rw [add_assoc, hdiv]

/-- Theorem `\label{thm:main}`: for every `w : ℕ` and `m ≥ 1`,
`R[t_{m, 2k+1}] ≡ p_m + K_m S (mod x^w)` in `DioidSeries`. -/
theorem modXPowEq_reverseTreeIndepSeries (w : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ModXPowEq w (reverseTreeIndepSeries m)
      (deformedJacobsthal m + jacobsthalMonomial m * geomSeries) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | r
    · omega
    · rw [deformedJacobsthal_one_add_K_one_mul_geomSeries]
      exact modXPowEq_reverseTreeIndepSeries_one w
    · have hrec := reverseTreeIndepSeries_rec (m := 2) le_rfl
      have hm1 := modXPowEq_reverseTreeIndepSeries_one w
      have hm0 := modXPowEq_reverseTreeIndepSeries_zero w
      have hcong :
          ModXPowEq w (reverseTreeIndepSeries 2)
            (PowerSeries.X ^ odParity 2 * geomSeries ^ 2 +
              PowerSeries.X ^ evParity 2 * (kSeries * geomSeries) ^ 4) := by
        rw [hrec]
        exact (ModXPowEq.refl w _ |>.mul (hm1.pow 2)).add (ModXPowEq.refl w _ |>.mul (hm0.pow 4))
      have hev2 : Even 2 := by decide
      have heq :
          PowerSeries.X ^ odParity 2 * geomSeries ^ 2 +
              PowerSeries.X ^ evParity 2 * (kSeries * geomSeries) ^ 4 =
            deformedJacobsthal 2 + jacobsthalMonomial 2 * geomSeries := by
        rw [odParity_of_even hev2, evParity_of_even hev2, pow_zero, pow_one, one_mul,
          geomSeries_sq, mul_pow, geomSeries_pow (by omega), ← mul_assoc,
          show PowerSeries.X * kSeries ^ 4 = kSeries ^ 4 * PowerSeries.X by ring,
          ← pow_one (PowerSeries.X : DioidSeries), ← jacobsthalNum_two,
          show (4 : ℕ) = 2 ^ 2 by norm_num, ← jacobsthalMonomial_def,
          geomSeries_add_K_two_mul_geomSeries]
      rwa [heq] at hcong
    · have hrec := reverseTreeIndepSeries_rec (m := 3) (by omega)
      have hm2 := ih 2 (by omega) (by omega)
      have hm1 : ModXPowEq w (reverseTreeIndepSeries 1) geomSeries :=
        modXPowEq_reverseTreeIndepSeries_one w
      have hcong :
          ModXPowEq w (reverseTreeIndepSeries 3)
            (PowerSeries.X ^ odParity 3 *
                (deformedJacobsthal 2 + jacobsthalMonomial 2 * geomSeries) ^ 2 +
              PowerSeries.X ^ evParity 3 * geomSeries ^ 4) := by
        rw [hrec]
        exact (ModXPowEq.refl w _ |>.mul (hm2.pow 2)).add (ModXPowEq.refl w _ |>.mul (hm1.pow 4))
      have hod3 : Odd 3 := by decide
      rw [odParity_of_odd hod3, evParity_of_odd hod3, pow_one, pow_zero, one_mul,
        main_base_three_eq] at hcong
      exact hcong
    · set m' := r + 4
      have hm'4 : 4 ≤ m' := by omega
      have hrec := reverseTreeIndepSeries_rec (by omega : 2 ≤ m')
      have ih1 := ih (m' - 1) (by omega) (by omega)
      have ih2 := ih (m' - 2) (by omega) (by omega)
      have hcong :
          ModXPowEq w (reverseTreeIndepSeries m')
            (PowerSeries.X ^ odParity m' *
                (deformedJacobsthal (m' - 1) + jacobsthalMonomial (m' - 1) * geomSeries) ^ 2 +
              PowerSeries.X ^ evParity m' *
                (deformedJacobsthal (m' - 2) +
                  jacobsthalMonomial (m' - 2) * geomSeries) ^ 4) := by
        rw [hrec]
        exact (ModXPowEq.refl w _ |>.mul (ih1.pow 2)).add (ModXPowEq.refl w _ |>.mul (ih2.pow 4))
      rwa [main_step_series_eq hm'4] at hcong

/-! ### 3. Asymptotic Log-Concavity Breaks in `p_m` -/

/-- `deformedJacobsthalRaw m` has an asymptotic log-concavity break at index `u` (Equation
`\label{eq:asympBrk}`): `1 ≤ u`, `u + 1 < J_m`, and
`2 * deg(a_u(k)) < deg(a_{u - 1}(k)) + deg(a_{u + 1}(k))`. -/
def HasAsymptoticLogConcavityBreakAt (m u : ℕ) : Prop :=
  1 ≤ u ∧ u + 1 < jacobsthalNum m ∧
    2 * ((deformedJacobsthalRaw m).coeff u).natDegree <
      ((deformedJacobsthalRaw m).coeff (u - 1)).natDegree +
        ((deformedJacobsthalRaw m).coeff (u + 1)).natDegree

/-- Definitional unfolding of `HasAsymptoticLogConcavityBreakAt`. -/
theorem hasAsymptoticLogConcavityBreakAt_def (m u : ℕ) :
    HasAsymptoticLogConcavityBreakAt m u ↔
      1 ≤ u ∧ u + 1 < jacobsthalNum m ∧
        2 * ((deformedJacobsthalRaw m).coeff u).natDegree <
          ((deformedJacobsthalRaw m).coeff (u - 1)).natDegree +
            ((deformedJacobsthalRaw m).coeff (u + 1)).natDegree :=
  Iff.rfl

/-- Characterization of `HasAsymptoticLogConcavityBreakAt`. -/
@[simp, grind =]
theorem hasAsymptoticLogConcavityBreakAt_iff (m u : ℕ) :
    HasAsymptoticLogConcavityBreakAt m u ↔
      1 ≤ u ∧ u + 1 < jacobsthalNum m ∧
        2 * ((deformedJacobsthalRaw m).coeff u).natDegree <
          ((deformedJacobsthalRaw m).coeff (u - 1)).natDegree +
            ((deformedJacobsthalRaw m).coeff (u + 1)).natDegree :=
  Iff.rfl

private lemma natDegree_coeff_deformedJacobsthalRaw_eq_of_coeff_eq {m j d : ℕ} (hm : 1 ≤ m)
    (hj : j < jacobsthalNum m)
    (h : (deformedJacobsthal m).coeff j = Asymptotics.ThetaDioid.scale ^ d) :
    ((deformedJacobsthalRaw m).coeff j).natDegree = d := by
  rw [coeff_deformedJacobsthal_of_lt hm hj,
    Asymptotics.ThetaDioid.scale_pow_eq_scale_pow_iff] at h
  exact h

private lemma hasAsymptoticLogConcavityBreakAt_shift {m r A B u : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : B + jacobsthalNum r ≤ jacobsthalNum m)
    (hcoeff : ∀ i < jacobsthalNum r,
      (deformedJacobsthal m).coeff (B + i) =
        Asymptotics.ThetaDioid.scale ^ A * (deformedJacobsthal r).coeff i)
    (hu : HasAsymptoticLogConcavityBreakAt r u) :
    HasAsymptoticLogConcavityBreakAt m (B + u) := by
  rw [hasAsymptoticLogConcavityBreakAt_iff] at hu ⊢
  rcases hu with ⟨hu1, hult, hdeg⟩
  have hdeg_eq : ∀ i < jacobsthalNum r,
      ((deformedJacobsthalRaw m).coeff (B + i)).natDegree =
        A + ((deformedJacobsthalRaw r).coeff i).natDegree := by
    intro i hi
    refine natDegree_coeff_deformedJacobsthalRaw_eq_of_coeff_eq hm (by omega) ?_
    rw [hcoeff i hi, coeff_deformedJacobsthal_of_lt hr hi, ← pow_add]
  have h0 := hdeg_eq (u - 1) (by omega)
  have h1 := hdeg_eq u (by omega)
  have h2 := hdeg_eq (u + 1) (by omega)
  rw [show B + u - 1 = B + (u - 1) by omega]
  rw [show B + u + 1 = B + (u + 1) by omega]
  refine ⟨by omega, by omega, ?_⟩
  omega

private lemma coeff_jacobsthalMonomial_mul_deformedJacobsthal_lt {a r j : ℕ}
    (hj : j < jacobsthalNum a) :
    (jacobsthalMonomial a * deformedJacobsthal r).coeff j = 0 := by
  rw [jacobsthalMonomial_def, mul_assoc, coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma coeff_jacobsthalMonomial_sq_mul_deformedJacobsthal_lt {a r j : ℕ}
    (hj : j < 2 * jacobsthalNum a) :
    (jacobsthalMonomial a ^ 2 * deformedJacobsthal r).coeff j = 0 := by
  rw [jacobsthalMonomial_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm (jacobsthalNum a) 2,
    mul_assoc, coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma coeff_jacobsthalMonomial_mul_two_deformedJacobsthal_lt {a b r j : ℕ}
    (hj : j < jacobsthalNum a + jacobsthalNum b) :
    (jacobsthalMonomial a * jacobsthalMonomial b * deformedJacobsthal r).coeff j = 0 := by
  rw [jacobsthalMonomial_def, jacobsthalMonomial_def,
    show kSeries ^ 2 ^ a * PowerSeries.X ^ jacobsthalNum a *
        (kSeries ^ 2 ^ b * PowerSeries.X ^ jacobsthalNum b) * deformedJacobsthal r =
      kSeries ^ (2 ^ a + 2 ^ b) *
        (PowerSeries.X ^ (jacobsthalNum a + jacobsthalNum b) * deformedJacobsthal r) by
      rw [pow_add, pow_add]; ring,
    coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma coeff_jacobsthalMonomial_mul_deformedJacobsthal_add {a r i : ℕ} :
    (jacobsthalMonomial a * deformedJacobsthal r).coeff (jacobsthalNum a + i) =
      Asymptotics.ThetaDioid.scale ^ (2 ^ a) * (deformedJacobsthal r).coeff i := by
  rw [jacobsthalMonomial_def, mul_assoc, coeff_kSeries_pow_mul, add_comm (jacobsthalNum a) i,
    PowerSeries.coeff_X_pow_mul]

private lemma coeff_jacobsthalMonomial_sq_mul_deformedJacobsthal_add {a r i : ℕ} :
    (jacobsthalMonomial a ^ 2 * deformedJacobsthal r).coeff (2 * jacobsthalNum a + i) =
      Asymptotics.ThetaDioid.scale ^ (2 * 2 ^ a) * (deformedJacobsthal r).coeff i := by
  rw [jacobsthalMonomial_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ a) 2,
    mul_comm (jacobsthalNum a) 2, mul_assoc, coeff_kSeries_pow_mul,
    add_comm (2 * jacobsthalNum a) i, PowerSeries.coeff_X_pow_mul]

private lemma coeff_jacobsthalMonomial_mul_two_deformedJacobsthal_add {a b r i : ℕ} :
    (jacobsthalMonomial a * jacobsthalMonomial b * deformedJacobsthal r).coeff
        (jacobsthalNum a + jacobsthalNum b + i) =
      Asymptotics.ThetaDioid.scale ^ (2 ^ a + 2 ^ b) * (deformedJacobsthal r).coeff i := by
  rw [jacobsthalMonomial_def, jacobsthalMonomial_def,
    show kSeries ^ 2 ^ a * PowerSeries.X ^ jacobsthalNum a *
        (kSeries ^ 2 ^ b * PowerSeries.X ^ jacobsthalNum b) * deformedJacobsthal r =
      kSeries ^ (2 ^ a + 2 ^ b) *
        (PowerSeries.X ^ (jacobsthalNum a + jacobsthalNum b) * deformedJacobsthal r) by
      rw [pow_add, pow_add]; ring,
    coeff_kSeries_pow_mul, add_comm (jacobsthalNum a + jacobsthalNum b) i,
    PowerSeries.coeff_X_pow_mul]

private lemma coeff_jacobsthalMonomial_mul_deformedJacobsthal_ge {a r j : ℕ}
    (hj : jacobsthalNum a + jacobsthalNum r ≤ j) :
    (jacobsthalMonomial a * deformedJacobsthal r).coeff j = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_assoc, coeff_jacobsthalMonomial_mul_deformedJacobsthal_add,
    coeff_deformedJacobsthal_of_ge (by omega), mul_zero]

private lemma coeff_deformedJacobsthal_four_123 :
    (deformedJacobsthal 4).coeff 1 = Asymptotics.ThetaDioid.scale ^ 2 ∧
      (deformedJacobsthal 4).coeff 2 = Asymptotics.ThetaDioid.scale ^ 4 ∧
        (deformedJacobsthal 4).coeff 3 = Asymptotics.ThetaDioid.scale ^ 8 := by
  rw [deformedJacobsthal_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_add, coeff_kSeries_pow_mul, PowerSeries.coeff_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, coeff_kSeries_pow_mul,
      PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero, coeff_kSeries_pow_mul,
      PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero, coeff_kSeries_pow_mul,
      PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero, add_zero, add_zero,
      add_zero]
  · rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_add, coeff_kSeries_pow_mul, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by omega), mul_zero, zero_add, coeff_kSeries_pow_mul,
      PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
      coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero,
      coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero,
      add_zero, add_zero]
  · rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_add, coeff_kSeries_pow_mul, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by omega), mul_zero, zero_add, coeff_kSeries_pow_mul,
      PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add,
      coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mul_one, coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
      mul_zero, add_zero]

/-- Lemma `\label{l:breaks}`: for every `m ≥ 3`, `p_m` has at least `J_{m - 3}` asymptotic
breaks in log-concavity. -/
theorem exists_finset_asymptoticLogConcavityBreaks {m : ℕ} (hm : 3 ≤ m) :
    ∃ B : Finset ℕ, B.card ≥ jacobsthalNum (m - 3) ∧
      ∀ u ∈ B, HasAsymptoticLogConcavityBreakAt m u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | _ | r
    · omega
    · omega
    · omega
    · refine ⟨∅, ?_, fun u hu ↦ by simp at hu⟩
      simp [jacobsthalNum_zero]
    · refine ⟨{2}, ?_, fun u hu ↦ ?_⟩
      · simp [jacobsthalNum_one]
      · simp only [Finset.mem_singleton] at hu
        subst hu
        rw [hasAsymptoticLogConcavityBreakAt_iff]
        obtain ⟨hc1, hc2, hc3⟩ := coeff_deformedJacobsthal_four_123
        have hd1 : ((deformedJacobsthalRaw 4).coeff 1).natDegree = 2 :=
          natDegree_coeff_deformedJacobsthalRaw_eq_of_coeff_eq (by omega)
            (by rw [jacobsthalNum_four]; omega) hc1
        have hd2 : ((deformedJacobsthalRaw 4).coeff 2).natDegree = 4 :=
          natDegree_coeff_deformedJacobsthalRaw_eq_of_coeff_eq (by omega)
            (by rw [jacobsthalNum_four]; omega) hc2
        have hd3 : ((deformedJacobsthalRaw 4).coeff 3).natDegree = 8 :=
          natDegree_coeff_deformedJacobsthalRaw_eq_of_coeff_eq (by omega)
            (by rw [jacobsthalNum_four]; omega) hc3
        rw [hd1, hd2, hd3, jacobsthalNum_four]
        omega
    · set m' := r + 5
      have hm'5 : 5 ≤ m' := by omega
      have hJ : jacobsthalNum m' = jacobsthalNum (m' - 1) + 2 * jacobsthalNum (m' - 2) :=
        jacobsthalNum_rec (by omega)
      have hJ3 : jacobsthalNum (m' - 3) =
          jacobsthalNum (m' - 4) + 2 * jacobsthalNum (m' - 5) := by
        rw [show m' - 4 = (m' - 3) - 1 by omega, show m' - 5 = (m' - 3) - 2 by omega]
        exact jacobsthalNum_rec (by omega)
      obtain ⟨B1, hB1_card, hB1⟩ := ih (m' - 1) (by omega) (by omega)
      obtain ⟨B2, hB2_card, hB2⟩ := ih (m' - 2) (by omega) (by omega)
      rw [show m' - 1 - 3 = m' - 4 by omega] at hB1_card
      rw [show m' - 2 - 3 = m' - 5 by omega] at hB2_card
      rcases Nat.even_or_odd m' with hev | hod
      · have hrec :
            deformedJacobsthal m' =
              deformedJacobsthal (m' - 1) +
                jacobsthalMonomial (m' - 1) * deformedJacobsthal (m' - 2) +
                jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                  deformedJacobsthal (m' - 2) := by
          rw [deformedJacobsthal_of_even (by omega) hev]
          ring
        have hblk1 : ∀ u ∈ B1, HasAsymptoticLogConcavityBreakAt m' (0 + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 0) (by omega) (by omega)
            (by omega) (fun i hi ↦ ?_) (hB1 u hu)
          rw [zero_add, hrec, map_add, map_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_lt hi,
            coeff_jacobsthalMonomial_mul_two_deformedJacobsthal_lt (by omega),
            add_zero, add_zero, pow_zero, one_mul]
        have hblk2 : ∀ u ∈ B2,
            HasAsymptoticLogConcavityBreakAt m' (jacobsthalNum (m' - 1) + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 2 ^ (m' - 1)) (by omega) (by omega)
            (by omega) (fun i hi ↦ ?_) (hB2 u hu)
          rw [hrec, map_add, map_add, coeff_deformedJacobsthal_of_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_add,
            coeff_jacobsthalMonomial_mul_two_deformedJacobsthal_lt (by omega), add_zero]
        have hblk3 : ∀ u ∈ B2,
            HasAsymptoticLogConcavityBreakAt m'
              (jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 2 ^ (m' - 1) + 2 ^ (m' - 2))
            (by omega) (by omega) (by omega) (fun i hi ↦ ?_) (hB2 u hu)
          rw [hrec, map_add, map_add, coeff_deformedJacobsthal_of_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_mul_two_deformedJacobsthal_add]
        let S2 := B2.image (fun u ↦ jacobsthalNum (m' - 1) + u)
        let S3 := B2.image (fun u ↦ jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) + u)
        have hd12 : Disjoint B1 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB1 x hx1)).2.1
          rw [Finset.mem_image] at hx2
          rcases hx2 with ⟨u, _, hu⟩
          omega
        have hd13 : Disjoint B1 S3 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx3
          have hx_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB1 x hx1)).2.1
          rw [Finset.mem_image] at hx3
          rcases hx3 with ⟨u, _, hu⟩
          omega
        have hd23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro x hx2 hx3
          rw [Finset.mem_image] at hx2 hx3
          rcases hx2 with ⟨u, hu, rfl⟩
          rcases hx3 with ⟨v, _, hv⟩
          have hu_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB2 u hu)).2.1
          omega
        refine ⟨B1 ∪ S2 ∪ S3, ?_, fun u hu ↦ ?_⟩
        · have hS2 : S2.card = B2.card :=
            Finset.card_image_of_injective B2 (add_right_injective _)
          have hS3 : S3.card = B2.card :=
            Finset.card_image_of_injective B2 (add_right_injective _)
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            Finset.card_union_of_disjoint hd12, hS2, hS3, hJ3]
          omega
        · simp only [Finset.mem_union, Finset.mem_image, S2, S3] at hu
          rcases hu with (hu | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
          · simpa using hblk1 u hu
          · exact hblk2 v hv
          · exact hblk3 v hv
      · have hrec :
            deformedJacobsthal m' =
              deformedJacobsthal (m' - 2) +
                jacobsthalMonomial (m' - 2) * deformedJacobsthal (m' - 2) +
                jacobsthalMonomial (m' - 2) ^ 2 * deformedJacobsthal (m' - 1) := by
          rw [deformedJacobsthal_of_odd (by omega) hod]
          ring
        have hblk1 : ∀ u ∈ B2, HasAsymptoticLogConcavityBreakAt m' (0 + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 0) (by omega) (by omega)
            (by omega) (fun i hi ↦ ?_) (hB2 u hu)
          rw [zero_add, hrec, map_add, map_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_lt hi,
            coeff_jacobsthalMonomial_sq_mul_deformedJacobsthal_lt (by omega),
            add_zero, add_zero, pow_zero, one_mul]
        have hblk2 : ∀ u ∈ B2,
            HasAsymptoticLogConcavityBreakAt m' (jacobsthalNum (m' - 2) + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 2 ^ (m' - 2)) (by omega) (by omega)
            (by omega) (fun i hi ↦ ?_) (hB2 u hu)
          rw [hrec, map_add, map_add, coeff_deformedJacobsthal_of_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_add,
            coeff_jacobsthalMonomial_sq_mul_deformedJacobsthal_lt (by omega), add_zero]
        have hblk3 : ∀ u ∈ B1,
            HasAsymptoticLogConcavityBreakAt m' (2 * jacobsthalNum (m' - 2) + u) := by
          intro u hu
          refine hasAsymptoticLogConcavityBreakAt_shift (A := 2 * 2 ^ (m' - 2)) (by omega)
            (by omega) (by omega) (fun i hi ↦ ?_) (hB1 u hu)
          rw [hrec, map_add, map_add, coeff_deformedJacobsthal_of_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_mul_deformedJacobsthal_ge (by omega), zero_add,
            coeff_jacobsthalMonomial_sq_mul_deformedJacobsthal_add]
        let S2 := B2.image (fun u ↦ jacobsthalNum (m' - 2) + u)
        let S3 := B1.image (fun u ↦ 2 * jacobsthalNum (m' - 2) + u)
        have hd12 : Disjoint B2 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB2 x hx1)).2.1
          rw [Finset.mem_image] at hx2
          rcases hx2 with ⟨u, _, hu⟩
          omega
        have hd13 : Disjoint B2 S3 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx3
          have hx_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB2 x hx1)).2.1
          rw [Finset.mem_image] at hx3
          rcases hx3 with ⟨u, _, hu⟩
          omega
        have hd23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro x hx2 hx3
          rw [Finset.mem_image] at hx2 hx3
          rcases hx2 with ⟨u, hu, rfl⟩
          rcases hx3 with ⟨v, _, hv⟩
          have hu_lt := ((hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB2 u hu)).2.1
          omega
        refine ⟨B2 ∪ S2 ∪ S3, ?_, fun u hu ↦ ?_⟩
        · have hS2 : S2.card = B2.card :=
            Finset.card_image_of_injective B2 (add_right_injective _)
          have hS3 : S3.card = B1.card :=
            Finset.card_image_of_injective B1 (add_right_injective _)
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            Finset.card_union_of_disjoint hd12, hS2, hS3, hJ3]
          omega
        · simp only [Finset.mem_union, Finset.mem_image, S2, S3] at hu
          rcases hu with (hu | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
          · simpa using hblk1 u hu
          · exact hblk2 v hv
          · exact hblk3 v hv

/-! ### 4. Corollary `\label{c:final}` and Galvin Question 3.2 -/

/-- Index reflection preserves strict log-convexity between `p.reverse` and `p` inside
`[1, deg p]`. -/
theorem isStrictLogConvexAt_reverse_iff {R : Type*} [CommSemiring R] [PartialOrder R] (p : R[X])
    {u : ℕ} (hu1 : 1 ≤ u) (hud : u + 1 ≤ p.natDegree) :
    IsStrictLogConvexAt (fun j ↦ p.reverse.coeff j) u ↔
      IsStrictLogConvexAt (fun j ↦ p.coeff j) (p.natDegree - u) := by
  simp only [isStrictLogConvexAt_iff]
  have h0 : p.reverse.coeff (u - 1) = p.coeff (p.natDegree - u + 1) := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega),
      show p.natDegree - (u - 1) = p.natDegree - u + 1 by omega]
  have h1 : p.reverse.coeff u = p.coeff (p.natDegree - u) := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
  have h2 : p.reverse.coeff (u + 1) = p.coeff (p.natDegree - u - 1) := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega),
      show p.natDegree - (u + 1) = p.natDegree - u - 1 by omega]
  rw [h0, h1, h2, mul_comm (p.coeff (p.natDegree - u + 1)) (p.coeff (p.natDegree - u - 1))]
  have hv1 : 1 ≤ p.natDegree - u := by omega
  simp [hu1, hv1]

private lemma jacobsthalNum_le_natDegree_treeIndepPoly_odd (m k : ℕ) :
    jacobsthalNum m ≤ (treeIndepPoly m (2 * k + 1)).natDegree := by
  have hdeg := natDegree_treeIndepPoly_odd_eq m k
  have hJ := three_mul_jacobsthalNum_int m
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hJ6 : 6 * (jacobsthalNum m : ℤ) ≤ 2 * (2 ^ m : ℤ) + 2 := by
    rcases Nat.even_or_odd m with hev | hod
    · rw [hev.neg_one_pow] at hJ; omega
    · rw [hod.neg_one_pow] at hJ; omega
  have hJnat : 6 * jacobsthalNum m ≤ 2 * 2 ^ m + 2 := by exact_mod_cast hJ6
  have hdeg6 : 10 * 2 ^ m - 6 ≤ 6 * (treeIndepPoly m (2 * k + 1)).natDegree := by
    split_ifs at hdeg <;> omega
  omega

/-- Every asymptotic log-concavity break `u` in `p_m` produces an eventual strict log-convexity
break at `u` in `(treeIndepPoly m (2 * k + 1)).reverse`. -/
theorem eventually_isStrictLogConvexAt_reverse_treeIndepPoly {m u : ℕ} (hm : 1 ≤ m)
    (hu : HasAsymptoticLogConcavityBreakAt m u) :
    ∀ᶠ k in Filter.atTop,
      IsStrictLogConvexAt (fun j ↦ (treeIndepPoly m (2 * k + 1)).reverse.coeff j) u := by
  rw [hasAsymptoticLogConcavityBreakAt_iff] at hu
  rcases hu with ⟨hu1, hult, hdeg⟩
  have hmain := modXPowEq_iff_coeff.mp (modXPowEq_reverseTreeIndepSeries (jacobsthalNum m) hm)
  have hmk : ∀ j < jacobsthalNum m,
      Asymptotics.ThetaDioid.mk
          (fun k ↦ (((treeIndepPoly m (2 * k + 1)).reverse.coeff j : ℕ) : ℝ≥0)) =
        Asymptotics.ThetaDioid.scale ^ ((deformedJacobsthalRaw m).coeff j).natDegree := by
    intro j hj
    have hj' := hmain j hj
    rw [coeff_reverseTreeIndepSeries, map_add, jacobsthalMonomial_def, mul_assoc,
      coeff_kSeries_pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      mul_zero, add_zero, coeff_deformedJacobsthal_of_lt hm hj] at hj'
    exact hj'
  have hleft :
      Asymptotics.ThetaDioid.mk
          (fun k ↦ ((((treeIndepPoly m (2 * k + 1)).reverse.coeff u) ^ 2 : ℕ) : ℝ≥0)) =
        Asymptotics.ThetaDioid.scale ^ (2 * ((deformedJacobsthalRaw m).coeff u).natDegree) := by
    have hfun :
        (fun k ↦ ((((treeIndepPoly m (2 * k + 1)).reverse.coeff u) ^ 2 : ℕ) : ℝ≥0)) =
          (fun k ↦ (((treeIndepPoly m (2 * k + 1)).reverse.coeff u : ℕ) : ℝ≥0)) ^ 2 := by
      ext k
      simp
    rw [hfun, map_pow, hmk u (by omega), ← pow_mul, mul_comm _ 2]
  have hright :
      Asymptotics.ThetaDioid.mk
          (fun k ↦
            (((treeIndepPoly m (2 * k + 1)).reverse.coeff (u - 1) *
              (treeIndepPoly m (2 * k + 1)).reverse.coeff (u + 1) : ℕ) : ℝ≥0)) =
        Asymptotics.ThetaDioid.scale ^
          (((deformedJacobsthalRaw m).coeff (u - 1)).natDegree +
            ((deformedJacobsthalRaw m).coeff (u + 1)).natDegree) := by
    have hfun :
        (fun k ↦
            (((treeIndepPoly m (2 * k + 1)).reverse.coeff (u - 1) *
              (treeIndepPoly m (2 * k + 1)).reverse.coeff (u + 1) : ℕ) : ℝ≥0)) =
          (fun k ↦ (((treeIndepPoly m (2 * k + 1)).reverse.coeff (u - 1) : ℕ) : ℝ≥0)) *
            (fun k ↦ (((treeIndepPoly m (2 * k + 1)).reverse.coeff (u + 1) : ℕ) : ℝ≥0)) := by
      ext k
      simp
    rw [hfun, map_mul, hmk (u - 1) (by omega), hmk (u + 1) (by omega), ← pow_add]
  refine (Asymptotics.ThetaDioid.eventually_lt_nat_of_mk_eq_scale_pow hleft hright hdeg).mono
    fun k hk ↦ ?_
  exact ⟨hu1, hk⟩

/-- Corollary `\label{c:final}` for `(treeIndepPoly m n).reverse`: for `m ≥ 3` and every
sufficiently large odd `n`, `(treeIndepPoly m n).reverse` has at least `J_{m - 3}` strict
log-convexity breaks. -/
theorem exists_breaks_logConcavity_reverseTreeIndepPoly {m : ℕ} (hm : 3 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N ≤ n →
      ∃ U : Finset ℕ, U.card ≥ jacobsthalNum (m - 3) ∧
        ∀ u ∈ U, 1 ≤ u ∧ u + 1 ≤ (treeIndepPoly m n).reverse.natDegree ∧
          IsStrictLogConvexAt (fun j ↦ (treeIndepPoly m n).reverse.coeff j) u := by
  obtain ⟨B, hB_card, hB⟩ := exists_finset_asymptoticLogConcavityBreaks hm
  have hev : ∀ᶠ k in Filter.atTop, ∀ u ∈ B,
      IsStrictLogConvexAt (fun j ↦ (treeIndepPoly m (2 * k + 1)).reverse.coeff j) u :=
    B.finite_toSet.eventually_all.mpr fun u hu ↦
      eventually_isStrictLogConvexAt_reverse_treeIndepPoly (by omega) (hB u hu)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  refine ⟨2 * K₀ + 1, fun n hn hNn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hn
  refine ⟨B, hB_card, fun u hu ↦ ?_⟩
  have hu_break := (hasAsymptoticLogConcavityBreakAt_iff _ _).mp (hB u hu)
  have hdeg_le : jacobsthalNum m ≤ (treeIndepPoly m (2 * k + 1)).natDegree :=
    jacobsthalNum_le_natDegree_treeIndepPoly_odd m k
  have hrev_deg :
      (treeIndepPoly m (2 * k + 1)).reverse.natDegree =
        (treeIndepPoly m (2 * k + 1)).natDegree := by
    rw [natDegree_reverse_treeIndepPoly, natDegree_treeIndepPoly]
  exact ⟨hu_break.1, by omega, hK₀ k (by omega) u hu⟩

/-- Corollary `\label{c:final}` for `(treeIndepPoly m n).coeff`: for `m ≥ 3` and every
sufficiently large odd `n`, `treeIndepPoly m n` has at least `J_{m - 3}` strict log-convexity
breaks. -/
theorem exists_breaks_logConcavity_treeIndepPoly_coeff {m : ℕ} (hm : 3 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N ≤ n →
      ∃ U : Finset ℕ, U.card ≥ jacobsthalNum (m - 3) ∧
        ∀ i ∈ U, 1 ≤ i ∧ i + 1 ≤ (treeIndepPoly m n).natDegree ∧
          IsStrictLogConvexAt (fun j ↦ (treeIndepPoly m n).coeff j) i := by
  obtain ⟨N, hN⟩ := exists_breaks_logConcavity_reverseTreeIndepPoly hm
  refine ⟨N, fun n hn hNn ↦ ?_⟩
  obtain ⟨B, hB_card, hB⟩ := hN n hn hNn
  have hrev_deg : (treeIndepPoly m n).reverse.natDegree = (treeIndepPoly m n).natDegree := by
    rw [natDegree_reverse_treeIndepPoly, natDegree_treeIndepPoly]
  refine ⟨B.image (fun u ↦ (treeIndepPoly m n).natDegree - u), ?_, fun i hi ↦ ?_⟩
  · have hinj : Set.InjOn (fun u ↦ (treeIndepPoly m n).natDegree - u) (B : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have h1 := (hB u₁ hu₁).2.1
      have h2 := (hB u₂ hu₂).2.1
      rw [hrev_deg] at h1 h2
      dsimp only at hEq
      omega
    rw [Finset.card_image_of_injOn hinj]
    exact hB_card
  · rw [Finset.mem_image] at hi
    rcases hi with ⟨u, hu, rfl⟩
    obtain ⟨hu1, hud, hconv⟩ := hB u hu
    rw [hrev_deg] at hud
    refine ⟨by omega, by omega, ?_⟩
    exact (isStrictLogConvexAt_reverse_iff (treeIndepPoly m n) hu1 hud).mp hconv

/-- Corollary `\label{c:final}`: for `m ≥ 3` and every sufficiently large odd `n`, the
independence sequence `j ↦ (sphericallySymmetricTree2m1n m n).indepSetCount j` of `T(2^m 1^n)`
has at least `J_{m - 3}` breaks in log-concavity (`IsStrictLogConvexAt`, hence
`¬ IsLogConcaveAt`). -/
theorem exists_breaks_logConcavity_treeIndepPoly {m : ℕ} (hm : 3 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N ≤ n →
      ∃ U : Finset ℕ, U.card ≥ jacobsthalNum (m - 3) ∧
        ∀ i ∈ U, 1 ≤ i ∧ i + 1 ≤ (treeIndepPoly m n).natDegree ∧
          IsStrictLogConvexAt (fun j ↦ (sphericallySymmetricTree2m1n m n).indepSetCount j) i := by
  obtain ⟨N, hN⟩ := exists_breaks_logConcavity_treeIndepPoly_coeff hm
  refine ⟨N, fun n hn hNn ↦ ?_⟩
  obtain ⟨U, hU_card, hU⟩ := hN n hn hNn
  refine ⟨U, hU_card, fun i hi ↦ ?_⟩
  obtain ⟨hi1, hid, hconv⟩ := hU i hi
  have hfun : (fun j ↦ (treeIndepPoly m n).coeff j) =
      fun j ↦ (sphericallySymmetricTree2m1n m n).indepSetCount j := by
    ext j
    exact coeff_treeIndepPoly m n j
  rw [hfun] at hconv
  exact ⟨hi1, hid, hconv⟩

/-- Affirmative answer to Galvin Question 3.2: for every `r : ℕ`, there exists a spherically
symmetric tree `T(2^m 1^n)` (with `n` odd) whose independence sequence has strictly more than `r`
breaks in log-concavity. -/
theorem bencs_galvin_question_3_2 (r : ℕ) :
    ∃ m n : ℕ, Odd n ∧ ∃ U : Finset ℕ, U.card > r ∧
      ∀ i ∈ U, 1 ≤ i ∧ i + 1 ≤ (treeIndepPoly m n).natDegree ∧
        IsStrictLogConvexAt (fun j ↦ (sphericallySymmetricTree2m1n m n).indepSetCount j) i := by
  obtain ⟨N, hN⟩ := exists_breaks_logConcavity_treeIndepPoly (m := r + 5) (by omega)
  obtain ⟨U, hU_card, hU⟩ := hN (2 * N + 1) ⟨N, rfl⟩ (by omega)
  refine ⟨r + 5, 2 * N + 1, ⟨N, rfl⟩, U, ?_, hU⟩
  have hlt : r < jacobsthalNum (r + 2) := lt_jacobsthalNum_add_two r
  rw [show r + 5 - 3 = r + 2 by omega] at hU_card
  omega

end Papers.arxiv_2610_04172
