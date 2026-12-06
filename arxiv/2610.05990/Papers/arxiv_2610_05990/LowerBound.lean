module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.GroupTheory.Geometric.RapidDecay.HaagerupSphere
public import Papers.arxiv_2610_05990.Defs
public import Papers.arxiv_2610_05990.SobolevAlg

import TauCeti.Computability.RE

/-!
# Word-Problem Necessity and Fritz–Netzer–Thom Left-Computable Lower Bounds

Formalization of the lower-bound direction of Goldbring (`RD.tex`, `arXiv:2610.05990v1`,
lines 156 & 234):

1. **Word-problem necessity**: `sqrt_two_le_norm_one_sub_single` shows $\sqrt{2} \le
   \|1 - \lambda_g\|_{C^*_r(G)}$ for $g \ne 1$, whence computable reduced $C^*$-norm forces
   solvable word problem (`hasSolvableWordProblemOn_of_hasComputableReducedNormOn`,
   `hasSolvableWordProblem_of_hasComputableReducedNorm`).
2. **Fritz–Netzer–Thom left-computable lower bounds**: $\ell^2(G)$-density of $\mathbb{Q}(i)[S^*]$
   (`dense_range_groupAlgebraToLeftRegular_evalFormalComb`), strict rational lower-bound
   characterization `rat_lt_norm_reducedGroupCStar_iff`, computable enumerability
   `rePred_rat_lt_norm_reducedGroupCStar_of_hasSolvableWordProblemOn`, and left-computability of
   the reduced norm (`isLeftComputableReal_norm_reducedGroupCStar_of_hasSolvableWordProblem`).
3. **Finite-group sanity witnesses**: `hasSolvableWordProblem_punit`,
   `hasSolvableWordProblem_zmodTwo`, `not_hasComputableReducedNorm_of_not_hasSolvableWordProblem`.

## Main declarations

- `Papers.arxiv_2610_05990.sqrt_two_le_norm_one_sub_single`,
  `hasSolvableWordProblemOn_of_hasComputableReducedNormOn`,
  `hasSolvableWordProblem_of_hasComputableReducedNorm`.
- `Papers.arxiv_2610_05990.dense_range_groupAlgebraToLeftRegular_evalFormalComb`,
  `rat_lt_norm_reducedGroupCStar_iff`,
  `rePred_rat_lt_norm_reducedGroupCStar_of_hasSolvableWordProblemOn`,
  `isLeftComputableReal_norm_reducedGroupCStar_of_hasSolvableWordProblem`.
- `Papers.arxiv_2610_05990.hasSolvableWordProblem_punit`,
  `hasSolvableWordProblem_zmodTwo`, `not_hasComputableReducedNorm_of_not_hasSolvableWordProblem`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 156 & 234).

## Formalization Notes

None.
-/

public section

open scoped ENNReal GroupStarAlgebra Topology

namespace Papers.arxiv_2610_05990

open Computability PaperLib
open scoped Papers.arxiv_2610_05990

section WordProblemNecessity

/-- Norm lower bound $\sqrt{2} \le \|1 - \lambda_g\|_{C^*_r(G)}$ whenever $g \ne 1$ in $G$. -/
theorem sqrt_two_le_norm_one_sub_single {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    Real.sqrt 2 ≤
      ‖PaperLib.groupAlgebraToReducedGroupCStar G (1 - MonoidAlgebra.single g 1)‖ := by
  classical
  let ξ := PaperLib.ell2Basis G 1
  let T := PaperLib.groupAlgebraToLeftRegular G (1 - MonoidAlgebra.single g 1)
  let η := T ξ
  have hnorm :
      ‖η‖ ≤ ‖PaperLib.groupAlgebraToReducedGroupCStar G (1 - MonoidAlgebra.single g 1)‖ := by
    rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
    simpa [η, T, ξ, PaperLib.norm_ell2Basis] using T.le_opNorm ξ
  have hη : η = PaperLib.ell2Basis G 1 - PaperLib.ell2Basis G g := by
    dsimp only [η, T, ξ]
    simp only [map_sub, map_one, sub_apply, PaperLib.groupAlgebraToLeftRegular_single, one_smul,
      PaperLib.leftRegularCLM_ell2Basis, mul_one]; simp
  have h1 : ‖η 1‖ ^ 2 = 1 := by
    rw [show η 1 = 1 by rw [hη]; simp [PaperLib.ell2Basis_apply_of_ne hg.symm], norm_one, one_pow]
  have hg' : ‖η g‖ ^ 2 = 1 := by
    rw [show η g = -1 by rw [hη]; simp [PaperLib.ell2Basis_apply_of_ne hg],
      norm_neg, norm_one, one_pow]
  have hsum := lp.sum_rpow_le_norm_rpow (p := (2 : ENNReal)) (by norm_num) η ({1, g} : Finset G)
  rw [Finset.sum_pair hg.symm] at hsum
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, h1, hg'] at hsum; norm_num at hsum
  exact (Real.sqrt_le_sqrt hsum).trans ((Real.sqrt_sq (norm_nonneg η)).le.trans hnorm)

/-- If the reduced $C^*$-norm is computable relative to `val`, then the word problem on `val`
is solvable. -/
theorem hasSolvableWordProblemOn_of_hasComputableReducedNormOn {S G : Type*} [Group G]
    [Primcodable S] {val : S → G} (hnorm : HasComputableReducedNormOn val) :
    HasSolvableWordProblemOn val := by
  obtain ⟨approx, hcomp, hspec⟩ := hasComputableReducedNormOn_iff.mp hnorm
  let testComb : List S → FormalComb S := fun w ↦ [(1, []), (-1, w)]
  have htestComb : Computable testComb :=
    Computable.list_cons.comp (Computable.const ((1 : GaussianRat), ([] : List S)))
      (Computable.list_cons.comp ((Computable.const (-1 : GaussianRat)).pair Computable.id)
        (Computable.const ([] : FormalComb S)))
  have hpred : ComputablePred fun w : List S ↦ (approx (testComb w, (1 / 2 : ℚ))).2 < 1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.snd.comp (hcomp.comp (htestComb.pair (Computable.const (1 / 2 : ℚ))))).pair
        (Computable.const (1 : ℚ)), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  refine hasSolvableWordProblemOn_iff.mpr (hpred.of_eq fun w ↦ ?_)
  have heval : evalFormalComb val (testComb w) = 1 - MonoidAlgebra.single (evalWord val w) 1 := by
    simp [testComb, MonoidAlgebra.one_def, sub_eq_add_neg]
  obtain ⟨hle, hlen, hlo, hhi⟩ := hspec (testComb w) (1 / 2) (by norm_num)
  rw [heval] at hlo hhi
  refine ⟨fun hb ↦ by_contra fun hne ↦ ?_, fun hw ↦ ?_⟩
  · have h2 := (sqrt_two_le_norm_one_sub_single hne).trans hhi
    have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hb' : ((approx (testComb w, 1 / 2)).2 : ℝ) < 1 := by exact_mod_cast hb
    linarith
  · rw [hw, ← MonoidAlgebra.one_def, sub_self, map_zero, norm_zero] at hlo
    have ha0 : (approx (testComb w, 1 / 2)).1 ≤ 0 := Rat.cast_nonpos.mp hlo; linarith

/-- Necessity of solvable word problem for intrinsic computability of the reduced $C^*$-norm. -/
theorem hasSolvableWordProblem_of_hasComputableReducedNorm {G : Type*} [Group G]
    (hnorm : HasComputableReducedNorm G) : HasSolvableWordProblem G :=
  let ⟨k, val, hS, hnormOn⟩ := hasComputableReducedNorm_iff.mp hnorm
  hasSolvableWordProblem_iff.mpr
    ⟨k, val, hS, hasSolvableWordProblemOn_of_hasComputableReducedNormOn hnormOn⟩

end WordProblemNecessity

section FritzNetzerThomLowerBound

private lemma norm_sq_groupAlgebraToLeftRegular_ell2Basis_one {G : Type*} [Group G]
    (f : MonoidAlgebra ℂ G) :
    ‖PaperLib.groupAlgebraToLeftRegular G f (PaperLib.ell2Basis G 1)‖ ^ 2 =
      ∑ g ∈ f.coeff.support, ‖f.coeff g‖ ^ 2 := by
  set ξ := PaperLib.groupAlgebraToLeftRegular G f (PaperLib.ell2Basis G 1)
  have hhas : HasSum (fun g : G ↦ ‖ξ g‖ ^ 2) (‖ξ‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) ξ
  have hfin : ∑ g ∈ f.coeff.support, ‖ξ g‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine (tsum_eq_sum fun g hg ↦ ?_).symm.trans hhas.tsum_eq
    rw [show ξ g = f.coeff g from PaperLib.groupAlgebraToLeftRegular_ell2Basis_one f g,
      Finsupp.notMem_support_iff.mp hg, norm_zero, sq, mul_zero]
  exact hfin.symm.trans (Finset.sum_congr rfl fun g _ ↦ by
    rw [show ξ g = f.coeff g from PaperLib.groupAlgebraToLeftRegular_ell2Basis_one f g])

private lemma lp_single_eq_smul_ell2Basis {G : Type*} [DecidableEq G] (g : G) (c : ℂ) :
    lp.single (E := fun _ : G ↦ ℂ) 2 g c = c • PaperLib.ell2Basis G g := by
  ext x; by_cases hx : x = g
  · subst hx; simp [PaperLib.ell2Basis_apply_self, lp.single_apply]
  · simp [lp.single_apply, hx]

/-- Density of `λ(evalFormalComb val u) δ₁` in $\ell^2(G, \mathbb{C})$ for any symmetric
generating valuation `val : S → G`. -/
theorem dense_range_groupAlgebraToLeftRegular_evalFormalComb {S G : Type*} [Group G]
    {val : S → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val)) :
    Dense {ξ : lp (fun _ : G ↦ ℂ) 2 | ∃ u : FormalComb S,
      PaperLib.groupAlgebraToLeftRegular G (evalFormalComb val u)
        (PaperLib.ell2Basis G 1) = ξ} := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [Metric.dense_iff]; intro ξ ε hε
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp (lp.hasSum_single (p := (2 : ENNReal))
      (by norm_num) ξ)) (ε / 2) (half_pos hε)
  let δ := (ε / 2) / ((F.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  choose c hc using fun g : G ↦ exists_gaussianRat_norm_sub_lt (ξ g) hδ
  choose w hw using fun g : G ↦ exists_list_evalWord_eq_length_eq_wordLength hS g
  let u : FormalComb S := F.toList.map fun g ↦ (c g, w g)
  have heval_u :
      PaperLib.groupAlgebraToLeftRegular G (evalFormalComb val u) (PaperLib.ell2Basis G 1) =
        ∑ g ∈ F, gaussianRatToComplex (c g) • PaperLib.ell2Basis G g := by
    have hgen : ∀ L : List G, L.Nodup → PaperLib.groupAlgebraToLeftRegular G
          (evalFormalComb val (L.map fun g ↦ (c g, w g))) (PaperLib.ell2Basis G 1) =
        ∑ g ∈ L.toFinset, gaussianRatToComplex (c g) • PaperLib.ell2Basis G g := fun L hL ↦ by
      induction L with | nil => simp | cons g L ih =>
        obtain ⟨hg_not, hL'⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, evalFormalComb_cons, map_add, add_apply, ih hL',
          List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hg_not), (hw g).1,
          PaperLib.groupAlgebraToLeftRegular_single, smul_apply,
          PaperLib.leftRegularCLM_ell2Basis, mul_one]
    simpa [u] using hgen F.toList F.nodup_toList
  have hdist2 : dist (∑ g ∈ F, gaussianRatToComplex (c g) • PaperLib.ell2Basis G g)
      (∑ g ∈ F, lp.single 2 g (ξ g)) < ε / 2 := by
    simp_rw [lp_single_eq_smul_ell2Basis]; rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    have hterm : ∀ g ∈ F, ‖gaussianRatToComplex (c g) • PaperLib.ell2Basis G g -
        ξ g • PaperLib.ell2Basis G g‖ < δ := fun g _ ↦ by
      rw [← sub_smul, norm_smul, PaperLib.norm_ell2Basis, mul_one, norm_sub_rev]; exact hc g
    calc ‖∑ g ∈ F, (gaussianRatToComplex (c g) • PaperLib.ell2Basis G g -
            ξ g • PaperLib.ell2Basis G g)‖
        ≤ ∑ g ∈ F, ‖gaussianRatToComplex (c g) • PaperLib.ell2Basis G g -
            ξ g • PaperLib.ell2Basis G g‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ F, δ := Finset.sum_le_sum fun g hg ↦ (hterm g hg).le
      _ < ε / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]; dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
  exact ⟨_, (dist_triangle _ _ _).trans_lt (by rw [heval_u]; linarith [hF F le_rfl]), ⟨u, rfl⟩⟩

/-- Rational lower-bound characterization of `‖λ(x)‖_{C^*_r(G)}` using `sobolevNormSqByWP`
(Fritz–Netzer–Thom, `RD.tex` line 234). -/
theorem rat_lt_norm_reducedGroupCStar_iff {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    (x : FormalComb (Fin k)) (p : ℚ) :
    (p : ℝ) < ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ↔
      p < 0 ∨ ∃ u : FormalComb (Fin k),
        0 < sobolevNormSqByWP k wp u 0 ∧
        p ^ 2 * sobolevNormSqByWP k wp u 0 < sobolevNormSqByWP k wp (mulFormalComb x u) 0 := by
  let T := PaperLib.groupAlgebraToLeftRegular G (evalFormalComb val x)
  let evalVec : FormalComb (Fin k) → lp (fun _ : G ↦ ℂ) 2 := fun y ↦
    PaperLib.groupAlgebraToLeftRegular G (evalFormalComb val y) (PaperLib.ell2Basis G 1)
  have hsob0 : ∀ y : FormalComb (Fin k),
      ((sobolevNormSqByWP k wp y 0 : ℚ) : ℝ) = ‖evalVec y‖ ^ 2 := fun y ↦ by
    rw [cast_sobolevNormSqByWP_eq hS hwp y 0, norm_sq_groupAlgebraToLeftRegular_ell2Basis_one]; simp
  have hTmul : ∀ u : FormalComb (Fin k), evalVec (mulFormalComb x u) = T (evalVec u) := fun u ↦ by
    dsimp only [evalVec, T]; rw [evalFormalComb_mulFormalComb, map_mul]; rfl
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]; change (p : ℝ) < ‖T‖ ↔ _
  constructor
  · intro hp; by_cases hp0 : p < 0; · exact Or.inl hp0
    refine Or.inr ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Rat.cast_nonneg.mpr (not_lt.mp hp0)
    obtain ⟨ξ, hξ⟩ : ∃ ξ : lp (fun _ : G ↦ ℂ) 2, (p : ℝ) * ‖ξ‖ < ‖T ξ‖ := by
      by_contra! hle; exact hp.not_ge (T.opNorm_le_bound hp_nn hle)
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hξ
    let η : ℝ := min (‖ξ‖ / 2) ((‖T ξ‖ - (p : ℝ) * ‖ξ‖) / (2 * (‖T‖ + (p : ℝ) + 1)))
    have hη_pos : 0 < η := lt_min (half_pos hξ_pos) (div_pos (sub_pos.mpr hξ) (by positivity))
    obtain ⟨_, hζ_ball, u, rfl⟩ := Metric.dense_iff.mp
      (dense_range_groupAlgebraToLeftRegular_evalFormalComb hS) ξ η hη_pos
    have hdist : ‖evalVec u - ξ‖ < η := by simpa [evalVec, dist_eq_norm] using hζ_ball
    have hnorm_u : 0 < ‖evalVec u‖ := by
      have h1 : ‖ξ‖ - ‖evalVec u‖ ≤ ‖evalVec u - ξ‖ := by
        rw [norm_sub_rev (evalVec u) ξ]; exact norm_sub_norm_le ξ (evalVec u)
      linarith [min_le_left (‖ξ‖ / 2) ((‖T ξ‖ - (p : ℝ) * ‖ξ‖) / (2 * (‖T‖ + (p : ℝ) + 1)))]
    have hT_diff : ‖T ξ‖ - ‖T (evalVec u)‖ ≤ ‖T‖ * η := by
      refine (norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      exact (T.le_opNorm (ξ - evalVec u)).trans
        (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hdist.le (norm_nonneg T))
    have hnorm_diff : ‖evalVec u‖ - ‖ξ‖ ≤ η := (norm_sub_norm_le _ _).trans hdist.le
    have hη2 : η * (‖T‖ + (p : ℝ)) < ‖T ξ‖ - (p : ℝ) * ‖ξ‖ := by
      have h1 : η * (‖T‖ + (p : ℝ) + 1) ≤ (‖T ξ‖ - (p : ℝ) * ‖ξ‖) / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
      nlinarith [hη_pos]
    have hpη : (p : ℝ) * ‖evalVec u‖ ≤ (p : ℝ) * ‖ξ‖ + (p : ℝ) * η := by
      nlinarith [hp_nn, hnorm_diff]
    have hmul_sq : ((p : ℝ) * ‖evalVec u‖) ^ 2 < ‖T (evalVec u)‖ ^ 2 :=
      sq_lt_sq' (by linarith [mul_nonneg hp_nn hnorm_u.le]) (by linarith)
    refine ⟨u, ?_, ?_⟩
    · rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, hsob0 u]; exact sq_pos_of_pos hnorm_u
    · rw [← Rat.cast_lt (K := ℝ), Rat.cast_mul, Rat.cast_pow, hsob0 u, hsob0 (mulFormalComb x u),
        hTmul u]; simpa [mul_pow] using hmul_sq
  · rintro (hp0 | ⟨u, hu_pos, hlt⟩)
    · exact (Rat.cast_lt_zero.mpr hp0).trans_le (norm_nonneg T)
    · have hu_real : 0 < ‖evalVec u‖ ^ 2 := by rw [← hsob0 u]; exact_mod_cast hu_pos
      have hlt_real : (p : ℝ) ^ 2 * ‖evalVec u‖ ^ 2 < ‖T (evalVec u)‖ ^ 2 := by
        rw [← hsob0 u, ← hTmul u, ← hsob0 (mulFormalComb x u)]; exact_mod_cast hlt
      have hle_op : ‖T (evalVec u)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖evalVec u‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      have hsq : (p : ℝ) ^ 2 < ‖T‖ ^ 2 := by nlinarith
      by_cases hp_neg : (p : ℝ) < 0
      · exact hp_neg.trans_le (norm_nonneg T)
      · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg T) hsq

/-- Computable enumerability (`REPred`) of strict rational lower bounds `(q.2 : ℝ) < ‖x‖_r` on
`FormalComb S × ℚ` whenever the word problem is solvable on `val : S → G`. -/
theorem rePred_rat_lt_norm_reducedGroupCStar_of_hasSolvableWordProblemOn {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val) :
    REPred fun q : FormalComb S × ℚ ↦
      (q.2 : ℝ) < ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val q.1)‖ := by
  obtain ⟨k, val', wp, mapComb, _, hS', hwp_eq, hdec, hmap_comp, hmap_eval⟩ :=
    exists_fin_wordProblem_bridge hS hwp
  have hsob := computable_sobolevNormSqByWP hdec
  have hneg : ComputablePred fun q : FormalComb S × ℚ ↦ q.2 < 0 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, Computable.snd.pair (Computable.const (0 : ℚ)), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have h1 : ComputablePred fun p : (FormalComb S × ℚ) × FormalComb (Fin k) ↦
      0 < sobolevNormSqByWP k wp p.2 0 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair (hsob.comp (Computable.snd.pair (Computable.const 0))),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have h2 : ComputablePred fun p : (FormalComb S × ℚ) × FormalComb (Fin k) ↦
      p.1.2 ^ 2 * sobolevNormSqByWP k wp p.2 0 <
        sobolevNormSqByWP k wp (mulFormalComb (mapComb p.1.1) p.2) 0 :=
    ComputablePred.computable_of_manyOneReducible ⟨_, (computable_rat_mul.comp
      (computable_rat_pow.comp (Computable.snd.comp Computable.fst) (Computable.const 2))
      (hsob.comp (Computable.snd.pair (Computable.const 0)))).pair (hsob.comp
        ((computable_mulFormalComb.comp (hmap_comp.comp (Computable.fst.comp Computable.fst))
          Computable.snd).pair (Computable.const 0))), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  exact (hneg.to_re.or (REPred.exists_primcodable (h1.and h2).to_re)).of_eq fun q ↦ by
    rw [← hmap_eval q.1]
    exact (rat_lt_norm_reducedGroupCStar_iff hS' hwp_eq (mapComb q.1) q.2).symm

/-- Left-computability of `‖groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖` when
`HasSolvableWordProblem G`. -/
theorem isLeftComputableReal_norm_reducedGroupCStar_of_hasSolvableWordProblem {S G : Type*}
    [Group G] [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) (hwp : HasSolvableWordProblem G)
    (x : FormalComb S) :
    IsLeftComputableReal
      ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ := by
  rw [isLeftComputableReal_iff_rePred_lt]
  exact (rePred_rat_lt_norm_reducedGroupCStar_of_hasSolvableWordProblemOn hS
    ((hasSolvableWordProblem_iff_of_isSymmetricGeneratingSet hS).mp hwp)).preimage
    ((Computable.const x).pair Computable.id)

end FritzNetzerThomLowerBound

section SanityWitnesses

/-- Base-case witness: the trivial group `PUnit` has solvable word problem (`k = 0`). -/
theorem hasSolvableWordProblem_punit : HasSolvableWordProblem PUnit :=
  hasSolvableWordProblem_iff.mpr
    ⟨0, Fin.elim0, Group.isSymmetricGeneratingSet_iff.mpr
        ⟨by ext x; simp, eq_top_iff.mpr fun _ _ ↦ Subgroup.one_mem _⟩,
      hasSolvableWordProblemOn_iff.mpr (ComputablePred.computable_iff.mpr
        ⟨fun _ ↦ true, Computable.const true,
          funext fun w ↦ propext (by rw [Subsingleton.elim (evalWord Fin.elim0 w) 1]; simp)⟩)⟩

/-- Nontrivial finite-group witness: `Multiplicative (ZMod 2)` has solvable word problem. -/
theorem hasSolvableWordProblem_zmodTwo : HasSolvableWordProblem (Multiplicative (ZMod 2)) := by
  let val : Fin 1 → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hS : Group.IsSymmetricGeneratingSet (Set.range val) := by
    rw [Group.isSymmetricGeneratingSet_iff]; refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · ext x; simp only [Set.mem_inv, Set.mem_range, val]
      have hneg : -(1 : ZMod 2) = 1 := by decide
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← inv_inv x, ← hi, ← ofAdd_neg, hneg]⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, ← ofAdd_neg, hneg]⟩⟩
    · have hmem : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
        generalize Multiplicative.toAdd x = a; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hmem.elim (fun h0 ↦ (Multiplicative.toAdd.injective h0) ▸ Subgroup.one_mem _)
        (fun h1 ↦ (Multiplicative.toAdd.injective h1) ▸ Subgroup.subset_closure ⟨0, rfl⟩)
  refine hasSolvableWordProblem_iff.mpr ⟨1, val, hS, hasSolvableWordProblemOn_iff.mpr
    (ComputablePred.computable_iff.mpr ⟨fun w : List (Fin 1) ↦ decide (w.length % 2 = 0),
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 0)).to_comp, funext fun w ↦ propext ?_⟩)⟩
  have heval : evalWord val w = Multiplicative.ofAdd ((w.length : ZMod 2)) := by
    induction w with
    | nil => simp | cons _ l ih => simp [evalWord_cons, ih, val, ← ofAdd_add, add_comm]
  rw [heval, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; simp [eq_comm]

/-- Contrapositive necessity: unsolvable word problem implies noncomputable reduced norm. -/
theorem not_hasComputableReducedNorm_of_not_hasSolvableWordProblem {G : Type*} [Group G]
    (hnot : ¬ HasSolvableWordProblem G) : ¬ HasComputableReducedNorm G :=
  fun hnorm ↦ hnot (hasSolvableWordProblem_of_hasComputableReducedNorm hnorm)

end SanityWitnesses

end Papers.arxiv_2610_05990

end
