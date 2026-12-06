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

public import PaperLib.GroupTheory.Geometric.RapidDecay.SpectralInvariance
public import PaperLib.GroupTheory.Geometric.RapidDecay.SubgroupEmbedding
public import Papers.arxiv_2610_05990.Defs
public import Papers.arxiv_2610_05990.SobolevAlg

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sum-of-Squares Certificates and Sobolev Density for Reduced Group C*-Algebras

Upper-bound certificate infrastructure for the main computability theorem in Goldbring (`RD.tex`,
`arXiv:2610.05990v1`, lines 236–282, `\eqref{eq:cert}`):

1. **Formal certificate residual and inverse lookup**: `certResidual` representing
   $r = t^2 - x^* x - w^* w \in \mathbb{Q}(i)[S^*]$, its evaluation `evalFormalComb_certResidual`,
   computability `computable_certResidual_param` and `computable_certResidual`, and word-problem
   inverse generator search `invLetterByWP` (`val_invLetterByWP`).
2. **Sobolev density and certificate soundness/completeness**: $H^s$-density of
   $\mathbb{Q}(i)[S^*]$ inside $H^\infty(G)$ via ball truncation
   (`exists_formalComb_sobolevRDNorm_sub_lt`) and equivalence of $\|x\|_r < q$ with existence of a
   rational certificate `C^2 ‖r‖_{H^s}^2 < (q^2 - t^2)^2`
   (`norm_reducedGroupCStar_lt_rat_iff_exists_cert`).

## Main declarations

- `Papers.arxiv_2610_05990.certResidual`, `certResidual_def`, `evalFormalComb_certResidual`,
  `computable_certResidual_param`, `computable_certResidual`.
- `Papers.arxiv_2610_05990.invLetterByWP`, `invLetterByWP_def`, `val_invLetterByWP`.
- `Papers.arxiv_2610_05990.exists_formalComb_sobolevRDNorm_sub_lt`,
  `Papers.arxiv_2610_05990.norm_reducedGroupCStar_lt_rat_iff_exists_cert`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 236–282, `\eqref{eq:cert}`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal GroupStarAlgebra InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2610_05990

open Computability PaperLib
open scoped Papers.arxiv_2610_05990

/-! ### 1. Formal Upper-Bound Certificate Residual and Generator-Inverse Lookup -/

section CertificateResidual

/-- Formal certificate residual $r = t^2 \cdot 1 - x^* x - w^* w \in \mathbb{Q}(i)[S^*]$ for the
rational upper-bound norm test (`RD.tex` line 238). -/
def certResidual {S : Type*} (invS : S → S) (t : ℚ) (x w : FormalComb S) : FormalComb S :=
  subFormalComb
    (subFormalComb (ratFormalComb (algebraMap ℚ GaussianRat (t ^ 2)))
      (mulFormalComb (starFormalComb invS x) x))
    (mulFormalComb (starFormalComb invS w) w)

/-- Definitional unfolding of `certResidual`. -/
theorem certResidual_def {S : Type*} (invS : S → S) (t : ℚ) (x w : FormalComb S) :
    certResidual invS t x w =
      subFormalComb
        (subFormalComb (ratFormalComb (algebraMap ℚ GaussianRat (t ^ 2)))
          (mulFormalComb (starFormalComb invS x) x))
        (mulFormalComb (starFormalComb invS w) w) := by rw [certResidual]

/-- Evaluation of `certResidual invS t x w` in $\mathbb{C}[G]$ when `invS` realizes generator
inversion under `val : S → G`. -/
theorem evalFormalComb_certResidual {S G : Type*} [Group G] {val : S → G} {invS : S → S}
    (hinv : ∀ s, val (invS s) = (val s)⁻¹) (t : ℚ) (x w : FormalComb S) :
    evalFormalComb val (certResidual invS t x w) =
      ((t : ℂ) ^ 2) • (1 : MonoidAlgebra ℂ G) -
        star (evalFormalComb val x) * evalFormalComb val x -
        star (evalFormalComb val w) * evalFormalComb val w := by
  have hscalar : MonoidAlgebra.single (1 : G)
      (gaussianRatToComplex (algebraMap ℚ GaussianRat (t ^ 2))) =
      ((t : ℂ) ^ 2) • (1 : MonoidAlgebra ℂ G) := by
    rw [AlgHom.commutes gaussianRatToComplex (t ^ 2), eq_ratCast, Rat.cast_pow,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  rw [certResidual_def, evalFormalComb_subFormalComb, evalFormalComb_subFormalComb,
    evalFormalComb_ratFormalComb, hscalar, evalFormalComb_mulFormalComb,
    evalFormalComb_mulFormalComb, evalFormalComb_starFormalComb hinv,
    evalFormalComb_starFormalComb hinv]

/-- Parameterized computability of `certResidual` when `invS : α → S → S` is `Computable₂`. -/
theorem computable_certResidual_param {α S : Type*} [Primcodable α] [Primcodable S]
    {invS : α → S → S} (hinv : Computable₂ invS) :
    Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦
      certResidual (invS p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hstar := computable_starFormalComb_param hinv
  have hrat : Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦
      ratFormalComb (S := S) (algebraMap ℚ GaussianRat (p.2.1 ^ 2)) :=
    computable_ratFormalComb.comp (computable_gaussianRat_algebraMap.comp
      (computable_rat_pow.comp (Computable.fst.comp Computable.snd) (Computable.const 2)))
  have hx : Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hxx : Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦
      mulFormalComb (starFormalComb (invS p.1) p.2.2.1) p.2.2.1 :=
    computable_mulFormalComb.comp (hstar.comp Computable.fst hx) hx
  have hww : Computable fun p : α × ℚ × FormalComb S × FormalComb S ↦
      mulFormalComb (starFormalComb (invS p.1) p.2.2.2) p.2.2.2 :=
    computable_mulFormalComb.comp (hstar.comp Computable.fst hw) hw
  exact (computable_subFormalComb.comp (computable_subFormalComb.comp hrat hxx) hww).of_eq
    fun _ ↦ (certResidual_def _ _ _ _).symm

/-- Computability of `certResidual invS` whenever `invS : S → S` is computable. -/
theorem computable_certResidual {S : Type*} [Primcodable S] {invS : S → S}
    (hinv : Computable invS) :
    Computable fun p : ℚ × FormalComb S × FormalComb S ↦ certResidual invS p.1 p.2.1 p.2.2 :=
  ((computable_certResidual_param (α := Unit) (hinv.comp Computable.snd).to₂).comp
    ((Computable.const ()).pair Computable.id)).of_eq fun _ ↦ rfl

/-- Bounded search over `Fin k` using a word-problem predicate `wp` to locate an inverse generator
for `i : Fin k`. -/
def invLetterByWP (k : ℕ) (wp : List (Fin k) → Bool) (i : Fin k) : Fin k :=
  ((List.finRange k).find? fun j ↦ wp [i, j]).getD i

/-- Definitional unfolding of `invLetterByWP`. -/
theorem invLetterByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (i : Fin k) :
    invLetterByWP k wp i = ((List.finRange k).find? fun j ↦ wp [i, j]).getD i := by
  rw [invLetterByWP]

/-- When `Set.range val` is a symmetric generating set and `wp` decides the word problem for `val`,
`invLetterByWP k wp i` evaluates to `(val i)⁻¹`. -/
theorem val_invLetterByWP {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1) (i : Fin k) :
    val (invLetterByWP k wp i) = (val i)⁻¹ := by
  have hex : ∃ j ∈ List.finRange k, wp [i, j] = true := by
    have hinv : (val i)⁻¹ ∈ (Set.range val)⁻¹ := Set.inv_mem_inv.mpr ⟨i, rfl⟩
    rw [hS.inv_eq] at hinv
    obtain ⟨j, hj⟩ := hinv
    exact ⟨j, List.mem_finRange j, (hwp [i, j]).mpr (by simp [hj])⟩
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hwp₀ : wp [i, j₀] = true := List.find?_some (p := fun j ↦ wp [i, j]) hj₀
  have hprod := (hwp [i, j₀]).mp hwp₀
  simp only [evalWord_cons, evalWord_nil, mul_one] at hprod
  rw [invLetterByWP_def, hj₀]
  exact eq_inv_of_mul_eq_one_right hprod

end CertificateResidual

/-! ### 2. Sobolev Density of $\mathbb{Q}(i)[S^*]$ and Certificate Soundness & Completeness -/

section CertificateSoundnessCompleteness

private lemma evalFormalComb_map_nodup {S G : Type*} [Group G] [DecidableEq G] (val : S → G)
    (c : G → GaussianRat) {u : G → List S} (hu : ∀ g, evalWord val (u g) = g) :
    ∀ L : List G, L.Nodup →
      evalFormalComb val (L.map fun g ↦ (c g, u g)) =
        ∑ g ∈ L.toFinset, MonoidAlgebra.single g (gaussianRatToComplex (c g))
  | [], _ => by simp
  | g :: L, hL => by
    classical
    obtain ⟨hg_not, hL'⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, evalFormalComb_cons, hu g, evalFormalComb_map_nodup val c hu L hL',
      List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hg_not)]

/-- Density of formal $\mathbb{Q}(i)$-word combinations inside $H^\infty(G)$ with respect to the
order-$s$ Sobolev norm (`RD.tex` lines 259–273). -/
theorem exists_formalComb_sobolevRDNorm_sub_lt {S G : Type*} [Group G] [Finite S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) {s : ℝ} (hs : 0 ≤ s)
    {v : PaperLib.ReducedGroupCStar G}
    (hv : ReducedGroupCStar.MemRapidDecay (Set.range val) v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : FormalComb S,
      ReducedGroupCStar.sobolevRDNorm (Set.range val) s
        (v - PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w)) < δ := by
  classical
  have hSfin : (Set.range val).Finite := Set.finite_range val
  have hv_s : ReducedGroupCStar.MemSobolevRD (Set.range val) s v := hv.memSobolevRD s
  have hv_s1 : ReducedGroupCStar.MemSobolevRD (Set.range val) (s + 1) v :=
    hv.memSobolevRD (s + 1)
  set normS1 := ReducedGroupCStar.sobolevRDNorm (Set.range val) (s + 1) v
  have hnormS1_nn : 0 ≤ normS1 :=
    ReducedGroupCStar.sobolevRDNorm_nonneg (Set.range val) (s + 1) v
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * normS1 / δ)
  have hn_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have htail_lt : (1 + (n : ℝ))⁻¹ * normS1 < δ / 2 := by
    rw [inv_mul_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hδ).mp hn
    nlinarith
  let v_n : MonoidAlgebra ℂ G :=
    ReducedGroupCStar.ballTruncateAlg (Set.range val) hSfin hS n v
  have htail : ReducedGroupCStar.sobolevRDNorm (Set.range val) s
      (v - PaperLib.groupAlgebraToReducedGroupCStar G v_n) < δ / 2 :=
    (ReducedGroupCStar.sobolevRDNorm_sub_ballTruncateAlg_le hSfin hS n hv_s1).trans_lt
      htail_lt
  let B_n : Finset G := (Group.finite_setOf_wordLength_le hS.closure_eq_top hSfin n).toFinset
  let η : ℝ := (δ / 4) / ((1 + (n : ℝ)) ^ s * ((B_n.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  choose c hc using fun g : G ↦ exists_gaussianRat_norm_sub_lt (ReducedGroupCStar.toEll2 v g) hη
  choose u hu using fun g : G ↦ exists_list_evalWord_eq_length_eq_wordLength hS g
  let w : FormalComb S := B_n.toList.map fun g ↦ (c g, u g)
  have heval_w : evalFormalComb val w =
      ∑ g ∈ B_n, MonoidAlgebra.single g (gaussianRatToComplex (c g)) := by
    simpa [w] using evalFormalComb_map_nodup val c (fun g ↦ (hu g).1) B_n.toList B_n.nodup_toList
  set diff : MonoidAlgebra ℂ G := v_n - evalFormalComb val w
  have hdiff_eq : diff = ∑ g ∈ B_n,
      MonoidAlgebra.single g (ReducedGroupCStar.toEll2 v g - gaussianRatToComplex (c g)) := by
    dsimp only [diff, v_n]
    rw [ReducedGroupCStar.ballTruncateAlg_def, heval_w, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ (MonoidAlgebra.single_sub g _ _).symm
  have hdiff_coeff : ∀ g : G, diff.coeff g =
      if g ∈ B_n then ReducedGroupCStar.toEll2 v g - gaussianRatToComplex (c g) else 0 :=
    fun g ↦ by
      rw [hdiff_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g ∈ B_n <;> simp [hg]
  have hsupp_sub : diff.coeff.support ⊆ B_n := fun g hg ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hg (by simp [hdiff_coeff g, hnot])
  have hsupp_len : ∀ g ∈ diff.coeff.support, Group.wordLength (Set.range val) g ≤ n :=
    fun g hg ↦ (Set.Finite.mem_toFinset _).mp (hsupp_sub hg)
  have hsob0_sq : MonoidAlgebra.sobolevNorm (Set.range val) 0 diff ^ 2 ≤
      (((B_n.card : ℝ) + 1) * η) ^ 2 := by
    rw [MonoidAlgebra.sobolevNorm_sq]
    calc ∑ g ∈ diff.coeff.support,
            ‖diff.coeff g‖ ^ 2 * (1 + (Group.wordLength (Set.range val) g : ℝ)) ^ (2 * (0 : ℝ))
        = ∑ g ∈ diff.coeff.support, ‖diff.coeff g‖ ^ 2 :=
          Finset.sum_congr rfl fun g _ ↦ by rw [mul_zero, Real.rpow_zero, mul_one]
      _ ≤ ∑ g ∈ B_n, η ^ 2 := (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun _ _ _ ↦
            sq_nonneg _).trans (Finset.sum_le_sum fun g hg ↦ by
            simp only [hdiff_coeff g, hg, ↓reduceIte]
            exact pow_le_pow_left₀ (norm_nonneg _) (hc g).le 2)
      _ = (B_n.card : ℝ) * η ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((B_n.card : ℝ) + 1) * η) ^ 2 := by
          nlinarith [sq_nonneg η, Nat.cast_nonneg (α := ℝ) B_n.card]
  have hsob0 : MonoidAlgebra.sobolevNorm (Set.range val) 0 diff ≤ ((B_n.card : ℝ) + 1) * η :=
    (sq_le_sq₀ (MonoidAlgebra.sobolevNorm_nonneg _ 0 diff) (by positivity)).mp hsob0_sq
  have hsob_diff : MonoidAlgebra.sobolevNorm (Set.range val) s diff < δ / 2 := by
    calc MonoidAlgebra.sobolevNorm (Set.range val) s diff
        ≤ (1 + (n : ℝ)) ^ s * MonoidAlgebra.sobolevNorm (Set.range val) 0 diff :=
          MonoidAlgebra.sobolevNorm_le_of_support_wordLength_le hs hsupp_len
      _ ≤ (1 + (n : ℝ)) ^ s * (((B_n.card : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left hsob0 (Real.rpow_nonneg hn_pos.le s)
      _ = δ / 4 := by
          dsimp only [η]
          have hden : (1 + (n : ℝ)) ^ s * ((B_n.card : ℝ) + 1) ≠ 0 := by positivity
          field_simp
      _ < δ / 2 := by linarith
  refine ⟨w, ?_⟩
  have hsplit : v - PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w) =
      (v - PaperLib.groupAlgebraToReducedGroupCStar G v_n) +
        PaperLib.groupAlgebraToReducedGroupCStar G diff := by
    dsimp only [diff]; rw [map_sub]; abel
  have hmem1 : ReducedGroupCStar.MemSobolevRD (Set.range val) s
      (v - PaperLib.groupAlgebraToReducedGroupCStar G v_n) :=
    hv_s.sub (ReducedGroupCStar.memSobolevRD_groupAlgebraToReducedGroupCStar _ s v_n)
  have hmem2 : ReducedGroupCStar.MemSobolevRD (Set.range val) s
      (PaperLib.groupAlgebraToReducedGroupCStar G diff) :=
    ReducedGroupCStar.memSobolevRD_groupAlgebraToReducedGroupCStar _ s diff
  calc ReducedGroupCStar.sobolevRDNorm (Set.range val) s
          (v - PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w))
      ≤ ReducedGroupCStar.sobolevRDNorm (Set.range val) s
          (v - PaperLib.groupAlgebraToReducedGroupCStar G v_n) +
        ReducedGroupCStar.sobolevRDNorm (Set.range val) s
          (PaperLib.groupAlgebraToReducedGroupCStar G diff) := by
        rw [hsplit]; exact ReducedGroupCStar.sobolevRDNorm_add_le hmem1 hmem2
    _ = ReducedGroupCStar.sobolevRDNorm (Set.range val) s
          (v - PaperLib.groupAlgebraToReducedGroupCStar G v_n) +
        MonoidAlgebra.sobolevNorm (Set.range val) s diff := by
        rw [ReducedGroupCStar.sobolevRDNorm_groupAlgebraToReducedGroupCStar]
    _ < δ / 2 + δ / 2 := add_lt_add htail hsob_diff
    _ = δ := add_halves δ

private lemma norm_sq_le_add_norm_of_residual {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (X W R : A) {c : ℝ} (hc : 0 ≤ c)
    (hR : R = algebraMap ℝ A c - star X * X - star W * W) :
    ‖X‖ ^ 2 ≤ c + ‖R‖ := by
  have hnegR_sa : IsSelfAdjoint (-R) := by
    have hR_sa : IsSelfAdjoint R := by
      have hsc_sa : IsSelfAdjoint (algebraMap ℝ A c) :=
        isSelfAdjoint_iff.mpr (by rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one,
          star_trivial])
      rw [hR]
      exact (hsc_sa.sub (IsSelfAdjoint.star_mul_self X)).sub (IsSelfAdjoint.star_mul_self W)
    exact hR_sa.neg
  have hnegR_le : -R ≤ algebraMap ℝ A ‖R‖ := by
    simpa only [norm_neg] using hnegR_sa.le_algebraMap_norm_self
  have hXX_eq : star X * X = algebraMap ℝ A c - star W * W + (-R) := by
    rw [hR]; abel
  have hW_nn : (0 : A) ≤ star W * W := star_mul_self_nonneg W
  have hsub_le : algebraMap ℝ A c - star W * W ≤ algebraMap ℝ A c := sub_le_self _ hW_nn
  have hXX_le : star X * X ≤ algebraMap ℝ A (c + ‖R‖) := by
    rw [hXX_eq, map_add]
    exact add_le_add hsub_le hnegR_le
  have hnorm_XX : ‖star X * X‖ ≤ c + ‖R‖ :=
    (CStarAlgebra.norm_le_iff_le_algebraMap (star X * X) (add_nonneg hc (norm_nonneg R))
      (star_mul_self_nonneg X)).mpr hXX_le
  rwa [CStarRing.norm_star_mul_self, ← sq] at hnorm_XX

private lemma certResidual_eval_eq {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    {invS : Fin k → Fin k} (hinv : ∀ i : Fin k, val (invS i) = (val i)⁻¹)
    (t : ℚ) (x w : FormalComb (Fin k)) :
    PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val (certResidual invS t x w)) =
      algebraMap ℝ (PaperLib.ReducedGroupCStar G) ((t : ℝ) ^ 2) -
        star (PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)) *
          PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x) -
        star (PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w)) *
          PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w) := by
  have halg : PaperLib.groupAlgebraToReducedGroupCStar G
      (((t : ℂ) ^ 2) • (1 : MonoidAlgebra ℂ G)) =
      algebraMap ℝ (PaperLib.ReducedGroupCStar G) ((t : ℝ) ^ 2) := by
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.coe_algebraMap,
      algebraMap_smul]
  rw [evalFormalComb_certResidual hinv, map_sub, map_sub, halg, map_mul, map_mul,
    MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar,
    MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar]

private lemma norm_reducedGroupCStar_lt_rat_mp {G : Type*} [Group G] {k : ℕ}
    {val : Fin k → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    {C s : ℕ} (hRD : Group.IsRapidDecayConstantPair (Set.range val) (C : ℝ) (s : ℝ))
    (x : FormalComb (Fin k)) {q : ℚ}
    (hX_lt : ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ < (q : ℝ)) :
    ∃ (t : ℚ) (w : FormalComb (Fin k)), 0 < t ∧ t < q ∧
      (C : ℚ) ^ 2 * sobolevNormSqByWP k wp (certResidual (invLetterByWP k wp) t x w) s <
        (q ^ 2 - t ^ 2) ^ 2 := by
  obtain ⟨hC_pos, hs_nn, _⟩ := Group.isRapidDecayConstantPair_iff.mp hRD
  set X : PaperLib.ReducedGroupCStar G :=
    PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)
  have hinv : ∀ i : Fin k, val (invLetterByWP k wp i) = (val i)⁻¹ := val_invLetterByWP hS hwp
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_rat_btwn hX_lt
  have ht_pos_real : (0 : ℝ) < (t : ℝ) := (norm_nonneg X).trans_lt ht_gt
  have ht_pos : 0 < t := Rat.cast_pos.mp ht_pos_real
  have ht_lt_q : t < q := Rat.cast_lt.mp ht_lt
  have hqt_pos : (0 : ℝ) < (q : ℝ) ^ 2 - (t : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ ht_lt ht_pos_real.le two_ne_zero)
  set Z : PaperLib.ReducedGroupCStar G :=
    algebraMap ℝ (PaperLib.ReducedGroupCStar G) ((t : ℝ) ^ 2) - star X * X
  have hZ_rd : ReducedGroupCStar.MemRapidDecay (Set.range val) Z := by
    have hZ_alg : Z = PaperLib.groupAlgebraToReducedGroupCStar G
        (((t : ℂ) ^ 2) • (1 : MonoidAlgebra ℂ G) -
          star (evalFormalComb val x) * evalFormalComb val x) := by
      dsimp only [Z]
      rw [map_sub, map_smul, map_one, map_mul,
        MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar,
        Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
        ← Complex.coe_algebraMap, algebraMap_smul]
    rw [hZ_alg]
    exact ReducedGroupCStar.memRapidDecay_groupAlgebraToReducedGroupCStar _ _
  have hZ_nn : 0 ≤ Z := sub_nonneg.mpr <| (CStarAlgebra.star_mul_le_algebraMap_norm_sq X).trans
    (algebraMap_mono (PaperLib.ReducedGroupCStar G)
      (pow_le_pow_left₀ (norm_nonneg X) ht_gt.le 2))
  have hZ_unit : IsUnit Z := by
    let A : PaperLib.ReducedGroupCStar G := (((t : ℝ) ^ 2)⁻¹ : ℝ) • (star X * X)
    have hA_norm : ‖A‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), CStarRing.norm_star_mul_self, ← sq,
        inv_mul_lt_iff₀ (sq_pos_of_pos ht_pos_real), mul_one]
      exact pow_lt_pow_left₀ ht_gt (norm_nonneg X) two_ne_zero
    have hZ_fac : Z = algebraMap ℝ (PaperLib.ReducedGroupCStar G) ((t : ℝ) ^ 2) * (1 - A) := by
      dsimp only [Z, A]
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one, smul_mul_assoc, one_mul, smul_smul,
        mul_inv_cancel₀ (sq_pos_of_pos ht_pos_real).ne', one_smul]
    rw [hZ_fac]
    exact (((sq_pos_of_pos ht_pos_real).ne'.isUnit).map
      (algebraMap ℝ (PaperLib.ReducedGroupCStar G))).mul (Units.oneSub A hA_norm).isUnit
  set V : PaperLib.ReducedGroupCStar G := CFC.sqrt Z
  have hV_rd : ReducedGroupCStar.MemRapidDecay (Set.range val) V :=
    ReducedGroupCStar.MemRapidDecay.cfc_sqrt hS.closure_eq_top
      (Group.hasRapidDecayFor_iff.mpr ⟨C, s, hRD⟩) hZ_rd hZ_nn hZ_unit
  have hV_sa : star V = V := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Z)).star_eq
  have hV_sq : star V * V = Z := by rw [hV_sa]; exact CFC.sqrt_mul_sqrt_self Z hZ_nn
  have hV_s : ReducedGroupCStar.MemSobolevRD (Set.range val) (s : ℝ) V :=
    hV_rd.memSobolevRD (s : ℝ)
  set vNorm := ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) V
  have hvNorm_nn : 0 ≤ vNorm :=
    ReducedGroupCStar.sobolevRDNorm_nonneg (Set.range val) (s : ℝ) V
  let K : ℝ := (C : ℝ) * (2 ^ ((s : ℝ) + 1) * (C : ℝ) * (2 * vNorm + 1)) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min 1 (((q : ℝ) ^ 2 - (t : ℝ) ^ 2) / (2 * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hqt_pos (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  obtain ⟨w, hw_lt⟩ := exists_formalComb_sobolevRDNorm_sub_lt hS hs_nn hV_rd hδ_pos
  set W : PaperLib.ReducedGroupCStar G :=
    PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w)
  have hW_s : ReducedGroupCStar.MemSobolevRD (Set.range val) (s : ℝ) W :=
    ReducedGroupCStar.memSobolevRD_groupAlgebraToReducedGroupCStar _ (s : ℝ) _
  have hVW_s : ReducedGroupCStar.MemSobolevRD (Set.range val) (s : ℝ) (V - W) := hV_s.sub hW_s
  have hW_norm : ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) W ≤ vNorm + 1 := by
    have hW_split : W = V + -(V - W) := by abel
    calc ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) W
        ≤ vNorm + ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (-(V - W)) := by
          conv_lhs => rw [hW_split]
          exact ReducedGroupCStar.sobolevRDNorm_add_le hV_s hVW_s.neg
      _ = vNorm + ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (V - W) := by
          rw [ReducedGroupCStar.sobolevRDNorm_neg]
      _ ≤ vNorm + 1 := add_le_add_right (hw_lt.le.trans hδ_le_one) vNorm
  have hZ_sub : Z - star W * W = star V * (V - W) + star (V - W) * W := by
    rw [← hV_sq, mul_sub, star_sub, sub_mul]; abel
  have hmul1 : ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ)
      (star V * (V - W)) ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) * vNorm * δ := by
    calc ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (star V * (V - W))
        ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (star V) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (V - W) :=
          ReducedGroupCStar.sobolevRDNorm_mul_le hS.closure_eq_top hRD le_rfl hV_s.star hVW_s
      _ = 2 ^ ((s : ℝ) + 1) * (C : ℝ) * vNorm *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (V - W) := by
          rw [ReducedGroupCStar.sobolevRDNorm_star]
      _ ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) * vNorm * δ :=
          mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
  have hmul2 : ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ)
      (star (V - W) * W) ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) * (vNorm + 1) * δ := by
    calc ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (star (V - W) * W)
        ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (star (V - W)) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) W :=
          ReducedGroupCStar.sobolevRDNorm_mul_le hS.closure_eq_top hRD le_rfl hVW_s.star hW_s
      _ = 2 ^ ((s : ℝ) + 1) * (C : ℝ) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (V - W) *
            ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) W := by
          rw [ReducedGroupCStar.sobolevRDNorm_star]
      _ ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) * δ * (vNorm + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hw_lt.le (by positivity)) hW_norm
            (ReducedGroupCStar.sobolevRDNorm_nonneg _ _ W) (by positivity)
      _ = 2 ^ ((s : ℝ) + 1) * (C : ℝ) * (vNorm + 1) * δ := by ring
  have hres_sob : ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ)
      (Z - star W * W) ≤ 2 ^ ((s : ℝ) + 1) * (C : ℝ) * (2 * vNorm + 1) * δ := by
    rw [hZ_sub]
    exact (ReducedGroupCStar.sobolevRDNorm_add_le
      (hV_s.star.mul hS.closure_eq_top hRD le_rfl hVW_s)
      (hVW_s.star.mul hS.closure_eq_top hRD le_rfl hW_s)).trans
      (by linarith only [hmul1, hmul2])
  have hC_res_lt : (C : ℝ) * ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ)
      (Z - star W * W) < (q : ℝ) ^ 2 - (t : ℝ) ^ 2 := by
    have hK_δ : K * δ ≤ ((q : ℝ) ^ 2 - (t : ℝ) ^ 2) / 2 := by
      calc K * δ ≤ K * (((q : ℝ) ^ 2 - (t : ℝ) ^ 2) / (2 * K)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = ((q : ℝ) ^ 2 - (t : ℝ) ^ 2) / 2 := by field_simp
    have hstep := mul_le_mul_of_nonneg_left hres_sob hC_pos.le
    dsimp only [K] at hK_δ
    calc (C : ℝ) * ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ) (Z - star W * W)
        ≤ (C : ℝ) * (2 ^ ((s : ℝ) + 1) * (C : ℝ) * (2 * vNorm + 1) * δ) := hstep
      _ = ((C : ℝ) * (2 ^ ((s : ℝ) + 1) * (C : ℝ) * (2 * vNorm + 1))) * δ := by ring
      _ < ((C : ℝ) * (2 ^ ((s : ℝ) + 1) * (C : ℝ) * (2 * vNorm + 1)) + 1) * δ :=
          mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
      _ ≤ ((q : ℝ) ^ 2 - (t : ℝ) ^ 2) / 2 := hK_δ
      _ < (q : ℝ) ^ 2 - (t : ℝ) ^ 2 := half_lt_self hqt_pos
  set rComb := certResidual (invLetterByWP k wp) t x w
  have hR_eq_Z : PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val rComb) =
      Z - star W * W := certResidual_eval_eq hinv t x w
  have hsob_eq_sq : (ReducedGroupCStar.sobolevRDNorm (Set.range val) (s : ℝ)
      (Z - star W * W)) ^ 2 = ((sobolevNormSqByWP k wp rComb s : ℚ) : ℝ) := by
    rw [← hR_eq_Z, ReducedGroupCStar.sobolevRDNorm_groupAlgebraToReducedGroupCStar,
      MonoidAlgebra.sobolevNorm_sq, cast_sobolevNormSqByWP_eq hS hwp rComb s]
  have hsq_lt : ((C : ℝ)) ^ 2 * ((sobolevNormSqByWP k wp rComb s : ℚ) : ℝ) <
      ((q : ℝ) ^ 2 - (t : ℝ) ^ 2) ^ 2 := by
    rw [← hsob_eq_sq, ← mul_pow]
    exact pow_lt_pow_left₀ hC_res_lt
      (mul_nonneg hC_pos.le (ReducedGroupCStar.sobolevRDNorm_nonneg _ _ _)) two_ne_zero
  refine ⟨t, w, ht_pos, ht_lt_q, Rat.cast_lt (K := ℝ).mp ?_⟩
  push_cast
  exact hsq_lt

private lemma norm_reducedGroupCStar_lt_rat_mpr {G : Type*} [Group G] {k : ℕ}
    {val : Fin k → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    {C s : ℕ} (hRD : Group.IsRapidDecayConstantPair (Set.range val) (C : ℝ) (s : ℝ))
    (x : FormalComb (Fin k)) {q : ℚ} (hq : 0 < q)
    (hcert_ex : ∃ (t : ℚ) (w : FormalComb (Fin k)), 0 < t ∧ t < q ∧
      (C : ℚ) ^ 2 * sobolevNormSqByWP k wp (certResidual (invLetterByWP k wp) t x w) s <
        (q ^ 2 - t ^ 2) ^ 2) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ < (q : ℝ) := by
  obtain ⟨_, _, hRD_bound⟩ := Group.isRapidDecayConstantPair_iff.mp hRD
  have hinv : ∀ i : Fin k, val (invLetterByWP k wp i) = (val i)⁻¹ := val_invLetterByWP hS hwp
  obtain ⟨t, w, ht_pos, ht_lt_q, hcert⟩ := hcert_ex
  set rComb := certResidual (invLetterByWP k wp) t x w
  set X := PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)
  set W := PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val w)
  set R := PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val rComb)
  have hX_sq : ‖X‖ ^ 2 ≤ (t : ℝ) ^ 2 + ‖R‖ :=
    norm_sq_le_add_norm_of_residual X W R (sq_nonneg (t : ℝ)) (certResidual_eval_eq hinv t x w)
  have hsob_sq : MonoidAlgebra.sobolevNorm (Set.range val) (s : ℝ)
      (evalFormalComb val rComb) ^ 2 = ((sobolevNormSqByWP k wp rComb s : ℚ) : ℝ) := by
    rw [MonoidAlgebra.sobolevNorm_sq, cast_sobolevNormSqByWP_eq hS hwp rComb s]
  have hqt_pos : (0 : ℝ) < (q : ℝ) ^ 2 - (t : ℝ) ^ 2 := by
    have ht_real : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht_pos
    have htq_real : (t : ℝ) < (q : ℝ) := Rat.cast_lt.mpr ht_lt_q
    exact sub_pos.mpr (pow_lt_pow_left₀ htq_real ht_real.le two_ne_zero)
  have hcert_real : ((C : ℝ) * MonoidAlgebra.sobolevNorm (Set.range val) (s : ℝ)
      (evalFormalComb val rComb)) ^ 2 < ((q : ℝ) ^ 2 - (t : ℝ) ^ 2) ^ 2 := by
    rw [mul_pow, hsob_sq]
    have hcast := Rat.cast_lt (K := ℝ).mpr hcert
    push_cast at hcast
    exact hcast
  have hC_sob_lt : (C : ℝ) * MonoidAlgebra.sobolevNorm (Set.range val) (s : ℝ)
      (evalFormalComb val rComb) < (q : ℝ) ^ 2 - (t : ℝ) ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 hqt_pos.le hcert_real
  have hR_le : ‖R‖ ≤ (C : ℝ) * MonoidAlgebra.sobolevNorm (Set.range val) (s : ℝ)
      (evalFormalComb val rComb) := hRD_bound (evalFormalComb val rComb)
  have hX_lt_sq : ‖X‖ ^ 2 < (q : ℝ) ^ 2 := by linarith only [hX_sq, hR_le, hC_sob_lt]
  exact lt_of_pow_lt_pow_left₀ 2 (Rat.cast_pos.mpr hq).le hX_lt_sq

/-- **Certificate Soundness and Completeness**: for a symmetric generating valuation
`val : Fin k → G`, word-problem decision map `wp`, natural rapid-decay constants `(C, s)`,
`x : FormalComb (Fin k)`, and rational `q > 0`, we have $\|x\|_r < q$ if and only if there exist
`0 < t < q` and `w : FormalComb (Fin k)` satisfying
$C^2 \|t^2 - x^* x - w^* w\|_{H^s}^2 < (q^2 - t^2)^2$. -/
theorem norm_reducedGroupCStar_lt_rat_iff_exists_cert {G : Type*} [Group G] {k : ℕ}
    {val : Fin k → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    {C s : ℕ} (hRD : Group.IsRapidDecayConstantPair (Set.range val) (C : ℝ) (s : ℝ))
    (x : FormalComb (Fin k)) {q : ℚ} (hq : 0 < q) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ < (q : ℝ) ↔
      ∃ (t : ℚ) (w : FormalComb (Fin k)), 0 < t ∧ t < q ∧
        (C : ℚ) ^ 2 * sobolevNormSqByWP k wp (certResidual (invLetterByWP k wp) t x w) s <
          (q ^ 2 - t ^ 2) ^ 2 :=
  ⟨norm_reducedGroupCStar_lt_rat_mp hS hwp hRD x,
   norm_reducedGroupCStar_lt_rat_mpr hS hwp hRD x hq⟩

end CertificateSoundnessCompleteness

end Papers.arxiv_2610_05990

end
