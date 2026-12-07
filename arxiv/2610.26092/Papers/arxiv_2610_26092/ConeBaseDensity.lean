module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Papers.arxiv_2610_26092.Parameterization

import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3: Cone-Base Cubic Irreducibility and Density of Rational Points

This module establishes the embedding of $\mathbb{Q}$-points into $\mathbb{P}^{n-1}(\mathbb{R})$,
proves that `Projectivization.projZariskiTopology` closed subsets are Euclidean closed, proves
irreducibility of the reduced diagonal cubic $\sum_{k=0}^{m-2} X_k^3 - (\sum_{k=0}^{m-2} X_k)^3$
over $\mathbb{R}$ for $m \ge 5$, and deduces Euclidean and projective Zariski density of
$\mathbb{Q}$-points on $V(\sum v_i, \sum v_i^3)(\mathbb{R})$ (Footnote 5 and line 277 of Ben
Gripaios, *Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem*,
`arXiv:2610.26092v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.26092».ratToRealProj`: canonical embedding
  $\mathbb{P}^{n-1}(\mathbb{Q}) \hookrightarrow \mathbb{P}^{n-1}(\mathbb{R})$.
* `Papers.«arxiv-2610.26092».isClosed_euclidean_of_isClosed_projZariski`,
  `Papers.«arxiv-2610.26092».closure_subset_projZariskiClosure`: projective Zariski closed sets
  are Euclidean closed, so Euclidean density implies projective Zariski density.
* `Papers.«arxiv-2610.26092».irreducible_coneCubicReduced`: irreducibility of `coneCubicReduced m`
  over $\mathbb{R}$ for $m \ge 5$.
* `Papers.«arxiv-2610.26092».dense_ratPoints_coneBasePointSet_euclidean`,
  `Papers.«arxiv-2610.26092».dense_ratPoints_coneBasePointSet_projZariski`: density of
  $\mathbb{Q}$-points in $V(\sum v_i, \sum v_i^3)(\mathbb{R})$ for $m \ge 5$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), Footnote 5
  (line 246) and lines 275–277.
-/

public section

namespace Papers.arxiv_2610_26092

open MvPolynomial AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

/-! ### 1. Rational projective embedding and Zariski vs. Euclidean closure -/

section EmbeddingAndZariski

/-- Canonical embedding $\mathbb{P}^{n-1}(\mathbb{Q}) \hookrightarrow
\mathbb{P}^{n-1}(\mathbb{R})$ induced by coordinatewise casting $\mathbb{Q} \hookrightarrow
\mathbb{R}$. -/
noncomputable def ratToRealProj {n : ℕ} (P : ℙ ℚ (Fin n → ℚ)) : ℙ ℝ (Fin n → ℝ) :=
  Projectivization.mk ℝ (fun i ↦ (P.rep i : ℝ)) fun h ↦
    P.rep_ne_zero (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h i))

/-- Unapplied definition of `ratToRealProj`. -/
theorem ratToRealProj_def {n : ℕ} (P : ℙ ℚ (Fin n → ℚ)) :
    ratToRealProj P =
      Projectivization.mk ℝ (fun i ↦ (P.rep i : ℝ)) fun h ↦
        P.rep_ne_zero (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h i)) := by rfl

@[simp]
theorem ratToRealProj_mk {n : ℕ} (q : Fin n → ℚ) (hq : q ≠ 0) :
    ratToRealProj (Projectivization.mk ℚ q hq) =
      Projectivization.mk ℝ (fun i ↦ (q i : ℝ))
        (fun h ↦ hq (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h i))) := by
  let P := Projectivization.mk ℚ q hq
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℚ P.rep q P.rep_ne_zero hq).mp (Projectivization.mk_rep P)
  rw [ratToRealProj_def]; change Projectivization.mk ℝ (fun i ↦ (P.rep i : ℝ)) _ = _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.map (Rat.castHom ℝ).toMonoidHom c, funext fun i ↦ ?_⟩
  have hi := by simpa [Units.smul_def] using congrFun hc.symm i
  change ((c : ℚ) : ℝ) * (q i : ℝ) = (P.rep i : ℝ); rw [← Rat.cast_mul, hi]

private theorem ratCast_joinUV {m : ℕ} (u v : Fin m → ℚ) :
    (fun k : Fin (2 * m) ↦ ((joinUV u v k : ℚ) : ℝ)) =
      joinUV (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ)) := by
  ext k; by_cases hk : k.1 < m
  · rw [show k = uCoord ⟨k.1, hk⟩ from Fin.ext (val_uCoord ⟨k.1, hk⟩).symm]; simp
  · rw [show k = vCoord ⟨k.1 - m, by omega⟩ from Fin.ext (by rw [val_vCoord]; dsimp; omega)]
    simp

/-- Rational points of the cone base map into real points of the cone base under `ratToRealProj`.
-/
theorem ratToRealProj_coneBasePointSet_subset {m : ℕ} :
    ratToRealProj '' coneBasePointSet ℚ m ⊆ coneBasePointSet ℝ m := by
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨h1, h3⟩ := (mem_coneBasePointSet_mk_iff P.rep P.rep_ne_zero).mp
    (by simpa [Projectivization.mk_rep] using hP)
  rw [ratToRealProj_def, mem_coneBasePointSet_mk_iff]
  exact ⟨by simpa [Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) h1,
    by simpa [Rat.cast_sum, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) h3⟩

/-- Rational points of $X_m$ map into real points of $X_m$ under `ratToRealProj`. -/
theorem ratToRealProj_affineOrbitPointSet_subset {m : ℕ} :
    ratToRealProj '' affineOrbitPointSet ℚ m ⊆ affineOrbitPointSet ℝ m := by
  rintro _ ⟨P, hP, rfl⟩
  let u : Fin m → ℚ := fun i ↦ P.rep (uCoord i); let v : Fin m → ℚ := fun i ↦ P.rep (vCoord i)
  have huv : IsPTEUV u v := (mem_affineOrbitPointSet_mk_iff u v
    (by rw [joinUV_split]; exact P.rep_ne_zero)).mp
      (by simpa [u, v, joinUV_split, Projectivization.mk_rep] using hP)
  have heq : (fun k : Fin (2 * m) ↦ (P.rep k : ℝ)) =
      joinUV (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ)) := by
    simpa [u, v, joinUV_split] using ratCast_joinUV u v
  have heq_ne : joinUV (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ)) ≠ 0 := by
    rw [← heq]; exact fun h ↦ P.rep_ne_zero (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h i))
  rw [ratToRealProj_def]
  have hmem : Projectivization.mk ℝ (joinUV (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ))) heq_ne ∈
      affineOrbitPointSet ℝ m := by
    rw [mem_affineOrbitPointSet_mk_iff, isPTEUV_iff]
    rcases isPTEUV_iff.mp huv with ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa [Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) h1,
      by simpa [Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) h2,
      by simpa [Rat.cast_sum, Rat.cast_mul] using congrArg (Rat.cast : ℚ → ℝ) h3,
      by simpa [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_pow] using
        congrArg (Rat.cast : ℚ → ℝ) h4⟩
  simpa [heq] using hmem

/-- Every subset of $\mathbb{P}^{n-1}(\mathbb{R})$ closed in `projZariskiTopology` is closed in
the Euclidean topology. -/
theorem isClosed_euclidean_of_isClosed_projZariski {n : ℕ}
    {Z : Set (ℙ ℝ (Fin n → ℝ))}
    (hZ : @IsClosed (ℙ ℝ (Fin n → ℝ)) (Projectivization.projZariskiTopology ℝ (Fin n)) Z) :
    IsClosed Z := by
  rw [Projectivization.isClosed_projZariski_iff_isClosed_affineCone] at hZ
  obtain ⟨I, hI⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.mp hZ
  have hclosed_cone : IsClosed (Projectivization.affineCone Z) := by
    rw [← hI, show MvPolynomial.zeroLocus ℝ I =
        ⋂ f ∈ I, (fun v : Fin n → ℝ ↦ MvPolynomial.eval v f) ⁻¹' {(0 : ℝ)} by
      ext v; simp [MvPolynomial.mem_zeroLocus_iff]]
    exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage (MvPolynomial.continuous_eval f)
  rw [← (Projectivization.isQuotientMap_mk' (K := ℝ) (V := Fin n → ℝ)).isClosed_preimage,
    show Projectivization.mk' ℝ ⁻¹' Z = Subtype.val ⁻¹' (Projectivization.affineCone Z) by
      ext ⟨v, hv⟩; exact (Projectivization.mem_affineCone_iff_mk_mem hv).symm]
  exact hclosed_cone.preimage continuous_subtype_val

/-- The Euclidean closure of any subset of $\mathbb{P}^{n-1}(\mathbb{R})$ is contained in its
`projZariskiTopology` closure. -/
theorem closure_subset_projZariskiClosure {n : ℕ} (S : Set (ℙ ℝ (Fin n → ℝ))) :
    closure S ⊆
      @closure (ℙ ℝ (Fin n → ℝ)) (Projectivization.projZariskiTopology ℝ (Fin n)) S := by
  let _ : TopologicalSpace (ℙ ℝ (Fin n → ℝ)) := Projectivization.projZariskiTopology ℝ (Fin n)
  exact @closure_minimal _ Projectivization.instTopologicalSpace S _ subset_closure
    (isClosed_euclidean_of_isClosed_projZariski isClosed_closure)

/-- Subtype `Dense` transfer from ambient subset inclusion in closure. -/
theorem dense_subtype_of_subset_closure {α : Type*} (t : TopologicalSpace α)
    {X S : Set α} (hSX : S ⊆ X) (hXS : X ⊆ @closure α t S) :
    @Dense X (@instTopologicalSpaceSubtype α (fun x ↦ x ∈ X) t) {x : X | x.1 ∈ S} := by
  let _ : TopologicalSpace α := t
  refine dense_iff_inter_open.mpr fun Usub hUsub ⟨⟨x, hxX⟩, hxUsub⟩ ↦ ?_
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hUsub
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp (hXS hxX) U hU hxUsub
  exact ⟨⟨y, hSX hyS⟩, hyU, hyS⟩

end EmbeddingAndZariski

/-! ### 2. Euclidean approximation helpers in $\mathbb{R}^n$ and $\mathbb{P}^{n-1}(\mathbb{R})$ -/

section EuclideanHelpers

/-- Rational approximation within `ε` of a real number. -/
theorem exists_rat_abs_sub_lt (x ε : ℝ) (hε : 0 < ε) : ∃ q : ℚ, |(q : ℝ) - x| < ε := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- Nonzero rational approximation within `ε` of a real number. -/
theorem exists_rat_ne_zero_abs_sub_lt (x ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ) - x| < ε := by
  by_cases hx0 : x = 0
  · subst hx0; obtain ⟨r, hr⟩ := exists_rat_abs_sub_lt (ε / 2) (ε / 2) (by linarith)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith [(abs_sub_lt_iff.mp hr).2]
    exact ⟨r, fun h ↦ by simp [h] at hr_pos,
      by rw [sub_zero, abs_of_pos hr_pos]; linarith [(abs_sub_lt_iff.mp hr).1]⟩
  · obtain ⟨q, hq⟩ := exists_rat_abs_sub_lt x (min ε (|x| / 2)) (lt_min hε (by positivity))
    refine ⟨q, fun h ↦ ?_, hq.trans_le (min_le_left _ _)⟩
    rw [h, Rat.cast_zero, zero_sub, abs_neg] at hq
    linarith [abs_pos.mpr hx0, hq.trans_le (min_le_right _ _)]

/-- Zero-sum rational vector approximation within `δ` of a zero-sum real vector. -/
theorem exists_rat_sum_zero_abs_sub_lt {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv : ∑ i : Fin m, v i = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin m → ℚ, (∑ i : Fin m, q i = 0) ∧ ∀ i : Fin m, |(q i : ℝ) - v i| < δ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, by simp, fun i ↦ by
      simpa [show v i = 0 by simpa [Fin.eq_zero i] using hv] using hδ⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    choose q₀ hq₀ using fun i : Fin m ↦ exists_rat_abs_sub_lt (v i) (δ / m) (div_pos hδ hm_pos)
    let last : Fin m := ⟨m - 1, by omega⟩
    let q : Fin m → ℚ := fun i ↦ if i = last then -∑ j ∈ Finset.univ.erase last, q₀ j else q₀ i
    refine ⟨q, ?_, fun i ↦ ?_⟩
    · have hrest : ∑ j ∈ Finset.univ.erase last, q j = ∑ j ∈ Finset.univ.erase last, q₀ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]
      rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ last), hrest]; simp [q]
    · by_cases hi : i = last
      · subst hi
        have hsum_v : v last = -∑ j ∈ Finset.univ.erase last, v j := by
          linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ last), hv]
        have hdiff : (q last : ℝ) - v last = ∑ j ∈ Finset.univ.erase last, (v j - q₀ j) := by
          simp only [q, ↓reduceIte, Rat.cast_neg, Rat.cast_sum, hsum_v, sub_neg_eq_add]
          rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        have hne : (Finset.univ.erase last : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [last, Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩
        have hlt := (Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
          (abs_sub_comm _ _).trans_lt (hq₀ j)).trans_eq (by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hm1_le : ((m - 1 : ℕ) : ℝ) * (δ / m) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ hm_pos]
          nlinarith [show ((m - 1 : ℕ) : ℝ) ≤ m from Nat.cast_le.mpr (Nat.sub_le m 1)]
        rw [hdiff]
        linarith [Finset.abs_sum_le_sum_abs (fun j ↦ v j - (q₀ j : ℝ)) (Finset.univ.erase last)]
      · simp only [q, hi, ↓reduceIte]
        exact (hq₀ i).trans_le (div_le_self hδ.le (by exact_mod_cast hm))

/-- Coordinatewise `δ`-approximation in `Fin n → ℝ` implies membership in Euclidean closure
in `ℙ ℝ (Fin n → ℝ)`. -/
theorem mem_closure_mk_of_forall_delta {n : ℕ} {S : Set (ℙ ℝ (Fin n → ℝ))}
    {v₀ : Fin n → ℝ} (hv₀ : v₀ ≠ 0)
    (h : ∀ δ : ℝ, 0 < δ → ∃ w : Fin n → ℝ, (∀ i : Fin n, |w i - v₀ i| < δ) ∧
      ∃ hw : w ≠ 0, Projectivization.mk ℝ w hw ∈ S) :
    Projectivization.mk ℝ v₀ hv₀ ∈ closure S := by
  refine mem_closure_iff.mpr fun U hU hvU ↦ ?_
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hU.preimage Projectivization.continuous_mk')
  have hvV : v₀ ∈ V := by
    change (⟨v₀, hv₀⟩ : {w : Fin n → ℝ // w ≠ 0}) ∈ Subtype.val ⁻¹' V; rw [hVeq]; exact hvU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV v₀ hvV
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀
  obtain ⟨w, hw_lt, hw0, hwS⟩ := h (min δ |v₀ i₀|) (lt_min hδ (abs_pos.mpr hi₀))
  have hwV : (⟨w, hw0⟩ : {w : Fin n → ℝ // w ≠ 0}) ∈ Subtype.val ⁻¹' V :=
    hball ((Metric.mem_ball.trans (dist_pi_lt_iff hδ)).mpr fun i ↦ by
      simpa [Real.dist_eq] using (hw_lt i).trans_le (min_le_left _ _))
  rw [hVeq] at hwV; exact ⟨Projectivization.mk ℝ w hw0, hwV, hwS⟩

/-- Elementary bound `|a| * (ε / (|a| + 1)) < ε`. -/
theorem abs_mul_div_add_one_lt (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |a| * (ε / (|a| + 1)) < ε := by
  rw [show |a| * (ε / (|a| + 1)) = ε * (|a| / (|a| + 1)) by ring]
  have hlt : |a| / (|a| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith [abs_nonneg a]
  simpa using mul_lt_mul_of_pos_left hlt hε

/-- Product bound `|(a - c) * b| < ε` from `|a - c| < ε / M` and `|b| < M`. -/
theorem abs_mul_lt_of_bound {a b c M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (ha : |a - c| < ε / M) (hb : |b| < M) : |(a - c) * b| < ε := by
  rw [abs_mul]; have hmul := mul_lt_mul' ha.le hb (abs_nonneg _) (div_pos hε hM)
  rwa [div_mul_cancel₀ _ hM.ne'] at hmul

/-- Product bound `|c * b| < ε` from `|b| ≤ ε / (|c| + 1)`. -/
theorem abs_mul_lt_of_add_one {c b ε : ℝ} (hε : 0 < ε)
    (hb : |b| ≤ ε / (|c| + 1)) : |c * b| < ε := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt (abs_mul_div_add_one_lt c hε)

/-- Positivity of `1 + sup' |f i|`. -/
theorem pos_one_add_sup' {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    0 < 1 + Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |f i|) := by
  linarith [Finset.le_sup' (fun i : Fin n ↦ |f i|) (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    abs_nonneg (f ⟨0, hn⟩)]

end EuclideanHelpers

/-! ### 3. Irreducibility and rational-point density on the cone base $V(\sum v_i, \sum v_i^3)$ -/

section ConeCubicIrreducible

/-- Reduced diagonal cubic polynomial $\sum_{k=0}^{m-2} X_k^3 - (\sum_{k=0}^{m-2} X_k)^3$
obtained by eliminating the last coordinate $v_{m-1} = -\sum_{k=0}^{m-2} v_k$ on the hyperplane
$\sum_{i=0}^{m-1} v_i = 0$. -/
noncomputable def coneCubicReduced (m : ℕ) : MvPolynomial (Fin (m - 1)) ℝ :=
  ∑ k : Fin (m - 1), X k ^ 3 - (∑ k : Fin (m - 1), X k) ^ 3

/-- Unapplied definition of `coneCubicReduced`. -/
theorem coneCubicReduced_def (m : ℕ) :
    coneCubicReduced m = ∑ k : Fin (m - 1), X k ^ 3 - (∑ k : Fin (m - 1), X k) ^ 3 := by rfl

private theorem irreducible_sum_X {k : ℕ} (hk : 1 ≤ k) :
    Irreducible (∑ j : Fin k, (X j : MvPolynomial (Fin k) ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  let e := finSuccEquiv ℝ n
  rw [← MulEquiv.irreducible_iff e, show e (∑ j : Fin (n + 1), (X j : MvPolynomial _ ℝ)) =
      Polynomial.C (1 : MvPolynomial (Fin n) ℝ) * Polynomial.X +
        Polynomial.C (∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ)) by
    rw [Fin.sum_univ_succ, map_add, map_sum]; simp [e, finSuccEquiv_X_zero, finSuccEquiv_X_succ]]
  exact Polynomial.irreducible_C_mul_X_add_C one_ne_zero isRelPrime_one_left

private theorem not_dvd_sum_X_cube {k : ℕ} (hk : 3 ≤ k) :
    ¬ (∑ j : Fin k, (X j : MvPolynomial (Fin k) ℝ)) ∣ ∑ j : Fin k, X j ^ 3 := by
  let j0 : Fin k := ⟨0, by omega⟩; let j1 : Fin k := ⟨1, by omega⟩; let j2 : Fin k := ⟨2, by omega⟩
  let z : Fin k → ℝ :=
    fun j ↦ if j = j0 then 1 else if j = j1 then 1 else if j = j2 then -2 else 0
  have hsum_z : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ j : Fin k, f (z j) = f 1 + f 1 + f (-2) := fun f hf0 ↦ by
    have hfn : ∀ j : Fin k, f (z j) = (if j = j0 then f 1 else 0) +
        (if j = j1 then f 1 else 0) + (if j = j2 then f (-2) else 0) := fun j ↦ by
      by_cases h0 : j = j0 <;> by_cases h1 : j = j1 <;> by_cases h2 : j = j2 <;>
        simp_all [z, j0, j1, j2, Fin.ext_iff]
    simp only [Finset.sum_congr rfl fun j _ ↦ hfn j, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rintro ⟨q, hq⟩; have hev := congrArg (MvPolynomial.eval z) hq
  have hz1 : MvPolynomial.eval z (∑ j : Fin k, (X j : MvPolynomial (Fin k) ℝ)) = 0 := by
    simpa [map_sum, eval_X] using (hsum_z id rfl).trans (by norm_num)
  have hz3 : MvPolynomial.eval z (∑ j : Fin k, (X j : MvPolynomial (Fin k) ℝ) ^ 3) = -6 := by
    simpa [map_sum, map_pow, eval_X] using (hsum_z (· ^ 3) (by norm_num)).trans (by norm_num)
  rw [map_mul, hz1, hz3, zero_mul] at hev; norm_num at hev

private theorem isPrimitive_of_irreducible_of_pos_natDegree {R : Type*} [CommRing R] [IsDomain R]
    {p : Polynomial R} (hp_irr : Irreducible p) (hp_deg : 0 < p.natDegree) : p.IsPrimitive := by
  refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦ ?_
  rcases hp_irr.isUnit_or_isUnit hq with hCr | hqU
  · exact Polynomial.isUnit_C.mp hCr
  · have hr0 : r ≠ 0 := by
      rintro rfl; simp only [map_zero, zero_mul] at hq; exact hp_irr.ne_zero hq
    have hmul := Polynomial.natDegree_C_mul hr0 (p := q)
    rw [← hq, Polynomial.natDegree_eq_zero_of_isUnit hqU] at hmul; omega

private theorem irreducible_coneCubicReduced_succ {k : ℕ} (hk : 3 ≤ k) :
    Irreducible (∑ j : Fin (k + 1), (X j : MvPolynomial (Fin (k + 1)) ℝ) ^ 3 -
      (∑ j : Fin (k + 1), X j) ^ 3) := by
  let R' := MvPolynomial (Fin k) ℝ; let S : R' := ∑ j : Fin k, X j
  let T : R' := ∑ j : Fin k, X j ^ 3; let e := finSuccEquiv ℝ k
  let p : Polynomial R' := e (∑ j : Fin (k + 1), X j ^ 3 - (∑ j : Fin (k + 1), X j) ^ 3)
  have hp_eq : p = Polynomial.C (-3 * S) * Polynomial.X ^ 2 +
      Polynomial.C (-3 * S ^ 2) * Polynomial.X + Polynomial.C (T - S ^ 3) := by
    have hs : e (∑ j : Fin (k + 1), X j) = Polynomial.X + Polynomial.C S := by
      rw [Fin.sum_univ_succ, map_add, map_sum]
      simp [e, S, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    have ht : e (∑ j : Fin (k + 1), X j ^ 3) = Polynomial.X ^ 3 + Polynomial.C T := by
      rw [Fin.sum_univ_succ, map_add, map_pow, finSuccEquiv_X_zero, map_sum]
      congr 1; simp only [e, map_pow, finSuccEquiv_X_succ]
      rw [Finset.sum_congr rfl fun j _ ↦ (Polynomial.C.map_pow (X j) 3).symm]
      exact (map_sum Polynomial.C _ _).symm
    rw [show p = (Polynomial.X ^ 3 + Polynomial.C T) - (Polynomial.X + Polynomial.C S) ^ 3 by
      simp only [p, map_sub, map_pow, hs, ht]]
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow]; ring
  have hS_irr : Irreducible S := irreducible_sum_X (by omega : 1 ≤ k)
  have hS_prime : Prime S := UniqueFactorizationMonoid.irreducible_iff_prime.mp hS_irr
  have hS_ne : S ≠ 0 := hS_irr.ne_zero; have hS_ndvd : ¬ S ∣ T := not_dvd_sum_X_cube hk
  have hunit3 : IsUnit (3 : R') := IsUnit.map C (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℝ) ≠ 0))
  have hunit4 : IsUnit (4 : R') := IsUnit.map C (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))
  have hp_prim : p.IsPrimitive :=
    Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦ by
      have h2 := congrArg (fun g : Polynomial R' ↦ g.coeff 2) hq
      have h0 := congrArg (fun g : Polynomial R' ↦ g.coeff 0) hq; rw [hp_eq] at h2 h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, OfNat.one_ne_ofNat,
        OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add] at h2 h0
      have hr0 : r ∣ T - S ^ 3 := ⟨q.coeff 0, h0⟩
      obtain ⟨w, hw⟩ := (IsUnit.dvd_mul_left hunit3.neg).mp ⟨q.coeff 2, h2⟩
      rcases hS_irr.isUnit_or_isUnit hw with hru | hwu
      · exact hru
      · obtain ⟨w', hw'⟩ := hwu.dvd
        have hSr : S ∣ r := ⟨w', by rw [hw, mul_assoc, ← hw', mul_one]⟩
        have hS_T : S ∣ T := by
          simpa using dvd_add (hSr.trans hr0) (dvd_pow_self S (by norm_num : 3 ≠ 0))
        exact absurd hS_T hS_ndvd
  let K' := FractionRing R'; let ι : R' →+* K' := algebraMap R' K'
  have hι_inj : Function.Injective ι := IsFractionRing.injective R' K'
  have hS_pos : 0 < S.totalDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    have h11 : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) S = k := by simp [S]
    have h00 : MvPolynomial.eval (0 : Fin k → ℝ) S = ((0 : ℕ) : ℝ) := by simp [S]
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.eval_C] at h00 h11
    exact (by omega : k ≠ 0) (Nat.cast_injective (h11.symm.trans h00))
  have hno_eq : ∀ b : R', b ≠ 0 → ∀ a : R',
      -3 * S * a ^ 2 - 3 * S ^ 2 * a * b + (T - S ^ 3) * b ^ 2 ≠ 0 := by
    intro b; induction hdeg : b.totalDegree using Nat.strong_induction_on generalizing b with
    | _ n ih =>
      intro hb0 a heq; by_cases hSb : S ∣ b
      · obtain ⟨b', rfl⟩ := hSb; have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hb0
        have hS_dvd_3a2 : S ∣ 3 * a ^ 2 := by
          obtain ⟨q, hq⟩ : S ^ 2 ∣ (-3 * S) * a ^ 2 :=
            ⟨3 * S * a * b' - (T - S ^ 3) * b' ^ 2, by linear_combination heq⟩
          exact ⟨-q, mul_left_cancel₀ hS_ne (by linear_combination -hq)⟩
        obtain ⟨a', rfl⟩ := hS_prime.dvd_of_dvd_pow ((IsUnit.dvd_mul_left hunit3).mp hS_dvd_3a2)
        have hred : S ^ 2 * (-3 * S * a' ^ 2 - 3 * S ^ 2 * a' * b' + (T - S ^ 3) * b' ^ 2) = 0 := by
          linear_combination heq
        have hlt : b'.totalDegree < n := by
          rw [← hdeg, MvPolynomial.totalDegree_mul_of_isDomain hS_ne hb'0]; omega
        exact ih b'.totalDegree hlt b' rfl hb'0 a'
          ((mul_eq_zero.mp hred).resolve_left (pow_ne_zero 2 hS_ne))
      · have hS_dvd_rhs : S ∣ (4 * T - S ^ 3) * b ^ 2 := by
          have hid : 3 * (2 * S * a + S ^ 2 * b) ^ 2 = S * (4 * T - S ^ 3) * b ^ 2 := by
            linear_combination -4 * S * heq
          obtain ⟨q, hq⟩ : S ^ 2 ∣ S * (4 * T - S ^ 3) * b ^ 2 :=
            ⟨3 * (2 * a + S * b) ^ 2, by linear_combination -hid⟩
          exact ⟨q, mul_left_cancel₀ hS_ne (by linear_combination hq)⟩
        rcases hS_prime.dvd_or_dvd hS_dvd_rhs with hS_sub | hS_b2
        · exact hS_ndvd ((IsUnit.dvd_mul_left hunit4).mp
            (by simpa using dvd_add hS_sub (dvd_pow_self S (by norm_num : 3 ≠ 0))))
        · exact hSb (hS_prime.dvd_of_dvd_pow hS_b2)
  have hmap_deg : (Polynomial.map ι p).natDegree = 2 := by
    rw [hp_eq]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    exact Polynomial.natDegree_quadratic fun h ↦
      mul_ne_zero hunit3.neg.ne_zero hS_ne (hι_inj (h.trans (map_zero ι).symm))
  have hmap_irr : Irreducible (Polynomial.map ι p) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hmap_deg]; decide)
      fun ξ hξ ↦ ?_
    obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective R' ξ
    have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb_mem⟩
    have hιb : ι b ≠ 0 := fun h ↦ hb0 (hι_inj (h.trans (map_zero ι).symm))
    have hfield : ι (-3 * S * a ^ 2 - 3 * S ^ 2 * a * b + (T - S ^ 3) * b ^ 2) = 0 := by
      have hcalc : ι (-3 * S * a ^ 2 - 3 * S ^ 2 * a * b + (T - S ^ 3) * b ^ 2) =
          ι b ^ 2 * Polynomial.aeval (ι a / ι b) p := by
        rw [hp_eq]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
          Polynomial.aeval_C, Polynomial.aeval_X]; field_simp [hιb]; ring
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hξ; rw [hcalc, hξ, mul_zero]
    exact hno_eq b hb0 a (hι_inj (hfield.trans (map_zero ι).symm))
  exact (MulEquiv.irreducible_iff e).mp
    ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp_prim).mpr hmap_irr)

/-- **Irreducibility of the reduced cone-base cubic** (`millicharge.tex`, line 275): for $m \ge 5$,
`coneCubicReduced m` is irreducible in `MvPolynomial (Fin (m - 1)) ℝ`. -/
theorem irreducible_coneCubicReduced {m : ℕ} (hm5 : 5 ≤ m) :
    Irreducible (coneCubicReduced m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simpa [coneCubicReduced] using irreducible_coneCubicReduced_succ (by omega : 3 ≤ k)

end ConeCubicIrreducible

section ConeBaseDensity

private theorem exists_rat_clebsch_abs_sub_lt (σ : Equiv.Perm (Fin 4)) {v : Fin 4 → ℝ}
    (h01 : v (σ 1) = -v (σ 0)) (h23 : v (σ 3) = -v (σ 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin 4 → ℚ, q ≠ 0 ∧ (∑ i : Fin 4, q i = 0) ∧ (∑ i : Fin 4, q i ^ 3 = 0) ∧
      ∀ i : Fin 4, |(q i : ℝ) - v i| < δ := by
  obtain ⟨q0, hq0_ne, hq0_lt⟩ := exists_rat_ne_zero_abs_sub_lt (v (σ 0)) δ hδ
  obtain ⟨q2, hq2_lt⟩ := exists_rat_abs_sub_lt (v (σ 2)) δ hδ
  let q : Fin 4 → ℚ := ![q0, -q0, q2, -q2] ∘ σ.symm
  refine ⟨q, fun h ↦ hq0_ne (by simpa [q] using congrFun h (σ 0)),
    by rw [← Equiv.sum_comp σ q, Fin.sum_univ_four]; simp [q],
    by rw [← Equiv.sum_comp σ (fun i ↦ q i ^ 3), Fin.sum_univ_four]; simp [q]; ring, fun i ↦ ?_⟩
  obtain ⟨r, rfl⟩ := σ.surjective i
  fin_cases r <;> [simpa [q] using hq0_lt;
    simpa [q, h01, abs_sub_comm, show -(q0 : ℝ) - -(v (σ 0)) = v (σ 0) - q0 by ring] using hq0_lt;
    simpa [q] using hq2_lt;
    simpa [q, h23, abs_sub_comm, show -(q2 : ℝ) - -(v (σ 2)) = v (σ 2) - q2 by ring] using hq2_lt]

private def allanachAlpha {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) : R :=
  ∑ i : Fin m, allanachSplit1 v i * allanachSplit2 v i ^ 2

private theorem map_partialSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (v : Fin m → R) (k : ℕ) : φ (partialSum v k) = partialSum (fun i ↦ φ (v i)) k := by
  simp only [partialSum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private theorem map_allanachSplit1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (v : Fin m → R) (i : Fin m) :
    φ (allanachSplit1 v i) = allanachSplit1 (fun j ↦ φ (v j)) i := by
  simp only [allanachSplit1_apply]; split_ifs <;> simp [map_partialSum]

private theorem map_allanachSplit2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (v : Fin m → R) (i : Fin m) :
    φ (allanachSplit2 v i) = allanachSplit2 (fun j ↦ φ (v j)) i := by
  simp only [allanachSplit2_apply]; split_ifs <;> simp [map_partialSum]

private theorem map_allanachAlpha {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (v : Fin m → R) : φ (allanachAlpha v) = allanachAlpha (fun j ↦ φ (v j)) := by
  simp only [allanachAlpha, map_sum, map_mul, map_pow, map_allanachSplit1, map_allanachSplit2]

private theorem continuous_sum_univ {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : Fin n → α → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous fun x ↦ ∑ j : Fin n, f j x := by
  rw [show (fun x ↦ ∑ j : Fin n, f j x) = ∑ j : Fin n, f j by ext x; simp]
  exact Finset.sum_induction f Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const
    fun j _ ↦ hf j

private theorem continuous_partialSum (m k : ℕ) :
    Continuous (fun v : Fin m → ℝ ↦ partialSum v k) := by
  simp only [partialSum_apply]; refine continuous_sum_univ _ fun i ↦ ?_
  by_cases hi : i.1 ≤ k <;> [simpa [hi] using continuous_apply i; simpa [hi] using continuous_const]

private theorem continuous_allanachSplit1 (m : ℕ) (i : Fin m) :
    Continuous (fun v : Fin m → ℝ ↦ allanachSplit1 v i) := by
  simp only [allanachSplit1_apply]; by_cases h1 : i.1 % 2 = 0
  · by_cases h2 : i.1 + 1 < m <;> simp [h1, h2, continuous_partialSum, continuous_const]
  · simpa [h1] using (continuous_partialSum m (i.1 - 1)).neg

private theorem continuous_allanachSplit2 (m : ℕ) (i : Fin m) :
    Continuous (fun v : Fin m → ℝ ↦ allanachSplit2 v i) := by
  simp only [allanachSplit2_apply]; by_cases h0 : i.1 = 0
  · simpa [h0] using continuous_const
  · by_cases h1 : i.1 % 2 = 1
    · by_cases h2 : i.1 + 1 < m <;> simp [h0, h1, h2, continuous_partialSum, continuous_const]
    · simpa [h0, h1] using (continuous_partialSum m (i.1 - 1)).neg

private theorem continuous_allanachParam_split (m : ℕ) (i : Fin m) :
    Continuous (fun v : Fin m → ℝ ↦ allanachParam (allanachSplit1 v) (allanachSplit2 v) i) := by
  simp only [allanachParam_apply]
  exact ((continuous_sum_univ _ fun j ↦ (continuous_allanachSplit1 m j).mul
      ((continuous_allanachSplit2 m j).pow 2)).mul (continuous_allanachSplit1 m i)).sub
    ((continuous_sum_univ _ fun j ↦ ((continuous_allanachSplit1 m j).pow 2).mul
      (continuous_allanachSplit2 m j)).mul (continuous_allanachSplit2 m i))

private theorem exists_allanachAlpha_ne_zero_root {m : ℕ} (hm5 : 5 ≤ m) :
    ∃ v : Fin m → ℝ, (∑ i : Fin m, v i = 0) ∧ (∑ i : Fin m, v i ^ 3 = 0) ∧
      allanachAlpha v ≠ 0 := by
  obtain ⟨m₁, hm1, m₂, hm2, ha, hb, -⟩ := exists_allanachParam_nonvanishing ℝ hm5
  let α : ℝ := ∑ i : Fin m, m₁ i * m₂ i ^ 2; let β : ℝ := ∑ i : Fin m, m₁ i ^ 2 * m₂ i
  let v : Fin m → ℝ := allanachParam m₁ m₂
  have hv_add : α • m₁ + (-β) • m₂ = v := by
    ext i; simp only [v, allanachParam_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]; ring
  obtain ⟨hs1, hs2⟩ := allanachSplit_unique
    ((allanachM1 ℝ m).smul_mem α hm1) ((allanachM2 ℝ m).smul_mem (-β) hm2) hv_add
  refine ⟨v, sum_allanachParam_eq_zero hm1 hm2, sum_cube_allanachParam_eq_zero hm1 hm2, ?_⟩
  have hα_eq : allanachAlpha v = α ^ 2 * β ^ 2 := by
    simp only [allanachAlpha, ← hs1, ← hs2, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i : Fin m, α * m₁ i * (-β * m₂ i) ^ 2 = α * β ^ 2 * α by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [hα_eq]; exact mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)

private theorem exists_poly_mul_eq_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial (FractionRing R)) :
    ∃ (d : R) (Q : Polynomial R), d ≠ 0 ∧
      Polynomial.map (algebraMap R (FractionRing R)) Q =
        Polynomial.C (algebraMap R (FractionRing R) d) * P := by
  classical
  let ι := algebraMap R (FractionRing R)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) P.support P.coeff
  let c : ℕ → R := fun i ↦ if hi : i ∈ P.support then Classical.choose (hb i hi) else 0
  let Q : Polynomial R := ∑ i ∈ P.support, Polynomial.monomial i (c i)
  refine ⟨(b : R), Q, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hQ_coeff : Q.coeff i = c i := by
    change (Polynomial.lcoeff R i) Q = c i
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hi; · rfl
    · exact (dite_eq_right_iff.mpr fun h ↦ (hi h).elim).symm
  rw [hQ_coeff]; by_cases hi : i ∈ P.support
  · change ι (c i) = ι (b : R) * P.coeff i
    rw [show ι (c i) = (b : R) • P.coeff i by
      simp only [c, hi, ↓reduceDIte]; exact Classical.choose_spec (hb i hi), Algebra.smul_def]
  · rw [show c i = 0 from dite_eq_right_iff.mpr fun h ↦ (hi h).elim, map_zero,
      Polynomial.notMem_support_iff.mp hi, mul_zero]

private noncomputable def coneBaseVecOfY {R : Type*} [CommRing R] {k : ℕ}
    (τ : Equiv.Perm (Fin (k + 2))) (y : Fin (k + 1) → R) (i : Fin (k + 2)) : R :=
  (Fin.snoc (α := fun _ ↦ R) y (-∑ j : Fin (k + 1), y j)) (τ.symm i)

private theorem sum_coneBaseVecOfY {R : Type*} [CommRing R] {k : ℕ}
    (τ : Equiv.Perm (Fin (k + 2))) (y : Fin (k + 1) → R) :
    ∑ i : Fin (k + 2), coneBaseVecOfY τ y i = 0 := by
  dsimp only [coneBaseVecOfY]
  rw [Equiv.sum_comp (τ.symm : Fin (k + 2) ≃ Fin (k + 2))
    (Fin.snoc (α := fun _ ↦ R) y (-∑ j : Fin (k + 1), y j)), Fin.sum_univ_castSucc]; simp

private theorem sum_cube_coneBaseVecOfY {R : Type*} [CommRing R] {k : ℕ}
    (τ : Equiv.Perm (Fin (k + 2))) (y : Fin (k + 1) → R) :
    ∑ i : Fin (k + 2), coneBaseVecOfY τ y i ^ 3 =
      ∑ j : Fin (k + 1), y j ^ 3 - (∑ j : Fin (k + 1), y j) ^ 3 := by
  dsimp only [coneBaseVecOfY]
  rw [Equiv.sum_comp (τ.symm : Fin (k + 2) ≃ Fin (k + 2))
    (fun r ↦ (Fin.snoc (α := fun _ ↦ R) y (-∑ j : Fin (k + 1), y j) r) ^ 3),
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

private theorem exists_allanachAlpha_ne_zero_near {k : ℕ} (hk : 3 ≤ k)
    {v₀ : Fin (k + 2) → ℝ} (hv1 : ∑ i : Fin (k + 2), v₀ i = 0)
    (hv3 : ∑ i : Fin (k + 2), v₀ i ^ 3 = 0) {i₀ j₀ : Fin (k + 2)} (hv_sq : v₀ i₀ ^ 2 ≠ v₀ j₀ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Fin (k + 2) → ℝ, (∑ i : Fin (k + 2), v i = 0) ∧ (∑ i : Fin (k + 2), v i ^ 3 = 0) ∧
      allanachAlpha v ≠ 0 ∧ ∀ i : Fin (k + 2), |v i - v₀ i| < δ := by
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ hv_sq (by rw [h])
  let τ₁ := Equiv.swap (0 : Fin (k + 2)) i₀
  let τ := τ₁.trans (Equiv.swap (τ₁ (Fin.last (k + 1))) j₀)
  have hτ_last : τ (Fin.last (k + 1)) = j₀ := by simp [τ]
  have hτ_zero : τ 0 = i₀ := by
    have hne : i₀ ≠ τ₁ (Fin.last (k + 1)) := fun h ↦
      (by simp [Fin.ext_iff] : (0 : Fin (k + 2)) ≠ Fin.last (k + 1))
        (τ₁.injective ((Equiv.swap_apply_left 0 i₀).trans h))
    dsimp only [τ]
    rw [Equiv.trans_apply, show τ₁ 0 = i₀ from Equiv.swap_apply_left 0 i₀,
      Equiv.swap_apply_of_ne_of_ne hne hi₀j₀]
  let y₀ : Fin (k + 1) → ℝ := fun j ↦ v₀ (τ j.castSucc)
  have hsum_y₀ : -∑ j : Fin (k + 1), y₀ j = v₀ j₀ := by
    have h1 := (Equiv.sum_comp τ v₀).trans hv1
    rw [Fin.sum_univ_castSucc, hτ_last] at h1; dsimp only [y₀]; linear_combination -h1
  have hvec_y₀ : coneBaseVecOfY τ y₀ = v₀ := by
    ext i; obtain ⟨r, rfl⟩ := τ.surjective i; simp only [coneBaseVecOfY, Equiv.symm_apply_apply]
    exact Fin.lastCases (by simp [hsum_y₀, hτ_last]) (fun j ↦ by simp [y₀]) r
  let yPoly : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℝ := fun j ↦ X j + C (y₀ j)
  let vPoly := coneBaseVecOfY τ yPoly
  let QPoly : MvPolynomial (Fin (k + 1)) ℝ := ∑ i : Fin (k + 2), vPoly i ^ 3
  let αPoly : MvPolynomial (Fin (k + 1)) ℝ := allanachAlpha vPoly
  let transEquiv : MvPolynomial (Fin (k + 1)) ℝ ≃ₐ[ℝ] MvPolynomial (Fin (k + 1)) ℝ :=
    AlgEquiv.ofAlgHom (aeval yPoly) (aeval (fun j ↦ X j - C (y₀ j)))
      (algHom_ext fun j ↦ by simp [yPoly]) (algHom_ext fun j ↦ by simp [yPoly])
  have hQ_irr : Irreducible QPoly := by
    rw [show QPoly = transEquiv (∑ j : Fin (k + 1), (X j : MvPolynomial _ ℝ) ^ 3 -
        (∑ j : Fin (k + 1), X j) ^ 3) by
      change QPoly = aeval yPoly _; rw [map_sub, map_pow, map_sum, map_sum]
      simp only [map_pow, aeval_X]; exact sum_cube_coneBaseVecOfY τ yPoly,
      MulEquiv.irreducible_iff transEquiv]
    exact irreducible_coneCubicReduced_succ hk
  let R' := MvPolynomial (Fin k) ℝ; let e := finSuccEquiv ℝ k
  let Q₁ : Polynomial R' := e QPoly; let α₁ : Polynomial R' := e αPoly
  have hQ₁_irr : Irreducible Q₁ := (MulEquiv.irreducible_iff e).mpr hQ_irr
  have heval_w0 : ∀ s : ℝ, MvPolynomial.eval (Fin.cons s (0 : Fin k → ℝ)) QPoly =
      3 * (v₀ i₀ + v₀ j₀) * s ^ 2 + 3 * (v₀ i₀ ^ 2 - v₀ j₀ ^ 2) * s := fun s ↦ by
    have hcons : ∀ j : Fin (k + 1), MvPolynomial.eval (Fin.cons s 0) (yPoly j) =
        y₀ j + if j = 0 then s else 0 :=
      Fin.cases (by simp [yPoly, add_comm]) (fun _ ↦ by simp [yPoly])
    have hQ_eval : MvPolynomial.eval (Fin.cons s 0) QPoly =
        (v₀ i₀ + s) ^ 3 + (∑ j : Fin k, y₀ j.succ ^ 3) + (v₀ j₀ - s) ^ 3 := by
      simp only [QPoly, vPoly, map_sum, map_pow, coneBaseVecOfY]
      rw [Equiv.sum_comp τ.symm fun r ↦ (MvPolynomial.eval (Fin.cons s 0) (Fin.snoc
          (α := fun _ ↦ MvPolynomial (Fin (k + 1)) ℝ) yPoly (-∑ j, yPoly j) r)) ^ 3,
        Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, map_neg, map_sum, hcons, Fin.succ_ne_zero,
        ↓reduceIte, add_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      rw [show y₀ 0 = v₀ i₀ by simp [y₀, hτ_zero],
        show -(∑ j : Fin (k + 1), y₀ j + s) = v₀ j₀ - s by linear_combination hsum_y₀]
    have hcube_rest : ∑ j : Fin k, y₀ j.succ ^ 3 + v₀ i₀ ^ 3 + v₀ j₀ ^ 3 = 0 := by
      have h1 := (Equiv.sum_comp τ (fun x ↦ v₀ x ^ 3)).trans hv3
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, hτ_last] at h1
      simp only [Fin.castSucc_zero, hτ_zero] at h1
      change v₀ i₀ ^ 3 + ∑ j : Fin k, y₀ j.succ ^ 3 + v₀ j₀ ^ 3 = 0 at h1; linear_combination h1
    rw [hQ_eval]; linear_combination hcube_rest
  have hQ₁_deg : 0 < Q₁.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q₁.natDegree = 0)
    have he1 := MvPolynomial.eval_eq_eval_mv_eval' (0 : Fin k → ℝ) 1 QPoly
    have he2 := MvPolynomial.eval_eq_eval_mv_eval' (0 : Fin k → ℝ) (-1) QPoly
    change _ = Polynomial.eval 1 (Polynomial.map (MvPolynomial.eval 0) Q₁) at he1
    change _ = Polynomial.eval (-1) (Polynomial.map (MvPolynomial.eval 0) Q₁) at he2
    rw [hC, Polynomial.map_C, Polynomial.eval_C] at he1 he2
    have heq := he1.trans he2.symm; rw [heval_w0 1, heval_w0 (-1)] at heq
    exact hv_sq (by linear_combination (1 / 6 : ℝ) * heq)
  have hndvd : ¬ Q₁ ∣ α₁ := by
    rintro ⟨q, hq⟩
    obtain ⟨g, hg⟩ : QPoly ∣ αPoly := ⟨e.symm q, e.injective (by simpa [Q₁, α₁, e] using hq)⟩
    obtain ⟨vStar, hvStar1, hvStar3, hvStar_α⟩ :=
      exists_allanachAlpha_ne_zero_root (by omega : 5 ≤ k + 2)
    let zStar : Fin (k + 1) → ℝ := fun j ↦ vStar (τ j.castSucc) - y₀ j
    have hvStar_vec : ∀ i : Fin (k + 2), MvPolynomial.eval zStar (vPoly i) = vStar i := fun i ↦ by
      obtain ⟨r, rfl⟩ := τ.surjective i; simp only [vPoly, coneBaseVecOfY, Equiv.symm_apply_apply]
      refine Fin.lastCases ?_ (fun j ↦ by simp [yPoly, zStar]) r
      simp only [Fin.snoc_last, map_neg, map_sum, yPoly, map_add, eval_X, eval_C, zStar]
      have hsum := (Equiv.sum_comp τ vStar).trans hvStar1; rw [Fin.sum_univ_castSucc] at hsum
      linarith [show ∑ j : Fin (k + 1), (vStar (τ j.castSucc) - y₀ j + y₀ j) =
        ∑ j : Fin (k + 1), vStar (τ j.castSucc) from Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hev := congrArg (MvPolynomial.eval zStar) hg
    rw [map_mul, show MvPolynomial.eval zStar QPoly = 0 by simp [QPoly, hvStar_vec, hvStar3],
      show MvPolynomial.eval zStar αPoly = allanachAlpha vStar by
        simp [αPoly, map_allanachAlpha, hvStar_vec], zero_mul] at hev
    exact hvStar_α hev
  have hQ₁_prim : Q₁.IsPrimitive := isPrimitive_of_irreducible_of_pos_natDegree hQ₁_irr hQ₁_deg
  let K' := FractionRing R'; let ι : R' →+* K' := algebraMap R' K'
  have hndvd_map : ¬ Polynomial.map ι Q₁ ∣ Polynomial.map ι α₁ := fun hdvd ↦
    hndvd (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hQ₁_prim hdvd)
  obtain ⟨A, B, hAB⟩ := ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hQ₁_prim).mp hQ₁_irr).coprime_iff_not_dvd.mpr hndvd_map
  obtain ⟨dA, U, hdA0, hU⟩ := exists_poly_mul_eq_map_fractionRing A
  obtain ⟨dB, V, hdB0, hV⟩ := exists_poly_mul_eq_map_fractionRing B
  let d : R' := dA * dB; have hd0 : d ≠ 0 := mul_ne_zero hdA0 hdB0
  have hbez : (Polynomial.C dB * U) * Q₁ + (Polynomial.C dA * V) * α₁ = Polynomial.C d := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R' K')
    have hU' : Polynomial.map ι U = Polynomial.C (ι dA) * A := hU
    have hV' : Polynomial.map ι V = Polynomial.C (ι dB) * B := hV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, d, map_mul, hU', hV']
    rw [show Polynomial.C (ι dB) * (Polynomial.C (ι dA) * A) * Polynomial.map ι Q₁ +
        Polynomial.C (ι dA) * (Polynomial.C (ι dB) * B) * Polynomial.map ι α₁ =
        Polynomial.C (ι dA) * Polynomial.C (ι dB) *
          (A * Polynomial.map ι Q₁ + B * Polynomial.map ι α₁) by ring, hAB, mul_one]
  let c₂ : ℝ := 3 * (v₀ i₀ + v₀ j₀); let c₁ : ℝ := 3 * (v₀ i₀ ^ 2 - v₀ j₀ ^ 2)
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hv_sq)
  let η : ℝ := min (δ / ((k + 2 : ℕ) : ℝ)) (|c₁| / (2 * (|c₂| + 1)))
  have hη_pos : 0 < η :=
    lt_min (div_pos hδ (by positivity)) (div_pos (abs_pos.mpr hc₁) (by positivity))
  have hf_neg_mul : MvPolynomial.eval (Fin.cons (-η) 0) QPoly *
      MvPolynomial.eval (Fin.cons η 0) QPoly < 0 := by
    have hlt : |c₂ * η| < |c₁| :=
      (abs_mul_lt_of_add_one (half_pos (abs_pos.mpr hc₁))
        ((abs_of_pos hη_pos).symm ▸ (min_le_right _ _).trans_eq (by field_simp))).trans
        (half_lt_self (abs_pos.mpr hc₁))
    have hsq : (c₂ * η) ^ 2 < c₁ ^ 2 := by
      rw [← sq_abs (c₂ * η), ← sq_abs c₁]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    rw [heval_w0 (-η), heval_w0 η,
      show (3 * (v₀ i₀ + v₀ j₀) * (-η) ^ 2 + 3 * (v₀ i₀ ^ 2 - v₀ j₀ ^ 2) * (-η)) *
          (3 * (v₀ i₀ + v₀ j₀) * η ^ 2 + 3 * (v₀ i₀ ^ 2 - v₀ j₀ ^ 2) * η) =
          -(η ^ 2 * ((c₁ + c₂ * η) * (c₁ - c₂ * η))) by dsimp [c₁, c₂]; ring]
    exact neg_lt_zero.mpr (mul_pos (pow_pos hη_pos 2) (by nlinarith))
  let U : Set (Fin k → ℝ) :=
    {w | MvPolynomial.eval (Fin.cons (-η) w) QPoly * MvPolynomial.eval (Fin.cons η w) QPoly < 0} ∩
    {w | ∀ j : Fin k, |w j| < η}
  have hU_open : IsOpen U := by
    have hcw : ∀ s : ℝ, Continuous (fun w : Fin k → ℝ ↦ MvPolynomial.eval (Fin.cons s w) QPoly) :=
      fun s ↦ (MvPolynomial.continuous_eval QPoly).comp (continuous_pi fun j ↦ by
        cases j using Fin.cases <;> [exact continuous_const; exact continuous_apply _])
    refine IsOpen.inter (isOpen_lt ((hcw (-η)).mul (hcw η)) continuous_const) ?_
    rw [show {w : Fin k → ℝ | ∀ j : Fin k, |w j| < η} =
      ⋂ j : Fin k, (fun w : Fin k → ℝ ↦ |w j|) ⁻¹' Set.Iio η by ext w; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage (continuous_apply j).abs
  have h_not_all_zero : ∃ w ∈ U, ∃ s ∈ Set.Icc (-η) η,
      MvPolynomial.eval (Fin.cons s w) QPoly = 0 ∧ MvPolynomial.eval (Fin.cons s w) αPoly ≠ 0 := by
    by_contra! hall
    refine hd0 (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior
      ⟨0, by rw [hU_open.interior_eq]; exact ⟨hf_neg_mul, fun j ↦ by simp [hη_pos]⟩⟩ fun w hw ↦ ?_)
    have hmul : MvPolynomial.eval (Fin.cons (-η) w) QPoly *
        MvPolynomial.eval (Fin.cons η w) QPoly < 0 := hw.1
    have hcont_s : Continuous (fun s : ℝ ↦ MvPolynomial.eval (Fin.cons s w) QPoly) :=
      (MvPolynomial.continuous_eval QPoly).comp (continuous_pi fun j ↦ by
        cases j using Fin.cases <;> [exact continuous_id; exact continuous_const])
    obtain ⟨s, hs, hQs⟩ : ∃ s ∈ Set.Icc (-η) η, MvPolynomial.eval (Fin.cons s w) QPoly = 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hmul.ne) with hneg | hpos
      · exact intermediate_value_Icc (by linarith) hcont_s.continuousOn
          ⟨hneg.le, (pos_of_mul_neg_right hmul hneg.le).le⟩
      · exact intermediate_value_Icc' (by linarith) hcont_s.continuousOn
          ⟨(neg_of_mul_neg_right hmul hpos.le).le, hpos.le⟩
    have hev := congrArg (fun g ↦ Polynomial.eval s (Polynomial.map (MvPolynomial.eval w) g)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C,
      show Polynomial.eval s (Polynomial.map (MvPolynomial.eval w) Q₁) = 0 by
        rw [← MvPolynomial.eval_eq_eval_mv_eval']; exact hQs,
      show Polynomial.eval s (Polynomial.map (MvPolynomial.eval w) α₁) = 0 by
        rw [← MvPolynomial.eval_eq_eval_mv_eval']; exact hall w hw s hs hQs,
      mul_zero, add_zero] at hev
    exact hev.symm
  obtain ⟨w, hwU, s, hs, hQs, hαs⟩ := h_not_all_zero
  let y₁ : Fin (k + 1) → ℝ := fun j ↦ MvPolynomial.eval (Fin.cons s w) (yPoly j)
  let v := coneBaseVecOfY τ y₁
  have hv_eval : ∀ i, MvPolynomial.eval (Fin.cons s w) (vPoly i) = v i := fun i ↦ by
    dsimp only [v, vPoly, coneBaseVecOfY]
    exact Fin.lastCases (by simp [map_neg, map_sum, y₁]) (fun j ↦ by simp [y₁]) (τ.symm i)
  refine ⟨v, sum_coneBaseVecOfY τ y₁,
    by simp_rw [← hv_eval]; simpa [QPoly, map_sum, map_pow] using hQs,
    by rwa [← show (fun i ↦ MvPolynomial.eval (Fin.cons s w) (vPoly i)) = v from funext hv_eval,
      ← map_allanachAlpha _ vPoly], fun i ↦ ?_⟩
  obtain ⟨r, rfl⟩ := τ.surjective i
  rw [show v (τ r) - v₀ (τ r) = coneBaseVecOfY τ y₁ (τ r) - coneBaseVecOfY τ y₀ (τ r) by
    rw [hvec_y₀]]
  dsimp only [coneBaseVecOfY]; rw [Equiv.symm_apply_apply]
  have hy_diff : ∀ j : Fin (k + 1), y₁ j - y₀ j = Fin.cons (α := fun _ ↦ ℝ) s w j :=
    Fin.cases (by simp [y₁, yPoly]) (fun _ ↦ by simp [y₁, yPoly])
  have hk1_lt : ((k + 1 : ℕ) : ℝ) * η < δ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; push_cast; nlinarith)
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simp only [Fin.snoc_last]
    rw [show -(∑ j : Fin (k + 1), y₁ j) - -(∑ j : Fin (k + 1), y₀ j) =
        -(∑ j : Fin (k + 1), (y₁ j - y₀ j)) by rw [Finset.sum_sub_distrib]; ring, abs_neg]
    simp only [hy_diff, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hw_sum : ∑ j : Fin k, |w j| ≤ (k : ℝ) * η :=
      (Finset.sum_le_sum fun j _ ↦ (hwU.2 j).le).trans_eq (by simp)
    have hle_sum : |s| + ∑ j : Fin k, |w j| ≤ ((k + 1 : ℕ) : ℝ) * η := by
      push_cast; linarith [abs_le.mpr hs]
    linarith [abs_add_le s (∑ j : Fin k, w j), Finset.abs_sum_le_sum_abs w Finset.univ]
  · simp only [Fin.snoc_castSucc, hy_diff]
    have hη_lt : η < δ := lt_of_le_of_lt
      (le_mul_of_one_le_left hη_pos.le (by exact_mod_cast (by omega : 1 ≤ k + 1))) hk1_lt
    exact Fin.cases (lt_of_le_of_lt (abs_le.mpr hs) hη_lt) (fun m ↦ (hwU.2 m).trans hη_lt) j

/-- Rational approximation within `δ` on the cone base $V(\sum v_i, \sum v_i^3)$ for $m \ge 4$. -/
theorem exists_rat_coneBase_abs_sub_lt {m : ℕ} (hm4 : 4 ≤ m) {v₀ : Fin m → ℝ}
    (hv₀ : v₀ ≠ 0) (hv1 : ∑ i : Fin m, v₀ i = 0) (hv3 : ∑ i : Fin m, v₀ i ^ 3 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin m → ℚ, q ≠ 0 ∧ (∑ i : Fin m, q i = 0) ∧ (∑ i : Fin m, q i ^ 3 = 0) ∧
      ∀ i : Fin m, |(q i : ℝ) - v₀ i| < δ := by
  rcases eq_or_lt_of_le hm4 with rfl | hm5
  · have hP' : Projectivization.mk ℝ v₀ hv₀ ∈ coneBasePointSet ℝ 4 :=
      (mem_coneBasePointSet_mk_iff v₀ hv₀).mpr ⟨hv1, hv3⟩
    rw [coneBasePointSet_four_eq_union] at hP'
    simp only [Set.mem_union, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff _ hv₀,
      mem_clebschLine1_iff, mem_clebschLine2_iff, mem_clebschLine3_iff] at hP'
    rcases hP' with (⟨h1, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩
    · exact exists_rat_clebsch_abs_sub_lt (Equiv.refl _) h1 h3 hδ
    · exact exists_rat_clebsch_abs_sub_lt (Equiv.swap 1 2)
        (by simpa [Equiv.swap_apply_def] using h2) (by simpa [Equiv.swap_apply_def] using h3) hδ
    · exact exists_rat_clebsch_abs_sub_lt (Equiv.swap 1 3)
        (by simpa [Equiv.swap_apply_def] using h3)
        (by simpa [Equiv.swap_apply_def] using neg_eq_iff_eq_neg.mp h2.symm) hδ
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    by_cases hsq : ∀ i : Fin (k + 2), v₀ i ^ 2 = v₀ 0 ^ 2
    · have h0_ne : v₀ 0 ≠ 0 := fun h0 ↦ hv₀ (funext fun i ↦ by
        have hi := hsq i; rw [h0, zero_pow two_ne_zero, sq_eq_zero_iff] at hi; exact hi)
      let s : Fin (k + 2) → ℚ := fun i ↦ if v₀ i = v₀ 0 then 1 else -1
      have hv_eq : ∀ i, v₀ i = v₀ 0 * (s i : ℝ) := fun i ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i) with h | h
        · simp [s, h]
        · dsimp only [s]; split_ifs with h'; · exact absurd (by linarith) h0_ne
          · rw [h]; norm_num
      have hs1 : ∑ i : Fin (k + 2), s i = 0 := Rat.cast_injective (α := ℝ) (by
        rw [Rat.cast_sum, Rat.cast_zero]
        exact (mul_eq_zero.mp ((Finset.mul_sum ..).trans
          ((Finset.sum_congr rfl fun i _ ↦ (hv_eq i).symm).trans hv1))).resolve_left h0_ne)
      have hs3 : ∑ i : Fin (k + 2), s i ^ 3 = 0 := Rat.cast_injective (α := ℝ) (by
        rw [Rat.cast_sum, Rat.cast_zero]; simp only [Rat.cast_pow]
        exact (mul_eq_zero.mp ((Finset.mul_sum ..).trans ((Finset.sum_congr rfl fun i _ ↦ by
          rw [hv_eq i]; ring).trans hv3))).resolve_left (pow_ne_zero 3 h0_ne))
      obtain ⟨qc, hqc_ne, hqc_lt⟩ := exists_rat_ne_zero_abs_sub_lt (v₀ 0) δ hδ
      let q : Fin (k + 2) → ℚ := fun i ↦ qc * s i
      refine ⟨q, fun h ↦ hqc_ne (by simpa [q, s] using congrFun h 0),
        by simp_rw [q]; rw [← Finset.mul_sum, hs1, mul_zero],
        by simp_rw [q, mul_pow]; rw [← Finset.mul_sum, hs3, mul_zero], fun i ↦ ?_⟩
      have hs_abs : |(s i : ℝ)| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      rw [hv_eq i, show (q i : ℝ) - v₀ 0 * (s i : ℝ) = ((qc : ℝ) - v₀ 0) * (s i : ℝ) by
        simp [q]; ring, abs_mul, hs_abs, mul_one]; exact hqc_lt
    · push Not at hsq; obtain ⟨i₀, hi₀⟩ := hsq; obtain ⟨j_ne, hj_ne⟩ := Function.ne_iff.mp hv₀
      obtain ⟨v, hv_1, hv_3, hv_α, hv_lt⟩ := exists_allanachAlpha_ne_zero_near (by omega : 3 ≤ k)
        hv1 hv3 hi₀ (lt_min (half_pos hδ) (div_pos (abs_pos.mpr hj_ne) (by norm_num : (0 : ℝ) < 2)))
      let α : ℝ := allanachAlpha v
      have hv_ne : ∀ i : Fin (k + 2),
          allanachParam (allanachSplit1 v) (allanachSplit2 v) i = α * v i := fun i ↦ by
        simpa [α, allanachAlpha] using congrFun (allanachParam_allanachSplit_eq hv_1 hv_3) i
      have hv_j_ne : v j_ne ≠ 0 := fun hvj ↦ by
        have h1 : |v₀ j_ne| < |v₀ j_ne| / 2 := by
          simpa [hvj] using (hv_lt j_ne).trans_le (min_le_right _ _)
        linarith [abs_pos.mpr hj_ne]
      let M : ℝ := 1 + Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ |α * v i|
      have hM_pos : 0 < M := pos_one_add_sup' (by omega) (fun i ↦ α * v i)
      obtain ⟨qc, hqc_ne, hqc_lt⟩ :=
        exists_rat_ne_zero_abs_sub_lt α⁻¹ ((δ / 4) / M) (div_pos (div_pos hδ (by norm_num)) hM_pos)
      let ε_v : ℝ := min ((δ / 4) / (|(qc : ℝ)| + 1)) (|α * v j_ne| / 2)
      have hεv_pos : 0 < ε_v :=
        lt_min (div_pos (div_pos hδ (by norm_num)) (by positivity))
          (div_pos (abs_pos.mpr (mul_ne_zero hv_α hv_j_ne)) (by norm_num))
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp
        (continuous_pi fun i ↦ continuous_allanachParam_split (k + 2) i).continuousAt ε_v hεv_pos
      choose q₀ hq₀_lt using fun i : Fin (k + 2) ↦ exists_rat_abs_sub_lt (v i) η hη_pos
      let q₀R : Fin (k + 2) → ℝ := fun i ↦ (q₀ i : ℝ)
      have hdist_par := hη_ball ((dist_pi_lt_iff hη_pos).mpr fun i ↦ by
        simpa [Real.dist_eq, q₀R] using hq₀_lt i)
      let q₁ : Fin (k + 2) → ℚ := allanachParam (allanachSplit1 q₀) (allanachSplit2 q₀)
      have hq₁_lt : ∀ i, |(q₁ i : ℝ) - α * v i| < ε_v := fun i ↦ by
        have hcast : (q₁ i : ℝ) = allanachParam (allanachSplit1 q₀R) (allanachSplit2 q₀R) i := by
          change Rat.castHom ℝ (q₁ i) = _
          simp only [q₁, q₀R, allanachParam_apply, map_sub, map_mul, map_sum, map_pow,
            map_allanachSplit1 (Rat.castHom ℝ), map_allanachSplit2 (Rat.castHom ℝ)]; rfl
        rw [hcast, ← hv_ne i]; exact (dist_le_pi_dist _ _ i).trans_lt hdist_par
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
        have hlt := (hq₁_lt j_ne).trans_le (min_le_right _ _)
        rw [h0, Pi.zero_apply, Rat.cast_zero, zero_sub, abs_neg] at hlt
        linarith [abs_pos.mpr (mul_ne_zero hv_α hv_j_ne)]
      let q : Fin (k + 2) → ℚ := fun i ↦ qc * q₁ i
      refine ⟨q,
        fun h ↦ hq₁_ne (funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hqc_ne),
        by simp_rw [q]; rw [← Finset.mul_sum,
          sum_allanachParam_eq_zero (allanachSplit1_mem q₀) (allanachSplit2_mem q₀), mul_zero],
        by simp_rw [q, mul_pow]; rw [← Finset.mul_sum,
          sum_cube_allanachParam_eq_zero (allanachSplit1_mem q₀) (allanachSplit2_mem q₀), mul_zero],
        fun i ↦ ?_⟩
      have hsplit : (q i : ℝ) - v i =
          (qc : ℝ) * ((q₁ i : ℝ) - α * v i) + ((qc : ℝ) - α⁻¹) * (α * v i) := by
        simp only [q, Rat.cast_mul]
        conv_lhs => rw [show v i = (α⁻¹ * α) * v i by rw [inv_mul_cancel₀ hv_α, one_mul]]
        ring
      have h1 :=
        abs_mul_lt_of_add_one (div_pos hδ (by norm_num)) ((hq₁_lt i).le.trans (min_le_left _ _))
      have h2 : |((qc : ℝ) - α⁻¹) * (α * v i)| < δ / 4 :=
        abs_mul_lt_of_bound hM_pos (div_pos hδ (by norm_num)) hqc_lt (by
          linarith [Finset.le_sup' (fun j : Fin (k + 2) ↦ |α * v j|) (Finset.mem_univ i)])
      have hqv : |(q i : ℝ) - v i| < δ / 2 := by
        rw [hsplit]; linarith [abs_add_le ((qc : ℝ) * ((q₁ i : ℝ) - α * v i))
          (((qc : ℝ) - α⁻¹) * (α * v i))]
      linarith [abs_sub_le (q i : ℝ) (v i) (v₀ i), (hv_lt i).trans_le (min_le_left _ _)]

/-- **Euclidean density of rational points on $V(\sum v_i, \sum v_i^3)$** (`millicharge.tex`,
line 277): for $m \ge 5$, $\mathbb{Q}$-points are Euclidean-dense in
$V(\sum v_i, \sum v_i^3)(\mathbb{R})$. -/
theorem dense_ratPoints_coneBasePointSet_euclidean {m : ℕ} (hm5 : 5 ≤ m) :
    coneBasePointSet ℝ m ⊆ closure (ratToRealProj '' coneBasePointSet ℚ m) := by
  intro P hP; rw [← P.mk_rep]
  obtain ⟨hv1, hv3⟩ := (mem_coneBasePointSet_mk_iff P.rep P.rep_ne_zero).mp
    (by simpa [Projectivization.mk_rep] using hP)
  refine mem_closure_mk_of_forall_delta P.rep_ne_zero fun δ hδ ↦ ?_
  obtain ⟨q, hq, hq1, hq3, hlt⟩ :=
    exists_rat_coneBase_abs_sub_lt (by omega : 4 ≤ m) P.rep_ne_zero hv1 hv3 hδ
  exact ⟨fun i ↦ (q i : ℝ), hlt, fun h ↦ hq (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h i)),
    ⟨Projectivization.mk ℚ q hq, (mem_coneBasePointSet_mk_iff q hq).mpr ⟨hq1, hq3⟩,
      ratToRealProj_mk q hq⟩⟩

/-- Subtype `Dense` formulation of `dense_ratPoints_coneBasePointSet_euclidean`. -/
theorem dense_subtype_ratPoints_coneBasePointSet_euclidean {m : ℕ} (hm5 : 5 ≤ m) :
    Dense {P : coneBasePointSet ℝ m | P.1 ∈ ratToRealProj '' coneBasePointSet ℚ m} :=
  dense_subtype_of_subset_closure Projectivization.instTopologicalSpace
    ratToRealProj_coneBasePointSet_subset (dense_ratPoints_coneBasePointSet_euclidean hm5)

/-- **Projective Zariski density of rational points on $V(\sum v_i, \sum v_i^3)$**
(`millicharge.tex`, Footnote 5 & line 277): for $m \ge 5$, $\mathbb{Q}$-points are dense in
$V(\sum v_i, \sum v_i^3)(\mathbb{R})$ with respect to `Projectivization.projZariskiTopology`. -/
theorem dense_ratPoints_coneBasePointSet_projZariski {m : ℕ} (hm5 : 5 ≤ m) :
    coneBasePointSet ℝ m ⊆
      @closure (ℙ ℝ (Fin m → ℝ)) (Projectivization.projZariskiTopology ℝ (Fin m))
        (ratToRealProj '' coneBasePointSet ℚ m) :=
  (dense_ratPoints_coneBasePointSet_euclidean hm5).trans (closure_subset_projZariskiClosure _)

/-- Subtype `Dense` formulation of `dense_ratPoints_coneBasePointSet_projZariski`. -/
theorem dense_subtype_ratPoints_coneBasePointSet_projZariski {m : ℕ} (hm5 : 5 ≤ m) :
    @Dense (coneBasePointSet ℝ m)
      (@instTopologicalSpaceSubtype (ℙ ℝ (Fin m → ℝ)) (fun P ↦ P ∈ coneBasePointSet ℝ m)
        (Projectivization.projZariskiTopology ℝ (Fin m)))
      {P : coneBasePointSet ℝ m | P.1 ∈ ratToRealProj '' coneBasePointSet ℚ m} :=
  dense_subtype_of_subset_closure (Projectivization.projZariskiTopology ℝ (Fin m))
    ratToRealProj_coneBasePointSet_subset (dense_ratPoints_coneBasePointSet_projZariski hm5)

end ConeBaseDensity

end Papers.arxiv_2610_26092

end
