module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Jelonek, "On mappings with
   Jacobian one", arXiv:2607.20597v2, https://arxiv.org/abs/2607.20597. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import Papers.arxiv_2607_20597.Space

import PaperLib.AlgebraicGeometry.AffineSpace.InverseDegree
import PaperLib.AlgebraicGeometry.Variety.ComplexAnalyticClosure
import PaperLib.RingTheory.Jacobian.Birational
import PaperLib.RingTheory.Jacobian.BoundedDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Zariski Closedness of the Bounded-Degree Polynomial Automorphism Locus

This module formalizes Jelonek's Main Lemma (`Lemma 2.1` in `arXiv:2607.20597v2`), proving that
the set `AVar n d` (`A(n, d)`) of polynomial automorphisms `F : ℂⁿ → ℂⁿ` of total degree at most
`d` with formal Jacobian determinant `1` is closed in the classical affine Zariski topology on
`OmegaSpace n d` (`Ω(n, d)`). Every declaration in this module uses only standard Lean axioms.

Following Jelonek's two-part argument verbatim:
1. **Zariski constructibility (`isConstructible_affineZariski_AVar`)**: in the product space
   `Ω(n, d) × Ω(n, d ^ (n - 1))`, modeled on the finite-coordinate affine space
   `BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ`, the right-inverse pair locus
   `rightInvPairSet n d = {(F, G) | F ∘ G = id}` is Zariski-closed. By the `d ^ (n - 1)` degree
   bound for inverse polynomial maps (`MvPolynomial.totalDegree_symm_le_pow`) and Noetherian
   left-to-two-sided polynomial invertibility (`MvPolynomial.isPolyInverse_of_compPoly_eq_X`),
   `AVar n d` equals the intersection of `XVar n d` with the first-factor projection of
   `rightInvPairSet n d`, hence is Zariski-constructible by Chevalley's theorem
   (`AlgebraicGeometry.isConstructible_affineZariski_image_precomp`).
2. **Euclidean closedness (`isClosed_AVar`) and Zariski closedness
   (`isClosed_affineZariski_AVar`)**: if `f_k ∈ A(n, d)` converges to `F` in the Euclidean topology
   on `Ω(n, d)`, after normalizing `f_k(0) = 0` via translation invariance, evaluating `g_k = f_k⁻¹`
   at bounded points `w_k = f_k(1, …, 1)` yields a uniform positive lower bound `ε < ‖g_{k, j}‖` on
   the coefficient supremum norm. Extracting a convergent subsequence of normalized inverse
   polynomials `g̃_{k, j} = g_{k, j} / ‖g_{k, j}‖` on the unit sphere and `a(k) = ‖g_{k, j}‖⁻¹` in
   `[0, ε⁻¹]` produces a nonzero non-constant polynomial `Q_j` with `Q_j(F_1, …, F_n) = a x_j`.
   Algebraic independence of `F_1, …, F_n`
   (`MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero`) forces `a ≠ 0`, giving left
   polynomial inverses `Q'_j = a⁻¹ Q_j` for every coordinate and hence `F ∈ A(n, d)`. Since a
   Euclidean-closed Zariski-constructible subset of complex affine space is Zariski-closed
   (`AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed`), `AVar n d` is
   Zariski-closed.

## Main declarations

- `Papers.arxiv_2607_20597.rightInvPairSet`,
  `Papers.arxiv_2607_20597.rightInvPairSet_eq_zeroLocus`,
  `Papers.arxiv_2607_20597.isClosed_affineZariski_rightInvPairSet`: the algebraic locus
  `S = {(F, G) ∈ Ω(n, d) × Ω(n, d ^ (n - 1)) | F ∘ G = id}` and its Zariski closedness.
- `Papers.arxiv_2607_20597.AVar_eq_proj_rightInvPairSet_inter_XVar`,
  `Papers.arxiv_2607_20597.isConstructible_affineZariski_AVar`: Jelonek's projection identity
  `A(n, d) = π(S) ∩ X(n, d)` and Zariski constructibility of `A(n, d)`.
- `Papers.arxiv_2607_20597.isClosed_AVar`: Euclidean closedness of `A(n, d)`.
- `Papers.arxiv_2607_20597.isClosed_affineZariski_AVar`: Jelonek's Main Lemma establishing
  Zariski closedness of `A(n, d)`.

## Source correspondence

- Zbigniew Jelonek, *On mappings with Jacobian one*, `arXiv:2607.20597v2`
  (`jacobian-copy.tex`, Section 2, Lemma 2.1, lines 90–118):
  - Lines 95–97 (constructibility of `A(n, d)` via `S` and Chevalley's theorem):
    `rightInvPairSet`, `isClosed_affineZariski_rightInvPairSet`,
    `AVar_eq_proj_rightInvPairSet_inter_XVar`, `isConstructible_affineZariski_AVar`.
  - Lines 101–117 (Euclidean closedness of `A(n, d)` via inverse degree bound, coefficient-norm
    normalization, compactness, and algebraic independence): `isClosed_AVar`.
  - Lines 90–92 & 101 (Main Lemma — Zariski closedness of `A(n, d)`):
    `isClosed_affineZariski_AVar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20597

/-! ### 1. Zariski constructibility of `A(n, d)` via Chevalley's theorem -/

/-- The right-inverse pair locus `S = {(F, G) ∈ Ω(n, d) × Ω(n, d ^ (n - 1)) | F ∘ G = id}`,
modeled on the finite-coordinate affine space
`BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ`. -/
@[nolint defsWithUnderscore]
def rightInvPairSet (n d : ℕ) :
    Set (BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ) :=
  {FG | MvPolynomial.compPoly (polyOf (FG ∘ Sum.inl)) (polyOf (FG ∘ Sum.inr)) = MvPolynomial.X}

/-- Definitional expansion of `rightInvPairSet`. -/
theorem rightInvPairSet_def (n d : ℕ) :
    rightInvPairSet n d =
      {FG | MvPolynomial.compPoly (polyOf (FG ∘ Sum.inl)) (polyOf (FG ∘ Sum.inr)) =
        MvPolynomial.X} := by
  rfl

@[simp, grind =]
theorem mem_rightInvPairSet_iff {n d : ℕ}
    {FG : BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ} :
    FG ∈ rightInvPairSet n d ↔
      MvPolynomial.compPoly (polyOf (FG ∘ Sum.inl)) (polyOf (FG ∘ Sum.inr)) = MvPolynomial.X := by
  rfl

/-- Zero-locus presentation of `rightInvPairSet n d` in
`BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ`. -/
theorem rightInvPairSet_eq_zeroLocus (n d : ℕ) :
    rightInvPairSet n d =
      MvPolynomial.zeroLocus ℂ (Ideal.span
        {compPairCoordPoly n d (d ^ (n - 1)) p -
          MvPolynomial.C ((MvPolynomial.X p.1 : MvPolynomial (Fin n) ℂ).coeff p.2) |
          p : Fin n × (Fin n →₀ ℕ)}) := by
  ext FG
  have hFG_elim : Sum.elim (FG ∘ Sum.inl) (FG ∘ Sum.inr) = FG := by
    funext x
    cases x <;> rfl
  rw [mem_rightInvPairSet_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, forall_exists_index, forall_apply_eq_imp_iff, map_sub,
    MvPolynomial.aeval_C]
  constructor
  · intro hcomp p
    conv_lhs => rw [← hFG_elim]
    rw [aeval_compPairCoordPoly, hcomp]
    simp
  · intro hzero
    funext i
    ext m
    have hp := hzero (i, m)
    rw [← hFG_elim, aeval_compPairCoordPoly] at hp
    exact sub_eq_zero.mp (by simpa using hp)

/-- The right-inverse pair locus `rightInvPairSet n d` is Zariski-closed. -/
theorem isClosed_affineZariski_rightInvPairSet (n d : ℕ) :
    @IsClosed (BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1)) → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ
        (BoundedPolyCoord n d ⊕ BoundedPolyCoord n (d ^ (n - 1))))
      (rightInvPairSet n d) := by
  rw [rightInvPairSet_eq_zeroLocus]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- Jelonek's projection identity `A(n, d) = π(S) ∩ X(n, d)`: a degree-`≤ d` polynomial map `F`
belongs to `AVar n d` if and only if `F ∈ XVar n d` and `F` admits a right polynomial inverse `G`
of total degree at most `d ^ (n - 1)`. -/
theorem AVar_eq_proj_rightInvPairSet_inter_XVar (n d : ℕ) :
    AVar n d = ((fun FG ↦ FG ∘ Sum.inl) '' rightInvPairSet n d) ∩ XVar n d := by
  ext F
  constructor
  · intro hF
    obtain ⟨hdet, hinv⟩ := mem_AVar_iff.mp hF
    obtain ⟨Q, hQ⟩ := (MvPolynomial.hasPolyInverse_def (polyOf F)).mp hinv
    have hQdeg : ∀ j, (Q j).totalDegree ≤ d ^ (n - 1) :=
      PaperLib.AlgebraicGeometry.AffineSpace.totalDegree_symm_le_pow hQ (totalDegree_polyOf_le F)
    let G : OmegaSpace n (d ^ (n - 1)) := ofPoly (d ^ (n - 1)) Q hQdeg
    refine ⟨⟨Sum.elim F G, ?_, ?_⟩, mem_XVar_iff.mpr hdet⟩
    · rw [mem_rightInvPairSet_iff]
      have hinl : Sum.elim F G ∘ Sum.inl = F := funext fun _ ↦ rfl
      have hinr : Sum.elim F G ∘ Sum.inr = G := funext fun _ ↦ rfl
      rw [hinl, hinr, polyOf_ofPoly]
      exact ((MvPolynomial.isPolyInverse_def (polyOf F) Q).mp hQ).2
    · funext _
      rfl
  · rintro ⟨⟨FG, hFG, rfl⟩, hX⟩
    rw [mem_AVar_iff]
    refine ⟨mem_XVar_iff.mp hX, ?_⟩
    have hcomp : MvPolynomial.compPoly (polyOf (FG ∘ Sum.inl)) (polyOf (FG ∘ Sum.inr)) =
        MvPolynomial.X :=
      mem_rightInvPairSet_iff.mp hFG
    have hinv : MvPolynomial.IsPolyInverse (polyOf (FG ∘ Sum.inl)) (polyOf (FG ∘ Sum.inr)) :=
      (MvPolynomial.isPolyInverse_of_compPoly_eq_X hcomp).symm
    exact (MvPolynomial.hasPolyInverse_def _).mpr ⟨polyOf (FG ∘ Sum.inr), hinv⟩

/-- `AVar n d` is constructible in the classical affine Zariski topology on `OmegaSpace n d`. -/
theorem isConstructible_affineZariski_AVar (n d : ℕ) :
    @Topology.IsConstructible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (AVar n d) := by
  rw [AVar_eq_proj_rightInvPairSet_inter_XVar]
  exact @Topology.IsConstructible.inter (OmegaSpace n d)
    (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) _ _
    (AlgebraicGeometry.isConstructible_affineZariski_image_precomp Sum.inl
      (AlgebraicGeometry.isConstructible_affineZariski_of_isClosed
        (isClosed_affineZariski_rightInvPairSet n d)))
    (AlgebraicGeometry.isConstructible_affineZariski_of_isClosed
      (isClosed_affineZariski_XVar n d))

/-! ### 2. Euclidean closedness of `A(n, d)` via compactness and algebraic independence -/

/-- Reconstructs a polynomial in `MvPolynomial (Fin n) ℂ` of total degree at most `D` from a
coefficient vector on `BoundedMonomial n D`. -/
private noncomputable def polyOfBoundedCoeff {n D : ℕ} [Fintype (BoundedMonomial n D)]
    (v : BoundedMonomial n D → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ s : BoundedMonomial n D, MvPolynomial.monomial s.1 (v s)

private lemma coeff_polyOfBoundedCoeff_of_le {n D : ℕ} [Fintype (BoundedMonomial n D)]
    (v : BoundedMonomial n D → ℂ) (s : BoundedMonomial n D) :
    (polyOfBoundedCoeff v).coeff s.1 = v s := by
  classical
  change (∑ t : BoundedMonomial n D, MvPolynomial.monomial t.1 (v t)).coeff s.1 = v s
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ t : BoundedMonomial n D,
      (MvPolynomial.monomial t.1 (v t)).coeff s.1 = if t = s then v s else 0 := fun t ↦ by
    rw [MvPolynomial.coeff_monomial]
    by_cases hts : t = s
    · subst hts; simp
    · simp [hts, show t.1 ≠ s.1 from fun heq ↦ hts (Subtype.ext heq)]
  simp_rw [hterm]
  simp

private lemma coeff_polyOfBoundedCoeff_of_gt {n D : ℕ} [Fintype (BoundedMonomial n D)]
    (v : BoundedMonomial n D → ℂ) {m : Fin n →₀ ℕ} (hm : D < m.degree) :
    (polyOfBoundedCoeff v).coeff m = 0 := by
  change (∑ t : BoundedMonomial n D, MvPolynomial.monomial t.1 (v t)).coeff m = 0
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.mpr fun htm ↦ absurd (htm ▸ t.2) (Nat.not_le_of_gt hm)

private lemma totalDegree_polyOfBoundedCoeff_le {n D : ℕ} [Fintype (BoundedMonomial n D)]
    (v : BoundedMonomial n D → ℂ) :
    (polyOfBoundedCoeff v).totalDegree ≤ D := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hgt
  exact MvPolynomial.mem_support_iff.mp hm
    (coeff_polyOfBoundedCoeff_of_gt v (Nat.lt_of_not_ge hgt))

private lemma polyOfBoundedCoeff_coeff_eq {n D : ℕ} [Fintype (BoundedMonomial n D)]
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ D) :
    polyOfBoundedCoeff (fun s : BoundedMonomial n D ↦ p.coeff s.1) = p := by
  ext m
  by_cases hm : m.degree ≤ D
  · exact coeff_polyOfBoundedCoeff_of_le _ ⟨m, hm⟩
  · rw [coeff_polyOfBoundedCoeff_of_gt _ (Nat.lt_of_not_ge hm)]
    symm
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (Nat.lt_of_not_ge hm))

private lemma prod_le_prod_real {ι : Type*} (t : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ t, 0 ≤ f i) (hfg : ∀ i ∈ t, f i ≤ g i) :
    (∏ i ∈ t, f i) ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have h0s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a :=
      (hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      h0s hga

private lemma exists_norm_bound_of_tendsto_pi {n : ℕ} {w : ℕ → Fin n → ℂ} {w₀ : Fin n → ℂ}
    (hw : Filter.Tendsto w Filter.atTop (nhds w₀)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (k : ℕ) (i : Fin n), ‖w k i‖ ≤ R := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw 1 zero_lt_one
  let R : ℝ := 1 + (‖w₀‖ + 1) + ∑ m ∈ Finset.range N, ‖w m‖
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, ‖w m‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨R, by linarith [norm_nonneg w₀], fun k i ↦ (norm_le_pi_norm (w k) i).trans ?_⟩
  by_cases hk : k < N
  · have hle : ‖w k‖ ≤ ∑ m ∈ Finset.range N, ‖w m‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
    linarith [norm_nonneg w₀]
  · have hdist : dist (w k) w₀ < 1 := hN k (Nat.le_of_not_lt hk)
    have htri : ‖w k‖ ≤ ‖w₀‖ + dist (w k) w₀ := by
      simpa [dist_eq_norm] using norm_le_insert' (w k) w₀
    linarith

private lemma norm_eval_le_card_mul_pow_mul_norm {n D : ℕ} [Fintype (BoundedMonomial n D)]
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ D)
    {x : Fin n → ℂ} {R : ℝ} (hR1 : 1 ≤ R) (hx : ∀ i : Fin n, ‖x i‖ ≤ R) :
    let v : BoundedMonomial n D → ℂ := fun s ↦ p.coeff s.1
    ‖MvPolynomial.eval x p‖ ≤ (Fintype.card (BoundedMonomial n D) : ℝ) * R ^ D * ‖v‖ := by
  intro v
  have hp_eq : p = ∑ s : BoundedMonomial n D, MvPolynomial.monomial s.1 (v s) :=
    (polyOfBoundedCoeff_coeff_eq hp).symm
  have heval : MvPolynomial.eval x p =
      ∑ s : BoundedMonomial n D, v s * ∏ i ∈ s.1.support, x i ^ s.1 i := by
    conv_lhs => rw [hp_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
  rw [heval]
  calc
    ‖∑ s : BoundedMonomial n D, v s * ∏ i ∈ s.1.support, x i ^ s.1 i‖
      ≤ ∑ s : BoundedMonomial n D, ‖v s * ∏ i ∈ s.1.support, x i ^ s.1 i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s : BoundedMonomial n D, ‖v‖ * R ^ D := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [norm_mul, norm_prod]
        have hprod : (∏ i ∈ s.1.support, ‖x i ^ s.1 i‖) ≤ R ^ D := by
          calc
            (∏ i ∈ s.1.support, ‖x i ^ s.1 i‖)
              = ∏ i ∈ s.1.support, ‖x i‖ ^ s.1 i :=
                Finset.prod_congr rfl fun i _ ↦ norm_pow (x i) (s.1 i)
            _ ≤ ∏ i ∈ s.1.support, R ^ s.1 i :=
                prod_le_prod_real s.1.support (fun i _ ↦ pow_nonneg (norm_nonneg _) _)
                  fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx i) _
            _ = R ^ (∑ i ∈ s.1.support, s.1 i) := Finset.prod_pow_eq_pow_sum _ _ _
            _ = R ^ s.1.degree := by rw [Finsupp.degree_apply]
            _ ≤ R ^ D := pow_le_pow_right₀ hR1 s.2
        exact mul_le_mul (norm_le_pi_norm v s) hprod (by positivity) (norm_nonneg v)
    _ = (Fintype.card (BoundedMonomial n D) : ℝ) * R ^ D * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Normalized sequential convergence step: if `f k ∈ AVar n d` satisfies `evalOmega (f k) 0 = 0`
and converges to `F` in `OmegaSpace n d`, then `F ∈ AVar n d`. -/
private lemma mem_AVar_of_tendsto_zero {n d : ℕ} {f : ℕ → OmegaSpace n d}
    {F : OmegaSpace n d} (hf : ∀ k, f k ∈ AVar n d) (hf0 : ∀ k, evalOmega (f k) 0 = 0)
    (hlim : Filter.Tendsto f Filter.atTop (nhds F)) :
    F ∈ AVar n d := by
  classical
  have hF_XVar : F ∈ XVar n d :=
    (isClosed_XVar n d).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ AVar_subset_XVar n d (hf k))
  have hF_det : (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 :=
    mem_XVar_iff.mp hF_XVar
  have halg : AlgebraicIndependent ℂ (polyOf F) :=
    MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero
      (by rw [hF_det]; exact one_ne_zero)
  let ones : Fin n → ℂ := fun _ ↦ 1
  let w : ℕ → Fin n → ℂ := fun k ↦ evalOmega (f k) ones
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds (evalOmega F ones)) :=
    (continuous_evalOmega_left ones).continuousAt.tendsto.comp hlim
  obtain ⟨R, hR1, hwR⟩ := exists_norm_bound_of_tendsto_pi hw_lim
  choose gPoly hgPoly using fun k ↦
    (MvPolynomial.hasPolyInverse_def (polyOf (f k))).mp (mem_AVar_iff.mp (hf k)).2
  let D : ℕ := d ^ (n - 1)
  let _ : Fintype (BoundedMonomial n D) := Fintype.ofFinite (BoundedMonomial n D)
  have hg_deg : ∀ (k : ℕ) (j : Fin n), (gPoly k j).totalDegree ≤ D := fun k j ↦
    PaperLib.AlgebraicGeometry.AffineSpace.totalDegree_symm_le_pow
      (hgPoly k) (totalDegree_polyOf_le (f k)) j
  have hg_comp : ∀ (k : ℕ) (j : Fin n),
      MvPolynomial.aeval (polyOf (f k)) (gPoly k j) = MvPolynomial.X j := fun k j ↦ by
    simpa [MvPolynomial.compPoly_apply] using
      congrFun (((MvPolynomial.isPolyInverse_def _ _).mp (hgPoly k)).1) j
  have hg_eval_w : ∀ (k : ℕ) (j : Fin n), MvPolynomial.eval (w k) (gPoly k j) = 1 := fun k j ↦ by
    have hev := congrArg (MvPolynomial.eval ones) (hg_comp k j)
    rw [← MvPolynomial.compPoly_apply, MvPolynomial.eval_compPoly, ← evalOmega_def (f k) ones,
      MvPolynomial.eval_X] at hev
    exact hev
  have hg_coeff0 : ∀ (k : ℕ) (j : Fin n), (gPoly k j).coeff 0 = 0 := fun k j ↦ by
    have hev := congrArg (MvPolynomial.eval (0 : Fin n → ℂ)) (hg_comp k j)
    rw [← MvPolynomial.compPoly_apply, MvPolynomial.eval_compPoly, ← evalOmega_def (f k) 0,
      hf0 k, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_X] at hev
    exact hev
  let qVec : ℕ → Fin n → BoundedMonomial n D → ℂ := fun k j s ↦ (gPoly k j).coeff s.1
  -- Uniform positive lower bound `ε < ‖qVec k j‖` (Jelonek, lines 95–96)
  have hcard_pos : 0 < Fintype.card (BoundedMonomial n D) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, Nat.zero_le D⟩⟩
  let M : ℝ := (Fintype.card (BoundedMonomial n D) : ℝ) * R ^ D
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr hcard_pos) (pow_pos (by linarith) D)
  let ε : ℝ := (2 * M)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hq_gt : ∀ (k : ℕ) (j : Fin n), ε < ‖qVec k j‖ := fun k j ↦ by
    have h1 : 1 ≤ M * ‖qVec k j‖ := by
      have hbd := norm_eval_le_card_mul_pow_mul_norm (hg_deg k j) hR1 (hwR k)
      rw [hg_eval_w k j, norm_one] at hbd
      exact hbd
    have hq_pos : 0 < ‖qVec k j‖ :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h1) hM_pos.le
    have hmul : (2 * M) * ε < (2 * M) * ‖qVec k j‖ := by
      have h2Mε : (2 * M) * ε = 1 := mul_inv_cancel₀ (by linarith)
      have hlt : M * ‖qVec k j‖ < (2 * M) * ‖qVec k j‖ := by nlinarith
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  -- Construct left inverse `Q'_j` coordinate by coordinate via compactness (Jelonek, lines 97–104)
  have hex_left_inv : ∀ j : Fin n, ∃ Q' : MvPolynomial (Fin n) ℂ,
      MvPolynomial.aeval (polyOf F) Q' = MvPolynomial.X j := fun j ↦ by
    let a : ℕ → ℝ := fun k ↦ ‖qVec k j‖⁻¹
    have ha_pos : ∀ k, 0 < a k := fun k ↦ inv_pos.mpr (hε_pos.trans (hq_gt k j))
    have ha_lt : ∀ k, a k < ε⁻¹ := fun k ↦ inv_strictAnti₀ hε_pos (hq_gt k j)
    let qTilde : ℕ → BoundedMonomial n D → ℂ := fun k ↦ (a k : ℂ) • qVec k j
    have hqTilde_norm : ∀ k, ‖qTilde k‖ = 1 := fun k ↦ by
      have hne : ‖qVec k j‖ ≠ 0 := (hε_pos.trans (hq_gt k j)).ne'
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos k)]
      exact inv_mul_cancel₀ hne
    let zeroMon : BoundedMonomial n D := ⟨0, Nat.zero_le D⟩
    have hqTilde_zero : ∀ k, qTilde k zeroMon = 0 := fun k ↦ by
      simp [qTilde, zeroMon, qVec, hg_coeff0 k j]
    let K : Set ((BoundedMonomial n D → ℂ) × ℝ) :=
      Metric.sphere (0 : BoundedMonomial n D → ℂ) 1 ×ˢ Set.Icc (0 : ℝ) ε⁻¹
    have hK : IsCompact K := (isCompact_sphere 0 1).prod isCompact_Icc
    have hmemK : ∀ k, (qTilde k, a k) ∈ K := fun k ↦
      ⟨mem_sphere_zero_iff_norm.mpr (hqTilde_norm k), (ha_pos k).le, (ha_lt k).le⟩
    obtain ⟨⟨qLim, aLim⟩, ⟨hqLim_sph, _⟩, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmemK
    have hqLim_norm : ‖qLim‖ = 1 := mem_sphere_zero_iff_norm.mp hqLim_sph
    have hq_tendsto : Filter.Tendsto (qTilde ∘ φ) Filter.atTop (nhds qLim) :=
      (continuous_fst.tendsto (qLim, aLim)).comp hφ_lim
    have ha_tendsto : Filter.Tendsto (a ∘ φ) Filter.atTop (nhds aLim) :=
      (continuous_snd.tendsto (qLim, aLim)).comp hφ_lim
    have hqLim_zero : qLim zeroMon = 0 := by
      have h0 : Filter.Tendsto (fun k ↦ qTilde (φ k) zeroMon) Filter.atTop (nhds (qLim zeroMon)) :=
        ((continuous_apply zeroMon).tendsto qLim).comp hq_tendsto
      have hconst : (fun k ↦ qTilde (φ k) zeroMon) = fun _ ↦ 0 :=
        funext fun k ↦ hqTilde_zero (φ k)
      rw [hconst] at h0
      exact tendsto_nhds_unique h0 tendsto_const_nhds
    let QtildePoly : ℕ → MvPolynomial (Fin n) ℂ :=
      fun k ↦ MvPolynomial.C (a k : ℂ) * gPoly k j
    have hQt_deg : ∀ k, (QtildePoly k).totalDegree ≤ D := fun k ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hg_deg k j)
    let Q_lim : MvPolynomial (Fin n) ℂ := polyOfBoundedCoeff qLim
    have hQlim_deg : Q_lim.totalDegree ≤ D := totalDegree_polyOfBoundedCoeff_le qLim
    have hQlim_coeff0 : Q_lim.coeff 0 = 0 := by
      simpa [Q_lim, zeroMon] using
        (coeff_polyOfBoundedCoeff_of_le qLim zeroMon).trans hqLim_zero
    have hQlim_nonconst : ∀ c : ℂ, Q_lim ≠ MvPolynomial.C c := fun c hc ↦ by
      have hc0 : c = 0 := by
        have hc_eq := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff 0) hc
        simpa [hQlim_coeff0] using hc_eq.symm
      have h0 : Q_lim = 0 := by simpa [hc0] using hc
      have hq0 : qLim = 0 := funext fun s ↦ by
        calc
          qLim s = Q_lim.coeff s.1 := (coeff_polyOfBoundedCoeff_of_le qLim s).symm
          _ = (0 : MvPolynomial (Fin n) ℂ).coeff s.1 := by rw [h0]
          _ = 0 := by simp
      rw [hq0, norm_zero] at hqLim_norm
      exact zero_ne_one hqLim_norm
    have hQlim_ne : Q_lim ≠ 0 := by simpa using hQlim_nonconst 0
    have hQt_coeff_lim : ∀ m : Fin n →₀ ℕ,
        Filter.Tendsto (fun k ↦ (QtildePoly (φ k)).coeff m) Filter.atTop
          (nhds (Q_lim.coeff m)) := fun m ↦ by
      by_cases hm : m.degree ≤ D
      · let s : BoundedMonomial n D := ⟨m, hm⟩
        have heq : (fun k ↦ (QtildePoly (φ k)).coeff m) = fun k ↦ qTilde (φ k) s :=
          funext fun k ↦ MvPolynomial.coeff_C_mul _ _ _
        rw [heq, show Q_lim.coeff m = qLim s from coeff_polyOfBoundedCoeff_of_le qLim s]
        exact ((continuous_apply s).tendsto qLim).comp hq_tendsto
      · have hgt : D < m.degree := Nat.lt_of_not_ge hm
        have heq : (fun k ↦ (QtildePoly (φ k)).coeff m) = fun _ ↦ 0 :=
          funext fun k ↦
            MvPolynomial.coeff_eq_zero_of_totalDegree_lt ((hQt_deg (φ k)).trans_lt hgt)
        rw [heq, coeff_polyOfBoundedCoeff_of_gt qLim hgt]
        exact tendsto_const_nhds
    have hQlim_aeval :
        MvPolynomial.aeval (polyOf F) Q_lim =
          MvPolynomial.C (aLim : ℂ) * MvPolynomial.X j := by
      ext m
      have hfφ : Filter.Tendsto (fun k ↦ f (φ k)) Filter.atTop (nhds F) :=
        hlim.comp hφ_mono.tendsto_atTop
      have hlhs := tendsto_coeff_aeval_polyOf (fun k ↦ hQt_deg (φ k)) hQlim_deg hQt_coeff_lim
        hfφ m
      have hstep : (fun k ↦ (MvPolynomial.aeval (polyOf (f (φ k))) (QtildePoly (φ k))).coeff m) =
          fun k ↦ (a (φ k) : ℂ) * (MvPolynomial.X j : MvPolynomial (Fin n) ℂ).coeff m := by
        funext k
        have haev : MvPolynomial.aeval (polyOf (f (φ k))) (QtildePoly (φ k)) =
            MvPolynomial.C (a (φ k) : ℂ) * MvPolynomial.X j := by
          dsimp only [QtildePoly]
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hg_comp (φ k) j]
        rw [haev, MvPolynomial.coeff_C_mul]
      rw [hstep] at hlhs
      have hrhs : Filter.Tendsto
          (fun k ↦ (a (φ k) : ℂ) * (MvPolynomial.X j : MvPolynomial (Fin n) ℂ).coeff m)
          Filter.atTop
          (nhds ((aLim : ℂ) * (MvPolynomial.X j : MvPolynomial (Fin n) ℂ).coeff m)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp ha_tendsto).mul tendsto_const_nhds
      rw [MvPolynomial.coeff_C_mul]
      exact tendsto_nhds_unique hlhs hrhs
    have haLim_ne : (aLim : ℂ) ≠ 0 := by
      intro ha0
      rw [ha0, map_zero, zero_mul] at hQlim_aeval
      exact hQlim_ne (algebraicIndependent_iff.mp halg Q_lim hQlim_aeval)
    refine ⟨MvPolynomial.C (aLim : ℂ)⁻¹ * Q_lim, ?_⟩
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hQlim_aeval, ← mul_assoc,
      ← MvPolynomial.C_mul, inv_mul_cancel₀ haLim_ne, map_one, one_mul]
  choose Q' hQ' using hex_left_inv
  have hF_inv : MvPolynomial.HasPolyInverse (polyOf F) :=
    (MvPolynomial.hasPolyInverse_iff_exists_compPoly_eq_X (polyOf F)).mpr
      ⟨Q', funext fun j ↦ hQ' j⟩
  exact mem_AVar_iff.mpr ⟨hF_det, hF_inv⟩

/-- `AVar n d` is closed in the Euclidean product topology on `OmegaSpace n d`. -/
theorem isClosed_AVar (n d : ℕ) : IsClosed (AVar n d) := by
  refine IsSeqClosed.isClosed fun f F hf hlim ↦ ?_
  let f₀ : ℕ → OmegaSpace n d := fun k ↦ f k - constOmega d (evalOmega (f k) 0)
  let F₀ : OmegaSpace n d := F - constOmega d (evalOmega F 0)
  have hf₀ : ∀ k, f₀ k ∈ AVar n d := fun k ↦
    (sub_constOmega_mem_AVar_iff (f k) (evalOmega (f k) 0)).mpr (hf k)
  have hf₀_zero : ∀ k, evalOmega (f₀ k) 0 = 0 := fun k ↦ by
    rw [evalOmega_sub_constOmega, sub_self]
  have hcont_shift : Continuous (fun G : OmegaSpace n d ↦ constOmega d (evalOmega G 0)) :=
    (continuous_constOmega d).comp (continuous_evalOmega_left 0)
  have hf₀_lim : Filter.Tendsto f₀ Filter.atTop (nhds F₀) :=
    hlim.sub (hcont_shift.continuousAt.tendsto.comp hlim)
  have hF₀_mem : F₀ ∈ AVar n d := mem_AVar_of_tendsto_zero hf₀ hf₀_zero hf₀_lim
  have hF_eq : F = F₀ + constOmega d (evalOmega F 0) := (sub_add_cancel F _).symm
  rw [hF_eq]
  exact (add_constOmega_mem_AVar_iff F₀ (evalOmega F 0)).mpr hF₀_mem

/-! ### 3. Jelonek's Main Lemma: Zariski closedness of `A(n, d)` -/

/-- **Jelonek's Main Lemma** (`arXiv:2607.20597v2`, Section 2, Lemma 2.1): the set `AVar n d`
(`A(n, d)`) of polynomial automorphisms `F : ℂⁿ → ℂⁿ` of total degree at most `d` with formal
Jacobian determinant `1` is closed in the classical affine Zariski topology on `OmegaSpace n d`. -/
theorem isClosed_affineZariski_AVar (n d : ℕ) :
    @IsClosed (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (AVar n d) :=
  AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed
    (isConstructible_affineZariski_AVar n d) (isClosed_AVar n d)

end Papers.arxiv_2607_20597
