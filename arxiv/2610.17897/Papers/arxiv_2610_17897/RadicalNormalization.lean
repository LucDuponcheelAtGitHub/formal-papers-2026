module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17897.PolarRank

/-!
# Radical Basis Normalization and Bent Restriction of $Q \in B_7$

This module formalizes the opening of Subsection 3.3 of arXiv:2610.17897v2 (lines 298–317) under
standard Lean axioms:

1. **Radical basis normalization in $\mathbb{F}_2^7$**:
   `e7Vec`, `IsRadicalNormalized118Pair`, and
   `exists_isRadicalNormalized118Pair_of_isNormalized118Pair`.
2. **Decomposition $Q(a, j) = p(a) + \lambda j$ and bentness of $p \in B_6$**:
   `quadRestriction`, `quadRadVal`, `quadRestriction_zero`, `quad_snoc_eq_quadRestriction_add`,
   `walshTransform_quad_snoc_eq`, `isZModBent_quadRestriction`,
   `polarRadical_quadRestriction_eq`, `bentSignEps`,
   `walshTransform_quadRestriction_eq_eight_mul_bentSignEps`, `abs_bentSignEps`, `bentSignEps_sq`,
   `fourierHadamard_bentSignEps`, `walshTransform_quad_snoc_quadRadVal`, and
   `sum_fin7_snoc_quadRadVal`.

## Main declarations

* `Papers.arxiv_2610_17897.e7Vec`, `Papers.arxiv_2610_17897.e7Vec_def`,
  `Papers.arxiv_2610_17897.IsRadicalNormalized118Pair`,
  `Papers.arxiv_2610_17897.isRadicalNormalized118Pair_def`,
  `Papers.arxiv_2610_17897.isRadicalNormalized118Pair_iff`,
  `Papers.arxiv_2610_17897.exists_isRadicalNormalized118Pair_of_isNormalized118Pair`.
* `Papers.arxiv_2610_17897.quadRestriction`,
  `Papers.arxiv_2610_17897.quadRestriction_def`,
  `Papers.arxiv_2610_17897.quadRadVal`,
  `Papers.arxiv_2610_17897.quadRadVal_def`,
  `Papers.arxiv_2610_17897.quadRestriction_zero`,
  `Papers.arxiv_2610_17897.quad_snoc_eq_quadRestriction_add`,
  `Papers.arxiv_2610_17897.walshTransform_quad_snoc_eq`,
  `Papers.arxiv_2610_17897.isZModBent_quadRestriction`,
  `Papers.arxiv_2610_17897.polarRadical_quadRestriction_eq`.
* `Papers.arxiv_2610_17897.bentSignEps`, `Papers.arxiv_2610_17897.bentSignEps_def`,
  `Papers.arxiv_2610_17897.walshTransform_quadRestriction_eq_eight_mul_bentSignEps`,
  `Papers.arxiv_2610_17897.abs_bentSignEps`,
  `Papers.arxiv_2610_17897.bentSignEps_sq`,
  `Papers.arxiv_2610_17897.fourierHadamard_bentSignEps`,
  `Papers.arxiv_2610_17897.walshTransform_quad_snoc_quadRadVal`,
  `Papers.arxiv_2610_17897.sum_fin7_snoc_quadRadVal`.

## Source correspondence

* Section 3.3 opening (lines 298–317) of `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Radical basis normalization in $\mathbb{F}_2^7$ -/

/-- The seventh standard basis vector $e_7 = (0, 0, 0, 0, 0, 0, 1) \in \mathbb{F}_2^7$. -/
def e7Vec : Fin 7 → ZMod 2 :=
  Pi.single (Fin.last 6) 1

/-- Definitional formula for `e7Vec`. -/
theorem e7Vec_def : e7Vec = Pi.single (Fin.last 6) 1 := by rfl

private lemma snoc_eq_snoc_zero_add_smul_e7Vec (a : Fin 6 → ZMod 2) (j : ZMod 2) :
    Fin.snoc a j = Fin.snoc a 0 + j • e7Vec := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · change j = 0 + j * e7Vec (Fin.last 6)
    rw [e7Vec_def, Pi.single_eq_same]
    ring
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e7Vec_def,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last k) 1, mul_zero, add_zero,
      Fin.snoc_castSucc (α := fun _ : Fin 7 ↦ ZMod 2),
      Fin.snoc_castSucc (α := fun _ : Fin 7 ↦ ZMod 2)]

/-- A normalized pair $(g, Q) \in B_8 \times B_7$ for which, in addition to
`IsNormalized118Pair g Q`, the 1-dimensional radical $\mathrm{rad}(B_Q)$ has been normalized so
that $e_7 = (0, 1) \in \mathrm{rad}(B_Q)$ (Section 3.3, lines 300–301). -/
def IsRadicalNormalized118Pair (g : BoolFun 8) (Q : BoolFun 7) : Prop :=
  IsNormalized118Pair g Q ∧ e7Vec ∈ polarRadical Q

/-- Definitional formula for `IsRadicalNormalized118Pair`. -/
theorem isRadicalNormalized118Pair_def (g : BoolFun 8) (Q : BoolFun 7) :
    IsRadicalNormalized118Pair g Q = (IsNormalized118Pair g Q ∧ e7Vec ∈ polarRadical Q) := by
  rfl

/-- Unfolding equivalence for `IsRadicalNormalized118Pair`. -/
@[simp, grind =] theorem isRadicalNormalized118Pair_iff (g : BoolFun 8) (Q : BoolFun 7) :
    IsRadicalNormalized118Pair g Q ↔ IsNormalized118Pair g Q ∧ e7Vec ∈ polarRadical Q := by
  rfl

private lemma init_snoc7 (a : Fin 7 → ZMod 2) (c : ZMod 2) :
    Fin.init (Fin.snoc (α := fun _ : Fin 8 ↦ ZMod 2) a c) = a := by
  ext j
  exact Fin.snoc_castSucc (α := fun _ : Fin 8 ↦ ZMod 2) c a j

private lemma snoc_last7 (a : Fin 7 → ZMod 2) (c : ZMod 2) :
    (Fin.snoc (α := fun _ : Fin 8 ↦ ZMod 2) a c) (Fin.last 7) = c := rfl

private def liftLinearEquiv8 (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2)) :
    (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun x := Fin.snoc (L (Fin.init x)) (x (Fin.last 7))
  map_add' x y := by
    have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := by ext i; rfl
    rw [hinit, map_add]
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rfl
    · simp
  map_smul' c x := by
    have hinit : Fin.init (c • x) = c • Fin.init x := by ext i; rfl
    rw [hinit, map_smul]
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rfl
    · simp
  invFun x := Fin.snoc (L.symm (Fin.init x)) (x (Fin.last 7))
  left_inv x := by
    dsimp only
    rw [init_snoc7, snoc_last7, LinearEquiv.symm_apply_apply, Fin.snoc_init_self]
  right_inv x := by
    dsimp only
    rw [init_snoc7, snoc_last7, LinearEquiv.apply_symm_apply, Fin.snoc_init_self]

private lemma liftLinearEquiv8_snoc (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2))
    (a : Fin 7 → ZMod 2) (c : ZMod 2) :
    liftLinearEquiv8 L (Fin.snoc a c) = Fin.snoc (L a) c := by
  dsimp only [liftLinearEquiv8]
  change Fin.snoc (L (Fin.init (Fin.snoc (α := fun _ : Fin 8 ↦ ZMod 2) a c)))
    ((Fin.snoc (α := fun _ : Fin 8 ↦ ZMod 2) a c) (Fin.last 7)) =
    Fin.snoc (α := fun _ : Fin 8 ↦ ZMod 2) (L a) c
  rw [init_snoc7, snoc_last7]

private lemma liftLinearEquiv8_symm (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2)) :
    (liftLinearEquiv8 L).symm = liftLinearEquiv8 L.symm := rfl

private lemma liftLinearEquiv8_e8Vec (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2)) :
    liftLinearEquiv8 L e8Vec = e8Vec := by
  have he8 : e8Vec = Fin.snoc (α := fun _ ↦ ZMod 2) 0 1 := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · change e8Vec (Fin.last 7) = 1
      rw [e8Vec_def, Pi.single_eq_same]
    · change e8Vec (Fin.castSucc k) =
        Fin.snoc (α := fun _ ↦ ZMod 2) 0 1 (Fin.castSucc k)
      rw [e8Vec_def, Pi.single_eq_of_ne (Fin.castSucc_ne_last k) 1, Fin.snoc_castSucc]; rfl
  rw [he8, liftLinearEquiv8_snoc, map_zero]

private lemma liftLinearEquiv8_adj
    (A A_dual : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2))
    (h_adj : ∀ ω x : Fin 7 → ZMod 2, dotProduct ω (A x) = dotProduct (A_dual ω) x)
    (ω x : Fin 8 → ZMod 2) :
    dotProduct ω (liftLinearEquiv8 A_dual x) = dotProduct (liftLinearEquiv8 A ω) x := by
  conv_lhs => rw [← Fin.snoc_init_self ω, ← Fin.snoc_init_self x]
  conv_rhs => rw [← Fin.snoc_init_self ω, ← Fin.snoc_init_self x]
  rw [liftLinearEquiv8_snoc, liftLinearEquiv8_snoc, dotProduct_snoc, dotProduct_snoc]
  congr 1
  rw [dotProduct_comm (Fin.init ω), ← h_adj (Fin.init x) (Fin.init ω),
    dotProduct_comm (Fin.init x)]

/-- Every pair $(g, Q)$ satisfying `IsNormalized118Pair g Q` can be transformed by a dual pair of
linear automorphisms on the first $7$ coordinates into a pair $(g', Q')$ satisfying
`IsRadicalNormalized118Pair g' Q'` with the same Hamming weight $\mathrm{wt}(Q') = \mathrm{wt}(Q)$
and the same Walsh spectrum counts $h_i(g') = h_i(g)$. -/
theorem exists_isRadicalNormalized118Pair_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    ∃ (g' : BoolFun 8) (Q' : BoolFun 7),
      IsRadicalNormalized118Pair g' Q' ∧
      hammingNorm Q' = hammingNorm Q ∧
      ∀ i : ℕ, walshCount g' i = walshCount g i := by
  have h' := (isNormalized118Pair_iff g Q).mp h
  have hr6 : polarRank Q = 6 := polarRank_eq_six_of_isNormalized118Pair h
  have hcard : (polarRadical Q).card = 2 := by
    rw [card_polarRadical_eq_two_pow h'.2.2.2.1 h'.2.2.2.2.1, hr6]
    rfl
  have hpos : 0 < ((polarRadical Q).erase 0).card := by
    rw [Finset.card_erase_of_mem (zero_mem_polarRadical h'.2.2.2.2.1), hcard]
    omega
  obtain ⟨r₀, hr₀_mem⟩ := Finset.card_pos.mp hpos
  have hr₀_ne : r₀ ≠ 0 := (Finset.mem_erase.mp hr₀_mem).1
  have hr₀_rad : r₀ ∈ polarRadical Q := (Finset.mem_erase.mp hr₀_mem).2
  obtain ⟨A, A_dual, hA_e7, h_adj⟩ := exists_dual_linearEquiv_single_last (m := 6) hr₀_ne
  rw [← e7Vec_def] at hA_e7
  have h_adj_symm : ∀ u v : Fin 7 → ZMod 2,
      dotProduct u (A.symm v) = dotProduct (A_dual.symm u) v := fun u v ↦ by
    have hadj := h_adj (A_dual.symm u) (A.symm v)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hadj
    exact hadj.symm
  let M : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) := liftLinearEquiv8 A_dual.symm
  let M_dual : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) := (liftLinearEquiv8 A).symm
  have hM_adj : ∀ ω x : Fin 8 → ZMod 2, dotProduct ω (M x) = dotProduct (M_dual ω) x :=
    fun ω x ↦ by
      change dotProduct ω (liftLinearEquiv8 A_dual.symm x) =
        dotProduct (liftLinearEquiv8 A.symm ω) x
      exact liftLinearEquiv8_adj A.symm A_dual.symm h_adj_symm ω x
  let g' : BoolFun 8 := g ∘ M
  let Q' : BoolFun 7 := Q ∘ A
  have hwtQ : hammingNorm Q' = hammingNorm Q := hammingNorm_comp_equiv Q A.toEquiv
  have hg'_bal : BooleanFunction.IsZModBalanced g' :=
    (isZModBalanced_comp_equiv g M.toEquiv).mpr h'.1
  have hwalsh : ∀ ω : Fin 8 → ZMod 2,
      walshTransform g' ω = walshTransform g (liftLinearEquiv8 A ω) := fun ω ↦ by
    rw [show g' = g ∘ M from rfl, walshTransform_comp_dual_linearEquiv g M M_dual hM_adj ω]
    dsimp only [M_dual]
    rw [LinearEquiv.symm_symm]
  have hcount : ∀ i : ℕ, walshCount g' i = walshCount g i := fun i ↦ by
    rw [walshCount_def, walshCount_def, Finset.card_filter, Finset.card_filter]
    simp_rw [hwalsh]
    exact Equiv.sum_comp (liftLinearEquiv8 A).toEquiv
      (fun u ↦ if |walshTransform g u| = 4 * (i : ℤ) then 1 else 0)
  have hg'_nl : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g' = 118 :=
    (reedMullerNonlinearity_comp_linearEquiv 1 g M).trans h'.2.1
  have hg'_supp : suppSum g' = e8Vec := by
    rw [show g' = g ∘ M from rfl, suppSum_comp_linearEquiv g M, h'.2.2.1]
    dsimp only [M]
    rw [liftLinearEquiv8_symm, LinearEquiv.symm_symm]
    exact liftLinearEquiv8_e8Vec A_dual
  have hQ'_quad : IsQuadraticBoolFun Q' := by
    rw [isQuadraticBoolFun_iff, show Q' = Q ∘ A from rfl,
      BooleanFunction.algebraicDegree_comp_linearEquiv Q A]
    exact (isQuadraticBoolFun_iff Q).mp h'.2.2.2.1
  have hQ'_zero : Q' 0 = 0 := by
    change Q (A 0) = 0
    rw [map_zero, h'.2.2.2.2.1]
  have hcong : ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
      walshTransform g' (Fin.snoc a c) ≡
        4 * (c.val : ℤ) + 8 * ((Q' a).val : ℤ) [ZMOD 16] := fun a c ↦ by
    rw [hwalsh, liftLinearEquiv8_snoc]
    exact h'.2.2.2.2.2 (A a) c
  have hrad : e7Vec ∈ polarRadical Q' := by
    rw [mem_polarRadical_iff]
    intro x
    rw [polarForm_def]
    change Q (A (x + e7Vec)) + Q (A x) + Q (A e7Vec) = 0
    rw [map_add, hA_e7]
    have hmem := mem_polarRadical_iff.mp hr₀_rad (A x)
    rwa [polarForm_def] at hmem
  refine ⟨g', Q', (isRadicalNormalized118Pair_iff g' Q').mpr ⟨?_, hrad⟩, hwtQ, hcount⟩
  exact (isNormalized118Pair_iff g' Q').mpr
    ⟨hg'_bal, hg'_nl, hg'_supp, hQ'_quad, hQ'_zero, hcong⟩

/-! ### 2. Decomposition $Q(a, j) = p(a) + \lambda j$ and bentness of $p \in B_6$ -/

/-- The $6$-variable restriction $p(a) = Q(a, 0)$ of $Q \in B_7$ to the hyperplane
$V_0 = \mathbb{F}_2^6 \times \{0\}$ (Section 3.3, line 302). -/
def quadRestriction (Q : BoolFun 7) : BoolFun 6 :=
  fun a ↦ Q (Fin.snoc a 0)

/-- Definitional formula for `quadRestriction`. -/
theorem quadRestriction_def (Q : BoolFun 7) (a : Fin 6 → ZMod 2) :
    quadRestriction Q a = Q (Fin.snoc a 0) := by rfl

/-- The value $\lambda = Q(0, 1) = Q(e_7) \in \mathbb{F}_2$ of $Q \in B_7$ on the radical generator
$e_7$ (Section 3.3, line 302). -/
def quadRadVal (Q : BoolFun 7) : ZMod 2 :=
  Q e7Vec

/-- Definitional formula for `quadRadVal`. -/
theorem quadRadVal_def (Q : BoolFun 7) : quadRadVal Q = Q e7Vec := by rfl

/-- If $Q(0) = 0$, then $p(0) = 0$. -/
theorem quadRestriction_zero {Q : BoolFun 7} (hQ0 : Q 0 = 0) :
    quadRestriction Q 0 = 0 := by
  rw [quadRestriction_def]
  have h0 : Fin.snoc (0 : Fin 6 → ZMod 2) (0 : ZMod 2) = (0 : Fin 7 → ZMod 2) := by
    ext i
    refine Fin.lastCases rfl (fun k ↦ Fin.snoc_castSucc (α := fun _ : Fin 7 ↦ ZMod 2) 0 0 k) i
  rw [h0, hQ0]

/-- When $e_7 \in \mathrm{polarRadical}(Q)$, $Q(a, j) = p(a) + \lambda j$ for all
$a \in \mathbb{F}_2^6$ and $j \in \mathbb{F}_2$ (Section 3.3, lines 303–306). -/
theorem quad_snoc_eq_quadRestriction_add {Q : BoolFun 7}
    (hrad : e7Vec ∈ polarRadical Q) (a : Fin 6 → ZMod 2) (j : ZMod 2) :
    Q (Fin.snoc a j) = quadRestriction Q a + quadRadVal Q * j := by
  rw [snoc_eq_snoc_zero_add_smul_e7Vec a j]
  rcases zmod2_eq_zero_or_one j with rfl | rfl
  · rw [zero_smul, add_zero, quadRestriction_def, mul_zero, add_zero]
  · rw [one_smul, apply_add_of_mem_polarRadical hrad, quadRestriction_def, quadRadVal_def, mul_one]

/-- When $e_7 \in \mathrm{polarRadical}(Q)$, the Walsh transform of $Q$ satisfies
$W_Q(y, t) = W_p(y)\,(1 + (-1)^{\lambda + t})$ for all $y \in \mathbb{F}_2^6$ and
$t \in \mathbb{F}_2$ (Section 3.3, lines 315–317). -/
theorem walshTransform_quad_snoc_eq {Q : BoolFun 7}
    (hrad : e7Vec ∈ polarRadical Q) (y : Fin 6 → ZMod 2) (t : ZMod 2) :
    walshTransform Q (Fin.snoc y t) =
      walshTransform (quadRestriction Q) y * (1 + zmod2SignInt (quadRadVal Q + t)) := by
  rw [walshTransform_def, sum_fin_succ_snoc (n := 6), walshTransform_def, mul_add, mul_one,
    Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_) (Finset.sum_congr rfl fun a _ ↦ ?_)
  · rw [quadRestriction_def, dotProduct_snoc, mul_zero, add_zero]
  · rw [quad_snoc_eq_quadRestriction_add hrad, dotProduct_snoc, mul_one, mul_one]
    have hre : quadRestriction Q a + quadRadVal Q + (dotProduct y a + t) =
        (quadRestriction Q a + dotProduct y a) + (quadRadVal Q + t) := by ring
    rw [hre, zmod2SignInt_add]

/-- Under `IsRadicalNormalized118Pair g Q`, the $6$-variable restriction
$p = \mathrm{quadRestriction}(Q) \in B_6$ is a bent function (Section 3.3, line 313). -/
theorem isZModBent_quadRestriction {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    BooleanFunction.IsZModBent (quadRestriction Q) := by
  have ⟨hnorm, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have h' := (isNormalized118Pair_iff g Q).mp hnorm
  refine (isZModBent_two_mul_iff_abs_walshTransform_eq (k := 3) (quadRestriction Q)).mpr ?_
  have hr6 : polarRank Q = 2 * 3 := polarRank_eq_six_of_isNormalized118Pair hnorm
  have hcard64 :
      (Finset.univ.filter (fun ω : Fin 7 → ZMod 2 ↦ walshTransform Q ω ≠ 0)).card = 64 := by
    rw [card_walshTransform_ne_zero_of_isQuadraticBoolFun h'.2.2.2.1 h'.2.2.2.2.1, hr6]
    rfl
  have hzero_other : ∀ y : Fin 6 → ZMod 2,
      walshTransform Q (Fin.snoc y (1 + quadRadVal Q)) = 0 := fun y ↦ by
    rw [walshTransform_quad_snoc_eq hrad]
    have h1 : quadRadVal Q + (1 + quadRadVal Q) = 1 := by
      calc
        quadRadVal Q + (1 + quadRadVal Q) = 1 + (quadRadVal Q + quadRadVal Q) := by ring
        _ = 1 := by rw [zmod2_add_self, add_zero]
    rw [h1, zmod2SignInt_one]
    ring
  let emb : (Fin 6 → ZMod 2) ↪ (Fin 7 → ZMod 2) :=
    { toFun := fun y ↦ Fin.snoc y (quadRadVal Q)
      inj' := fun y₁ y₂ hy ↦ by
        ext i
        have hi := congr_fun hy (Fin.castSucc i)
        simpa using hi }
  have hsub :
      Finset.univ.filter (fun ω : Fin 7 → ZMod 2 ↦ walshTransform Q ω ≠ 0) ⊆
        Finset.univ.map emb := by
    intro ω hω
    have hne : walshTransform Q ω ≠ 0 := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_map]
    refine ⟨Fin.init ω, Finset.mem_univ _, ?_⟩
    change Fin.snoc (Fin.init ω) (quadRadVal Q) = ω
    conv_rhs => rw [← Fin.snoc_init_self ω]
    congr 1
    by_contra hlast
    have h1 : ω (Fin.last 6) = 1 + quadRadVal Q := by
      rcases zmod2_eq_zero_or_one (ω (Fin.last 6)) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (quadRadVal Q) with hl | hl
      · exact False.elim (hlast (hl.trans hc.symm))
      · rw [hc, hl]; rfl
      · rw [hc, hl]; rfl
      · exact False.elim (hlast (hl.trans hc.symm))
    have h0 := hzero_other (Fin.init ω)
    rw [← h1, Fin.snoc_init_self] at h0
    exact hne h0
  have hcard_map : (Finset.univ.map emb).card = 64 := by
    rw [Finset.card_map, Finset.card_univ]
    decide
  have heq_set :
      Finset.univ.filter (fun ω : Fin 7 → ZMod 2 ↦ walshTransform Q ω ≠ 0) =
        Finset.univ.map emb :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_map, hcard64])
  intro y
  have hmem : Fin.snoc y (quadRadVal Q) ∈
      Finset.univ.filter (fun ω : Fin 7 → ZMod 2 ↦ walshTransform Q ω ≠ 0) := by
    rw [heq_set, Finset.mem_map]
    exact ⟨y, Finset.mem_univ y, rfl⟩
  have hne : walshTransform Q (Fin.snoc y (quadRadVal Q)) ≠ 0 :=
    (Finset.mem_filter.mp hmem).2
  have habs16 := abs_walshTransform_of_isQuadraticBoolFun h'.2.2.2.1 h'.2.2.2.2.1 hr6 hne
  rw [walshTransform_quad_snoc_eq hrad, zmod2_add_self, zmod2SignInt_zero] at habs16
  norm_num at habs16 ⊢
  omega

/-- Under `IsRadicalNormalized118Pair g Q`, the polar form of $p = \mathrm{quadRestriction}(Q)$ is
nondegenerate: $\mathrm{polarRadical}(p) = \{0\}$ (Section 3.3, lines 308–310). -/
theorem polarRadical_quadRestriction_eq {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    polarRadical (quadRestriction Q) = {0} := by
  have ⟨hnorm, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have h' := (isNormalized118Pair_iff g Q).mp hnorm
  have hr6 : polarRank Q = 6 := polarRank_eq_six_of_isNormalized118Pair hnorm
  have hcard2 : (polarRadical Q).card = 2 := by
    rw [card_polarRadical_eq_two_pow h'.2.2.2.1 h'.2.2.2.2.1, hr6]; rfl
  have he7_ne : (0 : Fin 7 → ZMod 2) ≠ e7Vec := by
    intro heq
    have := congr_fun heq (Fin.last 6)
    rw [e7Vec_def, Pi.single_eq_same] at this
    revert this; decide
  have hsub2 : ({0, e7Vec} : Finset (Fin 7 → ZMod 2)) ⊆ polarRadical Q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_polarRadical h'.2.2.2.2.1
    · exact hrad
  have hradQ_eq : polarRadical Q = {0, e7Vec} :=
    (Finset.eq_of_subset_of_card_le hsub2
      (by rw [hcard2, Finset.card_pair he7_ne])).symm
  ext a
  simp only [Finset.mem_singleton]
  refine ⟨fun ha ↦ ?_, fun ha ↦ by
    rw [ha]; exact zero_mem_polarRadical (quadRestriction_zero h'.2.2.2.2.1)⟩
  have hsnoc_mem : Fin.snoc (α := fun _ ↦ ZMod 2) a 0 ∈ polarRadical Q := by
    rw [mem_polarRadical_iff]
    intro x
    conv_lhs => rw [← Fin.snoc_init_self x]
    have hadd :
        Fin.snoc (Fin.init x) (x (Fin.last 6)) + Fin.snoc (α := fun _ ↦ ZMod 2) a 0 =
          Fin.snoc (Fin.init x + a) (x (Fin.last 6)) := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ by simp) i
      change x (Fin.last 6) + 0 = x (Fin.last 6)
      ring
    rw [polarForm_def, hadd, quad_snoc_eq_quadRestriction_add hrad,
      quad_snoc_eq_quadRestriction_add hrad, quad_snoc_eq_quadRestriction_add hrad, mul_zero,
      add_zero]
    have hpa := mem_polarRadical_iff.mp ha (Fin.init x)
    rw [polarForm_def] at hpa
    calc
      quadRestriction Q (Fin.init x + a) + quadRadVal Q * x (Fin.last 6) +
          (quadRestriction Q (Fin.init x) + quadRadVal Q * x (Fin.last 6)) +
          quadRestriction Q a
        = (quadRestriction Q (Fin.init x + a) + quadRestriction Q (Fin.init x) +
            quadRestriction Q a) +
            (quadRadVal Q * x (Fin.last 6) + quadRadVal Q * x (Fin.last 6)) := by ring
      _ = 0 := by rw [hpa, zmod2_add_self, add_zero]
  rw [hradQ_eq, Finset.mem_insert, Finset.mem_singleton] at hsnoc_mem
  rcases hsnoc_mem with h0 | he7
  · ext k
    have hk := congr_fun h0 (Fin.castSucc k)
    simpa using hk
  · exfalso
    have hlast := congr_fun he7 (Fin.last 6)
    change (0 : ZMod 2) = e7Vec (Fin.last 6) at hlast
    rw [e7Vec_def, Pi.single_eq_same] at hlast
    revert hlast; decide

/-- The sign vector $\epsilon(y) = W_p(y) / 8 \in \{-1, 1\}$ associated with the bent restriction
$p = \mathrm{quadRestriction}(Q) \in B_6$ (Section 3.3, line 313). -/
def bentSignEps (Q : BoolFun 7) (y : Fin 6 → ZMod 2) : ℤ :=
  walshTransform (quadRestriction Q) y / 8

/-- Definitional formula for `bentSignEps`. -/
theorem bentSignEps_def (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    bentSignEps Q y = walshTransform (quadRestriction Q) y / 8 := by rfl

/-- Under `IsRadicalNormalized118Pair g Q`, $W_p(y) = 8 \epsilon(y)$ for all
$y \in \mathbb{F}_2^6$. -/
theorem walshTransform_quadRestriction_eq_eight_mul_bentSignEps {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    walshTransform (quadRestriction Q) y = 8 * bentSignEps Q y := by
  have hb := (isZModBent_two_mul_iff_abs_walshTransform_eq (k := 3) (quadRestriction Q)).mp
    (isZModBent_quadRestriction h)
  have hy := hb y
  norm_num at hy
  rw [bentSignEps_def]
  rcases eq_or_eq_neg_of_abs_eq hy with h8 | h8 <;> omega

/-- Under `IsRadicalNormalized118Pair g Q`, $|\epsilon(y)| = 1$ for all $y \in \mathbb{F}_2^6$. -/
theorem abs_bentSignEps {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    |bentSignEps Q y| = 1 := by
  have hb := (isZModBent_two_mul_iff_abs_walshTransform_eq (k := 3) (quadRestriction Q)).mp
    (isZModBent_quadRestriction h)
  have hy := hb y
  rw [walshTransform_quadRestriction_eq_eight_mul_bentSignEps h y, abs_mul,
    show |(8 : ℤ)| = 8 from rfl] at hy
  norm_num at hy
  omega

/-- Under `IsRadicalNormalized118Pair g Q`, $\epsilon(y)^2 = 1$ for all $y \in \mathbb{F}_2^6$. -/
theorem bentSignEps_sq {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    bentSignEps Q y ^ 2 = 1 := by
  rw [← sq_abs, abs_bentSignEps h y, one_pow]

/-- Under `IsRadicalNormalized118Pair g Q`, $(H_6 \epsilon)(a) = 8 (-1)^{p(a)}$ for all
$a \in \mathbb{F}_2^6$ (Section 3.3, line 313). -/
theorem fourierHadamard_bentSignEps {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (a : Fin 6 → ZMod 2) :
    fourierHadamard 6 (bentSignEps Q) a = 8 * zmod2SignInt (quadRestriction Q a) := by
  have hmul :
      8 * fourierHadamard 6 (bentSignEps Q) a =
        fourierHadamard 6 (walshTransform (quadRestriction Q)) a := by
    simp only [fourierHadamard_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [walshTransform_quadRestriction_eq_eight_mul_bentSignEps h y, mul_assoc]
  have hwf : fourierHadamard 6 (fun x ↦ zmod2SignInt (quadRestriction Q x)) =
      walshTransform (quadRestriction Q) :=
    funext (fun ω ↦ (walshTransform_eq_fourierHadamard _ ω).symm)
  have hinv := fourierHadamard_fourierHadamard (fun x ↦ zmod2SignInt (quadRestriction Q x)) a
  rw [hwf, ← hmul] at hinv
  norm_num at hinv
  omega

/-- Under `IsRadicalNormalized118Pair g Q`, the Walsh transform of $Q$ satisfies
$W_Q(y, \lambda) = 16 \epsilon(y)$ and $W_Q(y, 1 + \lambda) = 0$ (Section 3.3, lines 315–317). -/
theorem walshTransform_quad_snoc_quadRadVal {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    walshTransform Q (Fin.snoc y (quadRadVal Q)) = 16 * bentSignEps Q y ∧
      walshTransform Q (Fin.snoc y (1 + quadRadVal Q)) = 0 := by
  have ⟨_, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  refine ⟨?_, ?_⟩
  · rw [walshTransform_quad_snoc_eq hrad, zmod2_add_self, zmod2SignInt_zero,
      walshTransform_quadRestriction_eq_eight_mul_bentSignEps h y]
    ring
  · rw [walshTransform_quad_snoc_eq hrad]
    have h1 : quadRadVal Q + (1 + quadRadVal Q) = 1 := by
      calc
        quadRadVal Q + (1 + quadRadVal Q) = 1 + (quadRadVal Q + quadRadVal Q) := by ring
        _ = 1 := by rw [zmod2_add_self, add_zero]
    rw [h1, zmod2SignInt_one]
    ring

/-- Split a sum over `Fin 7 → ZMod 2` along the last coordinate shifted by `quadRadVal Q`
into `Fin.snoc · (quadRadVal Q)` and `Fin.snoc · (1 + quadRadVal Q)`. -/
theorem sum_fin7_snoc_quadRadVal {M : Type*} [AddCommMonoid M] (Q : BoolFun 7)
    (F : (Fin 7 → ZMod 2) → M) :
    (∑ x : Fin 7 → ZMod 2, F x) =
      (∑ y : Fin 6 → ZMod 2, F (Fin.snoc y (quadRadVal Q))) +
        (∑ y : Fin 6 → ZMod 2, F (Fin.snoc y (1 + quadRadVal Q))) := by
  rw [sum_fin_succ_snoc (n := 6) F]
  rcases zmod2_eq_zero_or_one (quadRadVal Q) with h0 | h1
  · rw [h0, add_zero]
  · rw [h1, show (1 + 1 : ZMod 2) = 0 from rfl, add_comm]

end Papers.arxiv_2610_17897
