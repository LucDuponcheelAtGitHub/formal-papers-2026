module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Krishnendu Gongopadhyay,
   Rahul Mondal, "On the Product of Coninvolutory Affine Transformations", arXiv:2603.10719,
   https://arxiv.org/abs/2603.10719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JordanNormalForm
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2603_10719.Basic

/-!
# Affine Lie Algebra, Adjoint $c$-Reality, and Unipotent Affine Transformations

This module formalizes Section 3 (homogeneous embedding, affine Lie algebra, adjoint action,
exponential map, adjoint $c$-reality, Lemmas 3.5–3.7, and Proposition 3.8) of
Sandipan Dutta, Krishnendu Gongopadhyay, and Rahul Mondal,
*On the Product of Coninvolutory Affine Transformations* (`arXiv:2603.10719v1`).
All results are proved under standard Lean axioms.

## Main declarations

* `affineEmbed`: faithful group embedding $\Theta : \mathrm{Aff}(n, \mathbb{C}) \to
  \mathrm{GL}(n + 1, \mathbb{C})$, with `affineEmbed_injective`, `affineEmbed_mulVec_snoc`,
  and `affineEmbed_conjAff`.
* `AffLieAlgebra`, `conjAffLie`, `affineLieEmbed`, `adAction`, `expAffLie`: the affine Lie
  algebra $\mathfrak{aff}(n, \mathbb{C}) = \mathfrak{gl}(n, \mathbb{C}) \ltimes \mathbb{C}^n$,
  its faithful embedding into $\mathfrak{gl}(n + 1, \mathbb{C})$, its adjoint action, and the
  exponential map $\exp : \mathfrak{aff}(n, \mathbb{C}) \to \mathrm{Aff}(n, \mathbb{C})$,
  including `expAffLie_nilpotent_eq`.
* `source_adAction_formula_counterexample`: counterexample showing that the printed translation
  component $A(u - Xv)$ in `DGM-3.tex` line 568 disagrees with conjugation in
  $\mathrm{GL}(n + 1, \mathbb{C})$ and fails to define a group action.
* `IsAdjointCReal`, `IsStronglyAdjointCReal`, `IsAdjointCReal.exp_isCReversible`,
  `IsStronglyAdjointCReal.exp_isStronglyCReversible`: adjoint $c$-reality and passage through
  the exponential map.
* `not_isAdjointCReal_diag_counterexample`, `isCReversible_expAffLie_diag_counterexample`,
  `isStronglyAdjointCReal_diag_zero`: the converse fails for
  $\mathrm{diag}(r + 2\pi i, -r)$ whenever $r \ne 0$, whereas at $r = 0$ the matrix is
  strongly adjoint $c$-real.
* `isStronglyAdjointCReal_iff` (Lemma 3.5), `isStronglyAdjointCReal_jordanBlock_zero`
  (Lemma 3.6), `isStronglyCReversible_jordanBlock_one` (Lemma 3.7).
* `reindexAff`, `fromBlocksAff`, `fromBlocksAff_isConinvolution`, `fromBlocksAff_isCReversible`,
  `fromBlocksAff_isStronglyCReversible`, `fromBlocksAff_isProdConinvolutions`: reindexing and
  block-diagonal direct sums in $\mathrm{Aff}(n, \mathbb{C})$.
* `isStronglyCReversible_of_isUnipotent`, `isProdConinvolutions_two_of_isUnipotent`,
  `isStronglyCReversible_of_isNilpotent_sub_one`,
  `isProdConinvolutions_two_of_isNilpotent_sub_one` (Proposition 3.8): every affine
  transformation with unipotent linear part is strongly $c$-reversible and hence a product of
  two coninvolutions.

## Source correspondence

* `DGM-3.tex` (`arXiv:2603.10719v1`):
  - Section 3 (lines 458–476): homogeneous embedding `affineEmbed`.
  - Section 3 (lines 549–580): `AffLieAlgebra`, `affineLieEmbed`, `adAction`, `expAffLie`,
    `IsAdjointCReal`, `IsStronglyAdjointCReal`.
  - Section 3, Remark 3.4 (lines 581–599): converse counterexample for $r \ne 0$ and the $r = 0$
    boundary observation.
  - Section 3, Lemmas 3.5, 3.6, 3.7, and Proposition 3.8 (lines 601–684).

## Formalization Notes

* `DGM-3.tex` line 568 writes $\mathrm{Ad}_{(A,v)}(X,u) = (AXA^{-1}, A(u - Xv))$ instead of
  $(AXA^{-1}, Au - AXA^{-1}v)$; see `source_adAction_formula_counterexample`.
* `DGM-3.tex` line 584 states that $\mathrm{diag}(r + 2\pi i, -r)$ is not adjoint $c$-real
  for $r \in \mathbb{R}$ without excluding $r = 0$; see `isStronglyAdjointCReal_diag_zero`.
-/

public section

namespace Papers.arxiv_2603_10719

open scoped Matrix

/-! ### Homogeneous block matrices on `Fin (n + 1)` -/

/-- Block matrix $\begin{pmatrix} A & v \\ 0 & c \end{pmatrix}$ in $M_{n+1}(\mathbb{C})$ indexed
by `Fin (n + 1)` via `Fin.castSucc` and `Fin.last n`. -/
@[expose] def homMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases c (fun _ => 0) j)
      (fun i' => Fin.lastCases (v i') (fun j' => A i' j') j)
      i

@[simp]
private theorem homMat_cc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ)
    (i j : Fin n) : homMat A v c i.castSucc j.castSucc = A i j := by
  simp [homMat]

@[simp]
private theorem homMat_cl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ)
    (i : Fin n) : homMat A v c i.castSucc (Fin.last n) = v i := by
  simp [homMat]

@[simp]
private theorem homMat_lc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ)
    (j : Fin n) : homMat A v c (Fin.last n) j.castSucc = 0 := by
  simp [homMat]

@[simp]
private theorem homMat_ll {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ) :
    homMat A v c (Fin.last n) (Fin.last n) = c := by
  simp [homMat]

private theorem homMat_one {n : ℕ} : homMat (1 : Matrix (Fin n) (Fin n) ℂ) 0 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp
  · simp [(Fin.castSucc_ne_last j').symm]
  · simp [Fin.castSucc_ne_last i']
  · simp [Matrix.one_apply]

private theorem homMat_mul {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (v₁ v₂ : Fin n → ℂ) (c₁ c₂ : ℂ) :
    homMat A₁ v₁ c₁ * homMat A₂ v₂ c₂ =
      homMat (A₁ * A₂) (A₁ *ᵥ v₂ + c₂ • v₁) (c₁ * c₂) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

private theorem homMat_map_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ) :
    (homMat A v c).map star = homMat (A.map star) (star v) (star c) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

private theorem homMat_add {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (v₁ v₂ : Fin n → ℂ) (c₁ c₂ : ℂ) :
    homMat A₁ v₁ c₁ + homMat A₂ v₂ c₂ = homMat (A₁ + A₂) (v₁ + v₂) (c₁ + c₂) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

private theorem homMat_smul {n : ℕ} (r : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (c : ℂ) :
    r • homMat A v c = homMat (r • A) (r • v) (r * c) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

private theorem homMat_mulVec_snoc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v z : Fin n → ℂ) (c d : ℂ) :
    homMat A v c *ᵥ Fin.snoc z d = Fin.snoc (A *ᵥ z + d • v) (c * d) := by
  ext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

private theorem homMat_zero_pow {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ∀ k : ℕ, homMat X u 0 ^ (k + 1) = homMat (X ^ (k + 1)) ((X ^ k) *ᵥ u) 0
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', homMat_zero_pow X u k, homMat_mul, zero_smul, add_zero, mul_zero,
        ← pow_succ', Matrix.mulVec_mulVec, ← pow_succ']

/-! ### 1. Homogeneous matrix embedding $\Theta : \mathrm{Aff}(n, \mathbb{C}) \to
  \mathrm{GL}(n + 1, \mathbb{C})$ -/

/-- The faithful homogeneous matrix embedding
$\Theta : \mathrm{Aff}(n, \mathbb{C}) \to \mathrm{GL}(n + 1, \mathbb{C})$ sending
$(A, v)$ to $\begin{pmatrix} A & v \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def affineEmbed {n : ℕ} : AffComplex n →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ where
  toFun g :=
    { val := homMat (linearPart g).1 (transPart g) 1
      inv := homMat (linearPart g)⁻¹.1 (-((linearPart g)⁻¹.1 *ᵥ transPart g)) 1
      val_inv := by
        rw [homMat_mul, one_smul, mul_one, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        simp [homMat_one]
      inv_val := by
        rw [homMat_mul, one_smul, mul_one]
        simp [homMat_one] }
  map_one' := by
    ext i j
    simp [homMat_one]
  map_mul' g h := by
    ext i j
    simp only [Units.val_mul, homMat_mul, one_smul, mul_one, linearPart_mul, transPart_mul]

@[simp]
theorem affineEmbed_val {n : ℕ} (g : AffComplex n) :
    (affineEmbed g).1 = homMat (linearPart g).1 (transPart g) 1 := rfl

/-- The homogeneous matrix embedding $\Theta$ is injective. -/
theorem affineEmbed_injective {n : ℕ} : Function.Injective (affineEmbed (n := n)) := by
  intro g h hgh
  have hval : (affineEmbed g).1 = (affineEmbed h).1 := congrArg Units.val hgh
  have hlin : linearPart g = linearPart h := by
    ext i j
    have hij := congrFun (congrFun hval i.castSucc) j.castSucc
    simpa [affineEmbed_val] using hij
  have htr : transPart g = transPart h := by
    ext i
    have hi := congrFun (congrFun hval i.castSucc) (Fin.last n)
    simpa [affineEmbed_val] using hi
  rw [← affOfPair_linearPart_transPart g, ← affOfPair_linearPart_transPart h, hlin, htr]

/-- The action of $\Theta(g)$ on the hyperplane $P = \{(z, 1) \mid z \in \mathbb{C}^n\}$ coincides
with the natural affine action of $g$ on $\mathbb{C}^n$. -/
theorem affineEmbed_mulVec_snoc {n : ℕ} (g : AffComplex n) (z : Fin n → ℂ) :
    (affineEmbed g).1 *ᵥ Fin.snoc z 1 = Fin.snoc (g z) 1 := by
  rw [affineEmbed_val, homMat_mulVec_snoc, one_smul, mul_one,
    ← apply_eq_linearPart_mulVec_add_transPart]

/-- The homogeneous embedding intertwines entrywise complex conjugation. -/
theorem affineEmbed_conjAff {n : ℕ} (g : AffComplex n) :
    (affineEmbed (conjAff g)).1 = (affineEmbed g).1.map star := by
  rw [affineEmbed_val, affineEmbed_val, homMat_map_star, linearPart_conjAff, conjGL_val,
    transPart_conjAff, star_one]

/-! ### 2. Affine Lie algebra $\mathfrak{aff}(n, \mathbb{C})$, adjoint action, and exponential -/

/-- The affine Lie algebra $\mathfrak{aff}(n, \mathbb{C}) = \mathfrak{gl}(n, \mathbb{C}) \ltimes
\mathbb{C}^n$ represented as pairs $(X, u) \in M_n(\mathbb{C}) \times \mathbb{C}^n$. -/
abbrev AffLieAlgebra (n : ℕ) := Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ)

/-- Entrywise complex conjugation on $\mathfrak{aff}(n, \mathbb{C})$. -/
@[expose] def conjAffLie {n : ℕ} (X : AffLieAlgebra n) : AffLieAlgebra n :=
  (X.1.map star, star X.2)

@[simp]
theorem conjAffLie_fst {n : ℕ} (X : AffLieAlgebra n) : (conjAffLie X).1 = X.1.map star := rfl

@[simp]
theorem conjAffLie_snd {n : ℕ} (X : AffLieAlgebra n) : (conjAffLie X).2 = star X.2 := rfl

@[simp]
theorem conjAffLie_conjAffLie {n : ℕ} (X : AffLieAlgebra n) : conjAffLie (conjAffLie X) = X := by
  ext i j <;> simp

/-- Faithful linear embedding $\iota : \mathfrak{aff}(n, \mathbb{C}) \to
\mathfrak{gl}(n + 1, \mathbb{C})$ sending $(X, u)$ to
$\begin{pmatrix} X & u \\ 0 & 0 \end{pmatrix}$. -/
@[expose] def affineLieEmbed {n : ℕ} :
    AffLieAlgebra n →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun X := homMat X.1 X.2 0
  map_add' X Y := by simp [homMat_add]
  map_smul' r X := by simp [homMat_smul]

@[simp]
theorem affineLieEmbed_apply {n : ℕ} (X : AffLieAlgebra n) :
    affineLieEmbed X = homMat X.1 X.2 0 := rfl

/-- The affine Lie algebra embedding $\iota$ is injective. -/
theorem affineLieEmbed_injective {n : ℕ} : Function.Injective (affineLieEmbed (n := n)) := by
  intro X Y hXY
  ext i j
  · have hij := congrFun (congrFun hXY i.castSucc) j.castSucc
    simpa [affineLieEmbed_apply] using hij
  · have hi := congrFun (congrFun hXY i.castSucc) (Fin.last n)
    simpa [affineLieEmbed_apply] using hi

/-- The Lie algebra embedding intertwines entrywise complex conjugation. -/
theorem affineLieEmbed_conjAffLie {n : ℕ} (X : AffLieAlgebra n) :
    affineLieEmbed (conjAffLie X) = (affineLieEmbed X).map star := by
  rw [affineLieEmbed_apply, affineLieEmbed_apply, homMat_map_star, star_zero]
  rfl

/-- The Lie-theoretic adjoint action $\mathrm{Ad}_g(X, u)$ of $\mathrm{Aff}(n, \mathbb{C})$ on
$\mathfrak{aff}(n, \mathbb{C})$, matching $\Theta(g)\,\iota(X, u)\,\Theta(g)^{-1}$. -/
@[expose] def adAction {n : ℕ} (g : AffComplex n) (X : AffLieAlgebra n) : AffLieAlgebra n :=
  ((linearPart g).1 * X.1 * (linearPart g)⁻¹.1,
    (linearPart g).1 *ᵥ X.2 - ((linearPart g).1 * X.1 * (linearPart g)⁻¹.1) *ᵥ transPart g)

/-- The adjoint action agrees with conjugation inside $\mathfrak{gl}(n + 1, \mathbb{C})$ under
$\Theta$ and $\iota$. -/
theorem affineLieEmbed_adAction {n : ℕ} (g : AffComplex n) (X : AffLieAlgebra n) :
    affineLieEmbed (adAction g X) =
      (affineEmbed g).1 * affineLieEmbed X * (affineEmbed g)⁻¹.1 := by
  rw [affineLieEmbed_apply, affineLieEmbed_apply, affineEmbed_val]
  have hinv : (affineEmbed g)⁻¹.1 =
      homMat (linearPart g)⁻¹.1 (-((linearPart g)⁻¹.1 *ᵥ transPart g)) 1 := rfl
  rw [hinv, homMat_mul, homMat_mul]
  simp [adAction, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm]

@[simp]
theorem adAction_one {n : ℕ} (X : AffLieAlgebra n) :
    adAction (1 : AffComplex n) X = X := by
  apply affineLieEmbed_injective
  rw [affineLieEmbed_adAction]
  simp

theorem adAction_mul {n : ℕ} (g h : AffComplex n) (X : AffLieAlgebra n) :
    adAction (g * h) X = adAction g (adAction h X) := by
  apply affineLieEmbed_injective
  simp only [affineLieEmbed_adAction, map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Counterexample showing that the formula $(A X A^{-1}, A(u - X v))$ printed at line 568 of
`DGM-3.tex` differs from conjugation in
$\mathrm{GL}(n + 1, \mathbb{C})$ and fails the group-action law `Ad_{g*h} = Ad_g ∘ Ad_h`. -/
theorem source_adAction_formula_counterexample :
    let printedAd : AffComplex 1 → AffLieAlgebra 1 → AffLieAlgebra 1 :=
      fun g X => ((linearPart g).1 * X.1 * (linearPart g)⁻¹.1,
        (linearPart g).1 *ᵥ (X.2 - X.1 *ᵥ transPart g))
    let A : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      { val := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
        inv := (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
        val_inv := by ext i j; fin_cases i; fin_cases j; norm_num
        inv_val := by ext i j; fin_cases i; fin_cases j; norm_num }
    let g : AffComplex 1 := affOfPair A (fun _ => 1)
    let X : AffLieAlgebra 1 := (1, 0)
    affineLieEmbed (printedAd g X) ≠ (affineEmbed g).1 * affineLieEmbed X * (affineEmbed g)⁻¹.1 ∧
      printedAd (g * g) X ≠ printedAd g (printedAd g X) := by
  dsimp only
  set A : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
    { val := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      inv := (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      val_inv := by ext i j; fin_cases i; fin_cases j; norm_num
      inv_val := by ext i j; fin_cases i; fin_cases j; norm_num }
  set g : AffComplex 1 := affOfPair A (fun _ => 1)
  set X : AffLieAlgebra 1 := (1, 0)
  constructor
  · intro heq
    rw [← affineLieEmbed_adAction] at heq
    have hpair := affineLieEmbed_injective heq
    have h0 := congrFun (congrArg Prod.snd hpair) 0
    simp only [adAction, linearPart_affOfPair, transPart_affOfPair, g, A, X] at h0
    norm_num [Matrix.mulVec, dotProduct] at h0
  · intro hact
    have h0 := congrFun (congrArg Prod.snd hact) 0
    simp only [linearPart_mul, transPart_mul, linearPart_affOfPair, transPart_affOfPair,
      g, A] at h0
    norm_num [Matrix.mulVec, dotProduct] at h0

/-! ### Exponential map $\exp : \mathfrak{aff}(n, \mathbb{C}) \to \mathrm{Aff}(n, \mathbb{C})$ -/

private theorem exp_entry_eq_tsum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    NormedSpace.exp M i j = ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ * (M ^ k) i j) := by
  have htsum : NormedSpace.exp M = ∑' k : ℕ, ((k.factorial : ℚ)⁻¹ : ℚ) • M ^ k := by
    rw [NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℚ)⁻¹ : ℚ) • M ^ k) :=
    open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' M
  have hhas : HasSum (fun k : ℕ => (((k.factorial : ℚ)⁻¹ : ℚ) • M ^ k) i j)
      ((∑' k : ℕ, ((k.factorial : ℚ)⁻¹ : ℚ) • M ^ k) i j) :=
    (hsum.hasSum.map (Pi.evalAddMonoidHom _ i) (continuous_apply i)).map
      (Pi.evalAddMonoidHom _ j) (continuous_apply j)
  rw [htsum, ← hhas.tsum_eq]
  congr 1
  ext k
  simp [Rat.smul_def]

private theorem exp_affineLieEmbed_entries {n : ℕ} (X : AffLieAlgebra n) :
    NormedSpace.exp (affineLieEmbed X) =
      homMat (NormedSpace.exp X.1)
        (fun i => NormedSpace.exp (affineLieEmbed X) i.castSucc (Fin.last n)) 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [homMat_ll, exp_entry_eq_tsum, tsum_eq_single 0]
    · simp
    · intro k hk
      rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
      rw [affineLieEmbed_apply, homMat_zero_pow, homMat_ll, mul_zero]
  · rw [homMat_lc, exp_entry_eq_tsum]
    have hzero : ∀ k : ℕ, (Nat.factorial k : ℂ)⁻¹ *
        (affineLieEmbed X ^ k) (Fin.last n) j'.castSucc = 0 := by
      intro k
      cases k with
      | zero => simp [(Fin.castSucc_ne_last j').symm]
      | succ m => rw [affineLieEmbed_apply, homMat_zero_pow, homMat_lc, mul_zero]
    simp_rw [hzero, tsum_zero]
  · simp
  · rw [homMat_cc, exp_entry_eq_tsum, exp_entry_eq_tsum]
    congr 1
    ext k
    cases k with
    | zero => simp [Matrix.one_apply]
    | succ m => rw [affineLieEmbed_apply, homMat_zero_pow, homMat_cc]

/-- The exponential of a complex matrix as an element of $\mathrm{GL}(n, \mathbb{C})$. -/
@[expose] noncomputable def expGL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]

@[simp]
theorem expGL_val {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (expGL X).1 = NormedSpace.exp X := rfl

@[simp]
theorem expGL_inv_val {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (expGL X)⁻¹.1 = NormedSpace.exp (-X) := rfl

/-- The exponential map $\exp : \mathfrak{aff}(n, \mathbb{C}) \to \mathrm{Aff}(n, \mathbb{C})$,
defined so that $\Theta(\exp(X, u)) = \exp(\iota(X, u))$. -/
@[expose] noncomputable def expAffLie {n : ℕ} (X : AffLieAlgebra n) : AffComplex n :=
  affOfPair (expGL X.1)
    (fun i => (NormedSpace.exp (affineLieEmbed X) *ᵥ Fin.snoc 0 1) i.castSucc)

/-- The homogeneous embedding intertwines `expAffLie` with the matrix exponential on
$M_{n + 1}(\mathbb{C})$. -/
theorem affineEmbed_expAffLie {n : ℕ} (X : AffLieAlgebra n) :
    (affineEmbed (expAffLie X)).1 = NormedSpace.exp (affineLieEmbed X) := by
  rw [exp_affineLieEmbed_entries, affineEmbed_val]
  simp only [expAffLie, linearPart_affOfPair, transPart_affOfPair, expGL_val]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Conjugating an exponential in $\mathrm{Aff}(n, \mathbb{C})$ corresponds to the adjoint action
on $\mathfrak{aff}(n, \mathbb{C})$. -/
theorem expAffLie_conj {n : ℕ} (g : AffComplex n) (X : AffLieAlgebra n) :
    g * expAffLie X * g⁻¹ = expAffLie (adAction g X) := by
  apply affineEmbed_injective
  apply Units.ext
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, affineEmbed_expAffLie,
    affineEmbed_expAffLie, affineLieEmbed_adAction]
  exact (Matrix.exp_units_conj (affineEmbed g) (affineLieEmbed X)).symm

private theorem exp_map_star {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (NormedSpace.exp M).map star = NormedSpace.exp (M.map star) := by
  ext i j
  rw [Matrix.map_apply, exp_entry_eq_tsum, exp_entry_eq_tsum]
  change Complex.conjCLE (∑' k : ℕ, (Nat.factorial k : ℂ)⁻¹ * (M ^ k) i j) = _
  rw [Complex.conjCLE.map_tsum]
  congr 1
  ext k
  have hpow : (M ^ k).map star = (M.map star) ^ k := by
    induction k with
    | zero =>
        ext a b
        simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
    | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b
        simp [Matrix.mul_apply]
  have hstar_pow : star ((M ^ k) i j) = ((M.map star) ^ k) i j := by
    rw [← hpow, Matrix.map_apply]
  change star ((Nat.factorial k : ℂ)⁻¹ * (M ^ k) i j) = _
  rw [star_mul', hstar_pow]
  simp

/-- Entrywise conjugation commutes with `expAffLie`. -/
theorem conjAff_expAffLie {n : ℕ} (X : AffLieAlgebra n) :
    conjAff (expAffLie X) = expAffLie (conjAffLie X) := by
  apply affineEmbed_injective
  apply Units.ext
  rw [affineEmbed_conjAff, affineEmbed_expAffLie, affineEmbed_expAffLie,
    affineLieEmbed_conjAffLie, exp_map_star]

/-- The inverse of `expAffLie X` is `expAffLie (-X)`. -/
theorem expAffLie_neg {n : ℕ} (X : AffLieAlgebra n) :
    (expAffLie X)⁻¹ = expAffLie (-X) := by
  apply affineEmbed_injective
  rw [map_inv]
  have hmul : (affineEmbed (expAffLie X)).1 * (affineEmbed (expAffLie (-X))).1 = 1 := by
    rw [affineEmbed_expAffLie, affineEmbed_expAffLie, map_neg,
      ← Matrix.exp_add_of_commute (affineLieEmbed X) (-affineLieEmbed X) (Commute.neg_right rfl),
      add_neg_cancel, NormedSpace.exp_zero]
  have hu : affineEmbed (expAffLie X) * affineEmbed (expAffLie (-X)) = 1 := Units.ext hmul
  exact (eq_inv_of_mul_eq_one_right hu).symm

/-- For a nilpotent matrix $N \in M_n(\mathbb{C})$ with $N^n = 0$, the exponential of $(N, x)$
equals $(\exp(N), C x)$ where $C = \sum_{k=0}^{n-1} \frac{1}{(k+1)!} N^k$ is invertible. -/
theorem expAffLie_nilpotent_eq {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (hN : N ^ n = 0)
    (x : Fin n → ℂ) :
    let C : Matrix (Fin n) (Fin n) ℂ :=
      ∑ k ∈ Finset.range n, ((Nat.factorial (k + 1) : ℂ)⁻¹) • N ^ k
    expAffLie (N, x) = affOfPair (expGL N) (C *ᵥ x) ∧ IsUnit C := by
  intro C
  have hpow_ge : ∀ k : ℕ, n ≤ k → N ^ k = 0 := fun k hk => pow_eq_zero_of_le hk hN
  constructor
  · apply affineEmbed_injective
    apply Units.ext
    rw [affineEmbed_expAffLie, exp_affineLieEmbed_entries, affineEmbed_val, linearPart_affOfPair,
      transPart_affOfPair, expGL_val]
    congr 1
    ext i
    rw [exp_entry_eq_tsum]
    have hsum_eq : ∑' k : ℕ, (Nat.factorial k : ℂ)⁻¹ *
        (affineLieEmbed (N, x) ^ k) i.castSucc (Fin.last n) =
        ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℂ)⁻¹ *
          (affineLieEmbed (N, x) ^ k) i.castSucc (Fin.last n) := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      have hk0 : k ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
      have hm : n ≤ m := by omega
      rw [affineLieEmbed_apply, homMat_zero_pow, homMat_cl, hpow_ge m hm,
        Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
    rw [hsum_eq, Finset.sum_range_succ']
    have hzero : (Nat.factorial 0 : ℂ)⁻¹ *
        (affineLieEmbed (N, x) ^ 0) i.castSucc (Fin.last n) = 0 := by
      simp [Fin.castSucc_ne_last i]
    rw [hzero, add_zero]
    have hmul : (C *ᵥ x) i = ∑ k ∈ Finset.range n,
        (Nat.factorial (k + 1) : ℂ)⁻¹ * ((N ^ k) *ᵥ x) i := by
      simp only [C, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul]
    rw [hmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [affineLieEmbed_apply, homMat_zero_pow, homMat_cl]
  · cases n with
    | zero => exact isUnit_of_subsingleton C
    | succ m =>
        let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
          ∑ k ∈ Finset.range m, ((Nat.factorial (k + 2) : ℂ)⁻¹) • N ^ (k + 1)
        have hC : C = 1 + R := by
          have hsplit : C = R + 1 := by simp [C, R, Finset.sum_range_succ']
          exact hsplit.trans (add_comm R 1)
        have hR_mul : ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, R = N * Q ∧ Commute N Q := by
          refine ⟨∑ k ∈ Finset.range m, ((Nat.factorial (k + 2) : ℂ)⁻¹) • N ^ k, ?_, ?_⟩
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_smul, pow_succ']
          · refine Commute.sum_right _ _ _ fun k _ => ?_
            exact (Commute.pow_right rfl k).smul_right _
        rcases hR_mul with ⟨Q, hRQ, hcomm⟩
        have hR_nil : IsNilpotent R := ⟨m + 1, by rw [hRQ, hcomm.mul_pow, hN, zero_mul]⟩
        rw [hC]
        exact hR_nil.isUnit_one_add

/-! ### Adjoint $c$-reality and passage through $\exp$ -/

/-- An element $X \in \mathfrak{aff}(n, \mathbb{C})$ is *adjoint $c$-real* if there exists
$g \in \mathrm{Aff}(n, \mathbb{C})$ with $\mathrm{Ad}_g(X) = -\overline{X}$. -/
@[expose] def IsAdjointCReal {n : ℕ} (X : AffLieAlgebra n) : Prop :=
  ∃ g : AffComplex n, adAction g X = (-(conjAffLie X).1, -(conjAffLie X).2)

theorem isAdjointCReal_def {n : ℕ} (X : AffLieAlgebra n) :
    IsAdjointCReal X ↔ ∃ g : AffComplex n, adAction g X = (-(conjAffLie X).1, -(conjAffLie X).2) :=
  Iff.rfl

/-- An element $X \in \mathfrak{aff}(n, \mathbb{C})$ is *strongly adjoint $c$-real* if there
exists a coninvolution $g \in \mathrm{Aff}(n, \mathbb{C})$ with
$\mathrm{Ad}_g(X) = -\overline{X}$. -/
@[expose] def IsStronglyAdjointCReal {n : ℕ} (X : AffLieAlgebra n) : Prop :=
  ∃ g : AffComplex n, adAction g X = (-(conjAffLie X).1, -(conjAffLie X).2) ∧ IsConinvolution g

theorem isStronglyAdjointCReal_def {n : ℕ} (X : AffLieAlgebra n) :
    IsStronglyAdjointCReal X ↔
      ∃ g : AffComplex n, adAction g X = (-(conjAffLie X).1, -(conjAffLie X).2) ∧
        IsConinvolution g :=
  Iff.rfl

/-- If $X \in \mathfrak{aff}(n, \mathbb{C})$ is adjoint $c$-real, then $\exp(X)$ is
$c$-reversible in $\mathrm{Aff}(n, \mathbb{C})$. -/
theorem IsAdjointCReal.exp_isCReversible {n : ℕ} {X : AffLieAlgebra n} (hX : IsAdjointCReal X) :
    IsCReversible (expAffLie X) := by
  rcases hX with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  rw [expAffLie_conj, hg, conjAff_expAffLie, expAffLie_neg]
  rfl

/-- If $X \in \mathfrak{aff}(n, \mathbb{C})$ is strongly adjoint $c$-real, then $\exp(X)$ is
strongly $c$-reversible in $\mathrm{Aff}(n, \mathbb{C})$. -/
theorem IsStronglyAdjointCReal.exp_isStronglyCReversible {n : ℕ} {X : AffLieAlgebra n}
    (hX : IsStronglyAdjointCReal X) :
    IsStronglyCReversible (expAffLie X) := by
  rcases hX with ⟨g, hg, hcon⟩
  refine ⟨g, ?_, hcon⟩
  rw [expAffLie_conj, hg, conjAff_expAffLie, expAffLie_neg]
  rfl

/-! ### 3. Remark (lines 581–599): converse fails for $r \ne 0$, holds at $r = 0$ -/

/-- For $r \in \mathbb{R} \setminus \{0\}$, the matrix $A = \mathrm{diag}(r + 2\pi i, -r)$
gives an element $(A, 0) \in \mathfrak{aff}(2, \mathbb{C})$ that is not adjoint $c$-real. -/
theorem not_isAdjointCReal_diag_counterexample {r : ℝ} (hr : r ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I), -(r : ℂ)]
    ¬ IsAdjointCReal (A, 0) := by
  intro A h
  rcases h with ⟨g, hg⟩
  have hmat : (linearPart g).1 * A * (linearPart g)⁻¹.1 = -(A.map star) := congrArg Prod.fst hg
  have hdet := congrArg Matrix.det hmat
  have hdet_lhs : ((linearPart g).1 * A * (linearPart g)⁻¹.1).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm ((linearPart g).1.det) A.det, mul_assoc,
      ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, mul_one]
  rw [hdet_lhs] at hdet
  have hdetA : A.det = ((r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) * -(r : ℂ) := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hneg_star : -(A.map star) =
      Matrix.diagonal ![(-(r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I), (r : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.neg_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, RCLike.star_def, map_add, map_mul,
        Complex.conj_ofReal, map_ofNat, Complex.conj_I, A]
      ring
    · simp [A, Matrix.diagonal]
    · simp [A, Matrix.diagonal]
    · simp [A, Matrix.diagonal]
  have hdetB : (-(A.map star)).det =
      (-(r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) * (r : ℂ) := by
    rw [hneg_star]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hdetA, hdetB] at hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hprod : 4 * Real.pi * r = 0 := by linarith
  have h4pi : 4 * Real.pi ≠ 0 := by positivity
  exact hr ((mul_eq_zero.mp hprod).resolve_left h4pi)

/-- At $r = 0$, the matrix $A = \mathrm{diag}(2\pi i, 0)$ satisfies $A = -\overline{A}$,
so $(A, 0)$ is strongly adjoint $c$-real. -/
theorem isStronglyAdjointCReal_diag_zero :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I), -(0 : ℂ)]
    IsStronglyAdjointCReal (A, 0) := by
  intro A
  refine ⟨1, ?_, isConinvolution_one⟩
  rw [adAction_one]
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal, map_ofNat]
  · simp

/-- For every $r \in \mathbb{R}$, $\exp(\mathrm{diag}(r + 2\pi i, -r), 0)$ is
$c$-reversible in $\mathrm{Aff}(2, \mathbb{C})$. -/
theorem isCReversible_expAffLie_diag_counterexample (r : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I), -(r : ℂ)]
    IsCReversible (expAffLie (A, 0)) := by
  intro A
  let Smat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then 0 else 1
  have hSsq : Smat * Smat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]
  let S : Matrix.GeneralLinearGroup (Fin 2) ℂ := ⟨Smat, Smat, hSsq, hSsq⟩
  have hexpA : NormedSpace.exp A =
      Matrix.diagonal ![Complex.exp (r : ℂ), Complex.exp (-(r : ℂ))] := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Pi.coe_exp,
        Matrix.cons_val_zero, Nat.succ_eq_add_one, Nat.reduceAdd, ← Complex.exp_eq_exp_ℂ]
      rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I from rfl,
        Complex.exp_two_pi_mul_I, mul_one]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal, ← Complex.exp_eq_exp_ℂ]
  have hexpZero : expAffLie (A, 0) = affOfPair (expGL A) 0 := by
    apply affineEmbed_injective
    apply Units.ext
    rw [affineEmbed_expAffLie, exp_affineLieEmbed_entries, affineEmbed_val, linearPart_affOfPair,
      transPart_affOfPair, expGL_val]
    congr 1
    ext i
    rw [exp_entry_eq_tsum]
    have hzero : ∀ k : ℕ, (Nat.factorial k : ℂ)⁻¹ *
        (affineLieEmbed (A, 0) ^ k) i.castSucc (Fin.last 2) = 0 := by
      intro k
      cases k with
      | zero =>
          rw [pow_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last i), mul_zero]
      | succ m =>
          rw [affineLieEmbed_apply, homMat_zero_pow, homMat_cl, Matrix.mulVec_zero, Pi.zero_apply,
            mul_zero]
    simp_rw [hzero, tsum_zero]
    rfl
  refine ⟨affOfPair S 0, ?_⟩
  rw [hexpZero, conjAff_affOfPair, affOfPair_inv, affOfPair_inv, affOfPair_mul, affOfPair_mul]
  simp only [Matrix.mulVec_zero, neg_zero, add_zero, star_zero, affOfPair_inj, and_true]
  apply Units.ext
  have hinv_exp : (conjGL (expGL A))⁻¹.1 =
      Matrix.diagonal ![Complex.exp (-(r : ℂ)), Complex.exp (r : ℂ)] := by
    have hmul : (conjGL (expGL A)).1 *
        Matrix.diagonal ![Complex.exp (-(r : ℂ)), Complex.exp (r : ℂ)] = 1 := by
      rw [conjGL_val, expGL_val, hexpA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal, ← Complex.exp_conj, ← Complex.exp_add]
    have hleft := congrArg (fun M => (conjGL (expGL A))⁻¹.1 * M) hmul
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_one] at hleft
    exact hleft.symm
  rw [Units.val_mul, Units.val_mul, hinv_exp, expGL_val, hexpA]
  change Smat * Matrix.diagonal ![Complex.exp (r : ℂ), Complex.exp (-(r : ℂ))] * Smat = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Smat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

/-! ### 4. Lemmas 3.5, 3.6, 3.7, and Proposition 3.8 -/

/-- **Lemma 3.5** (`DGM-3.tex:601-607`): An element $(N, x) \in \mathfrak{aff}(n, \mathbb{C})$ is
strongly adjoint $c$-real if and only if there exist $B \in \mathrm{GL}(n, \mathbb{C})$ and
$w \in \mathbb{C}^n$ such that $B N B^{-1} = -\overline{N}$, $B \overline{B} = I_n$,
$B x + \overline{x} = -\overline{N} w$, and $B \overline{w} + w = 0$. -/
theorem isStronglyAdjointCReal_iff {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    IsStronglyAdjointCReal (N, x) ↔
      ∃ (B : Matrix.GeneralLinearGroup (Fin n) ℂ) (w : Fin n → ℂ),
        B.1 * N * B⁻¹.1 = -(N.map star) ∧
        B.1 * B.1.map star = 1 ∧
        B.1 *ᵥ x + star x = -(N.map star) *ᵥ w ∧
        B.1 *ᵥ star w + w = 0 := by
  constructor
  · rintro ⟨g, hg, hcon⟩
    have hpair := (isConinvolution_affOfPair_iff (linearPart g) (transPart g)).mp
      (by rwa [affOfPair_linearPart_transPart])
    refine ⟨linearPart g, transPart g, congrArg Prod.fst hg, hpair.1, ?_, hpair.2⟩
    have h1 : (linearPart g).1 * N * (linearPart g)⁻¹.1 = -(N.map star) := congrArg Prod.fst hg
    have h2 : (linearPart g).1 *ᵥ x -
        ((linearPart g).1 * N * (linearPart g)⁻¹.1) *ᵥ transPart g = -(star x) :=
      congrArg Prod.snd hg
    rw [h1, Matrix.neg_mulVec, sub_neg_eq_add] at h2
    ext i
    have hi := congrFun h2 i
    simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at hi ⊢
    linear_combination hi
  · rintro ⟨B, w, hN, hB, hx, hw⟩
    refine ⟨affOfPair B w, ?_, (isConinvolution_affOfPair_iff B w).mpr ⟨hB, hw⟩⟩
    apply Prod.ext
    · simpa [adAction] using hN
    · simp only [adAction, linearPart_affOfPair, transPart_affOfPair, conjAffLie_snd, hN,
        Matrix.neg_mulVec, sub_neg_eq_add]
      ext i
      have hi := congrFun hx i
      simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at hi ⊢
      linear_combination hi

/-- **Lemma 3.6** (`DGM-3.tex:611-613`): For every $n \in \mathbb{N}$ and $x \in \mathbb{C}^n$,
the element $(J(0, n), x) \in \mathfrak{aff}(n, \mathbb{C})$ is strongly adjoint $c$-real. -/
theorem isStronglyAdjointCReal_jordanBlock_zero (n : ℕ) (x : Fin n → ℂ) :
    IsStronglyAdjointCReal (Matrix.jordanBlock 0 n, x) := by
  rw [isStronglyAdjointCReal_iff]
  cases n with
  | zero =>
      refine ⟨1, 0, ?_, ?_, ?_, ?_⟩ <;> ext i <;> exact Fin.elim0 i
  | succ m =>
      let u : ℂ := if x (Fin.last m) = 0 then 1 else -(star (x (Fin.last m)) / x (Fin.last m))
      have hu_mul : u * star u = 1 := by
        by_cases hx : x (Fin.last m) = 0
        · simp [u, hx]
        · have hx' : star (x (Fin.last m)) ≠ 0 := by simp [hx]
          simp only [u, ite_eq_right hx, star_neg, star_div₀, star_star]
          field_simp [hx, hx']
      have hu_eq : u * x (Fin.last m) + star (x (Fin.last m)) = 0 := by
        by_cases hx : x (Fin.last m) = 0
        · simp [hx]
        · simp only [u, ite_eq_right hx]
          field_simp [hx]
          ring
      let d : Fin (m + 1) → ℂ := fun k => (-1 : ℂ) ^ (m - k.1) * u
      have hd_mul : ∀ k : Fin (m + 1), d k * star (d k) = 1 := by
        intro k
        simp only [d, star_mul', star_pow, star_neg, star_one]
        calc
          (-1 : ℂ) ^ (m - k.1) * u * ((-1 : ℂ) ^ (m - k.1) * star u)
              = ((-1 : ℂ) ^ (m - k.1) * (-1 : ℂ) ^ (m - k.1)) * (u * star u) := by ring
          _ = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, hu_mul, one_mul]
      have hd_last : d (Fin.last m) = u := by simp [d]
      have hd_step : ∀ k : Fin m, d k.castSucc = -d k.succ := by
        intro k
        simp only [d, Fin.val_castSucc, Fin.val_succ]
        rw [show m - k.1 = (m - (k.1 + 1)) + 1 by omega, pow_succ]
        ring
      have hBstar : (Matrix.diagonal d).map star = Matrix.diagonal (star d) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      have hBcon : Matrix.diagonal d * (Matrix.diagonal d).map star = 1 := by
        rw [hBstar, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simpa [Matrix.diagonal] using hd_mul i
        · simp [Matrix.diagonal, hij]
      have hBinv : (Matrix.diagonal d).map star * Matrix.diagonal d = 1 := by
        rw [hBstar, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simpa [Matrix.diagonal, mul_comm] using hd_mul i
        · simp [Matrix.diagonal, hij]
      let B : Matrix.GeneralLinearGroup (Fin (m + 1)) ℂ :=
        ⟨Matrix.diagonal d, (Matrix.diagonal d).map star, hBcon, hBinv⟩
      let w : Fin (m + 1) → ℂ :=
        Fin.cases 0 (fun k => -(d k.castSucc * x k.castSucc + star (x k.castSucc)))
      have hJstar : (Matrix.jordanBlock 0 (m + 1)).map star = Matrix.jordanBlock 0 (m + 1) := by
        rw [Matrix.jordanBlock_map_star, star_zero]
      refine ⟨B, w, ?_, hBcon, ?_, ?_⟩
      · rw [hJstar]
        ext i j
        change (Matrix.diagonal d * Matrix.jordanBlock 0 (m + 1) *
          (Matrix.diagonal d).map star) i j = -(Matrix.jordanBlock 0 (m + 1) i j)
        rw [hBstar, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.jordanBlock_apply]
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hsup : i.1 + 1 = j.1
          · simp only [ite_eq_right hij, ite_eq_left hsup, mul_one]
            let k : Fin m := ⟨i.1, by omega⟩
            have hi_eq : i = k.castSucc := Fin.ext rfl
            have hj_eq : j = k.succ := Fin.ext (by simp [k, hsup])
            rw [hi_eq, hj_eq, hd_step k]
            change -d k.succ * star (d k.succ) = -1
            rw [neg_mul, hd_mul]
          · simp [hij, hsup]
      · rw [hJstar, Matrix.neg_mulVec]
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · change (Matrix.diagonal d *ᵥ x) (Fin.last m) + star (x (Fin.last m)) =
            -(Matrix.jordanBlock 0 (m + 1) *ᵥ w) (Fin.last m)
          rw [Matrix.mulVec_diagonal, hd_last, hu_eq]
          symm
          rw [neg_eq_zero, Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hsup : (Fin.last m).1 + 1 ≠ j.1 := by have := j.isLt; simp; omega
          rw [Matrix.jordanBlock_apply]
          split_ifs <;> simp
        · change (Matrix.diagonal d *ᵥ x) k.castSucc + star (x k.castSucc) =
            -(Matrix.jordanBlock 0 (m + 1) *ᵥ w) k.castSucc
          rw [Matrix.mulVec_diagonal]
          have hrhs : (Matrix.jordanBlock 0 (m + 1) *ᵥ w) k.castSucc = w k.succ := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k.succ]
            · have hne : k.castSucc ≠ k.succ := fun h => by
                have := congrArg Fin.val h; simp at this
              simp [Matrix.jordanBlock_apply, hne]
            · intro j _ hjk
              have hsup : k.castSucc.1 + 1 ≠ j.1 := fun h =>
                hjk (Fin.ext (by simpa using h.symm))
              rw [Matrix.jordanBlock_apply]
              split_ifs <;> simp
            · intro hk'; exact (hk' (Finset.mem_univ _)).elim
          rw [hrhs]
          simp [w]
      · ext i
        change (Matrix.diagonal d *ᵥ star w) i + w i = 0
        rw [Matrix.mulVec_diagonal]
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [w]
        · simp only [w, Pi.star_apply, Fin.cases_succ, star_neg, star_add, star_mul', star_star]
          have h1 : d k.succ = -d k.castSucc := (neg_eq_iff_eq_neg.mpr (hd_step k)).symm
          have h2 := hd_mul k.castSucc
          rw [h1]
          linear_combination star (x k.castSucc) * h2

/-- The unipotent Jordan block $J(1, n)$ as an element of $\mathrm{GL}(n, \mathbb{C})$. -/
@[expose] noncomputable def jordanBlockOneGL (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ((Matrix.isUnit_iff_isUnit_det (Matrix.jordanBlock 1 n)).mpr (by simp)).unit

@[simp]
theorem jordanBlockOneGL_val (n : ℕ) :
    (jordanBlockOneGL n).1 = Matrix.jordanBlock 1 n := rfl

/-- **Lemma 3.7** (`DGM-3.tex:637-639`): Every affine transformation $(J(1, n), v)$ in
$\mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible. -/
theorem isStronglyCReversible_jordanBlock_one (n : ℕ) (v : Fin n → ℂ) :
    IsStronglyCReversible (affOfPair (jordanBlockOneGL n) v) := by
  obtain ⟨B, hB⟩ := Matrix.exists_isConj_exp_jordanBlock_zero n
  let N : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanBlock 0 n
  have hN : N ^ n = 0 := Matrix.jordanBlock_zero_pow_self n
  let C : Matrix (Fin n) (Fin n) ℂ :=
    ∑ k ∈ Finset.range n, ((Nat.factorial (k + 1) : ℂ)⁻¹) • N ^ k
  have hC_unit : IsUnit C := (expAffLie_nilpotent_eq N hN 0).2
  let Cu : Matrix.GeneralLinearGroup (Fin n) ℂ := hC_unit.unit
  let x : Fin n → ℂ := Cu⁻¹.1 *ᵥ (B⁻¹.1 *ᵥ v)
  have hexp : expAffLie (N, x) = affOfPair (expGL N) (C *ᵥ x) :=
    (expAffLie_nilpotent_eq N hN x).1
  have hCx : C *ᵥ x = B⁻¹.1 *ᵥ v := by
    change Cu.1 *ᵥ (Cu⁻¹.1 *ᵥ (B⁻¹.1 *ᵥ v)) = B⁻¹.1 *ᵥ v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hconj : affOfPair B 0 * expAffLie (N, x) * (affOfPair B 0)⁻¹ =
      affOfPair (jordanBlockOneGL n) v := by
    rw [hexp, hCx, affOfPair_inv, affOfPair_mul, affOfPair_mul]
    simp only [Matrix.mulVec_zero, neg_zero, add_zero, zero_add, affOfPair_inj]
    refine ⟨Units.ext ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul, expGL_val, jordanBlockOneGL_val]
      exact hB
    · rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← hconj, isStronglyCReversible_conj_iff]
  exact (isStronglyAdjointCReal_jordanBlock_zero n x).exp_isStronglyCReversible

/-! ### Reindexing and block-diagonal direct sums in $\mathrm{Aff}(n, \mathbb{C})$ -/

/-- Reindexing $\mathrm{Aff}(m, \mathbb{C}) \simeq^* \mathrm{Aff}(n, \mathbb{C})$ along a
bijection `e : Fin m ≃ Fin n`. -/
@[expose] def reindexAff {m n : ℕ} (e : Fin m ≃ Fin n) : AffComplex m ≃* AffComplex n where
  toFun g :=
    let eLin : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
    eLin.symm.toAffineEquiv.trans (g.trans eLin.toAffineEquiv)
  invFun h :=
    let eLin : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
    eLin.toAffineEquiv.trans (h.trans eLin.symm.toAffineEquiv)
  left_inv g := by
    ext x i
    change g (fun k => x (e.symm (e k))) (e.symm (e i)) = g x i
    simp
  right_inv h := by
    ext x i
    change h (fun k => x (e (e.symm k))) (e (e.symm i)) = h x i
    simp
  map_mul' g₁ g₂ := by
    ext x i
    change g₁ (g₂ (fun k => x (e k))) (e.symm i) =
      g₁ (fun k => g₂ (fun j => x (e j)) (e.symm (e k))) (e.symm i)
    simp

theorem reindexAff_apply {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m)
    (x : Fin n → ℂ) (i : Fin n) :
    reindexAff e g x i = g (x ∘ e) (e.symm i) := rfl

private theorem linearPart_entry_eq_sub {n : ℕ} (g : AffComplex n) (i j : Fin n) :
    (linearPart g).1 i j = g (Pi.single j 1) i - g 0 i := by
  have h := congrFun (apply_eq_linearPart_mulVec_add_transPart g (Pi.single j 1)) i
  have h0 := congrFun (apply_eq_linearPart_mulVec_add_transPart g 0) i
  simp only [Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h h0
  have hlhs : ((linearPart g).1 *ᵥ Pi.single j 1) i = (linearPart g).1 i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h, h0, add_sub_cancel_right, hlhs]

theorem linearPart_reindexAff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    (linearPart (reindexAff e g)).1 = (linearPart g).1.reindex e e := by
  ext i j
  rw [linearPart_entry_eq_sub, reindexAff_apply, reindexAff_apply]
  have hcomp0 : ((0 : Fin n → ℂ) ∘ e) = 0 := rfl
  have hcomp1 : ((Pi.single j (1 : ℂ)) ∘ e) = Pi.single (e.symm j) 1 := by
    ext k
    simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]
  rw [hcomp0, hcomp1, ← linearPart_entry_eq_sub]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

theorem transPart_reindexAff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) (i : Fin n) :
    transPart (reindexAff e g) i = transPart g (e.symm i) := rfl

theorem conjAff_reindexAff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    conjAff (reindexAff e g) = reindexAff e (conjAff g) := by
  ext x i
  rfl

theorem isConinvolution_reindexAff_iff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    IsConinvolution (reindexAff e g) ↔ IsConinvolution g := by
  simp only [isConinvolution_def, conjAff_reindexAff, ← map_mul]
  exact (reindexAff e).map_eq_one_iff

theorem isCReversible_reindexAff_iff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    IsCReversible (reindexAff e g) ↔ IsCReversible g := by
  constructor
  · rintro ⟨h, hrev⟩
    refine ⟨(reindexAff e).symm h, ?_⟩
    apply (reindexAff e).injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [conjAff_reindexAff] at hrev
    exact hrev
  · rintro ⟨h, hrev⟩
    refine ⟨reindexAff e h, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hrev, map_inv, conjAff_reindexAff]

theorem isStronglyCReversible_reindexAff_iff {m n : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    IsStronglyCReversible (reindexAff e g) ↔ IsStronglyCReversible g := by
  constructor
  · rintro ⟨h, hrev, hcon⟩
    refine ⟨(reindexAff e).symm h, ?_, ?_⟩
    · apply (reindexAff e).injective
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      rw [conjAff_reindexAff] at hrev
      exact hrev
    · rw [← isConinvolution_reindexAff_iff e, MulEquiv.apply_symm_apply]
      exact hcon
  · rintro ⟨h, hrev, hcon⟩
    refine ⟨reindexAff e h, ?_, (isConinvolution_reindexAff_iff e h).mpr hcon⟩
    rw [← map_inv, ← map_mul, ← map_mul, hrev, map_inv, conjAff_reindexAff]

theorem isProdConinvolutions_reindexAff_iff {m n k : ℕ} (e : Fin m ≃ Fin n) (g : AffComplex m) :
    IsProdConinvolutions k (reindexAff e g) ↔ IsProdConinvolutions k g := by
  constructor
  · rintro ⟨l, hlen, hl, hprod⟩
    refine ⟨l.map (reindexAff e).symm, by simp [hlen], ?_, ?_⟩
    · intro a ha
      rw [List.mem_map] at ha
      rcases ha with ⟨b, hb, rfl⟩
      rw [← isConinvolution_reindexAff_iff e, MulEquiv.apply_symm_apply]
      exact hl b hb
    · rw [← map_list_prod, hprod, MulEquiv.symm_apply_apply]
  · rintro ⟨l, hlen, hl, rfl⟩
    refine ⟨l.map (reindexAff e), by simp [hlen], ?_, (map_list_prod (reindexAff e) l).symm⟩
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    exact (isConinvolution_reindexAff_iff e b).mpr (hl b hb)

/-- Block-diagonal direct sum $\mathrm{Aff}(m_1, \mathbb{C}) \times \mathrm{Aff}(m_2, \mathbb{C})
\to \mathrm{Aff}(m_1 + m_2, \mathbb{C})$ via `finSumFinEquiv`. -/
@[expose] def fromBlocksAff {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂) :
    AffComplex (m₁ + m₂) :=
  let eSum : (Fin m₁ ⊕ Fin m₂ → ℂ) ≃ₗ[ℂ] (Fin (m₁ + m₂) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm
  let eProd : ((Fin m₁ → ℂ) × (Fin m₂ → ℂ)) ≃ₗ[ℂ] (Fin m₁ ⊕ Fin m₂ → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m₁) (Fin m₂) ℂ ℂ).symm
  let e : ((Fin m₁ → ℂ) × (Fin m₂ → ℂ)) ≃ᵃ[ℂ] (Fin (m₁ + m₂) → ℂ) :=
    (eProd.trans eSum).toAffineEquiv
  e.symm.trans ((g₁.prodCongr g₂).trans e)

theorem fromBlocksAff_apply_castAdd {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂)
    (x : Fin (m₁ + m₂) → ℂ) (i : Fin m₁) :
    fromBlocksAff g₁ g₂ x (Fin.castAdd m₂ i) = g₁ (fun j => x (Fin.castAdd m₂ j)) i := by
  change Sum.elim (g₁ (fun j => x (finSumFinEquiv (Sum.inl j))))
      (g₂ (fun j => x (finSumFinEquiv (Sum.inr j))))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem fromBlocksAff_apply_natAdd {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂)
    (x : Fin (m₁ + m₂) → ℂ) (i : Fin m₂) :
    fromBlocksAff g₁ g₂ x (Fin.natAdd m₁ i) = g₂ (fun j => x (Fin.natAdd m₁ j)) i := by
  change Sum.elim (g₁ (fun j => x (finSumFinEquiv (Sum.inl j))))
      (g₂ (fun j => x (finSumFinEquiv (Sum.inr j))))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem fromBlocksAff_one {m₁ m₂ : ℕ} :
    fromBlocksAff (1 : AffComplex m₁) (1 : AffComplex m₂) = 1 := by
  ext x k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
  · simpa [finSumFinEquiv] using fromBlocksAff_apply_castAdd 1 1 x i
  · simpa [finSumFinEquiv] using fromBlocksAff_apply_natAdd 1 1 x j

@[simp]
theorem fromBlocksAff_mul {m₁ m₂ : ℕ} (g₁ h₁ : AffComplex m₁) (g₂ h₂ : AffComplex m₂) :
    fromBlocksAff (g₁ * h₁) (g₂ * h₂) = fromBlocksAff g₁ g₂ * fromBlocksAff h₁ h₂ := by
  ext x k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
  · change fromBlocksAff (g₁ * h₁) (g₂ * h₂) x (Fin.castAdd m₂ i) =
      fromBlocksAff g₁ g₂ (fromBlocksAff h₁ h₂ x) (Fin.castAdd m₂ i)
    simp [fromBlocksAff_apply_castAdd]
  · change fromBlocksAff (g₁ * h₁) (g₂ * h₂) x (Fin.natAdd m₁ j) =
      fromBlocksAff g₁ g₂ (fromBlocksAff h₁ h₂ x) (Fin.natAdd m₁ j)
    simp [fromBlocksAff_apply_natAdd]

@[simp]
theorem fromBlocksAff_inv {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂) :
    (fromBlocksAff g₁ g₂)⁻¹ = fromBlocksAff g₁⁻¹ g₂⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← fromBlocksAff_mul, mul_inv_cancel, mul_inv_cancel,
    fromBlocksAff_one]

@[simp]
theorem conjAff_fromBlocksAff {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂) :
    conjAff (fromBlocksAff g₁ g₂) = fromBlocksAff (conjAff g₁) (conjAff g₂) := by
  ext x k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
  · change star (fromBlocksAff g₁ g₂ (star x) (Fin.castAdd m₂ i)) =
      fromBlocksAff (conjAff g₁) (conjAff g₂) x (Fin.castAdd m₂ i)
    rw [fromBlocksAff_apply_castAdd, fromBlocksAff_apply_castAdd]
    rfl
  · change star (fromBlocksAff g₁ g₂ (star x) (Fin.natAdd m₁ j)) =
      fromBlocksAff (conjAff g₁) (conjAff g₂) x (Fin.natAdd m₁ j)
    rw [fromBlocksAff_apply_natAdd, fromBlocksAff_apply_natAdd]
    rfl

theorem linearPart_fromBlocksAff {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂) :
    (linearPart (fromBlocksAff g₁ g₂)).1 =
      (Matrix.fromBlocks (linearPart g₁).1 0 0 (linearPart g₂).1).reindex
        finSumFinEquiv finSumFinEquiv := by
  ext i j
  rw [linearPart_entry_eq_sub]
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
  · change fromBlocksAff g₁ g₂ (Pi.single (Fin.castAdd m₂ j₁) (1 : ℂ)) (Fin.castAdd m₂ i₁) -
        fromBlocksAff g₁ g₂ 0 (Fin.castAdd m₂ i₁) = _
    rw [fromBlocksAff_apply_castAdd, fromBlocksAff_apply_castAdd]
    have h1 : (fun k : Fin m₁ =>
        (Pi.single (Fin.castAdd m₂ j₁) (1 : ℂ) : Fin (m₁ + m₂) → ℂ) (Fin.castAdd m₂ k)) =
        Pi.single j₁ 1 := by ext k; simp [Pi.single_apply, Fin.ext_iff]
    rw [h1, show (fun _ : Fin m₁ => (0 : Fin (m₁ + m₂) → ℂ) _) = 0 from rfl,
      ← linearPart_entry_eq_sub]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · change fromBlocksAff g₁ g₂ (Pi.single (Fin.natAdd m₁ j₂) (1 : ℂ)) (Fin.castAdd m₂ i₁) -
        fromBlocksAff g₁ g₂ 0 (Fin.castAdd m₂ i₁) = _
    rw [fromBlocksAff_apply_castAdd, fromBlocksAff_apply_castAdd]
    have h1 : (fun k : Fin m₁ =>
        (Pi.single (Fin.natAdd m₁ j₂) (1 : ℂ) : Fin (m₁ + m₂) → ℂ) (Fin.castAdd m₂ k)) = 0 := by
      ext k
      have hne : Fin.castAdd m₂ k ≠ Fin.natAdd m₁ j₂ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    rw [h1, show (fun _ : Fin m₁ => (0 : Fin (m₁ + m₂) → ℂ) _) = 0 from rfl, sub_self]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · change fromBlocksAff g₁ g₂ (Pi.single (Fin.castAdd m₂ j₁) (1 : ℂ)) (Fin.natAdd m₁ i₂) -
        fromBlocksAff g₁ g₂ 0 (Fin.natAdd m₁ i₂) = _
    rw [fromBlocksAff_apply_natAdd, fromBlocksAff_apply_natAdd]
    have h1 : (fun k : Fin m₂ =>
        (Pi.single (Fin.castAdd m₂ j₁) (1 : ℂ) : Fin (m₁ + m₂) → ℂ) (Fin.natAdd m₁ k)) = 0 := by
      ext k
      have hne : Fin.natAdd m₁ k ≠ Fin.castAdd m₂ j₁ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    rw [h1, show (fun _ : Fin m₂ => (0 : Fin (m₁ + m₂) → ℂ) _) = 0 from rfl, sub_self]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · change fromBlocksAff g₁ g₂ (Pi.single (Fin.natAdd m₁ j₂) (1 : ℂ)) (Fin.natAdd m₁ i₂) -
        fromBlocksAff g₁ g₂ 0 (Fin.natAdd m₁ i₂) = _
    rw [fromBlocksAff_apply_natAdd, fromBlocksAff_apply_natAdd]
    have h1 : (fun k : Fin m₂ =>
        (Pi.single (Fin.natAdd m₁ j₂) (1 : ℂ) : Fin (m₁ + m₂) → ℂ) (Fin.natAdd m₁ k)) =
        Pi.single j₂ 1 := by ext k; simp [Pi.single_apply, Fin.ext_iff]
    rw [h1, show (fun _ : Fin m₂ => (0 : Fin (m₁ + m₂) → ℂ) _) = 0 from rfl,
      ← linearPart_entry_eq_sub]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

theorem transPart_fromBlocksAff_castAdd {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂)
    (i : Fin m₁) :
    transPart (fromBlocksAff g₁ g₂) (Fin.castAdd m₂ i) = transPart g₁ i :=
  fromBlocksAff_apply_castAdd g₁ g₂ 0 i

theorem transPart_fromBlocksAff_natAdd {m₁ m₂ : ℕ} (g₁ : AffComplex m₁) (g₂ : AffComplex m₂)
    (i : Fin m₂) :
    transPart (fromBlocksAff g₁ g₂) (Fin.natAdd m₁ i) = transPart g₂ i :=
  fromBlocksAff_apply_natAdd g₁ g₂ 0 i

/-- Block-diagonal direct sum of coninvolutions is a coninvolution. -/
theorem fromBlocksAff_isConinvolution {m₁ m₂ : ℕ} {g₁ : AffComplex m₁} {g₂ : AffComplex m₂}
    (hg₁ : IsConinvolution g₁) (hg₂ : IsConinvolution g₂) :
    IsConinvolution (fromBlocksAff g₁ g₂) := by
  rw [isConinvolution_def, conjAff_fromBlocksAff, ← fromBlocksAff_mul,
    (isConinvolution_def g₁).mp hg₁, (isConinvolution_def g₂).mp hg₂, fromBlocksAff_one]

/-- Block-diagonal direct sum of $c$-reversible affine transformations is $c$-reversible. -/
theorem fromBlocksAff_isCReversible {m₁ m₂ : ℕ} {g₁ : AffComplex m₁} {g₂ : AffComplex m₂}
    (hg₁ : IsCReversible g₁) (hg₂ : IsCReversible g₂) :
    IsCReversible (fromBlocksAff g₁ g₂) := by
  rcases hg₁ with ⟨h₁, hrev₁⟩
  rcases hg₂ with ⟨h₂, hrev₂⟩
  refine ⟨fromBlocksAff h₁ h₂, ?_⟩
  rw [fromBlocksAff_inv, ← fromBlocksAff_mul, ← fromBlocksAff_mul, hrev₁, hrev₂,
    ← fromBlocksAff_inv, conjAff_fromBlocksAff]

/-- Block-diagonal direct sum of strongly $c$-reversible affine transformations is strongly
$c$-reversible. -/
theorem fromBlocksAff_isStronglyCReversible {m₁ m₂ : ℕ} {g₁ : AffComplex m₁} {g₂ : AffComplex m₂}
    (hg₁ : IsStronglyCReversible g₁) (hg₂ : IsStronglyCReversible g₂) :
    IsStronglyCReversible (fromBlocksAff g₁ g₂) := by
  rcases hg₁ with ⟨h₁, hrev₁, hcon₁⟩
  rcases hg₂ with ⟨h₂, hrev₂, hcon₂⟩
  refine ⟨fromBlocksAff h₁ h₂, ?_, fromBlocksAff_isConinvolution hcon₁ hcon₂⟩
  rw [fromBlocksAff_inv, ← fromBlocksAff_mul, ← fromBlocksAff_mul, hrev₁, hrev₂,
    ← fromBlocksAff_inv, conjAff_fromBlocksAff]

/-- Block-diagonal direct sum of $k$-fold coninvolution products is a $k$-fold coninvolution
product. -/
theorem fromBlocksAff_isProdConinvolutions {m₁ m₂ k : ℕ} {g₁ : AffComplex m₁}
    {g₂ : AffComplex m₂} (hg₁ : IsProdConinvolutions k g₁) (hg₂ : IsProdConinvolutions k g₂) :
    IsProdConinvolutions k (fromBlocksAff g₁ g₂) := by
  rcases hg₁ with ⟨l₁, hlen₁, hl₁, rfl⟩
  rcases hg₂ with ⟨l₂, hlen₂, hl₂, rfl⟩
  have hlen : l₁.length = l₂.length := hlen₁.trans hlen₂.symm
  refine ⟨List.zipWith fromBlocksAff l₁ l₂, by simp [hlen₁, hlen₂], ?_, ?_⟩
  · intro a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    simp only [List.length_zipWith, hlen, min_self] at hi
    rw [List.getElem_zipWith]
    exact fromBlocksAff_isConinvolution (hl₁ _ (List.getElem_mem _)) (hl₂ _ (List.getElem_mem _))
  · clear hl₁ hl₂ hlen₁ hlen₂
    induction l₁ generalizing l₂ with
    | nil =>
        cases l₂ with
        | nil => simp
        | cons _ _ => simp at hlen
    | cons a₁ t₁ ih =>
        cases l₂ with
        | nil => simp at hlen
        | cons a₂ t₂ =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [List.zipWith_cons_cons, List.prod_cons, List.prod_cons, List.prod_cons,
              ih t₂ hlen, ← fromBlocksAff_mul]

/-! ### Proposition 3.8: unipotent affine transformations are strongly $c$-reversible -/

private theorem eq_fromBlocksAff_of_linearPart {m₁ m₂ : ℕ} (g : AffComplex (m₁ + m₂))
    (A₁ : Matrix.GeneralLinearGroup (Fin m₁) ℂ) (A₂ : Matrix.GeneralLinearGroup (Fin m₂) ℂ)
    (hlin : (linearPart g).1 =
      (Matrix.fromBlocks A₁.1 0 0 A₂.1).reindex finSumFinEquiv finSumFinEquiv) :
    g = fromBlocksAff
      (affOfPair A₁ (fun i => transPart g (Fin.castAdd m₂ i)))
      (affOfPair A₂ (fun i => transPart g (Fin.natAdd m₁ i))) := by
  set g₁ := affOfPair A₁ (fun i => transPart g (Fin.castAdd m₂ i))
  set g₂ := affOfPair A₂ (fun i => transPart g (Fin.natAdd m₁ i))
  rw [← affOfPair_linearPart_transPart g, ← affOfPair_linearPart_transPart (fromBlocksAff g₁ g₂),
    affOfPair_inj]
  refine ⟨Units.ext ?_, ?_⟩
  · rw [hlin, linearPart_fromBlocksAff]
    simp [g₁, g₂]
  · ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
    · change transPart g (Fin.castAdd m₂ i) = transPart (fromBlocksAff g₁ g₂) (Fin.castAdd m₂ i)
      rw [transPart_fromBlocksAff_castAdd]
      simp [g₁]
    · change transPart g (Fin.natAdd m₁ j) = transPart (fromBlocksAff g₁ g₂) (Fin.natAdd m₁ j)
      rw [transPart_fromBlocksAff_natAdd]
      simp [g₂]

private theorem isUnit_reindex_blockDiagonal_jordanOne {k M : ℕ} (m : Fin k → ℕ)
    (e : (Σ i : Fin k, Fin (m i)) ≃ Fin M) :
    IsUnit ((Matrix.blockDiagonal' fun i : Fin k => Matrix.jordanBlock 1 (m i)).reindex e e) := by
  rw [← Matrix.jordanMatrix_eq_reindex_blockDiagonal' (fun _ => 1) m e]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_jordanMatrix]
  simp

private theorem isStronglyCReversible_of_linearPart_one {m : ℕ} (v : Fin m → ℂ) :
    IsStronglyCReversible (affOfPair (1 : Matrix.GeneralLinearGroup (Fin m) ℂ) v) := by
  induction m with
  | zero =>
      refine ⟨1, ?_, isConinvolution_one⟩
      ext x i
      exact Fin.elim0 i
  | succ m ih =>
      have hJ1 : (jordanBlockOneGL 1).1 = 1 := by
        rw [jordanBlockOneGL_val]
        ext a b; fin_cases a; fin_cases b; simp [Matrix.jordanBlock_apply]
      have heq := eq_fromBlocksAff_of_linearPart
        (affOfPair (1 : Matrix.GeneralLinearGroup (Fin (m + 1)) ℂ) v) 1 (jordanBlockOneGL 1) (by
          rw [linearPart_affOfPair, hJ1]
          ext i j
          rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
            rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
          · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
          · have hne : Fin.castAdd 1 i₁ ≠ Fin.natAdd m j₂ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, hne]
          · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd 1 j₁ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, hne]
          · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply])
      rw [heq]
      exact fromBlocksAff_isStronglyCReversible (ih _) (isStronglyCReversible_jordanBlock_one 1 _)

private theorem isStronglyCReversible_of_blockDiagonal_jordanOne :
    ∀ (k : ℕ) (m : Fin k → ℕ) (M : ℕ) (e : (Σ i : Fin k, Fin (m i)) ≃ Fin M)
      (g : AffComplex M),
      (linearPart g).1 = (Matrix.blockDiagonal' fun i : Fin k => Matrix.jordanBlock 1 (m i)).reindex
        e e →
      IsStronglyCReversible g
  | 0, _, M, e, g, _ => by
      have hM : M = 0 := by simpa using (Fintype.card_congr e).symm
      subst hM
      refine ⟨1, ?_, isConinvolution_one⟩
      ext x i
      exact Fin.elim0 i
  | k + 1, m, M, e, g, hlin => by
      let mRest : Fin k → ℕ := fun i => m i.castSucc
      let MRest : ℕ := Fintype.card (Σ i : Fin k, Fin (mRest i))
      let eRest : (Σ i : Fin k, Fin (mRest i)) ≃ Fin MRest := Fintype.equivFin _
      let eSplit : (Σ i : Fin (k + 1), Fin (m i)) ≃
          ((Σ i : Fin k, Fin (mRest i)) ⊕ Fin (m (Fin.last k))) :=
        { toFun := fun ⟨i, p⟩ =>
            Fin.lastCases (fun p' => Sum.inr p') (fun j p' => Sum.inl ⟨j, p'⟩) i p
          invFun := Sum.elim (fun ⟨j, p⟩ => ⟨j.castSucc, p⟩) (fun p => ⟨Fin.last k, p⟩)
          left_inv := by
            rintro ⟨i, p⟩
            refine Fin.lastCases (motive := fun x => ∀ q : Fin (m x),
              Sum.elim (fun s : Σ j : Fin k, Fin (mRest j) => (⟨s.1.castSucc, s.2⟩ :
                Σ j : Fin (k + 1), Fin (m j))) (fun q' => ⟨Fin.last k, q'⟩)
                (Fin.lastCases (fun p' => Sum.inr p') (fun j p' => Sum.inl ⟨j, p'⟩) x q) =
                ⟨x, q⟩) (fun _ => by simp) (fun _ _ => by simp) i p
          right_inv := fun s => by rcases s with ⟨j, p⟩ | p <;> simp }
      let eSum : Fin (MRest + m (Fin.last k)) ≃ Fin M :=
        finSumFinEquiv.symm.trans ((eRest.symm.sumCongr (Equiv.refl _)).trans (eSplit.symm.trans e))
      let g' : AffComplex (MRest + m (Fin.last k)) := (reindexAff eSum).symm g
      have hg_eq : g = reindexAff eSum g' := (MulEquiv.apply_symm_apply _ _).symm
      rw [hg_eq, isStronglyCReversible_reindexAff_iff]
      let L1mat : Matrix (Fin MRest) (Fin MRest) ℂ :=
        (Matrix.blockDiagonal' fun i : Fin k => Matrix.jordanBlock 1 (mRest i)).reindex eRest eRest
      have hL1_unit : IsUnit L1mat := isUnit_reindex_blockDiagonal_jordanOne mRest eRest
      have hInl (a₁ : Fin MRest) : e.symm (eSum (finSumFinEquiv (Sum.inl a₁))) =
          ⟨(eRest.symm a₁).1.castSucc, (eRest.symm a₁).2⟩ := by
        simp [eSum, eSplit]
      have hInr (a₂ : Fin (m (Fin.last k))) : e.symm (eSum (finSumFinEquiv (Sum.inr a₂))) =
          ⟨Fin.last k, a₂⟩ := by
        simp [eSum, eSplit]
      have hlin' : (linearPart g').1 =
          (Matrix.fromBlocks hL1_unit.unit.1 0 0 (jordanBlockOneGL (m (Fin.last k))).1).reindex
            finSumFinEquiv finSumFinEquiv := by
        have hre' : (linearPart g').1 = (linearPart g).1.reindex eSum.symm eSum.symm := by
          rw [hg_eq, linearPart_reindexAff]; simp
        rw [hre', hlin, jordanBlockOneGL_val]
        ext a b
        rcases finSumFinEquiv.surjective a with ⟨a₁ | a₂, rfl⟩ <;>
          rcases finSumFinEquiv.surjective b with ⟨b₁ | b₂, rfl⟩
        · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, hInl, hInl,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
          change Matrix.blockDiagonal' (fun i : Fin (k + 1) => Matrix.jordanBlock 1 (m i))
              ⟨(eRest.symm a₁).1.castSucc, (eRest.symm a₁).2⟩
              ⟨(eRest.symm b₁).1.castSucc, (eRest.symm b₁).2⟩ =
            Matrix.blockDiagonal' (fun i : Fin k => Matrix.jordanBlock 1 (mRest i))
              (eRest.symm a₁) (eRest.symm b₁)
          rcases eq_or_ne (eRest.symm a₁).1 (eRest.symm b₁).1 with heq | hne
          · have h1 : (eRest.symm a₁).1.castSucc = (eRest.symm b₁).1.castSucc :=
              congrArg Fin.castSucc heq
            rw [Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply,
              dite_eq_left h1, dite_eq_left heq]
          · have h1 : (eRest.symm a₁).1.castSucc ≠ (eRest.symm b₁).1.castSucc :=
              fun h => hne (Fin.castSucc_injective k h)
            rw [Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply,
              dite_eq_right h1, dite_eq_right hne]
        · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, hInl, hInr,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Matrix.blockDiagonal'_apply, dite_eq_right (Fin.castSucc_ne_last _)]
        · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, hInr, hInl,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            Matrix.blockDiagonal'_apply, dite_eq_right (Fin.castSucc_ne_last _).symm]
        · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, hInr, hInr,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq]
      rw [eq_fromBlocksAff_of_linearPart g' hL1_unit.unit (jordanBlockOneGL (m (Fin.last k))) hlin']
      refine fromBlocksAff_isStronglyCReversible ?_ (isStronglyCReversible_jordanBlock_one _ _)
      exact isStronglyCReversible_of_blockDiagonal_jordanOne k mRest MRest eRest _ (by simp [L1mat])

/-- **Proposition 3.8** (`DGM-3.tex:672-676`): Every affine transformation
$g \in \mathrm{Aff}(n, \mathbb{C})$ whose linear part is unipotent (in the sense of
`LinearMap.GeneralLinearGroup.IsUnipotent`) is strongly $c$-reversible. -/
theorem isStronglyCReversible_of_isUnipotent {n : ℕ} (g : AffComplex n)
    (hg : LinearMap.GeneralLinearGroup.IsUnipotent
      (Matrix.GeneralLinearGroup.toLin (linearPart g))) :
    IsStronglyCReversible g := by
  obtain ⟨m₀, k, m, e, S, _, hS⟩ :=
    Matrix.exists_isConj_unipotent_jordanNormalForm (linearPart g) hg
  let gS : AffComplex n := affOfPair S 0 * g * (affOfPair S 0)⁻¹
  rw [← isStronglyCReversible_conj_iff (affOfPair S 0) g]
  change IsStronglyCReversible gS
  let M : ℕ := Fintype.card (Σ i : Fin k, Fin (m i))
  let eM : (Σ i : Fin k, Fin (m i)) ≃ Fin M := Fintype.equivFin _
  let eSum : Fin (m₀ + M) ≃ Fin n :=
    finSumFinEquiv.symm.trans (((Equiv.refl (Fin m₀)).sumCongr eM.symm).trans e)
  let g' : AffComplex (m₀ + M) := (reindexAff eSum).symm gS
  have hgS_eq : gS = reindexAff eSum g' := (MulEquiv.apply_symm_apply _ _).symm
  rw [hgS_eq, isStronglyCReversible_reindexAff_iff]
  let L2mat : Matrix (Fin M) (Fin M) ℂ :=
    (Matrix.blockDiagonal' fun i : Fin k => Matrix.jordanBlock 1 (m i)).reindex eM eM
  have hL2_unit : IsUnit L2mat := isUnit_reindex_blockDiagonal_jordanOne m eM
  have hlin' : (linearPart g').1 =
      (Matrix.fromBlocks (1 : Matrix.GeneralLinearGroup (Fin m₀) ℂ).1 0 0 hL2_unit.unit.1).reindex
        finSumFinEquiv finSumFinEquiv := by
    have hlinS : (linearPart gS).1 =
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0
          (Matrix.blockDiagonal' fun i : Fin k => Matrix.jordanBlock 1 (m i))).reindex e e := by
      simp only [gS, linearPart_mul, linearPart_inv, linearPart_affOfPair, Units.val_mul]
      exact hS
    have hre' : (linearPart g').1 = (linearPart gS).1.reindex eSum.symm eSum.symm := by
      rw [hgS_eq, linearPart_reindexAff]; simp
    rw [hre', hlinS]
    ext a b
    rcases finSumFinEquiv.surjective a with ⟨a₁ | a₂, rfl⟩ <;>
      rcases finSumFinEquiv.surjective b with ⟨b₁ | b₂, rfl⟩ <;>
      simp [eSum, L2mat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [eq_fromBlocksAff_of_linearPart g' 1 hL2_unit.unit hlin']
  refine fromBlocksAff_isStronglyCReversible (isStronglyCReversible_of_linearPart_one _) ?_
  exact isStronglyCReversible_of_blockDiagonal_jordanOne k m M eM _ (by simp [L2mat])

/-- **Proposition 3.8** (`DGM-3.tex:672-676`), nilpotent formulation: if $(L(g) - I_n)$ is
nilpotent, then $g \in \mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible. -/
theorem isStronglyCReversible_of_isNilpotent_sub_one {n : ℕ} (g : AffComplex n)
    (hg : IsNilpotent ((linearPart g).1 - 1)) :
    IsStronglyCReversible g :=
  isStronglyCReversible_of_isUnipotent g
    ((Matrix.isUnipotent_toLin_iff_isNilpotent_sub_one (linearPart g)).mpr hg)

/-- **Proposition 3.8** (`DGM-3.tex:672-676`): Every affine transformation
$g \in \mathrm{Aff}(n, \mathbb{C})$ with unipotent linear part is a product of two
coninvolutions. -/
theorem isProdConinvolutions_two_of_isUnipotent {n : ℕ} (g : AffComplex n)
    (hg : LinearMap.GeneralLinearGroup.IsUnipotent
      (Matrix.GeneralLinearGroup.toLin (linearPart g))) :
    IsProdConinvolutions 2 g :=
  (isStronglyCReversible_iff_isProdConinvolutions_two g).mp
    (isStronglyCReversible_of_isUnipotent g hg)

/-- **Proposition 3.8** (`DGM-3.tex:672-676`), nilpotent formulation: every affine
transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ with $L(g) - I_n$ nilpotent is a product
of two coninvolutions. -/
theorem isProdConinvolutions_two_of_isNilpotent_sub_one {n : ℕ} (g : AffComplex n)
    (hg : IsNilpotent ((linearPart g).1 - 1)) :
    IsProdConinvolutions 2 g :=
  (isStronglyCReversible_iff_isProdConinvolutions_two g).mp
    (isStronglyCReversible_of_isNilpotent_sub_one g hg)

end Papers.arxiv_2603_10719
