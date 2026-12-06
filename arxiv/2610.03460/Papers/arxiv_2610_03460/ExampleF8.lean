module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03460.Defs
public import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2610_03460.GeneralBounds
import Papers.arxiv_2610_03460.GabidulinAddRemove

/-!
# Section 5, Example 13: Explicit $\mathbb{F}_8$ Matrix Gabidulin Codes

This module formalizes Example 13 from Section 5 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte.

## Main Definitions and Results

* `Papers.arxiv_2610_03460.F8`, `f8Theta`, `f8Theta_cubed_add_theta_add_one`, `f8Basis`:
  explicit construction of the finite field $\mathbb{F}_8 = \mathbb{F}_2[\theta]/(\theta^3 +
  \theta + 1)$ as an $\mathbb{F}_2$-field extension equipped with the ordered $\mathbb{F}_2$-basis
  $\gamma = (1, \theta, \theta^2)$ and evaluation tuple $g = (1, \theta, \theta^2)$.
* `Papers.arxiv_2610_03460.f8GabidulinC`, `finrank_f8GabidulinC`, `minRankDist_f8GabidulinC`,
  `subcodeDist_f8GabidulinC`: $\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, 2)) \le
  \mathbb{F}_2^{3 \times 3}$ has dimension $6$, minimum rank distance $2$, and subcode distance
  profile $(\alpha_1(\mathcal{C}), \ldots, \alpha_6(\mathcal{C})) = (3, 3, 3, 2, 2, 2)$.
* `Papers.arxiv_2610_03460.f8E11`, `basisCoordMatrix_single_zero`,
  `no_qPolyEval_two_theta_zero_one_one`, `f8E11_notMem_f8GabidulinC`: the rank-$1$ matrix
  $A = E_{11} = \Psi_\gamma(1, 0, 0)$ satisfies $A \notin \mathcal{C}$ via the paper's
  linearized-polynomial kernel-dimension proof.
* `Papers.arxiv_2610_03460.f8CodeC0`, `f8CodeD`, `f8AddRemoveD`, `minRankDist_f8CodeD`,
  `subcodeDist_f8CodeD`: for the first $5$-dimensional hyperplane $\mathcal{C}_0 =
  \Psi_\gamma(\mathrm{ev}_g(\mathcal{L}_0))$ containing
  $\Psi_\gamma(\mathrm{Gab}(g, 1))$,
  $\mathcal{D} = \mathcal{C}_0 \oplus \langle E_{11} \rangle_{\mathbb{F}_2} \in
  \mathrm{AddRemove}(\mathcal{C}, 1, 1)$ has $d(\mathcal{D}) = 1$ and
  $(\alpha_1(\mathcal{D}), \ldots, \alpha_6(\mathcal{D})) = (3, 3, 3, 2, 2, 1)$.
* `Papers.arxiv_2610_03460.f8CodeC0Prime`, `f8CodeDPrime`, `f8AddRemoveDPrime`,
  `no_three_dim_dist_three_subcode_in_f8CodeDPrime`, `subcodeDist_f8CodeC0Prime_three`,
  `subcodeDist_f8CodeDPrime`: for the second $5$-dimensional hyperplane $\mathcal{C}_0'$ defined by
  $(a_0)_0 = (a_1)_0$, $\mathcal{D}' = \mathcal{C}_0' \oplus \langle E_{11} \rangle_{\mathbb{F}_2}
  \in \mathrm{AddRemove}(\mathcal{C}, 1, 1)$ has
  $(\alpha_1(\mathcal{D}'), \ldots, \alpha_6(\mathcal{D}')) = (3, 3, 2, 2, 2, 1)$, demonstrating
  that the decrease by one in Case 2 of Corollary 9 is strictly attained.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### 1. The Finite Field $\mathbb{F}_8 = \mathbb{F}_2[\theta]/(\theta^3 + \theta + 1)$ -/

/-- The finite field $\mathbb{F}_8 = \mathbb{F}_2[\theta]/(\theta^3 + \theta + 1)$ represented in
the ordered $\mathbb{F}_2$-basis $\gamma = (1, \theta, \theta^2)$ by coordinate triples
`(c0, c1, c2)` over `ZMod 2`. -/
@[ext]
structure F8 where
  /-- Coordinate of $1 = \theta^0$. -/
  c0 : ZMod 2
  /-- Coordinate of $\theta$. -/
  c1 : ZMod 2
  /-- Coordinate of $\theta^2$. -/
  c2 : ZMod 2

attribute [nolint defsWithUnderscore] F8.c0 F8.c1 F8.c2

@[nolint defsWithUnderscore]
instance instDecidableEqF8 : DecidableEq F8
  | ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ =>
    if h0 : a0 = b0 then
      if h1 : a1 = b1 then
        if h2 : a2 = b2 then isTrue (by subst h0 h1 h2; rfl)
        else isFalse (fun h => h2 (congrArg F8.c2 h))
      else isFalse (fun h => h1 (congrArg F8.c1 h))
    else isFalse (fun h => h0 (congrArg F8.c0 h))

/-- Explicit equivalence between `F8` and `ZMod 2 × ZMod 2 × ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def f8EquivProd : F8 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x.c0, x.c1, x.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[nolint defsWithUnderscore]
instance instFintypeF8 : Fintype F8 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) f8EquivProd.symm

@[simp]
theorem card_f8 : Fintype.card F8 = 8 := by decide

@[nolint defsWithUnderscore]
instance instZeroF8 : Zero F8 := ⟨⟨0, 0, 0⟩⟩
@[nolint defsWithUnderscore]
instance instOneF8 : One F8 := ⟨⟨1, 0, 0⟩⟩
@[nolint defsWithUnderscore]
instance instAddF8 : Add F8 := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
@[nolint defsWithUnderscore]
instance instNegF8 : Neg F8 := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2⟩⟩
@[nolint defsWithUnderscore]
instance instSubF8 : Sub F8 := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩

/-- Multiplication in $\mathbb{F}_8 = \mathbb{F}_2[\theta]/(\theta^3 + \theta + 1)$ using
$\theta^3 = \theta + 1$ and $\theta^4 = \theta^2 + \theta$. -/
@[expose, nolint defsWithUnderscore]
def f8Mul (a b : F8) : F8 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 + a.c2 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c2 * b.c2⟩

@[nolint defsWithUnderscore]
instance instMulF8 : Mul F8 := ⟨f8Mul⟩

/-- Inversion $x \mapsto x^6$ in $\mathbb{F}_8$. -/
@[expose, nolint defsWithUnderscore]
def f8Inv (x : F8) : F8 :=
  let x2 := x * x
  let x4 := x2 * x2
  x2 * x4

@[nolint defsWithUnderscore]
instance instInvF8 : Inv F8 := ⟨f8Inv⟩

@[simp] private lemma f8_zero_c0 : (0 : F8).c0 = 0 := rfl
@[simp] private lemma f8_zero_c1 : (0 : F8).c1 = 0 := rfl
@[simp] private lemma f8_zero_c2 : (0 : F8).c2 = 0 := rfl
@[simp] private lemma f8_one_c0 : (1 : F8).c0 = 1 := rfl
@[simp] private lemma f8_one_c1 : (1 : F8).c1 = 0 := rfl
@[simp] private lemma f8_one_c2 : (1 : F8).c2 = 0 := rfl
@[simp] private lemma f8_add_c0 (a b : F8) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma f8_add_c1 (a b : F8) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma f8_add_c2 (a b : F8) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma f8_neg_c0 (a : F8) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma f8_neg_c1 (a : F8) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma f8_neg_c2 (a : F8) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma f8_sub_c0 (a b : F8) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma f8_sub_c1 (a b : F8) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma f8_sub_c2 (a b : F8) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] private lemma f8_mul_c0 (a b : F8) :
    (a * b).c0 = a.c0 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 := rfl
@[simp] private lemma f8_mul_c1 (a b : F8) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 + a.c2 * b.c2 := rfl
@[simp] private lemma f8_mul_c2 (a b : F8) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c2 * b.c2 := rfl

@[nolint defsWithUnderscore]
instance instCommRingF8 : CommRing F8 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[nolint defsWithUnderscore]
instance instFieldF8 : Field F8 where
  toCommRing := instCommRingF8
  div a b := a * b⁻¹
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- The canonical inclusion $\mathbb{F}_2 \hookrightarrow \mathbb{F}_8$. -/
@[expose, nolint defsWithUnderscore]
def f8AlgebraMap : ZMod 2 →+* F8 where
  toFun c := ⟨c, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' c₁ c₂ := by ext <;> simp
  map_mul' c₁ c₂ := by ext <;> simp

@[nolint defsWithUnderscore]
instance instAlgebraZMod2F8 : Algebra (ZMod 2) F8 :=
  RingHom.toAlgebra f8AlgebraMap

@[simp] private lemma f8_smul_c0 (c : ZMod 2) (x : F8) : (c • x).c0 = c * x.c0 := by
  change (f8AlgebraMap c * x).c0 = c * x.c0
  simp [f8AlgebraMap]

@[simp] private lemma f8_smul_c1 (c : ZMod 2) (x : F8) : (c • x).c1 = c * x.c1 := by
  change (f8AlgebraMap c * x).c1 = c * x.c1
  simp [f8AlgebraMap]

@[simp] private lemma f8_smul_c2 (c : ZMod 2) (x : F8) : (c • x).c2 = c * x.c2 := by
  change (f8AlgebraMap c * x).c2 = c * x.c2
  simp [f8AlgebraMap]

/-- The generator $\theta \in \mathbb{F}_8 = \mathbb{F}_2[\theta]/(\theta^3 + \theta + 1)$. -/
@[expose, nolint defsWithUnderscore]
def f8Theta : F8 := ⟨0, 1, 0⟩

/-- In $\mathbb{F}_8$, $\theta^3 + \theta + 1 = 0$. -/
theorem f8Theta_cubed_add_theta_add_one :
    f8Theta ^ 3 + f8Theta + 1 = 0 := by decide

/-- The explicit ordered tuple $\gamma = g = (1, \theta, \theta^2) \in \mathbb{F}_8^3$. -/
@[expose, nolint defsWithUnderscore]
def f8Gamma : Fin 3 → F8 := ![1, f8Theta, f8Theta ^ 2]

theorem f8Gamma_def : f8Gamma = ![1, f8Theta, f8Theta ^ 2] := by rfl

/-- The $\mathbb{F}_2$-linear equivalence $\mathbb{F}_8 \simeq_{\mathbb{F}_2} \mathbb{F}_2^3$
with respect to $\gamma = (1, \theta, \theta^2)$. -/
@[nolint defsWithUnderscore]
def f8ReprEquiv : F8 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x.c0, x.c1, x.c2]
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by cases x; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- The ordered $\mathbb{F}_2$-basis $\gamma = (1, \theta, \theta^2)$ of $\mathbb{F}_8$, which also
serves as the evaluation vector $g = (1, \theta, \theta^2) \in \mathbb{F}_8^3$ in Example 13. -/
@[nolint defsWithUnderscore]
noncomputable def f8Basis : Module.Basis (Fin 3) (ZMod 2) F8 :=
  Module.Basis.ofRepr
    (f8ReprEquiv.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin 3)).symm)

@[simp]
theorem f8Basis_repr_apply (x : F8) (i : Fin 3) :
    f8Basis.repr x i = (![x.c0, x.c1, x.c2] : Fin 3 → ZMod 2) i := by rfl

@[simp] theorem f8Basis_zero : f8Basis 0 = 1 := by
  apply f8Basis.repr.injective; ext i; fin_cases i <;> simp [Module.Basis.repr_self]

@[simp] theorem f8Basis_one : f8Basis 1 = f8Theta := by
  apply f8Basis.repr.injective; ext i; fin_cases i <;> simp [Module.Basis.repr_self, f8Theta]

@[simp] theorem f8Basis_two : f8Basis 2 = f8Theta ^ 2 := by
  apply f8Basis.repr.injective; ext i; fin_cases i <;> simp [Module.Basis.repr_self, f8Theta, sq]

theorem f8Basis_eq_f8Gamma : (f8Basis : Fin 3 → F8) = f8Gamma := by
  ext i : 1; fin_cases i <;> simp [f8Gamma]

theorem f8Basis_linearIndependent : LinearIndependent (ZMod 2) f8Basis :=
  f8Basis.linearIndependent

/-! ### 2. The Matrix Gabidulin Code $\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, 2))$ -/

/-- Example 13: $\mathcal{C} := \Psi_\gamma(\mathrm{Gab}(g, 2)) \le \mathbb{F}_2^{3 \times 3}$
where $\gamma = g = (1, \theta, \theta^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def f8GabidulinC : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  matrixGabidulinCode f8Basis f8Basis 2

theorem f8GabidulinC_def : f8GabidulinC = matrixGabidulinCode f8Basis f8Basis 2 := by rfl

/-- Example 13: $\dim_{\mathbb{F}_2}(\mathcal{C}) = 6$. -/
theorem finrank_f8GabidulinC : Module.finrank (ZMod 2) f8GabidulinC = 6 := by
  rw [f8GabidulinC, finrank_matrixGabidulinCode f8Basis f8Basis_linearIndependent
    (by simp : 2 ≤ Fintype.card (Fin 3))]
  rfl

/-- Example 13: $d(\mathcal{C}) = 2$. -/
theorem minRankDist_f8GabidulinC :
    minRankDist (f8GabidulinC : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 2 := by
  simpa [f8GabidulinC] using
    minRankDist_matrixGabidulinCode f8Basis f8Basis_linearIndependent
      (by decide : 1 ≤ 2) (by simp : 2 ≤ Fintype.card (Fin 3))

/-- Example 13: Proposition 4 gives
$(\alpha_1(\mathcal{C}), \ldots, \alpha_6(\mathcal{C})) = (3, 3, 3, 2, 2, 2)$. -/
theorem subcodeDist_f8GabidulinC :
    (subcodeDist f8GabidulinC 1, subcodeDist f8GabidulinC 2, subcodeDist f8GabidulinC 3,
     subcodeDist f8GabidulinC 4, subcodeDist f8GabidulinC 5, subcodeDist f8GabidulinC 6) =
      (3, 3, 3, 2, 2, 2) := by
  have h (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ 6) :
      subcodeDist f8GabidulinC i = 3 - (i + 3 - 1) / 3 + 1 := by
    simpa [f8GabidulinC] using
      subcodeDist_matrixGabidulinCode f8Basis f8Basis_linearIndependent
        (by simp : 2 ≤ Fintype.card (Fin 3)) hi (by simpa using hle)
  rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 4 (by decide) (by decide),
    h 5 (by decide) (by decide), h 6 (by decide) (by decide)]

/-! ### 3. The Rank-1 Matrix $A = E_{11} = \Psi_\gamma(1, 0, 0) \notin \mathcal{C}$ -/

/-- Example 13: the matrix $A = E_{11} \in \mathbb{F}_2^{3 \times 3}$ having $1$ at entry $(0, 0)$
and $0$ elsewhere. -/
@[expose, nolint defsWithUnderscore]
def f8E11 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Example 13: the inverse image of $A = E_{11}$ under $\Psi_\gamma$ is $(1, 0, 0)$. -/
theorem basisCoordMatrix_single_zero :
    basisCoordMatrix f8Basis (![1, 0, 0] : Fin 3 → F8) = f8E11 := by
  ext i j
  change f8Basis.repr ((![1, 0, 0] : Fin 3 → F8) j) i = f8E11 i j
  rw [f8Basis_repr_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Example 13 (kernel-dimension argument): no $2$-linearized polynomial
$f(x) = a_0 x + a_1 x^2$ over $\mathbb{F}_8$ can satisfy $f(1) = 1$ and
$f(\theta) = f(\theta^2) = 0$, because $f$ is nonzero so $\dim_{\mathbb{F}_2}(\ker(f)) \le 1$,
whereas $\theta$ and $\theta^2$ are $\mathbb{F}_2$-linearly independent in $\ker(f)$. -/
theorem no_qPolyEval_two_theta_zero_one_one :
    ¬ ∃ f : Fin 2 → F8,
      qPolyEval (ZMod 2) f 1 = 1 ∧
      qPolyEval (ZMod 2) f f8Theta = 0 ∧
      qPolyEval (ZMod 2) f (f8Theta ^ 2) = 0 := by
  rintro ⟨f, hf1, hfθ, hfθ2⟩
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [qPolyEval_zero, LinearMap.zero_apply] at hf1
    exact zero_ne_one hf1
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (qPolyEval (ZMod 2) f)) ≤ 1 :=
    finrank_ker_qPolyEval_le (by decide : 1 ≤ 2) hf_ne
  let emb : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
  have hli : LinearIndependent (ZMod 2) (f8Basis ∘ emb) :=
    f8Basis_linearIndependent.comp emb emb.injective
  have hspan_le :
      Submodule.span (ZMod 2) (Set.range (f8Basis ∘ emb)) ≤
        LinearMap.ker (qPolyEval (ZMod 2) f) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    fin_cases i
    · simpa [emb] using hfθ
    · simpa [emb] using hfθ2
  have hdim_span :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (f8Basis ∘ emb))) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2_le_1 : 2 ≤ 1 :=
    hdim_span ▸ (Submodule.finrank_mono hspan_le).trans hker_le
  omega

/-- Example 13: $A = E_{11} \notin \mathcal{C}$. -/
theorem f8E11_notMem_f8GabidulinC : f8E11 ∉ f8GabidulinC := by
  intro hmem
  rw [f8GabidulinC, ← basisCoordMatrix_single_zero, mem_matrixGabidulinCode_iff] at hmem
  rcases hmem with ⟨x, hx, hEq⟩
  have hx_eq : x = ![1, 0, 0] := (basisCoordMatrixLinearEquiv f8Basis).injective hEq
  subst hx_eq
  rcases mem_gabidulinCode_iff.mp hx with ⟨f, hf⟩
  exact no_qPolyEval_two_theta_zero_one_one
    ⟨f, by simpa using hf 0, by simpa using hf 1, by simpa using hf 2⟩

theorem f8E11_ne_zero : f8E11 ≠ 0 := by decide

/-- Example 13: $\mathrm{rk}(E_{11}) = 1$. -/
theorem rank_f8E11 : f8E11.rank = 1 := by
  rw [← basisCoordMatrix_single_zero, rank_basisCoordMatrix, vectorRankWeight_def]
  have hrange : Set.range (![1, 0, 0] : Fin 3 → F8) = {0, (1 : F8)} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  rw [hrange, Submodule.span_insert_zero]
  exact finrank_span_singleton (one_ne_zero (α := F8))

/-- Example 13: $\langle E_{11} \rangle_{\mathbb{F}_2}$ has dimension $1$ and intersects
$\mathcal{C}$ trivially. -/
theorem disjoint_span_f8E11_f8GabidulinC :
    Disjoint (Submodule.span (ZMod 2) {f8E11}) f8GabidulinC := by
  rw [disjoint_iff_inf_le]
  rintro X ⟨hXspan, hXC⟩
  rcases Submodule.mem_span_singleton.mp hXspan with ⟨c, rfl⟩
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc0
    subst hc1
    rw [one_smul] at hXC
    exact (f8E11_notMem_f8GabidulinC hXC).elim

/-! ### 4. First Hyperplane $\mathcal{C}_0$ and $\mathcal{D}$ -/

/-- The $\mathbb{F}_2$-linear evaluation isomorphism $(\mathrm{Fin}\, 2 \to \mathbb{F}_8)
\to_{\mathbb{F}_2} \mathbb{F}_2^{3 \times 3}$ sending $f = (a_0, a_1)$ to
$\Psi_\gamma(\mathrm{ev}_g(a_0 x + a_1 x^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def f8GabidulinParamMap :
    (Fin 2 → F8) →ₗ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  (basisCoordMatrixLinearEquiv f8Basis).toLinearMap.comp
    ((gabidulinEvalMap (ZMod 2) f8Basis 2).restrictScalars (ZMod 2))

theorem f8GabidulinParamMap_injective : Function.Injective f8GabidulinParamMap := by
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  exact (basisCoordMatrixLinearEquiv f8Basis).injective.comp
    (gabidulinEvalMap_injective f8Basis_linearIndependent (by simp : 2 ≤ Fintype.card (Fin 3)))

theorem range_f8GabidulinParamMap :
    LinearMap.range f8GabidulinParamMap = f8GabidulinC := by
  rw [f8GabidulinC, matrixGabidulinCode_def, gabidulinCode_def, f8GabidulinParamMap,
    LinearMap.range_comp]
  rfl

private lemma finrank_map_f8GabidulinParamMap
    (S : Submodule (ZMod 2) (Fin 2 → F8)) :
    Module.finrank (ZMod 2) (S.map f8GabidulinParamMap) = Module.finrank (ZMod 2) S := by
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  have hrn := LinearMap.finrank_range_add_finrank_ker (f8GabidulinParamMap.comp S.subtype)
  have hrange : LinearMap.range (f8GabidulinParamMap.comp S.subtype) =
      S.map f8GabidulinParamMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker (f8GabidulinParamMap.comp S.subtype) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (f8GabidulinParamMap_injective.comp S.injective_subtype)
  rw [hrange, hker, finrank_bot, add_zero] at hrn
  exact hrn

/-- The linear functional $(a_0, a_1) \mapsto (a_1)_2$ on $\mathrm{Fin}\, 2 \to \mathbb{F}_8$ whose
kernel is $\mathcal{L}_0 = \{a_0 x + a_1 x^2 : a_0 \in \mathbb{F}_8,\ a_1 \in \langle 1, \theta
\rangle_{\mathbb{F}_2}\}$. -/
@[nolint defsWithUnderscore]
def f8L0Functional : (Fin 2 → F8) →ₗ[ZMod 2] ZMod 2 where
  toFun f := (f 1).c2
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

/-- Example 13: the $5$-dimensional $\mathbb{F}_2$-hyperplane
$\mathcal{C}_0 := \Psi_\gamma(\mathrm{ev}_g(\mathcal{L}_0)) \le \mathcal{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def f8CodeC0 : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  (LinearMap.ker f8L0Functional).map f8GabidulinParamMap

theorem f8CodeC0_le_f8GabidulinC : f8CodeC0 ≤ f8GabidulinC := by
  rw [f8CodeC0, ← range_f8GabidulinParamMap]
  exact LinearMap.map_le_range

/-- Example 13: $\dim_{\mathbb{F}_2}(\mathcal{C}_0) = 5$. -/
theorem finrank_f8CodeC0 : Module.finrank (ZMod 2) f8CodeC0 = 5 := by
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  rw [f8CodeC0, finrank_map_f8GabidulinParamMap]
  have hrn := LinearMap.finrank_range_add_finrank_ker f8L0Functional
  have hsurj : Function.Surjective f8L0Functional := fun c ↦
    ⟨![0, ⟨0, 0, c⟩], rfl⟩
  have hrange : LinearMap.range f8L0Functional = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdom : Module.finrank (ZMod 2) (Fin 2 → F8) = 6 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_eq_card_basis f8Basis, Fintype.card_fin]
  rw [hrange, finrank_top, Module.finrank_self, hdom] at hrn
  omega

/-- Example 13: $\mathcal{C}_0$ contains the $3$-dimensional matrix Gabidulin subcode
$\Psi_\gamma(\mathrm{Gab}(g, 1))$. -/
theorem matrixGabidulinCode_one_le_f8CodeC0 :
    matrixGabidulinCode f8Basis f8Basis 1 ≤ f8CodeC0 := by
  rintro X hX
  rcases mem_matrixGabidulinCode_iff.mp hX with ⟨x, ⟨f₀, rfl⟩, rfl⟩
  refine ⟨![f₀ 0, 0], rfl, ?_⟩
  change basisCoordMatrix f8Basis (gabidulinEvalMap (ZMod 2) f8Basis 2 ![f₀ 0, 0]) =
    basisCoordMatrix f8Basis (gabidulinEvalMap (ZMod 2) f8Basis 1 f₀)
  congr 1
  ext j : 1
  change qPolyEval (ZMod 2) ![f₀ 0, 0] (f8Basis j) = qPolyEval (ZMod 2) f₀ (f8Basis j)
  rw [qPolyEval_apply, qPolyEval_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp

/-- Example 13: $\mathcal{D} := \mathcal{C}_0 \oplus \langle E_{11} \rangle_{\mathbb{F}_2}$. -/
@[nolint defsWithUnderscore]
noncomputable def f8CodeD : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  f8CodeC0 ⊔ Submodule.span (ZMod 2) {f8E11}

/-- Example 13: explicit `AddRemoveDecomposition` witnessing
$\mathcal{D} = \mathcal{C}_0 \oplus \langle E_{11} \rangle_{\mathbb{F}_2} \in
\mathrm{AddRemove}(\mathcal{C}, 1, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def f8AddRemoveD :
    AddRemoveDecomposition f8GabidulinC f8CodeD 1 1 where
  Cs := f8CodeC0
  A := Submodule.span (ZMod 2) {f8E11}
  Cs_le_C := f8CodeC0_le_f8GabidulinC
  finrank_Cs_add_ls := by rw [finrank_f8CodeC0, finrank_f8GabidulinC]
  finrank_A := finrank_span_singleton f8E11_ne_zero
  disjoint_A_C := disjoint_span_f8E11_f8GabidulinC
  sup_eq_D := rfl

theorem f8CodeD_inAddRemove : InAddRemove f8GabidulinC 1 1 f8CodeD :=
  ⟨f8AddRemoveD⟩

/-- Example 13: $\dim_{\mathbb{F}_2}(\mathcal{D}) = 6$. -/
theorem finrank_f8CodeD : Module.finrank (ZMod 2) f8CodeD = 6 := by
  rw [f8AddRemoveD.finrank_D, finrank_f8GabidulinC]

/-- Example 13: since $E_{11} \in \mathcal{D}$ has rank $1$, $d(\mathcal{D}) = 1$. -/
theorem minRankDist_f8CodeD :
    minRankDist (f8CodeD : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 1 := by
  have hD_ne : f8CodeD ≠ ⊥ := by
    intro hbot
    have hdim := finrank_f8CodeD
    rw [hbot, finrank_bot] at hdim
    omega
  apply le_antisymm
  · have hmem : f8E11 ∈ f8CodeD :=
      (le_sup_right : Submodule.span (ZMod 2) {f8E11} ≤ f8CodeD)
        (Submodule.mem_span_singleton_self f8E11)
    exact (minRankDist_le_rank_of_mem hmem f8E11_ne_zero).trans_eq rank_f8E11
  · exact minRankDist_pos_of_ne_bot hD_ne

/-- **Example 13 (First Hyperplane $\mathcal{D}$)**:
$(\alpha_1(\mathcal{D}), \ldots, \alpha_6(\mathcal{D})) = (3, 3, 3, 2, 2, 1)$. -/
theorem subcodeDist_f8CodeD :
    (subcodeDist f8CodeD 1,
     subcodeDist f8CodeD 2,
     subcodeDist f8CodeD 3,
     subcodeDist f8CodeD 4,
     subcodeDist f8CodeD 5,
     subcodeDist f8CodeD 6) = (3, 3, 3, 2, 2, 1) := by
  have hκn : 2 ≤ Fintype.card (Fin 3) := by simp
  have h1 : subcodeDist f8CodeD 1 = 3 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeD_inAddRemove (a := 1) (t := 1) (by decide) (by decide) (by simp) (by simp)
  have h2 : subcodeDist f8CodeD 2 = 3 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeD_inAddRemove (a := 1) (t := 2) (by decide) (by decide) (by simp) (by simp)
  have h4 : subcodeDist f8CodeD 4 = 2 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeD_inAddRemove (a := 2) (t := 1) (by decide) (by decide) (by simp) (by simp)
  have h5 : subcodeDist f8CodeD 5 = 2 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeD_inAddRemove (a := 2) (t := 2) (by decide) (by decide) (by simp) (by simp)
  have h6 : subcodeDist f8CodeD 6 = 1 := by
    rw [← finrank_f8CodeD, subcodeDist_finrank_self, minRankDist_f8CodeD]
  have h3 : subcodeDist f8CodeD 3 = 3 := by
    apply le_antisymm
    · simpa using subcodeDist_gabidulin_addRemove_upper f8Basis f8Basis_linearIndependent hκn
        f8CodeD_inAddRemove (i := 3) (by decide) (by simp)
    · let C₁ := matrixGabidulinCode f8Basis f8Basis 1
      have hC₁_le : C₁ ≤ f8CodeD :=
        matrixGabidulinCode_one_le_f8CodeC0.trans le_sup_left
      have hdimC₁ : Module.finrank (ZMod 2) C₁ = 3 := by
        rw [finrank_matrixGabidulinCode f8Basis f8Basis_linearIndependent
          (by simp : 1 ≤ Fintype.card (Fin 3))]
        rfl
      have hdC₁ : minRankDist (C₁ : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 3 := by
        simpa [C₁] using minRankDist_matrixGabidulinCode f8Basis f8Basis_linearIndependent
          le_rfl (by simp : 1 ≤ Fintype.card (Fin 3))
      have hle := minRankDist_le_subcodeDist_of_finrank_eq hC₁_le hdimC₁
      rwa [hdC₁] at hle
  rw [h1, h2, h3, h4, h5, h6]

/-! ### 5. Second Hyperplane $\mathcal{C}_0'$ and $\mathcal{D}'$ -/

/-- The linear functional $(a_0, a_1) \mapsto (a_0)_0 - (a_1)_0$ on $\mathrm{Fin}\, 2 \to
\mathbb{F}_8$ whose kernel is $\mathcal{L}_0' = \{a_0 x + a_1 x^2 : (a_0)_0 = (a_1)_0\}$. -/
@[nolint defsWithUnderscore]
def f8L0PrimeFunctional : (Fin 2 → F8) →ₗ[ZMod 2] ZMod 2 where
  toFun f := (f 0).c0 - (f 1).c0
  map_add' f₁ f₂ := by
    change ((f₁ 0).c0 + (f₂ 0).c0) - ((f₁ 1).c0 + (f₂ 1).c0) =
      ((f₁ 0).c0 - (f₁ 1).c0) + ((f₂ 0).c0 - (f₂ 1).c0)
    ring
  map_smul' c f := by
    simp [smul_eq_mul, mul_sub]

/-- Example 13: the second $5$-dimensional $\mathbb{F}_2$-hyperplane
$\mathcal{C}_0' := \Psi_\gamma(\mathrm{ev}_g(\mathcal{L}_0')) \le \mathcal{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def f8CodeC0Prime : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  (LinearMap.ker f8L0PrimeFunctional).map f8GabidulinParamMap

theorem f8CodeC0Prime_le_f8GabidulinC : f8CodeC0Prime ≤ f8GabidulinC := by
  rw [f8CodeC0Prime, ← range_f8GabidulinParamMap]
  exact LinearMap.map_le_range

/-- Example 13: $\dim_{\mathbb{F}_2}(\mathcal{C}_0') = 5$. -/
theorem finrank_f8CodeC0Prime : Module.finrank (ZMod 2) f8CodeC0Prime = 5 := by
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  rw [f8CodeC0Prime, finrank_map_f8GabidulinParamMap]
  have hrn := LinearMap.finrank_range_add_finrank_ker f8L0PrimeFunctional
  have hsurj : Function.Surjective f8L0PrimeFunctional := fun c ↦
    ⟨![⟨c, 0, 0⟩, 0], sub_zero c⟩
  have hrange : LinearMap.range f8L0PrimeFunctional = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdom : Module.finrank (ZMod 2) (Fin 2 → F8) = 6 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_eq_card_basis f8Basis, Fintype.card_fin]
  rw [hrange, finrank_top, Module.finrank_self, hdom] at hrn
  omega

/-- Example 13: $\mathcal{D}' := \mathcal{C}_0' \oplus \langle E_{11} \rangle_{\mathbb{F}_2}$. -/
@[nolint defsWithUnderscore]
noncomputable def f8CodeDPrime : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {f8E11}

/-- Example 13: explicit `AddRemoveDecomposition` witnessing
$\mathcal{D}' = \mathcal{C}_0' \oplus \langle E_{11} \rangle_{\mathbb{F}_2} \in
\mathrm{AddRemove}(\mathcal{C}, 1, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def f8AddRemoveDPrime :
    AddRemoveDecomposition f8GabidulinC f8CodeDPrime 1 1 where
  Cs := f8CodeC0Prime
  A := Submodule.span (ZMod 2) {f8E11}
  Cs_le_C := f8CodeC0Prime_le_f8GabidulinC
  finrank_Cs_add_ls := by rw [finrank_f8CodeC0Prime, finrank_f8GabidulinC]
  finrank_A := finrank_span_singleton f8E11_ne_zero
  disjoint_A_C := disjoint_span_f8E11_f8GabidulinC
  sup_eq_D := rfl

theorem f8CodeDPrime_inAddRemove : InAddRemove f8GabidulinC 1 1 f8CodeDPrime :=
  ⟨f8AddRemoveDPrime⟩

/-- Example 13: $\dim_{\mathbb{F}_2}(\mathcal{D}') = 6$. -/
theorem finrank_f8CodeDPrime : Module.finrank (ZMod 2) f8CodeDPrime = 6 := by
  rw [f8AddRemoveDPrime.finrank_D, finrank_f8GabidulinC]

/-- Example 13: $d(\mathcal{D}') = 1$. -/
theorem minRankDist_f8CodeDPrime :
    minRankDist (f8CodeDPrime : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 1 := by
  have hD_ne : f8CodeDPrime ≠ ⊥ := by
    intro hbot
    have hdim := finrank_f8CodeDPrime
    rw [hbot, finrank_bot] at hdim
    omega
  apply le_antisymm
  · have hmem : f8E11 ∈ f8CodeDPrime :=
      (le_sup_right : Submodule.span (ZMod 2) {f8E11} ≤ f8CodeDPrime)
        (Submodule.mem_span_singleton_self f8E11)
    exact (minRankDist_le_rank_of_mem hmem f8E11_ne_zero).trans_eq rank_f8E11
  · exact minRankDist_pos_of_ne_bot hD_ne

/-- Explicit computable matrix $\Psi_\gamma(\mathrm{ev}_g(a_0 x + a_1 x^2)) + c E_{11}$ in
$\mathbb{F}_2^{3 \times 3}$. -/
@[expose, nolint defsWithUnderscore]
def f8DPrimeExplicit (f : Fin 2 → F8) (c : ZMod 2) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of (fun i j : Fin 3 ↦
    let y : F8 := f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j)
    (![y.c0, y.c1, y.c2] : Fin 3 → ZMod 2) i) + c • f8E11

theorem f8DPrimeExplicit_def (f : Fin 2 → F8) (c : ZMod 2) :
    f8DPrimeExplicit f c =
      Matrix.of (fun i j : Fin 3 ↦
        let y : F8 := f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j)
        (![y.c0, y.c1, y.c2] : Fin 3 → ZMod 2) i) + c • f8E11 := by rfl

theorem f8GabidulinParamMap_apply (f : Fin 2 → F8) (i j : Fin 3) :
    f8GabidulinParamMap f i j = f8Basis.repr (qPolyEval (ZMod 2) f (f8Basis j)) i := by
  rfl

theorem mem_f8CodeC0Prime_iff {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} :
    M ∈ f8CodeC0Prime ↔
      ∃ f : Fin 2 → F8, (f 0).c0 = (f 1).c0 ∧ f8GabidulinParamMap f = M := by
  rw [f8CodeC0Prime, Submodule.mem_map]
  constructor
  · rintro ⟨f, hfker, rfl⟩
    exact ⟨f, sub_eq_zero.mp (LinearMap.mem_ker.mp hfker), rfl⟩
  · rintro ⟨f, hf0, rfl⟩
    exact ⟨f, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hf0), rfl⟩

private lemma f8GabidulinParamMap_eq_explicit (f : Fin 2 → F8) :
    f8GabidulinParamMap f =
      Matrix.of (fun i j : Fin 3 ↦
        let y : F8 := f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j)
        (![y.c0, y.c1, y.c2] : Fin 3 → ZMod 2) i) := by
  ext i j
  change f8Basis.repr (qPolyEval (ZMod 2) f (f8Basis j)) i = _
  have heval : qPolyEval (ZMod 2) f (f8Basis j) =
      f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j) := by
    rw [qPolyEval_apply, Fin.sum_univ_two, f8Basis_eq_f8Gamma]
    simp [sq]
  rw [heval, f8Basis_repr_apply]
  rfl

private lemma mem_f8CodeDPrime_iff_explicit {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} :
    M ∈ f8CodeDPrime ↔
      ∃ f : Fin 2 → F8, ∃ c : ZMod 2,
        (f 0).c0 = (f 1).c0 ∧ f8DPrimeExplicit f c = M := by
  rw [f8CodeDPrime, Submodule.mem_sup]
  constructor
  · rintro ⟨S, hS, A, hA, rfl⟩
    rcases Submodule.mem_map.mp hS with ⟨f, hfker, rfl⟩
    rcases Submodule.mem_span_singleton.mp hA with ⟨c, rfl⟩
    have hf0 : (f 0).c0 = (f 1).c0 := sub_eq_zero.mp (LinearMap.mem_ker.mp hfker)
    exact ⟨f, c, hf0, by rw [f8DPrimeExplicit, f8GabidulinParamMap_eq_explicit]⟩
  · rintro ⟨f, c, hf0, rfl⟩
    refine ⟨f8GabidulinParamMap f, Submodule.mem_map.mpr ⟨f, ?_, rfl⟩,
      c • f8E11, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
    · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hf0)
    · rw [f8DPrimeExplicit, f8GabidulinParamMap_eq_explicit]

/-- Matrix in $\mathcal{D}'$ with first column $(1, 0, 0)^{\mathsf T}$ parameterized by
$x = f(0) \in \mathbb{F}_8$. -/
@[expose, nolint defsWithUnderscore]
def f8DPrimeCol0_e0 (x : F8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  f8DPrimeExplicit ![x, x] 1

/-- Matrix in $\mathcal{D}'$ with first column $(0, 1, 0)^{\mathsf T}$ parameterized by
$x = f(0) \in \mathbb{F}_8$. -/
@[expose, nolint defsWithUnderscore]
def f8DPrimeCol0_e1 (x : F8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  f8DPrimeExplicit ![x, x + f8Theta] 0

theorem f8DPrimeCol0_e1_def (x : F8) :
    f8DPrimeCol0_e1 x = f8DPrimeExplicit ![x, x + f8Theta] 0 := by rfl

/-- Matrix in $\mathcal{D}'$ with first column $(0, 0, 1)^{\mathsf T}$ parameterized by
$x = f(0) \in \mathbb{F}_8$. -/
@[expose, nolint defsWithUnderscore]
def f8DPrimeCol0_e2 (x : F8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  f8DPrimeExplicit ![x, x + f8Theta ^ 2] 0

theorem f8DPrimeCol0_e2_def (x : F8) :
    f8DPrimeCol0_e2 x = f8DPrimeExplicit ![x, x + f8Theta ^ 2] 0 := by rfl

private lemma f8DPrimeExplicit_col0_eq_e0_iff (f : Fin 2 → F8) (c : ZMod 2)
    (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8DPrimeExplicit f c).mulVec (![1, 0, 0]) = ![1, 0, 0]) :
    f8DPrimeExplicit f c = f8DPrimeCol0_e0 (f 0) := by revert f c; decide

private lemma f8DPrimeExplicit_col0_eq_e1_iff (f : Fin 2 → F8) (c : ZMod 2)
    (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8DPrimeExplicit f c).mulVec (![1, 0, 0]) = ![0, 1, 0]) :
    f8DPrimeExplicit f c = f8DPrimeCol0_e1 (f 0) := by revert f c; decide

private lemma f8DPrimeExplicit_col0_eq_e2_iff (f : Fin 2 → F8) (c : ZMod 2)
    (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8DPrimeExplicit f c).mulVec (![1, 0, 0]) = ![0, 0, 1]) :
    f8DPrimeExplicit f c = f8DPrimeCol0_e2 (f 0) := by revert f c; decide

/-- Exhaustive verification over the $8^3 = 512$ triples $(x_0, x_1, x_2) \in \mathbb{F}_8^3$:
for every triple of matrices in $\mathcal{D}'$ with first columns $e_0, e_1, e_2$, some nonzero
$\mathbb{F}_2$-linear combination has a nonzero kernel vector $u \in \mathbb{F}_2^3 \setminus \{0\}$
(and therefore rank at most $2$). -/
private lemma exists_singular_comb_f8DPrime :
    ∀ x₀ x₁ x₂ : F8, ∃ v : Fin 3 → ZMod 2, v ≠ 0 ∧ ∃ u : Fin 3 → ZMod 2, u ≠ 0 ∧
      (v 0 • f8DPrimeCol0_e0 x₀ + v 1 • f8DPrimeCol0_e1 x₁ +
        v 2 • f8DPrimeCol0_e2 x₂).mulVec u = 0 := by decide

private lemma mulVec_ne_zero_of_rank_ge_three
    {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hrk : 3 ≤ M.rank)
    {u : Fin 3 → ZMod 2} (hu : u ≠ 0) : M.mulVec u ≠ 0 := by
  intro hmul
  have hker : u ∈ LinearMap.ker M.mulVecLin := LinearMap.mem_ker.mpr hmul
  have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hker
    exact hu hker
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 3 at hrn
  omega

/-- Example 13: $\mathcal{D}' = \mathcal{C}_0' \oplus \langle E_{11} \rangle_{\mathbb{F}_2}$
contains no $3$-dimensional subcode of minimum rank distance $3$. -/
theorem no_three_dim_dist_three_subcode_in_f8CodeDPrime :
    ¬ ∃ E ≤ f8CodeDPrime, Module.finrank (ZMod 2) E = 3 ∧
      3 ≤ minRankDist (E : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
  rintro ⟨E, hED, hdimE, hdE⟩
  let π₀ : E →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun M ↦ M.1.mulVec (![1, 0, 0])
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁.1 M₂.1 (![1, 0, 0])
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M.1 (![1, 0, 0]) }
  have hπ_inj : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨M, hME⟩ h0
    apply Subtype.ext
    by_contra hMne
    have hrk : 3 ≤ M.rank := hdE.trans (minRankDist_le_rank_of_mem hME hMne)
    exact mulVec_ne_zero_of_rank_ge_three hrk (by decide : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0) h0
  have hdim_eq : Module.finrank (ZMod 2) E = Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [hdimE, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hπ_surj : Function.Surjective π₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hπ_inj
  obtain ⟨⟨M₀, hM₀E⟩, hM₀⟩ := hπ_surj (![1, 0, 0])
  obtain ⟨⟨M₁, hM₁E⟩, hM₁⟩ := hπ_surj (![0, 1, 0])
  obtain ⟨⟨M₂, hM₂E⟩, hM₂⟩ := hπ_surj (![0, 0, 1])
  rcases mem_f8CodeDPrime_iff_explicit.mp (hED hM₀E) with ⟨f₀, c₀, hf₀, rfl⟩
  rcases mem_f8CodeDPrime_iff_explicit.mp (hED hM₁E) with ⟨f₁, c₁, hf₁, rfl⟩
  rcases mem_f8CodeDPrime_iff_explicit.mp (hED hM₂E) with ⟨f₂, c₂, hf₂, rfl⟩
  have hEq₀ := f8DPrimeExplicit_col0_eq_e0_iff f₀ c₀ hf₀ hM₀
  have hEq₁ := f8DPrimeExplicit_col0_eq_e1_iff f₁ c₁ hf₁ hM₁
  have hEq₂ := f8DPrimeExplicit_col0_eq_e2_iff f₂ c₂ hf₂ hM₂
  obtain ⟨v, hv_ne, u, hu_ne, hmul0⟩ :=
    exists_singular_comb_f8DPrime (f₀ 0) (f₁ 0) (f₂ 0)
  let Mv : E :=
    v 0 • ⟨f8DPrimeExplicit f₀ c₀, hM₀E⟩ +
      v 1 • ⟨f8DPrimeExplicit f₁ c₁, hM₁E⟩ +
      v 2 • ⟨f8DPrimeExplicit f₂ c₂, hM₂E⟩
  have hMv_col : π₀ Mv = v := by
    change π₀ (v 0 • _ + v 1 • _ + v 2 • _) = v
    rw [map_add, map_add, map_smul, map_smul, map_smul, hM₀, hM₁, hM₂]
    ext i; fin_cases i <;> simp
  have hMv_ne : (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)) ≠ 0 := by
    intro h0
    have hMv0 : Mv = 0 := Subtype.ext h0
    rw [hMv0, map_zero] at hMv_col
    exact hv_ne hMv_col.symm
  have hMv_rk : 3 ≤ (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)).rank :=
    hdE.trans (minRankDist_le_rank_of_mem Mv.2 hMv_ne)
  have hMv_val : (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
      v 0 • f8DPrimeCol0_e0 (f₀ 0) + v 1 • f8DPrimeCol0_e1 (f₁ 0) +
        v 2 • f8DPrimeCol0_e2 (f₂ 0) := by
    change v 0 • f8DPrimeExplicit f₀ c₀ + v 1 • f8DPrimeExplicit f₁ c₁ +
      v 2 • f8DPrimeExplicit f₂ c₂ = _
    rw [hEq₀, hEq₁, hEq₂]
  rw [← hMv_val] at hmul0
  exact mulVec_ne_zero_of_rank_ge_three hMv_rk hu_ne hmul0

/-- Example 13: $\alpha_3(\mathcal{D}') = 2$. -/
theorem subcodeDist_f8CodeDPrime_three : subcodeDist f8CodeDPrime 3 = 2 := by
  have hκn : 2 ≤ Fintype.card (Fin 3) := by simp
  have hcases : subcodeDist f8CodeDPrime 3 = 3 ∨ subcodeDist f8CodeDPrime 3 = 2 := by
    simpa using cor_blocks_exceptional f8Basis f8Basis_linearIndependent hκn
      (by simp : 1 < Fintype.card (Fin 3)) f8CodeDPrime_inAddRemove
      (a := 1) (t := 3) (by decide) (by simp) (by simp) (by simp)
  rcases hcases with h3 | h2
  · exfalso
    have hle : 3 ≤ Module.finrank (ZMod 2) f8CodeDPrime := by rw [finrank_f8CodeDPrime]; decide
    obtain ⟨E, hED, hdimE, hdE⟩ := exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hle
    exact no_three_dim_dist_three_subcode_in_f8CodeDPrime ⟨E, hED, hdimE, by omega⟩
  · exact h2

/-- Example 13: $\mathcal{C}_0'$ contains no $3$-dimensional subcode of minimum distance $3$, and
$\alpha_3(\mathcal{C}_0') = 2$. -/
theorem subcodeDist_f8CodeC0Prime_three : subcodeDist f8CodeC0Prime 3 = 2 := by
  apply le_antisymm
  · exact (subcodeDist_mono_subcode le_sup_left 3).trans_eq subcodeDist_f8CodeDPrime_three
  · have hlow := subcodeDist_Cs_ge_subcodeDist_C f8AddRemoveDPrime (i := 3)
      (by decide) (by rw [finrank_f8GabidulinC]; decide)
    have hC4 : subcodeDist f8GabidulinC 4 = 2 :=
      congrArg (fun p ↦ p.2.2.2.1) subcodeDist_f8GabidulinC
    rwa [hC4] at hlow

/-- **Example 13 (Second Hyperplane $\mathcal{D}'$)**:
$(\alpha_1(\mathcal{D}'), \ldots, \alpha_6(\mathcal{D}')) = (3, 3, 2, 2, 2, 1)$, so the smaller
value $n - a = 2$ in Case 2 of Corollary 9 is attained. -/
theorem subcodeDist_f8CodeDPrime :
    (subcodeDist f8CodeDPrime 1, subcodeDist f8CodeDPrime 2, subcodeDist f8CodeDPrime 3,
     subcodeDist f8CodeDPrime 4, subcodeDist f8CodeDPrime 5, subcodeDist f8CodeDPrime 6) =
      (3, 3, 2, 2, 2, 1) := by
  have hκn : 2 ≤ Fintype.card (Fin 3) := by simp
  have h1 : subcodeDist f8CodeDPrime 1 = 3 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeDPrime_inAddRemove (a := 1) (t := 1) (by decide) (by decide) (by simp) (by simp)
  have h2 : subcodeDist f8CodeDPrime 2 = 3 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeDPrime_inAddRemove (a := 1) (t := 2) (by decide) (by decide) (by simp) (by simp)
  have h4 : subcodeDist f8CodeDPrime 4 = 2 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeDPrime_inAddRemove (a := 2) (t := 1) (by decide) (by decide) (by simp) (by simp)
  have h5 : subcodeDist f8CodeDPrime 5 = 2 := by
    simpa using cor_blocks_preserved f8Basis f8Basis_linearIndependent hκn
      f8CodeDPrime_inAddRemove (a := 2) (t := 2) (by decide) (by decide) (by simp) (by simp)
  have h6 : subcodeDist f8CodeDPrime 6 = 1 := by
    rw [← finrank_f8CodeDPrime, subcodeDist_finrank_self, minRankDist_f8CodeDPrime]
  rw [h1, h2, subcodeDist_f8CodeDPrime_three, h4, h5, h6]

end Papers.arxiv_2610_03460
