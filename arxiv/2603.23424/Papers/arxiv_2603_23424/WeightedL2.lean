module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.Hessian
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.OperatorIdeal.FiniteRank
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Canonical Sequence Space, Weighted Hilbert Space `\mathcal{H}_\beta`, and Subcritical Weights

This module sets up the sequence Hilbert space carriers and uniform subcritical weight bounds
from Subsection `\ref{subsec:gram-operators}` (`sections/regime-i.tex`) of Oleg Alekseev,
*Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* The canonical sequence Hilbert space `L2Nat := lp (fun _ : ℕ ↦ ℂ) 2` with its standard
  orthonormal basis `l2Basis`, infinite dimensionality `not_finiteDimensional_L2Nat`, and the
  compactness bridge `isCompactOperator_of_isHilbertSchmidt`.
* The renormalization weights `blockWeight` (`w_j = p_j^{3/2 + β} M^{p_j}`, `\eqref{eq:weights}`)
  and weighted Hilbert space `WeightedL2` (`\mathcal{H}_\beta`, `\eqref{eq:weighted-Hilbert}`)
  equipped with the unitary diagonal scaling equivalence `weightedUnitary`
  (`\label{def:weighted-conj}`).
* The uniform Stirling binomial bound `choose_add_mul_uniform_bound`
  (`\eqref{eq:binom-uniform-bound}`) and the uniform subcritical Gram-weight estimate
  `gramWeight_subcrit_uniform_bound` (`\eqref{eq:sigma-subcritical-bound}`).
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Canonical `ℓ²(ℕ₀; ℂ)` space and standard basis -/

/-- Canonical sequence Hilbert space `ℓ²(ℕ₀; ℂ)`. -/
abbrev L2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard orthonormal sequence `j ↦ lp.single 2 j (1 : ℂ)` in `L2Nat`. -/
lemma orthonormal_l2Single :
    Orthonormal ℂ (fun j : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) := by
  refine ⟨fun k ↦ by simp, fun {m n} hmn ↦ ?_⟩
  change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ), lp.single 2 n (1 : ℂ)⟫_ℂ = 0
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases hkm : k = m
  · subst hkm; simp [lp.single_apply, Ne.symm hmn]
  · simp [lp.single_apply, hkm]

/-- Density of the span of the standard basis vectors in `L2Nat`. -/
lemma span_l2Single_dense :
    (⊤ : Submodule ℂ L2Nat) ≤
      (Submodule.span ℂ
        (Set.range fun j : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ))).topologicalClosure := by
  intro x _
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) ?_
  refine Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  rw [show lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (x j) =
      x j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) by
    rw [← lp.single_smul, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Standard orthonormal Hilbert basis `(e_j)_{j ≥ 0}` of `ℓ²(ℕ₀; ℂ)`. -/
def l2Basis : HilbertBasis ℕ ℂ L2Nat :=
  HilbertBasis.mk orthonormal_l2Single span_l2Single_dense

@[simp]
theorem l2Basis_apply (j : ℕ) :
    l2Basis j = lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) := by
  simp [l2Basis]

@[simp]
theorem l2Basis_repr_apply (x : L2Nat) (j : ℕ) :
    l2Basis.repr x j = x j := by
  rw [l2Basis.repr_apply_apply, l2Basis_apply, lp.inner_eq_tsum,
    tsum_eq_single j (fun k hkj ↦ by simp [lp.single_apply, hkj])]
  simp [lp.single_apply]

/-- `L2Nat` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_L2Nat : ¬ FiniteDimensional ℂ L2Nat :=
  lp.not_finiteDimensional_l2_nat_complex

/-- Any Hilbert--Schmidt operator between complete complex Hilbert spaces is compact. -/
theorem isCompactOperator_of_isHilbertSchmidt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : T.IsHilbertSchmidt) : IsCompactOperator T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  have hmem := hT.memℓp_apply b
  rw [← b.columnOperator_mk T hmem]
  exact b.isCompactOperator_columnOperator ⟨fun i ↦ T (b i), hmem⟩

/-! ### Diagonal renormalization weights and `\mathcal{H}_β` (`\label{def:weighted-conj}`) -/

/-- Renormalization weights `w_j := p_j^{3/2 + β} M^{p_j}` (`\eqref{eq:weights}`), where
`p_j = blockIndex s q j = q + j * s`. -/
def blockWeight (s q : ℕ) (β : ℝ) (j : ℕ) : ℝ :=
  ((blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β)) * MVal s ^ blockIndex s q j

theorem blockWeight_def (s q : ℕ) (β : ℝ) (j : ℕ) :
    blockWeight s q β j =
      ((blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β)) * MVal s ^ blockIndex s q j :=
  rfl

theorem blockWeight_pos {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) (β : ℝ) (j : ℕ) :
    0 < blockWeight s q β j := by
  have hp : 0 < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr (blockIndex_pos s hq j)
  have hM := MVal_pos hs
  rw [blockWeight_def]
  positivity

theorem blockWeight_ne_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) (β : ℝ) (j : ℕ) :
    blockWeight s q β j ≠ 0 :=
  (blockWeight_pos hs hq β j).ne'

theorem blockWeight_sq {s q : ℕ} (β : ℝ) (j : ℕ) :
    blockWeight s q β j ^ 2 =
      ((blockIndex s q j : ℝ) ^ (3 + 2 * β)) * MVal s ^ (2 * blockIndex s q j) := by
  have hp : (0 : ℝ) ≤ (blockIndex s q j : ℝ) := Nat.cast_nonneg _
  have hpow : (((blockIndex s q j : ℝ) ^ ((3 : ℝ) / 2 + β))) ^ 2 =
      (blockIndex s q j : ℝ) ^ (3 + 2 * β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp]
    ring_nf
  rw [blockWeight_def, mul_pow, hpow, ← pow_mul, mul_comm (blockIndex s q j) 2]

/-- Weighted Hilbert space `\mathcal{H}_β` (`\eqref{eq:weighted-Hilbert}`) of complex sequences
`x = (x_j)_{j ≥ 0}` with `∑_{j ≥ 0} |x_j|^2 w_j^2 < ∞`. -/
@[ext]
structure WeightedL2 (s q : ℕ) (hs : 2 ≤ s) (hq : 1 ≤ q) (β : ℝ) where
  /-- Underlying complex-valued sequence `ℕ → ℂ`. -/
  toFun : ℕ → ℂ
  mem : Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * toFun j) 2

namespace WeightedL2

variable {s q : ℕ} {hs : 2 ≤ s} {hq : 1 ≤ q} {β : ℝ}

instance : CoeFun (WeightedL2 s q hs hq β) (fun _ ↦ ℕ → ℂ) := ⟨WeightedL2.toFun⟩

/-- Map `WeightedL2` into `L2Nat` (`\mathcal W` at the carrier level). -/
def toL2 (x : WeightedL2 s q hs hq β) : L2Nat :=
  ⟨fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * x j, x.mem⟩

@[simp]
theorem toL2_apply (x : WeightedL2 s q hs hq β) (j : ℕ) :
    x.toL2 j = ((blockWeight s q β j : ℝ) : ℂ) * x j :=
  rfl

theorem toL2_injective :
    Function.Injective (toL2 (s := s) (q := q) (hs := hs) (hq := hq) (β := β)) := by
  intro x y hxy
  ext j
  have hj := congrArg (fun f : L2Nat ↦ f j) hxy
  simp only [toL2_apply] at hj
  have hw : ((blockWeight s q β j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq β j)
  exact mul_left_cancel₀ hw hj

lemma zero_memℓp :
    Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * (0 : ℕ → ℂ) j) 2 := by
  have h : Memℓp (0 : ℕ → ℂ) 2 := _root_.zero_memℓp
  convert h using 1
  funext j
  simp

lemma add_memℓp (x y : WeightedL2 s q hs hq β) :
    Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * (x.toFun j + y.toFun j)) 2 := by
  have h : Memℓp (⇑(x.toL2 + y.toL2)) 2 := lp.memℓp (x.toL2 + y.toL2)
  convert h using 1
  funext j
  simp [toL2_apply, mul_add]

lemma neg_memℓp (x : WeightedL2 s q hs hq β) :
    Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * (-x.toFun j)) 2 := by
  have h : Memℓp (⇑(-x.toL2)) 2 := lp.memℓp (-x.toL2)
  convert h using 1
  funext j
  simp [toL2_apply]

lemma smul_memℓp (c : ℂ) (x : WeightedL2 s q hs hq β) :
    Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) * (c * x.toFun j)) 2 := by
  have h : Memℓp (⇑(c • x.toL2)) 2 := lp.memℓp (c • x.toL2)
  convert h using 1
  funext j
  simp [toL2_apply, mul_left_comm]

instance : Zero (WeightedL2 s q hs hq β) := ⟨⟨0, zero_memℓp⟩⟩
instance : Add (WeightedL2 s q hs hq β) := ⟨fun x y ↦ ⟨x.toFun + y.toFun, add_memℓp x y⟩⟩
instance : Neg (WeightedL2 s q hs hq β) := ⟨fun x ↦ ⟨-x.toFun, neg_memℓp x⟩⟩
instance : Sub (WeightedL2 s q hs hq β) := ⟨fun x y ↦ x + -y⟩
instance : SMul ℂ (WeightedL2 s q hs hq β) := ⟨fun c x ↦ ⟨c • x.toFun, smul_memℓp c x⟩⟩

@[simp] theorem zero_apply (j : ℕ) : (0 : WeightedL2 s q hs hq β) j = 0 := rfl
@[simp] theorem add_apply (x y : WeightedL2 s q hs hq β) (j : ℕ) :
    (x + y) j = x j + y j := rfl
@[simp] theorem neg_apply (x : WeightedL2 s q hs hq β) (j : ℕ) : (-x) j = -x j := rfl
@[simp] theorem sub_apply (x y : WeightedL2 s q hs hq β) (j : ℕ) :
    (x - y) j = x j - y j := rfl
@[simp] theorem smul_apply (c : ℂ) (x : WeightedL2 s q hs hq β) (j : ℕ) :
    (c • x) j = c * x j := rfl

instance : AddCommGroup (WeightedL2 s q hs hq β) where
  add := (· + ·)
  add_assoc x y z := by ext j; simp [add_assoc]
  zero := 0
  zero_add x := by ext j; simp
  add_zero x := by ext j; simp
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg x y := rfl
  neg_add_cancel x := by ext j; simp
  add_comm x y := by ext j; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (WeightedL2 s q hs hq β) where
  smul := (· • ·)
  one_smul x := by ext j; simp
  mul_smul a b x := by ext j; simp [mul_assoc]
  smul_zero a := by ext j; simp
  smul_add a x y := by ext j; simp [mul_add]
  add_smul a b x := by ext j; simp [add_mul]
  zero_smul x := by ext j; simp

lemma toL2_zero : (0 : WeightedL2 s q hs hq β).toL2 = 0 := by
  ext j; simp

lemma toL2_add (x y : WeightedL2 s q hs hq β) : (x + y).toL2 = x.toL2 + y.toL2 := by
  ext j; simp [mul_add]

lemma toL2_smul (c : ℂ) (x : WeightedL2 s q hs hq β) : (c • x).toL2 = c • x.toL2 := by
  ext j; simp [mul_left_comm]

/-- `InnerProductSpace.Core` on `WeightedL2` pulled back from `L2Nat`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (WeightedL2 s q hs hq β) where
  inner x y := ⟪x.toL2, y.toL2⟫_ℂ
  conj_inner_symm x y := inner_conj_symm (𝕜 := ℂ) x.toL2 y.toL2
  re_inner_nonneg x := inner_self_nonneg
  definite x hx := toL2_injective (by
    rw [toL2_zero]
    exact inner_self_eq_zero.mp hx)
  add_left x y z := by rw [toL2_add, inner_add_left]
  smul_left x y r := by rw [toL2_smul, inner_smul_left]

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedL2 s q hs hq β) :=
  (innerCore (s := s) (q := q) (hs := hs) (hq := hq) (β := β)).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (WeightedL2 s q hs hq β) :=
  InnerProductSpace.ofCore
    (innerCore (s := s) (q := q) (hs := hs) (hq := hq) (β := β)).toCore

theorem inner_eq_toL2 (x y : WeightedL2 s q hs hq β) :
    ⟪x, y⟫_ℂ = ⟪x.toL2, y.toL2⟫_ℂ :=
  rfl

theorem norm_eq_toL2 (x : WeightedL2 s q hs hq β) : ‖x‖ = ‖x.toL2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (norm_nonneg x.toL2)]
  have h1 : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
  have h2 : ‖x.toL2‖ ^ 2 = (⟪x.toL2, x.toL2⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) x.toL2
  rw [h1, h2, inner_eq_toL2]

/-- Explicit weighted inner-product formula
`\langle x, y \rangle_{\mathcal H_\beta} = \sum_{j \ge 0} \overline{x_j} y_j w_j^2`
(`⟪y, x⟫_ℂ = ∑' j, x_j \overline{y_j} w_j^2` in `\eqref{eq:weighted-Hilbert}`). -/
theorem inner_eq_tsum (x y : WeightedL2 s q hs hq β) :
    ⟪x, y⟫_ℂ = ∑' j : ℕ, star (x j) * y j * ((blockWeight s q β j : ℝ) : ℂ) ^ 2 := by
  rw [inner_eq_toL2, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp only [toL2_apply, RCLike.inner_apply, Complex.star_def]
  rw [map_mul, Complex.conj_ofReal]
  ring

lemma inv_weight_memℓp (hs : 2 ≤ s) (hq : 1 ≤ q) (y : L2Nat) :
    Memℓp (fun j : ℕ ↦ ((blockWeight s q β j : ℝ) : ℂ) *
      (((blockWeight s q β j : ℝ) : ℂ)⁻¹ * y j)) 2 := by
  have h : Memℓp (⇑y) 2 := lp.memℓp y
  convert h using 1
  funext j
  have hw : ((blockWeight s q β j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq β j)
  exact mul_inv_cancel_left₀ hw (y j)

/-- The unitary diagonal scaling operator `\mathcal W : \mathcal{H}_β \to \ell^2(\mathbb{N}_0)`
with `(\mathcal W x)_j = w_j x_j` (`\label{def:weighted-conj}`). -/
def weightedUnitary : WeightedL2 s q hs hq β ≃ₗᵢ[ℂ] L2Nat where
  toFun := toL2
  map_add' := toL2_add
  map_smul' := toL2_smul
  invFun y := ⟨fun j ↦ ((blockWeight s q β j : ℝ) : ℂ)⁻¹ * y j, inv_weight_memℓp hs hq y⟩
  left_inv x := by
    ext j
    have hw : ((blockWeight s q β j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq β j)
    simp only [toL2_apply, inv_mul_cancel_left₀ hw]
  right_inv y := by
    ext j
    have hw : ((blockWeight s q β j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq β j)
    simp only [toL2_apply, mul_inv_cancel_left₀ hw]
  norm_map' x := (norm_eq_toL2 x).symm

instance instCompleteSpace : CompleteSpace (WeightedL2 s q hs hq β) :=
  (weightedUnitary (s := s) (q := q) (hs := hs) (hq := hq)
    (β := β)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

end WeightedL2

/-! ### Uniform binomial and Gram-weight bounds (`\label{prop:subcrit-compact}`) -/

private lemma ratio_add_div_add_sub_one_le {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    ((s : ℝ) + t) / ((s : ℝ) - 1 + t) ≤ (s : ℝ) / ((s : ℝ) - 1) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hden : (0 : ℝ) < (s : ℝ) - 1 + t := by linarith
  rw [div_le_div_iff₀ hden hs1]
  nlinarith

/-- Uniform Stirling bound for binomial coefficients (`\eqref{eq:binom-uniform-bound}`):
for `2 ≤ s`, there exists `C > 0` such that for all `p ≥ 1` and `m ≥ 1`,
`\binom{sm+p}{m} ≤ C M^p \zeta_c^{-m} m^{-1/2}`. -/
theorem choose_add_mul_uniform_bound {s : ℕ} (hs : 2 ≤ s) :
    ∃ C > 0, ∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
      ((s * m + p).choose m : ℝ) ≤
        C * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  let C : ℝ := Real.sqrt (s / ((s : ℝ) - 1)) * Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun p m hp hm ↦ ?_⟩
  let N : ℕ := s * m + p
  let K : ℕ := (s - 1) * m + p
  let t : ℝ := (p : ℝ) / m
  have ht : 0 ≤ t := by positivity
  have hNK : m + K = N := by
    dsimp only [N, K]
    calc m + ((s - 1) * m + p) = (1 + (s - 1)) * m + p := by ring
      _ = s * m + p := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ s)]
  have hmN : m ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by omega
  have hK1 : 1 ≤ K := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hch_eq : (N.choose m : ℝ) = (N.factorial : ℝ) / ((m.factorial : ℝ) * (K.factorial : ℝ)) := by
    have hnat : N.choose m * m.factorial * K.factorial = N.factorial := by
      have hsub : N - m = K := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hmN
    have hcast :
        (N.choose m : ℝ) * ((m.factorial : ℝ) * (K.factorial : ℝ)) = (N.factorial : ℝ) := by
      exact_mod_cast (by linarith : N.choose m * (m.factorial * K.factorial) = N.factorial)
    have hden : (m.factorial : ℝ) * (K.factorial : ℝ) ≠ 0 := by
      have hm_f : m.factorial ≠ 0 := Nat.factorial_ne_zero m
      have hK_f : K.factorial ≠ 0 := Nat.factorial_ne_zero K
      positivity
    exact eq_div_of_mul_eq hden hcast
  have hN_real : (N : ℝ) = m * (s + t) := by
    dsimp only [N, t]; push_cast; field_simp [hm_pos.ne']
  have hK_real : (K : ℝ) = m * (s - 1 + t) := by
    dsimp only [K, t]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    field_simp [hm_pos.ne']
  have hfacN := Real.factorial_eq_stirling_mul_exp_robbinsRem hN1
  have hfacm := Real.factorial_eq_stirling_mul_exp_robbinsRem hm
  have hfacK := Real.factorial_eq_stirling_mul_exp_robbinsRem hK1
  have he_cancel : ((N : ℝ) / Real.exp 1) ^ N /
      (((m : ℝ) / Real.exp 1) ^ m * ((K : ℝ) / Real.exp 1) ^ K) =
      (N : ℝ) ^ N / ((m : ℝ) ^ m * (K : ℝ) ^ K) := by
    have hexp_pos : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
    have hpow_e : (Real.exp 1 : ℝ) ^ N = (Real.exp 1 : ℝ) ^ m * (Real.exp 1 : ℝ) ^ K := by
      rw [← pow_add, hNK]
    rw [div_pow, div_pow, div_pow, hpow_e]
    have h1 : (Real.exp 1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ hexp_pos
    have h2 : (Real.exp 1 : ℝ) ^ K ≠ 0 := pow_ne_zero _ hexp_pos
    have h3 : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ hm_pos.ne'
    have h4 : (K : ℝ) ^ K ≠ 0 := pow_ne_zero _ hK_pos.ne'
    field_simp [h1, h2, h3, h4]
  have hpow_exp : (N : ℝ) ^ N / ((m : ℝ) ^ m * (K : ℝ) ^ K) =
      MVal s ^ p * (zetaC s)⁻¹ ^ m * Real.exp (-(m : ℝ) * phiConv s t) := by
    have hlogN : Real.log (N : ℝ) = Real.log m + Real.log ((s : ℝ) + t) := by
      rw [hN_real, Real.log_mul hm_pos.ne' (by positivity)]
    have hlogK : Real.log (K : ℝ) = Real.log m + Real.log ((s : ℝ) - 1 + t) := by
      rw [hK_real, Real.log_mul hm_pos.ne' (by positivity)]
    have hsum_cast : (N : ℝ) - m - K = 0 := by
      have : (m : ℝ) + K = N := by exact_mod_cast hNK
      linarith
    have harg : (N : ℝ) * Real.log N - m * Real.log m - K * Real.log K =
        m * (((s : ℝ) + t) * Real.log ((s : ℝ) + t) -
          ((s : ℝ) - 1 + t) * Real.log ((s : ℝ) - 1 + t)) := by
      rw [hlogN, hlogK]
      calc (N : ℝ) * (Real.log m + Real.log (s + t)) - m * Real.log m -
            K * (Real.log m + Real.log (s - 1 + t))
          = ((N : ℝ) - m - K) * Real.log m + (N : ℝ) * Real.log (s + t) -
              K * Real.log (s - 1 + t) := by ring
        _ = (m * (s + t)) * Real.log (s + t) - (m * (s - 1 + t)) * Real.log (s - 1 + t) := by
              rw [hsum_cast, zero_mul, zero_add, hN_real, hK_real]
        _ = m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t)) := by ring
    have hz_pos : 0 < (zetaC s)⁻¹ := inv_pos.mpr (zetaC_pos hs)
    have hM_pos : 0 < MVal s := MVal_pos hs
    have hp_eq : (p : ℝ) = m * t := by dsimp only [t]; field_simp [hm_pos.ne']
    have hpre : MVal s ^ p * (zetaC s)⁻¹ ^ m =
        Real.exp (m * (Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s))) := by
      rw [show m * (Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s)) =
          (m : ℕ) * Real.log ((zetaC s)⁻¹) + (p : ℕ) * Real.log (MVal s) by rw [hp_eq]; ring]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hz_pos,
        Real.exp_log hM_pos, mul_comm]
    have hpow_lhs : (N : ℝ) ^ N / ((m : ℝ) ^ m * (K : ℝ) ^ K) =
        Real.exp ((N : ℝ) * Real.log N - m * Real.log m - K * Real.log K) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hN_pos, Real.exp_log hm_pos, Real.exp_log hK_pos, div_div]
    rw [hpow_lhs, harg, hpre, ← Real.exp_add, phiConv_def]
    congr 1; ring
  have hsqrt_part : Real.sqrt (2 * Real.pi * N) /
      (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * K)) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (N / K) * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmrpow : (m : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt m)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hm_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hmrpow, Real.sqrt_mul hpi.le (N : ℝ), Real.sqrt_mul hpi.le (m : ℝ),
      Real.sqrt_mul hpi.le (K : ℝ), Real.sqrt_div hN_pos.le]
    have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h2 : Real.sqrt m ≠ 0 := by positivity
    have h3 : Real.sqrt K ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  have hNK_le : Real.sqrt (N / K) ≤ Real.sqrt (s / ((s : ℝ) - 1)) := by
    refine Real.sqrt_le_sqrt ?_
    have hrat : (N : ℝ) / K = ((s : ℝ) + t) / ((s : ℝ) - 1 + t) := by
      rw [hN_real, hK_real]
      field_simp [hm_pos.ne']
    rw [hrat]
    exact ratio_add_div_add_sub_one_le hs ht
  have hphi_le : Real.exp (-(m : ℝ) * phiConv s t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := phiConv_nonneg hs ht
    nlinarith
  have hrob_le : Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) ≤
      Real.exp (1 / 12) := by
    refine Real.exp_le_exp.mpr ?_
    have hN_hi := Real.robbinsRem_lt_one_div_twelve_mul hN1
    have hm_lo := Real.one_div_twelve_mul_add_one_lt_robbinsRem hm
    have hK_lo := Real.one_div_twelve_mul_add_one_lt_robbinsRem hK1
    have hN_hi' : 1 / (12 * (N : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1])
    have hm_pos' : 0 < Real.robbinsRem m := lt_trans (by positivity) hm_lo
    have hK_pos' : 0 < Real.robbinsRem K := lt_trans (by positivity) hK_lo
    linarith
  rw [hch_eq, hfacN, hfacm, hfacK]
  have h1 : Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
      Real.exp (Real.robbinsRem N) /
      (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (Real.robbinsRem m) *
        (Real.sqrt (2 * Real.pi * K) * ((K : ℝ) / Real.exp 1) ^ K *
          Real.exp (Real.robbinsRem K))) =
      (Real.sqrt (2 * Real.pi * N) /
        (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * K))) *
        (((N : ℝ) / Real.exp 1) ^ N /
          (((m : ℝ) / Real.exp 1) ^ m * ((K : ℝ) / Real.exp 1) ^ K)) *
        Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) := by
    rw [Real.exp_sub, Real.exp_sub]
    ring
  rw [h1, hsqrt_part, he_cancel, hpow_exp]
  calc
    1 / Real.sqrt (2 * Real.pi) * Real.sqrt (N / K) * (m : ℝ) ^ (-(1 : ℝ) / 2) *
        (MVal s ^ p * (zetaC s)⁻¹ ^ m * Real.exp (-(m : ℝ) * phiConv s t)) *
        Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K)
      ≤ 1 / Real.sqrt (2 * Real.pi) * Real.sqrt (s / ((s : ℝ) - 1)) * (m : ℝ) ^ (-(1 : ℝ) / 2) *
          (MVal s ^ p * (zetaC s)⁻¹ ^ m * 1) * Real.exp (1 / 12) := by
          have hz_pos := (inv_pos.mpr (zetaC_pos hs)).le
          have hM_pos := (MVal_pos hs).le
          gcongr
    _ = C * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
          dsimp only [C]; ring

/-- Uniform subcritical Gram-weight bound (`\eqref{eq:sigma-subcritical-bound}`):
for `2 ≤ s` and `0 ≤ ζ < ζ_c`, there exists `C'(s, ζ) > 0` independent of `p` such that
`gramWeight s p ζ ≤ C' * p * MVal s ^ (2 * p)` for all `p ≥ 1`. -/
theorem gramWeight_subcrit_uniform_bound {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ < zetaC s) :
    ∃ C' > 0, ∀ p : ℕ, 1 ≤ p → gramWeight s p ζ ≤ C' * (p : ℝ) * MVal s ^ (2 * p) := by
  obtain ⟨C, hC_pos, hbd⟩ := choose_add_mul_uniform_bound hs
  let η : ℝ := ζ / zetaC s
  have hη0 : 0 ≤ η := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : η < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  let L : ℝ := ∑' m : ℕ, (η ^ 2) ^ (m + 1)
  have hL_sum : Summable fun m : ℕ ↦ (η ^ 2) ^ (m + 1) := by
    have hlt : η ^ 2 < 1 := by nlinarith
    exact ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (η ^ 2)).congr
      fun m ↦ (pow_succ' (η ^ 2) m).symm
  have hL_nn : 0 ≤ L := tsum_nonneg fun m ↦ by positivity
  let C' : ℝ := 1 + C ^ 2 * L
  have hC' : 0 < C' := by positivity
  have hM_nn : 0 ≤ MVal s := (MVal_pos hs).le
  refine ⟨C', hC', fun p hp ↦ ?_⟩
  have hsum := (summable_gramWeightSummand_iff hs hp hζ0).mpr hζ
  rw [gramWeight_def, hsum.tsum_eq_zero_add]
  have h0 : gramWeightSummand s p ζ 0 = (p : ℝ) := by
    rw [gramWeightSummand_eq_choose hp ζ 0]
    simp
  have htail : (∑' m : ℕ, gramWeightSummand s p ζ (m + 1)) ≤
      C ^ 2 * L * (p : ℝ) * MVal s ^ (2 * p) := by
    have hsub : Summable fun m : ℕ ↦ gramWeightSummand s p ζ (m + 1) :=
      (summable_nat_add_iff 1).mpr hsum
    have hrhs_sum :
        Summable fun m : ℕ ↦ C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * (η ^ 2) ^ (m + 1) :=
      hL_sum.mul_left _
    have hle_term : ∀ m : ℕ,
        gramWeightSummand s p ζ (m + 1) ≤
          C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * (η ^ 2) ^ (m + 1) := fun m ↦ by
      let m' : ℕ := m + 1
      have hm' : 1 ≤ m' := Nat.succ_pos m
      have hch := hbd p m' hp hm'
      have hch_sq : ((s * m' + p).choose m' : ℝ) ^ 2 ≤
          (C * MVal s ^ p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hch 2
      have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
      have hrpow_sq : ((m' : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (m' : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm'_pos.le]
        norm_num
        rw [Real.rpow_neg_one]
      have hminv : (m' : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm')
      have hzeta_eq : ((zetaC s)⁻¹ ^ m') ^ 2 * ζ ^ (2 * m') = (η ^ 2) ^ m' := by
        dsimp only [η]
        rw [← pow_mul, mul_comm m' 2, ← mul_pow, inv_mul_eq_div, pow_mul]
      rw [gramWeightSummand_eq_choose hp ζ m']
      calc
        (p : ℝ) * ((s * m' + p).choose m' : ℝ) ^ 2 * ζ ^ (2 * m')
          ≤ (p : ℝ) * (C * MVal s ^ p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
              ζ ^ (2 * m') := by gcongr
        _ = C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * (m' : ℝ)⁻¹ *
              (((zetaC s)⁻¹ ^ m') ^ 2 * ζ ^ (2 * m')) := by
              rw [mul_pow, mul_pow, mul_pow, hrpow_sq, ← pow_mul, mul_comm p 2]; ring
        _ ≤ C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * 1 * (η ^ 2) ^ m' := by
              rw [hzeta_eq]; gcongr
        _ = C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * (η ^ 2) ^ (m + 1) := by ring
    calc
      (∑' m : ℕ, gramWeightSummand s p ζ (m + 1))
        ≤ ∑' m : ℕ, C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * (η ^ 2) ^ (m + 1) :=
          hsub.tsum_le_tsum hle_term hrhs_sum
      _ = C ^ 2 * (p : ℝ) * MVal s ^ (2 * p) * L := tsum_mul_left
      _ = C ^ 2 * L * (p : ℝ) * MVal s ^ (2 * p) := by ring
  have h1M : (1 : ℝ) ≤ MVal s ^ (2 * p) := one_le_pow₀ (one_lt_MVal hs).le
  rw [h0]
  calc
    (p : ℝ) + ∑' m : ℕ, gramWeightSummand s p ζ (m + 1)
      ≤ (p : ℝ) * MVal s ^ (2 * p) + C ^ 2 * L * (p : ℝ) * MVal s ^ (2 * p) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) h1M
    _ = C' * (p : ℝ) * MVal s ^ (2 * p) := by dsimp only [C']; ring

end

end Papers.arxiv_2603_23424
