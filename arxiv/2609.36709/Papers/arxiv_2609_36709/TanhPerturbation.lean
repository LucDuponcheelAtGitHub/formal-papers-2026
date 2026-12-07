module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.TanhModelClass

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Polynomial–DNN Closeness and Empirical Minimizer Perturbation (`arXiv:2609.36709v2`)

Establishes the uniform and $L^\infty_\mu$ closeness between tensor-Legendre polynomials and their
`tanh` neural-network emulations on $D_{\bm{\omega}}$, coordinate-truncation invariance, the
deterministic perturbation reduction from approximate DNO empirical minimizers to approximate
polynomial least-squares minimizers, $L^2_\varrho$ norm control, and existence of exact empirical
minimizers over `tanhDNOClass` under standard Lean axioms.

## Main declarations

- `closeness_polys_dnns`, `closeness_polys_dnns_sqrt_k`, `bochnerNorm_top_closeness_polys_dnns`,
  and `bochnerNorm_top_closeness_polys_dnns_sqrt_k`: uniform $D_{\bm{\omega}}$ and $L^\infty_\mu$
  emulation error bounds $\delta \sqrt{|S|} \|p\|_{L^2_\varrho} \le \delta \sqrt{k}
  \|p\|_{L^2_\varrho}$ via Cauchy–Schwarz and Parseval's identity.
- `extendFinCoords`, `tensorLegPoly_eq_of_truncCoords_eq`,
  `polyCalSSubspace_eq_of_truncCoords_eq`, and `emulatedCalSSubspace_eq_of_truncCoords_eq`:
  zero-padded finite coordinate extension and coordinate-truncation invariance.
- `poly_approx_minimizer_of_dnn_approx_minimizer`,
  `bochnerNorm_two_poly_of_dnn_approx_minimizer_le`, `bochnerNorm_top_dno_error_le_poly_error`,
  and `exists_isExactMinimizer_tanhDNOClass`: reduction of approximate DNO minimizers to
  approximate polynomial least-squares minimizers, $L^2_\varrho$ norm control of the associated
  polynomial $\hat{P}$, out-of-distribution $L^\infty_{\mu_{\mathcal{X}}}$ triangle reduction, and
  existence of exact empirical minimizers over `tanhDNOClass`.

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (Section SM1.5.2,
Lemma SM1.11, Lemma SM1.12, Eq. (SM1.39), and Steps 1–3 of
Theorem SM1.13) in `arXiv:2609.36709v2`.

## Formalization notes

In Lemma SM1.12 (`poly_approx_minimizer_of_dnn_approx_minimizer`), the proof establishes the
root-mean-square bound $\sqrt{J(\hat{P})} \le \sigma' \sqrt{J(P)} + \tau'$ verbatim with
$(\sigma', \tau')$ from Eq. (SM1.39); squaring into `IsApproxMinimizer`
$J(\hat{P}) \le \tilde{\sigma}^2 J(P) + \tilde{\tau}^2$ introduces at most a universal
$\sqrt{2}$ factor via $(a + b)^2 \le 2 a^2 + 2 b^2$, which is absorbed into the universal
constant in Theorem SM1.13 (`opl_ood_approx`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_36709

open scoped BigOperators ENNReal
open MeasureTheory Set NeuralNetwork

/-! ### 1. Closeness of Polynomials and Emulated DNNs -/

section ClosenessPolysDNNs

/-- Uniform closeness of a Hilbert-valued polynomial $p(\bm{x}) = \sum_{\bm{n} \in S}
\Psi_{\bm{n}}(\bm{x}) c_{\bm{n}}$ and its neural-network emulation $\tilde{p}(\bm{x}) =
\sum_{\bm{n} \in S} N_{\bm{n}}(\bm{x}) c_{\bm{n}}$ on $D_{\bm{\omega}}$:
$\|p(\bm{x}) - \tilde{p}(\bm{x})\| \le \delta \sqrt{|S|} \|p\|_{L^2_\varrho}$. -/
theorem closeness_polys_dnns {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ : ℝ} (hδ : 0 < δ) {S : Finset (ℕ →₀ ℕ)}
    (hS : S ∈ polyCalS (oodWeight ω) k) (c : (ℕ →₀ ℕ) → Z)
    {x : ℕ → ℝ} (hx : x ∈ hyperrectBox ω) :
    ‖(∑ n ∈ S, tensorLegPoly n x • c n) - ∑ n ∈ S, basisScalarEval ω k δ n x • c n‖ ≤
      δ * Real.sqrt (S.card : ℝ) *
        bochnerNorm uniformProdMeasure 2 (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) := by
  rw [← Finset.sum_sub_distrib]
  have h1 : ‖∑ n ∈ S, (tensorLegPoly n x • c n - basisScalarEval ω k δ n x • c n)‖ ≤
      ∑ n ∈ S, δ * ‖c n‖ := by
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_basisScalarEval_sub_tensorLegPoly_le hω hδ
        (subset_polyCalSUnion_of_mem_polyCalS hS hn) hx)
      (norm_nonneg _)
  rw [← Finset.mul_sum] at h1
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖c n‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_sq
  have hcs : ∑ n ∈ S, ‖c n‖ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2) := by
    refine (Real.le_sqrt_of_sq_le hcs_sq).trans_eq ?_
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  rw [bochnerNorm_two_sum_tensorLegPoly S c, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hcs hδ.le)

/-- Uniform closeness bound on $D_{\bm{\omega}}$ with $\sqrt{|S|}$ bounded above by $\sqrt{k}$. -/
theorem closeness_polys_dnns_sqrt_k {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ : ℝ} (hδ : 0 < δ) {S : Finset (ℕ →₀ ℕ)}
    (hS : S ∈ polyCalS (oodWeight ω) k) (c : (ℕ →₀ ℕ) → Z)
    {x : ℕ → ℝ} (hx : x ∈ hyperrectBox ω) :
    ‖(∑ n ∈ S, tensorLegPoly n x • c n) - ∑ n ∈ S, basisScalarEval ω k δ n x • c n‖ ≤
      δ * Real.sqrt k *
        bochnerNorm uniformProdMeasure 2 (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) := by
  have hcard_le : (S.card : ℝ) ≤ k :=
    (card_le_weightedCard (one_le_oodWeight hω) S).trans hS.2
  refine (closeness_polys_dnns hω hδ hS c hx).trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_le) hδ.le)
    (bochnerNorm_nonneg _ _ _)

/-- Essential supremum $L^\infty_\mu$ closeness between a polynomial $p$ and its neural-network
emulation $\tilde{p}$ for any measure $\mu$ supported almost everywhere in $D_{\bm{\omega}}$. -/
theorem bochnerNorm_top_closeness_polys_dnns {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ : ℝ} (hδ : 0 < δ)
    {S : Finset (ℕ →₀ ℕ)} (hS : S ∈ polyCalS (oodWeight ω) k) (c : (ℕ →₀ ℕ) → Z)
    {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω) :
    bochnerNorm μ ⊤ ((fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n) -
        fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n) ≤
      δ * Real.sqrt (S.card : ℝ) *
        bochnerNorm uniformProdMeasure 2 (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) := by
  refine bochnerNorm_top_le_of_ae_bound
    (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg _)) (bochnerNorm_nonneg _ _ _)) ?_
  filter_upwards [hμ] with x hx
  exact closeness_polys_dnns hω hδ hS c hx

/-- Essential supremum $L^\infty_\mu$ closeness with $\sqrt{k}$ factor for any measure $\mu$
supported almost everywhere in $D_{\bm{\omega}}$. -/
theorem bochnerNorm_top_closeness_polys_dnns_sqrt_k {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ : ℝ} (hδ : 0 < δ)
    {S : Finset (ℕ →₀ ℕ)} (hS : S ∈ polyCalS (oodWeight ω) k) (c : (ℕ →₀ ℕ) → Z)
    {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω) :
    bochnerNorm μ ⊤ ((fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n) -
        fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n) ≤
      δ * Real.sqrt k *
        bochnerNorm uniformProdMeasure 2 (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) := by
  have hcard_le : (S.card : ℝ) ≤ k :=
    (card_le_weightedCard (one_le_oodWeight hω) S).trans hS.2
  refine (bochnerNorm_top_closeness_polys_dnns hω hδ hS c hμ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_le) hδ.le)
    (bochnerNorm_nonneg _ _ _)

end ClosenessPolysDNNs

/-! ### 2. Coordinate Invariance, DNO-to-Polynomial Minimizer Reduction, and Norm Bounds -/

section MinimizerReduction

/-- Zero-padded extension of a finite coordinate vector $z \in \mathbb{R}^d$ to
$\mathbb{R}^{\mathbb{N}}$. -/
def extendFinCoords {d : ℕ} (z : Fin d → ℝ) (j : ℕ) : ℝ :=
  if hj : j < d then z ⟨j, hj⟩ else 0

theorem extendFinCoords_def {d : ℕ} (z : Fin d → ℝ) :
    extendFinCoords z = fun j ↦ if hj : j < d then z ⟨j, hj⟩ else 0 := by rfl

@[simp]
theorem extendFinCoords_apply {d : ℕ} (z : Fin d → ℝ) (j : ℕ) :
    extendFinCoords z j = if hj : j < d then z ⟨j, hj⟩ else 0 := by rfl

@[simp]
theorem truncCoords_extendFinCoords {d : ℕ} (z : Fin d → ℝ) :
    truncCoords d (extendFinCoords z) = z := by
  ext i
  simp [truncCoords_apply, i.isLt]

/-- Any tensor Legendre basis polynomial $\Psi_{\bm{n}}$ with $\bm{n} \in \Lambda_k$ and
$\lceil k \rceil \le d_{\mathcal{X}}$ depends only on `truncCoords d_X x`. -/
theorem tensorLegPoly_eq_of_truncCoords_eq {k : ℝ} {d_X : ℕ} (hd_X : Nat.ceil k ≤ d_X)
    {n : ℕ →₀ ℕ} (hn : n ∈ polyLambda k) {x y : ℕ → ℝ}
    (hxy : truncCoords d_X x = truncCoords d_X y) :
    tensorLegPoly n x = tensorLegPoly n y := by
  rw [tensorLegPoly_def, tensorLegPoly_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < d_X :=
    (Finset.mem_range.mp (support_subset_range_of_mem_polyLambda hn hj)).trans_le hd_X
  have hxj : x j = y j := by
    simpa [truncCoords_apply] using congrFun hxy ⟨j, hj_lt⟩
  rw [hxj]

/-- Every polynomial $P \in \mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ depends only on the
first $d_{\mathcal{X}}$ coordinates whenever $\lceil k \rceil \le d_{\mathcal{X}}$. -/
theorem polyCalSSubspace_eq_of_truncCoords_eq {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {d_X : ℕ} (hd_X : Nat.ceil k ≤ d_X)
    {P : (ℕ → ℝ) → Y} (hP : P ∈ polyCalSSubspace w k Yhat)
    {x y : ℕ → ℝ} (hxy : truncCoords d_X x = truncCoords d_X y) :
    P x = P y := by
  obtain ⟨S, hS, c, _, rfl⟩ := hP
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [tensorLegPoly_eq_of_truncCoords_eq hd_X (hS.1 n hn) hxy]

/-- Every emulated expansion $Q \in \mathcal{Q}_{\mathcal{S}; \hat{\mathcal{Y}}}$ depends only on
the first $d_{\mathcal{X}}$ coordinates whenever $\lceil k \rceil \le d_{\mathcal{X}}$. -/
theorem emulatedCalSSubspace_eq_of_truncCoords_eq {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {ω : ℕ → ℝ} {k δ : ℝ} {Yhat : Set Y} {d_X : ℕ} (hd_X : Nat.ceil k ≤ d_X)
    {Q : (ℕ → ℝ) → Y} (hQ : Q ∈ emulatedCalSSubspace ω k δ Yhat)
    {x y : ℕ → ℝ} (hxy : truncCoords d_X x = truncCoords d_X y) :
    Q x = Q y := by
  obtain ⟨S, _, c, _, rfl⟩ := mem_emulatedCalSSubspace_iff.mp hQ
  have htrunc : truncCoords (Nat.ceil k) x = truncCoords (Nat.ceil k) y := by
    ext j
    simpa [truncCoords_apply] using congrFun hxy ⟨j.val, j.isLt.trans_le hd_X⟩
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [basisScalarEval_eq_of_truncCoords_eq ω k δ n htrunc]

private lemma empRms_add_le_local {Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (u v : Fin m → Y) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i‖ ^ 2) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2) := by
  have hm_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hsum : Real.sqrt (∑ i : Fin m, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) + Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) := by
    simpa only [PiLp.norm_eq_of_L2, WithLp.ofLp_add, Pi.add_apply] using
      norm_add_le (WithLp.toLp 2 u : PiLp 2 fun _ : Fin m ↦ Y) (WithLp.toLp 2 v)
  rw [Real.sqrt_mul hm_nn, Real.sqrt_mul hm_nn, Real.sqrt_mul hm_nn, ← mul_add]
  exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

private lemma empRms_le_of_forall_norm_le {Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    {v : Fin m → Y} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : Fin m, ‖v i‖ ≤ B) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2) ≤ B := by
  have hsum : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2 ≤ B ^ 2 := by
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)
            (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = ((m : ℝ)⁻¹ * m) * B ^ 2 := by simp [mul_assoc]
      _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
          by_cases hm0 : m = 0
          · simp [hm0]
          · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            rw [inv_mul_cancel₀ hm_ne]
      _ = B ^ 2 := one_mul _
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hB)

private lemma sqrt_empiricalLossSq_le_of_isApproxMinimizer {α : Type*} {J : α → ℝ}
    (hJ : ∀ g, 0 ≤ J g) {M : Set α} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) {ghat : α}
    (hmin : IsApproxMinimizer J M σ τ ghat) {g : α} (hg : g ∈ M) :
    Real.sqrt (J ghat) ≤ σ * Real.sqrt (J g) + τ := by
  have hle := (isApproxMinimizer_iff.mp hmin).2 g hg
  have hsq : σ ^ 2 * J g + τ ^ 2 ≤ (σ * Real.sqrt (J g) + τ) ^ 2 := by
    have h1 : (σ * Real.sqrt (J g)) ^ 2 = σ ^ 2 * J g := by
      rw [mul_pow, Real.sq_sqrt (hJ g)]
    have hcr : 0 ≤ 2 * (σ * Real.sqrt (J g)) * τ := by positivity
    linarith [show (σ * Real.sqrt (J g) + τ) ^ 2 =
      (σ * Real.sqrt (J g)) ^ 2 + 2 * (σ * Real.sqrt (J g)) * τ + τ ^ 2 by ring]
  exact (Real.sqrt_le_sqrt (hle.trans hsq)).trans_eq
    (Real.sqrt_sq (add_nonneg (mul_nonneg hσ (Real.sqrt_nonneg _)) hτ))

private lemma empRms_labels_le {X Y : Type*} [NormedAddCommGroup Y] {m : ℕ} (hm : 1 ≤ m)
    {X_sample : Fin m → X} {F_true : X → Y} {E_noise Y_label : Fin m → Y} {M_F : ℝ}
    (hY : ∀ i, Y_label i = F_true (X_sample i) + E_noise i)
    (hF_bd : ∀ i, ‖F_true (X_sample i)‖ ≤ M_F) :
    0 ≤ M_F ∧
    Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2) ≤
      M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m := by
  have i₀ : Fin m := ⟨0, hm⟩
  have hMF_nn : 0 ≤ M_F := (norm_nonneg (F_true (X_sample i₀))).trans (hF_bd i₀)
  refine ⟨hMF_nn, ?_⟩
  have hfun : Y_label = fun i ↦ F_true (X_sample i) + E_noise i := funext hY
  rw [hfun]
  have htri := empRms_add_le_local (fun i ↦ F_true (X_sample i)) E_noise
  have hF_rms := empRms_le_of_forall_norm_le hMF_nn hF_bd
  have hE_rms : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖E_noise i‖ ^ 2) =
      Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m := by
    rw [inv_mul_eq_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  linarith

/-- Reduction of approximate neural-network empirical minimizers to approximate polynomial
empirical minimizers: if $\hat{N} \in \mathcal{N}$ is a $(\sigma, \tau)$-minimizer of the DNO
empirical least-squares problem with expansion $D_{\mathcal{Y}} \circ \hat{N} =
\sum_{\bm{n} \in \hat{S}} N_{\bm{n}} \hat{c}_{\bm{n}}$, then the associated polynomial
$\hat{P} = \sum_{\bm{n} \in \hat{S}} \Psi_{\bm{n}} \hat{c}_{\bm{n}} \in
\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ satisfies both the exact root-mean-square
perturbation bound with parameters $(\sigma', \tau')$ and `IsApproxMinimizer` with parameters
$(\sqrt{2}\sigma', \sqrt{2}\tau')$. -/
theorem poly_approx_minimizer_of_dnn_approx_minimizer {X Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ σ τ M_F : ℝ}
    (hk : 1 ≤ k) (hδ : 0 < δ) (hσ : 1 ≤ σ) (hτ : 0 ≤ τ)
    {d_X d_Y m : ℕ} (hd_X : Nat.ceil k ≤ d_X) (hm : 1 ≤ m)
    (E_hat : X → (Fin d_X → ℝ)) (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
    {X_sample : Fin m → X} {x_sample : Fin m → (ℕ → ℝ)}
    (hx_trunc : ∀ i, truncCoords d_X (x_sample i) = E_hat (X_sample i))
    (hx_cube : ∀ i, x_sample i ∈ unitCube)
    {F_true : X → Y} {E_noise Y_label : Fin m → Y}
    (hY : ∀ i, Y_label i = F_true (X_sample i) + E_noise i)
    (hF_bd : ∀ i, ‖F_true (X_sample i)‖ ≤ M_F)
    (hα : 0 < polyStabilityAlpha (oodWeight ω) k
      (LinearMap.range D_Y.toLinearMap : Set Y) x_sample)
    {Nhat : NeuralNetwork.ANN}
    (hNhat : IsApproxMinimizer
      (fun N ↦ empiricalLossSq X_sample Y_label
        (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u))))
      (tanhDNOClass ω k d_X d_Y δ) σ τ Nhat)
    {S_hat : Finset (ℕ →₀ ℕ)} (hS_hat : S_hat ∈ polyCalS (oodWeight ω) k)
    {chat : (ℕ →₀ ℕ) → Y}
    (hchat : ∀ n ∈ S_hat, chat n ∈ (LinearMap.range D_Y.toLinearMap : Set Y))
    (hNhat_rep : ∀ x : ℕ → ℝ,
      D_Y (annRealizeVec d_X d_Y Nhat (truncCoords d_X x)) =
        ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n) :
    let Yhat : Set Y := LinearMap.range D_Y.toLinearMap
    let α := polyStabilityAlpha (oodWeight ω) k Yhat x_sample
    let Phat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, tensorLegPoly n x • chat n
    let σ' := σ * (1 + δ * Real.sqrt k / α)
    let τ' := τ + (σ * δ * Real.sqrt k / α) *
        (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m) +
      δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat
    Phat ∈ polyCalSSubspace (oodWeight ω) k Yhat ∧
    (∀ P ∈ polyCalSSubspace (oodWeight ω) k Yhat,
      Real.sqrt (empiricalLossSq x_sample Y_label Phat) ≤
        σ' * Real.sqrt (empiricalLossSq x_sample Y_label P) + τ') ∧
    IsApproxMinimizer (empiricalLossSq x_sample Y_label)
      (polyCalSSubspace (oodWeight ω) k Yhat) (Real.sqrt 2 * σ') (Real.sqrt 2 * τ') Phat := by
  intro Yhat α Phat σ' τ'
  have hPhat_mem : Phat ∈ polyCalSSubspace (oodWeight ω) k Yhat :=
    ⟨S_hat, hS_hat, chat, hchat, rfl⟩
  have hx_box : ∀ i, x_sample i ∈ hyperrectBox ω := fun i ↦
    unitCube_subset_hyperrectBox hω (hx_cube i)
  obtain ⟨hMF_nn, hY_rms⟩ := empRms_labels_le hm hY hF_bd
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ
  have hrms : ∀ P ∈ polyCalSSubspace (oodWeight ω) k Yhat,
      Real.sqrt (empiricalLossSq x_sample Y_label Phat) ≤
        σ' * Real.sqrt (empiricalLossSq x_sample Y_label P) + τ' := by
    intro P hP
    obtain ⟨S, hS, c, hc, rfl⟩ := hP
    let P_fn : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n
    let Qhat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n
    let Q : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n
    obtain ⟨N, hN_mem, hN_rep⟩ := exists_mem_tanhDNOClass_of_coeffs hω hd_X D_Y hS hc
    have hloss_Nhat : empiricalLossSq X_sample Y_label
        (fun u ↦ D_Y (annRealizeVec d_X d_Y Nhat (E_hat u))) =
        empiricalLossSq x_sample Y_label Qhat := by
      simp only [empiricalLossSq_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hx_trunc i, hNhat_rep (x_sample i)]
    have hloss_N : empiricalLossSq X_sample Y_label
        (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u))) =
        empiricalLossSq x_sample Y_label Q := by
      simp only [empiricalLossSq_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hx_trunc i, hN_rep (x_sample i)]
    have hopt_sqrt : Real.sqrt (empiricalLossSq x_sample Y_label Qhat) ≤
        σ * Real.sqrt (empiricalLossSq x_sample Y_label Q) + τ := by
      rw [← hloss_Nhat, ← hloss_N]
      exact sqrt_empiricalLossSq_le_of_isApproxMinimizer
        (fun _ ↦ empiricalLossSq_nonneg _ _ _) hσ0 hτ hNhat hN_mem
    have htri_hat : Real.sqrt (empiricalLossSq x_sample Y_label Phat) ≤
        Real.sqrt (empiricalLossSq x_sample Y_label Qhat) +
          Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i) - Qhat (x_sample i)‖ ^ 2) := by
      rw [empiricalLossSq_apply, empiricalLossSq_apply]
      have hsplit : ∀ i : Fin m, Y_label i - Phat (x_sample i) =
          (Y_label i - Qhat (x_sample i)) + (Qhat (x_sample i) - Phat (x_sample i)) :=
        fun _ ↦ by abel
      have hsum_eq : (∑ i : Fin m, ‖Y_label i - Phat (x_sample i)‖ ^ 2) =
          ∑ i : Fin m,
            ‖(Y_label i - Qhat (x_sample i)) + (Qhat (x_sample i) - Phat (x_sample i))‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i]
      rw [hsum_eq]
      have h := empRms_add_le_local (fun i ↦ Y_label i - Qhat (x_sample i))
        (fun i ↦ Qhat (x_sample i) - Phat (x_sample i))
      have hrev : (∑ i : Fin m, ‖Qhat (x_sample i) - Phat (x_sample i)‖ ^ 2) =
          ∑ i : Fin m, ‖Phat (x_sample i) - Qhat (x_sample i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
      rwa [hrev] at h
    have htri_P : Real.sqrt (empiricalLossSq x_sample Y_label Q) ≤
        Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
          Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P_fn (x_sample i) - Q (x_sample i)‖ ^ 2) := by
      rw [empiricalLossSq_apply, empiricalLossSq_apply]
      have hsplit : ∀ i : Fin m, Y_label i - Q (x_sample i) =
          (Y_label i - P_fn (x_sample i)) + (P_fn (x_sample i) - Q (x_sample i)) :=
        fun _ ↦ by abel
      have hsum_eq : (∑ i : Fin m, ‖Y_label i - Q (x_sample i)‖ ^ 2) =
          ∑ i : Fin m,
            ‖(Y_label i - P_fn (x_sample i)) + (P_fn (x_sample i) - Q (x_sample i))‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i]
      rw [hsum_eq]
      exact empRms_add_le_local _ _
    have hclose_hat :
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i) - Qhat (x_sample i)‖ ^ 2) ≤
          δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat :=
      empRms_le_of_forall_norm_le
        (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg k)) (bochnerNorm_nonneg _ _ _))
        fun i ↦ closeness_polys_dnns_sqrt_k hω hδ hS_hat chat (hx_box i)
    have hclose_P :
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P_fn (x_sample i) - Q (x_sample i)‖ ^ 2) ≤
          δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 P_fn :=
      empRms_le_of_forall_norm_le
        (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg k)) (bochnerNorm_nonneg _ _ _))
        fun i ↦ closeness_polys_dnns_sqrt_k hω hδ hS c (hx_box i)
    have hα_lb := hasPolyEmpiricalLowerBound_iff.mp
      (hasPolyEmpiricalLowerBound_polyStabilityAlpha (oodWeight ω) k Yhat x_sample)
      P_fn ⟨S, hS, c, hc, rfl⟩ 0 (zero_mem_polyCalSSubspace (zero_le_one.trans hk))
    simp only [sub_zero, Pi.zero_apply] at hα_lb
    have hP_L2_le : bochnerNorm uniformProdMeasure 2 P_fn ≤
        α⁻¹ * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P_fn (x_sample i)‖ ^ 2) :=
      (le_inv_mul_iff₀ hα).mpr (by linarith)
    have hP_rms_le : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P_fn (x_sample i)‖ ^ 2) ≤
        Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
          Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2) := by
      rw [empiricalLossSq_apply]
      have hsplit : ∀ i : Fin m, P_fn (x_sample i) =
          (P_fn (x_sample i) - Y_label i) + Y_label i := fun _ ↦ by abel
      have hsum_eq : (∑ i : Fin m, ‖P_fn (x_sample i)‖ ^ 2) =
          ∑ i : Fin m, ‖(P_fn (x_sample i) - Y_label i) + Y_label i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hsplit i]
      rw [hsum_eq]
      have h := empRms_add_le_local (fun i ↦ P_fn (x_sample i) - Y_label i) Y_label
      have hrev : (∑ i : Fin m, ‖P_fn (x_sample i) - Y_label i‖ ^ 2) =
          ∑ i : Fin m, ‖Y_label i - P_fn (x_sample i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
      rwa [hrev] at h
    have hP_L2_bound : bochnerNorm uniformProdMeasure 2 P_fn ≤
        α⁻¹ * Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
          α⁻¹ * (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m) := by
      have hsum := hP_rms_le.trans (add_le_add_right hY_rms _)
      exact hP_L2_le.trans ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hα.le)).trans_eq
        (mul_add _ _ _))
    have hcomb1 := mul_le_mul_of_nonneg_left htri_P hσ0
    have hcomb2 := mul_le_mul_of_nonneg_left hclose_P hσ0
    have hcomb3 := mul_le_mul_of_nonneg_left hP_L2_bound
      (by positivity : 0 ≤ σ * (δ * Real.sqrt k))
    dsimp only [σ', τ', P_fn] at *
    have hrewrite :
        σ * Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
          σ * (δ * Real.sqrt k) *
            (α⁻¹ * Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
              α⁻¹ * (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m)) +
          τ + δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat =
        σ * (1 + δ * Real.sqrt k / α) *
            Real.sqrt (empiricalLossSq x_sample Y_label P_fn) +
          (τ + (σ * δ * Real.sqrt k / α) *
              (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m) +
            δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    linarith
  refine ⟨hPhat_mem, hrms, isApproxMinimizer_iff.mpr ⟨hPhat_mem, fun P hP ↦ ?_⟩⟩
  have h1 := hrms P hP
  have hσ'_nn : 0 ≤ σ' := by dsimp only [σ']; positivity
  have hτ'_nn : 0 ≤ τ' := by
    dsimp only [τ']
    have hbn := bochnerNorm_nonneg uniformProdMeasure 2 Phat
    positivity
  let u := σ' * Real.sqrt (empiricalLossSq x_sample Y_label P)
  let v := τ'
  have hu_nn : 0 ≤ u := mul_nonneg hσ'_nn (Real.sqrt_nonneg _)
  have hsq_le : empiricalLossSq x_sample Y_label Phat ≤ (u + v) ^ 2 := by
    rw [← Real.sq_sqrt (empiricalLossSq_nonneg x_sample Y_label Phat)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have huv_two : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    nlinarith [sq_nonneg (u - v)]
  have htwo_eq : 2 * u ^ 2 + 2 * v ^ 2 =
      (Real.sqrt 2 * σ') ^ 2 * empiricalLossSq x_sample Y_label P +
        (Real.sqrt 2 * τ') ^ 2 := by
    dsimp only [u, v]
    rw [mul_pow σ', mul_pow (Real.sqrt 2) σ', mul_pow (Real.sqrt 2) τ',
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (empiricalLossSq_nonneg x_sample Y_label P)]
    ring
  exact hsq_le.trans (huv_two.trans_eq htwo_eq)

/-- $L^2_\varrho$-norm bound on the polynomial $\hat{P}$ associated with a $(\sigma, \tau)$-DNO
minimizer $\hat{N} \in \mathcal{N}$ when $\alpha \ge 1/2$ and $\delta \le (4 \sqrt{k})^{-1}$:
$\|\hat{P}\|_{L^2_\varrho} \le 4 \left((1 + \sigma) M_F + \frac{1 + \sigma}{\sqrt{m}} \|\bm{E}\|_2
+ \tau\right)$. -/
theorem bochnerNorm_two_poly_of_dnn_approx_minimizer_le {X Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k δ σ τ M_F : ℝ}
    (hk : 1 ≤ k) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / (4 * Real.sqrt k))
    (hσ : 1 ≤ σ) (hτ : 0 ≤ τ)
    {d_X d_Y m : ℕ} (hm : 1 ≤ m)
    (E_hat : X → (Fin d_X → ℝ)) (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
    {X_sample : Fin m → X} {x_sample : Fin m → (ℕ → ℝ)}
    (hx_trunc : ∀ i, truncCoords d_X (x_sample i) = E_hat (X_sample i))
    (hx_cube : ∀ i, x_sample i ∈ unitCube)
    {F_true : X → Y} {E_noise Y_label : Fin m → Y}
    (hY : ∀ i, Y_label i = F_true (X_sample i) + E_noise i)
    (hF_bd : ∀ i, ‖F_true (X_sample i)‖ ≤ M_F)
    (hα_half : 1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k
      (LinearMap.range D_Y.toLinearMap : Set Y) x_sample)
    {Nhat : NeuralNetwork.ANN}
    (hNhat : IsApproxMinimizer
      (fun N ↦ empiricalLossSq X_sample Y_label
        (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u))))
      (tanhDNOClass ω k d_X d_Y δ) σ τ Nhat)
    {S_hat : Finset (ℕ →₀ ℕ)} (hS_hat : S_hat ∈ polyCalS (oodWeight ω) k)
    {chat : (ℕ →₀ ℕ) → Y}
    (hchat : ∀ n ∈ S_hat, chat n ∈ (LinearMap.range D_Y.toLinearMap : Set Y))
    (hNhat_rep : ∀ x : ℕ → ℝ,
      D_Y (annRealizeVec d_X d_Y Nhat (truncCoords d_X x)) =
        ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n) :
    bochnerNorm uniformProdMeasure 2 (fun x ↦ ∑ n ∈ S_hat, tensorLegPoly n x • chat n) ≤
      4 * ((1 + σ) * M_F +
        (1 + σ) / Real.sqrt m * Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) + τ) := by
  let Yhat : Set Y := LinearMap.range D_Y.toLinearMap
  set α := polyStabilityAlpha (oodWeight ω) k Yhat x_sample
  have hα_pos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hα_half
  have hα_inv_le : α⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let Phat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, tensorLegPoly n x • chat n
  let Qhat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n
  have hx_box : ∀ i, x_sample i ∈ hyperrectBox ω := fun i ↦
    unitCube_subset_hyperrectBox hω (hx_cube i)
  obtain ⟨_, hY_rms⟩ := empRms_labels_le hm hY hF_bd
  have hα_lb := hasPolyEmpiricalLowerBound_iff.mp
    (hasPolyEmpiricalLowerBound_polyStabilityAlpha (oodWeight ω) k Yhat x_sample)
    Phat ⟨S_hat, hS_hat, chat, hchat, rfl⟩ 0
    (zero_mem_polyCalSSubspace (zero_le_one.trans hk))
  simp only [sub_zero, Pi.zero_apply] at hα_lb
  have hPhat_L2 : bochnerNorm uniformProdMeasure 2 Phat ≤
      α⁻¹ * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i)‖ ^ 2) :=
    (le_inv_mul_iff₀ hα_pos).mpr (by linarith)
  have hPhat_rms : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i)‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i) - Qhat (x_sample i)‖ ^ 2) := by
    have hsplit : ∀ i : Fin m, Phat (x_sample i) =
        Qhat (x_sample i) + (Phat (x_sample i) - Qhat (x_sample i)) := fun _ ↦ by abel
    have hsum_eq : (∑ i : Fin m, ‖Phat (x_sample i)‖ ^ 2) =
        ∑ i : Fin m, ‖Qhat (x_sample i) + (Phat (x_sample i) - Qhat (x_sample i))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hsplit i]
    rw [hsum_eq]
    exact empRms_add_le_local _ _
  have hclose_hat :
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Phat (x_sample i) - Qhat (x_sample i)‖ ^ 2) ≤
        δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat :=
    empRms_le_of_forall_norm_le
      (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg k)) (bochnerNorm_nonneg _ _ _))
      fun i ↦ closeness_polys_dnns_sqrt_k hω hδ hS_hat chat (hx_box i)
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (zero_lt_one.trans_le hk)
  have hδk_le : δ * Real.sqrt k ≤ 1 / 4 := by
    calc δ * Real.sqrt k
        ≤ (1 / (4 * Real.sqrt k)) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right hδ_le hsqrt_k_pos.le
      _ = 1 / 4 := by field_simp [hsqrt_k_pos.ne']
  have hprod_le_half : α⁻¹ * (δ * Real.sqrt k) ≤ 1 / 2 := by
    calc α⁻¹ * (δ * Real.sqrt k)
        ≤ 2 * (1 / 4) := mul_le_mul hα_inv_le hδk_le (by positivity) zero_le_two
      _ = 1 / 2 := by norm_num
  have hstep1 : bochnerNorm uniformProdMeasure 2 Phat ≤
      2 * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) +
        (1 / 2) * bochnerNorm uniformProdMeasure 2 Phat := by
    have hmul := mul_le_mul_of_nonneg_left
      (hPhat_rms.trans (add_le_add_right hclose_hat _)) (inv_nonneg.mpr hα_pos.le)
    rw [mul_add, ← mul_assoc] at hmul
    have hq_le := mul_le_mul_of_nonneg_right hα_inv_le
      (Real.sqrt_nonneg ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2))
    have hp_le := mul_le_mul_of_nonneg_right hprod_le_half
      (bochnerNorm_nonneg uniformProdMeasure 2 Phat)
    rw [mul_assoc] at hmul
    linarith [hPhat_L2.trans hmul]
  have hstep2 : bochnerNorm uniformProdMeasure 2 Phat ≤
      4 * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) := by
    linarith
  have hQhat_rms : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) ≤
      Real.sqrt (empiricalLossSq x_sample Y_label Qhat) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2) := by
    rw [empiricalLossSq_apply]
    have hsplit : ∀ i : Fin m, Qhat (x_sample i) =
        (Qhat (x_sample i) - Y_label i) + Y_label i := fun _ ↦ by abel
    have hsum_eq : (∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) =
        ∑ i : Fin m, ‖(Qhat (x_sample i) - Y_label i) + Y_label i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hsplit i]
    rw [hsum_eq]
    have h := empRms_add_le_local (fun i ↦ Qhat (x_sample i) - Y_label i) Y_label
    have hrev : (∑ i : Fin m, ‖Qhat (x_sample i) - Y_label i‖ ^ 2) =
        ∑ i : Fin m, ‖Y_label i - Qhat (x_sample i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
    rwa [hrev] at h
  let N_zero := dnoCoreANN ω k d_X d_Y δ ∅ 0
  have hN_zero_mem : N_zero ∈ tanhDNOClass ω k d_X d_Y δ :=
    zero_dnoCoreANN_mem_tanhDNOClass (zero_le_one.trans hk) d_X d_Y δ
  have hloss_Nhat : empiricalLossSq X_sample Y_label
      (fun u ↦ D_Y (annRealizeVec d_X d_Y Nhat (E_hat u))) =
      empiricalLossSq x_sample Y_label Qhat := by
    simp only [empiricalLossSq_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hx_trunc i, hNhat_rep (x_sample i)]
  have hloss_zero : empiricalLossSq X_sample Y_label
      (fun u ↦ D_Y (annRealizeVec d_X d_Y N_zero (E_hat u))) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2 := by
    simp only [N_zero, empiricalLossSq_apply, annRealizeVec_zero_dnoCoreANN, map_zero, sub_zero]
  have hopt_zero : Real.sqrt (empiricalLossSq x_sample Y_label Qhat) ≤
      σ * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2) + τ := by
    rw [← hloss_Nhat, ← hloss_zero]
    exact sqrt_empiricalLossSq_le_of_isApproxMinimizer
      (fun _ ↦ empiricalLossSq_nonneg _ _ _) (zero_le_one.trans hσ) hτ hNhat hN_zero_mem
  have hQhat_le : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) ≤
      (1 + σ) * (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m) + τ := by
    have h1 : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Qhat (x_sample i)‖ ^ 2) ≤
        (1 + σ) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖Y_label i‖ ^ 2) + τ := by
      linarith
    exact h1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hY_rms (by linarith)) le_rfl)
  calc bochnerNorm uniformProdMeasure 2 Phat
      ≤ 4 * ((1 + σ) * (M_F + Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt m) + τ) :=
        hstep2.trans (mul_le_mul_of_nonneg_left hQhat_le (by norm_num))
    _ = 4 * ((1 + σ) * M_F +
          (1 + σ) / Real.sqrt m * Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) + τ) := by
        ring

private lemma continuous_finset_sum_local {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Out-of-distribution $L^\infty_{\mu_{\mathcal{X}}}$ triangle reduction from an encoder-decoder
estimator $\hat{F}(u) = D_{\mathcal{Y}}(\hat{N}(\hat{\mathcal{E}}_{\mathcal{X}}(u)))$ to its
associated polynomial $\hat{P}$ on the pushforward measure $\mathcal{E}_{\mathcal{X}} \sharp
\mu_{\mathcal{X}}$. -/
theorem bochnerNorm_top_dno_error_le_poly_error {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j)
    {k δ : ℝ} (hδ : 0 < δ) {d_X d_Y : ℕ}
    (E_inf : X → (ℕ → ℝ)) (E_hat : X → (Fin d_X → ℝ)) (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
    (hE_meas : Measurable E_inf)
    (hE_trunc : ∀ u, truncCoords d_X (E_inf u) = E_hat u)
    {μ_X : Measure X} (hμ_supp : ∀ᵐ u ∂μ_X, E_inf u ∈ hyperrectBox ω)
    {F_true : X → Y} {f : (ℕ → ℝ) → Y} (hFf : ∀ u, F_true u = f (E_inf u))
    (hf_cont : ContinuousOn f (hyperrectBox ω))
    {Nhat : NeuralNetwork.ANN}
    {S_hat : Finset (ℕ →₀ ℕ)} (hS_hat : S_hat ∈ polyCalS (oodWeight ω) k)
    {chat : (ℕ →₀ ℕ) → Y}
    (hNhat_rep : ∀ x : ℕ → ℝ,
      D_Y (annRealizeVec d_X d_Y Nhat (truncCoords d_X x)) =
        ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n) :
    let Phat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, tensorLegPoly n x • chat n
    let Fhat : X → Y := fun u ↦ D_Y (annRealizeVec d_X d_Y Nhat (E_hat u))
    bochnerNorm μ_X ⊤ (F_true - Fhat) ≤
      bochnerNorm (μ_X.map E_inf) ⊤ (f - Phat) +
        δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat := by
  intro Phat Fhat
  let Qhat : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S_hat, basisScalarEval ω k δ n x • chat n
  have hμ_map_supp : ∀ᵐ x ∂(μ_X.map E_inf), x ∈ hyperrectBox ω :=
    (ae_map_iff hE_meas.aemeasurable (measurableSet_hyperrectBox ω)).mpr hμ_supp
  have hPhat_cont : Continuous Phat :=
    continuous_finset_sum_local S_hat fun n _ ↦ (continuous_tensorLegPoly n).smul continuous_const
  have hQhat_cont : Continuous Qhat :=
    continuous_finset_sum_local S_hat fun n _ ↦
      (continuous_basisScalarEval ω k δ n).smul continuous_const
  have hfP_mem : MemLp (f - Phat) ⊤ (μ_X.map E_inf) :=
    memLp_top_of_continuousOn_hyperrectBox hμ_map_supp (hf_cont.sub hPhat_cont.continuousOn)
  have hfP_comp_mem : MemLp ((f - Phat) ∘ E_inf) ⊤ μ_X := by
    obtain ⟨C, hC⟩ := (isCompact_hyperrectBox ω).exists_bound_of_continuousOn
      (hf_cont.sub hPhat_cont.continuousOn)
    exact memLp_top_of_bound
      (hfP_mem.aestronglyMeasurable.comp_measurable hE_meas) C
      (hμ_supp.mono fun u hu ↦ hC (E_inf u) hu)
  have hPQ_mem : MemLp (Phat - Qhat) ⊤ (μ_X.map E_inf) :=
    memLp_top_of_continuousOn_hyperrectBox hμ_map_supp (hPhat_cont.sub hQhat_cont).continuousOn
  have hPQ_comp_mem : MemLp ((Phat - Qhat) ∘ E_inf) ⊤ μ_X := by
    refine memLp_top_of_bound
      (hPQ_mem.aestronglyMeasurable.comp_measurable hE_meas)
      (δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat) ?_
    filter_upwards [hμ_supp] with u hu
    exact closeness_polys_dnns_sqrt_k hω hδ hS_hat chat hu
  have hsplit : F_true - Fhat = ((f - Phat) ∘ E_inf) + ((Phat - Qhat) ∘ E_inf) := by
    ext u
    have hFu : Fhat u = Qhat (E_inf u) := by
      dsimp only [Fhat]
      rw [← hE_trunc u, hNhat_rep (E_inf u)]
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, hFf u, hFu]
    abel
  have hle_eLp : eLpNorm (F_true - Fhat) ⊤ μ_X ≤
      eLpNorm ((f - Phat) ∘ E_inf) ⊤ μ_X + eLpNorm ((Phat - Qhat) ∘ E_inf) ⊤ μ_X := by
    rw [hsplit]
    exact eLpNorm_add_le le_top
  have hne := ENNReal.add_ne_top.mpr ⟨hfP_comp_mem.eLpNorm_ne_top, hPQ_comp_mem.eLpNorm_ne_top⟩
  have htri : bochnerNorm μ_X ⊤ (F_true - Fhat) ≤
      bochnerNorm μ_X ⊤ ((f - Phat) ∘ E_inf) + bochnerNorm μ_X ⊤ ((Phat - Qhat) ∘ E_inf) := by
    rw [bochnerNorm_def, bochnerNorm_def, bochnerNorm_def,
      ← ENNReal.toReal_add hfP_comp_mem.eLpNorm_ne_top hPQ_comp_mem.eLpNorm_ne_top]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hle_eLp) hne).mpr hle_eLp
  have heq_map : bochnerNorm μ_X ⊤ ((f - Phat) ∘ E_inf) =
      bochnerNorm (μ_X.map E_inf) ⊤ (f - Phat) := by
    rw [bochnerNorm_def, bochnerNorm_def,
      eLpNorm_map_measure hfP_mem.aestronglyMeasurable hE_meas.aemeasurable]
  have hPQ_bd : bochnerNorm μ_X ⊤ ((Phat - Qhat) ∘ E_inf) ≤
      δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat := by
    refine bochnerNorm_top_le_of_ae_bound
      (mul_nonneg (mul_nonneg hδ.le (Real.sqrt_nonneg k)) (bochnerNorm_nonneg _ _ _)) ?_
    filter_upwards [hμ_supp] with u hu
    exact closeness_polys_dnns_sqrt_k hω hδ hS_hat chat hu
  linarith

private noncomputable def evalDnoSampleLinear {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (ω : ℕ → ℝ) (k δ : ℝ) {d_Y m : ℕ}
    (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y) (x : Fin m → (ℕ → ℝ))
    (S : Finset (ℕ →₀ ℕ)) : (S → (Fin d_Y → ℝ)) →ₗ[ℝ] PiLp 2 (fun _ : Fin m ↦ Y) where
  toFun v := WithLp.toLp 2 fun i ↦ ∑ n : S, basisScalarEval ω k δ n.1 (x i) • D_Y (v n)
  map_add' v₁ v₂ := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun n _ ↦ smul_comm (basisScalarEval ω k δ n.1 (x i)) r (D_Y (v n))

private lemma ofLp_evalDnoSampleLinear {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (ω : ℕ → ℝ) (k δ : ℝ) {d_Y m : ℕ}
    (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y) (x : Fin m → (ℕ → ℝ))
    (S : Finset (ℕ →₀ ℕ)) (v : S → (Fin d_Y → ℝ)) (i : Fin m) :
    (evalDnoSampleLinear ω k δ D_Y x S v).ofLp i =
      ∑ n : S, basisScalarEval ω k δ n.1 (x i) • D_Y (v n) := rfl

/-- Existence of an exact empirical least-squares minimizer $\hat{N} \in \mathcal{N}$ over
`tanhDNOClass ω k d_X d_Y δ` for any real inner-product space $Y$ (including infinite-dimensional
Hilbert spaces, since $\mathrm{range}(D_{\mathcal{Y}})$ is finite-dimensional). -/
theorem exists_isExactMinimizer_tanhDNOClass {X Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k : ℝ} (hk : 0 ≤ k)
    {d_X d_Y m : ℕ} (hd_X : Nat.ceil k ≤ d_X) (δ : ℝ)
    (E_hat : X → (Fin d_X → ℝ)) (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
    (X_sample : Fin m → X) (Y_label : Fin m → Y) :
    ∃ Nhat : NeuralNetwork.ANN,
      IsExactMinimizer
        (fun N ↦ empiricalLossSq X_sample Y_label
          (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u))))
        (tanhDNOClass ω k d_X d_Y δ) Nhat := by
  classical
  let x_sample : Fin m → (ℕ → ℝ) := fun i ↦ extendFinCoords (E_hat (X_sample i))
  have hx_trunc : ∀ i, truncCoords d_X (x_sample i) = E_hat (X_sample i) := fun i ↦
    truncCoords_extendFinCoords _
  let yE : PiLp 2 (fun _ : Fin m ↦ Y) := WithLp.toLp 2 Y_label
  have hloss_eq : ∀ g : X → Y, empiricalLossSq X_sample Y_label g =
      (m : ℝ)⁻¹ * ‖yE - WithLp.toLp 2 (fun i ↦ g (X_sample i))‖ ^ 2 := fun g ↦ by
    rw [empiricalLossSq_apply, PiLp.norm_sq_eq_of_L2]
    simp [yE]
  have hex_S : ∀ S ∈ polyCalS (oodWeight ω) k,
      ∃ NS ∈ tanhDNOClass ω k d_X d_Y δ,
        ∀ c : (ℕ →₀ ℕ) → Y,
          (∀ n ∈ S, c n ∈ (LinearMap.range D_Y.toLinearMap : Set Y)) →
          empiricalLossSq X_sample Y_label
              (fun u ↦ D_Y (annRealizeVec d_X d_Y NS (E_hat u))) ≤
            empiricalLossSq x_sample Y_label
              (fun z ↦ ∑ n ∈ S, basisScalarEval ω k δ n z • c n) := by
    intro S hS
    let L_map := evalDnoSampleLinear ω k δ D_Y x_sample S
    let KS : Submodule ℝ (PiLp 2 (fun _ : Fin m ↦ Y)) := LinearMap.range L_map
    have _ : FiniteDimensional ℝ KS := LinearMap.finiteDimensional_range L_map
    obtain ⟨v₀, hv₀⟩ := LinearMap.mem_range.mp (KS.starProjection_apply_mem yE)
    let c₀ : (ℕ →₀ ℕ) → Y := fun n ↦ if hn : n ∈ S then D_Y (v₀ ⟨n, hn⟩) else 0
    have hc₀ : ∀ n ∈ S, c₀ n ∈ (LinearMap.range D_Y.toLinearMap : Set Y) := fun n hn ↦ by
      dsimp only [c₀]
      split_ifs
      exact ⟨v₀ ⟨n, hn⟩, rfl⟩
    obtain ⟨NS, hNS_mem, hNS_rep⟩ := exists_mem_tanhDNOClass_of_coeffs hω hd_X D_Y hS hc₀
    have hNS_vec : WithLp.toLp 2
        (fun i ↦ D_Y (annRealizeVec d_X d_Y NS (E_hat (X_sample i)))) =
        KS.starProjection yE := by
      rw [← hv₀]
      ext i
      rw [WithLp.ofLp_toLp, ← hx_trunc i, hNS_rep (x_sample i), ofLp_evalDnoSampleLinear,
        ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      dsimp only [c₀]
      split_ifs with h
      · rfl
      · exact absurd n.2 h
    refine ⟨NS, hNS_mem, fun c hc ↦ ?_⟩
    let v : S → (Fin d_Y → ℝ) := fun n ↦ Classical.choose (hc n.1 n.2)
    have hv_eval : WithLp.toLp 2
        (fun i ↦ ∑ n ∈ S, basisScalarEval ω k δ n (x_sample i) • c n) = L_map v := by
      ext i
      rw [WithLp.ofLp_toLp, ofLp_evalDnoSampleLinear, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      exact (Classical.choose_spec (hc n.1 n.2)).symm
    have hmin_norm : ‖yE - KS.starProjection yE‖ ≤ ‖yE - L_map v‖ := by
      have horth_zero : KSᗮ.starProjection (L_map v) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ v)
      rw [← Submodule.starProjection_orthogonal_val,
        show KSᗮ.starProjection yE = KSᗮ.starProjection (yE - L_map v) by
          rw [map_sub, horth_zero, sub_zero]]
      exact KSᗮ.norm_starProjection_apply_le _
    have hloss_c : empiricalLossSq x_sample Y_label
        (fun z ↦ ∑ n ∈ S, basisScalarEval ω k δ n z • c n) =
        (m : ℝ)⁻¹ * ‖yE - L_map v‖ ^ 2 := by
      rw [empiricalLossSq_apply, ← hv_eval, PiLp.norm_sq_eq_of_L2]
      simp [yE]
    rw [hloss_eq, hNS_vec, hloss_c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmin_norm 2)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  let J_N : NeuralNetwork.ANN → ℝ := fun N ↦
    empiricalLossSq X_sample Y_label (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u)))
  choose NS hNS_mem hNS_opt using fun (S : polyCalSFinset (oodWeight ω) k) ↦
    hex_S S.1 (mem_polyCalSFinset_iff.mp S.2)
  have hne : (Finset.univ : Finset (polyCalSFinset (oodWeight ω) k)).Nonempty :=
    ⟨⟨∅, empty_mem_polyCalSFinset hk⟩, Finset.mem_univ _⟩
  obtain ⟨S_star, _, hS_star_min⟩ :=
    Finset.exists_min_image Finset.univ (fun S ↦ J_N (NS S)) hne
  refine ⟨NS S_star, isExactMinimizer_iff.mpr ⟨hNS_mem S_star, fun N hN ↦ ?_⟩⟩
  obtain ⟨S, hS, c, hc, hN_rep⟩ := exists_coeffs_of_mem_tanhDNOClass hω hd_X D_Y hN
  let S_sub : polyCalSFinset (oodWeight ω) k := ⟨S, mem_polyCalSFinset_iff.mpr hS⟩
  have hN_loss : J_N N =
      empiricalLossSq x_sample Y_label (fun z ↦ ∑ n ∈ S, basisScalarEval ω k δ n z • c n) := by
    dsimp only [J_N]
    simp only [empiricalLossSq_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hx_trunc i, hN_rep (x_sample i)]
  change J_N (NS S_star) ≤ J_N N
  rw [hN_loss]
  exact (hS_star_min S_sub (Finset.mem_univ _)).trans (hNS_opt S_sub c hc)

end MinimizerReduction

end Papers.arxiv_2609_36709
