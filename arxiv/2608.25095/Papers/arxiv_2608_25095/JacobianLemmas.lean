module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25095.PowerFlow
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Auxiliary Jacobian Lemmas and Local Fixed-Point Implicit Function Theorem

Formalizes the auxiliary Jacobian bounds, chain rules, operator-product identities, and local
implicit differentiation supporting Proposition 1 (`prop:approx_error`) of `arXiv:2608.25095v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25095.le_matrix_ineq`, `le_matrix_ineq_inv`: Lemma 3 (`le:matrix_ineq`)
  for rectangular continuous $\mathbb{R}$-linear operators and its explicit Neumann-series inverse
  form via `Units.oneSub`.
* `Papers.arxiv_2608_25095.jacVPsi`, `jacSPsi`, `mStepApproxJac`: Real Fréchet Jacobians
  (`fderiv ℝ`) $J_{\mathbf{v}}\Phi_M$, $J_{\mathbf{s}}\Phi_M$, and $M$-step truncated Jacobian
  $J_{\mathbf{s}}^{(M)}\mathbf{v}_k(\mathbf{s}) =
  J_{\mathbf{s}}\psi_M(\mathbf{v}_{k-M}, \mathbf{s})$.
* `Papers.arxiv_2608_25095.opDescProd`, `norm_opDescProd_le`, `le_product_identity`,
  `norm_opDescProd_sub_le`: Descending operator products and Lemma 5 (`le:product_identity`).
* `Papers.arxiv_2608_25095.hasFDerivAt_psiIter_v`, `hasFDerivAt_psiIter_s`, `le_Jac_M_bounds`:
  Exact chain rules for $\psi_M$ and Lemma 4 (`le:Jac_M_bounds`).
* `Papers.arxiv_2608_25095.fixedPoint_fderiv_relation`: Local-neighborhood implicit
  differentiation identity at a differentiable fixed-point branch.
* `Papers.arxiv_2608_25095.hasStrictFDerivAt_powerFlowMap_prod`,
  `exists_local_fixedPoint_branch`: Strict differentiability of the power-flow residual and
  Implicit Function Theorem existence and uniqueness of a local differentiable fixed-point branch.

## Source correspondence

* `le:matrix_ineq` (`appendix.tex:330-332`).
* `le:Jac_M_bounds` (`appendix.tex:334-353`).
* `le:product_identity` (`appendix.tex:355-374`).
* Implicit differentiation of $\mathbf{v}_\star(\mathbf{s})$ (`appendix.tex:396-397`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Operator Topology

/-! ### Lemma 3 (`le:matrix_ineq`) -/

section MatrixInequality

/-- **Lemma 3** (Matrix perturbation inequality): For continuous $\mathbb{R}$-linear operators
$A : E \to E$ and $B, \tilde{B}, J_\star : F \to E$ with $\|A\| < 1$ and $(I - A) J_\star = B$,
$\|J_\star - \tilde{B}\| \le \frac{\|A\|}{1 - \|A\|} \|B\| + \|B - \tilde{B}\|$. -/
theorem le_matrix_ineq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E) (B Btilde Jstar : F →L[ℝ] E) (hA : ‖A‖ < 1)
    (hJ : Jstar - A.comp Jstar = B) :
    ‖Jstar - Btilde‖ ≤ (‖A‖ / (1 - ‖A‖)) * ‖B‖ + ‖B - Btilde‖ := by
  have h1A : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have hJeq : Jstar = B + A.comp Jstar := sub_eq_iff_eq_add.mp hJ
  have hJnorm : ‖Jstar‖ ≤ ‖B‖ / (1 - ‖A‖) := by
    rw [le_div_iff₀ h1A]
    have htri : ‖Jstar‖ ≤ ‖B‖ + ‖A‖ * ‖Jstar‖ := by
      calc
        ‖Jstar‖ = ‖B + A.comp Jstar‖ := by rw [← hJeq]
        _ ≤ ‖B‖ + ‖A.comp Jstar‖ := norm_add_le _ _
        _ ≤ ‖B‖ + ‖A‖ * ‖Jstar‖ :=
            add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le A Jstar)
    linarith
  have hJB : ‖Jstar - B‖ ≤ (‖A‖ / (1 - ‖A‖)) * ‖B‖ := by
    have hsub : Jstar - B = A.comp Jstar := sub_eq_iff_eq_add'.mpr hJeq
    rw [hsub]
    calc
      ‖A.comp Jstar‖ ≤ ‖A‖ * ‖Jstar‖ := ContinuousLinearMap.opNorm_comp_le A Jstar
      _ ≤ ‖A‖ * (‖B‖ / (1 - ‖A‖)) := mul_le_mul_of_nonneg_left hJnorm (norm_nonneg A)
      _ = (‖A‖ / (1 - ‖A‖)) * ‖B‖ := by ring
  calc
    ‖Jstar - Btilde‖ = ‖(Jstar - B) + (B - Btilde)‖ := by abel_nf
    _ ≤ ‖Jstar - B‖ + ‖B - Btilde‖ := norm_add_le _ _
    _ ≤ (‖A‖ / (1 - ‖A‖)) * ‖B‖ + ‖B - Btilde‖ := add_le_add hJB le_rfl

/-- **Lemma 3** (Explicit inverse form): When $E$ is complete and $\|A\| < 1$, $(I - A)$ is
invertible via `Units.oneSub`, and
$\|(I - A)^{-1} B - \tilde{B}\| \le \frac{\|A\|}{1 - \|A\|} \|B\| + \|B - \tilde{B}\|$. -/
theorem le_matrix_ineq_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E) (B Btilde : F →L[ℝ] E) (hA : ‖A‖ < 1) :
    ‖(((Units.oneSub A hA)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).comp B - Btilde‖ ≤
      (‖A‖ / (1 - ‖A‖)) * ‖B‖ + ‖B - Btilde‖ := by
  refine le_matrix_ineq A B Btilde
    ((((Units.oneSub A hA)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).comp B) hA ?_
  have hmul : (1 - A : E →L[ℝ] E) *
      (((Units.oneSub A hA)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 := by
    have h := (Units.oneSub A hA).mul_inv
    have hv : ((Units.oneSub A hA : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 - A := rfl
    rw [← hv]
    exact_mod_cast h
  ext x
  have hx := DFunLike.congr_fun hmul (B x)
  simpa [ContinuousLinearMap.mul_def] using hx

end MatrixInequality

/-! ### Real Fréchet Jacobians of $\psi_M$ and Descending Operator Products -/

section IteratedJacobians

/-- Real Fréchet derivative $J_{\mathbf{v}}\Phi_M(\mathbf{v}, \mathbf{s})$ of the $M$-fold
power-flow map $\mathbf{v}' \mapsto \psi_M(\mathbf{v}', \mathbf{s})$. -/
noncomputable def jacVPsi {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v s : Fin N_p → ℂ) :
    (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  fderiv ℝ (fun v' ↦ psiIter R w M v' s) v

lemma jacVPsi_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v s : Fin N_p → ℂ) :
    jacVPsi R w M v s = fderiv ℝ (fun v' ↦ psiIter R w M v' s) v := by rfl

/-- Real Fréchet derivative $J_{\mathbf{s}}\Phi_M(\mathbf{v}, \mathbf{s})$ of the $M$-fold
power-flow map $\mathbf{s}' \mapsto \psi_M(\mathbf{v}, \mathbf{s}')$. -/
noncomputable def jacSPsi {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v s : Fin N_p → ℂ) :
    (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  fderiv ℝ (fun s' ↦ psiIter R w M v s') s

lemma jacSPsi_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v s : Fin N_p → ℂ) :
    jacSPsi R w M v s = fderiv ℝ (fun s' ↦ psiIter R w M v s') s := by rfl

/-- $M$-step truncated Jacobian $J_{\mathbf{s}}^{(M)}\mathbf{v}_k(\mathbf{s}) =
J_{\mathbf{s}}\psi_M(\mathbf{v}_{k-M}, \mathbf{s})$. -/
noncomputable def mStepApproxJac {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M k : ℕ) (vInit s : Fin N_p → ℂ) :
    (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  jacSPsi R w M (psiIter R w (k - M) vInit s) s

lemma mStepApproxJac_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M k : ℕ) (vInit s : Fin N_p → ℂ) :
    mStepApproxJac R w M k vInit s = jacSPsi R w M (psiIter R w (k - M) vInit s) s := by rfl

/-- Descending operator product $\prod_{t=a}^{a+d-1} \mathbf{M}_t =
\mathbf{M}_{a+d-1} \circ \dots \circ \mathbf{M}_a$. -/
def opDescProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → (E →L[ℝ] E)) (a : ℕ) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | d + 1 => (M (a + d)).comp (opDescProd M a d)

@[simp]
lemma opDescProd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → (E →L[ℝ] E)) (a : ℕ) :
    opDescProd M a 0 = ContinuousLinearMap.id ℝ E := by rfl

@[simp]
lemma opDescProd_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → (E →L[ℝ] E)) (a d : ℕ) :
    opDescProd M a (d + 1) = (M (a + d)).comp (opDescProd M a d) := by rfl

private lemma comp_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (L : E →L[ℝ] E) (s : Finset ι) (f : ι → (E →L[ℝ] E)) :
    L.comp (∑ i ∈ s, f i) = ∑ i ∈ s, L.comp (f i) := by
  ext x : 1
  simp

private lemma hasFDerivAt_id_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x :=
  hasFDerivAt_id x

private lemma hasFDerivAt_const_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : E) :
    HasFDerivAt (fun _ : E ↦ c) (0 : E →L[ℝ] F) x :=
  hasFDerivAt_const c x

/-- If $\|M_t\| \le \beta$ for all $t \in [a, a + d)$, then
$\|\prod_{t=a}^{a+d-1} M_t\| \le \beta^d$. -/
lemma norm_opDescProd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → (E →L[ℝ] E)) (a d : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hM : ∀ t < d, ‖M (a + t)‖ ≤ β) :
    ‖opDescProd M a d‖ ≤ β ^ d := by
  induction d with
  | zero =>
    rw [opDescProd_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ d ih =>
    rw [opDescProd_succ, pow_succ']
    calc
      ‖(M (a + d)).comp (opDescProd M a d)‖
        ≤ ‖M (a + d)‖ * ‖opDescProd M a d‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ β * β ^ d :=
          mul_le_mul (hM d (Nat.lt_succ_self d))
            (ih fun t ht ↦ hM t (Nat.lt_succ_of_lt ht))
            (norm_nonneg _) hβ

/-- **Lemma 5** (Product telescoping identity): For descending products of $r$ operators
$\mathbf{M}_t, \mathbf{N}_t$,
$\prod_{t=0}^{r-1} \mathbf{M}_{a+t} - \prod_{t=0}^{r-1} \mathbf{N}_{a+t} =
\sum_{s=0}^{r-1} \bigl(\prod_{t=s+1}^{r-1} \mathbf{M}_{a+t}\bigr)
(\mathbf{M}_{a+s} - \mathbf{N}_{a+s})
\bigl(\prod_{t=0}^{s-1} \mathbf{N}_{a+t}\bigr)$. -/
theorem le_product_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M N : ℕ → (E →L[ℝ] E)) (a r : ℕ) :
    opDescProd M a r - opDescProd N a r =
      ∑ s ∈ Finset.range r,
        (opDescProd M (a + s + 1) (r - 1 - s)).comp
          (((M (a + s) - N (a + s))).comp (opDescProd N a s)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : opDescProd M a (r + 1) - opDescProd N a (r + 1) =
        (M (a + r)).comp (opDescProd M a r - opDescProd N a r) +
          (M (a + r) - N (a + r)).comp (opDescProd N a r) := by
      ext x : 1
      simp
    rw [hsplit, ih, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, opDescProd_zero,
      ContinuousLinearMap.id_comp, comp_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hsub : r - s = (r - 1 - s) + 1 := by omega
    have hadd : (a + s + 1) + (r - 1 - s) = a + r := by omega
    rw [hsub, opDescProd_succ, hadd, ContinuousLinearMap.comp_assoc]

/-- Norm bound for the difference of two descending products of length $r$ when all factors are
bounded by $\beta$:
$\left\|\prod_{t=0}^{r-1} \mathbf{M}_{a+t} - \prod_{t=0}^{r-1} \mathbf{N}_{a+t}\right\| \le
\sum_{s=0}^{r-1} \beta^{r - 1} \|\mathbf{M}_{a+s} - \mathbf{N}_{a+s}\|$. -/
lemma norm_opDescProd_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M N : ℕ → (E →L[ℝ] E)) (a r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hM : ∀ t < r, ‖M (a + t)‖ ≤ β) (hN : ∀ t < r, ‖N (a + t)‖ ≤ β) :
    ‖opDescProd M a r - opDescProd N a r‖ ≤
      ∑ s ∈ Finset.range r, β ^ (r - 1) * ‖M (a + s) - N (a + s)‖ := by
  rw [le_product_identity]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [Finset.mem_range] at hs
  have h1 : ‖opDescProd M (a + s + 1) (r - 1 - s)‖ ≤ β ^ (r - 1 - s) := by
    refine norm_opDescProd_le M (a + s + 1) (r - 1 - s) hβ fun t ht ↦ ?_
    have hidx : (a + s + 1) + t = a + (s + 1 + t) := by omega
    rw [hidx]
    exact hM (s + 1 + t) (by omega)
  have h2 : ‖opDescProd N a s‖ ≤ β ^ s :=
    norm_opDescProd_le N a s hβ fun t ht ↦ hN t (lt_trans ht hs)
  have hpow : β ^ (r - 1 - s) * β ^ s = β ^ (r - 1) := by
    rw [← pow_add, show r - 1 - s + s = r - 1 by omega]
  calc
    ‖(opDescProd M (a + s + 1) (r - 1 - s)).comp
        ((M (a + s) - N (a + s)).comp (opDescProd N a s))‖
      ≤ ‖opDescProd M (a + s + 1) (r - 1 - s)‖ *
          (‖M (a + s) - N (a + s)‖ * ‖opDescProd N a s‖) :=
        le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ β ^ (r - 1 - s) * (‖M (a + s) - N (a + s)‖ * β ^ s) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hβ _)
    _ = (β ^ (r - 1 - s) * β ^ s) * ‖M (a + s) - N (a + s)‖ := by ring
    _ = β ^ (r - 1) * ‖M (a + s) - N (a + s)‖ := by rw [hpow]

/-! ### Chain Rules and Lemma 4 (`le:Jac_M_bounds`) -/

/-- Exact chain rule for $\mathbf{v}' \mapsto \psi_M(\mathbf{v}', \mathbf{s})$:
$J_{\mathbf{v}}\Phi_M(\mathbf{v}_0, \mathbf{s}) =
\prod_{t=0}^{M-1} J_{\mathbf{v}}\mathbf{G}(\psi_t(\mathbf{v}_0, \mathbf{s}), \mathbf{s})$. -/
theorem hasFDerivAt_psiIter_v {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v0 s : Fin N_p → ℂ)
    (hv0 : ∀ t < M, ∀ i : Fin N_p, psiIter R w t v0 s i ≠ 0) :
    HasFDerivAt (fun v' ↦ psiIter R w M v' s)
      (opDescProd (fun t ↦ jacVGExplicit R (psiIter R w t v0 s) s) 0 M) v0 := by
  induction M with
  | zero =>
    simpa using hasFDerivAt_id_real v0
  | succ M ih =>
    have ih' := ih fun t ht ↦ hv0 t (Nat.lt_succ_of_lt ht)
    have hstep := hasFDerivAt_powerFlowMap_comp R w ih'
      (hasFDerivAt_const_real s v0) (hv0 M (Nat.lt_succ_self M))
    simpa [opDescProd_succ] using hstep

/-- Exact chain rule for $\mathbf{s}' \mapsto \psi_M(\mathbf{v}_0, \mathbf{s}')$:
$J_{\mathbf{s}}\Phi_M(\mathbf{v}_0, \mathbf{s}) =
\sum_{m=0}^{M-1} \bigl(\prod_{t=m+1}^{M-1} \mathbf{A}_t\bigr)\mathbf{B}_m$. -/
theorem hasFDerivAt_psiIter_s {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M : ℕ) (v0 s : Fin N_p → ℂ)
    (hv0 : ∀ t < M, ∀ i : Fin N_p, psiIter R w t v0 s i ≠ 0) :
    HasFDerivAt (fun s' ↦ psiIter R w M v0 s')
      (∑ m ∈ Finset.range M,
        (opDescProd (fun t ↦ jacVGExplicit R (psiIter R w t v0 s) s) (m + 1) (M - 1 - m)).comp
          (jacSGExplicit R (psiIter R w m v0 s))) s := by
  induction M with
  | zero =>
    simpa using hasFDerivAt_const_real v0 s
  | succ M ih =>
    have ih' := ih fun t ht ↦ hv0 t (Nat.lt_succ_of_lt ht)
    have hstep := hasFDerivAt_powerFlowMap_comp R w ih'
      (hasFDerivAt_id_real s) (hv0 M (Nat.lt_succ_self M))
    simp only [psiIter_succ]
    refine hstep.congr_fderiv ?_
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, comp_finset_sum, Nat.sub_self, opDescProd_zero,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsub : M - m = (M - 1 - m) + 1 := by omega
    have hadd : (m + 1) + (M - 1 - m) = M := by omega
    rw [hsub, opDescProd_succ, hadd, ContinuousLinearMap.comp_assoc]

/-- **Lemma 4** (Iterated Jacobian norm bounds): Under Assumption 1, at a fixed point
$\mathbf{v}_\star = \mathbf{G}(\mathbf{v}_\star, \mathbf{s})$ with
$(\mathbf{v}_\star, \mathbf{s}) \in \Omega$,
$\|J_{\mathbf{v}}\Phi_M(\mathbf{v}_\star, \mathbf{s})\|_\infty \le \beta^M$ and
$\|J_{\mathbf{s}}\Phi_M(\mathbf{v}_\star, \mathbf{s})\|_\infty \le
\frac{1 - \beta^M}{1 - \beta} L_{\mathbf{s}}$. -/
theorem le_Jac_M_bounds {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) (M : ℕ) {vStar s : Fin N_p → ℂ}
    (hfp : powerFlowMap R w vStar s = vStar)
    (hΩ : (vStar, s) ∈ operatingDomain sMax vMin) :
    ‖jacVPsi R w M vStar s‖ ≤ (betaConst R sMax vMin) ^ M ∧
      ‖jacSPsi R w M vStar s‖ ≤
        ((1 - (betaConst R sMax vMin) ^ M) / (1 - betaConst R sMax vMin)) *
          lipSConst R vMin := by
  have hv0 : ∀ t < M, ∀ i : Fin N_p, psiIter R w t vStar s i ≠ 0 := by
    intro t _ i
    rw [psiIter_of_fixedPoint R w vStar s hfp t]
    exact hAs.v_ne_zero hΩ i
  have hCont := lem_continuity hAs w hΩ hΩ hΩ
  have hAstar : ‖jacVGExplicit R vStar s‖ ≤ betaConst R sMax vMin := by
    rw [← jacVG_eq_explicit R w vStar s (hAs.v_ne_zero hΩ)]
    exact hCont.1
  have hBstar : ‖jacSGExplicit R vStar‖ ≤ lipSConst R vMin := by
    rw [← jacSG_eq_explicit R w vStar s]
    exact hCont.2.1
  constructor
  · rw [jacVPsi_def, (hasFDerivAt_psiIter_v R w M vStar s hv0).fderiv]
    refine norm_opDescProd_le _ 0 M hAs.betaConst_nonneg fun t _ ↦ ?_
    simpa [psiIter_of_fixedPoint R w vStar s hfp t] using hAstar
  · rw [jacSPsi_def, (hasFDerivAt_psiIter_s R w M vStar s hv0).fderiv]
    set β := betaConst R sMax vMin
    set Ls := lipSConst R vMin
    have hgeom : ∑ m ∈ Finset.range M, β ^ (M - 1 - m) * Ls =
        ((1 - β ^ M) / (1 - β)) * Ls := by
      rw [← Finset.sum_mul]
      congr 1
      have hrev : ∑ m ∈ Finset.range M, β ^ (M - 1 - m) = ∑ m ∈ Finset.range M, β ^ m :=
        Finset.sum_range_reflect (fun m ↦ β ^ m) M
      rw [hrev, geom_sum_eq (ne_of_lt hAs.betaConst_lt_one), ← neg_div_neg_eq]
      congr 1 <;> ring
    rw [← hgeom]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
    have h1 : ‖opDescProd (fun t ↦ jacVGExplicit R (psiIter R w t vStar s) s)
        (m + 1) (M - 1 - m)‖ ≤ β ^ (M - 1 - m) := by
      refine norm_opDescProd_le _ (m + 1) (M - 1 - m) hAs.betaConst_nonneg fun t _ ↦ ?_
      simpa [psiIter_of_fixedPoint R w vStar s hfp] using hAstar
    have h2 : ‖jacSGExplicit R (psiIter R w m vStar s)‖ ≤ Ls := by
      rw [psiIter_of_fixedPoint R w vStar s hfp m]
      exact hBstar
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hAs.betaConst_nonneg _))

end IteratedJacobians

/-! ### Local Implicit Differentiation and Implicit Function Theorem -/

section LocalImplicitBranch

/-- Local implicit differentiation identity at a fixed-point branch $\mathbf{v}_\star(\mathbf{s})$:
if $\mathbf{v}_\star(\mathbf{s}') = \mathbf{G}(\mathbf{v}_\star(\mathbf{s}'), \mathbf{s}')$ for
$\mathbf{s}'$ in a neighborhood of $\mathbf{s}$ and $\mathbf{v}_\star$ is
$\mathbb{R}$-differentiable at $\mathbf{s}$, then for every $M \in \mathbb{N}$,
$J_{\mathbf{s}}\mathbf{v}_\star(\mathbf{s}) -
J_{\mathbf{v}}\Phi_M(\mathbf{v}_\star(\mathbf{s}), \mathbf{s})
J_{\mathbf{s}}\mathbf{v}_\star(\mathbf{s}) =
J_{\mathbf{s}}\Phi_M(\mathbf{v}_\star(\mathbf{s}), \mathbf{s})$. -/
theorem fixedPoint_fderiv_relation {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) (M : ℕ) {vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ)}
    {s : Fin N_p → ℂ}
    (hfp : ∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s')
    (hΩ : (vStar s, s) ∈ operatingDomain sMax vMin)
    (hDiff : DifferentiableAt ℝ vStar s) :
    fderiv ℝ vStar s - (jacVPsi R w M (vStar s) s).comp (fderiv ℝ vStar s) =
      jacSPsi R w M (vStar s) s := by
  have hfps : powerFlowMap R w (vStar s) s = vStar s := hfp.self_of_nhds
  have hv0 : ∀ t < M, ∀ i : Fin N_p, psiIter R w t (vStar s) s i ≠ 0 := by
    intro t _ i
    rw [psiIter_of_fixedPoint R w (vStar s) s hfps t]
    exact hAs.v_ne_zero hΩ i
  have hChain : HasFDerivAt (fun s' ↦ psiIter R w M (vStar s') s')
      ((opDescProd (fun t ↦ jacVGExplicit R (psiIter R w t (vStar s) s) s) 0 M).comp
        (fderiv ℝ vStar s) +
       ∑ m ∈ Finset.range M,
        (opDescProd (fun t ↦ jacVGExplicit R (psiIter R w t (vStar s) s) s)
          (m + 1) (M - 1 - m)).comp
          (jacSGExplicit R (psiIter R w m (vStar s) s))) s := by
    induction M with
    | zero =>
      simpa using hDiff.hasFDerivAt
    | succ M ih =>
      have ih' := ih fun t ht ↦ hv0 t (Nat.lt_succ_of_lt ht)
      have hstep := hasFDerivAt_powerFlowMap_comp R w ih'
        (hasFDerivAt_id_real s) (hv0 M (Nat.lt_succ_self M))
      simp only [psiIter_succ]
      refine hstep.congr_fderiv ?_
      rw [opDescProd_succ, Nat.zero_add, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
        opDescProd_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.comp_add, comp_finset_sum, ContinuousLinearMap.comp_assoc, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hsub : M - m = (M - 1 - m) + 1 := by omega
      have hadd : (m + 1) + (M - 1 - m) = M := by omega
      rw [hsub, opDescProd_succ, hadd, ContinuousLinearMap.comp_assoc]
  have hev : (fun s' ↦ psiIter R w M (vStar s') s') =ᶠ[𝓝 s] vStar :=
    hfp.mono fun s' hs' ↦ psiIter_of_fixedPoint R w (vStar s') s' hs' M
  have hJeq : fderiv ℝ vStar s =
      (jacVPsi R w M (vStar s) s).comp (fderiv ℝ vStar s) + jacSPsi R w M (vStar s) s := by
    rw [jacVPsi_def, jacSPsi_def, (hasFDerivAt_psiIter_v R w M (vStar s) s hv0).fderiv,
      (hasFDerivAt_psiIter_s R w M (vStar s) s hv0).fderiv]
    exact hDiff.hasFDerivAt.unique (hChain.congr_of_eventuallyEq hev.symm)
  exact sub_eq_iff_eq_add'.mpr hJeq

/-- Strict $\mathbb{R}$-Fréchet differentiability of the power-flow residual
$(\mathbf{s}', \mathbf{v}') \mapsto \mathbf{v}' - \mathbf{G}(\mathbf{v}', \mathbf{s}')$ at
$(\mathbf{s}, \mathbf{v}_0)$ whenever $(v_0)_i \neq 0$ for all $i$. -/
theorem hasStrictFDerivAt_powerFlowMap_prod {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (w v₀ s : Fin N_p → ℂ)
    (hv0 : ∀ i : Fin N_p, v₀ i ≠ 0) :
    HasStrictFDerivAt
      (fun q : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ q.2 - powerFlowMap R w q.2 q.1)
      (ContinuousLinearMap.snd ℝ (Fin N_p → ℂ) (Fin N_p → ℂ) -
        ((jacVGExplicit R v₀ s).comp (ContinuousLinearMap.snd ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)) +
         (jacSGExplicit R v₀).comp (ContinuousLinearMap.fst ℝ (Fin N_p → ℂ) (Fin N_p → ℂ))))
      (s, v₀) := by
  let p : (Fin N_p → ℂ) × (Fin N_p → ℂ) := (s, v₀)
  let fstL : ((Fin N_p → ℂ) × (Fin N_p → ℂ)) →L[ℝ] (Fin N_p → ℂ) :=
    ContinuousLinearMap.fst ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)
  let sndL : ((Fin N_p → ℂ) × (Fin N_p → ℂ)) →L[ℝ] (Fin N_p → ℂ) :=
    ContinuousLinearMap.snd ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)
  let projCLM (i : Fin N_p) : (Fin N_p → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hcoord : ∀ i : Fin N_p,
      HasStrictFDerivAt
        (fun q : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ (star (q.2 i))⁻¹ * star (q.1 i))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (-(star (s i) * (star (v₀ i) ^ 2)⁻¹))).restrictScalars ℝ).comp
          (Complex.conjCLE.toContinuousLinearMap.comp ((projCLM i).comp sndL)) +
         ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            ((star (v₀ i))⁻¹)).restrictScalars ℝ).comp
          (Complex.conjCLE.toContinuousLinearMap.comp ((projCLM i).comp fstL))) p := by
    intro i
    have hui := Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt.comp p
      ((projCLM i).hasStrictFDerivAt.comp p (hasStrictFDerivAt_snd (p := p)))
    have hvi := Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt.comp p
      ((projCLM i).hasStrictFDerivAt.comp p (hasStrictFDerivAt_fst (p := p)))
    have hinv :=
      ((hasStrictDerivAt_inv (star_ne_zero.mpr (hv0 i))).hasStrictFDerivAt.restrictScalars ℝ).comp
        p hui
    have hprod := hinv.mul hvi
    change HasStrictFDerivAt
      (fun q : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ (star (q.2 i))⁻¹ * star (q.1 i)) _ p at hprod
    refine hprod.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dq ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply,
      projCLM, ContinuousLinearMap.proj_apply, fstL, sndL, p]
    ring
  have hpi : HasStrictFDerivAt
      (fun q : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ fun i ↦ (star (q.2 i))⁻¹ * star (q.1 i))
      (((diagCLM (fun i ↦ -(star (s i) * (star (v₀ i) ^ 2)⁻¹))).comp
          ((conjCLM N_p).comp sndL)) +
       ((diagCLM (fun i ↦ (star (v₀ i))⁻¹)).comp ((conjCLM N_p).comp fstL))) p := by
    refine (hasStrictFDerivAt_pi.mpr hcoord).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dq ↦ ?_
    ext i
    simp [projCLM]
    ring
  have hR := (hasStrictFDerivAt_const w p).add ((matrixMulVecCLM R).hasStrictFDerivAt.comp p hpi)
  have hG : HasStrictFDerivAt
      (fun q : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ powerFlowMap R w q.2 q.1)
      ((jacVGExplicit R v₀ s).comp sndL + (jacSGExplicit R v₀).comp fstL) p := by
    have heq : ((fun _ : (Fin N_p → ℂ) × (Fin N_p → ℂ) ↦ w) +
        fun q ↦ (matrixMulVecCLM R) fun i ↦ (star (q.2 i))⁻¹ * star (q.1 i)) =
        (fun q ↦ powerFlowMap R w q.2 q.1) := by
      ext q i
      simp [powerFlowMap_apply]
    rw [heq] at hR
    refine hR.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dq ↦ ?_
    ext i
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_add, jacVGExplicit_apply,
      jacSGExplicit_apply, matrixMulVecCLM_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
      diagCLM_apply, conjCLM_apply, neg_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact (hasStrictFDerivAt_snd (p := p)).sub hG

/-- Local Implicit Function Theorem for the multiphase power-flow fixed-point equation: under
Assumption 1, any fixed point $\mathbf{v}_0 = \mathbf{G}(\mathbf{v}_0, \mathbf{s})$ with
$(\mathbf{v}_0, \mathbf{s}) \in \Omega$ extends uniquely near $(\mathbf{s}, \mathbf{v}_0)$ to a
local fixed-point branch $\mathbf{v}_\star$ that is $\mathbb{R}$-differentiable at $\mathbf{s}$. -/
theorem exists_local_fixedPoint_branch {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w v₀ s : Fin N_p → ℂ)
    (hΩ : (v₀, s) ∈ operatingDomain sMax vMin)
    (hfp : powerFlowMap R w v₀ s = v₀) :
    ∃ vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ),
      vStar s = v₀ ∧
      (∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s') ∧
      DifferentiableAt ℝ vStar s ∧
      (∀ᶠ p in 𝓝 (s, v₀), powerFlowMap R w p.2 p.1 = p.2 ↔ vStar p.1 = p.2) := by
  let f : (Fin N_p → ℂ) × (Fin N_p → ℂ) → (Fin N_p → ℂ) :=
    fun q ↦ q.2 - powerFlowMap R w q.2 q.1
  let f' : ((Fin N_p → ℂ) × (Fin N_p → ℂ)) →L[ℝ] (Fin N_p → ℂ) :=
    ContinuousLinearMap.snd ℝ (Fin N_p → ℂ) (Fin N_p → ℂ) -
      ((jacVGExplicit R v₀ s).comp (ContinuousLinearMap.snd ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)) +
       (jacSGExplicit R v₀).comp (ContinuousLinearMap.fst ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)))
  have df : HasStrictFDerivAt f f' (s, v₀) :=
    hasStrictFDerivAt_powerFlowMap_prod R w v₀ s (hAs.v_ne_zero hΩ)
  have hAnorm : ‖jacVGExplicit R v₀ s‖ < 1 := by
    have hle : ‖jacVGExplicit R v₀ s‖ ≤ betaConst R sMax vMin := by
      rw [← jacVG_eq_explicit R w v₀ s (hAs.v_ne_zero hΩ)]
      exact (lem_continuity hAs w hΩ hΩ hΩ).1
    exact lt_of_le_of_lt hle hAs.betaConst_lt_one
  let u : ((Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ))ˣ := Units.oneSub (jacVGExplicit R v₀ s) hAnorm
  have hu_val : (u : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ)) = 1 - jacVGExplicit R v₀ s := rfl
  have hInr : f'.comp (ContinuousLinearMap.inr ℝ (Fin N_p → ℂ) (Fin N_p → ℂ)) =
      (u : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ)) := by
    rw [hu_val]
    ext dv
    simp [f']
  have if₂ : (f'.comp (ContinuousLinearMap.inr ℝ (Fin N_p → ℂ) (Fin N_p → ℂ))).IsInvertible := by
    rw [hInr]
    exact ContinuousLinearMap.IsInvertible.of_inverse u.val_inv u.inv_val
  let vStar : (Fin N_p → ℂ) → (Fin N_p → ℂ) := df.implicitFunctionOfProdDomain if₂
  have hf0 : f (s, v₀) = 0 := sub_eq_zero.mpr hfp.symm
  have hiff := df.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂
  have hvStar_s : vStar s = v₀ := (hiff.self_of_nhds).mp rfl
  have hloc_fp : ∀ᶠ s' in 𝓝 s, powerFlowMap R w (vStar s') s' = vStar s' := by
    refine (df.eventually_apply_implicitFunctionOfProdDomain if₂).mono fun s' hs' ↦ ?_
    rw [hf0] at hs'
    exact (sub_eq_zero.mp hs').symm
  have hDiff : DifferentiableAt ℝ vStar s :=
    (df.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂).hasFDerivAt.differentiableAt
  have huniq : ∀ᶠ p in 𝓝 (s, v₀), powerFlowMap R w p.2 p.1 = p.2 ↔ vStar p.1 = p.2 := by
    refine hiff.mono fun p hp ↦ ?_
    rw [hf0] at hp
    simpa [f, sub_eq_zero, eq_comm] using hp
  exact ⟨vStar, hvStar_s, hloc_fp, hDiff, huniq⟩

end LocalImplicitBranch

end Papers.arxiv_2608_25095
