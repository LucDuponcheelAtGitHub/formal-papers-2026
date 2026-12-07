module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_12982.UzawaFramework

/-!
# Ritz–Uzawa Optimization Approaches, PDE Simplifications, and Inexact Convergence

Formalization of Sections 2.4–2.6 and Appendix A of *RUNNs: Ritz-Uzawa Neural Networks for Solving
Variational Problems* (`arXiv:2603.12982v2`):

- **Combining Ritz and Uzawa (Section 2.4)**: variational objectives `residualRitzObj`,
  `correctionRitzObj`, `projUpdateObj`, and `twoStepUpdateObj`, exact equivalence of Approaches 1,
  2, and 3 to `uzawaIter` (`eq_uzawaIter_of_approach1`, `eq_uzawaIter_of_approach2`,
  `eq_uzawaIter_of_approach3`), and asymptotic behavior of minimal objective values.
- **Simplifications under Strong, Weak, and Ultra-Weak Formulations (Section 2.5)**:
  strong-formulation reduction to D$^2$RM (`strongBilinForm`, `strongCorrectionObj`,
  `strongProjUpdateObj`, `strongD2RMObj`, `twoStepUpdateObj_strongBilinForm_eq_strongD2RMObj`),
  weak-formulation reduction to Deep Ritz (`weakRitzObj`,
  `twoStepUpdateObj_eq_weakRitzObj_of_eq_inner`), and ultra-weak reduction to Adjoint Ritz with
  post-processing (`ultraWeakBilinForm`, `ultraWeakAdjointRitzObj`,
  `ultraWeak_postprocess_eq_variationalSol`).
- **Inexact Uzawa Convergence Theorems (Section 2.6 & Appendix A)**:
  quadratic-tolerance convergence for Inexact Approach 1 (`inexactApproach1_step_bound`,
  `tendsto_inexactApproach1`) and cubic-tolerance convergence for Inexact Approach 2
  (`inexactApproach2_step_bound`, `tendsto_inexactApproach2`).

## Main declarations

- `Papers.arxiv_2603_12982.residualRitzObj`, `Papers.arxiv_2603_12982.correctionRitzObj`,
  `Papers.arxiv_2603_12982.projUpdateObj`, `Papers.arxiv_2603_12982.twoStepUpdateObj`,
  `Papers.arxiv_2603_12982.eq_uzawaIter_of_approach1`,
  `Papers.arxiv_2603_12982.eq_uzawaIter_of_approach2`,
  `Papers.arxiv_2603_12982.eq_uzawaIter_of_approach3`.
- `Papers.arxiv_2603_12982.strongBilinForm`, `Papers.arxiv_2603_12982.strongCorrectionObj`,
  `Papers.arxiv_2603_12982.strongD2RMObj`, `Papers.arxiv_2603_12982.weakRitzObj`,
  `Papers.arxiv_2603_12982.ultraWeakBilinForm`,
  `Papers.arxiv_2603_12982.ultraWeakAdjointRitzObj`,
  `Papers.arxiv_2603_12982.ultraWeak_postprocess_eq_variationalSol`.
- `Papers.arxiv_2603_12982.inexactApproach1_step_bound`,
  `Papers.arxiv_2603_12982.tendsto_inexactApproach1`,
  `Papers.arxiv_2603_12982.inexactApproach2_step_bound`,
  `Papers.arxiv_2603_12982.tendsto_inexactApproach2`.

## Source correspondence

- `main.tex` (`arXiv:2603.12982v2`, Sections 2.4–2.6 & Appendix A,
  lines 224–466 & 967–1036):
  - Section 2.4 (`\eqref{eq:Uzawa_continuous0}`, `\eqref{eq:Ritz-Uzawa_summation}`,
    `\eqref{eq:approach2_exact}`, `\eqref{eq:Ritz-Uzawa_two_eqs}`): `residualRitzObj`,
    `isLeast_residualRitzObj`, `correctionRitzObj`, `isLeast_correctionRitzObj`, `projUpdateObj`,
    `isLeast_projUpdateObj`, `twoStepUpdateObj`, `isLeast_twoStepUpdateObj`,
    `eq_uzawaIter_of_approach1`, `eq_uzawaIter_of_approach2`, `eq_uzawaIter_of_approach3`,
    `tendsto_residualRitzObj_zero`, `tendsto_correctionRitzObj_zero`,
    `twoStepUpdateObj_zero_self`, `twoStepUpdateObj_zero_self_ne_zero`,
    `tendsto_twoStepUpdateObj_minimizer`.
  - Section 2.5: `strongBilinForm`, `residualRep_strongBilinForm`,
    `strongCorrectionObj`, `strongProjUpdateObj`, `strongD2RMObj`,
    `twoStepUpdateObj_strongBilinForm_eq_strongD2RMObj`, `weakRitzObj`,
    `twoStepUpdateObj_eq_weakRitzObj_of_eq_inner`, `ultraWeakBilinForm`,
    `correctionRep_ultraWeakBilinForm`, `ultraWeakAdjointRitzObj`,
    `ultraWeak_postprocess_eq_variationalSol`.
  - Section 2.6 & Appendix A:
    `inexactApproach1_step_bound`, `tendsto_inexactApproach1`,
    `inexactApproach2_step_bound`, `tendsto_inexactApproach2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2603_12982

/-! ### 4. Combining Ritz and Uzawa: Three Optimization Approaches -/

section ObjectiveDefs

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Ritz functional $\frac{1}{2} \|r\|_{\mathbb{V}}^2 - \ell(r) + b(u, r)$ for `residualRep`. -/
def residualRitzObj (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) (r : V) : ℝ :=
  (1 / 2 : ℝ) * ‖r‖ ^ 2 - ℓ r + b u r

lemma residualRitzObj_def (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) (r : V) :
    residualRitzObj b ℓ u r = (1 / 2 : ℝ) * ‖r‖ ^ 2 - ℓ r + b u r := rfl

/-- The Ritz functional $\frac{1}{2} \|\delta\|_{\mathbb{U}}^2 - b(\delta, r)$ for
`correctionRep`. -/
def correctionRitzObj (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) (δ : U) : ℝ :=
  (1 / 2 : ℝ) * ‖δ‖ ^ 2 - b δ r
lemma correctionRitzObj_def (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) (δ : U) :
    correctionRitzObj b r δ = (1 / 2 : ℝ) * ‖δ‖ ^ 2 - b δ r := rfl

/-- The squared-norm projection update objective $\|u - (u^k + \rho \delta^k)\|_{\mathbb{U}}^2$
of Approach 2. -/
def projUpdateObj (uPrev : U) (ρ : ℝ) (δ : U) (u : U) : ℝ := ‖u - (uPrev + ρ • δ)‖ ^ 2
lemma projUpdateObj_def (uPrev : U) (ρ : ℝ) (δ : U) (u : U) :
    projUpdateObj uPrev ρ δ u = ‖u - (uPrev + ρ • δ)‖ ^ 2 := rfl
@[simp] lemma projUpdateObj_self (uPrev : U) (ρ : ℝ) (δ : U) :
    projUpdateObj uPrev ρ δ (uPrev + ρ • δ) = 0 := by simp [projUpdateObj_def]

/-- Global optimality of $u^k + \rho \delta^k$ for `projUpdateObj` over $\mathbb{U}$. -/
theorem isLeast_projUpdateObj (uPrev : U) (ρ : ℝ) (δ : U) :
    IsLeast (projUpdateObj uPrev ρ δ '' Set.univ) (projUpdateObj uPrev ρ δ (uPrev + ρ • δ)) :=
  ⟨⟨uPrev + ρ • δ, Set.mem_univ _, rfl⟩, by
    rintro _ ⟨u, -, rfl⟩; rw [projUpdateObj_self, projUpdateObj_def]; exact sq_nonneg _⟩

/-- Unique global minimizer characterization for `projUpdateObj`. -/
theorem forall_projUpdateObj_le_iff (uPrev : U) (ρ : ℝ) (δ : U) (u : U) :
    (∀ u' : U, projUpdateObj uPrev ρ δ u ≤ projUpdateObj uPrev ρ δ u') ↔ u = uPrev + ρ • δ := by
  refine ⟨fun h ↦ ?_,
    fun h u' ↦ h ▸ (isLeast_projUpdateObj uPrev ρ δ).2 ⟨u', Set.mem_univ _, rfl⟩⟩
  have hle := h (uPrev + ρ • δ)
  rw [projUpdateObj_self, projUpdateObj_def] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

/-- The combined two-step primal update objective
$\frac{1}{2} \|u\|_{\mathbb{U}}^2 - (u^k, u)_{\mathbb{U}} - \rho b(u, r^k)$ of Approach 3. -/
def twoStepUpdateObj (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪uPrev, u⟫_ℝ - ρ * b u r
lemma twoStepUpdateObj_def (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V) (u : U) :
    twoStepUpdateObj b uPrev ρ r u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪uPrev, u⟫_ℝ - ρ * b u r := rfl

section ResidualOpt
variable [CompleteSpace V]

/-- Square-completion identity for `residualRitzObj` around `residualRep b ℓ u`. -/
theorem residualRitzObj_eq_norm_sub_sq (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U)
    (r : V) :
    residualRitzObj b ℓ u r =
      (1 / 2 : ℝ) * ‖r - residualRep b ℓ u‖ ^ 2 - (1 / 2 : ℝ) * ‖residualRep b ℓ u‖ ^ 2 := by
  rw [residualRitzObj_def, norm_sub_sq_real, inner_residualRep_right]; ring

@[simp] lemma residualRitzObj_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    residualRitzObj b ℓ u (residualRep b ℓ u) = -(1 / 2 : ℝ) * ‖residualRep b ℓ u‖ ^ 2 := by
  rw [residualRitzObj_eq_norm_sub_sq, sub_self, norm_zero]; ring

/-- Global optimality of `residualRep b ℓ u` for `residualRitzObj b ℓ u` over $\mathbb{V}$. -/
theorem isLeast_residualRitzObj (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    IsLeast (residualRitzObj b ℓ u '' Set.univ) (residualRitzObj b ℓ u (residualRep b ℓ u)) :=
  ⟨⟨residualRep b ℓ u, Set.mem_univ _, rfl⟩, by
    rintro _ ⟨r, -, rfl⟩; rw [residualRitzObj_residualRep, residualRitzObj_eq_norm_sub_sq]
    linarith [sq_nonneg ‖r - residualRep b ℓ u‖]⟩

/-- Unique global minimizer characterization for `residualRitzObj b ℓ u`. -/
theorem forall_residualRitzObj_le_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U)
    (r : V) :
    (∀ r' : V, residualRitzObj b ℓ u r ≤ residualRitzObj b ℓ u r') ↔ r = residualRep b ℓ u := by
  refine ⟨fun h ↦ ?_, fun h r' ↦ h ▸ (isLeast_residualRitzObj b ℓ u).2 ⟨r', Set.mem_univ _, rfl⟩⟩
  have hle := h (residualRep b ℓ u)
  rw [residualRitzObj_eq_norm_sub_sq, residualRitzObj_residualRep] at hle
  have h0 : ‖r - residualRep b ℓ u‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

end ResidualOpt
end ObjectiveDefs

section Approaches
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Square-completion identity for `correctionRitzObj` around `correctionRep b r`. -/
theorem correctionRitzObj_eq_norm_sub_sq (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) (δ : U) :
    correctionRitzObj b r δ =
      (1 / 2 : ℝ) * ‖δ - correctionRep b r‖ ^ 2 - (1 / 2 : ℝ) * ‖correctionRep b r‖ ^ 2 := by
  rw [correctionRitzObj_def, norm_sub_sq_real, inner_correctionRep_right]; ring

@[simp] lemma correctionRitzObj_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    correctionRitzObj b r (correctionRep b r) = -(1 / 2 : ℝ) * ‖correctionRep b r‖ ^ 2 := by
  rw [correctionRitzObj_eq_norm_sub_sq, sub_self, norm_zero]; ring

/-- Global optimality of `correctionRep b r` for `correctionRitzObj b r` over $\mathbb{U}$. -/
theorem isLeast_correctionRitzObj (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    IsLeast (correctionRitzObj b r '' Set.univ) (correctionRitzObj b r (correctionRep b r)) :=
  ⟨⟨correctionRep b r, Set.mem_univ _, rfl⟩, by
    rintro _ ⟨δ, -, rfl⟩; rw [correctionRitzObj_correctionRep, correctionRitzObj_eq_norm_sub_sq]
    linarith [sq_nonneg ‖δ - correctionRep b r‖]⟩

/-- Unique global minimizer characterization for `correctionRitzObj b r`. -/
theorem forall_correctionRitzObj_le_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) (δ : U) :
    (∀ δ' : U, correctionRitzObj b r δ ≤ correctionRitzObj b r δ') ↔ δ = correctionRep b r := by
  refine ⟨fun h ↦ ?_, fun h δ' ↦ h ▸ (isLeast_correctionRitzObj b r).2 ⟨δ', Set.mem_univ _, rfl⟩⟩
  have hle := h (correctionRep b r)
  rw [correctionRitzObj_eq_norm_sub_sq, correctionRitzObj_correctionRep] at hle
  have h0 : ‖δ - correctionRep b r‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

/-- Square-completion identity for `twoStepUpdateObj` around $u^k + \rho \delta(r^k)$. -/
theorem twoStepUpdateObj_eq_norm_sub_sq (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V)
    (u : U) :
    twoStepUpdateObj b uPrev ρ r u =
      (1 / 2 : ℝ) * ‖u - (uPrev + ρ • correctionRep b r)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖uPrev + ρ • correctionRep b r‖ ^ 2 := by
  rw [twoStepUpdateObj_def, norm_sub_sq_real, inner_add_right, inner_smul_right,
    inner_correctionRep_right, real_inner_comm u uPrev]; ring

@[simp] lemma twoStepUpdateObj_minimizer (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V) :
    twoStepUpdateObj b uPrev ρ r (uPrev + ρ • correctionRep b r) =
      -(1 / 2 : ℝ) * ‖uPrev + ρ • correctionRep b r‖ ^ 2 := by
  rw [twoStepUpdateObj_eq_norm_sub_sq, sub_self, norm_zero]; ring

/-- Global optimality of $u^k + \rho \delta(r^k)$ for `twoStepUpdateObj` over $\mathbb{U}$. -/
theorem isLeast_twoStepUpdateObj (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V) :
    IsLeast (twoStepUpdateObj b uPrev ρ r '' Set.univ)
      (twoStepUpdateObj b uPrev ρ r (uPrev + ρ • correctionRep b r)) :=
  ⟨⟨uPrev + ρ • correctionRep b r, Set.mem_univ _, rfl⟩, by
    rintro _ ⟨u, -, rfl⟩; rw [twoStepUpdateObj_minimizer, twoStepUpdateObj_eq_norm_sub_sq]
    linarith [sq_nonneg ‖u - (uPrev + ρ • correctionRep b r)‖]⟩

/-- Unique global minimizer characterization for `twoStepUpdateObj`. -/
theorem forall_twoStepUpdateObj_le_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (uPrev : U) (ρ : ℝ) (r : V)
    (u : U) :
    (∀ u' : U, twoStepUpdateObj b uPrev ρ r u ≤ twoStepUpdateObj b uPrev ρ r u') ↔
      u = uPrev + ρ • correctionRep b r := by
  refine ⟨fun h ↦ ?_,
    fun h u' ↦ h ▸ (isLeast_twoStepUpdateObj b uPrev ρ r).2 ⟨u', Set.mem_univ _, rfl⟩⟩
  have hle := h (uPrev + ρ • correctionRep b r)
  rw [twoStepUpdateObj_eq_norm_sub_sq, twoStepUpdateObj_minimizer] at hle
  have h0 : ‖u - (uPrev + ρ • correctionRep b r)‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

/-- Exact Ritz–Uzawa Approach 1 produces `uzawaIter b ℓ ρ u₀`. -/
theorem eq_uzawaIter_of_approach1 (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U)
    {u : ℕ → U} {r : ℕ → V} {δ : ℕ → U} (hu₀ : u 0 = u₀)
    (hr : ∀ k r', residualRitzObj b ℓ (u k) (r k) ≤ residualRitzObj b ℓ (u k) r')
    (hδ : ∀ k δ', correctionRitzObj b (r k) (δ k) ≤ correctionRitzObj b (r k) δ')
    (hsum : ∀ k, u (k + 1) = u₀ + ∑ j ∈ Finset.range (k + 1), ρ • δ j) :
    ∀ k, u k = uzawaIter b ℓ ρ u₀ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · exact hu₀
    · rw [hsum k, uzawaIter_eq_add_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have huj := ih j (Finset.mem_range.mp hj)
      have hrj : r j = residualRep b ℓ (uzawaIter b ℓ ρ u₀ j) :=
        huj ▸ (forall_residualRitzObj_le_iff b ℓ (u j) (r j)).mp (hr j)
      have hδj : δ j = correctionRep b (residualRep b ℓ (uzawaIter b ℓ ρ u₀ j)) :=
        hrj ▸ (forall_correctionRitzObj_le_iff b (r j) (δ j)).mp (hδ j)
      rw [hδj]

/-- Exact Ritz–Uzawa Approach 2 produces `uzawaIter b ℓ ρ u₀`. -/
theorem eq_uzawaIter_of_approach2 (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U)
    {u : ℕ → U} {r : ℕ → V} {δ : ℕ → U} (hu₀ : u 0 = u₀)
    (hr : ∀ k r', residualRitzObj b ℓ (u k) (r k) ≤ residualRitzObj b ℓ (u k) r')
    (hδ : ∀ k δ', correctionRitzObj b (r k) (δ k) ≤ correctionRitzObj b (r k) δ')
    (hproj : ∀ k u', projUpdateObj (u k) ρ (δ k) (u (k + 1)) ≤ projUpdateObj (u k) ρ (δ k) u') :
    ∀ k, u k = uzawaIter b ℓ ρ u₀ k := by
  intro k; induction k with
  | zero => exact hu₀
  | succ k ih =>
    have hrk := (forall_residualRitzObj_le_iff b ℓ (u k) (r k)).mp (hr k)
    have hδk := (forall_correctionRitzObj_le_iff b (r k) (δ k)).mp (hδ k)
    have huk := (forall_projUpdateObj_le_iff (u k) ρ (δ k) (u (k + 1))).mp (hproj k)
    rw [huk, hδk, hrk, ih, uzawaIter_succ]

/-- Exact Ritz–Uzawa Approach 3 produces `uzawaIter b ℓ ρ u₀`. -/
theorem eq_uzawaIter_of_approach3 (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U)
    {u : ℕ → U} {r : ℕ → V} (hu₀ : u 0 = u₀)
    (hr : ∀ k r', residualRitzObj b ℓ (u k) (r k) ≤ residualRitzObj b ℓ (u k) r')
    (htwo : ∀ k u',
      twoStepUpdateObj b (u k) ρ (r k) (u (k + 1)) ≤ twoStepUpdateObj b (u k) ρ (r k) u') :
    ∀ k, u k = uzawaIter b ℓ ρ u₀ k := by
  intro k; induction k with
  | zero => exact hu₀
  | succ k ih =>
    have hrk := (forall_residualRitzObj_le_iff b ℓ (u k) (r k)).mp (hr k)
    have huk := (forall_twoStepUpdateObj_le_iff b (u k) ρ (r k) (u (k + 1))).mp (htwo k)
    rw [huk, hrk, ih, uzawaIter_succ]

/-- Optimal residual Ritz objective value converges to $0$ as $u^k \to u^*$. -/
theorem tendsto_residualRitzObj_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {u : ℕ → U}
    (hu : Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ))) :
    Tendsto (fun k ↦ residualRitzObj b ℓ (u k) (residualRep b ℓ (u k))) atTop (𝓝 0) := by
  simp_rw [residualRitzObj_residualRep]
  have hr := (tendsto_variationalSol_iff_tendsto_residualRep b hγ₁ hγ₂ ℓ u).mp hu
  simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
    (hr.norm.pow 2).const_mul (-(1 / 2 : ℝ))

/-- Optimal correction Ritz objective value converges to $0$ as $u^k \to u^*$. -/
theorem tendsto_correctionRitzObj_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {u : ℕ → U}
    (hu : Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ))) :
    Tendsto (fun k ↦ correctionRitzObj b (residualRep b ℓ (u k))
      (correctionRep b (residualRep b ℓ (u k)))) atTop (𝓝 0) := by
  simp_rw [correctionRitzObj_correctionRep]
  have hδ := (tendsto_variationalSol_iff_tendsto_correctionRep b hγ₁ hγ₂ ℓ u).mp hu
  simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
    (hδ.norm.pow 2).const_mul (-(1 / 2 : ℝ))

@[simp] theorem twoStepUpdateObj_zero_self (b : U →L[ℝ] V →L[ℝ] ℝ) (uStar : U) (ρ : ℝ) :
    twoStepUpdateObj b uStar ρ 0 uStar = -(1 / 2 : ℝ) * ‖uStar‖ ^ 2 := by
  simpa only [correctionRep_zero, smul_zero, add_zero] using twoStepUpdateObj_minimizer b uStar ρ 0

/-- At a nonzero solution $u^* \ne 0$ and zero residual, `twoStepUpdateObj` is nonzero. -/
theorem twoStepUpdateObj_zero_self_ne_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {uStar : U}
    (hu : uStar ≠ 0) (ρ : ℝ) : twoStepUpdateObj b uStar ρ 0 uStar ≠ 0 := by
  rw [twoStepUpdateObj_zero_self]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]

/-- Along $u^k \to u^*$, the minimal value of `twoStepUpdateObj` converges to
$-\frac{1}{2} \|u^*\|_{\mathbb{U}}^2$. -/
theorem tendsto_twoStepUpdateObj_minimizer (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (ρ : ℝ) {u : ℕ → U}
    (hu : Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ))) :
    Tendsto (fun k ↦ twoStepUpdateObj b (u k) ρ (residualRep b ℓ (u k))
      (u k + ρ • correctionRep b (residualRep b ℓ (u k))))
      atTop (𝓝 (-(1 / 2 : ℝ) * ‖variationalSol b hγ₁ hγ₂ ℓ‖ ^ 2)) := by
  simp_rw [twoStepUpdateObj_minimizer]
  have hδ := (tendsto_variationalSol_iff_tendsto_correctionRep b hγ₁ hγ₂ ℓ u).mp hu
  have hsum : Tendsto (fun k ↦ u k + ρ • correctionRep b (residualRep b ℓ (u k))) atTop
      (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) := by
    simpa only [smul_zero, add_zero] using hu.add (hδ.const_smul ρ)
  exact (hsum.norm.pow 2).const_mul (-(1 / 2 : ℝ))

end Approaches

/-! ### 5. Simplifications under Strong, Weak, and Ultra-Weak Formulations -/

section StrongPreHilbert

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong-formulation least-squares correction objective $\|B \delta + B u - f\|_H^2$. -/
def strongCorrectionObj (B : U →L[ℝ] H) (f : H) (u : U) (δ : U) : ℝ := ‖B δ + B u - f‖ ^ 2
lemma strongCorrectionObj_def (B : U →L[ℝ] H) (f : H) (u : U) (δ : U) :
    strongCorrectionObj B f u δ = ‖B δ + B u - f‖ ^ 2 := rfl

/-- Strong-formulation projection update objective $\|B \delta + B u^k - B u\|_H^2$. -/
def strongProjUpdateObj (B : U →L[ℝ] H) (uPrev δ u : U) : ℝ := ‖B δ + B uPrev - B u‖ ^ 2
lemma strongProjUpdateObj_def (B : U →L[ℝ] H) (uPrev δ u : U) :
    strongProjUpdateObj B uPrev δ u = ‖B δ + B uPrev - B u‖ ^ 2 := rfl

/-- Under the graph inner product $(x, y)_{\mathbb{U}} = (B x, B y)_H$, `strongProjUpdateObj`
equals `projUpdateObj` at $\rho = 1$. -/
theorem strongProjUpdateObj_eq_projUpdateObj (B : U →L[ℝ] H)
    (hgraph : ∀ x y : U, ⟪x, y⟫_ℝ = ⟪B x, B y⟫_ℝ) (uPrev δ u : U) :
    strongProjUpdateObj B uPrev δ u = projUpdateObj uPrev 1 δ u := by
  have hlin : B δ + B uPrev - B u = B ((uPrev + (1 : ℝ) • δ) - u) := by
    simp [map_sub, map_add, add_comm]
  have hnorm : ‖B ((uPrev + (1 : ℝ) • δ) - u)‖ ^ 2 = ‖(uPrev + (1 : ℝ) • δ) - u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hgraph]
  rw [strongProjUpdateObj_def, hlin, hnorm, norm_sub_rev, projUpdateObj_def]

/-- The Deep Double Ritz Method (D$^2$RM) objective $\frac{1}{2} \|B u\|_H^2 - (f, B u)_H$. -/
def strongD2RMObj (B : U →L[ℝ] H) (f : H) (u : U) : ℝ := (1 / 2 : ℝ) * ‖B u‖ ^ 2 - ⟪f, B u⟫_ℝ
lemma strongD2RMObj_def (B : U →L[ℝ] H) (f : H) (u : U) :
    strongD2RMObj B f u = (1 / 2 : ℝ) * ‖B u‖ ^ 2 - ⟪f, B u⟫_ℝ := rfl

section StrongCompleteTarget
variable [CompleteSpace H]

/-- Strong-formulation bilinear form $b(u, v) = (B u, v)_H$. -/
def strongBilinForm (B : U →L[ℝ] H) : U →L[ℝ] H →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp B
lemma strongBilinForm_def (B : U →L[ℝ] H) :
    strongBilinForm B =
      (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp B := rfl
@[simp, grind =] lemma strongBilinForm_apply (B : U →L[ℝ] H) (u : U) (v : H) :
    strongBilinForm B u v = ⟪B u, v⟫_ℝ := rfl
@[simp] theorem trialToTestOp_strongBilinForm (B : U →L[ℝ] H) :
    trialToTestOp (strongBilinForm B) = B := by
  ext u; refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_trialToTestOp_left, strongBilinForm_apply]

/-- In a strong formulation with $\ell(v) = (f, v)_H$, `residualRep` equals $f - B u$ explicitly. -/
@[simp]
theorem residualRep_strongBilinForm (B : U →L[ℝ] H) (f : H) (u : U) :
    residualRep (strongBilinForm B) (InnerProductSpace.toDual ℝ H f) u = f - B u :=
  (eq_residualRep (strongBilinForm B) (InnerProductSpace.toDual ℝ H f) u fun v ↦ by
    rw [inner_sub_left, strongBilinForm_apply]; rfl).symm

/-- Under the graph inner product, `strongCorrectionObj` is an affine rescaling of
`correctionRitzObj` at $r = f - B u$. -/
theorem strongCorrectionObj_eq_correctionRitzObj (B : U →L[ℝ] H)
    (hgraph : ∀ x y : U, ⟪x, y⟫_ℝ = ⟪B x, B y⟫_ℝ) (f : H) (u : U) (δ : U) :
    strongCorrectionObj B f u δ =
      2 * correctionRitzObj (strongBilinForm B) (f - B u) δ + ‖f - B u‖ ^ 2 := by
  have hnorm : ‖B δ‖ ^ 2 = ‖δ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hgraph δ δ]
  have hsub : B δ + B u - f = B δ - (f - B u) := by abel
  rw [strongCorrectionObj_def, hsub, norm_sub_sq_real, hnorm, correctionRitzObj_def,
    strongBilinForm_apply]; ring

/-- Under the graph inner product, Approach 3's two-step objective at $\rho = 1$ and
$r^k = f - B u^k$ reduces identically to `strongD2RMObj`. -/
theorem twoStepUpdateObj_strongBilinForm_eq_strongD2RMObj (B : U →L[ℝ] H)
    (hgraph : ∀ x y : U, ⟪x, y⟫_ℝ = ⟪B x, B y⟫_ℝ) (f : H) (uPrev u : U) :
    twoStepUpdateObj (strongBilinForm B) uPrev 1 (f - B uPrev) u = strongD2RMObj B f u := by
  have hnorm : ‖u‖ ^ 2 = ‖B u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hgraph u u]
  rw [twoStepUpdateObj_def, hnorm, hgraph uPrev u, strongBilinForm_apply, inner_sub_right,
    real_inner_comm f (B u), real_inner_comm (B uPrev) (B u), strongD2RMObj_def]; ring

end StrongCompleteTarget

end StrongPreHilbert

section StrongHilbert

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For an isometric isomorphism $B : \mathbb{U} \simeq_{\ell i} H$, `strongCorrectionObj` has
unique global minimizer `correctionRep (strongBilinForm B) (f - B u)`. -/
theorem forall_strongCorrectionObj_le_iff (B : U ≃ₗᵢ[ℝ] H) (f : H) (u : U) (δ : U) :
    (∀ δ' : U,
        strongCorrectionObj B.toContinuousLinearEquiv.toContinuousLinearMap f u δ ≤
          strongCorrectionObj B.toContinuousLinearEquiv.toContinuousLinearMap f u δ') ↔
      δ = correctionRep (strongBilinForm B.toContinuousLinearEquiv.toContinuousLinearMap)
        (f - B.toContinuousLinearEquiv.toContinuousLinearMap u) := by
  set Bclm := B.toContinuousLinearEquiv.toContinuousLinearMap
  have hgraph : ∀ x y : U, ⟪x, y⟫_ℝ = ⟪Bclm x, Bclm y⟫_ℝ := fun x y ↦ (B.inner_map_map x y).symm
  simp_rw [strongCorrectionObj_eq_correctionRitzObj Bclm hgraph]
  rw [← forall_correctionRitzObj_le_iff]
  exact ⟨fun h δ' ↦ by linarith [h δ'], fun h δ' ↦ by linarith [h δ']⟩

end StrongHilbert

section WeakPreHilbert

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The classical Ritz / Deep Ritz Method energy functional $\frac{1}{2} b(u, u) - \ell(u)$. -/
def weakRitzObj (b : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u : U) : ℝ :=
  (1 / 2 : ℝ) * b u u - ℓ u

lemma weakRitzObj_def (b : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u : U) :
    weakRitzObj b ℓ u = (1 / 2 : ℝ) * b u u - ℓ u := rfl

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `residualRitzObj` equals
$\frac{1}{2} b(r, r) + b(u, r) - \ell(r)$. -/
theorem residualRitzObj_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) (ℓ : StrongDual ℝ U) (u r : U) :
    residualRitzObj b ℓ u r = (1 / 2 : ℝ) * b r r + b u r - ℓ r := by
  rw [residualRitzObj_def, hb r r, real_inner_self_eq_norm_sq]; ring

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `projUpdateObj` at $\rho = 1$ equals
$b(r + u^k - u, r + u^k - u)$. -/
theorem projUpdateObj_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) (uPrev r u : U) :
    projUpdateObj uPrev 1 r u = b (r + uPrev - u) (r + uPrev - u) := by
  have hsub : r + uPrev - u = (uPrev + (1 : ℝ) • r) - u := by simp [add_comm]
  rw [hb, real_inner_self_eq_norm_sq, hsub, norm_sub_rev, projUpdateObj_def]

end WeakPreHilbert

section WeakFormulation

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- When $b(u, v) = (u, v)_{\mathbb{U}}$, `b` satisfies `SatisfiesInfSupWith 1`. -/
theorem satisfiesInfSupWith_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) : b.SatisfiesInfSupWith 1 := by
  have hbeq : b = (InnerProductSpace.toDual ℝ U).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext u v; exact hb u v
  rw [b.satisfiesInfSupWith_iff]
  exact ⟨zero_lt_one, fun u ↦ by
    rw [one_mul, hbeq]; exact ((InnerProductSpace.toDual ℝ U).norm_map u).ge⟩

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `b.flip` also satisfies `SatisfiesInfSupWith 1`. -/
theorem flip_satisfiesInfSupWith_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) : b.flip.SatisfiesInfSupWith 1 :=
  satisfiesInfSupWith_of_eq_inner fun u v ↦ by
    rw [ContinuousLinearMap.flip_apply, hb v u, real_inner_comm]

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `trialToTestOp b` is the identity operator. -/
theorem trialToTestOp_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) : trialToTestOp b = ContinuousLinearMap.id ℝ U := by
  ext u; refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_trialToTestOp_left, hb u v, ContinuousLinearMap.id_apply]

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `correctionRep b r = r`. -/
theorem correctionRep_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) (r : U) : correctionRep b r = r :=
  (eq_correctionRep b r fun w ↦ by rw [hb w r, real_inner_comm]).symm

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, `residualRep b ℓ u = variationalSol b hγ₁ hγ₂ ℓ - u`. -/
theorem residualRep_eq_variationalSol_sub_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ U) (u : U) :
    residualRep b ℓ u = variationalSol b hγ₁ hγ₂ ℓ - u := by
  rw [residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂, trialToTestOp_of_eq_inner hb,
    ContinuousLinearMap.id_apply]

/-- Under $b(u, v) = (u, v)_{\mathbb{U}}$, Approach 3's two-step primal objective at $\rho = 1$
and $r^k = r(u^k)$ reduces identically to `weakRitzObj b ℓ u`. -/
theorem twoStepUpdateObj_eq_weakRitzObj_of_eq_inner {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ u v : U, b u v = ⟪u, v⟫_ℝ) (ℓ : StrongDual ℝ U) (uPrev u : U) :
    twoStepUpdateObj b uPrev 1 (residualRep b ℓ uPrev) u = weakRitzObj b ℓ u := by
  rw [twoStepUpdateObj_def, weakRitzObj_def, hb u u, real_inner_self_eq_norm_sq,
    hb u (residualRep b ℓ uPrev), inner_residualRep_right, hb uPrev u]; ring

end WeakFormulation

section UltraWeakPreHilbert

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Adjoint Ritz objective $\frac{1}{2} \|A r\|_H^2 - \ell(r)$ used in Approach 3 (U). -/
def ultraWeakAdjointRitzObj (A : V →L[ℝ] H) (ℓ : StrongDual ℝ V) (r : V) : ℝ :=
  (1 / 2 : ℝ) * ‖A r‖ ^ 2 - ℓ r

lemma ultraWeakAdjointRitzObj_def (A : V →L[ℝ] H) (ℓ : StrongDual ℝ V) (r : V) :
    ultraWeakAdjointRitzObj A ℓ r = (1 / 2 : ℝ) * ‖A r‖ ^ 2 - ℓ r := rfl

section UltraWeakCompleteTrial
variable [CompleteSpace H]

/-- Ultra-weak bilinear form $b(u, v) = (u, A v)_H$ associated with $A : \mathbb{V} \to H$. -/
def ultraWeakBilinForm (A : V →L[ℝ] H) : H →L[ℝ] V →L[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp A).flip
lemma ultraWeakBilinForm_def (A : V →L[ℝ] H) :
    ultraWeakBilinForm A =
      ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp A).flip :=
  rfl
@[simp, grind =] lemma ultraWeakBilinForm_apply (A : V →L[ℝ] H) (u : H) (v : V) :
    ultraWeakBilinForm A u v = ⟪u, A v⟫_ℝ := by
  change ⟪A v, u⟫_ℝ = ⟪u, A v⟫_ℝ
  exact real_inner_comm u (A v)

/-- Under $(v, w)_{\mathbb{V}} = (A v, A w)_H$, `residualRitzObj` equals
$\frac{1}{2} (A r, A r)_H + b(u, r) - \ell(r)$. -/
theorem residualRitzObj_ultraWeakBilinForm (A : V →L[ℝ] H)
    (hgraph : ∀ v w : V, ⟪v, w⟫_ℝ = ⟪A v, A w⟫_ℝ) (ℓ : StrongDual ℝ V) (u : H) (r : V) :
    residualRitzObj (ultraWeakBilinForm A) ℓ u r =
      (1 / 2 : ℝ) * ⟪A r, A r⟫_ℝ + ultraWeakBilinForm A u r - ℓ r := by
  rw [residualRitzObj_def, ← hgraph r r, real_inner_self_eq_norm_sq]; ring

/-- Under $(v, w)_{\mathbb{V}} = (A v, A w)_H$, `ultraWeakAdjointRitzObj` equals
`residualRitzObj (ultraWeakBilinForm A) ℓ 0`. -/
theorem ultraWeakAdjointRitzObj_eq_residualRitzObj_zero (A : V →L[ℝ] H)
    (hgraph : ∀ v w : V, ⟪v, w⟫_ℝ = ⟪A v, A w⟫_ℝ) (ℓ : StrongDual ℝ V) (r : V) :
    ultraWeakAdjointRitzObj A ℓ r = residualRitzObj (ultraWeakBilinForm A) ℓ 0 r := by
  have hnorm : ‖A r‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hgraph r r]
  rw [ultraWeakAdjointRitzObj_def, hnorm, residualRitzObj_def, map_zero, zero_apply, add_zero]

end UltraWeakCompleteTrial
end UltraWeakPreHilbert

section UltraWeakFormulation

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

@[simp]
theorem testToTrialOp_ultraWeakBilinForm (A : V →L[ℝ] H) :
    testToTrialOp (ultraWeakBilinForm A) = A := by
  ext v; refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_testToTrialOp_right, ultraWeakBilinForm_apply]

/-- In an ultra-weak formulation $b(u, v) = (u, A v)_H$, `correctionRep` equals $A r$ explicitly. -/
@[simp]
theorem correctionRep_ultraWeakBilinForm (A : V →L[ℝ] H) (r : V) :
    correctionRep (ultraWeakBilinForm A) r = A r := by
  rw [correctionRep_def, testToTrialOp_ultraWeakBilinForm]

@[simp]
theorem trialToTestOp_ultraWeakBilinForm (A : V →L[ℝ] H) :
    trialToTestOp (ultraWeakBilinForm A) = ContinuousLinearMap.adjoint A := by
  rw [← ContinuousLinearMap.adjoint_adjoint (trialToTestOp (ultraWeakBilinForm A)),
    ← testToTrialOp_def, testToTrialOp_ultraWeakBilinForm]

/-- For an isometric isomorphism $A : \mathbb{V} \simeq_{\ell i} H$, minimizing
`ultraWeakAdjointRitzObj` and post-processing via $u = A r$ recovers `variationalSol`. -/
theorem ultraWeak_postprocess_eq_variationalSol (A : V ≃ₗᵢ[ℝ] H) (ℓ : StrongDual ℝ V)
    {γ₁ γ₂ : ℝ}
    (hγ₁ : (ultraWeakBilinForm A.toContinuousLinearEquiv.toContinuousLinearMap).SatisfiesInfSupWith
      γ₁)
    (hγ₂ : (ultraWeakBilinForm
      A.toContinuousLinearEquiv.toContinuousLinearMap).flip.SatisfiesInfSupWith γ₂)
    {r : V}
    (hr : ∀ r' : V,
      ultraWeakAdjointRitzObj A.toContinuousLinearEquiv.toContinuousLinearMap ℓ r ≤
        ultraWeakAdjointRitzObj A.toContinuousLinearEquiv.toContinuousLinearMap ℓ r') :
    A r = variationalSol (ultraWeakBilinForm A.toContinuousLinearEquiv.toContinuousLinearMap)
      hγ₁ hγ₂ ℓ := by
  set Aclm := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hgraph : ∀ v w : V, ⟪v, w⟫_ℝ = ⟪Aclm v, Aclm w⟫_ℝ := fun v w ↦ (A.inner_map_map v w).symm
  simp_rw [ultraWeakAdjointRitzObj_eq_residualRitzObj_zero Aclm hgraph] at hr
  have hreq : r = residualRep (ultraWeakBilinForm Aclm) ℓ 0 :=
    (forall_residualRitzObj_le_iff (ultraWeakBilinForm Aclm) ℓ 0 r).mp hr
  refine eq_variationalSol (ultraWeakBilinForm Aclm) hγ₁ hγ₂ fun v ↦ ?_
  rw [ultraWeakBilinForm_apply, hreq]
  change ⟪Aclm (residualRep (ultraWeakBilinForm Aclm) ℓ 0), Aclm v⟫_ℝ = ℓ v
  rw [← hgraph, inner_residualRep_left, map_zero, zero_apply, sub_zero]

end UltraWeakFormulation


/-! ### 6. Practical Setup: Convergence of Inexact Ritz–Uzawa Approaches 1 and 2 -/

section InexactUzawa

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma norm_residualRep_inexact_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) {rEps : V} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ‖rEps - residualRep b ℓ u‖ ≤ ε * ‖residualRep b ℓ u‖) :
    ‖rEps‖ ≤ (1 + ε) * ‖b‖ * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by
  have h1 : ‖rEps‖ ≤ (1 + ε) * ‖residualRep b ℓ u‖ := by
    calc ‖rEps‖ = ‖(rEps - residualRep b ℓ u) + residualRep b ℓ u‖ := by rw [sub_add_cancel]
      _ ≤ ‖rEps - residualRep b ℓ u‖ + ‖residualRep b ℓ u‖ := norm_add_le _ _
      _ ≤ ε * ‖residualRep b ℓ u‖ + ‖residualRep b ℓ u‖ := by linarith
      _ = (1 + ε) * ‖residualRep b ℓ u‖ := by ring
  have h2 : ‖residualRep b ℓ u‖ ≤ ‖b‖ * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by
    simpa only [norm_sub_rev] using norm_residualRep_le b hγ₁ hγ₂ ℓ u
  calc ‖rEps‖ ≤ (1 + ε) * ‖residualRep b ℓ u‖ := h1
    _ ≤ (1 + ε) * (‖b‖ * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (1 + ε) * ‖b‖ * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by ring

private lemma norm_correctionRep_inexact_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) {rEps : V} {δEps : U} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ‖rEps - residualRep b ℓ u‖ ≤ ε * ‖residualRep b ℓ u‖)
    (hδ : ‖δEps - correctionRep b rEps‖ ≤ ε * ‖correctionRep b rEps‖) :
    ‖δEps‖ ≤ (1 + ε) ^ 2 * ‖b‖ ^ 2 * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by
  have hδ0 : ‖correctionRep b rEps‖ ≤ (1 + ε) * ‖b‖ ^ 2 * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by
    calc ‖correctionRep b rEps‖ ≤ ‖b‖ * ‖rEps‖ := norm_correctionRep_le b rEps
      _ ≤ ‖b‖ * ((1 + ε) * ‖b‖ * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖) :=
          mul_le_mul_of_nonneg_left (norm_residualRep_inexact_le b hγ₁ hγ₂ ℓ u hε hr)
            (norm_nonneg b)
      _ = (1 + ε) * ‖b‖ ^ 2 * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by ring
  have h1 : ‖δEps‖ ≤ (1 + ε) * ‖correctionRep b rEps‖ := by
    calc ‖δEps‖ = ‖(δEps - correctionRep b rEps) + correctionRep b rEps‖ := by rw [sub_add_cancel]
      _ ≤ ‖δEps - correctionRep b rEps‖ + ‖correctionRep b rEps‖ := norm_add_le _ _
      _ ≤ ε * ‖correctionRep b rEps‖ + ‖correctionRep b rEps‖ := by linarith
      _ = (1 + ε) * ‖correctionRep b rEps‖ := by ring
  calc ‖δEps‖ ≤ (1 + ε) * ‖correctionRep b rEps‖ := h1
    _ ≤ (1 + ε) * ((1 + ε) * ‖b‖ ^ 2 * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖) :=
        mul_le_mul_of_nonneg_left hδ0 (by linarith)
    _ = (1 + ε) ^ 2 * ‖b‖ ^ 2 * ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by ring

private lemma opNorm_trialToTestOp_pos [Nontrivial U] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) :
    0 < ‖trialToTestOp b‖ := by
  let E := trialToTestEquiv b hγ₁ hγ₂
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hpos : 0 < ‖trialToTestOp b u₀‖ := by
    rw [← trialToTestEquiv_apply b hγ₁ hγ₂]
    exact norm_pos_iff.mpr fun h0 ↦ hu₀ (E.injective (by rw [map_zero]; exact h0))
  have hle := (trialToTestOp b).le_opNorm u₀
  by_contra hnp
  rw [le_antisymm (not_lt.mp hnp) (norm_nonneg _), zero_mul] at hle
  linarith

private lemma norm_inexact_uzawa_step_diff (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (u : U) {rEps : V} {δEps : U}
    (hr : ‖rEps - residualRep b ℓ u‖ ≤ ε * ‖residualRep b ℓ u‖)
    (hδ : ‖δEps - correctionRep b rEps‖ ≤ ε * ‖correctionRep b rEps‖) :
    ‖(u + ρ • δEps) - variationalSol b hγ₁ hγ₂ ℓ‖ ≤
      (‖uzawaErrorOp (trialToTestOp b) ρ‖ + ρ * (ε ^ 2 + 2 * ε) * ‖trialToTestOp b‖ ^ 2) *
        ‖u - variationalSol b hγ₁ hγ₂ ℓ‖ := by
  set uStar := variationalSol b hγ₁ hγ₂ ℓ
  set B := trialToTestOp b
  set B' := testToTrialOp b
  have hdecomp : (u + ρ • δEps) - uStar =
      uzawaErrorOp B ρ (u - uStar) + ρ • (δEps - correctionRep b rEps) +
        ρ • B' (rEps - residualRep b ℓ u) := by
    have hrk : residualRep b ℓ u = -B (u - uStar) := by
      rw [residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂ ℓ u, ← neg_sub u uStar, map_neg]
    have hδk : correctionRep b (residualRep b ℓ u) = -(B' (B (u - uStar))) := by
      rw [correctionRep_def, hrk, map_neg]
    have hsplit : rEps = (rEps - residualRep b ℓ u) + residualRep b ℓ u :=
      (sub_add_cancel _ _).symm
    have h1 : correctionRep b rEps =
        B' (rEps - residualRep b ℓ u) + correctionRep b (residualRep b ℓ u) := by
      conv_lhs => rw [correctionRep_def, hsplit, map_add]
      rfl
    calc (u + ρ • δEps) - uStar
        = (u - uStar) + ρ • (δEps - correctionRep b rEps) + ρ • correctionRep b rEps := by
            rw [smul_sub]; abel
      _ = (u - uStar) + ρ • (δEps - correctionRep b rEps) +
            ρ • B' (rEps - residualRep b ℓ u) + ρ • correctionRep b (residualRep b ℓ u) := by
            rw [h1, smul_add]; abel
      _ = (u - uStar - ρ • B' (B (u - uStar))) + ρ • (δEps - correctionRep b rEps) +
            ρ • B' (rEps - residualRep b ℓ u) := by
            rw [hδk, smul_neg]; abel
      _ = uzawaErrorOp B ρ (u - uStar) + ρ • (δEps - correctionRep b rEps) +
            ρ • B' (rEps - residualRep b ℓ u) := by
            rw [uzawaErrorOp_apply]; rfl
  have hnorm_r : ‖residualRep b ℓ u‖ ≤ ‖b‖ * ‖u - uStar‖ := by
    simpa only [norm_sub_rev] using norm_residualRep_le b hγ₁ hγ₂ ℓ u
  have hnorm_δ : ‖correctionRep b rEps‖ ≤ (1 + ε) * ‖b‖ ^ 2 * ‖u - uStar‖ := by
    calc ‖correctionRep b rEps‖ ≤ ‖b‖ * ‖rEps‖ := norm_correctionRep_le b rEps
      _ ≤ ‖b‖ * ((1 + ε) * ‖b‖ * ‖u - uStar‖) :=
          mul_le_mul_of_nonneg_left (norm_residualRep_inexact_le b hγ₁ hγ₂ ℓ u hε hr)
            (norm_nonneg b)
      _ = (1 + ε) * ‖b‖ ^ 2 * ‖u - uStar‖ := by ring
  have ha : ‖(u + ρ • δEps) - uStar‖ ≤
      ‖uzawaErrorOp B ρ (u - uStar) + ρ • (δEps - correctionRep b rEps)‖ +
        ‖ρ • B' (rEps - residualRep b ℓ u)‖ := by
    rw [hdecomp]; exact norm_add_le _ _
  have hb : ‖uzawaErrorOp B ρ (u - uStar) + ρ • (δEps - correctionRep b rEps)‖ ≤
      ‖uzawaErrorOp B ρ (u - uStar)‖ + ‖ρ • (δEps - correctionRep b rEps)‖ :=
    norm_add_le _ _
  have hstep1 : ‖(u + ρ • δEps) - uStar‖ ≤
      ‖uzawaErrorOp B ρ (u - uStar)‖ + ρ * ‖δEps - correctionRep b rEps‖ +
        ρ * ‖B' (rEps - residualRep b ℓ u)‖ := by
    calc ‖(u + ρ • δEps) - uStar‖
        ≤ ‖uzawaErrorOp B ρ (u - uStar) + ρ • (δEps - correctionRep b rEps)‖ +
            ‖ρ • B' (rEps - residualRep b ℓ u)‖ := ha
      _ ≤ (‖uzawaErrorOp B ρ (u - uStar)‖ + ‖ρ • (δEps - correctionRep b rEps)‖) +
            ‖ρ • B' (rEps - residualRep b ℓ u)‖ :=
          add_le_add_left hb _
      _ = ‖uzawaErrorOp B ρ (u - uStar)‖ + ρ * ‖δEps - correctionRep b rEps‖ +
            ρ * ‖B' (rEps - residualRep b ℓ u)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ.le]
  have hterm1 : ‖uzawaErrorOp B ρ (u - uStar)‖ ≤ ‖uzawaErrorOp B ρ‖ * ‖u - uStar‖ :=
    (uzawaErrorOp B ρ).le_opNorm _
  have hterm2 : ρ * ‖δEps - correctionRep b rEps‖ ≤
      ρ * (ε * ((1 + ε) * ‖b‖ ^ 2 * ‖u - uStar‖)) :=
    mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hnorm_δ hε)) hρ.le
  have hterm3 : ρ * ‖B' (rEps - residualRep b ℓ u)‖ ≤
      ρ * (‖b‖ * (ε * (‖b‖ * ‖u - uStar‖))) := by
    have hB' : ‖B'‖ = ‖b‖ := norm_testToTrialOp b
    calc ρ * ‖B' (rEps - residualRep b ℓ u)‖
        ≤ ρ * (‖B'‖ * ‖rEps - residualRep b ℓ u‖) :=
          mul_le_mul_of_nonneg_left (B'.le_opNorm _) hρ.le
      _ ≤ ρ * (‖b‖ * (ε * (‖b‖ * ‖u - uStar‖))) := by
          rw [hB']
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hnorm_r hε))
              (norm_nonneg b)) hρ.le
  calc ‖(u + ρ • δEps) - uStar‖
      ≤ ‖uzawaErrorOp B ρ (u - uStar)‖ + ρ * ‖δEps - correctionRep b rEps‖ +
          ρ * ‖B' (rEps - residualRep b ℓ u)‖ := hstep1
    _ ≤ ‖uzawaErrorOp B ρ‖ * ‖u - uStar‖ +
          ρ * (ε * ((1 + ε) * ‖b‖ ^ 2 * ‖u - uStar‖)) +
          ρ * (‖b‖ * (ε * (‖b‖ * ‖u - uStar‖))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (‖uzawaErrorOp B ρ‖ + ρ * (ε ^ 2 + 2 * ε) * ‖B‖ ^ 2) * ‖u - uStar‖ := by
        rw [norm_trialToTestOp]; ring

/-- One-step error contraction bound for Inexact Approach 1:
$\|u^{k+1} - u^*\|_{\mathbb{U}} \le
(\|I - \rho B' B\| + \rho(\varepsilon^2 + 2\varepsilon)\|B\|^2) \|u^k - u^*\|_{\mathbb{U}}$. -/
theorem inexactApproach1_step_bound (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    {u : ℕ → U} {rEps : ℕ → V} {δEps : ℕ → U}
    (hr : ∀ k, ‖rEps k - residualRep b ℓ (u k)‖ ≤ ε * ‖residualRep b ℓ (u k)‖)
    (hδ : ∀ k, ‖δEps k - correctionRep b (rEps k)‖ ≤ ε * ‖correctionRep b (rEps k)‖)
    (hstep : ∀ k, u (k + 1) = u k + ρ • δEps k) (k : ℕ) :
    ‖u (k + 1) - variationalSol b hγ₁ hγ₂ ℓ‖ ≤
      (‖uzawaErrorOp (trialToTestOp b) ρ‖ + ρ * (ε ^ 2 + 2 * ε) * ‖trialToTestOp b‖ ^ 2) *
        ‖u k - variationalSol b hγ₁ hγ₂ ℓ‖ := by
  rw [hstep k]
  exact norm_inexact_uzawa_step_diff b hγ₁ hγ₂ ℓ hρ hε (u k) (hr k) (hδ k)

/-- Convergence of Inexact Approach 1: if $0 < \rho < 2\|B\|^{-2}$ and $\varepsilon > 0$ satisfies
$\varepsilon^2 + 2\varepsilon < (1 - \|I - \rho B' B\|) / (\rho \|B\|^2)$, then
$r^k_\varepsilon \to 0$, $\delta^k_\varepsilon \to 0$, and $u^k \to u^*$. -/
theorem tendsto_inexactApproach1 (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {ρ ε : ℝ} (hρ₀ : 0 < ρ)
    (hρ : ρ < 2 * ‖trialToTestOp b‖⁻¹ ^ 2) (hε₀ : 0 < ε)
    (hε : ε ^ 2 + 2 * ε <
      (1 - ‖uzawaErrorOp (trialToTestOp b) ρ‖) / (ρ * ‖trialToTestOp b‖ ^ 2))
    {u : ℕ → U} {rEps : ℕ → V} {δEps : ℕ → U}
    (hr : ∀ k, ‖rEps k - residualRep b ℓ (u k)‖ ≤ ε * ‖residualRep b ℓ (u k)‖)
    (hδ : ∀ k, ‖δEps k - correctionRep b (rEps k)‖ ≤ ε * ‖correctionRep b (rEps k)‖)
    (hstep : ∀ k, u (k + 1) = u k + ρ • δEps k) :
    Tendsto rEps atTop (𝓝 0) ∧
      Tendsto δEps atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) := by
  by_cases hU : Nontrivial U
  · set B := trialToTestOp b
    set uStar := variationalSol b hγ₁ hγ₂ ℓ
    set q : ℝ := ‖uzawaErrorOp B ρ‖ + ρ * (ε ^ 2 + 2 * ε) * ‖B‖ ^ 2
    have hE : (trialToTestEquiv b hγ₁ hγ₂).toContinuousLinearMap = B :=
      trialToTestEquiv_toContinuousLinearMap b hγ₁ hγ₂
    have hcontr : ‖uzawaErrorOp B ρ‖ < 1 := by
      rw [← hE] at hρ ⊢
      exact norm_uzawaErrorOp_lt_one (trialToTestEquiv b hγ₁ hγ₂) hρ₀ hρ
    have hBpos : 0 < ‖B‖ := opNorm_trialToTestOp_pos b hγ₁ hγ₂
    have hden_pos : 0 < ρ * ‖B‖ ^ 2 := mul_pos hρ₀ (sq_pos_of_pos hBpos)
    have hq_nonneg : 0 ≤ q := by
      have : 0 ≤ ε ^ 2 + 2 * ε := by positivity
      positivity
    have hq_lt_one : q < 1 := by
      have hmul := (lt_div_iff₀ hden_pos).mp hε
      linarith [hcontr]
    have hpow_bound : ∀ k : ℕ, ‖u k - uStar‖ ≤ q ^ k * ‖u 0 - uStar‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ‖u (k + 1) - uStar‖ ≤ q * ‖u k - uStar‖ :=
              inexactApproach1_step_bound b hγ₁ hγ₂ ℓ hρ₀ hε₀.le hr hδ hstep k
          _ ≤ q * (q ^ k * ‖u 0 - uStar‖) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (k + 1) * ‖u 0 - uStar‖ := by rw [pow_succ']; ring
    have hu_lim : Tendsto u atTop (𝓝 uStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hg : Tendsto (fun k ↦ q ^ k * ‖u 0 - uStar‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ‖u 0 - uStar‖
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow_bound hg
    have hu_norm_lim : Tendsto (fun k ↦ ‖u k - uStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
    have hr_lim : Tendsto rEps atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hg : Tendsto (fun k ↦ (1 + ε) * ‖b‖ * ‖u k - uStar‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu_norm_lim.const_mul ((1 + ε) * ‖b‖)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_residualRep_inexact_le b hγ₁ hγ₂ ℓ (u k) hε₀.le (hr k)) hg
    have hδ_lim : Tendsto δEps atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hg : Tendsto (fun k ↦ (1 + ε) ^ 2 * ‖b‖ ^ 2 * ‖u k - uStar‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu_norm_lim.const_mul ((1 + ε) ^ 2 * ‖b‖ ^ 2)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_correctionRep_inexact_le b hγ₁ hγ₂ ℓ (u k) hε₀.le (hr k) (hδ k)) hg
    exact ⟨hr_lim, hδ_lim, hu_lim⟩
  · rw [not_nontrivial_iff_subsingleton] at hU
    have : Subsingleton V := (trialToTestEquiv b hγ₁ hγ₂).symm.injective.subsingleton
    exact ⟨tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _,
      tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _,
      tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _⟩

/-- One-step error contraction bound for Inexact Approach 2:
$\|u^{k+1}_\varepsilon - u^*\|_{\mathbb{U}} \le
(\|I - \rho B' B\| + \rho(\varepsilon^3 + 3\varepsilon^2 + 3\varepsilon)\|B\|^2)
\|u^k_\varepsilon - u^*\|_{\mathbb{U}}$. -/
theorem inexactApproach2_step_bound (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    {uEps : ℕ → U} {rEps : ℕ → V} {δEps : ℕ → U}
    (hr : ∀ k, ‖rEps k - residualRep b ℓ (uEps k)‖ ≤ ε * ‖residualRep b ℓ (uEps k)‖)
    (hδ : ∀ k, ‖δEps k - correctionRep b (rEps k)‖ ≤ ε * ‖correctionRep b (rEps k)‖)
    (hu : ∀ k, ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ ≤ ε * ‖ρ • δEps k‖) (k : ℕ) :
    ‖uEps (k + 1) - variationalSol b hγ₁ hγ₂ ℓ‖ ≤
      (‖uzawaErrorOp (trialToTestOp b) ρ‖ +
          ρ * (ε ^ 3 + 3 * ε ^ 2 + 3 * ε) * ‖trialToTestOp b‖ ^ 2) *
        ‖uEps k - variationalSol b hγ₁ hγ₂ ℓ‖ := by
  set uStar := variationalSol b hγ₁ hγ₂ ℓ
  set B := trialToTestOp b
  have h1 : ‖uEps (k + 1) - uStar‖ ≤
      ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ + ‖(uEps k + ρ • δEps k) - uStar‖ := by
    calc ‖uEps (k + 1) - uStar‖
        = ‖(uEps (k + 1) - (uEps k + ρ • δEps k)) + ((uEps k + ρ • δEps k) - uStar)‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ + ‖(uEps k + ρ • δEps k) - uStar‖ :=
          norm_add_le _ _
  have h2 : ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ ≤
      ρ * ε * (1 + ε) ^ 2 * ‖B‖ ^ 2 * ‖uEps k - uStar‖ := by
    calc ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖
        ≤ ε * ‖ρ • δEps k‖ := hu k
      _ = ρ * ε * ‖δEps k‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]; ring
      _ ≤ ρ * ε * ((1 + ε) ^ 2 * ‖b‖ ^ 2 * ‖uEps k - uStar‖) :=
          mul_le_mul_of_nonneg_left
            (norm_correctionRep_inexact_le b hγ₁ hγ₂ ℓ (uEps k) hε (hr k) (hδ k))
            (mul_nonneg hρ.le hε)
      _ = ρ * ε * (1 + ε) ^ 2 * ‖B‖ ^ 2 * ‖uEps k - uStar‖ := by rw [norm_trialToTestOp]; ring
  have h3 := norm_inexact_uzawa_step_diff b hγ₁ hγ₂ ℓ hρ hε (uEps k) (hr k) (hδ k)
  calc ‖uEps (k + 1) - uStar‖
      ≤ ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ + ‖(uEps k + ρ • δEps k) - uStar‖ := h1
    _ ≤ ρ * ε * (1 + ε) ^ 2 * ‖B‖ ^ 2 * ‖uEps k - uStar‖ +
          (‖uzawaErrorOp B ρ‖ + ρ * (ε ^ 2 + 2 * ε) * ‖B‖ ^ 2) * ‖uEps k - uStar‖ :=
        add_le_add h2 h3
    _ = (‖uzawaErrorOp B ρ‖ + ρ * (ε ^ 3 + 3 * ε ^ 2 + 3 * ε) * ‖B‖ ^ 2) *
          ‖uEps k - uStar‖ := by ring

/-- Convergence of Inexact Approach 2: if $0 < \rho < 2\|B\|^{-2}$ and $\varepsilon > 0$ satisfies
$\varepsilon^3 + 3\varepsilon^2 + 3\varepsilon < (1 - \|I - \rho B' B\|) / (\rho \|B\|^2)$, then
$r^k_\varepsilon \to 0$, $\delta^k_\varepsilon \to 0$, and $u^k_\varepsilon \to u^*$. -/
theorem tendsto_inexactApproach2 (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) {ρ ε : ℝ} (hρ₀ : 0 < ρ)
    (hρ : ρ < 2 * ‖trialToTestOp b‖⁻¹ ^ 2) (hε₀ : 0 < ε)
    (hε : ε ^ 3 + 3 * ε ^ 2 + 3 * ε <
      (1 - ‖uzawaErrorOp (trialToTestOp b) ρ‖) / (ρ * ‖trialToTestOp b‖ ^ 2))
    {uEps : ℕ → U} {rEps : ℕ → V} {δEps : ℕ → U}
    (hr : ∀ k, ‖rEps k - residualRep b ℓ (uEps k)‖ ≤ ε * ‖residualRep b ℓ (uEps k)‖)
    (hδ : ∀ k, ‖δEps k - correctionRep b (rEps k)‖ ≤ ε * ‖correctionRep b (rEps k)‖)
    (hu : ∀ k, ‖uEps (k + 1) - (uEps k + ρ • δEps k)‖ ≤ ε * ‖ρ • δEps k‖) :
    Tendsto rEps atTop (𝓝 0) ∧
      Tendsto δEps atTop (𝓝 0) ∧
      Tendsto uEps atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) := by
  by_cases hU : Nontrivial U
  · set B := trialToTestOp b
    set uStar := variationalSol b hγ₁ hγ₂ ℓ
    set q : ℝ := ‖uzawaErrorOp B ρ‖ + ρ * (ε ^ 3 + 3 * ε ^ 2 + 3 * ε) * ‖B‖ ^ 2
    have hE : (trialToTestEquiv b hγ₁ hγ₂).toContinuousLinearMap = B :=
      trialToTestEquiv_toContinuousLinearMap b hγ₁ hγ₂
    have hcontr : ‖uzawaErrorOp B ρ‖ < 1 := by
      rw [← hE] at hρ ⊢; exact norm_uzawaErrorOp_lt_one (trialToTestEquiv b hγ₁ hγ₂) hρ₀ hρ
    have hBpos : 0 < ‖B‖ := opNorm_trialToTestOp_pos b hγ₁ hγ₂
    have hden_pos : 0 < ρ * ‖B‖ ^ 2 := mul_pos hρ₀ (sq_pos_of_pos hBpos)
    have hq_nonneg : 0 ≤ q := by
      have : 0 ≤ ε ^ 3 + 3 * ε ^ 2 + 3 * ε := by positivity
      positivity
    have hq_lt_one : q < 1 := by
      have hmul := (lt_div_iff₀ hden_pos).mp hε
      linarith [hcontr]
    have hpow_bound : ∀ k : ℕ, ‖uEps k - uStar‖ ≤ q ^ k * ‖uEps 0 - uStar‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ‖uEps (k + 1) - uStar‖ ≤ q * ‖uEps k - uStar‖ :=
              inexactApproach2_step_bound b hγ₁ hγ₂ ℓ hρ₀ hε₀.le hr hδ hu k
          _ ≤ q * (q ^ k * ‖uEps 0 - uStar‖) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (k + 1) * ‖uEps 0 - uStar‖ := by rw [pow_succ']; ring
    have hu_lim : Tendsto uEps atTop (𝓝 uStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hg : Tendsto (fun k ↦ q ^ k * ‖uEps 0 - uStar‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ‖uEps 0 - uStar‖
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow_bound hg
    have hu_norm_lim : Tendsto (fun k ↦ ‖uEps k - uStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
    have hr_lim : Tendsto rEps atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hg : Tendsto (fun k ↦ (1 + ε) * ‖b‖ * ‖uEps k - uStar‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu_norm_lim.const_mul ((1 + ε) * ‖b‖)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_residualRep_inexact_le b hγ₁ hγ₂ ℓ (uEps k) hε₀.le (hr k)) hg
    have hδ_lim : Tendsto δEps atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hg : Tendsto (fun k ↦ (1 + ε) ^ 2 * ‖b‖ ^ 2 * ‖uEps k - uStar‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu_norm_lim.const_mul ((1 + ε) ^ 2 * ‖b‖ ^ 2)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_correctionRep_inexact_le b hγ₁ hγ₂ ℓ (uEps k) hε₀.le (hr k) (hδ k)) hg
    exact ⟨hr_lim, hδ_lim, hu_lim⟩
  · rw [not_nontrivial_iff_subsingleton] at hU
    have : Subsingleton V := (trialToTestEquiv b hγ₁ hγ₂).symm.injective.subsingleton
    exact ⟨tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _,
      tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _,
      tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _⟩

end InexactUzawa

end Papers.arxiv_2603_12982

end

