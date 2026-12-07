module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Cote, Andy Sun, "On Locational Marginal
   Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental
   Theorems", arXiv:2603.19530v1, https://arxiv.org/abs/2603.19530v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19530.CombinedModel
public import PaperLib.Optimization.LinearProgramming.ParametricSensitivity
public import PaperLib.Optimization.LinearProgramming.TwoLevelLP

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Parametric Sensitivity, LME Derivative Theorems, PTDF Equivalence, and Appendix D Basis Lemmas

Formalization of parametric sensitivity, Locational Marginal Emissions (LME) subdifferential and
derivative theorems, equivalence with the Ruiz et al. (2010) Power Transfer Distribution Factor
(PTDF) formula, and two-level LP basis lemmas from `arXiv:2603.19530v1` (*On Locational Marginal
Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental Theorems*).

## Main declarations

- `Papers.arxiv_2603_19530.convex_matrix_perturbation_envelope`,
  `Papers.arxiv_2603_19530.hasDerivWithinAt_convex_matrix_perturbation_envelope`,
  `Papers.arxiv_2603_19530.freund_lp_matrix_perturbation_deriv`,
  `Papers.arxiv_2603_19530.freund_lp_matrix_perturbation_deriv_of_nondegenerateBasis`.
- `Papers.arxiv_2603_19530.combined_cross_load_le`,
  `Papers.arxiv_2603_19530.combined_nodalEmissions_diff_lower`,
  `Papers.arxiv_2603_19530.combined_nodalEmissions_diff_upper`,
  `Papers.arxiv_2603_19530.nodalEmissions_subdifferential_bounds`,
  `Papers.arxiv_2603_19530.hasDerivAt_nodalEmissions_iff_unique_extendedLME`,
  `Papers.arxiv_2603_19530.hasDerivAt_nodalEmissions_eq_extendedLME`,
  `Papers.arxiv_2603_19530.classicalLME_eq_extendedLME_of_hasDerivAt`.
- `Papers.arxiv_2603_19530.IsPTDFMatrix`, `Papers.arxiv_2603_19530.kvl_flow_eq_ptdf_mulVec`,
  `Papers.arxiv_2603_19530.ruizMatrix`, `Papers.arxiv_2603_19530.ruizRhs`,
  `Papers.arxiv_2603_19530.dcopf_lmp_eq_ruiz_ptdf_formula`,
  `Papers.arxiv_2603_19530.extendedLME_eq_ruiz_ptdf_formula`,
  `Papers.arxiv_2603_19530.extendedLME_eq_ruiz_ptdf_inv`,
  `Papers.arxiv_2603_19530.hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf`.
- `Papers.arxiv_2603_19530.combinedLP_nondegenerate_basis_equivalence`,
  `Papers.arxiv_2603_19530.combinedLP_basis_contains_primal_basis`,
  `Papers.arxiv_2603_19530.combinedLP_basis_optimal_Icc_of_Ioo`.

## Source correspondence & formalization notes (`arXiv:2603.19530v1`)

- `managment_science_paper.tex`: Section 2.1 PTDF response equation,
  Section 2.2 Lemma 1 & Corollary 1, Section 2.3 Theorem 2 & Corollary 2,
  Appendix C Lemma 2, Appendix D Lemmas 3–5.
- Formalization notes: (1) Corollary 1 & Theorem 2: literal uniqueness of the Combined Model
  dual `p` never holds (`combinedDualRayShift`); differentiability and the LME derivative are
  characterized intrinsically via uniqueness of `d.pi i` and `extendedLME d p i` across optimal
  duals. (2) Section 2.1 / Section 2.3 Corollary 2: `ruizMatrix` formalizes the transpose
  `[\mathbf{1}^\top; \tilde{\Psi}]` of printed `[\mathbf{1} \mid \tilde{\Psi}^\top]` with top
  entry `1` in `ruizRhs`. (3) Appendix D Eq. (Combined LP Dual):
  `combinedLP_nondegenerate_basis_equivalence` uses the corrected nonpositive dual multiplier sign
  `LinearProgramming.IsCombinedLPDualOptimal`.
-/

open Filter Set
open scoped Matrix BigOperators Topology

namespace Papers.arxiv_2603_19530

public section

/-! ### Convex Envelope (Lemma 2) and Freund LP Sensitivity (Lemma 1) -/

section ConvexAndFreund

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Appendix C Envelope Lemma (`Lemma 2`)**: for a convex differentiable objective
`c : (n → ℝ) → ℝ` with gradient `grad` under matrix perturbations `(A + α • G) *ᵥ x = b`, `x ≥ 0`,
if `(x, p, lam)` is a Lagrangian saddle point at `α`, `z` has right derivative `d` at `α`, and
a sequence `αs k > α` converging to `α` admits saddle points `(xs k, ps k, lams k)` with
`xs k → x` and `ps k → p`, then `d = -(p ⬝ᵥ (G *ᵥ x))`. -/
theorem convex_matrix_perturbation_envelope {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α d : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {αs : ℕ → ℝ} {xs : ℕ → n → ℝ} {ps : ℕ → m → ℝ} {lams : ℕ → n → ℝ}
    (hc : ConvexOn ℝ Set.univ c)
    (hd : ∀ y, HasFDerivAt c (LinearProgramming.dotCLM (grad y)) y)
    (hx : LinearProgramming.PerturbedConvexPrimalFeasible A G b α x)
    (hlam : ∀ j, 0 ≤ lam j)
    (hsaddle : ∀ y : n → ℝ, c x ≤ c y - p ⬝ᵥ ((A + α • G) *ᵥ y - b) - lam ⬝ᵥ y)
    (hzα : z α = c x)
    (hz : HasDerivWithinAt z d (Set.Ioi α) α)
    (hα_gt : ∀ k, α < αs k)
    (hα_lim : Tendsto αs atTop (𝓝 α))
    (hx_seq : ∀ k, LinearProgramming.PerturbedConvexPrimalFeasible A G b (αs k) (xs k))
    (hlam_seq : ∀ k j, 0 ≤ lams k j)
    (hsaddle_seq : ∀ k (y : n → ℝ),
      c (xs k) ≤ c y - ps k ⬝ᵥ ((A + αs k • G) *ᵥ y - b) - lams k ⬝ᵥ y)
    (hz_seq : ∀ k, z (αs k) = c (xs k))
    (hx_lim : Tendsto xs atTop (𝓝 x))
    (hp_lim : Tendsto ps atTop (𝓝 p)) :
    d = -(p ⬝ᵥ (G *ᵥ x)) :=
  LinearProgramming.derivWithin_eq_of_perturbedConvexKKT_right hc hd
    (LinearProgramming.perturbedConvexKKT_of_strongDuality hx hlam (hd x) hsaddle) hzα
    (hasDerivWithinAt_Ioi_iff_Ici.mp hz) hα_gt hα_lim
    (fun k ↦ LinearProgramming.perturbedConvexKKT_of_strongDuality (hx_seq k) (hlam_seq k)
      (hd (xs k)) (hsaddle_seq k))
    hz_seq hx_lim hp_lim

/-- **Unconditional right-sided convex envelope theorem (`Lemma 2`)**: if Lagrangian saddle
points `(xs α', ps α', lams α')` exist on a right neighborhood `𝓝[>] α` with `xs → x` and
`ps → p`, then `z` is right-differentiable at `α` with `HasDerivWithinAt z (-(p ⬝ᵥ (G *ᵥ x)))
(Set.Ioi α) α`. -/
theorem hasDerivWithinAt_convex_matrix_perturbation_envelope {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {xs : ℝ → n → ℝ} {ps : ℝ → m → ℝ} {lams : ℝ → n → ℝ}
    (hc : ConvexOn ℝ Set.univ c)
    (hd : ∀ y, HasFDerivAt c (LinearProgramming.dotCLM (grad y)) y)
    (hx : LinearProgramming.PerturbedConvexPrimalFeasible A G b α x)
    (hlam : ∀ j, 0 ≤ lam j)
    (hsaddle : ∀ y : n → ℝ, c x ≤ c y - p ⬝ᵥ ((A + α • G) *ᵥ y - b) - lam ⬝ᵥ y)
    (hzα : z α = c x)
    (h_nhds : ∀ᶠ α' in 𝓝[>] α,
      LinearProgramming.PerturbedConvexPrimalFeasible A G b α' (xs α') ∧
        (∀ j, 0 ≤ lams α' j) ∧
        (∀ y : n → ℝ, c (xs α') ≤ c y - ps α' ⬝ᵥ ((A + α' • G) *ᵥ y - b) - lams α' ⬝ᵥ y) ∧
        z α' = c (xs α'))
    (hx_lim : Tendsto xs (𝓝[>] α) (𝓝 x))
    (hp_lim : Tendsto ps (𝓝[>] α) (𝓝 p)) :
    HasDerivWithinAt z (-(p ⬝ᵥ (G *ᵥ x))) (Set.Ioi α) α :=
  hasDerivWithinAt_Ioi_iff_Ici.mpr <|
    LinearProgramming.hasDerivWithinAt_right_of_perturbedConvexKKT hc hd
      (LinearProgramming.perturbedConvexKKT_of_strongDuality hx hlam (hd x) hsaddle) hzα
      (h_nhds.mono fun α' ⟨hx', hlam', hs', hz'⟩ ↦
        ⟨LinearProgramming.perturbedConvexKKT_of_strongDuality hx' hlam' (hd (xs α')) hs', hz'⟩)
      hx_lim hp_lim

/-- **Freund's LP matrix-perturbation sensitivity lemma (`Lemma 1`, differentiability form)**:
if the optimal value `z` of `min { c ⬝ᵥ x | (A + α • G) *ᵥ x = b, x ≥ 0 }` has derivative `d` at
`α` and a sequence `αs k ≠ α` converging to `α` has primal–dual optima `(xs k, ps k) → (x, p)`,
then `d = -(p ⬝ᵥ (G *ᵥ x))`. -/
theorem freund_lp_matrix_perturbation_deriv {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {z : ℝ → ℝ} {α d : ℝ} {x : n → ℝ} {p : m → ℝ}
    {αs : ℕ → ℝ} {xs : ℕ → n → ℝ} {ps : ℕ → m → ℝ}
    (hx : LinearProgramming.IsPrimalOptimal (A + α • G) b c x)
    (hp : LinearProgramming.IsDualOptimal (A + α • G) b c p)
    (hzα : z α = c ⬝ᵥ x) (hz : HasDerivAt z d α)
    (hα_ne : ∀ k, αs k ≠ α) (hα_lim : Tendsto αs atTop (𝓝 α))
    (hx_seq : ∀ k, LinearProgramming.IsPrimalOptimal (A + αs k • G) b c (xs k))
    (hp_seq : ∀ k, LinearProgramming.IsDualOptimal (A + αs k • G) b c (ps k))
    (hz_seq : ∀ k, z (αs k) = c ⬝ᵥ xs k)
    (hx_lim : Tendsto xs atTop (𝓝 x)) (hp_lim : Tendsto ps atTop (𝓝 p)) :
    d = -(p ⬝ᵥ (G *ᵥ x)) :=
  LinearProgramming.deriv_eq_neg_dotProduct_mulVec_of_hasDerivAt hx hp hzα hz hα_ne hα_lim hx_seq
    hp_seq hz_seq hx_lim hp_lim

/-- **Freund's LP matrix-perturbation sensitivity lemma (`Lemma 1`, nondegenerate basis form)**:
at any nondegenerate optimal basis `B : m ↪ n` of `(A + α₀ • G, b, c)`, the optimal value function
`z` is differentiable at `α₀` with exact derivative `-(p₀ ⬝ᵥ (G *ᵥ x₀))`. -/
theorem freund_lp_matrix_perturbation_deriv_of_nondegenerateBasis [DecidableEq m]
    {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {z : ℝ → ℝ} {α₀ : ℝ} {B : m ↪ n}
    (hB : LinearProgramming.IsNondegenerateOptimalBasis A G b c α₀ B)
    (hz : ∀ᶠ α in 𝓝 α₀, ∀ x, LinearProgramming.IsPrimalOptimal (A + α • G) b c x → z α = c ⬝ᵥ x) :
    let x₀ := LinearProgramming.basisPrimalVec B (((A + α₀ • G).submatrix id B)⁻¹ *ᵥ b)
    let p₀ := (((A + α₀ • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
    HasDerivAt z (-(p₀ ⬝ᵥ (G *ᵥ x₀))) α₀ :=
  LinearProgramming.hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis hB hz

end ConvexAndFreund

/-! ### Combined Model Perturbation Sandwich, `Corollary 1`, and `Theorem 2` -/

private lemma sum_kvl_dual_zero {N G L : Type*} [Finite N] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) {f z : L → ℝ} {θ : N → ℝ}
    (hkvl : ∀ l : L, net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) - f l = 0)
    (hstat : ∀ j : N, (∑ l : L with net.lineFrom l = j, net.admittance l * z l) -
      (∑ l : L with net.lineTo l = j, net.admittance l * z l) = 0) :
    ∑ l : L, z l * f l = 0 := by
  have := Fintype.ofFinite N
  simp_rw [← sub_eq_zero.mp (hkvl _)]; rw [sum_bus_line_kvl]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hstat j, mul_zero]

private lemma sum_mul_nonneg {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) : 0 ≤ ∑ k, a k * b k :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hb k)

section CombinedSensitivity

variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

private lemma combined_cross_load_gap_eq {net : GridNetwork N G L} {load₁ load₂ : N → ℝ}
    {x₂ : DCOPFPrimal N G L} {d₂ : DCOPFDual N G L} {p₁ : CombinedDual N G L}
    (hxd₂ : CombinedFeasible net load₂ x₂ d₂) (hp₁ : CombinedDualFeasible net load₁ p₁) :
    dcopfEmissions net x₂ - combinedDualObj net load₁ p₁ =
      (∑ j : N, extendedLME d₂ p₁ j * (load₂ j - load₁ j)) +
        (∑ l : L, (-p₁.pRhoPos l) * (net.fMax l - x₂.flow l)) +
        (∑ l : L, p₁.pRhoNeg l * (x₂.flow l + net.fMax l)) +
        (∑ g : G, (-p₁.pGammaPos g) * (net.pMax g - x₂.gen g)) +
        (∑ g : G, p₁.pGammaNeg g * (x₂.gen g - net.pMin g)) +
        (∑ g : G, (-d₂.gammaPos g) * (p₁.pPG g - p₁.pO * net.pMax g)) +
        (∑ g : G, d₂.gammaNeg g * (p₁.pO * net.pMin g - p₁.pPG g)) +
        (∑ l : L, (-d₂.rhoPos l) * (p₁.pF l - p₁.pO * net.fMax l)) +
        (∑ l : L, d₂.rhoNeg l * (-p₁.pO * net.fMax l - p₁.pF l)) := by
  have hcost_eq := hxd₂.dcopfCost_eq_dualObj
  obtain ⟨hx₂, hd₂, _⟩ := (combinedFeasible_iff _ _ _ _).mp hxd₂
  obtain ⟨hkvl, hfb, _, _, _, _⟩ := (dcopfFeasible_iff _ _ _).mp hx₂
  obtain ⟨hdg, hdl, hda, _, _, _, _⟩ := (dcopfDualFeasible_iff _ _).mp hd₂
  obtain ⟨hpg, hpf, hpv, hpkvl, hpfb, _, _, _, _, _, _, _, _, _⟩ :=
    (combinedDualFeasible_iff _ _ _).mp hp₁
  have hEm : dcopfEmissions net x₂ = (∑ g : G, p₁.pPi (net.genBus g) * x₂.gen g) +
      (∑ g : G, p₁.pGammaPos g * x₂.gen g) + (∑ g : G, p₁.pGammaNeg g * x₂.gen g) +
      p₁.pO * dcopfCost net x₂ := by
    simp only [dcopfEmissions_def, dcopfCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by linear_combination x₂.gen g * hpg g
  have hzp := sum_kvl_dual_zero net hkvl hpv
  have hzd := sum_kvl_dual_zero net hpkvl hda
  have hpPi_gen : ∑ g : G, p₁.pPi (net.genBus g) * x₂.gen g = (∑ j : N, p₁.pPi j * load₂ j) +
      (∑ l : L, p₁.pRhoPos l * x₂.flow l) + ∑ l : L, p₁.pRhoNeg l * x₂.flow l := by
    have h1 : ∑ g : G, p₁.pPi (net.genBus g) * x₂.gen g = (∑ j : N, p₁.pPi j * load₂ j) +
        ∑ l : L, (p₁.pPi (net.lineFrom l) - p₁.pPi (net.lineTo l)) * x₂.flow l := by
      rw [← sum_bus_gen_eq net.genBus p₁.pPi x₂.gen, ← sum_bus_line_diff, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination p₁.pPi j * hfb j
    have h3 : ∑ l : L, (p₁.pPi (net.lineFrom l) - p₁.pPi (net.lineTo l)) * x₂.flow l =
        (∑ l : L, p₁.pZ l * x₂.flow l) + (∑ l : L, p₁.pRhoPos l * x₂.flow l) +
          ∑ l : L, p₁.pRhoNeg l * x₂.flow l := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination x₂.flow l * hpf l
    linarith
  have hpPG_cost : ∑ g : G, p₁.pPG g * net.cost g = p₁.pO * (∑ j : N, d₂.pi j * load₁ j) +
      (∑ l : L, d₂.rhoPos l * p₁.pF l) + (∑ l : L, d₂.rhoNeg l * p₁.pF l) +
      (∑ g : G, d₂.gammaPos g * p₁.pPG g) + ∑ g : G, d₂.gammaNeg g * p₁.pPG g := by
    have h1 : ∑ g : G, p₁.pPG g * net.cost g = (∑ g : G, d₂.gammaPos g * p₁.pPG g) +
        (∑ g : G, d₂.gammaNeg g * p₁.pPG g) + ∑ g : G, d₂.pi (net.genBus g) * p₁.pPG g := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by linear_combination -p₁.pPG g * hdg g
    have h2 : ∑ g : G, d₂.pi (net.genBus g) * p₁.pPG g = p₁.pO * (∑ j : N, d₂.pi j * load₁ j) +
        ∑ l : L, (d₂.pi (net.lineFrom l) - d₂.pi (net.lineTo l)) * p₁.pF l := by
      rw [← sum_bus_gen_eq net.genBus d₂.pi p₁.pPG, ← sum_bus_line_diff, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination d₂.pi j * hpfb j
    have h4 : ∑ l : L, (d₂.pi (net.lineFrom l) - d₂.pi (net.lineTo l)) * p₁.pF l =
        (∑ l : L, d₂.rhoPos l * p₁.pF l) + (∑ l : L, d₂.rhoNeg l * p₁.pF l) -
          ∑ l : L, d₂.z l * p₁.pF l := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination -p₁.pF l * hdl l
    linarith
  have hload : ∑ j : N, extendedLME d₂ p₁ j * (load₂ j - load₁ j) =
      (∑ j : N, p₁.pPi j * load₂ j) - (∑ j : N, p₁.pPi j * load₁ j) +
        p₁.pO * (∑ j : N, d₂.pi j * load₂ j) - p₁.pO * (∑ j : N, d₂.pi j * load₁ j) := by
    simp only [extendedLME_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hEm, hpPi_gen, hcost_eq, dcopfDualObj_def, combinedDualObj_def, hpPG_cost, hload]
  simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_neg, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [mul_left_comm p₁.pO]; ring

/-- **Cross-load Combined Model duality inequality**: pairing a Combined-Model feasible primal
solution `(x₂, d₂)` at `load₂` with a Combined-Model dual feasible multiplier `p₁` at `load₁`
yields `∑ j, extendedLME d₂ p₁ j * (load₂ j - load₁ j) ≤ dcopfEmissions net x₂ -
combinedDualObj net load₁ p₁`. -/
theorem combined_cross_load_le {net : GridNetwork N G L} {load₁ load₂ : N → ℝ}
    {x₂ : DCOPFPrimal N G L} {d₂ : DCOPFDual N G L} {p₁ : CombinedDual N G L}
    (hxd₂ : CombinedFeasible net load₂ x₂ d₂) (hp₁ : CombinedDualFeasible net load₁ p₁) :
    ∑ j : N, extendedLME d₂ p₁ j * (load₂ j - load₁ j) ≤
      dcopfEmissions net x₂ - combinedDualObj net load₁ p₁ := by
  have hgap := combined_cross_load_gap_eq hxd₂ hp₁
  obtain ⟨hx₂, hd₂, _⟩ := (combinedFeasible_iff _ _ _ _).mp hxd₂
  obtain ⟨_, _, hfmax, hfmin, hpmax, hpmin⟩ := (dcopfFeasible_iff _ _ _).mp hx₂
  obtain ⟨_, _, _, hrp, hrn, hgp, hgn⟩ := (dcopfDualFeasible_iff _ _).mp hd₂
  obtain ⟨_, _, _, _, _, hprp, hprn, hpgp, hpgn, _, hppg1, hppg2, hpf1, hpf2⟩ :=
    (combinedDualFeasible_iff _ _ _).mp hp₁
  have s1 := sum_mul_nonneg (fun l ↦ neg_nonneg.mpr (hprp l)) fun l ↦ sub_nonneg.mpr (hfmax l)
  have s2 := sum_mul_nonneg hprn fun l ↦ show 0 ≤ x₂.flow l + net.fMax l by linarith [hfmin l]
  have s3 := sum_mul_nonneg (fun g ↦ neg_nonneg.mpr (hpgp g)) fun g ↦ sub_nonneg.mpr (hpmax g)
  have s4 := sum_mul_nonneg hpgn fun g ↦ sub_nonneg.mpr (hpmin g)
  have s5 := sum_mul_nonneg (fun g ↦ neg_nonneg.mpr (hgp g)) fun g ↦ sub_nonneg.mpr (hppg1 g)
  have s6 := sum_mul_nonneg hgn fun g ↦ sub_nonneg.mpr (hppg2 g)
  have s7 := sum_mul_nonneg (fun l ↦ neg_nonneg.mpr (hrp l)) fun l ↦ sub_nonneg.mpr (hpf1 l)
  have s8 := sum_mul_nonneg hrn fun l ↦ sub_nonneg.mpr (hpf2 l)
  linarith

end CombinedSensitivity

section CombinedSensitivityHelpers

private lemma sum_extendedLME_load_diff {N G L : Type*} [Fintype N] [DecidableEq N]
    (d : DCOPFDual N G L) (p : CombinedDual N G L) (load : N → ℝ) (i : N) (α₁ α₂ : ℝ) :
    ∑ j : N, extendedLME d p j *
        ((load + α₂ • Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ)) j -
          (load + α₁ • Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ)) j) =
      (p.pPi i + p.pO * d.pi i) * (α₂ - α₁) := by
  have h : ∑ j : N, extendedLME d p j *
      ((load + α₂ • Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ)) j -
        (load + α₁ • Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ)) j) =
      ∑ j : N, if j = i then (p.pPi i + p.pO * d.pi i) * (α₂ - α₁) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [extendedLME_apply]
      · simp [hji]
  rw [h]; simp

private lemma continuousAffineMap_real_apply (A : ℝ →ᴬ[ℝ] ℝ) (α : ℝ) :
    A α = A 0 + (A 1 - A 0) * α := by
  have h1 : A 1 = A.contLinear 1 + A 0 := by simpa [vadd_eq_add] using A.map_vadd (0 : ℝ) (1 : ℝ)
  have hα : A α = A.contLinear α + A 0 := by simpa [vadd_eq_add] using A.map_vadd (0 : ℝ) α
  have hlin : A.contLinear α = α * A.contLinear 1 := by
    simpa [smul_eq_mul] using A.contLinear.map_smul α (1 : ℝ)
  rw [hα, hlin, show A.contLinear 1 = A 1 - A 0 by linarith]; ring

private lemma dcopfDualObj_add_single {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L)
    (i : N) (α : ℝ) :
    dcopfDualObj net (load + α • Pi.single i 1) d = dcopfDualObj net load d + d.pi i * α := by
  simp only [dcopfDualObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hsingle : ∑ j : N, d.pi j * (α * Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ) j) =
      d.pi i * α := by
    rw [Finset.sum_congr rfl (g := fun j ↦ if j = i then d.pi i * α else 0) fun j _ ↦ by
      by_cases h : j = i <;> simp [h]]
    simp
  rw [hsingle]; ring

private lemma dcopfFeasible_convexCombo {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load₁ load₂ : N → ℝ} {x₁ x₂ : DCOPFPrimal N G L} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx₁ : DCOPFFeasible net load₁ x₁) (hx₂ : DCOPFFeasible net load₂ x₂) :
    let x : DCOPFPrimal N G L :=
      ⟨fun g ↦ (1 - t) * x₁.gen g + t * x₂.gen g,
       fun l ↦ (1 - t) * x₁.flow l + t * x₂.flow l,
       fun j ↦ (1 - t) * x₁.angle j + t * x₂.angle j⟩
    DCOPFFeasible net ((1 - t) • load₁ + t • load₂) x ∧
      dcopfCost net x = (1 - t) * dcopfCost net x₁ + t * dcopfCost net x₂ := by
  dsimp only; rw [dcopfFeasible_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hk1, hf1, hfm1, hfn1, hpm1, hpn1⟩
  rcases hx₂ with ⟨hk2, hf2, hfm2, hfn2, hpm2, hpn2⟩
  refine ⟨⟨fun l ↦ by linear_combination (1 - t) * hk1 l + t * hk2 l, fun j ↦ ?_,
      fun l ↦ by nlinarith [hfm1 l, hfm2 l], fun l ↦ by nlinarith [hfn1 l, hfn2 l],
      fun g ↦ by nlinarith [hpm1 g, hpm2 g], fun g ↦ by nlinarith [hpn1 g, hpn2 g]⟩, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - t) * hf1 j + t * hf2 j
  · simp only [dcopfCost_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nodalEmissions_le_of_dcopfOptimal {N G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ} {i : N} {α : ℝ}
    {x : DCOPFPrimal N G L} (hx : DCOPFOptimal net (load + α • Pi.single i 1) x) :
    nodalEmissions net load i α ≤ dcopfEmissions net x := by
  rw [nodalEmissions_def, emissionsValue_def]
  refine csInf_le ⟨∑ g : G, min (net.sigma g * net.pMin g) (net.sigma g * net.pMax g), ?_⟩
    ⟨x, hx, rfl⟩
  rintro _ ⟨x', hx', rfl⟩; refine Finset.sum_le_sum fun g _ ↦ ?_
  rcases le_total 0 (net.sigma g) with hσ | hσ
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx'.1.2.2.2.2.2 g) hσ)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx'.1.2.2.2.2.1 g) hσ)

private lemma hasDerivAt_const_add_mul (c m : ℝ) : HasDerivAt (fun α : ℝ ↦ c + m * α) m 0 := by
  rw [hasDerivAt_iff_tendsto_slope]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0); simp [slope_def_field, hα]

private lemma mem_nodalEmissionsDomain_iff_exists {N G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ} {i : N} {α : ℝ} :
    α ∈ nodalEmissionsDomain net load i ↔ ∃ x, DCOPFOptimal net (load + α • Pi.single i 1) x := by
  rw [mem_nodalEmissionsDomain_iff, mem_emissionsDomain_iff]

private lemma hasDerivAt_zero_eq_of_eqOn_Icc {f : ℝ → ℝ} {c rL rR v δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ α ∈ Set.Icc (-δ) 0, f α = c + rL * α)
    (hR : ∀ α ∈ Set.Icc 0 δ, f α = c + rR * α)
    (hderiv : HasDerivAt f v 0) : v = rL ∧ v = rR := by
  have hR_d := (hasDerivAt_const_add_mul c rR).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhdsGE hδ) hR) (hR 0 ⟨le_rfl, hδ.le⟩)
  have hL_d := (hasDerivAt_const_add_mul c rL).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhdsLE (neg_lt_zero.mpr hδ)) hL)
    (hL 0 ⟨neg_nonpos.mpr hδ.le, le_rfl⟩)
  exact ⟨UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic (0 : ℝ)) hderiv.hasDerivWithinAt
      hL_d,
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (0 : ℝ)) hderiv.hasDerivWithinAt hR_d⟩

/-! #### Perturbed DC-OPF LP Infrastructure for Intrinsic Subdifferential Theorems -/

private abbrev PVar (N G L : Type*) := (G ⊕ L) ⊕ (N ⊕ Unit)
private abbrev PIneqRow (G L : Type*) := (L ⊕ L) ⊕ (G ⊕ G) ⊕ (Unit ⊕ Bool)
private abbrev PRow (N G L : Type*) := (Bool × (L ⊕ N)) ⊕ PIneqRow G L

private def pToVar {N G L : Type*} (x : DCOPFPrimal N G L) (α : ℝ) : PVar N G L → ℝ
  | .inl (.inl g) => x.gen g | .inl (.inr l) => x.flow l
  | .inr (.inl j) => x.angle j | .inr (.inr ()) => α

private def pVarToDCOPF {N G L : Type*} (v : PVar N G L → ℝ) : DCOPFPrimal N G L :=
  ⟨fun g ↦ v (.inl (.inl g)), fun l ↦ v (.inl (.inr l)), fun j ↦ v (.inr (.inl j))⟩

private def pEqMat {N G L : Type*} [DecidableEq N] [DecidableEq L]
    (net : GridNetwork N G L) (i : N) : (L ⊕ N) → PVar N G L → ℝ
  | .inl l, .inl (.inr l') => if l = l' then 1 else 0
  | .inl l, .inr (.inl j) => (if net.lineFrom l = j then -net.admittance l else 0) +
      (if net.lineTo l = j then net.admittance l else 0)
  | .inr j, .inl (.inl g) => if net.genBus g = j then 1 else 0
  | .inr j, .inl (.inr l) => (if net.lineFrom l = j then -1 else 0) +
      (if net.lineTo l = j then 1 else 0)
  | .inr j, .inr (.inr ()) => if j = i then -1 else 0
  | _, _ => 0

private def pIneqMat {N G L : Type*} [DecidableEq G] [DecidableEq L]
    (cCol : G → ℝ) (piVal : ℝ) : PIneqRow G L → PVar N G L → ℝ
  | .inl (.inl l), .inl (.inr l') => if l = l' then -1 else 0
  | .inl (.inr l), .inl (.inr l') => if l = l' then 1 else 0
  | .inr (.inl (.inl g)), .inl (.inl g') => if g = g' then -1 else 0
  | .inr (.inl (.inr g)), .inl (.inl g') => if g = g' then 1 else 0
  | .inr (.inr (.inl ())), .inl (.inl g) => -cCol g
  | .inr (.inr (.inl ())), .inr (.inr ()) => piVal
  | .inr (.inr (.inr true)), .inr (.inr ()) => -1
  | .inr (.inr (.inr false)), .inr (.inr ()) => 1
  | _, _ => 0

private def pMat {N G L : Type*} [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (i : N) (cCol : G → ℝ) (piVal : ℝ) :
    Matrix (PRow N G L) (PVar N G L) ℝ :=
  Matrix.of fun r u ↦ match r with
    | .inl (true, e) => pEqMat net i e u | .inl (false, e) => -pEqMat net i e u
    | .inr q => pIneqMat cCol piVal q u

private def pRhs {N G L : Type*} (net : GridNetwork N G L) (load : N → ℝ) (c₀ δ : ℝ) :
    PRow N G L → ℝ
  | .inl (true, .inl _) | .inl (false, .inl _) => 0
  | .inl (true, .inr j) => load j | .inl (false, .inr j) => -load j
  | .inr (.inl (.inl l)) | .inr (.inl (.inr l)) => -net.fMax l
  | .inr (.inr (.inl (.inl g))) => -net.pMax g | .inr (.inr (.inl (.inr g))) => net.pMin g
  | .inr (.inr (.inr (.inl ()))) => -c₀ | .inr (.inr (.inr (.inr _))) => -δ

private lemma sum_ite_neg' {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ a : α, if p a then -f a else 0) = -(∑ a : α, if p a then f a else 0) := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma pMat_primal_iff {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) (i : N) (cCol : G → ℝ) (piVal c₀ δ : ℝ)
    (v : PVar N G L → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (pMat net i cCol piVal)
        (pRhs net load c₀ δ) v ↔
      DCOPFFeasible net (load + v (.inr (.inr ())) • Pi.single i 1) (pVarToDCOPF v) ∧
        (∑ g : G, cCol g * v (.inl (.inl g))) - piVal * v (.inr (.inr ())) ≤ c₀ ∧
        v (.inr (.inr ())) ∈ Set.Icc (-δ) δ := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, dcopfFeasible_iff]
  have heq : ∀ e, ∑ u : PVar N G L, pEqMat net i e u * v u = match e with
      | .inl l => v (.inl (.inr l)) - net.admittance l *
          (v (.inr (.inl (net.lineFrom l))) - v (.inr (.inl (net.lineTo l))))
      | .inr j => (∑ g : G with net.genBus g = j, v (.inl (.inl g))) -
          (∑ l : L with net.lineFrom l = j, v (.inl (.inr l))) +
          (∑ l : L with net.lineTo l = j, v (.inl (.inr l))) -
          v (.inr (.inr ())) * Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ) j := fun e ↦ by
    cases e with
    | inl l =>
      simp only [Fintype.sum_sum_type, pEqMat, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
        add_mul, Finset.sum_add_distrib, ite_mul, one_mul, Fintype.sum_ite_eq]; ring
    | inr j =>
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, pEqMat, zero_mul,
        Finset.sum_const_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
        neg_one_mul, Finset.sum_filter, sum_ite_neg', Pi.single_apply]
      by_cases hji : j = i <;> simp [hji] <;> ring
  have hineq : ∀ q, ∑ u : PVar N G L, pIneqMat (N := N) cCol piVal q u * v u = match q with
      | .inl (.inl l) => -v (.inl (.inr l)) | .inl (.inr l) => v (.inl (.inr l))
      | .inr (.inl (.inl g)) => -v (.inl (.inl g)) | .inr (.inl (.inr g)) => v (.inl (.inl g))
      | .inr (.inr (.inl ())) => -(∑ g : G, cCol g * v (.inl (.inl g))) +
          piVal * v (.inr (.inr ()))
      | .inr (.inr (.inr true)) => -v (.inr (.inr ()))
      | .inr (.inr (.inr false)) => v (.inr (.inr ())) := fun q ↦ by
    rcases q with (l | l) | (g | g) | (⟨⟩ | true | false) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, pIneqMat, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul, neg_mul,
        Finset.sum_neg_distrib, Fintype.sum_ite_eq]
  have hmul : ∀ r, (pMat net i cCol piVal *ᵥ v) r = match r with
      | .inl (true, e) => ∑ u, pEqMat net i e u * v u
      | .inl (false, e) => -(∑ u, pEqMat net i e u * v u)
      | .inr q => ∑ u, pIneqMat cCol piVal q u * v u := fun r ↦ by
    rcases r with ⟨b, e⟩ | q
    · cases b <;> simp [Matrix.mulVec, dotProduct, pMat, Finset.sum_neg_distrib]
    · rfl
  constructor
  · intro h
    have hE : ∀ e, ∑ u, pEqMat net i e u * v u = match e with | .inl _ => 0 | .inr j => load j :=
      fun e ↦ by
        have h1 := h (.inl (true, e)); have h2 := h (.inl (false, e))
        rw [hmul] at h1 h2; cases e <;> (simp only [pRhs] at h1 h2; linarith)
    have hI : ∀ q, pRhs net load c₀ δ (.inr q) ≤ ∑ u, pIneqMat cCol piVal q u * v u := fun q ↦ by
      have h1 := h (.inr q); rwa [hmul] at h1
    simp only [heq] at hE; simp only [hineq, pRhs] at hI; simp only [pVarToDCOPF]
    refine ⟨⟨fun l ↦ by linarith [hE (.inl l)],
      fun j ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hE (.inr j)],
      fun l ↦ by linarith [hI (.inl (.inl l))], fun l ↦ by linarith [hI (.inl (.inr l))],
      fun g ↦ by linarith [hI (.inr (.inl (.inl g)))],
      fun g ↦ by linarith [hI (.inr (.inl (.inr g)))]⟩,
      by linarith [hI (.inr (.inr (.inl ())))],
      by linarith [hI (.inr (.inr (.inr false)))], by linarith [hI (.inr (.inr (.inr true)))]⟩
  · rintro ⟨⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩, hcost, hlo, hhi⟩ r
    simp only [pVarToDCOPF, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hkvl hfb hfmax hfmin
    simp only [pVarToDCOPF] at hpmax hpmin
    rw [hmul]
    rcases r with ⟨b, l | j⟩ | (l | l) | (g | g) | (⟨⟩ | true | false)
    · cases b <;> (dsimp only; rw [heq]; simp only [pRhs]; linarith [hkvl l])
    · cases b <;> (dsimp only; rw [heq]; simp only [pRhs]; linarith [hfb j])
    all_goals dsimp only; rw [hineq]; simp only [pRhs]; first
      | linarith [hfmax l] | linarith [hfmin l] | linarith [hpmax g] | linarith [hpmin g] | linarith

private lemma pMat_transpose_mulVec {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (i : N) (cCol : G → ℝ) (piVal : ℝ)
    (y : PRow N G L → ℝ) (u : PVar N G L) :
    let qZ := fun l : L ↦ y (.inl (true, .inl l)) - y (.inl (false, .inl l))
    let qPi := fun j : N ↦ y (.inl (true, .inr j)) - y (.inl (false, .inr j))
    ((pMat net i cCol piVal)ᵀ *ᵥ y) u = match u with
      | .inl (.inl g) => qPi (net.genBus g) - y (.inr (.inr (.inl (.inl g)))) +
          y (.inr (.inr (.inl (.inr g)))) - cCol g * y (.inr (.inr (.inr (.inl ()))))
      | .inl (.inr l) => qZ l - qPi (net.lineFrom l) + qPi (net.lineTo l) -
          y (.inr (.inl (.inl l))) + y (.inr (.inl (.inr l)))
      | .inr (.inl j) => -(∑ l : L with net.lineFrom l = j, net.admittance l * qZ l) +
          ∑ l : L with net.lineTo l = j, net.admittance l * qZ l
      | .inr (.inr ()) => -qPi i + piVal * y (.inr (.inr (.inr (.inl ())))) -
          y (.inr (.inr (.inr (.inr true)))) + y (.inr (.inr (.inr (.inr false)))) := by
  dsimp only
  let q : L ⊕ N → ℝ := fun e ↦ y (.inl (true, e)) - y (.inl (false, e))
  have hcol : ((pMat net i cCol piVal)ᵀ *ᵥ y) u =
      (∑ e : L ⊕ N, pEqMat net i e u * q e) +
        ∑ r : PIneqRow G L, pIneqMat cCol piVal r u * y (.inr r) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Fintype.sum_bool, Matrix.transpose_apply, pMat, Matrix.of_apply, q]; ring
  rw [hcol]
  rcases u with (g | l) | (j | ⟨⟩) <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, pEqMat, pIneqMat, q,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_filter, sum_ite_neg']
  all_goals ring

/-- Unified perturbed DC-OPF LP strong duality lemma used by both Helper A (DC-OPF subgradients)
and Helper C (Combined Model local subgradients). -/
private lemma exists_dcopfPert_dual {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {w cCol : G → ℝ} {piVal c₀ δ m : ℝ}
    (hδ : 0 < δ) (hx : DCOPFFeasible net load x) (hc₀ : ∑ g : G, cCol g * x.gen g ≤ c₀)
    (hsub : ∀ α ∈ Set.Icc (-δ) δ, ∀ x' : DCOPFPrimal N G L,
      DCOPFFeasible net (load + α • Pi.single i 1) x' →
        (∑ g : G, cCol g * x'.gen g) - piVal * α ≤ c₀ →
          (∑ g : G, w g * x.gen g) + m * α ≤ ∑ g : G, w g * x'.gen g) :
    ∃ (pZ : L → ℝ) (pPi : N → ℝ) (pRhoPos pRhoNeg : L → ℝ)
      (pGammaPos pGammaNeg : G → ℝ) (pO : ℝ),
      (∀ g : G, pPi (net.genBus g) + pGammaPos g + pGammaNeg g + pO * cCol g = w g) ∧
      (∀ l : L, pZ l - pPi (net.lineFrom l) + pPi (net.lineTo l) + pRhoPos l + pRhoNeg l = 0) ∧
      (∀ j : N, (∑ l : L with net.lineFrom l = j, net.admittance l * pZ l) -
        (∑ l : L with net.lineTo l = j, net.admittance l * pZ l) = 0) ∧
      pPi i + pO * piVal = m ∧ (∀ l, pRhoPos l ≤ 0) ∧ (∀ l, 0 ≤ pRhoNeg l) ∧
      (∀ g, pGammaPos g ≤ 0) ∧ (∀ g, 0 ≤ pGammaNeg g) ∧ pO ≤ 0 ∧
      (∑ j : N, pPi j * load j) + (∑ l : L, (pRhoPos l - pRhoNeg l) * net.fMax l) +
        (∑ g : G, pGammaPos g * net.pMax g) + (∑ g : G, pGammaNeg g * net.pMin g) + pO * c₀ =
          ∑ g : G, w g * x.gen g := by
  classical
  let cV : PVar N G L → ℝ := fun u ↦ match u with
    | .inl (.inl g) => w g | .inr (.inr ()) => -m | _ => 0
  have hcV_dot : ∀ v : PVar N G L → ℝ,
      cV ⬝ᵥ v = (∑ g : G, w g * v (.inl (.inl g))) - m * v (.inr (.inr ())) := fun v ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, cV, zero_mul,
      Finset.sum_const_zero, add_zero, neg_mul]; ring
  have hv0_feas : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (pMat net i cCol piVal)
      (pRhs net load c₀ δ) (pToVar x 0) :=
    (pMat_primal_iff net load i cCol piVal c₀ δ _).mpr
      ⟨by simpa [pToVar, pVarToDCOPF] using hx, by simpa [pToVar] using hc₀,
        ⟨neg_nonpos.mpr hδ.le, hδ.le⟩⟩
  have hv0_opt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (pMat net i cCol piVal)
      (pRhs net load c₀ δ) cV (pToVar x 0) :=
    ⟨hv0_feas, fun v' hv' ↦ by
      obtain ⟨hx', hc', hα'⟩ := (pMat_primal_iff net load i cCol piVal c₀ δ v').mp hv'
      have hle := hsub (v' (.inr (.inr ()))) hα' (pVarToDCOPF v') hx' hc'
      rw [hcV_dot, hcV_dot]; simp only [pToVar, pVarToDCOPF, mul_zero, sub_zero] at hle ⊢; linarith⟩
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      hv0_opt
  have hcs := (LinearProgramming.unrestrictedIneq_complementary_slackness_iff hv0_feas
    hy.isUnrestrictedIneqDualFeasible).mp hEq.symm
  have hyb : ∀ b : Bool, y (.inr (.inr (.inr (.inr b)))) = 0 := fun b ↦ by
    have h := hcs (.inr (.inr (.inr (.inr b))))
    have hmv : (pMat net i cCol piVal *ᵥ pToVar x 0) (.inr (.inr (.inr (.inr b)))) = 0 := by
      cases b <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pMat, pIneqMat, pToVar]
    rw [hmv] at h; simp only [pRhs, sub_neg_eq_add, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hδ.ne'
  rcases hy.isUnrestrictedIneqDualFeasible with ⟨hAt, hy0⟩
  have hst : ∀ u, ((pMat net i cCol piVal)ᵀ *ᵥ y) u = cV u := congrFun hAt
  simp only [pMat_transpose_mulVec, cV, hyb] at hst
  refine ⟨fun l ↦ y (.inl (true, .inl l)) - y (.inl (false, .inl l)),
    fun j ↦ y (.inl (true, .inr j)) - y (.inl (false, .inr j)),
    fun l ↦ -y (.inr (.inl (.inl l))), fun l ↦ y (.inr (.inl (.inr l))),
    fun g ↦ -y (.inr (.inr (.inl (.inl g)))), fun g ↦ y (.inr (.inr (.inl (.inr g)))),
    -y (.inr (.inr (.inr (.inl ())))),
    fun g ↦ by linarith [hst (.inl (.inl g))], fun l ↦ by linarith [hst (.inl (.inr l))],
    fun j ↦ by linarith [hst (.inr (.inl j))], by linarith [hst (.inr (.inr ()))],
    fun _ ↦ neg_nonpos.mpr (hy0 _), fun _ ↦ hy0 _, fun _ ↦ neg_nonpos.mpr (hy0 _), fun _ ↦ hy0 _,
    neg_nonpos.mpr (hy0 _), ?_⟩
  have hdot : pRhs net load c₀ δ ⬝ᵥ y =
      (∑ j : N, (y (.inl (true, .inr j)) - y (.inl (false, .inr j))) * load j) +
        (∑ l : L, (-y (.inr (.inl (.inl l))) - y (.inr (.inl (.inr l)))) * net.fMax l) +
        (∑ g : G, (-y (.inr (.inr (.inl (.inl g))))) * net.pMax g) +
        (∑ g : G, y (.inr (.inr (.inl (.inr g)))) * net.pMin g) +
        (-y (.inr (.inr (.inr (.inl ()))))) * c₀ := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    have hEqSum : ∑ e : L ⊕ N, ∑ b : Bool, pRhs net load c₀ δ (.inl (b, e)) * y (.inl (b, e)) =
        ∑ j : N, (y (.inl (true, .inr j)) - y (.inl (false, .inr j))) * load j := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_bool, pRhs, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hEqSum]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, pRhs, hyb, mul_zero,
      add_zero, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [mul_comm (net.fMax _) _, mul_comm (net.pMax _) _, mul_comm (net.pMin _) _,
      mul_comm c₀ _]; ring
  rw [← hdot, hEq, hcV_dot]; simp [pToVar]

/-- Helper A: any global subgradient `m` of the DC-OPF cost at `(load, x)` with respect to bus-`i`
demand perturbations is realized as `d.pi i` for some optimal DC-OPF dual `d`. -/
private lemma exists_dcopfDualOptimal_pi_eq_of_subgrad {N G L : Type*}
    [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {i : N} {x : DCOPFPrimal N G L} {m : ℝ}
    (hx : DCOPFFeasible net load x)
    (hsub : ∀ (α : ℝ) (x' : DCOPFPrimal N G L),
      DCOPFFeasible net (load + α • Pi.single i 1) x' →
        dcopfCost net x + m * α ≤ dcopfCost net x') :
    ∃ d : DCOPFDual N G L, DCOPFDualOptimal net load d ∧ d.pi i = m := by
  obtain ⟨pZ, pPi, pRP, pRN, pGP, pGN, pO, hg, hl, ha, hpi, h1, h2, h3, h4, _, hobj⟩ :=
    exists_dcopfPert_dual (w := net.cost) (cCol := fun _ ↦ 0) (piVal := 0) (c₀ := 0) (δ := 1)
      (m := m) zero_lt_one hx (by simp) fun α _ x' hx' _ ↦ hsub α x' hx'
  let d : DCOPFDual N G L := ⟨fun l ↦ -pZ l, pPi, pRP, pRN, pGP, pGN⟩
  have hd_feas : DCOPFDualFeasible net d :=
    ⟨fun g ↦ by dsimp only [d]; linarith [hg g], fun l ↦ by dsimp only [d]; linarith [hl l],
      fun j ↦ by dsimp only [d]; simp only [mul_neg, Finset.sum_neg_distrib]; linarith [ha j],
      h1, h2, h3, h4⟩
  have hcost_eq : dcopfCost net x = dcopfDualObj net load d := by
    rw [dcopfCost_def, dcopfDualObj_def]; dsimp only [d]; linarith
  exact ⟨d, dcopfDualOptimal_of_eq_cost hx hd_feas hcost_eq, by dsimp only [d]; linarith⟩

/-- Helper B: when `d.pi i` is unique among optimal DC-OPF duals at an interior demand point
`0 ∈ interior (nodalEmissionsDomain net load i)`, the same dual `d` remains DC-OPF dual optimal
throughout a closed interval `[-δ, δ]` around `0`. -/
private lemma exists_dcopfDualOptimal_on_Icc_of_unique_pi {N G L : Type*}
    [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hdom : nodalEmissionsDomain net load i ∈ 𝓝 (0 : ℝ))
    (hx : DCOPFOptimal net load x) (hd : DCOPFDualOptimal net load d)
    (hpi_uniq : ∀ d', DCOPFDualOptimal net load d' → d'.pi i = d.pi i) :
    ∃ δ > 0, Set.Icc (-δ) δ ⊆ nodalEmissionsDomain net load i ∧
      ∀ α ∈ Set.Icc (-δ) δ, DCOPFDualOptimal net (load + α • Pi.single i 1) d := by
  let net₀ : GridNetwork N G L := { net with cost := fun _ ↦ 0, sigma := net.cost }
  have hopt₀_iff : ∀ load' x', DCOPFOptimal net₀ load' x' ↔ DCOPFFeasible net load' x' :=
    fun load' x' ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ by simp [dcopfCost_def, net₀]⟩⟩
  have hnodalCost_eq : ∀ α x', DCOPFOptimal net (load + α • Pi.single i 1) x' →
      nodalEmissions net₀ load i α = dcopfCost net x' := fun α x' hx' ↦ by
    rw [nodalEmissions_def]; exact emissionsValue_eq_of_lexOptimal <|
      (lexDCOPFOptimal_iff _ _ _).mpr
        ⟨(hopt₀_iff _ _).mpr hx'.1, fun x'' hx'' ↦ hx'.2 x'' ((hopt₀_iff _ _).mp hx'')⟩
  have hdom₀ : nodalEmissionsDomain net₀ load i ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset hdom fun α hα ↦ by
      obtain ⟨x', hx'⟩ := mem_nodalEmissionsDomain_iff_exists.mp hα
      exact mem_nodalEmissionsDomain_iff_exists.mpr ⟨x', (hopt₀_iff _ _).mpr hx'.1⟩
  obtain ⟨ε, hε, AL, AR, hAL, hAR⟩ :=
    (nodalEmissions_piecewiseAffine_and_continuousOn net₀ load i).1.isPLOn.exists_eqOn_Icc hdom₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hdom
  let δ : ℝ := min ε (r / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hr); have hδε : δ ≤ ε := min_le_left _ _
  have hIcc_dom : Set.Icc (-δ) δ ⊆ nodalEmissionsDomain net load i := fun α hα ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδr : δ ≤ r / 2 := min_le_right _ _
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hval0 := hnodalCost_eq 0 x (by simpa using hx)
  let sL : ℝ := AL 1 - AL 0; let sR : ℝ := AR 1 - AR 0
  have hcostL : ∀ α ∈ Set.Icc (-δ) 0,
      nodalEmissions net₀ load i α = dcopfCost net x + sL * α := fun α hα ↦ by
    have := (hAL ⟨by linarith, le_rfl⟩).symm.trans hval0
    rw [hAL ⟨by linarith [hα.1], hα.2⟩, continuousAffineMap_real_apply]; dsimp only [sL]; linarith
  have hcostR : ∀ α ∈ Set.Icc 0 δ,
      nodalEmissions net₀ load i α = dcopfCost net x + sR * α := fun α hα ↦ by
    have := (hAR ⟨le_rfl, by linarith⟩).symm.trans hval0
    rw [hAR ⟨hα.1, by linarith [hα.2]⟩, continuousAffineMap_real_apply]; dsimp only [sR]; linarith
  have hsLR : sL ≤ sR := by
    obtain ⟨xL, hxL⟩ := mem_nodalEmissionsDomain_iff_exists.mp (hIcc_dom ⟨le_rfl, by linarith⟩)
    obtain ⟨xR, hxR⟩ := mem_nodalEmissionsDomain_iff_exists.mp (hIcc_dom ⟨by linarith, le_rfl⟩)
    obtain ⟨hmid_f, hmid_c⟩ := dcopfFeasible_convexCombo (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) hxL.1 hxR.1
    rw [show (1 - (1 / 2 : ℝ)) • (load + (-δ) • Pi.single i 1) +
        (1 / 2 : ℝ) • (load + δ • Pi.single i 1) = load by ext j; simp; ring] at hmid_f
    have hle := hx.2 _ hmid_f
    have hcL := (hnodalCost_eq (-δ) xL hxL).symm.trans (hcostL (-δ) ⟨le_rfl, by linarith⟩)
    have hcR := (hnodalCost_eq δ xR hxR).symm.trans (hcostR δ ⟨by linarith, le_rfl⟩)
    nlinarith
  have hsub_m : ∀ m, sL ≤ m → m ≤ sR → ∀ (α : ℝ) (x' : DCOPFPrimal N G L),
      DCOPFFeasible net (load + α • Pi.single i 1) x' →
        dcopfCost net x + m * α ≤ dcopfCost net x' := fun m hmL hmR α x' hx' ↦ by
    by_cases hα0 : α = 0
    · subst hα0; simpa using hx.2 x' (by simpa using hx')
    · have habs : 0 < |α| := abs_pos.mpr hα0
      let t : ℝ := min (δ / |α|) 1
      have ht_pos : 0 < t := lt_min (div_pos hδ habs) zero_lt_one
      have htα_mem : t * α ∈ Set.Icc (-δ) δ := abs_le.mp <| by
        rw [abs_mul, abs_of_pos ht_pos]; exact (le_div_iff₀ habs).mp (min_le_left _ _)
      obtain ⟨xt_f, xt_c⟩ := dcopfFeasible_convexCombo ht_pos.le (min_le_right _ _) hx.1 hx'
      rw [show (1 - t) • load + t • (load + α • Pi.single i 1) =
          load + (t * α) • Pi.single i 1 by ext j; simp; ring] at xt_f
      obtain ⟨xopt, hxopt⟩ := mem_nodalEmissionsDomain_iff_exists.mp (hIcc_dom htα_mem)
      have hcost_le : nodalEmissions net₀ load i (t * α) ≤
          (1 - t) * dcopfCost net x + t * dcopfCost net x' := by
        rw [hnodalCost_eq (t * α) xopt hxopt, ← xt_c]; exact hxopt.2 _ xt_f
      have h1 : dcopfCost net x + m * (t * α) ≤ nodalEmissions net₀ load i (t * α) := by
        rcases le_total (t * α) 0 with hle | hge
        · rw [hcostL (t * α) ⟨htα_mem.1, hle⟩]; nlinarith
        · rw [hcostR (t * α) ⟨hge, htα_mem.2⟩]; nlinarith
      nlinarith
  obtain ⟨dL, hdL, hdL_pi⟩ := exists_dcopfDualOptimal_pi_eq_of_subgrad hx.1 (hsub_m sL le_rfl hsLR)
  obtain ⟨dR, hdR, hdR_pi⟩ := exists_dcopfDualOptimal_pi_eq_of_subgrad hx.1 (hsub_m sR hsLR le_rfl)
  have hsL_eq : sL = d.pi i := hdL_pi.symm.trans (hpi_uniq dL hdL)
  have hsR_eq : sR = d.pi i := hdR_pi.symm.trans (hpi_uniq dR hdR)
  refine ⟨δ, hδ, hIcc_dom, fun α hα ↦ ?_⟩
  obtain ⟨xα, hxα⟩ := mem_nodalEmissionsDomain_iff_exists.mp (hIcc_dom hα)
  have hcostα : dcopfCost net xα = dcopfCost net x + d.pi i * α := by
    rw [← hnodalCost_eq α xα hxα]
    rcases le_total α 0 with hle | hge
    · rw [hcostL α ⟨hα.1, hle⟩, hsL_eq]
    · rw [hcostR α ⟨hge, hα.2⟩, hsR_eq]
  exact dcopfDualOptimal_of_eq_cost hxα.1 hd.1 <| by
    rw [hcostα, dcopf_cost_eq_dualObj_of_optimal hx hd, dcopfDualObj_add_single]

/-- Helper C: any local subgradient `m` of the optimal emissions over `DCOPFOptimal` dispatches
within `[-δ, δ]` around `load` is realized as `extendedLME d p i` for some optimal Combined
Model dual `p`. -/
private lemma exists_combinedDualOptimal_extendedLME_eq_of_local_subgrad {N G L : Type*}
    [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {δ m : ℝ}
    (hδ : 0 < δ) (hopt : CombinedOptimal net load x d)
    (hsub : ∀ α ∈ Set.Icc (-δ) δ, ∀ x' : DCOPFPrimal N G L,
      DCOPFOptimal net (load + α • Pi.single i 1) x' →
        dcopfEmissions net x + m * α ≤ dcopfEmissions net x') :
    ∃ p : CombinedDual N G L, CombinedDualOptimal net load p ∧ extendedLME d p i = m := by
  obtain ⟨hxd_f, _⟩ := (combinedOptimal_iff _ _ _ _).mp hopt
  have hcost0 := hxd_f.dcopfCost_eq_dualObj
  obtain ⟨hx_f, hd_f, _⟩ := (combinedFeasible_iff _ _ _ _).mp hxd_f
  obtain ⟨pZ, pPi, pRP, pRN, pGP, pGN, pO, hg, hl, ha, hlme, h1, h2, h3, h4, hpO, hobj⟩ :=
    exists_dcopfPert_dual (w := net.sigma) (cCol := net.cost) (piVal := d.pi i)
      (c₀ := dcopfCost net x) (δ := δ) (m := m) hδ hx_f le_rfl fun α hα x' hx' hc' ↦ by
        have hdual_le := dcopf_weak_duality hx' hd_f
        have hcost_eq : dcopfCost net x' = dcopfDualObj net (load + α • Pi.single i 1) d := by
          rw [dcopfDualObj_add_single, ← hcost0] at hdual_le ⊢
          exact le_antisymm (by rw [dcopfCost_def]; linarith) hdual_le
        exact hsub α hα x' (dcopfOptimal_of_eq_dualObj hx' hd_f hcost_eq)
  let p : CombinedDual N G L :=
    ⟨pZ, pPi, pRP, pRN, pGP, pGN, pO, fun g ↦ pO * x.gen g, fun l ↦ pO * x.flow l,
      fun j ↦ pO * x.angle j⟩
  obtain ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩ := (dcopfFeasible_iff _ _ _).mp hx_f
  have hp_feas : CombinedDualFeasible net load p := (combinedDualFeasible_iff _ _ _).mpr
    ⟨fun g ↦ by dsimp only [p]; linarith [hg g], fun l ↦ by dsimp only [p]; linarith [hl l], ha,
      fun l ↦ by dsimp only [p]; linear_combination pO * hkvl l,
      fun j ↦ by dsimp only [p]; simp only [← Finset.mul_sum]; linear_combination pO * hfb j,
      h1, h2, h3, h4, hpO, fun g ↦ mul_le_mul_of_nonpos_left (hpmax g) hpO,
      fun g ↦ mul_le_mul_of_nonpos_left (hpmin g) hpO,
      fun l ↦ mul_le_mul_of_nonpos_left (hfmax l) hpO,
      fun l ↦ by have h := mul_le_mul_of_nonpos_left (hfmin l) hpO; dsimp only [p]; linarith⟩
  have hobj_eq : dcopfEmissions net x = combinedDualObj net load p := by
    rw [dcopfEmissions_def, combinedDualObj_def]
    have hpg : ∑ g : G, p.pPG g * net.cost g = pO * dcopfCost net x := by
      rw [dcopfCost_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by dsimp only [p]; ring
    rw [hpg]; dsimp only [p]; linarith
  exact ⟨p, combinedDualOptimal_of_eq_emissions hxd_f hp_feas hobj_eq,
    by rw [extendedLME_apply]; exact hlme⟩

end CombinedSensitivityHelpers

section CombinedSensitivity2

variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- **Combined Model nodal emissions lower difference-quotient bound**: for `α₁ < α₂`, any
primal–dual Combined optimum `(x₁, d₁, p₁)` at `α₁` and primal Combined optimum `(x₂, d₂)` at `α₂`
satisfy `p₁.pPi i + p₁.pO * d₂.pi i ≤ (f_i(α₂) - f_i(α₁)) / (α₂ - α₁)`. -/
theorem combined_nodalEmissions_diff_lower {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {α₁ α₂ : ℝ} {x₁ x₂ : DCOPFPrimal N G L} {d₁ d₂ : DCOPFDual N G L} {p₁ : CombinedDual N G L}
    (hlt : α₁ < α₂)
    (hopt₁ : CombinedOptimal net (load + α₁ • Pi.single i 1) x₁ d₁)
    (hp₁ : CombinedDualOptimal net (load + α₁ • Pi.single i 1) p₁)
    (hopt₂ : CombinedOptimal net (load + α₂ • Pi.single i 1) x₂ d₂) :
    p₁.pPi i + p₁.pO * d₂.pi i ≤
      (nodalEmissions net load i α₂ - nodalEmissions net load i α₁) / (α₂ - α₁) := by
  have hgap₁ := combined_emissions_eq_dualObj_of_optimal hopt₁ hp₁
  have hcross := combined_cross_load_le ((combinedOptimal_iff _ _ _ _).mp hopt₂).1
    ((combinedDualOptimal_iff _ _ _).mp hp₁).1
  rw [sum_extendedLME_load_diff] at hcross
  rw [le_div_iff₀ (sub_pos.mpr hlt), nodalEmissions_def, nodalEmissions_def,
    emissionsValue_eq_of_combinedOptimal hopt₁, emissionsValue_eq_of_combinedOptimal hopt₂, hgap₁]
  exact hcross

/-- **Combined Model nodal emissions upper difference-quotient bound**: for `α₁ < α₂`, any
primal Combined optimum `(x₁, d₁)` at `α₁` and primal–dual Combined optimum `(x₂, d₂, p₂)` at `α₂`
satisfy `(f_i(α₂) - f_i(α₁)) / (α₂ - α₁) ≤ p₂.pPi i + p₂.pO * d₁.pi i`. -/
theorem combined_nodalEmissions_diff_upper {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {α₁ α₂ : ℝ} {x₁ x₂ : DCOPFPrimal N G L} {d₁ d₂ : DCOPFDual N G L} {p₂ : CombinedDual N G L}
    (hlt : α₁ < α₂)
    (hopt₁ : CombinedOptimal net (load + α₁ • Pi.single i 1) x₁ d₁)
    (hopt₂ : CombinedOptimal net (load + α₂ • Pi.single i 1) x₂ d₂)
    (hp₂ : CombinedDualOptimal net (load + α₂ • Pi.single i 1) p₂) :
    (nodalEmissions net load i α₂ - nodalEmissions net load i α₁) / (α₂ - α₁) ≤
      p₂.pPi i + p₂.pO * d₁.pi i := by
  have hgap₂ := combined_emissions_eq_dualObj_of_optimal hopt₂ hp₂
  have hcross := combined_cross_load_le ((combinedOptimal_iff _ _ _ _).mp hopt₁).1
    ((combinedDualOptimal_iff _ _ _).mp hp₂).1
  rw [sum_extendedLME_load_diff] at hcross
  rw [div_le_iff₀ (sub_pos.mpr hlt), nodalEmissions_def, nodalEmissions_def,
    emissionsValue_eq_of_combinedOptimal hopt₁, emissionsValue_eq_of_combinedOptimal hopt₂, hgap₂]
  linarith

/-- **Intrinsic local subdifferential characterization of `nodalEmissions`**: at an interior
demand point `0 ∈ interior (nodalEmissionsDomain net load i)` where `(x, d)` is Combined optimal
and the nodal LMP `d.pi i` is unique among optimal DC-OPF duals, `nodalEmissions net load i` is
piecewise affine on `[-δ, δ]` with left/right slopes `rL ≤ rR`, every optimal Combined Model dual
`p'` satisfies `rL ≤ extendedLME d p' i ≤ rR`, and both boundary slopes `rL` and `rR` are attained
by optimal Combined Model duals. -/
theorem nodalEmissions_subdifferential_bounds {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hdom : nodalEmissionsDomain net load i ∈ 𝓝 (0 : ℝ))
    (hopt : CombinedOptimal net load x d)
    (hpi_uniq : ∀ d', DCOPFDualOptimal net load d' → d'.pi i = d.pi i) :
    ∃ (δ : ℝ) (rL rR : ℝ), 0 < δ ∧
      (∀ α ∈ Set.Icc (-δ) 0, nodalEmissions net load i α = dcopfEmissions net x + rL * α) ∧
      (∀ α ∈ Set.Icc 0 δ, nodalEmissions net load i α = dcopfEmissions net x + rR * α) ∧
      (∀ p', CombinedDualOptimal net load p' →
        rL ≤ extendedLME d p' i ∧ extendedLME d p' i ≤ rR) ∧
      (∃ pL, CombinedDualOptimal net load pL ∧ extendedLME d pL i = rL) ∧
      (∃ pR, CombinedDualOptimal net load pR ∧ extendedLME d pR i = rR) := by
  obtain ⟨hxd_f, _⟩ := (combinedOptimal_iff _ _ _ _).mp hopt
  obtain ⟨_, hd_f, _⟩ := (combinedFeasible_iff _ _ _ _).mp hxd_f
  obtain ⟨δ₁, hδ₁, hsub₁, hd_loc₁⟩ :=
    exists_dcopfDualOptimal_on_Icc_of_unique_pi hdom hxd_f.dcopfOptimal hxd_f.dcopfDualOptimal
      hpi_uniq
  obtain ⟨ε, hε, BL, BR, hBL, hBR⟩ :=
    (nodalEmissions_piecewiseAffine_and_continuousOn net load i).1.isPLOn.exists_eqOn_Icc hdom
  let δ : ℝ := min δ₁ ε
  have hδ : 0 < δ := lt_min hδ₁ hε
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _; have hδε : δ ≤ ε := min_le_right _ _
  have hval0 : nodalEmissions net load i 0 = dcopfEmissions net x := by
    rw [nodalEmissions_def, zero_smul, add_zero]; exact emissionsValue_eq_of_combinedOptimal hopt
  let rL : ℝ := BL 1 - BL 0; let rR : ℝ := BR 1 - BR 0
  have haffL : ∀ α ∈ Set.Icc (-δ) 0,
      nodalEmissions net load i α = dcopfEmissions net x + rL * α := fun α hα ↦ by
    have := (hBL ⟨by linarith, le_rfl⟩).symm.trans hval0
    rw [hBL ⟨by linarith [hα.1], hα.2⟩, continuousAffineMap_real_apply]; dsimp only [rL]; linarith
  have haffR : ∀ α ∈ Set.Icc 0 δ,
      nodalEmissions net load i α = dcopfEmissions net x + rR * α := fun α hα ↦ by
    have := (hBR ⟨le_rfl, by linarith⟩).symm.trans hval0
    rw [hBR ⟨hα.1, by linarith [hα.2]⟩, continuousAffineMap_real_apply]; dsimp only [rR]; linarith
  have hbounds : ∀ p', CombinedDualOptimal net load p' →
      rL ≤ extendedLME d p' i ∧ extendedLME d p' i ≤ rR := fun p' hp' ↦ by
    have hgap' := combined_emissions_eq_dualObj_of_optimal hopt hp'
    obtain ⟨hp'_f, _⟩ := (combinedDualOptimal_iff _ _ _).mp hp'
    have hsub_p' : ∀ α ∈ Set.Icc (-δ) δ,
        dcopfEmissions net x + extendedLME d p' i * α ≤ nodalEmissions net load i α := fun α hα ↦ by
      have hα₁ : α ∈ Set.Icc (-δ₁) δ₁ := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      obtain ⟨x₀, hx₀⟩ := mem_nodalEmissionsDomain_iff_exists.mp (hsub₁ hα₁)
      rw [nodalEmissions_def, emissionsValue_def]
      refine le_csInf ⟨dcopfEmissions net x₀, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x', hx', rfl⟩
      have hxd' : CombinedFeasible net (load + α • Pi.single i 1) x' d :=
        (combinedFeasible_iff _ _ _ _).mpr
          ⟨hx'.1, hd_f, sub_nonpos.mpr (dcopf_cost_eq_dualObj_of_optimal hx' (hd_loc₁ α hα₁)).le⟩
      have hcross := combined_cross_load_le hxd' (by simpa using hp'_f :
        CombinedDualFeasible net (load + (0 : ℝ) • Pi.single i 1) p')
      rw [sum_extendedLME_load_diff, sub_zero, zero_smul, add_zero, ← extendedLME_apply,
        ← hgap'] at hcross; linarith
    have hRle := hsub_p' δ ⟨by linarith, le_rfl⟩; rw [haffR δ ⟨hδ.le, le_rfl⟩] at hRle
    have hLle := hsub_p' (-δ) ⟨le_rfl, by linarith⟩
    rw [haffL (-δ) ⟨le_rfl, neg_nonpos.mpr hδ.le⟩] at hLle; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨p₀, hp₀, _⟩ := combined_strong_duality_of_primalOptimal hopt
  have hrLR : rL ≤ rR := (hbounds p₀ hp₀).1.trans (hbounds p₀ hp₀).2
  have hsub_m : ∀ m, rL ≤ m → m ≤ rR → ∀ α ∈ Set.Icc (-δ) δ, ∀ x' : DCOPFPrimal N G L,
      DCOPFOptimal net (load + α • Pi.single i 1) x' →
        dcopfEmissions net x + m * α ≤ dcopfEmissions net x' := fun m hmL hmR α hα x' hx' ↦ by
    have hle := nodalEmissions_le_of_dcopfOptimal hx'
    rcases le_total α 0 with hle0 | hge0
    · rw [haffL α ⟨hα.1, hle0⟩] at hle; nlinarith
    · rw [haffR α ⟨hge0, hα.2⟩] at hle; nlinarith
  exact ⟨δ, rL, rR, hδ, haffL, haffR, hbounds,
    exists_combinedDualOptimal_extendedLME_eq_of_local_subgrad hδ hopt (hsub_m rL le_rfl hrLR),
    exists_combinedDualOptimal_extendedLME_eq_of_local_subgrad hδ hopt (hsub_m rR hrLR le_rfl)⟩

/-- **Intrinsic differentiability equivalence (`Corollary 1`, `Theorem 2`)**: at an interior demand
point where `(x, d, p)` is Combined primal–dual optimal and the nodal LMP `d.pi i` is unique
among optimal DC-OPF duals, `nodalEmissions net load i` has derivative `extendedLME d p i` at `0`
if and only if every optimal Combined Model dual `p'` yields the same `extendedLME d p' i`. -/
theorem hasDerivAt_nodalEmissions_iff_unique_extendedLME {net : GridNetwork N G L}
    {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hdom : nodalEmissionsDomain net load i ∈ 𝓝 (0 : ℝ))
    (hopt : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hpi_uniq : ∀ d', DCOPFDualOptimal net load d' → d'.pi i = d.pi i) :
    HasDerivAt (nodalEmissions net load i) (extendedLME d p i) 0 ↔
      ∀ p', CombinedDualOptimal net load p' → extendedLME d p' i = extendedLME d p i := by
  obtain ⟨δ, rL, rR, hδ, hL, hR, hbounds, ⟨pL, hpL, hrL⟩, ⟨pR, hpR, hrR⟩⟩ :=
    nodalEmissions_subdifferential_bounds hdom hopt hpi_uniq
  constructor
  · intro hderiv p' hp'
    obtain ⟨hvL, hvR⟩ := hasDerivAt_zero_eq_of_eqOn_Icc hδ hL hR hderiv
    obtain ⟨hge, hle⟩ := hbounds p' hp'
    obtain ⟨hge0, hle0⟩ := hbounds p hp
    linarith
  · intro huniq
    have hrL_eq : rL = extendedLME d p i := hrL.symm.trans (huniq pL hpL)
    have hrR_eq : rR = extendedLME d p i := hrR.symm.trans (huniq pR hpR)
    refine (hasDerivAt_const_add_mul (dcopfEmissions net x)
      (extendedLME d p i)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun α hα ↦ ?_
    rcases le_total α 0 with hle0 | hge0
    · rw [hL α ⟨hα.1, hle0⟩, hrL_eq]
    · rw [hR α ⟨hge0, hα.2⟩, hrR_eq]

/-- **Differentiability and exact LME derivative (`Corollary 1`, `Theorem 2`)**: at an interior
demand point where `(x, d, p)` is Combined primal–dual optimal, the nodal LMP `d.pi i` is unique
among optimal DC-OPF duals, and `extendedLME d p' i` is unique among optimal Combined Model duals,
`nodalEmissions net load i` is differentiable at `0` with derivative `extendedLME d p i`. -/
theorem hasDerivAt_nodalEmissions_eq_extendedLME {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hdom : nodalEmissionsDomain net load i ∈ 𝓝 (0 : ℝ))
    (hopt : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hpi_uniq : ∀ d', DCOPFDualOptimal net load d' → d'.pi i = d.pi i)
    (hlme_uniq : ∀ p', CombinedDualOptimal net load p' →
      extendedLME d p' i = extendedLME d p i) :
    HasDerivAt (nodalEmissions net load i) (extendedLME d p i) 0 :=
  (hasDerivAt_nodalEmissions_iff_unique_extendedLME hdom hopt hp hpi_uniq).mpr hlme_uniq

/-- **Classical LME equals Extended LME under differentiability (`Theorem 2`)**: at an interior
demand point where `(x, d, p)` is Combined primal–dual optimal and the nodal LMP `d.pi i` is
unique among optimal DC-OPF duals, if `nodalEmissions net load i` has derivative `v` at `0`, then
`v = extendedLME d p i` and `classicalLME net load i = extendedLME d p i`. -/
theorem classicalLME_eq_extendedLME_of_hasDerivAt {net : GridNetwork N G L} {load : N → ℝ} {i : N}
    {v : ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hdom : nodalEmissionsDomain net load i ∈ 𝓝 (0 : ℝ))
    (hopt : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hpi_uniq : ∀ d', DCOPFDualOptimal net load d' → d'.pi i = d.pi i)
    (hderiv : HasDerivAt (nodalEmissions net load i) v 0) :
    v = extendedLME d p i ∧ classicalLME net load i = extendedLME d p i := by
  obtain ⟨δ, rL, rR, hδ, hL, hR, hbounds, _, _⟩ :=
    nodalEmissions_subdifferential_bounds hdom hopt hpi_uniq
  obtain ⟨hvL, hvR⟩ := hasDerivAt_zero_eq_of_eqOn_Icc hδ hL hR hderiv
  obtain ⟨hleL, hleR⟩ := hbounds p hp
  have hv : v = extendedLME d p i := by linarith
  exact ⟨hv, by rw [classicalLME_def, hderiv.deriv, hv]⟩

end CombinedSensitivity2

/-! ### PTDF Matrix and Ruiz et al. (2010) Equivalence -/

section PTDFAndRuiz

variable {N G L : Type*}

/-- Power Transfer Distribution Factor (PTDF) matrix property for a DC transmission network: for
every balanced nodal injection vector `δ` (`∑ i, δ i = 0`), the flow vector `f := Psi *ᵥ δ`
admits voltage angles `θ` satisfying KVL and nodal flow balance. -/
def IsPTDFMatrix [Fintype N] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (Psi : Matrix L N ℝ) : Prop :=
  ∀ δ : N → ℝ, ∑ i : N, δ i = 0 →
    ∃ θ : N → ℝ,
      (∀ l : L, net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) - (Psi *ᵥ δ) l = 0) ∧
      (∀ i : N, (∑ l : L with net.lineFrom l = i, (Psi *ᵥ δ) l) -
        (∑ l : L with net.lineTo l = i, (Psi *ᵥ δ) l) = δ i)

lemma isPTDFMatrix_def [Fintype N] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (Psi : Matrix L N ℝ) :
    IsPTDFMatrix net Psi =
      (∀ δ : N → ℝ, ∑ i : N, δ i = 0 →
        ∃ θ : N → ℝ,
          (∀ l : L, net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) -
            (Psi *ᵥ δ) l = 0) ∧
          (∀ i : N, (∑ l : L with net.lineFrom l = i, (Psi *ᵥ δ) l) -
            (∑ l : L with net.lineTo l = i, (Psi *ᵥ δ) l) = δ i)) := by rfl

@[grind =]
lemma isPTDFMatrix_iff [Fintype N] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (Psi : Matrix L N ℝ) :
    IsPTDFMatrix net Psi ↔
      ∀ δ : N → ℝ, ∑ i : N, δ i = 0 →
        ∃ θ : N → ℝ,
          (∀ l : L, net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) -
            (Psi *ᵥ δ) l = 0) ∧
          (∀ i : N, (∑ l : L with net.lineFrom l = i, (Psi *ᵥ δ) l) -
            (∑ l : L with net.lineTo l = i, (Psi *ᵥ δ) l) = δ i) := by rfl

/-- **Uniqueness of KVL DC power flows**: when every transmission line has strictly positive
susceptance `0 < net.admittance l`, any KVL-consistent flow `f` realizing nodal net outflow `δ`
equals the PTDF flow `Psi *ᵥ δ`. -/
theorem kvl_flow_eq_ptdf_mulVec [Fintype N] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {Psi : Matrix L N ℝ} {f : L → ℝ} {θ δ : N → ℝ}
    (hPsi : IsPTDFMatrix net Psi) (hadm : ∀ l : L, 0 < net.admittance l)
    (hkvl : ∀ l : L, net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) - f l = 0)
    (hfb : ∀ i : N, (∑ l : L with net.lineFrom l = i, f l) -
      (∑ l : L with net.lineTo l = i, f l) = δ i) :
    f = Psi *ᵥ δ := by
  have hδ_sum : ∑ i : N, δ i = 0 := by
    have h := sum_bus_line_diff net.lineFrom net.lineTo (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero] at h
    exact (Finset.sum_congr rfl fun i _ ↦ (hfb i).symm).trans h
  obtain ⟨θ', hkvl', hfb'⟩ := (isPTDFMatrix_iff net Psi).mp hPsi δ hδ_sum
  let df : L → ℝ := fun l ↦ f l - (Psi *ᵥ δ) l
  let dθ : N → ℝ := fun i ↦ θ i - θ' i
  have hdf_kvl : ∀ l, df l = net.admittance l * (dθ (net.lineFrom l) - dθ (net.lineTo l)) :=
    fun l ↦ by dsimp only [df, dθ]; linarith [hkvl l, hkvl' l]
  have hdf_fb : ∀ i, (∑ l : L with net.lineFrom l = i, df l) -
      (∑ l : L with net.lineTo l = i, df l) = 0 := fun i ↦ by
    dsimp only [df]; simp only [Finset.sum_sub_distrib]; linarith [hfb i, hfb' i]
  have hsum_sq : ∑ l : L, net.admittance l * (dθ (net.lineFrom l) - dθ (net.lineTo l)) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl (g := fun l ↦ (dθ (net.lineFrom l) - dθ (net.lineTo l)) * df l)
        fun l _ ↦ by rw [hdf_kvl l]; ring, ← sum_bus_line_diff]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hdf_fb i, mul_zero]
  ext l
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
    mul_nonneg (hadm l').le (sq_nonneg _)).mp hsum_sq l (Finset.mem_univ l)
  have hdiff0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (hadm l).ne')
  have hdf0 : df l = 0 := by rw [hdf_kvl l, hdiff0, mul_zero]
  exact sub_eq_zero.mp hdf0

/-- Marginal-generator / tight-line response matrix `[\mathbf{1}^\top; \tilde{\Psi}]` of
Ruiz et al. (2010), with top row identically `1` and bottom rows `(Psi l (net.genBus g))` for
`l ∈ K` and `g ∈ M`. -/
def ruizMatrix (net : GridNetwork N G L) (Psi : Matrix L N ℝ) (M : Finset G) (K : Finset L) :
    Matrix (Unit ⊕ K) M ℝ :=
  Matrix.of fun r g ↦ match r with | .inl () => 1 | .inr l => Psi l.1 (net.genBus g.1)

lemma ruizMatrix_def (net : GridNetwork N G L) (Psi : Matrix L N ℝ) (M : Finset G) (K : Finset L) :
    ruizMatrix net Psi M K = Matrix.of fun r g ↦
      match r with | .inl () => 1 | .inr l => Psi l.1 (net.genBus g.1) := by rfl

@[simp, grind =]
lemma ruizMatrix_inl (net : GridNetwork N G L) (Psi : Matrix L N ℝ) (M : Finset G) (K : Finset L)
    (g : M) : ruizMatrix net Psi M K (Sum.inl ()) g = 1 := by rfl

@[simp, grind =]
lemma ruizMatrix_inr (net : GridNetwork N G L) (Psi : Matrix L N ℝ) (M : Finset G) (K : Finset L)
    (l : K) (g : M) : ruizMatrix net Psi M K (Sum.inr l) g = Psi l.1 (net.genBus g.1) := by rfl

/-- Right-hand side vector `[1; \tilde{\psi}_i]` of the Ruiz et al. (2010) marginal-generator
response system for a unit demand increase at node `i`. -/
def ruizRhs (Psi : Matrix L N ℝ) (K : Finset L) (i : N) : (Unit ⊕ K) → ℝ
  | .inl () => 1
  | .inr l => Psi l.1 i

lemma ruizRhs_def (Psi : Matrix L N ℝ) (K : Finset L) (i : N) :
    ruizRhs Psi K i = fun r ↦ match r with | .inl () => 1 | .inr l => Psi l.1 i := by rfl

@[simp, grind =]
lemma ruizRhs_inl (Psi : Matrix L N ℝ) (K : Finset L) (i : N) :
    ruizRhs Psi K i (Sum.inl ()) = 1 := by rfl

@[simp, grind =]
lemma ruizRhs_inr (Psi : Matrix L N ℝ) (K : Finset L) (i : N) (l : K) :
    ruizRhs Psi K i (Sum.inr l) = Psi l.1 i := by rfl

section RuizFormulas

variable [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

private lemma sum_mul_extendByZero [DecidableEq G] (M : Finset G) (f : G → ℝ) (v : M → ℝ) :
    ∑ g : G, f g * (if hg : g ∈ M then v ⟨g, hg⟩ else 0) = ∑ g : M, f g.1 * v g := by
  rw [← Finset.sum_subset (Finset.subset_univ M) fun g _ hg ↦ by simp [hg], ← Finset.sum_coe_sort M]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [g.2]

private lemma sum_mul_ite_eq (f : N → ℝ) (i : N) :
    ∑ j : N, f j * (if j = i then (1 : ℝ) else 0) = f i := by
  rw [Finset.sum_congr rfl (g := fun j ↦ if j = i then f j else 0) fun j _ ↦ by split_ifs <;> ring]
  simp

private lemma exists_ruiz_flow_perturbation {net : GridNetwork N G L} {Psi : Matrix L N ℝ}
    {M : Finset G} {K : Finset L} {i : N} {v : M → ℝ}
    (hPsi : IsPTDFMatrix net Psi)
    (hv : ruizMatrix net Psi M K *ᵥ v = ruizRhs Psi K i) :
    ∃ (ΔP : G → ℝ) (Δf : L → ℝ) (Δθ : N → ℝ),
      (∀ g : M, ΔP g.1 = v g) ∧ (∀ g : G, g ∉ M → ΔP g = 0) ∧ (∀ l : L, l ∈ K → Δf l = 0) ∧
      (∀ l : L, net.admittance l * (Δθ (net.lineFrom l) - Δθ (net.lineTo l)) - Δf l = 0) ∧
      (∀ j : N, (∑ g : G with net.genBus g = j, ΔP g) -
        (∑ l : L with net.lineFrom l = j, Δf l) +
        (∑ l : L with net.lineTo l = j, Δf l) - (if j = i then 1 else 0) = 0) := by
  classical
  let ΔP : G → ℝ := fun g ↦ if hg : g ∈ M then v ⟨g, hg⟩ else 0
  let δ : N → ℝ := fun j ↦ (∑ g : G with net.genBus g = j, ΔP g) - (if j = i then 1 else 0)
  have hsum_v : ∑ g : M, v g = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hv (.inl ())
  have hδ_sum : ∑ j : N, δ j = 0 := by
    dsimp only [δ]; rw [Finset.sum_sub_distrib]
    have h1 := sum_bus_gen_eq net.genBus (fun _ ↦ (1 : ℝ)) ΔP
    have h2 := sum_mul_extendByZero M (fun _ ↦ (1 : ℝ)) v
    simp only [one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2 ⊢
    linarith
  obtain ⟨Δθ, hkvl, hfb⟩ := (isPTDFMatrix_iff net Psi).mp hPsi δ hδ_sum
  refine ⟨ΔP, Psi *ᵥ δ, Δθ, fun g ↦ by simp [ΔP, g.2], fun g hg ↦ by simp [ΔP, hg],
    fun l hl ↦ ?_, hkvl, fun j ↦ by linarith [hfb j]⟩
  have hrow := congrFun hv (Sum.inr ⟨l, hl⟩)
  simp only [Matrix.mulVec, dotProduct, ruizMatrix_inr, ruizRhs_inr] at hrow
  simp only [Matrix.mulVec, dotProduct, δ, mul_sub, Finset.sum_sub_distrib]
  rw [sum_bus_gen_eq net.genBus (fun j ↦ Psi l j) ΔP,
    show (∑ g : G, Psi l (net.genBus g) * ΔP g) = _ from sum_mul_extendByZero M _ v,
    sum_mul_ite_eq (fun j ↦ Psi l j) i]
  linarith

end RuizFormulas

section RuizDualPrice

variable [Fintype N] [Finite G] [Fintype L] [DecidableEq N]

private lemma ruiz_dual_price_sum_eq {net : GridNetwork N G L} {Psi : Matrix L N ℝ}
    {M : Finset G} {K : Finset L} {i : N} {v : M → ℝ}
    {w : N → ℝ} {z rP rN : L → ℝ}
    (hPsi : IsPTDFMatrix net Psi)
    (hv : ruizMatrix net Psi M K *ᵥ v = ruizRhs Psi K i)
    (hline_stat : ∀ l : L, w (net.lineFrom l) - w (net.lineTo l) = z l + rP l + rN l)
    (hang_stat : ∀ j : N, (∑ l : L with net.lineFrom l = j, net.admittance l * z l) -
      (∑ l : L with net.lineTo l = j, net.admittance l * z l) = 0)
    (hr_off : ∀ l : L, l ∉ K → rP l = 0 ∧ rN l = 0) :
    w i = ∑ g : M, w (net.genBus g.1) * v g := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨ΔP, Δf, Δθ, hΔPM, hΔP0, hΔfK, hΔkvl, hΔfb⟩ := exists_ruiz_flow_perturbation hPsi hv
  have hzf := sum_kvl_dual_zero net hΔkvl hang_stat
  have hrP : ∀ l : L, rP l * Δf l = 0 := fun l ↦ by
    by_cases hl : l ∈ K <;> [rw [hΔfK l hl, mul_zero]; rw [(hr_off l hl).1, zero_mul]]
  have hrN : ∀ l : L, rN l * Δf l = 0 := fun l ↦ by
    by_cases hl : l ∈ K <;> [rw [hΔfK l hl, mul_zero]; rw [(hr_off l hl).2, zero_mul]]
  have hw_sum : ∑ g : M, w (net.genBus g.1) * v g = ∑ g : G, w (net.genBus g) * ΔP g := by
    rw [← Finset.sum_subset (Finset.subset_univ M) fun g _ hg ↦ by rw [hΔP0 g hg, mul_zero],
      ← Finset.sum_coe_sort M]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hΔPM g]
  have hbus : ∑ g : G, w (net.genBus g) * ΔP g =
      w i + ∑ l : L, (w (net.lineFrom l) - w (net.lineTo l)) * Δf l := by
    rw [← sum_bus_gen_eq net.genBus w ΔP, ← sum_bus_line_diff, ← sum_mul_ite_eq w i,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by linear_combination w j * hΔfb j
  have hline : ∑ l : L, (w (net.lineFrom l) - w (net.lineTo l)) * Δf l = 0 := by
    rw [Finset.sum_congr rfl (g := fun l ↦ z l * Δf l + rP l * Δf l + rN l * Δf l) fun l _ ↦ by
      rw [hline_stat l]; ring, Finset.sum_add_distrib, Finset.sum_add_distrib, hzf,
      Finset.sum_eq_zero fun l _ ↦ hrP l, Finset.sum_eq_zero fun l _ ↦ hrN l]
    ring
  linarith

end RuizDualPrice

private lemma ruizMatrix_mulVec_inv_rhs [DecidableEq L] {net : GridNetwork N G L}
    {Psi : Matrix L N ℝ} {M : Finset G} {K : Finset L} (e : M ≃ Unit ⊕ K) (i : N)
    (hR : IsUnit ((ruizMatrix net Psi M K).submatrix id e.symm).det) :
    ruizMatrix net Psi M K *ᵥ
        (fun g ↦ (((ruizMatrix net Psi M K).submatrix id e.symm)⁻¹ *ᵥ ruizRhs Psi K i) (e g)) =
      ruizRhs Psi K i := by
  let R : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ := (ruizMatrix net Psi M K).submatrix id e.symm
  ext r
  have hsum : (ruizMatrix net Psi M K *ᵥ fun g ↦ (R⁻¹ *ᵥ ruizRhs Psi K i) (e g)) r =
      (R *ᵥ (R⁻¹ *ᵥ ruizRhs Psi K i)) r := by
    simp only [Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv e _ _ fun g ↦ by simp [R]
  change (ruizMatrix net Psi M K *ᵥ fun g ↦ (R⁻¹ *ᵥ ruizRhs Psi K i) (e g)) r = ruizRhs Psi K i r
  rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec]

section RuizFormulas2

variable [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- **DC-OPF LMP Ruiz et al. (2010) PTDF formula**: at any optimal DC-OPF primal–dual pair `(x, d)`
with marginal generators `M` and tight-line superset `K`, any solution `v : M → ℝ` to the Ruiz
PTDF system satisfies `d.pi i = ∑ g : M, net.cost g.1 * v g`. -/
theorem dcopf_lmp_eq_ruiz_ptdf_formula {net : GridNetwork N G L} {load : N → ℝ}
    {Psi : Matrix L N ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    {M : Finset G} {K : Finset L} {i : N} {v : M → ℝ}
    (hPsi : IsPTDFMatrix net Psi)
    (hx : DCOPFOptimal net load x) (hd : DCOPFDualOptimal net load d)
    (hM : ∀ g ∈ M, net.pMin g < x.gen g ∧ x.gen g < net.pMax g)
    (hK : ∀ l ∉ K, |x.flow l| < net.fMax l)
    (hv : ruizMatrix net Psi M K *ᵥ v = ruizRhs Psi K i) :
    d.pi i = ∑ g : M, net.cost g.1 * v g := by
  obtain ⟨hcs_rp, hcs_rn, hcs_gp, hcs_gn⟩ :=
    (dcopf_complementary_slackness_iff hx.1 hd.1).mp (dcopf_cost_eq_dualObj_of_optimal hx hd)
  obtain ⟨hdg, hdl, hda, _, _, _, _⟩ := (dcopfDualFeasible_iff _ _).mp hd.1
  rw [ruiz_dual_price_sum_eq (w := d.pi) (z := fun l ↦ -d.z l) (rP := d.rhoPos) (rN := d.rhoNeg)
    hPsi hv (fun l ↦ by linarith [hdl l])
    (fun j ↦ by simp only [mul_neg, Finset.sum_neg_distrib]; linarith [hda j])
    (fun l hl ↦
      ⟨(mul_eq_zero.mp (hcs_rp l)).resolve_right (sub_pos.mpr (abs_lt.mp (hK l hl)).2).ne',
       (mul_eq_zero.mp (hcs_rn l)).resolve_right (by linarith [(abs_lt.mp (hK l hl)).1])⟩)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hgp0 := (mul_eq_zero.mp (hcs_gp g.1)).resolve_right (sub_pos.mpr (hM g.1 g.2).2).ne'
  have hgn0 := (mul_eq_zero.mp (hcs_gn g.1)).resolve_right (sub_pos.mpr (hM g.1 g.2).1).ne'
  rw [show d.pi (net.genBus g.1) = net.cost g.1 by linarith [hdg g.1]]

/-- **Section 2.3 Ruiz et al. (2010) PTDF equivalence (`Corollary 2`)**: at any optimal Combined
Model primal–dual triple `(x, d, p)` with marginal generators `M` and tight-line superset `K`,
any solution `v : M → ℝ` to `ruizMatrix net Psi M K *ᵥ v = ruizRhs Psi K i` satisfies
`extendedLME d p i = ∑ g : M, net.sigma g.1 * v g`. -/
theorem extendedLME_eq_ruiz_ptdf_formula {net : GridNetwork N G L} {load : N → ℝ}
    {Psi : Matrix L N ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    {M : Finset G} {K : Finset L} {i : N} {v : M → ℝ}
    (hPsi : IsPTDFMatrix net Psi)
    (hxd : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hM : ∀ g ∈ M, net.pMin g < x.gen g ∧ x.gen g < net.pMax g)
    (hK : ∀ l ∉ K, |x.flow l| < net.fMax l)
    (hv : ruizMatrix net Psi M K *ᵥ v = ruizRhs Psi K i) :
    extendedLME d p i = ∑ g : M, net.sigma g.1 * v g := by
  obtain ⟨hxd_f, _⟩ := (combinedOptimal_iff _ _ _ _).mp hxd
  obtain ⟨hpf', _⟩ := (combinedDualOptimal_iff _ _ _).mp hp
  obtain ⟨hcs_rp, hcs_rn, hcs_gp, hcs_gn, _, _, _, _⟩ :=
    (combined_complementary_slackness_iff hxd_f hpf').mp
      (combined_emissions_eq_dualObj_of_optimal hxd hp)
  have hlmp :=
    dcopf_lmp_eq_ruiz_ptdf_formula hPsi hxd_f.dcopfOptimal hxd_f.dcopfDualOptimal hM hK hv
  obtain ⟨hpg, hpf, hpv, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    (combinedDualFeasible_iff _ _ _).mp hpf'
  rw [extendedLME_apply, ruiz_dual_price_sum_eq (w := p.pPi) (z := p.pZ) (rP := p.pRhoPos)
    (rN := p.pRhoNeg) hPsi hv (fun l ↦ by linarith [hpf l]) hpv
    (fun l hl ↦
      ⟨(mul_eq_zero.mp (hcs_rp l)).resolve_right (sub_pos.mpr (abs_lt.mp (hK l hl)).2).ne',
       (mul_eq_zero.mp (hcs_rn l)).resolve_right (by linarith [(abs_lt.mp (hK l hl)).1])⟩),
    hlmp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hgp0 := (mul_eq_zero.mp (hcs_gp g.1)).resolve_right (sub_pos.mpr (hM g.1 g.2).2).ne'
  have hgn0 := (mul_eq_zero.mp (hcs_gn g.1)).resolve_right (sub_pos.mpr (hM g.1 g.2).1).ne'
  rw [show net.sigma g.1 = p.pPi (net.genBus g.1) + p.pO * net.cost g.1 by linarith [hpg g.1]]; ring

/-- **Matrix-inverse Ruiz et al. (2010) PTDF Corollary (`Corollary 2`)**: when the reindexed Ruiz
matrix `R := (ruizMatrix net Psi M K).submatrix id e.symm` is invertible (`e : M ≃ Unit ⊕ K`),
`extendedLME d p i = (fun r ↦ net.sigma (e.symm r).1) ⬝ᵥ (R⁻¹ *ᵥ ruizRhs Psi K i)`. -/
theorem extendedLME_eq_ruiz_ptdf_inv [DecidableEq L] {net : GridNetwork N G L} {load : N → ℝ}
    {Psi : Matrix L N ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    {M : Finset G} {K : Finset L} (e : M ≃ Unit ⊕ K) (i : N)
    (hPsi : IsPTDFMatrix net Psi)
    (hxd : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hM : ∀ g ∈ M, net.pMin g < x.gen g ∧ x.gen g < net.pMax g)
    (hK : ∀ l ∉ K, |x.flow l| < net.fMax l)
    (hR : IsUnit ((ruizMatrix net Psi M K).submatrix id e.symm).det) :
    extendedLME d p i =
      (fun r ↦ net.sigma (e.symm r).1) ⬝ᵥ
        (((ruizMatrix net Psi M K).submatrix id e.symm)⁻¹ *ᵥ ruizRhs Psi K i) := by
  rw [extendedLME_eq_ruiz_ptdf_formula hPsi hxd hp hM hK (ruizMatrix_mulVec_inv_rhs e i hR)]
  exact Fintype.sum_equiv e _ _ fun g ↦ by simp

private lemma dcopfOptimal_gen_eq_of_nondegenerate_ptdf [DecidableEq L]
    {net : GridNetwork N G L} {load : N → ℝ} {Psi : Matrix L N ℝ}
    {x₀ x' : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    {M : Finset G} {K : Finset L} (e : M ≃ Unit ⊕ K)
    (hPsi : IsPTDFMatrix net Psi) (hadm : ∀ l : L, 0 < net.admittance l)
    (hx₀ : DCOPFFeasible net load x₀) (hd : DCOPFDualFeasible net d)
    (hcost₀ : dcopfCost net x₀ = dcopfDualObj net load d)
    (hx' : DCOPFOptimal net load x')
    (hM_dual : ∀ g ∉ M, d.gammaPos g < 0 ∨ 0 < d.gammaNeg g)
    (hK_dual : ∀ l ∈ K, d.rhoPos l < 0 ∨ 0 < d.rhoNeg l)
    (hR : IsUnit ((ruizMatrix net Psi M K).submatrix id e.symm).det) :
    ∀ g : G, x'.gen g = x₀.gen g := by
  classical
  have hopt₀ := (dcopfOptimal_iff _ _ _).mp (dcopfOptimal_of_eq_dualObj hx₀ hd hcost₀)
  rw [dcopfOptimal_iff] at hx'
  have hx'_cost : dcopfCost net x' = dcopfDualObj net load d :=
    (le_antisymm (hx'.2 x₀ hx₀) (hopt₀.2 x' hx'.1)).trans hcost₀
  obtain ⟨hcs_rp, hcs_rn, hcs_gp, hcs_gn⟩ := (dcopf_complementary_slackness_iff hx₀ hd).mp hcost₀
  obtain ⟨hcs'_rp, hcs'_rn, hcs'_gp, hcs'_gn⟩ :=
    (dcopf_complementary_slackness_iff hx'.1 hd).mp hx'_cost
  have hgen_off : ∀ g ∉ M, x'.gen g = x₀.gen g := fun g hg ↦ by
    rcases hM_dual g hg with hgp | hgn
    · linarith [(mul_eq_zero.mp (hcs'_gp g)).resolve_left hgp.ne,
        (mul_eq_zero.mp (hcs_gp g)).resolve_left hgp.ne]
    · linarith [(mul_eq_zero.mp (hcs'_gn g)).resolve_left hgn.ne',
        (mul_eq_zero.mp (hcs_gn g)).resolve_left hgn.ne']
  have hflow_on : ∀ l ∈ K, x'.flow l = x₀.flow l := fun l hl ↦ by
    rcases hK_dual l hl with hrp | hrn
    · linarith [(mul_eq_zero.mp (hcs'_rp l)).resolve_left hrp.ne,
        (mul_eq_zero.mp (hcs_rp l)).resolve_left hrp.ne]
    · linarith [(mul_eq_zero.mp (hcs'_rn l)).resolve_left hrn.ne',
        (mul_eq_zero.mp (hcs_rn l)).resolve_left hrn.ne']
  let w : G → ℝ := fun g ↦ x'.gen g - x₀.gen g
  let df : L → ℝ := fun l ↦ x'.flow l - x₀.flow l
  let dθ : N → ℝ := fun j ↦ x'.angle j - x₀.angle j
  let δw : N → ℝ := fun j ↦ ∑ g : G with net.genBus g = j, w g
  have hx₀_f := (dcopfFeasible_iff _ _ _).mp hx₀
  have hx'_f := (dcopfFeasible_iff _ _ _).mp hx'.1
  have hwfb : ∀ j : N, (∑ l : L with net.lineFrom l = j, df l) -
      (∑ l : L with net.lineTo l = j, df l) = δw j := fun j ↦ by
    dsimp only [df, δw, w]; simp only [Finset.sum_sub_distrib]
    linear_combination hx₀_f.2.1 j - hx'_f.2.1 j
  have hdf_ptdf : df = Psi *ᵥ δw := kvl_flow_eq_ptdf_mulVec (θ := dθ) hPsi hadm
    (fun l ↦ by dsimp only [dθ, df]; linear_combination hx'_f.1 l - hx₀_f.1 l) hwfb
  let wM : M → ℝ := fun g ↦ w g.1
  have hwM_zero : ruizMatrix net Psi M K *ᵥ wM = 0 := by
    ext r; rcases r with u | l
    · cases u; simp only [Matrix.mulVec, dotProduct, ruizMatrix_inl, one_mul, Pi.zero_apply]
      have h1 : ∑ g : M, wM g = ∑ g : G, w g := by
        rw [← Finset.sum_subset (Finset.subset_univ M) fun g _ hg ↦ sub_eq_zero.mpr (hgen_off g hg)]
        exact Finset.sum_coe_sort M w
      have h2 : ∑ g : G, w g = ∑ j : N, δw j := by
        simpa only [one_mul] using (sum_bus_gen_eq net.genBus (fun _ ↦ (1 : ℝ)) w).symm
      have h3 : ∑ j : N, δw j = 0 := by
        have h := sum_bus_line_diff net.lineFrom net.lineTo (fun _ ↦ (1 : ℝ)) df
        simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero] at h
        exact (Finset.sum_congr rfl fun j _ ↦ (hwfb j).symm).trans h
      linarith
    · simp only [Matrix.mulVec, dotProduct, ruizMatrix_inr, Pi.zero_apply]
      have h1 : ∑ g : M, Psi l.1 (net.genBus g.1) * wM g =
          ∑ g : G, Psi l.1 (net.genBus g) * w g := by
        rw [← Finset.sum_subset (Finset.subset_univ M) fun g _ hg ↦ by
          rw [show w g = 0 from sub_eq_zero.mpr (hgen_off g hg), mul_zero]]
        exact Finset.sum_coe_sort M fun g ↦ Psi l.1 (net.genBus g) * w g
      rw [h1, ← sum_bus_gen_eq net.genBus (fun j ↦ Psi l.1 j) w,
        show (∑ j : N, Psi l.1 j * δw j) = (Psi *ᵥ δw) l.1 from rfl, ← congrFun hdf_ptdf l.1]
      exact sub_eq_zero.mpr (hflow_on l.1 l.2)
  let R : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ := (ruizMatrix net Psi M K).submatrix id e.symm
  let uW : Unit ⊕ K → ℝ := fun r ↦ wM (e.symm r)
  have hRuW : R *ᵥ uW = 0 := by
    ext r; rw [show (R *ᵥ uW) r = (ruizMatrix net Psi M K *ᵥ wM) r by
      simp only [Matrix.mulVec, dotProduct, uW]
      exact (Fintype.sum_equiv e _ _ fun g ↦ by simp [R]).symm, hwM_zero]
  have huW0 : uW = 0 := by
    rw [← Matrix.one_mulVec uW, ← Matrix.nonsing_inv_mul R hR, ← Matrix.mulVec_mulVec, hRuW,
      Matrix.mulVec_zero]
  intro g; by_cases hg : g ∈ M
  · exact sub_eq_zero.mp (by simpa [uW, wM] using congrFun huW0 (e ⟨g, hg⟩))
  · exact hgen_off g hg

/-- **Simultaneous `Corollary 1`, `Theorem 2`, and `Corollary 2` at a nondegenerate DC-OPF
optimum**: if `(x, d, p)` is Combined primal–dual optimal on a grid with positive line
susceptances and PTDF matrix `Psi`, marginal generators `M` and tight lines `K` satisfy strict
primal and dual complementarity, and the square Ruiz matrix is invertible (`e : M ≃ Unit ⊕ K`),
then `nodalEmissions net load i` is locally affine near `0` with derivative `extendedLME d p i`,
equaling both `classicalLME net load i` and the Ruiz et al. (2010) PTDF formula. -/
theorem hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf [DecidableEq L]
    {net : GridNetwork N G L} {load : N → ℝ} {Psi : Matrix L N ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    {M : Finset G} {K : Finset L} (e : M ≃ Unit ⊕ K) (i : N)
    (hPsi : IsPTDFMatrix net Psi)
    (hadm : ∀ l : L, 0 < net.admittance l)
    (hxd : CombinedOptimal net load x d)
    (hp : CombinedDualOptimal net load p)
    (hM : ∀ g ∈ M, net.pMin g < x.gen g ∧ x.gen g < net.pMax g)
    (hK : ∀ l ∉ K, |x.flow l| < net.fMax l)
    (hM_dual : ∀ g ∉ M, d.gammaPos g < 0 ∨ 0 < d.gammaNeg g)
    (hK_dual : ∀ l ∈ K, d.rhoPos l < 0 ∨ 0 < d.rhoNeg l)
    (hR : IsUnit ((ruizMatrix net Psi M K).submatrix id e.symm).det) :
    HasDerivAt (nodalEmissions net load i) (extendedLME d p i) 0 ∧
      classicalLME net load i = extendedLME d p i ∧
      extendedLME d p i =
        (fun r ↦ net.sigma (e.symm r).1) ⬝ᵥ
          (((ruizMatrix net Psi M K).submatrix id e.symm)⁻¹ *ᵥ ruizRhs Psi K i) := by
  classical
  have hv := ruizMatrix_mulVec_inv_rhs (net := net) (Psi := Psi) (M := M) (K := K) e i hR
  let v : M → ℝ :=
    fun g ↦ (((ruizMatrix net Psi M K).submatrix id e.symm)⁻¹ *ᵥ ruizRhs Psi K i) (e g)
  have hlme_v : extendedLME d p i = ∑ g : M, net.sigma g.1 * v g :=
    extendedLME_eq_ruiz_ptdf_formula hPsi hxd hp hM hK hv
  obtain ⟨ΔP, Δf, Δθ, hΔPM, hΔP0, hΔfK, hΔkvl, hΔfb⟩ := exists_ruiz_flow_perturbation hPsi hv
  obtain ⟨hxd_f, _⟩ := (combinedOptimal_iff _ _ _ _).mp hxd
  have hcost_eq := hxd_f.dcopfCost_eq_dualObj
  obtain ⟨hx, hd, _⟩ := (combinedFeasible_iff _ _ _ _).mp hxd_f
  obtain ⟨hcs_rp, hcs_rn, hcs_gp, hcs_gn⟩ := (dcopf_complementary_slackness_iff hx hd).mp hcost_eq
  obtain ⟨hkvl0, hfb0, hfmax0, hfmin0, hpmax0, hpmin0⟩ := (dcopfFeasible_iff _ _ _).mp hx
  let xα : ℝ → DCOPFPrimal N G L := fun α ↦
    ⟨fun g ↦ x.gen g + α * ΔP g, fun l ↦ x.flow l + α * Δf l, fun j ↦ x.angle j + α * Δθ j⟩
  have hIcc_ev : ∀ a b lo hi : ℝ, lo < a → a < hi →
      ∀ᶠ α : ℝ in 𝓝 0, a + α * b ≤ hi ∧ lo ≤ a + α * b := fun a b lo hi hlo hhi ↦ by
    have hc : ContinuousAt (fun α : ℝ ↦ a + α * b) 0 := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (by simpa using hhi)),
      hc.eventually (lt_mem_nhds (by simpa using hlo))] with α ha hb using ⟨ha.le, hb.le⟩
  have hgen_ev : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ g : G,
      (xα α).gen g ≤ net.pMax g ∧ net.pMin g ≤ (xα α).gen g := eventually_all.mpr fun g ↦ by
    by_cases hg : g ∈ M
    · exact hIcc_ev _ _ _ _ (hM g hg).1 (hM g hg).2
    · exact Eventually.of_forall fun _ ↦ by
        simp only [xα, hΔP0 g hg, mul_zero, add_zero]; exact ⟨hpmax0 g, hpmin0 g⟩
  have hflow_ev : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ l : L,
      (xα α).flow l ≤ net.fMax l ∧ -net.fMax l ≤ (xα α).flow l := eventually_all.mpr fun l ↦ by
    by_cases hl : l ∈ K
    · exact Eventually.of_forall fun _ ↦ by
        simp only [xα, hΔfK l hl, mul_zero, add_zero]; exact ⟨hfmax0 l, hfmin0 l⟩
    · exact hIcc_ev _ _ _ _ (abs_lt.mp (hK l hl)).1 (abs_lt.mp (hK l hl)).2
  have hrp0 : ∀ l ∉ K, d.rhoPos l = 0 := fun l hl ↦
    (mul_eq_zero.mp (hcs_rp l)).resolve_right (sub_pos.mpr (abs_lt.mp (hK l hl)).2).ne'
  have hrn0 : ∀ l ∉ K, d.rhoNeg l = 0 := fun l hl ↦
    (mul_eq_zero.mp (hcs_rn l)).resolve_right (by linarith [(abs_lt.mp (hK l hl)).1])
  have hgp0 : ∀ g ∈ M, d.gammaPos g = 0 := fun g hg ↦
    (mul_eq_zero.mp (hcs_gp g)).resolve_right (sub_pos.mpr (hM g hg).2).ne'
  have hgn0 : ∀ g ∈ M, d.gammaNeg g = 0 := fun g hg ↦
    (mul_eq_zero.mp (hcs_gn g)).resolve_right (sub_pos.mpr (hM g hg).1).ne'
  have hnodal_ev : nodalEmissions net load i =ᶠ[𝓝 (0 : ℝ)]
      fun α ↦ dcopfEmissions net x + extendedLME d p i * α := by
    filter_upwards [hgen_ev, hflow_ev] with α hgen hflow
    have hfeas_α : DCOPFFeasible net (load + α • Pi.single i 1) (xα α) :=
      (dcopfFeasible_iff _ _ _).mpr
        ⟨fun l ↦ by dsimp only [xα]; linear_combination hkvl0 l + α * hΔkvl l,
         fun j ↦ by
           dsimp only [xα]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply,
             Pi.smul_apply, Pi.single_apply, smul_eq_mul]
           linear_combination hfb0 j + α * hΔfb j,
         fun l ↦ (hflow l).1, fun l ↦ (hflow l).2, fun g ↦ (hgen g).1, fun g ↦ (hgen g).2⟩
    have hcost_α : dcopfCost net (xα α) = dcopfDualObj net (load + α • Pi.single i 1) d :=
      (dcopf_complementary_slackness_iff hfeas_α hd).mpr ⟨
      fun l ↦ if hl : l ∈ K then by simpa [xα, hΔfK l hl] using hcs_rp l else by simp [hrp0 l hl],
      fun l ↦ if hl : l ∈ K then by simpa [xα, hΔfK l hl] using hcs_rn l else by simp [hrn0 l hl],
      fun g ↦ if hg : g ∈ M then by simp [hgp0 g hg] else by simpa [xα, hΔP0 g hg] using hcs_gp g,
      fun g ↦ if hg : g ∈ M then by simp [hgn0 g hg] else by simpa [xα, hΔP0 g hg] using hcs_gn g⟩
    have hlex_α : LexDCOPFOptimal net (load + α • Pi.single i 1) (xα α) :=
      (lexDCOPFOptimal_iff _ _ _).mpr
        ⟨dcopfOptimal_of_eq_dualObj hfeas_α hd hcost_α, fun x' hx' ↦ by
          have hgen_eq := dcopfOptimal_gen_eq_of_nondegenerate_ptdf e hPsi hadm hfeas_α hd hcost_α
            hx' hM_dual hK_dual hR
          simp only [dcopfEmissions_def]
          exact (Finset.sum_congr rfl fun g _ ↦ by rw [hgen_eq g]).le⟩
    rw [nodalEmissions_def, emissionsValue_eq_of_lexOptimal hlex_α]
    simp only [dcopfEmissions_def, xα, mul_add, Finset.sum_add_distrib, hlme_v, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ M) fun g _ hg ↦ by simp [hΔP0 g hg],
      ← Finset.sum_coe_sort M]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hΔPM g]; ring
  have hderiv := (hasDerivAt_const_add_mul (dcopfEmissions net x)
    (extendedLME d p i)).congr_of_eventuallyEq hnodal_ev
  exact ⟨hderiv, by rw [classicalLME_def, hderiv.deriv],
    extendedLME_eq_ruiz_ptdf_inv e i hPsi hxd hp hM hK hR⟩

end RuizFormulas2

end PTDFAndRuiz

/-! ### Appendix D Two-Level LP Basis Lemmas (`Lemma 3`, `Lemma 4`, `Lemma 5`) -/

section AppendixDBasis

variable {m n K : Type*} [Fintype m] [Fintype n]

/-- **Appendix D Lemma (`Lemma 3`)**: at any nondegenerate optimal basis `B : m ↪ n` of the
Primal LP `(A, b, c)`, there exists a Combined LP dual optimal triple `(piD, piP, piO)` whose
marginal emissions vector `piP + piO • p` equals `((A.submatrix id B)ᵀ)⁻¹ *ᵥ (cHat ∘ B)`. -/
theorem combinedLP_nondegenerate_basis_equivalence [DecidableEq m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c cHat : n → ℝ} {B : m ↪ n}
    (hB : LinearProgramming.IsNondegenerateOptimalBasis A 0 b c 0 B) :
    let p := ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
    ∃ piD piP piO,
      LinearProgramming.IsCombinedLPDualOptimal A b c cHat piD piP piO ∧
        piP + piO • p = ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (cHat ∘ B) :=
  LinearProgramming.exists_isCombinedLPDualOptimal_of_nondegenerateBasis hB

/-- **Appendix D Lemma (`Lemma 4`)**: every invertible basis of the standard-form
Combined LP matrix `combinedStdMatrix A b c` selects a set of primal columns containing an
invertible `m × m` column-basis `B : m ↪ n` of the Primal LP matrix `A`. -/
theorem combinedLP_basis_contains_primal_basis [Field K] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    {cols : (m ⊕ n ⊕ Unit) ↪ (n ⊕ m ⊕ m ⊕ n)}
    (hunit : IsUnit ((LinearProgramming.combinedStdMatrix A b c).submatrix id cols).det) :
    ∃ B : m ↪ n, Set.range B ⊆ {j : n | Sum.inl j ∈ Set.range cols} ∧
      IsUnit (A.submatrix id B).det :=
  LinearProgramming.exists_basis_subset_of_combinedStdMatrix_basis hunit

/-- **Appendix D Lemma (`Lemma 5`)**: any dual-feasible Primal LP basis `B : m ↪ n`
whose basic solution is lexicographically (Combined LP) optimal on the open demand segment
`{(1 - t) • b₀ + t • b₁ | t ∈ Ioo 0 1}` remains lexicographically optimal on the closed segment
`{(1 - t) • b₀ + t • b₁ | t ∈ Icc 0 1}`. -/
theorem combinedLP_basis_optimal_Icc_of_Ioo [DecidableEq m]
    {A : Matrix m n ℝ} {b₀ b₁ : m → ℝ} {c cHat : n → ℝ} {B : m ↪ n}
    (hdet : IsUnit (A.submatrix id B).det)
    (hdual : LinearProgramming.IsDualFeasible A c (((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)))
    (hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      let b := (1 - t) • b₀ + t • b₁
      LinearProgramming.IsLexPrimalOptimal A b c cHat
        (LinearProgramming.basisPrimalVec B ((A.submatrix id B)⁻¹ *ᵥ b))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let b := (1 - t) • b₀ + t • b₁
      LinearProgramming.IsLexPrimalOptimal A b c cHat
        (LinearProgramming.basisPrimalVec B ((A.submatrix id B)⁻¹ *ᵥ b)) :=
  LinearProgramming.isLexPrimalOptimal_basisPrimalVec_Icc_of_Ioo hdet hdual hIoo

end AppendixDBasis

end

end Papers.arxiv_2603_19530
