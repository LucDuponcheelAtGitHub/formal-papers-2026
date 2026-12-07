module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v3),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2602_04795.AdgradAndTitan
public import Papers.arxiv_2602_04795.BregmanSurrogate
public import Papers.arxiv_2602_04795.QuarticBregmanKernel
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Water-Filling KKT Optimality and Fixed-Point Update for the ADMM `H`-Subproblem

Formalization under standard Lean axioms of the linearized Bregman surrogate subproblem,
existence and uniqueness of its minimizer over column-stochastic simplex matrices, full KKT
equivalence with the closed-form water-filling representation, and the fixed-point multiplier
update from Section 3.2 of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v3`).

## Main declarations

- **Linearized Bregman surrogate subproblem**: `admmHSubproblemQ`, `admmHSubproblemQ_def`,
  `admmHSubproblemObj`, `admmHSubproblemObj_def`, `admmHSubproblemObj_eq_surrogate_linearization`,
  `isMinOn_admmHSubproblemObj_iff_bregman`, `continuous_admmHSubproblemObj`,
  `strictConvexOn_admmHSubproblemObj`, `existsUnique_isMinOn_admmHSubproblemObj`.
- **KKT optimality and closed-form water-filling update**: `bregUpdateH_form`,
  `bregUpdateH_form_of_kkt`, `bregUpdateH_kkt_iff`.
- **Dual multiplier uniqueness and fixed-point update**: `existsUnique_simplexProj_multiplier`,
  `simplexProjMultiplier`, `simplexProjMultiplier_spec`, `simplexProjMultiplier_eq`,
  `admmHFixedPointStep`, `admmHFixedPointStep_def`, `admmHFixedPointStep_mem`,
  `admmHFixedPointStep_fixed_isMinOn`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v3`, Section 3.2):
  - Linearized Bregman surrogate subproblem, KKT optimality conditions, closed-form water-filling
    expression, and fixed-point multiplier update:
    `admmHSubproblemQ`, `admmHSubproblemObj`, `existsUnique_isMinOn_admmHSubproblemObj`,
    `bregUpdateH_form`, `bregUpdateH_form_of_kkt`, `bregUpdateH_kkt_iff`,
    `existsUnique_simplexProj_multiplier`, `simplexProjMultiplier_spec`,
    `simplexProjMultiplier_eq`, `admmHFixedPointStep`, `admmHFixedPointStep_fixed_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

section PrivateHelpers

private lemma frob_smul_inner {r n : ℕ} (c : ℝ) (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frob_inner_comm {r n : ℕ} (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = ⟪B, A⟫_ℝ :=
  real_inner_comm B A

private lemma frob_inner_smul_right {r n : ℕ} (c : ℝ) (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [frob_inner_comm, frob_smul_inner, frob_inner_comm]

private noncomputable def frobInnerCLM {r n : ℕ}
    (G : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := inner_add_right G
      map_smul' := fun c Δ ↦ frob_inner_smul_right c G Δ }
    ‖G‖ (norm_inner_le_norm G)

private lemma contDiff_inner_frob {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun H : Matrix (Fin r) (Fin n) ℝ ↦ ⟪M, H⟫_ℝ) :=
  (frobInnerCLM M).contDiff

private lemma smul_inv_nonnegProj_eq {r n : ℕ} {s : ℝ} (hs : 0 < s)
    (Q : Matrix (Fin r) (Fin n) ℝ) (nu : Fin n → ℝ) :
    s⁻¹ • nonnegProj (Q - Matrix.of fun _ j ↦ nu j) =
      nonnegProj (s⁻¹ • Q - Matrix.of fun _ j ↦ s⁻¹ * nu j) := by
  ext i j
  simp only [Matrix.smul_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ (inv_pos.mpr hs).le, mul_zero, mul_sub]

private lemma hr_pos_and_ne_zero_of_mem_colStochasticSet {r n : ℕ} (hn : n ≠ 0)
    {H : Matrix (Fin r) (Fin n) ℝ}
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) : 0 < r ∧ H ≠ 0 := by
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hcol := (Matrix.mem_colStochasticSet_iff.mp hH).2 j₀
  refine ⟨by by_contra hr0; obtain rfl := Nat.eq_zero_of_not_pos hr0; simp at hcol,
    fun h0 ↦ by simp [h0] at hcol⟩

private lemma inner_sub_nonneg_of_line_min {r n : ℕ}
    {alphaTilde sigmaTilde : ℝ} (Qk H_next H : Matrix (Fin r) (Fin n) ℝ)
    (hH_mem : H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hmin : ∀ Z ∈ Matrix.colStochasticSet (Fin r) (Fin n),
      (alphaTilde / 4 : ℝ) * ‖H_next‖ ^ 4 +
          (sigmaTilde / 2 : ℝ) * ‖H_next‖ ^ 2 - ⟪Qk, H_next⟫_ℝ ≤
        (alphaTilde / 4 : ℝ) * ‖Z‖ ^ 4 + (sigmaTilde / 2 : ℝ) * ‖Z‖ ^ 2 - ⟪Qk, Z⟫_ℝ) :
    0 ≤ ⟪(alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde) • H_next - Qk, H - H_next⟫_ℝ := by
  set U := H - H_next
  set g0 := ⟪(alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde) • H_next - Qk, U⟫_ℝ
  set c2 := alphaTilde * (⟪H_next, U⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖H_next‖ ^ 2 * ‖U‖ ^ 2) +
    (sigmaTilde / 2 : ℝ) * ‖U‖ ^ 2
  set c3 := alphaTilde * ⟪H_next, U⟫_ℝ * ‖U‖ ^ 2
  set c4 := (alphaTilde / 4 : ℝ) * ‖U‖ ^ 4
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ g0 + t * c2 + t ^ 2 * c3 + t ^ 3 * c4 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmemt : H_next + t • U ∈ Matrix.colStochasticSet (Fin r) (Fin n) := by
      rw [show H_next + t • U = (1 - t) • H_next + t • H by simp only [U]; module]
      exact Matrix.convex_colStochasticSet hH_mem hH (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
    have hle := hmin (H_next + t • U) hmemt
    have hnsq : ‖H_next + t • U‖ ^ 2 =
        ‖H_next‖ ^ 2 + 2 * t * ⟪H_next, U⟫_ℝ + t ^ 2 * ‖U‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        frob_inner_comm H_next (t • U), frob_smul_inner, frob_inner_comm U H_next]
      ring
    have hn4 : ‖H_next + t • U‖ ^ 4 =
        (‖H_next‖ ^ 2 + 2 * t * ⟪H_next, U⟫_ℝ + t ^ 2 * ‖U‖ ^ 2) ^ 2 := by
      rw [show ‖H_next + t • U‖ ^ 4 = (‖H_next + t • U‖ ^ 2) ^ 2 by ring, hnsq]
    have hin : ⟪Qk, H_next + t • U⟫_ℝ = ⟪Qk, H_next⟫_ℝ + t * ⟪Qk, U⟫_ℝ := by
      rw [inner_add_right, frob_inner_smul_right]
    have hg0 : g0 = (alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde) * ⟪H_next, U⟫_ℝ - ⟪Qk, U⟫_ℝ := by
      dsimp only [g0]; rw [inner_sub_left, frob_smul_inner]
    have hdiff : t * (g0 + t * c2 + t ^ 2 * c3 + t ^ 3 * c4) =
        ((alphaTilde / 4 : ℝ) * ‖H_next + t • U‖ ^ 4 +
          (sigmaTilde / 2 : ℝ) * ‖H_next + t • U‖ ^ 2 - ⟪Qk, H_next + t • U⟫_ℝ) -
        ((alphaTilde / 4 : ℝ) * ‖H_next‖ ^ 4 +
          (sigmaTilde / 2 : ℝ) * ‖H_next‖ ^ 2 - ⟪Qk, H_next⟫_ℝ) := by
      rw [hn4, hnsq, hin, hg0]; dsimp only [c2, c3, c4]; ring
    exact (mul_nonneg_iff_of_pos_left ht.1).mp (hdiff ▸ sub_nonneg.mpr hle)
  have hc : Continuous (fun t : ℝ ↦ g0 + t * c2 + t ^ 2 * c3 + t ^ 3 * c4) := by fun_prop
  exact ge_of_tendsto
    (by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) hev

end PrivateHelpers

section WaterFillingSubproblem

/-- Linear term `Q^k = ∇h̃(H^k) - ∇u_{H^k}(H^k)` in the ADMM `H`-subproblem. -/
noncomputable def admmHSubproblemQ {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  quarticSurrogateKernelGrad (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho) Hk -
    admmHSurrogateGrad X W Y Lam rho Hk Hk

/-- Definitional unfolding of `admmHSubproblemQ`. -/
theorem admmHSubproblemQ_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) :
    admmHSubproblemQ X W Y Lam rho Hk =
      quarticSurrogateKernelGrad (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho) Hk -
        admmHSurrogateGrad X W Y Lam rho Hk Hk := rfl

/-- Objective `t_k(H) = h̃(H) - ⟪Q^k, H⟫_ℝ` of the Bregman surrogate `H`-subproblem. -/
noncomputable def admmHSubproblemObj {r n : ℕ}
    (alphaTilde sigmaTilde : ℝ) (Qk H : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  quarticSurrogateKernel alphaTilde sigmaTilde H - ⟪Qk, H⟫_ℝ

/-- Definitional unfolding of `admmHSubproblemObj`. -/
theorem admmHSubproblemObj_def {r n : ℕ}
    (alphaTilde sigmaTilde : ℝ) (Qk H : Matrix (Fin r) (Fin n) ℝ) :
    admmHSubproblemObj alphaTilde sigmaTilde Qk H =
      quarticSurrogateKernel alphaTilde sigmaTilde H - ⟪Qk, H⟫_ℝ := rfl

/-- Equivalence between `t_k(H) = h̃(H) - ⟪Q^k, H⟫_ℝ` and the linearized Bregman objective
`⟪∇u_{H^k}(H^k), H⟫_ℝ + h̃(H) - ⟪∇h̃(H^k), H⟫_ℝ`. -/
theorem admmHSubproblemObj_eq_surrogate_linearization {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmHSubproblemObj (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)
        (admmHSubproblemQ X W Y Lam rho Hk) H =
      ⟪admmHSurrogateGrad X W Y Lam rho Hk Hk, H⟫_ℝ +
        quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho) H -
        ⟪quarticSurrogateKernelGrad (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho) Hk, H⟫_ℝ := by
  rw [admmHSubproblemObj_def, admmHSubproblemQ_def, inner_sub_left]; ring

/-- Minimizing `admmHSubproblemObj` over `S` is equivalent to minimizing the full Bregman
majorizer `H ↦ u_{H^k}(H^k) + ⟪∇u_{H^k}(H^k), H - H^k⟫_ℝ + D_{h̃}(H, H^k)` over `S`. -/
theorem isMinOn_admmHSubproblemObj_iff_bregman {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) (S : Set (Matrix (Fin r) (Fin n) ℝ))
    (H : Matrix (Fin r) (Fin n) ℝ) :
    IsMinOn (admmHSubproblemObj (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)
        (admmHSubproblemQ X W Y Lam rho Hk)) S H ↔
      IsMinOn (fun H' ↦ admmHSurrogate X lam delta rho W Y Lam Hk Hk +
        ⟪admmHSurrogateGrad X W Y Lam rho Hk Hk, H' - Hk⟫_ℝ +
        bregmanDivergence (quarticSurrogateKernel (admmAlphaTilde rho)
          (admmSigmaTilde W Y Lam rho)) H' Hk) S H := by
  simp only [isMinOn_iff, admmHSubproblemObj_def, admmHSubproblemQ_def,
    bregmanDivergence_quarticSurrogateKernel_frob, inner_sub_left, inner_sub_right]
  constructor <;> intro h H' hH' <;> have h0 := h H' hH' <;> linarith

/-- Continuity of `admmHSubproblemObj alphaTilde sigmaTilde Qk`. -/
theorem continuous_admmHSubproblemObj {r n : ℕ}
    (alphaTilde sigmaTilde : ℝ) (Qk : Matrix (Fin r) (Fin n) ℝ) :
    Continuous (admmHSubproblemObj alphaTilde sigmaTilde Qk) :=
  ((contDiff_quarticSurrogateKernel_frob alphaTilde sigmaTilde).sub
    (contDiff_inner_frob Qk)).continuous

/-- For `0 < alphaTilde` and `0 ≤ sigmaTilde`, `admmHSubproblemObj alphaTilde sigmaTilde Qk` is
strictly convex on `Set.univ`. -/
theorem strictConvexOn_admmHSubproblemObj {r n : ℕ} {alphaTilde sigmaTilde : ℝ}
    (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk : Matrix (Fin r) (Fin n) ℝ) :
    StrictConvexOn ℝ Set.univ (admmHSubproblemObj alphaTilde sigmaTilde Qk) := by
  refine ⟨convex_univ, fun H₁ _ H₂ _ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_quarticSurrogateKernel_frob halpha hsigma).2
    (Set.mem_univ H₁) (Set.mem_univ H₂) hne ha hb hab
  have hin : ⟪Qk, a • H₁ + b • H₂⟫_ℝ = a * ⟪Qk, H₁⟫_ℝ + b * ⟪Qk, H₂⟫_ℝ := by
    rw [inner_add_right, frob_inner_smul_right, frob_inner_smul_right]
  rw [admmHSubproblemObj_def, admmHSubproblemObj_def, admmHSubproblemObj_def]
  simp only [smul_eq_mul] at hsc ⊢
  rw [hin]
  linarith

/-- Existence and uniqueness of the minimizer of `admmHSubproblemObj alphaTilde sigmaTilde Qk`
over `Matrix.colStochasticSet (Fin r) (Fin n)` whenever `0 < r`, `0 < alphaTilde`, and
`0 ≤ sigmaTilde`. -/
theorem existsUnique_isMinOn_admmHSubproblemObj {r n : ℕ} (hr : 0 < r)
    {alphaTilde sigmaTilde : ℝ} (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk : Matrix (Fin r) (Fin n) ℝ) :
    ∃! H_next : Matrix (Fin r) (Fin n) ℝ,
      H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n) ∧
        IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
          (Matrix.colStochasticSet (Fin r) (Fin n)) H_next := by
  obtain ⟨H_next, hmem, hmin⟩ := (isCompact_colStochasticSet r n).exists_isMinOn
    (nonempty_colStochasticSet hr n)
    (continuous_admmHSubproblemObj alphaTilde sigmaTilde Qk).continuousOn
  refine ⟨H_next, ⟨hmem, hmin⟩, fun H' ⟨hmem', hmin'⟩ ↦ ?_⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) • H_next + (1 / 2 : ℝ) • H' ∈
      Matrix.colStochasticSet (Fin r) (Fin n) :=
    Matrix.convex_colStochasticSet hmem hmem' (by positivity) (by positivity) (by norm_num)
  obtain ⟨_, hsc_fun⟩ := strictConvexOn_admmHSubproblemObj halpha hsigma Qk
  have hsc := hsc_fun (Set.mem_univ H_next) (Set.mem_univ H') (Ne.symm hne)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 : admmHSubproblemObj alphaTilde sigmaTilde Qk H_next ≤
      admmHSubproblemObj alphaTilde sigmaTilde Qk ((1 / 2 : ℝ) • H_next + (1 / 2 : ℝ) • H') :=
    hmin hmid
  have h2 : admmHSubproblemObj alphaTilde sigmaTilde Qk H' ≤
      admmHSubproblemObj alphaTilde sigmaTilde Qk ((1 / 2 : ℝ) • H_next + (1 / 2 : ℝ) • H') :=
    hmin' hmid
  linarith

/-- Closed-form KKT representation of the Bregman surrogate `H`-update: any minimizer
`H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n)` of
`admmHSubproblemObj alphaTilde sigmaTilde Qk` satisfies
`H_next = (alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu j)`
for some column multiplier vector `nu : Fin n → ℝ`. -/
theorem bregUpdateH_form {r n : ℕ} {alphaTilde sigmaTilde : ℝ}
    (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk H_next : Matrix (Fin r) (Fin n) ℝ)
    (hH_mem : H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hH_min : IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
      (Matrix.colStochasticSet (Fin r) (Fin n)) H_next) :
    ∃ nu : Fin n → ℝ,
      H_next = ((alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹) •
        nonnegProj (Qk - Matrix.of fun _ j ↦ nu j) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨fun _ ↦ 0, Matrix.ext fun _ j ↦ Fin.elim0 j⟩
  obtain ⟨hr_pos, hH_ne⟩ := hr_pos_and_ne_zero_of_mem_colStochasticSet hn hH_mem
  set s : ℝ := alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde
  have hs_pos : 0 < s := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hH_ne)]
  have hvi : ∀ H ∈ Matrix.colStochasticSet (Fin r) (Fin n),
      ⟪s⁻¹ • Qk - H_next, H - H_next⟫_ℝ ≤ 0 := by
    intro H hH
    have hmin' : ∀ Z ∈ Matrix.colStochasticSet (Fin r) (Fin n),
        (alphaTilde / 4 : ℝ) * ‖H_next‖ ^ 4 +
            (sigmaTilde / 2 : ℝ) * ‖H_next‖ ^ 2 - ⟪Qk, H_next⟫_ℝ ≤
          (alphaTilde / 4 : ℝ) * ‖Z‖ ^ 4 + (sigmaTilde / 2 : ℝ) * ‖Z‖ ^ 2 - ⟪Qk, Z⟫_ℝ :=
      fun Z hZ ↦ by
        have hle := hH_min hZ
        simp only [admmHSubproblemObj_def, quarticSurrogateKernel_def] at hle
        exact hle
    have hnonneg := inner_sub_nonneg_of_line_min Qk H_next H hH_mem hH hmin'
    have hvec : s⁻¹ • Qk - H_next = (-s⁻¹) • (s • H_next - Qk) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hs_pos.ne']; ring
    rw [hvec, frob_smul_inner]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr hs_pos).le) hnonneg
  obtain ⟨mu, hmu⟩ := exists_simplexMatProj_eq_max hr_pos (s⁻¹ • Qk)
  refine ⟨fun j ↦ s * mu j, ?_⟩
  rw [(eq_simplexMatProj_iff hr_pos).mpr ⟨hH_mem, hvi⟩, hmu, smul_inv_nonnegProj_eq hs_pos]
  simp only [inv_mul_cancel_left₀ hs_pos.ne']

/-- Sufficiency of the KKT water-filling form: if
`H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n)` satisfies
`H_next = (alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu j)`,
then `H_next` minimizes `admmHSubproblemObj alphaTilde sigmaTilde Qk` over
`Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem bregUpdateH_form_of_kkt {r n : ℕ} {alphaTilde sigmaTilde : ℝ}
    (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk H_next : Matrix (Fin r) (Fin n) ℝ) (nu : Fin n → ℝ)
    (hH_mem : H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hform : H_next = ((alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹) •
      nonnegProj (Qk - Matrix.of fun _ j ↦ nu j)) :
    IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
      (Matrix.colStochasticSet (Fin r) (Fin n)) H_next := by
  rw [isMinOn_iff]
  by_cases hn : n = 0
  · subst hn; intro H _; rw [show H = H_next from Matrix.ext fun _ j ↦ Fin.elim0 j]
  intro H hH
  obtain ⟨hr_pos, hH_ne⟩ := hr_pos_and_ne_zero_of_mem_colStochasticSet hn hH_mem
  set s : ℝ := alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde
  have hs_pos : 0 < s := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hH_ne)]
  have hproj : H_next = simplexMatProj hr_pos (s⁻¹ • Qk) :=
    eq_simplexMatProj_of_eq_max hr_pos (hform.trans (smul_inv_nonnegProj_eq hs_pos Qk nu)) hH_mem
  have hvi := hproj ▸ inner_sub_simplexMatProj_nonpos hr_pos (s⁻¹ • Qk) hH
  have hgrad_nonneg :
      0 ≤ ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk, H - H_next⟫_ℝ := by
    have hvec : quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk =
        (-s) • (s⁻¹ • Qk - H_next) := by
      ext i j
      simp only [quarticSurrogateKernelGrad_def, s, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      field_simp [hs_pos.ne']
      ring
    rw [hvec, frob_smul_inner]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs_pos.le) hvi
  have hb := bregmanDivergence_quarticSurrogateKernel_ge_twelfth_frob halpha.le hsigma H H_next
  rw [bregmanDivergence_quarticSurrogateKernel_frob, inner_sub_right] at hb
  have hq1 : 0 ≤ (alphaTilde / 12 : ℝ) * ‖H - H_next‖ ^ 4 :=
    mul_nonneg (div_nonneg halpha.le (by norm_num)) (pow_nonneg (norm_nonneg _) 4)
  have hq2 : 0 ≤ (sigmaTilde / 2 : ℝ) * ‖H - H_next‖ ^ 2 :=
    mul_nonneg (div_nonneg hsigma (by norm_num)) (sq_nonneg _)
  rw [admmHSubproblemObj_def, admmHSubproblemObj_def]
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hgrad_nonneg
  linarith

/-- Full KKT optimality equivalence for the Bregman surrogate `H`-update over
`Matrix.colStochasticSet (Fin r) (Fin n)`: global minimality is equivalent to the Frobenius KKT
complementarity system, to the entrywise Hadamard complementarity system, and to the closed-form
water-filling expression. -/
theorem bregUpdateH_kkt_iff {r n : ℕ} {alphaTilde sigmaTilde : ℝ}
    (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk H_next : Matrix (Fin r) (Fin n) ℝ)
    (hH_mem : H_next ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
        (Matrix.colStochasticSet (Fin r) (Fin n)) H_next ↔
      (∃ nu : Fin n → ℝ,
        (∀ i j, 0 ≤ (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j) ∧
        ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j, H_next⟫_ℝ = 0) ∧
      (∃ nu : Fin n → ℝ,
        (∀ i j, 0 ≤ (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j) ∧
        ∀ i j, (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j * H_next i j = 0) ∧
      (∃ nu : Fin n → ℝ,
        H_next = ((alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹) •
          nonnegProj (Qk - Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j)) := by
  have hkkt_of_form : (∃ nu : Fin n → ℝ,
      H_next = ((alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde)⁻¹) •
        nonnegProj (Qk - Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j)) →
      ∃ nu : Fin n → ℝ,
        (∀ i j, 0 ≤ (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j) ∧
        ∀ i j, (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
          Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j * H_next i j = 0 := by
    rintro ⟨nu, hform⟩
    by_cases hn : n = 0
    · subst hn; exact ⟨nu, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
    obtain ⟨_, hH_ne⟩ := hr_pos_and_ne_zero_of_mem_colStochasticSet hn hH_mem
    set s : ℝ := alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde
    have hs_pos : 0 < s := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hH_ne)]
    have hs_eq : alphaTilde * ‖H_next‖ ^ 2 + sigmaTilde = s := rfl
    refine ⟨nu, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hij := congrFun (congrFun hform i) j
      simp only [Matrix.smul_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply,
        smul_eq_mul] at hij
      simp only [quarticSurrogateKernelGrad_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [hij, hs_eq, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rcases le_total (Qk i j - nu j) 0 with hle | hge
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hge]; linarith
    · have hij := congrFun (congrFun hform i) j
      simp only [Matrix.smul_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply,
        smul_eq_mul] at hij
      simp only [quarticSurrogateKernelGrad_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [hij, hs_eq, ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rcases le_total (Qk i j - nu j) 0 with hle | hge
      · rw [max_eq_right hle]; ring
      · rw [max_eq_left hge]; ring
  have hmin_of_frob : (∃ nu : Fin n → ℝ,
      (∀ i j, 0 ≤ (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
        Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j) ∧
      ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
        Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j, H_next⟫_ℝ = 0) →
      IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
        (Matrix.colStochasticSet (Fin r) (Fin n)) H_next := by
    rintro ⟨nu, hdual, hcomp⟩
    rw [isMinOn_iff]
    intro H hH
    obtain ⟨hH_nn, hH_col⟩ := Matrix.mem_colStochasticSet_iff.mp hH
    obtain ⟨_, hH_mem_col⟩ := Matrix.mem_colStochasticSet_iff.mp hH_mem
    set M := quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
      Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j
    have hMH_nn : 0 ≤ ⟪M, H⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hdual i j) (hH_nn i j)
    have hnu_orth : ⟪Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j, H - H_next⟫_ℝ = 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Matrix.of_apply, Matrix.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hH_col j, hH_mem_col j, sub_self, mul_zero]
    have hgrad_nn :
        0 ≤ ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk, H - H_next⟫_ℝ := by
      have hsplit : ⟪M, H - H_next⟫_ℝ =
          ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk, H - H_next⟫_ℝ +
            ⟪Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j, H - H_next⟫_ℝ :=
        inner_add_left _ _ _
      rw [inner_sub_right] at hsplit
      linarith
    have hb := bregmanDivergence_quarticSurrogateKernel_ge_twelfth_frob halpha.le hsigma H H_next
    rw [bregmanDivergence_quarticSurrogateKernel_frob, inner_sub_right] at hb
    have hq1 : 0 ≤ (alphaTilde / 12 : ℝ) * ‖H - H_next‖ ^ 4 :=
      mul_nonneg (div_nonneg halpha.le (by norm_num)) (pow_nonneg (norm_nonneg _) 4)
    have hq2 : 0 ≤ (sigmaTilde / 2 : ℝ) * ‖H - H_next‖ ^ 2 :=
      mul_nonneg (div_nonneg hsigma (by norm_num)) (sq_nonneg _)
    rw [admmHSubproblemObj_def, admmHSubproblemObj_def]
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hgrad_nn
    linarith
  refine ⟨fun hmin ↦ ?_, fun ⟨hfrob, _, _⟩ ↦ hmin_of_frob hfrob⟩
  have hwf := bregUpdateH_form halpha hsigma Qk H_next hH_mem hmin
  have hhad := hkkt_of_form hwf
  obtain ⟨nu, hdual, hcomp⟩ := hhad
  have hfrob : ∃ nu : Fin n → ℝ,
      (∀ i j, 0 ≤ (quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
        Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j) i j) ∧
      ⟪quarticSurrogateKernelGrad alphaTilde sigmaTilde H_next - Qk +
        Matrix.of fun (_ : Fin r) (j : Fin n) ↦ nu j, H_next⟫_ℝ = 0 :=
    ⟨nu, hdual, by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hcomp i j⟩
  exact ⟨hfrob, ⟨nu, hdual, hcomp⟩, hwf⟩

/-- Existence and uniqueness of the column-wise water-filling dual multiplier `nu : Fin n → ℝ`
for fixed scale `s > 0`. -/
theorem existsUnique_simplexProj_multiplier {r n : ℕ} (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (Qk : Matrix (Fin r) (Fin n) ℝ) :
    ∃! nu : Fin n → ℝ,
      s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu j) ∈
        Matrix.colStochasticSet (Fin r) (Fin n) := by
  obtain ⟨mu, hmu⟩ := exists_simplexMatProj_eq_max hr (s⁻¹ • Qk)
  have hP0 : s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ s * mu j) =
      simplexMatProj hr (s⁻¹ • Qk) := by
    rw [smul_inv_nonnegProj_eq hs]
    simpa only [inv_mul_cancel_left₀ hs.ne'] using hmu.symm
  have hmem0 : s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ s * mu j) ∈
      Matrix.colStochasticSet (Fin r) (Fin n) := by
    rw [hP0]; exact simplexMatProj_mem hr _
  refine ⟨fun j ↦ s * mu j, hmem0, fun nu₁ hnu₁ ↦ ?_⟩
  have hPeq : s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu₁ j) =
      s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ s * mu j) :=
    (eq_simplexMatProj_of_eq_max hr (smul_inv_nonnegProj_eq hs Qk nu₁) hnu₁).trans hP0.symm
  ext j
  have hnu₁_col := (Matrix.mem_colStochasticSet_iff.mp hnu₁).2 j
  have hexPos : ∃ i : Fin r, 0 < (s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu₁ j)) i j := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hnone i, hnu₁_col]
  obtain ⟨i₀, hi₀⟩ := hexPos
  have hi₀' : 0 < (s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ s * mu j)) i₀ j := hPeq ▸ hi₀
  simp only [Matrix.smul_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul] at hi₀ hi₀'
  have hlt1 : 0 < Qk i₀ j - nu₁ j :=
    (lt_max_iff.mp ((mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hi₀)).resolve_right (lt_irrefl 0)
  have hlt2 : 0 < Qk i₀ j - s * mu j :=
    (lt_max_iff.mp ((mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hi₀')).resolve_right (lt_irrefl 0)
  have hij := congrFun (congrFun hPeq i₀) j
  simp only [Matrix.smul_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, max_eq_left hlt1.le, max_eq_left hlt2.le] at hij
  linarith [mul_left_cancel₀ (inv_ne_zero hs.ne') hij]

/-- Unique water-filling dual multiplier vector `nu : Fin n → ℝ` for scale `s > 0`. -/
noncomputable def simplexProjMultiplier {r n : ℕ} (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (Qk : Matrix (Fin r) (Fin n) ℝ) : Fin n → ℝ :=
  Classical.choose (existsUnique_simplexProj_multiplier hr hs Qk).exists

/-- Specification of `simplexProjMultiplier`: the water-filling update with multiplier
`simplexProjMultiplier hr hs Qk` lies in `Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem simplexProjMultiplier_spec {r n : ℕ} (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (Qk : Matrix (Fin r) (Fin n) ℝ) :
    s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ simplexProjMultiplier hr hs Qk j) ∈
      Matrix.colStochasticSet (Fin r) (Fin n) :=
  Classical.choose_spec (existsUnique_simplexProj_multiplier hr hs Qk).exists

/-- Uniqueness characterization of `simplexProjMultiplier`: any `nu : Fin n → ℝ` whose water-filling
update lies in `Matrix.colStochasticSet (Fin r) (Fin n)` equals
`simplexProjMultiplier hr hs Qk`. -/
theorem simplexProjMultiplier_eq {r n : ℕ} (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (Qk : Matrix (Fin r) (Fin n) ℝ) {nu : Fin n → ℝ}
    (hnu : s⁻¹ • nonnegProj (Qk - Matrix.of fun _ j ↦ nu j) ∈
      Matrix.colStochasticSet (Fin r) (Fin n)) :
    nu = simplexProjMultiplier hr hs Qk :=
  (existsUnique_simplexProj_multiplier hr hs Qk).unique hnu
    (simplexProjMultiplier_spec hr hs Qk)

/-- One fixed-point update step producing `(H_next, ‖H_next‖ ^ 2)` from current squared
Frobenius norm estimate `normSq` with `0 < alphaTilde * normSq + sigmaTilde`. -/
noncomputable def admmHFixedPointStep {r n : ℕ} (hr : 0 < r)
    {alphaTilde sigmaTilde : ℝ} (Qk : Matrix (Fin r) (Fin n) ℝ)
    (normSq : ℝ) (hs : 0 < alphaTilde * normSq + sigmaTilde) :
    Matrix (Fin r) (Fin n) ℝ × ℝ :=
  let nu := simplexProjMultiplier hr hs Qk
  let H_next := (alphaTilde * normSq + sigmaTilde)⁻¹ •
    nonnegProj (Qk - Matrix.of fun _ j ↦ nu j)
  (H_next, ‖H_next‖ ^ 2)

/-- Definitional unfolding of `admmHFixedPointStep`. -/
theorem admmHFixedPointStep_def {r n : ℕ} (hr : 0 < r)
    {alphaTilde sigmaTilde : ℝ} (Qk : Matrix (Fin r) (Fin n) ℝ)
    (normSq : ℝ) (hs : 0 < alphaTilde * normSq + sigmaTilde) :
    admmHFixedPointStep hr Qk normSq hs =
      let nu := simplexProjMultiplier hr hs Qk
      let H_next := (alphaTilde * normSq + sigmaTilde)⁻¹ •
        nonnegProj (Qk - Matrix.of fun _ j ↦ nu j)
      (H_next, ‖H_next‖ ^ 2) :=
  rfl

/-- Every iterate of `admmHFixedPointStep` lies in `Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem admmHFixedPointStep_mem {r n : ℕ} (hr : 0 < r)
    {alphaTilde sigmaTilde : ℝ} (Qk : Matrix (Fin r) (Fin n) ℝ)
    (normSq : ℝ) (hs : 0 < alphaTilde * normSq + sigmaTilde) :
    (admmHFixedPointStep hr Qk normSq hs).1 ∈ Matrix.colStochasticSet (Fin r) (Fin n) :=
  simplexProjMultiplier_spec hr hs Qk

/-- Any fixed point `normSq = ‖H_next‖ ^ 2` of `admmHFixedPointStep` yields the global minimizer
of `admmHSubproblemObj alphaTilde sigmaTilde Qk` over
`Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem admmHFixedPointStep_fixed_isMinOn {r n : ℕ} (hr : 0 < r)
    {alphaTilde sigmaTilde : ℝ} (halpha : 0 < alphaTilde) (hsigma : 0 ≤ sigmaTilde)
    (Qk : Matrix (Fin r) (Fin n) ℝ) (normSq : ℝ)
    (hs : 0 < alphaTilde * normSq + sigmaTilde)
    (hfix : normSq = (admmHFixedPointStep hr Qk normSq hs).2) :
    IsMinOn (admmHSubproblemObj alphaTilde sigmaTilde Qk)
      (Matrix.colStochasticSet (Fin r) (Fin n))
      (admmHFixedPointStep hr Qk normSq hs).1 := by
  refine bregUpdateH_form_of_kkt halpha hsigma Qk _ (simplexProjMultiplier hr hs Qk)
    (admmHFixedPointStep_mem hr Qk normSq hs) ?_
  dsimp only [admmHFixedPointStep] at hfix ⊢
  rw [← hfix]

end WaterFillingSubproblem

end Papers.arxiv_2602_04795
