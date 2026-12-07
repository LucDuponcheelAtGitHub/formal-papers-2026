module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_05860.ClassicalRgm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Extended Max Russell Graph Measure Model and Target Positivity

This module formalizes the extended max Russell graph measure (RGM) definition, attainment,
strict lower bound, and target positivity results from Section 4 of Hori and Sekitani
(`arXiv:2605.05860v1`), building on `Papers.«arxiv-2605.05860».ClassicalRgm`:
- feasibility `IsExtMaxRgmFeasible`, optimality `IsExtMaxRgmOptimal`, and optimal value
  `extMaxRgmScore` ($\hat{F}$) over $T_{\mathrm{VRS\text{-}TO}}$;
- the single-output upper bound `outputUpperBound` ($\phi^\natural_r$) and clamping operator
  `clampGauge`;
- well-definedness, compactness attainment (`exists_isExtMaxRgmOptimal`), and the strict lower
  bound $1 - \frac{1}{m + s} < \hat{F}$ (`one_sub_inv_dim_lt_extMaxRgmScore`);
- strict positivity of optimal input contractions $\bm{\theta}^* \in \mathbb{R}^m_{++}$ and
  no-free-lunch target positivity $\theta^*_i x_i > 0$
  (`IsExtMaxRgmOptimal.theta_mem_posOrthant_and_pos`).

## Main declarations

- `Papers.«arxiv-2605.05860».IsExtMaxRgmFeasible`,
  `Papers.«arxiv-2605.05860».IsExtMaxRgmOptimal`,
  `Papers.«arxiv-2605.05860».extMaxRgmScore`,
  `Papers.«arxiv-2605.05860».outputUpperBound`,
  `Papers.«arxiv-2605.05860».clampGauge`.
- `Papers.«arxiv-2605.05860».exists_isExtMaxRgmOptimal`,
  `Papers.«arxiv-2605.05860».one_sub_inv_dim_lt_extMaxRgmScore`,
  `Papers.«arxiv-2605.05860».extMaxRgmScore_le_one_of_mem`.
- `Papers.«arxiv-2605.05860».IsExtMaxRgmOptimal.theta_mem_posOrthant_and_pos`,
  `Papers.«arxiv-2605.05860».IsExtMaxRgmOptimal.hadamard_theta_mem_nonnegNonzero`.

## Source correspondence

- Section 4 (Extended Max Russell Graph Measure):
  - Extended max RGM (program `(maxRM)`): `IsExtMaxRgmFeasible`, `IsExtMaxRgmOptimal`,
    `extMaxRgmScore`.
  - Well-definedness and lower bound (Lemma 4.1): `outputUpperBound`,
    `exists_isExtMaxRgmOptimal`, `one_sub_inv_dim_lt_extMaxRgmScore`.
  - Positive optimal input contractions (Theorem 4.1):
    `IsExtMaxRgmOptimal.theta_mem_posOrthant_and_pos`,
    `IsExtMaxRgmOptimal.hadamard_theta_mem_nonnegNonzero`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_05860

/-! ### Extended max RGM feasibility, optimality, and score -/

/-- Feasibility of a gauge pair $(\theta, \phi)$ for the extended max RGM program relative to a
technology set $T$ at $(x, y)$: $(\theta \otimes x, \phi \otimes y) \in \partial^s(T)$ and
`IsRgmGauge theta phi`. -/
def IsExtMaxRgmFeasible {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (hadamard theta x, hadamard phi y) ∈ strongEffFrontier T ∧ IsRgmGauge theta phi

/-- Definitional expansion of `IsExtMaxRgmFeasible`. -/
theorem isExtMaxRgmFeasible_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsExtMaxRgmFeasible T x y theta phi =
      ((hadamard theta x, hadamard phi y) ∈ strongEffFrontier T ∧ IsRgmGauge theta phi) := by rfl

@[simp, grind =]
theorem isExtMaxRgmFeasible_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsExtMaxRgmFeasible T x y theta phi ↔
      (hadamard theta x, hadamard phi y) ∈ strongEffFrontier T ∧ IsRgmGauge theta phi := by rfl

/-- An extended max RGM-feasible gauge pair projects $(x, y)$ onto the strongly efficient
frontier $\partial^s(T)$. -/
theorem IsExtMaxRgmFeasible.mem_strongEffFrontier {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsExtMaxRgmFeasible T x y theta phi) :
    (hadamard theta x, hadamard phi y) ∈ strongEffFrontier T :=
  (isExtMaxRgmFeasible_iff.mp h).1

/-- An extended max RGM-feasible gauge pair satisfies `IsRgmGauge`. -/
theorem IsExtMaxRgmFeasible.gauge {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsExtMaxRgmFeasible T x y theta phi) : IsRgmGauge theta phi :=
  (isExtMaxRgmFeasible_iff.mp h).2

/-- Optimality of a gauge pair $(\theta, \phi)$ for the extended max RGM maximization problem
relative to $T$ at $(x, y)$. -/
def IsExtMaxRgmOptimal {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsExtMaxRgmFeasible T x y theta phi ∧
    ∀ theta' phi', IsExtMaxRgmFeasible T x y theta' phi' →
      rgmObjective m s theta' phi' ≤ rgmObjective m s theta phi

/-- Definitional expansion of `IsExtMaxRgmOptimal`. -/
theorem isExtMaxRgmOptimal_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsExtMaxRgmOptimal T x y theta phi =
      (IsExtMaxRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsExtMaxRgmFeasible T x y theta' phi' →
          rgmObjective m s theta' phi' ≤ rgmObjective m s theta phi) := by rfl

@[simp, grind =]
theorem isExtMaxRgmOptimal_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsExtMaxRgmOptimal T x y theta phi ↔
      IsExtMaxRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsExtMaxRgmFeasible T x y theta' phi' →
          rgmObjective m s theta' phi' ≤ rgmObjective m s theta phi := by rfl

/-- An optimal extended max RGM gauge pair is feasible. -/
theorem IsExtMaxRgmOptimal.feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsExtMaxRgmOptimal T x y theta phi) : IsExtMaxRgmFeasible T x y theta phi :=
  (isExtMaxRgmOptimal_iff.mp h).1

/-- An optimal extended max RGM gauge pair attains an objective value at least that of every
feasible gauge pair. -/
theorem IsExtMaxRgmOptimal.ge_of_feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsExtMaxRgmOptimal T x y theta phi) {theta' : Fin m → ℝ} {phi' : Fin s → ℝ}
    (hfeas : IsExtMaxRgmFeasible T x y theta' phi') :
    rgmObjective m s theta' phi' ≤ rgmObjective m s theta phi :=
  (isExtMaxRgmOptimal_iff.mp h).2 theta' phi' hfeas

/-- An optimal extended max RGM gauge pair attains the greatest value of `rgmObjective` over the
feasible set. -/
theorem IsExtMaxRgmOptimal.isGreatest {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsExtMaxRgmOptimal T x y theta phi) :
    IsGreatest ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | IsExtMaxRgmFeasible T x y tp.1 tp.2}) (rgmObjective m s theta phi) := by
  refine ⟨⟨(theta, phi), h.feasible, rfl⟩, ?_⟩
  rintro _ ⟨⟨theta', phi'⟩, hfeas, rfl⟩
  exact h.ge_of_feasible hfeas

/-- The extended max Russell graph measure efficiency score $\hat{F}(x, y; T)$, defined as the
supremum of `rgmObjective` over all `IsExtMaxRgmFeasible` gauge pairs $(\theta, \phi)$. -/
noncomputable def extMaxRgmScore {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  sSup ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
    {tp | IsExtMaxRgmFeasible T p.1 p.2 tp.1 tp.2})

/-- Definitional expansion of `extMaxRgmScore`. -/
theorem extMaxRgmScore_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    extMaxRgmScore T p =
      sSup ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
        {tp | IsExtMaxRgmFeasible T p.1 p.2 tp.1 tp.2}) := by rfl

/-- The image of `rgmObjective` over `IsExtMaxRgmFeasible` is bounded above by $1$. -/
theorem bddAbove_extMaxRgmObjective_image {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    BddAbove ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | IsExtMaxRgmFeasible T x y tp.1 tp.2}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨theta, phi⟩, hfeas, rfl⟩
  exact hfeas.gauge.rgmObjective_le_one

/-- The extended max RGM score $\hat{F}(p; T)$ is always bounded above by $1$. -/
theorem extMaxRgmScore_le_one {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : extMaxRgmScore T p ≤ 1 := by
  rw [extMaxRgmScore_def]
  rcases Set.eq_empty_or_nonempty ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦
      rgmObjective m s tp.1 tp.2) '' {tp | IsExtMaxRgmFeasible T p.1 p.2 tp.1 tp.2}) with
    hemp | hne
  · rw [hemp, Real.sSup_empty]; exact zero_le_one
  · refine csSup_le hne ?_
    rintro _ ⟨⟨theta, phi⟩, hfeas, rfl⟩
    exact hfeas.gauge.rgmObjective_le_one

/-- At any optimal extended max RGM gauge pair $(\theta, \phi)$, `rgmObjective` equals
`extMaxRgmScore`. -/
theorem IsExtMaxRgmOptimal.rgmObjective_eq_extMaxRgmScore {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsExtMaxRgmOptimal T x y theta phi) :
    rgmObjective m s theta phi = extMaxRgmScore T (x, y) :=
  h.isGreatest.csSup_eq.symm

/-- Every `IsExtMaxRgmFeasible` gauge pair satisfies `rgmObjective ≤ extMaxRgmScore`. -/
theorem le_extMaxRgmScore_of_feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsExtMaxRgmFeasible T x y theta phi) :
    rgmObjective m s theta phi ≤ extMaxRgmScore T (x, y) := by
  rw [extMaxRgmScore_def]
  exact le_csSup (bddAbove_extMaxRgmObjective_image T x y) ⟨(theta, phi), h, rfl⟩

/-! ### Output upper bound $\phi^\natural_r$, clamping, and compactness attainment -/

/-- The single-output facet upper bound
$\phi^\natural_r = \min_l \frac{v^l \cdot x - \sum_{q \ne r} u^l_q y_q - \sigma^l}{u^l_r y_r}$
for a facet presentation `F` with $L > 0$ facets. -/
noncomputable def outputUpperBound {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (hL : 0 < F.numFacets)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  let hne : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  Finset.univ.inf' hne fun l ↦
    (F.inputNormal l ⬝ᵥ x - (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) -
      F.intercept l) / (F.outputNormal l r * y r)

/-- Definitional expansion of `outputUpperBound`. -/
theorem outputUpperBound_def {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (hL : 0 < F.numFacets)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    outputUpperBound F hL x y r =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun l ↦
        (F.inputNormal l ⬝ᵥ x - (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) -
          F.intercept l) / (F.outputNormal l r * y r) := by rfl

/-- Each facet ratio bounds `outputUpperBound` from above. -/
theorem outputUpperBound_le_facet {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (hL : 0 < F.numFacets)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) (l : Fin F.numFacets) :
    outputUpperBound F hL x y r ≤
      (F.inputNormal l ⬝ᵥ x - (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) -
        F.intercept l) / (F.outputNormal l r * y r) := by
  have hl : l ∈ (Finset.univ : Finset (Fin F.numFacets)) := Finset.mem_univ l
  rw [outputUpperBound_def]
  exact Finset.inf'_le _ hl

/-- Lower-bound criterion for `outputUpperBound`. -/
theorem le_outputUpperBound_iff {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (hL : 0 < F.numFacets)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) (c : ℝ) :
    c ≤ outputUpperBound F hL x y r ↔
      ∀ l : Fin F.numFacets, c ≤
        (F.inputNormal l ⬝ᵥ x - (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) -
          F.intercept l) / (F.outputNormal l r * y r) := by
  have hne : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  change c ≤ Finset.univ.inf' hne _ ↔ _
  rw [Finset.le_inf'_iff]
  simp

private lemma dotProduct_hadamard_update_onesVec {s : ℕ} (u y : Fin s → ℝ) (r : Fin s)
    (phi_r : ℝ) :
    u ⬝ᵥ hadamard (Function.update (onesVec s) r phi_r) y =
      u r * (phi_r * y r) + (Finset.univ.erase r).sum (fun q ↦ u q * y q) := by
  classical
  simp only [dotProduct, hadamard_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun q ↦ u q * (Function.update (onesVec s) r phi_r q *
    y q)) (Finset.mem_univ r)]
  rw [Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun q hq ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hq).1, onesVec_apply, one_mul]

/-- When $(x, y) \in P$, all output normals are strictly positive, and $r \in I^+(y)$, the
single-output upper bound satisfies $1 \le \phi^\natural_r$. -/
theorem one_le_outputUpperBound {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (hL : 0 < F.numFacets)
    (hu : ∀ l, F.outputNormal l ∈ posOrthant s)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ P) {r : Fin s} (hr : r ∈ posIndices y) :
    1 ≤ outputUpperBound F hL x y r := by
  rw [le_outputUpperBound_iff]
  intro l
  have hden : 0 < F.outputNormal l r * y r :=
    mul_pos (mem_posOrthant_iff.mp (hu l) r) (mem_posIndices_iff.mp hr)
  rw [le_div_iff₀ hden, one_mul]
  have heval := F.eval_nonneg hxy l
  have hsplit : F.outputNormal l ⬝ᵥ y =
      F.outputNormal l r * y r + (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) := by
    simp only [dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun q ↦ F.outputNormal l q * y q)
      (Finset.mem_univ r)).symm
  linarith

/-- For $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ and $r \in I^+(y)$ under
$\partial^s(P) = \partial^w(P)$, the single-output expansion
$(\bm{1}_m, \mathrm{update}\,\bm{1}_s\,r\,\phi^\natural_r)$ is `IsExtMaxRgmFeasible`. -/
theorem outputUpperBound_feasible {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (hL : 0 < F.numFacets)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {r : Fin s} (hr : r ∈ posIndices y) :
    IsExtMaxRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y
      (onesVec m) (Function.update (onesVec s) r (outputUpperBound F hL x y r)) := by
  classical
  obtain ⟨hPxy, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hs_pos : 0 < s := r.pos
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m hs_pos) ⟨(x, y), hPxy⟩).mp hFront
  have hu : ∀ l, F.outputNormal l ∈ posOrthant s := fun l ↦ (hnorm l).2
  have h1le : 1 ≤ outputUpperBound F hL x y r := one_le_outputUpperBound F hL hu hPxy hr
  let phi0 : Fin s → ℝ := Function.update (onesVec s) r (outputUpperBound F hL x y r)
  have hgauge : IsRgmGauge (onesVec m) phi0 := isRgmGauge_iff.mpr
    ⟨fun _ ↦ ⟨by simp, by simp⟩, fun q ↦ by
      dsimp only [phi0]; rw [Function.update_apply]; split_ifs
      · exact h1le
      · simp⟩
  have hslack : ∀ l : Fin F.numFacets,
      0 ≤ F.inputNormal l ⬝ᵥ hadamard (onesVec m) x -
        F.outputNormal l ⬝ᵥ hadamard phi0 y - F.intercept l := fun l ↦ by
    have hden : 0 < F.outputNormal l r * y r :=
      mul_pos (mem_posOrthant_iff.mp (hu l) r) (mem_posIndices_iff.mp hr)
    have hinf := (le_div_iff₀ hden).mp (outputUpperBound_le_facet F hL x y r l)
    rw [hadamard_onesVec_left, dotProduct_hadamard_update_onesVec]
    linarith
  have hTmem : (hadamard (onesVec m) x, hadamard phi0 y) ∈ vrsTradeOffPPS X Y Rminus Rplus :=
    mem_vrsTradeOffPPS_iff.mpr ⟨F.mem_iff.mpr hslack, by simpa using hx_nn,
      hadamard_mem_nonnegNonzero_of_posOrthant_left hgauge.phi_mem_posOrthant hy_nz⟩
  have hne_univ : (Finset.univ : Finset (Fin F.numFacets)).Nonempty :=
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  obtain ⟨lbar, _, hlbar⟩ := Finset.exists_mem_eq_inf' hne_univ
    fun l ↦ (F.inputNormal l ⬝ᵥ x - (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) -
      F.intercept l) / (F.outputNormal l r * y r)
  have hden_bar : 0 < F.outputNormal lbar r * y r :=
    mul_pos (mem_posOrthant_iff.mp (hu lbar) r) (mem_posIndices_iff.mp hr)
  have hactive : F.inputNormal lbar ⬝ᵥ hadamard (onesVec m) x -
      F.outputNormal lbar ⬝ᵥ hadamard phi0 y - F.intercept lbar = 0 := by
    have hmul : outputUpperBound F hL x y r * (F.outputNormal lbar r * y r) =
        F.inputNormal lbar ⬝ᵥ x -
          (Finset.univ.erase r).sum (fun q ↦ F.outputNormal lbar q * y q) - F.intercept lbar := by
      change (Finset.univ.inf' hne_univ _) * _ = _
      rw [hlbar, div_mul_cancel₀ _ hden_bar.ne']
    rw [hadamard_onesVec_left, dotProduct_hadamard_update_onesVec]
    linarith
  exact isExtMaxRgmFeasible_iff.mpr
    ⟨(mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hTmem).mpr ⟨lbar, hactive⟩, hgauge⟩

/-- Any gauge pair $(\theta, \phi)$ with $\theta \le \bm{1}_m$, $\bm{1}_s \le \phi$, and
$(\theta \otimes x, \phi \otimes y) \in P$ satisfies $\phi_r \le \phi^\natural_r$ for every
$r \in I^+(y)$. -/
theorem le_outputUpperBound_of_feasible {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (hL : 0 < F.numFacets)
    (hu : ∀ l, F.outputNormal l ∈ posOrthant s)
    {x : Fin m → ℝ} (hx : x ∈ nonnegOrthant m)
    {y : Fin s → ℝ} (hy : y ∈ nonnegOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hmem : (hadamard theta x, hadamard phi y) ∈ polyhedralPPS X Y Rminus Rplus)
    (htheta : theta ≤ onesVec m) (hphi : onesVec s ≤ phi)
    {r : Fin s} (hr : r ∈ posIndices y) :
    phi r ≤ outputUpperBound F hL x y r := by
  rw [le_outputUpperBound_iff]
  intro l
  have hden : 0 < F.outputNormal l r * y r :=
    mul_pos (mem_posOrthant_iff.mp (hu l) r) (mem_posIndices_iff.mp hr)
  rw [le_div_iff₀ hden]
  have heval := F.eval_nonneg hmem l
  have hvin : F.inputNormal l ⬝ᵥ hadamard theta x ≤ F.inputNormal l ⬝ᵥ x := by
    simp only [dotProduct, hadamard_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (mem_nonnegOrthant_iff.mp hx i) (by simpa using htheta i))
      (mem_nonnegOrthant_iff.mp (F.normal_nonneg l).1 i)
  have hvout : F.outputNormal l r * (phi r * y r) +
      (Finset.univ.erase r).sum (fun q ↦ F.outputNormal l q * y q) ≤
      F.outputNormal l ⬝ᵥ hadamard phi y := by
    simp only [dotProduct, hadamard_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun q ↦ F.outputNormal l q * (phi q * y q))
      (Finset.mem_univ r)]
    refine add_le_add le_rfl (Finset.sum_le_sum fun q _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mem_nonnegOrthant_iff.mp hy q) (by simpa using hphi q))
      (mem_nonnegOrthant_iff.mp (posOrthant_subset_nonnegOrthant s (hu l)) q)
  linarith

/-- Clamping operator on gauge vectors: keeps `g k` where `0 < z k` and sets `1` elsewhere. -/
noncomputable def clampGauge {d : ℕ} (z g : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ if 0 < z k then g k else 1

/-- Definitional expansion of `clampGauge`. -/
theorem clampGauge_def {d : ℕ} (z g : Fin d → ℝ) :
    clampGauge z g = fun k ↦ if 0 < z k then g k else 1 := by rfl

@[simp]
theorem clampGauge_of_pos {d : ℕ} {z : Fin d → ℝ} (g : Fin d → ℝ) {k : Fin d} (hk : 0 < z k) :
    clampGauge z g k = g k := by
  simp [clampGauge_def, hk]

/-- Outside `posIndices z`, `clampGauge z g` evaluates to `1`. -/
theorem clampGauge_of_notMem_posIndices {d : ℕ} {z : Fin d → ℝ} (g : Fin d → ℝ) {k : Fin d}
    (hk : k ∉ posIndices z) : clampGauge z g k = 1 := by
  rw [mem_posIndices_iff] at hk
  simp [clampGauge_def, hk]

/-- Inside `posIndices z`, `clampGauge z g` evaluates to `g k`. -/
theorem clampGauge_of_mem_posIndices {d : ℕ} {z : Fin d → ℝ} (g : Fin d → ℝ) {k : Fin d}
    (hk : k ∈ posIndices z) : clampGauge z g k = g k :=
  clampGauge_of_pos g (mem_posIndices_iff.mp hk)

/-- For $z \in \mathbb{R}^d_+$, clamping `g` outside `posIndices z` leaves `hadamard g z`
unchanged. -/
theorem hadamard_clampGauge {d : ℕ} {z : Fin d → ℝ} (hz : z ∈ nonnegOrthant d) (g : Fin d → ℝ) :
    hadamard (clampGauge z g) z = hadamard g z := funext fun k ↦ by
  simp only [hadamard_apply, clampGauge_def]
  split_ifs with hk
  · rfl
  · have hzk : z k = 0 := le_antisymm (not_lt.mp hk) (mem_nonnegOrthant_iff.mp hz k)
    simp [hzk]

/-- Clamping gauge coordinates outside $I^+(x)$ and $I^+(y)$ to $1$ preserves
`IsExtMaxRgmFeasible` and weakly increases `rgmObjective`. -/
theorem IsExtMaxRgmFeasible.clamp {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} (hx : x ∈ nonnegOrthant m) {y : Fin s → ℝ} (hy : y ∈ nonnegOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (hfeas : IsExtMaxRgmFeasible T x y theta phi) :
    IsExtMaxRgmFeasible T x y (clampGauge x theta) (clampGauge y phi) ∧
      (∀ i ∉ posIndices x, clampGauge x theta i = 1) ∧
      (∀ r ∉ posIndices y, clampGauge y phi r = 1) ∧
      rgmObjective m s theta phi ≤ rgmObjective m s (clampGauge x theta) (clampGauge y phi) := by
  have hgauge' : IsRgmGauge (clampGauge x theta) (clampGauge y phi) := isRgmGauge_iff.mpr
    ⟨fun i ↦ by rw [clampGauge_def]; dsimp only; split_ifs
                · exact ⟨hfeas.gauge.theta_nonneg i, hfeas.gauge.theta_le_one i⟩
                · exact ⟨zero_le_one, le_rfl⟩,
     fun r ↦ by rw [clampGauge_def]; dsimp only; split_ifs
                · exact hfeas.gauge.one_le_phi r
                · exact le_rfl⟩
  have hobj : rgmObjective m s theta phi ≤
      rgmObjective m s (clampGauge x theta) (clampGauge y phi) := by
    rw [rgmObjective_def, rgmObjective_def]
    refine div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_le_sum fun r _ ↦ ?_)) (by positivity)
    · rw [clampGauge_def]; dsimp only; split_ifs
      · exact le_rfl
      · exact hfeas.gauge.theta_le_one i
    · rw [clampGauge_def]; dsimp only; split_ifs
      · exact le_rfl
      · rw [inv_one]; exact hfeas.gauge.inv_phi_le_one r
  refine ⟨isExtMaxRgmFeasible_iff.mpr ⟨?_, hgauge'⟩,
    fun _ hi ↦ clampGauge_of_notMem_posIndices theta hi,
    fun _ hr ↦ clampGauge_of_notMem_posIndices phi hr, hobj⟩
  rw [hadamard_clampGauge hx, hadamard_clampGauge hy]
  exact hfeas.mem_strongEffFrontier

private lemma continuous_hadamard_dot {d : ℕ} (w z : Fin d → ℝ) :
    Continuous (fun a : Fin d → ℝ ↦ w ⬝ᵥ hadamard a z) := by
  have heq : (fun a : Fin d → ℝ ↦ w ⬝ᵥ hadamard a z) = fun a ↦ ∑ k, w k * (a k * z k) := by
    ext a; simp [dotProduct]
  rw [heq]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_apply k).mul continuous_const)

private lemma continuousOn_rgmObj {m s : ℕ} {S : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (hS : ∀ tp ∈ S, ∀ r, tp.2 r ≠ 0) :
    ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) S := by
  have hth : ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ i, tp.1 i) S :=
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_fst).continuousOn
  have hph : ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ r, (tp.2 r)⁻¹) S :=
    continuousOn_finsetSum _ fun r _ ↦
      (((continuous_apply r).comp continuous_snd).continuousOn).inv₀ fun tp htp ↦ hS tp htp r
  have heq : (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) =
      fun tp ↦ ((∑ i, tp.1 i) + ∑ r, (tp.2 r)⁻¹) / (m + s : ℝ) := by
    ext tp; rw [rgmObjective_def]
  rw [heq]; exact (hth.add hph).div_const _

/-- Existence of an optimal solution to the extended max RGM problem for every
$(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ under $P \ne \mathrm{univ}$ and
$\partial^s(P) = \partial^w(P)$. -/
theorem exists_isExtMaxRgmOptimal {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    ∃ theta phi, IsExtMaxRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi := by
  classical
  let F := polyhedralFacets X Y Rminus Rplus
  have hL : 0 < F.numFacets := F.numFacets_pos_iff_ne_univ.mpr hP
  obtain ⟨hPxy, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos)
    (polyhedralPPS_nonempty X Y Rminus Rplus)).mp hFront
  have hu : ∀ l, F.outputNormal l ∈ posOrthant s := fun l ↦ (hnorm l).2
  let T := vrsTradeOffPPS X Y Rminus Rplus
  let thetaLo : Fin m → ℝ := fun i ↦ if i ∈ posIndices x then 0 else 1
  let phiHi : Fin s → ℝ := fun r ↦ if r ∈ posIndices y then outputUpperBound F hL x y r else 1
  let slack : Fin F.numFacets → (Fin m → ℝ) × (Fin s → ℝ) → ℝ := fun l tp ↦
    F.inputNormal l ⬝ᵥ hadamard tp.1 x - F.outputNormal l ⬝ᵥ hadamard tp.2 y - F.intercept l
  let Kbox : Set ((Fin m → ℝ) × (Fin s → ℝ)) := Set.Icc (thetaLo, onesVec s) (onesVec m, phiHi)
  let Kpos : Set ((Fin m → ℝ) × (Fin s → ℝ)) := ⋂ l : Fin F.numFacets, {tp | 0 ≤ slack l tp}
  let Kact : Set ((Fin m → ℝ) × (Fin s → ℝ)) := ⋃ l : Fin F.numFacets, {tp | slack l tp = 0}
  let Kset : Set ((Fin m → ℝ) × (Fin s → ℝ)) := Kbox ∩ (Kpos ∩ Kact)
  have hK_feas : ∀ tp ∈ Kset, IsExtMaxRgmFeasible T x y tp.1 tp.2 := by
    rintro ⟨theta, phi⟩ ⟨⟨⟨hth_lo, hph_lo⟩, ⟨hth_hi, _⟩⟩, hsl, hact⟩
    have hg : IsRgmGauge theta phi := isRgmGauge_iff.mpr
      ⟨fun i ↦ ⟨(by
          have hi : (if i ∈ posIndices x then (0 : ℝ) else 1) ≤ theta i := hth_lo i
          split_ifs at hi <;> linarith), by simpa using hth_hi i⟩,
       fun r ↦ by simpa using hph_lo r⟩
    have hT : (hadamard theta x, hadamard phi y) ∈ T := mem_vrsTradeOffPPS_iff.mpr
      ⟨F.mem_iff.mpr fun l ↦ Set.mem_iInter.mp hsl l,
        hadamard_mem_nonnegOrthant hg.theta_mem_nonnegOrthant hx_nn,
        hadamard_mem_nonnegNonzero_of_posOrthant_left hg.phi_mem_posOrthant hy_nz⟩
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hact
    exact isExtMaxRgmFeasible_iff.mpr
      ⟨(mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hT).mpr ⟨l, hl⟩, hg⟩
  have hK_ne : Kset.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := (posIndices_nonempty_iff_mem_nonnegNonzero
      (nonnegNonzero_subset_nonnegOrthant s hy_nz)).mpr hy_nz
    let phi₀ := Function.update (onesVec s) r₀ (outputUpperBound F hL x y r₀)
    have hfeas₀ := outputUpperBound_feasible F hL hFront hxy hr₀
    have hT₀ := strongEffFrontier_subset _ hfeas₀.mem_strongEffFrontier
    obtain ⟨l₀, hl₀⟩ :=
      (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hT₀).mp hfeas₀.mem_strongEffFrontier
    refine ⟨(onesVec m, phi₀), ⟨⟨?_, ?_⟩, ⟨le_rfl, ?_⟩⟩,
      Set.mem_iInter.mpr fun l ↦ F.eval_nonneg (mem_vrsTradeOffPPS_iff.mp hT₀).1 l,
      Set.mem_iUnion.mpr ⟨l₀, hl₀⟩⟩
    · intro i; dsimp only [thetaLo]; rw [onesVec_apply]; split_ifs <;> norm_num
    · intro r; simpa using hfeas₀.gauge.one_le_phi r
    · intro r; dsimp only [phi₀, phiHi]; rw [Function.update_apply]
      by_cases h1 : r = r₀
      · subst h1; simp [hr₀]
      · simp only [h1, ↓reduceIte, onesVec_apply]
        split_ifs with h2
        · exact one_le_outputUpperBound F hL hu hPxy h2
        · exact le_rfl
  have hslack_cont : ∀ l, Continuous (slack l) := fun l ↦
    (((continuous_hadamard_dot (F.inputNormal l) x).comp continuous_fst).sub
      ((continuous_hadamard_dot (F.outputNormal l) y).comp continuous_snd)).sub continuous_const
  have hKpos_closed : IsClosed Kpos :=
    isClosed_iInter fun l ↦ isClosed_le continuous_const (hslack_cont l)
  have hKact_closed : IsClosed Kact :=
    isClosed_iUnion_of_finite fun l ↦ isClosed_eq (hslack_cont l) continuous_const
  have hK_closed : IsClosed Kset := isClosed_Icc.inter (hKpos_closed.inter hKact_closed)
  have hcomp : IsCompact Kset := isCompact_Icc.of_isClosed_subset hK_closed Set.inter_subset_left
  obtain ⟨⟨theta, phi⟩, hmem, hmax⟩ := hcomp.exists_isMaxOn hK_ne
    (continuousOn_rgmObj fun tp htp r ↦ ((hK_feas tp htp).gauge.phi_pos r).ne')
  refine ⟨theta, phi, isExtMaxRgmOptimal_iff.mpr ⟨hK_feas _ hmem, fun theta0 phi0 hfeas0 ↦ ?_⟩⟩
  obtain ⟨hfeas', hcx', hcy', hobj'⟩ := hfeas0.clamp hx_nn
    (nonnegNonzero_subset_nonnegOrthant s hy_nz)
  have hT' := strongEffFrontier_subset _ hfeas'.mem_strongEffFrontier
  obtain ⟨l', hl'⟩ :=
    (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hT').mp hfeas'.mem_strongEffFrontier
  have hmem' : (clampGauge x theta0, clampGauge y phi0) ∈ Kset := by
    refine ⟨⟨⟨fun i ↦ ?_, fun r ↦ by simpa using hfeas'.gauge.one_le_phi r⟩,
      ⟨fun i ↦ by simpa using hfeas'.gauge.theta_le_one i, fun r ↦ ?_⟩⟩,
      Set.mem_iInter.mpr fun l ↦ F.eval_nonneg (mem_vrsTradeOffPPS_iff.mp hT').1 l,
      Set.mem_iUnion.mpr ⟨l', hl'⟩⟩
    · dsimp only [thetaLo]; split_ifs with hi
      · exact hfeas'.gauge.theta_nonneg i
      · exact (hcx' i hi).ge
    · dsimp only [phiHi]; split_ifs with hr
      · rw [clampGauge_of_mem_posIndices phi0 hr]
        exact le_outputUpperBound_of_feasible F hL hu hx_nn
          (nonnegNonzero_subset_nonnegOrthant s hy_nz)
          (mem_vrsTradeOffPPS_iff.mp (strongEffFrontier_subset _ hfeas0.mem_strongEffFrontier)).1
          (fun j ↦ by simpa using hfeas0.gauge.theta_le_one j)
          (fun q ↦ by simpa using hfeas0.gauge.one_le_phi q) hr
      · exact (hcy' r hr).le
  exact hobj'.trans (isMaxOn_iff.mp hmax _ hmem')

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the extended max RGM score
satisfies the strict lower bound $1 - \frac{1}{m + s} < \hat{F}(x, y; T_{\mathrm{VRS\text{-}TO}})$
for all $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$. -/
theorem one_sub_inv_dim_lt_extMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    1 - 1 / (m + s : ℝ) < extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) := by
  classical
  let F := polyhedralFacets X Y Rminus Rplus
  have hL : 0 < F.numFacets := F.numFacets_pos_iff_ne_univ.mpr hP
  obtain ⟨hPxy, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  obtain ⟨r₀, hr₀⟩ := (posIndices_nonempty_iff_mem_nonnegNonzero
    (nonnegNonzero_subset_nonnegOrthant s hy_nz)).mpr hy_nz
  have hs_pos : 0 < s := r₀.pos
  have hms_pos : (0 : ℝ) < (m + s : ℝ) := by exact_mod_cast Nat.add_pos_right m hs_pos
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m hs_pos) (polyhedralPPS_nonempty X Y Rminus Rplus)).mp hFront
  have h1le : 1 ≤ outputUpperBound F hL x y r₀ :=
    one_le_outputUpperBound F hL (fun l ↦ (hnorm l).2) hPxy hr₀
  let phi0 : Fin s → ℝ := Function.update (onesVec s) r₀ (outputUpperBound F hL x y r₀)
  have hfeas := outputUpperBound_feasible F hL hFront hxy hr₀
  have hinv_pos : 0 < (outputUpperBound F hL x y r₀)⁻¹ := inv_pos.mpr (by linarith)
  have hsum_ph : ∑ r : Fin s, (phi0 r)⁻¹ = ((s : ℝ) - 1) + (outputUpperBound F hL x y r₀)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (phi0 r)⁻¹) (Finset.mem_univ r₀)]
    have her : (Finset.univ.erase r₀).sum (fun r ↦ (phi0 r)⁻¹) = (s : ℝ) - 1 := by
      have heq : (Finset.univ.erase r₀).sum (fun r ↦ (phi0 r)⁻¹) =
          (Finset.univ.erase r₀).sum (fun _ ↦ (1 : ℝ)) :=
        Finset.sum_congr rfl fun r hr ↦ by
          simp [phi0, Function.update_of_ne (Finset.mem_erase.mp hr).1]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt hs_pos)]
      norm_num
    rw [her, show phi0 r₀ = outputUpperBound F hL x y r₀ from Function.update_self _ _ _]; ring
  have hobj : rgmObjective m s (onesVec m) phi0 =
      ((m + s : ℝ) - 1 + (outputUpperBound F hL x y r₀)⁻¹) / (m + s : ℝ) := by
    rw [rgmObjective_def, show ∑ i : Fin m, onesVec m i = (m : ℝ) by simp, hsum_ph]; ring_nf
  have hlt : 1 - 1 / (m + s : ℝ) < rgmObjective m s (onesVec m) phi0 := by
    rw [hobj, show 1 - 1 / (m + s : ℝ) = ((m + s : ℝ) - 1) / (m + s : ℝ) by
      field_simp [hms_pos.ne']]
    exact div_lt_div_of_pos_right (by linarith) hms_pos
  exact hlt.trans_le (le_extMaxRgmScore_of_feasible hfeas)

/-- For $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ under $P \ne \mathrm{univ}$ and
$\partial^s(P) = \partial^w(P)$, the attained extended max RGM score is at most $1$. -/
theorem extMaxRgmScore_le_one_of_mem {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) ≤ 1 := by
  obtain ⟨theta, phi, hopt⟩ := exists_isExtMaxRgmOptimal hP hFront hxy
  rw [← hopt.rgmObjective_eq_extMaxRgmScore]
  exact hopt.feasible.gauge.rgmObjective_le_one

/-! ### Positivity of optimal input contractions and no-free-lunch targets -/

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, every optimal extended max
RGM gauge pair satisfies $\bm{\theta}^* \in \mathbb{R}^m_{++}$ and $\theta^*_i x_i > 0$ for all
$i \in I^+(\bm{x})$. -/
theorem IsExtMaxRgmOptimal.theta_mem_posOrthant_and_pos {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsExtMaxRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi) :
    theta ∈ posOrthant m ∧ ∀ i ∈ posIndices x, 0 < theta i * x i := by
  have hlt := one_sub_inv_dim_lt_extMaxRgmScore hP hFront hxy
  rw [← hopt.rgmObjective_eq_extMaxRgmScore, rgmObjective_def] at hlt
  obtain ⟨_, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  have hms_pos : (0 : ℝ) < (m + s : ℝ) := by exact_mod_cast Nat.add_pos_right m hs_pos
  have hsum_gt : (m + s : ℝ) - 1 < (∑ i, theta i) + ∑ r, (phi r)⁻¹ := by
    have heq : 1 - 1 / (m + s : ℝ) = ((m + s : ℝ) - 1) / (m + s : ℝ) := by
      field_simp [hms_pos.ne']
    rw [heq] at hlt
    exact (div_lt_div_iff_of_pos_right hms_pos).mp hlt
  have hth_pos : theta ∈ posOrthant m := mem_posOrthant_iff.mpr fun i ↦ by
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt i.pos
    have hsum_rest : (Finset.univ.erase i).sum theta ≤ (m : ℝ) - 1 := by
      have hle := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ ↦
        hopt.feasible.gauge.theta_le_one j
      simpa [Finset.card_erase_of_mem (Finset.mem_univ i),
        Nat.cast_sub hm_pos] using hle
    have hsum_split : ∑ j : Fin m, theta j = theta i + (Finset.univ.erase i).sum theta :=
      (Finset.add_sum_erase Finset.univ theta (Finset.mem_univ i)).symm
    have hsum_ph : ∑ r : Fin s, (phi r)⁻¹ ≤ (s : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun r _ ↦
        hopt.feasible.gauge.inv_phi_le_one r
    linarith
  exact ⟨hth_pos, fun i hi ↦ mul_pos (mem_posOrthant_iff.mp hth_pos i) (mem_posIndices_iff.mp hi)⟩

/-- Whenever $x \in \bar{\mathbb{R}}^m_+$, every optimal extended max RGM input projection
satisfies $\bm{\theta}^* \otimes \bm{x} \in \bar{\mathbb{R}}^m_+$, avoiding free lunch targets. -/
theorem IsExtMaxRgmOptimal.hadamard_theta_mem_nonnegNonzero {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    (hx : x ∈ nonnegNonzero m) {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsExtMaxRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi) :
    hadamard theta x ∈ nonnegNonzero m :=
  hadamard_mem_nonnegNonzero_of_posOrthant_left
    (hopt.theta_mem_posOrthant_and_pos hP hFront hxy).1 hx

end Papers.arxiv_2605_05860
