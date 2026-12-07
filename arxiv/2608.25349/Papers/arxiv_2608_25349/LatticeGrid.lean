module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs
public import Papers.arxiv_2608_25349.SL2Dynamics

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Dani Correspondence, Uniform Lattice Minimum, and Grid Basis Decomposition

Formalization of Lemma 3.1 (`\label{lem:dani}`), Lemma 3.2 (`\label{lem:lattice-minimum}`),
initial-state compactness/avoidance bounds, and unimodular grid coordinate decomposition from
Section 3 (`\label{sec:grids}`) of Mumtaz Hussain and David Simmons,
*Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`).

## Main declarations

- `homLattice_flow_mem_inHomCompact`, `inhomGrid_flow_mem_inGridAvoidance`
- `lemma_dani_homogeneous`, `lemma_dani_homogeneous_isCompact_closure`
- `lemma_dani_inhomogeneous`, `lemma_dani_inhomogeneous_circle`,
  `lemma_dani_inhomogeneous_of_gridAvoidance`, `not_dani_inhomogeneous_zero`,
  `not_dani_inhomogeneous_one_sided`
- `lemma_lattice_minimum`
- `isPrimitiveLatticeVec_of_wedge2_eq_one`, `exists_grid_basis_coords`

## Source correspondence

- Subsection 3.1 (`arXiv:2608.25349`): Lemma 3.1 (`\label{lem:dani}`) and Lemma 3.2
  (`\label{lem:lattice-minimum}`).

## Formalization notes

- Lemma 1 (`\label{lem:dani}`, inhomogeneous part): the full grid
  $\Lambda_x^\gamma = \{(p + \gamma - q x, q) : p, q \in \mathbb{Z}\}$ includes both $q = 0$
  and negative $q < 0$, so $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all $t \ge T_0$
  requires BOTH $\gamma \notin \mathbb{Z}$ (otherwise $(0, 0) \in g_t \Lambda_x^0$, see
  `not_dani_inhomogeneous_zero`) AND the symmetric condition
  $x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ (for $x = \sqrt{2}$ and
  $\gamma = 1 - \sqrt{2} \notin \mathbb{Z}$, $x \in \mathbf{Bad}^\gamma$ yet
  $(0, -1) \in \Lambda_x^\gamma$ so $g_t \Lambda_x^\gamma$ accumulates at $0$, see
  `not_dani_inhomogeneous_one_sided`). The exact equivalence `lemma_dani_inhomogeneous`
  characterizes avoidance of $g_t \Lambda_x^\gamma$ as
  $x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ for $\gamma \notin \mathbb{Z}$, while
  the direction used in the main proof (`lemma_dani_inhomogeneous_of_gridAvoidance`:
  $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for $t \ge T_0 \implies
  x \in \mathbf{Bad}^\gamma$) holds unconditionally for all $\gamma \in \mathbb{R}$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### Initial Compactness and Avoidance Bounds -/

section InitialStates

private lemma diagFlow_homLattice_vec {x₀ t₀ : ℝ} {v : Fin 2 → ℝ}
    (hv : memLattice (diagFlow t₀ • homLattice x₀) v) :
    ∃ p q : ℤ,
      v = vec2 (Real.exp t₀ * ((p : ℝ) - (q : ℝ) * x₀)) (Real.exp (-t₀) * (q : ℝ)) := by
  rw [memLattice_smul_iff_inv, memLattice_homLattice_iff] at hv
  obtain ⟨p, q, hpq⟩ := hv
  refine ⟨p, q, ?_⟩
  have hmul := congrArg (diagFlow t₀).1.mulVec hpq
  rw [sl2_mulVec_inv, diagFlow_mulVec, vec2_zero, vec2_one] at hmul; exact hmul.symm

private lemma diagFlow_inhomGrid_vec {x₀ γ t₀ : ℝ} {v : Fin 2 → ℝ}
    (hv : memGrid (diagFlow t₀ • inhomGrid x₀ γ) v) :
    ∃ p q : ℤ,
      v = vec2 (Real.exp t₀ * ((p : ℝ) + γ - (q : ℝ) * x₀)) (Real.exp (-t₀) * (q : ℝ)) := by
  rw [memGrid_smul_iff_inv, memGrid_inhomGrid_iff] at hv
  obtain ⟨p, q, hpq⟩ := hv
  refine ⟨p, q, ?_⟩
  have hmul := congrArg (diagFlow t₀).1.mulVec hpq
  rw [sl2_mulVec_inv, diagFlow_mulVec, vec2_zero, vec2_one] at hmul; exact hmul.symm

private lemma memGrid_diagFlow_inhomGrid (x γ t : ℝ) (p q : ℤ) :
    memGrid (diagFlow t • inhomGrid x γ)
      (vec2 (Real.exp t * ((p : ℝ) + γ - (q : ℝ) * x)) (Real.exp (-t) * (q : ℝ))) := by
  rw [memGrid_smul_iff_inv, memGrid_inhomGrid_iff]
  refine ⟨p, q, ?_⟩
  rw [← diagFlow_neg, diagFlow_mulVec]
  ext i; fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]

private lemma memLattice_diagFlow_homLattice (x t : ℝ) (p q : ℤ) :
    memLattice (diagFlow t • homLattice x)
      (vec2 (Real.exp t * ((p : ℝ) - (q : ℝ) * x)) (Real.exp (-t) * (q : ℝ))) := by
  rw [memLattice_smul_iff_inv, memLattice_homLattice_iff]
  refine ⟨p, q, ?_⟩
  rw [← diagFlow_neg, diagFlow_mulVec]
  ext i; fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]

/-- Every diagonal-flow translate $g_{t_0} \Lambda_{x_0}$ belongs to $\mathcal{K}_{\delta_0}$ with
$\delta_0 = \min(e^{t_0}, e^{-t_0}) > 0$. -/
theorem homLattice_flow_mem_inHomCompact (x₀ t₀ : ℝ) :
    (diagFlow t₀ • homLattice x₀) ∈ InHomCompact (min (Real.exp t₀) (Real.exp (-t₀))) := by
  refine mem_inHomCompact_iff.mpr fun v hv hv0 ↦ ?_
  obtain ⟨p, q, rfl⟩ := diagFlow_homLattice_vec hv
  rw [norm_vec2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t₀), abs_of_pos (Real.exp_pos (-t₀))]
  by_cases hq : q = 0
  · have hp : p ≠ 0 := fun hp0 ↦ hv0 (by rw [hp0, hq]; simp)
    have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
    have hleft : Real.exp t₀ ≤ Real.exp t₀ * |(p : ℝ) - (q : ℝ) * x₀| := by
      rw [hq]; simp only [Int.cast_zero, zero_mul, sub_zero]; nlinarith [Real.exp_pos t₀]
    exact (min_le_left _ _).trans (hleft.trans (le_max_left _ _))
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    exact (min_le_right _ _).trans
      ((by nlinarith [Real.exp_pos (-t₀)] : Real.exp (-t₀) ≤ Real.exp (-t₀) * |(q : ℝ)|).trans
        (le_max_right _ _))

/-- Every diagonal-flow translate $g_{t_0} \Lambda_{x_0}^\gamma$ belongs to
$\mathcal{F}_{\delta'_0}$ with $\delta'_0 = \min(e^{t_0} \|\gamma\|_{\mathbb{Z}}, e^{-t_0})$,
which is strictly positive whenever $\gamma \notin \mathbb{Z}$. -/
theorem inhomGrid_flow_mem_inGridAvoidance (x₀ γ t₀ : ℝ) :
    (diagFlow t₀ • inhomGrid x₀ γ) ∈
      InGridAvoidance (min (Real.exp t₀ * Real.distInt γ) (Real.exp (-t₀))) := by
  refine mem_inGridAvoidance_iff.mpr fun v hv ↦ ?_
  obtain ⟨p, q, rfl⟩ := diagFlow_inhomGrid_vec hv
  rw [norm_vec2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t₀), abs_of_pos (Real.exp_pos (-t₀))]
  by_cases hq : q = 0
  · have hdist_γ : Real.distInt γ ≤ |(p : ℝ) + γ - (q : ℝ) * x₀| := by
      rw [hq]; simp only [Int.cast_zero, zero_mul, sub_zero, add_comm (p : ℝ) γ, ← sub_neg_eq_add]
      exact_mod_cast Real.distInt_le_abs_sub_int γ (-p)
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left hdist_γ (Real.exp_pos t₀).le).trans (le_max_left _ _))
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    exact (min_le_right _ _).trans
      ((by nlinarith [Real.exp_pos (-t₀)] : Real.exp (-t₀) ≤ Real.exp (-t₀) * |(q : ℝ)|).trans
        (le_max_right _ _))

end InitialStates

/-! ### Lemma 3.1: Dani Correspondence -/

section DaniCorrespondence

private lemma sqrt_le_max_exp_mul {c a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a * b) :
    Real.sqrt c ≤ max (Real.exp t * a) (Real.exp (-t) * b) := by
  have hprod : c ≤ (Real.exp t * a) * (Real.exp (-t) * b) := by
    have hexp1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc c ≤ a * b := h
      _ = (Real.exp t * Real.exp (-t)) * (a * b) := by rw [hexp1, one_mul]
      _ = (Real.exp t * a) * (Real.exp (-t) * b) := by ring
  rw [Real.sqrt_le_iff]
  refine ⟨le_max_of_le_right (by positivity), hprod.trans ?_⟩
  rcases le_total (Real.exp t * a) (Real.exp (-t) * b) with hab | hba
  · rw [max_eq_right hab, sq]; exact mul_le_mul_of_nonneg_right hab (by positivity)
  · rw [max_eq_left hba, sq]; exact mul_le_mul_of_nonneg_left hba (by positivity)

private lemma cast_natAbs_eq_abs (q : ℤ) : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma mem_inhomBadSet_of_gridAvoidance_aux {x γ : ℝ}
    (havoid : ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      (diagFlow t • inhomGrid x γ) ∈ InGridAvoidance ε) :
    x ∈ inhomBadSet γ := by
  rw [mem_inhomBadSet]
  obtain ⟨ε, hε, T₀, horbit⟩ := havoid
  have hlarge : ∀ q : ℕ, 0 < q → Real.exp T₀ ≤ 2 * (q : ℝ) / ε →
      ε ^ 2 / 2 ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x - γ) := by
    intro q hq hq_large
    let p : ℤ := round ((q : ℝ) * x - γ)
    have hdist : Real.distInt ((q : ℝ) * x - γ) = |(p : ℝ) + γ - (q : ℝ) * x| := by
      rw [Real.distInt_def, abs_sub_comm]; congr 1; ring
    let t : ℝ := Real.log (2 * (q : ℝ) / ε)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hexp_t : Real.exp t = 2 * (q : ℝ) / ε := Real.exp_log (by positivity)
    have hv1 : Real.exp (-t) * (q : ℝ) = ε / 2 := by
      rw [Real.exp_neg, hexp_t, inv_div]; field_simp
    have hnorm := mem_inGridAvoidance_iff.mp
      (horbit t ((Real.le_log_iff_exp_le (by positivity)).mpr hq_large)) _
      (memGrid_diagFlow_inhomGrid x γ t p q)
    rw [Int.cast_natCast, norm_vec2, abs_mul, abs_of_pos (Real.exp_pos t),
      abs_of_pos (by linarith [hv1] : 0 < Real.exp (-t) * (q : ℝ)),
      hv1, hexp_t, ← hdist] at hnorm
    have hfirst : ε ≤ 2 * (q : ℝ) / ε * Real.distInt ((q : ℝ) * x - γ) :=
      (le_max_iff.mp hnorm).elim id fun h2 ↦ by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hε] at hfirst; linarith
  have hpos_each : ∀ q : ℕ, 0 < q → 0 < (q : ℝ) * Real.distInt ((q : ℝ) * x - γ) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    refine mul_pos hq_pos (lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm ?_))
    rw [ne_eq, Real.distInt_eq_zero_iff]; rintro ⟨p, hp⟩
    let t : ℝ := max T₀ (Real.log (2 * (q : ℝ) / ε))
    have hnorm := mem_inGridAvoidance_iff.mp (horbit t (le_max_left _ _)) _
      (memGrid_diagFlow_inhomGrid x γ t p q)
    have hfirst0 : (p : ℝ) + γ - (q : ℝ) * x = 0 := by linarith
    have hexp_ge : 2 * (q : ℝ) / ε ≤ Real.exp t :=
      (Real.log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
    have hsec_le : Real.exp (-t) * (q : ℝ) ≤ ε / 2 := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos t) zero_lt_two]
      have hmul := mul_le_mul_of_nonneg_left hexp_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul; linarith
    rw [Int.cast_natCast, norm_vec2, hfirst0, mul_zero, abs_zero,
      abs_of_pos (by positivity : 0 < Real.exp (-t) * (q : ℝ)),
      max_eq_right (by positivity)] at hnorm
    linarith
  let N : ℕ := Nat.ceil (ε * Real.exp T₀ / 2)
  have hfin : ∃ c₁ > (0 : ℝ), ∀ q ∈ Finset.Icc 1 N,
      c₁ ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x - γ) := by
    induction N with
    | zero => exact ⟨1, zero_lt_one, fun q hq ↦ by simp only [Finset.mem_Icc] at hq; omega⟩
    | succ n ih =>
      obtain ⟨c₁, hc₁, hih⟩ := ih
      refine ⟨min c₁ (((n + 1 : ℕ) : ℝ) * Real.distInt (((n + 1 : ℕ) : ℝ) * x - γ)),
        lt_min hc₁ (hpos_each (n + 1) (Nat.succ_pos n)), fun q hq ↦ ?_⟩
      simp only [Finset.mem_Icc] at hq
      rcases Nat.eq_or_lt_of_le hq.2 with rfl | hlt
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans
          (hih q (Finset.mem_Icc.mpr ⟨hq.1, Nat.lt_succ_iff.mp hlt⟩))
  obtain ⟨c₁, hc₁, hsmall⟩ := hfin
  refine ⟨min (ε ^ 2 / 2) c₁, lt_min (by positivity) hc₁, fun q hq ↦ ?_⟩
  by_cases hqN : q ≤ N
  · exact (min_le_right _ _).trans (hsmall q (Finset.mem_Icc.mpr ⟨hq, hqN⟩))
  · push Not at hqN
    have hceil : ε * Real.exp T₀ / 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hq_gt : (N : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hqN
    exact (min_le_left _ _).trans (hlarge q hq (by rw [le_div_iff₀ hε]; linarith))

/-- **Lemma 3.1 (`\label{lem:dani}`, homogeneous Dani correspondence)**:
$x \in \mathbf{Bad}$ if and only if the forward diagonal orbit $\{g_t \Lambda_x : t \ge 0\}$
remains in a uniform compact locus $\mathcal{K}_\delta$ ($\delta > 0$). -/
theorem lemma_dani_homogeneous (x : ℝ) :
    x ∈ badSet ↔
      ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → (diagFlow t • homLattice x) ∈ InHomCompact δ := by
  rw [mem_badSet]
  constructor
  · rintro ⟨c, hc, hbad⟩
    refine ⟨min 1 (Real.sqrt c), lt_min zero_lt_one (Real.sqrt_pos.mpr hc), fun t ht ↦ ?_⟩
    refine mem_inHomCompact_iff.mpr fun v hv hv0 ↦ ?_
    obtain ⟨p, q, rfl⟩ := diagFlow_homLattice_vec hv
    rw [norm_vec2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t))]
    by_cases hq : q = 0
    · have hp : p ≠ 0 := fun hp0 ↦ hv0 (by rw [hp0, hq]; simp)
      have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
      have hleft : (1 : ℝ) ≤ Real.exp t * |(p : ℝ) - (q : ℝ) * x| := by
        rw [hq]; simp only [Int.cast_zero, zero_mul, sub_zero]; nlinarith [Real.one_le_exp ht]
      exact (min_le_left _ _).trans (hleft.trans (le_max_left _ _))
    · let qNat : ℕ := q.natAbs
      have hq_abs : (qNat : ℝ) = |(q : ℝ)| := cast_natAbs_eq_abs q
      have hdist : Real.distInt ((qNat : ℝ) * x) ≤ |(p : ℝ) - (q : ℝ) * x| := by
        rcases le_or_gt 0 q with hq_nonneg | hq_neg
        · rw [hq_abs, abs_of_nonneg (by exact_mod_cast hq_nonneg), abs_sub_comm]
          exact Real.distInt_le_abs_sub_int ((q : ℝ) * x) p
        · rw [hq_abs, abs_of_neg (by exact_mod_cast hq_neg), ← Real.distInt_neg,
            show -(-(q : ℝ) * x) = (q : ℝ) * x by ring, abs_sub_comm]
          exact Real.distInt_le_abs_sub_int ((q : ℝ) * x) p
      have hc_le : c ≤ |(p : ℝ) - (q : ℝ) * x| * |(q : ℝ)| :=
        calc c ≤ (qNat : ℝ) * Real.distInt ((qNat : ℝ) * x) := hbad qNat (Int.natAbs_pos.mpr hq)
          _ ≤ (qNat : ℝ) * |(p : ℝ) - (q : ℝ) * x| :=
              mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg qNat)
          _ = |(p : ℝ) - (q : ℝ) * x| * |(q : ℝ)| := by rw [hq_abs, mul_comm]
      exact (min_le_right _ _).trans (sqrt_le_max_exp_mul (abs_nonneg _) (abs_nonneg _) hc_le)
  · rintro ⟨δ, hδ, horbit⟩
    refine ⟨min δ (δ ^ 2 / 2), lt_min hδ (by positivity), fun q hq ↦ ?_⟩
    let p : ℤ := round ((q : ℝ) * x)
    have hdist : Real.distInt ((q : ℝ) * x) = |(p : ℝ) - (q : ℝ) * x| := by
      rw [Real.distInt_def, abs_sub_comm]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    by_cases hcase : δ ≤ 2 * (q : ℝ)
    · let t : ℝ := Real.log (2 * (q : ℝ) / δ)
      have hexp_t : Real.exp t = 2 * (q : ℝ) / δ := Real.exp_log (by positivity)
      have hv1 : Real.exp (-t) * (q : ℝ) = δ / 2 := by
        rw [Real.exp_neg, hexp_t, inv_div]; field_simp
      have hv_ne :
          vec2 (Real.exp t * ((p : ℝ) - (q : ℝ) * x)) (Real.exp (-t) * (q : ℝ)) ≠ 0 := fun h0 ↦ by
        have h1 := congr_fun h0 1; simp only [vec2_one, hv1, Pi.zero_apply] at h1; linarith
      have hnorm := mem_inHomCompact_iff.mp
        (horbit t (Real.log_nonneg ((one_le_div hδ).mpr hcase))) _
        (by simpa using memLattice_diagFlow_homLattice x t p q) hv_ne
      rw [norm_vec2, abs_mul, abs_of_pos (Real.exp_pos t),
        abs_of_pos (by linarith [hv1] : 0 < Real.exp (-t) * (q : ℝ)),
        hv1, hexp_t, ← hdist] at hnorm
      have hfirst : δ ≤ 2 * (q : ℝ) / δ * Real.distInt ((q : ℝ) * x) :=
        (le_max_iff.mp hnorm).elim id fun h2 ↦ by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ] at hfirst
      exact (min_le_right _ _).trans (by linarith)
    · push Not at hcase
      have hv_ne : vec2 ((p : ℝ) - (q : ℝ) * x) (q : ℝ) ≠ 0 := fun h0 ↦ by
        have h1 := congr_fun h0 1; simp only [vec2_one, Pi.zero_apply] at h1; linarith
      have hnorm := mem_inHomCompact_iff.mp (horbit 0 le_rfl) _
        (by simpa [diagFlow_zero] using memLattice_diagFlow_homLattice x 0 p q) hv_ne
      rw [norm_vec2, abs_of_pos hq_pos, ← hdist] at hnorm
      have hfirst : δ ≤ Real.distInt ((q : ℝ) * x) :=
        (le_max_iff.mp hnorm).elim id fun h2 ↦ by linarith
      exact (min_le_left _ _).trans (by nlinarith [Real.distInt_nonneg ((q : ℝ) * x)])

/-- **Lemma 3.1 (`\label{lem:dani}`, topological formulation)**:
$x \in \mathbf{Bad}$ if and only if the forward diagonal orbit $\{g_t \Lambda_x : t \ge 0\}$
has compact closure in $X = \mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}_2(\mathbb{Z})$. -/
theorem lemma_dani_homogeneous_isCompact_closure (x : ℝ) :
    x ∈ badSet ↔
      IsCompact (closure ((fun t : ℝ ↦ diagFlow t • homLattice x) '' Set.Ici 0)) := by
  rw [lemma_dani_homogeneous,
    Dynamics.isCompact_closure_iff_exists_pos_le_cosetMinkowskiSystole]
  constructor
  · rintro ⟨δ, hδ, horbit⟩
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ :=
      Dynamics.exists_norm_eq_cosetMinkowskiSystole (diagFlow t • homLattice x)
    rw [← hw_norm]
    have hw_lat : memLattice (diagFlow t • homLattice x) w.ofLp :=
      (memLattice_iff_mem_unimodularLatticeOfCoset _ _).mpr (by simpa using hw_mem)
    have hsup_le_l2 : ‖w.ofLp‖ ≤ ‖w‖ := by
      rw [norm_eq_max_abs, max_le_iff]
      exact ⟨by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0,
        by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1⟩
    exact (mem_inHomCompact_iff.mp (horbit t ht) w.ofLp hw_lat
      (fun h0 ↦ hw_ne (congrArg (WithLp.toLp 2) h0))).trans hsup_le_l2
  · rintro ⟨ε, hε, hsys⟩
    refine ⟨ε / Real.sqrt 2, div_pos hε (Real.sqrt_pos.mpr zero_lt_two), fun t ht ↦ ?_⟩
    refine mem_inHomCompact_iff.mpr fun v hv hv0 ↦ ?_
    have h1 : ε ≤ ‖WithLp.toLp 2 v‖ := by
      have hsys_t := hsys _ ⟨t, ht, rfl⟩
      rw [Dynamics.cosetMinkowskiSystole_def] at hsys_t
      exact hsys_t.trans (Dynamics.minkowskiSystole_le_norm
        (SetLike.mem_coe.mpr ((memLattice_iff_mem_unimodularLatticeOfCoset _ _).mp hv))
        (fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)))
    have h2 : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ‖v 0‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_norm] using norm_le_pi_norm v 0)
      have h1' : ‖v 1‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_norm] using norm_le_pi_norm v 1)
      calc Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
          ≤ Real.sqrt (2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * ‖v‖ := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg v)]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; linarith

/-- **Lemma 3.1 (`\label{lem:dani}`, inhomogeneous avoidance implies $\mathbf{Bad}^\gamma$)**:
for every $\gamma \in \mathbb{R}$, if $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for some
$\varepsilon > 0$ and all $t \ge T_0$, then $x \in \mathbf{Bad}^\gamma$. -/
theorem lemma_dani_inhomogeneous_of_gridAvoidance {x γ : ℝ}
    (havoid : ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      (diagFlow t • inhomGrid x γ) ∈ InGridAvoidance ε) :
    x ∈ inhomBadSet γ :=
  mem_inhomBadSet_of_gridAvoidance_aux havoid

/-- **Lemma 3.1 (`\label{lem:dani}`, exact inhomogeneous Dani correspondence)**:
for $\gamma \notin \mathbb{Z}$, $x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ if and
only if there exist $\varepsilon > 0$ and $T_0 \in \mathbb{R}$ such that
$g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all $t \ge T_0$. -/
theorem lemma_dani_inhomogeneous {x γ : ℝ} (hγ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    (x ∈ inhomBadSet γ ∧ x ∈ inhomBadSet (-γ)) ↔
      ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
        (diagFlow t • inhomGrid x γ) ∈ InGridAvoidance ε := by
  have hγ_pos : 0 < Real.distInt γ := by
    refine lt_of_le_of_ne (Real.distInt_nonneg γ) (Ne.symm ?_)
    rw [ne_eq, Real.distInt_eq_zero_iff]; rintro ⟨m, rfl⟩; exact hγ m rfl
  constructor
  · rintro ⟨hxpos, hxneg⟩
    obtain ⟨c₁, hc₁, hbad₁⟩ := mem_inhomBadSet.mp hxpos
    obtain ⟨c₂, hc₂, hbad₂⟩ := mem_inhomBadSet.mp hxneg
    let c : ℝ := min c₁ c₂
    refine ⟨min (Real.distInt γ) (Real.sqrt c),
      lt_min hγ_pos (Real.sqrt_pos.mpr (lt_min hc₁ hc₂)), 0,
      fun t ht ↦ mem_inGridAvoidance_iff.mpr fun v hv ↦ ?_⟩
    obtain ⟨p, q, rfl⟩ := diagFlow_inhomGrid_vec hv
    rw [norm_vec2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t))]
    by_cases hq : q = 0
    · have hdist_γ : Real.distInt γ ≤ |(p : ℝ) + γ - (q : ℝ) * x| := by
        rw [hq]; simp only [Int.cast_zero, zero_mul, sub_zero, add_comm (p : ℝ) γ, ← sub_neg_eq_add]
        exact_mod_cast Real.distInt_le_abs_sub_int γ (-p)
      have hleft : Real.distInt γ ≤ Real.exp t * |(p : ℝ) + γ - (q : ℝ) * x| := by
        nlinarith [Real.one_le_exp ht, Real.distInt_nonneg γ]
      exact (min_le_left _ _).trans (hleft.trans (le_max_left _ _))
    · let qNat : ℕ := q.natAbs
      have hq_abs : (qNat : ℝ) = |(q : ℝ)| := cast_natAbs_eq_abs q
      have hc_le : c ≤ |(p : ℝ) + γ - (q : ℝ) * x| * |(q : ℝ)| := by
        rcases le_or_gt 0 q with hq_nonneg | hq_neg
        · have hdist : Real.distInt ((qNat : ℝ) * x - γ) ≤ |(p : ℝ) + γ - (q : ℝ) * x| := by
            rw [hq_abs, abs_of_nonneg (by exact_mod_cast hq_nonneg), abs_sub_comm]
            exact (Real.distInt_le_abs_sub_int ((q : ℝ) * x - γ) p).trans_eq (by congr 1; ring)
          calc c ≤ c₁ := min_le_left _ _
            _ ≤ (qNat : ℝ) * Real.distInt ((qNat : ℝ) * x - γ) := hbad₁ qNat (Int.natAbs_pos.mpr hq)
            _ ≤ (qNat : ℝ) * |(p : ℝ) + γ - (q : ℝ) * x| :=
                mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg qNat)
            _ = |(p : ℝ) + γ - (q : ℝ) * x| * |(q : ℝ)| := by rw [hq_abs, mul_comm]
        · have hdist : Real.distInt ((qNat : ℝ) * x - (-γ)) ≤ |(p : ℝ) + γ - (q : ℝ) * x| := by
            rw [hq_abs, abs_of_neg (by exact_mod_cast hq_neg)]
            refine (Real.distInt_le_abs_sub_int (-(q : ℝ) * x - -γ) (-p)).trans_eq ?_
            rw [Int.cast_neg]; congr 1; ring
          calc c ≤ c₂ := min_le_right _ _
            _ ≤ (qNat : ℝ) * Real.distInt ((qNat : ℝ) * x - (-γ)) :=
                hbad₂ qNat (Int.natAbs_pos.mpr hq)
            _ ≤ (qNat : ℝ) * |(p : ℝ) + γ - (q : ℝ) * x| :=
                mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg qNat)
            _ = |(p : ℝ) + γ - (q : ℝ) * x| * |(q : ℝ)| := by rw [hq_abs, mul_comm]
      exact (min_le_right _ _).trans (sqrt_le_max_exp_mul (abs_nonneg _) (abs_nonneg _) hc_le)
  · intro havoid
    refine ⟨mem_inhomBadSet_of_gridAvoidance_aux havoid, ?_⟩
    obtain ⟨ε, hε, T₀, horbit⟩ := havoid
    refine mem_inhomBadSet_of_gridAvoidance_aux ⟨ε, hε, T₀, fun t ht ↦ ?_⟩
    refine mem_inGridAvoidance_iff.mpr fun v hv ↦ ?_
    have hneg_mem : memGrid (diagFlow t • inhomGrid x γ) (-v) := by
      rw [memGrid_smul_iff_inv, memGrid_inhomGrid_iff] at hv ⊢
      obtain ⟨p, q, hpq⟩ := hv
      refine ⟨-p, -q, ?_⟩
      rw [Matrix.mulVec_neg, ← hpq]; ext i; fin_cases i <;> simp; ring
    simpa [norm_neg] using mem_inGridAvoidance_iff.mp (horbit t ht) (-v) hneg_mem

/-- **Lemma 3.1 (`\label{lem:dani}`, circle form)**:
for $\gamma \in \mathbb{R}/\mathbb{Z}$ with $\gamma \ne 0$,
$x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ iff there exist $\varepsilon > 0$ and
$T_0 \in \mathbb{R}$ with $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all $t \ge T_0$. -/
theorem lemma_dani_inhomogeneous_circle {x : ℝ} {γ : UnitAddCircle} (hγ : γ ≠ 0) :
    (x ∈ inhomBadCircleSet γ ∧ x ∈ inhomBadCircleSet (-γ)) ↔
      ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
        (diagFlow t • inhomGridCircle x γ) ∈ InGridAvoidance ε := by
  induction γ using QuotientAddGroup.induction_on with | H r =>
  have hneg : -((r : ℝ) : UnitAddCircle) = ((-r : ℝ) : UnitAddCircle) := rfl
  rw [hneg, inhomBadCircleSet_coe, inhomBadCircleSet_coe, inhomGridCircle_coe]
  refine lemma_dani_inhomogeneous fun m hm ↦ hγ ?_
  subst hm
  change ((m : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-m, by simp [zsmul_eq_mul]⟩

private lemma two_mul_sq_ne_sq (n : ℕ) (hn : 0 < n) (m : ℕ) : 2 * n ^ 2 ≠ m ^ 2 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro hEq
    have hm_even : 2 ∣ m :=
      (Nat.Prime.dvd_mul Nat.prime_two).mp ⟨n ^ 2, by rw [← sq, ← hEq]⟩ |>.elim id id
    obtain ⟨k, rfl⟩ := hm_even
    have hn2 : n ^ 2 = 2 * k ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)
    have hn_even : 2 ∣ n :=
      (Nat.Prime.dvd_mul Nat.prime_two).mp ⟨k ^ 2, by rw [← sq, hn2]⟩ |>.elim id id
    obtain ⟨n', rfl⟩ := hn_even
    exact ih n' (by omega) (by omega) k (by nlinarith)

/-- Sharpness counterexample 1 for Lemma 3.1 (`\label{lem:dani}`) at $\gamma = 0 \in \mathbb{Z}$:
$\sqrt{2} \in \mathbf{Bad}^0 = \mathbf{Bad}$, yet $0 \in g_t \Lambda_{\sqrt{2}}^0$ for all $t$,
so no $\varepsilon > 0$ satisfies $g_t \Lambda_{\sqrt{2}}^0 \in \mathcal{F}_\varepsilon$. -/
theorem not_dani_inhomogeneous_zero :
    Real.sqrt 2 ∈ inhomBadSet 0 ∧
      ¬ ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
        (diagFlow t • inhomGrid (Real.sqrt 2) 0) ∈ InGridAvoidance ε := by
  constructor
  · rw [inhomBadSet_zero, mem_badSet]
    refine ⟨1 / (2 * Real.sqrt 2 + 1), by positivity, fun q hq ↦ ?_⟩
    let p : ℤ := round ((q : ℝ) * Real.sqrt 2)
    have hdiff_le : |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have hint_ne : (2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2 ≠ 0 := fun h0 ↦
      two_mul_sq_ne_sq q hq p.natAbs (Int.ofNat.inj (by
        change ((2 * q ^ 2 : ℕ) : ℤ) = ((p.natAbs ^ 2 : ℕ) : ℤ)
        push_cast; rw [sq_abs]; linarith))
    have hint_ge : (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by
      exact_mod_cast Int.one_le_abs hint_ne
    have hfact : 2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 =
        ((q : ℝ) * Real.sqrt 2 - (p : ℝ)) * ((q : ℝ) * Real.sqrt 2 + (p : ℝ)) := by
      nlinarith [Real.sq_sqrt zero_le_two]
    have hsum_le : |(q : ℝ) * Real.sqrt 2 + (p : ℝ)| ≤ (2 * Real.sqrt 2 + 1) * (q : ℝ) := by
      have hp_le : |(p : ℝ)| ≤ (q : ℝ) * Real.sqrt 2 + 1 / 2 := by
        have h := abs_sub_abs_le_abs_sub (p : ℝ) ((q : ℝ) * Real.sqrt 2)
        rw [abs_sub_comm, abs_of_pos (by positivity : 0 < (q : ℝ) * Real.sqrt 2)] at h; linarith
      calc |(q : ℝ) * Real.sqrt 2 + (p : ℝ)| ≤ |(q : ℝ) * Real.sqrt 2| + |(p : ℝ)| := abs_add_le _ _
        _ = (q : ℝ) * Real.sqrt 2 + |(p : ℝ)| := by rw [abs_of_pos (by positivity)]
        _ ≤ (2 * Real.sqrt 2 + 1) * (q : ℝ) := by nlinarith
    have hprod_ge : (1 : ℝ) ≤
        |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| * ((2 * Real.sqrt 2 + 1) * (q : ℝ)) :=
      calc (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := hint_ge
        _ = |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| * |(q : ℝ) * Real.sqrt 2 + (p : ℝ)| := by
            rw [hfact, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    rw [Real.distInt_def, div_le_iff₀ (by positivity)]; nlinarith
  · rintro ⟨ε, hε, T₀, horbit⟩
    have h0 : memGrid (diagFlow T₀ • inhomGrid (Real.sqrt 2) 0) 0 := by
      rw [memGrid_smul_iff_inv, Matrix.mulVec_zero, memGrid_inhomGrid_iff]
      exact ⟨0, 0, by ext i; fin_cases i <;> simp⟩
    have hnorm := mem_inGridAvoidance_iff.mp (horbit T₀ le_rfl) 0 h0
    rw [norm_zero] at hnorm; linarith

/-- Sharpness counterexample 2 for Lemma 3.1 (`\label{lem:dani}`) showing the necessity of
$\mathbf{Bad}^{-\gamma}$ even when $\gamma \notin \mathbb{Z}$: for $x = \sqrt{2}$ and
$\gamma = 1 - \sqrt{2} \notin \mathbb{Z}$, $x \in \mathbf{Bad}^\gamma$ because
$\|q \sqrt{2} - (1 - \sqrt{2})\|_{\mathbb{Z}} = \|(q + 1)\sqrt{2}\|_{\mathbb{Z}}$, yet the
negative-$q$ point $(p, q) = (-1, -1)$ yields $(0, -e^{-t}) \in g_t \Lambda_x^\gamma$ with norm
$e^{-t} \to 0$. -/
theorem not_dani_inhomogeneous_one_sided :
    ∃ x γ : ℝ, (∀ m : ℤ, γ ≠ (m : ℝ)) ∧ x ∈ inhomBadSet γ ∧
      ¬ ∃ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
        (diagFlow t • inhomGrid x γ) ∈ InGridAvoidance ε := by
  refine ⟨Real.sqrt 2, 1 - Real.sqrt 2, ?_, ?_, ?_⟩
  · intro m hm
    have hrat : Real.sqrt 2 = 1 - (m : ℝ) := by linarith
    have hsq : (2 : ℤ) = (1 - m) ^ 2 := Int.cast_injective (α := ℝ) (by
      push_cast; rw [← hrat, Real.sq_sqrt zero_le_two])
    exact two_mul_sq_ne_sq 1 zero_lt_one (1 - m).natAbs (Int.ofNat.inj (by
      change ((2 * 1 ^ 2 : ℕ) : ℤ) = (((1 - m).natAbs ^ 2 : ℕ) : ℤ)
      push_cast; rw [sq_abs]; linarith))
  · obtain ⟨c, hc, hbad⟩ := mem_badSet.mp (inhomBadSet_zero ▸ not_dani_inhomogeneous_zero.1)
    rw [mem_inhomBadSet]
    refine ⟨c / 2, half_pos hc, fun q hq ↦ ?_⟩
    have hrew : (q : ℝ) * Real.sqrt 2 - (1 - Real.sqrt 2) =
        (((q + 1 : ℕ) : ℝ) * Real.sqrt 2) - (1 : ℤ) := by push_cast; ring
    rw [hrew, Real.distInt_sub_intCast]
    have hq1 := hbad (q + 1) (Nat.succ_pos q)
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have hle2 : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; linarith
    nlinarith [Real.distInt_nonneg (((q + 1 : ℕ) : ℝ) * Real.sqrt 2)]
  · rintro ⟨ε, hε, T₀, horbit⟩
    let t : ℝ := max T₀ (Real.log (2 / ε))
    have hv_mem :
        memGrid (diagFlow t • inhomGrid (Real.sqrt 2) (1 - Real.sqrt 2))
          (vec2 0 (-Real.exp (-t))) := by
      have h := memGrid_diagFlow_inhomGrid (Real.sqrt 2) (1 - Real.sqrt 2) t (-1) (-1)
      convert h using 1; ext i; fin_cases i <;> simp; ring
    have hnorm := mem_inGridAvoidance_iff.mp (horbit t (le_max_left _ _)) _ hv_mem
    rw [norm_vec2, abs_zero, abs_neg, abs_of_pos (Real.exp_pos (-t)),
      max_eq_right (Real.exp_pos (-t)).le] at hnorm
    have hle : Real.exp (-t) ≤ ε / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (half_pos hε), inv_div]
      exact (Real.log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
    linarith

end DaniCorrespondence

/-! ### Lemma 3.2: Lattice Minimum -/

section LatticeMinimum

private noncomputable def sl2LinearEquiv (g : SL(2, ℝ)) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := g.1.mulVec
  invFun := g⁻¹.1.mulVec
  map_add' := Matrix.mulVec_add g.1
  map_smul' c v := by simp [Matrix.mulVec_smul]
  left_inv v := sl2_inv_mulVec g v
  right_inv v := sl2_mulVec_inv g v

/-- **Lemma 3.2 (`\label{lem:lattice-minimum}`, Lattice minimum)**:
for every $\delta > 0$, there exist constants $0 < c_0 < C_0 < \infty$ such that every unimodular
lattice $\Lambda \in \mathcal{K}_\delta$ contains a primitive vector $a = (a_0, a_1)$ satisfying
$c_0 \le |a_1| \le C_0$ and $|a_0 / a_1| \le 1/2$. -/
theorem lemma_lattice_minimum {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ Λ ∈ InHomCompact δ, ∃ a : Fin 2 → ℝ,
        IsPrimitiveLatticeVec Λ a ∧ c₀ ≤ |a 1| ∧ |a 1| ≤ C₀ ∧ |a 0 / a 1| ≤ 1 / 2 := by
  refine ⟨δ, max (δ + 1) (5 / δ), hδ,
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun Λ hΛ ↦ ?_⟩
  induction Λ using QuotientGroup.induction_on with | H g =>
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := (Pi.basisFun ℝ (Fin 2)).map (sl2LinearEquiv g)
  have hb_apply : ∀ k i : Fin 2, b k i = g.1 i k := fun k i ↦ by
    simp [b, sl2LinearEquiv, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdet_b : |(Matrix.of b).det| = 1 := by
    rw [show Matrix.of b = g.1.transpose by ext i j; exact hb_apply i j,
      Matrix.det_transpose, g.2, abs_one]
  let L : AddSubgroup (Fin 2 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := Function.Surjective.countable (f := fun z : Fin 2 → ℤ ↦
      (⟨∑ k : Fin 2, z k • b k, Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (z k) (Submodule.subset_span (Set.mem_range_self k))⟩ : L))
      fun ⟨v, hv⟩ ↦ by
    rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_span_iff_repr_mem] at hv
    choose z hz using hv
    exact ⟨z, Subtype.ext (by
      simpa only [← hz, algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul] using b.sum_repr v)⟩
  let lo : Fin 2 → ℝ := vec2 (-(δ / 4)) (-(5 / δ))
  let hi : Fin 2 → ℝ := vec2 (δ / 4) (5 / δ)
  have hs_symm : ∀ x ∈ Set.Icc lo hi, -x ∈ Set.Icc lo hi := fun x hx ↦
    ⟨fun i ↦ by
        fin_cases i <;> [have h := hx.2 0; have h := hx.2 1] <;> simp [lo, hi] at h ⊢ <;> linarith,
     fun i ↦ by
        fin_cases i <;> [have h := hx.1 0; have h := hx.1 1] <;> simp [lo, hi] at h ⊢ <;> linarith⟩
  have hvol_s : volume (Set.Icc lo hi) = ENNReal.ofReal 5 := by
    rw [show Set.Icc lo hi = Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (lo i) (hi i) by
        ext x; simp [Set.mem_Icc],
      MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc,
      show hi 0 - lo 0 = δ / 2 by simp [hi, lo]; ring,
      show hi 1 - lo 1 = 10 / δ by simp [hi, lo]; ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; norm_num
  have hmink_lt : volume (ZSpan.fundamentalDomain b) *
      (2 : ENNReal) ^ Module.finrank ℝ (Fin 2 → ℝ) < volume (Set.Icc lo hi) := by
    rw [ZSpan.volume_fundamentalDomain, hdet_b, ENNReal.ofReal_one, one_mul,
      Module.finrank_fin_fun, hvol_s]; norm_num
  obtain ⟨v_sub, hv_sub_ne, hv_s⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) hs_symm (convex_Icc lo hi) hmink_lt
  have hv_lat : memLattice (QuotientGroup.mk g) (v_sub : Fin 2 → ℝ) := by
    have hv_span : (v_sub : Fin 2 → ℝ) ∈ Submodule.span ℤ (Set.range b) := v_sub.2
    rw [Module.Basis.mem_span_iff_repr_mem] at hv_span
    choose z hz using hv_span
    refine (memLattice_mk g _).mpr ⟨z, ?_⟩
    rw [← b.sum_repr (v_sub : Fin 2 → ℝ)]; ext i
    simp only [← hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, Matrix.mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  obtain ⟨a, d, hd_pos, ha_prim, hva⟩ :=
    exists_primitive_dvd_of_memLattice hv_lat (Subtype.coe_ne_coe.mpr hv_sub_ne)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
  have ha_le : ∀ i : Fin 2, |a i| ≤ |(v_sub : Fin 2 → ℝ) i| := fun i ↦ by
    rw [hva, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < (d : ℝ) from Nat.cast_pos.mpr hd_pos)]
    nlinarith [abs_nonneg (a i)]
  rw [Set.mem_Icc] at hv_s
  have ha0_bd : |a 0| ≤ δ / 4 := (ha_le 0).trans (abs_le.mpr
    ⟨by have h := hv_s.1 0; simp [lo] at h; linarith,
     by have h := hv_s.2 0; simp [hi] at h; linarith⟩)
  have ha1_bd : |a 1| ≤ 5 / δ := (ha_le 1).trans (abs_le.mpr
    ⟨by have h := hv_s.1 1; simp [lo] at h; linarith,
     by have h := hv_s.2 1; simp [hi] at h; linarith⟩)
  have ha_norm : δ ≤ max |a 0| |a 1| := by
    simpa [norm_eq_max_abs] using mem_inHomCompact_iff.mp hΛ a ha_prim.memLattice ha_prim.ne_zero
  have ha1_ge : δ ≤ |a 1| := (le_max_iff.mp ha_norm).elim (fun h0 ↦ by linarith) id
  refine ⟨a, ha_prim, ha1_ge, ha1_bd.trans (le_max_right _ _), ?_⟩
  rw [abs_div, div_le_iff₀ (lt_of_lt_of_le hδ ha1_ge)]; linarith

end LatticeMinimum

/-! ### Unimodular Basis Primitivity and Grid Coordinate Decomposition -/

section GridBasisCoordinates

/-- Any lattice vector $w \in \Lambda$ forming a unimodular pair $v \wedge w = 1$ with
$v \in \Lambda$ is primitive. -/
theorem isPrimitiveLatticeVec_of_wedge2_eq_one {Λ : UnimodularLattice2} {v w : Fin 2 → ℝ}
    (hv : memLattice Λ v) (hw : memLattice Λ w) (hvw : wedge2 v w = 1) :
    IsPrimitiveLatticeVec Λ w := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  rw [memLattice_mk] at hv hw
  obtain ⟨z₁, rfl⟩ := hv; obtain ⟨z₂, rfl⟩ := hw
  rw [wedge2_mulVec_sl2] at hvw
  have hint : z₁ 0 * z₂ 1 - z₁ 1 * z₂ 0 = 1 := by
    exact_mod_cast (show ((z₁ 0 * z₂ 1 - z₁ 1 * z₂ 0 : ℤ) : ℝ) = (1 : ℝ) by
      simpa [wedge2_def] using hvw)
  refine (IsPrimitiveLatticeVec_def _ _).mpr ⟨g, z₂, rfl, ?_, rfl⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd (z₂ 0).natAbs (z₂ 1).natAbs
  have hd_one : (d : ℤ) ∣ 1 := by
    rw [← hint]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)) _)
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_one)

/-- Unimodular basis coordinate decomposition for a unimodular grid $H$: given a unimodular
basis $(v, w)$ of $\pi(H)$ with $v \wedge w = 1$, there exist $s, t \in [-1/2, 1/2]$ such that
$s v + t w \in H$, every $h \in H$ has the form $(m + s) v + (n + t) w$ ($m, n \in \mathbb{Z}$),
and the wedge separations satisfy $\Delta_v(H) = |t|$ and $\Delta_w(H) = |s|$. -/
theorem exists_grid_basis_coords {H : UnimodularGrid} {v w : Fin 2 → ℝ}
    (hv : memLattice (gridProj H) v) (hw : memLattice (gridProj H) w) (hvw : wedge2 v w = 1) :
    ∃ s t : ℝ, |s| ≤ 1 / 2 ∧ |t| ≤ 1 / 2 ∧ memGrid H (s • v + t • w) ∧
      (∀ h : Fin 2 → ℝ, memGrid H h ↔
        ∃ m n : ℤ, h = ((m : ℝ) + s) • v + ((n : ℝ) + t) • w) ∧
      wedgeSep v H = |t| ∧ wedgeSep w H = |s| := by
  obtain ⟨h₀, hh₀⟩ := memGrid_nonempty H
  have hlat_iff : ∀ u, memLattice (gridProj H) u ↔
      ∃ m n : ℤ, u = (m : ℝ) • v + (n : ℝ) • w := fun u ↦
    ⟨fun hu ↦ by
      have hbasis : ∃ m n : ℤ, wedge2 u w = (m : ℝ) ∧ wedge2 v u = (n : ℝ) := by
        induction H using UnimodularGrid.induction_on with | h g r =>
        rw [gridProj_mk, memLattice_mk] at hu hv hw
        obtain ⟨zu, rfl⟩ := hu; obtain ⟨zv, rfl⟩ := hv; obtain ⟨zw, rfl⟩ := hw
        exact ⟨zu 0 * zw 1 - zu 1 * zw 0, zv 0 * zu 1 - zv 1 * zu 0,
          by rw [wedge2_mulVec_sl2]; simp [wedge2_def],
          by rw [wedge2_mulVec_sl2]; simp [wedge2_def]⟩
      obtain ⟨m, n, hm, hn⟩ := hbasis
      exact ⟨m, n, by simpa [hm, hn] using eq_wedge2_smul_add hvw u⟩,
     fun ⟨m, n, hmn⟩ ↦ hmn ▸ memLattice_add (memLattice_zsmul m hv) (memLattice_zsmul n hw)⟩
  let s₀ := wedge2 h₀ w; let t₀ := wedge2 v h₀
  let s := s₀ - (round s₀ : ℝ); let t := t₀ - (round t₀ : ℝ)
  have hs_le : |s| ≤ 1 / 2 := abs_sub_round s₀
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round t₀
  have hr_mem : memGrid H (s • v + t • w) := by
    have hr_eq :
        s • v + t • w = ((-(round s₀) : ℤ) : ℝ) • v + ((-(round t₀) : ℤ) : ℝ) • w + h₀ := by
      conv_rhs => rw [eq_wedge2_smul_add hvw h₀]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg, s, t, s₀, t₀]; ring
    exact hr_eq ▸ add_memGrid_of_memLattice
      (memLattice_add (memLattice_zsmul (-round s₀) hv) (memLattice_zsmul (-round t₀) hw)) hh₀
  have hgrid_iff : ∀ h : Fin 2 → ℝ, memGrid H h ↔
      ∃ m n : ℤ, h = ((m : ℝ) + s) • v + ((n : ℝ) + t) • w := fun h ↦
    ⟨fun hh ↦ by
      obtain ⟨m, n, hmn⟩ :=
        (hlat_iff (h - (s • v + t • w))).mp (sub_memLattice_of_memGrid hh hr_mem)
      refine ⟨m, n, ?_⟩
      rw [show h = (m : ℝ) • v + (n : ℝ) • w + (s • v + t • w) by rw [← hmn, sub_add_cancel]]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
     fun ⟨m, n, hmn⟩ ↦ by
      rw [hmn, show ((m : ℝ) + s) • v + ((n : ℝ) + t) • w =
          ((m : ℝ) • v + (n : ℝ) • w) + (s • v + t • w) by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      exact add_memGrid_of_memLattice
        (memLattice_add (memLattice_zsmul m hv) (memLattice_zsmul n hw)) hr_mem⟩
  have hwv : wedge2 w v = -1 := by rw [wedge2_antisymm, hvw]
  have hsep_aux : ∀ (x : ℝ), |x| ≤ 1 / 2 → ∀ k : ℤ, |x| ≤ |(k : ℝ) + x| := fun x hx k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have htri : |(k : ℝ)| - |x| ≤ |(k : ℝ) + x| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (k : ℝ) (-x)
      linarith [abs_nonneg x]
  refine ⟨s, t, hs_le, ht_le, hr_mem, hgrid_iff, le_antisymm ?_ (le_wedgeSep fun h hh ↦ ?_),
    le_antisymm ?_ (le_wedgeSep fun h hh ↦ ?_)⟩
  · have hv0 : |wedge2 v (s • v + t • w)| = |t| := by
      rw [wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, hvw]; simp
    exact hv0 ▸ wedgeSep_le_abs_wedge2 v hr_mem
  · obtain ⟨m, n, rfl⟩ := (hgrid_iff h).mp hh
    rw [wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, hvw]
    simpa using hsep_aux t ht_le n
  · have hw0 : |wedge2 w (s • v + t • w)| = |s| := by
      rw [wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, hwv]; simp
    exact hw0 ▸ wedgeSep_le_abs_wedge2 w hr_mem
  · obtain ⟨m, n, rfl⟩ := (hgrid_iff h).mp hh
    rw [wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, hwv,
      show ((m : ℝ) + s) * (-1) + ((n : ℝ) + t) * 0 = -((m : ℝ) + s) by ring, abs_neg]
    exact hsep_aux s hs_le m

end GridBasisCoordinates

end Papers.arxiv_2608_25349
