module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_05860.ExtendedMaxRgm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indication, Strong Monotonicity, and Rescaled Extended Max RGM

This module formalizes the axiomatic properties of the extended max Russell graph measure
$\hat{F}$ from Section 4 and its dimension-independent Section 7 rescaling in Hori and Sekitani
(`arXiv:2605.05860v1`), building on `Papers.«arxiv-2605.05860».ExtendedMaxRgm`:
- indication of efficiency `(I)` (`hasIndication_extMaxRgmScore`), strong monotonicity `(SM)`
  (`isStronglyMonotoneEff_extMaxRgmScore`), and weak monotonicity `(WM)`
  (`isWeaklyMonotoneEff_extMaxRgmScore`) on $T_{\mathrm{VRS\text{-}TO}}$;
- the Section 7 rescaled objective `rescaledRgmObjective` and score `rescaledExtMaxRgmScore`,
  together with strict positivity, upper bound $1$, `(I)`, and `(SM)`.

## Main declarations

- `Papers.«arxiv-2605.05860».hasIndication_extMaxRgmScore`,
  `Papers.«arxiv-2605.05860».isStronglyMonotoneEff_extMaxRgmScore`,
  `Papers.«arxiv-2605.05860».isWeaklyMonotoneEff_extMaxRgmScore`.
- `Papers.«arxiv-2605.05860».rescaledRgmObjective`,
  `Papers.«arxiv-2605.05860».rescaledExtMaxRgmScore`,
  `Papers.«arxiv-2605.05860».rescaledExtMaxRgmScore_pos`,
  `Papers.«arxiv-2605.05860».rescaledExtMaxRgmScore_le_one`,
  `Papers.«arxiv-2605.05860».hasIndication_rescaledExtMaxRgmScore`,
  `Papers.«arxiv-2605.05860».isStronglyMonotoneEff_rescaledExtMaxRgmScore`.

## Source correspondence

- Section 4 (Extended Max Russell Graph Measure, Theorem 4.2): `hasIndication_extMaxRgmScore`,
  `isStronglyMonotoneEff_extMaxRgmScore`, `isWeaklyMonotoneEff_extMaxRgmScore`.
- Section 7 (Conclusions): `rescaledRgmObjective`, `rescaledExtMaxRgmScore`,
  `rescaledExtMaxRgmScore_pos`, `rescaledExtMaxRgmScore_le_one`,
  `hasIndication_rescaledExtMaxRgmScore`, `isStronglyMonotoneEff_rescaledExtMaxRgmScore`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_05860

/-! ### Indication `(I)` and strong monotonicity `(SM)` of $\hat{F}$ -/

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the extended max RGM score
$\hat{F}(\cdot; T_{\mathrm{VRS\text{-}TO}})$ satisfies indication of efficiency `(I)`. -/
theorem hasIndication_extMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    HasIndication (vrsTradeOffPPS X Y Rminus Rplus)
      (extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) := by
  rw [hasIndication_iff]
  rintro ⟨x, y⟩ hp
  obtain ⟨_, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hp
  have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  have hms_pos : 0 < m + s := Nat.add_pos_right m hs_pos
  constructor
  · intro heq1
    obtain ⟨theta, phi, hopt⟩ := exists_isExtMaxRgmOptimal hP hFront hp
    have hobj1 : rgmObjective m s theta phi = 1 := by
      rw [hopt.rgmObjective_eq_extMaxRgmScore, heq1]
    obtain ⟨hth1, hph1⟩ := (hopt.feasible.gauge.rgmObjective_eq_one_iff hms_pos).mp hobj1
    simpa [hth1, hph1] using hopt.feasible.mem_strongEffFrontier
  · intro hpS
    have hfeas1 : IsExtMaxRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y
        (onesVec m) (onesVec s) :=
      isExtMaxRgmFeasible_iff.mpr ⟨by simpa using hpS, isRgmGauge_onesVec m s⟩
    exact le_antisymm (extMaxRgmScore_le_one _ _)
      ((rgmObjective_onesVec hms_pos).symm ▸ le_extMaxRgmScore_of_feasible hfeas1)

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the extended max RGM score
$\hat{F}(\cdot; T_{\mathrm{VRS\text{-}TO}})$ satisfies strong monotonicity `(SM)`. -/
theorem isStronglyMonotoneEff_extMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    IsStronglyMonotoneEff (vrsTradeOffPPS X Y Rminus Rplus)
      (extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) := by
  classical
  let T := vrsTradeOffPPS X Y Rminus Rplus
  let F := polyhedralFacets X Y Rminus Rplus
  have hind := hasIndication_extMaxRgmScore hP hFront
  rw [hasIndication_iff] at hind
  rw [isStronglyMonotoneEff_iff]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' hle hne
  have hp'_notS : (x', y') ∉ strongEffFrontier T := fun hS ↦
    (mem_strongEffFrontier_iff.mp hS).2 (x, y) hle hne hp
  have hscore'_lt : extMaxRgmScore T (x', y') < 1 :=
    lt_of_le_of_ne (extMaxRgmScore_le_one T (x', y'))
      fun heq ↦ hp'_notS ((hind (x', y') hp').mp heq)
  by_cases hpS : (x, y) ∈ strongEffFrontier T
  · rw [(hind (x, y) hp).mpr hpS]; exact hscore'_lt
  · obtain ⟨hPxy, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hp
    have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
    have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
      (Nat.add_pos_right m hs_pos) (polyhedralPPS_nonempty X Y Rminus Rplus)).mp hFront
    obtain ⟨theta, phi, hopt⟩ := exists_isExtMaxRgmOptimal hP hFront hp'
    have hth_pos := (hopt.theta_mem_posOrthant_and_pos hP hFront hp').1
    have hgauge := hopt.feasible.gauge
    let slack : Fin F.numFacets → (Fin m → ℝ) × (Fin s → ℝ) → ℝ := fun l q ↦
      F.inputNormal l ⬝ᵥ q.1 - F.outputNormal l ⬝ᵥ q.2 - F.intercept l
    have hb_pos : ∀ l, 0 < slack l (x, y) := fun l ↦ by
      refine lt_of_le_of_ne (F.eval_nonneg hPxy l) fun heq0 ↦ hpS ?_
      exact (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hp).mpr ⟨l, heq0.symm⟩
    obtain ⟨lbar, hlbar0⟩ := (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront
      (strongEffFrontier_subset T hopt.feasible.mem_strongEffFrontier)).mp
      hopt.feasible.mem_strongEffFrontier
    have ha_bar : slack lbar (hadamard theta x, hadamard phi y) < 0 := by
      have hdiff : slack lbar (hadamard theta x', hadamard phi y') -
          slack lbar (hadamard theta x, hadamard phi y) =
          (∑ i : Fin m, F.inputNormal lbar i * theta i * (x' i - x i)) +
          (∑ r : Fin s, F.outputNormal lbar r * phi r * (y r - y' r)) := by
        simp only [slack, dotProduct, hadamard_apply]
        have h1 : (∑ i : Fin m, F.inputNormal lbar i * (theta i * x' i)) -
            (∑ i : Fin m, F.inputNormal lbar i * (theta i * x i)) =
            ∑ i : Fin m, F.inputNormal lbar i * theta i * (x' i - x i) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ r : Fin s, F.outputNormal lbar r * (phi r * y r)) -
            (∑ r : Fin s, F.outputNormal lbar r * (phi r * y' r)) =
            ∑ r : Fin s, F.outputNormal lbar r * phi r * (y r - y' r) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      obtain ⟨hx_le, hy_le⟩ := inputOutputLe_iff.mp hle
      have hx_nn_term : ∀ i, 0 ≤ F.inputNormal lbar i * theta i * (x' i - x i) := fun i ↦
        mul_nonneg (mul_nonneg (mem_posOrthant_iff.mp (hnorm lbar).1 i).le
          (hgauge.theta_nonneg i)) (sub_nonneg.mpr (hx_le i))
      have hy_nn_term : ∀ r, 0 ≤ F.outputNormal lbar r * phi r * (y r - y' r) := fun r ↦
        mul_nonneg (mul_nonneg (mem_posOrthant_iff.mp (hnorm lbar).2 r).le
          (hgauge.phi_pos r).le) (sub_nonneg.mpr (hy_le r))
      have hstrict : 0 < (∑ i : Fin m, F.inputNormal lbar i * theta i * (x' i - x i)) +
          (∑ r : Fin s, F.outputNormal lbar r * phi r * (y r - y' r)) := by
        by_cases hx_eq : x = x'
        · obtain ⟨r₀, hr₀_ne⟩ : ∃ r, y' r ≠ y r := by
            by_contra! hall; exact hne (Prod.ext hx_eq (funext hall).symm)
          refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hx_nn_term i)
            (Finset.sum_pos' (fun r _ ↦ hy_nn_term r) ⟨r₀, Finset.mem_univ r₀, ?_⟩)
          exact mul_pos (mul_pos (mem_posOrthant_iff.mp (hnorm lbar).2 r₀) (hgauge.phi_pos r₀))
            (sub_pos.mpr (lt_of_le_of_ne (hy_le r₀) hr₀_ne))
        · obtain ⟨i₀, hi₀_ne⟩ : ∃ i, x i ≠ x' i := by
            by_contra! hall; exact hx_eq (funext hall)
          refine add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun i _ ↦ hx_nn_term i)
            ⟨i₀, Finset.mem_univ i₀, ?_⟩) (Finset.sum_nonneg fun r _ ↦ hy_nn_term r)
          exact mul_pos (mul_pos (mem_posOrthant_iff.mp (hnorm lbar).1 i₀)
            (mem_posOrthant_iff.mp hth_pos i₀)) (sub_pos.mpr (lt_of_le_of_ne (hx_le i₀) hi₀_ne))
      change slack lbar (hadamard theta x', hadamard phi y') = 0 at hlbar0
      linarith
    let a : Fin F.numFacets → ℝ := fun l ↦ slack l (hadamard theta x, hadamard phi y)
    let b : Fin F.numFacets → ℝ := fun l ↦ slack l (x, y)
    let Sneg : Finset (Fin F.numFacets) := Finset.univ.filter fun l ↦ a l < 0
    have hSneg_ne : Sneg.Nonempty := ⟨lbar, Finset.mem_filter.mpr ⟨Finset.mem_univ lbar, ha_bar⟩⟩
    let alpha : ℝ := Sneg.sup' hSneg_ne fun l ↦ (-a l) / (b l - a l)
    have halpha_pos : 0 < alpha := by
      have hbar_pos : 0 < (-a lbar) / (b lbar - a lbar) :=
        div_pos (neg_pos.mpr ha_bar) (by linarith [hb_pos lbar, ha_bar])
      exact hbar_pos.trans_le (Finset.le_sup' (fun l ↦ (-a l) / (b l - a l))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ lbar, ha_bar⟩))
    have halpha_lt : alpha < 1 := by
      refine (Finset.sup'_lt_iff hSneg_ne).mpr fun l hl ↦ ?_
      have hal : a l < 0 := (Finset.mem_filter.mp hl).2
      rw [div_lt_one (by linarith [hb_pos l, hal])]; linarith [hb_pos l]
    let thA : Fin m → ℝ := fun i ↦ alpha * 1 + (1 - alpha) * theta i
    let phA : Fin s → ℝ := fun r ↦ alpha * 1 + (1 - alpha) * phi r
    have hslackA : ∀ l, slack l (hadamard thA x, hadamard phA y) =
        alpha * b l + (1 - alpha) * a l := fun l ↦ by
      simp only [slack, a, b, dotProduct, hadamard_apply, thA, phA]
      have h1 : ∑ i : Fin m, F.inputNormal l i * ((alpha * 1 + (1 - alpha) * theta i) * x i) =
          alpha * (∑ i : Fin m, F.inputNormal l i * x i) +
            (1 - alpha) * (∑ i : Fin m, F.inputNormal l i * (theta i * x i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ r : Fin s, F.outputNormal l r * ((alpha * 1 + (1 - alpha) * phi r) * y r) =
          alpha * (∑ r : Fin s, F.outputNormal l r * y r) +
            (1 - alpha) * (∑ r : Fin s, F.outputNormal l r * (phi r * y r)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2]; ring
    have hslackA_nn : ∀ l, 0 ≤ slack l (hadamard thA x, hadamard phA y) := fun l ↦ by
      rw [hslackA l]
      by_cases hl : l ∈ Sneg
      · have hal : a l < 0 := (Finset.mem_filter.mp hl).2
        have hden : 0 < b l - a l := by linarith [hb_pos l]
        have hle_a := (div_le_iff₀ hden).mp
          (Finset.le_sup' (fun l' ↦ (-a l') / (b l' - a l')) hl)
        linarith
      · have hal : 0 ≤ a l := not_lt.mp fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        exact add_nonneg (mul_nonneg halpha_pos.le (hb_pos l).le)
          (mul_nonneg (sub_nonneg.mpr halpha_lt.le) hal)
    obtain ⟨lhat, hlhat, halpha_eq⟩ :=
      Finset.exists_mem_eq_sup' hSneg_ne fun l ↦ (-a l) / (b l - a l)
    have hslackA_zero : slack lhat (hadamard thA x, hadamard phA y) = 0 := by
      have hal : a lhat < 0 := (Finset.mem_filter.mp hlhat).2
      have hden : b lhat - a lhat ≠ 0 := by linarith [hb_pos lhat]
      have hmul : alpha * (b lhat - a lhat) = -a lhat := by
        dsimp only [alpha]
        rw [halpha_eq, div_mul_cancel₀ _ hden]
      rw [hslackA lhat]; linarith
    have hgaugeA : IsRgmGauge thA phA := isRgmGauge_iff.mpr
      ⟨fun i ↦ ⟨add_nonneg (mul_nonneg halpha_pos.le zero_le_one)
          (mul_nonneg (sub_nonneg.mpr halpha_lt.le) (hgauge.theta_nonneg i)),
        by nlinarith [hgauge.theta_le_one i]⟩,
       fun r ↦ by nlinarith [hgauge.one_le_phi r]⟩
    have hTA : (hadamard thA x, hadamard phA y) ∈ T := mem_vrsTradeOffPPS_iff.mpr
      ⟨F.mem_iff.mpr hslackA_nn, hadamard_mem_nonnegOrthant hgaugeA.theta_mem_nonnegOrthant hx_nn,
        hadamard_mem_nonnegNonzero_of_posOrthant_left hgaugeA.phi_mem_posOrthant hy_nz⟩
    have hfeasA : IsExtMaxRgmFeasible T x y thA phA := isExtMaxRgmFeasible_iff.mpr
      ⟨(mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hTA).mpr ⟨lhat, hslackA_zero⟩, hgaugeA⟩
    have hne_tp : (theta, phi) ≠ (thA, phA) := fun heq ↦ by
      obtain ⟨hth_eq, hph_eq⟩ := Prod.mk.inj heq
      have h1 : theta = onesVec m := funext fun i ↦ by
        have hi := congrFun hth_eq i; dsimp only [thA] at hi
        rw [onesVec_apply]; nlinarith
      have h2 : phi = onesVec s := funext fun r ↦ by
        have hr := congrFun hph_eq r; dsimp only [phA] at hr
        rw [onesVec_apply]; nlinarith
      rw [← hopt.rgmObjective_eq_extMaxRgmScore, h1, h2,
        rgmObjective_onesVec (Nat.add_pos_right m hs_pos)] at hscore'_lt
      exact lt_irrefl 1 hscore'_lt
    have hlt_obj := hgaugeA.rgmObjective_lt_of_le_of_ne
      (fun i ↦ by dsimp only [thA]; nlinarith [hgauge.theta_le_one i])
      (fun r ↦ by dsimp only [phA]; nlinarith [hgauge.one_le_phi r]) hne_tp
    rw [← hopt.rgmObjective_eq_extMaxRgmScore]
    exact hlt_obj.trans_le (le_extMaxRgmScore_of_feasible hfeasA)

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the extended max RGM score
$\hat{F}(\cdot; T_{\mathrm{VRS\text{-}TO}})$ satisfies weak monotonicity `(WM)`. -/
theorem isWeaklyMonotoneEff_extMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    IsWeaklyMonotoneEff (vrsTradeOffPPS X Y Rminus Rplus)
      (extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) :=
  (isStronglyMonotoneEff_extMaxRgmScore hP hFront).isWeaklyMonotoneEff

/-! ### Section 7 rescaled objective and score -/

/-- The Section 7 rescaled RGM objective
$\sum_{i=1}^m \theta_i + \sum_{r=1}^s \phi_r^{-1} - (m + s - 1)$, whose range over feasible
targets on $T_{\mathrm{VRS\text{-}TO}}$ lies in $(0, 1]$ regardless of $m + s$. -/
noncomputable def rescaledRgmObjective (m s : ℕ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  (∑ i, theta i) + (∑ r, (phi r)⁻¹) - ((m + s : ℝ) - 1)

/-- Definitional expansion of `rescaledRgmObjective`. -/
theorem rescaledRgmObjective_def (m s : ℕ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    rescaledRgmObjective m s theta phi =
      (∑ i, theta i) + (∑ r, (phi r)⁻¹) - ((m + s : ℝ) - 1) := by rfl

/-- Relation between `rescaledRgmObjective` and `rgmObjective` when $m + s > 0$. -/
theorem rescaledRgmObjective_eq {m s : ℕ} (hms : 0 < m + s) (theta : Fin m → ℝ)
    (phi : Fin s → ℝ) :
    rescaledRgmObjective m s theta phi =
      (m + s : ℝ) * rgmObjective m s theta phi - ((m + s : ℝ) - 1) := by
  have hden : (m + s : ℝ) ≠ 0 := by exact_mod_cast hms.ne'
  rw [rescaledRgmObjective_def, rgmObjective_def, mul_div_cancel₀ _ hden]

/-- The Section 7 rescaled extended max RGM score $(m + s)\hat{F}(p; T) - (m + s - 1)$. -/
noncomputable def rescaledExtMaxRgmScore {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  (m + s : ℝ) * extMaxRgmScore T p - ((m + s : ℝ) - 1)

/-- Definitional expansion of `rescaledExtMaxRgmScore`. -/
theorem rescaledExtMaxRgmScore_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    rescaledExtMaxRgmScore T p =
      (m + s : ℝ) * extMaxRgmScore T p - ((m + s : ℝ) - 1) := by rfl

/-- For $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ under $P \ne \mathrm{univ}$ and
$\partial^s(P) = \partial^w(P)$, the rescaled score is strictly positive. -/
theorem rescaledExtMaxRgmScore_pos {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    0 < rescaledExtMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) := by
  obtain ⟨_, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  have hms_pos : (0 : ℝ) < (m + s : ℝ) := by exact_mod_cast Nat.add_pos_right m hs_pos
  have hlt := one_sub_inv_dim_lt_extMaxRgmScore hP hFront hxy
  have hmul : (m + s : ℝ) * (1 - 1 / (m + s : ℝ)) <
      (m + s : ℝ) * extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) :=
    mul_lt_mul_of_pos_left hlt hms_pos
  have heq : (m + s : ℝ) * (1 - 1 / (m + s : ℝ)) = (m + s : ℝ) - 1 := by
    field_simp [hms_pos.ne']
  rw [rescaledExtMaxRgmScore_def]
  linarith

/-- The rescaled extended max RGM score is always bounded above by $1$. -/
theorem rescaledExtMaxRgmScore_le_one {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : rescaledExtMaxRgmScore T p ≤ 1 := by
  rw [rescaledExtMaxRgmScore_def]
  have hmul : (m + s : ℝ) * extMaxRgmScore T p ≤ (m + s : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (extMaxRgmScore_le_one T p) (by positivity)
  linarith

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the rescaled extended max
RGM score satisfies indication of efficiency `(I)`. -/
theorem hasIndication_rescaledExtMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    HasIndication (vrsTradeOffPPS X Y Rminus Rplus)
      (rescaledExtMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) := by
  have hind := hasIndication_extMaxRgmScore hP hFront
  rw [hasIndication_iff] at hind ⊢
  intro p hp
  obtain ⟨_, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hp
  have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  have hms_ne : (m + s : ℝ) ≠ 0 := by exact_mod_cast (Nat.add_pos_right m hs_pos).ne'
  rw [rescaledExtMaxRgmScore_def, ← hind p hp]
  constructor
  · intro h
    have hmul : (m + s : ℝ) * (extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) p - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with hz | hz
    · exact absurd hz hms_ne
    · linarith
  · intro h; rw [h]; ring

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, the rescaled extended max
RGM score satisfies strong monotonicity `(SM)`. -/
theorem isStronglyMonotoneEff_rescaledExtMaxRgmScore {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) :
    IsStronglyMonotoneEff (vrsTradeOffPPS X Y Rminus Rplus)
      (rescaledExtMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) := by
  have hsm := isStronglyMonotoneEff_extMaxRgmScore hP hFront
  rw [isStronglyMonotoneEff_iff] at hsm ⊢
  intro p hp p' hp' hle hne
  obtain ⟨_, _, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hp
  have hs_pos : 0 < s := (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  have hms_pos : (0 : ℝ) < (m + s : ℝ) := by exact_mod_cast Nat.add_pos_right m hs_pos
  rw [rescaledExtMaxRgmScore_def, rescaledExtMaxRgmScore_def]
  linarith [mul_lt_mul_of_pos_left (hsm p hp p' hp' hle hne) hms_pos]

end Papers.arxiv_2605_05860
