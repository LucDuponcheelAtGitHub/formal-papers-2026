module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04296.Basic
public import Papers.arxiv_2604_04296.ThomassenPL
public import Papers.arxiv_2604_04296.ThomassenCorners

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Papers.arxiv_2604_04296.Auxiliary

/-!
# Left and Right Regions and the Miter Collar of a PL Circuit

Formalization of the left/right regions `LeftRegion` and `RightRegion` and the miter-offset collar
$C(\delta)$ for Claim 1 of Martin Klazar's *"Thomassen's proof and Filippov's proof of the Weak
Jordan Theorem"* (`arXiv:2604.04296v4`, Section 2, lines 623–721), under standard Lean axioms:

- Definition, openness, orientation reversal, and complement coverage
  (`leftRegion_union_rightRegion`) of `LeftRegion` and `RightRegion`.
- Cyclic subdivision index helpers `subdiv_prevIdx` and `subdiv_nextIdx`.
- Construction of the miter-offset collar `exists_miter_collar_left` inside `LeftRegion` meeting
  every incoming left-side PL curve.

## Main declarations

- `Papers.arxiv_2604_04296.LeftRegion`, `Papers.arxiv_2604_04296.RightRegion`
- `Papers.arxiv_2604_04296.isOpen_leftRegion`, `Papers.arxiv_2604_04296.isOpen_rightRegion`,
  `Papers.arxiv_2604_04296.leftRegion_union_rightRegion`
- `Papers.arxiv_2604_04296.subdiv_prevIdx`, `Papers.arxiv_2604_04296.subdiv_nextIdx`,
  `Papers.arxiv_2604_04296.exists_miter_collar_left`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, lines 623–721):
  Claim 1 ($D = L(f) \cup R(f)$ and angle-bisector collar $C(\delta)$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Metric Set

/-! ### Left and Right Regions: Definition, Openness, Reversal, and Coverage -/

/-- The left region $L(f)$ of a PL circuit `f` on `[a, b]`: points in $\mathbb{R}^2 \setminus
f[[a, b]]$ joinable to $f[[a, b]]$ inside $\mathbb{R}^2 \setminus f[[a, b]]$ by a PL map whose
final segment approaches $f[[a, b]]$ from the left side. -/
def LeftRegion (f : ℝ → Plane) (a b : ℝ) : Set Plane :=
  {c : Plane | c ∈ (intervalImage f a b)ᶜ ∧
    ∃ (g : ℝ → Plane) (t : ℝ) (v_in v_out v_g : Plane),
      IsPLMap g 0 1 ∧ g 0 = c ∧ g 1 = f t ∧
      openImage g 0 1 ⊆ (intervalImage f a b)ᶜ ∧
      IsCircuitDirsAt f a b t v_in v_out ∧
      IsLeftVel g 0 1 v_g ∧
      OnLeftAtVertex v_in v_out (-v_g)}

/-- Definitional expansion of `LeftRegion`. -/
theorem leftRegion_def (f : ℝ → Plane) (a b : ℝ) :
    LeftRegion f a b =
      {c : Plane | c ∈ (intervalImage f a b)ᶜ ∧
        ∃ (g : ℝ → Plane) (t : ℝ) (v_in v_out v_g : Plane),
          IsPLMap g 0 1 ∧ g 0 = c ∧ g 1 = f t ∧
          openImage g 0 1 ⊆ (intervalImage f a b)ᶜ ∧
          IsCircuitDirsAt f a b t v_in v_out ∧
          IsLeftVel g 0 1 v_g ∧
          OnLeftAtVertex v_in v_out (-v_g)} := by rfl

/-- The right region $R(f)$ of a PL circuit `f` on `[a, b]`: points joinable to $f[[a, b]]$ inside
$\mathbb{R}^2 \setminus f[[a, b]]$ from the right side. -/
def RightRegion (f : ℝ → Plane) (a b : ℝ) : Set Plane :=
  {c : Plane | c ∈ (intervalImage f a b)ᶜ ∧
    ∃ (g : ℝ → Plane) (t : ℝ) (v_in v_out v_g : Plane),
      IsPLMap g 0 1 ∧ g 0 = c ∧ g 1 = f t ∧
      openImage g 0 1 ⊆ (intervalImage f a b)ᶜ ∧
      IsCircuitDirsAt f a b t v_in v_out ∧
      IsLeftVel g 0 1 v_g ∧
      OnRightAtVertex v_in v_out (-v_g)}

/-- Definitional expansion of `RightRegion`. -/
theorem rightRegion_def (f : ℝ → Plane) (a b : ℝ) :
    RightRegion f a b =
      {c : Plane | c ∈ (intervalImage f a b)ᶜ ∧
        ∃ (g : ℝ → Plane) (t : ℝ) (v_in v_out v_g : Plane),
          IsPLMap g 0 1 ∧ g 0 = c ∧ g 1 = f t ∧
          openImage g 0 1 ⊆ (intervalImage f a b)ᶜ ∧
          IsCircuitDirsAt f a b t v_in v_out ∧
          IsLeftVel g 0 1 v_g ∧
          OnRightAtVertex v_in v_out (-v_g)} := by rfl

theorem leftRegion_subset_compl (f : ℝ → Plane) (a b : ℝ) :
    LeftRegion f a b ⊆ (intervalImage f a b)ᶜ :=
  fun _ hc ↦ hc.1

theorem rightRegion_subset_compl (f : ℝ → Plane) (a b : ℝ) :
    RightRegion f a b ⊆ (intervalImage f a b)ᶜ :=
  fun _ hc ↦ hc.1

/-- Reversing the orientation of a PL circuit swaps `LeftRegion` and `RightRegion`. -/
theorem rightRegion_eq_leftRegion_reverseCurve {f : ℝ → Plane} {a b : ℝ} (hclosed : f a = f b) :
    RightRegion f a b = LeftRegion (reverseCurve f a b) a b := by
  ext c
  simp only [rightRegion_def, leftRegion_def, mem_ofPred_eq, intervalImage_reverseCurve]
  constructor
  · rintro ⟨hc, g, t, v_in, v_out, v_g, hg, hg0, hg1, hopen, hdir, hvel, hR⟩
    obtain ⟨t', _, hft', hdir'⟩ := hdir.of_reverseCurve hclosed
    exact ⟨hc, g, t', -v_out, -v_in, v_g, hg, hg0, hg1.trans hft'.symm, hopen, hdir', hvel,
      (onLeftAtVertex_reverse_iff v_in v_out (-v_g)).mpr hR⟩
  · rintro ⟨hc, g, t, v_in, v_out, v_g, hg, hg0, hg1, hopen, hdir, hvel, hL⟩
    have hclosed' : reverseCurve f a b a = reverseCurve f a b b := by simp [hclosed]
    obtain ⟨t', _, hft', hdir'⟩ := hdir.of_reverseCurve hclosed'
    rw [reverseCurve_reverseCurve] at hft' hdir'
    refine ⟨hc, g, t', -v_out, -v_in, v_g, hg, hg0, hg1.trans hft'.symm, hopen, hdir', hvel, ?_⟩
    rw [onRightAtVertex_reverse_iff]
    exact hL

/-- `LeftRegion f a b` is open in `Plane` for any PL circuit `f`. -/
theorem isOpen_leftRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    IsOpen (LeftRegion f a b) := by
  rw [Metric.isOpen_iff]
  intro c hc
  obtain ⟨hcD, g, t, v_in, v_out, v_g, hg, hg0, hg1, hopen, hdir, hvel, hL⟩ := hc
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_intervalImage hf.2.continuousOn) c hcD
  refine ⟨r, hr, fun c' hc' ↦ ?_⟩
  by_cases hcc' : c' = c
  · exact hcc' ▸ ⟨hcD, g, t, v_in, v_out, v_g, hg, hg0, hg1, hopen, hdir, hvel, hL⟩
  · let seg : ℝ → Plane := fun s ↦ (1 - s) • c' + s • c
    have hseg_arc : IsPLArc seg 0 1 := isPLArc_lineMap hcc'
    have hseg0 : seg 0 = c' := by simp [seg]
    have hseg1 : seg 1 = c := by simp [seg]
    have hseg_sub : intervalImage seg 0 1 ⊆ (intervalImage f a b)ᶜ := by
      rw [intervalImage_def, ← segment_eq_image]
      exact ((convex_ball c r).segment_subset hc' (Metric.mem_ball_self hr)).trans hball
    refine ⟨hball hc', concat seg g 0 1, t, v_in, v_out, (2 : ℝ) • v_g,
      hseg_arc.1.concat hg (hseg1.trans hg0.symm),
      by rw [concat_left seg g zero_le_one, hseg0],
      by rw [concat_right seg g zero_lt_one, hg1], ?_, hdir,
      hvel.of_concat_right zero_lt_one (hseg1.trans hg0.symm), ?_⟩
    · rw [openImage_concat seg g zero_lt_one, hseg1]
      exact union_subset (union_subset
        ((openImage_subset_intervalImage seg 0 1).trans hseg_sub)
        (singleton_subset_iff.mpr hcD)) hopen
    · rw [← smul_neg]
      have h2 := (onLeftAtVertex_smul_iff zero_lt_one zero_lt_one zero_lt_two).mpr hL
      simpa only [one_smul] using h2

/-- `RightRegion f a b` is open in `Plane` for any PL circuit `f`. -/
theorem isOpen_rightRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    IsOpen (RightRegion f a b) := by
  rw [rightRegion_eq_leftRegion_reverseCurve hf.2.isClosedCurve]
  exact isOpen_leftRegion ⟨hf.1.reverseCurve, hf.2.reverseCurve⟩

theorem not_exists_ray_of_openImage_disj {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hclosed : f a = f b)
    (hdir : IsCircuitDirsAt f a b t v_in v_out)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ) (hg1 : g 1 = f t)
    (hvel : IsLeftVel g 0 1 v_g) :
    (¬ ∃ τ > (0 : ℝ), -v_g = (-τ) • v_in) ∧ (¬ ∃ τ > (0 : ℝ), -v_g = τ • v_out) := by
  rw [isCircuitDirsAt_def] at hdir
  obtain ⟨ht, hright, hleft⟩ := hdir
  rw [isRightVel_def] at hright
  obtain ⟨_, ε₂, hε₂, hε₂b, hf₂⟩ := hright
  rw [isLeftVel_def] at hvel
  obtain ⟨_, εg, hεg, hεg0, hgv⟩ := hvel
  constructor
  · rintro ⟨τ, hτ, hveq⟩
    have hvg : v_g = τ • v_in := by simpa using congrArg Neg.neg hveq
    set t_in : ℝ := if t = a then b else t
    have hleft' : IsLeftVel f a t_in v_in := by
      by_cases hta : t = a
      · simp only [t_in, hta, ↓reduceIte] at hleft ⊢; exact hleft
      · simp only [t_in, hta, ↓reduceIte] at hleft ⊢; exact hleft
    have hft_in : f t_in = f t := by
      by_cases hta : t = a <;> simp [t_in, hta, hclosed]
    have ht_in_le : t_in ≤ b := by
      by_cases hta : t = a
      · simp [t_in, hta]
      · simp [t_in, hta, ht.2.le]
    rw [isLeftVel_def] at hleft'
    obtain ⟨_, ε₁, hε₁, hε₁a, hf₁⟩ := hleft'
    set δ : ℝ := min (εg / 2) ((ε₁ / 2) / τ)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hτδ : 0 < τ * δ := mul_pos hτ hδ
    have hδg : δ < εg := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεg)
    have hδ1 : τ * δ ≤ ε₁ / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ (ε₁ / 2) / τ) hτ.le
      rwa [mul_div_cancel₀ _ hτ.ne'] at this
    have hmem : g (1 - δ) ∈ openImage g 0 1 := ⟨1 - δ, ⟨by linarith, by linarith⟩, rfl⟩
    have hval : g (1 - δ) = f (t_in - τ * δ) := by
      rw [hgv (1 - δ) ⟨by linarith, by linarith⟩, hg1, ← hft_in,
        hf₁ (t_in - τ * δ) ⟨by linarith, by linarith⟩, hvg]
      rw [show 1 - δ - 1 = -δ by ring, show t_in - τ * δ - t_in = -(τ * δ) by ring]; module
    exact hopen hmem ⟨t_in - τ * δ, ⟨by linarith, by linarith⟩, hval.symm⟩
  · rintro ⟨τ, hτ, hveq⟩
    have hvg : v_g = (-τ) • v_out := by simpa using congrArg Neg.neg hveq
    set δ : ℝ := min (εg / 2) ((ε₂ / 2) / τ)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hτδ : 0 < τ * δ := mul_pos hτ hδ
    have hδg : δ < εg := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεg)
    have hδ2 : τ * δ ≤ ε₂ / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ (ε₂ / 2) / τ) hτ.le
      rwa [mul_div_cancel₀ _ hτ.ne'] at this
    have hmem : g (1 - δ) ∈ openImage g 0 1 := ⟨1 - δ, ⟨by linarith, by linarith⟩, rfl⟩
    have hval : g (1 - δ) = f (t + τ * δ) := by
      rw [hgv (1 - δ) ⟨by linarith, by linarith⟩, hg1,
        hf₂ (t + τ * δ) ⟨by linarith, by linarith⟩, hvg]
      rw [show 1 - δ - 1 = -δ by ring, show t + τ * δ - t = τ * δ by ring]; module
    exact hopen hmem ⟨t + τ * δ, ⟨by linarith [ht.1], by linarith⟩, hval.symm⟩

/-- `LeftRegion f a b` and `RightRegion f a b` cover the entire complement of a PL circuit `f`. -/
theorem leftRegion_union_rightRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    LeftRegion f a b ∪ RightRegion f a b = (intervalImage f a b)ᶜ := by
  refine Subset.antisymm (union_subset (leftRegion_subset_compl f a b)
    (rightRegion_subset_compl f a b)) fun c hcD ↦ ?_
  have hcpt : IsCompact (intervalImage f a b) := isCompact_intervalImage hf.2.continuousOn
  have hne : (intervalImage f a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hf.2.lt.le, rfl⟩
  obtain ⟨y, hy, hymin⟩ :=
    hcpt.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  obtain ⟨t₀, ht₀, rfl⟩ := hy
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Ico a b, f t = f t₀ := by
    rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
    · exact ⟨a, ⟨le_rfl, hf.2.lt⟩, hf.2.isClosedCurve⟩
    · exact ⟨t₀, ⟨ht₀.1, hlt⟩, rfl⟩
  have hne_cf : c ≠ f t := fun heq ↦ hcD ⟨t, Ico_subset_Icc_self ht, heq.symm⟩
  let g : ℝ → Plane := fun s ↦ (1 - s) • c + s • f t
  have hg_pl : IsPLMap g 0 1 := (isPLArc_lineMap hne_cf).1
  have hg0 : g 0 = c := by simp [g]
  have hg1 : g 1 = f t := by simp [g]
  have hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ hmem
    have hmin : dist c (f t) ≤ dist c (g s) := by rw [hft]; exact hymin hmem
    have hdist : dist c (g s) = s * dist c (f t) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : c - g s = s • (c - f t) := by dsimp [g]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg hs0.le]
    have hpos : 0 < dist c (f t) := dist_pos.mpr hne_cf
    nlinarith
  have hvel_ne : f t - c ≠ 0 := sub_ne_zero.mpr hne_cf.symm
  have hvel : IsLeftVel g 0 1 (f t - c) := by
    rw [isLeftVel_def]
    exact ⟨hvel_ne, 1, zero_lt_one, by norm_num, fun s _ ↦ by
      rw [hg1]; dsimp [g]; module⟩
  obtain ⟨v_in, v_out, hdir⟩ := hf.1.exists_isCircuitDirsAt ht
  obtain ⟨hnot_in, hnot_out⟩ :=
    not_exists_ray_of_openImage_disj hf.2.isClosedCurve hdir hopen hg1 hvel
  have hcases := onLeftAtVertex_or_onRightAtVertex hdir.v_in_ne_zero hdir.v_out_ne_zero
    (neg_ne_zero.mpr hvel_ne) (hdir.no_backtrack hf.2) hnot_in hnot_out
  rcases hcases with hL | hR
  · exact Or.inl ⟨hcD, g, t, v_in, v_out, f t - c, hg_pl, hg0, hg1, hopen, hdir, hvel, hL⟩
  · exact Or.inr ⟨hcD, g, t, v_in, v_out, f t - c, hg_pl, hg0, hg1, hopen, hdir, hvel, hR⟩

/-! ### Cyclic Subdivision Indices and Miter Collar Construction -/

private lemma exists_pos_le_fin {n : ℕ} (P : Fin n → ℝ) (hP : ∀ i, 0 < P i) :
    ∃ r > 0, ∀ i, r ≤ P i := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨r, hr, hle⟩ := ih (fun i ↦ P i.castSucc) fun i ↦ hP i.castSucc
    exact ⟨min r (P (Fin.last m)), lt_min hr (hP (Fin.last m)),
      Fin.lastCases (min_le_right _ _) fun j ↦ (min_le_left _ _).trans (hle j)⟩

private lemma exists_pos_ge_fin {n : ℕ} (P : Fin n → ℝ) :
    ∃ R > 0, ∀ i, P i ≤ R := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨R, hR, hge⟩ := ih fun i ↦ P i.castSucc
    exact ⟨max R (P (Fin.last m)), lt_max_of_lt_left hR,
      Fin.lastCases (le_max_right _ _) fun j ↦ (hge j).trans (le_max_left _ _)⟩

/-- Cyclic predecessor index modulo `m + 1` in `Fin (m + 1)`. -/
def subdiv_prevIdx {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(j + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Cyclic successor index modulo `m + 1` in `Fin (m + 1)`. -/
def subdiv_nextIdx {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(j + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

@[simp]
theorem val_subdiv_prevIdx {m : ℕ} (j : Fin (m + 1)) :
    (subdiv_prevIdx j : ℕ) = (j + m) % (m + 1) := by rfl

@[simp]
theorem val_subdiv_nextIdx {m : ℕ} (j : Fin (m + 1)) :
    (subdiv_nextIdx j : ℕ) = (j + 1) % (m + 1) := by rfl

theorem subdiv_next_prev {m : ℕ} (j : Fin (m + 1)) :
    subdiv_nextIdx (subdiv_prevIdx j) = j := by
  ext; simp only [val_subdiv_nextIdx, val_subdiv_prevIdx, Nat.mod_add_mod]
  have hj : (j : ℕ) < m + 1 := j.isLt
  rw [show (j : ℕ) + m + 1 = (j : ℕ) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem subdiv_prev_next {m : ℕ} (j : Fin (m + 1)) :
    subdiv_prevIdx (subdiv_nextIdx j) = j := by
  ext; simp only [val_subdiv_prevIdx, val_subdiv_nextIdx, Nat.mod_add_mod]
  have hj : (j : ℕ) < m + 1 := j.isLt
  rw [show (j : ℕ) + 1 + m = (j : ℕ) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma det2_unit_rot90_add_pos {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnb : ¬ ∃ c > (0 : ℝ), v = (-c) • u) : 0 < 1 + det2 u (rot90 v) := by
  have hcs : |det2 u (rot90 v)| ≤ ‖u‖ * ‖v‖ := by
    rw [det2_rot90_right, abs_le]
    have hsq : (coordX u * coordX v + coordY u * coordY v) ^ 2 ≤
        (coordX u ^ 2 + coordY u ^ 2) * (coordX v ^ 2 + coordY v ^ 2) := by
      have hlag : (coordX u ^ 2 + coordY u ^ 2) * (coordX v ^ 2 + coordY v ^ 2) -
          (coordX u * coordX v + coordY u * coordY v) ^ 2 =
          (coordX u * coordY v - coordY u * coordX v) ^ 2 := by ring
      nlinarith [sq_nonneg (coordX u * coordY v - coordY u * coordX v)]
    rw [← norm_sq_plane u, ← norm_sq_plane v, hu, hv] at hsq
    rw [hu, hv, mul_one]
    constructor <;> nlinarith
  have hge : -1 ≤ det2 u (rot90 v) := by
    have := (abs_le.mp hcs).1; rwa [hu, hv, mul_one] at this
  have hne : det2 u (rot90 v) ≠ -1 := by
    intro heq
    have hnorm : ‖u + v‖ ^ 2 = 0 := by
      rw [det2_rot90_right] at heq
      rw [norm_sq_plane, coordX_add, coordY_add]
      have hx : coordX u ^ 2 + coordY u ^ 2 = 1 := by rw [← norm_sq_plane, hu]; norm_num
      have hy : coordX v ^ 2 + coordY v ^ 2 = 1 := by rw [← norm_sq_plane, hv]; norm_num
      linear_combination hx + hy + 2 * heq
    have huv : v = -u := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    exact hnb ⟨1, zero_lt_one, by simp [huv]⟩
  exact lt_of_le_of_ne (by linarith) (Ne.symm fun h ↦ hne (by linarith))

private lemma IsPLSubdiv.seg_eq_lineMap {f : ℝ → Plane} {a b : ℝ} {k : ℕ}
    {p : Fin (k + 2) → ℝ} (hp : IsPLSubdiv f a b p) (j : Fin (k + 1))
    {s : ℝ} (hs : s ∈ Icc (p j.castSucc) (p j.succ)) :
    f s = (1 - (s - p j.castSucc) / (p j.succ - p j.castSucc)) • f (p j.castSucc) +
      ((s - p j.castSucc) / (p j.succ - p j.castSucc)) • f (p j.succ) := by
  obtain ⟨u, v, _, hft⟩ := hp.2 j
  have hlt := hp.1.apply_castSucc_lt_succ j
  have hden : p j.succ - p j.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  set α : ℝ := (s - p j.castSucc) / (p j.succ - p j.castSucc)
  have hlin : (1 - α) * p j.castSucc + α * p j.succ = s := by
    dsimp [α]; field_simp [hden]; ring
  rw [hft s hs, hft (p j.castSucc) (left_mem_Icc.mpr hlt.le),
    hft (p j.succ) (right_mem_Icc.mpr hlt.le), ← hlin]
  module

private lemma IsPLSubdiv.seg_compact {f : ℝ → Plane} {a b : ℝ} {k : ℕ}
    {p : Fin (k + 2) → ℝ} (hf : IsCircuit f a b) (hp : IsPLSubdiv f a b p) (j : Fin (k + 1)) :
    IsCompact (f '' Icc (p j.castSucc) (p j.succ)) :=
  isCompact_Icc.image_of_continuousOn
    (hf.continuousOn.mono (Icc_subset_Icc (hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1
      (hp.1.isIntervalSubdivision.mem_Icc j.succ).2))

private lemma mem_segment_unit_iff {x u : Plane} {L s : ℝ}
    (hL : 0 ≤ L) (hs0 : 0 ≤ s) (hs1 : s ≤ L) :
    x + s • u ∈ segment ℝ x (x + L • u) := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · have : s = 0 := le_antisymm hs1 hs0
    subst this; simp
  · refine ⟨1 - s / L, s / L, sub_nonneg.mpr ((div_le_one hLpos).mpr hs1),
      div_nonneg hs0 hLpos.le, sub_add_cancel _ _, ?_⟩
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hLpos.ne']; module

private lemma isCircuitDirsAt_interior {f : ℝ → Plane} {a b t : ℝ} {k : ℕ}
    {p : Fin (k + 2) → ℝ} (hp : IsPLSubdiv f a b p) (j : Fin (k + 1))
    (ht : t ∈ Ioo (p j.castSucc) (p j.succ)) {len : ℝ} {u : Plane}
    (hlen : 0 < len) (hu : u ≠ 0) (hvec : f (p j.succ) - f (p j.castSucc) = len • u) :
    IsCircuitDirsAt f a b t ((len / (p j.succ - p j.castSucc)) • u)
      ((len / (p j.succ - p j.castSucc)) • u) := by
  have hlt := hp.1.apply_castSucc_lt_succ j
  have hden : p j.succ - p j.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  set α : ℝ := len / (p j.succ - p j.castSucc)
  have hα : 0 < α := div_pos hlen (sub_pos.mpr hlt)
  have hvel_eq : ∀ s ∈ Icc (p j.castSucc) (p j.succ), f s = f t + (s - t) • (α • u) := by
    intro s hs
    have hline : ∀ x ∈ Icc (p j.castSucc) (p j.succ),
        f x = f (p j.castSucc) + (((x - p j.castSucc) / (p j.succ - p j.castSucc)) * len) • u := by
      intro x hx
      rw [hp.seg_eq_lineMap j hx, ← smul_smul, ← hvec]; module
    rw [hline s hs, hline t (Ioo_subset_Icc_self ht)]
    have hlin : (s - p j.castSucc) / (p j.succ - p j.castSucc) * len =
        (t - p j.castSucc) / (p j.succ - p j.castSucc) * len + (s - t) * α := by
      dsimp [α]; field_simp [hden]; ring
    rw [hlin, add_smul, ← add_assoc, mul_smul]; module
  have hta : t ≠ a := ((hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1.trans_lt ht.1).ne'
  rw [isCircuitDirsAt_def, isRightVel_def]
  refine ⟨⟨(hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1.trans ht.1.le,
    ht.2.trans_le (hp.1.isIntervalSubdivision.mem_Icc j.succ).2⟩, ?_, ?_⟩
  · refine ⟨smul_ne_zero hα.ne' hu, p j.succ - t, sub_pos.mpr ht.2,
      by linarith [(hp.1.isIntervalSubdivision.mem_Icc j.succ).2], fun s hs ↦
        hvel_eq s ⟨ht.1.le.trans hs.1, by linarith [hs.2]⟩⟩
  · simp only [hta, ↓reduceIte]
    rw [isLeftVel_def]
    exact ⟨smul_ne_zero hα.ne' hu, t - p j.castSucc, sub_pos.mpr ht.1,
      by linarith [(hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1], fun s hs ↦
        hvel_eq s ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩⟩

/-- Existence of the miter-offset collar $C(\delta)$ inside `LeftRegion f a b` for a PL circuit
`f` with strict subdivision `p`, whose base vertex offset varies affinely with `δ` and whose
segments intersect the interior of every incoming left-side PL curve at arbitrarily small `δ'`. -/
theorem exists_miter_collar_left {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b)
    (k : ℕ) (p : Fin (k + 2) → ℝ) (hp : IsPLSubdiv f a b p) :
    ∃ (δ₀ : ℝ) (c_off : ℝ → Fin (k + 1) → Plane),
      0 < δ₀ ∧
      (∀ d : ℝ, c_off d 0 = f (p 0) + d • (c_off 1 0 - f (p 0))) ∧
      (∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ j : Fin (k + 1),
        segment ℝ (c_off δ j) (c_off δ (subdiv_nextIdx j)) ⊆ LeftRegion f a b) ∧
      (∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ (g : ℝ → Plane) (t : ℝ) (v_in v_out v_g : Plane),
        IsPLMap g 0 1 → g 1 = f t → openImage g 0 1 ⊆ (intervalImage f a b)ᶜ →
        IsCircuitDirsAt f a b t v_in v_out → IsLeftVel g 0 1 v_g →
        OnLeftAtVertex v_in v_out (-v_g) →
        ∃ δ₁ ∈ Ioc (0 : ℝ) δ, ∀ δ' ∈ Ioc (0 : ℝ) δ₁,
          ∃ j : Fin (k + 1),
            ((openImage g 0 1) ∩
              segment ℝ (c_off δ' j) (c_off δ' (subdiv_nextIdx j))).Nonempty) := by
  classical
  let vtx : Fin (k + 1) → Plane := fun j ↦ f (p j.castSucc)
  have hvtx_succ : ∀ j : Fin (k + 1), vtx (subdiv_nextIdx j) = f (p j.succ) := by
    intro j
    by_cases hj : (j : ℕ) + 1 < k + 1
    · have hidx : (subdiv_nextIdx j).castSucc = j.succ := by
        ext; rw [Fin.val_castSucc, val_subdiv_nextIdx, Nat.mod_eq_of_lt hj]; simp
      dsimp [vtx]; rw [hidx]
    · have hj_eq : (j : ℕ) = k := by omega
      have h0 : subdiv_nextIdx j = 0 := by ext; rw [val_subdiv_nextIdx, hj_eq]; simp
      have hlast : j.succ = Fin.last (k + 1) := by ext; simp [hj_eq]
      dsimp [vtx]; rw [h0, hlast, Fin.castSucc_zero, hp.1.isIntervalSubdivision.apply_zero,
        hp.1.isIntervalSubdivision.apply_last, hf.2.isClosedCurve]
  have hedge_ne : ∀ j : Fin (k + 1), vtx (subdiv_nextIdx j) - vtx j ≠ 0 := by
    intro j heq; rw [hvtx_succ] at heq
    have hlt := hp.1.apply_castSucc_lt_succ j
    obtain ⟨u, v, hv, hft⟩ := hp.2 j
    have h0 := hft (p j.castSucc) (left_mem_Icc.mpr hlt.le)
    have h1 := hft (p j.succ) (right_mem_Icc.mpr hlt.le)
    have hsmul : (p j.succ - p j.castSucc) • v = 0 := by
      have hid : (u + p j.succ • v) - (u + p j.castSucc • v) = (p j.succ - p j.castSucc) • v := by
        module
      rw [← h1, ← h0, heq] at hid; exact hid.symm
    exact hv ((smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hlt.ne'))
  let len : Fin (k + 1) → ℝ := fun j ↦ ‖vtx (subdiv_nextIdx j) - vtx j‖
  have hlen_pos : ∀ j, 0 < len j := fun j ↦ norm_pos_iff.mpr (hedge_ne j)
  let uvec : Fin (k + 1) → Plane := fun j ↦ (len j)⁻¹ • (vtx (subdiv_nextIdx j) - vtx j)
  have huvec_norm : ∀ j, ‖uvec j‖ = 1 := fun j ↦ by
    dsimp [uvec, len]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hedge_ne j))]
  have huvec_ne : ∀ j, uvec j ≠ 0 := fun j h ↦ by
    have := huvec_norm j; rw [h, norm_zero] at this; norm_num at this
  have hseg_vec : ∀ j, vtx (subdiv_nextIdx j) - vtx j = len j • uvec j := fun j ↦ by
    dsimp [uvec, len]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hedge_ne j)), one_smul]
  have hfx_seg : ∀ j x, x ∈ Icc (p j.castSucc) (p j.succ) →
      f x = vtx j + ((x - p j.castSucc) / (p j.succ - p j.castSucc) * len j) • uvec j := by
    intro j x hx; rw [hp.seg_eq_lineMap j hx, ← hvtx_succ j, ← smul_smul, ← hseg_vec j]
    dsimp [vtx]; module
  have hdirs_vtx : ∀ j : Fin (k + 1), ∃ α_in > (0 : ℝ), ∃ α_out > (0 : ℝ),
      IsCircuitDirsAt f a b (p j.castSucc) (α_in • uvec (subdiv_prevIdx j)) (α_out • uvec j) := by
    intro j
    set i := subdiv_prevIdx j
    have hlt_j := hp.1.apply_castSucc_lt_succ j
    have hlt_i := hp.1.apply_castSucc_lt_succ i
    have hi_succ_pt : p i.succ = if (j : ℕ) = 0 then b else p j.castSucc := by
      by_cases hj0 : (j : ℕ) = 0
      · have hi_eq : (i : ℕ) = k := by simp [i, hj0]
        have hlast : i.succ = Fin.last (k + 1) := by ext; simp [hi_eq]
        simp only [hj0, ↓reduceIte, hlast, hp.1.isIntervalSubdivision.apply_last]
      · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have hi_eq : (i : ℕ) = (j : ℕ) - 1 := by
          dsimp [i, subdiv_prevIdx]
          rw [show (j : ℕ) + k = (j : ℕ) - 1 + (k + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hidx : i.succ = j.castSucc := by ext; simp [hi_eq]; omega
        simp only [hj0, ↓reduceIte, hidx]
    have hj_lt : j.castSucc < Fin.last (k + 1) := Fin.castSucc_lt_last j
    have h_ab : p j.castSucc ∈ Ico a b := ⟨(hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1,
      hp.1.isIntervalSubdivision.apply_last ▸ hp.1.strictMono hj_lt⟩
    refine ⟨_, div_pos (hlen_pos i) (sub_pos.mpr hlt_i),
      _, div_pos (hlen_pos j) (sub_pos.mpr hlt_j), ?_⟩
    rw [isCircuitDirsAt_def, isRightVel_def]
    refine ⟨h_ab, ?_, ?_⟩
    · refine ⟨smul_ne_zero (div_pos (hlen_pos j) (sub_pos.mpr hlt_j)).ne' (huvec_ne j),
        p j.succ - p j.castSucc, sub_pos.mpr hlt_j,
        by linarith [(hp.1.isIntervalSubdivision.mem_Icc j.succ).2], fun x hx ↦ ?_⟩
      rw [hfx_seg j x ⟨hx.1, by linarith [hx.2]⟩]
      have hsc : (x - p j.castSucc) / (p j.succ - p j.castSucc) * len j =
          (x - p j.castSucc) * (len j / (p j.succ - p j.castSucc)) := by ring
      rw [hsc, ← smul_smul]
    · have hja_iff : p j.castSucc = a ↔ (j : ℕ) = 0 := by
        constructor
        · intro hja; by_contra hne
          have h0lt : (0 : Fin (k + 2)) < j.castSucc :=
            Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hne)
          have hlt0 := hp.1.strictMono h0lt
          rw [hp.1.isIntervalSubdivision.apply_zero, hja] at hlt0
          exact hlt0.false
        · intro hj0; have : j.castSucc = 0 := Fin.ext hj0
          rw [this, hp.1.isIntervalSubdivision.apply_zero]
      set t_in := if p j.castSucc = a then b else p j.castSucc
      have ht_in : p i.succ = t_in := by
        by_cases hja : p j.castSucc = a
        · simp only [t_in, hja, ↓reduceIte]
          simp only [hja_iff.mp hja, ↓reduceIte] at hi_succ_pt
          exact hi_succ_pt
        · simp only [t_in, hja, ↓reduceIte]
          simp only [mt hja_iff.mpr hja, ↓reduceIte] at hi_succ_pt
          exact hi_succ_pt
      have hfi : f t_in = vtx j := by
        rw [← ht_in, ← hvtx_succ i, subdiv_next_prev]
      have hLeft : IsLeftVel f a t_in ((len i / (p i.succ - p i.castSucc)) • uvec i) := by
        rw [isLeftVel_def]
        refine ⟨smul_ne_zero (div_pos (hlen_pos i) (sub_pos.mpr hlt_i)).ne' (huvec_ne i),
          p i.succ - p i.castSucc, sub_pos.mpr hlt_i,
          by rw [ht_in]; linarith [(hp.1.isIntervalSubdivision.mem_Icc i.castSucc).1],
          fun x hx ↦ ?_⟩
        have hvtx_j : vtx j = vtx i + len i • uvec i := by
          have hs := hseg_vec i
          rw [subdiv_next_prev] at hs
          exact eq_add_of_sub_eq' hs
        rw [hfx_seg i x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hfi, hvtx_j]
        have hlin : (x - p i.castSucc) / (p i.succ - p i.castSucc) * len i =
            len i + (x - t_in) * (len i / (p i.succ - p i.castSucc)) := by
          rw [← ht_in]; field_simp [(sub_pos.mpr hlt_i).ne']; ring
        rw [hlin, add_smul, ← add_assoc, smul_smul]; module
      by_cases hja : p j.castSucc = a <;> simpa [hja, t_in] using hLeft
  have hno_back_vtx : ∀ j : Fin (k + 1),
      ¬ ∃ c > (0 : ℝ), uvec j = (-c) • uvec (subdiv_prevIdx j) := by
    intro j ⟨c, hc, hce⟩
    obtain ⟨α_in, hα_in, α_out, _, hdir⟩ := hdirs_vtx j
    refine hdir.no_backtrack hf.2 ⟨(α_out / α_in) * c, by positivity, ?_⟩
    have hα_ne : α_in ≠ 0 := hα_in.ne'
    rw [hce, smul_smul α_out (-c), smul_smul (-(α_out / α_in * c)) α_in]; congr 1
    rw [mul_neg, neg_mul]; congr 1
    rw [mul_right_comm, div_mul_cancel₀ _ hα_ne, mul_comm]
  let denom : Fin (k + 1) → ℝ := fun j ↦ 1 + det2 (uvec (subdiv_prevIdx j)) (rot90 (uvec j))
  have hdenom_pos : ∀ j, 0 < denom j := fun j ↦
    det2_unit_rot90_add_pos (huvec_norm _) (huvec_norm _) (hno_back_vtx j)
  let miter : Fin (k + 1) → Plane := fun j ↦
    (denom j)⁻¹ • (rot90 (uvec (subdiv_prevIdx j)) + rot90 (uvec j))
  have hdet_in : ∀ j, det2 (uvec (subdiv_prevIdx j)) (miter j) = 1 := fun j ↦ by
    dsimp [miter, denom]
    rw [det2_smul_right, det2_add_right, det2_self_rot90, ← norm_sq_plane, huvec_norm]
    norm_num; exact inv_mul_cancel₀ (hdenom_pos j).ne'
  have hdet_out : ∀ j, det2 (uvec j) (miter j) = 1 := fun j ↦ by
    dsimp [miter, denom]
    rw [det2_smul_right, det2_add_right, det2_self_rot90, ← norm_sq_plane, huvec_norm]
    have hsym : det2 (uvec j) (rot90 (uvec (subdiv_prevIdx j))) =
        det2 (uvec (subdiv_prevIdx j)) (rot90 (uvec j)) := by
      rw [det2_rot90_right, det2_rot90_right]; ring
    rw [hsym]; norm_num
    rw [add_comm _ 1]
    exact inv_mul_cancel₀ (hdenom_pos j).ne'
  have hdet_in_succ : ∀ j, det2 (uvec j) (miter (subdiv_nextIdx j)) = 1 := fun j ↦ by
    have h := hdet_in (subdiv_nextIdx j); rwa [subdiv_prev_next] at h
  let c_off : ℝ → Fin (k + 1) → Plane := fun δ j ↦ vtx j + δ • miter j
  have hc_off_line : ∀ δ : ℝ, ∀ j : Fin (k + 1), ∀ τ : ℝ,
      det2 (uvec j) (((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) - vtx j) = δ := by
    intro δ j τ
    have hcomb : ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) - vtx j =
        (1 - τ) • (δ • miter j) + τ • (len j • uvec j + δ • miter (subdiv_nextIdx j)) := by
      dsimp [c_off]; rw [← hseg_vec j]; module
    rw [hcomb, det2_add_right, det2_smul_right (1 - τ), det2_smul_right δ,
      det2_smul_right τ, det2_add_right, det2_smul_right (len j), det2_smul_right δ,
      det2_self, mul_zero, zero_add, hdet_out j, hdet_in_succ j]
    ring
  have hc_off_seg_vec : ∀ δ : ℝ, ∀ j : Fin (k + 1),
      c_off δ (subdiv_nextIdx j) - c_off δ j =
        (len j + δ * det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j))) • uvec j := by
    intro δ j
    have hperp : det2 (uvec j) (c_off δ (subdiv_nextIdx j) - c_off δ j) = 0 := by
      have h1 := hc_off_line δ j 1; have h0 := hc_off_line δ j 0
      simp only [sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero] at h1 h0
      have hdiff : c_off δ (subdiv_nextIdx j) - c_off δ j =
          (c_off δ (subdiv_nextIdx j) - vtx j) - (c_off δ j - vtx j) := by module
      rw [hdiff, det2_sub_right, h1, h0, sub_self]
    obtain ⟨μ, hμ⟩ := (det2_eq_zero_iff (huvec_ne j)).mp hperp
    have hdot : det2 (c_off δ (subdiv_nextIdx j) - c_off δ j) (rot90 (uvec j)) = μ := by
      rw [hμ, det2_smul_left, det2_self_rot90, ← norm_sq_plane, huvec_norm]; norm_num
    have hdot2 : det2 (c_off δ (subdiv_nextIdx j) - c_off δ j) (rot90 (uvec j)) =
        len j + δ * det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j)) := by
      have hid : c_off δ (subdiv_nextIdx j) - c_off δ j =
          len j • uvec j + δ • (miter (subdiv_nextIdx j) - miter j) := by
        dsimp [c_off]; rw [← hseg_vec j]; module
      rw [hid, det2_add_left, det2_smul_left (len j), det2_smul_left δ, det2_self_rot90,
        ← norm_sq_plane, huvec_norm]; norm_num
    rw [hμ, ← hdot, hdot2]
  obtain ⟨M_mit, hM_mit_pos, hM_mit⟩ := exists_pos_ge_fin fun j ↦ ‖miter j‖
  obtain ⟨δ_len, hδ_len, hδ_len_le⟩ := exists_pos_le_fin
    (fun j ↦ len j / (1 + |det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j))|))
    fun j ↦ div_pos (hlen_pos j) (by positivity)
  have hδ_len_ok : ∀ δ ∈ Ioc (0 : ℝ) δ_len, ∀ j : Fin (k + 1),
      0 < len j + δ * det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j)) := by
    intro δ hδ j
    have h1 : δ * (1 + |det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j))|) ≤ len j :=
      (le_div_iff₀ (by positivity)).mp (hδ.2.trans (hδ_len_le j))
    have hneg := neg_abs_le (det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j)))
    nlinarith [hδ.1]
  let segSet : Fin (k + 1) → Set Plane := fun j ↦ segment ℝ (vtx j) (vtx (subdiv_nextIdx j))
  have hsegSet_eq : ∀ j : Fin (k + 1), segSet j = f '' Icc (p j.castSucc) (p j.succ) := by
    intro j; ext y; simp only [segSet, segment_eq_image, mem_image, mem_Icc]
    have hlt := hp.1.apply_castSucc_lt_succ j
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨(1 - τ) * p j.castSucc + τ * p j.succ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [hp.seg_eq_lineMap j ⟨by nlinarith, by nlinarith⟩, hvtx_succ j]
      have hden : p j.succ - p j.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [show ((1 - τ) * p j.castSucc + τ * p j.succ - p j.castSucc) /
          (p j.succ - p j.castSucc) = τ by field_simp [hden]; ring]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x - p j.castSucc) / (p j.succ - p j.castSucc),
        ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 _)⟩, ?_⟩
      rw [hp.seg_eq_lineMap j hx, hvtx_succ j]
  have hseg_disj : ∀ j r : Fin (k + 1),
      r ≠ subdiv_prevIdx j → r ≠ j → r ≠ subdiv_nextIdx j →
      0 < setDist (segSet j) (segSet r) := by
    intro j r hr1 hr2 hr3
    refine pos_setDist_of_isCompact_isCompact (hsegSet_eq j ▸ hp.seg_compact hf.2 j)
      (hsegSet_eq r ▸ hp.seg_compact hf.2 r)
      ⟨vtx j, left_mem_segment _ _ _⟩ ⟨vtx r, left_mem_segment _ _ _⟩ ?_
    rw [hsegSet_eq j, hsegSet_eq r, disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hx_ab := Icc_subset_Icc (hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1
      (hp.1.isIntervalSubdivision.mem_Icc j.succ).2 hx
    have hy_ab := Icc_subset_Icc (hp.1.isIntervalSubdivision.mem_Icc r.castSucc).1
      (hp.1.isIntervalSubdivision.mem_Icc r.succ).2 hy
    have hxy_ne : x ≠ y := by
      intro hxy; subst hxy
      rcases lt_trichotomy j r with hjr | rfl | hrj
      · have hle := hp.1.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hjr)
        have hxp : x = p j.succ := le_antisymm hx.2 (hle.trans hy.1)
        have heq : j.succ = r.castSucc :=
          hp.1.strictMono.injective (le_antisymm hle (hxp ▸ hy.1))
        have hr_val : (r : ℕ) = (j : ℕ) + 1 := by
          simpa [Fin.val_castSucc, Fin.val_succ] using (congrArg Fin.val heq).symm
        apply hr3; ext
        rw [val_subdiv_nextIdx, ← hr_val, Nat.mod_eq_of_lt r.isLt]
      · exact hr2 rfl
      · have hle := hp.1.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hrj)
        have hxp : x = p r.succ := le_antisymm hy.2 (hle.trans hx.1)
        have heq : r.succ = j.castSucc :=
          hp.1.strictMono.injective (le_antisymm hle (hxp ▸ hx.1))
        have hj_val : (j : ℕ) = (r : ℕ) + 1 := by
          simpa [Fin.val_castSucc, Fin.val_succ] using (congrArg Fin.val heq).symm
        apply hr1; ext
        rw [val_subdiv_prevIdx, hj_val, show (r : ℕ) + 1 + k = (r : ℕ) + (k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hpair := (hf.2.2.2 x hx_ab y hy_ab hxy_ne).mp hyx.symm
    have ha_mem : a ∈ ({x, y} : Set ℝ) := hpair ▸ mem_insert a {b}
    have hb_mem : b ∈ ({x, y} : Set ℝ) := hpair ▸ mem_insert_of_mem a rfl
    have hab_case : (x = a ∧ y = b) ∨ (y = a ∧ x = b) := by
      simp only [mem_insert_iff, mem_singleton_iff] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hf.2.lt.ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hf.2.lt.ne
    have h_zero_idx : ∀ s ∈ ({j, r} : Set (Fin (k + 1))), ∀ z ∈ Icc (p s.castSucc) (p s.succ),
        z = a → (s : ℕ) = 0 := fun s _ z hz hza ↦ by
      by_contra hs0
      have h0s : (0 : Fin (k + 2)) < s.castSucc := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hs0)
      have hlt := hp.1.strictMono h0s
      change p 0 < p s.castSucc at hlt
      rw [hp.1.isIntervalSubdivision.apply_zero, ← hza] at hlt; linarith [hz.1]
    have h_last_idx : ∀ s ∈ ({j, r} : Set (Fin (k + 1))), ∀ z ∈ Icc (p s.castSucc) (p s.succ),
        z = b → (s : ℕ) = k := fun s _ z hz hzb ↦ by
      by_contra hsk
      have hsk' : s.succ < Fin.last (k + 1) := Fin.mk_lt_mk.mpr (by simp; omega)
      have hlt := hp.1.strictMono hsk'
      change p s.succ < p (Fin.last (k + 1)) at hlt
      rw [hp.1.isIntervalSubdivision.apply_last, ← hzb] at hlt; linarith [hz.2]
    rcases hab_case with ⟨hxa, hyb⟩ | ⟨hya, hxb⟩
    · apply hr1; ext
      rw [val_subdiv_prevIdx, h_zero_idx j (Or.inl rfl) x hx hxa,
        h_last_idx r (Or.inr rfl) y hy hyb, zero_add]; simp
    · apply hr3; ext
      rw [val_subdiv_nextIdx, h_last_idx j (Or.inl rfl) x hx hxb,
        h_zero_idx r (Or.inr rfl) y hy hya]; simp
  let distFin : Fin (k + 1) × Fin (k + 1) → ℝ := fun q ↦
    if h : q.2 ≠ subdiv_prevIdx q.1 ∧ q.2 ≠ q.1 ∧ q.2 ≠ subdiv_nextIdx q.1 then
      setDist (segSet q.1) (segSet q.2) / (2 * M_mit) else 1
  have hdistFin_pos : ∀ q, 0 < distFin q := fun ⟨j, r⟩ ↦ by
    dsimp [distFin]; split_ifs with h
    · exact div_pos (hseg_disj j r h.1 h.2.1 h.2.2) (by positivity)
    · exact zero_lt_one
  let turnPrev : Fin (k + 1) → ℝ := fun j ↦
    if 0 < det2 (uvec (subdiv_prevIdx j)) (uvec j) then
      len j * det2 (uvec (subdiv_prevIdx j)) (uvec j) /
        (1 + |det2 (uvec (subdiv_prevIdx j)) (miter (subdiv_nextIdx j))|)
    else 1
  let turnNext : Fin (k + 1) → ℝ := fun j ↦
    if 0 < det2 (uvec j) (uvec (subdiv_nextIdx j)) then
      len j * det2 (uvec j) (uvec (subdiv_nextIdx j)) /
        (1 + |det2 (uvec (subdiv_nextIdx j)) (miter j)|)
    else 1
  let distCol : Fin (k + 1) → ℝ := fun j ↦
    ((Finset.univ : Finset (Fin (k + 1))).image fun r ↦ distFin (j, r)).min'
      (Finset.image_nonempty.mpr ⟨j, Finset.mem_univ j⟩)
  obtain ⟨δ_prev, hδ_prev, hδ_prev_le⟩ := exists_pos_le_fin turnPrev fun j ↦ by
    dsimp [turnPrev]
    split_ifs with h
    · exact div_pos (mul_pos (hlen_pos j) h) (by positivity)
    · exact zero_lt_one
  obtain ⟨δ_next, hδ_next, hδ_next_le⟩ := exists_pos_le_fin turnNext fun j ↦ by
    dsimp [turnNext]
    split_ifs with h
    · exact div_pos (mul_pos (hlen_pos j) h) (by positivity)
    · exact zero_lt_one
  obtain ⟨δ_dist, hδ_dist, hδ_dist_le⟩ := exists_pos_le_fin distCol fun j ↦ by
    have hm : distCol j ∈ (Finset.univ : Finset (Fin (k + 1))).image fun r ↦ distFin (j, r) :=
      Finset.min'_mem _ _
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    rw [← hr]; exact hdistFin_pos (j, r)
  set δ₀ : ℝ := min (min δ_len δ_dist) (min δ_prev δ_next)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ_len hδ_dist) (lt_min hδ_prev hδ_next)
  refine ⟨δ₀, c_off, hδ₀, ?_, ?_, ?_⟩
  · intro d
    dsimp [c_off, vtx]
    simp
  · have hdisj_all : ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ j : Fin (k + 1),
        Disjoint (segment ℝ (c_off δ j) (c_off δ (subdiv_nextIdx j))) (intervalImage f a b) := by
      intro δ hδ j; rw [disjoint_left]; intro q hq ⟨x, hx_ab, hqx⟩
      rw [← hqx] at hq
      rw [← hp.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k),
        mem_iUnion] at hx_ab
      obtain ⟨r, hxr⟩ := hx_ab
      have hq_r : f x ∈ segSet r := (hsegSet_eq r).symm ▸ ⟨x, hxr, rfl⟩
      rw [segment_eq_image] at hq
      obtain ⟨τ, hτ0, hq_eq⟩ := hq
      dsimp only at hq_eq
      by_cases hr_j : r = j
      · rw [hr_j] at hxr
        have h1 := hc_off_line δ j τ
        rw [hq_eq, hfx_seg j x hxr, add_sub_cancel_left, det2_smul_right,
          det2_self, mul_zero] at h1
        linarith [hδ.1]
      · by_cases hr_prev : r = subdiv_prevIdx j
        · have hi : subdiv_nextIdx r = j := by rw [hr_prev, subdiv_next_prev]
          have hxr_vec : f x - vtx j =
              -((p r.succ - x) / (p r.succ - p r.castSucc) * len r) • uvec r := by
            have hvtx_j : vtx j = vtx r + len r • uvec r := by
              have hs := hseg_vec r; rw [hi] at hs; exact eq_add_of_sub_eq' hs
            rw [hfx_seg r x hxr, hvtx_j]
            have hfrac : (x - p r.castSucc) / (p r.succ - p r.castSucc) * len r - len r =
                -((p r.succ - x) / (p r.succ - p r.castSucc) * len r) := by
              field_simp [(sub_pos.mpr (hp.1.apply_castSucc_lt_succ r)).ne']; ring
            calc (vtx r + ((x - p r.castSucc) / (p r.succ - p r.castSucc) * len r) • uvec r) -
                  (vtx r + len r • uvec r)
                = (((x - p r.castSucc) / (p r.succ - p r.castSucc) * len r) - len r) • uvec r := by
                  module
              _ = _ := by rw [hfrac, neg_smul]
          have hs_nn : 0 ≤ (p r.succ - x) / (p r.succ - p r.castSucc) * len (subdiv_prevIdx j) :=
            mul_nonneg (div_nonneg (sub_nonneg.mpr hxr.2)
              (sub_pos.mpr (hp.1.apply_castSucc_lt_succ r)).le) (hlen_pos _).le
          rw [hr_prev] at hs_nn
          rcases le_or_gt (det2 (uvec (subdiv_prevIdx j)) (uvec j)) 0 with hturn | hturn
          · have hfx_det : det2 (uvec j) (f x - vtx j) ≤ 0 := by
              rw [hxr_vec, hr_prev, det2_smul_right, det2_antisymm]; nlinarith
            have hline := hc_off_line δ j τ; rw [hq_eq] at hline; linarith [hδ.1]
          · have h_at0 : 0 < det2 (uvec (subdiv_prevIdx j)) (c_off δ j - vtx j) := by
              have h1 : c_off δ j - vtx j = δ • miter j := by dsimp [c_off]; module
              rw [h1, det2_smul_right, hdet_in j, mul_one]; exact hδ.1
            have h_at1 :
                0 < det2 (uvec (subdiv_prevIdx j)) (c_off δ (subdiv_nextIdx j) - vtx j) := by
              have h1 : c_off δ (subdiv_nextIdx j) - vtx j =
                  len j • uvec j + δ • miter (subdiv_nextIdx j) := by
                dsimp [c_off]; rw [← hseg_vec j]; module
              rw [h1, det2_add_right, det2_smul_right (len j), det2_smul_right δ]
              have hbd := (hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
                (hδ_prev_le j)
              rw [show turnPrev j = len j * det2 (uvec (subdiv_prevIdx j)) (uvec j) /
                (1 + |det2 (uvec (subdiv_prevIdx j)) (miter (subdiv_nextIdx j))|) by
                dsimp [turnPrev]; simp only [hturn, ↓reduceIte]] at hbd
              have hmul := (le_div_iff₀ (by positivity)).mp hbd
              have habs := neg_abs_le (det2 (uvec (subdiv_prevIdx j)) (miter (subdiv_nextIdx j)))
              nlinarith [hδ.1]
            have h_comb : 0 < det2 (uvec (subdiv_prevIdx j)) (f x - vtx j) := by
              rw [← hq_eq, show ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) - vtx j =
                  (1 - τ) • (c_off δ j - vtx j) + τ • (c_off δ (subdiv_nextIdx j) - vtx j) by
                  module, det2_add_right, det2_smul_right, det2_smul_right]
              rcases eq_or_lt_of_le hτ0.1 with rfl | hτ0'
              · simp only [sub_zero, zero_mul, add_zero, one_mul]; exact h_at0
              · rcases eq_or_lt_of_le hτ0.2 with rfl | hτ1'
                · simp only [sub_self, zero_mul, zero_add, one_mul]; exact h_at1
                · exact add_pos (mul_pos (sub_pos.mpr hτ1') h_at0) (mul_pos hτ0' h_at1)
            have h_zero : det2 (uvec (subdiv_prevIdx j)) (f x - vtx j) = 0 := by
              rw [hxr_vec, hr_prev, det2_smul_right, det2_self]; simp
            linarith
        · by_cases hr_next : r = subdiv_nextIdx j
          · have hxr_vec : f x - vtx (subdiv_nextIdx j) =
                ((x - p r.castSucc) / (p r.succ - p r.castSucc) * len r) • uvec r := by
              rw [hfx_seg r x hxr, hr_next]; dsimp [vtx]; rw [← hr_next]; module
            have hs_nn : 0 ≤ (x - p r.castSucc) / (p r.succ - p r.castSucc) * len r :=
              mul_nonneg (div_nonneg (sub_nonneg.mpr hxr.1)
                (sub_pos.mpr (hp.1.apply_castSucc_lt_succ r)).le) (hlen_pos _).le
            rw [hr_next] at hxr_vec hs_nn
            rcases le_or_gt (det2 (uvec j) (uvec (subdiv_nextIdx j))) 0 with hturn | hturn
            · have hfx_det : det2 (uvec j) (f x - vtx j) ≤ 0 := by
                rw [show f x - vtx j = len j • uvec j + (f x - vtx (subdiv_nextIdx j)) by
                  rw [← hseg_vec j]; module, det2_add_right, det2_smul_right, det2_self,
                  mul_zero, zero_add, hxr_vec, det2_smul_right]
                exact mul_nonpos_of_nonneg_of_nonpos hs_nn hturn
              have hline := hc_off_line δ j τ; rw [hq_eq] at hline; linarith [hδ.1]
            · have h_at1 : 0 < det2 (uvec (subdiv_nextIdx j))
                  (c_off δ (subdiv_nextIdx j) - vtx (subdiv_nextIdx j)) := by
                have h1 : c_off δ (subdiv_nextIdx j) - vtx (subdiv_nextIdx j) =
                    δ • miter (subdiv_nextIdx j) := by dsimp [c_off]; module
                rw [h1, det2_smul_right δ, hdet_out (subdiv_nextIdx j), mul_one]
                exact hδ.1
              have h_at0 : 0 < det2 (uvec (subdiv_nextIdx j))
                  (c_off δ j - vtx (subdiv_nextIdx j)) := by
                have h1 : c_off δ j - vtx (subdiv_nextIdx j) = -(len j • uvec j) + δ • miter j := by
                  dsimp [c_off]; rw [← hseg_vec j]; module
                rw [h1, det2_add_right, det2_neg_right, det2_smul_right (len j), det2_smul_right δ,
                  det2_antisymm (uvec (subdiv_nextIdx j)) (uvec j)]
                have hbd := (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
                  (hδ_next_le j)
                rw [show turnNext j = len j * det2 (uvec j) (uvec (subdiv_nextIdx j)) /
                  (1 + |det2 (uvec (subdiv_nextIdx j)) (miter j)|) by
                  dsimp [turnNext]; simp only [hturn, ↓reduceIte]] at hbd
                have hmul := (le_div_iff₀ (by positivity)).mp hbd
                have habs := neg_abs_le (det2 (uvec (subdiv_nextIdx j)) (miter j))
                nlinarith [hδ.1]
              have h_comb : 0 < det2 (uvec (subdiv_nextIdx j)) (f x - vtx (subdiv_nextIdx j)) := by
                rw [← hq_eq, show ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) -
                    vtx (subdiv_nextIdx j) = (1 - τ) • (c_off δ j - vtx (subdiv_nextIdx j)) +
                    τ • (c_off δ (subdiv_nextIdx j) - vtx (subdiv_nextIdx j)) by module,
                  det2_add_right, det2_smul_right, det2_smul_right]
                rcases eq_or_lt_of_le hτ0.1 with rfl | hτ0'
                · simp only [sub_zero, zero_mul, add_zero, one_mul]; exact h_at0
                · rcases eq_or_lt_of_le hτ0.2 with rfl | hτ1'
                  · simp only [sub_self, zero_mul, zero_add, one_mul]; exact h_at1
                  · exact add_pos (mul_pos (sub_pos.mpr hτ1') h_at0) (mul_pos hτ0' h_at1)
              have h_zero : det2 (uvec (subdiv_nextIdx j)) (f x - vtx (subdiv_nextIdx j)) = 0 := by
                rw [hxr_vec, det2_smul_right, det2_self, mul_zero]
              linarith
          · have hq_base : (1 - τ) • vtx j + τ • vtx (subdiv_nextIdx j) ∈ segSet j := by
              rw [show segSet j = segment ℝ (vtx j) (vtx (subdiv_nextIdx j)) by rfl,
                segment_eq_image]
              exact ⟨τ, hτ0, rfl⟩
            have hdist_q :
                dist (f x) ((1 - τ) • vtx j + τ • vtx (subdiv_nextIdx j)) ≤ δ * M_mit := by
              rw [← hq_eq, dist_eq_norm,
                show ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) -
                  ((1 - τ) • vtx j + τ • vtx (subdiv_nextIdx j)) =
                  δ • ((1 - τ) • miter j + τ • miter (subdiv_nextIdx j)) by dsimp [c_off]; module,
                norm_smul, Real.norm_of_nonneg hδ.1.le]
              refine mul_le_mul_of_nonneg_left ?_ hδ.1.le
              calc ‖(1 - τ) • miter j + τ • miter (subdiv_nextIdx j)‖
                  ≤ ‖(1 - τ) • miter j‖ + ‖τ • miter (subdiv_nextIdx j)‖ := norm_add_le _ _
                _ = (1 - τ) * ‖miter j‖ + τ * ‖miter (subdiv_nextIdx j)‖ := by
                    rw [norm_smul (1 - τ), norm_smul τ, Real.norm_of_nonneg (sub_nonneg.mpr hτ0.2),
                      Real.norm_of_nonneg hτ0.1]
                _ ≤ (1 - τ) * M_mit + τ * M_mit := by
                    exact add_le_add (mul_le_mul_of_nonneg_left (hM_mit _) (sub_nonneg.mpr hτ0.2))
                      (mul_le_mul_of_nonneg_left (hM_mit _) hτ0.1)
                _ = M_mit := by ring
            have hsetDist : setDist (segSet j) (segSet r) ≤ δ * M_mit :=
              (setDist_le_dist hq_base hq_r).trans (by rw [dist_comm]; exact hdist_q)
            have hbd := (hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))).trans
              ((hδ_dist_le j).trans (Finset.min'_le _ _
                (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
            rw [show distFin (j, r) = setDist (segSet j) (segSet r) / (2 * M_mit) by
              dsimp [distFin]; split_ifs with h'
              · rfl
              · exact absurd ⟨hr_prev, hr_j, hr_next⟩ h'] at hbd
            have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_mit)).mp hbd
            have hpos_sd := hseg_disj j r hr_prev hr_j hr_next
            nlinarith [hδ.1]
    intro δ hδ j q hq
    have hq_not : q ∈ (intervalImage f a b)ᶜ := Set.disjoint_left.mp (hdisj_all δ hδ j) hq
    rw [segment_eq_image] at hq; obtain ⟨τ, hτ, rfl⟩ := hq
    let y : Plane := (1 - τ) • vtx j + τ • vtx (subdiv_nextIdx j)
    let g_drop : ℝ → Plane := fun s ↦
      (1 - s) • ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j)) + s • y
    have hdrop_open : openImage g_drop 0 1 ⊆ (intervalImage f a b)ᶜ := by
      rintro z ⟨s, hs, rfl⟩
      have hs_δ : (1 - s) * δ ∈ Ioc (0 : ℝ) δ₀ :=
        ⟨mul_pos (sub_pos.mpr hs.2) hδ.1,
          (mul_le_of_le_one_left hδ.1.le (by linarith [hs.1])).trans hδ.2⟩
      refine Set.disjoint_left.mp (hdisj_all ((1 - s) * δ) hs_δ j) ?_
      rw [segment_eq_image]
      refine ⟨τ, hτ, ?_⟩
      change (1 - τ) • c_off ((1 - s) * δ) j + τ • c_off ((1 - s) * δ) (subdiv_nextIdx j) =
        g_drop s
      dsimp [g_drop, y, c_off]; module
    have hqy_ne : (1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j) ≠ y := fun heq ↦ hq_not (by
      have hy_mem : y ∈ segSet j := by
        rw [show segSet j = segment ℝ (vtx j) (vtx (subdiv_nextIdx j)) by rfl, segment_eq_image]
        exact ⟨τ, hτ, rfl⟩
      rw [hsegSet_eq j] at hy_mem; obtain ⟨x, hx, hfx⟩ := hy_mem
      exact ⟨x, Icc_subset_Icc (hp.1.isIntervalSubdivision.mem_Icc j.castSucc).1
        (hp.1.isIntervalSubdivision.mem_Icc j.succ).2 hx, hfx.trans heq.symm⟩)
    have hvel : IsLeftVel g_drop 0 1
        (y - ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j))) := by
      rw [isLeftVel_def]
      exact ⟨sub_ne_zero.mpr hqy_ne.symm, 1, zero_lt_one, by norm_num, fun s _ ↦ by
        simp only [g_drop, sub_self, zero_smul, zero_add, one_smul]; module⟩
    have hqy_vec : -(y - ((1 - τ) • c_off δ j + τ • c_off δ (subdiv_nextIdx j))) =
        δ • ((1 - τ) • miter j + τ • miter (subdiv_nextIdx j)) := by dsimp [y, c_off]; module
    have hmit_left :
        ∀ r : Fin (k + 1), OnLeftAtVertex (uvec (subdiv_prevIdx r)) (uvec r) (miter r) := by
      intro r; rw [onLeftAtVertex_def]
      rcases lt_trichotomy (det2 (uvec (subdiv_prevIdx r)) (uvec r)) 0 with h | h | h
      · exact Or.inr (Or.inl ⟨h, Or.inl (by rw [hdet_in r]; exact zero_lt_one)⟩)
      · exact Or.inr (Or.inr ⟨h, by rw [hdet_out r]; exact zero_lt_one⟩)
      · exact Or.inl ⟨h, by rw [hdet_in r]; exact zero_lt_one,
          by rw [hdet_out r]; exact zero_lt_one⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · obtain ⟨α_in, hα_in, α_out, hα_out, hdir⟩ := hdirs_vtx j
      refine ⟨hq_not, g_drop, p j.castSucc, α_in • uvec (subdiv_prevIdx j), α_out • uvec j, _,
        (isPLArc_lineMap hqy_ne).1, by simp [g_drop], by simp [g_drop, y, vtx], hdrop_open,
        hdir, hvel, ?_⟩
      rw [hqy_vec, show (1 - (0 : ℝ)) • miter j + (0 : ℝ) • miter (subdiv_nextIdx j) = miter j by
        module, onLeftAtVertex_smul_iff hα_in hα_out hδ.1]
      exact hmit_left j
    · rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
      · obtain ⟨α_in, hα_in, α_out, hα_out, hdir⟩ := hdirs_vtx (subdiv_nextIdx j)
        refine ⟨hq_not, g_drop, p (subdiv_nextIdx j).castSucc,
          α_in • uvec (subdiv_prevIdx (subdiv_nextIdx j)), α_out • uvec (subdiv_nextIdx j), _,
          (isPLArc_lineMap hqy_ne).1, by simp [g_drop], by simp [g_drop, y, vtx], hdrop_open,
          hdir, hvel, ?_⟩
        rw [hqy_vec, show (1 - (1 : ℝ)) • miter j + (1 : ℝ) • miter (subdiv_nextIdx j) =
          miter (subdiv_nextIdx j) by module, onLeftAtVertex_smul_iff hα_in hα_out hδ.1]
        exact hmit_left (subdiv_nextIdx j)
      · have hlt := hp.1.apply_castSucc_lt_succ j
        set t_int : ℝ := (1 - τ) * p j.castSucc + τ * p j.succ
        have ht_Ioo : t_int ∈ Ioo (p j.castSucc) (p j.succ) := by
          constructor <;> dsimp [t_int] <;> nlinarith
        have hft_int : f t_int = y := by
          rw [hfx_seg j t_int (Ioo_subset_Icc_self ht_Ioo), ← smul_smul, ← hseg_vec j]
          rw [show (t_int - p j.castSucc) / (p j.succ - p j.castSucc) = τ by
            dsimp [t_int]; field_simp [(sub_pos.mpr hlt).ne']; ring]
          dsimp [y, vtx]; module
        have hdir_int := isCircuitDirsAt_interior hp j ht_Ioo (hlen_pos j) (huvec_ne j)
          (by rw [← hvtx_succ j]; exact hseg_vec j)
        set α : ℝ := len j / (p j.succ - p j.castSucc)
        have hα : 0 < α := div_pos (hlen_pos j) (sub_pos.mpr hlt)
        refine ⟨hq_not, g_drop, t_int, α • uvec j, α • uvec j, _, (isPLArc_lineMap hqy_ne).1,
          by simp [g_drop], by simp [g_drop, hft_int], hdrop_open, hdir_int, hvel, ?_⟩
        rw [hqy_vec, onLeftAtVertex_self, det2_smul_left, det2_smul_right δ, det2_add_right,
          det2_smul_right (1 - τ), det2_smul_right τ, hdet_out j, hdet_in_succ j]
        nlinarith [hα, hδ.1]
  · intro δ hδ g t v_in v_out v_g hg hg1 hopen hdir hvel hL
    rw [isLeftVel_def] at hvel
    obtain ⟨_, εg, hεg, hεg0, hgv⟩ := hvel
    have hdir_mem : t ∈ Ico a b := by
      have h := hdir; rw [isCircuitDirsAt_def] at h; exact h.1
    obtain ⟨j, hj_mem, -⟩ := hp.1.isIntervalSubdivision.existsUnique_mem_Ico hdir_mem
    by_cases htj : t = p j.castSucc
    · obtain ⟨α_in, hα_in, α_out, hα_out, hdir_v⟩ := hdirs_vtx j
      obtain ⟨rfl, rfl⟩ := hdir.unique (htj ▸ hdir_v)
      have hL_unit := (onLeftAtVertex_smul_iff hα_in hα_out one_pos).mp
        (by simpa only [one_smul] using hL)
      rcases le_or_gt (det2 (miter j) (-v_g)) 0 with hside | hside
      · set α0 := det2 (uvec j) (-v_g); set β0 := -det2 (miter j) (-v_g)
        have hβ0_nn : 0 ≤ β0 := by dsimp [β0]; linarith
        have hdecomp : -v_g = α0 • miter j + β0 • uvec j := by
          have h := det2_smul_eq (miter j) (uvec j) (-v_g)
          rw [det2_antisymm (miter j), hdet_out j, neg_one_smul] at h
          have hneg : -v_g = -(det2 (-v_g) (uvec j) • miter j +
              det2 (miter j) (-v_g) • uvec j) := by rw [← h]; simp
          rw [hneg, det2_antisymm (-v_g) (uvec j)]; dsimp [α0, β0]; module
        have hα_pos : 0 < α0 := by
          rw [onLeftAtVertex_def] at hL_unit
          rcases hL_unit with ⟨_, _, h⟩ | ⟨hturn, h1 | h2⟩ | ⟨_, h⟩
          · exact h
          · rw [hdecomp, det2_add_right, det2_smul_right α0, det2_smul_right β0,
              hdet_in j] at h1
            nlinarith [hβ0_nn]
          · exact h2
          · exact h
        let dj : ℝ := det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j))
        set denom1 : ℝ := β0 / α0 + |dj| + 1 / α0 + 1
        have hdenom1_pos : 0 < denom1 := by positivity
        set δ₁ : ℝ := min δ (min (εg * α0 / 2) (len j / denom1))
        have hδ₁_pos : 0 < δ₁ := lt_min hδ.1 (lt_min (by positivity)
          (div_pos (hlen_pos j) hdenom1_pos))
        refine ⟨δ₁, ⟨hδ₁_pos, min_le_left _ _⟩, fun δ' hδ' ↦ ⟨j, g (1 - δ' / α0), ?_, ?_⟩⟩
        · have h1 : δ' ≤ εg * α0 / 2 := hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr (by linarith)
          exact ⟨1 - δ' / α0, ⟨by linarith, sub_lt_self _ (div_pos hδ'.1 hα_pos)⟩, rfl⟩
        · have hδ'ε : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr
            (by linarith [hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))])
          have hg_val : g (1 - δ' / α0) = c_off δ' j + (δ' * (β0 / α0)) • uvec j := by
            rw [hgv (1 - δ' / α0) ⟨by linarith, by linarith [div_pos hδ'.1 hα_pos]⟩, hg1, htj]
            change vtx j + (1 - δ' / α0 - 1) • v_g = _
            rw [show (1 - δ' / α0 - 1) • v_g = (δ' / α0) • (-v_g) by module, hdecomp, smul_add,
              smul_smul (δ' / α0) α0, smul_smul (δ' / α0) β0, div_mul_cancel₀ _ hα_pos.ne']
            dsimp [c_off]; rw [show δ' / α0 * β0 = δ' * (β0 / α0) by ring]; module
          have hlen_bd : δ' * (β0 / α0) ≤ len j + δ' * dj := by
            have h2 : δ' * denom1 ≤ len j := (le_div_iff₀ hdenom1_pos).mp
              (hδ'.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
            dsimp [denom1] at h2
            have hle : β0 / α0 - dj ≤ β0 / α0 + |dj| + 1 / α0 + 1 := by
              linarith only [neg_abs_le dj, div_nonneg zero_le_one hα_pos.le]
            have hmul := (mul_le_mul_of_nonneg_left hle hδ'.1.le).trans h2
            linarith only [hmul]
          rw [hg_val]
          have hδ'_len : δ' ∈ Ioc (0 : ℝ) δ_len := ⟨hδ'.1,
            (hδ'.2.trans (min_le_left _ _)).trans
              (hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
          have hseg := mem_segment_unit_iff (x := c_off δ' j) (u := uvec j)
            (hδ_len_ok δ' hδ'_len j).le
            (mul_nonneg hδ'.1.le (div_nonneg hβ0_nn hα_pos.le)) hlen_bd
          rwa [← hc_off_seg_vec δ' j, add_sub_cancel] at hseg
      · set i := subdiv_prevIdx j
        have hi_next : subdiv_nextIdx i = j := subdiv_next_prev j
        set α0 := det2 (uvec i) (-v_g); set β0 := det2 (miter j) (-v_g)
        have hdecomp : -v_g = α0 • miter j + β0 • (-uvec i) := by
          have h := det2_smul_eq (miter j) (-uvec i) (-v_g)
          rw [det2_neg_right, det2_antisymm (miter j), hdet_in j, neg_neg, one_smul] at h
          rw [h, det2_neg_right, det2_antisymm (-v_g) (uvec i)]; dsimp [α0, β0]; module
        have hα_pos : 0 < α0 := by
          rw [onLeftAtVertex_def] at hL_unit
          rcases hL_unit with ⟨_, h, _⟩ | ⟨hturn, h1 | h2⟩ | ⟨hturn, h⟩
          · exact h
          · exact h1
          · rw [hdecomp, det2_add_right, det2_smul_right α0, det2_smul_right β0, det2_neg_right,
              hdet_out j, det2_antisymm (uvec j) (uvec i)] at h2
            nlinarith
          · obtain ⟨t₀, ht₀, hteq⟩ := exists_pos_smul_of_det2_zero (huvec_ne i) (huvec_ne j)
              hturn (hno_back_vtx j)
            rw [hteq, det2_smul_left] at h; exact (mul_pos_iff_of_pos_left ht₀).mp h
        let di : ℝ := det2 (miter j - miter i) (rot90 (uvec i))
        set denom1 : ℝ := β0 / α0 + |di| + 1 / α0 + 1
        have hdenom1_pos : 0 < denom1 := by positivity
        set δ₁ : ℝ := min δ (min (εg * α0 / 2) (len i / denom1))
        have hδ₁_pos : 0 < δ₁ := lt_min hδ.1 (lt_min (by positivity)
          (div_pos (hlen_pos i) hdenom1_pos))
        refine ⟨δ₁, ⟨hδ₁_pos, min_le_left _ _⟩, fun δ' hδ' ↦ ⟨i, g (1 - δ' / α0), ?_, ?_⟩⟩
        · have h1 : δ' ≤ εg * α0 / 2 := hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr (by linarith)
          exact ⟨1 - δ' / α0, ⟨by linarith, sub_lt_self _ (div_pos hδ'.1 hα_pos)⟩, rfl⟩
        · have hδ'ε : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr
            (by linarith [hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))])
          have hg_val : g (1 - δ' / α0) = c_off δ' j + (δ' * (β0 / α0)) • (-uvec i) := by
            rw [hgv (1 - δ' / α0) ⟨by linarith, by linarith [div_pos hδ'.1 hα_pos]⟩, hg1, htj]
            change vtx j + (1 - δ' / α0 - 1) • v_g = _
            rw [show (1 - δ' / α0 - 1) • v_g = (δ' / α0) • (-v_g) by module, hdecomp, smul_add,
              smul_smul (δ' / α0) α0, smul_smul (δ' / α0) β0, div_mul_cancel₀ _ hα_pos.ne']
            dsimp [c_off]; rw [show δ' / α0 * β0 = δ' * (β0 / α0) by ring]; module
          have hlen_bd : δ' * (β0 / α0) ≤ len i + δ' * di := by
            have h2 : δ' * denom1 ≤ len i := (le_div_iff₀ hdenom1_pos).mp
              (hδ'.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
            dsimp [denom1] at h2
            have hle : β0 / α0 - di ≤ β0 / α0 + |di| + 1 / α0 + 1 := by
              linarith only [neg_abs_le di, div_nonneg zero_le_one hα_pos.le]
            have hmul := (mul_le_mul_of_nonneg_left hle hδ'.1.le).trans h2
            linarith only [hmul]
          rw [hg_val, segment_symm]
          have hδ'_len : δ' ∈ Ioc (0 : ℝ) δ_len := ⟨hδ'.1,
            (hδ'.2.trans (min_le_left _ _)).trans
              (hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
          have hL_pos := hδ_len_ok δ' hδ'_len i
          rw [hi_next] at hL_pos
          have hseg := mem_segment_unit_iff (x := c_off δ' j) (u := -uvec i) hL_pos.le
            (mul_nonneg hδ'.1.le (div_nonneg hside.le hα_pos.le)) hlen_bd
          have hneg_vec : c_off δ' j - c_off δ' i = (len i + δ' * di) • uvec i := by
            have h := hc_off_seg_vec δ' i; rwa [hi_next] at h
          rw [hi_next]
          rwa [show c_off δ' j + (len i + δ' * di) • (-uvec i) = c_off δ' i by
            rw [smul_neg, ← hneg_vec]; module] at hseg
    · have ht_Ioo : t ∈ Ioo (p j.castSucc) (p j.succ) :=
        ⟨lt_of_le_of_ne hj_mem.1 (Ne.symm htj), hj_mem.2⟩
      have hlt := hp.1.apply_castSucc_lt_succ j
      have hden_pos : 0 < p j.succ - p j.castSucc := sub_pos.mpr hlt
      have hdir_int := isCircuitDirsAt_interior hp j ht_Ioo (hlen_pos j) (huvec_ne j)
        (by rw [← hvtx_succ j]; exact hseg_vec j)
      obtain ⟨rfl, rfl⟩ := hdir.unique hdir_int
      set α : ℝ := len j / (p j.succ - p j.castSucc)
      have hα : 0 < α := div_pos (hlen_pos j) hden_pos
      rw [onLeftAtVertex_self, det2_smul_left] at hL
      set α0 := det2 (uvec j) (-v_g)
      have hα_pos : 0 < α0 := (mul_pos_iff_of_pos_left hα).mp hL
      set τ0 := (t - p j.castSucc) / (p j.succ - p j.castSucc)
      set s0 := τ0 * len j
      have hs0_pos : 0 < s0 := mul_pos (div_pos (sub_pos.mpr ht_Ioo.1) hden_pos) (hlen_pos j)
      have hs0_lt : s0 < len j := by
        have hτ1 : τ0 < 1 := (div_lt_one hden_pos).mpr (sub_lt_sub_right ht_Ioo.2 _)
        calc s0 = τ0 * len j := rfl
          _ < 1 * len j := mul_lt_mul_of_pos_right hτ1 (hlen_pos j)
          _ = len j := one_mul _
      have hft_eq : f t = vtx j + s0 • uvec j :=
        hfx_seg j t (Ioo_subset_Icc_self ht_Ioo)
      set coeff_s : ℝ := det2 (-v_g) (rot90 (uvec j)) / α0 - det2 (miter j) (rot90 (uvec j))
      let dj : ℝ := det2 (miter (subdiv_nextIdx j) - miter j) (rot90 (uvec j))
      have hdecomp_vg : -v_g = α0 • miter j +
          (det2 (-v_g) (rot90 (uvec j)) - α0 * det2 (miter j) (rot90 (uvec j))) • uvec j := by
        have h := det2_smul_eq (miter j) (uvec j) (-v_g)
        have hmu : det2 (miter j) (uvec j) = -1 := by rw [det2_antisymm, hdet_out j]
        rw [hmu, neg_one_smul] at h
        have hm : miter j = det2 (miter j) (rot90 (uvec j)) • uvec j + rot90 (uvec j) := by
          have ho := det2_smul_eq (rot90 (uvec j)) (uvec j) (miter j)
          have hd : det2 (rot90 (uvec j)) (uvec j) = -1 := by
            rw [det2_antisymm, det2_self_rot90, ← norm_sq_plane, huvec_norm]; norm_num
          rw [hd, neg_one_smul] at ho
          have ho' : miter j = -(det2 (miter j) (uvec j) • rot90 (uvec j) +
              det2 (rot90 (uvec j)) (miter j) • uvec j) := by rw [← ho]; simp
          have hd2 : det2 (rot90 (uvec j)) (miter j) = -det2 (miter j) (rot90 (uvec j)) :=
            det2_antisymm _ _
          conv_lhs => rw [ho', hmu, hd2]
          module
        have hdet_m : det2 (miter j) (-v_g) =
            α0 * det2 (miter j) (rot90 (uvec j)) - det2 (-v_g) (rot90 (uvec j)) := by
          conv_lhs =>
            rw [hm, det2_add_left, det2_smul_left (det2 (miter j) (rot90 (uvec j))),
              det2_antisymm (rot90 (uvec j)) (-v_g)]
          dsimp [α0]; ring
        have hneg : -v_g = -(det2 (-v_g) (uvec j) • miter j +
            det2 (miter j) (-v_g) • uvec j) := by rw [← h]; simp
        have hdet_v : det2 (-v_g) (uvec j) = -α0 := det2_antisymm _ _
        conv_lhs => rw [hneg, hdet_v, hdet_m]
        module
      set margin : ℝ := min s0 (len j - s0)
      set denom1 : ℝ := |coeff_s| + |dj| + 1 / α0 + 1
      have hdenom1_pos : 0 < denom1 := by positivity
      set δ₁ : ℝ := min δ (min (εg * α0 / 2) (margin / denom1))
      have hδ₁_pos : 0 < δ₁ := lt_min hδ.1 (lt_min (by positivity)
        (div_pos (lt_min hs0_pos (sub_pos.mpr hs0_lt)) hdenom1_pos))
      refine ⟨δ₁, ⟨hδ₁_pos, min_le_left _ _⟩, fun δ' hδ' ↦ ⟨j, g (1 - δ' / α0), ?_, ?_⟩⟩
      · have h1 : δ' ≤ εg * α0 / 2 := hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr (by linarith)
        exact ⟨1 - δ' / α0, ⟨by linarith, sub_lt_self _ (div_pos hδ'.1 hα_pos)⟩, rfl⟩
      · have hδ'ε : δ' / α0 ≤ εg / 2 := (div_le_iff₀ hα_pos).mpr
          (by linarith [hδ'.2.trans ((min_le_right _ _).trans (min_le_left _ _))])
        have hbd_margin : δ' * (|coeff_s| + |dj|) ≤ margin := by
          have h2 : δ' * denom1 ≤ margin := (le_div_iff₀ hdenom1_pos).mp
            (hδ'.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
          dsimp [denom1] at h2
          have hle : |coeff_s| + |dj| ≤ |coeff_s| + |dj| + 1 / α0 + 1 := by
            linarith only [div_nonneg zero_le_one hα_pos.le]
          exact (mul_le_mul_of_nonneg_left hle hδ'.1.le).trans h2
        have hs_lo : 0 ≤ s0 + δ' * coeff_s := by
          have h1 : δ' * (-coeff_s) ≤ s0 :=
            (mul_le_mul_of_nonneg_left
              (by linarith only [neg_abs_le coeff_s, abs_nonneg dj]) hδ'.1.le).trans
              (hbd_margin.trans (min_le_left _ _))
          linarith only [h1]
        have hs_hi : s0 + δ' * coeff_s ≤ len j + δ' * dj := by
          have h1 : δ' * (coeff_s - dj) ≤ len j - s0 :=
            (mul_le_mul_of_nonneg_left
              (by linarith only [le_abs_self coeff_s, neg_abs_le dj]) hδ'.1.le).trans
              (hbd_margin.trans (min_le_right _ _))
          linarith only [h1]
        have hg_val : g (1 - δ' / α0) = c_off δ' j + (s0 + δ' * coeff_s) • uvec j := by
          rw [hgv (1 - δ' / α0) ⟨by linarith, by linarith [div_pos hδ'.1 hα_pos]⟩, hg1, hft_eq]
          have hstep : ((1 - δ' / α0) - 1) • v_g = (δ' / α0) • (-v_g) := by module
          have hsc : δ' / α0 * (det2 (-v_g) (rot90 (uvec j)) -
              α0 * det2 (miter j) (rot90 (uvec j))) = δ' * coeff_s := by
            dsimp [coeff_s]
            have hα_ne : α0 ≠ 0 := hα_pos.ne'
            field_simp
          rw [add_assoc, hstep, hdecomp_vg, smul_add,
            smul_smul (δ' / α0) α0,
            smul_smul (δ' / α0) (det2 (-v_g) (rot90 (uvec j)) -
              α0 * det2 (miter j) (rot90 (uvec j))),
            div_mul_cancel₀ _ hα_pos.ne', hsc]
          dsimp [c_off]; module
        rw [hg_val]
        have hδ'_len : δ' ∈ Ioc (0 : ℝ) δ_len := ⟨hδ'.1,
          (hδ'.2.trans (min_le_left _ _)).trans
            (hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
        have hseg := mem_segment_unit_iff (x := c_off δ' j) (u := uvec j)
          (hδ_len_ok δ' hδ'_len j).le hs_lo hs_hi
        rwa [← hc_off_seg_vec δ' j, add_sub_cancel] at hseg

end Papers.arxiv_2604_04296
