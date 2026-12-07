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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2604_04296.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thomassen's Parity Function for Piecewise-Linear Circuits

Formalization of Thomassen's vertical-ray crossing parity argument (first part of Claim 1) from
Martin Klazar's paper *"Thomassen's proof and Filippov's proof of the Weak Jordan Theorem"*
(`arXiv:2604.04296v4`, Section 2, Claim 1), in Lean with standard axioms:

- `segUpperCross` and `stripIndicator`: segment upper-vertical-ray crossing indicator and
  horizontal strip endpoint indicator in `ZMod 2`.
- `IsPLSubdiv` and `subdivUpperRayParity`: strict PL subdivisions and their vertical-ray parity
  sums, proved invariant under common refinement of subdivisions.
- `thomassenParity`: canonical vertical-ray parity function on `Plane`, proved locally constant
  (hence `ContinuousOn`) on the complement of a PL circuit and taking both values `0` and `1`,
  yielding `exists_continuousOn_compl_plCircuit_eq_pair` (`\label{sec_Thomassen}`, Claim 1),
  `not_isConnected_compl_plCircuit`, and `exists_cuts_compl_plCircuit`.

## Main declarations

- `Papers.arxiv_2604_04296.segUpperCross`, `Papers.arxiv_2604_04296.stripIndicator`,
  `Papers.arxiv_2604_04296.IsPLSubdiv`, `Papers.arxiv_2604_04296.subdivUpperRayParity`,
  `Papers.arxiv_2604_04296.thomassenParity`
- `Papers.arxiv_2604_04296.continuousOn_thomassenParity`
- `Papers.arxiv_2604_04296.exists_thomassenParity_eq_zero`,
  `Papers.arxiv_2604_04296.exists_thomassenParity_eq_one`
- `Papers.arxiv_2604_04296.exists_continuousOn_compl_plCircuit_eq_pair`
- `Papers.arxiv_2604_04296.not_isConnected_compl_plCircuit`
- `Papers.arxiv_2604_04296.exists_cuts_compl_plCircuit`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, lines 582–622):
  first part of Claim 1 (disconnection of $\mathbb{R}^2 \setminus f[I]$ by vertical-ray parity).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

/-! ### Segment Crossing Indicator and Strip Telescoping -/

/-- Upper-vertical-ray crossing parity (`1` in `ZMod 2` when `coordX c` lies in the half-open
horizontal span between `coordX A` and `coordX B` and `coordY c` lies strictly below the
segment height at `coordX c`, and `0` otherwise). -/
noncomputable def segUpperCross (A B c : Plane) : ZMod 2 :=
  if (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
      (coordX B ≤ coordX c ∧ coordX c < coordX A) then
    if coordY c < coordY A + (coordX c - coordX A) / (coordX B - coordX A) *
        (coordY B - coordY A) then
      1
    else 0
  else 0

/-- Definitional expansion of `segUpperCross`. -/
theorem segUpperCross_def (A B c : Plane) :
    segUpperCross A B c =
      if (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
          (coordX B ≤ coordX c ∧ coordX c < coordX A) then
        if coordY c < coordY A + (coordX c - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A) then
          1
        else 0
      else 0 := rfl

/-- Symmetry of `segUpperCross` in the two segment endpoints. -/
theorem segUpperCross_comm (A B c : Plane) :
    segUpperCross A B c = segUpperCross B A c := by
  rw [segUpperCross_def, segUpperCross_def]
  by_cases h : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
      (coordX B ≤ coordX c ∧ coordX c < coordX A)
  · have hne : coordX B - coordX A ≠ 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact sub_ne_zero.mpr (by linarith)
    have hne' : coordX A - coordX B ≠ 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact sub_ne_zero.mpr (by linarith)
    have hy : coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) =
        coordY B + (coordX c - coordX B) / (coordX A - coordX B) * (coordY A - coordY B) := by
      field_simp [hne, hne']
      ring
    rw [ite_eq_left h, ite_eq_left h.symm, hy]
  · have h' : ¬ ((coordX B ≤ coordX c ∧ coordX c < coordX A) ∨
        (coordX A ≤ coordX c ∧ coordX c < coordX B)) := fun hba ↦ h hba.symm
    rw [ite_eq_right h, ite_eq_right h']

private lemma segUpperCross_of_coordX_eq {A B c : Plane} (hAB : coordX A = coordX B) :
    segUpperCross A B c = 0 := by
  rw [segUpperCross_def, hAB]
  have hfalse : ¬ (coordX B ≤ coordX c ∧ coordX c < coordX B) := fun ⟨h1, h2⟩ ↦ h1.not_gt h2
  simp only [hfalse, or_self, ↓reduceIte]

private lemma segUpperCross_planePt_of_lt {A B : Plane} (hAB : coordX A < coordX B) (x y : ℝ) :
    segUpperCross A B (planePt x y) =
      if coordX A ≤ x ∧ x < coordX B then
        if y < coordY A + (x - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) then
          1
        else 0
      else 0 := by
  rw [segUpperCross_def, coordX_planePt, coordY_planePt]
  have hfalse : ¬ (coordX B ≤ x ∧ x < coordX A) := fun ⟨h1, h2⟩ ↦ hAB.not_ge (h1.trans h2.le)
  simp only [hfalse, or_false]

private lemma segUpperCross_mid (A B c : Plane) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    segUpperCross A ((1 - u) • A + u • B) c + segUpperCross ((1 - u) • A + u • B) B c =
      segUpperCross A B c := by
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · have hM : (1 - (0 : ℝ)) • A + (0 : ℝ) • B = A := by module
    rw [hM, segUpperCross_of_coordX_eq rfl, zero_add]
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · have hM : (1 - (1 : ℝ)) • A + (1 : ℝ) • B = B := by module
    rw [hM, segUpperCross_of_coordX_eq rfl, add_zero]
  wlog hAB : coordX A ≤ coordX B generalizing A B u
  · have hlt : coordX B < coordX A := not_le.mp hAB
    set M' : Plane := (1 - (1 - u)) • B + (1 - u) • A
    have hM : (1 - u) • A + u • B = M' := by
      dsimp [M']
      module
    rw [hM, segUpperCross_comm A M' c, segUpperCross_comm M' B c, add_comm,
      segUpperCross_comm A B c]
    exact this B A (by linarith) (by linarith) (by linarith) (by linarith) hlt.le
  set M : Plane := (1 - u) • A + u • B
  rcases eq_or_lt_of_le hAB with hAxB | hAxB
  · have hXM : coordX M = coordX A := by
      simp only [M, coordX_add, coordX_smul, hAxB]
      ring
    rw [segUpperCross_of_coordX_eq hXM.symm, segUpperCross_of_coordX_eq (hXM.trans hAxB),
      segUpperCross_of_coordX_eq hAxB, add_zero]
  · have hden : coordX B - coordX A ≠ 0 := sub_ne_zero.mpr hAxB.ne'
    have hAM : coordX A < coordX M := by
      simp only [M, coordX_add, coordX_smul]
      nlinarith
    have hMB : coordX M < coordX B := by
      simp only [M, coordX_add, coordX_smul]
      nlinarith
    have hden1 : coordX M - coordX A ≠ 0 := sub_ne_zero.mpr hAM.ne'
    have hden2 : coordX B - coordX M ≠ 0 := sub_ne_zero.mpr hMB.ne'
    have hy1 : coordY A + (coordX c - coordX A) / (coordX M - coordX A) * (coordY M - coordY A) =
        coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) := by
      have hMx : coordX M - coordX A = u * (coordX B - coordX A) := by
        simp only [M, coordX_add, coordX_smul]; ring
      have hMy : coordY M - coordY A = u * (coordY B - coordY A) := by
        simp only [M, coordY_add, coordY_smul]; ring
      rw [hMx, hMy]
      field_simp [hu0'.ne', hden]
    have hy2 : coordY M + (coordX c - coordX M) / (coordX B - coordX M) * (coordY B - coordY M) =
        coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) := by
      have hMx : coordX M = coordX A + u * (coordX B - coordX A) := by
        simp only [M, coordX_add, coordX_smul]; ring
      have hMy : coordY M = coordY A + u * (coordY B - coordY A) := by
        simp only [M, coordY_add, coordY_smul]; ring
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1'.ne'
      rw [hMx, hMy]
      have hsubx : coordX B - (coordX A + u * (coordX B - coordX A)) =
          (1 - u) * (coordX B - coordX A) := by ring
      have hsuby : coordY B - (coordY A + u * (coordY B - coordY A)) =
          (1 - u) * (coordY B - coordY A) := by ring
      rw [hsubx, hsuby]
      field_simp [h1u, hden]
      ring
    have h1 := segUpperCross_planePt_of_lt hAM (coordX c) (coordY c)
    have h2 := segUpperCross_planePt_of_lt hMB (coordX c) (coordY c)
    have h3 := segUpperCross_planePt_of_lt hAxB (coordX c) (coordY c)
    rw [planePt_coordX_coordY] at h1 h2 h3
    rw [h1, h2, h3]
    rcases lt_or_ge (coordX c) (coordX A) with hcA | hcA
    · have h1' : ¬ (coordX A ≤ coordX c ∧ coordX c < coordX M) := fun ⟨h, _⟩ ↦ hcA.not_ge h
      have h2' : ¬ (coordX M ≤ coordX c ∧ coordX c < coordX B) :=
        fun ⟨h, _⟩ ↦ (hcA.trans hAM).not_ge h
      have h3' : ¬ (coordX A ≤ coordX c ∧ coordX c < coordX B) := fun ⟨h, _⟩ ↦ hcA.not_ge h
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', add_zero]
    · rcases lt_or_ge (coordX c) (coordX M) with hcM | hcM
      · have h1' : coordX A ≤ coordX c ∧ coordX c < coordX M := ⟨hcA, hcM⟩
        have h2' : ¬ (coordX M ≤ coordX c ∧ coordX c < coordX B) := fun ⟨h, _⟩ ↦ hcM.not_ge h
        have h3' : coordX A ≤ coordX c ∧ coordX c < coordX B := ⟨hcA, hcM.trans hMB⟩
        rw [ite_eq_left h1', ite_eq_right h2', ite_eq_left h3', hy1, add_zero]
      · rcases lt_or_ge (coordX c) (coordX B) with hcB | hcB
        · have h1' : ¬ (coordX A ≤ coordX c ∧ coordX c < coordX M) := fun ⟨_, h⟩ ↦ hcM.not_gt h
          have h2' : coordX M ≤ coordX c ∧ coordX c < coordX B := ⟨hcM, hcB⟩
          have h3' : coordX A ≤ coordX c ∧ coordX c < coordX B := ⟨hAM.le.trans hcM, hcB⟩
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_left h3', hy2, zero_add]
        · have h1' : ¬ (coordX A ≤ coordX c ∧ coordX c < coordX M) :=
            fun ⟨_, h⟩ ↦ (h.trans hMB).not_ge hcB
          have h2' : ¬ (coordX M ≤ coordX c ∧ coordX c < coordX B) := fun ⟨_, h⟩ ↦ hcB.not_gt h
          have h3' : ¬ (coordX A ≤ coordX c ∧ coordX c < coordX B) := fun ⟨_, h⟩ ↦ hcB.not_gt h
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', add_zero]

/-- Strip endpoint indicator (`1` in `ZMod 2` when `x₀ < coordX P ≤ x₁` and `y₀ < coordY P`, and
`0` otherwise). -/
noncomputable def stripIndicator (x₀ x₁ y₀ : ℝ) (P : Plane) : ZMod 2 :=
  if x₀ < coordX P ∧ coordX P ≤ x₁ ∧ y₀ < coordY P then 1 else 0

/-- Definitional expansion of `stripIndicator`. -/
theorem stripIndicator_def (x₀ x₁ y₀ : ℝ) (P : Plane) :
    stripIndicator x₀ x₁ y₀ P =
      if x₀ < coordX P ∧ coordX P ≤ x₁ ∧ y₀ < coordY P then 1 else 0 := rfl

private lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> rfl

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  decide +revert

private lemma zmod_two_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma lineY_lt_of_lt {A B : Plane} {x₀ x₁ y₀ : ℝ}
    (hAB : coordX A < coordX B)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, (1 - t) • A + t • B ≠ planePt x y₀)
    {u v : ℝ} (huA : coordX A ≤ u) (huB : u ≤ coordX B) (hu0 : x₀ ≤ u) (hu1 : u ≤ x₁)
    (hvA : coordX A ≤ v) (hvB : v ≤ coordX B) (hv0 : x₀ ≤ v) (hv1 : v ≤ x₁)
    (hyu : y₀ < coordY A + (u - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)) :
    y₀ < coordY A + (v - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) := by
  set den : ℝ := coordX B - coordX A
  have hden_pos : 0 < den := sub_pos.mpr hAB
  have hden_ne : den ≠ 0 := hden_pos.ne'
  let lineY : ℝ → ℝ := fun x ↦ coordY A + (x - coordX A) / den * (coordY B - coordY A)
  have hne_y0 : ∀ x : ℝ, coordX A ≤ x → x ≤ coordX B → x₀ ≤ x → x ≤ x₁ → lineY x ≠ y₀ := by
    intro x hxA hxB hx0 hx1 heq
    set t : ℝ := (x - coordX A) / den
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxA) hden_pos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hxB _) hden_pos.le
    refine hdisj t ⟨ht0, ht1⟩ x ⟨hx0, hx1⟩ (plane_ext ?_ ?_)
    · simp only [coordX_add, coordX_smul, coordX_planePt]
      dsimp [t, den]
      field_simp [hden_ne]
      ring
    · rw [← heq]
      simp only [coordY_add, coordY_smul, coordY_planePt]
      dsimp [lineY, t, den]
      field_simp [hden_ne]
      ring
  have hv_ne : lineY v ≠ y₀ := hne_y0 v hvA hvB hv0 hv1
  by_contra hnot
  have hyv : lineY v < y₀ := lt_of_le_of_ne (not_lt.mp hnot) hv_ne
  set tu : ℝ := (u - coordX A) / den
  set tv : ℝ := (v - coordX A) / den
  set s : ℝ := (y₀ - lineY v) / (lineY u - lineY v)
  have hdy_pos : 0 < lineY u - lineY v := sub_pos.mpr (hyv.trans hyu)
  have hdy_ne : lineY u - lineY v ≠ 0 := hdy_pos.ne'
  have htu0 : 0 ≤ tu := div_nonneg (sub_nonneg.mpr huA) hden_pos.le
  have htu1 : tu ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right huB _) hden_pos.le
  have htv0 : 0 ≤ tv := div_nonneg (sub_nonneg.mpr hvA) hden_pos.le
  have htv1 : tv ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hvB _) hden_pos.le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyv.le) hdy_pos.le
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hyu.le _) hdy_pos.le
  set t : ℝ := (1 - s) * tv + s * tu
  set x : ℝ := (1 - s) * v + s * u
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have hx0 : x₀ ≤ x := by nlinarith
  have hx1 : x ≤ x₁ := by nlinarith
  refine hdisj t ⟨ht0, ht1⟩ x ⟨hx0, hx1⟩ (plane_ext ?_ ?_)
  · simp only [coordX_add, coordX_smul, coordX_planePt]
    dsimp [x, t, tu, tv, den]
    field_simp [hden_ne]
    ring
  · simp only [coordY_add, coordY_smul, coordY_planePt]
    have htv_eq : (1 - tv) * coordY A + tv * coordY B = lineY v := by
      dsimp [lineY, tv]
      ring
    have htu_eq : (1 - tu) * coordY A + tu * coordY B = lineY u := by
      dsimp [lineY, tu]
      ring
    calc (1 - t) * coordY A + t * coordY B
        = (1 - s) * ((1 - tv) * coordY A + tv * coordY B) +
            s * ((1 - tu) * coordY A + tu * coordY B) := by
          dsimp [t]
          ring
      _ = (1 - s) * lineY v + s * lineY u := by rw [htv_eq, htu_eq]
      _ = y₀ := by
        dsimp [s]
        field_simp [hdy_ne]
        ring

private lemma lineY_lt_iff_of_mem_inter {A B : Plane} {x₀ x₁ y₀ : ℝ}
    (hAB : coordX A < coordX B)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, (1 - t) • A + t • B ≠ planePt x y₀)
    {u v : ℝ} (huA : coordX A ≤ u) (huB : u ≤ coordX B) (hu0 : x₀ ≤ u) (hu1 : u ≤ x₁)
    (hvA : coordX A ≤ v) (hvB : v ≤ coordX B) (hv0 : x₀ ≤ v) (hv1 : v ≤ x₁) :
    y₀ < coordY A + (u - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) ↔
      y₀ < coordY A + (v - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) :=
  ⟨fun h ↦ lineY_lt_of_lt hAB hdisj huA huB hu0 hu1 hvA hvB hv0 hv1 h,
   fun h ↦ lineY_lt_of_lt hAB hdisj hvA hvB hv0 hv1 huA huB hu0 hu1 h⟩

private lemma stripIndicator_pos {x₀ x₁ y₀ : ℝ} {P : Plane}
    (hx : x₀ < coordX P ∧ coordX P ≤ x₁) :
    stripIndicator x₀ x₁ y₀ P = if y₀ < coordY P then 1 else 0 := by
  rw [stripIndicator_def]
  simp only [hx, true_and]

private lemma stripIndicator_neg {x₀ x₁ y₀ : ℝ} {P : Plane}
    (hx : ¬ (x₀ < coordX P ∧ coordX P ≤ x₁)) :
    stripIndicator x₀ x₁ y₀ P = 0 := by
  rw [stripIndicator_def]
  have h : ¬ (x₀ < coordX P ∧ coordX P ≤ x₁ ∧ y₀ < coordY P) :=
    fun ⟨h1, h2, _⟩ ↦ hx ⟨h1, h2⟩
  exact ite_eq_right h

private lemma segUpperCross_add_horiz (A B : Plane) {x₀ x₁ y₀ : ℝ} (hx : x₀ < x₁)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, (1 - t) • A + t • B ≠ planePt x y₀) :
    segUpperCross A B (planePt x₀ y₀) + segUpperCross A B (planePt x₁ y₀) =
      stripIndicator x₀ x₁ y₀ A + stripIndicator x₀ x₁ y₀ B := by
  wlog hAB : coordX A ≤ coordX B generalizing A B
  · have hlt : coordX B < coordX A := not_le.mp hAB
    have hdisj' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁,
        (1 - t) • B + t • A ≠ planePt x y₀ := by
      intro t ht x hx'
      have hcomm : (1 - t) • B + t • A = (1 - (1 - t)) • A + (1 - t) • B := by module
      rw [hcomm]
      exact hdisj (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx'
    rw [segUpperCross_comm A B, segUpperCross_comm A B, add_comm (stripIndicator x₀ x₁ y₀ A)]
    exact this B A hdisj' hlt.le
  rcases eq_or_lt_of_le hAB with hAxB | hAxB
  · rw [segUpperCross_of_coordX_eq hAxB, segUpperCross_of_coordX_eq hAxB, add_zero]
    by_cases hstrip : x₀ < coordX A ∧ coordX A ≤ x₁
    · have hneA : coordY A ≠ y₀ := by
        intro heq
        refine hdisj 0 ⟨le_rfl, zero_le_one⟩ (coordX A) ⟨hstrip.1.le, hstrip.2⟩ (plane_ext ?_ ?_)
        · simp
        · simp [heq]
      have hneB : coordY B ≠ y₀ := by
        intro heq
        refine hdisj 1 ⟨zero_le_one, le_rfl⟩ (coordX A) ⟨hstrip.1.le, hstrip.2⟩ (plane_ext ?_ ?_)
        · simp [hAxB]
        · simp [heq]
      have hy_iff : y₀ < coordY A ↔ y₀ < coordY B := by
        by_contra hiff
        have hlt_or : (y₀ < coordY A ∧ coordY B < y₀) ∨ (coordY A < y₀ ∧ y₀ < coordY B) := by
          rcases lt_or_gt_of_ne hneA.symm with hA | hA <;>
            rcases lt_or_gt_of_ne hneB.symm with hB | hB
          · exact absurd (iff_of_true hA hB) hiff
          · exact Or.inl ⟨hA, hB⟩
          · exact Or.inr ⟨hA, hB⟩
          · exact absurd (iff_of_false (not_lt.mpr hA.le) (not_lt.mpr hB.le)) hiff
        set t : ℝ := (y₀ - coordY A) / (coordY B - coordY A)
        have ht0 : 0 ≤ t := by
          rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_nonneg_of_nonpos (by linarith) (by linarith)
          · exact div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := by
          dsimp [t]
          rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [div_le_one_of_neg (by linarith)]
            linarith
          · exact div_le_one_of_le₀ (by linarith) (by linarith)
        have hden : coordY B - coordY A ≠ 0 := by
          rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        refine hdisj t ⟨ht0, ht1⟩ (coordX A) ⟨hstrip.1.le, hstrip.2⟩ (plane_ext ?_ ?_)
        · simp only [coordX_add, coordX_smul, coordX_planePt, hAxB]
          ring
        · simp only [coordY_add, coordY_smul, coordY_planePt]
          dsimp [t]
          field_simp [hden]
          ring
      have hstripB : x₀ < coordX B ∧ coordX B ≤ x₁ := by simpa [← hAxB] using hstrip
      rw [stripIndicator_pos hstrip, stripIndicator_pos hstripB]
      by_cases hyA : y₀ < coordY A
      · rw [ite_eq_left hyA, ite_eq_left (hy_iff.mp hyA), zmod_two_add_self]
      · rw [ite_eq_right hyA, ite_eq_right (fun h ↦ hyA (hy_iff.mpr h)), add_zero]
    · have hstripB : ¬ (x₀ < coordX B ∧ coordX B ≤ x₁) := by simpa [← hAxB] using hstrip
      rw [stripIndicator_neg hstrip, stripIndicator_neg hstripB, add_zero]
  · have hden : coordX B - coordX A ≠ 0 := sub_ne_zero.mpr hAxB.ne'
    have hyA : coordY A + (coordX A - coordX A) / (coordX B - coordX A) *
        (coordY B - coordY A) = coordY A := by simp
    have hyB : coordY A + (coordX B - coordX A) / (coordX B - coordX A) *
        (coordY B - coordY A) = coordY B := by simp [div_self hden]
    rw [segUpperCross_planePt_of_lt hAxB, segUpperCross_planePt_of_lt hAxB]
    by_cases h0 : coordX A ≤ x₀ ∧ x₀ < coordX B <;>
      by_cases h1 : coordX A ≤ x₁ ∧ x₁ < coordX B
    · have hy_iff := lineY_lt_iff_of_mem_inter hAxB hdisj
        h0.1 h0.2.le le_rfl hx.le h1.1 h1.2.le hx.le le_rfl
      have hAneg : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁) := fun ⟨h, _⟩ ↦ h.not_ge h0.1
      have hBneg : ¬ (x₀ < coordX B ∧ coordX B ≤ x₁) := fun ⟨_, h⟩ ↦ h.not_gt h1.2
      rw [ite_eq_left h0, ite_eq_left h1, stripIndicator_neg hAneg, stripIndicator_neg hBneg,
        add_zero]
      by_cases hy0 :
          y₀ < coordY A + (x₀ - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)
      · rw [ite_eq_left hy0, ite_eq_left (hy_iff.mp hy0), zmod_two_add_self]
      · rw [ite_eq_right hy0, ite_eq_right (fun h ↦ hy0 (hy_iff.mpr h)), add_zero]
    · have hBx1 : coordX B ≤ x₁ := by
        by_contra hlt
        exact h1 ⟨h0.1.trans hx.le, not_le.mp hlt⟩
      have hy_iff := lineY_lt_iff_of_mem_inter hAxB hdisj
        h0.1 h0.2.le le_rfl hx.le hAxB.le le_rfl h0.2.le hBx1
      rw [hyB] at hy_iff
      have hAneg : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁) := fun ⟨h, _⟩ ↦ h.not_ge h0.1
      have hBpos : x₀ < coordX B ∧ coordX B ≤ x₁ := ⟨h0.2, hBx1⟩
      rw [ite_eq_left h0, ite_eq_right h1, stripIndicator_neg hAneg, stripIndicator_pos hBpos,
        add_zero, zero_add]
      by_cases hy0 :
          y₀ < coordY A + (x₀ - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)
      · rw [ite_eq_left hy0, ite_eq_left (hy_iff.mp hy0)]
      · rw [ite_eq_right hy0, ite_eq_right (fun h ↦ hy0 (hy_iff.mpr h))]
    · have hx0A : x₀ < coordX A := by
        by_contra hle
        exact h0 ⟨not_lt.mp hle, hx.trans h1.2⟩
      have hy_iff := lineY_lt_iff_of_mem_inter hAxB hdisj
        h1.1 h1.2.le hx.le le_rfl le_rfl hAxB.le hx0A.le h1.1
      rw [hyA] at hy_iff
      have hApos : x₀ < coordX A ∧ coordX A ≤ x₁ := ⟨hx0A, h1.1⟩
      have hBneg : ¬ (x₀ < coordX B ∧ coordX B ≤ x₁) := fun ⟨_, h⟩ ↦ h.not_gt h1.2
      rw [ite_eq_right h0, ite_eq_left h1, stripIndicator_pos hApos, stripIndicator_neg hBneg,
        zero_add, add_zero]
      by_cases hy1 :
          y₀ < coordY A + (x₁ - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)
      · rw [ite_eq_left hy1, ite_eq_left (hy_iff.mp hy1)]
      · rw [ite_eq_right hy1, ite_eq_right (fun h ↦ hy1 (hy_iff.mpr h))]
    · by_cases hAstrip : x₀ < coordX A ∧ coordX A ≤ x₁
      · have hBx1 : coordX B ≤ x₁ := by
          by_contra hlt
          exact h1 ⟨hAstrip.2, not_le.mp hlt⟩
        have hy_iff := lineY_lt_iff_of_mem_inter hAxB hdisj
          le_rfl hAxB.le hAstrip.1.le hAstrip.2 hAxB.le le_rfl (hAstrip.1.trans hAxB).le hBx1
        rw [hyA, hyB] at hy_iff
        have hBpos : x₀ < coordX B ∧ coordX B ≤ x₁ := ⟨hAstrip.1.trans hAxB, hBx1⟩
        rw [ite_eq_right h0, ite_eq_right h1, stripIndicator_pos hAstrip, stripIndicator_pos hBpos,
          add_zero]
        by_cases hyA' : y₀ < coordY A
        · rw [ite_eq_left hyA', ite_eq_left (hy_iff.mp hyA'), zmod_two_add_self]
        · rw [ite_eq_right hyA', ite_eq_right (fun h ↦ hyA' (hy_iff.mpr h)), add_zero]
      · have hBstrip : ¬ (x₀ < coordX B ∧ coordX B ≤ x₁) := by
          rintro ⟨hx0B, hBx1⟩
          have hx0A : x₀ < coordX A := by
            by_contra hle
            exact h0 ⟨not_lt.mp hle, hx0B⟩
          exact hAstrip ⟨hx0A, hAxB.le.trans hBx1⟩
        rw [ite_eq_right h0, ite_eq_right h1, stripIndicator_neg hAstrip,
          stripIndicator_neg hBstrip, add_zero]

private lemma segUpperCross_eq_vert (A B : Plane) {x₀ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc y₀ y₁, (1 - t) • A + t • B ≠ planePt x₀ y) :
    segUpperCross A B (planePt x₀ y₀) = segUpperCross A B (planePt x₀ y₁) := by
  rw [segUpperCross_def, segUpperCross_def]
  by_cases hx : (coordX A ≤ x₀ ∧ x₀ < coordX B) ∨ (coordX B ≤ x₀ ∧ x₀ < coordX A)
  · have hx0 : (coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A) := by
      simpa [coordX_planePt] using hx
    have hx1 : (coordX A ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX A) := by
      simpa [coordX_planePt] using hx
    rw [ite_eq_left hx0, ite_eq_left hx1]
    have hne : coordX B - coordX A ≠ 0 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact sub_ne_zero.mpr (by linarith)
    set t : ℝ := (x₀ - coordX A) / (coordX B - coordX A)
    have ht0 : 0 ≤ t := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_le_one_of_le₀ (by linarith) (by linarith)
      · rw [div_le_one_of_neg (by linarith)]
        linarith
    set yInt : ℝ := coordY A + t * (coordY B - coordY A)
    have hnot_mem : yInt ∉ Icc y₀ y₁ := by
      intro hyInt
      refine hdisj t ⟨ht0, ht1⟩ yInt hyInt (plane_ext ?_ ?_)
      · simp only [coordX_add, coordX_smul, coordX_planePt]
        dsimp [t]
        field_simp [hne]
        ring
      · simp only [coordY_add, coordY_smul, coordY_planePt]
        dsimp [yInt, t]
        ring
    rcases lt_or_ge yInt y₀ with hlt | hge
    · have h0 : ¬ (coordY (planePt x₀ y₀) <
          coordY A + (coordX (planePt x₀ y₀) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A)) := by
        simpa [coordX_planePt, coordY_planePt, yInt, t] using not_lt.mpr hlt.le
      have h1 : ¬ (coordY (planePt x₀ y₁) <
          coordY A + (coordX (planePt x₀ y₁) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A)) := by
        simpa [coordX_planePt, coordY_planePt, yInt, t] using not_lt.mpr (hlt.le.trans hy)
      rw [ite_eq_right h0, ite_eq_right h1]
    · have hgt : y₁ < yInt := not_le.mp fun hle ↦ hnot_mem ⟨hge, hle⟩
      have h0 : coordY (planePt x₀ y₀) <
          coordY A + (coordX (planePt x₀ y₀) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A) := by
        simpa [coordX_planePt, coordY_planePt, yInt, t] using hy.trans_lt hgt
      have h1 : coordY (planePt x₀ y₁) <
          coordY A + (coordX (planePt x₀ y₁) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A) := by
        simpa [coordX_planePt, coordY_planePt, yInt, t] using hgt
      rw [ite_eq_left h0, ite_eq_left h1]
  · have hx0 : ¬ ((coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A)) := by
      simpa [coordX_planePt] using hx
    have hx1 : ¬ ((coordX A ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX A)) := by
      simpa [coordX_planePt] using hx
    rw [ite_eq_right hx0, ite_eq_right hx1]

/-! ### PL Subdivisions and Subdivision Invariance -/

/-- A strict interval subdivision `p` of `[a, b]` witnesses the piecewise-linear structure of `f`
if `f` coincides with a non-constant affine map on each subinterval `[p i.castSucc, p i.succ]`.
-/
def IsPLSubdiv (f : ℝ → Plane) (a b : ℝ) {k : ℕ} (p : Fin (k + 2) → ℝ) : Prop :=
  Order.IsStrictIntervalSubdivision p a b ∧
    ∀ i : Fin (k + 1), ∃ u v : Plane, v ≠ 0 ∧
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v

/-- Definitional expansion of `IsPLSubdiv`. -/
theorem isPLSubdiv_def (f : ℝ → Plane) (a b : ℝ) {k : ℕ} (p : Fin (k + 2) → ℝ) :
    IsPLSubdiv f a b p = (Order.IsStrictIntervalSubdivision p a b ∧
      ∀ i : Fin (k + 1), ∃ u v : Plane, v ≠ 0 ∧
        ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v) := rfl

/-- Characterization of `IsPLSubdiv`. -/
@[simp, grind =]
theorem isPLSubdiv_iff (f : ℝ → Plane) (a b : ℝ) {k : ℕ} (p : Fin (k + 2) → ℝ) :
    IsPLSubdiv f a b p ↔ Order.IsStrictIntervalSubdivision p a b ∧
      ∀ i : Fin (k + 1), ∃ u v : Plane, v ≠ 0 ∧
        ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v := Iff.rfl

/-- Every PL map on `[a, b]` admits a witnessing strict PL subdivision. -/
theorem IsPLMap.exists_isPLSubdiv {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), IsPLSubdiv f a b p :=
  hf.2

/-- A map admitting a strict PL subdivision on `[a, b]` is a PL map on `[a, b]`. -/
theorem IsPLSubdiv.isPLMap {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) : IsPLMap f a b :=
  ⟨hp.1.lt_of_pos (Nat.succ_pos k), k, p, hp⟩

private lemma isPLSubdiv_lineMap {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) (i : Fin (k + 1)) :
    f (p i.castSucc) ≠ f (p i.succ) ∧
      ∀ t ∈ Icc (p i.castSucc) (p i.succ),
        f t = AffineMap.lineMap (f (p i.castSucc)) (f (p i.succ))
          ((t - p i.castSucc) / (p i.succ - p i.castSucc)) := by
  obtain ⟨u, v, hv, hft⟩ := hp.2 i
  have hlt : p i.castSucc < p i.succ := hp.1.apply_castSucc_lt_succ i
  have hden : p i.succ - p i.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h0 := hft (p i.castSucc) (left_mem_Icc.mpr hlt.le)
  have h1 := hft (p i.succ) (right_mem_Icc.mpr hlt.le)
  refine ⟨fun heq ↦ hv ?_, fun t ht ↦ ?_⟩
  · have hsmul : (p i.succ - p i.castSucc) • v = 0 := by
      have hsub : (u + p i.succ • v) - (u + p i.castSucc • v) = 0 := by
        rw [← h0, ← h1, heq, sub_self]
      have hid : (u + p i.succ • v) - (u + p i.castSucc • v) =
          (p i.succ - p i.castSucc) • v := by module
      rwa [← hid]
    exact (smul_eq_zero.mp hsmul).resolve_left hden
  · rw [hft t ht, h0, h1, AffineMap.lineMap_apply]
    set s := (t - p i.castSucc) / (p i.succ - p i.castSucc)
    have hs : s * (p i.succ - p i.castSucc) = t - p i.castSucc := div_mul_cancel₀ _ hden
    have hcoeff : (1 - s) * p i.castSucc + s * p i.succ = t := by
      have hlin : (1 - s) * p i.castSucc + s * p i.succ =
          p i.castSucc + s * (p i.succ - p i.castSucc) := by ring
      rw [hlin, hs, add_sub_cancel]
    calc u + t • v
        = (1 - s + s) • u + ((1 - s) * p i.castSucc + s * p i.succ) • v := by
          rw [sub_add_cancel, one_smul, hcoeff]
      _ = s • ((u + p i.succ • v) - (u + p i.castSucc • v)) + (u + p i.castSucc • v) := by
          module

/-- Sum in `ZMod 2` of `segUpperCross` indicators over all segments of a subdivision `p`. -/
noncomputable def subdivUpperRayParity (f : ℝ → Plane) {k : ℕ} (p : Fin (k + 2) → ℝ)
    (c : Plane) : ZMod 2 :=
  ∑ i : Fin (k + 1), segUpperCross (f (p i.castSucc)) (f (p i.succ)) c

/-- Definitional expansion of `subdivUpperRayParity`. -/
theorem subdivUpperRayParity_def (f : ℝ → Plane) {k : ℕ} (p : Fin (k + 2) → ℝ) (c : Plane) :
    subdivUpperRayParity f p c =
      ∑ i : Fin (k + 1), segUpperCross (f (p i.castSucc)) (f (p i.succ)) c := rfl

private lemma sum_segUpperCross_of_affine {f : ℝ → Plane} {s t : ℝ} (hst : s ≤ t)
    {u v : Plane} (hf : ∀ x ∈ Icc s t, f x = u + x • v)
    {m : ℕ} (q : Fin (m + 2) → ℝ) (hq_mono : Monotone q) (hq0 : q 0 = s)
    (hqlast : q (Fin.last (m + 1)) = t) (c : Plane) :
    (∑ j : Fin (m + 1), segUpperCross (f (q j.castSucc)) (f (q j.succ)) c) =
      segUpperCross (f s) (f t) c := by
  induction m generalizing s with
  | zero =>
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [Fin.sum_univ_one, h0, h1, hq0, hqlast]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hcongr : (∑ j : Fin (m + 1),
        segUpperCross (f (q j.succ.castSucc)) (f (q j.succ.succ)) c) =
        ∑ j : Fin (m + 1),
          segUpperCross (f ((q ∘ Fin.succ) j.castSucc)) (f ((q ∘ Fin.succ) j.succ)) c := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, Fin.succ_castSucc]
    have hsq1 : s ≤ q (Fin.succ 0) := hq0 ▸ hq_mono (Fin.zero_le _)
    have hq1t : q (Fin.succ 0) ≤ t := hqlast ▸ hq_mono (Fin.le_last _)
    have hih := ih hq1t (fun x hx ↦ hf x ⟨hsq1.trans hx.1, hx.2⟩) (q ∘ Fin.succ)
      (hq_mono.comp (Fin.strictMono_succ (n := m + 2)).monotone) rfl
      (by simp only [Function.comp_apply, Fin.succ_last, hqlast])
    rw [hcongr, hih]
    have h0cs : (0 : Fin (m + 2)).castSucc = 0 := rfl
    have h0sc : (0 : Fin (m + 2)).succ = Fin.succ 0 := rfl
    rw [h0cs, h0sc, hq0]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · have hq1 : q (Fin.succ 0) = s := le_antisymm hq1t hsq1
      rw [hq1, segUpperCross_of_coordX_eq rfl, zero_add]
    · set α : ℝ := (q (Fin.succ 0) - s) / (t - s)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hsq1) (sub_pos.mpr hlt).le
      have hα1 : α ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hq1t _) (sub_pos.mpr hlt).le
      have hM : (1 - α) • f s + α • f t = f (q (Fin.succ 0)) := by
        rw [hf s (left_mem_Icc.mpr hlt.le), hf t (right_mem_Icc.mpr hlt.le),
          hf (q (Fin.succ 0)) ⟨hsq1, hq1t⟩]
        have hden : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hlin : (1 - α) * s + α * t = q (Fin.succ 0) := by
          dsimp [α]
          field_simp [hden]
          ring
        calc (1 - α) • (u + s • v) + α • (u + t • v)
            = ((1 - α) + α) • u + ((1 - α) * s + α * t) • v := by module
          _ = u + q (Fin.succ 0) • v := by rw [sub_add_cancel, one_smul, hlin]
      rw [← hM]
      exact segUpperCross_mid (f s) (f t) c hα0 hα1

private lemma subdivUpperRayParity_eq_of_refine {f : ℝ → Plane} {a b : ℝ}
    {k M : ℕ} {p : Fin (k + 2) → ℝ} {q : Fin (M + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) (hq : Order.IsStrictIntervalSubdivision q a b)
    (hsub : ∀ j : Fin (k + 2), p j ∈ Set.range q) (c : Plane) :
    subdivUpperRayParity f q c = subdivUpperRayParity f p c := by
  choose r hr using hsub
  have hr_strict : StrictMono r := fun j₁ j₂ hj ↦
    hq.strictMono.lt_iff_lt.mp (by rw [hr j₁, hr j₂]; exact hp.1.strictMono hj)
  have hr0 : r 0 = 0 := hq.strictMono.injective
    (by rw [hr 0, hp.1.isIntervalSubdivision.apply_zero, hq.isIntervalSubdivision.apply_zero])
  have hrlast : r (Fin.last (k + 1)) = Fin.last (M + 1) := hq.strictMono.injective
    (by rw [hr _, hp.1.isIntervalSubdivision.apply_last, hq.isIntervalSubdivision.apply_last])
  let rVal : Fin (k + 2) → ℕ := fun j ↦ (r j : ℕ)
  have hrVal_sub : Order.IsIntervalSubdivision rVal 0 (M + 1) :=
    Order.isIntervalSubdivision_iff.mpr
      ⟨fun j₁ j₂ hj ↦ Fin.le_iff_val_le_val.mp (hr_strict.monotone hj),
        by simp [rVal, hr0], by simp [rVal, hrlast]⟩
  let cellBlock : Fin (k + 1) → Finset (Fin (M + 1)) := fun i ↦
    Finset.univ.filter fun m : Fin (M + 1) ↦ rVal i.castSucc ≤ (m : ℕ) ∧ (m : ℕ) < rVal i.succ
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k + 1)))) cellBlock := by
    intro i₁ _ i₂ _ hi
    change Disjoint (cellBlock i₁) (cellBlock i₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [cellBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    exact hi ((hrVal_sub.existsUnique_mem_Ico ⟨Nat.zero_le _, m.isLt⟩).unique hm₁ hm₂)
  have hcov : (Finset.univ : Finset (Fin (k + 1))).biUnion cellBlock = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro m
    simp only [Finset.mem_biUnion, Finset.mem_univ, cellBlock, Finset.mem_filter, true_and]
    obtain ⟨i, hi, -⟩ := hrVal_sub.existsUnique_mem_Ico ⟨Nat.zero_le _, m.isLt⟩
    exact ⟨i, hi⟩
  rw [subdivUpperRayParity_def, ← hcov, Finset.sum_biUnion hdisj, subdivUpperRayParity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt_r : rVal i.castSucc < rVal i.succ := hr_strict i.castSucc_lt_succ
  have hr_le : rVal i.succ ≤ M + 1 := Nat.lt_succ_iff.mp (r i.succ).isLt
  set d : ℕ := rVal i.succ - rVal i.castSucc - 1
  have hd_eq : rVal i.castSucc + (d + 1) = rVal i.succ := by omega
  let qBlock : Fin (d + 2) → ℝ := fun s ↦
    q ⟨rVal i.castSucc + (s : ℕ), by omega⟩
  have hqBlock_mono : Monotone qBlock := fun s₁ s₂ hs ↦
    hq.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
  have hqBlock_0 : qBlock 0 = p i.castSucc := by
    have hidx : (⟨rVal i.castSucc + ((0 : Fin (d + 2)) : ℕ), by omega⟩ : Fin (M + 2)) =
        r i.castSucc := Fin.ext (by simp [rVal])
    exact (congrArg q hidx).trans (hr i.castSucc)
  have hqBlock_last : qBlock (Fin.last (d + 1)) = p i.succ := by
    have hidx : (⟨rVal i.castSucc + ((Fin.last (d + 1) : Fin (d + 2)) : ℕ),
        by omega⟩ : Fin (M + 2)) = r i.succ :=
      Fin.ext (by simp only [Fin.val_last]; exact hd_eq)
    exact (congrArg q hidx).trans (hr i.succ)
  have hsum_block : (∑ m ∈ cellBlock i, segUpperCross (f (q m.castSucc)) (f (q m.succ)) c) =
      ∑ s : Fin (d + 1), segUpperCross (f (qBlock s.castSucc)) (f (qBlock s.succ)) c := by
    symm
    refine Finset.sum_bij (fun (s : Fin (d + 1)) _ ↦
        (⟨rVal i.castSucc + (s : ℕ), by omega⟩ : Fin (M + 1))) ?_ ?_ ?_ ?_
    · intro s _
      simp only [cellBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro s₁ _ s₂ _ hs
      ext
      have hv := congrArg Fin.val hs
      dsimp at hv
      omega
    · intro m hm
      simp only [cellBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨⟨(m : ℕ) - rVal i.castSucc, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp
      omega
    · intro s _
      have hcs : qBlock s.castSucc =
          q (⟨rVal i.castSucc + (s : ℕ), by omega⟩ : Fin (M + 1)).castSucc :=
        congrArg q (Fin.ext (by simp))
      have hsc : qBlock s.succ =
          q (⟨rVal i.castSucc + (s : ℕ), by omega⟩ : Fin (M + 1)).succ :=
        congrArg q (Fin.ext (by simp; omega))
      rw [hcs, hsc]
  rw [hsum_block]
  obtain ⟨u, v, _, hft⟩ := hp.2 i
  exact sum_segUpperCross_of_affine (hp.1.apply_castSucc_lt_succ i).le hft
    qBlock hqBlock_mono hqBlock_0 hqBlock_last c

/-- `subdivUpperRayParity` is independent of the choice of strict PL subdivision. -/
theorem subdivUpperRayParity_eq_of_isPLSubdiv {f : ℝ → Plane} {a b : ℝ}
    {k₁ k₂ : ℕ} {p₁ : Fin (k₁ + 2) → ℝ} {p₂ : Fin (k₂ + 2) → ℝ}
    (hp₁ : IsPLSubdiv f a b p₁) (hp₂ : IsPLSubdiv f a b p₂) (c : Plane) :
    subdivUpperRayParity f p₁ c = subdivUpperRayParity f p₂ c := by
  classical
  have hab : a < b := hp₁.1.lt_of_pos (Nat.succ_pos k₁)
  let P : Finset ℝ := Finset.univ.image p₁ ∪ Finset.univ.image p₂
  obtain ⟨N, q, hN, hq, hrange, -⟩ := Order.exists_strictIntervalSubdivision_disjoint_finset hab P
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hsub₁ : ∀ j : Fin (k₁ + 2), p₁ j ∈ Set.range q := fun j ↦
    hrange (p₁ j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      (hp₁.1.isIntervalSubdivision.mem_Icc j)
  have hsub₂ : ∀ j : Fin (k₂ + 2), p₂ j ∈ Set.range q := fun j ↦
    hrange (p₂ j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      (hp₂.1.isIntervalSubdivision.mem_Icc j)
  rw [← subdivUpperRayParity_eq_of_refine hp₁ hq hsub₁ c,
    ← subdivUpperRayParity_eq_of_refine hp₂ hq hsub₂ c]

/-! ### Thomassen's Parity Function and Disconnection of the Complement -/

/-- Thomassen's vertical-ray crossing parity function for a closed PL map `f` on `[a, b]`
(totalized to `0` if `¬ (IsPLMap f a b ∧ f a = f b)` or `c ∈ intervalImage f a b`). -/
noncomputable def thomassenParity (f : ℝ → Plane) (a b : ℝ) (c : Plane) : ZMod 2 :=
  let _ := Classical.propDecidable
  if h : (IsPLMap f a b ∧ f a = f b) ∧ c ∉ intervalImage f a b then
    subdivUpperRayParity f (Classical.choose (Classical.choose_spec h.1.1.2)) c
  else 0

/-- Definitional expansion of `thomassenParity`. -/
theorem thomassenParity_def (f : ℝ → Plane) (a b : ℝ) (c : Plane) :
    thomassenParity f a b c =
      let _ := Classical.propDecidable
      if h : (IsPLMap f a b ∧ f a = f b) ∧ c ∉ intervalImage f a b then
        subdivUpperRayParity f (Classical.choose (Classical.choose_spec h.1.1.2)) c
      else 0 := rfl

/-- Evaluation of `thomassenParity` using any strict PL subdivision of a closed PL map. -/
theorem thomassenParity_eq_subdiv {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hclosed : f a = f b) (hp : IsPLSubdiv f a b p) {c : Plane}
    (hc : c ∉ intervalImage f a b) :
    thomassenParity f a b c = subdivUpperRayParity f p c := by
  classical
  have hcond : (IsPLMap f a b ∧ f a = f b) ∧ c ∉ intervalImage f a b :=
    ⟨⟨hp.isPLMap, hclosed⟩, hc⟩
  dsimp only [thomassenParity]
  rw [dite_eq_left hcond]
  exact subdivUpperRayParity_eq_of_isPLSubdiv
    (Classical.choose_spec (Classical.choose_spec hcond.1.1.2)) hp c

/-- Outside closed PL maps or on the curve trace, `thomassenParity` vanishes by totalization. -/
theorem thomassenParity_eq_zero_of_not {f : ℝ → Plane} {a b : ℝ} {c : Plane}
    (h : ¬ ((IsPLMap f a b ∧ f a = f b) ∧ c ∉ intervalImage f a b)) :
    thomassenParity f a b c = 0 := by
  classical
  dsimp only [thomassenParity]
  rw [dite_eq_right h]

private lemma lineMap_mem_intervalImage {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) (i : Fin (k + 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • f (p i.castSucc) + t • f (p i.succ) ∈ intervalImage f a b := by
  have hlt : p i.castSucc < p i.succ := hp.1.apply_castSucc_lt_succ i
  set u : ℝ := (1 - t) * p i.castSucc + t * p i.succ
  have hu_cell : u ∈ Icc (p i.castSucc) (p i.succ) :=
    ⟨by nlinarith [hlt.le], by nlinarith [hlt.le]⟩
  have hu_ab : u ∈ Icc a b :=
    Icc_subset_Icc (hp.1.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hp.1.isIntervalSubdivision.mem_Icc i.succ).2 hu_cell
  refine ⟨u, hu_ab, ?_⟩
  obtain ⟨u₀, v₀, _, hft⟩ := hp.2 i
  rw [hft u hu_cell, hft (p i.castSucc) (left_mem_Icc.mpr hlt.le),
    hft (p i.succ) (right_mem_Icc.mpr hlt.le)]
  calc u₀ + ((1 - t) * p i.castSucc + t * p i.succ) • v₀
      = ((1 - t) + t) • u₀ + ((1 - t) * p i.castSucc + t * p i.succ) • v₀ := by
        rw [sub_add_cancel, one_smul]
    _ = (1 - t) • (u₀ + p i.castSucc • v₀) + t • (u₀ + p i.succ • v₀) := by module

private lemma subdivUpperRayParity_eq_on_ball {f : ℝ → Plane} {a b : ℝ}
    {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : IsPLSubdiv f a b p) (hclosed : f a = f b)
    {c c' : Plane} {r : ℝ} (hball : Metric.ball c r ⊆ (intervalImage f a b)ᶜ)
    (hc : c ∈ Metric.ball c r) (hc' : c' ∈ Metric.ball c r) :
    subdivUpperRayParity f p c' = subdivUpperRayParity f p c := by
  set m : Plane := planePt (coordX c') (coordY c)
  have hm : m ∈ Metric.ball c r := by
    rw [Metric.mem_ball] at hc' ⊢
    have hle : dist m c ≤ dist c' c := by
      rw [dist_plane_eq, dist_plane_eq, coordX_planePt, coordY_planePt, sub_self]
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, add_zero]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact hle.trans_lt hc'
  have hm_eq : subdivUpperRayParity f p m = subdivUpperRayParity f p c := by
    rcases lt_trichotomy (coordX c) (coordX c') with hlt | heq | hgt
    · have hsum : subdivUpperRayParity f p c + subdivUpperRayParity f p m = 0 := by
        rw [subdivUpperRayParity_def, subdivUpperRayParity_def, ← Finset.sum_add_distrib]
        have hterm : ∀ i : Fin (k + 1),
            segUpperCross (f (p i.castSucc)) (f (p i.succ)) c +
              segUpperCross (f (p i.castSucc)) (f (p i.succ)) m =
            stripIndicator (coordX c) (coordX c') (coordY c) (f (p i.succ)) -
              stripIndicator (coordX c) (coordX c') (coordY c) (f (p i.castSucc)) := by
          intro i
          have hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (coordX c) (coordX c'),
              (1 - t) • f (p i.castSucc) + t • f (p i.succ) ≠ planePt x (coordY c) := by
            intro t ht x hx heq_pt
            set s : ℝ := (x - coordX c) / (coordX c' - coordX c)
            have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
            have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hx.2 _) (sub_pos.mpr hlt).le
            have hpt_ball : planePt x (coordY c) ∈ Metric.ball c r := by
              have hcomb : (1 - s) • c + s • m = planePt x (coordY c) := by
                apply plane_ext
                · simp only [coordX_add, coordX_smul, m, coordX_planePt]
                  dsimp [s]
                  field_simp [sub_ne_zero.mpr hlt.ne']
                  ring
                · simp only [coordY_add, coordY_smul, m, coordY_planePt]
                  ring
              rw [← hcomb]
              exact (convex_ball c r) hc hm (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
            exact hball hpt_ball (heq_pt ▸ lineMap_mem_intervalImage hp i ht.1 ht.2)
          have hc_eq : planePt (coordX c) (coordY c) = c := planePt_coordX_coordY c
          have hadd := segUpperCross_add_horiz (f (p i.castSucc)) (f (p i.succ)) hlt hdisj
          rw [hc_eq] at hadd
          rw [hadd, zmod_two_sub_eq_add, add_comm]
        simp_rw [hterm]
        rw [Order.sum_sub_apply_of_endpoints
          (fun x ↦ stripIndicator (coordX c) (coordX c') (coordY c) (f x))
          hp.1.isIntervalSubdivision.apply_zero hp.1.isIntervalSubdivision.apply_last,
          hclosed, sub_self]
      exact (zmod_two_add_eq_zero_iff _ _).mp hsum |>.symm
    · have hmc : m = c := plane_ext heq.symm rfl
      rw [hmc]
    · have hsum : subdivUpperRayParity f p m + subdivUpperRayParity f p c = 0 := by
        rw [subdivUpperRayParity_def, subdivUpperRayParity_def, ← Finset.sum_add_distrib]
        have hterm : ∀ i : Fin (k + 1),
            segUpperCross (f (p i.castSucc)) (f (p i.succ)) m +
              segUpperCross (f (p i.castSucc)) (f (p i.succ)) c =
            stripIndicator (coordX c') (coordX c) (coordY c) (f (p i.succ)) -
              stripIndicator (coordX c') (coordX c) (coordY c) (f (p i.castSucc)) := by
          intro i
          have hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (coordX c') (coordX c),
              (1 - t) • f (p i.castSucc) + t • f (p i.succ) ≠ planePt x (coordY c) := by
            intro t ht x hx heq_pt
            set s : ℝ := (x - coordX c') / (coordX c - coordX c')
            have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hgt).le
            have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hx.2 _) (sub_pos.mpr hgt).le
            have hpt_ball : planePt x (coordY c) ∈ Metric.ball c r := by
              have hcomb : (1 - s) • m + s • c = planePt x (coordY c) := by
                apply plane_ext
                · simp only [coordX_add, coordX_smul, m, coordX_planePt]
                  dsimp [s]
                  field_simp [sub_ne_zero.mpr hgt.ne']
                  ring
                · simp only [coordY_add, coordY_smul, m, coordY_planePt]
                  ring
              rw [← hcomb]
              exact (convex_ball c r) hm hc (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
            exact hball hpt_ball (heq_pt ▸ lineMap_mem_intervalImage hp i ht.1 ht.2)
          have hc_eq : planePt (coordX c) (coordY c) = c := planePt_coordX_coordY c
          have hadd := segUpperCross_add_horiz (f (p i.castSucc)) (f (p i.succ)) hgt hdisj
          rw [hc_eq] at hadd
          rw [hadd, zmod_two_sub_eq_add, add_comm]
        simp_rw [hterm]
        rw [Order.sum_sub_apply_of_endpoints
          (fun x ↦ stripIndicator (coordX c') (coordX c) (coordY c) (f x))
          hp.1.isIntervalSubdivision.apply_zero hp.1.isIntervalSubdivision.apply_last,
          hclosed, sub_self]
      exact (zmod_two_add_eq_zero_iff _ _).mp hsum
  have hc'_eq : subdivUpperRayParity f p c' = subdivUpperRayParity f p m := by
    rw [subdivUpperRayParity_def, subdivUpperRayParity_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (coordY c) (coordY c') with hle | hge
    · have hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (coordY c) (coordY c'),
          (1 - t) • f (p i.castSucc) + t • f (p i.succ) ≠ planePt (coordX c') y := by
        intro t ht y hy heq_pt
        have hpt_ball : planePt (coordX c') y ∈ Metric.ball c r := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hpm : planePt (coordX c') y = m := by
              apply plane_ext
              · simp [m]
              · simp only [m, coordY_planePt]
                linarith [hy.1, hy.2, heq]
            rwa [hpm]
          · set s : ℝ := (y - coordY c) / (coordY c' - coordY c)
            have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
            have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hy.2 _) (sub_pos.mpr hlt).le
            have hcomb : (1 - s) • m + s • c' = planePt (coordX c') y := by
              apply plane_ext
              · simp only [coordX_add, coordX_smul, m, coordX_planePt]
                ring
              · simp only [coordY_add, coordY_smul, m, coordY_planePt]
                dsimp [s]
                field_simp [sub_ne_zero.mpr hlt.ne']
                ring
            rw [← hcomb]
            exact (convex_ball c r) hm hc' (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
        exact hball hpt_ball (heq_pt ▸ lineMap_mem_intervalImage hp i ht.1 ht.2)
      have hc'_pt : planePt (coordX c') (coordY c') = c' := planePt_coordX_coordY c'
      have hvert := segUpperCross_eq_vert (f (p i.castSucc)) (f (p i.succ)) hle hdisj
      rw [hc'_pt] at hvert
      exact hvert.symm
    · have hdisj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (coordY c') (coordY c),
          (1 - t) • f (p i.castSucc) + t • f (p i.succ) ≠ planePt (coordX c') y := by
        intro t ht y hy heq_pt
        have hpt_ball : planePt (coordX c') y ∈ Metric.ball c r := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hpm : planePt (coordX c') y = m := by
              apply plane_ext
              · simp [m]
              · simp only [m, coordY_planePt]
                linarith [hy.1, hy.2, heq]
            rwa [hpm]
          · set s : ℝ := (y - coordY c') / (coordY c - coordY c')
            have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
            have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hy.2 _) (sub_pos.mpr hlt).le
            have hcomb : (1 - s) • c' + s • m = planePt (coordX c') y := by
              apply plane_ext
              · simp only [coordX_add, coordX_smul, m, coordX_planePt]
                ring
              · simp only [coordY_add, coordY_smul, m, coordY_planePt]
                dsimp [s]
                field_simp [sub_ne_zero.mpr hlt.ne']
                ring
            rw [← hcomb]
            exact (convex_ball c r) hc' hm (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
        exact hball hpt_ball (heq_pt ▸ lineMap_mem_intervalImage hp i ht.1 ht.2)
      have hc'_pt : planePt (coordX c') (coordY c') = c' := planePt_coordX_coordY c'
      have hvert := segUpperCross_eq_vert (f (p i.castSucc)) (f (p i.succ)) hge hdisj
      rw [hc'_pt] at hvert
      exact hvert
  exact hc'_eq.trans hm_eq

/-- Thomassen's vertical-ray parity function is continuous on the complement of any PL circuit. -/
theorem continuousOn_thomassenParity {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ContinuousOn (thomassenParity f a b) (intervalImage f a b)ᶜ := by
  obtain ⟨k, p, hp⟩ := hf.1.exists_isPLSubdiv
  have himg_closed : IsClosed (intervalImage f a b) :=
    (isCompact_Icc.image_of_continuousOn hf.2.continuousOn).isClosed
  intro c hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_closed.isOpen_compl c hc
  have hev : thomassenParity f a b =ᶠ[nhds c] fun _ ↦ thomassenParity f a b c := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds c hr) fun c' hc' ↦ ?_
    rw [thomassenParity_eq_subdiv hf.2.isClosedCurve hp (hball hc'),
      thomassenParity_eq_subdiv hf.2.isClosedCurve hp hc]
    exact subdivUpperRayParity_eq_on_ball hp hf.2.isClosedCurve hball (Metric.mem_ball_self hr) hc'
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- There exists a point in the complement of any PL circuit where `thomassenParity` equals `0`. -/
theorem exists_thomassenParity_eq_zero {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ∃ c ∈ (intervalImage f a b)ᶜ, thomassenParity f a b c = 0 := by
  obtain ⟨k, p, hp⟩ := hf.1.exists_isPLSubdiv
  set M : ℝ := 1 + ∑ j : Fin (k + 2), |coordY (f (p j))|
  have hnode : ∀ j : Fin (k + 2), coordY (f (p j)) ≤ M - 1 := by
    intro j
    have hle : coordY (f (p j)) ≤ |coordY (f (p j))| := le_abs_self _
    have hsum : |coordY (f (p j))| ≤ ∑ j' : Fin (k + 2), |coordY (f (p j'))| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (coordY (f (p j')))) (Finset.mem_univ j)
    linarith
  set c : Plane := planePt 0 M
  have hc_not : c ∉ intervalImage f a b := by
    rintro ⟨t, ht, hft⟩
    rw [← hp.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k),
      mem_iUnion] at ht
    obtain ⟨i, hti⟩ := ht
    have hlt := hp.1.apply_castSucc_lt_succ i
    set s : ℝ := (t - p i.castSucc) / (p i.succ - p i.castSucc)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hti.1) (sub_pos.mpr hlt).le
    have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hti.2 _) (sub_pos.mpr hlt).le
    have hline := (isPLSubdiv_lineMap hp i).2 t hti
    rw [AffineMap.lineMap_apply_module'] at hline
    have hy : coordY (f t) = (1 - s) * coordY (f (p i.castSucc)) + s * coordY (f (p i.succ)) := by
      rw [hline]
      simp only [coordY_add, coordY_smul, coordY_sub]
      ring
    have hle1 : (1 - s) * coordY (f (p i.castSucc)) ≤ (1 - s) * (M - 1) :=
      mul_le_mul_of_nonneg_left (hnode i.castSucc) (by linarith)
    have hle2 : s * coordY (f (p i.succ)) ≤ s * (M - 1) :=
      mul_le_mul_of_nonneg_left (hnode i.succ) hs0
    have hy_c : coordY (f t) = M := by rw [hft, coordY_planePt]
    linarith
  refine ⟨c, hc_not, ?_⟩
  rw [thomassenParity_eq_subdiv hf.2.isClosedCurve hp hc_not, subdivUpperRayParity_def]
  have hzero : ∀ i : Fin (k + 1), segUpperCross (f (p i.castSucc)) (f (p i.succ)) c = 0 := by
    intro i
    rw [segUpperCross_def, coordX_planePt, coordY_planePt]
    split_ifs with hx hy
    · have hne : coordX (f (p i.succ)) - coordX (f (p i.castSucc)) ≠ 0 := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact sub_ne_zero.mpr (by linarith)
      set s : ℝ := (0 - coordX (f (p i.castSucc))) /
        (coordX (f (p i.succ)) - coordX (f (p i.castSucc)))
      have hs0 : 0 ≤ s := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hs1 : s ≤ 1 := by
        dsimp [s]
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_le_one_of_le₀ (by linarith) (by linarith)
        · rw [div_le_one_of_neg (by linarith)]
          linarith
      have hid : coordY (f (p i.castSucc)) + s * (coordY (f (p i.succ)) -
          coordY (f (p i.castSucc))) =
          (1 - s) * coordY (f (p i.castSucc)) + s * coordY (f (p i.succ)) := by ring
      have hle1 : (1 - s) * coordY (f (p i.castSucc)) ≤ (1 - s) * (M - 1) :=
        mul_le_mul_of_nonneg_left (hnode i.castSucc) (by linarith)
      have hle2 : s * coordY (f (p i.succ)) ≤ s * (M - 1) :=
        mul_le_mul_of_nonneg_left (hnode i.succ) hs0
      dsimp [s] at hid
      linarith
    · rfl
    · rfl
  simp [hzero]

/-- There exists a point in the complement of any PL circuit where `thomassenParity` equals `1`. -/
theorem exists_thomassenParity_eq_one {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ∃ c ∈ (intervalImage f a b)ᶜ, thomassenParity f a b c = 1 := by
  classical
  obtain ⟨k, p, hp⟩ := hf.1.exists_isPLSubdiv
  have hab : a < b := hf.2.lt
  have hi0 : ∃ i₀ : Fin (k + 1), coordX (f (p i₀.castSucc)) ≠ coordX (f (p i₀.succ)) := by
    by_contra hnot
    push Not at hnot
    have hnodeX : ∀ j : Fin (k + 2), coordX (f (p j)) = coordX (f a) := by
      intro j
      induction j using Fin.induction with
      | zero => rw [hp.1.isIntervalSubdivision.apply_zero]
      | succ j ih => rw [← hnot j, ih]
    have hallX : ∀ t ∈ Icc a b, coordX (f t) = coordX (f a) := by
      intro t ht
      rw [← hp.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k),
        mem_iUnion] at ht
      obtain ⟨i, hti⟩ := ht
      have hline := (isPLSubdiv_lineMap hp i).2 t hti
      rw [AffineMap.lineMap_apply_module'] at hline
      rw [hline]
      simp only [coordX_add, coordX_smul, coordX_sub, hnodeX i.castSucc, hnodeX i.succ]
      ring
    set m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hm_mem : m ∈ Icc a b := ⟨ham.le, hmb.le⟩
    by_cases hym : coordY (f m) = coordY (f a)
    · have hfm : f m = f a := plane_ext (hallX m hm_mem) hym
      exact ham.ne' (hf.2.injOn_Ico ⟨ham.le, hmb⟩ ⟨le_rfl, hab⟩ hfm)
    · set yMid : ℝ := (coordY (f a) + coordY (f m)) / 2
      have hcontY : Continuous coordY := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hgY : ContinuousOn (coordY ∘ f) (Icc a b) :=
        hcontY.comp_continuousOn hf.2.continuousOn
      have hsub1 : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hmb.le
      have hsub2 : Icc m b ⊆ Icc a b := Icc_subset_Icc ham.le le_rfl
      have hclosedY : coordY (f b) = coordY (f a) := congrArg coordY hf.2.isClosedCurve.symm
      obtain ⟨t₁, ht₁, hy₁⟩ : ∃ t₁ ∈ Icc a m, coordY (f t₁) = yMid := by
        rcases lt_or_gt_of_ne hym with hlt | hgt
        · exact intermediate_value_Icc' ham.le (hgY.mono hsub1)
            ⟨by dsimp [yMid]; linarith, by dsimp [yMid]; linarith⟩
        · exact intermediate_value_Icc ham.le (hgY.mono hsub1)
            ⟨by dsimp [yMid]; linarith, by dsimp [yMid]; linarith⟩
      obtain ⟨t₂, ht₂, hy₂⟩ : ∃ t₂ ∈ Icc m b, coordY (f t₂) = yMid := by
        rcases lt_or_gt_of_ne hym with hlt | hgt
        · exact intermediate_value_Icc hmb.le (hgY.mono hsub2)
            ⟨by dsimp [yMid]; linarith, by dsimp [yMid]; linarith [hclosedY]⟩
        · exact intermediate_value_Icc' hmb.le (hgY.mono hsub2)
            ⟨by dsimp [yMid]; linarith [hclosedY], by dsimp [yMid]; linarith⟩
      have ht₁m : t₁ ≠ m := fun heq ↦ hym (by
        have h : coordY (f m) = yMid := heq ▸ hy₁
        dsimp [yMid] at h
        linarith)
      have ht₂m : t₂ ≠ m := fun heq ↦ hym (by
        have h : coordY (f m) = yMid := heq ▸ hy₂
        dsimp [yMid] at h
        linarith)
      have ht₂b : t₂ ≠ b := fun heq ↦ hym (by
        have h : coordY (f b) = yMid := heq ▸ hy₂
        dsimp [yMid] at h
        linarith [hclosedY])
      have ht₁_lt : t₁ < m := lt_of_le_of_ne ht₁.2 ht₁m
      have ht₂_gt : m < t₂ := lt_of_le_of_ne ht₂.1 ht₂m.symm
      have ht₂_lt : t₂ < b := lt_of_le_of_ne ht₂.2 ht₂b
      have hft : f t₁ = f t₂ :=
        plane_ext ((hallX t₁ (hsub1 ht₁)).trans (hallX t₂ (hsub2 ht₂)).symm) (hy₁.trans hy₂.symm)
      exact (ht₁_lt.trans ht₂_gt).ne
        (hf.2.injOn_Ico ⟨ht₁.1, ht₁_lt.trans hmb⟩ ⟨ham.le.trans ht₂.1, ht₂_lt⟩ hft)
  obtain ⟨i₀, hi₀_ne⟩ := hi0
  set S : Finset ℝ := Finset.univ.image (fun j : Fin (k + 2) ↦ coordX (f (p j)))
  set u : ℝ := min (coordX (f (p i₀.castSucc))) (coordX (f (p i₀.succ)))
  set v : ℝ := max (coordX (f (p i₀.castSucc))) (coordX (f (p i₀.succ)))
  have huv : u < v := min_lt_max.mpr hi₀_ne
  obtain ⟨xStar, hxStar_mem, hxStar_notMem⟩ := (Ioo_infinite huv).exists_notMem_finset S
  have hx_ne : ∀ j : Fin (k + 2), coordX (f (p j)) ≠ xStar := fun j heq ↦
    hxStar_notMem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
  let crosses : Fin (k + 1) → Prop := fun i ↦
    (coordX (f (p i.castSucc)) ≤ xStar ∧ xStar < coordX (f (p i.succ))) ∨
      (coordX (f (p i.succ)) ≤ xStar ∧ xStar < coordX (f (p i.castSucc)))
  have hi₀_cross : crosses i₀ := by
    rcases le_total (coordX (f (p i₀.castSucc))) (coordX (f (p i₀.succ))) with hle | hle
    · have hu : u = coordX (f (p i₀.castSucc)) := min_eq_left hle
      have hv : v = coordX (f (p i₀.succ)) := max_eq_right hle
      exact Or.inl ⟨(hu ▸ hxStar_mem.1).le, hv ▸ hxStar_mem.2⟩
    · have hu : u = coordX (f (p i₀.succ)) := min_eq_right hle
      have hv : v = coordX (f (p i₀.castSucc)) := max_eq_left hle
      exact Or.inr ⟨(hu ▸ hxStar_mem.1).le, hv ▸ hxStar_mem.2⟩
  let ySeg : Fin (k + 1) → ℝ := fun i ↦
    coordY (f (p i.castSucc)) +
      (xStar - coordX (f (p i.castSucc))) / (coordX (f (p i.succ)) - coordX (f (p i.castSucc))) *
        (coordY (f (p i.succ)) - coordY (f (p i.castSucc)))
  let tSeg : Fin (k + 1) → ℝ := fun i ↦
    p i.castSucc +
      (xStar - coordX (f (p i.castSucc))) / (coordX (f (p i.succ)) - coordX (f (p i.castSucc))) *
        (p i.succ - p i.castSucc)
  have hcross_spec : ∀ i : Fin (k + 1), crosses i →
      tSeg i ∈ Ioo (p i.castSucc) (p i.succ) ∧ f (tSeg i) = planePt xStar (ySeg i) := by
    intro i hi
    have hlt_p : p i.castSucc < p i.succ := hp.1.apply_castSucc_lt_succ i
    have hneA : coordX (f (p i.castSucc)) ≠ xStar := hx_ne i.castSucc
    have hneB : coordX (f (p i.succ)) ≠ xStar := hx_ne i.succ
    have hlt_or : (coordX (f (p i.castSucc)) < xStar ∧ xStar < coordX (f (p i.succ))) ∨
        (coordX (f (p i.succ)) < xStar ∧ xStar < coordX (f (p i.castSucc))) := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨lt_of_le_of_ne h1 hneA, h2⟩
      · exact Or.inr ⟨lt_of_le_of_ne h1 hneB, h2⟩
    set s : ℝ := (xStar - coordX (f (p i.castSucc))) /
      (coordX (f (p i.succ)) - coordX (f (p i.castSucc)))
    have hs0 : 0 < s := by
      rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp [s]
      rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    have ht_Ioo : tSeg i ∈ Ioo (p i.castSucc) (p i.succ) :=
      ⟨by dsimp [tSeg]; nlinarith, by dsimp [tSeg]; nlinarith⟩
    refine ⟨ht_Ioo, ?_⟩
    have hline := (isPLSubdiv_lineMap hp i).2 (tSeg i) (Ioo_subset_Icc_self ht_Ioo)
    have hden_p : p i.succ - p i.castSucc ≠ 0 := sub_ne_zero.mpr hlt_p.ne'
    have hden_x : coordX (f (p i.succ)) - coordX (f (p i.castSucc)) ≠ 0 := by
      rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact sub_ne_zero.mpr (by linarith)
    have hratio : (tSeg i - p i.castSucc) / (p i.succ - p i.castSucc) = s := by
      dsimp [tSeg, s]
      field_simp [hden_p]
      ring
    rw [hratio, AffineMap.lineMap_apply_module'] at hline
    apply plane_ext
    · rw [hline]
      simp only [coordX_add, coordX_smul, coordX_sub, coordX_planePt]
      dsimp [s]
      field_simp [hden_x]
      ring
    · rw [hline]
      simp only [coordY_add, coordY_smul, coordY_sub, coordY_planePt]
      dsimp [ySeg, s]
      ring
  have hySeg_inj : ∀ i₁ i₂ : Fin (k + 1), crosses i₁ → crosses i₂ →
      ySeg i₁ = ySeg i₂ → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ hy
    obtain ⟨ht₁, hf₁⟩ := hcross_spec i₁ hi₁
    obtain ⟨ht₂, hf₂⟩ := hcross_spec i₂ hi₂
    have ht₁_Ico : tSeg i₁ ∈ Ico a b :=
      ⟨(hp.1.isIntervalSubdivision.mem_Icc i₁.castSucc).1.trans_lt ht₁.1 |>.le,
        ht₁.2.trans_le (hp.1.isIntervalSubdivision.mem_Icc i₁.succ).2⟩
    have ht₂_Ico : tSeg i₂ ∈ Ico a b :=
      ⟨(hp.1.isIntervalSubdivision.mem_Icc i₂.castSucc).1.trans_lt ht₂.1 |>.le,
        ht₂.2.trans_le (hp.1.isIntervalSubdivision.mem_Icc i₂.succ).2⟩
    have ht_eq : tSeg i₁ = tSeg i₂ :=
      hf.2.injOn_Ico ht₁_Ico ht₂_Ico (by rw [hf₁, hf₂, hy])
    by_contra hne
    exact Set.disjoint_left.mp
      (Order.pairwiseDisjoint_Ioo_castSucc_succ hp.1.strictMono.monotone trivial trivial hne)
      ht₁ (ht_eq ▸ ht₂)
  let C : Finset (Fin (k + 1)) := Finset.univ.filter crosses
  have hi₀_C : i₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_cross⟩
  obtain ⟨iTop, hiTop_C, hiTop_max⟩ := Finset.exists_max_image C ySeg ⟨i₀, hi₀_C⟩
  have hiTop_cross : crosses iTop := (Finset.mem_filter.mp hiTop_C).2
  have hlt_top : ∀ i ∈ C, i ≠ iTop → ySeg i < ySeg iTop := by
    intro i hi hne
    exact lt_of_le_of_ne (hiTop_max i hi) fun heq ↦
      hne (hySeg_inj i iTop (Finset.mem_filter.mp hi).2 hiTop_cross heq)
  obtain ⟨yStar, hyStar_lt, hyStar_above⟩ :
      ∃ yStar : ℝ, yStar < ySeg iTop ∧ ∀ i ∈ C, i ≠ iTop → ySeg i < yStar := by
    by_cases hne : (C.erase iTop).Nonempty
    · obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image (C.erase iTop) ySeg hne
      have hi₂_ne : i₂ ≠ iTop := (Finset.mem_erase.mp hi₂_mem).1
      have hi₂_C : i₂ ∈ C := (Finset.mem_erase.mp hi₂_mem).2
      have hlt2 : ySeg i₂ < ySeg iTop := hlt_top i₂ hi₂_C hi₂_ne
      refine ⟨(ySeg i₂ + ySeg iTop) / 2, by linarith, fun i hi hine ↦ ?_⟩
      have hle := hi₂_max i (Finset.mem_erase.mpr ⟨hine, hi⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨ySeg iTop - 1, by linarith, fun i hi hine ↦ ?_⟩
      have hmem : i ∈ C.erase iTop := Finset.mem_erase.mpr ⟨hine, hi⟩
      rw [hne] at hmem
      simp at hmem
  set c : Plane := planePt xStar yStar
  have hc_not : c ∉ intervalImage f a b := by
    rintro ⟨t, ht, hft⟩
    rw [← hp.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k),
      mem_iUnion] at ht
    obtain ⟨i, hti⟩ := ht
    have hlt_p := hp.1.apply_castSucc_lt_succ i
    have ht_ne1 : t ≠ p i.castSucc := fun heq ↦
      hx_ne i.castSucc (by rw [← heq, hft, coordX_planePt])
    have ht_ne2 : t ≠ p i.succ := fun heq ↦
      hx_ne i.succ (by rw [← heq, hft, coordX_planePt])
    have ht_Ioo : t ∈ Ioo (p i.castSucc) (p i.succ) :=
      ⟨lt_of_le_of_ne hti.1 ht_ne1.symm, lt_of_le_of_ne hti.2 ht_ne2⟩
    set s : ℝ := (t - p i.castSucc) / (p i.succ - p i.castSucc)
    have hs0 : 0 < s := div_pos (sub_pos.mpr ht_Ioo.1) (sub_pos.mpr hlt_p)
    have hs1 : s < 1 := div_lt_one (sub_pos.mpr hlt_p) |>.mpr (sub_lt_sub_right ht_Ioo.2 _)
    have hline := (isPLSubdiv_lineMap hp i).2 t hti
    rw [AffineMap.lineMap_apply_module'] at hline
    have hx_eq : (1 - s) * coordX (f (p i.castSucc)) + s * coordX (f (p i.succ)) = xStar := by
      have hx_c : coordX (f t) = xStar := by rw [hft, coordX_planePt]
      rw [← hx_c, hline]
      simp only [coordX_add, coordX_smul, coordX_sub]
      ring
    have hneX : coordX (f (p i.castSucc)) ≠ coordX (f (p i.succ)) := by
      intro heq
      have hxA : coordX (f (p i.castSucc)) = xStar := by
        rw [← hx_eq, heq]
        ring
      exact hx_ne i.castSucc hxA
    have hi_cross : crosses i := by
      rcases lt_or_gt_of_ne hneX with hlt | hgt
      · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    have hs_eq : s = (xStar - coordX (f (p i.castSucc))) /
        (coordX (f (p i.succ)) - coordX (f (p i.castSucc))) := by
      have hden : coordX (f (p i.succ)) - coordX (f (p i.castSucc)) ≠ 0 := sub_ne_zero.mpr hneX.symm
      field_simp [hden]
      linarith
    have hy_eq : yStar = ySeg i := by
      have hy_c : coordY (f t) = yStar := by rw [hft, coordY_planePt]
      rw [← hy_c, hline]
      simp only [coordY_add, coordY_smul, coordY_sub]
      dsimp [ySeg]
      rw [← hs_eq]
      ring
    have hi_C : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_cross⟩
    by_cases heq : i = iTop
    · subst heq
      linarith
    · exact (hyStar_above i hi_C heq).ne hy_eq.symm
  refine ⟨c, hc_not, ?_⟩
  rw [thomassenParity_eq_subdiv hf.2.isClosedCurve hp hc_not, subdivUpperRayParity_def]
  have hterm : ∀ i : Fin (k + 1),
      segUpperCross (f (p i.castSucc)) (f (p i.succ)) c =
        if i = iTop then (1 : ZMod 2) else 0 := by
    intro i
    rw [segUpperCross_def, coordX_planePt, coordY_planePt]
    change (if crosses i then if yStar < ySeg i then (1 : ZMod 2) else 0 else 0) =
      if i = iTop then 1 else 0
    by_cases heq : i = iTop
    · subst heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hiTop_cross),
        ite_eq_left_of_eq_true _ _ (eq_true hyStar_lt),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      split_ifs with hcr hy
      · have hi_C : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcr⟩
        exact absurd (hy.trans (hyStar_above i hi_C heq)) (lt_irrefl _)
      · rfl
      · rfl
  simp_rw [hterm]
  simp

/-- The complement of the trace of any PL circuit in `Plane` is disconnected. -/
theorem not_isConnected_compl_plCircuit {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ¬ IsConnected (intervalImage f a b)ᶜ := by
  intro hconn
  have himg : IsPreconnected (thomassenParity f a b '' (intervalImage f a b)ᶜ) :=
    hconn.isPreconnected.image _ (continuousOn_thomassenParity hf)
  obtain ⟨c₀, hc₀, hval₀⟩ := exists_thomassenParity_eq_zero hf
  obtain ⟨c₁, hc₁, hval₁⟩ := exists_thomassenParity_eq_one hf
  have hcov : thomassenParity f a b '' (intervalImage f a b)ᶜ ⊆
      ({0} : Set (ZMod 2)) ∪ ({1} : Set (ZMod 2)) := by
    rintro z ⟨_, _, rfl⟩
    have hmem : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    exact hmem _
  have hne0 :
      ((thomassenParity f a b '' (intervalImage f a b)ᶜ) ∩ ({0} : Set (ZMod 2))).Nonempty :=
    ⟨0, ⟨c₀, hc₀, hval₀⟩, rfl⟩
  have hne1 :
      ((thomassenParity f a b '' (intervalImage f a b)ᶜ) ∩ ({1} : Set (ZMod 2))).Nonempty :=
    ⟨1, ⟨c₁, hc₁, hval₁⟩, rfl⟩
  obtain ⟨z, _, hz0, hz1⟩ := himg {0} {1} (isOpen_discrete _) (isOpen_discrete _) hcov hne0 hne1
  rw [mem_singleton_iff] at hz0 hz1
  exact zero_ne_one (hz0.symm.trans hz1)

/-- For any PL circuit `f` on `[a, b]`, there is a real-valued function continuous on
`(intervalImage f a b)ᶜ` whose image on `(intervalImage f a b)ᶜ` is `{0, 1}`
(Section 2, Claim 1). -/
theorem exists_continuousOn_compl_plCircuit_eq_pair {f : ℝ → Plane} {a b : ℝ}
    (hf : IsPLCircuit f a b) :
    ∃ g : Plane → ℝ, ContinuousOn g (intervalImage f a b)ᶜ ∧
      g '' (intervalImage f a b)ᶜ = {0, 1} := by
  let φ : ZMod 2 → ℝ := fun z ↦ if z = 0 then 0 else 1
  refine ⟨fun c ↦ if thomassenParity f a b c = 0 then (0 : ℝ) else 1, ?_, ?_⟩
  · exact (continuous_of_discreteTopology (f := φ)).comp_continuousOn
      (continuousOn_thomassenParity hf)
  · obtain ⟨c₀, hc₀, hval₀⟩ := exists_thomassenParity_eq_zero hf
    obtain ⟨c₁, hc₁, hval₁⟩ := exists_thomassenParity_eq_one hf
    ext y
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨c, _, rfl⟩
      by_cases h0 : thomassenParity f a b c = 0
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h0])
    · rintro (rfl | rfl)
      · exact ⟨c₀, hc₀, by simp [hval₀]⟩
      · exact ⟨c₁, hc₁, by simp [hval₁]⟩

/-- The complement of the trace of any PL circuit in `Plane` is cut by two open sets. -/
theorem exists_cuts_compl_plCircuit {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ∃ A B : Set Plane, Cuts A B (intervalImage f a b)ᶜ := by
  rw [exists_cuts_iff_not_isPreconnected]
  intro hpre
  obtain ⟨c₀, hc₀, _⟩ := exists_thomassenParity_eq_zero hf
  exact not_isConnected_compl_plCircuit hf ⟨⟨c₀, hc₀⟩, hpre⟩

end Papers.arxiv_2604_04296
