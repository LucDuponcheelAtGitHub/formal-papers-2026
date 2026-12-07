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
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Segment

/-!
# Filippov's Parity Map and Its Topological Invariance

Formalization of Steps 1 and 2 (together with the upper-ray disjointness lemma) of Filippov's
proof of the Weak Jordan Theorem from Martin Klazar's paper (`arXiv:2604.04296v4`, Section 3):

- The open vertical strip `openVerticalStrip` between the vertical lines through `f a` and `f b`,
  and the Filippov domain `filippovDomain` on which the parity map is defined and open.
- Upper and lower vertical rays `filippovUpperRay` and `filippovLowerRay`.
- Segment upper-vertical-ray crossing indicator `segRayParity`, subdivision sum `subdivRayParity`,
  invariance under subdivision refinement (`subdivRayParity_refine`) and subdivision independence
  (`subdivRayParity_eq_of_isPLMap`), and the canonical parity map `filippovParity`.
- Telescoping box-boundary identity `segRayParity_add_segRayParity_eq` with half-open strip
  indicator `halfOpenStripInd` and vertical-segment invariance
  `segRayParity_eq_of_disjoint_vertical`.
- Step 1 local constancy and continuity `continuousOn_filippovParity` on `filippovDomain f a b`,
  and constancy `filippovParity_const_of_joinsIn` along any continuous curve `g` joining two points
  in `filippovDomain f a b` disjoint from `intervalImage f a b`.
- Step 2 mod-2 additivity `filippovParity_concat` under curve concatenation, the below-crossings
  parity identity `filippovParity_eq_one_of_below`, and upper-ray disjointness vanishing
  `filippovParity_eq_zero_of_disjoint_upperRay`.

## Main declarations

- `Papers.arxiv_2604_04296.openVerticalStrip`, `Papers.arxiv_2604_04296.filippovDomain`,
  `Papers.arxiv_2604_04296.isOpen_filippovDomain`
- `Papers.arxiv_2604_04296.filippovUpperRay`, `Papers.arxiv_2604_04296.filippovLowerRay`
- `Papers.arxiv_2604_04296.segRayParity`, `Papers.arxiv_2604_04296.subdivRayParity`,
  `Papers.arxiv_2604_04296.subdivRayParity_eq_of_isPLMap`,
  `Papers.arxiv_2604_04296.filippovParity`
- `Papers.arxiv_2604_04296.halfOpenStripInd`,
  `Papers.arxiv_2604_04296.segRayParity_add_segRayParity_eq`,
  `Papers.arxiv_2604_04296.segRayParity_eq_of_disjoint_vertical`
- `Papers.arxiv_2604_04296.continuousOn_filippovParity`,
  `Papers.arxiv_2604_04296.filippovParity_const_of_joinsIn`
- `Papers.arxiv_2604_04296.filippovParity_concat`,
  `Papers.arxiv_2604_04296.filippovParity_eq_one_of_below`,
  `Papers.arxiv_2604_04296.filippovParity_eq_zero_of_disjoint_upperRay`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Filippov}`, lines 812–913):
  Filippov's parity map $N(c, f)$, continuity on $S(f)$, constancy on $g[I]$, additivity mod 2
  under concatenation, below-crossings lemma $N(c, f) = 1$, and upper-ray disjointness
  $N(c, f) = 0$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

/-! ### Open Vertical Strip and Filippov Domain -/

private lemma continuous_coordX : Continuous coordX :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma continuous_coordY : Continuous coordY :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

/-- Open vertical strip strictly between the vertical lines through `f a` and `f b`. -/
def openVerticalStrip (f : ℝ → Plane) (a b : ℝ) : Set Plane :=
  {p : Plane | min (coordX (f a)) (coordX (f b)) < coordX p ∧
    coordX p < max (coordX (f a)) (coordX (f b))}

theorem openVerticalStrip_def (f : ℝ → Plane) (a b : ℝ) :
    openVerticalStrip f a b =
      {p : Plane | min (coordX (f a)) (coordX (f b)) < coordX p ∧
        coordX p < max (coordX (f a)) (coordX (f b))} := rfl

@[simp]
theorem mem_openVerticalStrip_iff {f : ℝ → Plane} {a b : ℝ} {p : Plane} :
    p ∈ openVerticalStrip f a b ↔
      min (coordX (f a)) (coordX (f b)) < coordX p ∧
        coordX p < max (coordX (f a)) (coordX (f b)) := Iff.rfl

/-- The open vertical strip `openVerticalStrip f a b` is open in `Plane`. -/
theorem isOpen_openVerticalStrip (f : ℝ → Plane) (a b : ℝ) :
    IsOpen (openVerticalStrip f a b) := by
  have h : openVerticalStrip f a b =
      coordX ⁻¹' Ioo (min (coordX (f a)) (coordX (f b))) (max (coordX (f a)) (coordX (f b))) :=
    rfl
  rw [h]
  exact isOpen_Ioo.preimage continuous_coordX

/-- The Filippov domain $S(f)$: the complement of $f[[a, b]]$ when $f$ is closed, and the
intersection of `openVerticalStrip f a b` with the complement of $f[[a, b]]$ otherwise. -/
noncomputable def filippovDomain (f : ℝ → Plane) (a b : ℝ) : Set Plane :=
  if f a = f b then (intervalImage f a b)ᶜ else openVerticalStrip f a b \ intervalImage f a b

theorem filippovDomain_def (f : ℝ → Plane) (a b : ℝ) :
    filippovDomain f a b =
      if f a = f b then (intervalImage f a b)ᶜ
      else openVerticalStrip f a b \ intervalImage f a b := rfl

theorem mem_filippovDomain_of_isClosed {f : ℝ → Plane} {a b : ℝ} (h : f a = f b) {p : Plane} :
    p ∈ filippovDomain f a b ↔ p ∉ intervalImage f a b := by
  rw [filippovDomain_def, ite_eq_left h]
  rfl

theorem mem_filippovDomain_of_not_isClosed {f : ℝ → Plane} {a b : ℝ} (h : f a ≠ f b)
    {p : Plane} :
    p ∈ filippovDomain f a b ↔ p ∈ openVerticalStrip f a b ∧ p ∉ intervalImage f a b := by
  rw [filippovDomain_def, ite_eq_right h]
  rfl

/-- Every point of `filippovDomain f a b` lies in `(intervalImage f a b)ᶜ`. -/
theorem subset_compl_intervalImage_filippovDomain (f : ℝ → Plane) (a b : ℝ) :
    filippovDomain f a b ⊆ (intervalImage f a b)ᶜ := by
  intro p hp
  by_cases h : f a = f b
  · exact (mem_filippovDomain_of_isClosed h).mp hp
  · exact ((mem_filippovDomain_of_not_isClosed h).mp hp).2

/-- When `f a ≠ f b`, `filippovDomain f a b` is a subset of `openVerticalStrip f a b`. -/
theorem filippovDomain_subset_openVerticalStrip {f : ℝ → Plane} {a b : ℝ} (h : f a ≠ f b) :
    filippovDomain f a b ⊆ openVerticalStrip f a b :=
  fun _ hp ↦ ((mem_filippovDomain_of_not_isClosed h).mp hp).1

/-- For any map `f` continuous on `[a, b]`, the Filippov domain `filippovDomain f a b` is open. -/
theorem isOpen_filippovDomain {f : ℝ → Plane} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsOpen (filippovDomain f a b) := by
  have hclosed : IsClosed (intervalImage f a b) :=
    (isCompact_Icc.image_of_continuousOn hf).isClosed
  by_cases h : f a = f b
  · rw [filippovDomain_def, ite_eq_left h]
    exact hclosed.isOpen_compl
  · rw [filippovDomain_def, ite_eq_right h]
    exact (isOpen_openVerticalStrip f a b).sdiff hclosed

/-! ### Upper and Lower Vertical Rays -/

/-- Closed vertical ray going upward from `c`. -/
def filippovUpperRay (c : Plane) : Set Plane :=
  {p : Plane | coordX p = coordX c ∧ coordY c ≤ coordY p}

theorem filippovUpperRay_def (c : Plane) :
    filippovUpperRay c = {p : Plane | coordX p = coordX c ∧ coordY c ≤ coordY p} := rfl

@[simp]
theorem mem_filippovUpperRay_iff {c p : Plane} :
    p ∈ filippovUpperRay c ↔ coordX p = coordX c ∧ coordY c ≤ coordY p := Iff.rfl

/-- Closed vertical ray going downward from `c`. -/
def filippovLowerRay (c : Plane) : Set Plane :=
  {p : Plane | coordX p = coordX c ∧ coordY p ≤ coordY c}

theorem filippovLowerRay_def (c : Plane) :
    filippovLowerRay c = {p : Plane | coordX p = coordX c ∧ coordY p ≤ coordY c} := rfl

@[simp]
theorem mem_filippovLowerRay_iff {c p : Plane} :
    p ∈ filippovLowerRay c ↔ coordX p = coordX c ∧ coordY p ≤ coordY c := Iff.rfl

/-! ### Segment Parity Indicator and Subdivision Independence -/

/-- Half-open upper-vertical-ray crossing indicator for the straight segment from `A` to `B`
with respect to basepoint `c`. -/
noncomputable def segRayParity (A B c : Plane) : ZMod 2 :=
  if (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨ (coordX B ≤ coordX c ∧ coordX c < coordX A)
  then if coordY c <
      coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)
    then 1 else 0
  else 0

theorem segRayParity_def (A B c : Plane) :
    segRayParity A B c =
      if (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨ (coordX B ≤ coordX c ∧ coordX c < coordX A)
      then if coordY c <
          coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A)
        then 1 else 0
      else 0 := rfl

/-- Symmetry of `segRayParity` under reversing segment endpoints. -/
theorem segRayParity_symm (A B c : Plane) :
    segRayParity A B c = segRayParity B A c := by
  rw [segRayParity_def, segRayParity_def]
  have hcond : ((coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
      (coordX B ≤ coordX c ∧ coordX c < coordX A)) ↔
      ((coordX B ≤ coordX c ∧ coordX c < coordX A) ∨
      (coordX A ≤ coordX c ∧ coordX c < coordX B)) := or_comm
  by_cases h : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
      (coordX B ≤ coordX c ∧ coordX c < coordX A)
  · have h' : (coordX B ≤ coordX c ∧ coordX c < coordX A) ∨
        (coordX A ≤ coordX c ∧ coordX c < coordX B) := hcond.mp h
    rw [ite_eq_left h, ite_eq_left h']
    have hne : coordX B - coordX A ≠ 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hy : coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) =
        coordY B + (coordX c - coordX B) / (coordX A - coordX B) * (coordY A - coordY B) := by
      field_simp [hne, sub_ne_zero.mpr (sub_ne_zero.mp hne).symm]
      ring
    rw [hy]
  · have h' : ¬ ((coordX B ≤ coordX c ∧ coordX c < coordX A) ∨
        (coordX A ≤ coordX c ∧ coordX c < coordX B)) := fun hh ↦ h (hcond.mpr hh)
    rw [ite_eq_right h, ite_eq_right h']

private lemma halfOpen_between_iff {a m b x : ℝ} (hm : (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a)) :
    ((a ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < a)) ↔
      Xor ((a ≤ x ∧ x < m) ∨ (m ≤ x ∧ x < a)) ((m ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < m)) := by
  rcases hm with ⟨ham, hmb⟩ | ⟨hbm, hma⟩
  · have h1 : ¬ (b ≤ x ∧ x < a) := fun ⟨hba, hxa⟩ ↦ by linarith
    have h2 : ¬ (m ≤ x ∧ x < a) := fun ⟨hma, hxa⟩ ↦ by linarith
    have h3 : ¬ (b ≤ x ∧ x < m) := fun ⟨hbm, hxm⟩ ↦ by linarith
    simp only [Xor, h1, h2, h3, or_false]
    constructor
    · rintro ⟨hax, hxb⟩
      rcases lt_or_ge x m with hxm | hmx
      · exact Or.inl ⟨⟨hax, hxm⟩, fun ⟨hmx', _⟩ ↦ by linarith⟩
      · exact Or.inr ⟨⟨hmx, hxb⟩, fun ⟨_, hxm⟩ ↦ by linarith⟩
    · rintro (⟨⟨hax, hxm⟩, _⟩ | ⟨⟨hmx, hxb⟩, _⟩)
      · exact ⟨hax, hxm.trans_le hmb⟩
      · exact ⟨ham.trans hmx, hxb⟩
  · have h1 : ¬ (a ≤ x ∧ x < b) := fun ⟨hab, hxb⟩ ↦ by linarith
    have h2 : ¬ (a ≤ x ∧ x < m) := fun ⟨ham, hxm⟩ ↦ by linarith
    have h3 : ¬ (m ≤ x ∧ x < b) := fun ⟨hmb, hxb⟩ ↦ by linarith
    simp only [Xor, h1, h2, h3, false_or]
    constructor
    · rintro ⟨hbx, hxa⟩
      rcases lt_or_ge x m with hxm | hmx
      · exact Or.inr ⟨⟨hbx, hxm⟩, fun ⟨hmx', _⟩ ↦ by linarith⟩
      · exact Or.inl ⟨⟨hmx, hxa⟩, fun ⟨_, hxm⟩ ↦ by linarith⟩
    · rintro (⟨⟨hmx, hxa⟩, _⟩ | ⟨⟨hbx, hxm⟩, _⟩)
      · exact ⟨hbm.trans hmx, hxa⟩
      · exact ⟨hbx, hxm.trans_le hma⟩

private lemma segRayParity_collinear (u v : Plane) {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (c : Plane) :
    segRayParity (u + t₀ • v) (u + t₁ • v) c + segRayParity (u + t₁ • v) (u + t₂ • v) c =
      segRayParity (u + t₀ • v) (u + t₂ • v) c := by
  let A := u + t₀ • v
  let M := u + t₁ • v
  let B := u + t₂ • v
  change segRayParity A M c + segRayParity M B c = segRayParity A B c
  rcases eq_or_ne (coordX v) 0 with hvx | hvx
  · have hxAM : coordX A = coordX M := by simp [A, M, hvx]
    have hxMB : coordX M = coordX B := by simp [M, B, hvx]
    have hxAB : coordX A = coordX B := hxAM.trans hxMB
    have h1 : ¬ ((coordX A ≤ coordX c ∧ coordX c < coordX M) ∨
        (coordX M ≤ coordX c ∧ coordX c < coordX A)) := by
      rw [hxAM]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    have h2 : ¬ ((coordX M ≤ coordX c ∧ coordX c < coordX B) ∨
        (coordX B ≤ coordX c ∧ coordX c < coordX M)) := by
      rw [hxMB]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    have h3 : ¬ ((coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
        (coordX B ≤ coordX c ∧ coordX c < coordX A)) := by
      rw [hxAB]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    rw [segRayParity_def A M c, ite_eq_right h1, segRayParity_def M B c, ite_eq_right h2,
      segRayParity_def A B c, ite_eq_right h3, add_zero]
  · set yStar : ℝ := coordY u + (coordX c - coordX u) / coordX v * coordY v
    have hy_eq : ∀ {s₁ s₂ : ℝ}, s₁ ≠ s₂ →
        coordY (u + s₁ • v) +
          (coordX c - coordX (u + s₁ • v)) / (coordX (u + s₂ • v) - coordX (u + s₁ • v)) *
            (coordY (u + s₂ • v) - coordY (u + s₁ • v)) = yStar := by
      intro s₁ s₂ hs
      have hden : (s₂ - s₁) * coordX v ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs.symm) hvx
      have heq : (coordX u + s₂ * coordX v) - (coordX u + s₁ * coordX v) =
          (s₂ - s₁) * coordX v := by ring
      simp only [coordX_add, coordX_smul, coordY_add, coordY_smul, yStar]
      rw [heq]
      field_simp [hden, hvx]
      ring
    have hm : (coordX A ≤ coordX M ∧ coordX M ≤ coordX B) ∨
        (coordX B ≤ coordX M ∧ coordX M ≤ coordX A) := by
      rcases lt_or_gt_of_ne hvx with hvneg | hvpos
      · refine Or.inr ⟨?_, ?_⟩ <;> simp only [A, M, B, coordX_add, coordX_smul] <;> nlinarith
      · refine Or.inl ⟨?_, ?_⟩ <;> simp only [A, M, B, coordX_add, coordX_smul] <;> nlinarith
    have hiff := halfOpen_between_iff (x := coordX c) hm
    rw [segRayParity_def A M c, segRayParity_def M B c, segRayParity_def A B c]
    by_cases hAM : (coordX A ≤ coordX c ∧ coordX c < coordX M) ∨
        (coordX M ≤ coordX c ∧ coordX c < coordX A) <;>
      by_cases hMB : (coordX M ≤ coordX c ∧ coordX c < coordX B) ∨
        (coordX B ≤ coordX c ∧ coordX c < coordX M)
    · exfalso
      have hAB : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
          (coordX B ≤ coordX c ∧ coordX c < coordX A) := by
        rcases hm with ⟨ham, hmb⟩ | ⟨hbm, hma⟩
        · rcases hAM with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2.trans_le hmb⟩
          · linarith
        · rcases hAM with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · exact Or.inr ⟨hbm.trans h1, h2⟩
      rcases hiff.mp hAB with ⟨_, hnot⟩ | ⟨_, hnot⟩
      · exact hnot hMB
      · exact hnot hAM
    · have hAB : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
          (coordX B ≤ coordX c ∧ coordX c < coordX A) := hiff.mpr (Or.inl ⟨hAM, hMB⟩)
      have ht01 : t₀ ≠ t₁ := by
        intro heq
        simp only [A, M, heq] at hAM
        rcases hAM with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht02 : t₀ ≠ t₂ := fun heq ↦ ht01 (le_antisymm h01 (heq ▸ h12))
      rw [ite_eq_left hAM, ite_eq_right hMB, ite_eq_left hAB,
        hy_eq ht01, hy_eq ht02, add_zero]
    · have hAB : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
          (coordX B ≤ coordX c ∧ coordX c < coordX A) := hiff.mpr (Or.inr ⟨hMB, hAM⟩)
      have ht12 : t₁ ≠ t₂ := by
        intro heq
        simp only [M, B, heq] at hMB
        rcases hMB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht02 : t₀ ≠ t₂ := fun heq ↦ ht12 (le_antisymm h12 (heq ▸ h01))
      rw [ite_eq_right hAM, ite_eq_left hMB, ite_eq_left hAB,
        hy_eq ht12, hy_eq ht02, zero_add]
    · have hAB : ¬ ((coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
          (coordX B ≤ coordX c ∧ coordX c < coordX A)) := by
        intro hAB
        rcases hiff.mp hAB with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hAM h1
        · exact hMB h1
      rw [ite_eq_right hAM, ite_eq_right hMB, ite_eq_right hAB, add_zero]

/-- Parity sum of upper-vertical-ray crossings along a finite subdivision `p : Fin (k + 2) → ℝ`. -/
noncomputable def subdivRayParity (f : ℝ → Plane) {k : ℕ} (p : Fin (k + 2) → ℝ)
    (c : Plane) : ZMod 2 :=
  ∑ i : Fin (k + 1), segRayParity (f (p i.castSucc)) (f (p i.succ)) c

theorem subdivRayParity_def (f : ℝ → Plane) {k : ℕ} (p : Fin (k + 2) → ℝ) (c : Plane) :
    subdivRayParity f p c =
      ∑ i : Fin (k + 1), segRayParity (f (p i.castSucc)) (f (p i.succ)) c := rfl

private lemma subdivRayParity_affine_eq {f : ℝ → Plane} {n : ℕ} {h : Fin (n + 2) → ℝ}
    (hh : Monotone h) {u v : Plane}
    (hf : ∀ t ∈ Icc (h 0) (h (Fin.last (n + 1))), f t = u + t • v) (c : Plane) :
    subdivRayParity f h c = segRayParity (f (h 0)) (f (h (Fin.last (n + 1)))) c := by
  induction n with
  | zero =>
    rw [subdivRayParity_def, Fin.sum_univ_one]
    rfl
  | succ n ih =>
    rw [subdivRayParity_def, Fin.sum_univ_castSucc]
    let h' : Fin (n + 2) → ℝ := h ∘ Fin.castSucc
    have hh' : Monotone h' := hh.comp fun _ _ hij ↦ Fin.castSucc_le_castSucc_iff.mpr hij
    have hlast_le : h (Fin.last (n + 1)).castSucc ≤ h (Fin.last (n + 2)) :=
      hh (Fin.le_last _)
    have hf' : ∀ t ∈ Icc (h' 0) (h' (Fin.last (n + 1))), f t = u + t • v :=
      fun t ht ↦ hf t ⟨ht.1, ht.2.trans hlast_le⟩
    have hcongr : (∑ i : Fin (n + 1),
        segRayParity (f (h i.castSucc.castSucc)) (f (h i.castSucc.succ)) c) =
        subdivRayParity f h' c := by
      rw [subdivRayParity_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [h', Function.comp_apply, Fin.succ_castSucc]
    rw [hcongr, ih hh' hf']
    have h0_mem : h 0 ∈ Icc (h 0) (h (Fin.last (n + 2))) :=
      ⟨le_rfl, hh (Fin.zero_le _)⟩
    have h1_mem : h (Fin.last (n + 1)).castSucc ∈ Icc (h 0) (h (Fin.last (n + 2))) :=
      ⟨hh (Fin.zero_le _), hlast_le⟩
    have h2_mem : h (Fin.last (n + 2)) ∈ Icc (h 0) (h (Fin.last (n + 2))) :=
      ⟨hh (Fin.zero_le _), le_rfl⟩
    simp only [h', Function.comp_apply, Fin.castSucc_zero]
    rw [Fin.succ_last, hf _ h0_mem, hf _ h1_mem, hf _ h2_mem]
    exact segRayParity_collinear u v (hh (Fin.zero_le _)) hlast_le c

private noncomputable def partialRayParity (f : ℝ → Plane) {M : ℕ} (q : Fin (M + 1) → ℝ)
    (c : Plane) (idx : Fin (M + 1)) : ZMod 2 :=
  ∑ j : Fin M, if j.succ ≤ idx then segRayParity (f (q j.castSucc)) (f (q j.succ)) c else 0

private lemma partialRayParity_zero (f : ℝ → Plane) {M : ℕ} (q : Fin (M + 1) → ℝ) (c : Plane) :
    partialRayParity f q c 0 = 0 := by
  simp [partialRayParity, Fin.ext_iff]

private lemma partialRayParity_last (f : ℝ → Plane) {m : ℕ} (q : Fin (m + 2) → ℝ) (c : Plane) :
    partialRayParity f q c (Fin.last (m + 1)) = subdivRayParity f q c := by
  simp [partialRayParity, subdivRayParity_def, Fin.le_last]

private lemma partialRayParity_sub_eq {f : ℝ → Plane} {m : ℕ} {q : Fin (m + 2) → ℝ}
    (hq : Monotone q) {a b : Fin (m + 2)} (hab : a ≤ b) {u v : Plane}
    (hf : ∀ t ∈ Icc (q a) (q b), f t = u + t • v) (c : Plane) :
    partialRayParity f q c b - partialRayParity f q c a =
      segRayParity (f (q a)) (f (q b)) c := by
  obtain ⟨n, hbn⟩ : ∃ n : ℕ, b.val = a.val + n :=
    ⟨b.val - a.val, by rw [Fin.le_iff_val_le_val] at hab; omega⟩
  cases n with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    rw [heq, sub_self]
    have hnot : ¬ ((coordX (f (q b)) ≤ coordX c ∧ coordX c < coordX (f (q b))) ∨
        (coordX (f (q b)) ≤ coordX c ∧ coordX c < coordX (f (q b)))) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    rw [segRayParity_def, ite_eq_right hnot]
  | succ n' =>
    let h : Fin (n' + 2) → ℝ := fun k ↦ q ⟨a.val + k.val, by
      have hk := k.isLt
      have hb := b.isLt
      omega⟩
    have hh : Monotone h := by
      intro i j hij
      apply hq
      rw [Fin.le_iff_val_le_val] at hij ⊢
      exact Nat.add_le_add_left hij a.val
    have hh0 : h 0 = q a := congrArg q (Fin.ext (by simp))
    have hhlast : h (Fin.last (n' + 1)) = q b := congrArg q (Fin.ext (by simp [hbn]))
    have hf' : ∀ t ∈ Icc (h 0) (h (Fin.last (n' + 1))), f t = u + t • v := by
      rw [hh0, hhlast]; exact hf
    have htel := subdivRayParity_affine_eq hh hf' c
    rw [hh0, hhlast] at htel
    rw [← htel, subdivRayParity_def]
    let g : Fin (m + 1) → ZMod 2 := fun j ↦
      segRayParity (f (q j.castSucc)) (f (q j.succ)) c
    have hfilter : partialRayParity f q c b - partialRayParity f q c a =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ a ≤ j.castSucc ∧ j.succ ≤ b), g j := by
      simp only [partialRayParity, ← Finset.sum_filter]
      have hsub : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.succ ≤ a) ⊆
          Finset.univ.filter (fun j : Fin (m + 1) ↦ j.succ ≤ b) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans hab⟩
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun k _ ↦ ⟨a.val + k.val, by
      have hk := k.isLt
      have hb := b.isLt
      omega⟩) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Fin.le_iff_val_le_val, Fin.val_castSucc]
        change a.val ≤ a.val + k.val
        omega
      · rw [Fin.le_iff_val_le_val, Fin.val_succ]
        change a.val + k.val + 1 ≤ b.val
        have hk := k.isLt
        omega
    · intro k₁ _ k₂ _ hk
      ext
      have := congrArg Fin.val hk
      change a.val + k₁.val = a.val + k₂.val at this
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨_, haj, hjb⟩ := hj
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc] at haj
      rw [Fin.le_iff_val_le_val, Fin.val_succ] at hjb
      refine ⟨⟨j.val - a.val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      change a.val + (j.val - a.val) = j.val
      omega
    · intro k _
      dsimp only [g, h]
      congr 1

private lemma subdivRayParity_refine_index {f : ℝ → Plane} {k m : ℕ}
    {q : Fin (m + 2) → ℝ} (hq : Monotone q) {r : Fin (k + 2) → Fin (m + 2)}
    (hr_mono : Monotone r) (hr0 : r 0 = 0) (hrlast : r (Fin.last (k + 1)) = Fin.last (m + 1))
    (hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (q (r i.castSucc)) (q (r i.succ)), f t = u + t • v)
    (c : Plane) :
    subdivRayParity f q c = subdivRayParity f (q ∘ r) c := by
  rw [← partialRayParity_last f q c, ← sub_zero (partialRayParity f q c (Fin.last (m + 1))),
    ← partialRayParity_zero f q c,
    ← Order.sum_sub_apply_of_endpoints (partialRayParity f q c) hr0 hrlast, subdivRayParity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨u, v, hf⟩ := hseg i
  exact partialRayParity_sub_eq hq (hr_mono (Fin.castSucc_le_succ i)) hf c

/-- If `q` is a strict interval subdivision of `[a, b]` whose range contains the nodes of a strict
subdivision `p` of `[a, b]` on whose subintervals `f` is affine, then `q` and `p` yield the same
parity sum `subdivRayParity`. -/
theorem subdivRayParity_refine {f : ℝ → Plane} {a b : ℝ} {k m : ℕ}
    {p : Fin (k + 2) → ℝ} {q : Fin (m + 2) → ℝ}
    (hp : Order.IsStrictIntervalSubdivision p a b)
    (hq : Order.IsStrictIntervalSubdivision q a b)
    (hsub : Set.range p ⊆ Set.range q)
    (hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v)
    (c : Plane) :
    subdivRayParity f q c = subdivRayParity f p c := by
  classical
  have hex : ∀ j : Fin (k + 2), ∃ idx : Fin (m + 2), q idx = p j :=
    fun j ↦ hsub ⟨j, rfl⟩
  let r : Fin (k + 2) → Fin (m + 2) := fun j ↦ Classical.choose (hex j)
  have hqr : ∀ j, q (r j) = p j := fun j ↦ Classical.choose_spec (hex j)
  have hr_mono : Monotone r := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hlt' : q (r i) < q (r j) := by
        rw [hqr i, hqr j]
        exact hp.strictMono hlt
      exact (hq.strictMono.lt_iff_lt.mp hlt').le
  have hr0 : r 0 = 0 := by
    apply hq.strictMono.injective
    rw [hqr 0, hp.isIntervalSubdivision.apply_zero, hq.isIntervalSubdivision.apply_zero]
  have hrlast : r (Fin.last (k + 1)) = Fin.last (m + 1) := by
    apply hq.strictMono.injective
    rw [hqr (Fin.last (k + 1)), hp.isIntervalSubdivision.apply_last,
      hq.isIntervalSubdivision.apply_last]
  have hqr_eq : q ∘ r = p := funext hqr
  have hseg' : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (q (r i.castSucc)) (q (r i.succ)), f t = u + t • v := by
    intro i
    rw [hqr i.castSucc, hqr i.succ]
    exact hseg i
  have hres := subdivRayParity_refine_index hq.isIntervalSubdivision.monotone hr_mono hr0 hrlast
    hseg' c
  rwa [hqr_eq] at hres

/-- Subdivision independence: any two strict subdivisions of `[a, b]` on whose closed cells `f` is
affine yield the exact same parity sum `subdivRayParity`. -/
theorem subdivRayParity_eq_of_isPLMap {f : ℝ → Plane} {a b : ℝ} (hab : a < b)
    {k₁ k₂ : ℕ} {p₁ : Fin (k₁ + 2) → ℝ} {p₂ : Fin (k₂ + 2) → ℝ}
    (hp₁ : Order.IsStrictIntervalSubdivision p₁ a b)
    (hp₂ : Order.IsStrictIntervalSubdivision p₂ a b)
    (hseg₁ : ∀ i : Fin (k₁ + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p₁ i.castSucc) (p₁ i.succ), f t = u + t • v)
    (hseg₂ : ∀ i : Fin (k₂ + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p₂ i.castSucc) (p₂ i.succ), f t = u + t • v)
    (c : Plane) :
    subdivRayParity f p₁ c = subdivRayParity f p₂ c := by
  classical
  let P : Finset ℝ := Finset.univ.image p₁ ∪ Finset.univ.image p₂
  obtain ⟨N, q, hN, hq, hrange, -⟩ := Order.exists_strictIntervalSubdivision_disjoint_finset hab P
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hsub₁ : Set.range p₁ ⊆ Set.range q := by
    rintro x ⟨j, rfl⟩
    exact hrange (p₁ j) (Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ (Finset.mem_univ j)))
      (hp₁.isIntervalSubdivision.mem_Icc j)
  have hsub₂ : Set.range p₂ ⊆ Set.range q := by
    rintro x ⟨j, rfl⟩
    exact hrange (p₂ j) (Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ (Finset.mem_univ j)))
      (hp₂.isIntervalSubdivision.mem_Icc j)
  rw [← subdivRayParity_refine hp₁ hq hsub₁ hseg₁ c,
    ← subdivRayParity_refine hp₂ hq hsub₂ hseg₂ c]

/-- Filippov's parity map $N(c, f) \in \mathrm{ZMod}\ 2$ for a piecewise-linear curve $f$ on
$[a, b]$. -/
noncomputable def filippovParity (f : ℝ → Plane) (a b : ℝ) (c : Plane) : ZMod 2 := by
  classical
  exact if h : IsPLMap f a b then
    subdivRayParity f h.exists_subdivision_lineMap.choose_spec.choose c
  else 0

theorem filippovParity_def (f : ℝ → Plane) (a b : ℝ) (c : Plane) :
    filippovParity f a b c = by
      classical
      exact if h : IsPLMap f a b then
        subdivRayParity f h.exists_subdivision_lineMap.choose_spec.choose c
      else 0 := rfl

/-- Evaluation of `filippovParity f a b c` along any strict subdivision of `[a, b]` on whose
closed subintervals `f` is affine. -/
theorem filippovParity_eq_subdiv {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {k : ℕ} {p : Fin (k + 2) → ℝ} (hp : Order.IsStrictIntervalSubdivision p a b)
    (hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v)
    (c : Plane) :
    filippovParity f a b c = subdivRayParity f p c := by
  classical
  rw [filippovParity_def, dite_eq_left hf]
  let p₀ := hf.exists_subdivision_lineMap.choose_spec.choose
  obtain ⟨hp₀, hline⟩ := hf.exists_subdivision_lineMap.choose_spec.choose_spec
  refine subdivRayParity_eq_of_isPLMap hf.lt hp₀ hp (fun i ↦ ?_) hseg c
  let s : ℝ := 1 / (p₀ i.succ - p₀ i.castSucc)
  refine ⟨f (p₀ i.castSucc) - (p₀ i.castSucc * s) • (f (p₀ i.succ) - f (p₀ i.castSucc)),
    s • (f (p₀ i.succ) - f (p₀ i.castSucc)), fun t ht ↦ ?_⟩
  rw [(hline i).2 t ht, AffineMap.lineMap_apply_module']
  dsimp only [s]
  module

/-! ### Box-Boundary Telescoping Identity and Vertical Invariance -/

/-- Indicator in `ZMod 2` of the half-open upper vertical strip `(x₀, x₁] × (y₀, ∞)`. -/
noncomputable def halfOpenStripInd (x₀ x₁ y₀ : ℝ) (P : Plane) : ZMod 2 :=
  if x₀ < coordX P ∧ coordX P ≤ x₁ ∧ y₀ < coordY P then 1 else 0

theorem halfOpenStripInd_def (x₀ x₁ y₀ : ℝ) (P : Plane) :
    halfOpenStripInd x₀ x₁ y₀ P =
      if x₀ < coordX P ∧ coordX P ≤ x₁ ∧ y₀ < coordY P then 1 else 0 := rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_strip_combinatorics {x₀ x₁ xA xB : ℝ} (hx : x₀ < x₁) (hAB : xA < xB) :
    (if xA ≤ x₀ ∧ x₀ < xB then (1 : ZMod 2) else 0) +
      (if xA ≤ x₁ ∧ x₁ < xB then 1 else 0) =
    (if x₀ < xA ∧ xA ≤ x₁ then 1 else 0) +
      (if x₀ < xB ∧ xB ≤ x₁ then 1 else 0) := by
  rcases le_or_gt xA x₀ with hA0 | h0A <;> rcases le_or_gt xA x₁ with hA1 | h1A <;>
    rcases lt_or_ge x₀ xB with h0B | hB0 <;> rcases lt_or_ge x₁ xB with h1B | hB1 <;>
    try (exfalso; linarith)
  · simp [hA0, hA1, h0B, h1B, not_lt.mpr hA0, not_le.mpr h1B, zmod2_add_self]
  · simp [hA0, hA1, h0B, hB1, not_lt.mpr hA0, not_lt.mpr hB1]
  · simp [hA0, hA1, hB1, not_lt.mpr hA0, not_lt.mpr hB0, not_lt.mpr hB1]
  · simp [h0A, hA1, h0B, h1B, not_le.mpr h0A, not_le.mpr h1B]
  · simp [h0A, hA1, h0B, hB1, not_le.mpr h0A, not_lt.mpr hB1, zmod2_add_self]
  · simp [h0A, h0B, h1B, not_le.mpr h0A, not_le.mpr h1A, not_le.mpr h1B]

private lemma segRayParity_add_segRayParity_eq_of_lt {x₀ x₁ y₀ : ℝ} {A B : Plane}
    (hx : x₀ < x₁) (hAB : coordX A < coordX B)
    (hnot : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, (1 - t) • A + t • B ≠ planePt x y₀) :
    segRayParity A B (planePt x₀ y₀) + segRayParity A B (planePt x₁ y₀) =
      halfOpenStripInd x₀ x₁ y₀ A + halfOpenStripInd x₀ x₁ y₀ B := by
  set xA := coordX A
  set yA := coordY A
  set xB := coordX B
  set yB := coordY B
  have hden : xB - xA ≠ 0 := sub_ne_zero.mpr hAB.ne'
  let yLine : ℝ → ℝ := fun x ↦ yA + (x - xA) / (xB - xA) * (yB - yA)
  have hyA : yLine xA = yA := by simp [yLine]
  have hyB : yLine xB = yB := by simp [yLine, div_self hden]
  have hyLine_ne : ∀ x ∈ Icc x₀ x₁, x ∈ Icc xA xB → yLine x ≠ y₀ := by
    intro x hx01 hxAB hy
    let t : ℝ := (x - xA) / (xB - xA)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxAB.1) (sub_pos.mpr hAB).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hAB)).mpr (sub_le_sub_right hxAB.2 xA)
    have hpt : (1 - t) • A + t • B = planePt x y₀ := by
      apply plane_ext
      · simp only [coordX_add, coordX_smul, coordX_planePt, t]
        change (1 - (x - xA) / (xB - xA)) * xA + (x - xA) / (xB - xA) * xB = x
        field_simp [hden]
        ring
      · simp only [coordY_add, coordY_smul, coordY_planePt]
        change (1 - t) * yA + t * yB = y₀
        have hlin : (1 - t) * yA + t * yB = yLine x := by
          dsimp [t, yLine]
          field_simp [hden]
          ring
        rw [hlin, hy]
    exact hnot t ⟨ht0, ht1⟩ x hx01 hpt
  have hnot0 : ¬ (xB ≤ x₀ ∧ x₀ < xA) := fun ⟨h1, h2⟩ ↦ by linarith
  have hnot1 : ¬ (xB ≤ x₁ ∧ x₁ < xA) := fun ⟨h1, h2⟩ ↦ by linarith
  have hcond0 : ((xA ≤ x₀ ∧ x₀ < xB) ∨ (xB ≤ x₀ ∧ x₀ < xA)) ↔ (xA ≤ x₀ ∧ x₀ < xB) :=
    or_iff_left hnot0
  have hcond1 : ((xA ≤ x₁ ∧ x₁ < xB) ∨ (xB ≤ x₁ ∧ x₁ < xA)) ↔ (xA ≤ x₁ ∧ x₁ < xB) :=
    or_iff_left hnot1
  have hlhs0 : segRayParity A B (planePt x₀ y₀) =
      if xA ≤ x₀ ∧ x₀ < xB then if y₀ < yLine x₀ then (1 : ZMod 2) else 0 else 0 := by
    rw [segRayParity_def]
    by_cases h : xA ≤ x₀ ∧ x₀ < xB
    · have h' : (coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
          (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A) := by
        simpa [coordX_planePt, xA, xB] using hcond0.mpr h
      rw [ite_eq_left h', ite_eq_left h]
      simp only [coordX_planePt, coordY_planePt]
      rfl
    · have h' : ¬ ((coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
          (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A)) := by
        simpa [coordX_planePt, xA, xB, hcond0] using h
      rw [ite_eq_right h', ite_eq_right h]
  have hlhs1 : segRayParity A B (planePt x₁ y₀) =
      if xA ≤ x₁ ∧ x₁ < xB then if y₀ < yLine x₁ then (1 : ZMod 2) else 0 else 0 := by
    rw [segRayParity_def]
    by_cases h : xA ≤ x₁ ∧ x₁ < xB
    · have h' : (coordX A ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX B) ∨
          (coordX B ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX A) := by
        simpa [coordX_planePt, xA, xB] using hcond1.mpr h
      rw [ite_eq_left h', ite_eq_left h]
      simp only [coordX_planePt, coordY_planePt]
      rfl
    · have h' : ¬ ((coordX A ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX B) ∨
          (coordX B ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX A)) := by
        simpa [coordX_planePt, xA, xB, hcond1] using h
      rw [ite_eq_right h', ite_eq_right h]
  rw [hlhs0, hlhs1, halfOpenStripInd_def, halfOpenStripInd_def]
  change (if xA ≤ x₀ ∧ x₀ < xB then if y₀ < yLine x₀ then (1 : ZMod 2) else 0 else 0) +
      (if xA ≤ x₁ ∧ x₁ < xB then if y₀ < yLine x₁ then (1 : ZMod 2) else 0 else 0) =
    (if x₀ < xA ∧ xA ≤ x₁ ∧ y₀ < yA then 1 else 0) +
      (if x₀ < xB ∧ xB ≤ x₁ ∧ y₀ < yB then 1 else 0)
  by_cases hJ : max x₀ xA ≤ min x₁ xB
  · set m := max x₀ xA
    have hm01 : m ∈ Icc x₀ x₁ := ⟨le_max_left x₀ xA, hJ.trans (min_le_left x₁ xB)⟩
    have hmAB : m ∈ Icc xA xB := ⟨le_max_right x₀ xA, hJ.trans (min_le_right x₁ xB)⟩
    have hm_ne : yLine m ≠ y₀ := hyLine_ne m hm01 hmAB
    have hyLine_affine : ∀ u v t : ℝ, yLine ((1 - t) * u + t * v) =
        (1 - t) * yLine u + t * yLine v := by
      intro u v t
      dsimp [yLine]
      field_simp [hden]
      ring
    have hsame_sign : ∀ x ∈ Icc x₀ x₁, x ∈ Icc xA xB → (y₀ < yLine x ↔ y₀ < yLine m) := by
      intro x hx01 hxAB
      have hx_ne : yLine x ≠ y₀ := hyLine_ne x hx01 hxAB
      rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt <;>
        rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
      · simp [hm_lt.not_gt, hx_lt.not_gt]
      · exfalso
        let s : ℝ := (y₀ - yLine x) / (yLine m - yLine x)
        have hden_s : yLine m - yLine x ≠ 0 := by linarith
        have hs0 : 0 ≤ s :=
          div_nonneg_of_nonpos (sub_nonpos.mpr hx_gt.le) (sub_nonpos.mpr (by linarith))
        have hs1 : s ≤ 1 := by
          dsimp [s]
          rw [div_le_one_of_neg (by linarith)]
          linarith
        let z : ℝ := (1 - s) * x + s * m
        have hz01 : z ∈ Icc x₀ x₁ := ⟨by nlinarith [hx01.1, hm01.1], by nlinarith [hx01.2, hm01.2]⟩
        have hzAB : z ∈ Icc xA xB := ⟨by nlinarith [hxAB.1, hmAB.1], by nlinarith [hxAB.2, hmAB.2]⟩
        have hyz : yLine z = y₀ := by
          rw [show z = (1 - s) * x + s * m from rfl, hyLine_affine]
          dsimp [s]
          field_simp [hden_s]
          ring
        exact hyLine_ne z hz01 hzAB hyz
      · exfalso
        let s : ℝ := (y₀ - yLine m) / (yLine x - yLine m)
        have hden_s : yLine x - yLine m ≠ 0 := by linarith
        have hs0 : 0 ≤ s :=
          div_nonneg_of_nonpos (sub_nonpos.mpr hm_gt.le) (sub_nonpos.mpr (by linarith))
        have hs1 : s ≤ 1 := by
          dsimp [s]
          rw [div_le_one_of_neg (by linarith)]
          linarith
        let z : ℝ := (1 - s) * m + s * x
        have hz01 : z ∈ Icc x₀ x₁ := ⟨by nlinarith [hx01.1, hm01.1], by nlinarith [hx01.2, hm01.2]⟩
        have hzAB : z ∈ Icc xA xB := ⟨by nlinarith [hxAB.1, hmAB.1], by nlinarith [hxAB.2, hmAB.2]⟩
        have hyz : yLine z = y₀ := by
          rw [show z = (1 - s) * m + s * x from rfl, hyLine_affine]
          dsimp [s]
          field_simp [hden_s]
          ring
        exact hyLine_ne z hz01 hzAB hyz
      · simp [hm_gt, hx_gt]
    rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
    · have h0 : ¬ (xA ≤ x₀ ∧ x₀ < xB ∧ y₀ < yLine x₀) := by
        rintro ⟨h1, h2, h3⟩
        have hlt := (hsame_sign x₀ ⟨le_rfl, hx.le⟩ ⟨h1, h2.le⟩).mp h3
        linarith
      have h1 : ¬ (xA ≤ x₁ ∧ x₁ < xB ∧ y₀ < yLine x₁) := by
        rintro ⟨h1, h2, h3⟩
        have hlt := (hsame_sign x₁ ⟨hx.le, le_rfl⟩ ⟨h1, h2.le⟩).mp h3
        linarith
      have h2 : ¬ (x₀ < xA ∧ xA ≤ x₁ ∧ y₀ < yA) := by
        rintro ⟨h1, h2, h3⟩
        have hlt := (hsame_sign xA ⟨h1.le, h2⟩ ⟨le_rfl, hAB.le⟩).mp (hyA ▸ h3)
        linarith
      have h3 : ¬ (x₀ < xB ∧ xB ≤ x₁ ∧ y₀ < yB) := by
        rintro ⟨h1, h2, h3⟩
        have hlt := (hsame_sign xB ⟨h1.le, h2⟩ ⟨hAB.le, le_rfl⟩).mp (hyB ▸ h3)
        linarith
      have h0' :
          (if xA ≤ x₀ ∧ x₀ < xB then if y₀ < yLine x₀ then (1 : ZMod 2) else 0 else 0) = 0 := by
        split_ifs with ha hb <;> [exact absurd ⟨ha.1, ha.2, hb⟩ h0; rfl; rfl]
      have h1' :
          (if xA ≤ x₁ ∧ x₁ < xB then if y₀ < yLine x₁ then (1 : ZMod 2) else 0 else 0) = 0 := by
        split_ifs with ha hb <;> [exact absurd ⟨ha.1, ha.2, hb⟩ h1; rfl; rfl]
      rw [h0', h1', ite_eq_right h2, ite_eq_right h3, add_zero]
    · have h0 : (if xA ≤ x₀ ∧ x₀ < xB then if y₀ < yLine x₀ then (1 : ZMod 2) else 0 else 0) =
          if xA ≤ x₀ ∧ x₀ < xB then 1 else 0 := by
        split_ifs with ha hb
        · rfl
        · exact absurd ((hsame_sign x₀ ⟨le_rfl, hx.le⟩ ⟨ha.1, ha.2.le⟩).mpr hm_gt) hb
        · rfl
      have h1 : (if xA ≤ x₁ ∧ x₁ < xB then if y₀ < yLine x₁ then (1 : ZMod 2) else 0 else 0) =
          if xA ≤ x₁ ∧ x₁ < xB then 1 else 0 := by
        split_ifs with ha hb
        · rfl
        · exact absurd ((hsame_sign x₁ ⟨hx.le, le_rfl⟩ ⟨ha.1, ha.2.le⟩).mpr hm_gt) hb
        · rfl
      have h2 : (if x₀ < xA ∧ xA ≤ x₁ ∧ y₀ < yA then (1 : ZMod 2) else 0) =
          if x₀ < xA ∧ xA ≤ x₁ then 1 else 0 := by
        by_cases ha : x₀ < xA ∧ xA ≤ x₁
        · have hyA_gt : y₀ < yA := hyA ▸ (hsame_sign xA ⟨ha.1.le, ha.2⟩ ⟨le_rfl, hAB.le⟩).mpr hm_gt
          rw [ite_eq_left ⟨ha.1, ha.2, hyA_gt⟩, ite_eq_left ha]
        · rw [ite_eq_right (fun ⟨h1, h2, _⟩ ↦ ha ⟨h1, h2⟩), ite_eq_right ha]
      have h3 : (if x₀ < xB ∧ xB ≤ x₁ ∧ y₀ < yB then (1 : ZMod 2) else 0) =
          if x₀ < xB ∧ xB ≤ x₁ then 1 else 0 := by
        by_cases ha : x₀ < xB ∧ xB ≤ x₁
        · have hyB_gt : y₀ < yB := hyB ▸ (hsame_sign xB ⟨ha.1.le, ha.2⟩ ⟨hAB.le, le_rfl⟩).mpr hm_gt
          rw [ite_eq_left ⟨ha.1, ha.2, hyB_gt⟩, ite_eq_left ha]
        · rw [ite_eq_right (fun ⟨h1, h2, _⟩ ↦ ha ⟨h1, h2⟩), ite_eq_right ha]
      rw [h0, h1, h2, h3]
      exact zmod2_strip_combinatorics hx hAB
  · push Not at hJ
    have hdisj_int : x₁ < xA ∨ xB < x₀ := by
      rcases lt_or_ge xB x₀ with hB0 | h0B
      · exact Or.inr hB0
      · rcases lt_or_ge x₁ xA with h1A | hA1
        · exact Or.inl h1A
        · exfalso
          have h1 : max x₀ xA ≤ min x₁ xB := le_min (max_le hx.le hA1) (max_le h0B hAB.le)
          linarith
    rcases hdisj_int with h1A | hB0
    · have h0 : ¬ (xA ≤ x₀ ∧ x₀ < xB) := fun ⟨h1, _⟩ ↦ by linarith
      have h1 : ¬ (xA ≤ x₁ ∧ x₁ < xB) := fun ⟨h1, _⟩ ↦ by linarith
      have h2 : ¬ (x₀ < xA ∧ xA ≤ x₁ ∧ y₀ < yA) := fun ⟨_, h2, _⟩ ↦ by linarith
      have h3 : ¬ (x₀ < xB ∧ xB ≤ x₁ ∧ y₀ < yB) := fun ⟨_, h2, _⟩ ↦ by linarith
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
    · have h0 : ¬ (xA ≤ x₀ ∧ x₀ < xB) := fun ⟨_, h2⟩ ↦ by linarith
      have h1 : ¬ (xA ≤ x₁ ∧ x₁ < xB) := fun ⟨_, h2⟩ ↦ by linarith
      have h2 : ¬ (x₀ < xA ∧ xA ≤ x₁ ∧ y₀ < yA) := fun ⟨h1, _, _⟩ ↦ by linarith
      have h3 : ¬ (x₀ < xB ∧ xB ≤ x₁ ∧ y₀ < yB) := fun ⟨h1, _, _⟩ ↦ by linarith
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]

/-- Telescoping box-boundary identity: if `x₀ < x₁` and the closed segment `[A, B]` is disjoint
from the horizontal segment `[x₀, x₁] × {y₀}`, then the mod-2 sum of upper-ray parities at
`(x₀, y₀)` and `(x₁, y₀)` equals the mod-2 sum of half-open strip indicators at `A` and `B`. -/
theorem segRayParity_add_segRayParity_eq {x₀ x₁ y₀ : ℝ} {A B : Plane} (hx : x₀ < x₁)
    (hdisj : Disjoint {(1 - t) • A + t • B | t ∈ Icc (0 : ℝ) 1}
      {planePt x y₀ | x ∈ Icc x₀ x₁}) :
    segRayParity A B (planePt x₀ y₀) + segRayParity A B (planePt x₁ y₀) =
      halfOpenStripInd x₀ x₁ y₀ A + halfOpenStripInd x₀ x₁ y₀ B := by
  have hnot : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, (1 - t) • A + t • B ≠ planePt x y₀ :=
    fun t ht x hx' heq ↦ Set.disjoint_left.mp hdisj ⟨t, ht, rfl⟩ ⟨x, hx', heq.symm⟩
  rcases lt_trichotomy (coordX A) (coordX B) with hAB | hAB | hBA
  · exact segRayParity_add_segRayParity_eq_of_lt hx hAB hnot
  · have h0 : ¬ ((coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A)) := by
      rw [hAB]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    have h1 : ¬ ((coordX A ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₁ y₀) ∧ coordX (planePt x₁ y₀) < coordX A)) := by
      rw [hAB]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    rw [segRayParity_def A B (planePt x₀ y₀), ite_eq_right h0,
      segRayParity_def A B (planePt x₁ y₀), ite_eq_right h1, add_zero]
    rw [halfOpenStripInd_def, halfOpenStripInd_def, ← hAB]
    by_cases hxA : x₀ < coordX A ∧ coordX A ≤ x₁
    · have hy_ne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * coordY A + t * coordY B ≠ y₀ := by
        intro t ht hy
        have hpt : (1 - t) • A + t • B = planePt (coordX A) y₀ := by
          apply plane_ext
          · simp only [coordX_add, coordX_smul, coordX_planePt, ← hAB]
            ring
          · simp only [coordY_add, coordY_smul, coordY_planePt]
            exact hy
        exact hnot t ht (coordX A) ⟨hxA.1.le, hxA.2⟩ hpt
      have hyA_ne : coordY A ≠ y₀ := by simpa using hy_ne 0 ⟨le_rfl, zero_le_one⟩
      have hyB_ne : coordY B ≠ y₀ := by simpa using hy_ne 1 ⟨zero_le_one, le_rfl⟩
      rcases lt_or_gt_of_ne hyA_ne with hyA_lt | hyA_gt <;>
        rcases lt_or_gt_of_ne hyB_ne with hyB_lt | hyB_gt
      · have ha : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY A) := fun ⟨_, _, h⟩ ↦ by linarith
        have hb : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY B) := fun ⟨_, _, h⟩ ↦ by linarith
        rw [ite_eq_right ha, ite_eq_right hb, add_zero]
      · exfalso
        let t : ℝ := (y₀ - coordY A) / (coordY B - coordY A)
        have hden : coordY B - coordY A ≠ 0 := by linarith
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyA_lt.le) (sub_pos.mpr (by linarith)).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)
        have hy : (1 - t) * coordY A + t * coordY B = y₀ := by
          dsimp [t]; field_simp [hden]; ring
        exact hy_ne t ⟨ht0, ht1⟩ hy
      · exfalso
        let t : ℝ := (y₀ - coordY B) / (coordY A - coordY B)
        have hden : coordY A - coordY B ≠ 0 := by linarith
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyB_lt.le) (sub_pos.mpr (by linarith)).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)
        have hy : (1 - (1 - t)) * coordY A + (1 - t) * coordY B = y₀ := by
          dsimp [t]; field_simp [hden]; ring
        exact hy_ne (1 - t) ⟨by linarith, by linarith⟩ hy
      · have ha : x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY A := ⟨hxA.1, hxA.2, hyA_gt⟩
        have hb : x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY B := ⟨hxA.1, hxA.2, hyB_gt⟩
        rw [ite_eq_left ha, ite_eq_left hb, zmod2_add_self]
    · have ha : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY A) :=
        fun ⟨h1, h2, _⟩ ↦ hxA ⟨h1, h2⟩
      have hb : ¬ (x₀ < coordX A ∧ coordX A ≤ x₁ ∧ y₀ < coordY B) :=
        fun ⟨h1, h2, _⟩ ↦ hxA ⟨h1, h2⟩
      rw [ite_eq_right ha, ite_eq_right hb, add_zero]
  · rw [segRayParity_symm A B (planePt x₀ y₀), segRayParity_symm A B (planePt x₁ y₀),
      add_comm (halfOpenStripInd x₀ x₁ y₀ A)]
    refine segRayParity_add_segRayParity_eq_of_lt hx hBA fun t ht x hx' heq ↦ ?_
    have heq' : (1 - (1 - t)) • A + (1 - t) • B = planePt x y₀ := by
      have hcomm : (1 - (1 - t)) • A + (1 - t) • B = (1 - t) • B + t • A := by module
      rw [hcomm, heq]
    exact hnot (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx' heq'

/-- Vertical-segment invariance: if the closed segment `[A, B]` is disjoint from the vertical
segment `{x₀} × [min y₀ y₁, max y₀ y₁]`, then `segRayParity A B` takes the same value at
`(x₀, y₀)` and `(x₀, y₁)`. -/
theorem segRayParity_eq_of_disjoint_vertical {x₀ y₀ y₁ : ℝ} {A B : Plane}
    (hdisj : Disjoint {(1 - t) • A + t • B | t ∈ Icc (0 : ℝ) 1}
      {planePt x₀ y | y ∈ Icc (min y₀ y₁) (max y₀ y₁)}) :
    segRayParity A B (planePt x₀ y₀) = segRayParity A B (planePt x₀ y₁) := by
  rw [segRayParity_def A B (planePt x₀ y₀), segRayParity_def A B (planePt x₀ y₁)]
  by_cases hx : (coordX A ≤ x₀ ∧ x₀ < coordX B) ∨ (coordX B ≤ x₀ ∧ x₀ < coordX A)
  · have hx0 : (coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A) := by
      simpa [coordX_planePt] using hx
    have hx1 : (coordX A ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX A) := by
      simpa [coordX_planePt] using hx
    rw [ite_eq_left hx0, ite_eq_left hx1]
    have hden : coordX B - coordX A ≠ 0 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    set t : ℝ := (x₀ - coordX A) / (coordX B - coordX A)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr (by linarith)).le,
          (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)⟩
      · have hneg : coordX B - coordX A < 0 := by linarith
        refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2.le) hneg.le, ?_⟩
        dsimp [t]
        rw [div_le_one_of_neg hneg]
        linarith
    set yStar : ℝ := coordY A + t * (coordY B - coordY A)
    have hpt : (1 - t) • A + t • B = planePt x₀ yStar := by
      apply plane_ext
      · simp only [coordX_add, coordX_smul, coordX_planePt, t]
        field_simp [hden]
        ring
      · simp only [coordY_add, coordY_smul, coordY_planePt, yStar]
        ring
    by_cases hy₀ : y₀ < yStar <;> by_cases hy₁ : y₁ < yStar
    · have hy₀' : coordY (planePt x₀ y₀) <
          coordY A + (coordX (planePt x₀ y₀) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A) := by simpa [coordX_planePt, coordY_planePt, yStar, t] using hy₀
      have hy₁' : coordY (planePt x₀ y₁) <
          coordY A + (coordX (planePt x₀ y₁) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A) := by simpa [coordX_planePt, coordY_planePt, yStar, t] using hy₁
      rw [ite_eq_left hy₀', ite_eq_left hy₁']
    · exfalso
      have hyStar : yStar ∈ Icc (min y₀ y₁) (max y₀ y₁) :=
        ⟨(min_le_left y₀ y₁).trans hy₀.le, (not_lt.mp hy₁).trans (le_max_right y₀ y₁)⟩
      exact Set.disjoint_left.mp hdisj ⟨t, ht, hpt⟩ ⟨yStar, hyStar, rfl⟩
    · exfalso
      have hyStar : yStar ∈ Icc (min y₀ y₁) (max y₀ y₁) :=
        ⟨(min_le_right y₀ y₁).trans hy₁.le, (not_lt.mp hy₀).trans (le_max_left y₀ y₁)⟩
      exact Set.disjoint_left.mp hdisj ⟨t, ht, hpt⟩ ⟨yStar, hyStar, rfl⟩
    · have hy₀' : ¬ (coordY (planePt x₀ y₀) <
          coordY A + (coordX (planePt x₀ y₀) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A)) := by simpa [coordX_planePt, coordY_planePt, yStar, t] using hy₀
      have hy₁' : ¬ (coordY (planePt x₀ y₁) <
          coordY A + (coordX (planePt x₀ y₁) - coordX A) / (coordX B - coordX A) *
            (coordY B - coordY A)) := by simpa [coordX_planePt, coordY_planePt, yStar, t] using hy₁
      rw [ite_eq_right hy₀', ite_eq_right hy₁']
  · have hx0 : ¬ ((coordX A ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₀) ∧ coordX (planePt x₀ y₀) < coordX A)) := by
      simpa [coordX_planePt] using hx
    have hx1 : ¬ ((coordX A ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX B) ∨
        (coordX B ≤ coordX (planePt x₀ y₁) ∧ coordX (planePt x₀ y₁) < coordX A)) := by
      simpa [coordX_planePt] using hx
    rw [ite_eq_right hx0, ite_eq_right hx1]

/-! ### Step 1: Continuity on $S(f)$ and Constancy on $g[I]$ -/

private lemma segment_subset_intervalImage_of_subdiv {f : ℝ → Plane} {a b : ℝ} {k : ℕ}
    {p : Fin (k + 2) → ℝ} (hp : Order.IsStrictIntervalSubdivision p a b)
    (hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v)
    (i : Fin (k + 1)) :
    {(1 - s) • f (p i.castSucc) + s • f (p i.succ) | s ∈ Icc (0 : ℝ) 1} ⊆
      intervalImage f a b := by
  rintro z ⟨s, hs, rfl⟩
  obtain ⟨u, v, hf⟩ := hseg i
  have hle : p i.castSucc ≤ p i.succ := hp.isIntervalSubdivision.apply_castSucc_le_succ i
  let t : ℝ := (1 - s) * p i.castSucc + s * p i.succ
  have ht_cell : t ∈ Icc (p i.castSucc) (p i.succ) :=
    ⟨by nlinarith [hs.1, hs.2, hle], by nlinarith [hs.1, hs.2, hle]⟩
  have ht_ab : t ∈ Icc a b :=
    ⟨(hp.isIntervalSubdivision.mem_Icc i.castSucc).1.trans ht_cell.1,
      ht_cell.2.trans (hp.isIntervalSubdivision.mem_Icc i.succ).2⟩
  refine ⟨t, ht_ab, ?_⟩
  rw [hf t ht_cell, hf _ (left_mem_Icc.mpr hle), hf _ (right_mem_Icc.mpr hle)]
  change u + ((1 - s) * p i.castSucc + s * p i.succ) • v =
    (1 - s) • (u + p i.castSucc • v) + s • (u + p i.succ • v)
  module

/-- Local constancy of `filippovParity f a b` on `filippovDomain f a b`. -/
theorem exists_ball_filippovParity_eq {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {c₀ : Plane} (hc₀ : c₀ ∈ filippovDomain f a b) :
    ∃ r > 0, Metric.ball c₀ r ⊆ filippovDomain f a b ∧
      ∀ c ∈ Metric.ball c₀ r, filippovParity f a b c = filippovParity f a b c₀ := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_filippovDomain hf.continuousOn) c₀ hc₀
  refine ⟨r, hr, hr_sub, fun c hc ↦ ?_⟩
  obtain ⟨_, k, p, hp, hseg_strict⟩ := hf
  have hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v := fun i ↦
    let ⟨u, v, _, h⟩ := hseg_strict i
    ⟨u, v, h⟩
  have hf' : IsPLMap f a b := ⟨hp.lt_of_pos (Nat.succ_pos k), k, p, hp, hseg_strict⟩
  rw [filippovParity_eq_subdiv hf' hp hseg c, filippovParity_eq_subdiv hf' hp hseg c₀]
  set x₀ := coordX c₀
  set y₀ := coordY c₀
  set x₁ := coordX c
  set y₁ := coordY c
  let cm : Plane := planePt x₁ y₀
  have hdist_c : √((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) < r := by
    rw [← dist_plane_eq c c₀]
    exact Metric.mem_ball.mp hc
  have hcm_ball : cm ∈ Metric.ball c₀ r := by
    rw [Metric.mem_ball, dist_plane_eq]
    have hcm_eq : √((coordX cm - coordX c₀) ^ 2 + (coordY cm - coordY c₀) ^ 2) =
        √((x₁ - x₀) ^ 2) := by
      congr 1
      change (x₁ - x₀) ^ 2 + (y₀ - y₀) ^ 2 = (x₁ - x₀) ^ 2
      ring
    rw [hcm_eq]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (y₁ - y₀)))).trans_lt hdist_c
  have hvert_disj : ∀ i : Fin (k + 1),
      Disjoint {(1 - t) • f (p i.castSucc) + t • f (p i.succ) | t ∈ Icc (0 : ℝ) 1}
        {planePt x₁ y | y ∈ Icc (min y₀ y₁) (max y₀ y₁)} := by
    intro i
    rw [disjoint_left]
    rintro z hz ⟨y, hy, rfl⟩
    have hz_img : planePt x₁ y ∈ intervalImage f a b :=
      segment_subset_intervalImage_of_subdiv hp hseg i hz
    have hz_ball : planePt x₁ y ∈ Metric.ball c₀ r := by
      rw [Metric.mem_ball, dist_plane_eq]
      simp only [coordX_planePt, coordY_planePt]
      have hsq : (y - y₀) ^ 2 ≤ (y₁ - y₀) ^ 2 := by
        rcases le_total y₀ y₁ with h01 | h10
        · rw [min_eq_left h01, max_eq_right h01] at hy
          nlinarith [hy.1, hy.2]
        · rw [min_eq_right h10, max_eq_left h10] at hy
          nlinarith [hy.1, hy.2]
      exact (Real.sqrt_le_sqrt (add_le_add_right hsq _)).trans_lt hdist_c
    exact subset_compl_intervalImage_filippovDomain f a b (hr_sub hz_ball) hz_img
  have hvert_eq : subdivRayParity f p cm = subdivRayParity f p c := by
    have hc_eq : c = planePt x₁ y₁ := (planePt_coordX_coordY c).symm
    rw [hc_eq, subdivRayParity_def, subdivRayParity_def]
    refine Finset.sum_congr rfl fun i _ ↦ segRayParity_eq_of_disjoint_vertical (hvert_disj i)
  have hhoriz_eq : subdivRayParity f p cm = subdivRayParity f p c₀ := by
    have hhoriz_aux : ∀ {u₀ u₁ : ℝ}, u₀ < u₁ →
        planePt u₀ y₀ ∈ Metric.ball c₀ r → planePt u₁ y₀ ∈ Metric.ball c₀ r →
        subdivRayParity f p (planePt u₀ y₀) = subdivRayParity f p (planePt u₁ y₀) := by
      intro u₀ u₁ hu hu₀ hu₁
      have hdisj_h : ∀ i : Fin (k + 1),
          Disjoint {(1 - t) • f (p i.castSucc) + t • f (p i.succ) | t ∈ Icc (0 : ℝ) 1}
            {planePt x y₀ | x ∈ Icc u₀ u₁} := by
        intro i
        rw [disjoint_left]
        rintro z hz ⟨x, hx, rfl⟩
        have hz_img : planePt x y₀ ∈ intervalImage f a b :=
          segment_subset_intervalImage_of_subdiv hp hseg i hz
        have hx_ball : planePt x y₀ ∈ Metric.ball c₀ r := by
          have hmem : planePt x y₀ ∈ segment ℝ (planePt u₀ y₀) (planePt u₁ y₀) := by
            let s : ℝ := (x - u₀) / (u₁ - u₀)
            have hden : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr hu.ne'
            refine ⟨1 - s, s, sub_nonneg.mpr ((div_le_one (sub_pos.mpr hu)).mpr
              (sub_le_sub_right hx.2 u₀)), div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hu).le,
              sub_add_cancel 1 s, ?_⟩
            apply plane_ext
            · simp only [coordX_add, coordX_smul, coordX_planePt, s]
              field_simp [hden]
              ring
            · simp only [coordY_add, coordY_smul, coordY_planePt]
              ring
          exact (convex_ball c₀ r).segment_subset hu₀ hu₁ hmem
        exact subset_compl_intervalImage_filippovDomain f a b (hr_sub hx_ball) hz_img
      have hsum : subdivRayParity f p (planePt u₀ y₀) + subdivRayParity f p (planePt u₁ y₀) =
          halfOpenStripInd u₀ u₁ y₀ (f a) + halfOpenStripInd u₀ u₁ y₀ (f b) := by
        rw [subdivRayParity_def, subdivRayParity_def, ← Finset.sum_add_distrib]
        have hcongr : (∑ i : Fin (k + 1),
            (segRayParity (f (p i.castSucc)) (f (p i.succ)) (planePt u₀ y₀) +
              segRayParity (f (p i.castSucc)) (f (p i.succ)) (planePt u₁ y₀))) =
            ∑ i : Fin (k + 1),
              (halfOpenStripInd u₀ u₁ y₀ (f (p i.succ)) -
                halfOpenStripInd u₀ u₁ y₀ (f (p i.castSucc))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [segRayParity_add_segRayParity_eq hu (hdisj_h i)]
          have hsub_add : ∀ α β : ZMod 2, α + β = β - α := by decide
          exact hsub_add _ _
        rw [hcongr, Order.sum_sub_apply_of_endpoints
          (fun x : ℝ ↦ halfOpenStripInd u₀ u₁ y₀ (f x))
          hp.isIntervalSubdivision.apply_zero
          hp.isIntervalSubdivision.apply_last]
        have hsub_add : ∀ α β : ZMod 2, β - α = α + β := by decide
        exact hsub_add _ _
      have hrhs : halfOpenStripInd u₀ u₁ y₀ (f a) + halfOpenStripInd u₀ u₁ y₀ (f b) = 0 := by
        by_cases hclosed : f a = f b
        · rw [hclosed, zmod2_add_self]
        · have hs₀ := (mem_filippovDomain_of_not_isClosed hclosed).mp (hr_sub hu₀)
          have hs₁ := (mem_filippovDomain_of_not_isClosed hclosed).mp (hr_sub hu₁)
          simp only [mem_openVerticalStrip_iff, coordX_planePt] at hs₀ hs₁
          have ha_not : ¬ (u₀ < coordX (f a) ∧ coordX (f a) ≤ u₁ ∧ y₀ < coordY (f a)) := by
            rintro ⟨h1, h2, _⟩
            rcases le_total (coordX (f a)) (coordX (f b)) with hab_x | hba_x
            · rw [min_eq_left hab_x] at hs₀
              linarith [hs₀.1]
            · rw [max_eq_left hba_x] at hs₁
              linarith [hs₁.2]
          have hb_not : ¬ (u₀ < coordX (f b) ∧ coordX (f b) ≤ u₁ ∧ y₀ < coordY (f b)) := by
            rintro ⟨h1, h2, _⟩
            rcases le_total (coordX (f a)) (coordX (f b)) with hab_x | hba_x
            · rw [max_eq_right hab_x] at hs₁
              linarith [hs₁.2]
            · rw [min_eq_right hba_x] at hs₀
              linarith [hs₀.1]
          rw [halfOpenStripInd_def, halfOpenStripInd_def, ite_eq_right ha_not,
            ite_eq_right hb_not, add_zero]
      rw [hrhs] at hsum
      have heq_of_add : ∀ α β : ZMod 2, α + β = 0 → α = β := by decide
      exact heq_of_add _ _ hsum
    have hc₀_eq : c₀ = planePt x₀ y₀ := (planePt_coordX_coordY c₀).symm
    rcases lt_trichotomy x₀ x₁ with h01 | h01 | h10
    · rw [hc₀_eq]
      exact (hhoriz_aux h01 (hc₀_eq ▸ Metric.mem_ball_self hr) hcm_ball).symm
    · have hcm_eq : cm = c₀ := by
        apply plane_ext <;> simp [cm, x₀, y₀, h01]
      rw [hcm_eq]
    · rw [hc₀_eq]
      exact hhoriz_aux h10 hcm_ball (hc₀_eq ▸ Metric.mem_ball_self hr)
  exact hvert_eq.symm.trans hhoriz_eq

/-- Continuity of `filippovParity f a b` on the Filippov domain `filippovDomain f a b`. -/
theorem continuousOn_filippovParity {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    ContinuousOn (filippovParity f a b) (filippovDomain f a b) := by
  intro c₀ hc₀
  obtain ⟨r, hr, -, hconst⟩ := exists_ball_filippovParity_eq hf hc₀
  have hcont : ContinuousAt (filippovParity f a b) c₀ :=
    (continuousAt_const (y := filippovParity f a b c₀)).congr
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds c₀ hr) fun c hc ↦ (hconst c hc).symm)
  exact hcont.continuousWithinAt

/-- Step 1 constancy: if `g` is continuous on `[a, b]` with image disjoint from `f[[a, b]]` and
either `f` is closed or `g[[a, b]] ⊆ openVerticalStrip f a b`, then `filippovParity f a b` is
constant on `g[[a, b]]`. -/
theorem filippovParity_const_of_joinsIn {f g : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    (hg : ContinuousOn g (Icc a b))
    (hdisj : Disjoint (intervalImage f a b) (intervalImage g a b))
    (hsub : f a = f b ∨ intervalImage g a b ⊆ openVerticalStrip f a b) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, filippovParity f a b (g x) = filippovParity f a b (g y) := by
  have hg_dom : intervalImage g a b ⊆ filippovDomain f a b := by
    by_cases hclosed : f a = f b
    · rw [filippovDomain_def, ite_eq_left hclosed]
      exact hdisj.symm.subset_compl_right
    · have hstrip : intervalImage g a b ⊆ openVerticalStrip f a b := hsub.resolve_left hclosed
      rw [filippovDomain_def, ite_eq_right hclosed]
      exact subset_sdiff.mpr ⟨hstrip, hdisj.symm⟩
  intro x hx y hy
  set v := filippovParity f a b (g x)
  let U : Set Plane := {p ∈ filippovDomain f a b | filippovParity f a b p = v}
  let V : Set Plane := {p ∈ filippovDomain f a b | filippovParity f a b p ≠ v}
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro p ⟨hp_dom, hp_eq⟩
    obtain ⟨r, hr, hr_sub, hconst⟩ := exists_ball_filippovParity_eq hf hp_dom
    exact ⟨r, hr, fun q hq ↦ ⟨hr_sub hq, (hconst q hq).trans hp_eq⟩⟩
  have hVo : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro p ⟨hp_dom, hp_ne⟩
    obtain ⟨r, hr, hr_sub, hconst⟩ := exists_ball_filippovParity_eq hf hp_dom
    exact ⟨r, hr, fun q hq ↦ ⟨hr_sub hq, (hconst q hq).symm ▸ hp_ne⟩⟩
  have hcov : intervalImage g a b ⊆ U ∪ V := by
    intro p hp
    by_cases hpv : filippovParity f a b p = v
    · exact Or.inl ⟨hg_dom hp, hpv⟩
    · exact Or.inr ⟨hg_dom hp, hpv⟩
  have hpre : IsPreconnected (intervalImage g a b) := isPreconnected_Icc.image g hg
  have hUx : (intervalImage g a b ∩ U).Nonempty :=
    ⟨g x, ⟨x, hx, rfl⟩, hg_dom ⟨x, hx, rfl⟩, rfl⟩
  by_contra hne
  have hVy : (intervalImage g a b ∩ V).Nonempty :=
    ⟨g y, ⟨y, hy, rfl⟩, hg_dom ⟨y, hy, rfl⟩, fun h ↦ hne h.symm⟩
  obtain ⟨p, -, ⟨_, hp_eq⟩, ⟨_, hp_ne⟩⟩ := hpre U V hUo hVo hcov hUx hVy
  exact hp_ne hp_eq

/-! ### Step 2: Additivity Mod 2 under Concatenation, Below-Crossings, and Ray Disjointness -/

/-- Step 2 additivity mod 2: for any two PL maps `f₁, f₂` on `[a, b]` with `f₁ b = f₂ a` and any
point `c : Plane`, `filippovParity (concat f₁ f₂ a b) a b c = filippovParity f₁ a b c +
filippovParity f₂ a b c`. -/
theorem filippovParity_concat {f₁ f₂ : ℝ → Plane} {a b : ℝ} (hf₁ : IsPLMap f₁ a b)
    (hf₂ : IsPLMap f₂ a b) (hjoin : f₁ b = f₂ a) (c : Plane) :
    filippovParity (_root_.Papers.arxiv_2604_04296.concat f₁ f₂ a b) a b c =
      filippovParity f₁ a b c + filippovParity f₂ a b c := by
  have hconcat_pl : IsPLMap (_root_.Papers.arxiv_2604_04296.concat f₁ f₂ a b) a b :=
    hf₁.concat hf₂ hjoin
  obtain ⟨hab, k₁, p₁, hp₁, hseg₁⟩ := hf₁
  obtain ⟨_, k₂, p₂, hp₂, hseg₂⟩ := hf₂
  have hseg₁' : ∀ i : Fin (k₁ + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p₁ i.castSucc) (p₁ i.succ), f₁ t = u + t • v := fun i ↦
    let ⟨u, v, _, h⟩ := hseg₁ i; ⟨u, v, h⟩
  have hseg₂' : ∀ i : Fin (k₂ + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p₂ i.castSucc) (p₂ i.succ), f₂ t = u + t • v := fun i ↦
    let ⟨u, v, _, h⟩ := hseg₂ i; ⟨u, v, h⟩
  have hf₁' : IsPLMap f₁ a b := ⟨hab, k₁, p₁, hp₁, hseg₁⟩
  have hf₂' : IsPLMap f₂ a b := ⟨hab, k₂, p₂, hp₂, hseg₂⟩
  rw [filippovParity_eq_subdiv hf₁' hp₁ hseg₁' c, filippovParity_eq_subdiv hf₂' hp₂ hseg₂' c]
  let m : ℝ := (a + b) / 2
  let q : Fin (k₁ + k₂ + 3) → ℝ := fun j ↦
    if _ : (j : ℕ) ≤ k₁ + 1 then
      (p₁ ⟨j, by omega⟩ + a) / 2
    else
      (p₂ ⟨j - (k₁ + 1), by omega⟩ + b) / 2
  have hq : Order.IsStrictIntervalSubdivision q a b := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
    · dsimp [q]
      by_cases hi : (i : ℕ) ≤ k₁ + 1 <;> by_cases hj : (j : ℕ) ≤ k₁ + 1
      · rw [dite_eq_left hi, dite_eq_left hj]
        have hij' : (⟨i, by omega⟩ : Fin (k₁ + 2)) < ⟨j, by omega⟩ := Fin.mk_lt_mk.mpr hij
        linarith [add_lt_add_right (hp₁.strictMono hij') a]
      · rw [dite_eq_left hi, dite_eq_right hj]
        have h1 : (p₁ ⟨i, by omega⟩ + a) / 2 ≤ m := by
          dsimp [m]; linarith [(hp₁.isIntervalSubdivision.mem_Icc ⟨i, by omega⟩).2]
        have hm2 : m = (p₂ 0 + b) / 2 := by rw [hp₂.isIntervalSubdivision.apply_zero]
        have hlt2 : (0 : Fin (k₂ + 2)) < ⟨j - (k₁ + 1), by omega⟩ :=
          Fin.mk_lt_mk.mpr (by change 0 < (j : ℕ) - (k₁ + 1); omega)
        have h2 : m < (p₂ ⟨j - (k₁ + 1), by omega⟩ + b) / 2 := by
          rw [hm2]; linarith [add_lt_add_right (hp₂.strictMono hlt2) b]
        exact h1.trans_lt h2
      · omega
      · rw [dite_eq_right hi, dite_eq_right hj]
        have hij' : (⟨i - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) < ⟨j - (k₁ + 1), by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        linarith [add_lt_add_right (hp₂.strictMono hij') b]
    · simp [q, hp₁.isIntervalSubdivision.apply_zero]
    · have hlast : (⟨(Fin.last (k₁ + k₂ + 2) : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) =
          Fin.last (k₂ + 1) := by
        ext; simp only [Fin.val_last]; omega
      simp only [q]
      rw [dite_eq_right (by simp only [Fin.val_last]; omega), hlast,
        hp₂.isIntervalSubdivision.apply_last]
      ring
  have hseg_q : ∀ i : Fin (k₁ + k₂ + 2), ∃ u v : Plane,
      ∀ t ∈ Icc (q i.castSucc) (q i.succ),
        _root_.Papers.arxiv_2604_04296.concat f₁ f₂ a b t = u + t • v := by
    intro i
    by_cases hi : (i : ℕ) ≤ k₁
    · let i₁ : Fin (k₁ + 1) := ⟨i, by omega⟩
      obtain ⟨u, v, _, hft⟩ := hseg₁ i₁
      refine ⟨u - a • v, (2 : ℝ) • v, fun t ht ↦ ?_⟩
      have hq_cs : q i.castSucc = (p₁ i₁.castSucc + a) / 2 := by
        have hic : (i.castSucc : ℕ) ≤ k₁ + 1 := by simp; omega
        simp only [q, dite_eq_left hic]; rfl
      have hq_sc : q i.succ = (p₁ i₁.succ + a) / 2 := by
        have his : (i.succ : ℕ) ≤ k₁ + 1 := by simp; omega
        simp only [q, dite_eq_left his]; rfl
      have htm : t ≤ m := by
        have hle : q i.succ ≤ m := by
          rw [hq_sc]; dsimp [m]; linarith [(hp₁.isIntervalSubdivision.mem_Icc i₁.succ).2]
        exact ht.2.trans hle
      have ht1 : p₁ i₁.castSucc ≤ 2 * t - a := by linarith [ht.1, hq_cs]
      have ht2 : 2 * t - a ≤ p₁ i₁.succ := by linarith [ht.2, hq_sc]
      rw [concat_apply_le f₁ f₂ htm, hft (2 * t - a) ⟨ht1, ht2⟩]
      change u + (2 * t - a) • v = (u - a • v) + t • ((2 : ℝ) • v)
      module
    · let i₂ : Fin (k₂ + 1) := ⟨i - (k₁ + 1), by omega⟩
      obtain ⟨u, v, _, hft⟩ := hseg₂ i₂
      refine ⟨u - b • v, (2 : ℝ) • v, fun t ht ↦ ?_⟩
      have hq_cs : q i.castSucc = (p₂ i₂.castSucc + b) / 2 := by
        by_cases hic : (i.castSucc : ℕ) ≤ k₁ + 1
        · have heq : (i : ℕ) = k₁ + 1 := by simp at hic; omega
          have hi2z : i₂.castSucc = 0 := by ext; simp [i₂, heq]
          simp only [q]
          rw [dite_eq_left hic, hi2z, hp₂.isIntervalSubdivision.apply_zero]
          have hidx : (⟨(i.castSucc : ℕ), by omega⟩ : Fin (k₁ + 2)) = Fin.last (k₁ + 1) := by
            ext; simp [heq]
          rw [hidx, hp₁.isIntervalSubdivision.apply_last]
          ring
        · simp only [q]
          rw [dite_eq_right hic]
          have hidx : (⟨(i.castSucc : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = i₂.castSucc := by
            ext; rfl
          rw [hidx]
      have hq_sc : q i.succ = (p₂ i₂.succ + b) / 2 := by
        have his : ¬ ((i.succ : ℕ) ≤ k₁ + 1) := by simp; omega
        simp only [q]
        rw [dite_eq_right his]
        have hidx : (⟨(i.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = i₂.succ := by
          ext; simp [i₂]; omega
        rw [hidx]
      have hmt : m ≤ t := by
        have hle : m ≤ q i.castSucc := by
          rw [hq_cs]; dsimp [m]; linarith [(hp₂.isIntervalSubdivision.mem_Icc i₂.castSucc).1]
        exact hle.trans ht.1
      have ht1 : p₂ i₂.castSucc ≤ 2 * t - b := by linarith [ht.1, hq_cs]
      have ht2 : 2 * t - b ≤ p₂ i₂.succ := by linarith [ht.2, hq_sc]
      rw [concat_apply_ge f₁ f₂ hjoin hmt, hft (2 * t - b) ⟨ht1, ht2⟩]
      change u + (2 * t - b) • v = (u - b • v) + t • ((2 : ℝ) • v)
      module
  rw [filippovParity_eq_subdiv hconcat_pl hq hseg_q c, subdivRayParity_def,
    subdivRayParity_def, subdivRayParity_def]
  have hval₁ : ∀ j : Fin (k₁ + 2),
      _root_.Papers.arxiv_2604_04296.concat f₁ f₂ a b (q ⟨j, by omega⟩) = f₁ (p₁ j) := by
    intro j
    have hjle : (j : ℕ) ≤ k₁ + 1 := by omega
    have hq_eq : q ⟨j, by omega⟩ = (p₁ j + a) / 2 := by
      simp only [q, dite_eq_left hjle]
    have hle_m : q ⟨j, by omega⟩ ≤ (a + b) / 2 := by
      rw [hq_eq]; linarith [(hp₁.isIntervalSubdivision.mem_Icc j).2]
    rw [concat_apply_le f₁ f₂ hle_m, hq_eq]
    congr 1
    ring
  have hval₂ : ∀ j : Fin (k₂ + 2),
      _root_.Papers.arxiv_2604_04296.concat f₁ f₂ a b (q ⟨k₁ + 1 + j, by omega⟩) =
        f₂ (p₂ j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hj_zero : j = 0 := Fin.ext hj0
      subst hj_zero
      have hle : k₁ + 1 + (0 : Fin (k₂ + 2)).val ≤ k₁ + 1 := by simp
      have hq_eq : q ⟨k₁ + 1 + (0 : Fin (k₂ + 2)).val, by omega⟩ = (a + b) / 2 := by
        simp only [q, dite_eq_left hle]
        have hidx : (⟨k₁ + 1 + (0 : Fin (k₂ + 2)).val, by omega⟩ : Fin (k₁ + 2)) =
            Fin.last (k₁ + 1) := by
          ext; simp
        rw [hidx, hp₁.isIntervalSubdivision.apply_last]
        ring
      rw [hq_eq, concat_apply_le f₁ f₂ le_rfl]
      have hb : 2 * ((a + b) / 2) - a = b := by ring
      rw [hb, hjoin, hp₂.isIntervalSubdivision.apply_zero]
    · have hnot : ¬ (k₁ + 1 + (j : ℕ) ≤ k₁ + 1) := by omega
      have hq_eq : q ⟨k₁ + 1 + j, by omega⟩ = (p₂ j + b) / 2 := by
        simp only [q, dite_eq_right hnot]
        have hidx : (⟨k₁ + 1 + (j : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = j := by
          ext; simp
        rw [hidx]
      have hm_le : (a + b) / 2 ≤ q ⟨k₁ + 1 + j, by omega⟩ := by
        rw [hq_eq]; linarith [(hp₂.isIntervalSubdivision.mem_Icc j).1]
      rw [concat_apply_ge f₁ f₂ hjoin hm_le, hq_eq]
      congr 1
      ring
  let e : Fin ((k₁ + 1) + (k₂ + 1)) ≃ Fin (k₁ + k₂ + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcs : (e (Fin.castAdd (k₂ + 1) i)).castSucc = ⟨i.castSucc, by omega⟩ := by
      ext; simp [e]
    have hsc : (e (Fin.castAdd (k₂ + 1) i)).succ = ⟨i.succ, by omega⟩ := by
      ext; simp [e]
    rw [hcs, hsc, hval₁ i.castSucc, hval₁ i.succ]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcs : (e (Fin.natAdd (k₁ + 1) i)).castSucc = ⟨k₁ + 1 + i.castSucc, by omega⟩ := by
      ext; simp [e]
    have hsc : (e (Fin.natAdd (k₁ + 1) i)).succ = ⟨k₁ + 1 + i.succ, by omega⟩ := by
      ext; simp [e]; omega
    rw [hcs, hsc, hval₂ i.castSucc, hval₂ i.succ]

/-- Step 2 below-crossings lemma: if `f` is a non-closed PL map on `[a, b]` and
`c ∈ filippovDomain f a b` lies strictly below every intersection of `f[[a, b]]` with the
vertical line `x = coordX c`, then `filippovParity f a b c = 1`. -/
theorem filippovParity_eq_one_of_below {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    (hopen : f a ≠ f b) {c : Plane} (hc : c ∈ filippovDomain f a b)
    (hbelow : ∀ z ∈ intervalImage f a b, coordX z = coordX c → coordY c < coordY z) :
    filippovParity f a b c = 1 := by
  have hstrip : c ∈ openVerticalStrip f a b :=
    filippovDomain_subset_openVerticalStrip hopen hc
  obtain ⟨hab, k, p, hp, hseg_strict⟩ := hf
  have hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v := fun i ↦
    let ⟨u, v, _, h⟩ := hseg_strict i; ⟨u, v, h⟩
  have hf' : IsPLMap f a b := ⟨hab, k, p, hp, hseg_strict⟩
  rw [filippovParity_eq_subdiv hf' hp hseg c, subdivRayParity_def]
  let leftInd : ℝ → ZMod 2 := fun x ↦ if x ≤ coordX c then 1 else 0
  have hterm : ∀ i : Fin (k + 1),
      segRayParity (f (p i.castSucc)) (f (p i.succ)) c =
        leftInd (coordX (f (p i.succ))) - leftInd (coordX (f (p i.castSucc))) := by
    intro i
    set A := f (p i.castSucc)
    set B := f (p i.succ)
    rw [segRayParity_def]
    by_cases hx : (coordX A ≤ coordX c ∧ coordX c < coordX B) ∨
        (coordX B ≤ coordX c ∧ coordX c < coordX A)
    · have hden : coordX B - coordX A ≠ 0 := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      set s : ℝ := (coordX c - coordX A) / (coordX B - coordX A)
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr (by linarith)).le,
            (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)⟩
        · have hneg : coordX B - coordX A < 0 := by linarith
          refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2.le) hneg.le, ?_⟩
          dsimp [s]
          rw [div_le_one_of_neg hneg]
          linarith
      set z : Plane := (1 - s) • A + s • B
      have hz_img : z ∈ intervalImage f a b :=
        segment_subset_intervalImage_of_subdiv hp hseg i ⟨s, hs, rfl⟩
      have hzx : coordX z = coordX c := by
        simp only [z, coordX_add, coordX_smul, s]
        field_simp [hden]
        ring
      have hzy : coordY z =
          coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) := by
        simp only [z, coordY_add, coordY_smul, s]
        ring
      have hy_lt : coordY c <
          coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) :=
        hzy ▸ hbelow z hz_img hzx
      rw [ite_eq_left hx, ite_eq_left hy_lt]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : ¬ (coordX B ≤ coordX c) := not_le.mpr h2
        simp [leftInd, h1, h2']
      · have h2' : ¬ (coordX A ≤ coordX c) := not_le.mpr h2
        simp [leftInd, h1, h2']
    · rw [ite_eq_right hx]
      have hsame : coordX A ≤ coordX c ↔ coordX B ≤ coordX c := by
        constructor <;> intro hle
        · by_contra hgt
          exact hx (Or.inl ⟨hle, not_le.mp hgt⟩)
        · by_contra hgt
          exact hx (Or.inr ⟨hle, not_le.mp hgt⟩)
      simp [leftInd, hsame]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    Order.sum_sub_apply_of_endpoints (fun x : ℝ ↦ leftInd (coordX (f x)))
      hp.isIntervalSubdivision.apply_zero
      hp.isIntervalSubdivision.apply_last]
  rw [mem_openVerticalStrip_iff] at hstrip
  rcases le_total (coordX (f a)) (coordX (f b)) with hab_x | hba_x
  · rw [min_eq_left hab_x, max_eq_right hab_x] at hstrip
    have ha_le : coordX (f a) ≤ coordX c := hstrip.1.le
    have hb_not : ¬ (coordX (f b) ≤ coordX c) := not_le.mpr hstrip.2
    simp [leftInd, ha_le, hb_not]
  · rw [min_eq_right hba_x, max_eq_left hba_x] at hstrip
    have hb_le : coordX (f b) ≤ coordX c := hstrip.1.le
    have ha_not : ¬ (coordX (f a) ≤ coordX c) := not_le.mpr hstrip.2
    simp [leftInd, hb_le, ha_not]

/-- Upper-ray disjointness vanishing lemma: if the closed upper vertical ray from `c` is
disjoint from `f[[a, b]]`, then `filippovParity f a b c = 0`. -/
theorem filippovParity_eq_zero_of_disjoint_upperRay {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {c : Plane} (hdisj : Disjoint (filippovUpperRay c) (intervalImage f a b)) :
    filippovParity f a b c = 0 := by
  obtain ⟨hab, k, p, hp, hseg_strict⟩ := hf
  have hseg : ∀ i : Fin (k + 1), ∃ u v : Plane,
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v := fun i ↦
    let ⟨u, v, _, h⟩ := hseg_strict i; ⟨u, v, h⟩
  have hf' : IsPLMap f a b := ⟨hab, k, p, hp, hseg_strict⟩
  rw [filippovParity_eq_subdiv hf' hp hseg c, subdivRayParity_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set A := f (p i.castSucc)
  set B := f (p i.succ)
  rw [segRayParity_def]
  split_ifs with hx hy
  · exfalso
    have hden : coordX B - coordX A ≠ 0 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    set s : ℝ := (coordX c - coordX A) / (coordX B - coordX A)
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr (by linarith)).le,
          (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)⟩
      · have hneg : coordX B - coordX A < 0 := by linarith
        refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2.le) hneg.le, ?_⟩
        dsimp [s]
        rw [div_le_one_of_neg hneg]
        linarith
    set z : Plane := (1 - s) • A + s • B
    have hz_img : z ∈ intervalImage f a b :=
      segment_subset_intervalImage_of_subdiv hp hseg i ⟨s, hs, rfl⟩
    have hzx : coordX z = coordX c := by
      simp only [z, coordX_add, coordX_smul, s]
      field_simp [hden]
      ring
    have hzy : coordY z =
        coordY A + (coordX c - coordX A) / (coordX B - coordX A) * (coordY B - coordY A) := by
      simp only [z, coordY_add, coordY_smul, s]
      ring
    have hz_ray : z ∈ filippovUpperRay c := ⟨hzx, (hzy ▸ hy).le⟩
    exact Set.disjoint_left.mp hdisj hz_ray hz_img
  · rfl
  · rfl

end Papers.arxiv_2604_04296
