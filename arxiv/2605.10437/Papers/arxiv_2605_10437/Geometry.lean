module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for
   Verifying Physical Collisions of CNC Programs", arXiv:2605.10437v1,
   https://arxiv.org/abs/2605.10437. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Discrete CNC Workspace Geometry, Bresenham 3D, Discretization, and Minkowski Sums

This module formalizes the discrete 3D spatial geometry of Sections 3 and 4 of
Yeonseok Lee, *"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `Voxel`: discrete 3D integer coordinate grid `ℤ × ℤ × ℤ`.
- `chebyshevNorm`, `safetyBox`: `L∞` Chebyshev norm and discrete safety-margin box `B_ε`
  (Section 3.1, Eq. (1)).
- `pathBox`: worst-case Cartesian bounding box `path_box(cStart, cTarget)` for `G00` rapid travel
  (Section 3.5, Eq. (4)).
- `bresenham3DList`, `pathLin`: integer 3D Bresenham trajectory `path_lin(cStart, cTarget)` for
  `G01` linear interpolation (Sections 3.3–3.4, Eq. (2)–(3)).
- `gridScale1D`, `gridScale`, `gridScaleFinset`: multiplier discretization `S_grid` (Section 4.2).
- `minkowskiSum`, `sweptVolume`, `expandedTool`: discrete Minkowski sum `A ⊕ B` via Mathlib's
  pointwise `Finset` addition and toolpath swept volumes (Section 4.3, Eq. (6)–(7)).

## Main results

- `mem_safetyBox_iff`, `card_safetyBox`: characterization and cardinality `(2ε + 1)³` of `B_ε`.
- `mem_pathBox_iff`, `start_mem_pathBox`, `target_mem_pathBox`, `pathBox_symm`: properties of
  `path_box`.
- `start_mem_pathLin`, `target_mem_pathLin`, `pathLin_subset_pathBox`, `card_pathLin`,
  `bresenham3DList_step_chebyshev`, `pathLin_xAxis`: endpoint, bounding-box containment, exact
  cardinality, 26-connectivity, and 1D axis-aligned exactness of 3D Bresenham trajectories.
- `start_footprint_subset_pathLin_swept`, `target_footprint_subset_pathLin_swept`,
  `start_footprint_subset_pathBox_swept`, `target_footprint_subset_pathBox_swept`,
  `pathLin_swept_subset_pathBox_swept`: Parser geometric invariants for Minkowski swept volumes.
-/

public section

namespace Papers.arxiv_2605_10437

open scoped Pointwise

/-- Discrete 3D voxel coordinate in `ℤ³` (`main.tex:122, 238`). -/
abbrev Voxel : Type := ℤ × ℤ × ℤ

/-- Discrete `L∞` (Chebyshev) norm on `ℤ³`: `‖(x, y, z)‖∞ = max(|x|, |y|, |z|)`
(`main.tex:238`). -/
def chebyshevNorm (c : Voxel) : ℕ :=
  max c.1.natAbs (max c.2.1.natAbs c.2.2.natAbs)

@[simp]
theorem chebyshevNorm_zero : chebyshevNorm (0 : Voxel) = 0 := by
  simp [chebyshevNorm]

theorem chebyshevNorm_le_iff (c : Voxel) (ε : ℕ) :
    chebyshevNorm c ≤ ε ↔
      (-(ε : ℤ) ≤ c.1 ∧ c.1 ≤ ε) ∧
      (-(ε : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ ε) ∧
      (-(ε : ℤ) ≤ c.2.2 ∧ c.2.2 ≤ ε) := by
  simp only [chebyshevNorm, max_le_iff]
  omega

/-- Discrete axis-aligned bounding box `B_ε = { c ∈ ℤ³ | ‖c‖∞ ≤ ε }`
(Section 3.1, Eq. (1), `main.tex:238`). -/
def safetyBox (ε : ℕ) : Finset Voxel :=
  Finset.Icc (-(ε : ℤ)) ε ×ˢ (Finset.Icc (-(ε : ℤ)) ε ×ˢ Finset.Icc (-(ε : ℤ)) ε)

/-- Membership in `B_ε` matches Eq. (1) (`main.tex:238`): `c ∈ B_ε ↔ ‖c‖∞ ≤ ε`. -/
theorem mem_safetyBox_iff (ε : ℕ) (c : Voxel) :
    c ∈ safetyBox ε ↔ chebyshevNorm c ≤ ε := by
  simp only [safetyBox, Finset.mem_product, Finset.mem_Icc, chebyshevNorm_le_iff]

@[simp]
theorem zero_mem_safetyBox (ε : ℕ) : (0 : Voxel) ∈ safetyBox ε := by
  rw [mem_safetyBox_iff, chebyshevNorm_zero]
  exact Nat.zero_le ε

/-- Cardinality of the discrete Chebyshev ball `B_ε` is `(2ε + 1)³`. -/
theorem card_safetyBox (ε : ℕ) : (safetyBox ε).card = (2 * ε + 1) ^ 3 := by
  have hIcc : (Finset.Icc (-(ε : ℤ)) (ε : ℤ)).card = 2 * ε + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [safetyBox, Finset.card_product, hIcc]
  ring

/-- Pointwise minimum `min(a, b)` on `ℤ³` (Section 3.5, `main.tex:270-271`). -/
abbrev voxelMin (a b : Voxel) : Voxel := a ⊓ b

/-- Pointwise maximum `max(a, b)` on `ℤ³` (Section 3.5, `main.tex:272-273`). -/
abbrev voxelMax (a b : Voxel) : Voxel := a ⊔ b

theorem voxel_le_iff (a b : Voxel) :
    a ≤ b ↔ a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 := by
  simp [Prod.le_def]

/-- Worst-case Cartesian bounding box `path_box(cStart, cTarget)` for rapid multi-axis travel
`G00` (Section 3.5, Eq. (4), `main.tex:278`). -/
def pathBox (cStart cTarget : Voxel) : Finset Voxel :=
  let lo := voxelMin cStart cTarget
  let hi := voxelMax cStart cTarget
  Finset.Icc lo.1 hi.1 ×ˢ (Finset.Icc lo.2.1 hi.2.1 ×ˢ Finset.Icc lo.2.2 hi.2.2)

/-- Membership in `pathBox` matches Eq. (4) (`main.tex:278`):
`c ∈ path_box(a, b) ↔ min(a, b) ≤ c ∧ c ≤ max(a, b)`. -/
theorem mem_pathBox_iff (cStart cTarget c : Voxel) :
    c ∈ pathBox cStart cTarget ↔
      voxelMin cStart cTarget ≤ c ∧ c ≤ voxelMax cStart cTarget := by
  simp only [pathBox, Finset.mem_product, Finset.mem_Icc, voxel_le_iff]
  tauto

theorem mem_pathBox_coord_iff (cStart cTarget c : Voxel) :
    c ∈ pathBox cStart cTarget ↔
      min cStart.1 cTarget.1 ≤ c.1 ∧ c.1 ≤ max cStart.1 cTarget.1 ∧
      min cStart.2.1 cTarget.2.1 ≤ c.2.1 ∧ c.2.1 ≤ max cStart.2.1 cTarget.2.1 ∧
      min cStart.2.2 cTarget.2.2 ≤ c.2.2 ∧ c.2.2 ≤ max cStart.2.2 cTarget.2.2 := by
  rw [mem_pathBox_iff, voxel_le_iff, voxel_le_iff]
  simp only [voxelMin, voxelMax, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup]
  tauto

@[simp]
theorem start_mem_pathBox (cStart cTarget : Voxel) :
    cStart ∈ pathBox cStart cTarget := by
  rw [mem_pathBox_iff]
  exact ⟨inf_le_left, le_sup_left⟩

@[simp]
theorem target_mem_pathBox (cStart cTarget : Voxel) :
    cTarget ∈ pathBox cStart cTarget := by
  rw [mem_pathBox_iff]
  exact ⟨inf_le_right, le_sup_right⟩

theorem pathBox_symm (a b : Voxel) : pathBox a b = pathBox b a := by
  ext c
  simp only [mem_pathBox_iff, voxelMin, voxelMax, inf_comm, sup_comm]

@[simp]
theorem pathBox_self (a : Voxel) : pathBox a a = {a} := by
  ext c
  simp only [mem_pathBox_iff, voxelMin, voxelMax, inf_idem, sup_idem, Finset.mem_singleton]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩⟩

/-- Along the X-axis with `x₁ ≤ x₂`, `pathBox` is the 1D integer interval `[x₁, x₂] × {y} × {z}`. -/
theorem pathBox_xAxis {x₁ x₂ y z : ℤ} (h : x₁ ≤ x₂) :
    pathBox (x₁, y, z) (x₂, y, z) = (Finset.Icc x₁ x₂).image (fun x ↦ (x, y, z)) := by
  ext ⟨cx, cy, cz⟩
  simp only [mem_pathBox_iff, voxel_le_iff, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · intro ⟨⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩⟩
    refine ⟨cx, ⟨?_, ?_⟩, rfl, ?_, ?_⟩ <;> simp_all <;> omega
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [min_eq_left h, max_eq_right h, hx₁, hx₂]

/-! ### Integer 3D Bresenham Trajectory (`path_lin`, Sections 3.3–3.4, Eq. (2)–(3)) -/

/-- Single integer-arithmetic Bresenham minor-axis step (`main.tex:256-259`). -/
def bresenhamStep (n dm : ℕ) (v : ℕ) (e : ℤ) : ℕ × ℤ :=
  if 0 ≤ e then (v + 1, e + 2 * (dm : ℤ) - 2 * (n : ℤ))
  else (v, e + 2 * (dm : ℤ))

/-- Recursive integer Bresenham trace along a driving axis of `n` steps with minor deltas `dm₁, dm₂`
(`dm₁, dm₂ ≤ n`). Returns the `(rem + 1)` triples `(u, v₁, v₂)` from `(k, v₁, v₂)` through
`(k + rem, dm₁, dm₂)`. -/
def bresenhamAux (n dm₁ dm₂ : ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ → List (ℕ × ℕ × ℕ)
  | 0, k, v₁, _, v₂, _ => [(k, v₁, v₂)]
  | rem + 1, k, v₁, e₁, v₂, e₂ =>
      let p₁ := bresenhamStep n dm₁ v₁ e₁
      let p₂ := bresenhamStep n dm₂ v₂ e₂
      (k, v₁, v₂) :: bresenhamAux n dm₁ dm₂ rem (k + 1) p₁.1 p₁.2 p₂.1 p₂.2

/-- Driving-axis 3D Bresenham offsets `(u, v₁, v₂)` from `(0, 0, 0)` to `(n, dm₁, dm₂)`. -/
def bresenhamDrive (n dm₁ dm₂ : ℕ) : List (ℕ × ℕ × ℕ) :=
  bresenhamAux n dm₁ dm₂ n 0 0 (2 * (dm₁ : ℤ) - (n : ℤ)) 0 (2 * (dm₂ : ℤ) - (n : ℤ))

private def BresenhamInv (n dm k v : ℕ) (e : ℤ) : Prop :=
  e = 2 * (dm : ℤ) * ((k : ℤ) + 1) - 2 * (n : ℤ) * (v : ℤ) - (n : ℤ) ∧
  -(n : ℤ) ≤ 2 * (dm : ℤ) * (k : ℤ) - 2 * (n : ℤ) * (v : ℤ) ∧
  2 * (dm : ℤ) * (k : ℤ) - 2 * (n : ℤ) * (v : ℤ) < (n : ℤ)

private lemma bresenhamStep_inv {n dm k v : ℕ} {e : ℤ}
    (hdm : dm ≤ n) (hinv : BresenhamInv n dm k v e) :
    let p := bresenhamStep n dm v e
    BresenhamInv n dm (k + 1) p.1 p.2 ∧ (p.1 = v ∨ p.1 = v + 1) := by
  rcases hinv with ⟨he, hlo, hhi⟩
  unfold bresenhamStep
  split_ifs with h0
  · refine ⟨⟨?_, ?_, ?_⟩, Or.inr rfl⟩ <;> dsimp only <;> push_cast <;> linarith
  · refine ⟨⟨?_, ?_, ?_⟩, Or.inl rfl⟩ <;> dsimp only <;> push_cast <;> linarith

private lemma bresenhamInv_zero {n dm : ℕ} (hn : 0 < n) :
    BresenhamInv n dm 0 0 (2 * (dm : ℤ) - (n : ℤ)) := by
  refine ⟨by ring, by omega, by omega⟩

private lemma bresenhamInv_end {n dm v : ℕ} {e : ℤ}
    (hn : 0 < n) (hinv : BresenhamInv n dm n v e) : v = dm := by
  rcases hinv with ⟨_, hlo, hhi⟩
  have hn' : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have h1 : -1 ≤ 2 * (dm : ℤ) - 2 * (v : ℤ) := by nlinarith
  have h2 : 2 * (dm : ℤ) - 2 * (v : ℤ) < 1 := by nlinarith
  omega

private lemma bresenhamInv_le {n dm k v : ℕ} {e : ℤ}
    (hn : 0 < n) (hk : k ≤ n) (hinv : BresenhamInv n dm k v e) : v ≤ dm := by
  rcases hinv with ⟨_, hlo, _⟩
  have hn' : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have hdm_k : (dm : ℤ) * (k : ℤ) ≤ (dm : ℤ) * (n : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hk) (Int.natCast_nonneg dm)
  have hlt : 2 * (n : ℤ) * (v : ℤ) ≤ 2 * (dm : ℤ) * (n : ℤ) + (n : ℤ) := by linarith
  have hdiv : 2 * (v : ℤ) ≤ 2 * (dm : ℤ) + 1 := by nlinarith
  omega

private lemma bresenhamAux_length (n dm₁ dm₂ rem k v₁ v₂ : ℕ) (e₁ e₂ : ℤ) :
    (bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂).length = rem + 1 := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero => rfl
  | succ rem ih => simp [bresenhamAux, ih]

private lemma bresenhamAux_ne_nil (n dm₁ dm₂ rem k v₁ v₂ : ℕ) (e₁ e₂ : ℤ) :
    bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂ ≠ [] := by
  cases rem <;> simp [bresenhamAux]

private lemma bresenhamAux_head (n dm₁ dm₂ rem k v₁ v₂ : ℕ) (e₁ e₂ : ℤ) :
    (bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂).head? = some (k, v₁, v₂) := by
  cases rem <;> rfl

private lemma bresenhamAux_getLast {n dm₁ dm₂ rem k v₁ v₂ : ℕ} {e₁ e₂ : ℤ}
    (hn : 0 < n) (hdm₁ : dm₁ ≤ n) (hdm₂ : dm₂ ≤ n) (hsum : k + rem = n)
    (hinv₁ : BresenhamInv n dm₁ k v₁ e₁) (hinv₂ : BresenhamInv n dm₂ k v₂ e₂) :
    (bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂).getLast? = some (n, dm₁, dm₂) := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero =>
      have hk : k = n := by omega
      subst hk
      have hv₁ : v₁ = dm₁ := bresenhamInv_end hn hinv₁
      have hv₂ : v₂ = dm₂ := bresenhamInv_end hn hinv₂
      simp [bresenhamAux, hv₁, hv₂]
  | succ rem ih =>
      have hs₁ := bresenhamStep_inv hdm₁ hinv₁
      have hs₂ := bresenhamStep_inv hdm₂ hinv₂
      rw [bresenhamAux, List.getLast?_cons_of_ne_nil (bresenhamAux_ne_nil _ _ _ _ _ _ _ _ _)]
      exact ih (by omega) hs₁.1 hs₂.1

private lemma bresenhamAux_mem_bounds {n dm₁ dm₂ rem k v₁ v₂ : ℕ} {e₁ e₂ : ℤ}
    (hn : 0 < n) (hdm₁ : dm₁ ≤ n) (hdm₂ : dm₂ ≤ n) (hsum : k + rem ≤ n)
    (hinv₁ : BresenhamInv n dm₁ k v₁ e₁) (hinv₂ : BresenhamInv n dm₂ k v₂ e₂) :
    ∀ t ∈ bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂,
      k ≤ t.1 ∧ t.1 ≤ k + rem ∧ t.2.1 ≤ dm₁ ∧ t.2.2 ≤ dm₂ := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero =>
      intro t ht
      simp only [bresenhamAux, List.mem_singleton] at ht
      subst ht
      exact ⟨le_rfl, by omega, bresenhamInv_le hn (by omega) hinv₁,
        bresenhamInv_le hn (by omega) hinv₂⟩
  | succ rem ih =>
      intro t ht
      simp only [bresenhamAux, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨le_rfl, by omega, bresenhamInv_le hn (by omega) hinv₁,
          bresenhamInv_le hn (by omega) hinv₂⟩
      · have hs₁ := bresenhamStep_inv hdm₁ hinv₁
        have hs₂ := bresenhamStep_inv hdm₂ hinv₂
        have hrec := ih (by omega) hs₁.1 hs₂.1 t ht
        omega

private lemma bresenhamAux_first_strict {n dm₁ dm₂ rem k v₁ v₂ : ℕ} {e₁ e₂ : ℤ} :
    ∀ t ∈ bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂, k ≤ t.1 := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero =>
      intro t ht
      simp only [bresenhamAux, List.mem_singleton] at ht
      subst ht
      exact le_rfl
  | succ rem ih =>
      intro t ht
      simp only [bresenhamAux, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact le_rfl
      · have := ih t ht
        omega

private lemma bresenhamAux_nodup (n dm₁ dm₂ rem k v₁ v₂ : ℕ) (e₁ e₂ : ℤ) :
    (bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂).Nodup := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero => simp [bresenhamAux]
  | succ rem ih =>
      rw [bresenhamAux, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih ..⟩
      have hge := bresenhamAux_first_strict _ hmem
      omega

private lemma bresenhamAux_chain {n dm₁ dm₂ rem k v₁ v₂ : ℕ} {e₁ e₂ : ℤ}
    (hdm₁ : dm₁ ≤ n) (hdm₂ : dm₂ ≤ n)
    (hinv₁ : BresenhamInv n dm₁ k v₁ e₁) (hinv₂ : BresenhamInv n dm₂ k v₂ e₂) :
    (bresenhamAux n dm₁ dm₂ rem k v₁ e₁ v₂ e₂).IsChain
      (fun a b ↦ b.1 = a.1 + 1 ∧ (b.2.1 = a.2.1 ∨ b.2.1 = a.2.1 + 1) ∧
        (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1)) := by
  induction rem generalizing k v₁ e₁ v₂ e₂ with
  | zero => simp [bresenhamAux]
  | succ rem ih =>
      have hs₁ := bresenhamStep_inv hdm₁ hinv₁
      have hs₂ := bresenhamStep_inv hdm₂ hinv₂
      have hrec := ih hs₁.1 hs₂.1
      cases rem with
      | zero =>
          simp [bresenhamAux, hs₁.2, hs₂.2]
      | succ rem' =>
          simp only [bresenhamAux] at hrec ⊢
          rw [List.isChain_cons_cons]
          exact ⟨⟨rfl, hs₁.2, hs₂.2⟩, hrec⟩

private lemma bresenhamAux_zero_minors {n rem k : ℕ} {e₁ e₂ : ℤ}
    (he₁ : e₁ < 0) (he₂ : e₂ < 0) :
    bresenhamAux n 0 0 rem k 0 e₁ 0 e₂ =
      (List.range (rem + 1)).map (fun i ↦ (k + i, 0, 0)) := by
  induction rem generalizing k with
  | zero => simp [bresenhamAux]
  | succ rem ih =>
      have hs₁ : bresenhamStep n 0 0 e₁ = (0, e₁) := by
        simp [bresenhamStep, not_le.mpr he₁]
      have hs₂ : bresenhamStep n 0 0 e₂ = (0, e₂) := by
        simp [bresenhamStep, not_le.mpr he₂]
      rw [bresenhamAux, hs₁, hs₂, ih]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega

/-- Signed step direction along one coordinate axis (`1`, `-1`, or `0`). -/
private def axisSign (d : ℤ) : ℤ :=
  if 0 < d then 1 else if d < 0 then -1 else 0

private lemma axisSign_mul_natAbs (d : ℤ) : axisSign d * (d.natAbs : ℤ) = d := by
  unfold axisSign
  split_ifs <;> omega

private lemma axisSign_abs_le_one (d : ℤ) : (axisSign d).natAbs ≤ 1 := by
  unfold axisSign
  split_ifs <;> decide

private lemma axisSign_eq_one_of_pos {d : ℤ} (h : 0 < d) : axisSign d = 1 := by
  simp [axisSign, h]

private lemma axisSign_bound (a b : ℤ) (k : ℕ) (hk : k ≤ (b - a).natAbs) :
    min a b ≤ a + axisSign (b - a) * k ∧ a + axisSign (b - a) * k ≤ max a b := by
  unfold axisSign
  split_ifs <;> omega

private lemma axisSign_inj (a d : ℤ) {u v : ℕ} (hd : 0 < d.natAbs)
    (h : a + axisSign d * u = a + axisSign d * v) : u = v := by
  unfold axisSign at h
  split_ifs at h <;> omega

/-- Integer 3D Bresenham trajectory list from `cStart` to `cTarget`
(Sections 3.3–3.4, Eq. (2)–(3), `main.tex:248-259`). -/
def bresenham3DList (cStart cTarget : Voxel) : List Voxel :=
  let dx := (cTarget.1 - cStart.1).natAbs
  let dy := (cTarget.2.1 - cStart.2.1).natAbs
  let dz := (cTarget.2.2 - cStart.2.2).natAbs
  let sx := axisSign (cTarget.1 - cStart.1)
  let sy := axisSign (cTarget.2.1 - cStart.2.1)
  let sz := axisSign (cTarget.2.2 - cStart.2.2)
  if dy ≤ dx ∧ dz ≤ dx then
    (bresenhamDrive dx dy dz).map fun t ↦
      (cStart.1 + sx * t.1, cStart.2.1 + sy * t.2.1, cStart.2.2 + sz * t.2.2)
  else if dz ≤ dy then
    (bresenhamDrive dy dx dz).map fun t ↦
      (cStart.1 + sx * t.2.1, cStart.2.1 + sy * t.1, cStart.2.2 + sz * t.2.2)
  else
    (bresenhamDrive dz dx dy).map fun t ↦
      (cStart.1 + sx * t.2.1, cStart.2.1 + sy * t.2.2, cStart.2.2 + sz * t.1)

/-- Linear interpolation path function `path_lin : ℤ³ × ℤ³ → Finset ℤ³`
(Section 3.3, Eq. (2), `main.tex:248`). -/
def pathLin (cStart cTarget : Voxel) : Finset Voxel :=
  (bresenham3DList cStart cTarget).toFinset

/-- The 3D Bresenham list has exact length `‖cTarget - cStart‖∞ + 1`. -/
theorem bresenham3DList_length (cStart cTarget : Voxel) :
    (bresenham3DList cStart cTarget).length = chebyshevNorm (cTarget - cStart) + 1 := by
  unfold bresenham3DList bresenhamDrive chebyshevNorm
  dsimp only [Prod.fst_sub, Prod.snd_sub]
  split_ifs with h₁ h₂
  · rw [List.length_map, bresenhamAux_length]
    omega
  · rw [List.length_map, bresenhamAux_length]
    omega
  · rw [List.length_map, bresenhamAux_length]
    omega

/-- The 3D Bresenham trajectory starts at `cStart`. -/
theorem bresenham3DList_head? (cStart cTarget : Voxel) :
    (bresenham3DList cStart cTarget).head? = some cStart := by
  unfold bresenham3DList bresenhamDrive
  dsimp only
  split_ifs <;> simp [List.head?_map, bresenhamAux_head]

/-- The 3D Bresenham trajectory ends at `cTarget`. -/
theorem bresenham3DList_getLast? (cStart cTarget : Voxel) :
    (bresenham3DList cStart cTarget).getLast? = some cTarget := by
  unfold bresenham3DList bresenhamDrive
  dsimp only
  split_ifs with h₁ h₂
  · by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
    · have hdy : (cTarget.2.1 - cStart.2.1).natAbs = 0 := by omega
      have hdz : (cTarget.2.2 - cStart.2.2).natAbs = 0 := by omega
      have heq : cStart = cTarget := by
        ext <;> omega
      rw [hdx, bresenhamAux]
      simp [heq]
    · have hpos : 0 < (cTarget.1 - cStart.1).natAbs := Nat.pos_of_ne_zero hdx
      rw [List.getLast?_map,
        bresenhamAux_getLast hpos h₁.1 h₁.2 (by omega)
          (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)]
      simp only [Option.map_some, Option.some.injEq]
      ext <;> dsimp only <;> rw [axisSign_mul_natAbs] <;> ring
  · have hpos : 0 < (cTarget.2.1 - cStart.2.1).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.1 - cStart.2.1).natAbs := by omega
    rw [List.getLast?_map,
      bresenhamAux_getLast hpos hdxle h₂ (by omega)
        (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)]
    simp only [Option.map_some, Option.some.injEq]
    ext <;> dsimp only <;> rw [axisSign_mul_natAbs] <;> ring
  · have hpos : 0 < (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdyle : (cTarget.2.1 - cStart.2.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    rw [List.getLast?_map,
      bresenhamAux_getLast hpos hdxle hdyle (by omega)
        (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)]
    simp only [Option.map_some, Option.some.injEq]
    ext <;> dsimp only <;> rw [axisSign_mul_natAbs] <;> ring

/-- Every voxel in the 3D Bresenham trajectory is distinct (`Nodup`). -/
theorem bresenham3DList_nodup (cStart cTarget : Voxel) :
    (bresenham3DList cStart cTarget).Nodup := by
  unfold bresenham3DList bresenhamDrive
  dsimp only
  split_ifs with h₁ h₂
  · by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
    · rw [hdx, bresenhamAux]
      simp
    · have hpos : 0 < (cTarget.1 - cStart.1).natAbs := Nat.pos_of_ne_zero hdx
      refine (bresenhamAux_nodup ..).map_on fun a ha b hb heq ↦ ?_
      have h1 : a.1 = b.1 :=
        axisSign_inj cStart.1 _ hpos (congrArg Prod.fst heq)
      have hm := bresenhamAux_mem_bounds (rem := (cTarget.1 - cStart.1).natAbs) hpos h₁.1 h₁.2
        (by omega) (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)
      have ha1 := (hm a ha).2.2.1
      have hb1 := (hm b hb).2.2.1
      have ha2 := (hm a ha).2.2.2
      have hb2 := (hm b hb).2.2.2
      have h2 : a.2.1 = b.2.1 := by
        by_cases hdy : (cTarget.2.1 - cStart.2.1).natAbs = 0
        · omega
        · exact axisSign_inj cStart.2.1 _ (Nat.pos_of_ne_zero hdy)
            (congrArg (fun p : Voxel ↦ p.2.1) heq)
      have h3 : a.2.2 = b.2.2 := by
        by_cases hdz : (cTarget.2.2 - cStart.2.2).natAbs = 0
        · omega
        · exact axisSign_inj cStart.2.2 _ (Nat.pos_of_ne_zero hdz)
            (congrArg (fun p : Voxel ↦ p.2.2) heq)
      ext <;> assumption
  · have hpos : 0 < (cTarget.2.1 - cStart.2.1).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.1 - cStart.2.1).natAbs := by omega
    refine (bresenhamAux_nodup ..).map_on fun a ha b hb heq ↦ ?_
    have h1 : a.1 = b.1 :=
      axisSign_inj cStart.2.1 _ hpos (congrArg (fun p : Voxel ↦ p.2.1) heq)
    have hm := bresenhamAux_mem_bounds (rem := (cTarget.2.1 - cStart.2.1).natAbs) hpos hdxle h₂
      (by omega) (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)
    have ha1 := (hm a ha).2.2.1
    have hb1 := (hm b hb).2.2.1
    have ha2 := (hm a ha).2.2.2
    have hb2 := (hm b hb).2.2.2
    have h2 : a.2.1 = b.2.1 := by
      by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
      · omega
      · exact axisSign_inj cStart.1 _ (Nat.pos_of_ne_zero hdx) (congrArg Prod.fst heq)
    have h3 : a.2.2 = b.2.2 := by
      by_cases hdz : (cTarget.2.2 - cStart.2.2).natAbs = 0
      · omega
      · exact axisSign_inj cStart.2.2 _ (Nat.pos_of_ne_zero hdz)
          (congrArg (fun p : Voxel ↦ p.2.2) heq)
    ext <;> assumption
  · have hpos : 0 < (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdyle : (cTarget.2.1 - cStart.2.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    refine (bresenhamAux_nodup ..).map_on fun a ha b hb heq ↦ ?_
    have h1 : a.1 = b.1 :=
      axisSign_inj cStart.2.2 _ hpos (congrArg (fun p : Voxel ↦ p.2.2) heq)
    have hm := bresenhamAux_mem_bounds (rem := (cTarget.2.2 - cStart.2.2).natAbs) hpos hdxle hdyle
      (by omega) (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)
    have ha1 := (hm a ha).2.2.1
    have hb1 := (hm b hb).2.2.1
    have ha2 := (hm a ha).2.2.2
    have hb2 := (hm b hb).2.2.2
    have h2 : a.2.1 = b.2.1 := by
      by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
      · omega
      · exact axisSign_inj cStart.1 _ (Nat.pos_of_ne_zero hdx) (congrArg Prod.fst heq)
    have h3 : a.2.2 = b.2.2 := by
      by_cases hdy : (cTarget.2.1 - cStart.2.1).natAbs = 0
      · omega
      · exact axisSign_inj cStart.2.1 _ (Nat.pos_of_ne_zero hdy)
          (congrArg (fun p : Voxel ↦ p.2.1) heq)
    ext <;> assumption

/-- Consecutive voxels along the 3D Bresenham trajectory differ by Chebyshev norm `1`
(26-connected discrete line). -/
theorem bresenham3DList_step_chebyshev (cStart cTarget : Voxel) :
    (bresenham3DList cStart cTarget).IsChain (fun a b ↦ chebyshevNorm (b - a) = 1) := by
  have step_norm : ∀ (s₁ s₂ s₃ : ℤ) (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ),
      s₁.natAbs = 1 → s₂.natAbs ≤ 1 → s₃.natAbs ≤ 1 →
      b₁ = a₁ + 1 → (b₂ = a₂ ∨ b₂ = a₂ + 1) → (b₃ = a₃ ∨ b₃ = a₃ + 1) →
      max (s₁ * b₁ - s₁ * a₁).natAbs
        (max (s₂ * b₂ - s₂ * a₂).natAbs (s₃ * b₃ - s₃ * a₃).natAbs) = 1 := by
    intro s₁ s₂ s₃ a₁ a₂ a₃ b₁ b₂ b₃ hs₁ hs₂ hs₃ h₁ h₂ h₃
    have hdiff₁ : (s₁ * b₁ - s₁ * a₁).natAbs = 1 := by
      have : s₁ * b₁ - s₁ * a₁ = s₁ := by subst h₁; push_cast; ring
      rw [this, hs₁]
    have hdiff₂ : (s₂ * b₂ - s₂ * a₂).natAbs ≤ 1 := by
      rcases h₂ with rfl | rfl
      · simp
      · have : s₂ * ((a₂ + 1 : ℕ) : ℤ) - s₂ * a₂ = s₂ := by push_cast; ring
        rw [this]; exact hs₂
    have hdiff₃ : (s₃ * b₃ - s₃ * a₃).natAbs ≤ 1 := by
      rcases h₃ with rfl | rfl
      · simp
      · have : s₃ * ((a₃ + 1 : ℕ) : ℤ) - s₃ * a₃ = s₃ := by push_cast; ring
        rw [this]; exact hs₃
    omega
  unfold bresenham3DList bresenhamDrive
  dsimp only
  split_ifs with h₁ h₂
  · by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
    · rw [hdx, bresenhamAux]; simp
    · have hpos : 0 < (cTarget.1 - cStart.1).natAbs := Nat.pos_of_ne_zero hdx
      have hsx : (axisSign (cTarget.1 - cStart.1)).natAbs = 1 := by
        unfold axisSign; split_ifs <;> omega
      rw [List.isChain_map]
      refine (bresenhamAux_chain h₁.1 h₁.2
        (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)).imp fun a b ⟨ha₁, ha₂, ha₃⟩ ↦ ?_
      unfold chebyshevNorm
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      have hx : cStart.1 + axisSign (cTarget.1 - cStart.1) * b.1 -
          (cStart.1 + axisSign (cTarget.1 - cStart.1) * a.1) =
          axisSign (cTarget.1 - cStart.1) * b.1 - axisSign (cTarget.1 - cStart.1) * a.1 := by ring
      have hy : cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * b.2.1 -
          (cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * a.2.1) =
          axisSign (cTarget.2.1 - cStart.2.1) * b.2.1 -
            axisSign (cTarget.2.1 - cStart.2.1) * a.2.1 := by ring
      have hz : cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * b.2.2 -
          (cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * a.2.2) =
          axisSign (cTarget.2.2 - cStart.2.2) * b.2.2 -
            axisSign (cTarget.2.2 - cStart.2.2) * a.2.2 := by ring
      rw [hx, hy, hz]
      exact step_norm _ _ _ _ _ _ _ _ _ hsx (axisSign_abs_le_one _) (axisSign_abs_le_one _)
        ha₁ ha₂ ha₃
  · have hpos : 0 < (cTarget.2.1 - cStart.2.1).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.1 - cStart.2.1).natAbs := by omega
    have hsy : (axisSign (cTarget.2.1 - cStart.2.1)).natAbs = 1 := by
      unfold axisSign; split_ifs <;> omega
    rw [List.isChain_map]
    refine (bresenhamAux_chain hdxle h₂
      (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)).imp fun a b ⟨ha₁, ha₂, ha₃⟩ ↦ ?_
    unfold chebyshevNorm
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    have hx : cStart.1 + axisSign (cTarget.1 - cStart.1) * b.2.1 -
        (cStart.1 + axisSign (cTarget.1 - cStart.1) * a.2.1) =
        axisSign (cTarget.1 - cStart.1) * b.2.1 - axisSign (cTarget.1 - cStart.1) * a.2.1 := by
      ring
    have hy : cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * b.1 -
        (cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * a.1) =
        axisSign (cTarget.2.1 - cStart.2.1) * b.1 -
          axisSign (cTarget.2.1 - cStart.2.1) * a.1 := by ring
    have hz : cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * b.2.2 -
        (cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * a.2.2) =
        axisSign (cTarget.2.2 - cStart.2.2) * b.2.2 -
          axisSign (cTarget.2.2 - cStart.2.2) * a.2.2 := by ring
    rw [hx, hy, hz]
    have h := step_norm (axisSign (cTarget.2.1 - cStart.2.1))
      (axisSign (cTarget.1 - cStart.1)) (axisSign (cTarget.2.2 - cStart.2.2))
      a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 hsy (axisSign_abs_le_one _) (axisSign_abs_le_one _)
      ha₁ ha₂ ha₃
    omega
  · have hpos : 0 < (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdyle : (cTarget.2.1 - cStart.2.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hsz : (axisSign (cTarget.2.2 - cStart.2.2)).natAbs = 1 := by
      unfold axisSign; split_ifs <;> omega
    rw [List.isChain_map]
    refine (bresenhamAux_chain hdxle hdyle
      (bresenhamInv_zero hpos) (bresenhamInv_zero hpos)).imp fun a b ⟨ha₁, ha₂, ha₃⟩ ↦ ?_
    unfold chebyshevNorm
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    have hx : cStart.1 + axisSign (cTarget.1 - cStart.1) * b.2.1 -
        (cStart.1 + axisSign (cTarget.1 - cStart.1) * a.2.1) =
        axisSign (cTarget.1 - cStart.1) * b.2.1 - axisSign (cTarget.1 - cStart.1) * a.2.1 := by
      ring
    have hy : cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * b.2.2 -
        (cStart.2.1 + axisSign (cTarget.2.1 - cStart.2.1) * a.2.2) =
        axisSign (cTarget.2.1 - cStart.2.1) * b.2.2 -
          axisSign (cTarget.2.1 - cStart.2.1) * a.2.2 := by ring
    have hz : cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * b.1 -
        (cStart.2.2 + axisSign (cTarget.2.2 - cStart.2.2) * a.1) =
        axisSign (cTarget.2.2 - cStart.2.2) * b.1 -
          axisSign (cTarget.2.2 - cStart.2.2) * a.1 := by ring
    rw [hx, hy, hz]
    have h := step_norm (axisSign (cTarget.2.2 - cStart.2.2))
      (axisSign (cTarget.1 - cStart.1)) (axisSign (cTarget.2.1 - cStart.2.1))
      a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 hsz (axisSign_abs_le_one _) (axisSign_abs_le_one _)
      ha₁ ha₂ ha₃
    omega

@[simp]
theorem start_mem_pathLin (cStart cTarget : Voxel) :
    cStart ∈ pathLin cStart cTarget := by
  rw [pathLin, List.mem_toFinset]
  exact List.mem_of_head? (bresenham3DList_head? cStart cTarget)

@[simp]
theorem target_mem_pathLin (cStart cTarget : Voxel) :
    cTarget ∈ pathLin cStart cTarget := by
  rw [pathLin, List.mem_toFinset]
  exact List.mem_of_getLast? (bresenham3DList_getLast? cStart cTarget)

/-- Exact voxel cardinality of `path_lin(cStart, cTarget)`: `‖cTarget - cStart‖∞ + 1`. -/
theorem card_pathLin (cStart cTarget : Voxel) :
    (pathLin cStart cTarget).card = chebyshevNorm (cTarget - cStart) + 1 := by
  rw [pathLin, List.toFinset_card_of_nodup (bresenham3DList_nodup cStart cTarget),
    bresenham3DList_length]

/-- Every voxel generated by 3D Bresenham linear interpolation lies inside the worst-case Cartesian
bounding box `path_box(cStart, cTarget)`. -/
theorem pathLin_subset_pathBox (cStart cTarget : Voxel) :
    pathLin cStart cTarget ⊆ pathBox cStart cTarget := by
  intro c hc
  rw [pathLin, List.mem_toFinset] at hc
  rw [mem_pathBox_iff, voxel_le_iff, voxel_le_iff]
  unfold bresenham3DList bresenhamDrive at hc
  dsimp only at hc
  split_ifs at hc with h₁ h₂
  · by_cases hdx : (cTarget.1 - cStart.1).natAbs = 0
    · rw [hdx, bresenhamAux] at hc
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      subst hc
      have hx := axisSign_bound cStart.1 cTarget.1 0 (Nat.zero_le _)
      have hy := axisSign_bound cStart.2.1 cTarget.2.1 0 (Nat.zero_le _)
      have hz := axisSign_bound cStart.2.2 cTarget.2.2 0 (Nat.zero_le _)
      exact ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩
    · have hpos : 0 < (cTarget.1 - cStart.1).natAbs := Nat.pos_of_ne_zero hdx
      rw [List.mem_map] at hc
      rcases hc with ⟨t, ht, rfl⟩
      have hb := bresenhamAux_mem_bounds hpos h₁.1 h₁.2 (by omega)
        (bresenhamInv_zero hpos) (bresenhamInv_zero hpos) t ht
      have hx := axisSign_bound cStart.1 cTarget.1 t.1 (by omega)
      have hy := axisSign_bound cStart.2.1 cTarget.2.1 t.2.1 hb.2.2.1
      have hz := axisSign_bound cStart.2.2 cTarget.2.2 t.2.2 hb.2.2.2
      exact ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩
  · have hpos : 0 < (cTarget.2.1 - cStart.2.1).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.1 - cStart.2.1).natAbs := by omega
    rw [List.mem_map] at hc
    rcases hc with ⟨t, ht, rfl⟩
    have hb := bresenhamAux_mem_bounds hpos hdxle h₂ (by omega)
      (bresenhamInv_zero hpos) (bresenhamInv_zero hpos) t ht
    have hx := axisSign_bound cStart.1 cTarget.1 t.2.1 hb.2.2.1
    have hy := axisSign_bound cStart.2.1 cTarget.2.1 t.1 (by omega)
    have hz := axisSign_bound cStart.2.2 cTarget.2.2 t.2.2 hb.2.2.2
    exact ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩
  · have hpos : 0 < (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdxle : (cTarget.1 - cStart.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    have hdyle : (cTarget.2.1 - cStart.2.1).natAbs ≤ (cTarget.2.2 - cStart.2.2).natAbs := by omega
    rw [List.mem_map] at hc
    rcases hc with ⟨t, ht, rfl⟩
    have hb := bresenhamAux_mem_bounds hpos hdxle hdyle (by omega)
      (bresenhamInv_zero hpos) (bresenhamInv_zero hpos) t ht
    have hx := axisSign_bound cStart.1 cTarget.1 t.2.1 hb.2.2.1
    have hy := axisSign_bound cStart.2.1 cTarget.2.1 t.2.2 hb.2.2.2
    have hz := axisSign_bound cStart.2.2 cTarget.2.2 t.1 (by omega)
    exact ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩

/-- Along the X-axis with `x₁ ≤ x₂`, `pathLin` equals the exact 1D voxel segment `[x₁, x₂]`. -/
theorem pathLin_xAxis {x₁ x₂ y z : ℤ} (h : x₁ ≤ x₂) :
    pathLin (x₁, y, z) (x₂, y, z) = (Finset.Icc x₁ x₂).image (fun x ↦ (x, y, z)) := by
  by_cases heq : x₁ = x₂
  · subst heq
    have hsub := pathLin_subset_pathBox (x₁, y, z) (x₁, y, z)
    rw [pathBox_self] at hsub
    have hmem := start_mem_pathLin (x₁, y, z) (x₁, y, z)
    have hpl : pathLin (x₁, y, z) (x₁, y, z) = {(x₁, y, z)} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    rw [hpl, Finset.Icc_self, Finset.image_singleton]
  · have hlt : x₁ < x₂ := lt_of_le_of_ne h heq
    have hpos : 0 < (x₂ - x₁).natAbs := by omega
    have hneg : (2 * ((0 : ℕ) : ℤ) - ((x₂ - x₁).natAbs : ℤ)) < 0 := by omega
    have hlist : bresenham3DList (x₁, y, z) (x₂, y, z) =
        (List.range ((x₂ - x₁).natAbs + 1)).map (fun (i : ℕ) ↦ (x₁ + (i : ℤ), y, z)) := by
      unfold bresenham3DList bresenhamDrive
      dsimp only
      simp only [sub_self, Int.natAbs_zero, Nat.zero_le, and_self, ↓reduceIte]
      rw [bresenhamAux_zero_minors hneg hneg, List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      have hsx : axisSign (x₂ - x₁) = 1 := axisSign_eq_one_of_pos (by omega)
      simp [Function.comp_apply, hsx]
    ext ⟨cx, cy, cz⟩
    rw [pathLin, hlist, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, heq'⟩
      rw [List.mem_range] at hi
      simp only [Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl, rfl⟩
      exact ⟨x₁ + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨x, hx, heq'⟩
      rw [Finset.mem_Icc] at hx
      simp only [Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl, rfl⟩
      refine ⟨(x - x₁).toNat, List.mem_range.mpr (by omega), ?_⟩
      simp only [Prod.mk.injEq, and_true]
      omega

/-! ### Multiplier Discretization (`S_grid`, Section 4.2, `main.tex:302-308`) -/

/-- 1D multiplier discretization `S_grid(x) = ⌊x · μ⌋` (Section 4.2, `main.tex:304`). -/
noncomputable def gridScale1D (μ : ℕ) (x : ℝ) : ℤ :=
  ⌊x * (μ : ℝ)⌋

/-- 3D multiplier discretization `S_grid(x, y, z) = (⌊x·μ⌋, ⌊y·μ⌋, ⌊z·μ⌋)`
(Section 4.2, `main.tex:306`). -/
noncomputable def gridScale (μ : ℕ) (p : ℝ × ℝ × ℝ) : Voxel :=
  (gridScale1D μ p.1, gridScale1D μ p.2.1, gridScale1D μ p.2.2)

/-- Discretization of a finite set of continuous 3D asset points
(Section 5.1, `main.tex:405-407`). -/
noncomputable def gridScaleFinset (μ : ℕ) (S : Finset (ℝ × ℝ × ℝ)) : Finset Voxel :=
  S.image (gridScale μ)

@[simp]
theorem gridScale1D_intCast (μ : ℕ) (k : ℤ) :
    gridScale1D μ (k : ℝ) = k * (μ : ℤ) := by
  unfold gridScale1D
  rw [← Int.cast_natCast, ← Int.cast_mul, Int.floor_intCast]

@[simp]
theorem gridScale_one_int (x y z : ℤ) :
    gridScale 1 ((x : ℝ), (y : ℝ), (z : ℝ)) = (x, y, z) := by
  simp [gridScale]

@[simp]
theorem gridScaleFinset_empty (μ : ℕ) : gridScaleFinset μ ∅ = ∅ := by
  simp [gridScaleFinset]

@[simp]
theorem gridScaleFinset_singleton (μ : ℕ) (p : ℝ × ℝ × ℝ) :
    gridScaleFinset μ {p} = {gridScale μ p} := by
  simp [gridScaleFinset]

theorem gridScaleFinset_insert (μ : ℕ) (p : ℝ × ℝ × ℝ) (S : Finset (ℝ × ℝ × ℝ)) :
    gridScaleFinset μ (insert p S) = insert (gridScale μ p) (gridScaleFinset μ S) := by
  simp [gridScaleFinset]

theorem gridScale1D_mono (μ : ℕ) : Monotone (gridScale1D μ) := by
  intro a b hab
  unfold gridScale1D
  exact Int.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg μ))

/-! ### Minkowski Sums and Swept Volumes (Section 4.3, Eq. (6)–(7), `main.tex:311-328`) -/

/-- Discrete Minkowski sum `A ⊕ B = { a + b | a ∈ A, b ∈ B }` on `ℤ³`
(Section 4.3, Eq. (6), `main.tex:318`), defined via Mathlib's pointwise `Finset` addition. -/
abbrev minkowskiSum (A B : Finset Voxel) : Finset Voxel := A + B

/-- Swept volume `V_swept = path ⊕ V_tool` (Section 4.3, Eq. (7), `main.tex:324`). -/
abbrev sweptVolume (path tool : Finset Voxel) : Finset Voxel := minkowskiSum path tool

/-- Safety-margin expanded tool volume `V_tool ⊕ B_ε`
(Section 3.1 & Figure 3, `main.tex:235, 355`). -/
abbrev expandedTool (tool : Finset Voxel) (ε : ℕ) : Finset Voxel :=
  minkowskiSum tool (safetyBox ε)

theorem mem_minkowskiSum_iff (A B : Finset Voxel) (c : Voxel) :
    c ∈ minkowskiSum A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = c :=
  Finset.mem_add

theorem singleton_zero_minkowskiSum (A : Finset Voxel) :
    minkowskiSum {(0 : Voxel)} A = A := by
  ext ⟨x, y, z⟩
  simp [mem_minkowskiSum_iff]

theorem minkowskiSum_singleton_zero (A : Finset Voxel) :
    minkowskiSum A {(0 : Voxel)} = A := by
  ext ⟨x, y, z⟩
  simp [mem_minkowskiSum_iff]

theorem minkowskiSum_singleton_origin (A : Finset Voxel) :
    minkowskiSum A {(0, 0, 0)} = A :=
  minkowskiSum_singleton_zero A

theorem sweptVolume_singleton_origin (path : Finset Voxel) :
    sweptVolume path {(0, 0, 0)} = path :=
  minkowskiSum_singleton_zero path

theorem singleton_minkowskiSum_singleton (a b : Voxel) :
    minkowskiSum {a} {b} = {a + b} := by
  simp [minkowskiSum]

theorem minkowskiSum_comm (A B : Finset Voxel) :
    minkowskiSum A B = minkowskiSum B A :=
  add_comm A B

theorem minkowskiSum_assoc (A B C : Finset Voxel) :
    minkowskiSum (minkowskiSum A B) C = minkowskiSum A (minkowskiSum B C) :=
  add_assoc A B C

@[gcongr]
theorem minkowskiSum_subset_minkowskiSum {A₁ A₂ B₁ B₂ : Finset Voxel}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    minkowskiSum A₁ B₁ ⊆ minkowskiSum A₂ B₂ :=
  Finset.add_subset_add hA hB

theorem singleton_minkowskiSum_subset_sweptVolume {c : Voxel} {path tool : Finset Voxel}
    (hc : c ∈ path) :
    minkowskiSum {c} tool ⊆ sweptVolume path tool :=
  minkowskiSum_subset_minkowskiSum (Finset.singleton_subset_iff.mpr hc) Finset.Subset.rfl

/-- Parser geometric invariant: initial tool footprint `{cStart} ⊕ V_tool` is contained in the
linear swept volume `path_lin(cStart, cTarget) ⊕ V_tool`. -/
theorem start_footprint_subset_pathLin_swept (cStart cTarget : Voxel) (tool : Finset Voxel) :
    minkowskiSum {cStart} tool ⊆ sweptVolume (pathLin cStart cTarget) tool :=
  singleton_minkowskiSum_subset_sweptVolume (start_mem_pathLin cStart cTarget)

/-- Parser geometric invariant: final tool footprint `{cTarget} ⊕ V_tool` is contained in the
linear swept volume `path_lin(cStart, cTarget) ⊕ V_tool`. -/
theorem target_footprint_subset_pathLin_swept (cStart cTarget : Voxel) (tool : Finset Voxel) :
    minkowskiSum {cTarget} tool ⊆ sweptVolume (pathLin cStart cTarget) tool :=
  singleton_minkowskiSum_subset_sweptVolume (target_mem_pathLin cStart cTarget)

/-- Parser geometric invariant: initial tool footprint `{cStart} ⊕ V_tool` is contained in the
rapid bounding-box swept volume `path_box(cStart, cTarget) ⊕ V_tool`. -/
theorem start_footprint_subset_pathBox_swept (cStart cTarget : Voxel) (tool : Finset Voxel) :
    minkowskiSum {cStart} tool ⊆ sweptVolume (pathBox cStart cTarget) tool :=
  singleton_minkowskiSum_subset_sweptVolume (start_mem_pathBox cStart cTarget)

/-- Parser geometric invariant: final tool footprint `{cTarget} ⊕ V_tool` is contained in the
rapid bounding-box swept volume `path_box(cStart, cTarget) ⊕ V_tool`. -/
theorem target_footprint_subset_pathBox_swept (cStart cTarget : Voxel) (tool : Finset Voxel) :
    minkowskiSum {cTarget} tool ⊆ sweptVolume (pathBox cStart cTarget) tool :=
  singleton_minkowskiSum_subset_sweptVolume (target_mem_pathBox cStart cTarget)

/-- Conservative containment: the linear swept volume is contained in the box swept volume. -/
theorem pathLin_swept_subset_pathBox_swept (cStart cTarget : Voxel) (tool : Finset Voxel) :
    sweptVolume (pathLin cStart cTarget) tool ⊆ sweptVolume (pathBox cStart cTarget) tool :=
  minkowskiSum_subset_minkowskiSum (pathLin_subset_pathBox cStart cTarget) Finset.Subset.rfl

/-- Safety-margin expansion is inflationary: `V_tool ⊆ V_tool ⊕ B_ε`. -/
theorem tool_subset_expandedTool (tool : Finset Voxel) (ε : ℕ) :
    tool ⊆ expandedTool tool ε := by
  intro c hc
  rw [expandedTool, mem_minkowskiSum_iff]
  exact ⟨c, hc, 0, zero_mem_safetyBox ε, add_zero c⟩

attribute [nolint defsWithUnderscore]
  Voxel chebyshevNorm safetyBox voxelMin voxelMax pathBox bresenhamStep bresenhamAux
  bresenhamDrive bresenham3DList pathLin gridScale1D gridScale gridScaleFinset minkowskiSum
  sweptVolume expandedTool

end Papers.arxiv_2605_10437
