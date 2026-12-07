module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Chung and Mike Krebs, "Dimensions
   of Mycielskians of cycles", arXiv:2605.27778v1 (2026-05-26), https://arxiv.org/abs/2605.27778v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unit-Distance Dimension of Simple Graphs

Formalizes the Erdős–Harary–Tutte unit-distance dimension of a simple graph (`SimpleGraph.eunitDim`
in `ℕ∞` and `SimpleGraph.unitDim` in `ℕ`), establishes its monotonicity and characterization API,
provides planar trigonometric circle-distance helpers (`SimpleGraph.planeCirclePoint`), and proves
the two foundational examples from Section 1.2 of `arXiv:2605.27778`:

- $\dim(C_n) = 2$ for every integer $n \ge 3$ (`SimpleGraph.unitDim_cycleGraph`).
- $\dim(K_n) = n - 1$ for every integer $n \ge 2$ (`SimpleGraph.unitDim_top`).

## Main declarations

- `SimpleGraph.eunitDim`, `SimpleGraph.unitDim`, `SimpleGraph.eunitDim_def`,
  `SimpleGraph.unitDim_def`
- `SimpleGraph.eunitDim_le_of_isUnitDistRealizable`, `SimpleGraph.le_eunitDim_iff`,
  `SimpleGraph.one_le_eunitDim`, `SimpleGraph.IsUnitDistRealizable.euclidean_mono`,
  `SimpleGraph.eunitDim_le_of_isContained`, `SimpleGraph.eunitDim_le_of_le`,
  `SimpleGraph.Iso.eunitDim_eq`, `SimpleGraph.three_le_eunitDim_iff`
- `SimpleGraph.eunitDim_ne_top_of_finite`, `SimpleGraph.one_le_unitDim`,
  `SimpleGraph.coe_unitDim`, `SimpleGraph.unitDim_le_of_isUnitDistRealizable`,
  `SimpleGraph.unitDim_le_iff`, `SimpleGraph.le_unitDim_iff`,
  `SimpleGraph.isUnitDistRealizable_unitDim`, `SimpleGraph.unitDim_le_of_isContained`,
  `SimpleGraph.unitDim_le_of_le`, `SimpleGraph.Iso.unitDim_eq`,
  `SimpleGraph.three_le_unitDim_iff_not_isUnitDistRealizable_plane`
- `SimpleGraph.planeCirclePoint`, `SimpleGraph.dist_sq_planeCirclePoint`,
  `SimpleGraph.planeCirclePoint_eq_iff`
- `SimpleGraph.cycleGraphUnitDistEmbeddingPlane`,
  `SimpleGraph.isUnitDistRealizable_cycleGraph_plane`,
  `SimpleGraph.card_edgeFinset_cycleGraph`, `SimpleGraph.not_isUnitDistRealizable_cycleGraph_one`,
  `SimpleGraph.unitDim_cycleGraph`
- `SimpleGraph.isUnitDistRealizable_top_sub_one`, `SimpleGraph.not_isUnitDistRealizable_top_of_lt`,
  `SimpleGraph.unitDim_top`
- Concrete witnesses: `SimpleGraph.unitDim_cycleGraph_three`, `SimpleGraph.unitDim_top_four`

## Source correspondence

- `main.tex` (`\label{sec:dim}`, lines 191–206):
  - Ambient unit-distance graph $U_n$ (`SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin n))`) and
    unit-distance dimension $\dim(G)$: `Papers.arxiv_2605_27778.eunitDim`,
    `Papers.arxiv_2605_27778.unitDim`.
  - Example 1.2 (lines 197–199): `Papers.arxiv_2605_27778.unitDim_cycleGraph`.
  - Example 1.3 (lines 201–203): `Papers.arxiv_2605_27778.unitDim_top`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27778

open SimpleGraph

/-! ### Unit-distance dimension in `ℕ∞` and `ℕ` -/

section Dimension

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- The extended unit-distance dimension of a simple graph `G` (in `ℕ∞`), defined as the
infimum of positive integers `n` such that `G` admits a unit-distance embedding into
`EuclideanSpace ℝ (Fin n)`, taking `⊤` if no finite Euclidean dimension suffices. -/
noncomputable def eunitDim (G : SimpleGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {n : ℕ | 0 < n ∧ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n))})

/-- The unit-distance dimension of a simple graph `G` (in `ℕ`), matching the minimum positive
integer `n` such that `G` is unit-distance realizable in `EuclideanSpace ℝ (Fin n)` when `G` is
finite (and `0` if `G` is not realizable in any finite dimension). -/
noncomputable def unitDim (G : SimpleGraph V) : ℕ :=
  (eunitDim G).toNat

/-- Definitional expansion of `eunitDim`. -/
theorem eunitDim_def (G : SimpleGraph V) :
    eunitDim G = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {n : ℕ | 0 < n ∧ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n))}) :=
  rfl

/-- Definitional expansion of `unitDim`. -/
theorem unitDim_def (G : SimpleGraph V) : unitDim G = (eunitDim G).toNat := rfl

/-- If `0 < n` and `G` is unit-distance realizable in `ℝ^n`, then `eunitDim G ≤ n`. -/
theorem eunitDim_le_of_isUnitDistRealizable {n : ℕ} (hn : 0 < n)
    (hreal : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n))) :
    eunitDim G ≤ n :=
  sInf_le ⟨n, ⟨hn, hreal⟩, rfl⟩

/-- Lower-bound characterization for `eunitDim`. -/
theorem le_eunitDim_iff {k : ℕ∞} :
    k ≤ eunitDim G ↔
      ∀ n : ℕ, 0 < n → G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n)) → k ≤ n := by
  simp only [eunitDim_def, le_sInf_iff, Set.mem_image, Set.mem_ofPred_eq,
    forall_exists_index, and_imp]
  exact ⟨fun h n hn hr ↦ h n n hn hr rfl, fun h _ n hn hr hx ↦ hx ▸ h n hn hr⟩

/-- The extended unit-distance dimension of any simple graph is at least `1`. -/
theorem one_le_eunitDim (G : SimpleGraph V) : 1 ≤ eunitDim G :=
  le_eunitDim_iff.mpr fun n hn _ ↦ by exact_mod_cast hn

/-- Monotonicity of unit-distance realizability in Euclidean dimension (`m ≤ n`). -/
theorem IsUnitDistRealizable.euclidean_mono {m n : ℕ} (hmn : m ≤ n)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin m))) :
    G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n)) :=
  hG.of_isometry (euclideanZeroPad hmn).isometry

/-- If `H ⊑ G` (`H.Copy G` exists), then `eunitDim H ≤ eunitDim G`. -/
theorem eunitDim_le_of_isContained {H : SimpleGraph W} (hc : H ⊑ G) :
    eunitDim H ≤ eunitDim G := by
  obtain ⟨f⟩ := hc
  refine le_eunitDim_iff.mpr fun n hn hG ↦ ?_
  exact eunitDim_le_of_isUnitDistRealizable hn (hG.of_copy f)

/-- If `H ≤ G`, then `eunitDim H ≤ eunitDim G`. -/
theorem eunitDim_le_of_le (h : H ≤ G) : eunitDim H ≤ eunitDim G :=
  eunitDim_le_of_isContained ⟨Copy.ofLE H G h⟩

/-- Graph isomorphisms preserve `eunitDim`. -/
theorem Iso.eunitDim_eq {H : SimpleGraph W} (e : G ≃g H) :
    eunitDim G = eunitDim H :=
  le_antisymm (eunitDim_le_of_isContained ⟨e.toCopy⟩)
    (eunitDim_le_of_isContained ⟨e.symm.toCopy⟩)

/-- A simple graph has extended unit-distance dimension at least `3` if and only if it is not
unit-distance realizable in `ℝ²`. -/
theorem three_le_eunitDim_iff :
    3 ≤ eunitDim G ↔ ¬ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) := by
  constructor
  · intro hle hreal
    have h2 : eunitDim G ≤ 2 := eunitDim_le_of_isUnitDistRealizable (by decide) hreal
    exact absurd (hle.trans h2) (by decide)
  · intro hnot2
    refine le_eunitDim_iff.mpr fun n hn hreal ↦ ?_
    by_contra! hlt
    have hn2 : n ≤ 2 := by
      have : (n : ℕ∞) < 3 := hlt
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    exact hnot2 (IsUnitDistRealizable.euclidean_mono hn2 hreal)

end Dimension

/-! ### Trigonometric planar circle helpers -/

section PlanarCircle

/-- Point on the circle of radius `r` around the origin at angle `θ` in `ℝ²`. -/
noncomputable def planeCirclePoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Definitional expansion of `SimpleGraph.planeCirclePoint`. -/
theorem planeCirclePoint_def (r θ : ℝ) :
    planeCirclePoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] :=
  rfl

/-- Coordinate evaluation of `SimpleGraph.planeCirclePoint`. -/
@[simp, grind =]
theorem planeCirclePoint_apply_zero (r θ : ℝ) :
    planeCirclePoint r θ 0 = r * Real.cos θ :=
  rfl

/-- Second-coordinate evaluation of `SimpleGraph.planeCirclePoint`. -/
@[simp, grind =]
theorem planeCirclePoint_apply_one (r θ : ℝ) :
    planeCirclePoint r θ 1 = r * Real.sin θ :=
  rfl

/-- Squared Euclidean distance between two points on a planar circle of radius `r`. -/
theorem dist_sq_planeCirclePoint (r θ₁ θ₂ : ℝ) :
    Dist.dist (planeCirclePoint r θ₁) (planeCirclePoint r θ₂) ^ 2 =
      r ^ 2 * (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [planeCirclePoint_apply_zero, planeCirclePoint_apply_one, Real.dist_eq, sq_abs]
  have hcos : Real.cos (θ₁ - θ₂) =
      Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
    Real.cos_sub θ₁ θ₂
  have hsin : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring, Real.cos_sq'] at h
    linarith
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  nlinarith [hcos, hsin, h1, h2]

/-- Two points on a planar circle of positive radius `r > 0` coincide if and only if their
angles differ by an integer multiple of `2 * π`. -/
theorem planeCirclePoint_eq_iff {r : ℝ} (hr : 0 < r) (θ₁ θ₂ : ℝ) :
    planeCirclePoint r θ₁ = planeCirclePoint r θ₂ ↔ ∃ m : ℤ, θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by
  constructor
  · intro heq
    have hsq : Dist.dist (planeCirclePoint r θ₁) (planeCirclePoint r θ₂) ^ 2 = 0 := by
      rw [heq, _root_.dist_self]; norm_num
    rw [dist_sq_planeCirclePoint] at hsq
    have hsin0 : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
      have hmul := mul_eq_zero.mp hsq
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      have h4 : 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 = 0 := hmul.resolve_left hr2
      exact sq_eq_zero_iff.mp (by linarith)
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    have hθ : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by linarith
    ext i
    fin_cases i
    · simp [hθ, Real.cos_add_int_mul_two_pi]
    · simp [hθ, Real.sin_add_int_mul_two_pi]

end PlanarCircle

/-! ### Example 1.3: Unit-distance dimension of complete graphs `K_n` -/

section CompleteGraphDim

/-- Regular `(n - 1)`-simplex realization of `⊤ : SimpleGraph (Fin n)` inside
`EuclideanSpace ℝ (Fin (n - 1))` for every `n ≥ 2`. -/
theorem isUnitDistRealizable_top_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin (n - 1))) := by
  let v₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) h0
    simp [v₁] at h
  have hfr : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hv₁
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let q : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    (1 / s) • EuclideanSpace.single i (1 : ℝ) - (1 / ((n : ℝ) * s)) • v₁
  have hq_mem : ∀ i : Fin n, q i ∈ (ℝ ∙ v₁)ᗮ := by
    intro i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [q, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, v₁, RCLike.inner_apply, conj_trivial, mul_one]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hs_pos.ne']
    ring
  have hq_dist : ∀ {i j : Fin n}, i ≠ j → Dist.dist (q i) (q j) = 1 := by
    intro i j hij
    have hdiff : q i - q j =
        (1 / s) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) := by
      dsimp [q]
      rw [smul_sub]
      abel
    rw [_root_.dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq2 : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ k : Fin n,
          ((EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) k) ^ 2 =
            (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        intro k
        simp only [PiLp.sub_apply, PiLp.single_apply]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; exact absurd hkj hij
        · subst hki; simp [hkj]
        · subst hkj; simp [hki]
        · simp [hki, hkj]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ = s := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq2]
    rw [hnorm, one_div, inv_mul_cancel₀ hs_pos.ne']
  let f : Fin n → EuclideanSpace ℝ (Fin (n - 1)) := fun i ↦ b.repr ⟨q i, hq_mem i⟩
  have hf_dist : ∀ {i j : Fin n}, i ≠ j → Dist.dist (f i) (f j) = 1 := by
    intro i j hij
    dsimp [f]
    rw [b.repr.isometry.dist_eq, Subtype.dist_eq]
    exact hq_dist hij
  have hf_inj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hd := hf_dist hij
    rw [heq, _root_.dist_self] at hd
    norm_num at hd
  exact ⟨{ p := ⟨f, hf_inj⟩, unit_dist := fun {i j} hadj ↦ hf_dist hadj.ne }⟩

/-- In `EuclideanSpace ℝ (Fin m)`, no `n` points with `m + 1 < n` can all lie at pairwise
unit distance (`¬ (⊤ : SimpleGraph (Fin n)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin m))`). -/
theorem not_isUnitDistRealizable_top_of_lt {n m : ℕ} (hmn : m + 1 < n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin m)) := by
  rintro ⟨U⟩
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  let z0 : Fin (k + 1) := ⟨0, by omega⟩
  let v : Fin k → EuclideanSpace ℝ (Fin m) := fun i ↦ U.p i.succ - U.p z0
  have hv_norm : ∀ i : Fin k, ‖v i‖ = 1 := fun i ↦ by
    rw [← _root_.dist_eq_norm']
    exact U.unit_dist (by simp [z0, Fin.ext_iff])
  have hv_diff_norm : ∀ {i j : Fin k}, i ≠ j → ‖v i - v j‖ = 1 := fun {i j} hij ↦ by
    have hsub : v i - v j = U.p i.succ - U.p j.succ := sub_sub_sub_cancel_right _ _ _
    rw [hsub, ← _root_.dist_eq_norm]
    exact U.unit_dist (by simpa [Fin.ext_iff] using hij)
  have hv_inner : ∀ i j : Fin k,
      inner ℝ (v i) (v j) = (1 / 2 : ℝ) + (if i = j then 1 / 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hsq : inner ℝ (v i) (v i) = ‖v i‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [hsq, hv_norm i]
      norm_num
    · have hsq : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 - 2 * inner ℝ (v i) (v j) + ‖v j‖ ^ 2 :=
        norm_sub_sq_real (v i) (v j)
      rw [hv_diff_norm hij, hv_norm i, hv_norm j] at hsq
      simp only [hij, ↓reduceIte, add_zero]
      linarith
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm0 : ‖∑ i : Fin k, c i • v i‖ ^ 2 = 0 := by rw [hc, norm_zero, zero_pow two_ne_zero]
    have hexpand : ‖∑ i : Fin k, c i • v i‖ ^ 2 =
        (1 / 2 : ℝ) * (∑ i : Fin k, c i) ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin k, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hv_inner]
      have hsum_split : ∀ i : Fin k,
          ∑ j : Fin k, c i * (c j * ((1 / 2 : ℝ) + if i = j then 1 / 2 else 0)) =
            (1 / 2 : ℝ) * c i * (∑ j : Fin k, c j) + (1 / 2 : ℝ) * c i ^ 2 := by
        intro i
        have hstep : ∀ j : Fin k,
            c i * (c j * ((1 / 2 : ℝ) + if i = j then 1 / 2 else 0)) =
              (1 / 2 : ℝ) * (c i * c j) + (if i = j then (1 / 2 : ℝ) * c i ^ 2 else 0) := by
          intro j
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hsum_split, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hexpand] at hnorm0
    have hsum_sq : ∑ i : Fin k, c i ^ 2 = 0 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin k, c i) ^ 2 := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin k, c i ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    intro i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq
      i (Finset.mem_univ i))
  have hcard : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa using hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin] at hcard
  omega

end CompleteGraphDim

/-! ### Finite-graph `unitDim` API and exact dimension of `K_n` -/

section FiniteDimension

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- Every finite simple graph has finite extended unit-distance dimension (`eunitDim G ≠ ⊤`). -/
theorem eunitDim_ne_top_of_finite [Finite V] (G : SimpleGraph V) : eunitDim G ≠ ⊤ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hreal : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 1)) :=
      ⟨UnitDistEmbedding.subsingleton G 0⟩
    exact ne_top_of_le_ne_top (by simp) (eunitDim_le_of_isUnitDistRealizable (by decide) hreal)
  · have h2 : 2 ≤ Fintype.card V := by omega
    have htop : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsUnitDistRealizable
        (EuclideanSpace ℝ (Fin (Fintype.card V - 1))) :=
      isUnitDistRealizable_top_sub_one h2
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let c : G.Copy (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
      ⟨⟨e, fun {u v} hadj ↦ e.injective.ne hadj.ne⟩, e.injective⟩
    have hpos : 0 < Fintype.card V - 1 := by omega
    exact ne_top_of_le_ne_top (by simp)
      (eunitDim_le_of_isUnitDistRealizable hpos (htop.of_copy c))

/-- Every finite simple graph has positive unit-distance dimension (`1 ≤ unitDim G`). -/
theorem one_le_unitDim [Finite V] (G : SimpleGraph V) : 1 ≤ unitDim G := by
  have hne := eunitDim_ne_top_of_finite G
  have h1 := one_le_eunitDim G
  rw [← ENat.natCast_toNat hne] at h1
  exact_mod_cast h1

/-- Casting `unitDim G` to `ℕ∞` recovers `eunitDim G` for every finite simple graph `G`. -/
@[simp]
theorem coe_unitDim [Finite V] (G : SimpleGraph V) : (unitDim G : ℕ∞) = eunitDim G :=
  ENat.natCast_toNat (eunitDim_ne_top_of_finite G)

/-- If `[Finite V]`, `0 < n`, and `G` is unit-distance realizable in `ℝ^n`, then `unitDim G ≤ n`. -/
theorem unitDim_le_of_isUnitDistRealizable [Finite V] {n : ℕ} (hn : 0 < n)
    (hreal : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n))) :
    unitDim G ≤ n := by
  have h := eunitDim_le_of_isUnitDistRealizable hn hreal
  rw [← coe_unitDim G] at h
  exact_mod_cast h

/-- Lower-bound characterization for `unitDim G` on finite graphs. -/
theorem le_unitDim_iff [Finite V] {k : ℕ} :
    k ≤ unitDim G ↔
      ∀ n : ℕ, 0 < n → G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n)) → k ≤ n := by
  have h := le_eunitDim_iff (G := G) (k := (k : ℕ∞))
  rw [← coe_unitDim G] at h
  exact_mod_cast h

/-- A finite simple graph `G` is unit-distance realizable in `EuclideanSpace ℝ (Fin (unitDim
G))`. -/
theorem isUnitDistRealizable_unitDim [Finite V] (G : SimpleGraph V) :
    G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin (unitDim G))) := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin n))}
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : eunitDim G = ⊤ := by
      change sInf ((Nat.cast : ℕ → ℕ∞) '' S) = ⊤
      rw [hempty, Set.image_empty, sInf_empty]
    exact eunitDim_ne_top_of_finite G htop
  let m : ℕ := sInf S
  have hm_mem : m ∈ S := Nat.sInf_mem hne
  have hm_le : unitDim G ≤ m := unitDim_le_of_isUnitDistRealizable hm_mem.1 hm_mem.2
  have hle_m : m ≤ unitDim G := by
    refine le_unitDim_iff.mpr fun n hn hr ↦ ?_
    exact Nat.sInf_le ⟨hn, hr⟩
  have heq : unitDim G = m := le_antisymm hm_le hle_m
  exact heq ▸ hm_mem.2

/-- Upper-bound characterization for `unitDim G` on finite graphs. -/
theorem unitDim_le_iff [Finite V] {k : ℕ} (hk : 0 < k) :
    unitDim G ≤ k ↔ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin k)) :=
  ⟨fun hle ↦ IsUnitDistRealizable.euclidean_mono hle (isUnitDistRealizable_unitDim G),
    unitDim_le_of_isUnitDistRealizable hk⟩

/-- Monotonicity of `unitDim` under graph containment `H ⊑ G` on finite graphs. -/
theorem unitDim_le_of_isContained [Finite V] [Finite W] {H : SimpleGraph W} (hc : H ⊑ G) :
    unitDim H ≤ unitDim G := by
  have h := eunitDim_le_of_isContained hc
  rw [← coe_unitDim H, ← coe_unitDim G] at h
  exact_mod_cast h

/-- Monotonicity of `unitDim` under subgraph inclusion `H ≤ G` on finite graphs. -/
theorem unitDim_le_of_le [Finite V] (h : H ≤ G) : unitDim H ≤ unitDim G :=
  unitDim_le_of_isContained ⟨Copy.ofLE H G h⟩

/-- Graph isomorphisms preserve `unitDim` on finite graphs. -/
theorem Iso.unitDim_eq [Finite V] [Finite W] {H : SimpleGraph W} (e : G ≃g H) :
    unitDim G = unitDim H :=
  le_antisymm (unitDim_le_of_isContained ⟨e.toCopy⟩) (unitDim_le_of_isContained ⟨e.symm.toCopy⟩)

/-- A finite simple graph satisfies `3 ≤ unitDim G` iff it is not unit-distance realizable in
`ℝ²`. -/
theorem three_le_unitDim_iff_not_isUnitDistRealizable_plane [Finite V] :
    3 ≤ unitDim G ↔ ¬ G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) := by
  have h := three_le_eunitDim_iff (G := G)
  rw [← coe_unitDim G] at h
  exact_mod_cast h

/-- For every integer `n ≥ 2`, the unit-distance dimension of the complete graph `K_n` on `Fin n`
equals `n - 1`. -/
theorem unitDim_top {n : ℕ} (hn : 2 ≤ n) : unitDim (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  apply le_antisymm
  · exact unitDim_le_of_isUnitDistRealizable (by omega) (isUnitDistRealizable_top_sub_one hn)
  · refine le_unitDim_iff.mpr fun m _ hm ↦ ?_
    by_contra! hlt
    exact not_isUnitDistRealizable_top_of_lt (by omega) hm

end FiniteDimension

/-! ### Example 1.2: Unit-distance dimension of cycle graphs `C_n` -/

section CycleGraphDim

/-- Explicit regular `n`-gon unit-distance embedding of `cycleGraph n` into `ℝ²` for `n ≥ 3`. -/
noncomputable def cycleGraphUnitDistEmbeddingPlane {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) := by
  have : NeZero n := ⟨by omega⟩
  let r : ℝ := 1 / (2 * Real.sin (Real.pi / n))
  have hpi_pos : 0 < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  have hpi_lt : Real.pi / n < Real.pi := by
    refine div_lt_self Real.pi_pos ?_
    exact_mod_cast (by omega : 1 < n)
  have hsin_pos : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt
  have hr_pos : 0 < r := by positivity
  let pFun : Fin n → EuclideanSpace ℝ (Fin 2) := fun j ↦
    planeCirclePoint r (2 * Real.pi * (j : ℕ) / n)
  have hp_inj_le : ∀ {j k : Fin n}, j.val ≤ k.val → pFun j = pFun k → j = k := by
    intro j k hjk heq
    have hmul := (planeCirclePoint_eq_iff hr_pos _ _).mp heq.symm
    rcases hmul with ⟨m, hm⟩
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hdiff_nat : ((k.val : ℝ) - (j.val : ℝ)) = ((k.val - j.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk]
    have hm' : 2 * Real.pi * ((k.val - j.val : ℕ) : ℝ) / n = (m : ℝ) * (2 * Real.pi) := by
      rw [← hdiff_nat, mul_sub, sub_div]
      exact hm
    have hmul2 : (2 * Real.pi) * (((k.val - j.val : ℕ) : ℝ) - (m : ℝ) * n) = 0 := by
      have h1 : (2 * Real.pi) * ((k.val - j.val : ℕ) : ℝ) =
          (2 * Real.pi) * ((m : ℝ) * n) := by
        field_simp [hn_ne] at hm' ⊢
        linarith
      linarith
    have hzero : ((k.val - j.val : ℕ) : ℝ) - (m : ℝ) * n = 0 :=
      (mul_eq_zero.mp hmul2).resolve_left Real.two_pi_pos.ne'
    have hint : ((k.val - j.val : ℕ) : ℤ) = m * n := by exact_mod_cast (sub_eq_zero.mp hzero)
    have hdiff_lt : ((k.val - j.val : ℕ) : ℤ) < n := by
      exact_mod_cast (by omega : k.val - j.val < n)
    have hdiff_nonneg : (0 : ℤ) ≤ ((k.val - j.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hm_nonneg : 0 ≤ m := by nlinarith [show (0 : ℤ) < n by exact_mod_cast (by omega : 0 < n)]
    have hm_lt : m < 1 := by nlinarith [show (0 : ℤ) < n by exact_mod_cast (by omega : 0 < n)]
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hint
    have hsub0 : k.val - j.val = 0 := by exact_mod_cast hint
    exact Fin.ext (by omega)
  have hp_inj : Function.Injective pFun := by
    intro j k heq
    rcases le_total j.val k.val with hjk | hkj
    · exact hp_inj_le hjk heq
    · exact (hp_inj_le hkj heq.symm).symm
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hp_step : ∀ u : Fin n,
      Dist.dist (pFun u) (pFun (u + 1)) = 1 := by
    intro u
    have hval : (u + 1).val = (u.val + 1) % n := by
      rw [Fin.val_add, h1val]
    have hmod : ∃ q : ℤ, ((u + 1).val : ℝ) = (u.val : ℝ) + 1 - (q : ℝ) * n := by
      by_cases hlast : u.val + 1 < n
      · refine ⟨0, ?_⟩
        rw [hval, Nat.mod_eq_of_lt hlast]
        push_cast; ring
      · have heq : u.val + 1 = n := by omega
        refine ⟨1, ?_⟩
        rw [hval, heq, Nat.mod_self]
        have heqR : (u.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
        push_cast; linarith
    rcases hmod with ⟨q, hq⟩
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hangle : 2 * Real.pi * ((u + 1).val : ℝ) / n =
        2 * Real.pi * (u.val : ℝ) / n + 2 * Real.pi / n + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hq]
      push_cast
      field_simp [hn_ne]
      ring
    have hpt : pFun (u + 1) =
        planeCirclePoint r (2 * Real.pi * (u.val : ℝ) / n + 2 * Real.pi / n) := by
      apply (planeCirclePoint_eq_iff hr_pos _ _).mpr
      exact ⟨-q, by linarith⟩
    have hsq : Dist.dist (pFun u) (pFun (u + 1)) ^ 2 = 1 := by
      rw [hpt]
      dsimp only [pFun]
      rw [dist_sq_planeCirclePoint]
      have hhalf : (2 * Real.pi * (u.val : ℝ) / n -
          (2 * Real.pi * (u.val : ℝ) / n + 2 * Real.pi / n)) / 2 = -(Real.pi / n) := by
        ring
      rw [hhalf, Real.sin_neg, neg_sq]
      dsimp [r]
      field_simp [hsin_pos.ne']
      ring
    have hnn : 0 ≤ Dist.dist (pFun u) (pFun (u + 1)) := dist_nonneg
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_one]
  refine ⟨⟨pFun, hp_inj⟩, fun {u v} hadj ↦ ?_⟩
  rcases cycleGraph_adj'.mp hadj with huv | hvu
  · have hsub1 : u - v = 1 := Fin.ext (by rw [huv, h1val])
    have huv' : u = v + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 v)
    rw [huv', _root_.dist_comm]
    exact hp_step v
  · have hsub1 : v - u = 1 := Fin.ext (by rw [hvu, h1val])
    have hvu' : v = u + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 u)
    rw [hvu']
    exact hp_step u

/-- For every integer `n ≥ 3`, `cycleGraph n` is unit-distance realizable in `ℝ²`. -/
theorem isUnitDistRealizable_cycleGraph_plane {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  ⟨cycleGraphUnitDistEmbeddingPlane hn⟩

/-- For every integer `n ≥ 3`, the cycle graph `cycleGraph n` has exactly `n` edges. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun _ ↦ cycleGraph_degree_three_le
  simp_rw [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  omega

/-- For every integer `n ≥ 3`, `cycleGraph n` is not unit-distance realizable in `ℝ¹`. -/
theorem not_isUnitDistRealizable_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cycleGraph n).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 1)) := by
  intro hreal
  have hle := card_edgeFinset_le_maxUnitDistances (Fintype.card_fin n) hreal
  rw [card_edgeFinset_cycleGraph hn, ← euclideanMaxUnitDistances_def,
    euclideanMaxUnitDistances_one_of_pos (by omega)] at hle
  omega

/-- For every integer `n ≥ 3`, the unit-distance dimension of the cycle graph `cycleGraph n`
equals `2`. -/
theorem unitDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) : unitDim (cycleGraph n) = 2 := by
  apply le_antisymm
  · exact unitDim_le_of_isUnitDistRealizable (by decide) (isUnitDistRealizable_cycleGraph_plane hn)
  · refine le_unitDim_iff.mpr fun m hm_pos hm_real ↦ ?_
    by_contra! hlt
    have hm1 : m = 1 := by omega
    subst hm1
    exact not_isUnitDistRealizable_cycleGraph_one hn hm_real

end CycleGraphDim

/-! ### Non-vacuity and concrete dimension witnesses -/

section Witnesses

/-- Concrete cycle-graph dimension witness: `C_3` has unit-distance dimension `2`. -/
theorem unitDim_cycleGraph_three : unitDim (cycleGraph 3) = 2 :=
  unitDim_cycleGraph (by decide)

/-- Concrete complete-graph dimension witness: `K_4` has unit-distance dimension `3`. -/
theorem unitDim_top_four : unitDim (⊤ : SimpleGraph (Fin 4)) = 3 :=
  unitDim_top (by decide)

end Witnesses

end Papers.arxiv_2605_27778
