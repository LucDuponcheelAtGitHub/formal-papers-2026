module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Hasan Haddadzadeh, "A
   Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces",
   arXiv:2607.20563 (v1), https://arxiv.org/abs/2607.20563. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_20563.ParametricVector

/-!
# Structural Analysis of Tail Spaces and Dimension Profiles (`arXiv:2607.20563`)

This module formalizes Section 4 of Daraby and Haddadzadeh (`arXiv:2607.20563v1`), analyzing the
nested tail-space filtration $\{\widetilde{X}_\alpha\}_{\alpha \in (0, 1]}$, its dimension profile
$\delta(\alpha) = \dim(\widetilde{X}_\alpha)$, monotone reparameterization invariance, and the
persistence membership function $\nu(v) = \sup\{\alpha \in (0, 1] : v \in \widetilde{X}_\alpha\}$:

1. **Dimension profile and finite stratification (`Proposition 4.1`, repaired + counterexamples)**:
   - `FuzzyLabeling.dimensionProfile_le_of_lt` and `FuzzyLabeling.dimensionProfile_antitone`:
     monotonicity $\alpha_1 < \alpha_2 \implies \widetilde{X}_{\alpha_2} \le
     \widetilde{X}_{\alpha_1}$ and $\delta(\alpha_2) \le \delta(\alpha_1)$.
   - `FuzzyLabeling.finite_range_dimensionProfile` and
     `FuzzyLabeling.exists_finite_stratification_dimensionProfile`: when `V` is finite-dimensional
     (`FiniteDimensional 𝕜 V`, matching the bound $\delta(\alpha) \in \{0, \ldots, \dim V\}$ in
     the proof), $\delta$ assumes finitely many values and $(0, 1]$ admits a finite partition
     $1 = \alpha_0 > \alpha_1 > \cdots > \alpha_m > \alpha_{m+1} = 0$ on whose open subintervals
     $(\alpha_{i+1}, \alpha_i)$ the dimension profile is constant with strict jumps across the
     interior critical levels $\alpha_1, \ldots, \alpha_m$.
   - `exists_counterexample_dimProfile_infinite_ambient` and
     `exists_counterexample_dimProfile_halfOpen_Ioc`: compiling counterexamples demonstrating why
     finite-dimensionality of `X` alone (when `V` is infinite-dimensional) does not bound
     $\delta(\alpha)$, and why half-open intervals $(\alpha_i, \alpha_{i-1}]$ must allow either
     endpoint orientation depending on left vs. right continuity at jump levels.
2. **Invariance under monotone reparameterization (`Proposition 4.2`, `Corollary 4.1`,
   `Theorem 4.2`)**:
   - `orderIso_posUnitOne` and `FuzzyLabeling.reparamOrderIso`: every strictly increasing
     bijection $g : (0, 1] \simeq_o (0, 1]$ fixes $1$ and induces a reparameterized labeling.
   - `FuzzyLabeling.tailSubspace_reparamOrderIso` and
     `FuzzyLabeling.range_tailSubspace_reparamOrderIso` (`Proposition 4.2`):
     $\widetilde{Y}_\alpha = \widetilde{X}_{g(\alpha)}$ and
     $\{\widetilde{Y}_\alpha : \alpha \in (0, 1]\} = \{\widetilde{X}_\alpha : \alpha \in (0, 1]\}$.
   - `FuzzyLabeling.dimensionProfile_reparamOrderIso`,
     `FuzzyLabeling.range_dimensionProfile_reparamOrderIso`, and
     `FuzzyLabeling.isJumpLevel_reparamOrderIso_iff` (`Corollary 4.1`):
     $\delta_Y(\alpha) = \delta_X(g(\alpha))$, preserving attained dimensions and jump levels via
     $g^{-1}$.
   - `FuzzyLabeling.dimensionProfile_eq_comp_of_tailSubspace_eq` and
     `FuzzyLabeling.not_exists_reparam_tailSubspace_of_not_exists_reparam_dimensionProfile`
     (`Theorem 4.2`).
3. **Induced persistence membership (`Definition 4.1`, `Proposition 4.3`)**:
   - `FuzzyLabeling.inducedLubczonok_smul_eq` and `FuzzyLabeling.inducedLubczonok_zero`:
     $\nu(a \cdot v) = \nu(v)$ for every $v \in V$ and nonzero $a \in \mathbb{k}$, and $\nu(0) = 1$.

## Main declarations

- `FuzzyLabeling.dimensionProfile_le_of_lt`, `FuzzyLabeling.dimensionProfile_antitone`,
  `FuzzyLabeling.finite_range_dimensionProfile`,
  `FuzzyLabeling.exists_finite_stratification_dimensionProfile`.
- `exists_counterexample_dimProfile_infinite_ambient`,
  `exists_counterexample_dimProfile_halfOpen_Ioc`.
- `orderIso_posUnitOne`, `FuzzyLabeling.reparamOrderIso`,
  `FuzzyLabeling.tailSubspace_reparamOrderIso`, `FuzzyLabeling.range_tailSubspace_reparamOrderIso`,
  `FuzzyLabeling.dimensionProfile_reparamOrderIso`, `IsJumpLevel`,
  `FuzzyLabeling.isJumpLevel_reparamOrderIso_iff`.
- `FuzzyLabeling.inducedLubczonok_smul_eq`, `FuzzyLabeling.inducedLubczonok_zero`,
  `FuzzyLabeling.dimensionProfile_eq_comp_of_tailSubspace_eq`,
  `FuzzyLabeling.not_exists_reparam_tailSubspace_of_not_exists_reparam_dimensionProfile`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 4 (`Proposition 4.1`, `Proposition 4.2`, `Corollary 4.1`, `Definition 4.1`,
  `Proposition 4.3`, `Theorem 4.2`, lines 719--1193).

## Formalization Notes

See `README.md#formalization-notes` (Section 1) regarding `Proposition 4.1`:
1. The statement assumes `X` is finite-dimensional while the proof uses
   $\delta(\alpha) \in \{0, 1, \ldots, \dim(V)\}$; when `V` is infinite-dimensional, $\delta$ can
   take infinitely many values even for $\dim(X) = 1$
   (`exists_counterexample_dimProfile_infinite_ambient`), and `Module.finrank` totalizes infinite
   rank to `0`, so `[FiniteDimensional 𝕜 V]` is required throughout items (1)--(3).
2. Half-open intervals $(\alpha_i, \alpha_{i-1}]$ fail when a jump is closed on the right
   (`exists_counterexample_dimProfile_halfOpen_Ioc`); open subintervals $(\alpha_{i+1}, \alpha_i)$
   avoid any endpoint-convention ambiguity.
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section DimensionProfile

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {X : Submodule 𝕜 V}

/-- **Proposition 4.1 (1)**: If `α₁ < α₂` in `(0, 1]`, then `X̃_{α₂} ≤ X̃_{α₁}` and
`δ(α₂) ≤ δ(α₁)`. -/
theorem FuzzyLabeling.dimensionProfile_le_of_lt [FiniteDimensional 𝕜 V] (μ : FuzzyLabeling X)
    {α₁ α₂ : Set.Ioc (0 : ℝ) 1} (hlt : α₁ < α₂) :
    μ.tailSubspace α₂ ≤ μ.tailSubspace α₁ ∧ μ.dimensionProfile α₂ ≤ μ.dimensionProfile α₁ := by
  have hle : μ.tailSubspace α₂ ≤ μ.tailSubspace α₁ := μ.tailSubspace_antitone hlt.le
  exact ⟨hle, Submodule.finrank_mono hle⟩

/-- **Proposition 4.1 (2)**: The dimension profile `δ : (0, 1] → ℕ` is non-increasing. -/
theorem FuzzyLabeling.dimensionProfile_antitone [FiniteDimensional 𝕜 V] (μ : FuzzyLabeling X) :
    Antitone μ.dimensionProfile :=
  fun _ _ hle ↦ Submodule.finrank_mono (μ.tailSubspace_antitone hle)

/-- Every value of `μ.dimensionProfile` is bounded above by `Module.finrank 𝕜 V`. -/
lemma FuzzyLabeling.dimensionProfile_le_finrank [FiniteDimensional 𝕜 V] (μ : FuzzyLabeling X)
    (α : Set.Ioc (0 : ℝ) 1) :
    μ.dimensionProfile α ≤ Module.finrank 𝕜 V :=
  Submodule.finrank_le (μ.tailSubspace α)

/-- **Proposition 4.1 (3a)**: When `V` is finite-dimensional, `μ.dimensionProfile` assumes only
finitely many values. -/
theorem FuzzyLabeling.finite_range_dimensionProfile [FiniteDimensional 𝕜 V]
    (μ : FuzzyLabeling X) :
    (Set.range μ.dimensionProfile).Finite := by
  refine (Set.finite_Iic (Module.finrank 𝕜 V)).subset ?_
  rintro _ ⟨α, rfl⟩
  exact μ.dimensionProfile_le_finrank α

private lemma exists_strictAnti_step_partition_aux :
    ∀ (k : ℕ) (a b : ℝ) (_hab : a < b) (f : ℝ → ℕ) (d : ℕ),
      AntitoneOn f (Set.Ioo a b) →
      (∀ x ∈ Set.Ioo a b, d ≤ f x) →
      (∀ x ∈ Set.Ioo a b, f x ≤ d + k) →
      (∃ x₀ ∈ Set.Ioo a b, f x₀ = d) →
      ∃ (m : ℕ) (p : Fin (m + 2) → ℝ),
        p 0 = b ∧ p (Fin.last (m + 1)) = a ∧ StrictAnti p ∧
        (∀ i : Fin (m + 1), ∀ x ∈ Set.Ioo (p i.succ) (p i.castSucc),
          ∀ y ∈ Set.Ioo (p i.succ) (p i.castSucc), f x = f y) ∧
        (∀ i : Fin m, ∀ x ∈ Set.Ioo (p i.succ.succ) (p i.succ.castSucc),
          ∀ y ∈ Set.Ioo (p i.succ.castSucc) (p i.castSucc.castSucc), f y < f x)
  | 0, a, b, hab, f, d, _, hmin, hmax, _ => by
    refine ⟨0, ![b, a], rfl, rfl, ?_, ?_, fun i ↦ Fin.elim0 i⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simpa using hab
      · exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      · exact (lt_irrefl _ hij).elim
    · intro i x hx y hy
      fin_cases i
      change x ∈ Set.Ioo a b at hx
      change y ∈ Set.Ioo a b at hy
      have hx_eq : f x = d := le_antisymm (by simpa using hmax x hx) (hmin x hx)
      have hy_eq : f y = d := le_antisymm (by simpa using hmax y hy) (hmin y hy)
      exact hx_eq.trans hy_eq.symm
  | k + 1, a, b, _hab, f, d, hant, hmin, hmax, ⟨x₀, hx₀, hfx₀⟩ => by
    let S : Set ℝ := {t : ℝ | t ∈ Set.Ioo a b ∧ f t = d}
    have hS_ne : S.Nonempty := ⟨x₀, hx₀, hfx₀⟩
    have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1.le⟩
    let c : ℝ := sInf S
    have hac : a ≤ c := le_csInf hS_ne fun _ ht ↦ ht.1.1.le
    have hcx₀ : c ≤ x₀ := csInf_le hS_bdd ⟨hx₀, hfx₀⟩
    have hcb : c < b := lt_of_le_of_lt hcx₀ hx₀.2
    rcases eq_or_lt_of_le hac with hac_eq | hac_lt
    · refine ⟨0, ![b, c], rfl, hac_eq.symm, ?_, ?_, fun i ↦ Fin.elim0 i⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (lt_irrefl _ hij).elim
        · simpa using hcb
        · exact (not_lt_of_ge (Fin.zero_le _) hij).elim
        · exact (lt_irrefl _ hij).elim
      · intro i x hx y hy
        fin_cases i
        change x ∈ Set.Ioo c b at hx
        change y ∈ Set.Ioo c b at hy
        obtain ⟨sx, hsx, hsx_lt⟩ := exists_lt_of_csInf_lt hS_ne hx.1
        obtain ⟨sy, hsy, hsy_lt⟩ := exists_lt_of_csInf_lt hS_ne hy.1
        have hx_cb : x ∈ Set.Ioo a b := ⟨hac_eq ▸ hx.1, hx.2⟩
        have hy_cb : y ∈ Set.Ioo a b := ⟨hac_eq ▸ hy.1, hy.2⟩
        have hx_eq : f x = d := le_antisymm
          ((hant hsx.1 hx_cb hsx_lt.le).trans hsx.2.le) (hmin x hx_cb)
        have hy_eq : f y = d := le_antisymm
          ((hant hsy.1 hy_cb hsy_lt.le).trans hsy.2.le) (hmin y hy_cb)
        exact hx_eq.trans hy_eq.symm
    · have hcb_const : ∀ x ∈ Set.Ioo c b, f x = d := by
        intro x hx
        obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hx.1
        have hx_ab : x ∈ Set.Ioo a b := ⟨hac_lt.trans hx.1, hx.2⟩
        exact le_antisymm ((hant hs.1 hx_ab hs_lt.le).trans hs.2.le) (hmin x hx_ab)
      have hac_gt : ∀ x ∈ Set.Ioo a c, d + 1 ≤ f x := by
        intro x hx
        have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans hcb⟩
        have hne : f x ≠ d := by
          intro hfd
          exact not_le.mpr hx.2 (csInf_le hS_bdd ⟨hx_ab, hfd⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin x hx_ab) (Ne.symm hne))
      have hant_ac : AntitoneOn f (Set.Ioo a c) :=
        hant.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hcb⟩
      let x₁ : ℝ := (a + c) / 2
      have hx₁ : x₁ ∈ Set.Ioo a c := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
      let T : Set ℕ := f '' Set.Ioo a c
      have hT_ne : T.Nonempty := ⟨f x₁, x₁, hx₁, rfl⟩
      let d' : ℕ := sInf T
      obtain ⟨x₁', hx₁', hfx₁'⟩ := Nat.sInf_mem hT_ne
      have hd'_le : ∀ x ∈ Set.Ioo a c, d' ≤ f x := fun x hx ↦ Nat.sInf_le ⟨x, hx, rfl⟩
      have hd_lt_d' : d + 1 ≤ d' := by
        have h1 : d + 1 ≤ f x₁' := hac_gt x₁' hx₁'
        have h2 : f x₁' = d' := hfx₁'
        omega
      have hd'_max : ∀ x ∈ Set.Ioo a c, f x ≤ d' + k := by
        intro x hx
        have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans hcb⟩
        have h1 : f x ≤ d + (k + 1) := hmax x hx_ab
        omega
      obtain ⟨m', p', hp'0, hp'last, hp'_anti, hp'_const, hp'_jump⟩ :=
        exists_strictAnti_step_partition_aux k a c hac_lt f d' hant_ac hd'_le hd'_max
          ⟨x₁', hx₁', hfx₁'⟩
      refine ⟨m' + 1, Fin.cons b p', rfl, ?_, ?_, ?_, ?_⟩
      · simpa using hp'last
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hj'0 : p' j' ≤ p' 0 := hp'_anti.antitone (Fin.zero_le j')
            exact lt_of_le_of_lt (hp'0 ▸ hj'0) hcb
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j' =>
            simp only [Fin.cons_succ]
            exact hp'_anti (Fin.succ_lt_succ_iff.mp hij)
      · intro i x hx y hy
        cases i using Fin.cases with
        | zero =>
          change x ∈ Set.Ioo (p' 0) b at hx
          change y ∈ Set.Ioo (p' 0) b at hy
          rw [hp'0] at hx hy
          exact (hcb_const x hx).trans (hcb_const y hy).symm
        | succ j =>
          exact hp'_const j x hx y hy
      · intro i x hx y hy
        cases i using Fin.cases with
        | zero =>
          change x ∈ Set.Ioo (p' 1) (p' 0) at hx
          change y ∈ Set.Ioo (p' 0) b at hy
          rw [hp'0] at hx hy
          have hx_ac : x ∈ Set.Ioo a c := by
            have hp'1 : a ≤ p' 1 := hp'last ▸ hp'_anti.antitone (Fin.le_last 1)
            exact ⟨hp'1.trans_lt hx.1, hx.2⟩
          rw [hcb_const y hy]
          exact lt_of_lt_of_le (Nat.lt_succ_self d) (hac_gt x hx_ac)
        | succ j =>
          exact hp'_jump j x hx y hy

/-- **Proposition 4.1 (3b)** (repaired on finite-dimensional ambient space `V` and open
subintervals): When `V` is finite-dimensional, there exist `m : ℕ` and numbers
`1 = α_0 > α_1 > ⋯ > α_m > α_{m+1} = 0` such that `μ.dimensionProfile` is constant on every open
interval `(α_{i+1}, α_i)` (`i : Fin (m + 1)`) and strictly decreases across each interior critical
level `α_1, …, α_m`. -/
theorem FuzzyLabeling.exists_finite_stratification_dimensionProfile [FiniteDimensional 𝕜 V]
    (μ : FuzzyLabeling X) :
    ∃ (m : ℕ) (α : Fin (m + 2) → ℝ),
      α 0 = 1 ∧ α (Fin.last (m + 1)) = 0 ∧ StrictAnti α ∧
      (∀ i : Fin (m + 1),
        ∀ (x y : Set.Ioc (0 : ℝ) 1),
          x.1 ∈ Set.Ioo (α i.succ) (α i.castSucc) →
          y.1 ∈ Set.Ioo (α i.succ) (α i.castSucc) →
          μ.dimensionProfile x = μ.dimensionProfile y) ∧
      (∀ i : Fin m,
        ∀ (x y : Set.Ioc (0 : ℝ) 1),
          x.1 ∈ Set.Ioo (α i.succ.succ) (α i.succ.castSucc) →
          y.1 ∈ Set.Ioo (α i.succ.castSucc) (α i.castSucc.castSucc) →
          μ.dimensionProfile y < μ.dimensionProfile x) := by
  classical
  let f : ℝ → ℕ := fun t ↦ if ht : t ∈ Set.Ioc (0 : ℝ) 1 then μ.dimensionProfile ⟨t, ht⟩ else 0
  have hf_eq : ∀ (x : Set.Ioc (0 : ℝ) 1), f x.1 = μ.dimensionProfile x := by
    intro x
    have hx : x.1 ∈ Set.Ioc (0 : ℝ) 1 := x.2
    dsimp only [f]
    split_ifs
    rfl
  have hant : AntitoneOn f (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
    dsimp only [f]
    split_ifs
    exact μ.dimensionProfile_antitone hxy
  let T : Set ℕ := f '' Set.Ioo (0 : ℝ) 1
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hT_ne : T.Nonempty := ⟨f (1 / 2), 1 / 2, hhalf, rfl⟩
  let d : ℕ := sInf T
  obtain ⟨x₀, hx₀, hfx₀⟩ := Nat.sInf_mem hT_ne
  have hd_min : ∀ x ∈ Set.Ioo (0 : ℝ) 1, d ≤ f x := fun x hx ↦ Nat.sInf_le ⟨x, hx, rfl⟩
  have hd_max : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ≤ d + Module.finrank 𝕜 V := by
    intro x hx
    have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    dsimp only [f]
    split_ifs
    exact (μ.dimensionProfile_le_finrank ⟨x, hx'⟩).trans (Nat.le_add_left _ _)
  obtain ⟨m, α, hα0, hαlast, hα_anti, hconst, hjump⟩ :=
    exists_strictAnti_step_partition_aux (Module.finrank 𝕜 V) 0 1 zero_lt_one f d
      hant hd_min hd_max ⟨x₀, hx₀, hfx₀⟩
  refine ⟨m, α, hα0, hαlast, hα_anti, ?_, ?_⟩
  · intro i x y hx hy
    rw [← hf_eq x, ← hf_eq y]
    exact hconst i x.1 hx y.1 hy
  · intro i x y hx hy
    rw [← hf_eq x, ← hf_eq y]
    exact hjump i x.1 hx y.1 hy

end DimensionProfile

section ReparameterizationAndPersistence

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {X : Submodule 𝕜 V}

/-- Every order isomorphism `g : (0, 1] ≃o (0, 1]` fixes `posUnitOne = 1`. -/
theorem orderIso_posUnitOne (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) :
    g posUnitOne = posUnitOne := by
  refine le_antisymm (le_posUnitOne _) ?_
  obtain ⟨t, ht⟩ := g.surjective posUnitOne
  calc
    posUnitOne = g t := ht.symm
    _ ≤ g posUnitOne := g.monotone (le_posUnitOne t)

/-- Reparameterization of a fuzzy labeling `μ` along a strictly increasing bijection
`g : (0, 1] ≃o (0, 1]`. -/
@[expose] def FuzzyLabeling.reparamOrderIso (μ : FuzzyLabeling X)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) : FuzzyLabeling X :=
  μ.reparam g (orderIso_posUnitOne g)

/-- Evaluation of `FuzzyLabeling.reparamOrderIso`. -/
@[simp, grind =] lemma FuzzyLabeling.reparamOrderIso_apply (μ : FuzzyLabeling X)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) (t : Set.Ioc (0 : ℝ) 1) (x : X) :
    μ.reparamOrderIso g t x = μ (g t) x := rfl

/-- Reparameterization of a single fuzzy vector `fv` along a strictly increasing bijection
`g : (0, 1] ≃o (0, 1]`. -/
@[expose] def FuzzyVector.reparamOrderIso (fv : FuzzyVector V)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) : FuzzyVector V where
  rep t := fv (g t)
  crisp := fv.crisp
  rep_one := by rw [orderIso_posUnitOne g, fv.rep_one]

omit [AddCommGroup V] in
/-- Evaluation of `FuzzyVector.reparamOrderIso`. -/
@[simp, grind =] lemma FuzzyVector.reparamOrderIso_apply (fv : FuzzyVector V)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) (t : Set.Ioc (0 : ℝ) 1) :
    fv.reparamOrderIso g t = fv (g t) := rfl

/-- **Proposition 4.2 (single-vector version)**: For any fuzzy vector `fv` and order isomorphism
`g : (0, 1] ≃o (0, 1]`, the tail subspaces satisfy
`(fv.reparamOrderIso g).vectorTailSubspace 𝕜 α = fv.vectorTailSubspace 𝕜 (g α)`. -/
theorem FuzzyVector.vectorTailSubspace_reparamOrderIso (fv : FuzzyVector V)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) :
    (fv.reparamOrderIso g).vectorTailSubspace 𝕜 α = fv.vectorTailSubspace 𝕜 (g α) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨t, hαt, rfl⟩
    exact ⟨g t, g.monotone hαt, rfl⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨β, hgβ, rfl⟩
    refine ⟨g.symm β, ?_, ?_⟩
    · rw [← g.symm_apply_apply α]
      exact g.symm.monotone hgβ
    · simp

/-- **Proposition 4.2 (1)**: For any fuzzy labeling `μ` and order isomorphism
`g : (0, 1] ≃o (0, 1]`, the reparameterized tail space `Ỹ_α` equals `X̃_{g(α)}`. -/
theorem FuzzyLabeling.tailSubspace_reparamOrderIso (μ : FuzzyLabeling X)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) :
    (μ.reparamOrderIso g).tailSubspace α = μ.tailSubspace (g α) := by
  apply le_antisymm
  · rw [FuzzyLabeling.tailSubspace_def, FuzzyLabeling.tailSubspace_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨t, x, hαt, rfl⟩
    exact ⟨g t, x, g.monotone hαt, rfl⟩
  · rw [FuzzyLabeling.tailSubspace_def, FuzzyLabeling.tailSubspace_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨β, x, hgβ, rfl⟩
    refine ⟨g.symm β, x, ?_, ?_⟩
    · rw [← g.symm_apply_apply α]
      exact g.symm.monotone hgβ
    · simp

/-- **Proposition 4.2 (2)**: The collection of all tail spaces `{Ỹ_α : α ∈ (0, 1]}` coincides
with `{X̃_α : α ∈ (0, 1]}`. -/
theorem FuzzyLabeling.range_tailSubspace_reparamOrderIso (μ : FuzzyLabeling X)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) :
    Set.range (μ.reparamOrderIso g).tailSubspace = Set.range μ.tailSubspace := by
  ext W
  simp only [Set.mem_range, FuzzyLabeling.tailSubspace_reparamOrderIso]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨g α, hα⟩, fun ⟨β, hβ⟩ ↦ ⟨g.symm β, by simpa using hβ⟩⟩

/-- **Corollary 4.1 (1)**: Under a strictly increasing bijection `g : (0, 1] ≃o (0, 1]`,
`δ_Y(α) = δ_X(g(α))` for all `α ∈ (0, 1]`. -/
theorem FuzzyLabeling.dimensionProfile_reparamOrderIso
    (μ : FuzzyLabeling X) (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1)
    (α : Set.Ioc (0 : ℝ) 1) :
    (μ.reparamOrderIso g).dimensionProfile α = μ.dimensionProfile (g α) := by
  rw [FuzzyLabeling.dimensionProfile_def, FuzzyLabeling.dimensionProfile_def,
    μ.tailSubspace_reparamOrderIso g α]

/-- **Corollary 4.1 (2)**: The set of attained dimensions is preserved under monotone
reparameterization. -/
theorem FuzzyLabeling.range_dimensionProfile_reparamOrderIso
    (μ : FuzzyLabeling X) (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1) :
    Set.range (μ.reparamOrderIso g).dimensionProfile = Set.range μ.dimensionProfile := by
  ext d
  simp only [Set.mem_range, FuzzyLabeling.dimensionProfile_reparamOrderIso]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨g α, hα⟩, fun ⟨β, hβ⟩ ↦ ⟨g.symm β, by simpa using hβ⟩⟩

/-- A level `t ∈ (0, 1]` is a jump level of `f : (0, 1] → ℕ` if `f` is not locally constant at `t`
(i.e. every `ε`-neighborhood of `t` in `(0, 1]` contains a level `s` with `f s ≠ f t`). -/
@[expose] def IsJumpLevel (f : Set.Ioc (0 : ℝ) 1 → ℕ) (t : Set.Ioc (0 : ℝ) 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set.Ioc (0 : ℝ) 1, |s.1 - t.1| < ε ∧ f s ≠ f t

/-- Definitional characterization of `IsJumpLevel`. -/
@[simp, grind =] lemma isJumpLevel_iff (f : Set.Ioc (0 : ℝ) 1 → ℕ) (t : Set.Ioc (0 : ℝ) 1) :
    IsJumpLevel f t ↔
      ∀ ε : ℝ, 0 < ε → ∃ s : Set.Ioc (0 : ℝ) 1, |s.1 - t.1| < ε ∧ f s ≠ f t :=
  Iff.rfl

private lemma orderIso_posUnit_continuousAt (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1)
    (t : Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set.Ioc (0 : ℝ) 1, |s.1 - t.1| < δ → |(g s).1 - (g t).1| < ε := by
  by_cases htop : (g t).1 + ε / 2 ≤ 1
  · let u₂ : Set.Ioc (0 : ℝ) 1 := ⟨(g t).1 + ε / 2, by linarith [(g t).2.1], htop⟩
    have htu₂ : t < g.symm u₂ := by
      rw [← g.symm_apply_apply t]
      exact g.symm.strictMono (show (g t).1 < u₂.1 from by dsimp [u₂]; linarith)
    by_cases hbot : 0 < (g t).1 - ε / 2
    · let u₁ : Set.Ioc (0 : ℝ) 1 := ⟨(g t).1 - ε / 2, hbot, by linarith [(g t).2.2]⟩
      have hu₁t : g.symm u₁ < t := by
        rw [← g.symm_apply_apply t]
        exact g.symm.strictMono (show u₁.1 < (g t).1 from by dsimp [u₁]; linarith)
      refine ⟨min ((g.symm u₂).1 - t.1) (t.1 - (g.symm u₁).1),
        lt_min (sub_pos.mpr htu₂) (sub_pos.mpr hu₁t), fun s hs ↦ ?_⟩
      have hmin1 := min_le_right ((g.symm u₂).1 - t.1) (t.1 - (g.symm u₁).1)
      have hmin2 := min_le_left ((g.symm u₂).1 - t.1) (t.1 - (g.symm u₁).1)
      have hs1 : g.symm u₁ < s :=
        show (g.symm u₁).1 < s.1 from by linarith [(abs_lt.mp hs).1, hmin1]
      have hs2 : s < g.symm u₂ :=
        show s.1 < (g.symm u₂).1 from by linarith [(abs_lt.mp hs).2, hmin2]
      have hg1 : u₁ < g s := by simpa using g.strictMono hs1
      have hg2 : g s < u₂ := by simpa using g.strictMono hs2
      have hg1_val : (g t).1 - ε / 2 < (g s).1 := hg1
      have hg2_val : (g s).1 < (g t).1 + ε / 2 := hg2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨(g.symm u₂).1 - t.1, sub_pos.mpr htu₂, fun s hs ↦ ?_⟩
      have hs2 : s < g.symm u₂ := show s.1 < (g.symm u₂).1 from by linarith [(abs_lt.mp hs).2]
      have hg2 : g s < u₂ := by simpa using g.strictMono hs2
      have hg2_val : (g s).1 < (g t).1 + ε / 2 := hg2
      rw [abs_lt]
      exact ⟨by linarith [(g s).2.1, not_lt.mp hbot], by linarith⟩
  · by_cases hbot : 0 < (g t).1 - ε / 2
    · let u₁ : Set.Ioc (0 : ℝ) 1 := ⟨(g t).1 - ε / 2, hbot, by linarith [(g t).2.2]⟩
      have hu₁t : g.symm u₁ < t := by
        rw [← g.symm_apply_apply t]
        exact g.symm.strictMono (show u₁.1 < (g t).1 from by dsimp [u₁]; linarith)
      refine ⟨t.1 - (g.symm u₁).1, sub_pos.mpr hu₁t, fun s hs ↦ ?_⟩
      have hs1 : g.symm u₁ < s := show (g.symm u₁).1 < s.1 from by linarith [(abs_lt.mp hs).1]
      have hg1 : u₁ < g s := by simpa using g.strictMono hs1
      have hg1_val : (g t).1 - ε / 2 < (g s).1 := hg1
      rw [abs_lt]
      exact ⟨by linarith, by linarith [(g s).2.2, not_le.mp htop]⟩
    · refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [(g s).2.1, not_lt.mp hbot], by linarith [(g s).2.2, not_le.mp htop]⟩

/-- **Corollary 4.1 (3)**: A level `t ∈ (0, 1]` is a jump level of
`(μ.reparamOrderIso g).dimensionProfile` if and only if `g t` is a jump level of
`μ.dimensionProfile` (equivalently, jump levels `α` of `μ.dimensionProfile` correspond to
`g⁻¹(α)`). -/
theorem FuzzyLabeling.isJumpLevel_reparamOrderIso_iff
    (μ : FuzzyLabeling X) (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1)
    (t : Set.Ioc (0 : ℝ) 1) :
    IsJumpLevel (μ.reparamOrderIso g).dimensionProfile t ↔
      IsJumpLevel μ.dimensionProfile (g t) := by
  refine ⟨fun ht ε hε ↦ ?_, fun hgt ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hcont⟩ := orderIso_posUnit_continuousAt g t hε
    obtain ⟨s, hsδ, hne⟩ := ht δ hδ
    refine ⟨g s, hcont s hsδ, ?_⟩
    simpa [FuzzyLabeling.dimensionProfile_reparamOrderIso] using hne
  · obtain ⟨δ, hδ, hcont⟩ := orderIso_posUnit_continuousAt g.symm (g t) hε
    obtain ⟨u, huδ, hne⟩ := hgt δ hδ
    refine ⟨g.symm u, ?_, ?_⟩
    · simpa using hcont u huδ
    · simpa [FuzzyLabeling.dimensionProfile_reparamOrderIso] using hne

/-- **Proposition 4.3 (1)**: For the induced membership function `ν = μ.inducedLubczonok`,
`ν (a • v) = ν v` for every `v : V` and every nonzero scalar `a : 𝕜`. -/
theorem FuzzyLabeling.inducedLubczonok_smul_eq (μ : FuzzyLabeling X) (v : V) {a : 𝕜}
    (ha : a ≠ 0) :
    μ.inducedLubczonok (a • v) = μ.inducedLubczonok v := by
  have hset :
      {α : Set.Ioc (0 : ℝ) 1 | a • v ∈ μ.tailSubspace α} =
        {α : Set.Ioc (0 : ℝ) 1 | v ∈ μ.tailSubspace α} := by
    ext α
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hav ↦ ?_, fun hv ↦ (μ.tailSubspace α).smul_mem a hv⟩
    simpa [inv_smul_smul₀ ha] using (μ.tailSubspace α).smul_mem a⁻¹ hav
  simp [FuzzyLabeling.inducedLubczonok_apply, hset]

/-- **Proposition 4.3 (2)**: The induced membership function satisfies `μ.inducedLubczonok 0 = 1`.
-/
theorem FuzzyLabeling.inducedLubczonok_zero (μ : FuzzyLabeling X) :
    μ.inducedLubczonok 0 = 1 :=
  sSupPosUnit_eq_one_of_posUnitOne_mem (by simp)

/-- **Theorem 4.2 (1)**: If two fuzzy labelings `μ₁` on `X₁` and `μ₂` on `X₂` satisfy
`μ₂.tailSubspace α = μ₁.tailSubspace (g α)` for all `α ∈ (0, 1]` under an order isomorphism
`g : (0, 1] ≃o (0, 1]`, then `μ₂.dimensionProfile = μ₁.dimensionProfile ∘ g`. -/
theorem FuzzyLabeling.dimensionProfile_eq_comp_of_tailSubspace_eq
    {X₁ X₂ : Submodule 𝕜 V} (μ₁ : FuzzyLabeling X₁) (μ₂ : FuzzyLabeling X₂)
    (g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1)
    (heq : ∀ α : Set.Ioc (0 : ℝ) 1, μ₂.tailSubspace α = μ₁.tailSubspace (g α)) :
    μ₂.dimensionProfile = μ₁.dimensionProfile ∘ g := by
  ext α
  rw [Function.comp_apply, FuzzyLabeling.dimensionProfile_def,
    FuzzyLabeling.dimensionProfile_def, heq α]

/-- **Theorem 4.2 (2)**: If there exists no order isomorphism `g : (0, 1] ≃o (0, 1]` such that
`μ₂.dimensionProfile = μ₁.dimensionProfile ∘ g`, then there exists no order isomorphism
`g : (0, 1] ≃o (0, 1]` satisfying `∀ α, μ₂.tailSubspace α = μ₁.tailSubspace (g α)`. -/
theorem FuzzyLabeling.not_exists_reparam_tailSubspace_of_not_exists_reparam_dimensionProfile
    {X₁ X₂ : Submodule 𝕜 V}
    (μ₁ : FuzzyLabeling X₁) (μ₂ : FuzzyLabeling X₂)
    (hno : ¬ ∃ g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1,
      μ₂.dimensionProfile = μ₁.dimensionProfile ∘ g) :
    ¬ ∃ g : Set.Ioc (0 : ℝ) 1 ≃o Set.Ioc (0 : ℝ) 1,
      ∀ α : Set.Ioc (0 : ℝ) 1, μ₂.tailSubspace α = μ₁.tailSubspace (g α) := by
  rintro ⟨g, hg⟩
  exact hno ⟨g, μ₁.dimensionProfile_eq_comp_of_tailSubspace_eq μ₂ g hg⟩

end ReparameterizationAndPersistence

section Proposition41Counterexamples

open Polynomial

/-- Counterexample 1 to literal `Proposition 4.1`: in the infinite-dimensional polynomial space
`V = ℝ[X]` with the 1-dimensional subspace `X = ℝ · 1`, the fuzzy labeling
`μ(α, c · 1) = c · X^{⌊1/α⌋ - 1}` has finite-dimensional tail spaces `X̃_α` at every level
`α ∈ (0, 1]`, yet `α ↦ dim(X̃_α)` assumes infinitely many values. -/
theorem exists_counterexample_dimProfile_infinite_ambient :
    ∃ (X : Submodule ℝ (Polynomial ℝ)) (μ : FuzzyLabeling X),
      Module.finrank ℝ X = 1 ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, FiniteDimensional ℝ (μ.tailSubspace α)) ∧
      Set.Infinite (Set.range fun α : Set.Ioc (0 : ℝ) 1 ↦
        Module.finrank ℝ (μ.tailSubspace α)) := by
  classical
  let X : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ {(1 : Polynomial ℝ)}
  have hfinX : Module.finrank ℝ X = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : Polynomial ℝ) ≠ 0)
  let μ : FuzzyLabeling X :=
    { label := fun α x ↦ (x.1.coeff 0) • (Polynomial.X ^ (Nat.floor (1 / α.1) - 1))
      label_one := fun x ↦ by
        have hfl : Nat.floor (1 / posUnitOne.1) - 1 = 0 := by
          have : 1 / posUnitOne.1 = 1 := by simp [val_posUnitOne]
          rw [this]; norm_num
        rw [hfl, pow_zero]
        have hx' : x.1 ∈ Submodule.span ℝ {(1 : Polynomial ℝ)} := x.2
        rw [Submodule.mem_span_singleton] at hx'
        obtain ⟨c, hc⟩ := hx'
        rw [← hc]
        simp }
  have hspan_eq : ∀ α : Set.Ioc (0 : ℝ) 1,
      μ.tailSubspace α =
        Submodule.span ℝ ((fun n : ℕ ↦ (Polynomial.X : Polynomial ℝ) ^ n) ''
          Set.Iic (Nat.floor (1 / α.1) - 1)) := by
    intro α
    apply le_antisymm
    · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
      rintro _ ⟨β, x, hαβ, rfl⟩
      dsimp only [μ]
      refine Submodule.smul_mem _ (x.1.coeff 0) (Submodule.subset_span ?_)
      refine ⟨Nat.floor (1 / β.1) - 1, ?_, rfl⟩
      exact Nat.sub_le_sub_right (Nat.floor_mono (one_div_le_one_div_of_le α.2.1 hαβ)) 1
    · rw [Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      rw [Set.mem_Iic] at hn
      have h1_mem : (1 : Polynomial ℝ) ∈ X := Submodule.subset_span (Set.mem_singleton 1)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hdiv_le1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (le_of_lt hn1_pos)
      have hα_le : α.1 ≤ 1 / ((n : ℝ) + 1) := by
        have hfl_ge1 : 1 ≤ Nat.floor (1 / α.1) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact one_le_one_div α.2.1 α.2.2)
        have hn_lt : n + 1 ≤ Nat.floor (1 / α.1) := by omega
        have hn_real : ((n + 1 : ℕ) : ℝ) ≤ (Nat.floor (1 / α.1) : ℝ) := Nat.cast_le.mpr hn_lt
        have hfl_le : (Nat.floor (1 / α.1) : ℝ) ≤ 1 / α.1 :=
          Nat.floor_le (div_nonneg zero_le_one (le_of_lt α.2.1))
        have h1 : (n : ℝ) + 1 ≤ 1 / α.1 := by push_cast at hn_real; linarith
        rw [le_div_iff₀ α.2.1] at h1
        rw [le_div_iff₀ hn1_pos]
        linarith
      let β : Set.Ioc (0 : ℝ) 1 := ⟨1 / ((n : ℝ) + 1), hdiv_pos, hdiv_le1⟩
      have hfl : Nat.floor (1 / β.1) - 1 = n := by
        have h1 : 1 / β.1 = ((n + 1 : ℕ) : ℝ) := by
          dsimp [β]; rw [one_div_one_div]; push_cast; ring
        rw [h1, Nat.floor_natCast]
        omega
      refine Submodule.subset_span ?_
      refine ⟨β, ⟨1, h1_mem⟩, hα_le, ?_⟩
      dsimp only [μ]
      rw [hfl]
      simp
  refine ⟨X, μ, hfinX, ?_, ?_⟩
  · intro α
    rw [hspan_eq α]
    exact FiniteDimensional.span_of_finite ℝ
      ((Set.finite_Iic (Nat.floor (1 / α.1) - 1)).image _)
  · have hval : ∀ k : ℕ,
        Module.finrank ℝ (μ.tailSubspace ⟨1 / ((k : ℝ) + 1), by positivity,
          div_le_one_of_le₀ (by linarith) (by positivity)⟩) = k + 1 := by
      intro k
      let αk : Set.Ioc (0 : ℝ) 1 := ⟨1 / ((k : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have hfl : Nat.floor (1 / αk.1) - 1 = k := by
        have h1 : 1 / αk.1 = ((k + 1 : ℕ) : ℝ) := by
          dsimp [αk]; rw [one_div_one_div]; push_cast; ring
        rw [h1, Nat.floor_natCast]
        omega
      rw [hspan_eq αk, hfl]
      have himg : ((fun n : ℕ ↦ (Polynomial.X : Polynomial ℝ) ^ n) '' Set.Iic k) =
          Set.range (fun i : Fin (k + 1) ↦ (Polynomial.X : Polynomial ℝ) ^ (i : ℕ)) := by
        ext p
        simp only [Set.mem_image, Set.mem_Iic, Set.mem_range]
        refine ⟨fun ⟨n, hn, hp⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, hp⟩,
          fun ⟨i, hp⟩ ↦ ⟨i.1, Nat.le_of_lt_succ i.2, hp⟩⟩
      rw [himg]
      have hli : LinearIndependent ℝ
          (fun i : Fin (k + 1) ↦ (Polynomial.X : Polynomial ℝ) ^ (i : ℕ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hcoeff := congr_arg (Polynomial.lcoeff ℝ (i : ℕ)) hg
        rw [map_sum, map_zero] at hcoeff
        simp only [LinearMap.map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
          Fin.val_inj, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
        simpa using hcoeff
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    intro hfin
    have hsub : Set.range (fun k : ℕ ↦ k + 1) ⊆
        Set.range (fun α : Set.Ioc (0 : ℝ) 1 ↦ Module.finrank ℝ (μ.tailSubspace α)) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨_, hval k⟩
    exact ((Set.infinite_range_of_injective (fun _ _ h ↦ Nat.succ.inj h)).mono hsub) hfin

/-- Counterexample 2 to literal `Proposition 4.1`: even in `V = EuclideanSpace ℝ (Fin 2)` with
`dim X = 1`, the dimension profile `δ(α) = 1` for `α ∈ [1/2, 1]` and `δ(α) = 2` for `α ∈ (0, 1/2)`
cannot be stratified into half-open intervals `(α_i, α_{i-1}]` on each of which `δ` is constant
while jumping at `α_1, …, α_m`. -/
theorem exists_counterexample_dimProfile_halfOpen_Ioc :
    ∃ (X : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (μ : FuzzyLabeling X),
      Module.finrank ℝ X = 1 ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, 1 / 2 ≤ α.1 → μ.dimensionProfile α = 1) ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, α.1 < 1 / 2 → μ.dimensionProfile α = 2) ∧
      ¬ ∃ (m : ℕ) (α : Fin (m + 1) → Set.Ioc (0 : ℝ) 1),
        α 0 = posUnitOne ∧ StrictAnti α ∧
        (∀ i : Fin m,
          ∀ (x y : Set.Ioc (0 : ℝ) 1),
            x ∈ Set.Ioc (α i.succ) (α i.castSucc) →
            y ∈ Set.Ioc (α i.succ) (α i.castSucc) →
            μ.dimensionProfile x = μ.dimensionProfile y) ∧
        (∀ (x y : Set.Ioc (0 : ℝ) 1),
          x ≤ α (Fin.last m) → y ≤ α (Fin.last m) →
          μ.dimensionProfile x = μ.dimensionProfile y) ∧
        (∀ i : Fin m, μ.dimensionProfile (α i.succ) ≠ μ.dimensionProfile (α i.castSucc)) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp (0 : Fin 2)) h
    simp [e₀] at h0
  let X : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have hfinX : Module.finrank ℝ X = 1 := finrank_span_singleton he₀
  let μ : FuzzyLabeling X :=
    { label := fun α x ↦
        if (1 / 2 : ℝ) ≤ α.1 then x.1 else (x.1.ofLp (0 : Fin 2)) • (e₀ + e₁)
      label_one := fun x ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · exfalso; exact h (by norm_num [val_posUnitOne]) }
  have hge_half : ∀ α : Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ α.1 → μ.tailSubspace α = X := by
    intro α hα
    apply le_antisymm
    · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
      rintro _ ⟨β, x, hαβ, rfl⟩
      have hβ : (1 / 2 : ℝ) ≤ β.1 := hα.trans hαβ
      dsimp only [μ]
      split_ifs
      exact x.2
    · exact le_trans (le_of_eq μ.tailSubspace_one_eq.symm)
        (μ.tailSubspace_antitone (le_posUnitOne α))
  have hlt_half : ∀ α : Set.Ioc (0 : ℝ) 1, α.1 < (1 / 2 : ℝ) → μ.tailSubspace α = ⊤ := by
    intro α hα
    rw [eq_top_iff]
    intro v _
    have he₀_mem_X : e₀ ∈ X := Submodule.subset_span (Set.mem_singleton e₀)
    have he₀_tail : e₀ ∈ μ.tailSubspace α := by
      refine Submodule.subset_span ?_
      refine ⟨posUnitOne, ⟨e₀, he₀_mem_X⟩, le_posUnitOne α, ?_⟩
      dsimp only [μ]
      split_ifs with h1
      · rfl
      · exfalso; exact h1 (by norm_num [val_posUnitOne])
    have hsum_tail : e₀ + e₁ ∈ μ.tailSubspace α := by
      refine Submodule.subset_span ?_
      refine ⟨α, ⟨e₀, he₀_mem_X⟩, le_rfl, ?_⟩
      dsimp only [μ]
      split_ifs with h2
      · exfalso; linarith
      · simp [e₀]
    have he₁_tail : e₁ ∈ μ.tailSubspace α := by
      simpa using (μ.tailSubspace α).sub_mem hsum_tail he₀_tail
    have hv_eq : v = (v.ofLp (0 : Fin 2)) • e₀ + (v.ofLp (1 : Fin 2)) • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hv_eq]
    exact (μ.tailSubspace α).add_mem
      ((μ.tailSubspace α).smul_mem _ he₀_tail)
      ((μ.tailSubspace α).smul_mem _ he₁_tail)
  have hdim_ge : ∀ α : Set.Ioc (0 : ℝ) 1, 1 / 2 ≤ α.1 → μ.dimensionProfile α = 1 := by
    intro α hα
    rw [FuzzyLabeling.dimensionProfile_def, hge_half α hα, hfinX]
  have hdim_lt : ∀ α : Set.Ioc (0 : ℝ) 1, α.1 < 1 / 2 → μ.dimensionProfile α = 2 := by
    intro α hα
    rw [FuzzyLabeling.dimensionProfile_def, hlt_half α hα, finrank_top]
    simp [EuclideanSpace]
  refine ⟨X, μ, hfinX, hdim_ge, hdim_lt, ?_⟩
  rintro ⟨m, α, hα0, hα_anti, hconst_ioc, hconst_bot, _⟩
  let half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : Set.Ioc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  by_cases hlast : (1 / 2 : ℝ) ≤ (α (Fin.last m)).1
  · have hq_le : quarter ≤ α (Fin.last m) :=
      Subtype.mk_le_mk.mpr (by linarith [show (quarter : ℝ) = 1 / 4 by rfl])
    have hh_le : half ≤ α (Fin.last m) := Subtype.mk_le_mk.mpr hlast
    have heq := hconst_bot quarter half hq_le hh_le
    rw [hdim_lt quarter (by norm_num [quarter]), hdim_ge half (by norm_num [half])] at heq
    omega
  · push Not at hlast
    have hex : ∃ i : Fin m, (α i.succ).1 < 1 / 2 ∧ (1 / 2 : ℝ) ≤ (α i.castSucc).1 := by
      have haux : ∀ k : ℕ, (hk : k ≤ m) → (α ⟨k, Nat.lt_succ_of_le hk⟩).1 < 1 / 2 →
          ∃ i : Fin m, (α i.succ).1 < 1 / 2 ∧ (1 / 2 : ℝ) ≤ (α i.castSucc).1 := by
        intro k
        induction k with
        | zero =>
          intro _ hlt0
          have h0 : (α ⟨0, Nat.zero_lt_succ m⟩) = α 0 := rfl
          rw [h0, hα0] at hlt0
          norm_num [val_posUnitOne] at hlt0
        | succ k ih =>
          intro hk hltk
          by_cases hk_prev : (α ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1 < 1 / 2
          · exact ih (Nat.le_of_succ_le hk) hk_prev
          · push Not at hk_prev
            refine ⟨⟨k, hk⟩, ?_, ?_⟩
            · exact hltk
            · exact hk_prev
      exact haux m le_rfl hlast
    obtain ⟨i, hi_lt, hi_ge⟩ := hex
    let mid : Set.Ioc (0 : ℝ) 1 :=
      ⟨((α i.succ).1 + 1 / 2) / 2,
        by linarith [(α i.succ).2.1],
        by linarith [(α i.castSucc).2.2, hi_ge]⟩
    have hmid_ioc : mid ∈ Set.Ioc (α i.succ) (α i.castSucc) :=
      ⟨show (α i.succ).1 < mid.1 from by dsimp only [mid]; linarith,
       show mid.1 ≤ (α i.castSucc).1 from by dsimp only [mid]; linarith⟩
    have hhalf_ioc : half ∈ Set.Ioc (α i.succ) (α i.castSucc) :=
      ⟨show (α i.succ).1 < half.1 from hi_lt,
       show half.1 ≤ (α i.castSucc).1 from hi_ge⟩
    have heq := hconst_ioc i mid half hmid_ioc hhalf_ioc
    rw [hdim_lt mid (show mid.1 < 1 / 2 from by dsimp only [mid]; linarith),
      hdim_ge half (by norm_num [half])] at heq
    omega

end Proposition41Counterexamples

end Papers.arxiv_2607_20563
