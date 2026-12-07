module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.ConvergentPuiseux
public import Papers.arxiv_2603_15532.DistantSliding
public import Papers.arxiv_2603_15532.NewtonSliding
public import Papers.arxiv_2603_15532.PuiseuxApprox
public import Papers.arxiv_2603_15532.SeparationExponent
public import Papers.arxiv_2603_15532.WeierstrassPrep
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Formula for the Separation Łojasiewicz Exponent

Formalizes the separation exponent formulas, generic parameter invariance, sliding-sequence
convergence, and equal-slope / unique-real-root lemma from Section 3 of Phi-Dung Hoang and
Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`), proved under standard Lean axioms:

1. **Arc separation exponent $\ell(\phi)$ and generic parameter invariance**:
   `arcSeparationExp`, `separationExpPlus`, `reflectY`, `separationExpMinus`,
   `badGenericCoeffs`, `genericSeparationParam`, `separationLojasiewiczPlus`, and
   `separationLojasiewiczMinus`, together with cofinite constancy of `separationExpPlus` outside
   `badGenericCoeffs`.
2. **Convergence of Newton–Puiseux sliding sequences**: `slidingLimit`,
   `IsSlidingSequence.exists_of_init`, and `IsSlidingSequence.isRootPuiseux_slidingLimit`.
3. **Single-branch root bound and equal-slope lemma**:
   `arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left`,
   `arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right`, and `lemma_claim1`.

## Main declarations

* `Papers.«arxiv-2603.15532».arcSeparationExp`
* `Papers.«arxiv-2603.15532».separationExpPlus`, `Papers.«arxiv-2603.15532».separationExpMinus`
* `Papers.«arxiv-2603.15532».badGenericCoeffs`, `Papers.«arxiv-2603.15532».genericSeparationParam`
* `Papers.«arxiv-2603.15532».separationLojasiewiczPlus`,
  `Papers.«arxiv-2603.15532».separationLojasiewiczMinus`
* `Papers.«arxiv-2603.15532».slidingLimit`,
  `Papers.«arxiv-2603.15532».IsSlidingSequence.exists_of_init`,
  `Papers.«arxiv-2603.15532».IsSlidingSequence.isRootPuiseux_slidingLimit`
* `Papers.«arxiv-2603.15532».lemma_claim1`

## Source correspondence

* `Separation_Loj_8.tex`, Section `\label{Section3}`
  (lines 271–360):
  - Eq. `\label{lphi-separation}`: `arcSeparationExp`.
  - Eq. `\label{L+_formula}`: `separationExpPlus`, `separationExpMinus`,
    `separationLojasiewiczPlus`, `separationLojasiewiczMinus`.
  - Lemma `\label{claim1}`: `lemma_claim1`.
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Arc Separation Exponent $\ell(\phi)$ and Generic Formulas $\mathscr{L}_+, \mathscr{L}_-$
-/

/-- Separation exponent
$\ell(\phi) := \frac{\min\{\mathrm{ord}\,d(\phi, R_f), \mathrm{ord}\,d(\phi, R_g)\}}
{\mathrm{ord}\,d(\phi, R_h)}$ along a Puiseux arc $\phi$. -/
noncomputable def arcSeparationExp (ϕ : PuiseuxSeries)
    (realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) : ℚ :=
  match min (orderDist ϕ realRoots_f) (orderDist ϕ realRoots_g), orderDist ϕ realRoots_h with
  | ⊤, _ => 1
  | _, ⊤ => 0
  | (num : ℚ), (den : ℚ) => if den = 0 then 0 else num / den

theorem arcSeparationExp_def (ϕ : PuiseuxSeries)
    (realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) :
    arcSeparationExp ϕ realRoots_f realRoots_g realRoots_h =
      match min (orderDist ϕ realRoots_f) (orderDist ϕ realRoots_g), orderDist ϕ realRoots_h with
      | ⊤, _ => 1
      | _, ⊤ => 0
      | (num : ℚ), (den : ℚ) => if den = 0 then 0 else num / den := by rfl

/-- Symmetry of `arcSeparationExp` in the first two root sets. -/
theorem arcSeparationExp_comm (ϕ : PuiseuxSeries)
    (realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) :
    arcSeparationExp ϕ realRoots_f realRoots_g realRoots_h =
      arcSeparationExp ϕ realRoots_g realRoots_f realRoots_h := by
  simp only [arcSeparationExp_def, min_comm]

/-- Rational division formula for `arcSeparationExp` when all three order distances are finite and
the denominator is nonzero. -/
theorem arcSeparationExp_eq_div {ϕ : PuiseuxSeries}
    {realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries}
    {df dg dh : ℚ}
    (hdf : orderDist ϕ realRoots_f = (df : WithTop ℚ))
    (hdg : orderDist ϕ realRoots_g = (dg : WithTop ℚ))
    (hdh : orderDist ϕ realRoots_h = (dh : WithTop ℚ))
    (hdh0 : dh ≠ 0) :
    arcSeparationExp ϕ realRoots_f realRoots_g realRoots_h = min df dg / dh := by
  have hmin : min (orderDist ϕ realRoots_f) (orderDist ϕ realRoots_g) =
      ((min df dg : ℚ) : WithTop ℚ) := by
    rw [hdf, hdg, WithTop.coe_min]
  simp only [arcSeparationExp, hmin, hdh, hdh0, ↓reduceIte]

/-- Monotonicity of `orderDist` under subset inclusion of root sets when $\mathrm{ord}\,\phi \ge 1$
and every root $\beta \in R_2$ satisfies $\mathrm{ord}\,\beta \ge 1$. -/
theorem orderDist_le_of_subset {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    {R₁ R₂ : Finset PuiseuxSeries} (hsub : R₁ ⊆ R₂)
    (hR₂ : ∀ β ∈ R₂, (1 : WithTop ℚ) ≤ puiseuxOrder β) :
    orderDist ϕ R₁ ≤ orderDist ϕ R₂ := by
  by_cases h1 : R₁.Nonempty
  · have h2 : R₂.Nonempty := h1.mono hsub
    rw [orderDist_of_nonempty h1, orderDist_of_nonempty h2, Finset.sup'_le_iff]
    intro β hβ
    exact Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) (hsub hβ)
  · have h1_eq : R₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
    subst h1_eq
    rw [orderDist_empty]
    by_cases h2 : R₂.Nonempty
    · rw [orderDist_of_nonempty h2]
      obtain ⟨β, hβ⟩ := h2
      refine le_trans ?_ (Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hβ)
      rw [sub_eq_add_neg]
      refine le_trans (le_min hϕ1 ?_) (min_le_puiseuxOrder_add ϕ (-β))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hR₂ β hβ
    · have h2_eq : R₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
      subst h2_eq
      rw [orderDist_empty]

/-- When `realRoots_h ⊆ realRoots_f` and `realRoots_h ⊆ realRoots_g` with all roots of order at
least `1`, we have $\ell(\phi) \ge 1$, and $\ell(\phi) > 1$ iff
$\mathrm{ord}\,d(\phi, R_h) < \min\{\mathrm{ord}\,d(\phi, R_f), \mathrm{ord}\,d(\phi, R_g)\}$. -/
theorem one_le_arcSeparationExp_and_gt_iff {ϕ : PuiseuxSeries}
    (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    {realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries}
    (hsub_f : realRoots_h ⊆ realRoots_f) (hsub_g : realRoots_h ⊆ realRoots_g)
    (hRf : ∀ β ∈ realRoots_f, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    (hRg : ∀ β ∈ realRoots_g, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    {df dg dh : ℚ}
    (hdf : orderDist ϕ realRoots_f = (df : WithTop ℚ))
    (hdg : orderDist ϕ realRoots_g = (dg : WithTop ℚ))
    (hdh : orderDist ϕ realRoots_h = (dh : WithTop ℚ))
    (hdh_pos : 0 < dh) :
    1 ≤ arcSeparationExp ϕ realRoots_f realRoots_g realRoots_h ∧
      (1 < arcSeparationExp ϕ realRoots_f realRoots_g realRoots_h ↔
        dh < min df dg) := by
  have hle_f : dh ≤ df := by
    have h := orderDist_le_of_subset hϕ1 hsub_f hRf
    rw [hdh, hdf, WithTop.coe_le_coe] at h
    exact h
  have hle_g : dh ≤ dg := by
    have h := orderDist_le_of_subset hϕ1 hsub_g hRg
    rw [hdh, hdg, WithTop.coe_le_coe] at h
    exact h
  rw [arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne', one_le_div hdh_pos,
    one_lt_div hdh_pos]
  exact ⟨le_min hle_f hle_g, Iff.rfl⟩

/-- Formula $\max(\{1\} \cup \{\ell(\gamma) \mid \gamma \in \mathcal{V}_a(fg)\})$ evaluated at a
real parameter `c : ℝ`. -/
noncomputable def separationExpPlus (roots_fg : Finset PuiseuxSeries)
    (realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) (c : ℝ) : ℚ :=
  ((realPairApproxFinset roots_fg c).image
    fun γ ↦ arcSeparationExp γ realRoots_f realRoots_g realRoots_h).fold max 1 id

theorem separationExpPlus_def (roots_fg : Finset PuiseuxSeries)
    (realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) (c : ℝ) :
    separationExpPlus roots_fg realRoots_f realRoots_g realRoots_h c =
      ((realPairApproxFinset roots_fg c).image
        fun γ ↦ arcSeparationExp γ realRoots_f realRoots_g realRoots_h).fold max 1 id := by rfl

private theorem one_le_fold_max (S : Finset ℚ) : 1 ≤ S.fold max 1 id := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact le_max_of_le_right ih

private theorem le_fold_max_of_mem {S : Finset ℚ} {a : ℚ} (ha : a ∈ S) :
    a ≤ S.fold max 1 id := by
  induction S using Finset.induction with
  | empty => simp at ha
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih ha')

/-- Lower bound $1 \le \mathscr{L}_+(V_f, V_g)(c)$ for every parameter `c : ℝ`. -/
theorem one_le_separationExpPlus
    (roots_fg realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries) (c : ℝ) :
    1 ≤ separationExpPlus roots_fg realRoots_f realRoots_g realRoots_h c :=
  one_le_fold_max _

/-- Every real pair approximation $\gamma \in \mathcal{V}_a(f \cdot g)$ satisfies
$\ell(\gamma) \le \mathscr{L}_+(V_f, V_g)(c)$. -/
theorem arcSeparationExp_le_separationExpPlus_of_mem
    {roots_fg realRoots_f realRoots_g realRoots_h : Finset PuiseuxSeries} {c : ℝ}
    {γ : PuiseuxSeries} (hγ : γ ∈ realPairApproxFinset roots_fg c) :
    arcSeparationExp γ realRoots_f realRoots_g realRoots_h ≤
      separationExpPlus roots_fg realRoots_f realRoots_g realRoots_h c :=
  le_fold_max_of_mem (Finset.mem_image_of_mem _ hγ)

/-- Reflection $\overline{f}(x, y) := f(x, -y)$ in the $y$-coordinate. -/
def reflectY (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y ↦ f x (-y)

theorem reflectY_def (f : ℝ → ℝ → ℝ) : reflectY f = fun x y ↦ f x (-y) := by rfl

@[simp]
theorem reflectY_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) : reflectY f x y = f x (-y) := by rfl

/-- Mini-regularity in `x` of order `m` is preserved under `reflectY`. -/
theorem IsMiniRegularInX.reflectY {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m) :
    IsMiniRegularInX (Papers.arxiv_2603_15532.reflectY f) m :=
  isMiniRegularInX_comp_neg_snd hf

/-- Negative-half-plane separation formula
$\mathscr{L}_-(V_f, V_g)(c) := \mathscr{L}_+(V_{\overline{f}}, V_{\overline{g}})(c)$ for given
root sets. -/
noncomputable def separationExpMinus (roots_fg_neg : Finset PuiseuxSeries)
    (realRoots_f_neg realRoots_g_neg realRoots_h_neg : Finset PuiseuxSeries) (c : ℝ) : ℚ :=
  separationExpPlus roots_fg_neg realRoots_f_neg realRoots_g_neg realRoots_h_neg c

theorem separationExpMinus_def (roots_fg_neg : Finset PuiseuxSeries)
    (realRoots_f_neg realRoots_g_neg realRoots_h_neg : Finset PuiseuxSeries) (c : ℝ) :
    separationExpMinus roots_fg_neg realRoots_f_neg realRoots_g_neg realRoots_h_neg c =
      separationExpPlus roots_fg_neg realRoots_f_neg realRoots_g_neg realRoots_h_neg c := by rfl

/-- Finite set of non-generic real parameters `c : ℝ` for `separationExpPlus`: contains `0` and,
for every distinct pair $(\gamma_1, \gamma_2) \in \text{roots}_{fg}^2$ with contact order
$\rho = \mathrm{ord}(\gamma_1 - \gamma_2)$ and every $\beta \in R_f \cup R_g \cup R_h$, the real
part of the $\rho$-coefficient of $\beta - \mathrm{truncLt}\,\gamma_1\,\rho$. -/
noncomputable def badGenericCoeffs
    (roots_fg R_f R_g R_h : Finset PuiseuxSeries) : Finset ℝ := by
  classical
  exact insert (0 : ℝ) (((roots_fg ×ˢ roots_fg).filter fun p ↦ p.1 ≠ p.2).biUnion fun p ↦
    match puiseuxOrder (p.1 - p.2) with
    | ⊤ => ∅
    | (ρ : ℚ) => (R_f ∪ R_g ∪ R_h).image fun β ↦ (puiseuxCoeff (β - truncLt p.1 ρ) ρ).re)

theorem badGenericCoeffs_def (roots_fg R_f R_g R_h : Finset PuiseuxSeries) :
    badGenericCoeffs roots_fg R_f R_g R_h = by
      classical
      exact insert (0 : ℝ) (((roots_fg ×ˢ roots_fg).filter fun p ↦ p.1 ≠ p.2).biUnion fun p ↦
        match puiseuxOrder (p.1 - p.2) with
        | ⊤ => ∅
        | (ρ : ℚ) =>
          (R_f ∪ R_g ∪ R_h).image fun β ↦ (puiseuxCoeff (β - truncLt p.1 ρ) ρ).re) := by
  classical
  rfl

/-- Any parameter `c` outside `badGenericCoeffs` is nonzero and avoids all critical
$\rho$-coefficients against `R_f ∪ R_g ∪ R_h`. -/
theorem notMem_badGenericCoeffs_spec {roots_fg R_f R_g R_h : Finset PuiseuxSeries} {c : ℝ}
    (hc : c ∉ badGenericCoeffs roots_fg R_f R_g R_h) :
    c ≠ 0 ∧ ∀ {γ₁ γ₂ : PuiseuxSeries}, γ₁ ∈ roots_fg → γ₂ ∈ roots_fg → γ₁ ≠ γ₂ →
      ∀ {ρ : ℚ}, puiseuxOrder (γ₁ - γ₂) = (ρ : WithTop ℚ) →
        ∀ β, (β ∈ R_f ∨ β ∈ R_g ∨ β ∈ R_h) →
          (c : ℂ) ≠ puiseuxCoeff (β - truncLt γ₁ ρ) ρ := by
  classical
  refine ⟨fun h0 ↦ hc (by simp [badGenericCoeffs, h0]),
    fun {γ₁ γ₂} hγ₁ hγ₂ hne {ρ} hρ β hβ hceq ↦ hc ?_⟩
  have hre : (puiseuxCoeff (β - truncLt γ₁ ρ) ρ).re = c := by
    simpa using (congrArg Complex.re hceq).symm
  have hβ_mem : β ∈ R_f ∪ R_g ∪ R_h := by
    rcases hβ with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  rw [badGenericCoeffs, Finset.mem_insert]
  refine Or.inr (Finset.mem_biUnion.mpr ⟨(γ₁, γ₂), ?_, ?_⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hγ₁, hγ₂⟩, hne⟩
  · simp only [hρ, Finset.mem_image]
    exact ⟨β, hβ_mem, hre⟩

private theorem puiseuxOrder_add_single_eq_min_of_generic (τ β : PuiseuxSeries) (ρ : ℚ)
    {c : ℝ} (hc0 : c ≠ 0) (hgen : (c : ℂ) ≠ puiseuxCoeff (β - τ) ρ) :
    puiseuxOrder ((τ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - β) =
      min (puiseuxOrder (τ - β)) (ρ : WithTop ℚ) := by
  have hsub : (τ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - β =
      (τ - β) + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by ring
  have hs_ord : puiseuxOrder (TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) = (ρ : WithTop ℚ) :=
    puiseuxOrder_single ρ (Complex.ofReal_ne_zero.mpr hc0)
  rw [hsub]
  rcases lt_trichotomy (puiseuxOrder (τ - β)) (ρ : WithTop ℚ) with hlt | heq | hgt
  · rw [puiseuxOrder_add_eq_left (hs_ord ▸ hlt), min_eq_left hlt.le]
  · rw [heq, min_self, puiseuxOrder_eq_coe_iff]
    obtain ⟨_, hlt_r⟩ := puiseuxOrder_eq_coe_iff.mp heq
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [puiseuxCoeff_add, puiseuxCoeff_single,
        ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
      intro hsum0
      apply hgen
      have hneg : puiseuxCoeff (β - τ) ρ = -puiseuxCoeff (τ - β) ρ := by
        rw [← neg_sub τ β, puiseuxCoeff_neg]
      rw [hneg]
      exact eq_neg_of_add_eq_zero_right hsum0
    · rw [puiseuxCoeff_add, hlt_r r hr, zero_add, puiseuxCoeff_single,
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm (ne_of_lt hr))]
  · rw [add_comm, puiseuxOrder_add_eq_left (hs_ord.symm ▸ hgt), hs_ord, min_eq_right hgt.le]

private theorem orderDist_add_single_congr_of_generic (τ : PuiseuxSeries) (ρ : ℚ)
    (R : Finset PuiseuxSeries) {c₁ c₂ : ℝ} (hc₁_0 : c₁ ≠ 0) (hc₂_0 : c₂ ≠ 0)
    (hgen₁ : ∀ β ∈ R, (c₁ : ℂ) ≠ puiseuxCoeff (β - τ) ρ)
    (hgen₂ : ∀ β ∈ R, (c₂ : ℂ) ≠ puiseuxCoeff (β - τ) ρ) :
    orderDist (τ + TauCeti.puiseuxField.single ℂ ρ (c₁ : ℂ)) R =
      orderDist (τ + TauCeti.puiseuxField.single ℂ ρ (c₂ : ℂ)) R := by
  by_cases hR : R.Nonempty
  · rw [orderDist_of_nonempty hR, orderDist_of_nonempty hR]
    refine Finset.sup'_congr hR rfl fun β hβ ↦ ?_
    rw [puiseuxOrder_add_single_eq_min_of_generic τ β ρ hc₁_0 (hgen₁ β hβ),
      puiseuxOrder_add_single_eq_min_of_generic τ β ρ hc₂_0 (hgen₂ β hβ)]
  · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    subst hR0
    rw [orderDist_empty, orderDist_empty]

/-- **Genericity Invariance**: `separationExpPlus roots_fg R_f R_g R_h c` takes the exact same
rational value for all parameters `c` outside the finite exceptional set `badGenericCoeffs`. -/
theorem separationExpPlus_eq_of_notMem_badGenericCoeffs
    {roots_fg R_f R_g R_h : Finset PuiseuxSeries} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∉ badGenericCoeffs roots_fg R_f R_g R_h)
    (hc₂ : c₂ ∉ badGenericCoeffs roots_fg R_f R_g R_h) :
    separationExpPlus roots_fg R_f R_g R_h c₁ = separationExpPlus roots_fg R_f R_g R_h c₂ := by
  classical
  obtain ⟨hc₁_0, hgen₁⟩ := notMem_badGenericCoeffs_spec hc₁
  obtain ⟨hc₂_0, hgen₂⟩ := notMem_badGenericCoeffs_spec hc₂
  have hpair_eq : ∀ p ∈ (roots_fg ×ˢ roots_fg).filter (fun p ↦ IsRealPairApprox p.1 p.2),
      arcSeparationExp (pairApprox p.1 p.2 c₁) R_f R_g R_h =
        arcSeparationExp (pairApprox p.1 p.2 c₂) R_f R_g R_h := by
    intro p hp
    obtain ⟨hp_prod, hp_real⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hp_real.1)
    have hp_c₁ : pairApprox p.1 p.2 c₁ =
        truncLt p.1 ρ + TauCeti.puiseuxField.single ℂ ρ (c₁ : ℂ) := by
      simp [pairApprox_def, hρ, rhoApprox_def]
    have hp_c₂ : pairApprox p.1 p.2 c₂ =
        truncLt p.1 ρ + TauCeti.puiseuxField.single ℂ ρ (c₂ : ℂ) := by
      simp [pairApprox_def, hρ, rhoApprox_def]
    have hdf : orderDist (pairApprox p.1 p.2 c₁) R_f =
        orderDist (pairApprox p.1 p.2 c₂) R_f := by
      rw [hp_c₁, hp_c₂]
      exact orderDist_add_single_congr_of_generic _ ρ R_f hc₁_0 hc₂_0
        (fun β hβ ↦ hgen₁ hp₁ hp₂ hp_real.1 hρ β (Or.inl hβ))
        (fun β hβ ↦ hgen₂ hp₁ hp₂ hp_real.1 hρ β (Or.inl hβ))
    have hdg : orderDist (pairApprox p.1 p.2 c₁) R_g =
        orderDist (pairApprox p.1 p.2 c₂) R_g := by
      rw [hp_c₁, hp_c₂]
      exact orderDist_add_single_congr_of_generic _ ρ R_g hc₁_0 hc₂_0
        (fun β hβ ↦ hgen₁ hp₁ hp₂ hp_real.1 hρ β (Or.inr (Or.inl hβ)))
        (fun β hβ ↦ hgen₂ hp₁ hp₂ hp_real.1 hρ β (Or.inr (Or.inl hβ)))
    have hdh : orderDist (pairApprox p.1 p.2 c₁) R_h =
        orderDist (pairApprox p.1 p.2 c₂) R_h := by
      rw [hp_c₁, hp_c₂]
      exact orderDist_add_single_congr_of_generic _ ρ R_h hc₁_0 hc₂_0
        (fun β hβ ↦ hgen₁ hp₁ hp₂ hp_real.1 hρ β (Or.inr (Or.inr hβ)))
        (fun β hβ ↦ hgen₂ hp₁ hp₂ hp_real.1 hρ β (Or.inr (Or.inr hβ)))
    simp only [arcSeparationExp_def, hdf, hdg, hdh]
  have himg_eq : ((realPairApproxFinset roots_fg c₁).image
      fun γ ↦ arcSeparationExp γ R_f R_g R_h) =
      ((realPairApproxFinset roots_fg c₂).image
        fun γ ↦ arcSeparationExp γ R_f R_g R_h) := by
    ext q
    simp only [Finset.mem_image, realPairApproxFinset_def]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨pairApprox p.1 p.2 c₂, ⟨p, hp, rfl⟩, (hpair_eq p hp).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨pairApprox p.1 p.2 c₁, ⟨p, hp, rfl⟩, hpair_eq p hp⟩
  simp only [separationExpPlus_def, himg_eq]

/-- Canonical generic real parameter for the pair `(f, g)`, chosen outside `badGenericCoeffs`. -/
noncomputable def genericSeparationParam (f g : ℝ → ℝ → ℝ) : ℝ := by
  classical
  exact Classical.choose (Infinite.exists_notMem_finset
    (badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
      (realPuiseuxRoots f) (realPuiseuxRoots g)
      (realPuiseuxRoots f ∩ realPuiseuxRoots g)))

theorem genericSeparationParam_def (f g : ℝ → ℝ → ℝ) :
    genericSeparationParam f g = by
      classical
      exact Classical.choose (Infinite.exists_notMem_finset
        (badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
          (realPuiseuxRoots f) (realPuiseuxRoots g)
          (realPuiseuxRoots f ∩ realPuiseuxRoots g))) := by
  classical
  rfl

/-- `genericSeparationParam f g` lies outside the exceptional set `badGenericCoeffs`. -/
theorem genericSeparationParam_notMem (f g : ℝ → ℝ → ℝ) :
    genericSeparationParam f g ∉
      badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
        (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := by
  classical
  exact Classical.choose_spec (Infinite.exists_notMem_finset _)

/-- Canonical positive-half-plane separation exponent $\mathscr{L}_+(V_f, V_g) \in \mathbb{Q}$. -/
noncomputable def separationLojasiewiczPlus (f g : ℝ → ℝ → ℝ) : ℚ := by
  classical
  exact separationExpPlus (puiseuxRoots (fun x y ↦ f x y * g x y))
    (realPuiseuxRoots f) (realPuiseuxRoots g)
    (realPuiseuxRoots f ∩ realPuiseuxRoots g) (genericSeparationParam f g)

theorem separationLojasiewiczPlus_def (f g : ℝ → ℝ → ℝ) :
    separationLojasiewiczPlus f g = by
      classical
      exact separationExpPlus (puiseuxRoots (fun x y ↦ f x y * g x y))
        (realPuiseuxRoots f) (realPuiseuxRoots g)
        (realPuiseuxRoots f ∩ realPuiseuxRoots g) (genericSeparationParam f g) := by
  classical
  rfl

/-- Canonical negative-half-plane separation exponent
$\mathscr{L}_-(V_f, V_g) := \mathscr{L}_+(V_{\overline{f}}, V_{\overline{g}}) \in \mathbb{Q}$. -/
noncomputable def separationLojasiewiczMinus (f g : ℝ → ℝ → ℝ) : ℚ :=
  separationLojasiewiczPlus (reflectY f) (reflectY g)

theorem separationLojasiewiczMinus_def (f g : ℝ → ℝ → ℝ) :
    separationLojasiewiczMinus f g = separationLojasiewiczPlus (reflectY f) (reflectY g) := by rfl

/-- Lower bound $1 \le \mathscr{L}_+(V_f, V_g)$. -/
theorem one_le_separationLojasiewiczPlus (f g : ℝ → ℝ → ℝ) :
    1 ≤ separationLojasiewiczPlus f g := by
  classical
  exact one_le_separationExpPlus _ _ _ _ _

/-- Lower bound $1 \le \mathscr{L}_-(V_f, V_g)$. -/
theorem one_le_separationLojasiewiczMinus (f g : ℝ → ℝ → ℝ) :
    1 ≤ separationLojasiewiczMinus f g :=
  one_le_separationLojasiewiczPlus (reflectY f) (reflectY g)

/-- For every parameter `c` outside `badGenericCoeffs`, `separationExpPlus` equals
`separationLojasiewiczPlus f g`. -/
theorem separationExpPlus_eq_separationLojasiewiczPlus_of_notMem {f g : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : c ∉ badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
      (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) :
    separationExpPlus (puiseuxRoots (fun x y ↦ f x y * g x y))
      (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) c =
      separationLojasiewiczPlus f g := by
  classical
  exact separationExpPlus_eq_of_notMem_badGenericCoeffs hc (genericSeparationParam_notMem f g)

/-- Cofinite constancy: `separationExpPlus ... c = separationLojasiewiczPlus f g` for cofinitely
many `c : ℝ`. -/
theorem eventually_cofinite_separationExpPlus_eq (f g : ℝ → ℝ → ℝ) :
    ∀ᶠ c : ℝ in Filter.cofinite,
      separationExpPlus (puiseuxRoots (fun x y ↦ f x y * g x y))
        (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) c =
        separationLojasiewiczPlus f g := by
  classical
  let B := badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
    (realPuiseuxRoots f) (realPuiseuxRoots g) (realPuiseuxRoots f ∩ realPuiseuxRoots g)
  have hB : (B : Set ℝ).Finite := Finset.finite_toSet B
  filter_upwards [hB.compl_mem_cofinite] with c hc
  exact separationExpPlus_eq_separationLojasiewiczPlus_of_notMem (Finset.mem_coe.not.mp hc)

/-- Symmetry of `separationLojasiewiczPlus` in `f` and `g`. -/
theorem separationLojasiewiczPlus_comm (f g : ℝ → ℝ → ℝ) :
    separationLojasiewiczPlus f g = separationLojasiewiczPlus g f := by
  classical
  have hmul : (fun x y ↦ g x y * f x y) = fun x y ↦ f x y * g x y := by
    ext x y; exact mul_comm (g x y) (f x y)
  have hinter : realPuiseuxRoots g ∩ realPuiseuxRoots f =
      realPuiseuxRoots f ∩ realPuiseuxRoots g := Finset.inter_comm _ _
  have hunion : realPuiseuxRoots g ∪ realPuiseuxRoots f =
      realPuiseuxRoots f ∪ realPuiseuxRoots g := Finset.union_comm _ _
  have hbad : badGenericCoeffs (puiseuxRoots (fun x y ↦ g x y * f x y))
      (realPuiseuxRoots g) (realPuiseuxRoots f) (realPuiseuxRoots g ∩ realPuiseuxRoots f) =
      badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
        (realPuiseuxRoots f) (realPuiseuxRoots g) (realPuiseuxRoots f ∩ realPuiseuxRoots g) := by
    rw [badGenericCoeffs_def, badGenericCoeffs_def, hmul, hinter, hunion]
  have hc_notMem : genericSeparationParam g f ∉
      badGenericCoeffs (puiseuxRoots (fun x y ↦ f x y * g x y))
        (realPuiseuxRoots f) (realPuiseuxRoots g) (realPuiseuxRoots f ∩ realPuiseuxRoots g) :=
    hbad ▸ genericSeparationParam_notMem g f
  rw [← separationExpPlus_eq_separationLojasiewiczPlus_of_notMem hc_notMem,
    separationLojasiewiczPlus_def, hmul, hinter]
  simp only [separationExpPlus_def, arcSeparationExp_comm (realRoots_f := realPuiseuxRoots f)]

/-! ### 2. Convergence of Sliding Sequences -/

private theorem puiseuxCoeff_substPuiseux_eq_of_lt_order_sub (f : ℝ → ℝ → ℝ)
    {ϕ ψ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hψ : (0 : WithTop ℚ) < puiseuxOrder ψ) {q : ℚ}
    (hq : (q : WithTop ℚ) < puiseuxOrder (ψ - ϕ)) :
    puiseuxCoeff (substPuiseux f ψ) q = puiseuxCoeff (substPuiseux f ϕ) q := by
  let Δ := ψ - ϕ
  have hψ_eq : ψ = ϕ + Δ := by dsimp only [Δ]; ring
  have hΔ_pos : (0 : WithTop ℚ) < puiseuxOrder Δ := by
    dsimp only [Δ]
    rw [sub_eq_add_neg]
    refine lt_of_lt_of_le (lt_min hψ ?_) (min_le_puiseuxOrder_add ψ (-ϕ))
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
    exact hϕ
  rw [hψ_eq, puiseuxCoeff_substPuiseux_add f hϕ hΔ_pos q, Finset.sum_eq_single 0]
  · simp [substPuiseux_def]
  · intro k _ hk0
    apply puiseuxCoeff_mul_eq_zero_of_right_gt (zero_le_puiseuxOrder_shiftSeries f ϕ k)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpow_ge : puiseuxOrder Δ ≤ puiseuxOrder (Δ ^ k) := by
      rw [puiseuxOrder_pow]
      calc puiseuxOrder Δ = 1 • puiseuxOrder Δ := by simp
        _ ≤ k • puiseuxOrder Δ := nsmul_le_nsmul_left hΔ_pos.le hk1
    exact lt_of_lt_of_le hq hpow_ge
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot

/-- Limit Puiseux series of a Newton–Puiseux sliding sequence `seq` whose exponents have bounded
denominators and strictly increasing Newton edge slopes. -/
noncomputable def slidingLimit (seq : ℕ → PuiseuxSeries) : PuiseuxSeries := by
  classical
  exact if h : ∃ K : ℕ, ∀ k ≥ K, seq k = seq K then
    seq (Classical.choose h)
  else if hstab : ∀ q : ℚ, ∃ K : ℕ, ∀ k ≥ K, puiseuxCoeff (seq k) q = puiseuxCoeff (seq K) q then
    if hmem : ∃ D : ℕ+, ∀ q : ℚ,
        puiseuxCoeff (seq (Classical.choose (hstab q))) q ≠ 0 → q.den ∣ (D : ℕ) then
      if hpwo :
          (Function.support fun q : ℚ ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q).IsPWO
      then
        { val :=
            { coeff := fun q ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q
              isPWO_support' := hpwo }
          property := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr hmem }
      else 0
    else 0
  else 0

theorem slidingLimit_def (seq : ℕ → PuiseuxSeries) :
    slidingLimit seq = by
      classical
      exact if h : ∃ K : ℕ, ∀ k ≥ K, seq k = seq K then
        seq (Classical.choose h)
      else if hstab : ∀ q : ℚ, ∃ K : ℕ, ∀ k ≥ K, puiseuxCoeff (seq k) q = puiseuxCoeff (seq K) q
      then
        if hmem : ∃ D : ℕ+, ∀ q : ℚ,
            puiseuxCoeff (seq (Classical.choose (hstab q))) q ≠ 0 → q.den ∣ (D : ℕ) then
          if hpwo :
              (Function.support fun q : ℚ ↦
                puiseuxCoeff (seq (Classical.choose (hstab q))) q).IsPWO
          then
            { val :=
                { coeff := fun q ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q
                  isPWO_support' := hpwo }
              property := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr hmem }
          else 0
        else 0
      else 0 := by
  classical
  rfl

/-- Algorithm 2.1 admits a sliding sequence starting from any initial series `ϕ₀` of strictly
positive order. -/
theorem IsSlidingSequence.exists_of_init {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {ϕ₀ : PuiseuxSeries} (hϕ₀ : (0 : WithTop ℚ) < puiseuxOrder ϕ₀) :
    ∃ seq : ℕ → PuiseuxSeries, IsSlidingSequence f m seq ∧ seq 0 = ϕ₀ := by
  classical
  let step : PuiseuxSeries → PuiseuxSeries := fun ψ ↦
    if h : ¬ IsRootPuiseux f ψ ∧ (0 : WithTop ℚ) < puiseuxOrder ψ then
      slidingStep f ψ m
        (Classical.choose (exists_nonzero_root_newtonEdgePoly hf hf0 (fun h0 ↦ h.1 ⟨h.2, h0⟩)))
    else ψ
  let seq : ℕ → PuiseuxSeries := Nat.rec ϕ₀ (fun _ ↦ step)
  have hord : ∀ k : ℕ, (0 : WithTop ℚ) < puiseuxOrder (seq k) := by
    intro k; induction k with
    | zero => exact hϕ₀
    | succ k ih =>
      change (0 : WithTop ℚ) < puiseuxOrder (step (seq k))
      by_cases hnot : ¬ IsRootPuiseux f (seq k)
      · have hsub : substPuiseux f (seq k) ≠ 0 := fun h0 ↦ hnot ⟨ih, h0⟩
        have hc := Classical.choose_spec (exists_nonzero_root_newtonEdgePoly hf hf0 hsub)
        rw [show step (seq k) = _ from dite_eq_left ⟨hnot, ih⟩, slidingStep_def]
        refine lt_of_lt_of_le (lt_min ih ?_) (min_le_puiseuxOrder_add _ _)
        obtain ⟨_, hh₁⟩ := exists_puiseuxOrder_eq_coe hsub
        rw [puiseuxOrder_single _ hc.1]
        exact WithTop.coe_lt_coe.mpr (newtonEdgeSlope_spec hf hf0 hh₁).2.1
      · rw [show step (seq k) = seq k from dite_eq_right (fun h ↦ hnot h.1)]; exact ih
  refine ⟨seq, fun k ↦ ?_, rfl⟩
  by_cases hr : IsRootPuiseux f (seq k)
  · exact Or.inl ⟨hr, dite_eq_right (fun h ↦ h.1 hr)⟩
  · have hsub : substPuiseux f (seq k) ≠ 0 := fun h0 ↦ hr ⟨hord k, h0⟩
    have hc := Classical.choose_spec (exists_nonzero_root_newtonEdgePoly hf hf0 hsub)
    exact Or.inr ⟨hr, _, hc.1, hc.2, dite_eq_left ⟨hr, hord k⟩⟩

/-- Every sliding sequence `seq` for `(f, m)` with `0 < puiseuxOrder (seq 0)` converges to
`slidingLimit seq`, which is a Newton–Puiseux root of $f = 0$ (and a real root whenever all
iterates `seq k` are real Puiseux series). -/
theorem IsSlidingSequence.isRootPuiseux_slidingLimit {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {seq : ℕ → PuiseuxSeries} (hseq : IsSlidingSequence f m seq)
    (h0_ord : (0 : WithTop ℚ) < puiseuxOrder (seq 0)) :
    IsRootPuiseux f (slidingLimit seq) ∧
      ((∀ k : ℕ, IsRealPuiseux (seq k)) → IsRealRootPuiseux f (slidingLimit seq)) := by
  classical
  have hord_pos : ∀ k : ℕ, (0 : WithTop ℚ) < puiseuxOrder (seq k) := by
    intro k; induction k with
    | zero => exact h0_ord
    | succ k ih =>
      rcases hseq k with ⟨_, heq⟩ | ⟨hnot, c, hc, _, hstep⟩
      · rw [heq]; exact ih
      · rw [hstep, slidingStep_def]
        refine lt_of_lt_of_le (lt_min ih ?_) (min_le_puiseuxOrder_add _ _)
        obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe fun h0 ↦ hnot ⟨ih, h0⟩
        obtain ⟨_, hs_pos, _, _, _⟩ := newtonEdgeSlope_spec hf hf0 hh₁
        rw [puiseuxOrder_single _ hc]
        exact WithTop.coe_lt_coe.mpr hs_pos
  by_cases hfin : ∃ K : ℕ, ∀ k ≥ K, seq k = seq K
  · have hlim : slidingLimit seq = seq (Classical.choose hfin) := by
      simp only [slidingLimit_def, hfin, ↓reduceDIte]
    have hK_eq := Classical.choose_spec hfin
    set K := Classical.choose hfin
    have hrootK : IsRootPuiseux f (seq K) := by
      rcases hseq K with ⟨hr, _⟩ | ⟨_, c, hc, _, hstep⟩
      · exact hr
      · exfalso
        have heq1 := hK_eq (K + 1) (Nat.le_succ K)
        rw [hstep, slidingStep_def] at heq1
        have hs0 : TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f (seq K) m) c = 0 := by
          have hsub := congrArg (fun x ↦ x - seq K) heq1
          simpa using hsub
        have hc0 := congrArg (fun x ↦ puiseuxCoeff x (newtonEdgeSlope f (seq K) m)) hs0
        simp [hc] at hc0
    rw [hlim]
    exact ⟨hrootK, fun hreal ↦ ⟨hrootK, hreal K⟩⟩
  · have hnot_ex : ¬ ∃ K : ℕ, ∀ k ≥ K, seq k = seq K := hfin
    push Not at hfin
    have hnot_root : ∀ k : ℕ, ¬ IsRootPuiseux f (seq k) := by
      intro k hr
      obtain ⟨n, hn, hne⟩ := hfin k
      apply hne
      have hsame : ∀ d : ℕ, seq (k + d) = seq k := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hr_d : IsRootPuiseux f (seq (k + d)) := ih.symm ▸ hr
          rcases hseq (k + d) with ⟨_, heq⟩ | ⟨hnot', _⟩
          · rw [← Nat.add_assoc, heq, ih]
          · exact absurd hr_d hnot'
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact hsame d
    let s : ℕ → ℚ := fun k ↦ newtonEdgeSlope f (seq k) m
    have hstep : ∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧
        seq (k + 1) = seq k + TauCeti.puiseuxField.single ℂ (s k) c ∧
        ∃ γ_k ∈ puiseuxRoots f, (s k : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ_k) := by
      intro k
      rcases hseq k with ⟨hr, _⟩ | ⟨_, c, hc, hceval, hstep_eq⟩
      · exact absurd hr (hnot_root k)
      · obtain ⟨γ_k, hγ_k_mem, _, hγ_k_gt⟩ :=
          exists_sliding_puiseuxRoot hf hf0 (hord_pos k) (hnot_root k) hceval
        have hneg : seq (k + 1) - γ_k =
            -(γ_k - (seq k + TauCeti.puiseuxField.single ℂ (s k) c)) := by
          rw [hstep_eq, slidingStep_def]; ring
        refine ⟨c, hc, ?_, γ_k, hγ_k_mem, ?_⟩
        · rw [hstep_eq, slidingStep_def]
        · rw [hneg, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
          exact hγ_k_gt
    have hs_strict : StrictMono s := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      obtain ⟨_, _, _, γ_k, hγ_k_mem, hγ_k_gt⟩ := hstep k
      have hk1_pos := hord_pos (k + 1)
      have hk1_f : substPuiseux f (seq (k + 1)) ≠ 0 :=
        fun h0 ↦ hnot_root (k + 1) ⟨hk1_pos, h0⟩
      have hγ_k_root : IsRootPuiseux f γ_k := (mem_puiseuxRoots_iff hf).mp hγ_k_mem
      have hγ_ne : γ_k ≠ seq (k + 1) := fun heq ↦
        hk1_f (by rw [← heq]; exact hγ_k_root.2)
      obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hγ_ne)
      have hord_symm : puiseuxOrder (seq (k + 1) - γ_k) = (ρ : WithTop ℚ) := by
        rw [← neg_sub γ_k (seq (k + 1)), puiseuxOrder_def, AddValuation.map_neg,
          ← puiseuxOrder_def, hρ]
      have hsk_lt_ρ : s k < ρ := WithTop.coe_lt_coe.mp (hord_symm ▸ hγ_k_gt)
      have hρ_le : ρ ≤ s (k + 1) := by
        by_contra hlt; push Not at hlt
        let d : ℂ := puiseuxCoeff (γ_k - seq (k + 1)) ρ
        let o_ρ : PuiseuxSeries := (γ_k - seq (k + 1)) - TauCeti.puiseuxField.single ℂ ρ d
        have ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ := by
          rw [coe_lt_puiseuxOrder_iff]; intro r hr
          rcases lt_or_eq_of_le hr with hrlt | rfl
          · simp [o_ρ, (coe_le_puiseuxOrder_iff.mp hρ.ge) r hrlt, ne_of_gt hrlt]
          · simp [o_ρ, d]
        have hγ_eq : γ_k = seq (k + 1) + TauCeti.puiseuxField.single ℂ ρ d + o_ρ := by
          dsimp only [o_ρ]; ring
        have heq_ord := (lemma_sliding_part1 (c := d) hf hf0 hk1_pos hk1_f ho_gt (Or.inl hlt)).1
        rw [← hγ_eq, hγ_k_root.2, puiseuxOrder_zero] at heq_ord
        exact hk1_f (puiseuxOrder_eq_top_iff.mp heq_ord.symm)
      exact hsk_lt_ρ.trans_le hρ_le
    let pickGamma : ℕ → puiseuxRoots f := fun k ↦
      ⟨(hstep k).choose_spec.2.2.choose, (hstep k).choose_spec.2.2.choose_spec.1⟩
    obtain ⟨γ₀, hγ₀_inf⟩ := Finite.exists_infinite_fiber pickGamma
    let γ : PuiseuxSeries := γ₀.1
    have hγ_freq : ∀ N : ℕ, ∃ k ≥ N, (s k : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ) := by
      intro N
      have hdiff_inf : ((pickGamma ⁻¹' {γ₀}) \ Set.Iic N).Infinite :=
        (Set.infinite_coe_iff.mp hγ₀_inf).sdiff (Set.toFinite (Set.Iic N))
      obtain ⟨k, hk_fib, hk_gt⟩ := hdiff_inf.nonempty
      refine ⟨k, Nat.le_of_not_ge hk_gt, ?_⟩
      have hγ_eq : (hstep k).choose_spec.2.2.choose = γ :=
        congrArg Subtype.val (show pickGamma k = γ₀ from hk_fib)
      simpa [hγ_eq] using (hstep k).choose_spec.2.2.choose_spec.2
    let D : ℕ+ := ⟨Nat.lcm (puiseuxCommonDen (seq 0)) (puiseuxCommonDen γ),
      Nat.lcm_pos (puiseuxCommonDen (seq 0)).pos (puiseuxCommonDen γ).pos⟩
    have hcoeff_after : ∀ (k m : ℕ) (q : ℚ), k ≤ m → q < s k →
        puiseuxCoeff (seq m) q = puiseuxCoeff (seq k) q := by
      intro k m q hkm hq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      induction d with
      | zero => simp
      | succ d ih =>
        obtain ⟨_, _, hstep_kd, _⟩ := hstep (k + d)
        have hq_kd : q < s (k + d) := lt_of_lt_of_le hq (hs_strict.monotone (Nat.le_add_right k d))
        rw [← Nat.add_assoc, hstep_kd, puiseuxCoeff_add, puiseuxCoeff_single,
          ite_eq_right_iff.mpr (fun nh ↦ absurd nh (ne_of_gt hq_kd)), add_zero]
        exact ih (Nat.le_add_right k d)
    have hD : ∀ (k : ℕ) (q : ℚ), puiseuxCoeff (seq k) q ≠ 0 → q.den ∣ (D : ℕ) := by
      intro k; induction k with
      | zero =>
        intro q hq; exact dvd_trans (puiseuxCommonDen_spec (seq 0) q hq) (Nat.dvd_lcm_left _ _)
      | succ k ih =>
        intro q hq
        obtain ⟨c_k, hck_ne, hstep_k, _⟩ := hstep k
        by_cases hq_eq : q = s k
        · subst hq_eq
          obtain ⟨m, hkm, hm_gt⟩ := hγ_freq k
          have hcoeff_γ : puiseuxCoeff (seq (m + 1)) (s k) = puiseuxCoeff γ (s k) :=
            sub_eq_zero.mp (puiseuxCoeff_sub (seq (m + 1)) γ (s k) ▸
              (coe_lt_puiseuxOrder_iff.mp hm_gt) (s k) (hs_strict.monotone hkm))
          have hcoeff_m1 : puiseuxCoeff (seq (m + 1)) (s k) =
              puiseuxCoeff (seq k) (s k) + c_k := by
            have hstep1 : puiseuxCoeff (seq (k + 1)) (s k) =
                puiseuxCoeff (seq k) (s k) + c_k := by
              rw [hstep_k, puiseuxCoeff_add, puiseuxCoeff_single,
                ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
            by_cases hkm_eq : k = m
            · subst hkm_eq; exact hstep1
            · rw [hcoeff_after (k + 1) (m + 1) (s k) (Nat.succ_le_succ hkm)
                (hs_strict (Nat.lt_succ_self k)), hstep1]
          by_cases hk_sk0 : puiseuxCoeff (seq k) (s k) = 0
          · have hγ_ne : puiseuxCoeff γ (s k) ≠ 0 := by
              rw [← hcoeff_γ, hcoeff_m1, hk_sk0, zero_add]; exact hck_ne
            exact dvd_trans (puiseuxCommonDen_spec γ (s k) hγ_ne) (Nat.dvd_lcm_right _ _)
          · exact ih (s k) hk_sk0
        · have hq_prev : puiseuxCoeff (seq k) q ≠ 0 := by
            rw [hstep_k, puiseuxCoeff_add, puiseuxCoeff_single,
              ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm hq_eq), add_zero] at hq
            exact hq
          exact ih q hq_prev
    have hs_pos : ∀ k : ℕ, 0 < s k := by
      intro k
      obtain ⟨_, hh₁⟩ := exists_puiseuxOrder_eq_coe fun h0 ↦ hnot_root k ⟨hord_pos k, h0⟩
      exact (newtonEdgeSlope_spec hf hf0 hh₁).2.1
    have hs_den : ∀ k : ℕ, (s k).den ∣ (D : ℕ) := by
      intro k
      rcases hseq k with ⟨hr, _⟩ | ⟨_, c, hc, _, hstep⟩
      · exact absurd hr (hnot_root k)
      · by_cases h0_k : puiseuxCoeff (seq k) (s k) = 0
        · apply hD (k + 1) (s k)
          rw [hstep, slidingStep_def, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), h0_k, zero_add]
          exact hc
        · exact hD k (s k) h0_k
    have h_unbounded : ∀ q : ℚ, ∃ K : ℕ, ∀ k ≥ K, q < s k := by
      intro q
      let M_q : ℕ := Int.toNat ⌈q * ((D : ℕ) : ℚ)⌉ + 1
      have hinj : ∀ k : ℕ, s k ≤ q →
          ∃ n ∈ Finset.Icc 1 M_q, s k = (n : ℚ) / ((D : ℕ) : ℚ) := by
        intro k hsk
        obtain ⟨d, hd⟩ := hs_den k
        have hnum_pos : 0 < (s k).num := Rat.num_pos.mpr (hs_pos k)
        have hd_pos : 0 < d := by
          by_contra hd0; simp only [not_lt, Nat.le_zero] at hd0
          rw [hd0, mul_zero] at hd; exact D.ne_zero hd
        let n : ℕ := ((s k).num * (d : ℤ)).toNat
        have hn_eq : (n : ℤ) = (s k).num * (d : ℤ) :=
          Int.toNat_of_nonneg (mul_nonneg hnum_pos.le (Nat.cast_nonneg d))
        have hn_pos : 1 ≤ n := by
          have : (0 : ℤ) < (s k).num * (d : ℤ) := mul_pos hnum_pos (Nat.cast_pos.mpr hd_pos)
          omega
        have hsk_eq : s k = (n : ℚ) / ((D : ℕ) : ℚ) := by
          have hn_q : (n : ℚ) = ((s k).num : ℚ) * (d : ℚ) := by exact_mod_cast hn_eq
          have hD_q : ((D : ℕ) : ℚ) = ((s k).den : ℚ) * (d : ℚ) := by exact_mod_cast hd
          have hd_q0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          rw [hn_q, hD_q, mul_div_mul_right _ _ hd_q0, Rat.num_div_den]
        have hn_le : n ≤ M_q := by
          have hD_pos : (0 : ℚ) < ((D : ℕ) : ℚ) := Nat.cast_pos.mpr D.pos
          have h1 : (n : ℚ) ≤ q * ((D : ℕ) : ℚ) := by
            rw [← div_le_iff₀ hD_pos, ← hsk_eq]; exact hsk
          have hceil : ((n : ℕ) : ℤ) ≤ ⌈q * ((D : ℕ) : ℚ)⌉ := Int.le_ceil_iff.mpr (by
            have : ((n : ℤ) : ℚ) - 1 < q * ((D : ℕ) : ℚ) := by push_cast; linarith
            exact_mod_cast this)
          dsimp only [M_q]; omega
        exact ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩, hsk_eq⟩
      by_contra hall; push Not at hall
      have hsub_le : ∀ N : ℕ, ∃ k ≥ N, s k ≤ q := fun N ↦ hall N
      let pick : ℕ → ℕ := fun i ↦ Nat.rec (Classical.choose (hsub_le 0))
        (fun _ prev ↦ Classical.choose (hsub_le (prev + 1))) i
      have hpick_mono : StrictMono pick := strictMono_nat_of_lt_succ fun i ↦ by
        have hspec := Classical.choose_spec (hsub_le (pick i + 1))
        exact Nat.lt_of_succ_le hspec.1
      have hpick_le : ∀ i : ℕ, s (pick i) ≤ q := by
        intro i; cases i with
        | zero => exact (Classical.choose_spec (hsub_le 0)).2
        | succ i => exact (Classical.choose_spec (hsub_le (pick i + 1))).2
      let f_idx : ℕ → ℕ := fun i ↦ Classical.choose (hinj (pick i) (hpick_le i))
      have hf_mem : Set.MapsTo f_idx (Finset.range (M_q + 2)) (Finset.Icc 1 M_q) := fun i _ ↦
        (Classical.choose_spec (hinj (pick i) (hpick_le i))).1
      have hf_inj : Set.InjOn f_idx (Finset.range (M_q + 2)) := by
        intro i _ j _ hij
        have heq_s : s (pick i) = s (pick j) := by
          rw [(Classical.choose_spec (hinj (pick i) (hpick_le i))).2,
              (Classical.choose_spec (hinj (pick j) (hpick_le j))).2]
          dsimp only [f_idx] at hij
          rw [hij]
        exact hpick_mono.injective (hs_strict.injective heq_s)
      have hcard := Finset.card_le_card_of_injOn (s := Finset.range (M_q + 2))
        (t := Finset.Icc 1 M_q) (f := f_idx) hf_mem hf_inj
      rw [Finset.card_range, Nat.card_Icc] at hcard
      omega
    have hstab : ∀ q : ℚ, ∃ K : ℕ, ∀ k ≥ K, puiseuxCoeff (seq k) q = puiseuxCoeff (seq K) q := by
      intro q
      obtain ⟨K, hK⟩ := h_unbounded q
      refine ⟨K, fun k hk ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : q < s (K + d) := hK (K + d) (Nat.le_add_right K d)
        rcases hseq (K + d) with ⟨hr, _⟩ | ⟨_, c, _, _, hstep⟩
        · exact absurd hr (hnot_root (K + d))
        · rw [← Nat.add_assoc, hstep, slidingStep_def, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_right_iff.mpr (fun nh ↦ absurd nh (ne_of_gt hlt)), add_zero,
            ih (Nat.le_add_right K d)]
    have hmem : ∃ D' : ℕ+, ∀ q : ℚ,
        puiseuxCoeff (seq (Classical.choose (hstab q))) q ≠ 0 → q.den ∣ (D' : ℕ) :=
      ⟨D, fun q hq ↦ hD _ q hq⟩
    have hpwo :
        (Function.support fun q : ℚ ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q).IsPWO := by
      have hsub :
          (Function.support fun q : ℚ ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q) ⊆
          (fun m : ℕ ↦ (m : ℚ) / ((D : ℕ) : ℚ)) '' Set.univ := by
        intro q hq
        rw [Function.mem_support] at hq
        have hq_pos : 0 < q := by
          by_contra hle; push Not at hle
          have h0 : puiseuxCoeff (seq (Classical.choose (hstab q))) q = 0 :=
            (coe_lt_puiseuxOrder_iff.mp (hord_pos _)) q hle
          exact hq h0
        obtain ⟨d, hd⟩ := hD _ q hq
        have hm_nn : 0 ≤ q.num * (d : ℤ) :=
          mul_nonneg (Rat.num_nonneg.mpr hq_pos.le) (Nat.cast_nonneg d)
        refine ⟨(q.num * (d : ℤ)).toNat, Set.mem_univ _, ?_⟩
        dsimp only
        have hcast : (((q.num * (d : ℤ)).toNat : ℕ) : ℚ) = (q.num : ℚ) * (d : ℚ) := by
          have : (((q.num * (d : ℤ)).toNat : ℕ) : ℤ) = q.num * (d : ℤ) :=
            Int.toNat_of_nonneg hm_nn
          exact_mod_cast this
        have hD_q : ((D : ℕ) : ℚ) = (q.den : ℚ) * (d : ℚ) := by exact_mod_cast hd
        have hd0 : (d : ℚ) ≠ 0 := by
          intro hd0; rw [hd0, mul_zero] at hD_q; exact (Nat.cast_ne_zero.mpr D.ne_zero) hD_q
        rw [hcast, hD_q, mul_div_mul_right _ _ hd0, Rat.num_div_den]
      have hwf : (Set.univ : Set ℕ).IsWF := wellFounded_lt.wellFoundedOn
      have hpwo' : ((fun m : ℕ ↦ (m : ℚ) / ((D : ℕ) : ℚ)) '' Set.univ).IsPWO := by
        refine Set.IsPWO.image_of_monotone hwf.isPWO ?_
        intro a b hab
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)
      exact hpwo'.mono hsub
    have hlim_coeff : ∀ q : ℚ,
        puiseuxCoeff (slidingLimit seq) q = puiseuxCoeff (seq (Classical.choose (hstab q))) q := by
      intro q
      have hlim_eq : slidingLimit seq =
          { val :=
              { coeff := fun q ↦ puiseuxCoeff (seq (Classical.choose (hstab q))) q
                isPWO_support' := hpwo }
            property := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr hmem } := by
        rw [slidingLimit_def, dite_eq_right hnot_ex, dite_eq_left hstab,
          dite_eq_left hmem, dite_eq_left hpwo]
      rw [hlim_eq]
      rfl
    have hlim_ord : (0 : WithTop ℚ) < puiseuxOrder (slidingLimit seq) := by
      change ((0 : ℚ) : WithTop ℚ) < puiseuxOrder (slidingLimit seq)
      rw [coe_lt_puiseuxOrder_iff]; intro r hr
      rw [hlim_coeff]
      exact (coe_lt_puiseuxOrder_iff.mp (hord_pos _)) r hr
    have hroot : IsRootPuiseux f (slidingLimit seq) := by
      refine ⟨hlim_ord, ?_⟩
      ext q
      rw [puiseuxCoeff_zero]
      obtain ⟨K, hK⟩ := h_unbounded q
      have hq_sK : q < s K := hK K le_rfl
      have hdiff_gt : (q : WithTop ℚ) < puiseuxOrder (slidingLimit seq - seq K) := by
        rw [coe_lt_puiseuxOrder_iff]; intro r hr
        rw [puiseuxCoeff_sub, hlim_coeff]
        have hr_lt : r < s K := hr.trans_lt hq_sK
        have hK_r := Classical.choose_spec (hstab r)
        let M := max K (Classical.choose (hstab r))
        have h1 : puiseuxCoeff (seq M) r = puiseuxCoeff (seq (Classical.choose (hstab r))) r :=
          hK_r M (le_max_right K _)
        have h2 : puiseuxCoeff (seq M) r = puiseuxCoeff (seq K) r :=
          hcoeff_after K M r (le_max_left K _) hr_lt
        rw [← h1, h2, sub_self]
      rw [puiseuxCoeff_substPuiseux_eq_of_lt_order_sub f (hord_pos K) hlim_ord hdiff_gt]
      obtain ⟨hK_ord, hhK_ord⟩ :=
        exists_puiseuxOrder_eq_coe fun h0 ↦ hnot_root K ⟨hord_pos K, h0⟩
      obtain ⟨_, _, _, _, a₀, ha₀, hdot_a₀⟩ := newtonEdgeSlope_spec hf hf0 hhK_ord
      have ha₀_1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha₀).1
      have hr_nn : 0 ≤ hK_ord - (a₀ : ℚ) * s K := by
        by_contra hrneg; push Not at hrneg
        have h0_le := zero_le_puiseuxOrder_shiftSeries f (seq K) a₀
        exact hdot_a₀ ((coe_le_puiseuxOrder_iff.mp h0_le) _ hrneg)
      have hsK_le_hK : s K ≤ hK_ord := by
        have h1 : (1 : ℚ) * s K ≤ (a₀ : ℚ) * s K :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ha₀_1) (hs_pos K).le
        linarith
      have hq_lt_hK : (q : WithTop ℚ) < (hK_ord : WithTop ℚ) :=
        WithTop.coe_lt_coe.mpr (hq_sK.trans_le hsK_le_hK)
      exact (coe_lt_puiseuxOrder_iff.mp (hhK_ord ▸ hq_lt_hK)) q le_rfl
    refine ⟨hroot, fun hreal ↦ ⟨hroot, fun q ↦ ?_⟩⟩
    rw [hlim_coeff]
    exact hreal _ q

/-! ### 3. Perturbation Helpers, Single-Branch Bound, and Equal-Slope Lemma -/

/-- Perturbing $\phi$ at exponent $\rho \ge \mathrm{ord}\,d(\phi, R)$ by a generic real term
$c y^\rho$ preserves `orderDist`. -/
theorem orderDist_add_single_eq_of_le {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries}
    {c : ℝ} {ρ : ℚ}
    (hle : orderDist ϕ R ≤ (ρ : WithTop ℚ))
    (hgen : ∀ β ∈ R, (c : ℂ) ≠ puiseuxCoeff (β - ϕ) ρ) :
    orderDist (ϕ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R = orderDist ϕ R := by
  have h0 : (ρ : WithTop ℚ) < puiseuxOrder (0 : PuiseuxSeries) := by
    rw [puiseuxOrder_zero]; exact WithTop.coe_lt_top ρ
  have hres := lemma_distant_sliding_part2_sharp (ϕ := ϕ) (o_ρ := 0) (c := c) (ρ := ρ) h0
    (by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hgen⟩)
  simpa using hres

/-- Perturbing $\phi$ at exponent $\rho$ by $c y^\rho$ ($c \ne 0$) keeps `orderDist` bounded
below by $\min\{\mathrm{ord}\,d(\phi, R), \rho\}$. -/
theorem orderDist_add_single_ge_min {ϕ : PuiseuxSeries}
    {R : Finset PuiseuxSeries} {c : ℝ} (hc0 : c ≠ 0) {ρ : ℚ} :
    min (orderDist ϕ R) (ρ : WithTop ℚ) ≤
      orderDist (ϕ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R := by
  let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)
  by_cases hne : R.Nonempty
  · obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun β ↦ puiseuxOrder (ϕ - β))
    have hdist_ϕ : orderDist ϕ R = puiseuxOrder (ϕ - β₀) := by
      rw [orderDist_of_nonempty hne, hβ₀_eq]
    have hψ_le : puiseuxOrder (ψ - β₀) ≤ orderDist ψ R := by
      rw [orderDist_of_nonempty hne]; exact Finset.le_sup' (fun β ↦ puiseuxOrder (ψ - β)) hβ₀_mem
    have hψ_sub : ψ - β₀ = (ϕ - β₀) + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
      dsimp only [ψ]; ring
    have hs_ord : puiseuxOrder (TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) = (ρ : WithTop ℚ) :=
      puiseuxOrder_single ρ (Complex.ofReal_ne_zero.mpr hc0)
    rcases lt_trichotomy (puiseuxOrder (ϕ - β₀)) (ρ : WithTop ℚ) with hlt | heq | hgt
    · rw [hdist_ϕ, min_eq_left hlt.le]
      have heq_ord : puiseuxOrder (ψ - β₀) = puiseuxOrder (ϕ - β₀) := by
        rw [hψ_sub]; exact puiseuxOrder_add_eq_left (hs_ord ▸ hlt)
      exact heq_ord ▸ hψ_le
    · rw [hdist_ϕ, heq, min_self]
      have hge : (ρ : WithTop ℚ) ≤ puiseuxOrder (ψ - β₀) := by
        rw [hψ_sub]
        refine le_trans (le_min heq.ge hs_ord.ge) (min_le_puiseuxOrder_add _ _)
      exact hge.trans hψ_le
    · rw [hdist_ϕ, min_eq_right hgt.le]
      have heq_ord : puiseuxOrder (ψ - β₀) = (ρ : WithTop ℚ) := by
        rw [hψ_sub, add_comm, ← hs_ord]; exact puiseuxOrder_add_eq_left (hs_ord ▸ hgt)
      exact heq_ord ▸ hψ_le
  · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hR0
    rw [orderDist_empty, orderDist_empty]
    exact min_le_left _ _

private theorem orderDist_truncLt_add_single_eq_of_le {ϕ : PuiseuxSeries}
    {R : Finset PuiseuxSeries} {c : ℝ} {ρ : ℚ}
    (hle : orderDist ϕ R ≤ (ρ : WithTop ℚ))
    (hgen : ∀ β ∈ R, (c : ℂ) ≠ puiseuxCoeff (β - truncLt ϕ ρ) ρ) :
    orderDist (truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R = orderDist ϕ R := by
  by_cases hne : R.Nonempty
  · rw [orderDist_of_nonempty hne] at hle ⊢
    rw [orderDist_of_nonempty hne]
    refine Finset.sup'_congr (α := WithTop ℚ) (H := hne) rfl fun β hβ ↦ ?_
    have hβ_le : puiseuxOrder (ϕ - β) ≤ (ρ : WithTop ℚ) :=
      (Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hβ).trans hle
    have hrem : (ρ : WithTop ℚ) ≤ puiseuxOrder (ϕ - truncLt ϕ ρ) :=
      le_puiseuxOrder_sub_truncLt ϕ ρ
    rcases lt_or_eq_of_le hβ_le with hlt | heq
    · have htr_ord : puiseuxOrder (truncLt ϕ ρ - β) = puiseuxOrder (ϕ - β) := by
        have hsub : truncLt ϕ ρ - β = (ϕ - β) + (-(ϕ - truncLt ϕ ρ)) := by ring
        rw [hsub, puiseuxOrder_add_eq_left]
        rw [puiseuxOrder_def (-(ϕ - truncLt ϕ ρ)), AddValuation.map_neg, ← puiseuxOrder_def]
        exact lt_of_lt_of_le hlt hrem
      have hsub' : (truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - β =
          (truncLt ϕ ρ - β) + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by ring
      rw [hsub']
      by_cases hc0 : (c : ℂ) = 0
      · have hs0 : TauCeti.puiseuxField.single ℂ ρ (0 : ℂ) = 0 := by
          ext q; simp [puiseuxCoeff_single]
        rw [hc0, hs0, add_zero, htr_ord]
      · rw [puiseuxOrder_add_eq_left, htr_ord]
        rw [puiseuxOrder_single ρ hc0, htr_ord]; exact hlt
    · rw [heq]
      apply le_antisymm
      · apply le_of_not_gt; intro hgt
        have h0 :
            puiseuxCoeff ((truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - β) ρ = 0 :=
          (coe_lt_puiseuxOrder_iff.mp hgt) ρ le_rfl
        rw [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single,
          ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), add_comm (puiseuxCoeff (truncLt ϕ ρ) ρ),
          add_sub_assoc, add_eq_zero_iff_eq_neg, ← puiseuxCoeff_sub, ← puiseuxCoeff_neg,
          neg_sub] at h0
        exact hgen β hβ h0
      · rw [coe_le_puiseuxOrder_iff]; intro q hq
        have h0 : puiseuxCoeff (ϕ - β) q = 0 :=
          (coe_lt_puiseuxOrder_iff.mp (heq ▸ WithTop.coe_lt_coe.mpr hq)) q le_rfl
        rw [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_truncLt, puiseuxCoeff_single,
          ite_eq_left_iff.mpr (fun nh ↦ absurd hq nh),
          ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm (ne_of_lt hq)), add_zero]
        exact puiseuxCoeff_sub ϕ β q ▸ h0
  · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hR0; simp [orderDist_empty]

private theorem orderDist_truncLt_add_single_ge_min {ϕ : PuiseuxSeries}
    {R : Finset PuiseuxSeries} {c : ℝ} {ρ : ℚ}
    (hgt : (ρ : WithTop ℚ) < orderDist ϕ R) :
    (ρ : WithTop ℚ) ≤ orderDist (truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R := by
  by_cases hne : R.Nonempty
  · rw [orderDist_of_nonempty hne] at hgt
    obtain ⟨β, hβ_mem, hβ_eq⟩ := Finset.exists_mem_eq_sup' hne (fun γ ↦ puiseuxOrder (ϕ - γ))
    rw [hβ_eq] at hgt
    have hle_R : puiseuxOrder ((truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - β) ≤
        orderDist (truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R := by
      rw [orderDist_of_nonempty hne]
      exact Finset.le_sup'
        (fun γ ↦ puiseuxOrder ((truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) - γ))
        hβ_mem
    refine le_trans ?_ hle_R
    rw [coe_le_puiseuxOrder_iff]; intro q hq
    rw [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_truncLt, puiseuxCoeff_single,
      ite_eq_left_iff.mpr (fun nh ↦ absurd hq nh),
      ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm (ne_of_lt hq)), add_zero]
    have h0 : puiseuxCoeff (ϕ - β) q = 0 :=
      (coe_lt_puiseuxOrder_iff.mp hgt) q hq.le
    exact puiseuxCoeff_sub ϕ β q ▸ h0
  · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hR0
    rw [orderDist_empty] at hgt ⊢
    exact hgt.le

private theorem orderDist_eq_top_of_mem {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries}
    (hmem : ϕ ∈ R) : orderDist ϕ R = ⊤ := by
  have hne : R.Nonempty := ⟨ϕ, hmem⟩
  rw [orderDist_of_nonempty hne, eq_top_iff]
  have htop : puiseuxOrder (ϕ - ϕ) = ⊤ := by rw [sub_self, puiseuxOrder_zero]
  exact htop ▸ Finset.le_sup' (fun β ↦ puiseuxOrder (ϕ - β)) hmem

/-- Any real Newton–Puiseux root $\phi$ of $f$ of order at least `1` satisfies
$\ell(\phi) \le \mathscr{L}_+(V_f, V_g)$. -/
theorem arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left
    {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hf_root : substPuiseux f ϕ = 0) :
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
      separationLojasiewiczPlus f g := by
  classical
  have hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  have hϕ_rf : ϕ ∈ realPuiseuxRoots f :=
    (mem_realPuiseuxRoots_iff hf).mpr ⟨⟨hϕ_pos, hf_root⟩, hϕ_real⟩
  by_cases hϕ_rg : ϕ ∈ realPuiseuxRoots g
  · have htop_f : orderDist ϕ (realPuiseuxRoots f) = ⊤ := orderDist_eq_top_of_mem hϕ_rf
    have htop_g : orderDist ϕ (realPuiseuxRoots g) = ⊤ := orderDist_eq_top_of_mem hϕ_rg
    simp only [arcSeparationExp_def, htop_f, htop_g, min_self]
    exact one_le_separationLojasiewiczPlus f g
  · have hg_not_root : substPuiseux g ϕ ≠ 0 := fun hg0' ↦
      hϕ_rg ((mem_realPuiseuxRoots_iff hg).mpr ⟨⟨hϕ_pos, hg0'⟩, hϕ_real⟩)
    obtain ⟨γ₂, hγ₂_g, hγ₂_ord⟩ :=
      exists_puiseuxRoot_order_sub_eq_newtonEdgeSlope hg hg0 hϕ_pos (fun hr ↦ hg_not_root hr.2)
    let ρ : ℚ := newtonEdgeSlope g ϕ m_g
    have hϕ_γ₂_ord : puiseuxOrder (ϕ - γ₂) = (ρ : WithTop ℚ) := by
      have hneg : ϕ - γ₂ = -(γ₂ - ϕ) := by ring
      rw [hneg, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def, hγ₂_ord]
    have hϕ_γ₂_ne : ϕ ≠ γ₂ := by
      intro heq
      rw [heq, sub_self, puiseuxOrder_zero] at hϕ_γ₂_ord
      exact WithTop.top_ne_coe hϕ_γ₂_ord
    have hpair_real : IsRealPairApprox ϕ γ₂ := ⟨hϕ_γ₂_ne, fun q _ ↦ hϕ_real q⟩
    let c := genericSeparationParam f g
    obtain ⟨hc0, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
    have hϕ_fg : ϕ ∈ puiseuxRoots (fun x y ↦ f x y * g x y) := by
      rw [puiseuxRoots_mul hf hg]
      exact Finset.mem_union_left _ ((mem_realPuiseuxRoots_iff_mem_and f ϕ).mp hϕ_rf).1
    have hγ₂_fg : γ₂ ∈ puiseuxRoots (fun x y ↦ f x y * g x y) := by
      rw [puiseuxRoots_mul hf hg]; exact Finset.mem_union_right _ hγ₂_g
    let ϕ₁₂ := pairApprox ϕ γ₂ c
    have hϕ₁₂_mem : ϕ₁₂ ∈
        realPairApproxFinset (puiseuxRoots (fun x y ↦ f x y * g x y)) c := by
      rw [realPairApproxFinset_def, Finset.mem_image]
      exact ⟨(ϕ, γ₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hϕ_fg, hγ₂_fg⟩, hpair_real⟩, rfl⟩
    have hϕ₁₂_eq : ϕ₁₂ = truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
      simp [ϕ₁₂, pairApprox_def, hϕ_γ₂_ord, rhoApprox_def]
    have hρ1 : 1 ≤ ρ :=
      one_le_newtonEdgeSlope_of_one_le_order hg hg0 hϕ1 (fun hr ↦ hg_not_root hr.2)
    have hdist_g_le : orderDist ϕ (realPuiseuxRoots g) ≤ (ρ : WithTop ℚ) :=
      lemma_distant_sliding_part1 hg hg0 hϕ_pos hg_not_root
        (fun β hβ ↦ (mem_realPuiseuxRoots_iff hg).mp hβ) (Or.inr hρ1)
    let R_h : Finset PuiseuxSeries := by
      classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g
    have hdist_h_le : orderDist ϕ R_h ≤ (ρ : WithTop ℚ) :=
      (orderDist_le_of_subset hϕ1 Finset.inter_subset_right
        (fun β hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hβ)).trans hdist_g_le
    have hdist_g_eq : orderDist ϕ₁₂ (realPuiseuxRoots g) = orderDist ϕ (realPuiseuxRoots g) := by
      rw [hϕ₁₂_eq]
      exact orderDist_truncLt_add_single_eq_of_le hdist_g_le fun β hβ ↦
        hgen hϕ_fg hγ₂_fg hϕ_γ₂_ne hϕ_γ₂_ord β (Or.inr (Or.inl hβ))
    have hdist_h_eq : orderDist ϕ₁₂ R_h = orderDist ϕ R_h := by
      rw [hϕ₁₂_eq]
      exact orderDist_truncLt_add_single_eq_of_le hdist_h_le fun β hβ ↦
        hgen hϕ_fg hγ₂_fg hϕ_γ₂_ne hϕ_γ₂_ord β (Or.inr (Or.inr hβ))
    have hdist_f_top : orderDist ϕ (realPuiseuxRoots f) = ⊤ := orderDist_eq_top_of_mem hϕ_rf
    have hge_f : (ρ : WithTop ℚ) ≤ orderDist ϕ₁₂ (realPuiseuxRoots f) := by
      rw [orderDist_of_nonempty ⟨ϕ, hϕ_rf⟩]
      refine le_trans ?_ (Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ₁₂ - γ)) hϕ_rf)
      have hsub_ϕ : ϕ₁₂ - ϕ =
          (-(ϕ - truncLt ϕ ρ)) + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
        rw [hϕ₁₂_eq]; ring
      rw [hsub_ϕ]
      refine le_trans (le_min ?_ ?_) (min_le_puiseuxOrder_add _ _)
      · rw [puiseuxOrder_def (-(ϕ - truncLt ϕ ρ)), AddValuation.map_neg, ← puiseuxOrder_def]
        exact le_puiseuxOrder_sub_truncLt ϕ ρ
      · rw [puiseuxOrder_single ρ (Complex.ofReal_ne_zero.mpr hc0)]
    have hmin_eq : min (orderDist ϕ₁₂ (realPuiseuxRoots f)) (orderDist ϕ₁₂ (realPuiseuxRoots g)) =
        min (orderDist ϕ (realPuiseuxRoots f)) (orderDist ϕ (realPuiseuxRoots g)) := by
      rw [hdist_f_top, hdist_g_eq, min_top_left, min_eq_right (hdist_g_le.trans hge_f)]
    have hell_eq : arcSeparationExp ϕ₁₂ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h =
        arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h := by
      simp only [arcSeparationExp_def, hmin_eq, hdist_h_eq]
    rw [← hell_eq, separationLojasiewiczPlus_def]
    exact arcSeparationExp_le_separationExpPlus_of_mem hϕ₁₂_mem

/-- Symmetric single-branch bound: any real Newton–Puiseux root $\phi$ of $g$ of order at least
`1` satisfies $\ell(\phi) \le \mathscr{L}_+(V_f, V_g)$. -/
theorem arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right
    {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g) (hf0 : f 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hg_root : substPuiseux g ϕ = 0) :
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
      separationLojasiewiczPlus f g := by
  classical
  have hinter : (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) =
      (by classical exact realPuiseuxRoots g ∩ realPuiseuxRoots f) := Finset.inter_comm _ _
  rw [arcSeparationExp_comm, hinter, separationLojasiewiczPlus_comm]
  exact arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left hg hf hf0 hϕ1 hϕ_real hg_root

private theorem lemma_claim1_not_lt {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) (hg_not_root : substPuiseux g ϕ ≠ 0)
    (hslope_lt : newtonEdgeSlope g ϕ m_g < newtonEdgeSlope f ϕ m_f) :
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
      separationLojasiewiczPlus f g := by
  classical
  have hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  obtain ⟨γ₁, hγ₁_f, hγ₁_ord⟩ :=
    exists_puiseuxRoot_order_sub_eq_newtonEdgeSlope hf hf0 hϕ_pos (fun hr ↦ hf_not_root hr.2)
  obtain ⟨γ₂, hγ₂_g, hγ₂_ord⟩ :=
    exists_puiseuxRoot_order_sub_eq_newtonEdgeSlope hg hg0 hϕ_pos (fun hr ↦ hg_not_root hr.2)
  let ρ : ℚ := newtonEdgeSlope g ϕ m_g
  have hγ₁₂_ord : puiseuxOrder (γ₁ - γ₂) = (ρ : WithTop ℚ) := by
    have hsub : γ₁ - γ₂ = (-(γ₂ - ϕ)) + (γ₁ - ϕ) := by ring
    rw [hsub, puiseuxOrder_add_eq_left]
    · rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hγ₂_ord
    · rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def, hγ₂_ord, hγ₁_ord]
      exact WithTop.coe_lt_coe.mpr hslope_lt
  have hγ₁₂_ne : γ₁ ≠ γ₂ := by
    intro heq
    rw [heq, sub_self, puiseuxOrder_zero] at hγ₁₂_ord
    exact WithTop.top_ne_coe hγ₁₂_ord
  have hpair_real : IsRealPairApprox γ₁ γ₂ := by
    refine ⟨hγ₁₂_ne, fun q hq ↦ ?_⟩
    rw [hγ₁₂_ord] at hq
    have hq_lt : q < newtonEdgeSlope f ϕ m_f :=
      (WithTop.coe_lt_coe.mp hq).trans hslope_lt
    have h0 : puiseuxCoeff (γ₁ - ϕ) q = 0 :=
      (coe_le_puiseuxOrder_iff.mp hγ₁_ord.ge) q hq_lt
    rw [puiseuxCoeff_sub, sub_eq_zero] at h0
    rw [h0]
    exact hϕ_real q
  let c := genericSeparationParam f g
  obtain ⟨_, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
  have hγ₁_fg : γ₁ ∈ puiseuxRoots (fun x y ↦ f x y * g x y) := by
    rw [puiseuxRoots_mul hf hg]; exact Finset.mem_union_left _ hγ₁_f
  have hγ₂_fg : γ₂ ∈ puiseuxRoots (fun x y ↦ f x y * g x y) := by
    rw [puiseuxRoots_mul hf hg]; exact Finset.mem_union_right _ hγ₂_g
  let ϕ₁₂ := pairApprox γ₁ γ₂ c
  have hϕ₁₂_mem : ϕ₁₂ ∈
      realPairApproxFinset (puiseuxRoots (fun x y ↦ f x y * g x y)) c := by
    rw [realPairApproxFinset_def, Finset.mem_image]
    exact ⟨(γ₁, γ₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hγ₁_fg, hγ₂_fg⟩, hpair_real⟩, rfl⟩
  have htrunc : truncLt γ₁ ρ = truncLt ϕ ρ := by
    rw [truncLt_eq_iff]; intro q hq
    have h0 : puiseuxCoeff (γ₁ - ϕ) q = 0 :=
      (coe_le_puiseuxOrder_iff.mp hγ₁_ord.ge) q (hq.trans hslope_lt)
    exact sub_eq_zero.mp (puiseuxCoeff_sub γ₁ ϕ q ▸ h0)
  have hϕ₁₂_eq : ϕ₁₂ = truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
    simp [ϕ₁₂, pairApprox_def, hγ₁₂_ord, rhoApprox_def, htrunc]
  have hρ1 : 1 ≤ ρ :=
    one_le_newtonEdgeSlope_of_one_le_order hg hg0 hϕ1 (fun hr ↦ hg_not_root hr.2)
  have hdist_g_le : orderDist ϕ (realPuiseuxRoots g) ≤ (ρ : WithTop ℚ) :=
    lemma_distant_sliding_part1 hg hg0 hϕ_pos hg_not_root
      (fun β hβ ↦ (mem_realPuiseuxRoots_iff hg).mp hβ) (Or.inr hρ1)
  let R_h : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g
  have hdist_h_le : orderDist ϕ R_h ≤ (ρ : WithTop ℚ) :=
    (orderDist_le_of_subset hϕ1 Finset.inter_subset_right
      (fun β hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hβ)).trans hdist_g_le
  have hdist_g_eq : orderDist ϕ₁₂ (realPuiseuxRoots g) = orderDist ϕ (realPuiseuxRoots g) := by
    rw [hϕ₁₂_eq]
    exact orderDist_truncLt_add_single_eq_of_le hdist_g_le fun β hβ ↦ by
      rw [← htrunc]
      exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inr (Or.inl hβ))
  have hdist_h_eq : orderDist ϕ₁₂ R_h = orderDist ϕ R_h := by
    rw [hϕ₁₂_eq]
    exact orderDist_truncLt_add_single_eq_of_le hdist_h_le fun β hβ ↦ by
      rw [← htrunc]
      exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inr (Or.inr hβ))
  have hmin_eq : min (orderDist ϕ₁₂ (realPuiseuxRoots f)) (orderDist ϕ₁₂ (realPuiseuxRoots g)) =
      min (orderDist ϕ (realPuiseuxRoots f)) (orderDist ϕ (realPuiseuxRoots g)) := by
    by_cases hle_f : orderDist ϕ (realPuiseuxRoots f) ≤ (ρ : WithTop ℚ)
    · have hdist_f_eq : orderDist ϕ₁₂ (realPuiseuxRoots f) = orderDist ϕ (realPuiseuxRoots f) := by
        rw [hϕ₁₂_eq]
        exact orderDist_truncLt_add_single_eq_of_le hle_f fun β hβ ↦ by
          rw [← htrunc]
          exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inl hβ)
      rw [hdist_f_eq, hdist_g_eq]
    · push Not at hle_f
      have hge_f : (ρ : WithTop ℚ) ≤ orderDist ϕ₁₂ (realPuiseuxRoots f) := by
        rw [hϕ₁₂_eq]; exact orderDist_truncLt_add_single_ge_min hle_f
      rw [hdist_g_eq, min_eq_right (hdist_g_le.trans hge_f),
        min_eq_right (hdist_g_le.trans hle_f.le)]
  have hell_eq : arcSeparationExp ϕ₁₂ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h =
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h := by
    simp only [arcSeparationExp_def, hmin_eq, hdist_h_eq]
  rw [← hell_eq, separationLojasiewiczPlus_def]
  exact arcSeparationExp_le_separationExpPlus_of_mem hϕ₁₂_mem

private theorem unique_real_root_of_poly (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (hreal : ∀ k : ℕ, (P.coeff k).im = 0)
    (huniq : ∀ c₁ c₂ : ℂ, P.eval c₁ = 0 → P.eval c₂ = 0 → c₁ = c₂) :
    ∃ c₀ : ℝ, P.eval (c₀ : ℂ) = 0 ∧ ∀ z : ℂ, P.eval z = 0 → z = (c₀ : ℂ) := by
  have hdeg_ne : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root P hdeg_ne
  have hconj_eval : P.eval (starRingEnd ℂ z₀) = 0 := by
    let P_re : ℝ[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial k (P.coeff k).re
    have hP_eq : P = P_re.map (algebraMap ℝ ℂ) := by
      ext k
      dsimp only [P_re]
      rw [Polynomial.coeff_map]
      change _ = algebraMap ℝ ℂ ((Polynomial.lcoeff ℝ k) _)
      rw [map_sum, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hk : k ∈ Finset.range (P.natDegree + 1)
      · rw [Finset.sum_eq_single k]
        · rw [Finsupp.single_eq_same]; exact Complex.ext rfl (hreal k)
        · intro x _ hxk; simp [hxk]
        · intro hnot; exact absurd hk hnot
      · rw [Finset.sum_eq_zero]
        · have hge : P.natDegree < k := by simp at hk; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
        · intro x hx; have hxk : x ≠ k := fun h ↦ hk (h ▸ hx); simp [hxk]
    have hev : Polynomial.aeval (starRingEnd ℂ z₀) P_re =
        starRingEnd ℂ (Polynomial.aeval z₀ P_re) :=
      Polynomial.aeval_conj P_re z₀
    have hev' : Polynomial.eval (starRingEnd ℂ z₀) P =
        starRingEnd ℂ (Polynomial.eval z₀ P) := by
      simpa only [hP_eq, Polynomial.aeval_def, Polynomial.eval_map] using hev
    rw [hev', hz₀, map_zero]
  have hconj_eq : starRingEnd ℂ z₀ = z₀ := huniq _ _ hconj_eval hz₀
  have him0 : z₀.im = 0 := Complex.conj_eq_iff_im.mp hconj_eq
  have hz₀_re : z₀ = (z₀.re : ℂ) := Complex.ext rfl him0
  exact ⟨z₀.re, hz₀_re ▸ hz₀, fun z hz ↦ (huniq z z₀ hz hz₀).trans hz₀_re⟩

/-- If a real Puiseux arc $\phi$ of order at least `1` satisfies
$\ell(\phi) > \mathscr{L}_+(V_f, V_g)$, then the highest Newton edges of $f$ and $g$ relative to
$\phi$ have equal slopes $\tan\theta_{F_1} = \tan\theta_{G_1}$, and the product polynomial
$\mathcal{E}_{F_1}\mathcal{E}_{G_1}$ has a unique complex root $c_0$, which is real. -/
theorem lemma_claim1 {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hell_gt : separationLojasiewiczPlus f g <
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) :
    newtonEdgeSlope f ϕ m_f = newtonEdgeSlope g ϕ m_g ∧
      ∃ c₀ : ℝ, (newtonEdgePoly f ϕ m_f * newtonEdgePoly g ϕ m_g).eval (c₀ : ℂ) = 0 ∧
        ∀ z : ℂ, (newtonEdgePoly f ϕ m_f * newtonEdgePoly g ϕ m_g).eval z = 0 →
          z = (c₀ : ℂ) := by
  classical
  have hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  have hf_not_root : substPuiseux f ϕ ≠ 0 := fun hf0' ↦
    not_le_of_gt hell_gt
      (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left hf hg hg0 hϕ1 hϕ_real hf0')
  have hg_not_root : substPuiseux g ϕ ≠ 0 := fun hg0' ↦
    not_le_of_gt hell_gt
      (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right hf hg hf0 hϕ1 hϕ_real hg0')
  have hslope_eq : newtonEdgeSlope f ϕ m_f = newtonEdgeSlope g ϕ m_g := by
    rcases lt_trichotomy (newtonEdgeSlope f ϕ m_f) (newtonEdgeSlope g ϕ m_g) with hlt | heq | hgt
    · exfalso
      have hc := lemma_claim1_not_lt hg hf hg0 hf0 hϕ1 hϕ_real hg_not_root hf_not_root hlt
      have hinter : (by classical exact realPuiseuxRoots g ∩ realPuiseuxRoots f) =
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := Finset.inter_comm _ _
      rw [arcSeparationExp_comm, hinter, separationLojasiewiczPlus_comm] at hc
      exact not_le_of_gt hell_gt hc
    · exact heq
    · exact absurd (lemma_claim1_not_lt hf hg hf0 hg0 hϕ1 hϕ_real hf_not_root hg_not_root hgt)
        (not_le_of_gt hell_gt)
  refine ⟨hslope_eq, ?_⟩
  let P := newtonEdgePoly f ϕ m_f * newtonEdgePoly g ϕ m_g
  have hfg : IsMiniRegularInX (fun x y ↦ f x y * g x y) (m_f + m_g) := hf.mul hg
  have hfg0 : f 0 0 * g 0 0 = 0 := by simp [hf0]
  have hfg_not_root : substPuiseux (fun x y ↦ f x y * g x y) ϕ ≠ 0 := by
    rw [substPuiseux_mul f g hf.1 hg.1 hϕ_pos]; exact mul_ne_zero hf_not_root hg_not_root
  have hP_eq : P = newtonEdgePoly (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) :=
    (newtonEdgePoly_mul_of_slope_eq hf hg hf0 hg0 hϕ_pos hf_not_root hg_not_root hslope_eq).symm
  obtain ⟨hfg_ord, hhfg_ord⟩ := exists_puiseuxOrder_eq_coe hfg_not_root
  obtain ⟨_, _, _, _, k₀, hk₀, hdot_k₀⟩ := newtonEdgeSlope_spec hfg hfg0 hhfg_ord
  have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
  have hk₀_le : k₀ ≤ m_f + m_g := (Finset.mem_Icc.mp hk₀).2
  have hdeg : 1 ≤ P.natDegree := by
    rw [hP_eq]
    refine le_trans hk₀_1 (Polynomial.le_natDegree_of_ne_zero ?_)
    simp only [newtonEdgePoly_def, hhfg_ord]
    change (Polynomial.lcoeff ℂ k₀) _ ≠ 0
    rw [map_sum, Finset.sum_eq_single k₀]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]; exact hdot_k₀
    · intro x _ hxk; simp [Polynomial.coeff_monomial, hxk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_real : ∀ k : ℕ, (P.coeff k).im = 0 := by
    intro k
    rw [hP_eq]
    simp only [newtonEdgePoly_def, hhfg_ord]
    change ((Polynomial.lcoeff ℂ k) _).im = 0
    rw [map_sum, Complex.im_sum]
    apply Finset.sum_eq_zero; intro x _
    by_cases hxk : x = k
    · rw [hxk]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]
      exact (IsRealPuiseux.shiftSeries _ hϕ_real k) _
    · simp [Polynomial.coeff_monomial, hxk]
  refine unique_real_root_of_poly P hdeg hP_real fun c₁ c₂ hc₁ hc₂ ↦ ?_
  by_contra hne12
  let ρ : ℚ := newtonEdgeSlope f ϕ m_f
  have hρ_fg : newtonEdgeSlope (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) = ρ := by
    rw [newtonEdgeSlope_mul hf hg hf0 hg0 hϕ_pos hf_not_root hg_not_root, ← hslope_eq, max_self]
  rw [hP_eq] at hc₁ hc₂
  obtain ⟨γ₁, hγ₁_fg, _, hγ₁_gt⟩ :=
    exists_sliding_puiseuxRoot hfg hfg0 hϕ_pos (fun hr ↦ hfg_not_root hr.2) hc₁
  obtain ⟨γ₂, hγ₂_fg, _, hγ₂_gt⟩ :=
    exists_sliding_puiseuxRoot hfg hfg0 hϕ_pos (fun hr ↦ hfg_not_root hr.2) hc₂
  rw [hρ_fg] at hγ₁_gt hγ₂_gt
  let Δ₁ := γ₁ - (ϕ + TauCeti.puiseuxField.single ℂ ρ c₁)
  let Δ₂ := γ₂ - (ϕ + TauCeti.puiseuxField.single ℂ ρ c₂)
  have hγ₁₂_sub : γ₁ - γ₂ =
      TauCeti.puiseuxField.single ℂ ρ (c₁ - c₂) + (Δ₁ - Δ₂) := by
    dsimp only [Δ₁, Δ₂]
    ext q; simp [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single]; split_ifs <;> ring
  have hΔ₁₂_gt : (ρ : WithTop ℚ) < puiseuxOrder (Δ₁ - Δ₂) := by
    rw [sub_eq_add_neg]
    refine lt_of_lt_of_le (lt_min hγ₁_gt ?_) (min_le_puiseuxOrder_add Δ₁ (-Δ₂))
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
    exact hγ₂_gt
  have hγ₁₂_ord : puiseuxOrder (γ₁ - γ₂) = (ρ : WithTop ℚ) := by
    rw [hγ₁₂_sub, puiseuxOrder_add_eq_left]
    · exact puiseuxOrder_single ρ (sub_ne_zero.mpr hne12)
    · rw [puiseuxOrder_single ρ (sub_ne_zero.mpr hne12)]; exact hΔ₁₂_gt
  have hγ₁₂_ne : γ₁ ≠ γ₂ := by
    intro heq
    rw [heq, sub_self, puiseuxOrder_zero] at hγ₁₂_ord
    exact WithTop.top_ne_coe hγ₁₂_ord
  have hpair_real : IsRealPairApprox γ₁ γ₂ := by
    refine ⟨hγ₁₂_ne, fun q hq ↦ ?_⟩
    rw [hγ₁₂_ord] at hq
    have hq_lt : q < ρ := WithTop.coe_lt_coe.mp hq
    have h0 : puiseuxCoeff (γ₁ - ϕ) q = 0 := by
      have hsub : γ₁ - ϕ = TauCeti.puiseuxField.single ℂ ρ c₁ + Δ₁ := by dsimp only [Δ₁]; ring
      rw [hsub, puiseuxCoeff_add, puiseuxCoeff_single,
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm (ne_of_lt hq_lt)),
        (coe_lt_puiseuxOrder_iff.mp hγ₁_gt) q hq_lt.le, add_zero]
    rw [puiseuxCoeff_sub, sub_eq_zero] at h0
    rw [h0]
    exact hϕ_real q
  let c := genericSeparationParam f g
  obtain ⟨_, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
  let φ₁₂ := pairApprox γ₁ γ₂ c
  have hφ₁₂_mem : φ₁₂ ∈
      realPairApproxFinset (puiseuxRoots (fun x y ↦ f x y * g x y)) c := by
    rw [realPairApproxFinset_def, Finset.mem_image]
    exact ⟨(γ₁, γ₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hγ₁_fg, hγ₂_fg⟩, hpair_real⟩, rfl⟩
  have hρ1 : 1 ≤ ρ :=
    one_le_newtonEdgeSlope_of_one_le_order hf hf0 hϕ1 (fun hr ↦ hf_not_root hr.2)
  have htrunc : truncLt γ₁ ρ = truncLt ϕ ρ := by
    rw [truncLt_eq_iff]; intro q hq
    have h0 : puiseuxCoeff (γ₁ - ϕ) q = 0 := by
      have hsub : γ₁ - ϕ = TauCeti.puiseuxField.single ℂ ρ c₁ + Δ₁ := by dsimp only [Δ₁]; ring
      rw [hsub, puiseuxCoeff_add, puiseuxCoeff_single,
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm (ne_of_lt hq)),
        (coe_lt_puiseuxOrder_iff.mp hγ₁_gt) q hq.le, add_zero]
    exact sub_eq_zero.mp (puiseuxCoeff_sub γ₁ ϕ q ▸ h0)
  have hφ₁₂_eq : φ₁₂ = truncLt ϕ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
    simp [φ₁₂, pairApprox_def, hγ₁₂_ord, rhoApprox_def, htrunc]
  have hdist_f_le : orderDist ϕ (realPuiseuxRoots f) ≤ (ρ : WithTop ℚ) :=
    lemma_distant_sliding_part1 hf hf0 hϕ_pos hf_not_root
      (fun β hβ ↦ (mem_realPuiseuxRoots_iff hf).mp hβ) (Or.inr hρ1)
  have hdist_g_le : orderDist ϕ (realPuiseuxRoots g) ≤ (ρ : WithTop ℚ) := by
    rw [show ρ = newtonEdgeSlope g ϕ m_g from hslope_eq]
    exact lemma_distant_sliding_part1 hg hg0 hϕ_pos hg_not_root
      (fun β hβ ↦ (mem_realPuiseuxRoots_iff hg).mp hβ) (Or.inr (hslope_eq ▸ hρ1))
  let R_h : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g
  have hdist_h_le : orderDist ϕ R_h ≤ (ρ : WithTop ℚ) :=
    (orderDist_le_of_subset hϕ1 Finset.inter_subset_left
      (fun β hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ)).trans hdist_f_le
  have hdist_f_eq : orderDist φ₁₂ (realPuiseuxRoots f) = orderDist ϕ (realPuiseuxRoots f) := by
    rw [hφ₁₂_eq]; exact orderDist_truncLt_add_single_eq_of_le hdist_f_le fun β hβ ↦ by
      rw [← htrunc]
      exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inl hβ)
  have hdist_g_eq : orderDist φ₁₂ (realPuiseuxRoots g) = orderDist ϕ (realPuiseuxRoots g) := by
    rw [hφ₁₂_eq]; exact orderDist_truncLt_add_single_eq_of_le hdist_g_le fun β hβ ↦ by
      rw [← htrunc]
      exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inr (Or.inl hβ))
  have hdist_h_eq : orderDist φ₁₂ R_h = orderDist ϕ R_h := by
    rw [hφ₁₂_eq]; exact orderDist_truncLt_add_single_eq_of_le hdist_h_le fun β hβ ↦ by
      rw [← htrunc]
      exact hgen hγ₁_fg hγ₂_fg hγ₁₂_ne hγ₁₂_ord β (Or.inr (Or.inr hβ))
  have hell_eq : arcSeparationExp φ₁₂ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h =
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h := by
    simp only [arcSeparationExp_def, hdist_f_eq, hdist_g_eq, hdist_h_eq]
  change separationLojasiewiczPlus f g <
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g) R_h at hell_gt
  rw [← hell_eq, separationLojasiewiczPlus_def] at hell_gt
  exact not_le_of_gt hell_gt (arcSeparationExp_le_separationExpPlus_of_mem hφ₁₂_mem)

end Papers.arxiv_2603_15532
