module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.TreeGame
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Tactic

/-!
# Cookie Probability Space, Game Values, and Extensive-Form Saddle-Point Equivalence

This module defines the i.i.d. uniform $\{\pm 1\}$ edge cookie measure on the infinite $d$-ary tree
$\mathbb{T}_d$ (`CookieSpace`, `cookieBaseMeasure`, `cookieMeasure`), establishes its
measure-preserving symmetries (`cookieFlip`, `subtreeShift`), defines the recursive finite-horizon
$V'_n(v)$, and $V_n^\tau(v)$, and proves their parity, locality, distributional invariance,
boundary monotonicity/stability bounds, and two-player extensive-form saddle-point equivalence
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.CookieSpace`, `cookieBaseMeasure`, `cookieMeasure`, `edgeCookie`,
  `childCookie`, `cookieFlip`, `subtreeShift`: i.i.d. uniform $\{\pm 1\}$ edge cookies on
  $\mathbb{T}_d$ and their measure-preserving transformations.
* `Papers.arxiv_2605_11539.horizonGameValue`, `gameValueAt`, `gameValue`,
  `oddHorizonGameValueAt`, `boundaryGameValueAt`: finite-horizon min-max game values on
  $\mathbb{T}_d$.
* `Papers.arxiv_2605_11539.Player1Strategy`, `Player2Strategy`, `playGame`, `strategyPayoff`,
  `gameValue_eq_saddle_point`: extensive-form zero-sum game formulation and minimax
  characterization.

## Source correspondence

* Section 1 & Section 1.2 (`minmax_tree.tex`, lines 43–61, 229–248, 444–456, 638–641):
  i.i.d. $\{\pm 1\}$ edge cookies $X_e$, recursive game values $V_n(v)$, odd-depth auxiliary game
  values $V'_n(v)$, general boundary values $V^\tau_n(v)$, and extensive-form payoff duality.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_11539

/-! ### 1. Cookie Probability Space and Symmetries -/

/-- The non-root vertices of $\mathbb{T}_d$, indexing the edges $\{v, \mathrm{parent}(v)\}$ of the
tree $\mathbb{T}_d$. -/
abbrev NonRootTreeVertex (d : ℕ) : Type := {v : TreeVertex d // v ≠ treeRoot d}

/-- Cookie values in `ℤ` restricted to `±1`. -/
def IsCookieVal (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem isCookieVal_def (x : ℤ) : IsCookieVal x ↔ x = 1 ∨ x = -1 := by rfl

@[simp, grind =]
theorem isCookieVal_neg_iff {x : ℤ} : IsCookieVal (-x) ↔ IsCookieVal x := by
  simp only [isCookieVal_def]
  omega

/-- Product probability space $\Omega = \mathbb{Z}^{\mathbb{T}_d \setminus \{\rho\}}$ carrying the
edge cookies $(X_v)_{v \neq \rho}$. -/
abbrev CookieSpace (d : ℕ) : Type := NonRootTreeVertex d → ℤ

/-- Single-edge uniform cookie law $\frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1}$ on `ℤ`. -/
noncomputable def cookieBaseMeasure : Measure ℤ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1 : ℤ) ⟨1 / 2, by norm_num⟩

theorem cookieBaseMeasure_def :
    cookieBaseMeasure =
      ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1 : ℤ) ⟨1 / 2, by norm_num⟩ := by rfl

instance instIsProbabilityMeasureCookieBase : IsProbabilityMeasure cookieBaseMeasure := by
  rw [cookieBaseMeasure_def]
  infer_instance

theorem cookieBaseMeasure_singleton_one : cookieBaseMeasure {1} = 1 / 2 := by
  rw [cookieBaseMeasure_def, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem]
  · rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    change ENNReal.ofReal (1 / 2) = 1 / 2
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
  · exact MeasurableSet.of_discrete
  · simp
  · simp

theorem cookieBaseMeasure_singleton_neg_one : cookieBaseMeasure {-1} = 1 / 2 := by
  rw [cookieBaseMeasure_def, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem]
  · rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have hsub : (1 : ℝ) - (⟨(1 : ℝ) / 2, by norm_num⟩ : unitInterval) = 1 / 2 := by norm_num
    rw [hsub, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
  · exact MeasurableSet.of_discrete
  · simp
  · simp

@[simp]
theorem cookieBaseMeasure_map_neg :
    cookieBaseMeasure.map (fun x : ℤ ↦ -x) = cookieBaseMeasure := by
  rw [cookieBaseMeasure_def, ProbabilityTheory.map_bernoulliMeasure' _ _ measurable_neg]
  ext s hs
  classical
  rw [ProbabilityTheory.bernoulliMeasure_apply _ hs, ProbabilityTheory.bernoulliMeasure_apply _ hs]
  simp only [neg_neg]
  have hsymm : unitInterval.symm ⟨(1 : ℝ) / 2, by norm_num⟩ = ⟨(1 : ℝ) / 2, by norm_num⟩ := by
    ext; simp [unitInterval.coe_symm_eq]; norm_num
  split_ifs <;> simp_all

/-- The i.i.d. uniform $\{\pm 1\}$ product probability measure on `CookieSpace d`. -/
noncomputable def cookieMeasure (d : ℕ) : Measure (CookieSpace d) :=
  Measure.infinitePi (fun _ : NonRootTreeVertex d ↦ cookieBaseMeasure)

theorem cookieMeasure_def (d : ℕ) :
    cookieMeasure d = Measure.infinitePi (fun _ : NonRootTreeVertex d ↦ cookieBaseMeasure) := by
  rfl

instance instIsProbabilityMeasureCookieMeasure (d : ℕ) :
    IsProbabilityMeasure (cookieMeasure d) := by
  rw [cookieMeasure_def]
  infer_instance

/-- Cookie value $X_v(\omega)$ on the edge between a vertex $v$ and its parent (with default `1`
when $v = \rho$). -/
def edgeCookie {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) : ℤ :=
  if hv : v = treeRoot d then 1 else ω ⟨v, hv⟩

theorem edgeCookie_def {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) :
    edgeCookie ω v = if hv : v = treeRoot d then 1 else ω ⟨v, hv⟩ := by rfl

@[simp, grind =]
theorem edgeCookie_treeRoot {d : ℕ} (ω : CookieSpace d) : edgeCookie ω (treeRoot d) = 1 := by
  simp [edgeCookie_def]

@[simp, grind =]
theorem edgeCookie_treeChild {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) (i : Fin d) :
    edgeCookie ω (treeChild v i) = ω ⟨treeChild v i, treeChild_ne_treeRoot v i⟩ := by
  simp [edgeCookie_def, treeChild_ne_treeRoot]

/-- Cookie value $X_{v, u}(\omega)$ on the edge from $v$ to its child $u = v \cdot i$. -/
def childCookie {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) (i : Fin d) : ℤ :=
  ω ⟨treeChild v i, treeChild_ne_treeRoot v i⟩

theorem childCookie_def {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) (i : Fin d) :
    childCookie ω v i = ω ⟨treeChild v i, treeChild_ne_treeRoot v i⟩ := by rfl

theorem edgeCookie_treeChild_eq_childCookie {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d)
    (i : Fin d) : edgeCookie ω (treeChild v i) = childCookie ω v i :=
  edgeCookie_treeChild ω v i

/-- Measurability of evaluating `edgeCookie` at any vertex. -/
@[fun_prop]
theorem measurable_edgeCookie {d : ℕ} (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ edgeCookie ω v) := by
  by_cases hv : v = treeRoot d
  · simp [edgeCookie_def, hv]
  · simp only [edgeCookie_def, dite_eq_right hv]
    exact measurable_pi_apply (⟨v, hv⟩ : NonRootTreeVertex d)

@[fun_prop]
theorem measurable_childCookie {d : ℕ} (v : TreeVertex d) (i : Fin d) :
    Measurable (fun ω : CookieSpace d ↦ childCookie ω v i) :=
  measurable_pi_apply (⟨treeChild v i, treeChild_ne_treeRoot v i⟩ : NonRootTreeVertex d)

/-- Almost surely under `cookieMeasure d`, every edge cookie takes values in `{-1, 1}`. -/
theorem ae_forall_isCookieVal_edgeCookie (d : ℕ) :
    ∀ᵐ ω ∂(cookieMeasure d), ∀ v : TreeVertex d, IsCookieVal (edgeCookie ω v) := by
  have hsing : ∀ e : NonRootTreeVertex d, ∀ᵐ ω ∂(cookieMeasure d), IsCookieVal (ω e) := by
    intro e
    have hlaw : (cookieMeasure d).map (fun ω : CookieSpace d ↦ ω e) = cookieBaseMeasure := by
      rw [cookieMeasure_def, Measure.infinitePi_map_eval]
    have hnull : cookieBaseMeasure ({1, -1} : Set ℤ)ᶜ = 0 := by
      rw [cookieBaseMeasure_def, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem] <;>
        simp
    rw [ae_iff]
    have hpre : {ω : CookieSpace d | ¬IsCookieVal (ω e)} =
        (fun ω : CookieSpace d ↦ ω e) ⁻¹' ({1, -1} : Set ℤ)ᶜ := by
      ext ω
      simp [IsCookieVal]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply e) (MeasurableSet.of_discrete.compl), hlaw]
    exact hnull
  have _ : Countable (NonRootTreeVertex d) := Subtype.countable
  filter_upwards [ae_all_iff.mpr hsing] with ω hω v
  by_cases hv : v = treeRoot d
  · simp [edgeCookie_def, hv, IsCookieVal]
  · rw [edgeCookie_def, dite_eq_right hv]
    exact hω ⟨v, hv⟩

/-- Independence of the edge cookies `(fun e ω ↦ ω e)` across `NonRootTreeVertex d`. -/
theorem iIndepFun_cookieSpace (d : ℕ) :
    iIndepFun (fun e : NonRootTreeVertex d ↦ fun ω : CookieSpace d ↦ ω e) (cookieMeasure d) := by
  rw [cookieMeasure_def]
  exact iIndepFun_infinitePi
    (X := fun (_ : NonRootTreeVertex d) (x : ℤ) ↦ x) (fun _ ↦ measurable_id)

/-- Each edge cookie `ω ↦ ω e` has law `cookieBaseMeasure` under `cookieMeasure d`. -/
theorem hasLaw_cookie (d : ℕ) (e : NonRootTreeVertex d) :
    HasLaw (fun ω : CookieSpace d ↦ ω e) cookieBaseMeasure (cookieMeasure d) where
  aemeasurable := (measurable_pi_apply e).aemeasurable
  map_eq := by
    rw [cookieMeasure_def, Measure.infinitePi_map_eval]

/-- Sign-flip automorphism $\omega \mapsto -\omega$ on `CookieSpace d`. -/
def cookieFlip {d : ℕ} (ω : CookieSpace d) : CookieSpace d :=
  fun e ↦ -ω e

theorem cookieFlip_def {d : ℕ} (ω : CookieSpace d) : cookieFlip ω = fun e ↦ -ω e := by rfl

@[simp]
theorem cookieFlip_apply {d : ℕ} (ω : CookieSpace d) (e : NonRootTreeVertex d) :
    cookieFlip ω e = -ω e := by rfl

@[simp]
theorem edgeCookie_cookieFlip {d : ℕ} (ω : CookieSpace d) {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    edgeCookie (cookieFlip ω) v = -edgeCookie ω v := by
  simp [edgeCookie_def, hv]

@[simp]
theorem childCookie_cookieFlip {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) (i : Fin d) :
    childCookie (cookieFlip ω) v i = -childCookie ω v i := by
  rfl

@[fun_prop]
theorem measurable_cookieFlip (d : ℕ) : Measurable (@cookieFlip d) :=
  Measurable.of_eval fun e ↦ (measurable_pi_apply e).neg

/-- Sign-flipping all edge cookies preserves `cookieMeasure d`. -/
theorem measurePreserving_cookieFlip (d : ℕ) :
    MeasurePreserving (@cookieFlip d) (cookieMeasure d) (cookieMeasure d) where
  measurable := measurable_cookieFlip d
  map_eq := by
    rw [cookieMeasure_def]
    change (Measure.infinitePi fun _ : NonRootTreeVertex d ↦ cookieBaseMeasure).map
      (fun ω e ↦ -ω e) = _
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg)]
    simp_rw [cookieBaseMeasure_map_neg]

/-- Map sending `v ≠ ρ` to `u ++ v` as an injection on `NonRootTreeVertex d`. -/
private def subtreeEdgeMap {d : ℕ} (u : TreeVertex d) :
    NonRootTreeVertex d → NonRootTreeVertex d :=
  fun e ↦ ⟨u ++ e.1, fun h ↦ by
    have h0 : u ++ e.1 = [] := h.trans (treeRoot_def d)
    exact e.2 ((List.append_eq_nil_iff.mp h0).2.trans (treeRoot_def d).symm)⟩

private theorem subtreeEdgeMap_injective {d : ℕ} (u : TreeVertex d) :
    Function.Injective (subtreeEdgeMap u) := by
  intro e₁ e₂ h
  have h1 : u ++ e₁.1 = u ++ e₂.1 := congrArg Subtype.val h
  exact Subtype.ext (List.append_cancel_left h1)

/-- Subtree restriction map on `CookieSpace d`: for a root `u`, `(subtreeShift u ω)` reads the
cookies on the subtree below `u` as a configuration rooted at `treeRoot d`. -/
def subtreeShift {d : ℕ} (u : TreeVertex d) (ω : CookieSpace d) : CookieSpace d :=
  fun e ↦ ω ⟨u ++ e.1, fun h ↦ by
    have h0 : u ++ e.1 = [] := h.trans (treeRoot_def d)
    exact e.2 ((List.append_eq_nil_iff.mp h0).2.trans (treeRoot_def d).symm)⟩

theorem subtreeShift_def {d : ℕ} (u : TreeVertex d) (ω : CookieSpace d) :
    subtreeShift u ω = fun e ↦ ω ⟨u ++ e.1, fun h ↦ by
      have h0 : u ++ e.1 = [] := h.trans (treeRoot_def d)
      exact e.2 ((List.append_eq_nil_iff.mp h0).2.trans (treeRoot_def d).symm)⟩ := by rfl

@[simp]
theorem edgeCookie_subtreeShift {d : ℕ} (u : TreeVertex d) (ω : CookieSpace d)
    {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    edgeCookie (subtreeShift u ω) v = edgeCookie ω (u ++ v) := by
  have huv : u ++ v ≠ treeRoot d := fun h ↦ by
    have h0 : u ++ v = [] := h.trans (treeRoot_def d)
    exact hv ((List.append_eq_nil_iff.mp h0).2.trans (treeRoot_def d).symm)
  simp only [edgeCookie_def, dite_eq_right hv, dite_eq_right huv, subtreeShift_def]

@[simp]
theorem childCookie_subtreeShift {d : ℕ} (u : TreeVertex d) (ω : CookieSpace d)
    (v : TreeVertex d) (i : Fin d) :
    childCookie (subtreeShift u ω) v i = childCookie ω (u ++ v) i := by
  simp only [childCookie_def, subtreeShift_def, treeChild_def, List.append_assoc]

@[fun_prop]
theorem measurable_subtreeShift {d : ℕ} (u : TreeVertex d) :
    Measurable (@subtreeShift d u) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (subtreeEdgeMap u e)

/-- Shifting the cookie space to the subtree rooted at `u` preserves `cookieMeasure d`. -/
theorem measurePreserving_subtreeShift {d : ℕ} (u : TreeVertex d) :
    MeasurePreserving (@subtreeShift d u) (cookieMeasure d) (cookieMeasure d) where
  measurable := measurable_subtreeShift u
  map_eq := by
    rw [cookieMeasure_def]
    have hfun : @subtreeShift d u = fun ω e ↦ ω (subtreeEdgeMap u e) := rfl
    rw [hfun]
    exact Measure.map_infinitePi_infinitePi_of_inj (subtreeEdgeMap_injective u)

private def SubtreeEdgesFinset {d : ℕ} (u : TreeVertex d) (m : ℕ) :
    Finset (NonRootTreeVertex d) := by
  classical
  exact ((treeBall d m).filter (fun w ↦ u <+: w ∧ w ≠ u)).attach.image
    (fun w ↦ ⟨w.1, by
      have hw := Finset.mem_filter.mp w.2
      intro hroot
      have h0 : w.1 = [] := hroot.trans (treeRoot_def d)
      have hpref : u <+: ([] : List (Fin d)) := h0 ▸ hw.2.1
      have hu0 : u = [] := List.prefix_nil.mp hpref
      exact hw.2.2 (h0.trans hu0.symm)⟩)

private theorem mem_subtreeEdgesFinset_iff {d : ℕ} {u : TreeVertex d} {m : ℕ}
    {e : NonRootTreeVertex d} :
    e ∈ SubtreeEdgesFinset u m ↔ u <+: e.1 ∧ e.1 ≠ u ∧ e.1.length ≤ m := by
  simp only [SubtreeEdgesFinset, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_filter, mem_treeBall_iff, vertexHeight_def]
  constructor
  · rintro ⟨w, ⟨hwm, hw_pref, hw_ne⟩, he⟩
    have hev : w = e.1 := Subtype.ext_iff.mp he
    subst hev
    exact ⟨hw_pref, hw_ne, hwm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e.1, ⟨h3, h1, h2⟩, rfl⟩

/-- Subtree edge finsets at distinct vertices of the same height are disjoint. -/
private theorem disjoint_subtreeEdgesFinset_of_ne_same_height {d : ℕ} {u₁ u₂ : TreeVertex d}
    {m : ℕ} (hne : u₁ ≠ u₂) (hlen : u₁.length = u₂.length) :
    Disjoint (SubtreeEdgesFinset u₁ m) (SubtreeEdgesFinset u₂ m) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_subtreeEdgesFinset_iff] at he1 he2
  rcases he1.1 with ⟨t₁, ht₁⟩
  rcases he2.1 with ⟨t₂, ht₂⟩
  have heq : u₁ ++ t₁ = u₂ ++ t₂ := ht₁.trans ht₂.symm
  have hu : u₁ = u₂ := by
    have ht1 : (u₁ ++ t₁).take u₁.length = u₁ := List.take_left
    have ht2 : (u₂ ++ t₂).take u₁.length = u₂ := by rw [hlen]; exact List.take_left
    rw [← ht1, heq, ht2]
  exact hne hu

/-! ### 2. Finite-Horizon Game Values, Parity, Locality, Symmetries, and Strategies -/

/-- Recursive finite-horizon game value $V_{\le m}(v; \tau)$ computed from boundary values $\tau$ on
level $m$ (for $m$ arbitrary: even $m = 2n$ gives $V_n^\tau(v)$, odd $m = 2n+1$ gives $V'_n(v)$
when $\tau \equiv 0$). -/
def horizonGameValue {d : ℕ} (τ : TreeVertex d → ℤ) (m : ℕ) (ω : CookieSpace d)
    (v : TreeVertex d) : ℤ :=
  if h : m ≤ v.length then
    τ v
  else if hd0 : d = 0 then
    τ v
  else
    let vals := Finset.univ.image (fun i : Fin d ↦
      childCookie ω v i + horizonGameValue τ m ω (treeChild v i))
    have hne : vals.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
    if Even v.length then vals.max' hne else vals.min' hne
termination_by m - v.length
decreasing_by
  all_goals simp only [treeChild_def, List.length_append, List.length_singleton]; omega

/-- Standard $n$-round game value $V_n(v)$ with boundary condition $0$ at level $2n$. -/
def gameValueAt {d : ℕ} (n : ℕ) (ω : CookieSpace d) (v : TreeVertex d) : ℤ :=
  horizonGameValue (fun _ ↦ 0) (2 * n) ω v

/-- Root game value $V_n := V_n(\rho)$. -/
def gameValue {d : ℕ} (n : ℕ) (ω : CookieSpace d) : ℤ :=
  gameValueAt n ω (treeRoot d)

/-- Odd-depth auxiliary game value $V'_n(v)$ with boundary condition $0$ at level $2n + 1$. -/
def oddHorizonGameValueAt {d : ℕ} (n : ℕ) (ω : CookieSpace d) (v : TreeVertex d) : ℤ :=
  horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω v

/-- General-boundary $n$-round game value $V_n^\tau(v)$ with boundary condition $\tau$ at level
$2n$. -/
def boundaryGameValueAt {d : ℕ} (τ : TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d)
    (v : TreeVertex d) : ℤ :=
  horizonGameValue τ (2 * n) ω v

theorem gameValueAt_def {d : ℕ} (n : ℕ) (ω : CookieSpace d) (v : TreeVertex d) :
    gameValueAt n ω v = horizonGameValue (fun _ ↦ 0) (2 * n) ω v := by rfl

theorem gameValue_def {d : ℕ} (n : ℕ) (ω : CookieSpace d) :
    gameValue n ω = gameValueAt n ω (treeRoot d) := by rfl

theorem oddHorizonGameValueAt_def {d : ℕ} (n : ℕ) (ω : CookieSpace d) (v : TreeVertex d) :
    oddHorizonGameValueAt n ω v = horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω v := by rfl

theorem boundaryGameValueAt_def {d : ℕ} (τ : TreeVertex d → ℤ) (n : ℕ) (ω : CookieSpace d)
    (v : TreeVertex d) :
    boundaryGameValueAt τ n ω v = horizonGameValue τ (2 * n) ω v := by rfl

@[simp, grind =]
theorem horizonGameValue_of_le {d : ℕ} (τ : TreeVertex d → ℤ) {m : ℕ} (ω : CookieSpace d)
    {v : TreeVertex d} (hv : m ≤ v.length) :
    horizonGameValue τ m ω v = τ v := by
  rw [horizonGameValue]
  simp [hv]

theorem horizonGameValue_even_eq_max' {d : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) {m : ℕ}
    (ω : CookieSpace d) {v : TreeVertex d} (hv : v.length < m) (heven : IsEvenVertex v) :
    horizonGameValue τ m ω v =
      (Finset.univ.image (fun i : Fin d ↦
        childCookie ω v i + horizonGameValue τ m ω (treeChild v i))).max'
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩ := by
  rw [horizonGameValue]
  have hnot_le : ¬ m ≤ v.length := not_le_of_gt hv
  have hd0 : d ≠ 0 := by omega
  have hev : Even v.length := by simpa [vertexHeight_def] using (isEvenVertex_iff.mp heven)
  simp [hnot_le, hd0, hev]

theorem horizonGameValue_odd_eq_min' {d : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) {m : ℕ}
    (ω : CookieSpace d) {v : TreeVertex d} (hv : v.length < m) (hodd : IsOddVertex v) :
    horizonGameValue τ m ω v =
      (Finset.univ.image (fun i : Fin d ↦
        childCookie ω v i + horizonGameValue τ m ω (treeChild v i))).min'
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩ := by
  rw [horizonGameValue]
  have hnot_le : ¬ m ≤ v.length := not_le_of_gt hv
  have hd0 : d ≠ 0 := by omega
  have hnev : ¬ Even v.length := by
    rw [← vertexHeight_def, ← isEvenVertex_iff]
    exact not_isEvenVertex_iff.mpr hodd
  simp [hnot_le, hd0, hnev]

theorem horizonGameValue_even_eq_sup {d : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) {m : ℕ}
    (ω : CookieSpace d) {v : TreeVertex d} (hv : v.length < m) (heven : IsEvenVertex v) :
    horizonGameValue τ m ω v =
      (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦
        childCookie ω v i + horizonGameValue τ m ω (treeChild v i)) := by
  rw [horizonGameValue_even_eq_max' hd τ ω hv heven]
  set S := Finset.univ.image (fun i : Fin d ↦
    childCookie ω v i + horizonGameValue τ m ω (treeChild v i))
  have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
  have hne' : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  change S.max' hne = Finset.univ.sup' hne' _
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.le_sup' (fun j : Fin d ↦
      childCookie ω v j + horizonGameValue τ m ω (treeChild v j)) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem horizonGameValue_odd_eq_inf {d : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) {m : ℕ}
    (ω : CookieSpace d) {v : TreeVertex d} (hv : v.length < m) (hodd : IsOddVertex v) :
    horizonGameValue τ m ω v =
      (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦
        childCookie ω v i + horizonGameValue τ m ω (treeChild v i)) := by
  rw [horizonGameValue_odd_eq_min' hd τ ω hv hodd]
  set S := Finset.univ.image (fun i : Fin d ↦
    childCookie ω v i + horizonGameValue τ m ω (treeChild v i))
  have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
  have hne' : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  change S.min' hne = Finset.univ.inf' hne' _
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · rw [Finset.le_min'_iff]
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.inf'_le (fun j : Fin d ↦
      childCookie ω v j + horizonGameValue τ m ω (treeChild v j)) (Finset.mem_univ i)

/-- Measurability of `horizonGameValue τ m · v`. -/
@[fun_prop]
theorem measurable_horizonGameValue {d : ℕ} (τ : TreeVertex d → ℤ) (m : ℕ) (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ horizonGameValue τ m ω v) := by
  have hrec : ∀ k (v : TreeVertex d), m - v.length = k →
      Measurable (fun ω : CookieSpace d ↦ horizonGameValue τ m ω v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      by_cases hv : m ≤ v.length
      · simp [horizonGameValue_of_le τ _ hv]
      · by_cases hd0 : d = 0
        · simp [horizonGameValue, hv, hd0]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hvlt : v.length < m := Nat.lt_of_not_ge hv
          have ih_child : ∀ i : Fin d,
              Measurable (fun ω ↦ childCookie ω v i + horizonGameValue τ m ω (treeChild v i)) := by
            intro i
            refine (measurable_childCookie v i).add (ih (m - (treeChild v i).length) ?_ _ rfl)
            simp [treeChild_def]
            omega
          have hne' : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd1⟩, Finset.mem_univ _⟩
          rcases isEvenVertex_or_isOddVertex v with heven | hodd
          · have hfun : (fun ω ↦ horizonGameValue τ m ω v) =
                ((Finset.univ : Finset (Fin d)).sup' hne'
                  (fun i ω ↦ childCookie ω v i + horizonGameValue τ m ω (treeChild v i))) := by
              ext ω
              rw [horizonGameValue_even_eq_sup hd1 τ ω hvlt heven]
              rw [Finset.sup'_apply]
            rw [hfun]
            exact Finset.measurable_sup' _ fun i _ ↦ ih_child i
          · have hfun : (fun ω ↦ horizonGameValue τ m ω v) =
                -(Finset.univ : Finset (Fin d)).sup' hne'
                  (fun i ω ↦ -(childCookie ω v i + horizonGameValue τ m ω (treeChild v i))) := by
              ext ω
              rw [horizonGameValue_odd_eq_inf hd1 τ ω hvlt hodd]
              simp only [Pi.neg_apply, Finset.sup'_apply]
              apply le_antisymm
              · rw [le_neg, Finset.sup'_le_iff]
                intro i hi
                exact neg_le_neg (Finset.inf'_le _ hi)
              · exact Finset.le_inf' hne'
                  (fun j ↦ childCookie ω v j + horizonGameValue τ m ω (treeChild v j))
                  fun i hi ↦ neg_le.mp (Finset.le_sup' (fun j ↦
                    -(childCookie ω v j + horizonGameValue τ m ω (treeChild v j))) hi)
            rw [hfun]
            exact (Finset.measurable_sup' _ fun i _ ↦ (ih_child i).neg).neg
  exact hrec _ v rfl

@[fun_prop]
theorem measurable_gameValueAt {d : ℕ} (n : ℕ) (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ gameValueAt n ω v) :=
  measurable_horizonGameValue _ _ v

@[fun_prop]
theorem measurable_gameValue {d : ℕ} (n : ℕ) : Measurable (@gameValue d n) :=
  measurable_gameValueAt n (treeRoot d)

@[fun_prop]
theorem measurable_oddHorizonGameValueAt {d : ℕ} (n : ℕ) (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ oddHorizonGameValueAt n ω v) :=
  measurable_horizonGameValue _ _ v

@[fun_prop]
theorem measurable_boundaryGameValueAt {d : ℕ} (τ : TreeVertex d → ℤ) (n : ℕ)
    (v : TreeVertex d) :
    Measurable (fun ω : CookieSpace d ↦ boundaryGameValueAt τ n ω v) :=
  measurable_horizonGameValue _ _ v

/-- Parity preservation for $d \ge 1$ up to horizon `m`: if boundary values at level `m` match
the parity of `m`, and edge cookies are in `{±1}`, then `horizonGameValue τ m ω v` has the same
parity as `v.length` for every `v` with `v.length ≤ m`. -/
theorem even_horizonGameValue_iff {d : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) {m : ℕ}
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    (hτ : ∀ w : TreeVertex d, w.length = m → (Even (τ w) ↔ Even m))
    {v : TreeVertex d} (hv_le : v.length ≤ m) :
    Even (horizonGameValue τ m ω v) ↔ Even v.length := by
  have hrec : ∀ k (v : TreeVertex d), m - v.length = k → v.length ≤ m →
      (Even (horizonGameValue τ m ω v) ↔ Even v.length) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk hle
      by_cases hv : m = v.length
      · subst hv
        rw [horizonGameValue_of_le τ ω le_rfl]
        exact hτ v rfl
      · have hvlt : v.length < m := lt_of_le_of_ne hle (Ne.symm hv)
        have hchild_par : ∀ i : Fin d,
            (Even (childCookie ω v i + horizonGameValue τ m ω (treeChild v i)) ↔
              Even v.length) := by
          intro i
          have hcook : Odd (childCookie ω v i) := by
            rw [← edgeCookie_treeChild_eq_childCookie]
            rcases hω (treeChild v i) with h1 | h1 <;> rw [h1] <;> decide
          have ih_c : Even (horizonGameValue τ m ω (treeChild v i)) ↔
              Even (treeChild v i).length :=
            ih (m - (treeChild v i).length) (by simp [treeChild_def]; omega) _ rfl
              (by simp [treeChild_def]; omega)
          have hlen : Even (treeChild v i).length ↔ ¬Even v.length := by
            simp [treeChild_def, Nat.even_add_one]
          rw [Int.even_add]
          have hnot_c : ¬Even (childCookie ω v i) := Int.not_even_iff_odd.mpr hcook
          tauto
        rcases isEvenVertex_or_isOddVertex v with heven | hodd
        · rw [horizonGameValue_even_eq_max' hd τ ω hvlt heven]
          set S := Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + horizonGameValue τ m ω (treeChild v i))
          have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
          rw [← hi, hchild_par i]
        · rw [horizonGameValue_odd_eq_min' hd τ ω hvlt hodd]
          set S := Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + horizonGameValue τ m ω (treeChild v i))
          have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
          rw [← hi, hchild_par i]
  exact hrec _ v rfl hv_le

/-- For `v.length ≤ 2 * n`, `gameValueAt n ω v` is even if `v` is even and odd if `v` is odd. -/
theorem even_gameValueAt_iff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {v : TreeVertex d} (hv : v.length ≤ 2 * n) :
    Even (gameValueAt n ω v) ↔ Even v.length := by
  rw [gameValueAt_def]
  exact even_horizonGameValue_iff hd _ hω (fun _ _ ↦ by simp) hv

/-- For `v.length ≤ 2 * n + 1`, `oddHorizonGameValueAt n ω v` has parity matching `v.length + 1`
(since the terminal value at odd height `2 * n + 1` is `0`, which is even). -/
theorem even_oddHorizonGameValueAt_iff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {v : TreeVertex d} (hv : v.length ≤ 2 * n + 1) :
    Even (oddHorizonGameValueAt n ω v) ↔ Odd v.length := by
  have hrec : ∀ k (v : TreeVertex d), (2 * n + 1) - v.length = k → v.length ≤ 2 * n + 1 →
      (Even (oddHorizonGameValueAt n ω v) ↔ Odd v.length) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk hle
      by_cases hv_eq : 2 * n + 1 = v.length
      · rw [oddHorizonGameValueAt_def, horizonGameValue_of_le _ _ (by omega)]
        simp [← hv_eq]
      · have hvlt : v.length < 2 * n + 1 := lt_of_le_of_ne hle (Ne.symm hv_eq)
        have hchild_par : ∀ i : Fin d,
            (Even (childCookie ω v i + oddHorizonGameValueAt n ω (treeChild v i)) ↔
              Odd v.length) := by
          intro i
          have hcook : Odd (childCookie ω v i) := by
            rw [← edgeCookie_treeChild_eq_childCookie]
            rcases hω (treeChild v i) with h1 | h1 <;> rw [h1] <;> decide
          have ih_c : Even (oddHorizonGameValueAt n ω (treeChild v i)) ↔
              Odd (treeChild v i).length :=
            ih ((2 * n + 1) - (treeChild v i).length) (by simp [treeChild_def]; omega) _ rfl
              (by simp [treeChild_def]; omega)
          have hlen : Odd (treeChild v i).length ↔ ¬Odd v.length := by
            simp [treeChild_def, Nat.odd_add_one]
          rw [Int.even_add]
          have hnot_c : ¬Even (childCookie ω v i) := Int.not_even_iff_odd.mpr hcook
          tauto
        rcases isEvenVertex_or_isOddVertex v with heven | hodd
        · rw [oddHorizonGameValueAt_def, horizonGameValue_even_eq_max' hd _ _ hvlt heven]
          set S := Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + oddHorizonGameValueAt n ω (treeChild v i))
          have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
          change Even (S.max' hne) ↔ _
          rw [← hi, hchild_par i]
        · rw [oddHorizonGameValueAt_def, horizonGameValue_odd_eq_min' hd _ _ hvlt hodd]
          set S := Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + oddHorizonGameValueAt n ω (treeChild v i))
          have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
          change Even (S.min' hne) ↔ _
          rw [← hi, hchild_par i]
  exact hrec _ v rfl hv

/-- Locality of `horizonGameValue`: `horizonGameValue τ m ω u` depends only on cookies on edges
strictly below `u` of height at most `m`. -/
theorem horizonGameValue_congr_subtree {d : ℕ} (τ : TreeVertex d → ℤ) {m : ℕ}
    {ω₁ ω₂ : CookieSpace d} {u : TreeVertex d}
    (hω : ∀ w : TreeVertex d, u <+: w → w ≠ u → w.length ≤ m →
      edgeCookie ω₁ w = edgeCookie ω₂ w) :
    horizonGameValue τ m ω₁ u = horizonGameValue τ m ω₂ u := by
  have hrec : ∀ k (v : TreeVertex d), m - v.length = k → u <+: v →
      horizonGameValue τ m ω₁ v = horizonGameValue τ m ω₂ v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk huv
      by_cases hv : m ≤ v.length
      · simp [horizonGameValue_of_le τ _ hv]
      · by_cases hd0 : d = 0
        · simp [horizonGameValue, hv, hd0]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hvlt : v.length < m := Nat.lt_of_not_ge hv
          have hchild_eq : ∀ i : Fin d,
              childCookie ω₁ v i + horizonGameValue τ m ω₁ (treeChild v i) =
                childCookie ω₂ v i + horizonGameValue τ m ω₂ (treeChild v i) := by
            intro i
            have hc_pref : u <+: treeChild v i := huv.trans ⟨[i], (treeChild_def v i).symm⟩
            have hc_ne : treeChild v i ≠ u := by
              intro heq
              have hlen1 := congrArg List.length heq
              have hlen2 := huv.length_le
              simp [treeChild_def] at hlen1
              omega
            have hc_len : (treeChild v i).length ≤ m := by
              simp [treeChild_def]
              omega
            have hcook : childCookie ω₁ v i = childCookie ω₂ v i := by
              rw [← edgeCookie_treeChild_eq_childCookie, ← edgeCookie_treeChild_eq_childCookie]
              exact hω (treeChild v i) hc_pref hc_ne hc_len
            have hsub := ih (m - (treeChild v i).length) (by simp [treeChild_def]; omega)
              (treeChild v i) rfl hc_pref
            rw [hcook, hsub]
          rcases isEvenVertex_or_isOddVertex v with heven | hodd
          · rw [horizonGameValue_even_eq_max' hd1 τ ω₁ hvlt heven,
              horizonGameValue_even_eq_max' hd1 τ ω₂ hvlt heven]
            congr 1
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [hchild_eq i]⟩
          · rw [horizonGameValue_odd_eq_min' hd1 τ ω₁ hvlt hodd,
              horizonGameValue_odd_eq_min' hd1 τ ω₂ hvlt hodd]
            congr 1
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [hchild_eq i]⟩
  exact hrec _ u rfl List.prefix_rfl

/-- Subtree shift invariance for `horizonGameValue`: for an **even** vertex `u` with
`u.length ≤ m`, evaluating `horizonGameValue τ m ω (u ++ v)` equals evaluating on `subtreeShift u ω`
with horizon `m - u.length` and shifted boundary `τ (u ++ ·)`. -/
theorem horizonGameValue_subtreeShift_even {d : ℕ} (τ : TreeVertex d → ℤ) {m : ℕ}
    (ω : CookieSpace d) {u : TreeVertex d} (hu_even : Even u.length) (v : TreeVertex d) :
    horizonGameValue (fun w ↦ τ (u ++ w)) (m - u.length) (subtreeShift u ω) v =
      horizonGameValue τ m ω (u ++ v) := by
  have hrec : ∀ k (v : TreeVertex d), (m - u.length) - v.length = k →
      horizonGameValue (fun w ↦ τ (u ++ w)) (m - u.length) (subtreeShift u ω) v =
        horizonGameValue τ m ω (u ++ v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      by_cases hv : m - u.length ≤ v.length
      · have hv' : m ≤ (u ++ v).length := by
          simp only [List.length_append]
          omega
        rw [horizonGameValue_of_le _ _ hv, horizonGameValue_of_le _ _ hv']
      · by_cases hd0 : d = 0
        · simp [horizonGameValue, hv, hd0]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hvlt : v.length < m - u.length := Nat.lt_of_not_ge hv
          have hvlt' : (u ++ v).length < m := by
            simp only [List.length_append]
            omega
          have hchild_eq : ∀ i : Fin d,
              childCookie (subtreeShift u ω) v i +
                horizonGameValue (fun w ↦ τ (u ++ w)) (m - u.length)
                  (subtreeShift u ω) (treeChild v i) =
              childCookie ω (u ++ v) i + horizonGameValue τ m ω (treeChild (u ++ v) i) := by
            intro i
            have hc1 : childCookie (subtreeShift u ω) v i = childCookie ω (u ++ v) i :=
              childCookie_subtreeShift u ω v i
            have ih_c := ih ((m - u.length) - (treeChild v i).length)
              (by simp [treeChild_def]; omega) (treeChild v i) rfl
            have hc2 : u ++ treeChild v i = treeChild (u ++ v) i := by
              simp [treeChild_def, List.append_assoc]
            rw [hc1, ih_c, hc2]
          have hpar_iff : Even (u ++ v).length ↔ Even v.length := by
            rw [List.length_append, Nat.even_add]
            tauto
          rcases isEvenVertex_or_isOddVertex v with heven | hodd
          · have heven' : IsEvenVertex (u ++ v) := by
              rw [isEvenVertex_iff, vertexHeight_def] at heven ⊢
              exact hpar_iff.mpr heven
            rw [horizonGameValue_even_eq_max' hd1 _ _ hvlt heven,
              horizonGameValue_even_eq_max' hd1 _ _ hvlt' heven']
            congr 1
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [hchild_eq i]⟩
          · have hodd' : IsOddVertex (u ++ v) := by
              rw [isOddVertex_iff, vertexHeight_def] at hodd ⊢
              rw [List.length_append, Nat.odd_add]
              have hv_odd : Odd v.length := by simpa [vertexHeight_def] using hodd
              simp [Nat.not_odd_iff_even.mpr hu_even, Nat.not_even_iff_odd.mpr hv_odd]
            rw [horizonGameValue_odd_eq_min' hd1 _ _ hvlt hodd,
              horizonGameValue_odd_eq_min' hd1 _ _ hvlt' hodd']
            congr 1
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [hchild_eq i]⟩
  exact hrec _ v rfl

/-- Specializing subtree shift invariance to `gameValueAt`: for an even vertex `u` with
`u.length = 2 * j ≤ 2 * n`, `gameValueAt n ω u = gameValue (n - j) (subtreeShift u ω)`. -/
theorem gameValueAt_eq_gameValue_subtreeShift {d : ℕ} {n j : ℕ} (ω : CookieSpace d)
    {u : TreeVertex d} (hu : u.length = 2 * j) :
    gameValueAt n ω u = gameValue (n - j) (subtreeShift u ω) := by
  rw [gameValue_def, gameValueAt_def, gameValueAt_def]
  have h1 := horizonGameValue_subtreeShift_even (fun _ : TreeVertex d ↦ (0 : ℤ))
    (m := 2 * n) ω (by rw [hu]; exact even_two_mul j) (treeRoot d)
  have hlen : 2 * n - u.length = 2 * (n - j) := by omega
  rw [hlen] at h1
  have h1' : horizonGameValue (fun _ ↦ 0) (2 * (n - j)) (subtreeShift u ω) (treeRoot d) =
      horizonGameValue (fun _ ↦ 0) (2 * n) ω u := by
    simpa [treeRoot_def] using h1
  exact h1'.symm

/-- For an even vertex `u` at height `2 * j`, `gameValueAt n · u` is identically distributed to
`gameValue (n - j)`. -/
theorem identDistrib_gameValueAt_even {d : ℕ} (n j : ℕ) {u : TreeVertex d}
    (hu : u.length = 2 * j) :
    IdentDistrib (fun ω ↦ gameValueAt n ω u) (gameValue (n - j))
      (cookieMeasure d) (cookieMeasure d) := by
  have hfun : (fun ω : CookieSpace d ↦ gameValueAt n ω u) =
      (fun ω ↦ gameValue (n - j) (subtreeShift u ω)) := by
    ext ω
    exact gameValueAt_eq_gameValue_subtreeShift ω hu
  rw [hfun]
  have hmp := measurePreserving_subtreeShift u
  refine ⟨((measurable_gameValue (n - j)).comp hmp.measurable).aemeasurable,
    (measurable_gameValue (n - j)).aemeasurable, ?_⟩
  change Measure.map ((gameValue (n - j)) ∘ (subtreeShift u)) (cookieMeasure d) =
    Measure.map (gameValue (n - j)) (cookieMeasure d)
  rw [← Measure.map_map (measurable_gameValue (n - j)) hmp.measurable, hmp.map_eq]

/-- Flipping all edge cookies negates `horizonGameValue` when starting at an odd vertex relative to
the player parity: `oddHorizonGameValueAt n ω u = -gameValue n (cookieFlip (subtreeShift u ω))`
for any child `u` of the root `ρ`. -/
theorem oddHorizonGameValueAt_child_eq_neg_gameValue {d : ℕ} (n : ℕ) (ω : CookieSpace d)
    (i : Fin d) :
    oddHorizonGameValueAt n ω (treeChild (treeRoot d) i) =
      -gameValue n (cookieFlip (subtreeShift (treeChild (treeRoot d) i) ω)) := by
  let u := treeChild (treeRoot d) i
  have hrec : ∀ k (v : TreeVertex d), 2 * n - v.length = k →
      horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (u ++ v) =
        -horizonGameValue (fun _ ↦ 0) (2 * n) (cookieFlip (subtreeShift u ω)) v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      by_cases hv : 2 * n ≤ v.length
      · have hv' : 2 * n + 1 ≤ (u ++ v).length := by
          simp only [u, treeChild_def, treeRoot_def, List.nil_append, List.length_append,
            List.length_singleton]
          omega
        rw [horizonGameValue_of_le _ _ hv, horizonGameValue_of_le _ _ hv']
        simp
      · by_cases hd0 : d = 0
        · simp [horizonGameValue, hv, hd0]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hvlt : v.length < 2 * n := Nat.lt_of_not_ge hv
          have hvlt' : (u ++ v).length < 2 * n + 1 := by
            simp only [u, treeChild_def, treeRoot_def, List.nil_append, List.length_append,
              List.length_singleton]
            omega
          have hchild_eq : ∀ j : Fin d,
              childCookie ω (u ++ v) j +
                horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild (u ++ v) j) =
              -(childCookie (cookieFlip (subtreeShift u ω)) v j +
                horizonGameValue (fun _ ↦ 0) (2 * n) (cookieFlip (subtreeShift u ω))
                  (treeChild v j)) := by
            intro j
            have hc1 : childCookie (cookieFlip (subtreeShift u ω)) v j =
                -childCookie ω (u ++ v) j := by
              rw [childCookie_cookieFlip, childCookie_subtreeShift]
            have ih_c := ih (2 * n - (treeChild v j).length) (by simp [treeChild_def]; omega)
              (treeChild v j) rfl
            have hc2 : u ++ treeChild v j = treeChild (u ++ v) j := by
              simp [treeChild_def, List.append_assoc]
            rw [← hc2, ih_c, hc1]
            ring
          have hlen_uv : (u ++ v).length = v.length + 1 := by
            simp [u, treeChild_def, treeRoot_def]
          rcases isEvenVertex_or_isOddVertex v with heven | hodd
          · have hodd_uv : IsOddVertex (u ++ v) := by
              rw [isOddVertex_iff, vertexHeight_def, hlen_uv, Nat.odd_add_one]
              exact Nat.not_odd_iff_even.mpr
                (by simpa [vertexHeight_def] using isEvenVertex_iff.mp heven)
            rw [horizonGameValue_even_eq_max' hd1 _ _ hvlt heven,
              horizonGameValue_odd_eq_min' hd1 _ _ hvlt' hodd_uv]
            set S₁ := Finset.univ.image (fun j : Fin d ↦
              childCookie ω (u ++ v) j +
                horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild (u ++ v) j))
            set S₂ := Finset.univ.image (fun j : Fin d ↦
              childCookie (cookieFlip (subtreeShift u ω)) v j +
                horizonGameValue (fun _ ↦ 0) (2 * n) (cookieFlip (subtreeShift u ω))
                  (treeChild v j))
            have hne1 : S₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            have hne2 : S₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            apply le_antisymm
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem S₂ hne2)
              have hle : S₁.min' hne1 ≤
                  childCookie ω (u ++ v) j +
                    horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild (u ++ v) j) :=
                Finset.min'_le S₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              change S₁.min' hne1 ≤ -(S₂.max' hne2)
              linarith [hchild_eq j, hj]
            · change -(S₂.max' hne2) ≤ S₁.min' hne1
              rw [Finset.le_min'_iff]
              intro z hz
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
              rw [hchild_eq j, neg_le_neg_iff]
              exact Finset.le_max' S₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          · have heven_uv : IsEvenVertex (u ++ v) := by
              rw [isEvenVertex_iff, vertexHeight_def, hlen_uv, Nat.even_add_one]
              exact Nat.not_even_iff_odd.mpr
                (by simpa [vertexHeight_def] using isOddVertex_iff.mp hodd)
            rw [horizonGameValue_odd_eq_min' hd1 _ _ hvlt hodd,
              horizonGameValue_even_eq_max' hd1 _ _ hvlt' heven_uv]
            set S₁ := Finset.univ.image (fun j : Fin d ↦
              childCookie ω (u ++ v) j +
                horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild (u ++ v) j))
            set S₂ := Finset.univ.image (fun j : Fin d ↦
              childCookie (cookieFlip (subtreeShift u ω)) v j +
                horizonGameValue (fun _ ↦ 0) (2 * n) (cookieFlip (subtreeShift u ω))
                  (treeChild v j))
            have hne1 : S₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            have hne2 : S₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            apply le_antisymm
            · change S₁.max' hne1 ≤ -(S₂.min' hne2)
              rw [Finset.max'_le_iff]
              intro z hz
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
              rw [hchild_eq j, neg_le_neg_iff]
              exact Finset.min'_le S₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S₂ hne2)
              have hle : childCookie ω (u ++ v) j +
                    horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild (u ++ v) j) ≤
                  S₁.max' hne1 :=
                Finset.le_max' S₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              change -(S₂.min' hne2) ≤ S₁.max' hne1
              linarith [hchild_eq j, hj]
  have h0 := hrec (2 * n) (treeRoot d) (by simp [treeRoot_def])
  change oddHorizonGameValueAt n ω u = -gameValue n (cookieFlip (subtreeShift u ω))
  rw [oddHorizonGameValueAt_def, gameValue_def, gameValueAt_def]
  have h0' : horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω u =
      -horizonGameValue (fun _ ↦ 0) (2 * n) (cookieFlip (subtreeShift u ω)) (treeRoot d) := by
    simpa [treeRoot_def] using h0
  exact h0'

/-- Distributional reflection symmetry: for any child `u` of `ρ`, `oddHorizonGameValueAt n · u` has
the same distribution as `-gameValue n ·` under `cookieMeasure d`. -/
theorem identDistrib_oddHorizonGameValueAt_child_neg_gameValue {d : ℕ} (n : ℕ) (i : Fin d) :
    IdentDistrib (fun ω ↦ oddHorizonGameValueAt n ω (treeChild (treeRoot d) i))
      (fun ω ↦ -gameValue n ω) (cookieMeasure d) (cookieMeasure d) := by
  have hfun : (fun ω : CookieSpace d ↦ oddHorizonGameValueAt n ω (treeChild (treeRoot d) i)) =
      (fun ω ↦ -gameValue n (cookieFlip (subtreeShift (treeChild (treeRoot d) i) ω))) := by
    ext ω
    exact oddHorizonGameValueAt_child_eq_neg_gameValue n ω i
  rw [hfun]
  have hmp : MeasurePreserving
      (fun ω : CookieSpace d ↦ cookieFlip (subtreeShift (treeChild (treeRoot d) i) ω))
      (cookieMeasure d) (cookieMeasure d) :=
    (measurePreserving_cookieFlip d).comp
      (measurePreserving_subtreeShift (treeChild (treeRoot d) i))
  refine ⟨((measurable_gameValue n).neg.comp hmp.measurable).aemeasurable,
    (measurable_gameValue n).neg.aemeasurable, ?_⟩
  have hm_neg : Measurable (fun ω : CookieSpace d ↦ -gameValue n ω) := (measurable_gameValue n).neg
  have hcomp : (fun ω ↦ -gameValue n (cookieFlip (subtreeShift (treeChild (treeRoot d) i) ω))) =
      (fun ω ↦ -gameValue n ω) ∘
        (fun ω ↦ cookieFlip (subtreeShift (treeChild (treeRoot d) i) ω)) := rfl
  rw [hcomp, ← Measure.map_map hm_neg hmp.measurable, hmp.map_eq]

/-- Monotonicity of `horizonGameValue τ m ω v` in the boundary configuration `τ`. -/
theorem horizonGameValue_mono {d : ℕ} {τ₁ τ₂ : TreeVertex d → ℤ} (hτ : ∀ w, τ₁ w ≤ τ₂ w)
    (m : ℕ) (ω : CookieSpace d) (v : TreeVertex d) :
    horizonGameValue τ₁ m ω v ≤ horizonGameValue τ₂ m ω v := by
  have hrec : ∀ k (v : TreeVertex d), m - v.length = k →
      horizonGameValue τ₁ m ω v ≤ horizonGameValue τ₂ m ω v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      by_cases hv : m ≤ v.length
      · rw [horizonGameValue_of_le _ _ hv, horizonGameValue_of_le _ _ hv]
        exact hτ v
      · by_cases hd0 : d = 0
        · simp [horizonGameValue, hv, hd0, hτ v]
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hvlt : v.length < m := Nat.lt_of_not_ge hv
          have hchild_le : ∀ i : Fin d,
              childCookie ω v i + horizonGameValue τ₁ m ω (treeChild v i) ≤
                childCookie ω v i + horizonGameValue τ₂ m ω (treeChild v i) := by
            intro i
            exact add_le_add_right
              (ih (m - (treeChild v i).length) (by simp [treeChild_def]; omega) _ rfl) _
          rcases isEvenVertex_or_isOddVertex v with heven | hodd
          · rw [horizonGameValue_even_eq_max' hd1 _ _ hvlt heven,
              horizonGameValue_even_eq_max' hd1 _ _ hvlt heven]
            set S₁ := Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ₁ m ω (treeChild v i))
            set S₂ := Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ₂ m ω (treeChild v i))
            have hne1 : S₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            change S₁.max' hne1 ≤ _
            rw [Finset.max'_le_iff]
            intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            exact (hchild_le i).trans (Finset.le_max' S₂ _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          · rw [horizonGameValue_odd_eq_min' hd1 _ _ hvlt hodd,
              horizonGameValue_odd_eq_min' hd1 _ _ hvlt hodd]
            set S₁ := Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ₁ m ω (treeChild v i))
            set S₂ := Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ₂ m ω (treeChild v i))
            have hne2 : S₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd1⟩)⟩
            change _ ≤ S₂.min' hne2
            rw [Finset.le_min'_iff]
            intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.min'_le S₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
              (hchild_le i)
  exact hrec _ v rfl

/-- Boundary shift stability ($L^\infty$ Lipschitz bound) for $d \ge 1$: changing the boundary
configuration `τ₁` to `τ₂` by at most `c` at level `m` (or above) changes `horizonGameValue` by
at most `c` everywhere. -/
theorem horizonGameValue_sub_le_of_bound {d : ℕ} (hd : 1 ≤ d) {τ₁ τ₂ : TreeVertex d → ℤ} {c : ℤ}
    {m : ℕ} (hc : ∀ w, m ≤ w.length → |τ₁ w - τ₂ w| ≤ c) (ω : CookieSpace d)
    (v : TreeVertex d) :
    |horizonGameValue τ₁ m ω v - horizonGameValue τ₂ m ω v| ≤ c := by
  have hrec : ∀ k (v : TreeVertex d), m - v.length = k →
      horizonGameValue τ₁ m ω v ≤ horizonGameValue τ₂ m ω v + c ∧
        horizonGameValue τ₂ m ω v ≤ horizonGameValue τ₁ m ω v + c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      by_cases hv : m ≤ v.length
      · rw [horizonGameValue_of_le _ _ hv, horizonGameValue_of_le _ _ hv]
        have := abs_le.mp (hc v hv)
        omega
      · have hvlt : v.length < m := Nat.lt_of_not_ge hv
        have hchild : ∀ i : Fin d,
            horizonGameValue τ₁ m ω (treeChild v i) ≤
              horizonGameValue τ₂ m ω (treeChild v i) + c ∧
            horizonGameValue τ₂ m ω (treeChild v i) ≤
              horizonGameValue τ₁ m ω (treeChild v i) + c :=
          fun i ↦ ih (m - (treeChild v i).length) (by simp [treeChild_def]; omega) _ rfl
        rcases isEvenVertex_or_isOddVertex v with heven | hodd
        · rw [horizonGameValue_even_eq_max' hd _ _ hvlt heven,
            horizonGameValue_even_eq_max' hd _ _ hvlt heven]
          set S₁ := Finset.univ.image (fun j : Fin d ↦
            childCookie ω v j + horizonGameValue τ₁ m ω (treeChild v j))
          set S₂ := Finset.univ.image (fun j : Fin d ↦
            childCookie ω v j + horizonGameValue τ₂ m ω (treeChild v j))
          have hne1 : S₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          have hne2 : S₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          constructor
          · change S₁.max' hne1 ≤ S₂.max' hne2 + c
            rw [Finset.max'_le_iff]
            intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            have hi := (hchild i).1
            have hle := Finset.le_max' S₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            omega
          · change S₂.max' hne2 ≤ S₁.max' hne1 + c
            rw [Finset.max'_le_iff]
            intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            have hi := (hchild i).2
            have hle := Finset.le_max' S₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            omega
        · rw [horizonGameValue_odd_eq_min' hd _ _ hvlt hodd,
            horizonGameValue_odd_eq_min' hd _ _ hvlt hodd]
          set S₁ := Finset.univ.image (fun j : Fin d ↦
            childCookie ω v j + horizonGameValue τ₁ m ω (treeChild v j))
          set S₂ := Finset.univ.image (fun j : Fin d ↦
            childCookie ω v j + horizonGameValue τ₂ m ω (treeChild v j))
          have hne1 : S₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          have hne2 : S₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
          constructor
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S₂ hne2)
            have hc_i := (hchild i).1
            have hle := Finset.min'_le S₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            change S₁.min' hne1 ≤ S₂.min' hne2 + c
            omega
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S₁ hne1)
            have hc_i := (hchild i).2
            have hle := Finset.min'_le S₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            change S₂.min' hne2 ≤ S₁.min' hne1 + c
            omega
  have h := hrec _ v rfl
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Comparison between `V'_n(v)` and `V_n(v)` for $d \ge 1$: since `|V'_n(w)| ≤ 1` at height
`2n` on `{±1}` cookies, we have `|V'_n(v) - V_n(v)| ≤ 1` everywhere (in particular `V'_n(u) - 1
≤ V_n(u) ≤ V'_n(u) + 1` for every child `u` of `ρ`). -/
theorem abs_oddHorizonGameValueAt_sub_gameValueAt_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    (v : TreeVertex d) :
    |oddHorizonGameValueAt n ω v - gameValueAt n ω v| ≤ 1 := by
  have hlevel : ∀ w : TreeVertex d, 2 * n ≤ w.length →
      |oddHorizonGameValueAt n ω w - 0| ≤ 1 := by
    intro w hw
    rw [sub_zero, oddHorizonGameValueAt_def]
    by_cases h2n : 2 * n + 1 ≤ w.length
    · rw [horizonGameValue_of_le _ _ h2n]
      simp
    · have hw2n : w.length = 2 * n := by omega
      have heven : IsEvenVertex w := by
        rw [isEvenVertex_iff, vertexHeight_def, hw2n]
        exact even_two_mul n
      rw [horizonGameValue_even_eq_max' hd _ _ (by omega) heven]
      have hchild0 : ∀ i : Fin d,
          horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild w i) = 0 := by
        intro i
        exact horizonGameValue_of_le _ _ (by simp [treeChild_def, hw2n])
      set S := Finset.univ.image (fun i : Fin d ↦
        childCookie ω w i + horizonGameValue (fun _ ↦ 0) (2 * n + 1) ω (treeChild w i))
      have hne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
      rw [← hi, hchild0 i, add_zero, ← edgeCookie_treeChild_eq_childCookie]
      rcases hω (treeChild w i) with h1 | h1 <;> rw [h1] <;> decide
  have hsplit : ∀ w : TreeVertex d,
      oddHorizonGameValueAt n ω w =
        horizonGameValue (fun z ↦ oddHorizonGameValueAt n ω z) (2 * n) ω w := by
    intro w
    have hrec : ∀ k (z : TreeVertex d), 2 * n - z.length = k →
        oddHorizonGameValueAt n ω z =
          horizonGameValue (fun y ↦ oddHorizonGameValueAt n ω y) (2 * n) ω z := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro z hk
        by_cases hz : 2 * n ≤ z.length
        · rw [horizonGameValue_of_le _ _ hz]
        · have hzlt : z.length < 2 * n := Nat.lt_of_not_ge hz
          have hchild_eq : ∀ i : Fin d,
              childCookie ω z i + oddHorizonGameValueAt n ω (treeChild z i) =
                childCookie ω z i +
                  horizonGameValue (fun y ↦ oddHorizonGameValueAt n ω y) (2 * n) ω
                    (treeChild z i) := by
            intro i
            congr 1
            exact ih (2 * n - (treeChild z i).length) (by simp [treeChild_def]; omega) _ rfl
          rcases isEvenVertex_or_isOddVertex z with heven | hodd
          · rw [oddHorizonGameValueAt_def, horizonGameValue_even_eq_max' hd _ _ (by omega) heven,
              horizonGameValue_even_eq_max' hd _ _ hzlt heven]
            congr 1
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [← hchild_eq i]; rfl⟩
          · rw [oddHorizonGameValueAt_def, horizonGameValue_odd_eq_min' hd _ _ (by omega) hodd,
              horizonGameValue_odd_eq_min' hd _ _ hzlt hodd]
            congr 1
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [← hchild_eq i]; rfl⟩
    exact hrec _ w rfl
  rw [hsplit v, gameValueAt_def]
  exact horizonGameValue_sub_le_of_bound hd (fun w hw ↦ hlevel w hw) ω v

/-- Measurability of `horizonGameValue τ m · u` with respect to the $\sigma$-algebra generated by
cookies strictly below `u` of height at most `m`. -/
private theorem measurable_horizonGameValue_subtree {d : ℕ} (τ : TreeVertex d → ℤ) (m : ℕ)
    (u : TreeVertex d) :
    Measurable[MeasurableSpace.comap
      (fun (ω : CookieSpace d) (e : SubtreeEdgesFinset u m) ↦ ω e.1) inferInstance]
      (fun ω : CookieSpace d ↦ horizonGameValue τ m ω u) := by
  let res : CookieSpace d → (SubtreeEdgesFinset u m → ℤ) := fun ω e ↦ ω e.1
  let extend : (SubtreeEdgesFinset u m → ℤ) → CookieSpace d :=
    fun f e ↦ if he : e ∈ SubtreeEdgesFinset u m then f ⟨e, he⟩ else 1
  have hcomp : (fun ω : CookieSpace d ↦ horizonGameValue τ m ω u) =
      (fun f ↦ horizonGameValue τ m (extend f) u) ∘ res := by
    ext ω
    dsimp [res]
    refine horizonGameValue_congr_subtree τ (fun w hpref hne hlen ↦ ?_)
    have hw_ne_root : w ≠ treeRoot d := by
      intro hroot
      rw [hroot, treeRoot_def] at hpref hne
      exact hne (List.prefix_nil.mp hpref).symm
    have hmem : (⟨w, hw_ne_root⟩ : NonRootTreeVertex d) ∈ SubtreeEdgesFinset u m :=
      mem_subtreeEdgesFinset_iff.mpr ⟨hpref, hne, hlen⟩
    simp [edgeCookie_def, hw_ne_root, extend, hmem]
  rw [hcomp]
  have hext : Measurable extend := by
    refine Measurable.of_eval fun e ↦ ?_
    by_cases he : e ∈ SubtreeEdgesFinset u m
    · simp only [extend, dite_eq_left he]
      exact measurable_pi_apply (⟨e, he⟩ : SubtreeEdgesFinset u m)
    · simp [extend, he]
  refine ((measurable_horizonGameValue τ m u).comp hext).comp ?_
  exact measurable_iff_comap_le.mpr le_rfl

/-- Joint independence across a fixed level: for any height `h ≥ 1`, the pairs
`(edgeCookie ω v, horizonGameValue τ m ω v)` across all vertices `v` of height `h` are jointly
independent under `cookieMeasure d`. -/
theorem iIndepFun_horizonGameValue_level {d : ℕ} (τ : TreeVertex d → ℤ) (m h : ℕ) (hh : 1 ≤ h) :
    iIndepFun (fun (v : {v : TreeVertex d // v.length = h}) (ω : CookieSpace d) ↦
        (edgeCookie ω v.1, horizonGameValue τ m ω v.1)) (cookieMeasure d) := by
  classical
  let Vh := {v : TreeVertex d // v.length = h}
  let E (v : Vh) : Finset (NonRootTreeVertex d) :=
    insert ⟨v.1, fun hr ↦ by have := v.2; rw [hr, treeRoot_def] at this; simp at this; omega⟩
      (SubtreeEdgesFinset v.1 m)
  have hdisj : Pairwise (fun u v : Vh ↦ Disjoint (E u) (E v)) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro e heu hev
    simp only [E, Finset.mem_insert, mem_subtreeEdgesFinset_iff] at heu hev
    have huv' : u.1 ≠ v.1 := fun heq ↦ huv (Subtype.ext heq)
    rcases heu with rfl | ⟨hu_pref, hu_ne, _⟩
    · rcases hev with h_eq | ⟨hv_pref, hv_ne, _⟩
      · exact huv' (congrArg (Subtype.val : NonRootTreeVertex d → TreeVertex d) h_eq)
      · have hlen := hv_pref.length_le
        rw [u.2, v.2] at hlen
        exact hv_ne (hv_pref.eq_of_length (by rw [u.2, v.2])).symm
    · rcases hev with rfl | ⟨hv_pref, hv_ne, _⟩
      · have hlen := hu_pref.length_le
        rw [u.2, v.2] at hlen
        exact hu_ne (hu_pref.eq_of_length (by rw [u.2, v.2])).symm
      · exact Finset.disjoint_left.mp
          (disjoint_subtreeEdgesFinset_of_ne_same_height huv' (u.2.trans v.2.symm))
          (mem_subtreeEdgesFinset_iff.mpr ⟨hu_pref, hu_ne, by omega⟩)
          (mem_subtreeEdgesFinset_iff.mpr ⟨hv_pref, hv_ne, by omega⟩)
  let G (v : Vh) : CookieSpace d → (E v → ℤ) := fun ω e ↦ ω e.1
  have hG_meas : ∀ v : Vh,
      Measurable[MeasurableSpace.comap (G v) inferInstance]
        (fun ω : CookieSpace d ↦ (edgeCookie ω v.1, horizonGameValue τ m ω v.1)) := by
    intro v
    refine Measurable.prodMk ?_ ?_
    · have hv_ne : v.1 ≠ treeRoot d := fun hr ↦ by
        have := v.2; rw [hr, treeRoot_def] at this; simp at this; omega
      have hmem : (⟨v.1, hv_ne⟩ : NonRootTreeVertex d) ∈ E v := Finset.mem_insert_self _ _
      have heq : (fun ω : CookieSpace d ↦ edgeCookie ω v.1) =
          (fun g : E v → ℤ ↦ g ⟨⟨v.1, hv_ne⟩, hmem⟩) ∘ (G v) := by
        ext ω
        simp [edgeCookie_def, hv_ne, G]
      rw [heq]
      exact (measurable_pi_apply _).comp (measurable_iff_comap_le.mpr le_rfl)
    · have hproj_meas : Measurable[MeasurableSpace.comap (G v) inferInstance]
          (fun (ω : CookieSpace d) (e : SubtreeEdgesFinset v.1 m) ↦ ω e.1) := by
        have hcomp : (fun (ω : CookieSpace d) (e : SubtreeEdgesFinset v.1 m) ↦ ω e.1) =
            (fun (g : E v → ℤ) (e : SubtreeEdgesFinset v.1 m) ↦
              g ⟨e.1, Finset.mem_insert_of_mem e.2⟩) ∘ (G v) := by
          ext ω e
          rfl
        rw [hcomp]
        have h1 : Measurable (fun (g : E v → ℤ) (e : SubtreeEdgesFinset v.1 m) ↦
            g ⟨e.1, Finset.mem_insert_of_mem e.2⟩) :=
          Measurable.of_eval fun e ↦ measurable_pi_apply _
        exact h1.comp (measurable_iff_comap_le.mpr le_rfl)
      exact (measurable_horizonGameValue_subtree τ m v.1).mono
        (measurable_iff_comap_le.mp hproj_meas) le_rfl
  have hG_indep : iIndepFun G (cookieMeasure d) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let U : Finset (NonRootTreeVertex d) := S.biUnion E
    let σEquiv : (e : U) → ↥(S : Set Vh) := fun e ↦
      ⟨(Finset.mem_biUnion.mp e.2).choose, (Finset.mem_biUnion.mp e.2).choose_spec.1⟩
    let eSig : (Σ v : S, E v.1) ≃ U :=
      { toFun := fun ⟨v, e⟩ ↦ ⟨e.1, Finset.mem_biUnion.mpr ⟨v.1, v.2, e.2⟩⟩
        invFun := fun e ↦ ⟨σEquiv e, ⟨e.1, (Finset.mem_biUnion.mp e.2).choose_spec.2⟩⟩
        left_inv := fun ⟨v, e⟩ ↦ by
          dsimp [σEquiv]
          have hmem : (⟨e.1, Finset.mem_biUnion.mpr ⟨v.1, v.2, e.2⟩⟩ : U).1 ∈ E v.1 := e.2
          have hch_mem := (Finset.mem_biUnion.mp
            (Finset.mem_biUnion.mpr ⟨v.1, v.2, e.2⟩)).choose_spec.2
          have hveq : (Finset.mem_biUnion.mp
              (Finset.mem_biUnion.mpr ⟨v.1, v.2, e.2⟩)).choose = v.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hch_mem hmem
          rcases v with ⟨v1, hv1⟩
          rcases e with ⟨e1, he1⟩
          have hsig1 : (σEquiv ⟨e1, Finset.mem_biUnion.mpr ⟨v1, hv1, he1⟩⟩).1 = v1 := hveq
          have hsig' : σEquiv ⟨e1, Finset.mem_biUnion.mpr ⟨v1, hv1, he1⟩⟩ = ⟨v1, hv1⟩ :=
            Subtype.ext hsig1
          have hmem' : e1 ∈ E (σEquiv ⟨e1, Finset.mem_biUnion.mpr ⟨v1, hv1, he1⟩⟩).1 :=
            (Finset.mem_biUnion.mp
              (Finset.mem_biUnion.mpr ⟨v1, hv1, he1⟩)).choose_spec.2
          have h2 : (⟨e1, hmem'⟩ :
              E (σEquiv ⟨e1, Finset.mem_biUnion.mpr ⟨v1, hv1, he1⟩⟩).1) ≍
              (⟨e1, he1⟩ : E v1) := by
            rw [Subtype.heq_iff_coe_eq]
            intro _
            rw [hsig1]
          exact Sigma.ext hsig' h2
        right_inv := fun e ↦ by ext; rfl }
    let ψ : (U → ℤ) → ((v : S) → (E v.1 → ℤ)) :=
      fun g v e ↦ g ⟨e.1, Finset.mem_biUnion.mpr ⟨v.1, v.2, e.2⟩⟩
    have hψ_meas : Measurable ψ :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hmp_U : (cookieMeasure d).map (U.restrict (π := fun _ ↦ ℤ)) =
        Measure.pi (fun _ : U ↦ cookieBaseMeasure) := by
      rw [cookieMeasure_def, Measure.infinitePi_map_restrict]
    have hmp_S : (Measure.pi fun _ : U ↦ cookieBaseMeasure).map ψ =
        Measure.pi fun v : S ↦ Measure.pi fun _ : E v.1 ↦ cookieBaseMeasure := by
      let π_cur := MeasurableEquiv.piCurry (fun (v : S) (_ : E v.1) ↦ ℤ)
      let π_congr := MeasurableEquiv.piCongrLeft (fun _ : U ↦ ℤ) eSig
      have hψ_comp : ψ = (⇑π_cur) ∘ (⇑π_congr.symm) := rfl
      rw [hψ_comp, ← Measure.map_map π_cur.measurable π_congr.symm.measurable]
      have hcongr : (Measure.pi fun _ : U ↦ cookieBaseMeasure).map (⇑π_congr.symm) =
          Measure.pi fun _ : Σ v : S, E v.1 ↦ cookieBaseMeasure := by
        have hfwd : (Measure.pi fun _ : Σ v : S, E v.1 ↦ cookieBaseMeasure).map (⇑π_congr) =
            Measure.pi fun _ : U ↦ cookieBaseMeasure := by
          simpa [π_congr] using
            Measure.pi_map_piCongrLeft (e := eSig) (fun _ : U ↦ cookieBaseMeasure)
        exact (π_congr.map_apply_eq_iff_map_symm_apply_eq.mp hfwd).symm
      rw [hcongr, ← Measure.infinitePi_eq_pi (fun _ ↦ cookieBaseMeasure)]
      have hcurry := Measure.infinitePi_map_piCurry (fun (v : S) (_ : E v.1) ↦ cookieBaseMeasure)
      change (Measure.infinitePi fun p : (v : S) × E v.1 ↦ cookieBaseMeasure).map (⇑π_cur) = _
      rw [hcurry]; simp_rw [← Measure.infinitePi_eq_pi]
    have hrestrict : (cookieMeasure d).map (fun ω (v : S) ↦ G v.1 ω) =
        Measure.pi fun v : S ↦ Measure.pi fun _ : E v.1 ↦ cookieBaseMeasure := by
      have hcomp : (fun (ω : CookieSpace d) (v : S) ↦ G v.1 ω) =
          ψ ∘ (U.restrict (π := fun _ ↦ ℤ)) := rfl
      rw [hcomp, ← Measure.map_map hψ_meas (Finset.measurable_restrict U), hmp_U, hmp_S]
    have hlhs : ⋂ v ∈ S, G v ⁻¹' sets v =
        (fun ω (v : S) ↦ G v.1 ω) ⁻¹' (Set.univ.pi (fun v : S ↦ sets v.1)) := by
      ext ω; simp [Set.mem_pi]
    have hm_map : Measurable (fun (ω : CookieSpace d) (v : S) ↦ G v.1 ω) :=
      Measurable.of_eval fun (v : S) ↦ Measurable.of_eval fun (e : E v.1) ↦ measurable_pi_apply e.1
    rw [hlhs, ← Measure.map_apply hm_map (MeasurableSet.univ_pi fun (v : S) ↦ hsets v.1 v.2),
      hrestrict, Measure.pi_pi]
    have hsingle : ∀ v : S, (cookieMeasure d) (G v.1 ⁻¹' sets v.1) =
        (Measure.pi fun _ : E v.1 ↦ cookieBaseMeasure) (sets v.1) := fun v ↦ by
      have hG_law : (cookieMeasure d).map (G v.1) =
          Measure.pi fun _ : E v.1 ↦ cookieBaseMeasure := by
        change (cookieMeasure d).map ((E v.1).restrict (π := fun _ ↦ ℤ)) = _
        rw [cookieMeasure_def, Measure.infinitePi_map_restrict]
      rw [← hG_law, Measure.map_apply (Measurable.of_eval fun (e : E v.1) ↦ measurable_pi_apply e.1)
        (hsets v.1 v.2)]
    calc ∏ v : S, (Measure.pi fun _ : E v.1 ↦ cookieBaseMeasure) (sets v.1)
      _ = ∏ v : S, (cookieMeasure d) (G v.1 ⁻¹' sets v.1) :=
          Finset.prod_congr rfl fun v _ ↦ (hsingle v).symm
      _ = ∏ v ∈ S, (cookieMeasure d) (G v ⁻¹' sets v) := by
          rw [Finset.prod_coe_sort S (fun v ↦ (cookieMeasure d) (G v ⁻¹' sets v))]
  exact iIndep_of_iIndep_of_le hG_indep.iIndep fun v ↦ (hG_meas v).comap_le

/-- Independence between the edge cookie `edgeCookie · u` and `horizonGameValue τ m · u` at any
non-root vertex `u`. -/
theorem indepFun_edgeCookie_horizonGameValue {d : ℕ} (τ : TreeVertex d → ℤ) (m : ℕ)
    {u : TreeVertex d} (hu : u ≠ treeRoot d) :
    IndepFun (fun ω : CookieSpace d ↦ edgeCookie ω u)
      (fun ω : CookieSpace d ↦ horizonGameValue τ m ω u) (cookieMeasure d) := by
  classical
  let e0 : NonRootTreeVertex d := ⟨u, hu⟩
  let S : Finset (NonRootTreeVertex d) := SubtreeEdgesFinset u m
  have hdisj : Disjoint ({e0} : Finset (NonRootTreeVertex d)) S :=
    Finset.disjoint_singleton_left.mpr fun hmem ↦ (mem_subtreeEdgesFinset_iff.mp hmem).2.1 rfl
  have hind := (iIndepFun_cookieSpace d).indepFun_finset {e0} S hdisj
    (fun e ↦ measurable_pi_apply e)
  let extend : (S → ℤ) → CookieSpace d := fun f e ↦ if he : e ∈ S then f ⟨e, he⟩ else 1
  have hg2_meas : Measurable (fun f : S → ℤ ↦ horizonGameValue τ m (extend f) u) :=
    (measurable_horizonGameValue τ m u).comp <| Measurable.of_eval fun e ↦ by
      by_cases he : e ∈ S
      · simp only [extend, dite_eq_left he]; exact measurable_pi_apply (⟨e, he⟩ : S)
      · simp [extend, he]
  have h1 : (fun ω : CookieSpace d ↦ edgeCookie ω u) =
      (fun g : ({e0} : Finset (NonRootTreeVertex d)) → ℤ ↦ g ⟨e0, Finset.mem_singleton_self e0⟩) ∘
        (fun ω (e : ({e0} : Finset (NonRootTreeVertex d))) ↦ ω e.1) := by
    ext ω; simp [edgeCookie_def, hu, e0]
  have h2 : (fun ω : CookieSpace d ↦ horizonGameValue τ m ω u) =
      (fun f : S → ℤ ↦ horizonGameValue τ m (extend f) u) ∘ (fun ω (e : S) ↦ ω e.1) := by
    ext ω
    refine horizonGameValue_congr_subtree τ fun w hpref hne hlen ↦ ?_
    have hwr : w ≠ treeRoot d := fun hr ↦ by
      rw [hr, treeRoot_def] at hpref hne
      exact hne (List.prefix_nil.mp hpref).symm
    have hmem : (⟨w, hwr⟩ : NonRootTreeVertex d) ∈ S :=
      mem_subtreeEdgesFinset_iff.mpr ⟨hpref, hne, hlen⟩
    simp [edgeCookie_def, hwr, extend, hmem]
  rw [h1, h2]
  exact hind.comp (measurable_pi_apply _) hg2_meas

/-- A deterministic full-information strategy for Player 1 (Maximizer) chooses a child at each
even vertex of height `< 2n` as a function of the cookie configuration `ω`. -/
abbrev Player1Strategy (d n : ℕ) : Type :=
  CookieSpace d → (v : TreeVertex d) → v.length < 2 * n → Even v.length → Fin d

/-- A deterministic full-information strategy for Player 2 (Minimizer) chooses a child at each
odd vertex of height `< 2n` as a function of the cookie configuration `ω`. -/
abbrev Player2Strategy (d n : ℕ) : Type :=
  CookieSpace d → (v : TreeVertex d) → v.length < 2 * n → Odd v.length → Fin d

/-- Extensive-form play from vertex `v` under strategies `σ₁, σ₂` on cookie configuration `ω`,
returning the accumulated payoff plus terminal boundary payoff `τ` at level `2n`. -/
def playGame {d n : ℕ} (τ : TreeVertex d → ℤ) (σ₁ : Player1Strategy d n)
    (σ₂ : Player2Strategy d n) (ω : CookieSpace d) (v : TreeVertex d) : ℤ :=
  if h : 2 * n ≤ v.length then τ v
  else
    let hv : v.length < 2 * n := Nat.lt_of_not_ge h
    let i : Fin d := if hev : Even v.length then σ₁ ω v hv hev
      else σ₂ ω v hv (Nat.not_even_iff_odd.mp hev)
    childCookie ω v i + playGame τ σ₁ σ₂ ω (treeChild v i)
termination_by 2 * n - v.length
decreasing_by
  simp only [treeChild_def, List.length_append, List.length_singleton]; omega

/-- Payoff starting at the root $\rho$ in the $n$-round game under strategies $(\sigma_1, \sigma_2)$
with zero terminal boundary values. -/
def strategyPayoff {d n : ℕ} (σ₁ : Player1Strategy d n) (σ₂ : Player2Strategy d n)
    (ω : CookieSpace d) : ℤ :=
  playGame (fun _ ↦ 0) σ₁ σ₂ ω (treeRoot d)

theorem strategyPayoff_def {d n : ℕ} (σ₁ : Player1Strategy d n) (σ₂ : Player2Strategy d n)
    (ω : CookieSpace d) :
    strategyPayoff σ₁ σ₂ ω = playGame (fun _ ↦ 0) σ₁ σ₂ ω (treeRoot d) := by rfl

/-- Optimal backward-induction strategy for Player 1 at all even vertices. -/
noncomputable def optPlayer1Strategy {d n : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) :
    Player1Strategy d n := fun ω v _ _ ↦
  let S := Finset.univ.image (fun i : Fin d ↦
    childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i))
  Classical.choose (Finset.mem_image.mp (Finset.max'_mem S
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩))

/-- Optimal backward-induction strategy for Player 2 at all odd vertices. -/
noncomputable def optPlayer2Strategy {d n : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ) :
    Player2Strategy d n := fun ω v _ _ ↦
  let S := Finset.univ.image (fun i : Fin d ↦
    childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i))
  Classical.choose (Finset.mem_image.mp (Finset.min'_mem S
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩))

/-- Saddle-point guarantees: `optPlayer1Strategy` guarantees at least `boundaryGameValueAt τ n ω v`
against every `σ₂`, and `optPlayer2Strategy` guarantees at most `boundaryGameValueAt τ n ω v`
against every `σ₁`. -/
theorem boundaryGameValueAt_le_playGame_opt1 {d n : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ)
    (σ₂ : Player2Strategy d n) (ω : CookieSpace d) (v : TreeVertex d) :
    boundaryGameValueAt τ n ω v ≤ playGame τ (optPlayer1Strategy hd τ) σ₂ ω v := by
  have hrec : ∀ k (v : TreeVertex d), 2 * n - v.length = k →
      boundaryGameValueAt τ n ω v ≤ playGame τ (optPlayer1Strategy hd τ) σ₂ ω v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      rw [boundaryGameValueAt_def]
      by_cases hv : 2 * n ≤ v.length
      · rw [horizonGameValue_of_le _ _ hv, playGame]; simp [hv]
      · have hvlt : v.length < 2 * n := Nat.lt_of_not_ge hv
        rw [playGame]; simp only [hv, ↓reduceDIte]
        by_cases hev : Even v.length
        · have heven : IsEvenVertex v := by simpa [isEvenVertex_iff, vertexHeight_def] using hev
          rw [horizonGameValue_even_eq_max' hd τ ω hvlt heven]; simp only [hev, ↓reduceDIte]
          set i0 := optPlayer1Strategy hd τ ω v hvlt hev
          have hi0 := (Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem
            (Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i)))
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩))).2
          have ih_c := ih (2 * n - (treeChild v i0).length)
            (by simp [treeChild_def]; omega) (treeChild v i0) rfl
          rw [boundaryGameValueAt_def] at ih_c; rw [← hi0]; exact add_le_add_right ih_c _
        · have hodd : IsOddVertex v := by
            simpa [isOddVertex_iff, vertexHeight_def] using Nat.not_even_iff_odd.mp hev
          rw [horizonGameValue_odd_eq_min' hd τ ω hvlt hodd]; simp only [hev, ↓reduceDIte]
          set i2 := σ₂ ω v hvlt (Nat.not_even_iff_odd.mp hev)
          have hmin := Finset.min'_le (Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i)))
            (childCookie ω v i2 + horizonGameValue τ (2 * n) ω (treeChild v i2))
            (Finset.mem_image_of_mem _ (Finset.mem_univ i2))
          have ih_c := ih (2 * n - (treeChild v i2).length)
            (by simp [treeChild_def]; omega) (treeChild v i2) rfl
          rw [boundaryGameValueAt_def] at ih_c; exact hmin.trans (add_le_add_right ih_c _)
  exact hrec _ v rfl

theorem playGame_opt2_le_boundaryGameValueAt {d n : ℕ} (hd : 1 ≤ d) (τ : TreeVertex d → ℤ)
    (σ₁ : Player1Strategy d n) (ω : CookieSpace d) (v : TreeVertex d) :
    playGame τ σ₁ (optPlayer2Strategy hd τ) ω v ≤ boundaryGameValueAt τ n ω v := by
  have hrec : ∀ k (v : TreeVertex d), 2 * n - v.length = k →
      playGame τ σ₁ (optPlayer2Strategy hd τ) ω v ≤ boundaryGameValueAt τ n ω v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      rw [boundaryGameValueAt_def]
      by_cases hv : 2 * n ≤ v.length
      · rw [horizonGameValue_of_le _ _ hv, playGame]; simp [hv]
      · have hvlt : v.length < 2 * n := Nat.lt_of_not_ge hv
        rw [playGame]; simp only [hv, ↓reduceDIte]
        by_cases hev : Even v.length
        · have heven : IsEvenVertex v := by simpa [isEvenVertex_iff, vertexHeight_def] using hev
          rw [horizonGameValue_even_eq_max' hd τ ω hvlt heven]; simp only [hev, ↓reduceDIte]
          set i1 := σ₁ ω v hvlt hev
          have hmax := Finset.le_max' (Finset.univ.image (fun i : Fin d ↦
            childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i)))
            (childCookie ω v i1 + horizonGameValue τ (2 * n) ω (treeChild v i1))
            (Finset.mem_image_of_mem _ (Finset.mem_univ i1))
          have ih_c := ih (2 * n - (treeChild v i1).length)
            (by simp [treeChild_def]; omega) (treeChild v i1) rfl
          rw [boundaryGameValueAt_def] at ih_c; exact (add_le_add_right ih_c _).trans hmax
        · have hodd : IsOddVertex v := by
            simpa [isOddVertex_iff, vertexHeight_def] using Nat.not_even_iff_odd.mp hev
          rw [horizonGameValue_odd_eq_min' hd τ ω hvlt hodd]; simp only [hev, ↓reduceDIte]
          set i0 := optPlayer2Strategy hd τ ω v hvlt (Nat.not_even_iff_odd.mp hev)
          have hi0 := (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem
            (Finset.univ.image (fun i : Fin d ↦
              childCookie ω v i + horizonGameValue τ (2 * n) ω (treeChild v i)))
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hd⟩)⟩))).2
          have ih_c := ih (2 * n - (treeChild v i0).length)
            (by simp [treeChild_def]; omega) (treeChild v i0) rfl
          rw [boundaryGameValueAt_def] at ih_c; rw [← hi0]; exact add_le_add_right ih_c _
  exact hrec _ v rfl

/-- Extensive-form minimax characterization: `gameValue n ω` equals the largest payoff Player 1
can guarantee against any strategy of Player 2, and symmetrically the smallest payoff Player 2
can guarantee against any strategy of Player 1. -/
theorem gameValue_eq_saddle_point {d n : ℕ} (hd : 1 ≤ d) (ω : CookieSpace d) :
    (∃ σ₁ : Player1Strategy d n, ∀ σ₂ : Player2Strategy d n,
        gameValue n ω ≤ strategyPayoff σ₁ σ₂ ω) ∧
    (∃ σ₂ : Player2Strategy d n, ∀ σ₁ : Player1Strategy d n,
        strategyPayoff σ₁ σ₂ ω ≤ gameValue n ω) ∧
    (∀ x : ℤ, (∃ σ₁ : Player1Strategy d n, ∀ σ₂ : Player2Strategy d n,
        x ≤ strategyPayoff σ₁ σ₂ ω) ↔ x ≤ gameValue n ω) := by
  refine ⟨⟨optPlayer1Strategy hd (fun _ ↦ 0), fun σ₂ ↦ ?_⟩,
      ⟨optPlayer2Strategy hd (fun _ ↦ 0), fun σ₁ ↦ ?_⟩, fun x ↦ ?_⟩
  · exact boundaryGameValueAt_le_playGame_opt1 hd (fun _ ↦ 0) σ₂ ω (treeRoot d)
  · exact playGame_opt2_le_boundaryGameValueAt hd (fun _ ↦ 0) σ₁ ω (treeRoot d)
  · constructor
    · rintro ⟨σ₁, hσ₁⟩
      exact (hσ₁ (optPlayer2Strategy hd (fun _ ↦ 0))).trans
        (playGame_opt2_le_boundaryGameValueAt hd (fun _ ↦ 0) σ₁ ω (treeRoot d))
    · intro hx
      exact ⟨optPlayer1Strategy hd (fun _ ↦ 0), fun σ₂ ↦
        hx.trans (boundaryGameValueAt_le_playGame_opt1 hd (fun _ ↦ 0) σ₂ ω (treeRoot d))⟩

end Papers.arxiv_2605_11539
