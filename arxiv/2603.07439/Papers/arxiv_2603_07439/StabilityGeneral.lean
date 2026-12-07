module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.Domination.SuperDominationGallai

/-!
# General Parameter Stability and the Interval Property under 2-Switches

This module formalizes the general stability framework, interval property theorems, diameter
counterexample, one-sided stability criteria, and unconstrained graph-parameter stability results
from Section 8 of `arXiv:2603.07439v3` (*2-switch: transition and stability on forests and
pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume) under standard Lean
axioms.

## Main declarations

- **General stability and interval property**: `IsStableIn.mono`, `IsStable.isStableIn`,
  `dist_ge_abs_sub_of_isStableIn`, `hasIntervalPropertyIn_iff_ordConnected`,
  `hasIntervalPropertyIn_iff_image_eq_Icc`, `printparamgeneral`,
  `printparamgeneral_image_eq_Icc`, `stable_implies_int_prop`, `isStableIn_of_le_add_one`,
  `isStableIn_of_sub_one_le`, `lemastable`, `isStable_of_le_add_one`, `isStable_of_sub_one_le`.
- **Diameter counterexample**: `d_contradiam`, `T_contradiam`, `τ_contradiam`, `T_contradiam'`,
  `contradiam_isTSwitch`, `contradiam_not_isStableIn`, `contradiam_image_diam`,
  `contradiam_hasIntervalPropertyIn`, `contradiam`.
- **Independence, vertex-cover, and clique numbers**: `indep_stable`, `vertex_cover_stable`,
  `TwoSwitch.isValid_inv_compl`, `TwoSwitch.compl_apply`, `clique_stable`,
  `indep_hasIntervalProperty`, `vertex_cover_hasIntervalProperty`, `clique_hasIntervalProperty`.
- **Domination, component count, and chromatic number**: `domin_stable`,
  `domin_hasIntervalProperty`, `kappa_stable`, `kappa_hasIntervalProperty`, `chrom_stable`,
  `chrom_hasIntervalProperty`.

## Source correspondence

Corresponds to the compiled TeX source of `arXiv:2603.07439v3`:
- Section 8 intro (`\label{sectionIntervalproperty}`, L1125–1243): stability inheritance, metric
  lower bound, Theorem `\label{printparamgeneral}`, Figure 3, Corollary
  `\label{stable_implies_int_prop}`, and Lemma `\label{lemastable}`.
- Subsection 8.2 (`\label{sectionindependencenumber}`, L1335–1394): `\label{indep_stable}`, and
  their interval properties.
- Subsection 8.3 (`\label{sectiondominationnumber}`, L1419–1444): `\label{domin_stable}` and its
  interval property.
- Subsection 8.4 (`\label{sectionnumberofcomponents}`, L1490–1516): `\label{kappa_stable}` and its
  interval property.
- Subsection 8.6 (`\label{sectionchromatic}`, L1602–1634): `\label{chrom_stable}` and its interval
  property.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. General Stability, Metric Bound, and Interval Property -/

section GeneralStability

variable {V : Type*}

/-- Monotonicity of `IsStableIn` with respect to subset inclusion of induced vertex sets. -/
theorem IsStableIn.mono [Finite V] {d : V → ℕ} {S T : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ} (hST : S ⊆ T) (hξ : IsStableIn d T ξ) :
    IsStableIn d S ξ := by
  rw [isStableIn_iff] at hξ ⊢
  intro G hG τ hτ hG'
  exact hξ (hST hG) hτ (hST hG')

/-- An unconditionally 2-switch-stable graph parameter is stable in every induced subgraph of
$\mathcal{G}(d)$. -/
theorem IsStable.isStableIn [Finite V] {ξ : SimpleGraph V → ℤ} (hξ : IsStable ξ)
    (d : V → ℕ) (S : Set (DegreeRealization d)) :
    IsStableIn d S ξ :=
  ((isStable_iff ξ).mp hξ d).mono (Set.subset_univ S)

private lemma abs_sub_le_one_of_induce_adj [Finite V] {d : V → ℕ}
    {S : Set (DegreeRealization d)} {ξ : SimpleGraph V → ℤ} (hstab : IsStableIn d S ξ)
    {G H : S} (hadj : ((realizationGraph d).induce S).Adj G H) :
    |ξ G.1.1 - ξ H.1.1| ≤ 1 := by
  have hsw : AdjByTwoSwitch G.1.1 H.1.1 := by
    simpa [induce_adj] using hadj
  obtain ⟨τ, hτ, heq⟩ := (adjByTwoSwitch_iff G.1.1 H.1.1).mp hsw
  have hmem : (⟨τ.apply G.1.1, τ.hasDegreeSeq_apply G.1.2⟩ : DegreeRealization d) ∈ S := by
    have hsub : (⟨τ.apply G.1.1, τ.hasDegreeSeq_apply G.1.2⟩ : DegreeRealization d) = H.1 :=
      Subtype.ext heq
    rw [hsub]
    exact H.2
  have hle := (isStableIn_iff d S ξ).mp hstab G.2 hτ hmem
  rw [heq, abs_sub_comm] at hle
  exact hle

private lemma abs_sub_le_walk_length [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ} (hstab : IsStableIn d S ξ) {G H : S}
    (p : ((realizationGraph d).induce S).Walk G H) :
    |ξ G.1.1 - ξ H.1.1| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hstep := abs_sub_le_one_of_induce_adj hstab hadj
    have htri := abs_sub_le (ξ u.1.1) (ξ v.1.1) (ξ w.1.1)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- Path-metric lower bound in a connected induced subgraph $\mathcal{X} = \mathcal{G}(d)[S]$: if
`ξ` is stable in `S`, then $|\xi(G) - \xi(H)| \le \mathrm{dist}_{\mathcal{X}}(G, H)$. -/
theorem dist_ge_abs_sub_of_isStableIn [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ} (hconn : ((realizationGraph d).induce S).Connected)
    (hstab : IsStableIn d S ξ) (G H : S) :
    |ξ G.1.1 - ξ H.1.1| ≤ (((realizationGraph d).induce S).dist G H : ℤ) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist G H
  rw [← hp]
  exact abs_sub_le_walk_length hstab p

private lemma walk_exists_eq_of_isStableIn [Finite V] {d : V → ℕ}
    {S : Set (DegreeRealization d)} {ξ : SimpleGraph V → ℤ} (hstab : IsStableIn d S ξ)
    {G₁ G₂ : S} (p : ((realizationGraph d).induce S).Walk G₁ G₂)
    {k : ℤ} (hk₁ : ξ G₁.1.1 ≤ k) (hk₂ : k ≤ ξ G₂.1.1) :
    ∃ G ∈ S, ξ G.1 = k := by
  induction p with
  | @nil u =>
    exact ⟨u.1, u.2, by omega⟩
  | @cons u v w hadj q ih =>
    by_cases hku : ξ u.1.1 = k
    · exact ⟨u.1, u.2, hku⟩
    · have hstep := abs_sub_le_one_of_induce_adj hstab hadj
      have hkv : ξ v.1.1 ≤ k := by
        rw [abs_le] at hstep
        omega
      exact ih hkv hk₂

/-- Equivalence between `HasIntervalPropertyIn` and order-connectedness (`Set.OrdConnected`) of
the integer image `(fun G ↦ ξ G.1) '' S`. -/
theorem hasIntervalPropertyIn_iff_ordConnected (d : V → ℕ) (S : Set (DegreeRealization d))
    (ξ : SimpleGraph V → ℤ) :
    HasIntervalPropertyIn d S ξ ↔
      Set.OrdConnected ((fun G : DegreeRealization d ↦ ξ G.1) '' S) := by
  rw [hasIntervalPropertyIn_iff, Set.ordConnected_iff]
  constructor
  · rintro h _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ _ k ⟨hk₁, hk₂⟩
    exact h hG₁ hG₂ k hk₁ hk₂
  · intro h G₁ G₂ hG₁ hG₂ k hk₁ hk₂
    exact h _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ (le_trans hk₁ hk₂) ⟨hk₁, hk₂⟩

/-- On a nonempty set `S` of finite-graph realizations of `d`, `HasIntervalPropertyIn d S ξ` holds
if and only if the image of `S` under `ξ` is a closed integer interval `Set.Icc a b`. -/
theorem hasIntervalPropertyIn_iff_image_eq_Icc [Finite V] {d : V → ℕ}
    {S : Set (DegreeRealization d)} (hS : S.Nonempty) (ξ : SimpleGraph V → ℤ) :
    HasIntervalPropertyIn d S ξ ↔
      ∃ a b : ℤ, (fun G : DegreeRealization d ↦ ξ G.1) '' S = Set.Icc a b := by
  rw [hasIntervalPropertyIn_iff]
  constructor
  · intro hip
    classical
    obtain ⟨_⟩ := nonempty_fintype V
    let img : Set ℤ := (fun G : DegreeRealization d ↦ ξ G.1) '' S
    have hfin : img.Finite := S.toFinite.image _
    have hne : img.Nonempty := hS.image _
    let fimg : Finset ℤ := hfin.toFinset
    have hfne : fimg.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    refine ⟨fimg.min' hfne, fimg.max' hfne, ?_⟩
    obtain ⟨G₁, hG₁, hmin⟩ := hfin.mem_toFinset.mp (Finset.min'_mem fimg hfne)
    obtain ⟨G₂, hG₂, hmax⟩ := hfin.mem_toFinset.mp (Finset.max'_mem fimg hfne)
    ext k
    simp only [Set.mem_Icc]
    constructor
    · intro hk
      have hk' : k ∈ fimg := hfin.mem_toFinset.mpr hk
      exact ⟨Finset.min'_le fimg k hk', Finset.le_max' fimg k hk'⟩
    · rintro ⟨hk₁, hk₂⟩
      rw [← hmin] at hk₁
      rw [← hmax] at hk₂
      exact hip hG₁ hG₂ k hk₁ hk₂
  · rintro ⟨a, b, hab⟩ G₁ G₂ hG₁ hG₂ k hk₁ hk₂
    have h₁ : ξ G₁.1 ∈ Set.Icc a b := by
      rw [← hab]
      exact ⟨G₁, hG₁, rfl⟩
    have h₂ : ξ G₂.1 ∈ Set.Icc a b := by
      rw [← hab]
      exact ⟨G₂, hG₂, rfl⟩
    have hk : k ∈ Set.Icc a b := ⟨le_trans h₁.1 hk₁, le_trans hk₂ h₂.2⟩
    rwa [← hab] at hk

/-- Discrete intermediate value theorem for 2-switch-stable graph parameters: if `ξ` is stable in
a connected induced subgraph $\mathcal{X} = \mathcal{G}(d)[S]$, then `ξ` has the interval property
in $\mathcal{X}$. -/
theorem printparamgeneral [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ} (hconn : ((realizationGraph d).induce S).Connected)
    (hstab : IsStableIn d S ξ) :
    HasIntervalPropertyIn d S ξ := by
  rw [hasIntervalPropertyIn_iff]
  intro G₁ G₂ hG₁ hG₂ k hk₁ hk₂
  obtain ⟨p⟩ := hconn ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  exact walk_exists_eq_of_isStableIn hstab p hk₁ hk₂

/-- Closed-interval image form of `printparamgeneral`: on any connected induced subgraph
$\mathcal{X} = \mathcal{G}(d)[S]$, a stable parameter `ξ` maps `S` onto `Set.Icc a b`. -/
theorem printparamgeneral_image_eq_Icc [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ} (hconn : ((realizationGraph d).induce S).Connected)
    (hstab : IsStableIn d S ξ) :
    ∃ a b : ℤ, (fun G : DegreeRealization d ↦ ξ G.1) '' S = Set.Icc a b := by
  have hne : S.Nonempty := by
    obtain ⟨⟨G, hG⟩⟩ := hconn.nonempty
    exact ⟨G, hG⟩
  exact (hasIntervalPropertyIn_iff_image_eq_Icc hne ξ).mp (printparamgeneral hconn hstab)

/-- If an integer graph parameter `ξ` is 2-switch-stable, then `ξ` has the interval property on
every connected induced subgraph of $\mathcal{G}(d)$. -/
theorem stable_implies_int_prop [Finite V] {ξ : SimpleGraph V → ℤ} (hξ : IsStable ξ)
    (d : V → ℕ) :
    HasIntervalProperty d ξ := by
  rw [hasIntervalProperty_iff]
  intro S hconn
  exact printparamgeneral hconn (hξ.isStableIn d S)

/-- Upper one-sided criterion for `IsStableIn`: if $\xi(\tau(G)) \le \xi(G) + 1$ for every
transition inside `S`, then `ξ` is stable in `S`. -/
theorem isStableIn_of_le_add_one [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ}
    (h : ∀ ⦃G : DegreeRealization d⦄, G ∈ S → ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
      (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
        ξ (τ.apply G.1) ≤ ξ G.1 + 1) :
    IsStableIn d S ξ := by
  rw [isStableIn_iff]
  intro G hG τ hτ hH
  have hle₁ := h hG hτ hH
  let H : DegreeRealization d := ⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩
  have hinv_val : τ.inv.IsValid H.1 := TwoSwitch.isValid_inv hτ
  have hinv_eq : (⟨τ.inv.apply H.1, τ.inv.hasDegreeSeq_apply H.2⟩ : DegreeRealization d) = G :=
    Subtype.ext (τ.apply_inv_apply hτ)
  have hinv_mem :
      (⟨τ.inv.apply H.1, τ.inv.hasDegreeSeq_apply H.2⟩ : DegreeRealization d) ∈ S :=
    hinv_eq.symm ▸ hG
  have hle₂ := h hH hinv_val hinv_mem
  change ξ (τ.inv.apply (τ.apply G.1)) ≤ ξ (τ.apply G.1) + 1 at hle₂
  rw [τ.apply_inv_apply hτ] at hle₂
  rw [abs_le]
  omega

/-- Lower one-sided criterion for `IsStableIn`: if $\xi(G) - 1 \le \xi(\tau(G))$ for every
transition inside `S`, then `ξ` is stable in `S`. -/
theorem isStableIn_of_sub_one_le [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ}
    (h : ∀ ⦃G : DegreeRealization d⦄, G ∈ S → ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
      (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
        ξ G.1 - 1 ≤ ξ (τ.apply G.1)) :
    IsStableIn d S ξ := by
  have hneg : IsStableIn d S (fun G ↦ -ξ G) :=
    isStableIn_of_le_add_one fun G hG τ hτ hH ↦ by
      have hle := h hG hτ hH
      omega
  rw [isStableIn_iff] at hneg ⊢
  intro G hG τ hτ hH
  have hb := hneg hG hτ hH
  rw [abs_le] at hb ⊢
  omega

/-- One-sided stability lemma: if either $\xi(\tau(G)) \le \xi(G) + 1$ holds throughout `S` or
$\xi(G) - 1 \le \xi(\tau(G))$ holds throughout `S`, then `ξ` is stable in `S`. -/
theorem lemastable [Finite V] {d : V → ℕ} {S : Set (DegreeRealization d)}
    {ξ : SimpleGraph V → ℤ}
    (h : (∀ ⦃G : DegreeRealization d⦄, G ∈ S → ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
        (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
          ξ (τ.apply G.1) ≤ ξ G.1 + 1) ∨
      (∀ ⦃G : DegreeRealization d⦄, G ∈ S → ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
        (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
          ξ G.1 - 1 ≤ ξ (τ.apply G.1))) :
    IsStableIn d S ξ :=
  h.elim isStableIn_of_le_add_one isStableIn_of_sub_one_le

/-- Global upper one-sided criterion for `IsStable` on all graphs on `V`. -/
theorem isStable_of_le_add_one [Finite V] {ξ : SimpleGraph V → ℤ}
    (h : ∀ (G : SimpleGraph V) (τ : TwoSwitch V), τ.IsValid G → ξ (τ.apply G) ≤ ξ G + 1) :
    IsStable ξ := by
  rw [isStable_iff]
  intro d
  exact isStableIn_of_le_add_one fun G _ τ hτ _ ↦ h G.1 τ hτ

/-- Global lower one-sided criterion for `IsStable` on all graphs on `V`. -/
theorem isStable_of_sub_one_le [Finite V] {ξ : SimpleGraph V → ℤ}
    (h : ∀ (G : SimpleGraph V) (τ : TwoSwitch V), τ.IsValid G → ξ G - 1 ≤ ξ (τ.apply G)) :
    IsStable ξ := by
  rw [isStable_iff]
  intro d
  exact isStableIn_of_sub_one_le fun G _ τ hτ _ ↦ h G.1 τ hτ

end GeneralStability

/-! ### 2. Figure 3 Counterexample: Diameter Has Interval Property Without Stability -/

section DiameterCounterexample

/-- The degree sequence $d = 3^1 2^6 1^3$ on `Fin 10` for the diameter non-stability
counterexample. -/
def d_contradiam : Fin 10 → ℕ :=
  ![3, 2, 2, 2, 2, 2, 2, 1, 1, 1]

/-- Definitional unfolding of `d_contradiam`. -/
lemma d_contradiam_def : d_contradiam = ![3, 2, 2, 2, 2, 2, 2, 1, 1, 1] := by rfl

/-- The symmetric spider tree $T$ with arm lengths `(3, 3, 3)` from vertex `0` to leaves
`7, 8, 9` (`0-1-2-7`, `0-3-4-8`, `0-5-6-9`), realizing `d_contradiam` with diameter `6`. -/
def T_contradiam : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 7), s(0, 3), s(3, 4), s(4, 8), s(0, 5), s(5, 6), s(6, 9)}

/-- Definitional unfolding of `T_contradiam`. -/
lemma T_contradiam_def :
    T_contradiam = SimpleGraph.fromEdgeSet
      {s(0, 1), s(1, 2), s(2, 7), s(0, 3), s(3, 4), s(4, 8), s(0, 5), s(5, 6), s(6, 9)} := by
  rfl

/-- The t-switch $\tau = \binom{1\ 0}{6\ 9}$ transforming spider `(3, 3, 3)` into spider
`(5, 3, 1)`. -/
def τ_contradiam : TwoSwitch (Fin 10) :=
  TwoSwitch.mk 1 0 6 9

/-- Definitional unfolding of `τ_contradiam`. -/
lemma τ_contradiam_def : τ_contradiam = TwoSwitch.mk 1 0 6 9 := by rfl

/-- The transformed spider tree $T' = \tau(T)$ with arm lengths `(5, 3, 1)` and diameter `8`. -/
noncomputable def T_contradiam' : SimpleGraph (Fin 10) :=
  τ_contradiam.apply T_contradiam

/-- Definitional unfolding of `T_contradiam'`. -/
lemma T_contradiam'_def : T_contradiam' = τ_contradiam.apply T_contradiam := by rfl

/-- Auxiliary t-switch $\tau_{\mathrm{mid}} = \binom{1\ 2}{9\ 6}$ transforming `T_contradiam` into
a `(2, 3, 4)` spider of diameter `7`. -/
def τ_contradiam_mid : TwoSwitch (Fin 10) :=
  TwoSwitch.mk 1 2 9 6

/-- Definitional unfolding of `τ_contradiam_mid`. -/
lemma τ_contradiam_mid_def : τ_contradiam_mid = TwoSwitch.mk 1 2 9 6 := by rfl

/-- The `(2, 3, 4)` spider tree on `Fin 10` realizing `d_contradiam` with diameter `7`. -/
noncomputable def T_contradiam_mid : SimpleGraph (Fin 10) :=
  τ_contradiam_mid.apply T_contradiam

/-- Definitional unfolding of `T_contradiam_mid`. -/
lemma T_contradiam_mid_def : T_contradiam_mid = τ_contradiam_mid.apply T_contradiam := by rfl

private instance instDecidableRelTContradiam : DecidableRel T_contradiam.Adj := fun u v ↦ by
  rw [T_contradiam_def, fromEdgeSet_adj]
  exact inferInstance

private lemma hasDegreeSeq_T_contradiam : HasDegreeSeq d_contradiam T_contradiam := by
  rw [hasDegreeSeq_iff_degree]
  decide

private lemma isValid_τ_contradiam : τ_contradiam.IsValid T_contradiam := by
  rw [TwoSwitch.isValid_iff, τ_contradiam_def]
  decide

private lemma isValid_τ_contradiam_mid : τ_contradiam_mid.IsValid T_contradiam := by
  rw [TwoSwitch.isValid_iff, τ_contradiam_mid_def]
  decide

private lemma edgeFinset_card_of_hasDegreeSeq_contradiam {G : SimpleGraph (Fin 10)}
    [DecidableRel G.Adj] (hdeg : HasDegreeSeq d_contradiam G) :
    G.edgeFinset.card = 9 := by
  have hd := (hasDegreeSeq_iff_degree d_contradiam G).mp hdeg
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hval : ∑ v : Fin 10, G.degree v = 18 := by
    simp only [hd, d_contradiam_def]
    decide
  omega

private lemma isTree_of_hasDegreeSeq_contradiam_of_isAcyclic {G : SimpleGraph (Fin 10)}
    (hdeg : HasDegreeSeq d_contradiam G) (hacyc : G.IsAcyclic) :
    G.IsTree := by
  classical
  have hcard : G.edgeSet.ncard = 9 := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact edgeFinset_card_of_hasDegreeSeq_contradiam hdeg
  have hcomp := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hfin10 : Nat.card (Fin 10) = 10 := by simp
  rw [hcard, hfin10] at hcomp
  have hc1 : Nat.card G.ConnectedComponent = 1 := by omega
  exact ⟨G.card_connectedComponent_eq_one_iff.mp hc1, hacyc⟩

private lemma isTree_of_hasDegreeSeq_contradiam_of_connected {G : SimpleGraph (Fin 10)}
    (hdeg : HasDegreeSeq d_contradiam G) (hconn : G.Connected) :
    G.IsTree := by
  classical
  have hcard := edgeFinset_card_of_hasDegreeSeq_contradiam hdeg
  have hcyc := hconn.cyclomaticNumber_add_card_verts
  rw [hcard, Fintype.card_fin] at hcyc
  have hz : G.cyclomaticNumber = 0 := by omega
  exact ⟨hconn, G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hz⟩

private lemma exists_first_step {W : Type*} {G : SimpleGraph W} {a b : W}
    (r : G.Walk a b) (hab : a ≠ b) :
    ∃ c : W, G.Adj a c ∧ c ∈ r.support.tail := by
  cases r with
  | nil => exact absurd rfl hab
  | @cons _ c _ hac _ => exact ⟨c, hac, by simp⟩

private lemma start_notMem_support_tail {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have hnd := hp.support_nodup
  cases p with
  | nil => simp
  | cons _ _ =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

private lemma degree_le_one_of_maximal_rev_path {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hT : G.IsTree) {x u : Fin 10} (q : G.Walk x u) (hq : q.IsPath)
    (hmax : ∀ y : Fin 10, G.Adj x y → y ∈ q.support) :
    G.degree x ≤ 1 := by
  cases q with
  | nil =>
    have hempty : G.neighborFinset x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset] at hy
      have hm := hmax y hy
      rw [Walk.support_nil, List.mem_singleton] at hm
      exact G.ne_of_adj hy hm.symm
    rw [← G.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
    exact Nat.zero_le 1
  | @cons _ z _ hxz rest =>
    have hsub : G.neighborFinset x ⊆ {z} := by
      intro y hy
      rw [mem_neighborFinset] at hy
      have hy_rev : y ∈ (Walk.cons hxz rest).support := hmax y hy
      have hxy_ne : y ≠ x := (G.ne_of_adj hy).symm
      have hp1 : ((Walk.cons hxz rest).takeUntil y hy_rev).IsPath := hq.takeUntil hy_rev
      have hp2 : (Walk.cons hy Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy_ne.symm])
      have heq : (Walk.cons hxz rest).takeUntil y hy_rev = Walk.cons hy Walk.nil :=
        (hT.existsUnique_path x y).unique hp1 hp2
      have hsnd := congrArg Walk.snd heq
      rw [Walk.snd_takeUntil hxy_ne, Walk.snd_cons] at hsnd
      exact Finset.mem_singleton.mpr hsnd.symm
    calc G.degree x = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
      _ ≤ ({z} : Finset (Fin 10)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton z

private lemma degree_le_one_of_maximal_path_in_tree {G : SimpleGraph (Fin 10)}
    [DecidableRel G.Adj] (hT : G.IsTree) {u x : Fin 10} {p : G.Walk u x} (hp : p.IsPath)
    (hmax : ∀ y : Fin 10, G.Adj x y → y ∈ p.support) :
    G.degree x ≤ 1 :=
  degree_le_one_of_maximal_rev_path hT p.reverse hp.reverse fun y hy ↦ by
    rw [Walk.support_reverse, List.mem_reverse]; exact hmax y hy

private lemma exists_maximal_path_extension (G : SimpleGraph (Fin 10)) :
    ∀ (k : ℕ) {w : Fin 10} (q : G.Walk 0 w), q.IsPath → 10 - q.length ≤ k →
      ∃ (x : Fin 10) (p : G.Walk 0 x),
        p.IsPath ∧ (∀ v ∈ q.support, v ∈ p.support) ∧ ∀ y, G.Adj x y → y ∈ p.support
  | 0, _, q, hq, hk => by
    have hlt : q.length < 10 := by simpa using hq.length_lt
    omega
  | k + 1, w, q, hq, hk => by
    by_cases hall : ∀ y : Fin 10, G.Adj w y → y ∈ q.support
    · exact ⟨w, q, hq, fun _ hv ↦ hv, hall⟩
    · push Not at hall
      rcases hall with ⟨y, hwy, hy_not⟩
      have hq' : (q.concat hwy).IsPath := hq.concat hy_not hwy
      have hk' : 10 - (q.concat hwy).length ≤ k := by
        rw [Walk.length_concat]
        have hlt : q.length < 10 := by simpa using hq.length_lt
        omega
      obtain ⟨x, p, hp, hsub, hmax⟩ := exists_maximal_path_extension G k (q.concat hwy) hq' hk'
      refine ⟨x, p, hp, fun v hv ↦ hsub v (by simp [Walk.support_concat, hv]), hmax⟩

private lemma two_le_degree_of_internal_mem_path {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    {u v w : Fin 10} {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    2 ≤ G.degree w := by
  obtain ⟨x, hwx, hx_tail⟩ := exists_first_step (p.takeUntil w hw).reverse hwu
  obtain ⟨y, hwy, hy_suf⟩ := exists_first_step (p.dropUntil w hw) hwv
  have hx_pre : x ∈ (p.takeUntil w hw).support := by
    have hm := List.mem_of_mem_tail hx_tail
    rwa [Walk.support_reverse, List.mem_reverse] at hm
  have hxy : x ≠ y := by
    intro hxy_eq; subst hxy_eq
    have hnd : ((p.takeUntil w hw).append (p.dropUntil w hw)).support.Nodup := by
      rw [Walk.take_spec]; exact hp.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 x hx_pre x hy_suf rfl
  have hsub : ({x, y} : Finset (Fin 10)) ⊆ G.neighborFinset w := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
  calc 2 = ({x, y} : Finset (Fin 10)).card := (Finset.card_pair hxy).symm
    _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
    _ = G.degree w := G.card_neighborFinset_eq_degree w

private lemma support_inter_eq_zero_of_contradiam {G : SimpleGraph (Fin 10)}
    (hdeg : HasDegreeSeq d_contradiam G) (hT : G.IsTree) {ℓ₁ ℓ₂ : Fin 10} (hℓ : ℓ₁ ≠ ℓ₂)
    (hd₁ : d_contradiam ℓ₁ = 1) (hd₂ : d_contradiam ℓ₂ = 1)
    {p₁ : G.Walk 0 ℓ₁} {p₂ : G.Walk 0 ℓ₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    ∀ x : Fin 10, x ∈ p₁.support → x ∈ p₂.support → x = 0 := by
  classical
  have hdeg_eq := (hasDegreeSeq_iff_degree d_contradiam G).mp hdeg
  have hℓ₁_ne0 : ℓ₁ ≠ 0 := by intro h0; subst h0; simp [d_contradiam_def] at hd₁
  have hℓ₂_ne0 : ℓ₂ ≠ 0 := by intro h0; subst h0; simp [d_contradiam_def] at hd₂
  let pred : Fin 10 → Bool := fun z ↦ decide (z ∈ p₂.support)
  let common := p₁.support.filter pred
  have hc_ne : common ≠ [] := List.ne_nil_of_mem (by simp [common, pred] : (0 : Fin 10) ∈ common)
  obtain ⟨w, hw_def⟩ : ∃ w, w = common.getLast hc_ne := ⟨_, rfl⟩
  have hw_mem : w ∈ common := hw_def ▸ List.getLast_mem hc_ne
  have hw₁ : w ∈ p₁.support := (List.mem_filter.mp hw_mem).1
  have hw₂ : w ∈ p₂.support := of_decide_eq_true (List.mem_filter.mp hw_mem).2
  have hp₁_split : p₁.support =
      (p₁.takeUntil w hw₁).support ++ (p₁.dropUntil w hw₁).support.tail := by
    have h := congrArg Walk.support (Walk.take_spec p₁ hw₁).symm
    rwa [Walk.support_append] at h
  have not_in_suf : ∀ z ∈ (p₁.dropUntil w hw₁).support.tail, z ∉ p₂.support := by
    intro z hz_suf hz_p₂
    have hflt : common = (p₁.takeUntil w hw₁).support.filter pred ++
        (p₁.dropUntil w hw₁).support.tail.filter pred := by
      dsimp only [common]; rw [hp₁_split, List.filter_append]
    have hne_right : (p₁.dropUntil w hw₁).support.tail.filter pred ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hz_suf, decide_eq_true hz_p₂⟩)
    have hlast : w = ((p₁.dropUntil w hw₁).support.tail.filter pred).getLast hne_right :=
      hw_def.trans (by simp only [hflt, List.getLast_append_of_ne_nil _ hne_right])
    have hw_in_right : w ∈ (p₁.dropUntil w hw₁).support.tail := by
      have hm := (List.mem_filter.mp (List.getLast_mem hne_right)).1
      rwa [← hlast] at hm
    have hnd := hp₁.support_nodup
    rw [hp₁_split, List.nodup_append] at hnd
    exact hnd.2.2 w (Walk.end_mem_support _) w hw_in_right rfl
  have hw_zero : w = 0 := by
    by_contra hw0
    have hw_ne1 : w ≠ ℓ₁ := by
      intro heq; rw [heq] at hw₂
      have h2 := two_le_degree_of_internal_mem_path hp₂ hw₂ hℓ₁_ne0 hℓ
      rw [hdeg_eq ℓ₁, hd₁] at h2; omega
    have hw_ne2 : w ≠ ℓ₂ := by
      intro heq; rw [heq] at hw₁
      have h2 := two_le_degree_of_internal_mem_path hp₁ hw₁ hℓ₂_ne0 hℓ.symm
      rw [hdeg_eq ℓ₂, hd₂] at h2; omega
    have hpre_eq : p₁.takeUntil w hw₁ = p₂.takeUntil w hw₂ :=
      (hT.existsUnique_path 0 w).unique (hp₁.takeUntil hw₁) (hp₂.takeUntil hw₂)
    obtain ⟨u, hwu, hu_tail⟩ := exists_first_step (p₁.takeUntil w hw₁).reverse hw0
    obtain ⟨v₁, hwv₁, hv₁_suf⟩ := exists_first_step (p₁.dropUntil w hw₁) hw_ne1
    obtain ⟨v₂, hwv₂, hv₂_suf⟩ := exists_first_step (p₂.dropUntil w hw₂) hw_ne2
    have hu_pre1 : u ∈ (p₁.takeUntil w hw₁).support := by
      have hm := List.mem_of_mem_tail hu_tail
      rwa [Walk.support_reverse, List.mem_reverse] at hm
    have hu_pre2 : u ∈ (p₂.takeUntil w hw₂).support := hpre_eq ▸ hu_pre1
    have huv₁ : u ≠ v₁ := by
      intro heq; subst heq
      have hnd : ((p₁.takeUntil w hw₁).append (p₁.dropUntil w hw₁)).support.Nodup := by
        rw [Walk.take_spec]; exact hp₁.support_nodup
      rw [Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 u hu_pre1 u hv₁_suf rfl
    have huv₂ : u ≠ v₂ := by
      intro heq; subst heq
      have hnd : ((p₂.takeUntil w hw₂).append (p₂.dropUntil w hw₂)).support.Nodup := by
        rw [Walk.take_spec]; exact hp₂.support_nodup
      rw [Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 u hu_pre2 u hv₂_suf rfl
    have hv₂_p₂ : v₂ ∈ p₂.support :=
      Walk.support_dropUntil_subset_support p₂ hw₂ (List.mem_of_mem_tail hv₂_suf)
    have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ not_in_suf v₁ hv₁_suf (heq ▸ hv₂_p₂)
    have hsub : ({u, v₁, v₂} : Finset (Fin 10)) ⊆ G.neighborFinset w := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v₁, v₂} : Finset (Fin 10)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv₁, huv₂]), Finset.card_pair hv₁₂]
    have hdeg3 : 3 ≤ d_contradiam w := by
      rw [← hdeg_eq w, ← G.card_neighborFinset_eq_degree]
      exact hcard3 ▸ Finset.card_le_card hsub
    have h3_zero : ∀ z : Fin 10, 3 ≤ d_contradiam z → z = 0 := by
      rw [d_contradiam_def]; decide
    exact hw0 (h3_zero w hdeg3)
  intro x hx₁ hx₂
  have hx_pre : x ∈ (p₁.takeUntil w hw₁).support := by
    by_contra hx_not
    rw [hp₁_split, List.mem_append] at hx₁
    exact not_in_suf x (hx₁.resolve_left hx_not) hx₂
  subst hw_zero
  rw [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hx_pre
  exact hx_pre

private lemma dist_eq_length_of_isPath_in_tree {G : SimpleGraph (Fin 10)} (hT : G.IsTree)
    {u v : Fin 10} {p : G.Walk u v} (hp : p.IsPath) :
    G.dist u v = p.length := by
  obtain ⟨q, hq_path, hq_len⟩ := hT.1.exists_path_of_dist u v
  rw [← hq_len, (hT.existsUnique_path u v).unique hp hq_path]

private lemma diam_eq_of_contradiam_paths {G : SimpleGraph (Fin 10)}
    (hdeg : HasDegreeSeq d_contradiam G) (hT : G.IsTree)
    {p₇ : G.Walk 0 7} {p₈ : G.Walk 0 8} {p₉ : G.Walk 0 9}
    (hp₇ : p₇.IsPath) (hp₈ : p₈.IsPath) (hp₉ : p₉.IsPath) :
    1 ≤ p₇.length ∧ 1 ≤ p₈.length ∧ 1 ≤ p₉.length ∧
      p₇.length + p₈.length + p₉.length = 9 ∧
      G.diam =
        max (p₇.length + p₈.length) (max (p₇.length + p₉.length) (p₈.length + p₉.length)) := by
  classical
  have hdeg_eq := (hasDegreeSeq_iff_degree d_contradiam G).mp hdeg
  have hl₇ : 1 ≤ p₇.length := by cases p₇ with | cons _ _ => simp
  have hl₈ : 1 ≤ p₈.length := by cases p₈ with | cons _ _ => simp
  have hl₉ : 1 ≤ p₉.length := by cases p₉ with | cons _ _ => simp
  have hcover : ∀ v : Fin 10, v ∈ p₇.support ∨ v ∈ p₈.support ∨ v ∈ p₉.support := by
    intro v
    obtain ⟨q, hq, _⟩ := hT.existsUnique_path 0 v
    obtain ⟨x, p, hp, hsub, hmax⟩ := exists_maximal_path_extension G 10 q hq (by omega)
    have hdx : d_contradiam x ≤ 1 := by
      rw [← hdeg_eq x]
      exact degree_le_one_of_maximal_path_in_tree hT hp hmax
    have hx_leaf : x = 7 ∨ x = 8 ∨ x = 9 := by
      rw [d_contradiam_def] at hdx
      fin_cases x <;> simp_all
    have hv_p : v ∈ p.support := hsub v (Walk.end_mem_support q)
    rcases hx_leaf with rfl | rfl | rfl
    · exact Or.inl ((hT.existsUnique_path 0 7).unique hp₇ hp ▸ hv_p)
    · exact Or.inr (Or.inl ((hT.existsUnique_path 0 8).unique hp₈ hp ▸ hv_p))
    · exact Or.inr (Or.inr ((hT.existsUnique_path 0 9).unique hp₉ hp ▸ hv_p))
  have hd78 := support_inter_eq_zero_of_contradiam hdeg hT (by decide : (7 : Fin 10) ≠ 8)
    (by decide) (by decide) hp₇ hp₈
  have hd79 := support_inter_eq_zero_of_contradiam hdeg hT (by decide : (7 : Fin 10) ≠ 9)
    (by decide) (by decide) hp₇ hp₉
  have hd89 := support_inter_eq_zero_of_contradiam hdeg hT (by decide : (8 : Fin 10) ≠ 9)
    (by decide) (by decide) hp₈ hp₉
  have hdisj_tail : ∀ {a b : Fin 10} {pa : G.Walk 0 a} {pb : G.Walk 0 b},
      pa.IsPath → (∀ x, x ∈ pa.support → x ∈ pb.support → x = 0) →
      Disjoint pa.support.tail.toFinset pb.support.tail.toFinset := by
    intro a b pa pb hpa hinter
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [List.mem_toFinset] at hxa hxb
    have hx0 : x = 0 := hinter x (List.mem_of_mem_tail hxa) (List.mem_of_mem_tail hxb)
    exact start_notMem_support_tail hpa (hx0 ▸ hxa)
  have htail_len : ∀ {a : Fin 10} (pa : G.Walk 0 a), pa.IsPath →
      pa.support.tail.toFinset.card = pa.length := fun pa hpa ↦ by
    rw [List.toFinset_card_of_nodup hpa.support_nodup.tail, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel]
  let S₇ := p₇.support.tail.toFinset
  let S₈ := p₈.support.tail.toFinset
  let S₉ := p₉.support.tail.toFinset
  have hunion : S₇ ∪ S₈ ∪ S₉ = Finset.univ.erase 0 := by
    ext v
    simp only [S₇, S₈, S₉, Finset.mem_union, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_univ, and_true]
    have tail_mem_iff : ∀ {a : Fin 10} (pa : G.Walk 0 a), pa.IsPath →
        (v ∈ pa.support.tail ↔ v ≠ 0 ∧ v ∈ pa.support) := fun pa hpa ↦ by
      have h0_not := start_notMem_support_tail hpa
      cases pa with
      | nil => simp
      | cons _ _ =>
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
        exact ⟨fun hv ↦ ⟨fun h0 ↦ h0_not (h0 ▸ hv), Or.inr hv⟩,
          fun ⟨hne, hv⟩ ↦ hv.resolve_left hne⟩
    rw [tail_mem_iff p₇ hp₇, tail_mem_iff p₈ hp₈, tail_mem_iff p₉ hp₉]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hne
      rcases hcover v with hv | hv | hv
      · exact Or.inl (Or.inl ⟨hne, hv⟩)
      · exact Or.inl (Or.inr ⟨hne, hv⟩)
      · exact Or.inr ⟨hne, hv⟩
  have hsum9 : p₇.length + p₈.length + p₉.length = 9 := by
    have hc := congrArg Finset.card hunion
    have hd1 : Disjoint S₇ S₈ := hdisj_tail hp₇ hd78
    have hd2 : Disjoint (S₇ ∪ S₈) S₉ :=
      Finset.disjoint_union_left.mpr ⟨hdisj_tail hp₇ hd79, hdisj_tail hp₈ hd89⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      htail_len p₇ hp₇, htail_len p₈ hp₈, htail_len p₉ hp₉,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hpair_dist : ∀ {a b : Fin 10} {pa : G.Walk 0 a} {pb : G.Walk 0 b},
      pa.IsPath → pb.IsPath → (∀ x, x ∈ pa.support → x ∈ pb.support → x = 0) →
      G.dist a b = pa.length + pb.length := by
    intro a b pa pb hpa hpb hinter
    have happ_path : (pa.reverse.append pb).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hpa.reverse.support_nodup, hpb.support_nodup.tail, fun x hxa y hyb hxy ↦ ?_⟩
      subst hxy
      rw [Walk.support_reverse, List.mem_reverse] at hxa
      have hx0 : x = 0 := hinter x hxa (List.mem_of_mem_tail hyb)
      exact start_notMem_support_tail hpb (hx0 ▸ hyb)
    rw [dist_eq_length_of_isPath_in_tree hT happ_path, Walk.length_append, Walk.length_reverse]
  have hdist_same_arm : ∀ {a u v : Fin 10} {pa : G.Walk 0 a},
      u ∈ pa.support → v ∈ pa.support → G.dist u v ≤ pa.length := by
    intro a u v pa hu hv
    wlog hle : (pa.takeUntil u hu).length ≤ (pa.takeUntil v hv).length generalizing u v
    · rw [SimpleGraph.dist_comm]
      exact this hv hu (by omega)
    have hu_in_pv : u ∈ (pa.takeUntil v hv).support := by
      have hget := Walk.getVert_takeUntil hv hle
      rw [Walk.getVert_length_takeUntil hu] at hget
      exact hget ▸ Walk.getVert_mem_support (pa.takeUntil v hv) (pa.takeUntil u hu).length
    calc G.dist u v ≤ ((pa.takeUntil v hv).dropUntil u hu_in_pv).length := G.dist_le _
      _ ≤ (pa.takeUntil v hv).length := Walk.length_dropUntil_le_length _ _
      _ ≤ pa.length := Walk.length_takeUntil_le_length _ _
  have hdist_diff : ∀ {a b u v : Fin 10} {pa : G.Walk 0 a} {pb : G.Walk 0 b},
      u ∈ pa.support → v ∈ pb.support → G.dist u v ≤ pa.length + pb.length := by
    intro a b u v pa pb hu hv
    have h1 := hdist_same_arm (Walk.start_mem_support pa) hu
    have h2 := hdist_same_arm (Walk.start_mem_support pb) hv
    have h3 : G.dist u v ≤ G.dist u 0 + G.dist 0 v := hT.1.dist_triangle
    rw [SimpleGraph.dist_comm (u := u) (v := 0)] at h3
    omega
  let M := max (p₇.length + p₈.length) (max (p₇.length + p₉.length) (p₈.length + p₉.length))
  have hediam_ne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hT.1
  have hdiam_le : G.diam ≤ M := by
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [← huv]
    rcases hcover u with hu7 | hu8 | hu9 <;> rcases hcover v with hv7 | hv8 | hv9
    · have h := hdist_same_arm hu7 hv7; omega
    · have h := hdist_diff hu7 hv8; omega
    · have h := hdist_diff hu7 hv9; omega
    · have h := hdist_diff hu8 hv7; omega
    · have h := hdist_same_arm hu8 hv8; omega
    · have h := hdist_diff hu8 hv9; omega
    · have h := hdist_diff hu9 hv7; omega
    · have h := hdist_diff hu9 hv8; omega
    · have h := hdist_same_arm hu9 hv9; omega
  have hM_le : M ≤ G.diam := by
    have h1 : p₇.length + p₈.length ≤ G.diam :=
      hpair_dist hp₇ hp₈ hd78 ▸ G.dist_le_diam hediam_ne
    have h2 : p₇.length + p₉.length ≤ G.diam :=
      hpair_dist hp₇ hp₉ hd79 ▸ G.dist_le_diam hediam_ne
    have h3 : p₈.length + p₉.length ≤ G.diam :=
      hpair_dist hp₈ hp₉ hd89 ▸ G.dist_le_diam hediam_ne
    omega
  exact ⟨hl₇, hl₈, hl₉, hsum9, le_antisymm hdiam_le hM_le⟩

private lemma connected_of_three_arm_walks {G : SimpleGraph (Fin 10)}
    {p₇ : G.Walk 0 7} {p₈ : G.Walk 0 8} {p₉ : G.Walk 0 9}
    (hcov : ∀ v : Fin 10, v ∈ p₇.support ∨ v ∈ p₈.support ∨ v ∈ p₉.support) :
    G.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hr : ∀ w : Fin 10, G.Reachable 0 w := fun w ↦ by
    rcases hcov w with hw | hw | hw
    · exact ⟨p₇.takeUntil w hw⟩
    · exact ⟨p₈.takeUntil w hw⟩
    · exact ⟨p₉.takeUntil w hw⟩
  exact (hr u).symm.trans (hr v)

private lemma isTree_T_contradiam_and_diam : T_contradiam.IsTree ∧ T_contradiam.diam = 6 := by
  let p₇ : T_contradiam.Walk 0 7 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  let p₈ : T_contradiam.Walk 0 8 :=
    .cons (v := 3) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))
  let p₉ : T_contradiam.Walk 0 9 :=
    .cons (v := 5) (by decide) (.cons (v := 6) (by decide) (.cons (by decide) .nil))
  have hp₇ : p₇.IsPath := by
    rw [Walk.isPath_def]; change ([0, 1, 2, 7] : List (Fin 10)).Nodup; decide
  have hp₈ : p₈.IsPath := by
    rw [Walk.isPath_def]; change ([0, 3, 4, 8] : List (Fin 10)).Nodup; decide
  have hp₉ : p₉.IsPath := by
    rw [Walk.isPath_def]; change ([0, 5, 6, 9] : List (Fin 10)).Nodup; decide
  have hcov : ∀ v : Fin 10, v ∈ p₇.support ∨ v ∈ p₈.support ∨ v ∈ p₉.support := by
    change ∀ v : Fin 10, v ∈ ([0, 1, 2, 7] : List (Fin 10)) ∨
      v ∈ ([0, 3, 4, 8] : List (Fin 10)) ∨ v ∈ ([0, 5, 6, 9] : List (Fin 10))
    decide
  have hT := isTree_of_hasDegreeSeq_contradiam_of_connected hasDegreeSeq_T_contradiam
    (connected_of_three_arm_walks hcov)
  have hd := (diam_eq_of_contradiam_paths hasDegreeSeq_T_contradiam hT hp₇ hp₈ hp₉).2.2.2.2
  exact ⟨hT, by simpa [p₇, p₈, p₉] using hd⟩

private lemma adj_T_contradiam' {u v : Fin 10}
    (h : (T_contradiam.Adj u v ∧ s(u, v) ≠ s(1, 0) ∧ s(u, v) ≠ s(6, 9)) ∨
      s(u, v) = s(1, 6) ∨ s(u, v) = s(0, 9)) :
    T_contradiam'.Adj u v := by
  rw [T_contradiam'_def, τ_contradiam.adj_apply_of_isValid isValid_τ_contradiam]
  simpa [τ_contradiam_def] using h

private lemma isTree_T_contradiam'_and_diam : T_contradiam'.IsTree ∧ T_contradiam'.diam = 8 := by
  let p₇ : T_contradiam'.Walk 0 7 :=
    .cons (v := 5) (adj_T_contradiam' (by decide))
      (.cons (v := 6) (adj_T_contradiam' (by decide))
        (.cons (v := 1) (adj_T_contradiam' (by decide))
          (.cons (v := 2) (adj_T_contradiam' (by decide))
            (.cons (adj_T_contradiam' (by decide)) .nil))))
  let p₈ : T_contradiam'.Walk 0 8 :=
    .cons (v := 3) (adj_T_contradiam' (by decide))
      (.cons (v := 4) (adj_T_contradiam' (by decide))
        (.cons (adj_T_contradiam' (by decide)) .nil))
  let p₉ : T_contradiam'.Walk 0 9 := .cons (adj_T_contradiam' (by decide)) .nil
  have hp₇ : p₇.IsPath := by
    rw [Walk.isPath_def]; change ([0, 5, 6, 1, 2, 7] : List (Fin 10)).Nodup; decide
  have hp₈ : p₈.IsPath := by
    rw [Walk.isPath_def]; change ([0, 3, 4, 8] : List (Fin 10)).Nodup; decide
  have hp₉ : p₉.IsPath := by
    rw [Walk.isPath_def]; change ([0, 9] : List (Fin 10)).Nodup; decide
  have hcov : ∀ v : Fin 10, v ∈ p₇.support ∨ v ∈ p₈.support ∨ v ∈ p₉.support := by
    change ∀ v : Fin 10, v ∈ ([0, 5, 6, 1, 2, 7] : List (Fin 10)) ∨
      v ∈ ([0, 3, 4, 8] : List (Fin 10)) ∨ v ∈ ([0, 9] : List (Fin 10))
    decide
  have hdeg' : HasDegreeSeq d_contradiam T_contradiam' :=
    T_contradiam'_def ▸ τ_contradiam.hasDegreeSeq_apply hasDegreeSeq_T_contradiam
  have hT := isTree_of_hasDegreeSeq_contradiam_of_connected hdeg'
    (connected_of_three_arm_walks hcov)
  have hd := (diam_eq_of_contradiam_paths hdeg' hT hp₇ hp₈ hp₉).2.2.2.2
  exact ⟨hT, by simpa [p₇, p₈, p₉] using hd⟩

private lemma adj_T_contradiam_mid {u v : Fin 10}
    (h : (T_contradiam.Adj u v ∧ s(u, v) ≠ s(1, 2) ∧ s(u, v) ≠ s(9, 6)) ∨
      s(u, v) = s(1, 9) ∨ s(u, v) = s(2, 6)) :
    T_contradiam_mid.Adj u v := by
  rw [T_contradiam_mid_def, τ_contradiam_mid.adj_apply_of_isValid isValid_τ_contradiam_mid]
  simpa [τ_contradiam_mid_def] using h

private lemma isTree_T_contradiam_mid_and_diam :
    T_contradiam_mid.IsTree ∧ T_contradiam_mid.diam = 7 := by
  let p₇ : T_contradiam_mid.Walk 0 7 :=
    .cons (v := 5) (adj_T_contradiam_mid (by decide))
      (.cons (v := 6) (adj_T_contradiam_mid (by decide))
        (.cons (v := 2) (adj_T_contradiam_mid (by decide))
          (.cons (adj_T_contradiam_mid (by decide)) .nil)))
  let p₈ : T_contradiam_mid.Walk 0 8 :=
    .cons (v := 3) (adj_T_contradiam_mid (by decide))
      (.cons (v := 4) (adj_T_contradiam_mid (by decide))
        (.cons (adj_T_contradiam_mid (by decide)) .nil))
  let p₉ : T_contradiam_mid.Walk 0 9 :=
    .cons (v := 1) (adj_T_contradiam_mid (by decide))
      (.cons (adj_T_contradiam_mid (by decide)) .nil)
  have hp₇ : p₇.IsPath := by
    rw [Walk.isPath_def]; change ([0, 5, 6, 2, 7] : List (Fin 10)).Nodup; decide
  have hp₈ : p₈.IsPath := by
    rw [Walk.isPath_def]; change ([0, 3, 4, 8] : List (Fin 10)).Nodup; decide
  have hp₉ : p₉.IsPath := by
    rw [Walk.isPath_def]; change ([0, 1, 9] : List (Fin 10)).Nodup; decide
  have hcov : ∀ v : Fin 10, v ∈ p₇.support ∨ v ∈ p₈.support ∨ v ∈ p₉.support := by
    change ∀ v : Fin 10, v ∈ ([0, 5, 6, 2, 7] : List (Fin 10)) ∨
      v ∈ ([0, 3, 4, 8] : List (Fin 10)) ∨ v ∈ ([0, 1, 9] : List (Fin 10))
    decide
  have hdeg_m : HasDegreeSeq d_contradiam T_contradiam_mid :=
    T_contradiam_mid_def ▸ τ_contradiam_mid.hasDegreeSeq_apply hasDegreeSeq_T_contradiam
  have hT := isTree_of_hasDegreeSeq_contradiam_of_connected hdeg_m
    (connected_of_three_arm_walks hcov)
  have hd := (diam_eq_of_contradiam_paths hdeg_m hT hp₇ hp₈ hp₉).2.2.2.2
  exact ⟨hT, by simpa [p₇, p₈, p₉] using hd⟩

/-- `τ_contradiam` is a valid t-switch on `T_contradiam`. -/
theorem contradiam_isTSwitch : IsTSwitch τ_contradiam T_contradiam := by
  rw [isTSwitch_iff, ← T_contradiam'_def]
  exact ⟨isTree_T_contradiam_and_diam.1, isValid_τ_contradiam, isTree_T_contradiam'_and_diam.1⟩

/-- `τ_contradiam` is a valid f-switch on `T_contradiam`. -/
theorem contradiam_isFSwitch : IsFSwitch τ_contradiam T_contradiam := by
  rw [isFSwitch_iff, ← T_contradiam'_def]
  exact ⟨isTree_T_contradiam_and_diam.1.2, isValid_τ_contradiam,
    isTree_T_contradiam'_and_diam.1.2⟩

/-- `T_contradiam` has diameter `6`. -/
theorem contradiam_diam_T : T_contradiam.diam = 6 :=
  isTree_T_contradiam_and_diam.2

/-- `T_contradiam_mid` has diameter `7`. -/
theorem contradiam_diam_T_mid : T_contradiam_mid.diam = 7 :=
  isTree_T_contradiam_mid_and_diam.2

/-- `T_contradiam'` has diameter `8`. -/
theorem contradiam_diam_T' : T_contradiam'.diam = 8 :=
  isTree_T_contradiam'_and_diam.2

/-- Applying `τ_contradiam` increases the diameter of `T_contradiam` by `2`. -/
theorem contradiam_diam_sub : (T_contradiam'.diam : ℤ) - (T_contradiam.diam : ℤ) = 2 := by
  rw [contradiam_diam_T', contradiam_diam_T]
  norm_num

/-- Diameter is **not** 2-switch-stable in $\mathcal{F}(d_{\mathrm{contradiam}})$. -/
theorem contradiam_not_isStableIn :
    ¬ IsStableIn d_contradiam {G | G.1.IsAcyclic}
      (fun G : SimpleGraph (Fin 10) ↦ (G.diam : ℤ)) := by
  rw [isStableIn_iff]
  intro hstab
  let G₀ : DegreeRealization d_contradiam := ⟨T_contradiam, hasDegreeSeq_T_contradiam⟩
  have hG₀ : G₀ ∈ {G : DegreeRealization d_contradiam | G.1.IsAcyclic} :=
    isTree_T_contradiam_and_diam.1.2
  have hG₁ : (⟨τ_contradiam.apply G₀.1, τ_contradiam.hasDegreeSeq_apply G₀.2⟩ :
      DegreeRealization d_contradiam) ∈ {G : DegreeRealization d_contradiam | G.1.IsAcyclic} := by
    change (τ_contradiam.apply T_contradiam).IsAcyclic
    rw [← T_contradiam'_def]
    exact isTree_T_contradiam'_and_diam.1.2
  have hle := hstab hG₀ isValid_τ_contradiam hG₁
  change |(T_contradiam'.diam : ℤ) - (T_contradiam.diam : ℤ)| ≤ 1 at hle
  rw [contradiam_diam_sub] at hle
  norm_num at hle

/-- The exact set of diameters attained on $\mathcal{F}(d_{\mathrm{contradiam}})$ is
`{6, 7, 8}`. -/
theorem contradiam_image_diam :
    (fun G : DegreeRealization d_contradiam ↦ (G.1.diam : ℤ)) '' {G | G.1.IsAcyclic} =
      ({6, 7, 8} : Set ℤ) := by
  ext k
  simp only [Set.mem_image, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨G, hdeg⟩, hacyc, rfl⟩
    have hT := isTree_of_hasDegreeSeq_contradiam_of_isAcyclic hdeg hacyc
    obtain ⟨p₇, hp₇, _⟩ := hT.existsUnique_path 0 7
    obtain ⟨p₈, hp₈, _⟩ := hT.existsUnique_path 0 8
    obtain ⟨p₉, hp₉, _⟩ := hT.existsUnique_path 0 9
    obtain ⟨hl₇, hl₈, hl₉, hsum, hdiam⟩ := diam_eq_of_contradiam_paths hdeg hT hp₇ hp₈ hp₉
    rw [hdiam]; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨T_contradiam, hasDegreeSeq_T_contradiam⟩, isTree_T_contradiam_and_diam.1.2,
        by simp [contradiam_diam_T]⟩
    · refine ⟨⟨T_contradiam_mid, ?_⟩, isTree_T_contradiam_mid_and_diam.1.2,
        by simp [contradiam_diam_T_mid]⟩
      rw [T_contradiam_mid_def]
      exact τ_contradiam_mid.hasDegreeSeq_apply hasDegreeSeq_T_contradiam
    · refine ⟨⟨T_contradiam', ?_⟩, isTree_T_contradiam'_and_diam.1.2,
        by simp [contradiam_diam_T']⟩
      rw [T_contradiam'_def]; exact τ_contradiam.hasDegreeSeq_apply hasDegreeSeq_T_contradiam

/-- Diameter satisfies the interval property in $\mathcal{F}(d_{\mathrm{contradiam}})$. -/
theorem contradiam_hasIntervalPropertyIn :
    HasIntervalPropertyIn d_contradiam {G | G.1.IsAcyclic}
      (fun G : SimpleGraph (Fin 10) ↦ (G.diam : ℤ)) := by
  have hne : ({G : DegreeRealization d_contradiam | G.1.IsAcyclic}).Nonempty :=
    ⟨⟨T_contradiam, hasDegreeSeq_T_contradiam⟩, isTree_T_contradiam_and_diam.1.2⟩
  rw [hasIntervalPropertyIn_iff_image_eq_Icc hne]
  refine ⟨6, 8, ?_⟩
  rw [contradiam_image_diam]
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega

/-- Complete counterexample showing that the converse of `printparamgeneral` fails: on
$\mathcal{F}(d_{\mathrm{contradiam}})$, diameter attains the interval `{6, 7, 8}` and hence has
the interval property, yet is not 2-switch-stable. -/
theorem contradiam :
    ¬ IsStableIn d_contradiam {G | G.1.IsAcyclic}
        (fun G : SimpleGraph (Fin 10) ↦ (G.diam : ℤ)) ∧
      HasIntervalPropertyIn d_contradiam {G | G.1.IsAcyclic}
        (fun G : SimpleGraph (Fin 10) ↦ (G.diam : ℤ)) ∧
      (fun G : DegreeRealization d_contradiam ↦ (G.1.diam : ℤ)) '' {G | G.1.IsAcyclic} =
        ({6, 7, 8} : Set ℤ) :=
  ⟨contradiam_not_isStableIn, contradiam_hasIntervalPropertyIn, contradiam_image_diam⟩

end DiameterCounterexample

/-! ### 3. Independence, Vertex-Covering, and Clique Numbers -/

section IndependenceVertexCoverClique

variable {V : Type*}

/-- The independence number $\alpha(G)$ is 2-switch-stable. -/
theorem indep_stable [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (G.indepNum : ℤ)) := by
  classical
  refine isStable_of_sub_one_le fun G τ hτ ↦ ?_
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI_indep : G.IsIndepSet (I : Set V) := hI.isIndepSet
  have hI_card : I.card = G.indepNum := hI.card_eq
  rcases (τ.isValid_iff G).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, _, _⟩
  have hnot_ab : ¬ (τ.a ∈ I ∧ τ.b ∈ I) := fun ⟨ha, hb⟩ ↦ hI_indep ha hb hab eab
  have hnot_cd : ¬ (τ.c ∈ I ∧ τ.d ∈ I) := fun ⟨hc, hd⟩ ↦ hI_indep hc hd hcd ecd
  by_cases hac_mem : τ.a ∈ I ∧ τ.c ∈ I
  · have hb_not : τ.b ∉ I := fun hb ↦ hnot_ab ⟨hac_mem.1, hb⟩
    have hd_not : τ.d ∉ I := fun hd ↦ hnot_cd ⟨hac_mem.2, hd⟩
    have h_erase : (τ.apply G).IsIndepSet ((I.erase τ.a : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, Finset.mem_erase] at hu hv
      rw [τ.adj_apply_of_isValid hτ] at hadj
      rcases hadj with ⟨hG, _, _⟩ | heq | heq
      · exact hI_indep hu.2 hv.2 huv hG
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hu.1 rfl
        · exact hv.1 rfl
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hb_not hu.2
        · exact hb_not hv.2
    have hle := h_erase.card_le_indepNum
    have hc_er := Finset.card_erase_of_mem hac_mem.1
    omega
  · by_cases hbd_mem : τ.b ∈ I ∧ τ.d ∈ I
    · have ha_not : τ.a ∉ I := fun ha ↦ hnot_ab ⟨ha, hbd_mem.1⟩
      have h_erase : (τ.apply G).IsIndepSet ((I.erase τ.b : Finset V) : Set V) := by
        intro u hu v hv huv hadj
        rw [Finset.mem_coe, Finset.mem_erase] at hu hv
        rw [τ.adj_apply_of_isValid hτ] at hadj
        rcases hadj with ⟨hG, _, _⟩ | heq | heq
        · exact hI_indep hu.2 hv.2 huv hG
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ha_not hu.2
          · exact ha_not hv.2
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu.1 rfl
          · exact hv.1 rfl
      have hle := h_erase.card_le_indepNum
      have hc_er := Finset.card_erase_of_mem hbd_mem.1
      omega
    · have h_keep : (τ.apply G).IsIndepSet (I : Set V) := by
        intro u hu v hv huv hadj
        rw [τ.adj_apply_of_isValid hτ] at hadj
        rcases hadj with ⟨hG, _, _⟩ | heq | heq
        · exact hI_indep hu hv huv hG
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hac_mem ⟨hu, hv⟩
          · exact hac_mem ⟨hv, hu⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hbd_mem ⟨hu, hv⟩
          · exact hbd_mem ⟨hv, hu⟩
      have hle := h_keep.card_le_indepNum
      omega

/-- The vertex-covering number $\nu(G)$ is 2-switch-stable. -/
theorem vertex_cover_stable [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (G.vertexCoverNum.toNat : ℤ)) := by
  obtain ⟨_⟩ := nonempty_fintype V
  rw [isStable_iff_forall_twoSwitch]
  intro G τ hτ
  have h1 := G.indepNum_add_vertexCoverNum
  have h2 := (τ.apply G).indepNum_add_vertexCoverNum
  have hind := (isStable_iff_forall_twoSwitch _).mp indep_stable G τ hτ
  rw [abs_le] at hind ⊢
  omega

/-- If `τ` is valid on `H`, then `τ.inv` is valid on the complement graph `Hᶜ`. -/
theorem TwoSwitch.isValid_inv_compl {τ : TwoSwitch V} {H : SimpleGraph V} (hτ : τ.IsValid H) :
    τ.inv.IsValid Hᶜ := by
  rcases (τ.isValid_iff H).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  rw [TwoSwitch.isValid_iff]
  simp only [TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c, TwoSwitch.inv_d, compl_adj,
    not_and]
  exact ⟨hac, hab, had, hbc.symm, hcd, hbd, ⟨hac, nac⟩, ⟨hbd, nbd⟩,
    fun _ h ↦ h eab, fun _ h ↦ h ecd⟩

/-- Complement duality for a valid 2-switch: $\overline{\tau(H)} = \tau^{-1}(\overline{H})$. -/
theorem TwoSwitch.compl_apply {τ : TwoSwitch V} {H : SimpleGraph V} (hτ : τ.IsValid H) :
    (τ.apply H)ᶜ = τ.inv.apply Hᶜ := by
  have hinv := τ.isValid_inv_compl hτ
  rcases (τ.isValid_iff H).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, _, _, _, _⟩
  ext u v
  rw [compl_adj, τ.adj_apply_of_isValid hτ, τ.inv.adj_apply_of_isValid hinv]
  simp only [TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c, TwoSwitch.inv_d, compl_adj]
  have ne_of_sym2 : ∀ {p q : V}, p ≠ q → s(u, v) = s(p, q) → u ≠ v := by
    intro p q hpq h h_eq
    subst h_eq
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hpq rfl
  have h_ab_ac : s(τ.a, τ.b) ≠ s(τ.a, τ.c) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hbc h2; exact hac h1]
  have h_ab_bd : s(τ.a, τ.b) ≠ s(τ.b, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hab h1; exact had h1]
  have h_cd_ac : s(τ.c, τ.d) ≠ s(τ.a, τ.c) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac h1.symm; exact had h2.symm]
  have h_cd_bd : s(τ.c, τ.d) ≠ s(τ.b, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hbc.symm h1; exact hcd h1]
  by_cases huv : u = v
  · subst huv
    refine ⟨fun h ↦ absurd rfl h.1, ?_⟩
    rintro (⟨⟨h, _⟩, _, _⟩ | h | h)
    · exact absurd rfl h
    · exact absurd rfl (ne_of_sym2 hab h)
    · exact absurd rfl (ne_of_sym2 hcd h)
  by_cases h_ab : s(u, v) = s(τ.a, τ.b)
  · simp [huv, h_ab, h_ab_ac, h_ab_bd]
  by_cases h_cd : s(u, v) = s(τ.c, τ.d)
  · simp [huv, h_cd, h_cd_ac, h_cd_bd]
  by_cases h_ac : s(u, v) = s(τ.a, τ.c)
  · simp [h_ac, h_ab_ac.symm, h_cd_ac.symm]
  by_cases h_bd : s(u, v) = s(τ.b, τ.d)
  · simp [h_bd, h_ab_bd.symm, h_cd_bd.symm]
  simp [huv, h_ab, h_cd, h_ac, h_bd]

/-- The clique number $\omega(G)$ is 2-switch-stable. -/
theorem clique_stable [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (G.cliqueNum : ℤ)) := by
  rw [isStable_iff_forall_twoSwitch]
  intro H τ hτ
  rw [← H.indepNum_compl, ← (τ.apply H).indepNum_compl, τ.compl_apply hτ]
  exact (isStable_iff_forall_twoSwitch _).mp indep_stable Hᶜ τ.inv (τ.isValid_inv_compl hτ)

/-- The independence number has the interval property for every degree sequence `d`. -/
theorem indep_hasIntervalProperty [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.indepNum : ℤ)) :=
  stable_implies_int_prop indep_stable d

/-- The vertex-covering number has the interval property for every degree sequence `d`. -/
theorem vertex_cover_hasIntervalProperty [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.vertexCoverNum.toNat : ℤ)) :=
  stable_implies_int_prop vertex_cover_stable d

/-- The clique number has the interval property for every degree sequence `d`. -/
theorem clique_hasIntervalProperty [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.cliqueNum : ℤ)) :=
  stable_implies_int_prop clique_stable d

end IndependenceVertexCoverClique

/-! ### 4. Domination Number -/

section DominationStability

variable {V : Type*}

private lemma isDominatingSet_apply_of_mem_ab {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) {D D' : Set V} (hD : G.IsDominatingSet D) (hsub : D ⊆ D')
    (ha : τ.a ∈ D') (hb : τ.b ∈ D') :
    (τ.apply G).IsDominatingSet D' := by
  rw [isDominatingSet_iff] at hD ⊢
  intro u hu
  have hua : u ≠ τ.a := fun h ↦ hu (h ▸ ha)
  have hub : u ≠ τ.b := fun h ↦ hu (h ▸ hb)
  by_cases huc : u = τ.c
  · subst huc
    refine ⟨τ.a, ha, ?_⟩
    rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inl Sym2.eq_swap)
  by_cases hud : u = τ.d
  · subst hud
    refine ⟨τ.b, hb, ?_⟩
    rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr Sym2.eq_swap)
  obtain ⟨v, hvD, hadj⟩ := hD u (fun h ↦ hu (hsub h))
  refine ⟨v, hsub hvD, ?_⟩
  rw [τ.adj_apply_of_isValid hτ]
  refine Or.inl ⟨hadj, ?_, ?_⟩
  · rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hua rfl; exact hub rfl]
  · rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact huc rfl; exact hud rfl]

private lemma isDominatingSet_apply_of_mem_cd {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) {D D' : Set V} (hD : G.IsDominatingSet D) (hsub : D ⊆ D')
    (hc : τ.c ∈ D') (hd : τ.d ∈ D') :
    (τ.apply G).IsDominatingSet D' := by
  rw [isDominatingSet_iff] at hD ⊢
  intro u hu
  have huc : u ≠ τ.c := fun h ↦ hu (h ▸ hc)
  have hud : u ≠ τ.d := fun h ↦ hu (h ▸ hd)
  by_cases hua : u = τ.a
  · subst hua
    refine ⟨τ.c, hc, ?_⟩
    rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inl rfl)
  by_cases hub : u = τ.b
  · subst hub
    refine ⟨τ.d, hd, ?_⟩
    rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr rfl)
  obtain ⟨v, hvD, hadj⟩ := hD u (fun h ↦ hu (hsub h))
  refine ⟨v, hsub hvD, ?_⟩
  rw [τ.adj_apply_of_isValid hτ]
  refine Or.inl ⟨hadj, ?_, ?_⟩
  · rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hua rfl; exact hub rfl]
  · rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact huc rfl; exact hud rfl]

/-- The domination number $\gamma(G)$ is 2-switch-stable. -/
theorem domin_stable [Fintype V] :
    IsStable (fun G : SimpleGraph V ↦ (G.dominationNumber : ℤ)) := by
  classical
  refine isStable_of_le_add_one fun G τ hτ ↦ ?_
  obtain ⟨D, hD, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  by_cases hdom' : (τ.apply G).IsDominatingSet (D : Set V)
  · have hle := dominationNumber_le_of_isDominatingSet hdom'
    omega
  · rw [isDominatingSet_iff] at hdom'
    push Not at hdom'
    rcases hdom' with ⟨x, hxD, hx_none⟩
    obtain ⟨v, hvD, hx_adj⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD x hxD
    have hnot_adj : ¬ (τ.apply G).Adj x v := hx_none v hvD
    have hrem : s(x, v) = s(τ.a, τ.b) ∨ s(x, v) = s(τ.c, τ.d) := by
      by_contra hne
      push Not at hne
      apply hnot_adj
      rw [τ.adj_apply_of_isValid hτ]
      exact Or.inl ⟨hx_adj, hne.1, hne.2⟩
    rcases hrem with hab | hcd
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hdom_ins : (τ.apply G).IsDominatingSet ((insert τ.a D : Finset V) : Set V) := by
          rw [Finset.coe_insert]
          exact isDominatingSet_apply_of_mem_ab hτ hD (Set.subset_insert _ _)
            (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hvD)
        have hle := dominationNumber_le_of_isDominatingSet hdom_ins
        have hc_ins := Finset.card_insert_le τ.a D; omega
      · have hdom_ins : (τ.apply G).IsDominatingSet ((insert τ.b D : Finset V) : Set V) := by
          rw [Finset.coe_insert]
          exact isDominatingSet_apply_of_mem_ab hτ hD (Set.subset_insert _ _)
            (Set.mem_insert_of_mem _ hvD) (Set.mem_insert _ _)
        have hle := dominationNumber_le_of_isDominatingSet hdom_ins
        have hc_ins := Finset.card_insert_le τ.b D; omega
    · rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hdom_ins : (τ.apply G).IsDominatingSet ((insert τ.c D : Finset V) : Set V) := by
          rw [Finset.coe_insert]
          exact isDominatingSet_apply_of_mem_cd hτ hD (Set.subset_insert _ _)
            (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hvD)
        have hle := dominationNumber_le_of_isDominatingSet hdom_ins
        have hc_ins := Finset.card_insert_le τ.c D; omega
      · have hdom_ins : (τ.apply G).IsDominatingSet ((insert τ.d D : Finset V) : Set V) := by
          rw [Finset.coe_insert]
          exact isDominatingSet_apply_of_mem_cd hτ hD (Set.subset_insert _ _)
            (Set.mem_insert_of_mem _ hvD) (Set.mem_insert _ _)
        have hle := dominationNumber_le_of_isDominatingSet hdom_ins
        have hc_ins := Finset.card_insert_le τ.d D; omega

/-- The domination number has the interval property for every degree sequence `d`. -/
theorem domin_hasIntervalProperty [Fintype V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.dominationNumber : ℤ)) :=
  stable_implies_int_prop domin_stable d

end DominationStability

/-! ### 5. Number of Connected Components -/

section ComponentCountStability

variable {V : Type*}

private lemma natCard_le_of_surjective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Surjective f) :
    Nat.card β ≤ Nat.card α := by
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨_⟩ := nonempty_fintype β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective f hf

private lemma componentCount_anti [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    componentCount G₂ ≤ componentCount G₁ := by
  rw [componentCount_def, componentCount_def]
  let f : G₁.ConnectedComponent → G₂.ConnectedComponent :=
    fun c ↦ Quot.liftOn c G₂.connectedComponentMk fun _ _ h ↦
      ConnectedComponent.sound (h.mono hle)
  have hsurj : Function.Surjective f := fun c₂ ↦ by
    obtain ⟨v, rfl⟩ := c₂.exists_rep
    exact ⟨G₁.connectedComponentMk v, rfl⟩
  exact natCard_le_of_surjective f hsurj

private lemma componentCount_sup_edge_add_one_le [Finite V] {H : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hnr : ¬ H.Reachable u v) :
    componentCount (H ⊔ SimpleGraph.edge u v) + 1 ≤ componentCount H := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let _ : Fintype (H ⊔ SimpleGraph.edge u v).ConnectedComponent :=
    Fintype.ofFinite (H ⊔ SimpleGraph.edge u v).ConnectedComponent
  rw [componentCount_def, componentCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let c₁ := H.connectedComponentMk u
  let c₂ := H.connectedComponentMk v
  have hc_ne : c₁ ≠ c₂ := fun heq ↦ hnr (ConnectedComponent.exact heq)
  let f : H.ConnectedComponent → (H ⊔ SimpleGraph.edge u v).ConnectedComponent :=
    fun c ↦ Quot.liftOn c (H ⊔ SimpleGraph.edge u v).connectedComponentMk fun _ _ h ↦
      ConnectedComponent.sound (h.mono le_sup_left)
  have hadj_sup : (H ⊔ SimpleGraph.edge u v).Adj u v := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  have hf_eq : f c₁ = f c₂ := ConnectedComponent.sound hadj_sup.reachable
  let S_er : Finset H.ConnectedComponent := Finset.univ.erase c₁
  let g : S_er → (H ⊔ SimpleGraph.edge u v).ConnectedComponent := fun x ↦ f x.1
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨w, rfl⟩ := y.exists_rep
    let cw := H.connectedComponentMk w
    by_cases hcw : cw = c₁
    · refine ⟨⟨c₂, Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩⟩, ?_⟩
      change f c₂ = f cw
      rw [hcw, hf_eq]
    · exact ⟨⟨cw, Finset.mem_erase.mpr ⟨hcw, Finset.mem_univ _⟩⟩, rfl⟩
  have hcard_le := Fintype.card_le_of_surjective g hg_surj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at hcard_le
  have hpos : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c₁⟩
  omega

private lemma walk_deleteEdges_singleton_cases {H : SimpleGraph V} {u v x w : V}
    (p : H.Walk x w) :
    (H.deleteEdges {s(u, v)}).Reachable x w ∨
      (H.deleteEdges {s(u, v)}).Reachable u w ∨
      (H.deleteEdges {s(u, v)}).Reachable v w := by
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons y z _ hyz _ ih =>
    rcases ih with hzw | huw | hvw
    · by_cases heq : s(y, z) = s(u, v)
      · rcases Sym2.eq_iff.mp heq with ⟨_, hzv⟩ | ⟨_, hzu⟩
        · exact Or.inr (Or.inr (hzv ▸ hzw))
        · exact Or.inr (Or.inl (hzu ▸ hzw))
      · have hadj : (H.deleteEdges {s(u, v)}).Adj y z := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hyz, heq⟩
        exact Or.inl (hadj.reachable.trans hzw)
    · exact Or.inr (Or.inl huw)
    · exact Or.inr (Or.inr hvw)

private lemma componentCount_deleteEdges_singleton_le [Finite V] (H : SimpleGraph V) (u v : V) :
    componentCount (H.deleteEdges {s(u, v)}) ≤ componentCount H + 1 := by
  classical
  by_cases hadj_uv : H.Adj u v
  · rw [componentCount_def, componentCount_def]
    let H' := H.deleteEdges {s(u, v)}
    let c₀ := H.connectedComponentMk u
    let g : H.ConnectedComponent ⊕ Unit → H'.ConnectedComponent := fun s ↦
      match s with
      | Sum.inl c =>
        if c = c₀ then H'.connectedComponentMk u
        else H'.connectedComponentMk c.exists_rep.choose
      | Sum.inr () => H'.connectedComponentMk v
    have hsurj : Function.Surjective g := fun c' ↦ by
      obtain ⟨w, rfl⟩ := c'.exists_rep
      let c := H.connectedComponentMk w
      by_cases hc : c = c₀
      · obtain ⟨p⟩ : H.Reachable u w := ConnectedComponent.exact hc.symm
        rcases walk_deleteEdges_singleton_cases (u := u) (v := v) p with huw | huw | hvw
        · refine ⟨Sum.inl c, ?_⟩
          simp only [g, hc, ↓reduceIte]; exact ConnectedComponent.sound huw
        · refine ⟨Sum.inl c, ?_⟩
          simp only [g, hc, ↓reduceIte]; exact ConnectedComponent.sound huw
        · exact ⟨Sum.inr (), ConnectedComponent.sound hvw⟩
      · let r := c.exists_rep.choose
        have hr_eq : H.connectedComponentMk r = c := c.exists_rep.choose_spec
        obtain ⟨p⟩ : H.Reachable r w := ConnectedComponent.exact hr_eq
        rcases walk_deleteEdges_singleton_cases (u := u) (v := v) p with hrw | huw | hvw
        · refine ⟨Sum.inl c, ?_⟩
          simp only [g, hc, ↓reduceIte]; exact ConnectedComponent.sound hrw
        · exact absurd (ConnectedComponent.sound (huw.mono (H.deleteEdges_le _))).symm hc
        · have huv_r : H.Reachable u w := hadj_uv.reachable.trans (hvw.mono (H.deleteEdges_le _))
          exact absurd (ConnectedComponent.sound huv_r).symm hc
    have hle := natCard_le_of_surjective g hsurj
    have hu1 : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum, hu1] at hle
    exact hle
  · have heq : H.deleteEdges {s(u, v)} = H := by
      ext x y
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hsym ↦ hadj_uv ?_⟩⟩
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
    rw [heq]; omega

private lemma reachable_deleteEdges_of_walk {H : SimpleGraph V} {u v : V}
    (hr : (H.deleteEdges {s(u, v)}).Reachable u v) {x y : V} (p : H.Walk x y) :
    (H.deleteEdges {s(u, v)}).Reachable x y := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons w z _ hwz _ ih =>
    by_cases heq : s(w, z) = s(u, v)
    · rcases Sym2.eq_iff.mp heq with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩
      · rw [hwu]; exact hr.trans (hzv ▸ ih)
      · rw [hwv]; exact hr.symm.trans (hzu ▸ ih)
    · have hadj : (H.deleteEdges {s(u, v)}).Adj w z := by
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hwz, heq⟩
      exact hadj.reachable.trans ih

private lemma componentCount_deleteEdges_singleton_eq_of_reachable
    {H : SimpleGraph V} {u v : V} (hr : (H.deleteEdges {s(u, v)}).Reachable u v) :
    componentCount (H.deleteEdges {s(u, v)}) = componentCount H := by
  let H' := H.deleteEdges {s(u, v)}
  have hiff : ∀ x y : V, H'.Reachable x y ↔ H.Reachable x y :=
    fun x y ↦ ⟨fun h ↦ h.mono (H.deleteEdges_le _), fun ⟨p⟩ ↦ reachable_deleteEdges_of_walk hr p⟩
  let e : H'.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := fun c ↦ Quot.liftOn c H.connectedComponentMk fun _ _ h ↦
        ConnectedComponent.sound ((hiff _ _).mp h)
      invFun := fun c ↦ Quot.liftOn c H'.connectedComponentMk fun _ _ h ↦
        ConnectedComponent.sound ((hiff _ _).mpr h)
      left_inv := fun c ↦ c.ind fun _ ↦ rfl
      right_inv := fun c ↦ c.ind fun _ ↦ rfl }
  rw [componentCount_def, componentCount_def]
  exact Nat.card_congr e

/-- The number of connected components $\kappa(G)$ is 2-switch-stable. -/
theorem kappa_stable [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (componentCount G : ℤ)) := by
  refine isStable_of_le_add_one fun G τ hτ ↦ ?_
  rcases (τ.isValid_iff G).mp hτ with ⟨_, hac, had, _, hbd, _, eab, _, _, _⟩
  let G₁ := G.deleteEdges {s(τ.c, τ.d)}
  let G' := G₁.deleteEdges {s(τ.a, τ.b)}
  have hG'_eq : G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} = G' := by
    ext u v
    simp only [G', G₁, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  have happ : τ.apply G = G' ⊔ SimpleGraph.edge τ.a τ.c ⊔ SimpleGraph.edge τ.b τ.d := by
    rw [τ.apply_of_isValid hτ, hG'_eq]
  have hk₁ : componentCount G₁ ≤ componentCount G + 1 :=
    componentCount_deleteEdges_singleton_le G τ.c τ.d
  have hk' : componentCount G' ≤ componentCount G₁ + 1 :=
    componentCount_deleteEdges_singleton_le G₁ τ.a τ.b
  by_cases h_ac : G'.Reachable τ.a τ.c
  · by_cases h_bd : G'.Reachable τ.b τ.d
    · have hab_ne_cd : s(τ.a, τ.b) ≠ s(τ.c, τ.d) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hac h1; exact had h1]
      have hadj_ab_G₁ : G₁.Adj τ.a τ.b := by
        rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨eab, hab_ne_cd⟩
      have hr_cd : G₁.Reachable τ.c τ.d :=
        (h_ac.symm.mono (G₁.deleteEdges_le _)).trans
          (hadj_ab_G₁.reachable.trans (h_bd.mono (G₁.deleteEdges_le _)))
      have hk₁_eq : componentCount G₁ = componentCount G :=
        componentCount_deleteEdges_singleton_eq_of_reachable hr_cd
      have hle_app : componentCount (τ.apply G) ≤ componentCount G' := by
        rw [happ]; exact componentCount_anti (le_sup_left.trans le_sup_left)
      omega
    · have hdec := componentCount_sup_edge_add_one_le hbd h_bd
      have hle_app : componentCount (τ.apply G) ≤
          componentCount (G' ⊔ SimpleGraph.edge τ.b τ.d) := by
        rw [happ]; exact componentCount_anti (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      omega
  · have hdec := componentCount_sup_edge_add_one_le hac h_ac
    have hle_app : componentCount (τ.apply G) ≤
        componentCount (G' ⊔ SimpleGraph.edge τ.a τ.c) := by
      rw [happ]; exact componentCount_anti le_sup_left
    omega

/-- The number of connected components has the interval property for every degree sequence `d`. -/
theorem kappa_hasIntervalProperty [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (componentCount G : ℤ)) :=
  stable_implies_int_prop kappa_stable d

end ComponentCountStability

/-! ### 6. Chromatic Number -/

section ChromaticStability

variable {V : Type*}

/-- The chromatic number $\chi(G)$ is 2-switch-stable. -/
theorem chrom_stable [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (G.chromaticNumber.toNat : ℤ)) := by
  classical
  refine isStable_of_le_add_one fun G τ hτ ↦ ?_
  rcases (τ.isValid_iff G).mp hτ with ⟨_, hac, had, hbc, _, hcd, _, _, _, _⟩
  let k := G.chromaticNumber.toNat
  have hcol : G.Colorable k := G.colorable_chromaticNumber_of_fintype
  obtain ⟨f, hf⟩ := (G.colorable_iff_exists_bdd_nat_coloring k).mp hcol
  let φ : V → ℕ := fun v ↦ if v = τ.c ∨ v = τ.d then k else f v
  have hφ_valid : ∀ {u v : V}, (τ.apply G).Adj u v → φ u ≠ φ v := by
    intro u v hadj
    have huv : u ≠ v := (τ.apply G).ne_of_adj hadj
    by_cases hu : u = τ.c ∨ u = τ.d
    · by_cases hv : v = τ.c ∨ v = τ.d
      · exfalso
        have hsym : s(u, v) = s(τ.c, τ.d) := by
          rw [Sym2.eq_iff]
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl huv
        rw [τ.adj_apply_of_isValid hτ] at hadj
        rcases hadj with ⟨_, _, hne_cd⟩ | heq_ac | heq_bd
        · exact hne_cd hsym
        · rw [hsym, Sym2.eq_iff] at heq_ac
          rcases heq_ac with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hac h1.symm; exact had h2.symm]
        · rw [hsym, Sym2.eq_iff] at heq_bd
          rcases heq_bd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hbc h1.symm; exact hcd h1]
      · have hfv := hf v
        simp only [φ, hu, hv, ↓reduceIte]
        omega
    · by_cases hv : v = τ.c ∨ v = τ.d
      · have hfu := hf u
        simp only [φ, hu, hv, ↓reduceIte]
        omega
      · simp only [φ, hu, hv, ↓reduceIte]
        rw [τ.adj_apply_of_isValid hτ] at hadj
        rcases hadj with ⟨hG, _, _⟩ | heq_ac | heq_bd
        · exact f.valid hG
        · exfalso
          rcases Sym2.eq_iff.mp heq_ac with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hv (Or.inl rfl)
          · exact hu (Or.inl rfl)
        · exfalso
          rcases Sym2.eq_iff.mp heq_bd with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hv (Or.inr rfl)
          · exact hu (Or.inr rfl)
  have hcol' : (τ.apply G).Colorable (k + 1) := by
    rw [colorable_iff_exists_bdd_nat_coloring]
    refine ⟨Coloring.mk φ fun {u v} h ↦ hφ_valid h, fun v ↦ ?_⟩
    change φ v < k + 1
    by_cases hv : v = τ.c ∨ v = τ.d
    · simp only [φ, hv, ↓reduceIte]; omega
    · have hfv := hf v
      simp only [φ, hv, ↓reduceIte]; omega
  have hle_enat : (τ.apply G).chromaticNumber ≤ ↑(k + 1) := hcol'.chromaticNumber_le
  have hle_nat : (τ.apply G).chromaticNumber.toNat ≤ k + 1 := by
    have h := ENat.toNat_le_toNat hle_enat (ENat.natCast_ne_top (k + 1))
    rwa [ENat.toNat_natCast] at h
  omega

/-- The chromatic number has the interval property for every degree sequence `d`. -/
theorem chrom_hasIntervalProperty [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.chromaticNumber.toNat : ℤ)) :=
  stable_implies_int_prop chrom_stable d

end ChromaticStability

end Papers.arxiv_2603_07439
