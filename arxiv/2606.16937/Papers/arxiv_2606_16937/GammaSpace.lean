module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayelet Amsalem, Adi Jarden, Michał
   Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy, "Combinatorial covering
   properties in an uncountable setting: canonical examples", arXiv:2606.16937 (v1),
   https://arxiv.org/abs/2606.16937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Characterizations
public import Papers.arxiv_2606_16937.GalvinMiller

/-!
# Nontrivial Spaces with the $\gamma_\kappa$-Property

Formalization (under standard Lean axioms) of Section 6 of `arXiv:2606.16937v1`, constructing
nontrivial $\gamma_\kappa$-subspaces of `Topology.KappaPowerset κ` from unbounded $\kappa$-towers
indexed by `(Cardinal.kappaPseudoIntersectionNumber κ).ord` together with all combinatorial
characterizations, club-tower lemmas, and counterexamples from the section:

1. **Cardinal inequalities, characterizations, and clubs**: the generalized inequality chain
   $\kappa^+ \le \mathfrak{p}_\kappa \le \mathfrak{t}_\kappa \le \mathfrak{b}_\kappa \le
   \mathfrak{d}_\kappa \le 2^\kappa$ (`kappa_cardinal_invariants_chain`), the Korch–Weiss
   selection characterization (`isGammaKappaSpace_iff_singleSelection_omega_gamma`), the
   continuous centered image characterization
   (`isGammaKappaSpace_iff_continuous_centered_pseudoIntersection`), the uniformity equality
   $\mathrm{non}(\gamma_\kappa) = \mathfrak{p}_\kappa$ (`nonKappaProp_gammaKappa_eq_p`), `< κ`
   intersection of clubs (`isClub_sInter_of_lt`), the countable limit-interval counterexample
   `limitIntervalUnion` showing why $\kappa$-centeredness in $\kappa$-towers and closedness in
   club intersections cannot be omitted, and club closure of $\kappa$-pseudointersections
   (`isKappaPseudoIntersection_dirSupClosure_of_isClub`).
2. **Bounding club towers and unbounded $\kappa$-towers**: recursive construction of
   $\subseteq_\kappa^*$-decreasing club sequences dominating prescribed sets on `succOrdSet κ`
   (`exists_club_tower_le_on_succ`), nonexistence of $\kappa$-pseudointersections for families
   unbounded on a large coordinate set (`not_hasKappaPseudoIntersection_of_unbounded_restrict`),
   and characterizations of the existence of unbounded $\kappa$-towers of size $\mathfrak{t}_\kappa$
   (`exists_unbounded_kappaTower_card_eq_t_iff`) and $\mathfrak{p}_\kappa$
   (`exists_unbounded_kappaTower_card_eq_p_iff`).
3. **Interval characterization of boundedness and the $\gamma_\kappa$-tower lemma**: equivalence
   between `IsBoundedLargeSubsets κ Y` and eventual interval hits
   (`isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty`), the $\gamma_\kappa$-tower
   selection lemma (`exists_gammaKappa_subfamily_of_unbounded`), and the main theorem that
   `(KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ` is a $\gamma_\kappa$-space for
   every unbounded $\kappa$-tower sequence `x` of order type
   `(Cardinal.kappaPseudoIntersectionNumber κ).ord`
   (`isGammaKappaSpace_tower_union_smallSubsetsSpace`).

## Main declarations

- `Papers.arxiv_2606_16937.kappa_cardinal_invariants_chain`,
  `Papers.arxiv_2606_16937.isGammaKappaSpace_iff_singleSelection_omega_gamma`,
  `Papers.arxiv_2606_16937.isGammaKappaSpace_iff_continuous_centered_pseudoIntersection`,
  `Papers.arxiv_2606_16937.nonKappaProp_gammaKappa_eq_p`,
  `Papers.arxiv_2606_16937.isClub_sInter_of_lt`,
  `Papers.arxiv_2606_16937.isKappaPseudoIntersection_dirSupClosure_of_isClub`
- `Papers.arxiv_2606_16937.limitIntervalUnion`,
  `Papers.arxiv_2606_16937.limitIntervalUnion_def`,
  `Papers.arxiv_2606_16937.mem_limitIntervalUnion_iff`,
  `Papers.arxiv_2606_16937.limitIntervalUnion_mem_largeSubsets`,
  `Papers.arxiv_2606_16937.limitIntervalUnion_antitone`,
  `Papers.arxiv_2606_16937.iInter_limitIntervalUnion_eq_empty`,
  `Papers.arxiv_2606_16937.not_hasKappaPseudoIntersection_range_limitIntervalUnion`,
  `Papers.arxiv_2606_16937.not_isClub_limitIntervalUnion`
- `Papers.arxiv_2606_16937.exists_club_tower_le_on_succ`,
  `Papers.arxiv_2606_16937.exists_bound_of_isBoundedLargeSubsets_subsetModSmall`,
  `Papers.arxiv_2606_16937.isBoundedLargeSubsets_of_hasKappaPseudoIntersection`,
  `Papers.arxiv_2606_16937.not_hasKappaPseudoIntersection_of_unbounded_restrict`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTowerSeq_of_t_eq_b`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_t_iff`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTowerSeq_of_p_eq_b`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_p_iff`
- `Papers.arxiv_2606_16937.isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty`,
  `Papers.arxiv_2606_16937.exists_card_disjoint_Ico_eq_of_not_isBoundedLargeSubsets`,
  `Papers.arxiv_2606_16937.exists_gammaKappa_subfamily_of_unbounded`,
  `Papers.arxiv_2606_16937.isGammaKappaSpace_tower_union_smallSubsetsSpace`,
  `Papers.arxiv_2606_16937.exists_gammaKappaSpace_tower_of_p_eq_b`

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`), Section 6:
  - Lemma 6.1:
    `Papers.arxiv_2606_16937.kappa_cardinal_invariants_chain`.
  - Theorem 6.2 (Korch–Weiss):
    `Papers.arxiv_2606_16937.isGammaKappaSpace_iff_singleSelection_omega_gamma`.
  - Theorem 6.3:
    `Papers.arxiv_2606_16937.isGammaKappaSpace_tower_union_smallSubsetsSpace`,
    `Papers.arxiv_2606_16937.exists_gammaKappaSpace_tower_of_p_eq_b`.
  - Proposition 6.4:
    `Papers.arxiv_2606_16937.isGammaKappaSpace_iff_continuous_centered_pseudoIntersection`.
  - Corollary 6.5: `Papers.arxiv_2606_16937.nonKappaProp_gammaKappa_eq_p`.
  - Theorem 6.6: `Papers.arxiv_2606_16937.isClub_sInter_of_lt`.
  - Remark 6.7: `Papers.arxiv_2606_16937.limitIntervalUnion` and companion theorems.
  - Lemma 6.8:
    `Papers.arxiv_2606_16937.isKappaPseudoIntersection_dirSupClosure_of_isClub`.
  - Lemma 6.9:
    `Papers.arxiv_2606_16937.exists_club_tower_le_on_succ`.
  - Lemma 6.10:
    `Papers.arxiv_2606_16937.not_hasKappaPseudoIntersection_of_unbounded_restrict`.
  - Lemma 6.11:
    `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_t_iff`.
  - Lemma 6.12:
    `Papers.arxiv_2606_16937.isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty`.
  - Lemma 6.13:
    `Papers.arxiv_2606_16937.exists_gammaKappa_subfamily_of_unbounded`.
  - Lemma 6.14:
    `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_p_iff`.

## Formalization Notes

- In `arXiv:2606.16937v1`, Section 6 defines a $\kappa$-tower as $X = \{x_\alpha : \alpha <
  \lambda\} \subseteq [\kappa]^\kappa$ for an arbitrary ordinal $\lambda$ (L1014–1016), while the
  proof of Theorem 6.3 (L1279) indexes $X$ by the initial ordinal
  $\mathrm{ord}(\mathfrak{p}_\kappa) = \mathrm{ord}(\mathfrak{b}_\kappa)$ so that every proper
  initial segment has cardinality $< \mathfrak{p}_\kappa$. Accordingly,
  `isGammaKappaSpace_tower_union_smallSubsetsSpace` states Theorem 6.3 for unbounded
  $\kappa$-tower sequences indexed by `(Cardinal.kappaPseudoIntersectionNumber κ).ord` (which
  exist whenever $\mathfrak{p}_\kappa = \mathfrak{b}_\kappa$ by
  `exists_unbounded_kappaTowerSeq_of_p_eq_b`). A counterexample at ordinal index
  $\mathrm{ord}(\mathfrak{b}_\kappa) + \mathrm{ord}(\mathfrak{b}_\kappa)$ showing that
  $W \cup \mathsf{Q}_\kappa$ need not be a $\gamma_\kappa$-space under a cardinality-only
  condition `#W = kappaPseudoIntersectionNumber κ` is formalized in
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace`
  (`GammaSelection.lean`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set Topology
open scoped Cardinal Ordinal Topology

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Cardinal Inequalities, Characterizations, Club Preliminaries, and Limit Intervals -/

section PreliminariesAndLimitIntervals

/-- For an uncountable regular cardinal `κ`,
`κ⁺ ≤ 𝔭_κ ≤ 𝔱_κ ≤ 𝔟_κ ≤ 𝔡_κ ≤ 2^κ`. -/
theorem kappa_cardinal_invariants_chain (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    Order.succ κ ≤ Cardinal.kappaPseudoIntersectionNumber κ ∧
      Cardinal.kappaPseudoIntersectionNumber κ ≤ Cardinal.kappaTowerNumber κ ∧
      Cardinal.kappaTowerNumber κ ≤ Cardinal.kappaBoundingNumber κ ∧
      Cardinal.kappaBoundingNumber κ ≤ Cardinal.kappaDominatingNumber κ ∧
      Cardinal.kappaDominatingNumber κ ≤ (2 : Cardinal.{u}) ^ κ :=
  ⟨Cardinal.succ_le_kappaPseudoIntersectionNumber hκ hκ0,
    Cardinal.kappaPseudoIntersectionNumber_le_kappaTowerNumber hκ hκ0,
    Cardinal.kappaTowerNumber_le_kappaBoundingNumber hκ hκ0,
    Cardinal.kappaBoundingNumber_le_kappaDominatingNumber hκ,
    Cardinal.kappaDominatingNumber_le_two_power hκ⟩

/-- Korch–Weiss theorem: for strongly inaccessible `κ` and `X : Set (KappaPowerset κ)` with
`κ ≤ #X`, `X` is a $\gamma_\kappa$-space iff `X` satisfies
$\mathsf{S}_1^\kappa(\Omega_\kappa, \Gamma_\kappa)$. -/
theorem isGammaKappaSpace_iff_singleSelection_omega_gamma (hκ : κ.IsInaccessible)
    {X : Set (KappaPowerset κ)} (hX : κ ≤ #X) :
    IsGammaKappaSpace κ X ↔
      HasKappaSingleSelection κ (omegaKappaCovers κ X) (gammaKappaCovers κ X) :=
  Topology.isGammaKappaSpace_iff_hasKappaSingleSelection_omega_gamma hκ hX

/-- Combinatorial characterization of $\gamma_\kappa$-spaces: for strongly inaccessible `κ` and
`X : Set (KappaPowerset κ)`, `X` is a $\gamma_\kappa$-space iff every continuous $\kappa$-centered
image of `X` into `{y : KappaPowerset κ | #y.toSet = κ}` has a $\kappa$-pseudointersection. -/
theorem isGammaKappaSpace_iff_continuous_centered_pseudoIntersection (hκ : κ.IsInaccessible)
    (X : Set (KappaPowerset κ)) :
    IsGammaKappaSpace κ X ↔
      ∀ f : X → {y : KappaPowerset κ | #y.toSet = κ},
        Continuous f →
        Cardinal.IsKappaCentered κ ((fun y ↦ y.1.toSet) '' Set.range f) →
        Cardinal.HasKappaPseudoIntersection κ ((fun y ↦ y.1.toSet) '' Set.range f) :=
  Topology.isGammaKappaSpace_iff_forall_continuous_centered hκ X

/-- For strongly inaccessible `κ`, `nonKappaProp κ (fun S ↦ IsGammaKappaSpace κ S)` equals
`Cardinal.kappaPseudoIntersectionNumber κ`. -/
theorem nonKappaProp_gammaKappa_eq_p (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsGammaKappaSpace κ S) =
      Cardinal.kappaPseudoIntersectionNumber κ :=
  Topology.nonKappaProp_isGammaKappaSpace_eq_kappaPseudoIntersectionNumber hκ

/-- For uncountable regular `κ`, the intersection of fewer than `κ` club subsets of
`κ.ord.ToType` is a club subset. -/
theorem isClub_sInter_of_lt (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {S : Set (Set κ.ord.ToType)} (hS : #S < κ) (hclub : ∀ c ∈ S, IsClub c) :
    IsClub (⋂₀ S) :=
  Cardinal.isClub_sInter_of_isRegular hκ hκ0 hS hclub

/-- For regular `κ`, if `A` is a family of club subsets of `κ.ord.ToType` and `x` is a
$\kappa$-pseudointersection of `A`, then `Order.dirSupClosure x` is a club and a
$\kappa$-pseudointersection of `A`. -/
theorem isKappaPseudoIntersection_dirSupClosure_of_isClub (hκ : κ.IsRegular)
    {A : Set (Set κ.ord.ToType)} (hA : ∀ a ∈ A, IsClub a)
    {x : Set κ.ord.ToType} (hx : Cardinal.IsKappaPseudoIntersection κ x A) :
    IsClub (Order.dirSupClosure x) ∧
      Cardinal.IsKappaPseudoIntersection κ (Order.dirSupClosure x) A :=
  Cardinal.isKappaPseudoIntersection_dirSupClosure hκ hA hx

/-- The union of open ordinal intervals `(λ + n, λ + ω)` over all limit elements
`λ : κ.ord.ToType`, serving as the counterexample family when $\kappa$-centeredness or closedness
is omitted. -/
def limitIntervalUnion (κ : Cardinal.{u}) (n : ℕ) : Set κ.ord.ToType :=
  {α : κ.ord.ToType | ∃ l : κ.ord.ToType, Order.IsSuccLimit l ∧
    (Ordinal.ToType.mk.symm l).1 + (n : Ordinal.{u}) < (Ordinal.ToType.mk.symm α).1 ∧
    (Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm l).1 + Ordinal.omega0}

/-- Unfolding equation for `limitIntervalUnion`. -/
theorem limitIntervalUnion_def (κ : Cardinal.{u}) (n : ℕ) :
    limitIntervalUnion κ n =
      {α : κ.ord.ToType | ∃ l : κ.ord.ToType, Order.IsSuccLimit l ∧
        (Ordinal.ToType.mk.symm l).1 + (n : Ordinal.{u}) < (Ordinal.ToType.mk.symm α).1 ∧
        (Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm l).1 + Ordinal.omega0} := by
  rfl

/-- Membership characterization for `limitIntervalUnion`. -/
@[simp, grind =]
theorem mem_limitIntervalUnion_iff {n : ℕ} {α : κ.ord.ToType} :
    α ∈ limitIntervalUnion κ n ↔ ∃ l : κ.ord.ToType, Order.IsSuccLimit l ∧
      (Ordinal.ToType.mk.symm l).1 + (n : Ordinal.{u}) < (Ordinal.ToType.mk.symm α).1 ∧
      (Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm l).1 + Ordinal.omega0 := by
  rfl

private lemma exists_nat_lt_of_lt_add_omega0 {o₁ o₂ : Ordinal.{u}}
    (hlt : o₂ < o₁ + Ordinal.omega0) : ∃ k : ℕ, o₂ < o₁ + (k : Ordinal.{u}) := by
  by_contra! hall
  have hle : o₁ + Ordinal.omega0 ≤ o₂ :=
    (Order.isNormal_iff.mp (Ordinal.isNormal_add_right o₁)).2 Ordinal.omega0
      Ordinal.isSuccLimit_omega0 o₂ fun b hb ↦ by
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb
        exact hall k
  exact hlt.not_ge hle

private lemma add_omega0_le_of_lt_isSuccLimit {l₁ l₂ : κ.ord.ToType} (hlt : l₁ < l₂)
    (hl₂ : Order.IsSuccLimit l₂) :
    (Ordinal.ToType.mk.symm l₁).1 + Ordinal.omega0 ≤ (Ordinal.ToType.mk.symm l₂).1 := by
  set o₁ := (Ordinal.ToType.mk.symm l₁).1
  set o₂ := (Ordinal.ToType.mk.symm l₂).1
  have ho₁₂ : o₁ < o₂ := Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono hlt)
  have hsucc_lt : ∀ b : Ordinal.{u}, b < o₂ → Order.succ b < o₂ := fun b hb ↦ by
    let b' : κ.ord.ToType := Ordinal.ToType.mk ⟨b, hb.trans (Ordinal.ToType.mk.symm l₂).2⟩
    have hb'_symm : (Ordinal.ToType.mk.symm b').1 = b := by simp [b']
    have hb'lt : b' < l₂ := by
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe]
      simpa [hb'_symm] using hb
    have hlt_succ : b' < Order.succ b' :=
      Order.lt_succ_of_not_isMax (not_isMax_iff.mpr ⟨l₂, hb'lt⟩)
    have hsucc_b' : Order.succ b' < l₂ := hl₂.succ_lt hb'lt
    have ho_lt : b < (Ordinal.ToType.mk.symm (Order.succ b')).1 := by
      rw [← hb'_symm]
      exact Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono hlt_succ)
    exact (Order.succ_le_of_lt ho_lt).trans_lt
      (Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono hsucc_b'))
  have hnat : ∀ k : ℕ, o₁ + (k : Ordinal.{u}) < o₂ := fun k ↦ by
    induction k with
    | zero => simpa using ho₁₂
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
      exact hsucc_lt _ ih
  refine (Order.isNormal_iff.mp (Ordinal.isNormal_add_right o₁)).2 Ordinal.omega0
    Ordinal.isSuccLimit_omega0 o₂ fun b hb ↦ ?_
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb
  exact (hnat k).le

private lemma exists_isSuccLimit_ge_ord_toType (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    (a : κ.ord.ToType) : ∃ l : κ.ord.ToType, Order.IsSuccLimit l ∧ a ≤ l := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  let g : ℕ → κ.ord.ToType := fun k ↦ Order.succ^[k] a
  have hgmono : StrictMono g := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [g]; rw [Function.iterate_succ_apply']
    exact Order.lt_succ_of_not_isMax (not_isMax _)
  have hrg : #(Set.range g) ≤ ℵ₀ := by
    let g' : ULift.{u} ℕ → κ.ord.ToType := fun k ↦ g k.down
    have heq : Set.range g = Set.range g' := by ext x; simp [g']
    rw [heq]
    exact Cardinal.mk_range_le.trans_eq (by simp)
  have hlub : IsLUB (Set.range g) (sSup (Set.range g)) := isLUB_csSup (Set.range_nonempty g)
    ((Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr (hrg.trans_lt hκ0))
  refine ⟨sSup (Set.range g), ⟨not_isMin_iff.mpr ⟨g 0, (hgmono Nat.zero_lt_one).trans_le
    (hlub.1 ⟨1, rfl⟩)⟩, fun b hb ↦ ?_⟩, hlub.1 ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨k, rfl⟩, hbk, _⟩ := hlub.exists_between hb.lt
  exact (Order.succ_le_of_lt hbk).trans_lt
    ((hgmono (Nat.lt_succ_self k)).trans_le (hlub.1 ⟨k + 1, rfl⟩)) |>.ne hb.succ_eq

/-- For uncountable regular `κ`, each `limitIntervalUnion κ n` is cofinal and belongs to
`Cardinal.largeSubsets κ`. -/
theorem limitIntervalUnion_mem_largeSubsets (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) (n : ℕ) :
    limitIntervalUnion κ n ∈ Cardinal.largeSubsets κ := by
  refine (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp fun a ↦ ?_
  obtain ⟨l, hl, hal⟩ := exists_isSuccLimit_ge_ord_toType hκ hκ0 a
  set ol := (Ordinal.ToType.mk.symm l).1
  have hol_lt : ol < κ.ord := (Ordinal.ToType.mk.symm l).2
  have hlt_ord : ol + ((n + 1 : ℕ) : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_nat]
    exact Cardinal.add_lt_of_lt hκ0.le (Cardinal.lt_ord.mp hol_lt)
      ((Cardinal.natCast_lt_aleph0 (n := n + 1)).trans hκ0)
  let α : κ.ord.ToType := Ordinal.ToType.mk ⟨ol + ((n + 1 : ℕ) : Ordinal.{u}), hlt_ord⟩
  have hα_symm : (Ordinal.ToType.mk.symm α).1 = ol + ((n + 1 : ℕ) : Ordinal.{u}) := by
    simp [α]
  refine ⟨α, ?_, hal.trans ?_⟩
  · rw [mem_limitIntervalUnion_iff]
    refine ⟨l, hl, ?_, ?_⟩
    · rw [hα_symm]
      exact (Ordinal.isNormal_add_right ol).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    · rw [hα_symm]
      exact (Ordinal.isNormal_add_right ol).strictMono (Ordinal.natCast_lt_omega0 (n + 1))
  · rw [← Ordinal.ToType.mk.symm.le_iff_le, ← Subtype.coe_le_coe, hα_symm]
    exact le_self_add

/-- `limitIntervalUnion κ` is antitone in `n : ℕ`. -/
theorem limitIntervalUnion_antitone : Antitone (limitIntervalUnion κ) :=
  fun _ _ hmn _ ⟨l, hl, hgt, hlt⟩ ↦
    ⟨l, hl, ((Ordinal.isNormal_add_right _).monotone (Nat.cast_le.mpr hmn)).trans_lt hgt, hlt⟩

/-- The intersection `⋂ n : ℕ, limitIntervalUnion κ n` is empty. -/
theorem iInter_limitIntervalUnion_eq_empty :
    (⋂ n : ℕ, limitIntervalUnion κ n) = ∅ := by
  ext α
  simp only [Set.mem_iInter, mem_limitIntervalUnion_iff, Set.mem_empty_iff_false, iff_false]
  intro hall
  obtain ⟨l₀, hl₀, hgt₀, hlt₀⟩ := hall 0
  obtain ⟨k, hk⟩ := exists_nat_lt_of_lt_add_omega0 hlt₀
  obtain ⟨l, hl, hgt, hlt⟩ := hall k
  have hll₀ : l = l₀ := by
    rcases lt_trichotomy l l₀ with h1 | rfl | h2
    · exact False.elim (hlt.not_ge
        ((add_omega0_le_of_lt_isSuccLimit h1 hl₀).trans (le_self_add.trans hgt₀.le)))
    · rfl
    · exact False.elim (hlt₀.not_ge
        ((add_omega0_le_of_lt_isSuccLimit h2 hl).trans (le_self_add.trans hgt.le)))
  subst hll₀
  exact hk.not_ge hgt.le

/-- For uncountable regular `κ`, `{limitIntervalUnion κ n | n : ℕ}` has no
$\kappa$-pseudointersection (and hence is not $\kappa$-centered). -/
theorem not_hasKappaPseudoIntersection_range_limitIntervalUnion (hκ : κ.IsRegular)
    (hκ0 : ℵ₀ < κ) :
    ¬ Cardinal.HasKappaPseudoIntersection κ (Set.range (limitIntervalUnion κ)) := by
  rintro ⟨b, hb_large, hb_pi⟩
  have hcov : b = ⋃ n : ℕ, (b \ limitIntervalUnion κ n) := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_sdiff]
    refine ⟨fun hα ↦ ?_, fun ⟨_, hα, _⟩ ↦ hα⟩
    have hnot : α ∉ ⋂ n : ℕ, limitIntervalUnion κ n := by
      rw [iInter_limitIntervalUnion_eq_empty]; exact Set.notMem_empty α
    rw [Set.mem_iInter] at hnot; push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    exact ⟨n, hα, hn⟩
  have hlt : #(⋃ n : ℕ, (b \ limitIntervalUnion κ n)) < κ := by
    let f : ULift.{u} ℕ → Set κ.ord.ToType := fun n ↦ b \ limitIntervalUnion κ n.down
    have heq : (⋃ n : ℕ, (b \ limitIntervalUnion κ n)) = ⋃ n : ULift.{u} ℕ, f n := by
      ext α; simp [f]
    rw [heq]
    refine (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ ?_).mpr fun n ↦
      Cardinal.subsetModSmall_iff.mp (hb_pi _ (Set.mem_range_self n.down))
    simpa only [Cardinal.mk_uLift, mk_denumerable, Cardinal.lift_uzero] using hκ0
  rw [← hcov] at hlt
  exact hlt.ne (Cardinal.mem_largeSubsets_iff.mp hb_large)

/-- For uncountable regular `κ` and every `n : ℕ`, `limitIntervalUnion κ n` is not closed under
directed suprema and hence is not a club subset of `κ.ord.ToType`. -/
theorem not_isClub_limitIntervalUnion (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) (n : ℕ) :
    ¬ IsClub (limitIntervalUnion κ n) := by
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  obtain ⟨l₀, hl₀, _⟩ := exists_isSuccLimit_ge_ord_toType hκ hκ0 ⊥
  set ol₀ := (Ordinal.ToType.mk.symm l₀).1
  have hol₀_lt : ol₀ < κ.ord := (Ordinal.ToType.mk.symm l₀).2
  have hlt_lim : ol₀ + Ordinal.omega0 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
    exact Cardinal.add_lt_of_lt hκ0.le (Cardinal.lt_ord.mp hol₀_lt) hκ0
  let α_lim : κ.ord.ToType := Ordinal.ToType.mk ⟨ol₀ + Ordinal.omega0, hlt_lim⟩
  have hα_lim_eq : (Ordinal.ToType.mk.symm α_lim).1 = ol₀ + Ordinal.omega0 := by simp [α_lim]
  let seq : ℕ → κ.ord.ToType := fun k ↦
    Ordinal.ToType.mk ⟨ol₀ + ((n + 1 + k : ℕ) : Ordinal.{u}),
      (Ordinal.isNormal_add_right ol₀).strictMono (Ordinal.natCast_lt_omega0 _) |>.trans hlt_lim⟩
  have hseq_eq : ∀ k : ℕ, (Ordinal.ToType.mk.symm (seq k)).1 =
      ol₀ + ((n + 1 + k : ℕ) : Ordinal.{u}) := fun k ↦ by simp [seq]
  have hseq_mem : ∀ k : ℕ, seq k ∈ limitIntervalUnion κ n := fun k ↦ by
    rw [mem_limitIntervalUnion_iff]
    refine ⟨l₀, hl₀, ?_, ?_⟩
    · rw [hseq_eq k]
      exact (Ordinal.isNormal_add_right ol₀).strictMono (Nat.cast_lt.mpr (by omega))
    · rw [hseq_eq k]
      exact (Ordinal.isNormal_add_right ol₀).strictMono (Ordinal.natCast_lt_omega0 _)
  have hlub : IsLUB (Set.range seq) α_lim := by
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      rw [← Ordinal.ToType.mk.symm.le_iff_le, ← Subtype.coe_le_coe, hseq_eq k, hα_lim_eq]
      exact ((Ordinal.isNormal_add_right ol₀).strictMono (Ordinal.natCast_lt_omega0 _)).le
    · rw [← Ordinal.ToType.mk.symm.le_iff_le, ← Subtype.coe_le_coe, hα_lim_eq]
      by_contra! hlt_u
      obtain ⟨k, hk⟩ := exists_nat_lt_of_lt_add_omega0 hlt_u
      have hseqk : (Ordinal.ToType.mk.symm (seq k)).1 ≤ (Ordinal.ToType.mk.symm u).1 :=
        Subtype.coe_le_coe.mpr (Ordinal.ToType.mk.symm.monotone (hu ⟨k, rfl⟩))
      rw [hseq_eq k] at hseqk
      have hlt_k : ol₀ + (k : Ordinal.{u}) < ol₀ + ((n + 1 + k : ℕ) : Ordinal.{u}) :=
        (Ordinal.isNormal_add_right ol₀).strictMono (Nat.cast_lt.mpr (by omega))
      exact hlt_k.not_ge (hseqk.trans hk.le)
  intro hclub
  have hmem : α_lim ∈ limitIntervalUnion κ n :=
    hclub.isLUB_mem (Set.range_subset_iff.mpr hseq_mem) (Set.range_nonempty seq) hlub
  obtain ⟨l, hl, hgt, hlt⟩ := mem_limitIntervalUnion_iff.mp hmem
  rw [hα_lim_eq] at hgt hlt
  rcases lt_trichotomy l l₀ with h1 | rfl | h2
  · have hle : (Ordinal.ToType.mk.symm l).1 + Ordinal.omega0 ≤ ol₀ :=
      add_omega0_le_of_lt_isSuccLimit h1 hl₀
    exact hlt.not_ge (hle.trans le_self_add)
  · exact hlt.false
  · have hle : ol₀ + Ordinal.omega0 ≤ (Ordinal.ToType.mk.symm l).1 :=
      add_omega0_le_of_lt_isSuccLimit h2 hl
    exact hgt.not_ge (hle.trans le_self_add)

end PreliminariesAndLimitIntervals

/-! ### 2. Club Towers, Unbounded Restrictions, and Existence of Unbounded $\kappa$-Towers -/

section ClubTowersAndUnboundedTowers

private noncomputable def ordAddToType (hκ : ℵ₀ ≤ κ) (α β : κ.ord.ToType) : κ.ord.ToType :=
  have ho : (Ordinal.ToType.mk.symm α).1 + (Ordinal.ToType.mk.symm β).1 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add]
    exact Cardinal.add_lt_of_lt hκ (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm α).2)
      (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm β).2)
  Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).1 + (Ordinal.ToType.mk.symm β).1, ho⟩

private lemma ordAddToType_le_left (hκ : ℵ₀ ≤ κ) {α₁ α₂ β : κ.ord.ToType} (h : α₁ ≤ α₂) :
    ordAddToType hκ α₁ β ≤ ordAddToType hκ α₂ β := by
  simp only [ordAddToType, OrderIso.le_iff_le]
  have h' : (Ordinal.ToType.mk.symm α₁).1 ≤ (Ordinal.ToType.mk.symm α₂).1 :=
    Subtype.coe_le_coe.mpr (Ordinal.ToType.mk.symm.monotone h)
  exact Subtype.mk_le_mk.mpr (by gcongr)

private lemma ordAddToType_lt_right (hκ : ℵ₀ ≤ κ) {α β₁ β₂ : κ.ord.ToType} (h : β₁ < β₂) :
    ordAddToType hκ α β₁ < ordAddToType hκ α β₂ := by
  simp only [ordAddToType, OrderIso.lt_iff_lt]
  exact Subtype.mk_lt_mk.mpr ((Ordinal.isNormal_add_right _).strictMono
    (Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono h)))

private lemma self_le_ordAddToType (hκ : ℵ₀ ≤ κ) (α β : κ.ord.ToType) :
    α ≤ ordAddToType hκ α β := by
  simp only [ordAddToType, ← OrderIso.symm_apply_le]; exact Subtype.mk_le_mk.mpr le_self_add

private lemma hasKappaPseudoIntersection_of_club_prefix (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (hcard : #ι < Cardinal.kappaTowerNumber κ)
    (s : ι → Set κ.ord.ToType) (hs_club : ∀ i, IsClub (s i))
    (hs_dec : ∀ i j, i < j → Cardinal.SubsetModSmall κ (s j) (s i)) :
    Cardinal.HasKappaPseudoIntersection κ (Set.range s) := by
  by_contra hpi
  let lam : Ordinal.{u} := Ordinal.type ((· < ·) : ι → ι → Prop)
  let iso : lam.ToType ≃o ι :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (Ordinal.type_toType lam)).some
  let seq : lam.ToType → Set κ.ord.ToType := fun a ↦ s (iso a)
  have hrange : Set.range seq = Set.range s := by
    ext t; exact ⟨fun ⟨a, ha⟩ ↦ ⟨iso a, ha⟩, fun ⟨i, hi⟩ ↦ ⟨iso.symm i, by simp [seq, hi]⟩⟩
  have hseq : Cardinal.IsKappaTowerSeq κ seq :=
    ⟨fun a ↦ (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp (hs_club (iso a)).isCofinal,
     fun a b hab ↦ hs_dec (iso a) (iso b) (iso.strictMono hab),
     Cardinal.isKappaCentered_of_forall_isClub hκ hκ0 fun _ ⟨a, ha⟩ ↦ ha ▸ hs_club (iso a),
     hrange ▸ hpi⟩
  have hle : Cardinal.kappaTowerNumber κ ≤ #(Set.range s) := by
    rw [Cardinal.kappaTowerNumber_def]
    exact csInf_le' ⟨Set.range s, rfl, lam, seq, hrange, hseq⟩
  exact hcard.not_ge (hle.trans Cardinal.mk_range_le)

/-- For uncountable regular `κ`, an ordinal `lam ≤ (Cardinal.kappaTowerNumber κ).ord`, and any
family `y : lam.ToType → Set κ.ord.ToType` in `Cardinal.largeSubsets κ`, there exists a family
`x : lam.ToType → Set κ.ord.ToType` of clubs such that `x` is $\subseteq_\kappa^*$-decreasing and
for every `α` and `ξ ∈ Cardinal.succOrdSet κ`, `enumLarge (y α) ξ ≤ enumLarge (x α) ξ`. -/
theorem exists_club_tower_le_on_succ (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {lam : Ordinal.{u}} (hlam : lam ≤ (Cardinal.kappaTowerNumber κ).ord)
    {y : lam.ToType → Set κ.ord.ToType} (hy : ∀ α, y α ∈ Cardinal.largeSubsets κ) :
    ∃ (x : lam.ToType → Set κ.ord.ToType) (hx : ∀ α, x α ∈ Cardinal.largeSubsets κ),
      (∀ α, IsClub (x α)) ∧
      (∀ α, ∀ ξ ∈ Cardinal.succOrdSet κ,
        Cardinal.enumLarge hκ (hy α) ξ ≤ Cardinal.enumLarge hκ (hx α) ξ) ∧
      (∀ α β, β < α → Cardinal.SubsetModSmall κ (x α) (x β)) := by
  classical
  let T := Cardinal.kappaTowerNumber κ
  have hIio_lt : ∀ α : lam.ToType, #(Set.Iio α) < T := fun α ↦ by
    have hα_lt : (Ordinal.ToType.mk.symm α).1 < T.ord :=
      (Set.mem_Iio.mp (Ordinal.ToType.mk.symm α).2).trans_le hlam
    let αT : T.ord.ToType := Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).1, hα_lt⟩
    let emb : Set.Iio α → Set.Iio αT := fun β ↦
      ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm β.1).1,
          (Set.mem_Iio.mp (Ordinal.ToType.mk.symm β.1).2).trans_le hlam⟩, by
        rw [Set.mem_Iio, ← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe]
        simp only [αT, OrderIso.symm_apply_apply]
        exact Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono β.2)⟩
    have hemb : Injective emb := fun β₁ β₂ h ↦ by
      apply Subtype.ext
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      have h1 := congrArg (fun z : Set.Iio αT ↦ (Ordinal.ToType.mk.symm z.1).1) h
      simpa [emb] using h1
    exact (Cardinal.mk_le_of_injective hemb).trans_lt (Cardinal.mk_Iio_lt_ord_toType αT)
  let Good := fun (α : lam.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType) ↦
    (∀ β : Set.Iio α, IsClub (ih β.1 β.2)) ∧
      (∀ β γ : Set.Iio α, β < γ → Cardinal.SubsetModSmall κ (ih γ.1 γ.2) (ih β.1 β.2))
  let clubPi := fun (α : lam.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType) (h : Good α ih) ↦
    hasKappaPseudoIntersection_of_club_prefix hκ hκ0 (hIio_lt α)
      (fun β : Set.Iio α ↦ ih β.1 β.2) h.1 h.2
  let step : ∀ (α : lam.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType), Set κ.ord.ToType :=
    fun α ih ↦ if h : Good α ih then
      Set.range (Cardinal.exists_isNormal_le_on_succ hκ (Cardinal.enumLarge hκ (hy α))).choose ∩
        Order.dirSupClosure (clubPi α ih h).choose
    else Set.univ
  let x : lam.ToType → Set κ.ord.ToType := WellFoundedLT.fix step
  have hx_prop : ∀ α, IsClub (x α) ∧ (∀ β < α, Cardinal.SubsetModSmall κ (x α) (x β)) ∧
      ∃ hx_large : x α ∈ Cardinal.largeSubsets κ, ∀ ξ ∈ Cardinal.succOrdSet κ,
        Cardinal.enumLarge hκ (hy α) ξ ≤ Cardinal.enumLarge hκ hx_large ξ := fun α ↦ by
    induction α using WellFoundedLT.induction with | ind α IH =>
    have hgood : Good α (fun β _ ↦ x β) :=
      ⟨fun β ↦ (IH β.1 β.2).1, fun β γ hβγ ↦ (IH γ.1 γ.2).2.1 β.1 hβγ⟩
    rw [show x α = step α (fun β _ ↦ x β) from WellFoundedLT.fix_eq step α]
    simp only [step, hgood, ↓reduceDIte]
    set g_pair := Cardinal.exists_isNormal_le_on_succ hκ (Cardinal.enumLarge hκ (hy α))
    set g := g_pair.choose
    have hcl := Cardinal.isKappaPseudoIntersection_dirSupClosure hκ
      (by rintro _ ⟨β, rfl⟩; exact hgood.1 β) (clubPi α (fun β _ ↦ x β) hgood).choose_spec
    have hclub_inter : IsClub (Set.range g ∩ _) :=
      Cardinal.isClub_inter_of_isRegular hκ hκ0 g_pair.choose_spec.1.isClub_range hcl.1
    have hx_large : (Set.range g ∩ _) ∈ Cardinal.largeSubsets κ :=
      (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp hclub_inter.isCofinal
    refine ⟨hclub_inter, fun β hβα ↦ Cardinal.subsetModSmall_trans hκ.aleph0_le
      (Cardinal.subsetModSmall_of_subset hκ.pos Set.inter_subset_right)
      (hcl.2.2 _ ⟨⟨β, hβα⟩, rfl⟩), hx_large, fun ξ hξ ↦ ?_⟩
    have hc₁_large :=
      Cardinal.range_mem_largeSubsets_of_strictMono g_pair.choose_spec.1.strictMono
    have hge_g : g ξ = Cardinal.enumLarge hκ hc₁_large ξ :=
      congrFun (Cardinal.enumLarge_range hκ g_pair.choose_spec.1.strictMono).symm ξ
    calc Cardinal.enumLarge hκ (hy α) ξ ≤ g ξ := g_pair.choose_spec.2 ξ hξ
      _ = Cardinal.enumLarge hκ hc₁_large ξ := hge_g
      _ ≤ Cardinal.enumLarge hκ hx_large ξ :=
          Cardinal.enumLarge_anti hκ hx_large hc₁_large Set.inter_subset_left ξ
  exact ⟨x, fun α ↦ (hx_prop α).2.2.choose, fun α ↦ (hx_prop α).1,
    fun α ↦ (hx_prop α).2.2.choose_spec, fun α β hβα ↦ (hx_prop α).2.1 β hβα⟩

private lemma leModSmall_enumLarge_ordAdd_of_subsetModSmall (hκ : κ.IsRegular)
    {x y : Set κ.ord.ToType} (hx : x ∈ Cardinal.largeSubsets κ)
    (hy : y ∈ Cardinal.largeSubsets κ) (hyx : Cardinal.SubsetModSmall κ y x) :
    Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx)
      (fun α ↦ Cardinal.enumLarge hκ hy (ordAddToType hκ.aleph0_le α α)) := by
  classical
  obtain ⟨ξ, hξ⟩ := (Cardinal.subsetModSmall_iff_exists_sdiff_Iio hκ).mp hyx
  refine (Cardinal.leModSmall_iff_exists_forall_le hκ).mpr ⟨ξ, fun α hξα ↦ ?_⟩
  let ex := Cardinal.enumLarge hκ hx
  let ey := Cardinal.enumLarge hκ hy
  have hpre : ∀ δ : κ.ord.ToType, ∃ γ, ex γ = ey (ordAddToType hκ.aleph0_le ξ δ) := fun δ ↦ by
    have hmem : ey (ordAddToType hκ.aleph0_le ξ δ) ∈ x := hξ ⟨Cardinal.enumLarge_mem hκ hy _, by
      rw [Set.mem_Iio, not_lt]
      exact (self_le_ordAddToType hκ.aleph0_le ξ δ).trans (Cardinal.id_le_enumLarge hκ hy _)⟩
    rwa [← Cardinal.range_enumLarge hκ hx] at hmem
  let γ := (hpre α).choose
  have hγ : ex γ = ey (ordAddToType hκ.aleph0_le ξ α) := (hpre α).choose_spec
  have he_lt : ∀ {a b}, ex a < ex b → a < b := (Cardinal.strictMono_enumLarge hκ hx).lt_iff_lt.mp
  have hadd_lt : ∀ {δ₁ δ₂}, δ₁ < δ₂ →
      ey (ordAddToType hκ.aleph0_le ξ δ₁) < ey (ordAddToType hκ.aleph0_le ξ δ₂) :=
    fun h ↦ (Cardinal.strictMono_enumLarge hκ hy) (ordAddToType_lt_right hκ.aleph0_le h)
  have hαγ : α ≤ γ := by
    by_contra! hγα
    let η : Set.Iio α → Set.Iio α := fun δ ↦
      ⟨(hpre δ.1).choose,
        (he_lt (by rw [(hpre δ.1).choose_spec, hγ]; exact hadd_lt δ.2)).trans hγα⟩
    have hη_strict : StrictMono η := fun δ₁ δ₂ hδ ↦ he_lt (by
      change ex (hpre δ₁.1).choose < ex (hpre δ₂.1).choose
      rw [(hpre δ₁.1).choose_spec, (hpre δ₂.1).choose_spec]; exact hadd_lt hδ)
    have hlt' : (η ⟨γ, hγα⟩).1 < γ := he_lt (by
      change ex (hpre γ).choose < ex γ; rw [(hpre γ).choose_spec, hγ]; exact hadd_lt hγα)
    exact hlt'.not_ge (hη_strict.id_le ⟨γ, hγα⟩)
  change ex α ≤ ey (ordAddToType hκ.aleph0_le α α)
  calc ex α ≤ ex γ := (Cardinal.strictMono_enumLarge hκ hx).monotone hαγ
    _ = ey (ordAddToType hκ.aleph0_le ξ α) := hγ
    _ ≤ ey (ordAddToType hκ.aleph0_le α α) :=
        (Cardinal.strictMono_enumLarge hκ hy).monotone (ordAddToType_le_left hκ.aleph0_le hξα)

/-- For regular `κ`, every `Cardinal.IsBoundedLargeSubsets κ A` family admits a strictly monotone
bound `g` such that every `x ∈ Cardinal.largeSubsets κ` containing some `y ∈ A` modulo `< κ`
satisfies `Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx) g`. -/
theorem exists_bound_of_isBoundedLargeSubsets_subsetModSmall (hκ : κ.IsRegular)
    {A : Set (Set κ.ord.ToType)} (hA : Cardinal.IsBoundedLargeSubsets κ A) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, StrictMono g ∧
      ∀ x (hx : x ∈ Cardinal.largeSubsets κ),
        (∃ y ∈ A, Cardinal.SubsetModSmall κ y x) →
        Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx) g := by
  obtain ⟨b, hb_mono, hb⟩ := (Cardinal.isBoundedModSmall_iff_exists_strictMono hκ).mp
    ((Cardinal.isBoundedLarge_iff.mp hA).2)
  obtain ⟨g, hg_mono, hg_ge⟩ :=
    Cardinal.exists_strictMono_ge hκ fun α ↦ b (ordAddToType hκ.aleph0_le α α)
  refine ⟨g, hg_mono, fun x hx ⟨y, hyA, hyx⟩ ↦ ?_⟩
  have hy := hA.1 hyA
  have hxy_le := leModSmall_enumLarge_ordAdd_of_subsetModSmall hκ hx hy hyx
  obtain ⟨α₀, hα₀⟩ := (Cardinal.leModSmall_iff_exists_forall_le hκ).mp
    (hb (Cardinal.enumLarge hκ hy) ⟨Cardinal.strictMono_enumLarge hκ hy, by
      rw [Cardinal.range_enumLarge hκ hy]; exact hyA⟩)
  have hy_to_g : Cardinal.LeModSmall κ
      (fun α ↦ Cardinal.enumLarge hκ hy (ordAddToType hκ.aleph0_le α α)) g :=
    (Cardinal.leModSmall_iff_exists_forall_le hκ).mpr ⟨α₀, fun α hα ↦
      (hα₀ _ (hα.trans (self_le_ordAddToType hκ.aleph0_le α α))).trans (hg_ge α)⟩
  exact Cardinal.leModSmall_trans hκ.aleph0_le hxy_le hy_to_g

/-- Every family `X ⊆ Cardinal.largeSubsets κ` that admits a $\kappa$-pseudointersection is
bounded modulo `< κ`. -/
theorem isBoundedLargeSubsets_of_hasKappaPseudoIntersection (hκ : κ.IsRegular)
    {X : Set (Set κ.ord.ToType)} (hX : X ⊆ Cardinal.largeSubsets κ)
    (hpi : Cardinal.HasKappaPseudoIntersection κ X) :
    Cardinal.IsBoundedLargeSubsets κ X := by
  obtain ⟨y, hy_large, hy_pi⟩ := hpi
  refine ⟨hX, fun α ↦ Cardinal.enumLarge hκ hy_large (ordAddToType hκ.aleph0_le α α),
    fun x hxX f hf hrf ↦ ?_⟩
  have hfeq : f = Cardinal.enumLarge hκ (hX hxX) :=
    ((Cardinal.enumLarge_eq_iff hκ (hX hxX)).mpr ⟨hf, hrf⟩).symm
  rw [hfeq]
  exact leModSmall_enumLarge_ordAdd_of_subsetModSmall hκ (hX hxX) hy_large (hy_pi x hxX)

/-- If `X ⊆ Cardinal.largeSubsets κ` and `a : Set κ.ord.ToType` are such that the restrictions
`{fun i : a ↦ enumLarge x i.1 | x ∈ X}` are unbounded modulo `< κ` in `a → κ.ord.ToType`, then
`X` has no $\kappa$-pseudointersection. -/
theorem not_hasKappaPseudoIntersection_of_unbounded_restrict (hκ : κ.IsRegular)
    {X : Set (Set κ.ord.ToType)} (hX : X ⊆ Cardinal.largeSubsets κ)
    {a : Set κ.ord.ToType}
    (hunb : ∀ g : a → κ.ord.ToType, ∃ x ∈ X, ∃ hx : x ∈ Cardinal.largeSubsets κ,
      κ ≤ #{i : a | g i < Cardinal.enumLarge hκ hx i.1}) :
    ¬ Cardinal.HasKappaPseudoIntersection κ X := by
  intro hpi
  obtain ⟨_, z, hz⟩ := isBoundedLargeSubsets_of_hasKappaPseudoIntersection hκ hX hpi
  obtain ⟨x, hxX, hx_large, hge⟩ := hunb (fun i : a ↦ z i.1)
  have hlt : #{α : κ.ord.ToType | z α < Cardinal.enumLarge hκ hx_large α} < κ :=
    Cardinal.leModSmall_iff.mp
      (hz x hxX _ (Cardinal.strictMono_enumLarge hκ hx_large)
        (Cardinal.range_enumLarge hκ hx_large))
  let emb : {i : a | z i.1 < Cardinal.enumLarge hκ hx_large i.1} →
      {α : κ.ord.ToType | z α < Cardinal.enumLarge hκ hx_large α} :=
    fun i ↦ ⟨i.1.1, i.2⟩
  have hemb : Injective emb := fun i₁ i₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun p : {α : κ.ord.ToType | z α < Cardinal.enumLarge hκ hx_large α} ↦ p.1) h
  exact hge.not_gt ((Cardinal.mk_le_of_injective hemb).trans_lt hlt)

/-- When `Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ`, there exists a club
$\kappa$-tower sequence of order type `(Cardinal.kappaTowerNumber κ).ord` that is unbounded
modulo `< κ` and has range of cardinality `Cardinal.kappaTowerNumber κ`. -/
theorem exists_unbounded_kappaTowerSeq_of_t_eq_b (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    (heq : Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ) :
    ∃ x : (Cardinal.kappaTowerNumber κ).ord.ToType → Set κ.ord.ToType,
      (∀ α, IsClub (x α)) ∧ Cardinal.IsKappaTowerSeq κ x ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x) ∧
      #(Set.range x) = Cardinal.kappaTowerNumber κ := by
  classical
  have hne : {μ : Cardinal.{u} | ∃ Y ⊆ Cardinal.largeSubsets κ,
      #Y = μ ∧ ¬ Cardinal.IsBoundedLargeSubsets κ Y}.Nonempty := by
    refine ⟨#(Set.range '' Cardinal.strictMonoFuns κ), Set.range '' Cardinal.strictMonoFuns κ,
      by rintro _ ⟨_, hf, rfl⟩; exact Cardinal.range_mem_largeSubsets_of_strictMono hf, rfl,
      (Cardinal.isBoundedLargeSubsets_range_iff Subset.rfl).not.mpr
        (Cardinal.not_isBoundedModSmall_strictMonoFuns hκ)⟩
  obtain ⟨Y, hYsub, hYcard, hY_unb⟩ := csInf_mem hne
  change #Y = sInf _ at hYcard
  rw [← Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ, ← heq] at hYcard
  let T := Cardinal.kappaTowerNumber κ
  let e : T.ord.ToType ≃ Y :=
    Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hYcard]))
  let y : T.ord.ToType → Set κ.ord.ToType := fun α ↦ (e α).1
  have hy : ∀ α, y α ∈ Cardinal.largeSubsets κ := fun α ↦ hYsub (e α).2
  obtain ⟨x, hx_large, hx_club, hx_succ, hx_dec⟩ :=
    exists_club_tower_le_on_succ hκ hκ0 le_rfl hy
  have hunb_succ : ∀ g : Cardinal.succOrdSet κ → κ.ord.ToType,
      ∃ s ∈ Set.range x, ∃ hs : s ∈ Cardinal.largeSubsets κ,
        κ ≤ #{i : Cardinal.succOrdSet κ | g i < Cardinal.enumLarge hκ hs i.1} := by
    intro g; by_contra! hall; apply hY_unb
    have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
    refine ⟨hYsub, fun β ↦ g ⟨Order.succ β, Order.not_isSuccPrelimit_succ β⟩,
      fun s hsY f hf hrf ↦ ?_⟩
    obtain ⟨α, hα⟩ := e.surjective ⟨s, hsY⟩
    have hys : y α = s := congrArg Subtype.val hα
    have hfeq : f = Cardinal.enumLarge hκ (hy α) :=
      ((Cardinal.enumLarge_eq_iff hκ (hy α)).mpr ⟨hf, hrf.trans hys.symm⟩).symm
    rw [hfeq, Cardinal.leModSmall_iff]
    let emb : {β : κ.ord.ToType |
        g ⟨Order.succ β, Order.not_isSuccPrelimit_succ β⟩ < Cardinal.enumLarge hκ (hy α) β} →
      {i : Cardinal.succOrdSet κ | g i < Cardinal.enumLarge hκ (hx_large α) i.1} :=
      fun β ↦ ⟨⟨Order.succ β.1, Order.not_isSuccPrelimit_succ β.1⟩,
        β.2.trans_le (((Cardinal.strictMono_enumLarge hκ (hy α)).monotone
          (Order.le_succ β.1)).trans
          (hx_succ α _ (Order.not_isSuccPrelimit_succ β.1)))⟩
    have hemb : Injective emb := fun β₁ β₂ h ↦ Subtype.ext <|
      (Cardinal.strictMono_succ_ord_toType hκ.aleph0_le).injective
        (congrArg (fun p : {i : Cardinal.succOrdSet κ |
            g i < Cardinal.enumLarge hκ (hx_large α) i.1} ↦ p.1.1) h)
    exact (Cardinal.mk_le_of_injective hemb).trans_lt
      (hall (x α) (Set.mem_range_self α) (hx_large α))
  have hnpi : ¬ Cardinal.HasKappaPseudoIntersection κ (Set.range x) :=
    not_hasKappaPseudoIntersection_of_unbounded_restrict hκ
      (by rintro _ ⟨α, rfl⟩; exact hx_large α) hunb_succ
  have hunb_x : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x) := by
    rintro ⟨_, b, hb⟩
    obtain ⟨s, ⟨α, rfl⟩, hs, hge⟩ := hunb_succ (fun i ↦ b i.1)
    have hlt := Cardinal.leModSmall_iff.mp
      (hb (x α) (Set.mem_range_self α) _ (Cardinal.strictMono_enumLarge hκ hs)
        (Cardinal.range_enumLarge hκ hs))
    let emb : {i : Cardinal.succOrdSet κ | b i.1 < Cardinal.enumLarge hκ hs i.1} →
        {β : κ.ord.ToType | b β < Cardinal.enumLarge hκ hs β} := fun i ↦ ⟨i.1.1, i.2⟩
    have hemb : Injective emb := fun i₁ i₂ h ↦ by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun p : {β : κ.ord.ToType | b β < Cardinal.enumLarge hκ hs β} ↦ p.1) h
    exact hge.not_gt ((Cardinal.mk_le_of_injective hemb).trans_lt hlt)
  have hseq : Cardinal.IsKappaTowerSeq κ x :=
    ⟨hx_large, fun α β hαβ ↦ hx_dec β α hαβ,
      Cardinal.isKappaCentered_of_forall_isClub hκ hκ0 fun _ ⟨α, hα⟩ ↦ hα ▸ hx_club α, hnpi⟩
  have hb_le : Cardinal.kappaBoundingNumber κ ≤ #(Set.range x) := by
    rw [Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ]
    exact csInf_le' ⟨Set.range x, by rintro _ ⟨α, rfl⟩; exact hx_large α, rfl, hunb_x⟩
  have hcard : #(Set.range x) = T :=
    le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType T)) (heq.trans_le hb_le)
  exact ⟨x, hx_club, hseq, hunb_x, hcard⟩

/-- For uncountable regular `κ`, an unbounded $\kappa$-tower of cardinality
`Cardinal.kappaTowerNumber κ` exists if and only if
`Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ`. -/
theorem exists_unbounded_kappaTower_card_eq_t_iff (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    (∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaTowerNumber κ) ↔
      Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ := by
  refine ⟨fun ⟨X, ⟨hXt, hXunb⟩, hXcard⟩ ↦ ?_, fun heq ↦ ?_⟩
  · refine le_antisymm (Cardinal.kappaTowerNumber_le_kappaBoundingNumber hκ hκ0) ?_
    rw [← hXcard, Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ]
    exact csInf_le' ⟨X, hXt.isKappaCentered.1, rfl, hXunb⟩
  · obtain ⟨x, _, hseq, hunb, hcard⟩ := exists_unbounded_kappaTowerSeq_of_t_eq_b hκ hκ0 heq
    exact ⟨Set.range x, ⟨⟨_, x, rfl, hseq⟩, hunb⟩, hcard⟩

/-- When `Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ`, there
exists a club $\kappa$-tower sequence of order type
`(Cardinal.kappaPseudoIntersectionNumber κ).ord` that is unbounded modulo `< κ` and has range of
cardinality `Cardinal.kappaPseudoIntersectionNumber κ`. -/
theorem exists_unbounded_kappaTowerSeq_of_p_eq_b (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    (heq : Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ) :
    ∃ x : (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType → Set κ.ord.ToType,
      (∀ α, IsClub (x α)) ∧ Cardinal.IsKappaTowerSeq κ x ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x) ∧
      #(Set.range x) = Cardinal.kappaPseudoIntersectionNumber κ := by
  have hpt : Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaTowerNumber κ :=
    le_antisymm (Cardinal.kappaPseudoIntersectionNumber_le_kappaTowerNumber hκ hκ0)
      ((Cardinal.kappaTowerNumber_le_kappaBoundingNumber hκ hκ0).trans heq.symm.le)
  rw [hpt]
  exact exists_unbounded_kappaTowerSeq_of_t_eq_b hκ hκ0 (hpt.symm.trans heq)

/-- For uncountable regular `κ`, an unbounded $\kappa$-tower of cardinality
`Cardinal.kappaPseudoIntersectionNumber κ` exists if and only if
`Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ`. -/
theorem exists_unbounded_kappaTower_card_eq_p_iff (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    (∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaPseudoIntersectionNumber κ) ↔
      Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ := by
  refine ⟨fun ⟨X, ⟨hXt, hXunb⟩, hXcard⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hchain := kappa_cardinal_invariants_chain hκ hκ0
    refine le_antisymm (hchain.2.1.trans hchain.2.2.1) ?_
    rw [← hXcard, Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ]
    exact csInf_le' ⟨X, hXt.isKappaCentered.1, rfl, hXunb⟩
  · obtain ⟨x, _, hseq, hunb, hcard⟩ := exists_unbounded_kappaTowerSeq_of_p_eq_b hκ hκ0 heq
    exact ⟨Set.range x, ⟨⟨_, x, rfl, hseq⟩, hunb⟩, hcard⟩

end ClubTowersAndUnboundedTowers

/-! ### 3. Interval Characterization of Boundedness and the $\gamma_\kappa$-Tower Lemma -/

section BoundednessAndGammaTowerLemma

/-- Interval characterization of `Cardinal.IsBoundedLargeSubsets`: for regular `κ` and
`Y ⊆ Cardinal.largeSubsets κ`, `Y` is bounded modulo `< κ` iff there exists a strictly monotone
`s : κ.ord.ToType → κ.ord.ToType` such that every `a ∈ Y` eventually meets every interval
`Set.Ico (s α) (s (Order.succ α))`. -/
theorem isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hY : Y ⊆ Cardinal.largeSubsets κ) :
    Cardinal.IsBoundedLargeSubsets κ Y ↔
      ∃ s : κ.ord.ToType → κ.ord.ToType, StrictMono s ∧
        ∀ a ∈ Y, ∃ α₀ : κ.ord.ToType, ∀ α, α₀ < α →
          (a ∩ Set.Ico (s α) (s (Order.succ α))).Nonempty := by
  classical
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  refine ⟨fun hbdd ↦ ?_, fun ⟨s, hs, hhit⟩ ↦ ?_⟩
  · obtain ⟨b, hb_mono, hb⟩ :=
      (Cardinal.isBoundedModSmall_iff_exists_strictMono hκ).mp
        ((Cardinal.isBoundedLarge_iff.mp hbdd).2)
    let step : ∀ (α : κ.ord.ToType), (∀ β < α, κ.ord.ToType) → κ.ord.ToType := fun α ih ↦
      if IsMin α then b α
      else Order.succ (b (sSup (Set.range fun β : Set.Iio α ↦ ih β.1 β.2)))
    let s : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix step
    have hs_eq : ∀ α, s α = step α (fun β _ ↦ s β) := fun α ↦ WellFoundedLT.fix_eq step α
    have hs_mono : StrictMono s := fun β α hβα ↦ by
      have hnmin : ¬ IsMin α := fun hm ↦ hβα.not_ge (hm hβα.le)
      rw [hs_eq α]; dsimp only [step]; simp only [hnmin, ↓reduceIte]
      have hbdd_r : BddAbove (Set.range fun γ : Set.Iio α ↦ s γ.1) :=
        (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr
          (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α))
      let M := sSup (Set.range fun γ : Set.Iio α ↦ s γ.1)
      have hle_M : s β ≤ M := le_csSup hbdd_r ⟨⟨β, hβα⟩, rfl⟩
      exact (hle_M.trans (hb_mono.id_le M)).trans_lt
        (Order.lt_succ_of_not_isMax (not_isMax (b M)))
    have hs_succ : ∀ α, s (Order.succ α) = Order.succ (b (s α)) := fun α ↦ by
      have hnmin : ¬ IsMin (Order.succ α) := fun hm ↦
        (Order.lt_succ_of_not_isMax (not_isMax α)).not_ge (hm (Order.le_succ α))
      rw [hs_eq (Order.succ α)]; dsimp only [step]; simp only [hnmin, ↓reduceIte]
      have hsup : sSup (Set.range fun γ : Set.Iio (Order.succ α) ↦ s γ.1) = s α := by
        have hbdd_r : BddAbove (Set.range fun γ : Set.Iio (Order.succ α) ↦ s γ.1) :=
          (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr
            (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType _))
        have hlt_s : α < Order.succ α := Order.lt_succ_of_not_isMax (not_isMax α)
        refine le_antisymm (csSup_le ⟨s α, ⟨⟨α, hlt_s⟩, rfl⟩⟩ ?_)
          (le_csSup hbdd_r ⟨⟨α, hlt_s⟩, rfl⟩)
        rintro _ ⟨γ, rfl⟩
        exact hs_mono.monotone (Order.lt_succ_iff.mp γ.2)
      rw [hsup]
    refine ⟨s, hs_mono, fun a haY ↦ ?_⟩
    have ha := hY haY
    let ea := Cardinal.enumLarge hκ ha
    obtain ⟨α₀, hα₀⟩ := (Cardinal.leModSmall_iff_exists_forall_le hκ).mp
      (hb ea ⟨Cardinal.strictMono_enumLarge hκ ha, by
        rw [Cardinal.range_enumLarge hκ ha]; exact haY⟩)
    refine ⟨α₀, fun α hlt ↦ ⟨ea (s α), Cardinal.enumLarge_mem hκ ha (s α), ?_, ?_⟩⟩
    · exact Cardinal.id_le_enumLarge hκ ha (s α)
    · rw [hs_succ α]
      exact (hα₀ (s α) (hlt.le.trans (hs_mono.id_le α))).trans_lt
        (Order.lt_succ_of_not_isMax (not_isMax (b (s α))))
  · let p : κ.ord.ToType → κ.ord.ToType → κ.ord.ToType :=
      fun α ξ ↦ s (Order.succ (ordAddToType hκ.aleph0_le α ξ))
    obtain ⟨b, hb⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber
      ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)).trans_lt
        (Cardinal.kappa_lt_kappaBoundingNumber hκ) :
        #(Set.range p) < Cardinal.kappaBoundingNumber κ)
    refine ⟨hY, b, fun a haY f hf hrf ↦ ?_⟩
    have ha := hY haY
    have hfeq : f = Cardinal.enumLarge hκ ha :=
      ((Cardinal.enumLarge_eq_iff hκ ha).mpr ⟨hf, hrf⟩).symm
    rw [hfeq]
    let ea := Cardinal.enumLarge hκ ha
    obtain ⟨α₀, hα₀⟩ := hhit a haY
    let α₁ := Order.succ α₀
    have hlt₀₁ : α₀ < α₁ := Order.lt_succ_of_not_isMax (not_isMax α₀)
    have hex_β : ∀ ξ : κ.ord.ToType, ∃ β : κ.ord.ToType,
        ea β ∈ Set.Ico (s (ordAddToType hκ.aleph0_le α₁ ξ))
          (s (Order.succ (ordAddToType hκ.aleph0_le α₁ ξ))) := fun ξ ↦ by
      obtain ⟨z, hza, hzI⟩ := hα₀ (ordAddToType hκ.aleph0_le α₁ ξ)
        (hlt₀₁.trans_le (self_le_ordAddToType hκ.aleph0_le α₁ ξ))
      obtain ⟨β, rfl⟩ := (Cardinal.range_enumLarge hκ ha) ▸ hza
      exact ⟨β, hzI⟩
    choose β hβ using hex_β
    have hβ_mono : StrictMono β := fun ξ₁ ξ₂ hξ ↦
      (Cardinal.strictMono_enumLarge hκ ha).lt_iff_lt.mp <|
        (hβ ξ₁).2.trans_le ((hs.monotone (Order.succ_le_of_lt
          (ordAddToType_lt_right hκ.aleph0_le hξ))).trans (hβ ξ₂).1)
    have hle_p : ∀ ξ : κ.ord.ToType, ea ξ ≤ p α₁ ξ := fun ξ ↦
      ((Cardinal.strictMono_enumLarge hκ ha).monotone (hβ_mono.id_le ξ)).trans (hβ ξ).2.le
    exact Cardinal.leModSmall_trans hκ.aleph0_le
      (Cardinal.leModSmall_of_le hκ.pos hle_p) (hb _ (Set.mem_range_self α₁))

/-- Negated form of `isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty`: if `κ` is regular,
`Y ⊆ Cardinal.largeSubsets κ` is unbounded modulo `< κ`, and `s : κ.ord.ToType → κ.ord.ToType` is
strictly monotone, then some `a ∈ Y` misses `κ`-many intervals
`Set.Ico (s α) (s (Order.succ α))`. -/
theorem exists_card_disjoint_Ico_eq_of_not_isBoundedLargeSubsets (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hY : Y ⊆ Cardinal.largeSubsets κ)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ Y)
    {s : κ.ord.ToType → κ.ord.ToType} (hs : StrictMono s) :
    ∃ a ∈ Y,
      #{α : κ.ord.ToType | Disjoint a (Set.Ico (s α) (s (Order.succ α)))} = κ := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have hnot : ¬ ∀ a ∈ Y, ∃ α₀ : κ.ord.ToType, ∀ α, α₀ < α →
      (a ∩ Set.Ico (s α) (s (Order.succ α))).Nonempty :=
    fun h ↦ hunb ((isBoundedLargeSubsets_iff_exists_strictMono_Ico_nonempty hκ hY).mpr ⟨s, hs, h⟩)
  push Not at hnot
  obtain ⟨a, haY, hall⟩ := hnot
  refine ⟨a, haY, (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp fun γ ↦ ?_⟩
  obtain ⟨α, hγα, hemp⟩ := hall γ
  exact ⟨α, Set.disjoint_iff_inter_eq_empty.mpr hemp, hγα.le⟩

/-- The $\gamma_\kappa$-tower lemma: for strongly inaccessible `κ`, a subspace
`X : Set (KappaPowerset κ)` with `smallSubsetsSpace κ ⊆ X` and
`#X < Cardinal.kappaPseudoIntersectionNumber κ`, an ambient open family `𝒰` in `KappaPowerset κ`
whose traces on `X` form an open $\kappa$-cover of `X`, and an unbounded family
`Y ⊆ Cardinal.largeSubsets κ`, there exist `a ∈ Y` and `U : κ.ord.ToType → Set (KappaPowerset κ)`
in `𝒰` whose traces on `X` are pairwise distinct and form a $\gamma_\kappa$-cover of `X`, such
that whenever `x.toSet \ Set.Iio α ⊆ a`, `x ∈ U ξ` for all `ξ ≥ α`. -/
theorem exists_gammaKappa_subfamily_of_unbounded (hκ : κ.IsInaccessible)
    {X : Set (KappaPowerset κ)} (hQ : smallSubsetsSpace κ ⊆ X)
    (hXcard : #X < Cardinal.kappaPseudoIntersectionNumber κ)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : ((fun U : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' U) '' 𝒰) ∈
      omegaKappaCoversAll κ X)
    {Y : Set (Set κ.ord.ToType)} (hY : Y ⊆ Cardinal.largeSubsets κ)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ Y) :
    ∃ (a : Set κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
      a ∈ Y ∧ (∀ α, U α ∈ 𝒰) ∧
      Injective (fun α ↦ (Subtype.val : X → KappaPowerset κ) ⁻¹' U α) ∧
      ((fun V : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V) '' Set.range U) ∈
        gammaKappaCovers κ X ∧
      ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
        x.toSet \ Set.Iio α ⊆ a → ∀ ξ, α ≤ ξ → x ∈ U ξ := by
  classical
  have hGX : IsGammaKappaSpace κ X :=
    forall_of_mk_lt_nonKappaProp (fun S ↦ IsGammaKappaSpace κ S)
      (by rwa [nonKappaProp_gammaKappa_eq_p hκ])
  obtain ⟨𝒱_X, h𝒱_X_sub, h𝒱_X_gam⟩ := (isGammaKappaSpace_iff.mp hGX) _ h𝒰_cov
  have hlift : ∀ W : 𝒱_X, ∃ V ∈ 𝒰, (Subtype.val : X → KappaPowerset κ) ⁻¹' V = W.1 :=
    fun W ↦ h𝒱_X_sub W.2
  choose liftV hliftV_mem hliftV_eq using hlift
  let 𝒱 : Set (Set (KappaPowerset κ)) := Set.range liftV
  have hliftV_inj : Injective liftV := fun W₁ W₂ heq ↦ Subtype.ext <| by
    rw [← hliftV_eq W₁, ← hliftV_eq W₂, heq]
  have h𝒱_card : #𝒱 = κ := by
    rw [Cardinal.mk_range_eq liftV hliftV_inj]
    exact (isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp h𝒱_X_gam).2).1
  have h𝒱_open : ∀ V ∈ 𝒱, IsOpen V := by
    rintro _ ⟨W, rfl⟩; exact h𝒰_open _ (hliftV_mem W)
  have h𝒱_miss : ∀ x : X, #{V ∈ 𝒱 | x.1 ∉ V} < κ := fun x ↦ by
    let ψ : {V ∈ 𝒱 | x.1 ∉ V} → {W ∈ 𝒱_X | x ∉ W} := fun V ↦ by
      let W := V.2.1.choose
      have hW : liftV W = V.1 := V.2.1.choose_spec
      refine ⟨W.1, W.2, fun hxW ↦ V.2.2 ?_⟩
      have h1 : x ∈ (Subtype.val : X → KappaPowerset κ) ⁻¹' liftV W := by
        rwa [hliftV_eq W]
      rwa [hW] at h1
    have hψ_inj : Injective ψ := fun V₁ V₂ h ↦ Subtype.ext <| by
      have hW_eq : V₁.2.1.choose = V₂.2.1.choose :=
        Subtype.ext (congrArg (fun p : {W ∈ 𝒱_X | x ∉ W} ↦ p.1) h)
      rw [← V₁.2.1.choose_spec, ← V₂.2.1.choose_spec, hW_eq]
    exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt
      ((isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp h𝒱_X_gam).2).2 x)
  obtain ⟨b, V, hb_norm, _, hV_inj, hV_mem, hV_disj⟩ :=
    galvinMiller_of_gammaKappaCover hκ h𝒱_open h𝒱_card fun q hq ↦ h𝒱_miss ⟨q, hQ hq⟩
  obtain ⟨a, haY, hC_card⟩ :=
    exists_card_disjoint_Ico_eq_of_not_isBoundedLargeSubsets hκ.isRegular hY hunb hb_norm.strictMono
  have hC_large :
      {γ : κ.ord.ToType | Disjoint a (Set.Ico (b γ) (b (Order.succ γ)))} ∈
        Cardinal.largeSubsets κ := Cardinal.mem_largeSubsets_iff.mpr hC_card
  let c := Cardinal.enumLarge hκ.isRegular hC_large
  let U : κ.ord.ToType → Set (KappaPowerset κ) := fun α ↦ V (c α)
  have hc_inj : Injective c := (Cardinal.strictMono_enumLarge hκ.isRegular hC_large).injective
  have hU_mem_𝒱 : ∀ α, U α ∈ 𝒱 := fun α ↦ hV_mem (c α)
  have htrace_inj : Injective (fun α ↦ (Subtype.val : X → KappaPowerset κ) ⁻¹' U α) := by
    intro α₁ α₂ heq
    change (Subtype.val : X → KappaPowerset κ) ⁻¹' U α₁ =
      (Subtype.val : X → KappaPowerset κ) ⁻¹' U α₂ at heq
    obtain ⟨W₁, hW₁⟩ := hU_mem_𝒱 α₁
    obtain ⟨W₂, hW₂⟩ := hU_mem_𝒱 α₂
    have hWW : W₁ = W₂ := Subtype.ext <| by
      rw [← hliftV_eq W₁, hW₁, heq, ← hW₂, hliftV_eq W₂]
    have hUU : U α₁ = U α₂ := by rw [← hW₁, ← hW₂, hWW]
    exact hc_inj (hV_inj hUU)
  have hU_gam : ((fun V' : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V') ''
      Set.range U) ∈ gammaKappaCovers κ X := by
    have hEq_range : ((fun V' : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V') ''
        Set.range U) = Set.range (fun α ↦ (Subtype.val : X → _) ⁻¹' U α) := by
      ext W; simp
    rw [hEq_range]
    refine (mem_gammaKappaCovers_iff).mpr ⟨?_, (isGammaKappaCover_iff).mpr ⟨?_, fun x ↦ ?_⟩⟩
    · rintro _ ⟨α, rfl⟩
      exact (h𝒱_open _ (hU_mem_𝒱 α)).preimage continuous_subtype_val
    · rw [Cardinal.mk_range_eq _ htrace_inj, Cardinal.mk_ord_toType]
    · have hsub : {W ∈ Set.range (fun α ↦ (Subtype.val : X → _) ⁻¹' U α) | x ∉ W} ⊆
          (fun V' : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V') ''
            {V' ∈ 𝒱 | x.1 ∉ V'} := by
        rintro _ ⟨⟨α, rfl⟩, hx⟩
        exact ⟨U α, ⟨hU_mem_𝒱 α, hx⟩, rfl⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        (Cardinal.mk_image_le.trans_lt (h𝒱_miss x))
  refine ⟨a, U, haY, fun α ↦ by obtain ⟨W, hW⟩ := hU_mem_𝒱 α; exact hW ▸ hliftV_mem W,
    htrace_inj, hU_gam, fun x α hxa ξ hαξ ↦ ?_⟩
  have hc_mem : Disjoint a (Set.Ico (b (c ξ)) (b (Order.succ (c ξ)))) :=
    Cardinal.enumLarge_mem hκ.isRegular hC_large ξ
  have hα_le : α ≤ b (c ξ) :=
    (hαξ.trans (Cardinal.id_le_enumLarge hκ.isRegular hC_large ξ)).trans
      (hb_norm.strictMono.id_le (c ξ))
  refine hV_disj x (c ξ) (Set.disjoint_left.mpr fun t htx htI ↦ ?_)
  have hta : t ∈ a := hxa ⟨htx, Set.notMem_Iio.mpr (hα_le.trans htI.1)⟩
  exact Set.disjoint_left.mp hc_mem hta htI

end BoundednessAndGammaTowerLemma

/-! ### 4. Proof of the Main $\gamma_\kappa$-Space Theorem -/

section MainGammaTheorem

private lemma exists_ambient_gamma_seq_of_card_containing (hκ : κ.IsInaccessible)
    {X : Set (KappaPowerset κ)} (hQ : smallSubsetsSpace κ ⊆ X)
    (hXcard : #X < Cardinal.kappaPseudoIntersectionNumber κ)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_le : #𝒰 ≤ κ)
    (h𝒰_cont : ∀ F : Set (KappaPowerset κ), F ⊆ X → #F < κ → κ ≤ #{U ∈ 𝒰 | F ⊆ U})
    {Y : Set (Set κ.ord.ToType)} (hY : Y ⊆ Cardinal.largeSubsets κ)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ Y) :
    ∃ (a : Set κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
      a ∈ Y ∧ (∀ α, U α ∈ 𝒰) ∧ Injective U ∧
      (∀ x ∈ X, #{α : κ.ord.ToType | x ∉ U α} < κ) ∧
      ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
        x.toSet \ Set.Iio α ⊆ a → ∀ ξ, α ≤ ξ → x ∈ U ξ := by
  classical
  let B_all : Set (Set (KappaPowerset κ)) := {U ∈ 𝒰 | X ⊆ U}
  by_cases hB : #B_all < κ
  · let 𝒰' : Set (Set (KappaPowerset κ)) := 𝒰 \ B_all
    have h𝒰'_open : ∀ U ∈ 𝒰', IsOpen U := fun U hU ↦ h𝒰_open U hU.1
    have h𝒰'_cov : ((fun U : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' U) '' 𝒰') ∈
        omegaKappaCoversAll κ X := by
      refine (mem_omegaKappaCoversAll_iff).mpr
        ⟨by rintro _ ⟨U, hU, rfl⟩; exact (h𝒰'_open U hU).preimage continuous_subtype_val,
         (isKappaCover_iff).mpr ⟨?_, fun F hF ↦ ?_⟩⟩
      · rintro ⟨U, ⟨hU, hnall⟩, huniv⟩
        exact hnall ⟨hU, fun x hx ↦ Set.eq_univ_iff_forall.mp huniv ⟨x, hx⟩⟩
      · have hge : κ ≤ #{U ∈ 𝒰 | (Subtype.val '' F) ⊆ U} :=
          h𝒰_cont (Subtype.val '' F) (by rintro _ ⟨y, _, rfl⟩; exact y.2)
            (Cardinal.mk_image_le.trans_lt hF)
        have hne : ({U ∈ 𝒰 | (Subtype.val '' F) ⊆ U} \ B_all).Nonempty := by
          by_contra hemp
          have hsub : {U ∈ 𝒰 | (Subtype.val '' F) ⊆ U} ⊆ B_all := fun U hU ↦ by
            by_contra hnB; exact hemp ⟨U, hU, hnB⟩
          exact hge.not_gt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hB)
        obtain ⟨U, ⟨hU, hFU⟩, hnB⟩ := hne
        exact ⟨(Subtype.val : X → _) ⁻¹' U, ⟨U, ⟨hU, hnB⟩, rfl⟩,
          fun y hy ↦ hFU ⟨y, hy, rfl⟩⟩
    obtain ⟨a, U, haY, hU_mem', htrace_inj, hU_gam, hU_tail⟩ :=
      exists_gammaKappa_subfamily_of_unbounded hκ hQ hXcard h𝒰'_open h𝒰'_cov hY hunb
    have hU_inj : Injective U := fun α₁ α₂ h ↦ htrace_inj (congrArg _ h)
    refine ⟨a, U, haY, fun α ↦ (hU_mem' α).1, hU_inj, fun x hxX ↦ ?_, hU_tail⟩
    let ψ : {α : κ.ord.ToType | x ∉ U α} →
        {W ∈ (fun V : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V) '' Set.range U |
          (⟨x, hxX⟩ : X) ∉ W} :=
      fun α ↦ ⟨(Subtype.val : X → _) ⁻¹' U α.1, ⟨U α.1, Set.mem_range_self α.1, rfl⟩, α.2⟩
    have hψ_inj : Injective ψ := fun α₁ α₂ h ↦
      Subtype.ext (htrace_inj (congrArg (fun p :
        {W ∈ (fun V : Set (KappaPowerset κ) ↦ (Subtype.val : X → _) ⁻¹' V) '' Set.range U |
          (⟨x, hxX⟩ : X) ∉ W} ↦ p.1) h))
    exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt
      ((isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp hU_gam).2).2 ⟨x, hxX⟩)
  · have hB_sub : B_all ⊆ 𝒰 := fun _ h ↦ h.1
    have hB_eq : #B_all = κ :=
      le_antisymm ((Cardinal.mk_le_mk_of_subset hB_sub).trans h𝒰_le) (not_lt.mp hB)
    obtain ⟨b, V, hb_norm, _, hV_inj, hV_mem, hV_disj⟩ :=
      galvinMiller_of_gammaKappaCover hκ (fun U (hU : U ∈ B_all) ↦ h𝒰_open U hU.1) hB_eq
        fun q hq ↦ by
          have hemp : {U ∈ B_all | q ∉ U} = ∅ := by
            ext U; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, hXU⟩, hnq⟩; exact hnq (hXU (hQ hq))
          rw [hemp, Cardinal.mk_eq_zero]; exact hκ.pos
    obtain ⟨a, haY, hC_card⟩ :=
      exists_card_disjoint_Ico_eq_of_not_isBoundedLargeSubsets hκ.isRegular hY hunb
        hb_norm.strictMono
    have hC_large :
        {γ : κ.ord.ToType | Disjoint a (Set.Ico (b γ) (b (Order.succ γ)))} ∈
          Cardinal.largeSubsets κ := Cardinal.mem_largeSubsets_iff.mpr hC_card
    let c := Cardinal.enumLarge hκ.isRegular hC_large
    let U : κ.ord.ToType → Set (KappaPowerset κ) := fun α ↦ V (c α)
    refine ⟨a, U, haY, fun α ↦ (hV_mem (c α)).1,
      hV_inj.comp (Cardinal.strictMono_enumLarge hκ.isRegular hC_large).injective,
      fun x hxX ↦ ?_, fun x α hxa ξ hαξ ↦ ?_⟩
    · have hemp : {α : κ.ord.ToType | x ∉ U α} = ∅ := by
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact (hV_mem (c α)).2 hxX
      rw [hemp, Cardinal.mk_eq_zero]; exact hκ.pos
    · have hc_mem : Disjoint a (Set.Ico (b (c ξ)) (b (Order.succ (c ξ)))) :=
        Cardinal.enumLarge_mem hκ.isRegular hC_large ξ
      have hα_le : α ≤ b (c ξ) :=
        (hαξ.trans (Cardinal.id_le_enumLarge hκ.isRegular hC_large ξ)).trans
          (hb_norm.strictMono.id_le (c ξ))
      refine hV_disj x (c ξ) (Set.disjoint_left.mpr fun t htx htI ↦ ?_)
      exact Set.disjoint_left.mp hc_mem (hxa ⟨htx, Set.notMem_Iio.mpr (hα_le.trans htI.1)⟩) htI

private lemma isBoundedLargeSubsets_union (hκ : ℵ₀ ≤ κ) {X₁ X₂ : Set (Set κ.ord.ToType)}
    (h₁ : Cardinal.IsBoundedLargeSubsets κ X₁) (h₂ : Cardinal.IsBoundedLargeSubsets κ X₂) :
    Cardinal.IsBoundedLargeSubsets κ (X₁ ∪ X₂) := by
  have hpos : 0 < κ := aleph0_pos.trans_le hκ
  obtain ⟨hsub₁, b₁, hb₁⟩ := h₁
  obtain ⟨hsub₂, b₂, hb₂⟩ := h₂
  refine ⟨Set.union_subset hsub₁ hsub₂, fun α ↦ max (b₁ α) (b₂ α), fun a ha f hf hrf ↦ ?_⟩
  rcases ha with ha₁ | ha₂
  · exact Cardinal.leModSmall_trans hκ (hb₁ a ha₁ f hf hrf)
      (Cardinal.leModSmall_of_le hpos fun α ↦ le_max_left _ _)
  · exact Cardinal.leModSmall_trans hκ (hb₂ a ha₂ f hf hrf)
      (Cardinal.leModSmall_of_le hpos fun α ↦ le_max_right _ _)

private lemma exists_increasing_tower_gamma_matrix (hκ : κ.IsInaccessible)
    {x : (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType → Set κ.ord.ToType}
    (hx : Cardinal.IsKappaTowerSeq κ x)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x))
    (hp_eq_b : Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_le : #𝒰 ≤ κ)
    (h𝒰_cont : ∀ F : Set (KappaPowerset κ),
      F ⊆ (KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ → #F < κ →
      κ ≤ #{U ∈ 𝒰 | F ⊆ U}) :
    ∃ (γ : (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType)
      (γ_seq : κ.ord.ToType → (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType)
      (U_mat : κ.ord.ToType → κ.ord.ToType → Set (KappaPowerset κ)),
      (∀ β, γ_seq β < γ) ∧
      (∀ ν < γ, ∃ δ₀ : κ.ord.ToType, ∀ δ, δ₀ < δ →
        #{α : κ.ord.ToType | KappaPowerset.ofSet (x ν) ∉ U_mat δ α} < κ) ∧
      (∀ q ∈ smallSubsetsSpace κ, ∀ δ, #{α : κ.ord.ToType | q ∉ U_mat δ α} < κ) ∧
      (∀ β α, U_mat β α ∈ 𝒰) ∧ (∀ β, Injective (U_mat β)) ∧
      ∀ β (z : KappaPowerset κ) (α : κ.ord.ToType),
        z.toSet \ Set.Iio α ⊆ x (γ_seq β) → ∀ ξ, α ≤ ξ → z ∈ U_mat β ξ := by
  classical
  let P := Cardinal.kappaPseudoIntersectionNumber κ
  have hP_reg : P.IsRegular := by
    dsimp only [P]; rw [hp_eq_b]; exact (Cardinal.isRegular_kappaBoundingNumber hκ.isRegular).1
  have hκ_lt_P : κ < P := by
    dsimp only [P]; rw [hp_eq_b]; exact (Cardinal.isRegular_kappaBoundingNumber hκ.isRegular).2
  have : NoMaxOrder P.ord.ToType := Cardinal.noMaxOrder_ord_toType hP_reg
  have : Nonempty P.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hP_reg
  let := WellFoundedLT.toOrderBot P.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot P.ord.ToType
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ.isRegular
  let X' : Set (KappaPowerset κ) := (KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ
  let X_seg : P.ord.ToType → Set (KappaPowerset κ) := fun γ ↦
    (KappaPowerset.ofSet '' (x '' Set.Iio γ)) ∪ smallSubsetsSpace κ
  have hX_seg_card : ∀ γ : P.ord.ToType, #(X_seg γ) < P := fun γ ↦ by
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt
      (hκ.aleph0_lt.le.trans hκ_lt_P.le) ?_ ((mk_smallSubsetsSpace_eq hκ).trans_lt hκ_lt_P))
    exact (Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
      (Cardinal.mk_Iio_lt_ord_toType γ)
  have hX_seg_sub : ∀ γ : P.ord.ToType, X_seg γ ⊆ X' := fun γ ↦
    Set.union_subset_union_left _ (Set.image_mono (Set.image_subset_range x _))
  let Y_tail : P.ord.ToType → Set (Set κ.ord.ToType) := fun γ ↦ x '' Set.Ioi γ
  have hY_tail_large : ∀ γ, Y_tail γ ⊆ Cardinal.largeSubsets κ := fun _ _ ⟨α, _, hα⟩ ↦
    hα ▸ hx.1 α
  have hY_tail_unb : ∀ γ, ¬ Cardinal.IsBoundedLargeSubsets κ (Y_tail γ) := fun γ hbdd ↦ by
    have hbdd_init : Cardinal.IsBoundedLargeSubsets κ (x '' Set.Iic γ) := by
      by_contra hunb_i
      have hle : Cardinal.kappaBoundingNumber κ ≤ #(x '' Set.Iic γ) := by
        rw [Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ.isRegular]
        exact csInf_le' ⟨x '' Set.Iic γ, fun _ ⟨α, _, hα⟩ ↦ hα ▸ hx.1 α, rfl, hunb_i⟩
      exact (Cardinal.mk_image_le.trans_lt
        (Cardinal.mk_Iic_lt_of_isRegular hP_reg γ)).not_ge (hp_eq_b.trans_le hle)
    have hunion : Set.range x = (x '' Set.Iic γ) ∪ Y_tail γ := by
      ext s; simp only [Y_tail, Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_Iic,
        Set.mem_Ioi]
      exact ⟨fun ⟨α, hα⟩ ↦ (le_or_gt α γ).imp (fun h ↦ ⟨α, h, hα⟩) (fun h ↦ ⟨α, h, hα⟩),
        fun h ↦ h.elim (fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩) (fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩)⟩
    exact hunb (hunion ▸ isBoundedLargeSubsets_union hκ.aleph0_lt.le hbdd_init hbdd)
  let R := P.ord.ToType × (κ.ord.ToType → Set (KappaPowerset κ))
  let stepγ' : ∀ (β : κ.ord.ToType), (∀ ξ < β, R) → P.ord.ToType := fun β ih ↦
    sSup (Set.range fun ξ : Set.Iio β ↦ (ih ξ.1 ξ.2).1)
  have hstep_ex : ∀ (β : κ.ord.ToType) (ih : ∀ ξ < β, R),
      ∃ (γ_next : P.ord.ToType) (U_β : κ.ord.ToType → Set (KappaPowerset κ)),
        stepγ' β ih < γ_next ∧ (∀ α, U_β α ∈ 𝒰) ∧ Injective U_β ∧
        (∀ y ∈ X_seg (stepγ' β ih), #{α : κ.ord.ToType | y ∉ U_β α} < κ) ∧
        ∀ (z : KappaPowerset κ) (α : κ.ord.ToType),
          z.toSet \ Set.Iio α ⊆ x γ_next → ∀ ξ, α ≤ ξ → z ∈ U_β ξ := fun β ih ↦ by
    obtain ⟨a, U_β, ha_mem, hU_mem, hU_inj, hU_miss, hU_tail⟩ :=
      exists_ambient_gamma_seq_of_card_containing hκ Set.subset_union_right
        (hX_seg_card (stepγ' β ih)) h𝒰_open h𝒰_le
        (fun F hFsub hFlt ↦ h𝒰_cont F (hFsub.trans (hX_seg_sub _)) hFlt)
        (hY_tail_large (stepγ' β ih)) (hY_tail_unb (stepγ' β ih))
    obtain ⟨γ_next, hlt_next, rfl⟩ := ha_mem
    exact ⟨γ_next, U_β, hlt_next, hU_mem, hU_inj, hU_miss, hU_tail⟩
  let recR : κ.ord.ToType → R := WellFoundedLT.fix fun β ih ↦
    ((hstep_ex β ih).choose, (hstep_ex β ih).choose_spec.choose)
  let γ_seq : κ.ord.ToType → P.ord.ToType := fun β ↦ (recR β).1
  let U_mat : κ.ord.ToType → κ.ord.ToType → Set (KappaPowerset κ) := fun β ↦ (recR β).2
  let γ'_seq : κ.ord.ToType → P.ord.ToType := fun β ↦ stepγ' β (fun ξ _ ↦ recR ξ)
  have hrec_spec : ∀ β : κ.ord.ToType,
      γ'_seq β < γ_seq β ∧ (∀ α, U_mat β α ∈ 𝒰) ∧ Injective (U_mat β) ∧
      (∀ y ∈ X_seg (γ'_seq β), #{α : κ.ord.ToType | y ∉ U_mat β α} < κ) ∧
      ∀ (z : KappaPowerset κ) (α : κ.ord.ToType),
        z.toSet \ Set.Iio α ⊆ x (γ_seq β) → ∀ ξ, α ≤ ξ → z ∈ U_mat β ξ := fun β ↦ by
    have heq : recR β = ((hstep_ex β (fun ξ _ ↦ recR ξ)).choose,
        (hstep_ex β (fun ξ _ ↦ recR ξ)).choose_spec.choose) :=
      WellFoundedLT.fix_eq _ β
    rw [show γ_seq β = _ from congrArg Prod.fst heq, show U_mat β = _ from congrArg Prod.snd heq]
    exact (hstep_ex β (fun ξ _ ↦ recR ξ)).choose_spec.choose_spec
  have hle_γ' : ∀ {ξ β : κ.ord.ToType}, ξ < β → γ_seq ξ ≤ γ'_seq β := fun {ξ β} hξβ ↦ by
    have hbdd_r : BddAbove (Set.range fun η : Set.Iio β ↦ γ_seq η.1) :=
      (Cardinal.bddAbove_iff_mk_lt_of_isRegular hP_reg).mpr
        (Cardinal.mk_range_le.trans_lt ((Cardinal.mk_Iio_lt_ord_toType β).trans hκ_lt_P))
    exact le_csSup hbdd_r ⟨⟨ξ, hξβ⟩, rfl⟩
  have hγ_mono : StrictMono γ_seq := fun ξ β hξβ ↦ (hle_γ' hξβ).trans_lt (hrec_spec β).1
  have hγ_bdd : BddAbove (Set.range γ_seq) :=
    (Cardinal.bddAbove_iff_mk_lt_of_isRegular hP_reg).mpr
      ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)).trans_lt hκ_lt_P)
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ.isRegular
  let γ : P.ord.ToType := sSup (Set.range γ_seq)
  refine ⟨γ, γ_seq, U_mat,
    fun β ↦ (hγ_mono (Order.lt_succ_of_not_isMax (not_isMax β))).trans_le
      (le_csSup hγ_bdd (Set.mem_range_self (Order.succ β))),
    fun ν hν ↦ ?_,
    fun q hq δ ↦ (hrec_spec δ).2.2.2.1 q (Or.inr hq),
    fun β ↦ (hrec_spec β).2.1,
    fun β ↦ (hrec_spec β).2.2.1,
    fun β ↦ (hrec_spec β).2.2.2.2⟩
  obtain ⟨_, ⟨δ₀, rfl⟩, hν_lt⟩ := (lt_csSup_iff hγ_bdd (Set.range_nonempty γ_seq)).mp hν
  exact ⟨δ₀, fun δ hδ ↦ (hrec_spec δ).2.2.2.1 _ (Or.inl ⟨x ν, ⟨ν, hν_lt.trans_le (hle_γ' hδ),
    rfl⟩, rfl⟩)⟩

/-- Main theorem of Section 6: for strongly inaccessible `κ` and any unbounded $\kappa$-tower
sequence `x : (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType → Set κ.ord.ToType`, the
subspace `(KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ` of `KappaPowerset κ` is a
$\gamma_\kappa$-space. -/
theorem isGammaKappaSpace_tower_union_smallSubsetsSpace (hκ : κ.IsInaccessible)
    {x : (Cardinal.kappaPseudoIntersectionNumber κ).ord.ToType → Set κ.ord.ToType}
    (hx : Cardinal.IsKappaTowerSeq κ x)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x)) :
    IsGammaKappaSpace κ
      ((KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  classical
  let P := Cardinal.kappaPseudoIntersectionNumber κ
  have hcard_le : #(Set.range x) ≤ P :=
    Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType P)
  have hb_le : Cardinal.kappaBoundingNumber κ ≤ #(Set.range x) := by
    rw [Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ.isRegular]
    exact csInf_le' ⟨Set.range x, hx.2.2.1.1, rfl, hunb⟩
  have hp_eq_b : P = Cardinal.kappaBoundingNumber κ :=
    le_antisymm
      ((Cardinal.kappaPseudoIntersectionNumber_le_kappaTowerNumber hκ.isRegular hκ.aleph0_lt).trans
        (Cardinal.kappaTowerNumber_le_kappaBoundingNumber hκ.isRegular hκ.aleph0_lt))
      (hb_le.trans hcard_le)
  have hκ_lt_P : κ < P :=
    hp_eq_b.symm ▸ (Cardinal.isRegular_kappaBoundingNumber hκ.isRegular).2
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ.isRegular
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ.isRegular
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let X' : Set (KappaPowerset κ) := (KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ
  refine (Topology.isGammaKappaSpace_iff_omegaKappaCovers hκ X').mpr fun 𝒰_sub h𝒰_sub ↦ ?_
  have h𝒰_all : 𝒰_sub ∈ omegaKappaCoversAll κ X' := (mem_omegaKappaCovers_iff.mp h𝒰_sub).1
  have h𝒰_card : #𝒰_sub = κ := (mem_omegaKappaCovers_iff.mp h𝒰_sub).2
  have hlift : ∀ W : 𝒰_sub, ∃ U : Set (KappaPowerset κ),
      IsOpen U ∧ (Subtype.val : X' → KappaPowerset κ) ⁻¹' U = W.1 := fun W ↦
    isOpen_induced_iff.mp ((mem_omegaKappaCoversAll_iff.mp h𝒰_all).1 W.1 W.2)
  choose liftW hliftW_open hliftW_eq using hlift
  have hliftW_inj : Injective liftW := fun W₁ W₂ heq ↦ Subtype.ext <| by
    rw [← hliftW_eq W₁, ← hliftW_eq W₂, heq]
  let 𝒰 : Set (Set (KappaPowerset κ)) := Set.range liftW
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by rintro _ ⟨W, rfl⟩; exact hliftW_open W
  have h𝒰_le : #𝒰 ≤ κ := Cardinal.mk_range_le.trans_eq h𝒰_card
  have h𝒰_cont : ∀ F : Set (KappaPowerset κ), F ⊆ X' → #F < κ → κ ≤ #{U ∈ 𝒰 | F ⊆ U} :=
    fun F hFX' hF ↦ by
      let F' : Set X' := {y : X' | y.1 ∈ F}
      have hF'_lt : #F' < κ := by
        let eF : F' → F := fun y ↦ ⟨y.1.1, y.2⟩
        have heF : Injective eF := fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun p : F ↦ p.1) h))
        exact (Cardinal.mk_le_of_injective heF).trans_lt hF
      have hge := ((mem_omegaKappaCoversAll_iff.mp h𝒰_all).2).card_containing_ge
        hκ.isRegular hF'_lt
      let ψ : {W ∈ 𝒰_sub | F' ⊆ W} → {U ∈ 𝒰 | F ⊆ U} := fun W ↦
        ⟨liftW ⟨W.1, W.2.1⟩, Set.mem_range_self _, fun z hzF ↦ by
          have hzW : (⟨z, hFX' hzF⟩ : X') ∈ W.1 := W.2.2 hzF
          rwa [← hliftW_eq ⟨W.1, W.2.1⟩] at hzW⟩
      have hψ_inj : Injective ψ := fun W₁ W₂ h ↦ Subtype.ext <|
        congrArg (fun p : 𝒰_sub ↦ p.1)
          (hliftW_inj (congrArg (fun p : {U ∈ 𝒰 | F ⊆ U} ↦ p.1) h))
      exact hge.trans (Cardinal.mk_le_of_injective hψ_inj)
  obtain ⟨γ, γ_seq, U_mat, hγ_lt, hν_ev, hq_ev, hU_mem, hU_inj, hU_tail⟩ :=
    exists_increasing_tower_gamma_matrix hκ hx hunb hp_eq_b h𝒰_open h𝒰_le h𝒰_cont
  let X_seg_γ : Set (KappaPowerset κ) :=
    (KappaPowerset.ofSet '' (x '' Set.Iio γ)) ∪ smallSubsetsSpace κ
  have hX_seg_card : #X_seg_γ < P := by
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt
      (hκ.aleph0_lt.le.trans hκ_lt_P.le) ?_ ((mk_smallSubsetsSpace_eq hκ).trans_lt hκ_lt_P))
    exact (Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
      (Cardinal.mk_Iio_lt_ord_toType γ)
  have hex_g₀ : ∀ β : κ.ord.ToType, ∃ α : κ.ord.ToType, x γ \ Set.Iio α ⊆ x (γ_seq β) :=
    fun β ↦ (Cardinal.subsetModSmall_iff_exists_sdiff_Iio hκ.isRegular).mp
      (hx.2.1 (γ_seq β) γ (hγ_lt β))
  choose g₀ hg₀ using hex_g₀
  obtain ⟨g, hg_mono, hg_ge⟩ := Cardinal.exists_strictMono_ge hκ.isRegular g₀
  have hg_sub : ∀ β : κ.ord.ToType, x γ \ Set.Iio (g β) ⊆ x (γ_seq β) := fun β t ⟨htx, hnt⟩ ↦
    hg₀ β ⟨htx, fun hlt ↦ hnt (hlt.trans_le (hg_ge β))⟩
  have hseg_ev : ∀ y : X_seg_γ, ∃ δ₀ : κ.ord.ToType, ∀ δ, δ₀ < δ →
      ∃ ξ₀ : κ.ord.ToType, ∀ ξ, ξ₀ ≤ ξ → y.1 ∈ U_mat δ ξ := fun y ↦ by
    have hy_ev : ∃ δ₀ : κ.ord.ToType, ∀ δ, δ₀ < δ → #{α | y.1 ∉ U_mat δ α} < κ := by
      rcases y.2 with ⟨_, ⟨ν, hν, rfl⟩, hy_eq⟩ | hq
      · obtain ⟨δ₀, hδ₀⟩ := hν_ev ν hν
        exact ⟨δ₀, fun δ hδ ↦ hy_eq ▸ hδ₀ δ hδ⟩
      · exact ⟨⊥, fun δ _ ↦ hq_ev y.1 hq δ⟩
    obtain ⟨δ₀, hδ₀⟩ := hy_ev
    refine ⟨δ₀, fun δ hδ ↦ ?_⟩
    obtain ⟨μ, hμ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ.isRegular).mpr (hδ₀ δ hδ)
    exact ⟨Order.succ μ, fun ξ hξ ↦ by_contra fun hnot ↦
      ((Order.lt_succ_of_not_isMax (not_isMax μ)).trans_le hξ).not_ge (hμ hnot)⟩
  choose δ₀ hδ₀ using hseg_ev
  let f_seg : X_seg_γ → κ.ord.ToType → κ.ord.ToType := fun y δ ↦
    if h : δ₀ y < δ then (hδ₀ y δ h).choose else ⊥
  let F_funs : Set (κ.ord.ToType → κ.ord.ToType) := insert g (Set.range f_seg)
  have hF_card : #F_funs < Cardinal.kappaBoundingNumber κ := by
    rw [← hp_eq_b]
    refine Cardinal.mk_insert_le.trans_lt ?_
    refine Cardinal.add_lt_of_lt (hκ.aleph0_lt.le.trans hκ_lt_P.le)
      (Cardinal.mk_range_le.trans_lt hX_seg_card) ?_
    exact (one_lt_aleph0.trans hκ.aleph0_lt).trans hκ_lt_P
  obtain ⟨h₀, hh₀⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber hF_card
  have hstep_h : ∀ (β : κ.ord.ToType) (ih : ∀ δ < β, κ.ord.ToType),
      ∃ ξ : κ.ord.ToType, h₀ β ≤ ξ ∧ ∀ δ (hδ : δ < β), U_mat β ξ ≠ U_mat δ (ih δ hδ) :=
    fun β ih ↦ by
      let Forb : Set (Set (KappaPowerset κ)) :=
        Set.range fun δ : Set.Iio β ↦ U_mat δ.1 (ih δ.1 δ.2)
      have hIci_card : #(Set.Ici (h₀ β)) = κ :=
        (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ.isRegular).mp fun t ↦
          ⟨max t (h₀ β), Set.mem_Ici.mpr (le_max_right _ _), le_max_left _ _⟩
      have himg_card : #(U_mat β '' Set.Ici (h₀ β)) = κ := by
        rw [Cardinal.mk_image_eq (hU_inj β), hIci_card]
      have hne_diff : ((U_mat β '' Set.Ici (h₀ β)) \ Forb).Nonempty := by
        by_contra hemp
        have hsub : U_mat β '' Set.Ici (h₀ β) ⊆ Forb := fun U hU ↦ by
          by_contra hnF; exact hemp ⟨U, hU, hnF⟩
        exact himg_card.not_lt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt
          (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType β)))
      obtain ⟨_, ⟨ξ, hξ_ge, rfl⟩, hnForb⟩ := hne_diff
      exact ⟨ξ, hξ_ge, fun δ hδ heq ↦ hnForb ⟨⟨δ, hδ⟩, heq.symm⟩⟩
  let h : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix fun β ih ↦ (hstep_h β ih).choose
  have hh_spec : ∀ β, h₀ β ≤ h β ∧ ∀ δ < β, U_mat β (h β) ≠ U_mat δ (h δ) := fun β ↦ by
    rw [show h β = (hstep_h β (fun δ _ ↦ h δ)).choose from WellFoundedLT.fix_eq _ β]
    exact (hstep_h β (fun δ _ ↦ h δ)).choose_spec
  have hU_diag_inj : Injective (fun β ↦ U_mat β (h β)) := fun β₁ β₂ heq ↦ by
    rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
    · exact False.elim ((hh_spec β₂).2 β₁ hlt heq.symm)
    · rfl
    · exact False.elim ((hh_spec β₁).2 β₂ hgt heq)
  let u : κ.ord.ToType → Set X' := fun β ↦
    (Subtype.val : X' → KappaPowerset κ) ⁻¹' U_mat β (h β)
  have hu_mem : ∀ β, u β ∈ 𝒰_sub := fun β ↦ by
    obtain ⟨W, hW⟩ := hU_mem β (h β)
    have heq : u β = W.1 := by dsimp only [u]; rw [← hW, hliftW_eq W]
    exact heq ▸ W.2
  have hu_inj : Injective u := fun β₁ β₂ heq ↦ by
    obtain ⟨W₁, hW₁⟩ := hU_mem β₁ (h β₁)
    obtain ⟨W₂, hW₂⟩ := hU_mem β₂ (h β₂)
    have hu₁ : u β₁ = W₁.1 := by dsimp only [u]; rw [← hW₁, hliftW_eq W₁]
    have hu₂ : u β₂ = W₂.1 := by dsimp only [u]; rw [← hW₂, hliftW_eq W₂]
    have hWW : W₁ = W₂ := Subtype.ext (hu₁.symm.trans (heq.trans hu₂))
    exact hU_diag_inj (hW₁.symm.trans ((congrArg liftW hWW).trans hW₂))
  have hmiss_all : ∀ y : X', #{β : κ.ord.ToType | y ∉ u β} < κ := fun y ↦ by
    by_cases hy : y.1 ∈ X_seg_γ
    · let y' : X_seg_γ := ⟨y.1, hy⟩
      have hle_f : Cardinal.LeModSmall κ (f_seg y') h :=
        Cardinal.leModSmall_trans hκ.aleph0_lt.le
          (hh₀ _ (Set.mem_insert_of_mem _ (Set.mem_range_self y')))
          (Cardinal.leModSmall_of_le hκ.pos fun β ↦ (hh_spec β).1)
      have hsub : {β : κ.ord.ToType | y ∉ u β} ⊆
          Set.Iic (δ₀ y') ∪ {β : κ.ord.ToType | h β < f_seg y' β} := fun β hnot ↦ by
        by_cases hle_δ : β ≤ δ₀ y'
        · exact Or.inl hle_δ
        · refine Or.inr (show h β < f_seg y' β from ?_)
          have hgt : δ₀ y' < β := not_le.mp hle_δ
          by_contra! hge
          have hf_eq : f_seg y' β = (hδ₀ y' β hgt).choose := by simp [f_seg, hgt]
          exact hnot ((hδ₀ y' β hgt).choose_spec (h β) (hf_eq ▸ hge))
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
          (Cardinal.mk_Iic_lt_of_isRegular hκ.isRegular _)
          (Cardinal.leModSmall_iff.mp hle_f)))
    · have hy_tail : ∃ α : P.ord.ToType, γ ≤ α ∧ y.1 = KappaPowerset.ofSet (x α) := by
        rcases y.2 with ⟨_, ⟨α, rfl⟩, heq⟩ | hq
        · refine ⟨α, not_lt.mp fun hlt ↦ hy (Or.inl ⟨x α, ⟨α, hlt, rfl⟩, heq⟩), heq.symm⟩
        · exact False.elim (hy (Or.inr hq))
      obtain ⟨α, hγα, hy_eq⟩ := hy_tail
      have hex_η : ∃ η₀ : κ.ord.ToType, x α \ Set.Iio η₀ ⊆ x γ := by
        rcases eq_or_lt_of_le hγα with rfl | hlt
        · exact ⟨⊥, Set.sdiff_subset⟩
        · exact (Cardinal.subsetModSmall_iff_exists_sdiff_Iio hκ.isRegular).mp
            (hx.2.1 γ α hlt)
      obtain ⟨η₀, hη₀⟩ := hex_η
      have hle_g : Cardinal.LeModSmall κ g h :=
        Cardinal.leModSmall_trans hκ.aleph0_lt.le (hh₀ g (Set.mem_insert _ _))
          (Cardinal.leModSmall_of_le hκ.pos fun β ↦ (hh_spec β).1)
      have hsub : {β : κ.ord.ToType | y ∉ u β} ⊆
          Set.Iio η₀ ∪ {β : κ.ord.ToType | h β < g β} := fun β hnot ↦ by
        by_cases hlt_η : β < η₀
        · exact Or.inl hlt_η
        · refine Or.inr (show h β < g β from ?_)
          have hge_η : η₀ ≤ β := not_lt.mp hlt_η
          by_contra! hge_g
          have hsub_β : y.1.toSet \ Set.Iio (g β) ⊆ x (γ_seq β) := by
            rw [hy_eq, KappaPowerset.toSet_ofSet]
            intro t ⟨htx, hnt⟩
            have htg : t ∈ x γ :=
              hη₀ ⟨htx, fun hlt ↦ hnt (hlt.trans_le (hge_η.trans (hg_mono.id_le β)))⟩
            exact hg_sub β ⟨htg, hnt⟩
          exact hnot (hU_tail β y.1 (g β) hsub_β (h β) hge_g)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
          (Cardinal.mk_Iio_lt_ord_toType η₀) (Cardinal.leModSmall_iff.mp hle_g)))
  refine ⟨Set.range u, Set.range_subset_iff.mpr hu_mem, (mem_gammaKappaCovers_iff).mpr
    ⟨by rintro _ ⟨β, rfl⟩; exact (mem_omegaKappaCoversAll_iff.mp h𝒰_all).1 _ (hu_mem β),
     (isGammaKappaCover_iff).mpr ⟨by rw [Cardinal.mk_range_eq u hu_inj, Cardinal.mk_ord_toType],
      fun y ↦ ?_⟩⟩⟩
  have hsub : {W ∈ Set.range u | y ∉ W} ⊆ u '' {β : κ.ord.ToType | y ∉ u β} := by
    rintro _ ⟨⟨β, rfl⟩, hy⟩; exact ⟨β, hy, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    (Cardinal.mk_image_le.trans_lt (hmiss_all y))

/-- Whenever `Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ` for a
strongly inaccessible cardinal `κ`, there exists an unbounded $\kappa$-tower `X` of cardinality
`Cardinal.kappaPseudoIntersectionNumber κ` such that
`(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` is a $\gamma_\kappa$-space. -/
theorem exists_gammaKappaSpace_tower_of_p_eq_b (hκ : κ.IsInaccessible)
    (heq : Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ) :
    ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaPseudoIntersectionNumber κ ∧
      IsGammaKappaSpace κ
        ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  obtain ⟨x, _, hseq, hunb, hcard⟩ :=
    exists_unbounded_kappaTowerSeq_of_p_eq_b hκ.isRegular hκ.aleph0_lt heq
  exact ⟨Set.range x, ⟨⟨_, x, rfl, hseq⟩, hunb⟩, hcard,
    isGammaKappaSpace_tower_union_smallSubsetsSpace hκ hseq hunb⟩

end MainGammaTheorem

end Papers.arxiv_2606_16937
