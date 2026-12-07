module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.Formulations

/-!
# Strong Capacity and Line-Activation Inequalities for `CGN` and `DPTN`

Formalizes Section 5.2.1 of *Line Planning at Scale: Models, Methods, and Insights*
(`arXiv:2606.24386`): disaggregated strong capacity and strong line-activation valid inequalities
for both the change-and-go network (`CGN`) and direction-expanded PTN (`DPTN`), trimming theorems
showing exact preservation of `cgnOptVal` and `dptnOptVal`, and a concrete LP-relaxation
strengthening witness.

## Main declarations

- **Strong `CGN` inequalities (`eq:strong-inequality`, `eq:strong-inequality-activation`)**:
  `IsStrongCapacityInequality`, `isStrongCapacityInequality_def`,
  `isStrongCapacityInequality_iff`, `IsStrongActivationInequality`,
  `isStrongActivationInequality_def`, `isStrongActivationInequality_iff`.
- **Strong `DPTN` inequalities**: `IsDPTNStrongCapacityInequality`,
  `isDPTNStrongCapacityInequality_def`, `isDPTNStrongCapacityInequality_iff`,
  `IsDPTNStrongActivationInequality`, `isDPTNStrongActivationInequality_def`,
  `isDPTNStrongActivationInequality_iff`.
- **Validity, demand trimming, and optimality preservation**:
  `IsCGNFeasible.isStrongCapacityInequality`, `IsCGNFeasible.isStrongActivationInequality`,
  `exists_trimmed_isCGNFeasible_strongInequalities`,
  `IsDPTNFeasible.isDPTNStrongCapacityInequality`,
  `IsDPTNFeasible.isDPTNStrongActivationInequality`,
  `exists_trimmed_isDPTNFeasible_strongInequalities`, `cgnOptVal_eq_with_strongInequalities`,
  `dptnOptVal_eq_with_strongInequalities`.
- **LP-relaxation strengthening witness**: `exists_nontrivial_strongInequality_lp_gap`.

## Source correspondence

- `Sections/5Solution.tex` (Section 5.2.1, `eq:strong-inequality` and
  `eq:strong-inequality-activation`): `IsStrongCapacityInequality`–
  `exists_nontrivial_strongInequality_lp_gap`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Section 5.2.1: Strong Capacity and Line-Activation Inequalities -/

section StrongInequalities

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Strong (disaggregated) capacity inequality (`eq:strong-inequality`) on the CGN:
for every OD pair `k` and running arc `a ∈ \mathcal{A}^R` of line `ℓ`,
`∑_{p ∈ \mathcal{P}_k(a)} x_{k,p} ≤ v_k y_ℓ`. -/
def IsStrongCapacityInequality [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) : Prop := by
  classical
  exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
    CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
      ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
        inst.demand k * y ℓ

lemma isStrongCapacityInequality_def [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) : IsStrongCapacityInequality inst x y = (by
      classical
      exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
        CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.demand k * y ℓ) := rfl

@[simp, grind =]
lemma isStrongCapacityInequality_iff [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (y : L → ℝ) : IsStrongCapacityInequality inst x y ↔ (by
      classical
      exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
        CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.demand k * y ℓ) := Iff.rfl

/-- Strong line-activation inequality (`eq:strong-inequality-activation`) on the CGN:
for every OD pair `k` and running arc `a ∈ \mathcal{A}^R` of line `ℓ`,
`∑_{p ∈ \mathcal{P}_k(a)} x_{k,p} ≤ v_k z_ℓ`. -/
def IsStrongActivationInequality [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (z : L → ℝ) : Prop := by
  classical
  exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
    CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
      ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
        inst.demand k * z ℓ

lemma isStrongActivationInequality_def [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (z : L → ℝ) : IsStrongActivationInequality inst x z = (by
      classical
      exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
        CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.demand k * z ℓ) := rfl

@[simp, grind =]
lemma isStrongActivationInequality_iff [Finite S] [Finite L]
    (x : ∀ k : OD, CGNRoute inst k → ℝ) (z : L → ℝ) : IsStrongActivationInequality inst x z ↔ (by
      classical
      exact ∀ (k : OD) (a : Σ u v : CGNVertex inst, CGNHom inst u v),
        CGNHom.isRunning a.2.2 → ∀ ℓ : L, CGNHom.arcLine a.2.2 = some ℓ →
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤
            inst.demand k * z ℓ) := Iff.rfl

/-- Strong capacity inequality for `DPTN`: on every running or dwelling arc `a ∈ \mathcal{E}^{RD}`,
each OD pair's flow is bounded by `v_k ∑_{ℓ ∈ \mathcal{L}(a)} y_ℓ`. -/
def IsDPTNStrongCapacityInequality [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) : Prop := by
  classical
  exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
    ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
      x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, y ℓ

lemma isDPTNStrongCapacityInequality_def [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) :
    IsDPTNStrongCapacityInequality inst x y = (by
      classical
      exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
          x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, y ℓ) := rfl

@[simp, grind =]
lemma isDPTNStrongCapacityInequality_iff [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (y : L → ℝ) :
    IsDPTNStrongCapacityInequality inst x y ↔ (by
      classical
      exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
          x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, y ℓ) := Iff.rfl

/-- Strong line-activation inequality for `DPTN`: on every running or dwelling arc
`a ∈ \mathcal{E}^{RD}`, each OD pair's flow is bounded by `v_k ∑_{ℓ ∈ \mathcal{L}(a)} z_ℓ`. -/
def IsDPTNStrongActivationInequality [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (z : L → ℝ) : Prop := by
  classical
  exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
    ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
      x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, z ℓ

lemma isDPTNStrongActivationInequality_def [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (z : L → ℝ) :
    IsDPTNStrongActivationInequality inst x z = (by
      classical
      exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
          x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, z ℓ) := rfl

@[simp, grind =]
lemma isDPTNStrongActivationInequality_iff [Finite S] [Fintype L]
    (x : ∀ k : OD, DPTNRoute inst k → ℝ) (z : L → ℝ) :
    IsDPTNStrongActivationInequality inst x z ↔ (by
      classical
      exact ∀ (k : OD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v), DPTNHom.isRD a.2.2 →
        ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows),
          x k q ≤ inst.demand k * ∑ ℓ ∈ dptnLines inst a.2.2, z ℓ) := Iff.rfl

private lemma arc_filter_sum_eq_zero_of_univ_le_zero {OD : Type*} [Fintype OD]
    {R : OD → Type*} {S : ∀ k, Finset (R k)} {x : ∀ k, R k → ℝ} (hx : ∀ k r, 0 ≤ x k r)
    {P : ∀ k, R k → Prop} {dec0 : ∀ k, DecidablePred (P k)} {k : OD}
    {dec1 : DecidablePred (P k)}
    (hsum : ∑ k' : OD, ∑ r ∈ @Finset.filter _ (P k') (dec0 k') (S k'), x k' r ≤ 0) :
    ∑ r ∈ @Finset.filter _ (P k) dec1 (S k), x k r = 0 := by
  obtain rfl := Subsingleton.elim (dec0 k) dec1
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun k' ↦ ∑ r ∈ @Finset.filter _ (P k') (dec0 k') (S k'), x k' r)
    (fun k' _ ↦ Finset.sum_nonneg fun r _ ↦ hx k' r) (Finset.mem_univ k)
  exact le_antisymm (hsingle.trans hsum) (Finset.sum_nonneg fun r _ ↦ hx k r)

private lemma filter_sum_le_demand {R : Type*} (s : Finset R) {x : R → ℝ}
    (hx : ∀ r, 0 ≤ x r) {P : R → Prop} {dec : DecidablePred P} {d : ℝ}
    (hdem : ∑ r ∈ s, x r ≤ d) : ∑ r ∈ @Finset.filter _ P dec s, x r ≤ d :=
  (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hr ↦ (Finset.mem_filter.mp hr).1)
    fun r _ _ ↦ hx r).trans hdem

private lemma proportional_trim_od {OD : Type*} [Fintype OD] {R : OD → Type*}
    (S : ∀ k, Finset (R k)) (x : ∀ k, R k → ℝ) (hx : ∀ k r, 0 ≤ x k r) (u : OD → ℝ)
    (hu : ∀ k, 0 ≤ u k) (d : OD → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hdem : ∀ k, d k ≤ ∑ r ∈ S k, x k r + u k) (t : ∀ k, R k → ℝ) (ht : ∀ k r, 0 ≤ t k r)
    (pen : OD → ℝ) :
    let scale : OD → ℝ := fun k ↦ if ∑ r ∈ S k, x k r ≤ d k then 1 else d k / ∑ r ∈ S k, x k r
    let x' : ∀ k, R k → ℝ := fun k r ↦ scale k * x k r
    (∀ k r, 0 ≤ x' k r) ∧ (∀ k r, x' k r ≤ x k r) ∧ (∀ k, ∑ r ∈ S k, x' k r ≤ d k) ∧
      (∀ k, d k ≤ ∑ r ∈ S k, x' k r + u k) ∧
      ∑ k, ∑ r ∈ S k, t k r * x' k r + ∑ k, pen k * u k ≤
        ∑ k, ∑ r ∈ S k, t k r * x k r + ∑ k, pen k * u k := by
  classical
  intro scale x'
  have hsc : ∀ k, (0 ≤ scale k ∧ scale k ≤ 1) ∧ ∑ r ∈ S k, x' k r = min (d k) (∑ r ∈ S k, x k r) :=
    fun k ↦ by
    dsimp only [scale, x']; rw [← Finset.mul_sum]; split_ifs with h
    · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [one_mul, min_eq_right h]⟩
    · have hpos : 0 < ∑ r ∈ S k, x k r := lt_of_le_of_lt (hd k) (lt_of_not_ge h)
      exact ⟨⟨div_nonneg (hd k) hpos.le, (div_le_one hpos).mpr (le_of_not_ge h)⟩,
        by rw [div_mul_cancel₀ _ hpos.ne', min_eq_left (le_of_not_ge h)]⟩
  have h0 : ∀ k r, 0 ≤ x' k r := fun k r ↦ mul_nonneg (hsc k).1.1 (hx k r)
  have hle : ∀ k r, x' k r ≤ x k r := fun k r ↦ mul_le_of_le_one_left (hx k r) (hsc k).1.2
  refine ⟨h0, hle, fun k ↦ (hsc k).2 ▸ min_le_left _ _, fun k ↦ ?_, add_le_add
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (hle k r) (ht k r)) le_rfl⟩
  rw [(hsc k).2]; rcases le_total (∑ r ∈ S k, x k r) (d k) with h | h <;>
    [rw [min_eq_right h]; rw [min_eq_left h]] <;>
    [exact hdem k; exact le_add_of_nonneg_right (hu k)]

/-- Every feasible `CGN` solution without over-routed OD demand (`∑ x_p ≤ v_k`) satisfies the
strong capacity inequalities (`eq:strong-inequality`). -/
theorem IsCGNFeasible.isStrongCapacityInequality {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsCGNFeasible inst x u y z)
    (hdem : ∀ k : OD, ∑ p ∈ cgnRouteFinset inst k, x k p ≤ inst.demand k) :
    IsStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) := by
  intro k a ha ℓ hline; dsimp only
  rcases Nat.eq_zero_or_pos (y ℓ) with hy0 | hypos
  · have hcap := hfeas.1.2.2.2 a ha ℓ hline; rw [hy0, Nat.cast_zero, mul_zero] at hcap ⊢
    exact le_of_eq (arc_filter_sum_eq_zero_of_univ_le_zero hfeas.1.1 hcap)
  · refine (filter_sum_le_demand (cgnRouteFinset inst k) (hfeas.1.1 k) (hdem k)).trans ?_
    have hy1 : (1 : ℝ) ≤ (y ℓ : ℝ) := by exact_mod_cast hypos
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (inst.demand_nonneg k)

/-- Every feasible `CGN` solution without over-routed OD demand (`∑ x_p ≤ v_k`) satisfies the
strong line-activation inequalities (`eq:strong-inequality-activation`). -/
theorem IsCGNFeasible.isStrongActivationInequality {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsCGNFeasible inst x u y z)
    (hdem : ∀ k : OD, ∑ p ∈ cgnRouteFinset inst k, x k p ≤ inst.demand k) :
    IsStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) := by
  intro k a ha ℓ hline; dsimp only
  cases hz : z ℓ
  · have hcap := hfeas.1.2.2.2 a ha ℓ hline
    rw [hfeas.2.eq_zero_of_false hz, Nat.cast_zero, mul_zero] at hcap
    rw [boolIndicator_false, mul_zero]
    exact le_of_eq (arc_filter_sum_eq_zero_of_univ_le_zero hfeas.1.1 hcap)
  · rw [boolIndicator_true, mul_one]
    exact filter_sum_le_demand (cgnRouteFinset inst k) (hfeas.1.1 k) (hdem k)

/-- Trimming theorem for `CGN`: any `IsCGNFeasible` solution `(x, u, y, z)` can be trimmed to
`x' ≤ x` preserving `IsCGNFeasible`, without increasing `cgnObj`, and satisfying `∑ x' ≤ v_k`
together with both `IsStrongCapacityInequality` and `IsStrongActivationInequality`. -/
theorem exists_trimmed_isCGNFeasible_strongInequalities [DecidableEq S] [Fintype S] [Fintype L]
    [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsCGNFeasible inst x u y z) :
    ∃ x' : ∀ k : OD, CGNRoute inst k → ℝ,
      (∀ k p, 0 ≤ x' k p) ∧ (∀ k p, x' k p ≤ x k p) ∧
      IsCGNFeasible inst x' u y z ∧ cgnObj inst x' u ≤ cgnObj inst x u ∧
      (∀ k, ∑ p ∈ cgnRouteFinset inst k, x' k p ≤ inst.demand k) ∧
      IsStrongCapacityInequality inst x' (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsStrongActivationInequality inst x' (fun ℓ ↦ boolIndicator (z ℓ)) := by
  classical
  obtain ⟨hx0, hle, hdem', hsat', hobj⟩ := proportional_trim_od (fun k ↦ cgnRouteFinset inst k)
    x hfeas.1.1 u hfeas.1.2.1 inst.demand inst.demand_nonneg hfeas.1.2.2.1
    (fun _ p ↦ cgnRouteTime inst p) (fun _ p ↦ cgnRouteTime_nonneg inst p) inst.penalty
  have hfeas' : IsCGNFeasible inst _ u y z :=
    ⟨⟨hx0, hfeas.1.2.1, hsat', fun a ha ℓ hline ↦ (Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun p _ ↦ hle k p).trans (hfeas.1.2.2.2 a ha ℓ hline)⟩, hfeas.2⟩
  exact ⟨_, hx0, hle, hfeas', hobj, hdem', hfeas'.isStrongCapacityInequality hdem',
    hfeas'.isStrongActivationInequality hdem'⟩

/-- Every feasible `DPTN` solution without over-routed OD demand (`∑ x_q ≤ v_k`) satisfies the
DPTN strong capacity inequalities. -/
theorem IsDPTNFeasible.isDPTNStrongCapacityInequality {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsDPTNFeasible inst x u y z)
    (hdem : ∀ k : OD, ∑ q ∈ dptnRouteFinset inst k, x k q ≤ inst.demand k) :
    IsDPTNStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) := by
  intro k a ha; dsimp only
  rcases Nat.eq_zero_or_pos (∑ ℓ ∈ dptnLines inst a.2.2, y ℓ) with hsum0 | hsum_pos
  · have hy0 : ∀ ℓ ∈ dptnLines inst a.2.2, y ℓ = 0 := fun ℓ hℓ ↦
      (Finset.sum_eq_zero_iff.mp hsum0) ℓ hℓ
    have hcap := hfeas.2.2.2.1 a ha
    have hcap0 : ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * (y ℓ : ℝ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [hy0 ℓ hℓ]
    have hsumR : ∑ ℓ ∈ dptnLines inst a.2.2, (y ℓ : ℝ) = 0 := by exact_mod_cast hsum0
    rw [hcap0] at hcap; rw [hsumR, mul_zero]
    exact le_of_eq (arc_filter_sum_eq_zero_of_univ_le_zero hfeas.1 hcap)
  · refine (filter_sum_le_demand (dptnRouteFinset inst k) (hfeas.1 k) (hdem k)).trans ?_
    have h1 : (1 : ℝ) ≤ ∑ ℓ ∈ dptnLines inst a.2.2, (y ℓ : ℝ) := by exact_mod_cast hsum_pos
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (inst.demand_nonneg k)

/-- Every feasible `DPTN` solution without over-routed OD demand (`∑ x_q ≤ v_k`) satisfies the
DPTN strong line-activation inequalities. -/
theorem IsDPTNFeasible.isDPTNStrongActivationInequality {inst : LinePlanningInstance S L OD}
    [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsDPTNFeasible inst x u y z)
    (hdem : ∀ k : OD, ∑ q ∈ dptnRouteFinset inst k, x k q ≤ inst.demand k) :
    IsDPTNStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) := by
  intro k a ha; dsimp only
  by_cases hact : ∃ ℓ ∈ dptnLines inst a.2.2, z ℓ = true
  · obtain ⟨ℓ, hℓ, hz⟩ := hact
    have h1 : (1 : ℝ) ≤ ∑ ℓ' ∈ dptnLines inst a.2.2, boolIndicator (z ℓ') := by
      have hsingle := Finset.single_le_sum (fun ℓ' _ ↦ boolIndicator_nonneg (z ℓ')) hℓ
      rwa [hz, boolIndicator_true] at hsingle
    refine (filter_sum_le_demand (dptnRouteFinset inst k) (hfeas.1 k) (hdem k)).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (inst.demand_nonneg k)
  · have hcap := hfeas.2.2.2.1 a ha
    have hcap0 : ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * (y ℓ : ℝ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        simp [hfeas.2.2.2.2.eq_zero_of_false (Bool.eq_false_iff.mpr fun ht ↦ hact ⟨ℓ, hℓ, ht⟩)]
    have hzsum : ∑ ℓ ∈ dptnLines inst a.2.2, boolIndicator (z ℓ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        rw [Bool.eq_false_iff.mpr fun ht ↦ hact ⟨ℓ, hℓ, ht⟩, boolIndicator_false]
    rw [hcap0] at hcap; rw [hzsum, mul_zero]
    exact le_of_eq (arc_filter_sum_eq_zero_of_univ_le_zero hfeas.1 hcap)

/-- Trimming theorem for `DPTN`: any `IsDPTNFeasible` solution `(x, u, y, z)` can be trimmed to
`x' ≤ x` preserving `IsDPTNFeasible`, without increasing `dptnObj`, and satisfying `∑ x' ≤ v_k`
together with both DPTN strong capacity and strong activation inequalities. -/
theorem exists_trimmed_isDPTNFeasible_strongInequalities [DecidableEq S] [Fintype S] [Fintype L]
    [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hfeas : IsDPTNFeasible inst x u y z) :
    ∃ x' : ∀ k : OD, DPTNRoute inst k → ℝ,
      (∀ k q, 0 ≤ x' k q) ∧ (∀ k q, x' k q ≤ x k q) ∧
      IsDPTNFeasible inst x' u y z ∧ dptnObj inst x' u ≤ dptnObj inst x u ∧
      (∀ k, ∑ q ∈ dptnRouteFinset inst k, x' k q ≤ inst.demand k) ∧
      IsDPTNStrongCapacityInequality inst x' (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsDPTNStrongActivationInequality inst x' (fun ℓ ↦ boolIndicator (z ℓ)) := by
  classical
  obtain ⟨hx0, hle, hdem', hsat', hobj⟩ := proportional_trim_od (fun k ↦ dptnRouteFinset inst k)
    x hfeas.1 u hfeas.2.1 inst.demand inst.demand_nonneg hfeas.2.2.1
    (fun _ q ↦ dptnRouteTime inst q) (fun _ q ↦ dptnRouteTime_nonneg inst q) inst.penalty
  have hfeas' : IsDPTNFeasible inst _ u y z :=
    ⟨hx0, hfeas.2.1, hsat', fun a ha ↦ (Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun q _ ↦ hle k q).trans (hfeas.2.2.2.1 a ha), hfeas.2.2.2.2⟩
  exact ⟨_, hx0, hle, hfeas', hobj, hdem', hfeas'.isDPTNStrongCapacityInequality hdem',
    hfeas'.isDPTNStrongActivationInequality hdem'⟩

/-- Adding both the strong capacity (`eq:strong-inequality`) and strong line-activation
(`eq:strong-inequality-activation`) inequalities to `CGN` preserves the exact optimal objective
value `cgnOptVal inst`. -/
theorem cgnOptVal_eq_with_strongInequalities [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    sInf { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧
      IsStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = cgnObj inst x u } = cgnOptVal inst := by
  have hzero : IsCGNFeasible inst (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
    isCGNFeasible_zero inst
  have hdem0 : ∀ k : OD, ∑ p ∈ cgnRouteFinset inst k, (0 : ℝ) ≤ inst.demand k := fun k ↦ by
    simpa using inst.demand_nonneg k
  have hne : { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧
      IsStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = cgnObj inst x u }.Nonempty :=
    ⟨_, _, _, _, _, hzero, hzero.isStrongCapacityInequality hdem0,
      hzero.isStrongActivationInequality hdem0, rfl⟩
  have hbdd : BddBelow { obj | ∃ x u y z, IsCGNFeasible inst x u y z ∧
      IsStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = cgnObj inst x u } :=
    ⟨0, by rintro _ ⟨x, u, _, _, h, _, _, rfl⟩; exact cgnObj_nonneg inst h.1.1 h.1.2.1⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, _, _, _, _, hzero, rfl⟩ ?_
    rintro _ ⟨x, u, y, z, hfeas, rfl⟩
    obtain ⟨x', _, _, hfeas', hobj', _, hsc, hsa⟩ :=
      exists_trimmed_isCGNFeasible_strongInequalities inst hfeas
    exact (csInf_le hbdd ⟨x', u, y, z, hfeas', hsc, hsa, rfl⟩).trans hobj'
  · refine le_csInf hne ?_
    rintro _ ⟨x, u, y, z, hfeas, _, _, rfl⟩
    exact cgnOptVal_le_of_feasible inst hfeas

/-- Adding both the DPTN strong capacity and strong line-activation inequalities to `DPTN`
preserves the exact optimal objective value `dptnOptVal inst`. -/
theorem dptnOptVal_eq_with_strongInequalities [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    sInf { obj | ∃ x u y z, IsDPTNFeasible inst x u y z ∧
      IsDPTNStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsDPTNStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = dptnObj inst x u } = dptnOptVal inst := by
  have hzero : IsDPTNFeasible inst (fun _ _ ↦ 0) inst.demand (fun _ ↦ 0) (fun _ ↦ false) :=
    isDPTNFeasible_zero inst
  have hdem0 : ∀ k : OD, ∑ q ∈ dptnRouteFinset inst k, (0 : ℝ) ≤ inst.demand k := fun k ↦ by
    simpa using inst.demand_nonneg k
  have hne : { obj | ∃ x u y z, IsDPTNFeasible inst x u y z ∧
      IsDPTNStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsDPTNStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = dptnObj inst x u }.Nonempty :=
    ⟨_, _, _, _, _, hzero, hzero.isDPTNStrongCapacityInequality hdem0,
      hzero.isDPTNStrongActivationInequality hdem0, rfl⟩
  have hbdd : BddBelow { obj | ∃ x u y z, IsDPTNFeasible inst x u y z ∧
      IsDPTNStrongCapacityInequality inst x (fun ℓ ↦ (y ℓ : ℝ)) ∧
      IsDPTNStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (z ℓ)) ∧
      obj = dptnObj inst x u } :=
    ⟨0, by rintro _ ⟨x, u, _, _, h, _, _, rfl⟩; exact dptnObj_nonneg inst h.1 h.2.1⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, _, _, _, _, hzero, rfl⟩ ?_
    rintro _ ⟨x, u, y, z, hfeas, rfl⟩
    obtain ⟨x', _, _, hfeas', hobj', _, hsc, hsa⟩ :=
      exists_trimmed_isDPTNFeasible_strongInequalities inst hfeas
    exact (csInf_le hbdd ⟨x', u, y, z, hfeas', hsc, hsa, rfl⟩).trans hobj'
  · refine le_csInf hne ?_
    rintro _ ⟨x, u, y, z, hfeas, _, _, rfl⟩
    exact dptnOptVal_le_of_feasible inst hfeas

end StrongInequalities

section StrongInequalityWitness

private def twoStationPTN : SimpleGraph (Fin 2) where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelTwoStationPTN : DecidableRel twoStationPTN.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b))

/-- Non-degenerate 2-station (`Fin 2`), 1-line (`Unit`), 1-OD (`Unit`) LP-relaxation strengthening
and non-vacuity witness for `IsStrongCapacityInequality` and `IsStrongActivationInequality`:
- With `demand = 1`, `lineCap = 4`, `maxFreq = 4`, the fractional LP point `(y, z, x, u) =
  (1/4, 1/4, 1, 0)` satisfies all real `CGN` LP constraints (including aggregate running-arc
  capacity `1 ≤ 4 * (1/4)`) while strictly violating both `IsStrongCapacityInequality` and
  `IsStrongActivationInequality` (`1 > 1 * (1/4)`);
- The positive integer solution `(y, z, x, u) = (1, true, 1, 0)` satisfies `IsCGNFeasible`,
  `IsStrongCapacityInequality`, and `IsStrongActivationInequality`. -/
theorem exists_nontrivial_strongInequality_lp_gap :
    ∃ (inst : LinePlanningInstance (Fin 2) Unit Unit)
      (x : ∀ k : Unit, CGNRoute inst k → ℝ) (u yLP zLP : Unit → ℝ)
      (yNat : Unit → ℕ) (zBool : Unit → Bool),
      inst.demand () = 1 ∧ inst.lineCap () = 4 ∧ (∀ c, inst.maxFreq c = 4) ∧
      (∀ k p, 0 ≤ x k p) ∧ (∀ k, 0 ≤ u k) ∧
      (∀ ℓ, 0 ≤ yLP ℓ) ∧ (∀ ℓ, 0 ≤ zLP ℓ ∧ zLP ℓ ≤ 1) ∧
      (∀ k, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k) ∧
      (∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v),
        CGNHom.isRunning a.2.2 → ∀ ℓ : Unit, CGNHom.arcLine a.2.2 = some ℓ →
          (by classical
            exact ∑ k : Unit,
              ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p) ≤
            inst.lineCap ℓ * yLP ℓ) ∧
      yLP () = 1 / 4 ∧ zLP () = 1 / 4 ∧ u () = 0 ∧
      (∑ p ∈ cgnRouteFinset inst (), x () p = 1) ∧
      ¬ IsStrongCapacityInequality inst x yLP ∧
      ¬ IsStrongActivationInequality inst x zLP ∧
      yNat () = 1 ∧ zBool () = true ∧
      IsStrongCapacityInequality inst x (fun ℓ ↦ (yNat ℓ : ℝ)) ∧
      IsStrongActivationInequality inst x (fun ℓ ↦ boolIndicator (zBool ℓ)) ∧
      (∀ [Fintype inst.ptn.edgeSet],
        (∀ c : inst.ptn.edgeSet, ∑ ℓ ∈ inst.linesOnEdge c, yLP ℓ ≤ inst.maxFreq c) ∧
        (∀ ℓ : Unit, yLP ℓ ≤ inst.maxLineFreq ℓ * zLP ℓ) ∧
        (∑ ℓ : Unit, (inst.varCost ℓ * yLP ℓ + inst.fixCost ℓ * zLP ℓ) ≤ inst.budget) ∧
        IsCGNFeasible inst x u yNat zBool) := by
  classical
  have hadj01 : twoStationPTN.Adj 0 1 := by decide
  let lineWalk : twoStationPTN.Walk 0 1 := SimpleGraph.Walk.cons hadj01 .nil
  let linePath : twoStationPTN.Path 0 1 :=
    ⟨lineWalk, by rw [SimpleGraph.Walk.isPath_def]; simp [lineWalk]⟩
  let dline : DirectedLine twoStationPTN := ⟨0, 1, linePath, by simp [linePath, lineWalk]⟩
  let inst : LinePlanningInstance (Fin 2) Unit Unit :=
    { ptn := twoStationPTN
      connTime := fun _ ↦ 1
      connTime_nonneg := fun _ ↦ zero_le_one
      maxFreq := fun _ ↦ 4
      maxFreq_nonneg := fun _ ↦ by norm_num
      line := fun _ ↦ dline
      lineCap := fun _ ↦ 4
      lineCap_nonneg := fun _ ↦ by norm_num
      varCost := fun _ ↦ 1
      varCost_nonneg := fun _ ↦ zero_le_one
      fixCost := fun _ ↦ 1
      fixCost_nonneg := fun _ ↦ zero_le_one
      budget := 2
      budget_nonneg := by norm_num
      origin := fun _ ↦ 0
      dest := fun _ ↦ 1
      origin_ne_dest := fun _ ↦ by decide
      demand := fun _ ↦ 1
      demand_nonneg := fun _ ↦ zero_le_one
      penalty := fun _ ↦ 10
      penalty_nonneg := fun _ ↦ by norm_num
      transferPenalty := 1
      transferPenalty_nonneg := zero_le_one }
  let d₀ : inst.ptn.Dart := ⟨(0, 1), hadj01⟩
  have hd₀ : d₀ ∈ (inst.line ()).darts := by
    rw [DirectedLine.darts_def, DirectedLine.walk_def]
    simp [inst, dline, linePath, lineWalk, d₀]
  let w₀ : TauCeti.ArrowWalk (CGNHom inst) (.station (inst.origin ())) (.station (inst.dest ())) :=
    (((TauCeti.ArrowWalk.nil (.station 0)).cons
      (CGNHom.board (inst := inst) () 0 (DirectedLine.fst_mem_support_of_mem_darts hd₀))).cons
      (CGNHom.run (inst := inst) () d₀ hd₀)).cons
      (CGNHom.alight (inst := inst) () 1 (DirectedLine.snd_mem_support_of_mem_darts hd₀))
  let p₀ : CGNRoute inst () :=
    ⟨w₀, by
      rw [TauCeti.ArrowWalk.isPath_def]
      simp [w₀, inst]⟩
  let x : ∀ k : Unit, CGNRoute inst k → ℝ := fun _ p ↦ if p = p₀ then 1 else 0
  let u : Unit → ℝ := fun _ ↦ 0
  let yLP : Unit → ℝ := fun _ ↦ 1 / 4
  let zLP : Unit → ℝ := fun _ ↦ 1 / 4
  let yNat : Unit → ℕ := fun _ ↦ 1
  let zBool : Unit → Bool := fun _ ↦ true
  have hx0 : ∀ k p, 0 ≤ x k p := fun k p ↦ by dsimp [x]; split_ifs <;> norm_num
  have hx_sum : ∑ p ∈ cgnRouteFinset inst (), x () p = 1 := by
    rw [Finset.sum_eq_single p₀]
    · simp [x]
    · intro p _ hne; simp [x, hne]
    · intro hnot; exact absurd (mem_cgnRouteFinset inst p₀) hnot
  have hdem_le : ∀ k : Unit, ∑ p ∈ cgnRouteFinset inst k, x k p ≤ inst.demand k := by
    intro k; cases k; rw [hx_sum]
  have hdem_ge : ∀ k : Unit, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k := by
    intro k; cases k; rw [hx_sum]; norm_num [inst, u]
  have hcap_le : ∀ (a : Σ u v : CGNVertex inst, CGNHom inst u v),
      CGNHom.isRunning a.2.2 → ∀ ℓ : Unit, CGNHom.arcLine a.2.2 = some ℓ →
        ∑ k : Unit, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p ≤ 1 := by
    intro a _ _ _
    calc
      ∑ k : Unit, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ p.1.arrows), x k p
          = ∑ p ∈ (cgnRouteFinset inst ()).filter (fun p ↦ a ∈ p.1.arrows), x () p := by
            simp
      _ ≤ 1 := filter_sum_le_demand (cgnRouteFinset inst ()) (hx0 ()) (hdem_le ())
  have hmaxLine : ∀ [Fintype inst.ptn.edgeSet], (4 : ℝ) ≤ inst.maxLineFreq () := by
    intro _
    rw [inst.le_maxLineFreq_iff]
    intro c _
    norm_num [inst]
  have ha₀_mem : cgnRunArrow inst () d₀ hd₀ ∈ p₀.1.arrows := by
    rw [cgnRunArrow_def]
    simp [p₀, w₀]
  have ha₀_sum :
      ∑ p ∈ (cgnRouteFinset inst ()).filter
          (fun p ↦ cgnRunArrow inst () d₀ hd₀ ∈ p.1.arrows), x () p = 1 := by
    rw [Finset.sum_eq_single p₀]
    · simp [x]
    · intro p _ hne; simp [x, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨mem_cgnRouteFinset inst p₀, ha₀_mem⟩) hnot
  have hnot_sc : ¬ IsStrongCapacityInequality inst x yLP := by
    rw [isStrongCapacityInequality_iff]
    intro hsc
    have hrun : CGNHom.isRunning (cgnRunArrow inst () d₀ hd₀).2.2 := by
      rw [cgnRunArrow_def]
      exact CGNHom.isRunning_run () d₀ hd₀
    have hline : CGNHom.arcLine (cgnRunArrow inst () d₀ hd₀).2.2 = some () := by
      rw [cgnRunArrow_def]
      exact CGNHom.arcLine_run () d₀ hd₀
    have hineq := hsc () (cgnRunArrow inst () d₀ hd₀) hrun () hline
    have hineq' : (1 : ℝ) ≤ inst.demand () * yLP () := by
      refine le_trans (le_of_eq ?_) hineq
      rw [← ha₀_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Finset.mem_filter]
    norm_num [inst, yLP] at hineq'
  have hnot_sa : ¬ IsStrongActivationInequality inst x zLP := by
    rw [isStrongActivationInequality_iff]
    intro hsa
    have hrun : CGNHom.isRunning (cgnRunArrow inst () d₀ hd₀).2.2 := by
      rw [cgnRunArrow_def]
      exact CGNHom.isRunning_run () d₀ hd₀
    have hline : CGNHom.arcLine (cgnRunArrow inst () d₀ hd₀).2.2 = some () := by
      rw [cgnRunArrow_def]
      exact CGNHom.arcLine_run () d₀ hd₀
    have hineq := hsa () (cgnRunArrow inst () d₀ hd₀) hrun () hline
    have hineq' : (1 : ℝ) ≤ inst.demand () * zLP () := by
      refine le_trans (le_of_eq ?_) hineq
      rw [← ha₀_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Finset.mem_filter]
    norm_num [inst, zLP] at hineq'
  have hfeas : ∀ [Fintype inst.ptn.edgeSet], IsCGNFeasible inst x u yNat zBool := by
    intro _
    rw [isCGNFeasible_iff, isCGNRoutingFeasible_iff, isCGNCapacity_iff_forall_run,
      isLinePlanFeasible_iff]
    refine ⟨⟨hx0, fun _ ↦ le_rfl, hdem_ge, fun ℓ d hd ↦ ?_⟩,
      ⟨fun c ↦ ?_, fun ℓ ↦ ?_, ?_⟩⟩
    · have h1 := hcap_le (cgnRunArrow inst ℓ d hd)
        (by rw [cgnRunArrow_def]; exact CGNHom.isRunning_run ℓ d hd) ℓ
        (by rw [cgnRunArrow_def]; exact CGNHom.arcLine_run ℓ d hd)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl)) ?_
      exact h1.trans (by norm_num [inst, yNat])
    · calc
        ∑ ℓ ∈ inst.linesOnEdge c, (yNat ℓ : ℝ)
            ≤ ∑ ℓ : Unit, (yNat ℓ : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = 1 := by simp [yNat]
        _ ≤ inst.maxFreq c := by norm_num [inst]
    · cases ℓ
      have hy1 : ((yNat () : ℕ) : ℝ) ≤ 4 := by norm_num [yNat]
      simpa [zBool] using hy1.trans hmaxLine
    · simp [inst, yNat, zBool]; norm_num
  have hfeas0 : @IsCGNFeasible (Fin 2) Unit Unit inst _ _ _ _ inferInstance x u yNat zBool :=
    @hfeas inferInstance
  refine ⟨inst, x, u, yLP, zLP, yNat, zBool, rfl, rfl, fun _ ↦ rfl, hx0, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num [yLP], fun _ ↦ ⟨by norm_num [zLP], by norm_num [zLP]⟩, hdem_ge,
    fun a ha ℓ hline ↦ ?_, rfl, rfl, rfl, hx_sum, hnot_sc, hnot_sa,
    rfl, rfl, hfeas0.isStrongCapacityInequality hdem_le,
    hfeas0.isStrongActivationInequality hdem_le, ?_⟩
  · have h1 := hcap_le a ha ℓ hline
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl)) ?_
    exact h1.trans (by norm_num [inst, yLP])
  · intro _
    refine ⟨fun c ↦ ?_, fun ℓ ↦ ?_, ?_, hfeas⟩
    · calc
        ∑ ℓ ∈ inst.linesOnEdge c, yLP ℓ
            ≤ ∑ ℓ : Unit, yLP ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ by norm_num [yLP])
        _ = 1 / 4 := by simp [yLP]
        _ ≤ inst.maxFreq c := by norm_num [inst]
    · cases ℓ
      have hmul : (4 : ℝ) * (1 / 4) ≤ inst.maxLineFreq () * (1 / 4) :=
        mul_le_mul_of_nonneg_right hmaxLine (by norm_num)
      have hyz : yLP () = 1 / 4 ∧ zLP () = 1 / 4 := ⟨rfl, rfl⟩
      rw [hyz.1, hyz.2]
      linarith
    · simp [inst, yLP, zLP]; norm_num

end StrongInequalityWitness

end Papers.arxiv_2606_24386
