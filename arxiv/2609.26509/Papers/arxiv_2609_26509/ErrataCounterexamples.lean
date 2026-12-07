module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar A. Valenzuela Nuncio, "Compactness via
   Consistency Properties", arXiv:2609.26509v2, https://arxiv.org/abs/2609.26509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26509.ModelExistence
public import Papers.arxiv_2609_26509.Precompactness
public import Papers.arxiv_2609_26509.CompactnessLift
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Counterexamples and Sharpness Disproofs for Formalization Notes

Formalizes counterexamples and hypothesis-sharpness disproofs on canonical carriers for all four
formalization notes `(E1)`–`(E4)` in `main_1_.tex` (`arXiv:2609.26509v2`):

- **(E1) Model Existence (Theorem 1)**:
  - `theorem_1_countably_infinite_limit_counterexample`: at `μ = ℵ₀`, `TermModel` and
    `limitTheory` can be countably infinite, refuting `|σ⁺| < μ` and `|A| < μ` for `μ = ℵ₀`.
  - `theorem_1_support_card_failure_of_kappa_gt_mu`: at `κ = ℵ₁ > ℵ₀ = μ`, constant and closed
    term supports of a singleton `σ₀` have cardinality `ℵ₀ = μ`, refuting `|C_n|, |T_n| < μ`
    without `κ ≤ μ`.
- **(E2) Clause `(c8)`**:
  - `not_eq_subst_without_card_bound`: without `#S < μ`, `eq_subst` fails for both `ofModel` and
    `ofSatisfiable` on `ℕ` (and any resulting `≥ ℵ₀`-sized union is outside
    `natSatisfiableWitness`).
- **(E3) Precompactness Example (Example 2)**:
  - `example_1_smallSubsets_fails_iSup_mem`: the paper's proposed `|σ| = κ` family fails `(c5)`.
  - `not_isPrecompact_one_one`: precompactness of $\mathcal{L}_{\kappa^+\omega}$ relative to
    $\mathcal{L}_{\kappa^+\kappa}$ fails at `(κ, lam) = (1, 1)` without `2 ≤ κ`.
- **(E4) Compactness Theorem (Theorem 4)**:
  - `not_isLambdaStronglyCompact_aleph1` and `smallSubsets_equiv_self_of_kappa_eq_mu`: `ℵ₁` is
    not `ℵ₁`-strongly compact, and Theorem 4's converse fails at `κ = lam = ℵ₁` without
    `μ = Order.succ lam`.
  - `theorem_2_fails_without_smallSaturated`: `(2) → (1)` fails without `IsSmallSaturated`.
  - `theorem_2_fails_with_card_C_eq_lam`: `(2) → (1)` fails with `#C = lam` (`< Order.succ lam`).
  - `theorem_2_fails_without_constPermInvariant`: `(2) → (1)` fails without
    `IsConstPermInvariant`.
-/

public section

universe u v uι uκ uC uμ w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Private Helpers -/

section Helpers

private theorem term_con_inj {L : Language.{u, v}} {C : Type uC} {α : Type*} :
    Function.Injective (fun c : C ↦ ((L.con c).term : L[[C]].Term α)) :=
  fun _ _ h ↦ Sum.inr_injective (eq_of_heq (Term.func.inj h).2.1)

private theorem finite_nat_exists_notMem {s : Set ℕ} (hs : s.Finite) : ∃ m : ℕ, m ∉ s := by
  let m := hs.toFinset.sup id + 1
  refine ⟨m, fun hm ↦ ?_⟩
  have hle : m ≤ hs.toFinset.sup id := Finset.le_sup (f := id) (hs.mem_toFinset.mpr hm)
  omega

private theorem finite_of_card_lt_aleph0 {α : Type 0} {s : Set α}
    (hs : #s < (ℵ₀ : Cardinal.{0})) : s.Finite :=
  Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hs)

private theorem finite_of_lift_lt_aleph0 {α : Type 0} {s : Set α}
    (hs : Cardinal.lift.{0, 0} #s < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0})) : s.Finite :=
  finite_of_card_lt_aleph0 (by simpa only [Cardinal.lift_id, Cardinal.lift_aleph0] using hs)

private theorem card_lt_aleph0_lift {α : Type 0} {s : Set α} (hs : s.Finite) :
    Cardinal.lift.{0, 0} #s < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) := by
  simpa only [Cardinal.lift_id, Cardinal.lift_aleph0] using hs.lt_aleph0

private theorem finite_of_mapsTo_inj {α β : Type*} {s : Set β} (hs : s.Finite) {S : Set α}
    {f : α → β} (hf : Function.Injective f) (hS : ∀ x ∈ S, f x ∈ s) : S.Finite :=
  (hs.preimage hf.injOn).subset hS

private theorem finite_setOf_exists {α β : Type*} {s : Set α} (hs : s.Finite) (f : α → β) :
    {b | ∃ a ∈ s, b = f a}.Finite :=
  (hs.image f).subset fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩

private theorem realize_equal_sent {L : Language.{u, v}} {ι : Type uι} {M : Type w}
    [S : L.Structure M] {t₁ t₂ : L.Term (Empty ⊕ Fin 0)} :
    @SentenceInf.Realize L ι (BoundedFormulaInf.equal t₁ t₂) M S ↔
      @Term.realize L M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t₁ =
        @Term.realize L M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t₂ := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal]

private theorem realize_not_equal_sent {L : Language.{u, v}} {ι : Type uι} {M : Type w}
    [S : L.Structure M] {t₁ t₂ : L.Term (Empty ⊕ Fin 0)} :
    @SentenceInf.Realize L ι (BoundedFormulaInf.equal t₁ t₂).not M S ↔
      @Term.realize L M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t₁ ≠
        @Term.realize L M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t₂ := by
  rw [SentenceInf.realize_not, realize_equal_sent]

private theorem realize_con_term {L : Language.{u, v}} {C : Type uC} {M : Type w}
    [S : L[[C]].Structure M] {α : Type*} {v : α → M} (c : C) :
    Term.realize v ((L.con c).term : L[[C]].Term α) =
      @Structure.funMap L[[C]] M S 0 (L.con c) Fin.elim0 := by
  change Term.realize v (Term.func (L.con c) Fin.elim0) = _
  rw [Term.realize_func]
  congr 1
  exact Subsingleton.elim _ _

private theorem infinite_of_strictOrder_serial {M : Type w} (m₀ : M) (R : M → M → Prop)
    (hirrefl : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hserial : ∀ x, ∃ y, R x y) : Infinite M := by
  let f : ℕ → M := Nat.rec m₀ fun _ x ↦ Classical.choose (hserial x)
  have hf_step : ∀ k, R (f k) (f (k + 1)) := fun k ↦ Classical.choose_spec (hserial (f k))
  have hf_gap : ∀ d m, R (f m) (f (m + d + 1)) := by
    intro d
    induction d with
    | zero => exact fun m ↦ hf_step m
    | succ d ih =>
      intro m
      exact htrans _ _ _ (ih m) (by simpa [Nat.add_assoc] using hf_step (m + d + 1))
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hidx : m + (n - m - 1) + 1 = n := by omega
    have hstep : R (f m) (f n) := hidx ▸ hf_gap (n - m - 1) m
    rw [hmn] at hstep
    exact (hirrefl (f n) hstep).elim
  · rfl
  · have hidx : n + (m - n - 1) + 1 = m := by omega
    have hstep : R (f n) (f m) := hidx ▸ hf_gap (m - n - 1) n
    rw [← hmn] at hstep
    exact (hirrefl (f m) hstep).elim

end Helpers

/-! ### (E1) Model Existence Theorem Counterexamples -/

section ErrataE1

/-- Counterexample showing that at `μ = ℵ₀`, both the quotient `TermModel` and the Henkin limit
theory `limitTheory` can be countably infinite (`Infinite`, hence cardinality `≥ ℵ₀`), refuting
the claims `|σ⁺| < μ` and `|A| < μ` when `μ = ℵ₀`. -/
theorem theorem_1_countably_infinite_limit_counterexample :
    let L : Language.{0, 0} :=
      { Functions := fun _ ↦ PEmpty
        Relations := fun | 2 => PUnit | _ => PEmpty }
    let S_L : L.Structure ℕ :=
      { funMap := fun f _ ↦ f.elim
        RelMap := fun {l} ↦ match l with
          | 2 => fun _ x ↦ x 0 < x 1
          | 0 => fun r _ ↦ r.elim
          | 1 => fun r _ ↦ r.elim
          | _ + 3 => fun r _ ↦ r.elim }
    let S : L[[ℕ]].Structure ℕ := @withConstantsStructure L ℕ S_L ℕ (constantsOn.structure id)
    let hM : @Function.Surjective ℕ ℕ (fun c ↦ @Language.constantMap _ ℕ S (L.con c)) :=
      fun n ↦ ⟨n, rfl⟩
    let P := @InfConsistencyProperty.ofModel L ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) ℕ
      S _ hM Cardinal.isRegular_aleph0 le_rfl
    let R : L[[ℕ]].Relations 2 := Sum.inl PUnit.unit
    let rel2 : ∀ {n}, L[[ℕ]].Term (Empty ⊕ Fin n) → L[[ℕ]].Term (Empty ⊕ Fin n) →
        L[[ℕ]].BoundedFormulaInf ℕ Empty n :=
      fun a b ↦ BoundedFormulaInf.rel R ![a, b]
    let irrefl : L[[ℕ]].SentenceInf ℕ :=
      (rel2 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).not.all
    let trans : L[[ℕ]].SentenceInf ℕ :=
      (keislerImp (rel2 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
        (keislerImp (rel2 (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)))
          (rel2 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))))).all.all.all
    let serial : L[[ℕ]].SentenceInf ℕ :=
      (rel2 (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).ex.all
    let σ₀ : L[[ℕ]].TheoryInf ℕ := {irrefl, trans, serial}
    ∃ hσ₀ : σ₀ ∈ P,
      (∀ φ ∈ σ₀, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) ∧
      Cardinal.lift.{0, 0} #σ₀ < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) ∧
      Infinite (TermModel P Cardinal.isRegular_aleph0 le_rfl hσ₀) ∧
      ¬ #(TermModel P Cardinal.isRegular_aleph0 le_rfl hσ₀) < (ℵ₀ : Cardinal.{0}) ∧
      ¬ #(limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀) < (ℵ₀ : Cardinal.{0}) := by
  intro L S_L S hM P R rel2 irrefl trans serial σ₀
  have h2 : (2 : Cardinal.{0}) < ℵ₀ := Cardinal.natCast_lt_aleph0
  have hσ₀_inf : ∀ φ ∈ σ₀, IsInfFormula (ℵ₀ : Cardinal.{0}) φ := by
    rintro φ (rfl | rfl | rfl)
    · exact ((isInfFormula_rel _ _).not).all
    · exact (((isInfFormula_keislerImp h2 (isInfFormula_rel _ _)
        (isInfFormula_keislerImp h2 (isInfFormula_rel _ _)
          (isInfFormula_rel _ _))).all).all).all
    · exact (isInfFormula_ex_iff.mpr (isInfFormula_rel _ _)).all
  have hσ₀_card : Cardinal.lift.{0, 0} #σ₀ < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) :=
    card_lt_aleph0_lift (((Set.finite_singleton _).insert _).insert _)
  have hσ₀_model : @TheoryInf.Model L[[ℕ]] ℕ σ₀ ℕ S := by
    rw [TheoryInf.model_iff]
    rintro φ (rfl | rfl | rfl)
    · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all]
      intro x; rw [realize_not, realize_rel]
      exact Nat.lt_irrefl x
    · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all]
      intro x; rw [realize_all]; intro y; rw [realize_all]; intro z
      rw [realize_keislerImp, realize_keislerImp, realize_rel, realize_rel, realize_rel]
      exact Nat.lt_trans
    · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all]
      intro x; rw [realize_ex]
      exact ⟨x + 1, by rw [realize_rel]; exact Nat.lt_succ_self x⟩
  have hσ₀ : σ₀ ∈ P :=
    (@InfConsistencyProperty.mem_ofModel_iff L ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) ℕ
      S _ hM Cardinal.isRegular_aleph0 le_rfl σ₀).mpr ⟨hσ₀_inf, hσ₀_card, hσ₀_model⟩
  let A := TermModel P Cardinal.isRegular_aleph0 le_rfl hσ₀
  let SA : L[[ℕ]].Structure A := termModelStructure P Cardinal.isRegular_aleph0 le_rfl hσ₀
  let m₀ : A := Quotient.mk (constSetoid P Cardinal.isRegular_aleph0 le_rfl hσ₀)
    ⟨baseConst P hσ₀, baseConst_mem_limitSupport P Cardinal.isRegular_aleph0 le_rfl hσ₀⟩
  let RA : A → A → Prop := fun x y ↦ @Structure.RelMap L[[ℕ]] A SA 2 R ![x, y]
  have hv2 : ∀ {n} (xs : Fin n → A) (a b : Fin n),
      (fun i : Fin 2 ↦ @Term.realize L[[ℕ]] A SA (Empty ⊕ Fin n) (Sum.elim Empty.elim xs)
        (![Term.var (Sum.inr a), Term.var (Sum.inr b)] i)) = ![xs a, xs b] := fun _ _ _ ↦ by
    ext i; match i with | 0 => rfl | 1 => rfl
  have hirreflA : ∀ x : A, ¬ RA x x := by
    have hreal := realize_of_mem_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
      (subset_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀ (Set.mem_insert _ _))
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all] at hreal
    intro x
    have hx := hreal x
    rw [realize_not, realize_rel, hv2] at hx
    exact hx
  have htransA : ∀ x y z : A, RA x y → RA y z → RA x z := by
    have hreal := realize_of_mem_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
      (subset_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all] at hreal
    intro x y z
    have hxyz := hreal x; rw [realize_all] at hxyz
    have hxyz := hxyz y; rw [realize_all] at hxyz
    have hxyz := hxyz z
    rw [realize_keislerImp, realize_keislerImp, realize_rel, realize_rel, realize_rel,
      hv2, hv2, hv2] at hxyz
    exact hxyz
  have hserialA : ∀ x : A, ∃ y : A, RA x y := by
    have hreal := realize_of_mem_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
      (subset_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all] at hreal
    intro x
    have hx := hreal x
    rw [realize_ex] at hx
    obtain ⟨y, hy⟩ := hx
    rw [realize_rel, hv2] at hy
    exact ⟨y, hy⟩
  have hinfA : Infinite A := infinite_of_strictOrder_serial m₀ RA hirreflA htransA hserialA
  have hnotA : ¬ #A < (ℵ₀ : Cardinal.{0}) := not_lt.mpr (Cardinal.aleph0_le_mk_iff.mpr hinfA)
  have hle : #A ≤ #(limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀) := by
    simpa only [Cardinal.lift_id] using
      card_termModel_le_limitTheory P Cardinal.isRegular_aleph0 le_rfl hσ₀
  exact ⟨hσ₀, hσ₀_inf, hσ₀_card, hinfA, hnotA,
    not_lt.mpr ((Cardinal.aleph0_le_mk_iff.mpr hinfA).trans hle)⟩

/-- Sharpness counterexample showing that when `κ = ℵ₁ > ℵ₀ = μ`, even a singleton
$\mathcal{L}_{\kappa\omega}$ theory `σ₀` satisfies `#σ₀ < μ` and is modeled by `ℕ`, yet its
constant support and closed-term support both have cardinality `ℵ₀ = μ`, refuting `|C_n| < μ`
and `|T_n| < μ` without `κ ≤ μ`. -/
theorem theorem_1_support_card_failure_of_kappa_gt_mu :
    let φ₀ : Language.empty[[ℕ]].SentenceInf ℕ :=
      BoundedFormulaInf.iInf fun n : ℕ ↦
        BoundedFormulaInf.equal (Language.empty.con n).term (Language.empty.con n).term
    let σ₀ : Language.empty[[ℕ]].TheoryInf ℕ := {φ₀}
    (∀ φ ∈ σ₀, IsInfFormula (ℵ₁ : Cardinal.{0}) φ) ∧
    #σ₀ < (ℵ₀ : Cardinal.{0}) ∧
    @TheoryInf.Model Language.empty[[ℕ]] ℕ σ₀ ℕ (natWithConstantsStructure id) ∧
    #(⋃ φ ∈ σ₀, φ.constantSupport) = (ℵ₀ : Cardinal.{0}) ∧
    #(⋃ φ ∈ σ₀, closedTermsIn φ) = (ℵ₀ : Cardinal.{0}) := by
  intro φ₀ σ₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [Set.mem_singleton_iff.mp hφ]
    refine isInfFormula_iInf_iff.mpr ⟨fun _ ↦ isInfFormula_equal _ _, ?_⟩
    simpa only [Cardinal.lift_id] using
      (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans_lt Cardinal.aleph0_lt_aleph_one
  · rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0
  · let : Language.empty[[ℕ]].Structure ℕ := natWithConstantsStructure id
    rw [TheoryInf.model_singleton_iff, SentenceInf.realize_iInf]
    intro n
    exact SentenceInf.realize_equal_self _
  · have huniv : (⋃ φ ∈ σ₀, φ.constantSupport) = Set.univ := by
      ext n; simp [σ₀, φ₀, Term.constantSupport_con]
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_nat]
  · have hrange : (⋃ φ ∈ σ₀, closedTermsIn φ) =
        Set.range (fun n : ℕ ↦ ((Language.empty.con n).term :
          Language.empty[[ℕ]].Term (Empty ⊕ Fin 0))) := by
      ext t
      simp only [σ₀, φ₀, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
        closedTermsIn_iInf, closedTermsIn_equal_zero, Set.mem_union, or_self, Constants.term,
        termSubterms_func, Set.iUnion_of_empty, Set.mem_insert_iff, Set.mem_empty_iff_false,
        or_false, Set.mem_range]
      exact exists_congr fun _ ↦ eq_comm
    rw [hrange]
    simpa only [Cardinal.lift_id, Cardinal.mk_nat] using
      Cardinal.mk_range_eq_of_injective
        (term_con_inj (L := Language.empty) (C := ℕ) (α := Empty ⊕ Fin 0))

end ErrataE1

/-! ### (E2) Clause `(c8)` Cardinality Bound Counterexample -/

section ErrataE2

/-- Sharpness counterexample for `(c8)`: without the cardinality bound `#S < μ`, `eq_subst` fails
for both `InfConsistencyProperty.ofModel` and `InfConsistencyProperty.ofSatisfiable` on `ℕ` (the
canonical underlying consistency property of `InfConsistencyProperty.natSatisfiableWitness`), and
the resulting `≥ ℵ₀`-sized union is outside `natSatisfiableWitness`, because `2^{ℵ₀}` distinct
$\mathcal{L}_{\omega\omega}$ formulas instantiate at `(L.con 0).term` to the same sentence. -/
theorem not_eq_subst_without_card_bound :
    let e : ℕ → ℕ := fun n ↦ match n with | 0 => 0 | 1 => 0 | k + 2 => k + 1
    let S_N : Language.empty[[ℕ]].Structure ℕ :=
      @withConstantsStructure Language.empty ℕ Language.emptyStructure ℕ (constantsOn.structure e)
    let hM : @Function.Surjective ℕ ℕ (fun c ↦ @Language.constantMap _ ℕ S_N
        (Language.empty.con c)) := fun
      | 0 => ⟨0, rfl⟩
      | k + 1 => ⟨k + 2, rfl⟩
    let P_model := @InfConsistencyProperty.ofModel Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ
      (ℵ₀ : Cardinal.{0}) ℕ S_N _ hM Cardinal.isRegular_aleph0 le_rfl
    let P_sat := InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
      (L := Language.empty) (ι := ℕ) Cardinal.isRegular_aleph0 le_rfl
      (Cardinal.lift_le.mpr Cardinal.mk_nat.ge)
    ∃ (σ : Language.empty[[ℕ]].TheoryInf ℕ)
      (S : Set (Language.empty[[ℕ]].BoundedFormulaInf ℕ Empty 1 × ℕ ×
        Language.empty[[ℕ]].Term (Empty ⊕ Fin 0))),
      σ ∈ P_model ∧ σ ∈ P_sat ∧
      (∀ t ∈ S, IsInfFormula (ℵ₀ : Cardinal.{0}) t.1 ∧ t.1.inst t.2.2 ∈ σ ∧
        (BoundedFormulaInf.equal (Language.empty.con t.2.1).term t.2.2 :
          Language.empty[[ℕ]].SentenceInf ℕ) ∈ σ) ∧
      σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term} ∉ P_model ∧
      σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term} ∉ P_sat ∧
      σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term} ∉
        InfConsistencyProperty.natSatisfiableWitness := by
  intro e S_N hM P_model P_sat
  classical
  let c0t : Language.empty[[ℕ]].Term (Empty ⊕ Fin 0) := (Language.empty.con 0).term
  let c0t1 : Language.empty[[ℕ]].Term (Empty ⊕ Fin 1) := (Language.empty.con 0).term
  let c1t : Language.empty[[ℕ]].Term (Empty ⊕ Fin 0) := (Language.empty.con 1).term
  let ψ₀ : Language.empty[[ℕ]].SentenceInf ℕ :=
    BoundedFormulaInf.iInf fun _ : ℕ ↦ BoundedFormulaInf.equal c0t c0t
  let eq10 : Language.empty[[ℕ]].SentenceInf ℕ := BoundedFormulaInf.equal c1t c0t
  let σ : Language.empty[[ℕ]].TheoryInf ℕ := {ψ₀, eq10}
  let φOf : Set ℕ → Language.empty[[ℕ]].BoundedFormulaInf ℕ Empty 1 := fun A ↦
    BoundedFormulaInf.iInf fun n : ℕ ↦
      if n ∈ A then BoundedFormulaInf.equal (Term.var (Sum.inr 0)) c0t1
      else BoundedFormulaInf.equal c0t1 c0t1
  let S : Set (Language.empty[[ℕ]].BoundedFormulaInf ℕ Empty 1 × ℕ ×
      Language.empty[[ℕ]].Term (Empty ⊕ Fin 0)) :=
    Set.range fun A : Set ℕ ↦ (φOf A, 1, c0t)
  have hc01 : c1t ≠ c0t := fun h ↦ by have h10 := term_con_inj (L := Language.empty) h; omega
  have hsub0 : ∀ t : Language.empty[[ℕ]].Term (Empty ⊕ Fin 0),
      c0t1.subst (Sum.elim (Term.var ∘ Sum.inl) fun _ ↦ t) = c0t := fun _ ↦ by
    change Term.func (Language.empty.con 0) _ = Term.func (Language.empty.con 0) _
    congr 1; exact Subsingleton.elim _ _
  have hσ_inf : ∀ φ ∈ σ, IsInfFormula (ℵ₀ : Cardinal.{0}) φ := by
    rintro φ (rfl | rfl)
    · refine isInfFormula_iInf_iff.mpr ⟨fun _ ↦ isInfFormula_equal _ _, ?_⟩
      have hr : Set.range (fun _ : ℕ ↦ (BoundedFormulaInf.equal c0t c0t :
          Language.empty[[ℕ]].SentenceInf ℕ)) = {BoundedFormulaInf.equal c0t c0t} := by
        ext x; simp
      rw [hr]
      exact card_lt_aleph0_lift (Set.finite_singleton _)
    · exact isInfFormula_equal _ _
  have hσ_card : Cardinal.lift.{0, 0} #σ < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) :=
    card_lt_aleph0_lift ((Set.finite_singleton _).insert _)
  have hσ_model : @TheoryInf.Model Language.empty[[ℕ]] ℕ σ ℕ S_N := by
    rw [TheoryInf.model_iff]
    rintro φ (rfl | rfl)
    · rw [SentenceInf.realize_iInf]
      intro _; exact SentenceInf.realize_equal_self c0t
    · rw [realize_equal_sent]; rfl
  have hnot_card : ¬ Cardinal.lift.{0, 0}
      #(σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term} :
        Set (Language.empty[[ℕ]].SentenceInf ℕ)) <
      Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) := by
    let g : Set ℕ → Language.empty[[ℕ]].SentenceInf ℕ := fun A ↦ (φOf A).inst c1t
    have hginj : Function.Injective g := by
      intro A B hAB
      dsimp [g, φOf] at hAB
      rw [BoundedFormulaInf.inst_def, BoundedFormulaInf.inst_def,
        substBounds_iInf, substBounds_iInf] at hAB
      have hf := congr_fun (BoundedFormulaInf.iInf.inj hAB)
      ext n
      have hfn := hf n
      have hvar : (Term.var (Sum.inr 0) : Language.empty[[ℕ]].Term (Empty ⊕ Fin 1)).subst
          (Sum.elim (Term.var ∘ Sum.inl) fun _ ↦ c1t) = c1t := rfl
      by_cases hA : n ∈ A <;> by_cases hB : n ∈ B
      · simp [hA, hB]
      · simp only [hA, ↓reduceIte, hB, substBounds_equal, hsub0, hvar] at hfn
        exact False.elim (hc01 (BoundedFormulaInf.equal.inj hfn).1)
      · simp only [hA, ↓reduceIte, hB, substBounds_equal, hsub0, hvar] at hfn
        exact False.elim (hc01 (BoundedFormulaInf.equal.inj hfn).1.symm)
      · simp [hA, hB]
    have hsub_union : Set.range g ⊆
        σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term} := by
      rintro _ ⟨A, rfl⟩
      exact Or.inr ⟨(φOf A, 1, c0t), ⟨A, rfl⟩, rfl⟩
    have hinf_union :
        (σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (Language.empty.con t.2.1).term}).Infinite :=
      (Set.infinite_range_of_injective hginj).mono hsub_union
    simpa only [Cardinal.lift_id, Cardinal.lift_aleph0, not_lt] using
      Cardinal.aleph0_le_mk_iff.mpr hinf_union.to_subtype
  refine ⟨σ, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [@InfConsistencyProperty.mem_ofModel_iff Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ
      (ℵ₀ : Cardinal.{0}) ℕ S_N _ hM Cardinal.isRegular_aleph0 le_rfl]
    exact ⟨hσ_inf, hσ_card, hσ_model⟩
  · rw [InfConsistencyProperty.mem_ofSatisfiable_iff]
    exact ⟨hσ_inf, hσ_card, (TheoryInf.isSatisfiableIn_iff).mpr ⟨ℕ, S_N, inferInstance, hσ_model⟩⟩
  · rintro t ⟨A, rfl⟩
    refine ⟨?_, ?_, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    · refine isInfFormula_iInf_iff.mpr ⟨fun n ↦ by split_ifs <;> exact isInfFormula_equal _ _, ?_⟩
      have hsub : Set.range (fun n : ℕ ↦
            if n ∈ A then
              (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) c0t1 :
                Language.empty[[ℕ]].BoundedFormulaInf ℕ Empty 1)
            else BoundedFormulaInf.equal c0t1 c0t1) ⊆
          {(BoundedFormulaInf.equal (Term.var (Sum.inr 0)) c0t1 :
              Language.empty[[ℕ]].BoundedFormulaInf ℕ Empty 1),
            BoundedFormulaInf.equal c0t1 c0t1} := by
        rintro _ ⟨n, rfl⟩; by_cases hn : n ∈ A <;> simp [hn]
      exact card_lt_aleph0_lift (((Set.finite_singleton _).insert _).subset hsub)
    · have hinst : (φOf A).inst c0t = ψ₀ := by
        dsimp [φOf, ψ₀]
        rw [BoundedFormulaInf.inst_def, substBounds_iInf]
        congr 1; funext n
        by_cases hn : n ∈ A <;> simp [hn, substBounds_equal, hsub0, c0t]
      rw [hinst]
      exact Set.mem_insert _ _
  · intro hmem
    rw [@InfConsistencyProperty.mem_ofModel_iff Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ
      (ℵ₀ : Cardinal.{0}) ℕ S_N _ hM Cardinal.isRegular_aleph0 le_rfl] at hmem
    exact hnot_card hmem.2.1
  · intro hmem
    rw [InfConsistencyProperty.mem_ofSatisfiable_iff] at hmem
    exact hnot_card hmem.2.1
  · exact fun hmem ↦ hnot_card (InfConsistencyProperty.natSatisfiableWitness.card_lt _ hmem)

end ErrataE2

/-! ### (E3) Precompactness Example Counterexamples -/

section ErrataE3

/-- Counterexample refuting clause `(c5)` for the paper's proposed `Σ` family in Example 2
(Precompactness):
when `σ = {c_0 ≠ c_{n+1} | n : ℕ} ∪ {⋁_{n : ℕ} (c_0 = c_{n+1})}`, we have `|σ| = ℵ₀` and every
finite `s ⊆ σ` is jointly satisfiable with `diagTheory ℕ` in `ℕ`, yet any choice `χ` picking a
disjunct `c_0 = c_{m+1}` yields an unsatisfiable finite pair `{c_0 ≠ c_{m+1}, c_0 = c_{m+1}}`. -/
theorem example_1_smallSubsets_fails_iSup_mem :
    let ℒ₁ := AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit
      (Order.succ (ℵ₀ : Cardinal.{0})) (ℵ₀ : Cardinal.{0})
    let gDiag := Language.empty.lhomWithConstantsMap (Sum.inl : ℕ → ℕ ⊕ ℕ)
    let gConst := Language.empty.lhomWithConstantsMap (Sum.inr : ℕ → ℕ ⊕ ℕ)
    let FamOrig : Set (Language.empty[[ℕ]].TheoryInf ℕ) :=
      {τ | (∀ φ ∈ τ, IsInfFormula (Order.succ (ℵ₀ : Cardinal.{0})) φ) ∧
        #τ = (ℵ₀ : Cardinal.{0}) ∧
        ∀ s ⊆ τ, #s < (ℵ₀ : Cardinal.{0}) →
          ∃ (N : Type 0) (S : Language.empty[[ℕ ⊕ ℕ]].Structure N), Nonempty N ∧
            @AbstractLogic.ModelsTheory ℒ₁ (Language.empty[[ℕ ⊕ ℕ]]) N S
              (ℒ₁.onTheory gDiag (@AbstractLogic.diagTheory ℒ₁ Language.empty ℕ
                Language.emptyStructure)) ∧
            @TheoryInf.Model (Language.empty[[ℕ ⊕ ℕ]]) ℕ
              (gConst.onBoundedFormulaInf '' s) N S}
    let φs : ℕ → Language.empty[[ℕ]].SentenceInf ℕ := fun n ↦
      BoundedFormulaInf.equal (Language.empty.con 0).term (Language.empty.con (n + 1)).term
    let σ : Language.empty[[ℕ]].TheoryInf ℕ :=
      insert (BoundedFormulaInf.iSup φs) (Set.range fun n ↦ (φs n).not)
    let S : Set (ℕ → Language.empty[[ℕ]].SentenceInf ℕ) := {φs}
    σ ∈ FamOrig ∧
    (∀ ψs ∈ S, (BoundedFormulaInf.iSup ψs : Language.empty[[ℕ]].SentenceInf ℕ) ∈ σ) ∧
    ∀ χ : (ℕ → Language.empty[[ℕ]].SentenceInf ℕ) → Language.empty[[ℕ]].SentenceInf ℕ,
      (∀ ψs ∈ S, χ ψs ∈ Set.range ψs) → σ ∪ χ '' S ∉ FamOrig := by
  intro ℒ₁ gDiag gConst FamOrig φs σ S
  have hinj_not : Function.Injective (fun n ↦ (φs n).not) := fun _ _ h ↦
    Nat.succ.inj (term_con_inj (L := Language.empty)
      (BoundedFormulaInf.equal.inj (BoundedFormulaInf.imp.inj h).1).2)
  refine ⟨⟨?_, ?_, ?_⟩, fun _ h ↦ Set.mem_singleton_iff.mp h ▸ Set.mem_insert _ _, ?_⟩
  · rintro ψ (rfl | ⟨n, rfl⟩)
    · refine isInfFormula_iSup_iff.mpr ⟨fun _ ↦ isInfFormula_equal _ _, ?_⟩
      simpa only [Cardinal.lift_id] using
        (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans_lt (Order.lt_succ ℵ₀)
    · exact (isInfFormula_equal _ _).not
  · refine le_antisymm (Cardinal.mk_le_aleph0_iff.mpr ((Set.countable_range _).insert _)) ?_
    have hle : #(Set.range (fun n ↦ (φs n).not)) ≤ #σ :=
      Cardinal.mk_le_mk_of_subset (Set.subset_insert _ _)
    have heq : #(Set.range (fun n ↦ (φs n).not)) = (ℵ₀ : Cardinal.{0}) := by
      simpa only [Cardinal.lift_id, Cardinal.mk_nat] using
        Cardinal.mk_range_eq_of_injective hinj_not
    exact heq ▸ hle
  · intro s hsσ hs_card
    obtain ⟨m, hm⟩ := finite_nat_exists_notMem
      ((finite_of_card_lt_aleph0 hs_card).preimage hinj_not.injOn)
    let e_c : ℕ → ℕ := fun | 0 => m + 1 | k + 1 => k + 1
    let S_N : Language.empty[[ℕ ⊕ ℕ]].Structure ℕ :=
      @withConstantsStructure Language.empty ℕ Language.emptyStructure (ℕ ⊕ ℕ)
        (constantsOn.structure (Sum.elim id e_c))
    have hdiag_N : @AbstractLogic.ModelsTheory ℒ₁ (Language.empty[[ℕ ⊕ ℕ]]) ℕ S_N
        (ℒ₁.onTheory gDiag (@AbstractLogic.diagTheory ℒ₁ Language.empty ℕ
          Language.emptyStructure)) := by
      let S_diag : Language.empty[[ℕ]].Structure ℕ :=
        @withConstantsStructure Language.empty ℕ Language.emptyStructure ℕ
          (constantsOn.structure id)
      have hexp_diag : @LHom.IsExpansionOn Language.empty[[ℕ]] Language.empty[[ℕ ⊕ ℕ]] gDiag ℕ
          S_diag S_N := @LHom.IsExpansionOn.mk _ _ gDiag ℕ S_diag S_N
        (fun {l} f _ ↦ by
          rcases f with f | c
          · exact f.elim
          · cases l with | zero => rfl | succ _ => exact c.elim)
        (fun R _ ↦ by rcases R with R | R <;> exact R.elim)
      let : Language.empty.Structure ℕ := Language.emptyStructure
      exact (@AbstractLogic.modelsTheory_onTheory ℒ₁ _ _ gDiag ℕ S_diag S_N hexp_diag
        (ℒ₁.diagTheory ℕ)).mpr (AbstractLogic.modelsTheory_diagTheory_self ℒ₁ ℕ)
    let S_c : Language.empty[[ℕ]].Structure ℕ :=
      @withConstantsStructure Language.empty ℕ Language.emptyStructure ℕ
        (constantsOn.structure e_c)
    have hexp_c : @LHom.IsExpansionOn Language.empty[[ℕ]] Language.empty[[ℕ ⊕ ℕ]] gConst ℕ
        S_c S_N := @LHom.IsExpansionOn.mk _ _ gConst ℕ S_c S_N
      (fun {l} f _ ↦ by
        rcases f with f | c
        · exact f.elim
        · cases l with | zero => rfl | succ _ => exact c.elim)
      (fun R _ ↦ by rcases R with R | R <;> exact R.elim)
    refine ⟨ℕ, S_N, inferInstance, hdiag_N, by
      let : Language.empty[[ℕ ⊕ ℕ]].Structure ℕ := S_N
      rw [TheoryInf.model_iff]
      rintro _ ⟨ψ, hψs, rfl⟩
      rw [@LHom.realize_sentenceInf_onBoundedFormulaInf _ _ ℕ gConst ℕ S_c S_N hexp_c ψ]
      rcases hsσ hψs with rfl | ⟨n, rfl⟩
      · rw [SentenceInf.realize_iSup]
        exact ⟨m, (realize_equal_sent (S := S_c)).mpr rfl⟩
      · rw [realize_not_equal_sent (S := S_c)]
        change m + 1 ≠ n + 1
        exact fun hmn ↦ hm (Nat.succ.inj hmn ▸ hψs)⟩
  · intro χ hχ hmem
    obtain ⟨m, hm⟩ := hχ φs rfl
    let s : Language.empty[[ℕ]].TheoryInf ℕ := {(φs m).not, φs m}
    have hs_sub : s ⊆ σ ∪ χ '' S := by
      rintro ψ (rfl | rfl)
      · exact Or.inl (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
      · exact Or.inr ⟨φs, rfl, hm.symm⟩
    obtain ⟨N, S_N, _, _, hN⟩ :=
      hmem.2.2 s hs_sub ((Set.finite_singleton _).insert _).lt_aleph0
    let : Language.empty[[ℕ ⊕ ℕ]].Structure N := S_N
    have h1 := @TheoryInf.Model.realize_of_mem _ ℕ _ N S_N hN _
      ⟨(φs m).not, Set.mem_insert _ _, rfl⟩
    have h2 := @TheoryInf.Model.realize_of_mem _ ℕ _ N S_N hN _
      ⟨φs m, Set.mem_insert_of_mem _ rfl, rfl⟩
    rw [LHom.onBoundedFormulaInf_not, SentenceInf.realize_not] at h1
    exact h1 h2

/-- Counterexample showing `IsPrecompact` fails at `(κ, lam) = (1, 1)` without `2 ≤ κ`, since any
`< 1`-sized subtheory of `{keislerBot}` is empty. -/
theorem not_isPrecompact_one_one :
    ¬ IsPrecompact (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ 1) ℕ)
      (AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit (Order.succ 1) 1)
      (1 : Cardinal.{0}) (1 : Cardinal.{0}) := by
  intro hpre
  rw [isPrecompact_iff] at hpre
  let ℒ₀ := AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ 1) ℕ
  let ℒ₁ := AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit (Order.succ 1) 1
  let botSent : ℒ₀.Sentence Language.empty := ⟨keislerBot, isInfFormula_keislerBot⟩
  let Δ : ℒ₀.Theory Language.empty := {botSent}
  have hΔ_card : Cardinal.lift.{0, 0} #Δ = Cardinal.lift.{0, 0} (1 : Cardinal.{0}) := by simp [Δ]
  have hsat := hpre Δ hΔ_card ⟨PUnit, Language.emptyStructure, fun X _ hX ↦ by
    have hX0 : #X = 0 := Cardinal.lt_one_iff.mp (by simpa only [Cardinal.lift_id] using hX)
    have hXemp : X = ∅ := by
      have : IsEmpty X := Cardinal.mk_eq_zero_iff.mp hX0
      exact Set.eq_empty_of_forall_notMem fun x hx ↦ IsEmpty.false (⟨x, hx⟩ : X)
    let : Language.empty.Structure PUnit := Language.emptyStructure
    let S_P : Language.empty[[PUnit]].Structure PUnit :=
      @withConstantsStructure Language.empty PUnit Language.emptyStructure PUnit
        (constantsOn.structure id)
    exact ⟨PUnit, S_P, inferInstance, AbstractLogic.modelsTheory_diagTheory_self ℒ₁ PUnit,
      hXemp ▸ AbstractLogic.modelsTheory_empty ℒ₀ PUnit⟩⟩
  obtain ⟨M, S_M, _, hM⟩ := hsat
  let : Language.empty.Structure M := S_M
  have hbot := @AbstractLogic.ModelsTheory.realize_of_mem ℒ₀ Language.empty M S_M Δ hM
    botSent rfl
  rw [AbstractLogic.infFragment_realize, SentenceInf.realize_def, FormulaInf.realize_def] at hbot
  exact realize_keislerBot.mp hbot

end ErrataE3

/-! ### (E4) Compactness Theorem Counterexamples -/

section ErrataE4

/-- `ℵ₁` is not `ℵ₁`-strongly compact: every `x ∈ FineSubsets ℵ₁ ℵ₁` is countable and injects into
`ℕ`, so a `κ`-complete fine ultrafilter on `FineSubsets ℵ₁ ℵ₁` stabilizes each coordinate
`a < ω₁` to some `n a ∈ ℕ`, yielding `a ≠ b` with `n a = n b` by pigeonhole (`ℵ₀ < ℵ₁`),
contradicting injectivity on a single `x ∈ U` containing `{a, b}`. -/
theorem not_isLambdaStronglyCompact_aleph1 :
    ¬ Cardinal.IsLambdaStronglyCompact (ℵ₁ : Cardinal.{0}) (ℵ₁ : Cardinal.{0}) := by
  classical
  intro hsc
  rcases (isLambdaStronglyCompact_iff (ℵ₁ : Cardinal.{0}) ℵ₁).mp hsc with
    ⟨_, _, U, hU_inter, hU_fine⟩
  have : CardinalInterFilter (U : Filter (FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁)) ℵ₁ := hU_inter
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hex_inj : ∀ x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁,
      ∃ f : x.1 → ℕ, Function.Injective f := fun x ↦ by
    have : Countable x.1 := Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp x.2)
    exact Countable.exists_injective_nat x.1
  let e : ∀ x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁, x.1 → ℕ :=
    fun x ↦ Classical.choose (hex_inj x)
  let g : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁ → I → ℕ :=
    fun x a ↦ if h : a ∈ x.1 then e x ⟨a, h⟩ else 0
  have hcoord : ∀ a : I, ∃ n : ℕ, {x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁ | g x a = n} ∈ U := by
    intro a
    by_contra hnone
    push Not at hnone
    have hnot_mem : ∀ n : ℕ, {x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁ | g x a ≠ n} ∈ U :=
      fun n ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnone n)
    have hnat_lt : Cardinal.lift.{0, 0} #ℕ < Cardinal.lift.{0, 0} (ℵ₁ : Cardinal.{0}) := by
      simpa only [Cardinal.lift_id, Cardinal.mk_nat] using Cardinal.aleph0_lt_aleph_one
    have hinter : (⋂ n : ℕ, {x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁ | g x a ≠ n}) ∈
        (U : Filter (FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁)) :=
      (cardinal_iInter_mem_lift (U : Filter (FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁)) hnat_lt
        fun n ↦ {x : FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁ | g x a ≠ n}).mpr hnot_mem
    obtain ⟨x, hx⟩ := U.nonempty_of_mem hinter
    exact Set.mem_iInter.mp hx (g x a) rfl
  let n : I → ℕ := fun a ↦ Classical.choose (hcoord a)
  have hnot_inj : ¬ Function.Injective n := fun hinj ↦
    not_lt_of_ge (by
      simpa only [I, Cardinal.mk_ord_toType, Cardinal.mk_nat] using
        Cardinal.mk_le_of_injective hinj) Cardinal.aleph0_lt_aleph_one
  dsimp [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hnab, hab⟩ := hnot_inj
  have hinter : ({x | a ∈ x.1} ∩ {x | b ∈ x.1} ∩ {x | g x a = n a} ∩ {x | g x b = n b}) ∈
      (U : Filter (FineSubsets (ℵ₁ : Cardinal.{0}) ℵ₁)) :=
    U.inter_sets (U.inter_sets (U.inter_sets (hU_fine a) (hU_fine b))
      (Classical.choose_spec (hcoord a))) (Classical.choose_spec (hcoord b))
  obtain ⟨x, hx⟩ := U.nonempty_of_mem hinter
  rcases hx with ⟨⟨⟨ha, hb⟩, hga⟩, hgb⟩
  have heq_g : g x a = g x b := hga.trans (hnab.trans hgb.symm)
  dsimp only [g] at heq_g
  simp only [show a ∈ x.1 from ha, show b ∈ x.1 from hb, dite_true] at heq_g
  exact hab (congrArg Subtype.val (Classical.choose_spec (hex_inj x) heq_g))

/-- When `μ = κ`, downward subset-closed families of `< κ`-sized theories trivially satisfy
`(1) ↔ (2)` because `smallSubsetsSet sets κ = sets`, so Theorem 4's converse fails at
`κ = lam = ℵ₁` without `μ = Order.succ lam`. -/
theorem smallSubsets_equiv_self_of_kappa_eq_mu {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {C : Type uC} (sets : Set (L[[C]].TheoryInf ι))
    (hclosed : IsTheorySubsetClosed sets)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uκ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uκ} κ) :
    (∃ P : InfConsistencyProperty L ι κ C κ, P.sets = sets) ↔
      (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ) := by
  rw [smallSubsetsSet_eq_self_of_card_lt hclosed hcard]

/-- Sharpness counterexample showing Theorem 4 `(2) → (1)` fails without `IsSmallSaturated`:
the family `sets` of `< ℵ₀`-sized satisfiable theories satisfies `(2)` at `κ = ℵ₀`,
`IsTheorySubsetClosed`, `IsConstPermInvariant`, `#C = ℵ₁ = Order.succ ℵ₀`, and
`IsLambdaStronglyCompact ℵ₀ ℵ₀`, yet fails clause `(c4)` at `μ = Order.succ ℵ₀`. -/
theorem theorem_2_fails_without_smallSaturated :
    let C : Type 0 := (ℵ₁ : Cardinal.{0}).ord.ToType
    let hC_κ : Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0, 0} #C :=
      Cardinal.lift_le.mpr (Cardinal.mk_ord_toType ℵ₁ ▸ Cardinal.aleph0_lt_aleph_one.le)
    let sets := (InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
      (L := Language.empty) (ι := ℕ) Cardinal.isRegular_aleph0 le_rfl hC_κ).sets
    (#C : Cardinal.{0}) = Order.succ (ℵ₀ : Cardinal.{0}) ∧
    Cardinal.IsLambdaStronglyCompact (ℵ₀ : Cardinal.{0}) (ℵ₀ : Cardinal.{0}) ∧
    IsTheorySubsetClosed sets ∧
    IsConstPermInvariant sets ∧
    (∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) ∧
    (∀ σ ∈ sets, #σ < Order.succ (ℵ₀ : Cardinal.{0})) ∧
    (∃ Q : InfConsistencyProperty Language.empty ℕ (ℵ₀ : Cardinal.{0}) C
      (ℵ₀ : Cardinal.{0}), Q.sets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0})) ∧
    ¬ ∃ P : InfConsistencyProperty Language.empty ℕ (ℵ₀ : Cardinal.{0}) C
      (Order.succ (ℵ₀ : Cardinal.{0})), P.sets = sets := by
  intro C hC_κ sets
  let P₀ := InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
    (L := Language.empty) (ι := ℕ) Cardinal.isRegular_aleph0 le_rfl hC_κ
  refine ⟨(Cardinal.mk_ord_toType ℵ₁).trans Cardinal.succ_aleph0.symm,
    isLambdaStronglyCompact_aleph0 le_rfl,
    InfConsistencyProperty.isSubsetClosed_ofSatisfiable Cardinal.isRegular_aleph0 le_rfl hC_κ,
    InfConsistencyProperty.isConstPermInvariant_ofSatisfiable Cardinal.isRegular_aleph0
      le_rfl hC_κ,
    P₀.isInf, fun σ hσ ↦ ?_, ?_, ?_⟩
  · have hlt : #σ < (ℵ₀ : Cardinal.{0}) := by
      simpa only [Cardinal.lift_id] using P₀.card_lt σ hσ
    exact hlt.trans (Order.lt_succ ℵ₀)
  · exact ⟨P₀, (smallSubsetsSet_eq_self_of_card_lt
      (InfConsistencyProperty.isSubsetClosed_ofSatisfiable Cardinal.isRegular_aleph0 le_rfl hC_κ)
      P₀.card_lt).symm⟩
  · rintro ⟨P, hP⟩
    let φ : Language.empty[[C]].BoundedFormulaInf ℕ Empty 1 :=
      BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))
    let σ : Language.empty[[C]].TheoryInf ℕ := {φ.all}
    have hσ_mem : σ ∈ sets := by
      rw [InfConsistencyProperty.mem_sets, InfConsistencyProperty.mem_ofSatisfiable_iff]
      refine ⟨fun ψ hψ ↦ ?_, card_lt_aleph0_lift (Set.finite_singleton _), ?_⟩
      · rw [Set.mem_singleton_iff.mp hψ]; exact (isInfFormula_equal _ _).all
      · let : Language.empty.Structure ℕ := Language.emptyStructure
        let S_N : Language.empty[[C]].Structure ℕ :=
          @withConstantsStructure Language.empty ℕ Language.emptyStructure C
            (constantsOn.structure fun _ ↦ 0)
        refine (TheoryInf.isSatisfiableIn_iff).mpr ⟨ℕ, S_N, inferInstance, ?_⟩
        rw [TheoryInf.model_singleton_iff, SentenceInf.realize_def,
          FormulaInf.realize_def, realize_all]
        intro x; rw [realize_equal]
    obtain ⟨e⟩ := (Cardinal.lift_mk_le' (α := ℕ) (β := C)).mp
      (by simpa only [Cardinal.lift_id, Cardinal.mk_nat] using hC_κ)
    let D : Set C := Set.range e
    have hD_lt : Cardinal.lift.{0, 0} #D <
        Cardinal.lift.{0, 0} (Order.succ (ℵ₀ : Cardinal.{0})) := by
      have hDc : #D = (ℵ₀ : Cardinal.{0}) := by
        simpa only [Cardinal.lift_id, Cardinal.mk_nat] using
          Cardinal.mk_range_eq_of_injective e.injective
      simpa only [Cardinal.lift_id, hDc] using Order.lt_succ (ℵ₀ : Cardinal.{0})
    have hτ := P.all_mem σ (hP.symm ▸ hσ_mem) {φ} (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ rfl) D
      hD_lt
    rw [hP] at hτ
    dsimp only [sets] at hτ
    rw [InfConsistencyProperty.mem_sets, InfConsistencyProperty.mem_ofSatisfiable_iff] at hτ
    let g : ℕ → Language.empty[[C]].SentenceInf ℕ := fun n ↦
      BoundedFormulaInf.equal (Language.empty.con (e n)).term (Language.empty.con (e n)).term
    have hginj : Function.Injective g := fun a b hab ↦
      e.injective (term_con_inj (L := Language.empty) (BoundedFormulaInf.equal.inj hab).1)
    have hg_sub : Set.range g ⊆
        σ ∪ {ψ | ∃ χ ∈ ({φ} : Set _), ∃ c ∈ D, ψ = χ.inst (Language.empty.con c).term} := by
      rintro _ ⟨n, rfl⟩
      exact Or.inr ⟨φ, rfl, e n, ⟨n, rfl⟩,
        by dsimp [g, φ]; rw [BoundedFormulaInf.inst_def, substBounds_equal]; rfl⟩
    exact not_lt_of_ge (Cardinal.aleph0_le_mk_iff.mpr
        ((Set.infinite_range_of_injective hginj).mono hg_sub).to_subtype)
      (by simpa only [Cardinal.lift_id] using hτ.2.1)

/-- Sharpness counterexample showing Theorem 4 `(2) → (1)` fails when `#C = lam`
(`< Order.succ lam`) instead of `#C ≥ Order.succ lam`: at `κ = ℵ₀`, `lam = ℵ₀`,
`μ = Order.succ ℵ₀`, `C = ℕ`, `smallSatFamily` satisfies `(2)` and every structural hypothesis,
yet fails `(c9)` on `{k ≠ c_n | n : ℕ}` and `T = {k}`. -/
theorem theorem_2_fails_with_card_C_eq_lam :
    let L : Language.{0, 0} :=
      { Functions := fun | 0 => PUnit | _ + 1 => PEmpty
        Relations := fun _ ↦ PEmpty }
    let μ : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
    let sets := smallSatFamily.{0, 0, 0, 0, 0, 0, 0} L ℕ (ℵ₀ : Cardinal.{0}) μ ℕ
    (#ℕ : Cardinal.{0}) = (ℵ₀ : Cardinal.{0}) ∧
    Cardinal.IsLambdaStronglyCompact (ℵ₀ : Cardinal.{0}) (ℵ₀ : Cardinal.{0}) ∧
    IsTheorySubsetClosed sets ∧
    IsSmallSaturated (ℵ₀ : Cardinal.{0}) μ sets ∧
    IsConstPermInvariant sets ∧
    (∃ Q : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}),
      Q.sets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0})) ∧
    ¬ ∃ P : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) ℕ μ, P.sets = sets := by
  intro L μ sets
  have hQ : ∃ Q : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}),
      Q.sets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0}) :=
    ⟨InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
        Cardinal.isRegular_aleph0 le_rfl (by simp),
      InfConsistencyProperty.ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily_succ
        Cardinal.isRegular_aleph0 le_rfl (by simp)⟩
  refine ⟨Cardinal.mk_nat, isLambdaStronglyCompact_aleph0 le_rfl,
    isTheorySubsetClosed_smallSatFamily, isSmallSaturated_smallSatFamily,
    isConstPermInvariant_smallSatFamily, hQ, ?_⟩
  rintro ⟨P, hP⟩
  let kTerm : L[[ℕ]].Term (Empty ⊕ Fin 0) := Term.func (Sum.inl PUnit.unit) Fin.elim0
  let σ : L[[ℕ]].TheoryInf ℕ :=
    Set.range fun n : ℕ ↦ (BoundedFormulaInf.equal kTerm (L.con n).term).not
  have hσ_inj : Function.Injective (fun n : ℕ ↦
      (BoundedFormulaInf.equal kTerm (L.con n).term : L[[ℕ]].SentenceInf ℕ).not) := fun _ _ h ↦
    term_con_inj (L := L) (BoundedFormulaInf.equal.inj (BoundedFormulaInf.imp.inj h).1).2
  have hσ_mem : σ ∈ sets := by
    rw [mem_smallSatFamily_iff]
    refine ⟨by rintro _ ⟨n, rfl⟩; exact (isInfFormula_equal _ _).not, ?_, ?_⟩
    · have hle : #σ ≤ (ℵ₀ : Cardinal.{0}) := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _)
      simpa only [Cardinal.lift_id] using hle.trans_lt (Order.lt_succ ℵ₀)
    · intro s hs hscard
      obtain ⟨m, hm⟩ := finite_nat_exists_notMem
        ((finite_of_lift_lt_aleph0 hscard).preimage hσ_inj.injOn)
      let S_L : L.Structure ℕ :=
        { funMap := fun {l} f _ ↦ match l with | 0 => m | _ + 1 => f.elim
          RelMap := fun {_} R _ ↦ R.elim }
      let S_N : L[[ℕ]].Structure ℕ := @withConstantsStructure L ℕ S_L ℕ (constantsOn.structure id)
      refine (TheoryInf.isSatisfiableIn_iff).mpr ⟨ℕ, S_N, inferInstance, ?_⟩
      rw [TheoryInf.model_iff]
      intro φ hφs; obtain ⟨n, rfl⟩ := hs hφs
      rw [realize_not_equal_sent (S := S_N)]; change m ≠ n; rintro rfl; exact hm hφs
  have hT_lt : Cardinal.lift.{0, 0} #({kTerm} : Set (L[[ℕ]].Term (Empty ⊕ Fin 0))) <
      Cardinal.lift.{0, 0} μ :=
    (card_lt_aleph0_lift (Set.finite_singleton kTerm)).trans
      (Cardinal.lift_lt.mpr (Order.lt_succ ℵ₀))
  obtain ⟨w, hw⟩ := P.eq_name σ (hP.symm ▸ hσ_mem) {kTerm} hT_lt
  rw [hP, mem_smallSatFamily_iff] at hw
  let m := w kTerm
  let t : L[[ℕ]].TheoryInf ℕ :=
    {(BoundedFormulaInf.equal kTerm (L.con m).term).not,
      BoundedFormulaInf.equal (L.con m).term kTerm}
  have ht_sub : t ⊆ σ ∪ {ψ | ∃ u ∈ ({kTerm} : Set _),
      ψ = BoundedFormulaInf.equal (L.con (w u)).term u} := by
    rintro ψ (rfl | rfl) <;> [exact Or.inl ⟨m, rfl⟩; exact Or.inr ⟨kTerm, rfl, rfl⟩]
  obtain ⟨M, S_M, _, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp
    (hw.2.2 t ht_sub (card_lt_aleph0_lift ((Set.finite_singleton _).insert _)))
  have h1 := @TheoryInf.Model.realize_of_mem L[[ℕ]] ℕ t M S_M hM _ (Set.mem_insert _ _)
  have h2 := @TheoryInf.Model.realize_of_mem L[[ℕ]] ℕ t M S_M hM _ (Set.mem_insert_of_mem _ rfl)
  rw [realize_not_equal_sent (S := S_M)] at h1
  rw [realize_equal_sent (S := S_M)] at h2
  exact h1 h2.symm

private theorem validModel_fresh_update {L : Language.{0, 0}} {α : Type 0}
    {s : L[[ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType]].TheoryInf ℕ}
    (hs_inf : ∀ φ ∈ s, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) (hs_fin : s.Finite)
    {M : Type 0} (S_M : L[[ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType]].Structure M)
    (hinv : ∀ b : (ℵ₁ : Cardinal.{0}).ord.ToType,
      @Structure.funMap L[[_]] M S_M 0 (L.con (Sum.inr b)) Fin.elim0 =
        @Structure.funMap L[[_]] M S_M 0 (L.con (Sum.inl 0)) Fin.elim0)
    (hM : @TheoryInf.Model L[[_]] ℕ s M S_M)
    {A : Set α} (hA : A.Finite) (supp : α → Set (ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType))
    (hsupp : ∀ a ∈ A, (supp a).Finite) (val : α → M) :
    let C := ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType
    ∃ (w : α → C) (S_M' : L[[C]].Structure M),
      (∀ b : (ℵ₁ : Cardinal.{0}).ord.ToType,
        @Structure.funMap L[[C]] M S_M' 0 (L.con (Sum.inr b)) Fin.elim0 =
          @Structure.funMap L[[C]] M S_M' 0 (L.con (Sum.inl 0)) Fin.elim0) ∧
      @TheoryInf.Model L[[C]] ℕ s M S_M' ∧
      (∀ a ∈ A, @Term.realize L[[C]] M S_M' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (L.con (w a)).term = val a) ∧
      (∀ (φ : L[[C]].BoundedFormulaInf ℕ Empty 1) (m : M),
        φ.constantSupport ⊆ ⋃ χ ∈ s, χ.constantSupport →
        @BoundedFormulaInf.Realize L[[C]] ℕ Empty M S_M 1 φ Empty.elim (fun _ ↦ m) →
        @BoundedFormulaInf.Realize L[[C]] ℕ Empty M S_M' 1 φ Empty.elim (fun _ ↦ m)) ∧
      (∀ a ∈ A, ∀ (t : L[[C]].Term (Empty ⊕ Fin 0)),
        t.constantSupport ⊆ supp a →
        @Term.realize L[[C]] M S_M' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t =
          @Term.realize L[[C]] M S_M (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t) := by
  classical
  intro C
  have hcs_fin : (⋃ φ ∈ s, φ.constantSupport).Finite := hs_fin.biUnion fun φ hφ ↦
    finite_of_lift_lt_aleph0
      (card_constantSupport_lt Cardinal.isRegular_aleph0 le_rfl (hs_inf φ hφ))
  let usedNat : Set ℕ :=
    {n : ℕ | Sum.inl n ∈ (⋃ φ ∈ s, φ.constantSupport) ∪ ⋃ a ∈ A, supp a} ∪ {0}
  have hused_fin : usedNat.Finite :=
    ((hcs_fin.union (hA.biUnion hsupp)).preimage Sum.inl_injective.injOn).union
      (Set.finite_singleton 0)
  let M₀ : ℕ := hused_fin.toFinset.sup id + 1
  have hM₀ : ∀ k : ℕ, M₀ + k ∉ usedNat := fun k hk ↦ by
    have hle : M₀ + k ≤ hused_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hused_fin.mem_toFinset.mpr hk)
    omega
  have : Fintype A := hA.fintype
  let eqv := Fintype.equivFin A
  let w : α → C := fun a ↦ if h : a ∈ A then Sum.inl (M₀ + (eqv ⟨a, h⟩).1) else Sum.inl 0
  have hwnz : ∀ a ∈ A, ∃ k : ℕ, k ≠ 0 ∧ w a = Sum.inl k := fun a ha ↦
    ⟨M₀ + (eqv ⟨a, ha⟩).1, fun h0 ↦ hM₀ _ (Set.mem_union_right _ (Set.mem_singleton_iff.mpr h0)),
      by dsimp [w]; simp only [ha, dite_true]⟩
  have hwinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, w a₁ = w a₂ → a₁ = a₂ := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    dsimp [w] at heq; simp only [ha₁, ha₂, dite_true] at heq
    exact congrArg Subtype.val (eqv.injective (Fin.ext (Nat.add_left_cancel (Sum.inl.inj heq))))
  have hws : ∀ a ∈ A, w a ∉ ⋃ φ ∈ s, φ.constantSupport := fun a ha hmem ↦ by
    dsimp [w] at hmem; simp only [ha, dite_true] at hmem; exact hM₀ _ (Or.inl (Or.inl hmem))
  have hw_supp : ∀ a ∈ A, ∀ b ∈ A, w a ∉ supp b := fun a ha b hb hmem ↦ by
    dsimp [w] at hmem; simp only [ha, dite_true] at hmem
    exact hM₀ _ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨b, hb, hmem⟩)))
  let S_L : L.Structure M := (L.lhomWithConstants C).reduct M
  let e : C → M := fun c ↦ @Structure.funMap L[[C]] M S_M 0 (L.con c) Fin.elim0
  let e' : C → M := fun c ↦ if hc : ∃ a ∈ A, w a = c then val hc.choose else e c
  let S_e : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e)
  let S_M' : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e')
  have he_eq : S_e = S_M := @withConstantsStructure_reduct_eq L C M S_M
  have he_on_s : Set.EqOn e e' (⋃ φ ∈ s, φ.constantSupport) := fun c hc ↦ by
    dsimp [e']; split_ifs with h
    · obtain ⟨a, ha, hwa⟩ := h; exact False.elim (hws a ha (hwa ▸ hc))
    · rfl
  have hnot_eq : ∀ c : C, (∀ k : ℕ, k ≠ 0 → c ≠ Sum.inl k) → e' c = e c := fun c hc ↦ by
    dsimp [e']; split_ifs with h
    · obtain ⟨a, ha, hwa⟩ := h; obtain ⟨k, hk, hwk⟩ := hwnz a ha
      exact False.elim (hc k hk (hwa.symm.trans hwk))
    · rfl
  have hM_e : @TheoryInf.Model L[[C]] ℕ s M S_e :=
    (congrArg (fun inst ↦ @TheoryInf.Model L[[C]] ℕ s M inst) he_eq.symm).mp hM
  refine ⟨w, S_M', fun b ↦ ?_,
    (@TheoryInf.model_iff L[[C]] ℕ s M S_M').mpr fun ψ hψ ↦ by
      have hψe := @TheoryInf.Model.realize_of_mem L[[C]] ℕ s M S_e hM_e ψ hψ
      rw [@SentenceInf.realize_def L[[C]] ℕ ψ M S_e,
        @FormulaInf.realize_def L[[C]] ℕ Empty M S_e ψ Empty.elim] at hψe
      rw [@SentenceInf.realize_def L[[C]] ℕ ψ M S_M',
        @FormulaInf.realize_def L[[C]] ℕ Empty M S_M' ψ Empty.elim]
      exact (BoundedFormulaInf.realize_congr_of_eqOn_constantSupport ψ
        (he_on_s.mono (Set.subset_biUnion_of_mem hψ)) Empty.elim default).mp hψe,
    fun a ha ↦ ?_, fun φ m hsub hm ↦ ?_, fun a ha t hsub ↦ ?_⟩
  · change e' (Sum.inr b) = e' (Sum.inl 0)
    rw [hnot_eq _ (fun _ _ ↦ Sum.inr_ne_inl), hnot_eq _ (fun _ hk h ↦ hk (Sum.inl.inj h).symm)]
    exact hinv b
  · have hc : ∃ a' ∈ A, w a' = w a := ⟨a, ha, rfl⟩
    change e' (w a) = val a; dsimp [e']; simp only [hc, dite_true]
    exact congrArg val (hwinj _ hc.choose_spec.1 _ ha hc.choose_spec.2)
  · rw [← BoundedFormulaInf.realize_congr_of_eqOn_constantSupport φ
      (he_on_s.mono hsub) Empty.elim (fun _ ↦ m)]
    exact (congrArg (fun inst ↦
      @BoundedFormulaInf.Realize L[[C]] ℕ Empty M inst 1 φ Empty.elim (fun _ ↦ m))
      he_eq.symm).mp hm
  · rw [← he_eq]
    exact (Term.realize_congr_of_eqOn_constantSupport t (fun c hc ↦ by
      dsimp [e']; split_ifs with h
      · obtain ⟨b, hb, hwb⟩ := h; exact False.elim (hw_supp b hb a ha (hwb ▸ hsub hc))
      · rfl) (Sum.elim Empty.elim default)).symm

private noncomputable def validConstProp (L : Language.{0, 0}) :
    let C : Type 0 := ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType
    let μ : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
    let IsValidSat : L[[C]].TheoryInf ℕ → Prop := fun s ↦
      ∃ (M : Type 0) (S : L[[C]].Structure M), Nonempty M ∧
        (∀ b : (ℵ₁ : Cardinal.{0}).ord.ToType,
          @Structure.funMap L[[C]] M S 0 (L.con (Sum.inr b)) Fin.elim0 =
            @Structure.funMap L[[C]] M S 0 (L.con (Sum.inl 0)) Fin.elim0) ∧
        @TheoryInf.Model L[[C]] ℕ s M S
    let sets : Set (L[[C]].TheoryInf ℕ) :=
      {σ | (∀ φ ∈ σ, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) ∧ #σ < μ ∧
        ∀ s ⊆ σ, #s < (ℵ₀ : Cardinal.{0}) → IsValidSat s}
    {Q : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) C (ℵ₀ : Cardinal.{0}) //
      Q.sets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0})} := by
  classical
  intro C μ IsValidSat sets
  let validSets : Set (L[[C]].TheoryInf ℕ) :=
    {s | (∀ φ ∈ s, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) ∧ #s < (ℵ₀ : Cardinal.{0}) ∧ IsValidSat s}
  have hvalid_eq : validSets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0}) := by
    ext s; rw [mem_smallSubsetsSet_iff]
    refine ⟨fun ⟨hinf, hcard, M, S, hne, hinv, hM⟩ ↦
        ⟨s, ⟨hinf, hcard.trans (Order.lt_succ ℵ₀), fun t ht _ ↦ ⟨M, S, hne, hinv, hM.mono ht⟩⟩,
          subset_rfl, by simpa only [Cardinal.lift_id] using hcard⟩,
      fun ⟨σ, hσ, hsσ, hcard⟩ ↦ ⟨fun φ hφ ↦ hσ.1 φ (hsσ hφ),
        by simpa only [Cardinal.lift_id] using hcard,
        hσ.2.2 s hsσ (by simpa only [Cardinal.lift_id] using hcard)⟩⟩
  have step_same : ∀ {s t : L[[C]].TheoryInf ℕ} {M : Type 0} {S_M : L[[C]].Structure M},
      s ∈ validSets → Nonempty M →
      (∀ b, @Structure.funMap L[[C]] M S_M 0 (L.con (Sum.inr b)) Fin.elim0 =
        @Structure.funMap L[[C]] M S_M 0 (L.con (Sum.inl 0)) Fin.elim0) →
      @TheoryInf.Model L[[C]] ℕ s M S_M → (∀ ψ ∈ t, IsInfFormula (ℵ₀ : Cardinal.{0}) ψ) →
      t.Finite → @TheoryInf.Model L[[C]] ℕ t M S_M → s ∪ t ∈ validSets := by
    intro s t M S_M hs hne hinv hM ht_inf ht_fin ht_mod
    let : L[[C]].Structure M := S_M
    exact ⟨fun _ h ↦ h.elim (hs.1 _) (ht_inf _),
      ((finite_of_card_lt_aleph0 hs.2.1).union ht_fin).lt_aleph0,
      _, _, hne, hinv, (TheoryInf.model_union_iff).mpr ⟨hM, ht_mod⟩⟩
  have hinj_ex : Function.Injective
      (BoundedFormulaInf.ex : L[[C]].BoundedFormulaInf ℕ Empty 1 → _) := fun _ _ h ↦
    (BoundedFormulaInf.imp.inj (BoundedFormulaInf.all.inj (BoundedFormulaInf.imp.inj h).1)).1
  refine ⟨{
    sets := validSets
    isInf := fun _ hs ↦ hs.1
    card_lt := fun _ hs ↦ by simpa only [Cardinal.lift_id] using hs.2.1
    no_contradiction := fun _ hs _ hφ hnφ ↦ by
      obtain ⟨_, _, _, _, hM⟩ := hs.2.2; exact hM.not_notMem hφ hnφ
    not_mem := fun s hs S hS ↦ by
      have hS_fin := finite_of_mapsTo_inj (finite_of_card_lt_aleph0 hs.2.1)
        (fun _ _ h ↦ (BoundedFormulaInf.imp.inj h).1) hS
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      refine step_same hs hne hinv hM (fun _ ⟨φ, hφ, h⟩ ↦ h ▸ isInfFormula_moveNeg
          (isInfFormula_not_iff.mp (hs.1 _ (hS φ hφ)))) (hS_fin.image _)
        ((TheoryInf.model_iff).mpr fun _ ⟨φ, hφ, h⟩ ↦ h ▸ by
          have hnot := (SentenceInf.realize_not).mp (hM.realize_of_mem (hS φ hφ))
          rw [SentenceInf.realize_def, FormulaInf.realize_def] at hnot ⊢
          exact (realize_moveNeg (isInfFormula_not_iff.mp (hs.1 _ (hS φ hφ)))
            Empty.elim default).mpr hnot)
    iInf_mem := fun s hs S hS ↦ by
      have hS_fin := finite_of_mapsTo_inj (finite_of_card_lt_aleph0 hs.2.1)
        (fun _ _ ↦ BoundedFormulaInf.iInf.inj) hS
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      refine step_same hs hne hinv hM (fun _ h ↦ ?_) (hS_fin.biUnion fun φs hφs ↦
          finite_of_lift_lt_aleph0 (isInfFormula_iInf_iff.mp (hs.1 _ (hS φs hφs))).2)
        ((TheoryInf.model_iff).mpr fun _ h ↦ ?_)
      · obtain ⟨φs, hφs, i, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using h
        exact (isInfFormula_iInf_iff.mp (hs.1 _ (hS φs hφs))).1 i
      · obtain ⟨φs, hφs, i, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using h
        exact (SentenceInf.realize_iInf).mp (hM.realize_of_mem (hS φs hφs)) i
    all_mem := fun s hs S hS D hD ↦ by
      have hS_fin := finite_of_mapsTo_inj (finite_of_card_lt_aleph0 hs.2.1)
        (fun _ _ ↦ BoundedFormulaInf.all.inj) hS
      have himg_fin : {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term}.Finite :=
        ((hS_fin.prod (finite_of_lift_lt_aleph0 hD)).image
          fun p ↦ p.1.inst (L.con p.2).term).subset
          fun _ ⟨φ, hφ, c, hc, hψ⟩ ↦ ⟨(φ, c), ⟨hφ, hc⟩, hψ.symm⟩
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      exact step_same hs hne hinv hM
        (fun _ ⟨φ, hφ, _, _, h⟩ ↦ h ▸ (isInfFormula_all_iff.mp (hs.1 _ (hS φ hφ))).inst _)
        himg_fin ((TheoryInf.model_iff).mpr fun _ ⟨φ, hφ, _, _, h⟩ ↦
          h ▸ SentenceInf.realize_inst_of_realize_all (hM.realize_of_mem (hS φ hφ)) _)
    iSup_mem := fun s hs S hS ↦ by
      have hS_fin := finite_of_mapsTo_inj (finite_of_card_lt_aleph0 hs.2.1)
        (fun _ _ ↦ BoundedFormulaInf.iSup.inj) hS
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      have hex : ∀ φs : S, ∃ i : ℕ, SentenceInf.Realize (φs.1 i) M :=
        fun φs ↦ SentenceInf.realize_iSup.mp (hM.realize_of_mem (hS φs.1 φs.2))
      let χ : (ℕ → L[[C]].SentenceInf ℕ) → L[[C]].SentenceInf ℕ := fun φs ↦
        if h : φs ∈ S then φs (Classical.choose (hex ⟨φs, h⟩)) else .falsum
      refine ⟨χ, fun φs hφs ↦ by dsimp [χ]; simp only [hφs, dite_true]; exact ⟨_, rfl⟩,
        step_same hs hne hinv hM (fun _ ⟨φs, hφs, h⟩ ↦ h ▸ by
            dsimp [χ]; simp only [hφs, dite_true]
            exact (isInfFormula_iSup_iff.mp (hs.1 _ (hS φs hφs))).1 _) (hS_fin.image χ)
          ((TheoryInf.model_iff).mpr fun _ ⟨φs, hφs, h⟩ ↦ h ▸ by
            dsimp [χ]; simp only [hφs, dite_true]; exact Classical.choose_spec (hex ⟨φs, hφs⟩))⟩
    ex_mem := fun s hs S hS ↦ by
      have hs_fin : s.Finite := finite_of_card_lt_aleph0 hs.2.1
      have hS_fin := finite_of_mapsTo_inj hs_fin hinj_ex hS
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      have hex : ∀ φ ∈ S, ∃ m : M,
          @BoundedFormulaInf.Realize L[[C]] ℕ Empty M S_M 1 φ Empty.elim (fun _ ↦ m) := by
        intro φ hφ
        let : L[[C]].Structure M := S_M
        have hr := @TheoryInf.Model.realize_of_mem L[[C]] ℕ s M S_M hM φ.ex (hS φ hφ)
        rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_ex] at hr
        obtain ⟨m, hm⟩ := hr; exact ⟨m, by simpa only [Fin.snoc_zero] using hm⟩
      let val : L[[C]].BoundedFormulaInf ℕ Empty 1 → M := fun φ ↦
        if h : φ ∈ S then Classical.choose (hex φ h) else Classical.arbitrary M
      obtain ⟨w, S_M', hinv', hM', hterm', hcongr, _⟩ := validModel_fresh_update hs.1 hs_fin S_M
        hinv hM hS_fin (fun _ ↦ ∅) (fun _ _ ↦ Set.finite_empty) val
      refine ⟨w, fun ψ hψ ↦ hψ.elim (hs.1 _) fun ⟨φ, hφ, h⟩ ↦ h ▸
          (isInfFormula_ex_iff.mp (hs.1 _ (hS φ hφ))).inst _,
        (hs_fin.union (finite_setOf_exists hS_fin _)).lt_aleph0, M, S_M', hne, hinv', by
          let : L[[C]].Structure M := S_M'
          rw [TheoryInf.model_union_iff]
          refine ⟨hM', (TheoryInf.model_iff).mpr fun ψ ⟨φ, hφ, h⟩ ↦ h ▸ ?_⟩
          have hsub : φ.constantSupport ⊆ ⋃ χ ∈ s, χ.constantSupport := by
            rw [← BoundedFormulaInf.constantSupport_ex φ]
            exact Set.subset_biUnion_of_mem (hS φ hφ)
          have hm := hcongr φ (val φ) hsub (by
            dsimp [val]; simp only [hφ, dite_true]; exact Classical.choose_spec (hex φ hφ))
          rw [SentenceInf.realize_def, BoundedFormulaInf.realize_inst]
          simpa only [hterm' φ hφ] using hm⟩
    eq_symm := fun s hs S hS ↦ by
      have hS_fin := finite_of_mapsTo_inj (finite_of_card_lt_aleph0 hs.2.1)
        (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (term_con_inj (BoundedFormulaInf.equal.inj h).1)
          (term_con_inj (BoundedFormulaInf.equal.inj h).2)) hS
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      exact step_same hs hne hinv hM (fun _ ⟨_, _, h⟩ ↦ h ▸ isInfFormula_equal _ _)
        (finite_setOf_exists hS_fin _) ((TheoryInf.model_iff).mpr fun _ ⟨p, hp, h⟩ ↦
          h ▸ ((realize_equal_sent (S := S_M)).mpr
            ((realize_equal_sent (S := S_M)).mp (hM.realize_of_mem (hS p hp))).symm))
    eq_subst := fun s hs S hS_card hS ↦ by
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let : L[[C]].Structure M := S_M
      refine step_same hs hne hinv hM (fun _ ⟨t, ht, h⟩ ↦ h ▸ (hS t ht).1.inst _)
        (finite_setOf_exists (finite_of_lift_lt_aleph0 hS_card) _)
        ((TheoryInf.model_iff).mpr fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_)
      have heq : @SentenceInf.Realize L[[C]] ℕ
          (BoundedFormulaInf.equal t.2.2 (L.con t.2.1).term) M S_M :=
        (realize_equal_sent (S := S_M)).mpr
          ((realize_equal_sent (S := S_M)).mp (hM.realize_of_mem (hS t ht).2.2)).symm
      exact SentenceInf.realize_inst_of_realize_equal heq (hM.realize_of_mem (hS t ht).2.1)
    eq_name := fun s hs T hT ↦ by
      have hs_fin : s.Finite := finite_of_card_lt_aleph0 hs.2.1
      have hT_fin : T.Finite := finite_of_lift_lt_aleph0 hT
      obtain ⟨M, S_M, hne, hinv, hM⟩ := hs.2.2
      let val : L[[C]].Term (Empty ⊕ Fin 0) → M :=
        fun t ↦ @Term.realize L[[C]] M S_M (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t
      obtain ⟨w, S_M', hinv', hM', hterm', _, hterm_t⟩ := validModel_fresh_update hs.1 hs_fin S_M
        hinv hM hT_fin Term.constantSupport (fun t _ ↦ t.finite_constantSupport) val
      refine ⟨w, fun ψ hψ ↦ hψ.elim (hs.1 _) fun ⟨_, _, h⟩ ↦ h ▸ isInfFormula_equal _ _,
        (hs_fin.union (finite_setOf_exists hT_fin _)).lt_aleph0, M, S_M', hne, hinv', by
          let : L[[C]].Structure M := S_M'
          rw [TheoryInf.model_union_iff]
          refine ⟨hM', (TheoryInf.model_iff).mpr fun ψ ⟨t, ht, h⟩ ↦ h ▸ ?_⟩
          rw [realize_equal_sent, hterm' t ht, hterm_t t ht t subset_rfl]⟩
  }, hvalid_eq⟩

/-- Sharpness counterexample showing Theorem 4 `(2) → (1)` fails without `IsConstPermInvariant`:
at `κ = ℵ₀`, `lam = ℵ₀`, `μ = Order.succ ℵ₀ = ℵ₁`, `C = ℕ ⊕ ℵ₁.ord.ToType` (`#C = μ`), over
a language with one `0`-ary function symbol `k`, the family `sets` of `< μ`-sized theories whose
finite subsets have a model with `c_{(inr b)} = c_{(inl 0)}` for all `b` satisfies `(2)`,
`IsTheorySubsetClosed`, and `IsSmallSaturated`, yet fails `(c9)` on `{k ≠ inl n | n : ℕ}` and
`T = {k}`. -/
theorem theorem_2_fails_without_constPermInvariant :
    let L : Language.{0, 0} :=
      { Functions := fun | 0 => PUnit | _ + 1 => PEmpty
        Relations := fun _ ↦ PEmpty }
    let C : Type 0 := ℕ ⊕ (ℵ₁ : Cardinal.{0}).ord.ToType
    let μ : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
    let IsValidSat : L[[C]].TheoryInf ℕ → Prop := fun s ↦
      ∃ (M : Type 0) (S : L[[C]].Structure M), Nonempty M ∧
        (∀ b : (ℵ₁ : Cardinal.{0}).ord.ToType,
          @Structure.funMap L[[C]] M S 0 (L.con (Sum.inr b)) Fin.elim0 =
            @Structure.funMap L[[C]] M S 0 (L.con (Sum.inl 0)) Fin.elim0) ∧
        @TheoryInf.Model L[[C]] ℕ s M S
    let sets : Set (L[[C]].TheoryInf ℕ) :=
      {σ | (∀ φ ∈ σ, IsInfFormula (ℵ₀ : Cardinal.{0}) φ) ∧ #σ < μ ∧
        ∀ s ⊆ σ, #s < (ℵ₀ : Cardinal.{0}) → IsValidSat s}
    (#C : Cardinal.{0}) = μ ∧
    Cardinal.IsLambdaStronglyCompact (ℵ₀ : Cardinal.{0}) (ℵ₀ : Cardinal.{0}) ∧
    IsTheorySubsetClosed sets ∧
    IsSmallSaturated (ℵ₀ : Cardinal.{0}) μ sets ∧
    ¬ IsConstPermInvariant sets ∧
    (∃ Q : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) C (ℵ₀ : Cardinal.{0}),
      Q.sets = smallSubsetsSet sets (ℵ₀ : Cardinal.{0})) ∧
    ¬ ∃ P : InfConsistencyProperty L ℕ (ℵ₀ : Cardinal.{0}) C μ, P.sets = sets := by
  intro L C μ IsValidSat sets
  let mkStruct : ℕ → L[[C]].Structure ℕ := fun m ↦
    @withConstantsStructure L ℕ
      { funMap := fun {l} f _ ↦ match l with | 0 => m | _ + 1 => f.elim
        RelMap := fun {_} R _ ↦ R.elim }
      C (constantsOn.structure fun | Sum.inl n => n | Sum.inr _ => 0)
  have hC_card : (#C : Cardinal.{0}) = μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mk_ord_toType, Cardinal.add_eq_max le_rfl,
      max_eq_right Cardinal.aleph0_lt_aleph_one.le]
    exact Cardinal.succ_aleph0.symm
  have hsat : IsSmallSaturated (ℵ₀ : Cardinal.{0}) μ sets := by
    rw [isSmallSaturated_iff]
    intro σ hinf hcard hsub
    refine ⟨hinf, by simpa only [Cardinal.lift_id] using hcard, fun s hsσ hscard ↦ ?_⟩
    obtain ⟨τ, hτ, hsτ, _⟩ := mem_smallSubsetsSet_iff.mp
      (hsub s hsσ (by simpa only [Cardinal.lift_id] using hscard))
    exact hτ.2.2 s hsτ hscard
  have hclosed : IsTheorySubsetClosed sets :=
    hsat.isTheorySubsetClosed (fun _ hσ ↦ hσ.1) fun _ hσ ↦
      by simpa only [Cardinal.lift_id] using hσ.2.1
  have hnot_inv : ¬ IsConstPermInvariant sets := by
    intro hinv
    obtain ⟨b₀⟩ := Cardinal.mk_ne_zero_iff.mp
      (by rw [Cardinal.mk_ord_toType]
          exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne')
    let σ₁ : L[[C]].TheoryInf ℕ :=
      {(BoundedFormulaInf.equal (L.con (Sum.inl 0)).term (L.con (Sum.inl 1)).term).not}
    have hσ₁ : σ₁ ∈ sets := by
      refine ⟨fun _ h ↦ h ▸ (isInfFormula_equal _ _).not,
        (Set.finite_singleton _).lt_aleph0.trans (Order.lt_succ ℵ₀), fun s hs _ ↦
        ⟨ℕ, mkStruct 0, inferInstance, fun _ ↦ rfl, by
          let : L[[C]].Structure ℕ := mkStruct 0
          rw [TheoryInf.model_iff]
          intro _ hφs
          rw [Set.mem_singleton_iff.mp (hs hφs), realize_not_equal_sent]
          change (0 : ℕ) ≠ 1; omega⟩⟩
    let π : Equiv.Perm C := Equiv.swap (Sum.inl 1) (Sum.inr b₀)
    have hmem : (BoundedFormulaInf.equal (L.con (Sum.inl 0)).term (L.con (Sum.inr b₀)).term :
        L[[C]].SentenceInf ℕ).not ∈ (withConstantsPerm L π).toLHom.onBoundedFormulaInf '' σ₁ := by
      refine ⟨_, Set.mem_singleton _, ?_⟩
      rw [withConstantsPerm_toLHom, LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_equal,
        lhomWithConstantsMap_onTerm_con, lhomWithConstantsMap_onTerm_con,
        Equiv.swap_apply_of_ne_of_ne (by decide) Sum.inl_ne_inr, Equiv.swap_apply_left]
    obtain ⟨M, S_M, _, heq, hM⟩ := ((isConstPermInvariant_iff _).mp hinv π hσ₁).2.2 _
      (Set.singleton_subset_iff.mpr hmem) (Set.finite_singleton _).lt_aleph0
    let : L[[C]].Structure M := S_M
    have hreal := @TheoryInf.Model.realize_of_mem L[[C]] ℕ _ M S_M hM _ (Set.mem_singleton _)
    rw [realize_not_equal_sent, realize_con_term, realize_con_term] at hreal
    exact hreal (heq b₀).symm
  refine ⟨hC_card, isLambdaStronglyCompact_aleph0 le_rfl, hclosed, hsat, hnot_inv,
    ⟨(validConstProp L).1, (validConstProp L).2⟩, ?_⟩
  rintro ⟨P, hP⟩
  let kTerm : L[[C]].Term (Empty ⊕ Fin 0) := Term.func (Sum.inl PUnit.unit) Fin.elim0
  let σ : L[[C]].TheoryInf ℕ :=
    Set.range fun n : ℕ ↦ (BoundedFormulaInf.equal kTerm (L.con (Sum.inl n)).term).not
  have hinj_σ : Function.Injective (fun n : ℕ ↦
      (BoundedFormulaInf.equal kTerm (L.con (Sum.inl n)).term :
        L[[C]].SentenceInf ℕ).not) := fun _ _ h ↦ Sum.inl.inj
    (term_con_inj (L := L) (BoundedFormulaInf.equal.inj (BoundedFormulaInf.imp.inj h).1).2)
  have hσ_mem : σ ∈ sets := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact (isInfFormula_equal _ _).not,
      (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _)).trans_lt (Order.lt_succ ℵ₀),
      fun s hs hscard ↦ ?_⟩
    obtain ⟨m, hm⟩ := finite_nat_exists_notMem
      ((finite_of_card_lt_aleph0 hscard).preimage hinj_σ.injOn)
    refine ⟨ℕ, mkStruct m, inferInstance, fun _ ↦ rfl, by
      let : L[[C]].Structure ℕ := mkStruct m
      rw [TheoryInf.model_iff]
      intro _ hφs
      obtain ⟨n, rfl⟩ := hs hφs
      rw [realize_not_equal_sent]
      change m ≠ n; rintro rfl; exact hm hφs⟩
  have hT_lt : Cardinal.lift.{0, 0} #({kTerm} : Set (L[[C]].Term (Empty ⊕ Fin 0))) <
      Cardinal.lift.{0, 0} μ :=
    (card_lt_aleph0_lift (Set.finite_singleton kTerm)).trans
      (Cardinal.lift_lt.mpr (Order.lt_succ ℵ₀))
  obtain ⟨w, hw⟩ := P.eq_name σ (hP.symm ▸ hσ_mem) {kTerm} hT_lt
  rw [hP] at hw
  let c := w kTerm
  let m₀ := match c with | Sum.inl m => m | Sum.inr _ => 0
  let t : L[[C]].TheoryInf ℕ :=
    {(BoundedFormulaInf.equal kTerm (L.con (Sum.inl m₀)).term).not,
      BoundedFormulaInf.equal (L.con c).term kTerm}
  have ht_sub : t ⊆ σ ∪ {ψ | ∃ u ∈ ({kTerm} : Set _),
      ψ = BoundedFormulaInf.equal (L.con (w u)).term u} := by
    rintro ψ (rfl | rfl) <;> [exact Or.inl ⟨m₀, rfl⟩; exact Or.inr ⟨kTerm, rfl, rfl⟩]
  obtain ⟨M, S_M, _, heq, hM⟩ := hw.2.2 t ht_sub ((Set.finite_singleton _).insert _).lt_aleph0
  have h1 := @TheoryInf.Model.realize_of_mem L[[C]] ℕ t M S_M hM _ (Set.mem_insert _ _)
  have h2 := @TheoryInf.Model.realize_of_mem L[[C]] ℕ t M S_M hM _ (Set.mem_insert_of_mem _ rfl)
  rw [realize_not_equal_sent (S := S_M), realize_con_term (S := S_M)] at h1
  rw [realize_equal_sent (S := S_M), realize_con_term (S := S_M)] at h2
  rcases hcm : c with m | b
  · have hm₀ : m₀ = m := by simp [m₀, hcm]
    have hce : @Structure.funMap L[[C]] M S_M 0 (L.con c) Fin.elim0 =
        @Structure.funMap L[[C]] M S_M 0 (L.con (Sum.inl m₀)) Fin.elim0 := by rw [hcm, hm₀]
    exact h1 (h2.symm.trans hce)
  · have h0 : m₀ = 0 := by simp [m₀, hcm]
    have hce : @Structure.funMap L[[C]] M S_M 0 (L.con c) Fin.elim0 =
        @Structure.funMap L[[C]] M S_M 0 (L.con (Sum.inl m₀)) Fin.elim0 := by
      rw [hcm, h0]; exact heq b
    exact h1 (h2.symm.trans hce)

end ErrataE4

end Papers.arxiv_2609_26509
