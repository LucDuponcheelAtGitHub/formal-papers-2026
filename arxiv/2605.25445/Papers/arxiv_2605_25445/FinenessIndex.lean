module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445, https://arxiv.org/abs/2605.25445. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.Tukey.Additivity

/-!
# $\kappa$-Fineness and the Fineness Index of Directed Posets

This module formalizes the definition and structural theory of $\kappa$-fineness and the fineness
index $\mathfrak{fi}(P)$ of directed posets introduced in Section 2 of Gong and Peng
(`arXiv:2605.25445` v2, `CofTypeTopG_revised.tex`):

1. **Definition of $\kappa$-Fineness and $\mathfrak{fi}(P)$ (`CofTypeTopG_revised.tex:317–324`)**:
   a preordered set $P$ is $\kappa$-fine (`IsKappaFine κ P`) if every subset $A \subseteq P$ of
   cardinality at most $\kappa$ is dominated by a countable subset of $P$; its fineness index
   `finenessIndex P` equals $\mathrm{cof}(P)$ when $\mathrm{cof}(P) \le 1$, $\aleph_0$ when
   $\mathrm{cof}(P) = \aleph_0$, and the least cardinal $\lambda$ such that $P$ is not
   $\lambda$-fine when $\mathrm{cof}(P) > \aleph_0$.
2. **Tukey Monotonicity, Regularity, and Bounds (`\label{Tukey}`, `\label{finein}`,
   `\label{cont}`)**: downward preservation of $\kappa$-fineness under Tukey reductions,
   antitonicity of $\mathfrak{fi}(P)$, equality $\mathfrak{fi}(P) = \mathrm{add}(P)$ when
   $\mathrm{add}(P) > \aleph_0$, regularity of $\mathfrak{fi}(P)$, the evaluation
   $\mathfrak{fi}(\omega^\omega) = \mathfrak{b}$, and supplementary ZFC bounds comparing
   $\mathfrak{fi}(P)$ with $\mathrm{add}(P)$ and $\mathrm{cf}(\mathrm{cof}(P))$ (including the
   $[\aleph_\omega]^{<\omega}$ sharpness example when $\mathrm{cf}(\mathrm{cof}(P)) = \aleph_0$).
3. **Countable Powers (`\label{finepower}`, `\label{omegapower}`)**: the universal reduction
   $\mathfrak{fi}(P) \le_T P^\omega$, its consequence $\mathfrak{fi}(P) \le_T P$ whenever
   $P^\omega =_T P$, and the three-regime formula for $\mathfrak{fi}(P^\omega)$.

## Main declarations

- `Papers.arxiv_2605_25445.IsKappaFine`, `Papers.arxiv_2605_25445.finenessIndex`,
  `Papers.arxiv_2605_25445.not_isKappaFine_finenessIndex`,
  `Papers.arxiv_2605_25445.isKappaFine_of_lt_finenessIndex`,
  `Papers.arxiv_2605_25445.finenessIndex_le_cof`
- `Papers.arxiv_2605_25445.IsKappaFine.of_tukeyGe_lift`,
  `Papers.arxiv_2605_25445.isKappaFine_of_tukeyGe`,
  `Papers.arxiv_2605_25445.finenessIndex_lift_le_of_tukeyGe`,
  `Papers.arxiv_2605_25445.finenessIndex_le_of_tukeyGe`
- `Papers.arxiv_2605_25445.finenessIndex_eq_additivity_of_gt_aleph0`,
  `Papers.arxiv_2605_25445.additivity_le_finenessIndex_and_le_cof_ord_cof`,
  `Papers.arxiv_2605_25445.finenessIndex_finset_aleph_omega0_counterexample`,
  `Papers.arxiv_2605_25445.isRegular_finenessIndex`,
  `Papers.arxiv_2605_25445.finenessIndex_fun_nat_eq_boundingNumber`
- `Papers.arxiv_2605_25445.finenessIndex_le_fun_nat`,
  `Papers.arxiv_2605_25445.finenessIndex_tukeyLe_of_fun_nat_tukeyEquiv`,
  `Papers.arxiv_2605_25445.finenessIndex_fun_nat_of_aleph0_lt_additivity`,
  `Papers.arxiv_2605_25445.finenessIndex_fun_nat_of_additivity_eq_aleph0`,
  `Papers.arxiv_2605_25445.finenessIndex_fun_nat_of_cof_eq_aleph0`,
  `Papers.arxiv_2605_25445.finenessIndex_fun_nat_cases`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2):

- Definition (`CofTypeTopG_revised.tex:317–324`): `IsKappaFine`, `finenessIndex`,
  `finenessIndex_eq_one_of_cof_eq_one`, `finenessIndex_eq_aleph0_of_cof_eq_aleph0`,
  `finenessIndex_eq_sInf_of_aleph0_lt_cof`.
- `\label{Tukey}` (`CofTypeTopG_revised.tex:341–356`): `IsKappaFine.of_tukeyGe_lift`,
  `isKappaFine_of_tukeyGe`.
- `\label{finein}` (`CofTypeTopG_revised.tex:358–359`): `finenessIndex_lift_le_of_tukeyGe`,
  `finenessIndex_le_of_tukeyGe`.
- `\label{cont}` (`CofTypeTopG_revised.tex:363–385`): `finenessIndex_eq_additivity_of_gt_aleph0`,
  `isRegular_finenessIndex`.
- Corollary (`CofTypeTopG_revised.tex:387–421`): `finenessIndex_fun_nat_eq_boundingNumber`.
- Proposition `\label{finepower}` and partial answer to `\label{Q:f(P)}`
  (`CofTypeTopG_revised.tex:647–711`): `finenessIndex_le_fun_nat`,
  `finenessIndex_tukeyLe_of_fun_nat_tukeyEquiv`.
- `\label{omegapower}` (`CofTypeTopG_revised.tex:715–766`): `finenessIndex_fun_nat_cases`,
  `finenessIndex_fun_nat_of_aleph0_lt_additivity`,
  `finenessIndex_fun_nat_of_additivity_eq_aleph0`, `finenessIndex_fun_nat_of_cof_eq_aleph0`.

## Formalization notes

None for the definitions and theorems of `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2).
The auxiliary theorems `additivity_le_finenessIndex_and_le_cof_ord_cof` and
`finenessIndex_finset_aleph_omega0_counterexample` are included as supplementary ZFC results
showing that $\mathrm{add}(P) \le \mathfrak{fi}(P)$ holds whenever $\mathrm{cof}(P) > \aleph_0$,
while $\mathfrak{fi}(P) \le \mathrm{cf}(\mathrm{cof}(P))$ requires
$\mathrm{cf}(\mathrm{cof}(P)) > \aleph_0$ (as witnessed by $P = [\aleph_\omega]^{<\omega}$).
-/

public section

open Cardinal Order Ordinal PaperLib PaperLib.Order Set

namespace Papers.arxiv_2605_25445

universe u v

/-! ### Definition and basic properties of $\kappa$-fineness and $\mathfrak{fi}(P)$ -/

section BasicFineness

/-- A preorder $P$ is *$\kappa$-fine* if every subset $A \subseteq P$ of cardinality at most
$\kappa$ is dominated by some countable subset $C \subseteq P$. -/
def IsKappaFine (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, #A ≤ κ → ∃ C : Set P, C.Countable ∧ ∀ a ∈ A, ∃ c ∈ C, a ≤ c

/-- Definitional unfolding of `IsKappaFine`. -/
lemma isKappaFine_def (κ : Cardinal.{u}) (P : Type u) [Preorder P] :
    IsKappaFine κ P =
      (∀ A : Set P, #A ≤ κ → ∃ C : Set P, C.Countable ∧ ∀ a ∈ A, ∃ c ∈ C, a ≤ c) := by rfl

/-- Characterization of `IsKappaFine` via countable dominating subsets. -/
@[simp, grind =]
lemma isKappaFine_iff {κ : Cardinal.{u}} {P : Type u} [Preorder P] :
    IsKappaFine κ P ↔
      ∀ A : Set P, #A ≤ κ → ∃ C : Set P, C.Countable ∧ ∀ a ∈ A, ∃ c ∈ C, a ≤ c := by rfl

/-- Downward monotonicity of `IsKappaFine` in the cardinal parameter $\kappa$. -/
theorem IsKappaFine.mono {κ₁ κ₂ : Cardinal.{u}} {P : Type u} [Preorder P]
    (h : κ₁ ≤ κ₂) (hP : IsKappaFine κ₂ P) : IsKappaFine κ₁ P :=
  fun A hA ↦ hP A (hA.trans h)

/-- Every preorder is $\aleph_0$-fine, since every set of cardinality at most $\aleph_0$ dominates
itself. -/
theorem isKappaFine_aleph0 (P : Type u) [Preorder P] : IsKappaFine ℵ₀ P :=
  fun A hA ↦ ⟨A, Cardinal.le_aleph0_iff_set_countable.mp hA, fun a ha ↦ ⟨a, ha, le_rfl⟩⟩

/-- Any preorder with countable cofinality ($\mathrm{cof}(P) \le \aleph_0$) is $\kappa$-fine for
every cardinal $\kappa$. -/
theorem isKappaFine_of_cof_le_aleph0 {P : Type u} [Preorder P] (hcof : Order.cof P ≤ ℵ₀)
    (κ : Cardinal.{u}) : IsKappaFine κ P :=
  let ⟨C, hC_cof, hC_mk⟩ := Order.exists_cof_eq P
  fun _ _ ↦ ⟨C, Cardinal.le_aleph0_iff_set_countable.mp (hC_mk ▸ hcof), fun a _ ↦ hC_cof a⟩

/-- The *fineness index* $\mathfrak{fi}(P)$ of a preorder $P$: `Order.cof P` when
$\mathrm{cof}(P) \le 1$, $\aleph_0$ when $\mathrm{cof}(P) = \aleph_0$, and otherwise the least
cardinal $\kappa$ such that $P$ is not $\kappa$-fine. -/
noncomputable def finenessIndex (P : Type u) [Preorder P] : Cardinal.{u} :=
  if Order.cof P ≤ 1 then Order.cof P
  else if Order.cof P = ℵ₀ then ℵ₀
  else sInf {κ : Cardinal.{u} | ¬ IsKappaFine κ P}

/-- Definitional unfolding of `finenessIndex`. -/
lemma finenessIndex_def (P : Type u) [Preorder P] :
    finenessIndex P =
      if Order.cof P ≤ 1 then Order.cof P
      else if Order.cof P = ℵ₀ then ℵ₀
      else sInf {κ : Cardinal.{u} | ¬ IsKappaFine κ P} := by rfl

/-- When $\mathrm{cof}(P) = 1$, `finenessIndex P = 1`. -/
theorem finenessIndex_eq_one_of_cof_eq_one {P : Type u} [Preorder P]
    (h : Order.cof P = 1) : finenessIndex P = 1 := by
  rw [finenessIndex_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd h.le hnot), h]

/-- When $\mathrm{cof}(P) = \aleph_0$, `finenessIndex P = ℵ₀`. -/
theorem finenessIndex_eq_aleph0_of_cof_eq_aleph0 {P : Type u} [Preorder P]
    (h : Order.cof P = ℵ₀) : finenessIndex P = ℵ₀ := by
  have hnot : ¬ Order.cof P ≤ 1 := by rw [h]; exact not_le.mpr one_lt_aleph0
  rw [finenessIndex_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hnot),
    ite_eq_left_iff.mpr (fun hne ↦ absurd h hne)]

/-- When $\aleph_0 < \mathrm{cof}(P)$, `finenessIndex P` equals the least cardinal $\kappa$ for
which $P$ is not $\kappa$-fine. -/
theorem finenessIndex_eq_sInf_of_aleph0_lt_cof {P : Type u} [Preorder P]
    (h : ℵ₀ < Order.cof P) :
    finenessIndex P = sInf {κ : Cardinal.{u} | ¬ IsKappaFine κ P} := by
  have h1 : ¬ Order.cof P ≤ 1 := not_le.mpr (one_lt_aleph0.trans h)
  rw [finenessIndex_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle h1),
    ite_eq_right_iff.mpr (fun heq ↦ absurd heq h.ne')]

private lemma not_isKappaFine_cof {P : Type u} [Preorder P] (h : ℵ₀ < Order.cof P) :
    ¬ IsKappaFine (Order.cof P) P := by
  intro hfine
  rcases Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
  rcases hfine C hC_mk.le with ⟨B, hB_cnt, hB_dom⟩
  have hB_cof : IsCofinal B := fun p ↦
    let ⟨c, hc, hpc⟩ := hC_cof p; let ⟨b, hb, hcb⟩ := hB_dom c hc; ⟨b, hb, hpc.trans hcb⟩
  exact h.not_ge ((Order.cof_le hB_cof).trans (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt))

/-- When $\aleph_0 < \mathrm{cof}(P)$, $P$ is not $\mathfrak{fi}(P)$-fine. -/
theorem not_isKappaFine_finenessIndex {P : Type u} [Preorder P]
    (h : ℵ₀ < Order.cof P) : ¬ IsKappaFine (finenessIndex P) P := by
  rw [finenessIndex_eq_sInf_of_aleph0_lt_cof h]
  exact csInf_mem (⟨Order.cof P, not_isKappaFine_cof h⟩ :
    ({κ : Cardinal.{u} | ¬ IsKappaFine κ P}).Nonempty)

/-- When $\aleph_0 < \mathrm{cof}(P)$, the fineness index is uncountable
($\aleph_0 < \mathfrak{fi}(P)$). -/
theorem aleph0_lt_finenessIndex_of_aleph0_lt_cof {P : Type u} [Preorder P]
    (h : ℵ₀ < Order.cof P) : ℵ₀ < finenessIndex P := by
  by_contra! hle; exact not_isKappaFine_finenessIndex h ((isKappaFine_aleph0 P).mono hle)

/-- Every preorder $P$ is $\kappa$-fine for all cardinals $\kappa < \mathfrak{fi}(P)$. -/
theorem isKappaFine_of_lt_finenessIndex {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : κ < finenessIndex P) : IsKappaFine κ P := by
  by_cases h1 : Order.cof P ≤ 1
  · exact isKappaFine_of_cof_le_aleph0 (h1.trans one_lt_aleph0.le) κ
  · by_cases h2 : Order.cof P = ℵ₀
    · exact isKappaFine_of_cof_le_aleph0 h2.le κ
    · have hf : finenessIndex P = sInf {μ : Cardinal.{u} | ¬ IsKappaFine μ P} := by
        rw [finenessIndex_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2)]
      by_contra hnot; exact (hf ▸ h).not_ge (csInf_le' hnot)

/-- When $\aleph_0 < \mathrm{cof}(P)$, `finenessIndex P ≤ Order.cof P`. -/
theorem finenessIndex_le_cof {P : Type u} [Preorder P] (h : ℵ₀ < Order.cof P) :
    finenessIndex P ≤ Order.cof P :=
  (finenessIndex_eq_sInf_of_aleph0_lt_cof h) ▸ csInf_le' (not_isKappaFine_cof h)

end BasicFineness

/-! ### Tukey preservation, bounds, regularity, and $\mathfrak{fi}(\omega^\omega) = \mathfrak{b}$ -/

section TukeyAndBounds

/-- Universe-polymorphic Tukey preservation of $\kappa$-fineness: if $Q \ge_T P$, $Q$ is
$\mu$-fine, and $\mathrm{lift}(\kappa) \le \mathrm{lift}(\mu)$, then $P$ is $\kappa$-fine. -/
theorem IsKappaFine.of_tukeyGe_lift {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} {μ : Cardinal.{v}} (hκμ : Cardinal.lift.{v} κ ≤ Cardinal.lift.{u} μ)
    (hQP : TukeyGe Q P) (hQ : IsKappaFine μ Q) : IsKappaFine κ P := by
  rw [tukeyGe_iff_exists_isTukeyMap] at hQP
  rcases hQP with ⟨ψ, hψ⟩
  intro A hA
  have himg : #(ψ '' A) ≤ μ := by
    rw [← Cardinal.lift_le.{u}]
    exact Cardinal.mk_image_le_lift.trans ((Cardinal.lift_le.mpr hA).trans hκμ)
  rcases hQ (ψ '' A) himg with ⟨C, hC_cnt, hC_dom⟩
  have hbdd : ∀ c : C, BddAbove (A ∩ ψ ⁻¹' Set.Iic c.1) := fun c ↦
    (hψ (Set.Iic c.1) ⟨c.1, fun _ h ↦ h⟩).mono Set.inter_subset_right
  choose b hb using hbdd
  refine ⟨Set.range b, have : Countable C := hC_cnt.to_subtype; Set.countable_range b, ?_⟩
  intro a ha
  rcases hC_dom (ψ a) (Set.mem_image_of_mem ψ ha) with ⟨c, hc, hle⟩
  exact ⟨b (⟨c, hc⟩ : C), Set.mem_range_self (⟨c, hc⟩ : C),
    hb (⟨c, hc⟩ : C) (Set.mem_inter ha hle)⟩

/-- Downward Tukey preservation of $\kappa$-fineness: if $Q \ge_T P$ and $Q$ is $\kappa$-fine,
then $P$ is $\kappa$-fine. -/
theorem isKappaFine_of_tukeyGe {P Q : Type u} [Preorder P] [Preorder Q] {κ : Cardinal.{u}}
    (hQP : TukeyGe Q P) (hQ : IsKappaFine κ Q) : IsKappaFine κ P :=
  IsKappaFine.of_tukeyGe_lift le_rfl hQP hQ

/-- Universe-polymorphic monotonicity of the fineness index under Tukey dominance: if $P \ge_T Q$
and $\aleph_0 < \mathrm{cof}(Q)$, then $\mathrm{lift}(\mathfrak{fi}(P)) \le
\mathrm{lift}(\mathfrak{fi}(Q))$. -/
theorem finenessIndex_lift_le_of_tukeyGe {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (hPQ : TukeyGe P Q) (hQ : ℵ₀ < Order.cof Q) :
    Cardinal.lift.{v} (finenessIndex P) ≤ Cardinal.lift.{u} (finenessIndex Q) := by
  have hle_cof : Cardinal.lift.{u} (finenessIndex Q) ≤ Cardinal.lift.{v} (Order.cof P) :=
    (Cardinal.lift_le.mpr (finenessIndex_le_cof hQ)).trans hPQ.cof_le_lift
  rcases Cardinal.mem_range_lift_of_le hle_cof with ⟨μ, hμ⟩
  have hP_cof : ℵ₀ < Order.cof P := by
    rw [← Cardinal.lift_lt.{u, v}, Cardinal.lift_aleph0]
    exact (Cardinal.aleph0_lt_lift.mpr hQ).trans_le hPQ.cof_le_lift
  have hnot : ¬ IsKappaFine μ P := fun hfine ↦
    not_isKappaFine_finenessIndex hQ (hfine.of_tukeyGe_lift hμ.ge hPQ)
  rw [← hμ, Cardinal.lift_le, finenessIndex_eq_sInf_of_aleph0_lt_cof hP_cof]
  exact csInf_le' hnot

/-- Antitonicity of the fineness index under Tukey dominance: if $P \ge_T Q$ and
$\aleph_0 < \mathrm{cof}(Q)$, then $\mathfrak{fi}(P) \le \mathfrak{fi}(Q)$. -/
theorem finenessIndex_le_of_tukeyGe {P Q : Type u} [Preorder P] [Preorder Q]
    (hPQ : TukeyGe P Q) (hQ : ℵ₀ < Order.cof Q) : finenessIndex P ≤ finenessIndex Q := by
  simpa using finenessIndex_lift_le_of_tukeyGe hPQ hQ

/-- Whenever $\aleph_0 < \mathrm{cof}(P)$, `additivity P ≤ finenessIndex P`. -/
theorem additivity_le_finenessIndex_of_aleph0_lt_cof {P : Type u} [Preorder P]
    (hcof : ℵ₀ < Order.cof P) : additivity P ≤ finenessIndex P := by
  have hne : Nonempty P := by
    rw [← Order.cof_ne_zero_iff]; exact (aleph0_pos.trans hcof).ne'
  by_contra! hlt
  apply not_isKappaFine_finenessIndex hcof
  intro A hA
  rcases bddAbove_of_cardinal_lt_additivity (hA.trans_lt hlt) with ⟨u, hu⟩
  exact ⟨{u}, Set.countable_singleton u, fun a ha ↦ ⟨u, Set.mem_singleton u, hu ha⟩⟩

/-- For a preorder of uncountable cofinality, if $\aleph_0 < \mathrm{add}(P)$, then
$\mathfrak{fi}(P) = \mathrm{add}(P)$. -/
theorem finenessIndex_eq_additivity_of_gt_aleph0 {P : Type u} [Preorder P]
    (hcof : ℵ₀ < Order.cof P) (hadd : ℵ₀ < additivity P) :
    finenessIndex P = additivity P := by
  have hne : Nonempty P := by
    rw [← Order.cof_ne_zero_iff]; exact (aleph0_pos.trans hcof).ne'
  have hnoTop : NoTopOrder P := Order.cof_ne_one_iff.mp (one_lt_aleph0.trans hcof).ne'
  refine le_antisymm ?_ (additivity_le_finenessIndex_of_aleph0_lt_cof hcof)
  rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA_unb, hA_mk⟩
  have hnot : ¬ IsKappaFine (additivity P) P := by
    intro hfine
    rcases hfine A hA_mk.le with ⟨C, hC_cnt, hC_dom⟩
    rcases bddAbove_of_cardinal_lt_additivity
      ((Cardinal.le_aleph0_iff_set_countable.mpr hC_cnt).trans_lt hadd) with ⟨u, hu⟩
    exact hA_unb ⟨u, fun a ha ↦ let ⟨c, hc, hac⟩ := hC_dom a ha; hac.trans (hu hc)⟩
  rw [finenessIndex_eq_sInf_of_aleph0_lt_cof hcof]
  exact csInf_le' hnot

/-- Whenever $\aleph_0 < \mathrm{cof}(P)$ and
$\aleph_0 < (\mathrm{cof}(P)).\mathrm{ord}.\mathrm{cof}$,
`finenessIndex P ≤ (Order.cof P).ord.cof`. -/
theorem finenessIndex_le_cof_ord_cof {P : Type u} [Preorder P] (hcof : ℵ₀ < Order.cof P)
    (hcc : ℵ₀ < (Order.cof P).ord.cof) : finenessIndex P ≤ (Order.cof P).ord.cof := by
  let μ := (Order.cof P).ord.cof
  have hP_ge : TukeyGe P μ.ord.ToType :=
    (tukeyGe_ord_toType_cof P).trans (tukeyEquiv_ord_toType_cof_ord (Order.cof P)).1
  have hcof_μ : Order.cof μ.ord.ToType = μ := by
    rw [Ordinal.cof_toType]
    exact (isRegular_cof (Cardinal.isSuccLimit_ord hcof.le)).cof_ord
  have hμ_gt : ℵ₀ < Order.cof μ.ord.ToType := by rwa [hcof_μ]
  exact (finenessIndex_le_of_tukeyGe hP_ge hμ_gt).trans
    ((finenessIndex_le_cof hμ_gt).trans hcof_μ.le)

/-- For a preorder of uncountable cofinality, `additivity P ≤ finenessIndex P`, and whenever
`ℵ₀ < (Order.cof P).ord.cof`, `finenessIndex P ≤ (Order.cof P).ord.cof`. -/
theorem additivity_le_finenessIndex_and_le_cof_ord_cof {P : Type u} [Preorder P]
    (hcof : ℵ₀ < Order.cof P) :
    additivity P ≤ finenessIndex P ∧
      (ℵ₀ < (Order.cof P).ord.cof → finenessIndex P ≤ (Order.cof P).ord.cof) :=
  ⟨additivity_le_finenessIndex_of_aleph0_lt_cof hcof,
   fun hcc ↦ finenessIndex_le_cof_ord_cof hcof hcc⟩

private lemma cardinalMk_Iio_toType_lt_local {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ := by
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt α (by simp)

private lemma cardinalMk_Iic_toType_lt_local {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ)
    (α : κ.ord.ToType) : #{x : κ.ord.ToType | x ≤ α} < κ := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hinf
  have hsub : {x : κ.ord.ToType | x ≤ α} ⊆ Set.Iio (Order.succ α) :=
    fun _ hx ↦ hx.trans_lt (Order.lt_succ α)
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    (cardinalMk_Iio_toType_lt_local (Order.succ α))

/-- For any preorder of uncountable cofinality, `finenessIndex P` is a regular cardinal. -/
theorem isRegular_finenessIndex {P : Type u} [Preorder P] (hcof : ℵ₀ < Order.cof P) :
    (finenessIndex P).IsRegular := by
  have hinf : ℵ₀ < finenessIndex P := aleph0_lt_finenessIndex_of_aleph0_lt_cof hcof
  refine ⟨hinf.le, ?_⟩
  by_contra! hlt
  let κ := finenessIndex P
  have hnot : ¬ IsKappaFine κ P := not_isKappaFine_finenessIndex hcof
  simp only [isKappaFine_iff, not_forall] at hnot
  rcases hnot with ⟨X, hX_le, hX_ndom⟩
  have hX_eq : #X = κ := le_antisymm hX_le (by
    by_contra! hX_lt
    exact hX_ndom (isKappaFine_of_lt_finenessIndex hX_lt X le_rfl))
  have he : Nonempty (κ.ord.ToType ≃ X) := by rw [← Cardinal.eq, Cardinal.mk_ord_toType, hX_eq]
  rcases he with ⟨e⟩
  rcases Order.exists_cof_eq κ.ord.ToType with ⟨S, hS_cof, hS_mk⟩
  rw [Ordinal.cof_toType] at hS_mk
  have hdom_S : ∀ s : S, ∃ C : Set P, C.Countable ∧
      ∀ a ∈ Subtype.val '' (e '' {x : κ.ord.ToType | x ≤ s.1}), ∃ c ∈ C, a ≤ c := fun s ↦
    isKappaFine_of_lt_finenessIndex (κ := #(Subtype.val '' (e '' {x : κ.ord.ToType | x ≤ s.1})))
      ((Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
        (cardinalMk_Iic_toType_lt_local hinf.le s.1)) _ le_rfl
  choose A hA_cnt hA_dom using hdom_S
  have hU_lt : #(⋃ s : S, A s) < κ := by
    refine Cardinal.mk_iUnion_le_sum_mk.trans_lt ((Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_)
    have hsup : ⨆ s : S, #(A s) ≤ ℵ₀ :=
      ciSup_le' fun s ↦ Cardinal.le_aleph0_iff_set_countable.mpr (hA_cnt s)
    exact (mul_le_mul' hS_mk.le hsup).trans_lt (Cardinal.mul_lt_of_lt hinf.le hlt hinf)
  rcases isKappaFine_of_lt_finenessIndex hU_lt (⋃ s : S, A s) le_rfl with ⟨B, hB_cnt, hB_dom⟩
  refine hX_ndom ⟨B, hB_cnt, fun a ha ↦ ?_⟩
  rcases hS_cof (e.symm ⟨a, ha⟩) with ⟨s, hs, hxs⟩
  have hmem : a ∈ Subtype.val '' (e '' {y : κ.ord.ToType | y ≤ s}) :=
    ⟨⟨a, ha⟩, ⟨e.symm ⟨a, ha⟩, hxs, e.apply_symm_apply ⟨a, ha⟩⟩, rfl⟩
  rcases hA_dom ⟨s, hs⟩ a hmem with ⟨c, hcA, hac⟩
  rcases hB_dom c (Set.mem_iUnion_of_mem ⟨s, hs⟩ hcA) with ⟨b, hbB, hcb⟩
  exact ⟨b, hbB, hac.trans hcb⟩

/-- Sharpness counterexample when $\mathrm{cf}(\mathrm{cof}(P)) = \aleph_0$: for
$P = \mathrm{Finset}\ (\aleph_\omega.\mathrm{ord}.\mathrm{ToType})$, $P$ is upward directed with
$\mathrm{cof}(P) = \aleph_\omega > \aleph_0$ and $(\mathrm{cof}(P)).\mathrm{ord}.\mathrm{cof} =
\aleph_0$, yet $\mathfrak{fi}(P) = \aleph_1 > \aleph_0$. -/
theorem finenessIndex_finset_aleph_omega0_counterexample :
    let P := Finset (Cardinal.aleph ω).ord.ToType
    IsDirectedOrder P ∧ Order.cof P = Cardinal.aleph ω ∧ ℵ₀ < Order.cof P ∧
      (Order.cof P).ord.cof = ℵ₀ ∧ finenessIndex P = ℵ₁ ∧ ℵ₀ < finenessIndex P := by
  intro P
  have : Infinite (Cardinal.aleph ω).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]; exact Cardinal.aleph0_le_aleph ω
  have hcof : Order.cof P = Cardinal.aleph ω := by
    simpa only [P, Cardinal.mk_ord_toType] using
      cof_finset_of_infinite (Cardinal.aleph ω).ord.ToType
  have hcof_gt : ℵ₀ < Order.cof P := by
    rw [hcof, ← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]; exact Ordinal.omega0_pos
  have hcof_cof : (Order.cof P).ord.cof = ℵ₀ := by
    rw [hcof, Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  have hfi_gt : ℵ₀ < finenessIndex P := aleph0_lt_finenessIndex_of_aleph0_lt_cof hcof_gt
  have hfi_eq : finenessIndex P = ℵ₁ := by
    apply le_antisymm _ (Cardinal.aleph_one_le_iff.mpr hfi_gt)
    have hle : ℵ₁ ≤ #(Cardinal.aleph ω).ord.ToType := by
      rw [Cardinal.mk_ord_toType, Cardinal.aleph_le_aleph]; exact Ordinal.one_lt_omega0.le
    rcases Cardinal.le_mk_iff_exists_set.mp hle with ⟨S, hS⟩
    rw [finenessIndex_eq_sInf_of_aleph0_lt_cof hcof_gt]
    refine csInf_le' fun hfine ↦ ?_
    rcases hfine ((fun x : (Cardinal.aleph ω).ord.ToType ↦ ({x} : P)) '' S)
      (Cardinal.mk_image_le.trans hS.le) with ⟨C, hC_cnt, hC_dom⟩
    have hS_sub : S ⊆ ⋃ F ∈ C, (F : Set (Cardinal.aleph ω).ord.ToType) := fun x hx ↦
      let ⟨F, hFC, hxF⟩ := hC_dom {x} (Set.mem_image_of_mem _ hx)
      Set.mem_biUnion hFC (Finset.singleton_subset_iff.mp hxF)
    have hS_cnt : S.Countable := (hC_cnt.biUnion fun F _ ↦ F.countable_toSet).mono hS_sub
    exact ((Cardinal.le_aleph0_iff_set_countable.mpr hS_cnt).trans_lt
      Cardinal.aleph0_lt_aleph_one).ne hS
  exact ⟨inferInstance, hcof, hcof_gt, hcof_cof, hfi_eq, hfi_gt⟩

private def patchSeqLocal (g : ModFiniteNatSeq) (m n k : ℕ) : ℕ :=
  if k ≤ n then max (g.seq k) m else g.seq k

private lemma le_patchSeqLocal_of_eventually {f : ℕ → ℕ} {g : ModFiniteNatSeq}
    (h : ModFiniteNatSeq.ofFun f ≤ g) : ∃ m n : ℕ, f ≤ patchSeqLocal g m n := by
  rw [ModFiniteNatSeq.le_iff, ModFiniteNatSeq.seq_ofFun, Filter.eventually_atTop] at h
  rcases h with ⟨n, hn⟩
  refine ⟨(Finset.range (n + 1)).sup f, n, fun k ↦ ?_⟩
  by_cases hk : k ≤ n
  · simp only [patchSeqLocal, hk, ↓reduceIte]
    exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_max_right _ _)
  · simp only [patchSeqLocal, hk, ↓reduceIte]; exact hn k (Nat.le_of_not_le hk)

/-- The fineness index of $(\mathbb{N} \to \mathbb{N}, \le)$ equals the bounding number
$\mathfrak{b}$. -/
theorem finenessIndex_fun_nat_eq_boundingNumber :
    finenessIndex (ℕ → ℕ) = boundingNumber := by
  have hcof_gt : ℵ₀ < Order.cof (ℕ → ℕ) := by
    rw [cof_fun_nat_eq_dominatingNumber]
    exact aleph0_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber
  have hmod_gt : ℵ₀ < Order.cof ModFiniteNatSeq := by
    rw [← dominatingNumber_def]
    exact aleph0_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber
  apply le_antisymm
  · exact (finenessIndex_le_of_tukeyGe tukeyGe_fun_nat_modFiniteNatSeq hmod_gt).trans_eq
      ((finenessIndex_eq_additivity_of_gt_aleph0 hmod_gt
        (boundingNumber_def ▸ aleph0_lt_boundingNumber)).trans boundingNumber_def.symm)
  · by_contra! hlt
    apply not_isKappaFine_finenessIndex hcof_gt
    intro A hA
    have hlt' : #(ModFiniteNatSeq.ofFun '' A) < additivity ModFiniteNatSeq :=
      Cardinal.mk_image_le.trans_lt (hA.trans_lt (boundingNumber_def ▸ hlt))
    rcases bddAbove_of_cardinal_lt_additivity hlt' with ⟨g, hg⟩
    refine ⟨Set.range (fun p : ℕ × ℕ ↦ patchSeqLocal g p.1 p.2), Set.countable_range _,
      fun f hf ↦ ?_⟩
    rcases le_patchSeqLocal_of_eventually (hg (Set.mem_image_of_mem _ hf)) with ⟨m, n, hle⟩
    exact ⟨patchSeqLocal g m n, ⟨(m, n), rfl⟩, hle⟩

end TukeyAndBounds

/-! ### Fineness index of countable powers $\mathbb{N} \to P$ -/

section CountablePowers

private lemma not_isCountablyDirected_of_cof_eq_aleph0 {P : Type u} [Preorder P]
    (h : Order.cof P = ℵ₀) : ¬ IsCountablyDirected P := by
  intro hcd
  rcases Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
  rcases IsCountablyDirected.bddAbove
    (Cardinal.le_aleph0_iff_set_countable.mp (hC_mk.trans h).le) with ⟨t, ht⟩
  have hcof1 : Order.cof P = 1 := Order.cof_eq_one_iff.mpr ⟨t, fun p ↦
    let ⟨c, hc, hpc⟩ := hC_cof p; hpc.trans (ht hc)⟩
  exact one_lt_aleph0.ne (hcof1 ▸ h)

private lemma not_isCountablyDirected_of_additivity_eq_aleph0 {P : Type u} [Preorder P]
    (hcof : ℵ₀ < Order.cof P) (hadd : additivity P = ℵ₀) : ¬ IsCountablyDirected P := by
  intro hcd
  have : NoTopOrder P := Order.cof_ne_one_iff.mp (one_lt_aleph0.trans hcof).ne'
  rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA_unb, hA_mk⟩
  exact hA_unb (IsCountablyDirected.bddAbove
    (Cardinal.le_aleph0_iff_set_countable.mp (hA_mk.trans hadd).le))

/-- For every nonempty upward-directed preorder $P$, the countable power $\mathbb{N} \to P$ Tukey
dominates the initial ordinal of $\mathfrak{fi}(P)$:
$(\mathbb{N} \to P) \ge_T (\mathfrak{fi}(P)).\mathrm{ord}.\mathrm{ToType}$. -/
theorem finenessIndex_le_fun_nat (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : TukeyGe (ℕ → P) (finenessIndex P).ord.ToType := by
  classical
  have hproj : TukeyGe (ℕ → P) P :=
    tukeyGe_iff_exists_forall_exists_le.mpr ⟨fun f ↦ f 0, fun p ↦ ⟨fun _ ↦ p, fun _ hf ↦ hf 0⟩⟩
  rcases cof_eq_one_or_aleph0_le_of_isDirectedOrder P with hcof1 | hcof_inf
  · rw [finenessIndex_eq_one_of_cof_eq_one hcof1,
      show (1 : Cardinal.{u}).ord = Order.succ 0 by simp]
    exact tukeyGe_of_orderTop (ℕ → P) (Order.succ (0 : Ordinal.{u})).ToType
  · rcases eq_or_lt_of_le hcof_inf with hcof_eq | hcof_gt
    · rw [finenessIndex_eq_aleph0_of_cof_eq_aleph0 hcof_eq.symm]
      have hP_nat : TukeyGe P ℕ :=
        tukeyGe_nat_iff_not_isCountablyDirected.mpr
          (not_isCountablyDirected_of_cof_eq_aleph0 hcof_eq.symm)
      have hc : Order.cof (ℵ₀ : Cardinal.{u}).ord.ToType = ℵ₀ := by
        rw [Ordinal.cof_toType, Cardinal.ord_aleph0, Ordinal.cof_omega0]
      have : Countable (ℵ₀ : Cardinal.{u}).ord.ToType := by
        rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_ord_toType]
      have : NoTopOrder (ℵ₀ : Cardinal.{u}).ord.ToType :=
        Order.cof_ne_one_iff.mp (by rw [hc]; exact one_lt_aleph0.ne')
      exact hproj.trans (hP_nat.trans (tukeyEquiv_nat_of_countable_noTopOrder _).2)
    · have : NoTopOrder P := Order.cof_ne_one_iff.mp (one_lt_aleph0.trans hcof_gt).ne'
      rcases eq_or_lt_of_le (aleph0_le_additivity_of_noTopOrder P) with hadd_eq | hadd_gt
      · let κ := finenessIndex P
        have hnot : ¬ IsKappaFine κ P := not_isKappaFine_finenessIndex hcof_gt
        simp only [isKappaFine_iff, not_forall] at hnot
        rcases hnot with ⟨X, hX_le, hX_ndom⟩
        have hX_eq : #X = κ := le_antisymm hX_le (by
          by_contra! hX_lt; exact hX_ndom (isKappaFine_of_lt_finenessIndex hX_lt X le_rfl))
        have he : Nonempty (κ.ord.ToType ≃ X) := by
          rw [← Cardinal.eq, Cardinal.mk_ord_toType, hX_eq]
        rcases he with ⟨e⟩
        have hne_set : ∀ f : ℕ → P, {α : κ.ord.ToType | ¬ ∃ n : ℕ, (e α).1 ≤ f n}.Nonempty :=
          fun f ↦ by
            by_contra h
            rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h
            refine hX_ndom ⟨Set.range f, Set.countable_range f, fun a ha ↦ ?_⟩
            have hall : ∃ n : ℕ, (e (e.symm ⟨a, ha⟩)).1 ≤ f n := by
              by_contra hnot_e; exact h (e.symm ⟨a, ha⟩) hnot_e
            rcases hall with ⟨n, hn⟩
            have heq : (e (e.symm ⟨a, ha⟩)).1 = a :=
              congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
            exact ⟨f n, Set.mem_range_self n, heq ▸ hn⟩
        let φ : (ℕ → P) → κ.ord.ToType := fun f ↦
          (wellFounded_lt : WellFounded (α := κ.ord.ToType) (· < ·)).min
            {α | ¬ ∃ n : ℕ, (e α).1 ≤ f n} (hne_set f)
        have hφ_mono : Monotone φ := fun f g hfg ↦ by
          have hmem_g : ¬ ∃ n : ℕ, (e (φ g)).1 ≤ g n :=
            (wellFounded_lt : WellFounded (α := κ.ord.ToType) (· < ·)).min_mem _ (hne_set g)
          exact WellFoundedLT.min_le (fun ⟨n, hn⟩ ↦ hmem_g ⟨n, hn.trans (hfg n)⟩)
        have hφ_cof : IsCofinal (Set.range φ) := fun α₀ ↦ by
          let S : Set P := Subtype.val '' (e '' Set.Iio α₀)
          have hS_lt : #S < κ :=
            (Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
              (cardinalMk_Iio_toType_lt_local α₀)
          rcases isKappaFine_of_lt_finenessIndex hS_lt S le_rfl with ⟨C, hC_cnt, hC_dom⟩
          rcases (hC_cnt.insert (Classical.arbitrary P)).exists_eq_range
            (Set.insert_nonempty _ _) with ⟨f, hf⟩
          refine ⟨φ f, Set.mem_range_self f, ?_⟩
          by_contra! hlt
          have hmem : ¬ ∃ n : ℕ, (e (φ f)).1 ≤ f n :=
            (wellFounded_lt : WellFounded (α := κ.ord.ToType) (· < ·)).min_mem _ (hne_set f)
          rcases hC_dom (e (φ f)).1 ⟨e (φ f), ⟨φ f, hlt, rfl⟩, rfl⟩ with ⟨c, hcC, hle⟩
          rcases (hf ▸ Set.mem_insert_of_mem _ hcC : c ∈ Set.range f) with ⟨n, rfl⟩
          exact hmem ⟨n, hle⟩
        exact TukeyGe.of_monotone_isCofinal hφ_mono hφ_cof
      · rw [finenessIndex_eq_additivity_of_gt_aleph0 hcof_gt hadd_gt]
        exact hproj.trans (tukeyGe_ord_toType_additivity P)

/-- If a nonempty upward-directed preorder $P$ satisfies $(\mathbb{N} \to P) \equiv_T P$, then $P$
Tukey dominates the initial ordinal of $\mathfrak{fi}(P)$. -/
theorem finenessIndex_tukeyLe_of_fun_nat_tukeyEquiv {P : Type u} [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (h : TukeyEquiv (ℕ → P) P) :
    TukeyGe P (finenessIndex P).ord.ToType :=
  h.2.trans (finenessIndex_le_fun_nat P)

/-- Countable power fineness when $\aleph_0 < \mathrm{add}(P)$:
`finenessIndex (ℕ → P) = finenessIndex P`. -/
theorem finenessIndex_fun_nat_of_aleph0_lt_additivity (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (hadd : ℵ₀ < additivity P) :
    finenessIndex (ℕ → P) = finenessIndex P := by
  have heq : TukeyEquiv (ℕ → P) P :=
    tukeyEquiv_pi_const_of_lift_lt_additivity (by simpa using hadd)
  rcases cof_eq_one_or_aleph0_le_of_isDirectedOrder P with hcof1 | hcof_inf
  · rw [finenessIndex_eq_one_of_cof_eq_one hcof1,
      finenessIndex_eq_one_of_cof_eq_one (heq.cof_congr.trans hcof1)]
  · rcases eq_or_lt_of_le hcof_inf with hcof_eq | hcof_gt
    · exact absurd ((additivity_le_cof P).trans hcof_eq.symm.le) hadd.not_ge
    · have hcof_gt' : ℵ₀ < Order.cof (ℕ → P) := by rwa [heq.cof_congr]
      exact le_antisymm (finenessIndex_le_of_tukeyGe heq.1 hcof_gt)
        (finenessIndex_le_of_tukeyGe heq.2 hcof_gt')

private lemma isKappaFine_fun_nat_of_lt_min {P : Type u} [Preorder P] [Nonempty P]
    [IsDirectedOrder P] {κ : Cardinal.{u}} (hκ_b : κ < Cardinal.lift.{u} boundingNumber)
    (hκ_P : IsKappaFine κ P) : IsKappaFine κ (ℕ → P) := by
  classical
  intro A hA
  have hB : ∀ n : ℕ, ∃ B : Set P, B.Countable ∧ ∀ x ∈ A, ∃ b ∈ B, x n ≤ b := fun n ↦
    let ⟨B, hB_cnt, hB_dom⟩ := hκ_P _ (Cardinal.mk_image_le.trans hA)
    ⟨B, hB_cnt, fun x hx ↦ hB_dom (x n) (Set.mem_image_of_mem _ hx)⟩
  choose B hB_cnt hB_dom using hB
  have hC : ∀ n : ℕ, ∃ c : ℕ → P, Monotone c ∧ ∀ x ∈ A, ∃ k : ℕ, x n ≤ c k := fun n ↦ by
    rcases ((hB_cnt n).insert (Classical.arbitrary P)).exists_eq_range
      (Set.insert_nonempty _ _) with ⟨g, hg⟩
    let c : ℕ → P := Nat.rec (g 0) fun k ck ↦ (exists_ge_ge ck (g (k + 1))).choose
    have hc_step : ∀ k, c k ≤ c (k + 1) ∧ g (k + 1) ≤ c (k + 1) :=
      fun k ↦ (exists_ge_ge (c k) (g (k + 1))).choose_spec
    refine ⟨c, monotone_nat_of_le_succ fun k ↦ (hc_step k).1, fun x hx ↦ ?_⟩
    rcases hB_dom n x hx with ⟨b, hbB, hxb⟩
    rcases (hg ▸ Set.mem_insert_of_mem _ hbB : b ∈ Set.range g) with ⟨k, rfl⟩
    refine ⟨k, hxb.trans ?_⟩
    cases k with | zero => exact le_rfl | succ k => exact (hc_step k).2
  choose c hc_mono hc_dom using hC
  have hx_seq : ∀ x : A, ∃ h : ℕ → ℕ, ∀ n : ℕ, x.1 n ≤ c n (h n) := fun x ↦ by
    have h' : ∀ n : ℕ, ∃ k : ℕ, x.1 n ≤ c n k := fun n ↦ hc_dom n x.1 x.2
    choose h hh using h'; exact ⟨h, hh⟩
  choose h hh using hx_seq
  have hH_lt : #(Set.range h) < boundingNumber := by
    rw [← Cardinal.lift_lt.{0, u}]
    calc Cardinal.lift.{u} #(Set.range h) ≤ Cardinal.lift.{0} #A := Cardinal.mk_range_le_lift
      _ = #A := Cardinal.lift_id' #A
      _ ≤ κ := hA
      _ < Cardinal.lift.{u} boundingNumber := hκ_b
  rw [← finenessIndex_fun_nat_eq_boundingNumber] at hH_lt
  rcases isKappaFine_of_lt_finenessIndex hH_lt (Set.range h) le_rfl with ⟨D, hD_cnt, hD_dom⟩
  refine ⟨(fun d n ↦ c n (d n)) '' D, hD_cnt.image _, fun x hx ↦ ?_⟩
  rcases hD_dom (h (⟨x, hx⟩ : A)) (Set.mem_range_self (⟨x, hx⟩ : A)) with ⟨d, hdD, hle⟩
  exact ⟨fun n ↦ c n (d n), Set.mem_image_of_mem _ hdD,
    fun n ↦ (hh (⟨x, hx⟩ : A) n).trans (hc_mono n (hle n))⟩

private lemma fun_nat_cof_gt_of_tukeyGe_nat {P : Type u} [Preorder P]
    (hP_nat : TukeyGe P ℕ) :
    TukeyGe (ℕ → P) (ℕ → ℕ) ∧ ℵ₀ < Order.cof (ℕ → ℕ) ∧ ℵ₀ < Order.cof (ℕ → P) := by
  have hpow : TukeyGe (ℕ → P) (ℕ → ℕ) := TukeyGe.pi fun _ ↦ hP_nat
  have hnat_cof : ℵ₀ < Order.cof (ℕ → ℕ) := by
    rw [cof_fun_nat_eq_dominatingNumber]
    exact aleph0_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber
  have hpow_cof : ℵ₀ < Order.cof (ℕ → P) := by
    rw [← Cardinal.lift_lt.{u, 0}, Cardinal.lift_aleph0]
    exact (Cardinal.aleph0_lt_lift.mpr hnat_cof).trans_le hpow.cof_le_lift
  exact ⟨hpow, hnat_cof, hpow_cof⟩

/-- Countable power fineness when $\mathrm{add}(P) = \aleph_0 < \mathrm{cof}(P)$:
`finenessIndex (ℕ → P) = min (Cardinal.lift.{u} boundingNumber) (finenessIndex P)`. -/
theorem finenessIndex_fun_nat_of_additivity_eq_aleph0 (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (hadd : additivity P = ℵ₀) (hcof : ℵ₀ < Order.cof P) :
    finenessIndex (ℕ → P) = min (Cardinal.lift.{u} boundingNumber) (finenessIndex P) := by
  rcases fun_nat_cof_gt_of_tukeyGe_nat
    (tukeyGe_nat_iff_not_isCountablyDirected.mpr
      (not_isCountablyDirected_of_additivity_eq_aleph0 hcof hadd)) with
    ⟨hpow_nat, hnat_cof, hpow_cof⟩
  have hpow_P : TukeyGe (ℕ → P) P :=
    tukeyGe_iff_exists_forall_exists_le.mpr ⟨fun f ↦ f 0, fun p ↦ ⟨fun _ ↦ p, fun _ hf ↦ hf 0⟩⟩
  apply le_antisymm
  · refine le_min ?_ (finenessIndex_le_of_tukeyGe hpow_P hcof)
    simpa only [Cardinal.lift_id', finenessIndex_fun_nat_eq_boundingNumber] using
      finenessIndex_lift_le_of_tukeyGe hpow_nat hnat_cof
  · by_contra! hlt
    exact not_isKappaFine_finenessIndex hpow_cof
      (isKappaFine_fun_nat_of_lt_min (hlt.trans_le (min_le_left _ _))
        (isKappaFine_of_lt_finenessIndex (hlt.trans_le (min_le_right _ _))))

/-- Countable power fineness when $\mathrm{cof}(P) = \aleph_0$:
`finenessIndex (ℕ → P) = Cardinal.lift.{u} boundingNumber`. -/
theorem finenessIndex_fun_nat_of_cof_eq_aleph0 (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (hcof : Order.cof P = ℵ₀) :
    finenessIndex (ℕ → P) = Cardinal.lift.{u} boundingNumber := by
  rcases fun_nat_cof_gt_of_tukeyGe_nat
    (tukeyGe_nat_iff_not_isCountablyDirected.mpr
      (not_isCountablyDirected_of_cof_eq_aleph0 hcof)) with
    ⟨hpow_nat, hnat_cof, hpow_cof⟩
  apply le_antisymm
  · simpa only [Cardinal.lift_id', finenessIndex_fun_nat_eq_boundingNumber] using
      finenessIndex_lift_le_of_tukeyGe hpow_nat hnat_cof
  · by_contra! hlt
    exact not_isKappaFine_finenessIndex hpow_cof
      (isKappaFine_fun_nat_of_lt_min hlt (isKappaFine_of_cof_le_aleph0 hcof.le _))

/-- Three-regime formula for the fineness index of a countable power $\mathbb{N} \to P$ of any
nonempty upward-directed preorder $P$:
- $\mathfrak{fi}(P^\omega) = \mathfrak{fi}(P)$ if $\mathrm{add}(P) > \aleph_0$,
- $\mathfrak{fi}(P^\omega) = \min\{\mathfrak{b}, \mathfrak{fi}(P)\}$ if
  $\mathrm{add}(P) = \aleph_0 < \mathrm{cof}(P)$, and
- $\mathfrak{fi}(P^\omega) = \mathfrak{b}$ if $\mathrm{cof}(P) = \aleph_0$. -/
theorem finenessIndex_fun_nat_cases (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P] :
    (ℵ₀ < additivity P → finenessIndex (ℕ → P) = finenessIndex P) ∧
    (additivity P = ℵ₀ → ℵ₀ < Order.cof P →
      finenessIndex (ℕ → P) = min (Cardinal.lift.{u} boundingNumber) (finenessIndex P)) ∧
    (Order.cof P = ℵ₀ → finenessIndex (ℕ → P) = Cardinal.lift.{u} boundingNumber) :=
  ⟨finenessIndex_fun_nat_of_aleph0_lt_additivity P,
   finenessIndex_fun_nat_of_additivity_eq_aleph0 P,
   finenessIndex_fun_nat_of_cof_eq_aleph0 P⟩

end CountablePowers

end Papers.arxiv_2605_25445
