module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajab Aghamov, Andrey Kudinov, Maik Thanh
   Nguyen, and Jakob Piribauer, "On Modal Logics of Full Products of Neighborhood Frames",
   arXiv:2606.31852, https://arxiv.org/abs/2606.31852 (EPTCS 447, 2026, pp. 1-15, DOI:
   https://doi.org/10.4204/EPTCS.447.1). Original paper copyright (c) 2026 Aghamov, Kudinov,
   Nguyen & Piribauer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31852.Prerequisites.Logic.NeighborhoodModal.Products
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Trimodal Full-Product Logics, Lower Bounds, and Separating Examples (`arXiv:2606.31852`)

Core definitions, syntactic comparisons of $(\mathrm{sub})$ and $(\mathrm{mix})$, Kripke
correspondence, lower bounds on full neighborhood products, topological soundness of
$\mathbf{S4}$, van Benthem's counterexample to $(\mathrm{com})$, and the 2-cycle serial
counterexample to $(\mathrm{sub})$, formalizing the introduction, preliminaries, and lower-bound
sections of Aghamov, Kudinov, Nguyen, and Piribauer, *On Modal Logics of Full Products of
Neighborhood Frames* (`arXiv:2606.31852`).

## Main declarations

- `MultiModal.logicT3m`, `MultiModal.logicD3m`, `MultiModal.isNormalLogic_logicT3m`,
  `MultiModal.isNormalLogic_logicD3m`, `MultiModal.logicD3m_subset_logicT3m`,
  `MultiModal.logicT3m_eq_logicAdd_var`, `MultiModal.logicD3m_eq_logicAdd_var`: the trimodal
  logics $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$, their normality, inclusion, and
  single-variable presentations.
- `MultiModal.axiomSub_mem_logicT3m`, `MultiModal.axiomMix_mem_logicFusion_K4_add_axiomSub_of_var`,
  `MultiModal.logicFusion_S4_add_axiomSub_eq_axiomMix`,
  `MultiModal.logicFusion_S4_addSet_axiomSub_eq_axiomMix`,
  `MultiModal.IsNormalLogic.axiomSub_mem_iff_axiomMix_of_logicFusion_S4`: syntactic derivation
  of $(\mathrm{sub})$ in $\mathsf{T}_3\mathsf{m}$ and equivalence of $(\mathrm{sub})$ and
  $(\mathrm{mix})$ over $\mathbf{S4} \otimes \mathbf{S4} \otimes \mathbf{S4}$.
- `MultiModal.KripkeFrame.axiomMix_mem_logic_iff`,
  `MultiModal.KripkeFrame.logicT3m_subset_logic_iff`,
  `MultiModal.KripkeFrame.rel_subset_zero_of_refl_of_comp_subset`,
  `MultiModal.KripkeFrame.logicD3m_subset_logic_iff`: first-order Kripke frame
  correspondences for $(\mathrm{mix})$, $\mathsf{T}_3\mathsf{m}$, and $\mathsf{D}_3\mathsf{m}$,
  together with full Kripke product properties.
- `MultiModal.logicT3m_subset_fullProd_logic`, `MultiModal.logicD3m_subset_fullProd_logic`,
  `MultiModal.logicT3m_subset_nhdFullProdLogic`, `MultiModal.logicD3m_subset_nhdFullProdLogic`:
  lower bounds $\mathsf{T}_3\mathsf{m} \subseteq \mathbf{T} \times_n^+ \mathbf{T}$ and
  $\mathsf{D}_3\mathsf{m} \subseteq \mathbf{D} \times_n^+ \mathbf{D}$.
- `MultiModal.topNhdFrame`, `MultiModal.logicUniS4_subset_topNhdFrame_logic`,
  `MultiModal.realTopFrame`, `MultiModal.vanBenthemVal`,
  `MultiModal.axiomCom_notMem_nhdFullProdLogic_S4`,
  `MultiModal.axiomCom_notMem_nhdProdLogic_S4`: topological $\mathbf{S4}$-soundness and van
  Benthem's counterexample on $\mathbb{R} \times \mathbb{R}$ refuting $(\mathrm{com})$ over
  $\mathbf{S4} \times_n^+ \mathbf{S4}$ and $\mathbf{S4} \times_n \mathbf{S4}$.
- `MultiModal.twoCycleFrame`, `MultiModal.logicUniD_subset_twoCycleFrame_logic`,
  `MultiModal.axiomSub_notMem_twoCycleFrame_fullProd_logic`,
  `MultiModal.axiomSub_notMem_nhdFullProdLogic_D_of_twoCycle`,
  `MultiModal.axiomSub_notMem_logicD3m`: 2-cycle serial frame falsifying $(\mathrm{sub})$ on
  its full product and separating $(\mathrm{sub})$ from $\mathbf{D} \times_n^+ \mathbf{D}$ and
  $\mathsf{D}_3\mathsf{m}$.

## Source correspondence

- `sections/intro.tex` (`\label{prop:submix}` and lines
  408–447): `MultiModal.axiomSub_mem_logicT3m`,
  `MultiModal.axiomMix_mem_logicFusion_K4_add_axiomSub_of_var`,
  `MultiModal.logicFusion_S4_add_axiomSub_eq_axiomMix`,
  `MultiModal.logicFusion_S4_addSet_axiomSub_eq_axiomMix`,
  `MultiModal.IsNormalLogic.axiomSub_mem_iff_axiomMix_of_logicFusion_S4`.
- `sections/intro.tex` (Example `\cite{vanbenguram}`, lines
  102–159): `MultiModal.topNhdFrame`, `MultiModal.logicUniS4_subset_topNhdFrame_logic`,
  `MultiModal.realTopFrame`, `MultiModal.realTopFrame_not_kripke`,
  `MultiModal.logicUniS4_subset_realTopFrame_logic`, `MultiModal.vanBenthemVal`,
  `MultiModal.nhdSatisfies_realTopFrame_fullProd_box_one_box_two`,
  `MultiModal.not_nhdSatisfies_realTopFrame_fullProd_box_two_box_one`,
  `MultiModal.axiomCom_notMem_realTopFrame_fullProd_logic`,
  `MultiModal.axiomCom_notMem_nhdFullProdLogic_S4`,
  `MultiModal.axiomCom_notMem_nhdFullProdLogic_T`,
  `MultiModal.axiomCom_notMem_nhdProdLogic_S4`,
  `MultiModal.axiomCom_notMem_nhdProdLogic_T`.
- `sections/intro.tex` (`\label{ex:sub-failure}`, lines 173–186
  and 460–462): `MultiModal.Formula.kripkeValidOnFrame_kripkeFullProdRel_box_iff_box_box`,
  `MultiModal.Formula.kripkeValidOnFrame_kripkeFullProdRel_axiomCom`,
  `MultiModal.Formula.kripkeValidOnFrame_kripkeFullProdRel_axiomSub_of_refl`,
  `MultiModal.twoCycleFrame`, `MultiModal.logicUniD_subset_twoCycleFrame_logic`,
  `MultiModal.kripkeSatisfies_twoCycleFrame_fullProd_box_zero`,
  `MultiModal.not_kripkeSatisfies_twoCycleFrame_fullProd_box_one`,
  `MultiModal.not_kripkeSatisfies_twoCycleFrame_fullProd_axiomSub`,
  `MultiModal.axiomSub_notMem_twoCycleFrame_fullProd_logic`,
  `MultiModal.axiomSub_notMem_twoCycleFrame_nhdFullProd_logic`,
  `MultiModal.axiomSub_notMem_nhdFullProdLogic_D_of_twoCycle`,
  `MultiModal.axiomSub_notMem_logicD3m`.
- `sections/products.tex` (definitions of $\mathsf{T}_3\mathsf{m}$
  and $\mathsf{D}_3\mathsf{m}$, lines 83–87): `MultiModal.logicT3m`, `MultiModal.logicD3m`,
  `MultiModal.isNormalLogic_logicT3m`, `MultiModal.isNormalLogic_logicD3m`,
  `MultiModal.logicD3m_subset_logicT3m`, `MultiModal.logicT3m_eq_logicAdd_var`,
  `MultiModal.logicD3m_eq_logicAdd_var`.
- `sections/products.tex` (Proposition `Kripkemix`, lines 91–93;
  Corollary `\label{prop:first-order}`, lines 111–117):
  `MultiModal.KripkeFrame.axiomMix_mem_logic_iff`,
  `MultiModal.KripkeFrame.forall_axiomMix_mem_logic_iff`,
  `MultiModal.KripkeFrame.logicT3m_subset_logic_iff`,
  `MultiModal.KripkeFrame.rel_subset_zero_of_refl_of_comp_subset`,
  `MultiModal.KripkeFrame.rel_subset_zero_of_logicT3m_subset`,
  `MultiModal.KripkeFrame.logicD3m_subset_logic_iff`.
- `sections/products.tex` (`\label{prop:lowerbound}`, lines
  123–127): `MultiModal.logicT3m_subset_fullProd_logic`,
  `MultiModal.logicD3m_subset_fullProd_logic`, `MultiModal.logicT3m_subset_nhdFullProdLogic`,
  `MultiModal.logicD3m_subset_nhdFullProdLogic`.

## Formalization Notes

None.
-/

@[expose] public section

universe v w w₁ w₂

namespace MultiModal

section PrivateHelpers

private lemma logicAddSet_schema_eq_logicAdd_var {I : Type*} {P : Type v}
    (Λ : Set (Formula I P)) (schema : Formula I P → Formula I P)
    (hsubst : ∀ (σ : P → Formula I P) (φ : Formula I P),
      (schema φ).subst σ = schema (φ.subst σ))
    (p : P) :
    logicAddSet Λ {φ : Formula I P | ∃ ψ, φ = schema ψ} =
      logicAdd Λ (schema (.var p)) := by
  rw [logicAddSet_def, logicAdd_def]
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_normalLogicClosure _)
    rintro φ (hφ | ⟨ψ, rfl⟩)
    · exact subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hφ)
    · have hp : schema (.var p) ∈ normalLogicClosure (insert (schema (.var p)) Λ) :=
        subset_normalLogicClosure _ (Set.mem_insert _ _)
      have hsub := (isNormalLogic_normalLogicClosure _).subst_closed hp (fun _ ↦ ψ)
      rwa [hsubst, Formula.subst_var_apply] at hsub
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_normalLogicClosure _)
    exact Set.insert_subset
      (subset_normalLogicClosure _ (Or.inr ⟨.var p, rfl⟩))
      (fun _ hφ ↦ subset_normalLogicClosure _ (Or.inl hφ))

private lemma box_neg_of_neg_of_axiomD_bot {I : Type*} {P : Type v}
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hD : Formula.axiomD i .bot ∈ Λ) {ψ : Formula I P} (hψ : ψ.neg ∈ Λ) :
    (Formula.box i ψ).neg ∈ Λ := by
  have himp : ψ.imp .bot ∈ Λ := hΛ.mp hψ (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
    exact fun hn h ↦ hn h)
  have hbox : (Formula.box i ψ).imp (Formula.box i .bot) ∈ Λ := hΛ.mem_box_mono i himp
  have hboxTop : Formula.box i (.neg .bot) ∈ Λ :=
    hΛ.nec i (hΛ.taut (.neg .bot) fun v ↦ by simp)
  have hnotBoxBot : (Formula.box i .bot).neg ∈ Λ := by
    have hD' : (Formula.box i .bot).imp (.neg (Formula.box i (.neg .bot))) ∈ Λ := hD
    exact hΛ.mp hboxTop (hΛ.mp hD' (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_box]
      exact fun h1 h2 hn ↦ h1 hn h2))
  exact hΛ.mp hnotBoxBot (hΛ.mp hbox (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_box]
    exact fun h1 h2 ha ↦ h2 (h1 ha)))

private lemma mem_or_neg_mem_of_isEmpty {I : Type*} {P : Type v} [IsEmpty P]
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hD : ∀ i : I, Formula.axiomD i .bot ∈ Λ) :
    ∀ φ : Formula I P, φ ∈ Λ ∨ φ.neg ∈ Λ := by
  intro φ
  induction φ with
  | bot => exact Or.inr (hΛ.taut (.neg .bot) fun v ↦ by simp)
  | var p => exact (IsEmpty.false p).elim
  | neg ψ ih =>
    rcases ih with h | h
    · exact Or.inr (hΛ.mp h (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun a hn ↦ hn a))
    · exact Or.inl h
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · rcases ih₂ with h₂ | h₂
      · exact Or.inl (hΛ.mem_and_intro h₁ h₂)
      · exact Or.inr (hΛ.mp h₂ (hΛ.taut _ fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
          exact fun hn h ↦ hn h.2))
    · exact Or.inr (hΛ.mp h₁ (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
        exact fun hn h ↦ hn h.1))
  | box i ψ ih =>
    rcases ih with h | h
    · exact Or.inl (hΛ.nec i h)
    · exact Or.inr (box_neg_of_neg_of_axiomD_bot hΛ (hD i) h)

private lemma box_imp_of_neg_of_axiomD_bot {I : Type*} {P : Type v}
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hD : Formula.axiomD i .bot ∈ Λ) {φ ψ : Formula I P} (hφ : φ.neg ∈ Λ) :
    (Formula.box i φ).imp ψ ∈ Λ :=
  hΛ.mp (box_neg_of_neg_of_axiomD_bot hΛ hD hφ) (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_box]
    exact fun hn hb ↦ (hn hb).elim)

private lemma axiomT_mem_of_isEmpty {I : Type*} {P : Type v} [IsEmpty P]
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hD : ∀ i : I, Formula.axiomD i .bot ∈ Λ) (i : I) (φ : Formula I P) :
    Formula.axiomT i φ ∈ Λ := by
  rw [Formula.axiomT_def]
  rcases mem_or_neg_mem_of_isEmpty hΛ hD φ with hφ | hφ
  · exact hΛ.mp hφ (hΛ.taut _ fun v ↦ by simp only [Formula.propEval_imp]; exact fun h _ ↦ h)
  · exact box_imp_of_neg_of_axiomD_bot hΛ (hD i) hφ

private lemma axiomMix_mem_of_isEmpty {I : Type*} {P : Type v} [IsEmpty P]
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hD : ∀ i : I, Formula.axiomD i .bot ∈ Λ) (i₀ i₁ i₂ : I) (φ : Formula I P) :
    Formula.axiomMix i₀ i₁ i₂ φ ∈ Λ := by
  rw [Formula.axiomMix_def]
  rcases mem_or_neg_mem_of_isEmpty hΛ hD φ with hφ | hφ
  · exact hΛ.mp (hΛ.mem_and_intro (hΛ.nec i₁ (hΛ.nec i₂ hφ)) (hΛ.nec i₂ (hΛ.nec i₁ hφ)))
      (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_box]
        exact fun h _ ↦ h)
  · exact box_imp_of_neg_of_axiomD_bot hΛ (hD i₀) hφ

private lemma axiomSub_mem_of_isEmpty {I : Type*} {P : Type v} [IsEmpty P]
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hD : ∀ i : I, Formula.axiomD i .bot ∈ Λ) (i₀ i₁ i₂ : I) (φ : Formula I P) :
    Formula.axiomSub i₀ i₁ i₂ φ ∈ Λ := by
  rw [Formula.axiomSub_def]
  rcases mem_or_neg_mem_of_isEmpty hΛ hD φ with hφ | hφ
  · exact hΛ.mp (hΛ.mem_and_intro (hΛ.nec i₁ hφ) (hΛ.nec i₂ hφ)) (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_box]
      exact fun h _ ↦ h)
  · exact box_imp_of_neg_of_axiomD_bot hΛ (hD i₀) hφ

end PrivateHelpers

section TrimodalLogics

/-! ### Trimodal Logics $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$ -/

/-- The trimodal logic $\mathsf{T}_3\mathsf{m} := (\mathbf{T} \otimes \mathbf{T} \otimes
\mathbf{T}) \oplus (\mathrm{mix})$, where modality `0` corresponds to $\Box$ and `1, 2` to
$\Box_1, \Box_2$. -/
def logicT3m {P : Type v} : Set (Formula (Fin 3) P) :=
  logicAddSet (logicFusion (fun _ : Fin 3 ↦ logicUniT))
    {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomMix 0 1 2 ψ}

/-- Definitional expansion of `logicT3m`. -/
lemma logicT3m_def {P : Type v} :
    (logicT3m : Set (Formula (Fin 3) P)) =
      logicAddSet (logicFusion (fun _ : Fin 3 ↦ logicUniT))
        {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomMix 0 1 2 ψ} := rfl

/-- `logicT3m` is a normal trimodal logic. -/
theorem isNormalLogic_logicT3m {P : Type v} :
    IsNormalLogic (logicT3m : Set (Formula (Fin 3) P)) :=
  isNormalLogic_logicAddSet _ _

/-- The trimodal fusion $\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}$ is contained in
$\mathsf{T}_3\mathsf{m}$. -/
theorem logicFusion_T_subset_logicT3m {P : Type v} :
    logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))) ⊆ logicT3m :=
  fun _ hφ ↦ subset_normalLogicClosure _ (Or.inl hφ)

/-- Every instance of $(\mathrm{mix})$ belongs to $\mathsf{T}_3\mathsf{m}$. -/
theorem axiomMix_mem_logicT3m {P : Type v} (φ : Formula (Fin 3) P) :
    Formula.axiomMix 0 1 2 φ ∈ logicT3m :=
  subset_normalLogicClosure _ (Or.inr ⟨φ, rfl⟩)

/-- Single-variable presentation of $\mathsf{T}_3\mathsf{m}$: for any variable `p : P`,
$\mathsf{T}_3\mathsf{m} = (\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus
\mathrm{mix}_{0, 1, 2}(p)$. -/
theorem logicT3m_eq_logicAdd_var {P : Type v} (p : P) :
    (logicT3m : Set (Formula (Fin 3) P)) =
      logicAdd (logicFusion (fun _ : Fin 3 ↦ logicUniT)) (Formula.axiomMix 0 1 2 (.var p)) :=
  logicAddSet_schema_eq_logicAdd_var _ (Formula.axiomMix 0 1 2)
    (fun σ φ ↦ Formula.subst_axiomMix σ 0 1 2 φ) p

/-- The trimodal logic $\mathsf{D}_3\mathsf{m} := (\mathbf{D} \otimes \mathbf{D} \otimes
\mathbf{D}) \oplus (\mathrm{mix})$, where modality `0` corresponds to $\Box$ and `1, 2` to
$\Box_1, \Box_2$. -/
def logicD3m {P : Type v} : Set (Formula (Fin 3) P) :=
  logicAddSet (logicFusion (fun _ : Fin 3 ↦ logicUniD))
    {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomMix 0 1 2 ψ}

/-- Definitional expansion of `logicD3m`. -/
lemma logicD3m_def {P : Type v} :
    (logicD3m : Set (Formula (Fin 3) P)) =
      logicAddSet (logicFusion (fun _ : Fin 3 ↦ logicUniD))
        {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomMix 0 1 2 ψ} := rfl

/-- `logicD3m` is a normal trimodal logic. -/
theorem isNormalLogic_logicD3m {P : Type v} :
    IsNormalLogic (logicD3m : Set (Formula (Fin 3) P)) :=
  isNormalLogic_logicAddSet _ _

/-- The trimodal fusion $\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}$ is contained in
$\mathsf{D}_3\mathsf{m}$. -/
theorem logicFusion_D_subset_logicD3m {P : Type v} :
    logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))) ⊆ logicD3m :=
  fun _ hφ ↦ subset_normalLogicClosure _ (Or.inl hφ)

/-- Every instance of $(\mathrm{mix})$ belongs to $\mathsf{D}_3\mathsf{m}$. -/
theorem axiomMix_mem_logicD3m {P : Type v} (φ : Formula (Fin 3) P) :
    Formula.axiomMix 0 1 2 φ ∈ logicD3m :=
  subset_normalLogicClosure _ (Or.inr ⟨φ, rfl⟩)

/-- Single-variable presentation of $\mathsf{D}_3\mathsf{m}$: for any variable `p : P`,
$\mathsf{D}_3\mathsf{m} = (\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) \oplus
\mathrm{mix}_{0, 1, 2}(p)$. -/
theorem logicD3m_eq_logicAdd_var {P : Type v} (p : P) :
    (logicD3m : Set (Formula (Fin 3) P)) =
      logicAdd (logicFusion (fun _ : Fin 3 ↦ logicUniD)) (Formula.axiomMix 0 1 2 (.var p)) :=
  logicAddSet_schema_eq_logicAdd_var _ (Formula.axiomMix 0 1 2)
    (fun σ φ ↦ Formula.subst_axiomMix σ 0 1 2 φ) p

/-- $\mathsf{D}_3\mathsf{m} \subseteq \mathsf{T}_3\mathsf{m}$. -/
theorem logicD3m_subset_logicT3m {P : Type v} :
    (logicD3m : Set (Formula (Fin 3) P)) ⊆ logicT3m := by
  rw [logicD3m_def, logicT3m_def, logicAddSet_def, logicAddSet_def]
  exact normalLogicClosure_mono (Set.union_subset_union_left _
    (normalLogicClosure_mono (Set.iUnion_mono fun _ ↦
      Set.image_mono logicUniD_subset_logicUniT)))

/-- Every reflexivity axiom $\mathrm{T}_i(\varphi)$ belongs to $\mathsf{T}_3\mathsf{m}$. -/
theorem axiomT_mem_logicT3m {P : Type v} (i : Fin 3) (φ : Formula (Fin 3) P) :
    Formula.axiomT i φ ∈ logicT3m := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    have hfus : Formula.axiomT i (.var p) ∈
        logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))) := by
      simpa using mapModality_mem_logicFusion (fun _ : Fin 3 ↦ logicUniT) (j := i)
        (subset_normalLogicClosure _ ⟨.var p, rfl⟩)
    simpa using isNormalLogic_logicT3m.subst_closed (logicFusion_T_subset_logicT3m hfus) (fun _ ↦ φ)
  · have : IsEmpty P := not_nonempty_iff.mp hP
    refine axiomT_mem_of_isEmpty isNormalLogic_logicT3m (fun j ↦ ?_) i φ
    have hDbot : Formula.axiomD () (.bot : Formula Unit P) ∈
        (logicUniT : Set (Formula Unit P)) :=
      logicUniD_subset_logicUniT (subset_normalLogicClosure _ ⟨.bot, rfl⟩)
    exact logicFusion_T_subset_logicT3m (by
      simpa using mapModality_mem_logicFusion (fun _ : Fin 3 ↦ logicUniT) (j := j) hDbot)

/-- Every seriality axiom $\mathrm{D}_i(\varphi)$ belongs to $\mathsf{D}_3\mathsf{m}$. -/
theorem axiomD_mem_logicD3m {P : Type v} (i : Fin 3) (φ : Formula (Fin 3) P) :
    Formula.axiomD i φ ∈ logicD3m := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    have hfus : Formula.axiomD i (.var p) ∈
        logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))) := by
      simpa using mapModality_mem_logicFusion (fun _ : Fin 3 ↦ logicUniD) (j := i)
        (subset_normalLogicClosure _ ⟨.var p, rfl⟩)
    simpa using isNormalLogic_logicD3m.subst_closed (logicFusion_D_subset_logicD3m hfus) (fun _ ↦ φ)
  · have : IsEmpty P := not_nonempty_iff.mp hP
    have hD : ∀ j : Fin 3, Formula.axiomD j (.bot : Formula (Fin 3) P) ∈ logicD3m := fun j ↦
      logicFusion_D_subset_logicD3m (by
        simpa using mapModality_mem_logicFusion (fun _ : Fin 3 ↦ logicUniD) (j := j)
          (subset_normalLogicClosure _ ⟨.bot, rfl⟩))
    exact isNormalLogic_logicD3m.mem_axiomD_of_axiomT i
      (axiomT_mem_of_isEmpty isNormalLogic_logicD3m hD i φ)
      (axiomT_mem_of_isEmpty isNormalLogic_logicD3m hD i φ.neg)

private lemma logicUniT_eq_logicUniD_of_isEmpty {P : Type v} [IsEmpty P] :
    (logicUniT : Set (Formula Unit P)) = logicUniD := by
  apply Set.Subset.antisymm _ logicUniD_subset_logicUniT
  rw [logicUniT_def]
  refine normalLogicClosure_minimal ?_ isNormalLogic_logicUniD
  rintro _ ⟨ψ, rfl⟩
  exact axiomT_mem_of_isEmpty isNormalLogic_logicUniD
    (fun _ ↦ subset_normalLogicClosure _ ⟨.bot, rfl⟩) () ψ

/-- Over an empty variable type `P`, $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$
coincide. -/
theorem logicT3m_eq_logicD3m_of_isEmpty {P : Type v} [IsEmpty P] :
    (logicT3m : Set (Formula (Fin 3) P)) = logicD3m := by
  rw [logicT3m_def, logicD3m_def, logicUniT_eq_logicUniD_of_isEmpty]

end TrimodalLogics

section SubMixComparison

/-! ### Comparison of $(\mathrm{sub})$ and $(\mathrm{mix})$ -/

/-- Every instance of $(\mathrm{sub})$ belongs to $\mathsf{T}_3\mathsf{m}$ (for every
variable type `P`, possibly empty). -/
theorem axiomSub_mem_logicT3m {P : Type v} (φ : Formula (Fin 3) P) :
    Formula.axiomSub 0 1 2 φ ∈ logicT3m :=
  isNormalLogic_logicT3m.mem_axiomSub_of_axiomMix_axiomT
    (axiomT_mem_logicT3m 1) (axiomT_mem_logicT3m 2) (axiomMix_mem_logicT3m φ)

/-- Over $\mathbf{K4} \otimes \mathbf{K4} \otimes \mathbf{K4} \oplus \mathrm{sub}_{0, 1, 2}(p)$,
every instance of $(\mathrm{mix})$ is derivable. -/
theorem axiomMix_mem_logicFusion_K4_add_axiomSub_of_var {P : Type v} (p : P)
    (φ : Formula (Fin 3) P) :
    Formula.axiomMix 0 1 2 φ ∈
      logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniK4 : Set (Formula Unit P))))
        (Formula.axiomSub 0 1 2 (.var p)) := by
  have hvar := axiomMix_mem_logicFusion_K4_add_axiomSub (I := Fin 3) 0 1 2 p
  simpa using (isNormalLogic_logicAdd _ _).subst_closed hvar (fun _ ↦ φ)

/-- Over $\mathbf{S4} \otimes \mathbf{S4} \otimes \mathbf{S4}$, adjoining $\mathrm{sub}_{0,
1, 2}(p)$ yields the same normal trimodal logic as adjoining $\mathrm{mix}_{0, 1, 2}(p)$. -/
theorem logicFusion_S4_add_axiomSub_eq_axiomMix {P : Type v} (p : P) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
      (Formula.axiomSub 0 1 2 (.var p)) =
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) :=
  logicFusion_S4_add_axiomSub_eq_add_axiomMix 0 1 2 p

/-- Over $\mathbf{S4} \otimes \mathbf{S4} \otimes \mathbf{S4}$, adjoining the schema
$(\mathrm{sub})$ yields the same normal trimodal logic as adjoining the schema
$(\mathrm{mix})$, for any variable type `P` (possibly empty). -/
theorem logicFusion_S4_addSet_axiomSub_eq_axiomMix {P : Type v} :
    logicAddSet (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
      {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomSub 0 1 2 ψ} =
    logicAddSet (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
      {φ : Formula (Fin 3) P | ∃ ψ, φ = Formula.axiomMix 0 1 2 ψ} := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    rw [logicAddSet_schema_eq_logicAdd_var _ (Formula.axiomSub 0 1 2)
        (fun σ φ ↦ Formula.subst_axiomSub σ 0 1 2 φ) p,
      logicAddSet_schema_eq_logicAdd_var _ (Formula.axiomMix 0 1 2)
        (fun σ φ ↦ Formula.subst_axiomMix σ 0 1 2 φ) p]
    exact logicFusion_S4_add_axiomSub_eq_add_axiomMix 0 1 2 p
  · have : IsEmpty P := not_nonempty_iff.mp hP
    set F := logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P)))
    have hF : IsNormalLogic F := isNormalLogic_logicFusion _
    have hD : ∀ i : Fin 3, Formula.axiomD i (.bot : Formula (Fin 3) P) ∈ F := fun i ↦ by
      have hunit : Formula.axiomD () (.bot : Formula Unit P) ∈
          (logicUniS4 : Set (Formula Unit P)) :=
        logicUniT_subset_logicUniS4 (logicUniD_subset_logicUniT
          (subset_normalLogicClosure _ ⟨.bot, rfl⟩))
      simpa using mapModality_mem_logicFusion (fun _ : Fin 3 ↦ logicUniS4) hunit
    have hEq : ∀ Γ : Set (Formula (Fin 3) P), Γ ⊆ F → logicAddSet F Γ = F := fun Γ hΓ ↦ by
      rw [logicAddSet_def]
      exact Set.Subset.antisymm (normalLogicClosure_minimal (Set.union_subset Set.Subset.rfl hΓ) hF)
        (Set.subset_union_left.trans (subset_normalLogicClosure _))
    rw [hEq _ (by rintro _ ⟨ψ, rfl⟩; exact axiomSub_mem_of_isEmpty hF hD 0 1 2 ψ),
      hEq _ (by rintro _ ⟨ψ, rfl⟩; exact axiomMix_mem_of_isEmpty hF hD 0 1 2 ψ)]

/-- In any normal trimodal logic extending $\mathbf{S4} \otimes \mathbf{S4} \otimes \mathbf{S4}$,
$\mathrm{sub}_{0, 1, 2}(p)$ belongs to $\Lambda$ iff $\mathrm{mix}_{0, 1, 2}(p)$ belongs to
$\Lambda$. -/
theorem IsNormalLogic.axiomSub_mem_iff_axiomMix_of_logicFusion_S4 {P : Type v}
    {Λ : Set (Formula (Fin 3) P)} (hΛ : IsNormalLogic Λ)
    (hS4 : logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))) ⊆ Λ) (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∈ Λ ↔ Formula.axiomMix 0 1 2 (.var p) ∈ Λ := by
  have heq := logicFusion_S4_add_axiomSub_eq_add_axiomMix (I := Fin 3) 0 1 2 p
  refine ⟨fun hsub ↦ ?_, fun hmix ↦ ?_⟩
  · have hcl : logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
        (Formula.axiomSub 0 1 2 (.var p)) ⊆ Λ := by
      rw [logicAdd_def]; exact normalLogicClosure_minimal (Set.insert_subset hsub hS4) hΛ
    rw [heq] at hcl; exact hcl (subset_normalLogicClosure _ (Set.mem_insert _ _))
  · have hcl : logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniS4 : Set (Formula Unit P))))
        (Formula.axiomMix 0 1 2 (.var p)) ⊆ Λ := by
      rw [logicAdd_def]; exact normalLogicClosure_minimal (Set.insert_subset hmix hS4) hΛ
    rw [← heq] at hcl; exact hcl (subset_normalLogicClosure _ (Set.mem_insert _ _))

end SubMixComparison

section KripkeCorrespondenceAndProducts

/-! ### Kripke Correspondence for $(\mathrm{mix})$, $\mathsf{T}_3\mathsf{m}$, and
$\mathsf{D}_3\mathsf{m}$ -/

/-- Kripke correspondence for $(\mathrm{mix})$ on bundled trimodal Kripke frames:
`Formula.axiomMix 0 1 2 (.var p) ∈ F.logic` iff $R_1 \circ R_2 \subseteq R_0$ and
$R_2 \circ R_1 \subseteq R_0$. -/
theorem KripkeFrame.axiomMix_mem_logic_iff {P : Type v} (F : KripkeFrame.{0, w} (Fin 3))
    (p : P) :
    Formula.axiomMix 0 1 2 (.var p) ∈ (F.logic : Set (Formula (Fin 3) P)) ↔
      (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0 :=
  Formula.kripkeValidOnFrame_axiomMix_iff p

/-- Schema-level Kripke correspondence for $(\mathrm{mix})$ when `P` is nonempty. -/
theorem KripkeFrame.forall_axiomMix_mem_logic_iff {P : Type v} [Nonempty P]
    (F : KripkeFrame.{0, w} (Fin 3)) :
    (∀ φ : Formula (Fin 3) P,
        Formula.axiomMix 0 1 2 φ ∈ (F.logic : Set (Formula (Fin 3) P))) ↔
      (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0 := by
  refine ⟨fun h ↦ (F.axiomMix_mem_logic_iff (Classical.arbitrary P)).mp (h _),
    fun ⟨h12, h21⟩ φ ↦ Formula.kripkeValidOnFrame_axiomMix_of_comp_subset h12 h21 φ⟩

private lemma kripke_logicFusion_subset {P : Type v} (F : KripkeFrame.{0, w} (Fin 3))
    (L : Set (Formula Unit P)) (h : ∀ i : Fin 3, L ⊆ kripkeFrameLogic (fun _ : Unit ↦ F.rel i)) :
    logicFusion (fun _ : Fin 3 ↦ L) ⊆ F.logic := by
  rw [logicFusion_def]
  refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
  rintro _ hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨i, χ, hχ, rfl⟩
  rw [KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_mapModality_iff]
  exact h i hχ

/-- First-order Kripke frame correspondence for $\mathsf{T}_3\mathsf{m}$:
$F \models \mathsf{T}_3\mathsf{m}$ iff $R_0, R_1, R_2$ are reflexive and
$R_1 \circ R_2, R_2 \circ R_1 \subseteq R_0$. -/
theorem KripkeFrame.logicT3m_subset_logic_iff {P : Type v} [Nonempty P]
    (F : KripkeFrame.{0, w} (Fin 3)) :
    (logicT3m : Set (Formula (Fin 3) P)) ⊆ F.logic ↔
      (∀ i : Fin 3, ∀ w : F.World, (w, w) ∈ F.rel i) ∧
        (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0 := by
  constructor
  · intro h
    let p : P := Classical.arbitrary P
    exact ⟨fun i ↦ (Formula.kripkeValidOnFrame_axiomT_iff p).mp
        (h (axiomT_mem_logicT3m i (.var p))),
      (F.axiomMix_mem_logic_iff p).mp (h (axiomMix_mem_logicT3m (.var p)))⟩
  · rintro ⟨hrefl, h12, h21⟩
    rw [logicT3m_def, logicAddSet_def]
    refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
    rintro φ (hφ | ⟨ψ, rfl⟩)
    · exact kripke_logicFusion_subset F logicUniT
        (fun i ↦ logicUniT_subset_kripkeFrameLogic_iff.mpr (hrefl i)) hφ
    · exact Formula.kripkeValidOnFrame_axiomMix_of_comp_subset h12 h21 ψ

/-- Under reflexivity of $R_1$ and $R_2$, the mixing conditions $R_1 \circ R_2 \subseteq R_0$
and $R_2 \circ R_1 \subseteq R_0$ imply $R_1 \subseteq R_0$ and $R_2 \subseteq R_0$. -/
theorem KripkeFrame.rel_subset_zero_of_refl_of_comp_subset (F : KripkeFrame.{0, w} (Fin 3))
    (h1 : ∀ w : F.World, (w, w) ∈ F.rel 1) (h2 : ∀ w : F.World, (w, w) ∈ F.rel 2)
    (h12 : (F.rel 1).comp (F.rel 2) ⊆ F.rel 0)
    (h21 : (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) :
    F.rel 1 ⊆ F.rel 0 ∧ F.rel 2 ⊆ F.rel 0 :=
  ⟨fun ⟨_, v⟩ hwv ↦ h12 ⟨v, hwv, h2 v⟩, fun ⟨_, v⟩ hwv ↦ h21 ⟨v, hwv, h1 v⟩⟩

/-- Any Kripke frame validating $\mathsf{T}_3\mathsf{m}$ satisfies $R_1 \subseteq R_0$ and
$R_2 \subseteq R_0$. -/
theorem KripkeFrame.rel_subset_zero_of_logicT3m_subset {P : Type v} [Nonempty P]
    (F : KripkeFrame.{0, w} (Fin 3)) (h : (logicT3m : Set (Formula (Fin 3) P)) ⊆ F.logic) :
    F.rel 1 ⊆ F.rel 0 ∧ F.rel 2 ⊆ F.rel 0 := by
  obtain ⟨hrefl, h12, h21⟩ := F.logicT3m_subset_logic_iff.mp h
  exact F.rel_subset_zero_of_refl_of_comp_subset (hrefl 1) (hrefl 2) h12 h21

/-- First-order Kripke frame correspondence for $\mathsf{D}_3\mathsf{m}$:
$F \models \mathsf{D}_3\mathsf{m}$ iff $R_0, R_1, R_2$ are serial and
$R_1 \circ R_2, R_2 \circ R_1 \subseteq R_0$. -/
theorem KripkeFrame.logicD3m_subset_logic_iff {P : Type v} [Nonempty P]
    (F : KripkeFrame.{0, w} (Fin 3)) :
    (logicD3m : Set (Formula (Fin 3) P)) ⊆ F.logic ↔
      (∀ i : Fin 3, ∀ w : F.World, ∃ v : F.World, (w, v) ∈ F.rel i) ∧
        (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0 := by
  constructor
  · intro h
    let p : P := Classical.arbitrary P
    exact ⟨fun i ↦ (Formula.kripkeValidOnFrame_axiomD_iff p).mp
        (h (axiomD_mem_logicD3m i (.var p))),
      (F.axiomMix_mem_logic_iff p).mp (h (axiomMix_mem_logicD3m (.var p)))⟩
  · rintro ⟨hser, h12, h21⟩
    rw [logicD3m_def, logicAddSet_def]
    refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
    rintro φ (hφ | ⟨ψ, rfl⟩)
    · exact kripke_logicFusion_subset F logicUniD
        (fun i ↦ logicUniD_subset_kripkeFrameLogic_iff.mpr (hser i)) hφ
    · exact Formula.kripkeValidOnFrame_axiomMix_of_comp_subset h12 h21 ψ

/-- On any full product of Kripke frames, $\Box \varphi \leftrightarrow \Box_1 \Box_2 \varphi$
is valid. -/
theorem Formula.kripkeValidOnFrame_kripkeFullProdRel_box_iff_box_box {P : Type v}
    {W₁ : Type w₁} {W₂ : Type w₂} (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂)
    (φ : Formula (Fin 3) P) :
    ((Formula.box 0 φ).iff (Formula.box 1 (Formula.box 2 φ))).KripkeValidOnFrame
      (kripkeFullProdRel R₁ R₂) := by
  intro V ⟨x, y⟩
  simp only [kripkeSatisfies_iff, kripkeSatisfies_box, mem_kripkeFullProdRel_zero_iff,
    mem_kripkeFullProdRel_one_iff, mem_kripkeFullProdRel_two_iff]
  constructor
  · intro h u hu v hv
    exact h v ⟨hv.1 ▸ hu.1, hu.2 ▸ hv.2⟩
  · intro h ⟨a, b⟩ ⟨hxa, hyb⟩
    exact h (a, y) ⟨hxa, rfl⟩ (a, b) ⟨rfl, hyb⟩

/-- Every full product of Kripke frames validates the commutation axiom
$(\mathrm{com}) = \Box_1 \Box_2 \varphi \leftrightarrow \Box_2 \Box_1 \varphi$. -/
theorem Formula.kripkeValidOnFrame_kripkeFullProdRel_axiomCom {P : Type v}
    {W₁ : Type w₁} {W₂ : Type w₂} (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂)
    (φ : Formula (Fin 3) P) :
    (Formula.axiomCom 1 2 φ).KripkeValidOnFrame (kripkeFullProdRel R₁ R₂) := by
  intro V ⟨x, y⟩
  simp only [axiomCom_def, kripkeSatisfies_iff, kripkeSatisfies_box,
    mem_kripkeFullProdRel_one_iff, mem_kripkeFullProdRel_two_iff]
  constructor
  · intro h u hu v hv
    exact h (v.1, y) ⟨hu.1 ▸ hv.1, rfl⟩ v ⟨rfl, hv.2 ▸ hu.2⟩
  · intro h u hu v hv
    exact h (x, v.2) ⟨rfl, hu.2 ▸ hv.2⟩ v ⟨hv.1 ▸ hu.1, rfl⟩

/-- On the full product of two reflexive Kripke frames, the subsumption axiom
$(\mathrm{sub})$ is valid. -/
theorem Formula.kripkeValidOnFrame_kripkeFullProdRel_axiomSub_of_refl {P : Type v}
    {W₁ : Type w₁} {W₂ : Type w₂} {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    (h₁ : ∀ w : W₁, (w, w) ∈ R₁ ()) (h₂ : ∀ w : W₂, (w, w) ∈ R₂ ())
    (φ : Formula (Fin 3) P) :
    (Formula.axiomSub 0 1 2 φ).KripkeValidOnFrame (kripkeFullProdRel R₁ R₂) := by
  refine Formula.kripkeValidOnFrame_axiomSub_of_subset ?_ ?_ φ
  · rintro ⟨w, v⟩ hwv
    rw [mem_kripkeFullProdRel_one_iff] at hwv
    exact mem_kripkeFullProdRel_zero_iff.mpr ⟨hwv.1, hwv.2 ▸ h₂ w.2⟩
  · rintro ⟨w, v⟩ hwv
    rw [mem_kripkeFullProdRel_two_iff] at hwv
    exact mem_kripkeFullProdRel_zero_iff.mpr ⟨hwv.1 ▸ h₁ w.1, hwv.2⟩

end KripkeCorrespondenceAndProducts

section LowerBounds

/-! ### Lower Bounds on Full Neighborhood Products -/

/-- For any two $\mathbf{D}$-neighborhood frames `X` and `Y`, their full product validates
$\mathsf{D}_3\mathsf{m}$. -/
theorem logicD3m_subset_fullProd_logic {P : Type v}
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniD : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniD : Set (Formula Unit P))) :
    (logicD3m : Set (Formula (Fin 3) P)) ⊆ (X.fullProd Y).logic := by
  rw [logicD3m_def, logicAddSet_def]
  refine normalLogicClosure_minimal ?_ (X.fullProd Y).isNormalLogic_logic
  rintro φ (hφ | ⟨ψ, rfl⟩)
  · exact logicFusion_D_subset_fullProd_logic hX hY hφ
  · exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomMix X.nhds Y.nhds ψ

/-- Lower bound for $\mathbf{D} \times_n^+ \mathbf{D}$:
$\mathsf{D}_3\mathsf{m} \subseteq \mathbf{D} \times_n^+ \mathbf{D}$ for every variable type
`P` and world universe `w`. -/
theorem logicD3m_subset_nhdFullProdLogic {P : Type v} :
    (logicD3m : Set (Formula (Fin 3) P)) ⊆ nhdFullProdLogic.{v, w} logicUniD logicUniD :=
  fun _ hφ ↦ mem_nhdFullProdLogic_iff.mpr fun _ hX _ hY ↦ logicD3m_subset_fullProd_logic hX hY hφ

/-- For any two $\mathbf{T}$-neighborhood frames `X` and `Y`, their full product validates
$\mathsf{T}_3\mathsf{m}$. -/
theorem logicT3m_subset_fullProd_logic {P : Type v}
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniT : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniT : Set (Formula Unit P))) :
    (logicT3m : Set (Formula (Fin 3) P)) ⊆ (X.fullProd Y).logic := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    rw [logicT3m_eq_logicAdd_var p]
    exact logicFusion_T_add_axiomMix_subset_fullProd_logic p hX hY
  · have : IsEmpty P := not_nonempty_iff.mp hP
    rw [logicT3m_eq_logicD3m_of_isEmpty]
    exact logicD3m_subset_fullProd_logic
      (nhdFrameClass_antitone logicUniD_subset_logicUniT hX)
      (nhdFrameClass_antitone logicUniD_subset_logicUniT hY)

/-- Lower bound for $\mathbf{T} \times_n^+ \mathbf{T}$:
$\mathsf{T}_3\mathsf{m} \subseteq \mathbf{T} \times_n^+ \mathbf{T}$ for every variable type
`P` and world universe `w`. -/
theorem logicT3m_subset_nhdFullProdLogic {P : Type v} :
    (logicT3m : Set (Formula (Fin 3) P)) ⊆ nhdFullProdLogic.{v, w} logicUniT logicUniT :=
  fun _ hφ ↦ mem_nhdFullProdLogic_iff.mpr fun _ hX _ hY ↦ logicT3m_subset_fullProd_logic hX hY hφ

end LowerBounds

section TopologicalAndVanBenthem

/-! ### Topological Semantics and Van Benthem's Counterexample to $(\mathrm{com})$ -/

/-- The unimodal filter-neighborhood frame induced by the neighborhood filters of a nonempty
topological space `W` (under the closure/interior interpretation). -/
def topNhdFrame (W : Type w) [TopologicalSpace W] [Nonempty W] :
    NeighborhoodFrame.{0, w} Unit where
  World := W
  nonempty := inferInstance
  nhds := fun _ ↦ nhds

/-- Definitional expansion of `topNhdFrame`. -/
lemma topNhdFrame_def (W : Type w) [TopologicalSpace W] [Nonempty W] :
    topNhdFrame W =
      ({ World := W, nonempty := inferInstance, nhds := fun _ ↦ nhds } :
        NeighborhoodFrame.{0, w} Unit) := rfl

lemma topNhdFrame_world (W : Type w) [TopologicalSpace W] [Nonempty W] :
    (topNhdFrame W).World = W := rfl

lemma topNhdFrame_nhds_apply (W : Type w) [TopologicalSpace W] [Nonempty W] (w : W) :
    (topNhdFrame W).nhds () w = @nhds W _ w := rfl

/-- Every topological space validates $\mathbf{S4}$ under the interior neighborhood
interpretation. -/
theorem logicUniS4_subset_topNhdFrame_logic {P : Type v} (W : Type w) [TopologicalSpace W]
    [Nonempty W] :
    (logicUniS4 : Set (Formula Unit P)) ⊆ (topNhdFrame W).logic := by
  change (logicUniS4 : Set (Formula Unit P)) ⊆
    nhdFrameLogic (fun _ : Unit ↦ (nhds : W → Filter W))
  rw [logicUniS4_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic _)
  rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩)
  · exact Formula.nhdValidOnFrame_axiomT_of_mem_self
      (τ := fun _ : Unit ↦ (nhds : W → Filter W)) (i := ())
      (fun w U hU ↦ mem_of_mem_nhds hU) ψ
  · exact Formula.nhdValidOnFrame_axiomFour_of_mem_setOf
      (τ := fun _ : Unit ↦ (nhds : W → Filter W)) (i := ())
      (fun w U hU ↦ eventually_eventually_nhds.mpr hU) ψ

/-- Every topological space validates $\mathbf{T}$ under the interior neighborhood
interpretation. -/
theorem logicUniT_subset_topNhdFrame_logic {P : Type v} (W : Type w) [TopologicalSpace W]
    [Nonempty W] :
    (logicUniT : Set (Formula Unit P)) ⊆ (topNhdFrame W).logic :=
  logicUniT_subset_logicUniS4.trans (logicUniS4_subset_topNhdFrame_logic W)

/-- The standard Euclidean neighborhood frame on $\mathbb{R}$ equipped with the usual
neighborhood filter `nhds`. -/
def realTopFrame : NeighborhoodFrame.{0, 0} Unit where
  World := ℝ
  nonempty := ⟨0⟩
  nhds := fun _ ↦ nhds

/-- Definitional expansion of `realTopFrame`. -/
lemma realTopFrame_def : realTopFrame =
    ({ World := ℝ, nonempty := ⟨0⟩, nhds := fun _ ↦ nhds } : NeighborhoodFrame.{0, 0} Unit) := rfl
lemma realTopFrame_world : realTopFrame.World = ℝ := rfl
lemma realTopFrame_nhds_apply (x : ℝ) : realTopFrame.nhds () x = nhds x := rfl

/-- `realTopFrame` is nontrivial and does not arise from any Kripke relation via
`kripkeToNhd`. -/
theorem realTopFrame_not_kripke :
    Nontrivial realTopFrame.World ∧
      ∀ R : Unit → SetRel realTopFrame.World realTopFrame.World,
        realTopFrame.nhds ≠ kripkeToNhd R := by
  refine ⟨(inferInstance : Nontrivial ℝ), fun R heq ↦ ?_⟩
  let R' : Unit → SetRel ℝ ℝ := R
  have heq' : (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ)) = kripkeToNhd R' := heq
  have hfn : nhds (0 : ℝ) = kripkeToNhd R' () 0 := congrFun (congrFun heq' ()) 0
  let S : Set ℝ := {v : ℝ | (0, v) ∈ R' ()}
  have hS : S ∈ nhds (0 : ℝ) := by rw [hfn]; exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have heps : ε / 2 ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have hdiff : S \ {ε / 2} ∈ nhds (0 : ℝ) := Metric.mem_nhds_iff.mpr ⟨ε / 2, half_pos hε,
    fun x hx ↦ ⟨hball (by
        rw [Metric.mem_ball, Real.dist_0_eq_abs] at hx ⊢; exact lt_trans hx (half_lt_self hε)),
      fun hxe ↦ by
        rw [Metric.mem_ball, Real.dist_0_eq_abs, Set.mem_singleton_iff.mp hxe,
          abs_of_pos (half_pos hε)] at hx
        exact lt_irrefl _ hx⟩⟩
  rw [hfn] at hdiff
  exact (mem_kripkeToNhd_iff.mp hdiff (ε / 2) heps).2 rfl

/-- `realTopFrame` validates $\mathbf{S4}$. -/
theorem logicUniS4_subset_realTopFrame_logic {P : Type v} :
    (logicUniS4 : Set (Formula Unit P)) ⊆ realTopFrame.logic := by
  change (logicUniS4 : Set (Formula Unit P)) ⊆ (topNhdFrame ℝ).logic
  exact logicUniS4_subset_topNhdFrame_logic ℝ

/-- `realTopFrame` validates $\mathbf{T}$. -/
theorem logicUniT_subset_realTopFrame_logic {P : Type v} :
    (logicUniT : Set (Formula Unit P)) ⊆ realTopFrame.logic :=
  logicUniT_subset_logicUniS4.trans logicUniS4_subset_realTopFrame_logic

/-- Van Benthem's counterexample valuation on $\mathbb{R} \times \mathbb{R}$, assigning to `p`
the double-wedge union $\{ (x, y) \in \mathbb{R}^2 \mid |y| < |x| \} \cup (\{0\} \times
\mathbb{R})$. -/
noncomputable def vanBenthemVal {P : Type v} (p : P) : P → Set (ℝ × ℝ) := by
  classical
  exact fun q ↦ if q = p then {r : ℝ × ℝ | |r.2| < |r.1| ∨ r.1 = 0} else ∅

/-- Definitional expansion of `vanBenthemVal`. -/
lemma vanBenthemVal_def {P : Type v} (p : P) :
    vanBenthemVal p =
      @fun q ↦ @ite (Set (ℝ × ℝ)) (q = p) (Classical.propDecidable (q = p))
        {r : ℝ × ℝ | |r.2| < |r.1| ∨ r.1 = 0} ∅ := rfl

@[simp, grind =] theorem vanBenthemVal_apply_self {P : Type v} (p : P) :
    vanBenthemVal p p = {r : ℝ × ℝ | |r.2| < |r.1| ∨ r.1 = 0} := by
  classical simp [vanBenthemVal_def]

@[simp] theorem vanBenthemVal_apply_ne {P : Type v} {p q : P} (h : q ≠ p) :
    vanBenthemVal p q = ∅ := by
  classical simp [vanBenthemVal_def, h]

/-- In van Benthem's counterexample on $\mathbb{R} \times \mathbb{R}$, $\Box_1 \Box_2 p$ holds
at `(0, 0)`. -/
theorem nhdSatisfies_realTopFrame_fullProd_box_one_box_two {P : Type v} (p : P) :
    (Formula.box 1 (Formula.box 2 (.var p))).NhdSatisfies
      (realTopFrame.fullProd realTopFrame).nhds (vanBenthemVal p) ((0 : ℝ), (0 : ℝ)) := by
  let τ : Fin 3 → (ℝ × ℝ) → Filter (ℝ × ℝ) :=
    nhdFullProdMap (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ)) (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ))
  change (Formula.box 1 (Formula.box 2 (.var p))).NhdSatisfies τ (vanBenthemVal p) (0, 0)
  rw [Formula.nhdSatisfies_box, mem_nhdFullProdMap_one_iff]
  refine Filter.mem_of_superset Filter.univ_mem fun x' _ ↦ ?_
  change (Formula.box 2 (.var p)).NhdSatisfies τ (vanBenthemVal p) (x', 0)
  rw [Formula.nhdSatisfies_box, mem_nhdFullProdMap_two_iff, Formula.nhdTruthSet_def]
  simp only [vanBenthemVal_apply_self, Set.mem_ofPred_eq]
  by_cases hx : x' = 0
  · subst hx
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ Or.inr rfl
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (abs_pos.mpr hx))
      fun y' hy' ↦ Or.inl ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hy'
    exact hy'

/-- In van Benthem's counterexample on $\mathbb{R} \times \mathbb{R}$, $\Box_2 \Box_1 p$ fails
at `(0, 0)`. -/
theorem not_nhdSatisfies_realTopFrame_fullProd_box_two_box_one {P : Type v} (p : P) :
    ¬ (Formula.box 2 (Formula.box 1 (.var p))).NhdSatisfies
      (realTopFrame.fullProd realTopFrame).nhds (vanBenthemVal p) ((0 : ℝ), (0 : ℝ)) := by
  intro hsat
  let τ : Fin 3 → (ℝ × ℝ) → Filter (ℝ × ℝ) :=
    nhdFullProdMap (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ)) (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ))
  change (Formula.box 2 (Formula.box 1 (.var p))).NhdSatisfies τ (vanBenthemVal p) (0, 0) at hsat
  rw [Formula.nhdSatisfies_box, mem_nhdFullProdMap_two_iff] at hsat
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsat
  let y' : ℝ := ε / 2
  have hy'_pos : 0 < y' := half_pos hε
  have hy'_mem : y' ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hy'_pos]
    exact half_lt_self hε
  have hy'_sat : (0, y') ∈ (Formula.box 1 (.var p)).nhdTruthSet τ (vanBenthemVal p) :=
    hball hy'_mem
  simp only [Formula.nhdTruthSet_def, vanBenthemVal_apply_self, Set.mem_ofPred_eq] at hy'_sat
  dsimp only [τ] at hy'_sat
  rw [mem_nhdFullProdMap_one_iff] at hy'_sat
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.mp hy'_sat
  let x' : ℝ := min (δ / 2) (y' / 2)
  have hx'_pos : 0 < x' := lt_min (half_pos hδ) (half_pos hy'_pos)
  have hx'_mem : x' ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hx'_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  rcases hballδ hx'_mem with hlt | heq0
  · rw [abs_of_pos hy'_pos, abs_of_pos hx'_pos] at hlt
    have hle : x' ≤ y' / 2 := min_le_right _ _
    have hlt2 : y' < y' / 2 := lt_of_lt_of_le hlt hle
    exact (not_lt_of_gt (half_lt_self hy'_pos)) hlt2
  · exact hx'_pos.ne' heq0

/-- $(\mathrm{com})$ is not valid on `realTopFrame.fullProd realTopFrame`. -/
theorem axiomCom_notMem_realTopFrame_fullProd_logic {P : Type v} (p : P) :
    Formula.axiomCom 1 2 (.var p) ∉ (realTopFrame.fullProd realTopFrame).logic := by
  intro hval
  have h0 := hval (vanBenthemVal p) ((0 : ℝ), (0 : ℝ))
  let τ : Fin 3 → (ℝ × ℝ) → Filter (ℝ × ℝ) :=
    nhdFullProdMap (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ)) (fun _ : Unit ↦ (nhds : ℝ → Filter ℝ))
  have h0' : (Formula.box 1 (Formula.box 2 (.var p))).NhdSatisfies
      (realTopFrame.fullProd realTopFrame).nhds (vanBenthemVal p) ((0 : ℝ), (0 : ℝ)) →
      (Formula.box 2 (Formula.box 1 (.var p))).NhdSatisfies
        (realTopFrame.fullProd realTopFrame).nhds (vanBenthemVal p) ((0 : ℝ), (0 : ℝ)) := by
    change (Formula.axiomCom 1 2 (.var p)).NhdSatisfies τ (vanBenthemVal p) (0, 0) at h0
    rw [Formula.axiomCom_def, Formula.nhdSatisfies_iff] at h0
    exact h0.mp
  exact not_nhdSatisfies_realTopFrame_fullProd_box_two_box_one p
    (h0' (nhdSatisfies_realTopFrame_fullProd_box_one_box_two p))

/-- $(\mathrm{com})$ fails in $\mathbf{S4} \times_n^+ \mathbf{S4}$ for any variable `p : P`
and any world universe `w`. -/
theorem axiomCom_notMem_nhdFullProdLogic_S4 {P : Type v} (p : P) :
    Formula.axiomCom 1 2 (.var p) ∉
      nhdFullProdLogic.{v, w} (logicUniS4 : Set (Formula Unit P)) logicUniS4 := fun hmem ↦
  axiomCom_notMem_realTopFrame_fullProd_logic p
    ((mem_nhdFullProdLogic_iff.mp (nhdFullProdLogic_antitone_universe.{v, 0, w} _ _ hmem))
      realTopFrame (mem_nhdFrameClass_iff.mpr logicUniS4_subset_realTopFrame_logic)
      realTopFrame (mem_nhdFrameClass_iff.mpr logicUniS4_subset_realTopFrame_logic))

/-- $(\mathrm{com})$ fails in $\mathbf{T} \times_n^+ \mathbf{T}$ for any variable `p : P`
and any world universe `w`. -/
theorem axiomCom_notMem_nhdFullProdLogic_T {P : Type v} (p : P) :
    Formula.axiomCom 1 2 (.var p) ∉
      nhdFullProdLogic.{v, w} (logicUniT : Set (Formula Unit P)) logicUniT := fun hmem ↦
  axiomCom_notMem_nhdFullProdLogic_S4.{v, w} p (mem_nhdFullProdLogic_iff.mpr fun X hX Y hY ↦
    (mem_nhdFullProdLogic_iff.mp hmem) X (nhdFrameClass_antitone logicUniT_subset_logicUniS4 hX)
      Y (nhdFrameClass_antitone logicUniT_subset_logicUniS4 hY))

/-- $(\mathrm{com})$ fails in the bimodal product $\mathbf{S4} \times_n \mathbf{S4}$ for any
variable `p : P` and any world universe `w`. -/
theorem axiomCom_notMem_nhdProdLogic_S4 {P : Type v} (p : P) :
    Formula.axiomCom 0 1 (.var p) ∉
      nhdProdLogic.{v, w} (logicUniS4 : Set (Formula Unit P)) logicUniS4 := by
  intro hmem
  have hval : (Formula.axiomCom 0 1 (.var p)).NhdValidOnFrame
      (nhdProdMap realTopFrame.nhds realTopFrame.nhds) :=
    (mem_nhdProdLogic_iff.mp (nhdProdLogic_antitone_universe.{v, 0, w} _ _ hmem))
      realTopFrame (mem_nhdFrameClass_iff.mpr logicUniS4_subset_realTopFrame_logic)
      realTopFrame (mem_nhdFrameClass_iff.mpr logicUniS4_subset_realTopFrame_logic)
  have hval' : ((Formula.axiomCom 0 1 (.var p)).mapModality Fin.succ).NhdValidOnFrame
      (nhdFullProdMap realTopFrame.nhds realTopFrame.nhds) := by
    rw [Formula.nhdValidOnFrame_mapModality_iff, nhdFullProdMap_comp_succ]; exact hval
  exact axiomCom_notMem_realTopFrame_fullProd_logic p hval'

/-- $(\mathrm{com})$ fails in the bimodal product $\mathbf{T} \times_n \mathbf{T}$ for any
variable `p : P` and any world universe `w`. -/
theorem axiomCom_notMem_nhdProdLogic_T {P : Type v} (p : P) :
    Formula.axiomCom 0 1 (.var p) ∉
      nhdProdLogic.{v, w} (logicUniT : Set (Formula Unit P)) logicUniT := fun hmem ↦
  axiomCom_notMem_nhdProdLogic_S4.{v, w} p (mem_nhdProdLogic_iff.mpr fun X hX Y hY ↦
    (mem_nhdProdLogic_iff.mp hmem) X (nhdFrameClass_antitone logicUniT_subset_logicUniS4 hX)
      Y (nhdFrameClass_antitone logicUniT_subset_logicUniS4 hY))

end TopologicalAndVanBenthem

section TwoCycleCounterexample

/-! ### Two-Cycle Serial Counterexample to $(\mathrm{sub})$ -/

/-- The 2-cycle Kripke frame on `Bool` with transition relation `q.2 = !q.1`, which is serial
and non-reflexive. -/
def twoCycleFrame : KripkeFrame.{0, 0} Unit where
  World := Bool
  nonempty := ⟨false⟩
  rel := fun _ ↦ {q : Bool × Bool | q.2 = !q.1}

lemma twoCycleFrame_def : twoCycleFrame =
    ({ World := Bool, nonempty := ⟨false⟩,
       rel := fun _ ↦ {q : Bool × Bool | q.2 = !q.1} } : KripkeFrame.{0, 0} Unit) := rfl
lemma twoCycleFrame_world : twoCycleFrame.World = Bool := rfl
lemma twoCycleFrame_rel : twoCycleFrame.rel = fun _ ↦ {q : Bool × Bool | q.2 = !q.1} := rfl

/-- `twoCycleFrame` validates $\mathbf{D}$. -/
theorem logicUniD_subset_twoCycleFrame_logic {P : Type v} :
    (logicUniD : Set (Formula Unit P)) ⊆ twoCycleFrame.logic := by
  rw [KripkeFrame.logic_def, logicUniD_subset_kripkeFrameLogic_iff]
  exact fun b ↦ ⟨!b, rfl⟩

/-- `twoCycleFrame` falsifies $(\mathrm{T})$ for every variable `p : P`. -/
theorem axiomT_notMem_twoCycleFrame_logic {P : Type v} (p : P) :
    Formula.axiomT () (.var p) ∉ twoCycleFrame.logic := by
  rw [KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_axiomT_iff p]
  intro h
  have hfalse : (false, false) ∈ twoCycleFrame.rel () := h false
  rw [twoCycleFrame_rel] at hfalse
  exact Bool.false_ne_true hfalse

/-- In the full product `twoCycleFrame.fullProd twoCycleFrame`, $\Box p$ holds at `(false, false)`
under valuation `fun _ ↦ {(true, true)}`. -/
theorem kripkeSatisfies_twoCycleFrame_fullProd_box_zero {P : Type v} (p : P) :
    (Formula.box 0 (.var p)).KripkeSatisfies (twoCycleFrame.fullProd twoCycleFrame).rel
      (fun _ ↦ {(true, true)}) (false, false) := by
  let R : Fin 3 → SetRel (Bool × Bool) (Bool × Bool) :=
    kripkeFullProdRel (fun _ ↦ {q : Bool × Bool | q.2 = !q.1})
      (fun _ ↦ {q : Bool × Bool | q.2 = !q.1})
  change (Formula.box 0 (.var p)).KripkeSatisfies R (fun _ ↦ {(true, true)}) (false, false)
  intro ⟨x', y'⟩ hv
  rw [mem_kripkeFullProdRel_zero_iff] at hv
  simp only [Set.mem_ofPred_eq, Bool.not_false] at hv
  rcases hv with ⟨rfl, rfl⟩
  exact Set.mem_singleton _

/-- In the full product `twoCycleFrame.fullProd twoCycleFrame`, $\Box_1 p$ fails at
`(false, false)` under valuation `fun _ ↦ {(true, true)}`. -/
theorem not_kripkeSatisfies_twoCycleFrame_fullProd_box_one {P : Type v} (p : P) :
    ¬ (Formula.box 1 (.var p)).KripkeSatisfies (twoCycleFrame.fullProd twoCycleFrame).rel
      (fun _ ↦ {(true, true)}) (false, false) := by
  intro h
  let R : Fin 3 → SetRel (Bool × Bool) (Bool × Bool) :=
    kripkeFullProdRel (fun _ ↦ {q : Bool × Bool | q.2 = !q.1})
      (fun _ ↦ {q : Bool × Bool | q.2 = !q.1})
  change (Formula.box 1 (.var p)).KripkeSatisfies R (fun _ ↦ {(true, true)}) (false, false) at h
  have hmem : ((false, false), (true, false)) ∈ R 1 := by
    rw [mem_kripkeFullProdRel_one_iff]; exact ⟨rfl, rfl⟩
  have htf : (true, false) ∈ ({(true, true)} : Set (Bool × Bool)) := h (true, false) hmem
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htf
  exact Bool.noConfusion htf.2

/-- In the full product `twoCycleFrame.fullProd twoCycleFrame`, $(\mathrm{sub})$ fails at
`(false, false)` under valuation `fun _ ↦ {(true, true)}`. -/
theorem not_kripkeSatisfies_twoCycleFrame_fullProd_axiomSub {P : Type v} (p : P) :
    ¬ (Formula.axiomSub 0 1 2 (.var p)).KripkeSatisfies
      (twoCycleFrame.fullProd twoCycleFrame).rel (fun _ ↦ {(true, true)}) (false, false) := by
  intro hsat
  have hsat' :=
    (Formula.kripkeSatisfies_imp.mp hsat) (kripkeSatisfies_twoCycleFrame_fullProd_box_zero p)
  exact not_kripkeSatisfies_twoCycleFrame_fullProd_box_one p
    (Formula.kripkeSatisfies_and.mp hsat').1

/-- $(\mathrm{sub})$ is not valid on `twoCycleFrame.fullProd twoCycleFrame`. -/
theorem axiomSub_notMem_twoCycleFrame_fullProd_logic {P : Type v} (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∉ (twoCycleFrame.fullProd twoCycleFrame).logic :=
  fun hval ↦ not_kripkeSatisfies_twoCycleFrame_fullProd_axiomSub p
    (hval (fun _ ↦ {(true, true)}) (false, false))

/-- $(\mathrm{sub})$ is not valid on the induced full neighborhood product of `twoCycleFrame`. -/
theorem axiomSub_notMem_twoCycleFrame_nhdFullProd_logic {P : Type v} (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∉
      (twoCycleFrame.toNeighborhood.fullProd twoCycleFrame.toNeighborhood).logic := by
  rw [KripkeFrame.toNeighborhood_fullProd, KripkeFrame.logic_toNeighborhood]
  exact axiomSub_notMem_twoCycleFrame_fullProd_logic p

/-- $(\mathrm{sub})$ does not belong to $\mathbf{D} \times_n^+ \mathbf{D}$ for any variable
`p : P` and any world universe `w`. -/
theorem axiomSub_notMem_nhdFullProdLogic_D_of_twoCycle {P : Type v} (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∉
      nhdFullProdLogic.{v, w} (logicUniD : Set (Formula Unit P)) logicUniD := by
  intro hmem
  have hmem0 : Formula.axiomSub 0 1 2 (.var p) ∈
      nhdFullProdLogic.{v, 0} (logicUniD : Set (Formula Unit P)) logicUniD :=
    nhdFullProdLogic_antitone_universe.{v, 0, w} _ _ hmem
  have hval := (mem_nhdFullProdLogic_iff.mp hmem0)
    twoCycleFrame.toNeighborhood
    (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr logicUniD_subset_twoCycleFrame_logic)
    twoCycleFrame.toNeighborhood
    (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr logicUniD_subset_twoCycleFrame_logic)
  exact axiomSub_notMem_twoCycleFrame_nhdFullProd_logic p hval

/-- $(\mathrm{sub})$ does not belong to $\mathsf{D}_3\mathsf{m}$. -/
theorem axiomSub_notMem_logicD3m {P : Type v} (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∉ (logicD3m : Set (Formula (Fin 3) P)) :=
  fun hmem ↦ axiomSub_notMem_nhdFullProdLogic_D_of_twoCycle.{v, 0} p
    (logicD3m_subset_nhdFullProdLogic hmem)

end TwoCycleCounterexample

end MultiModal
