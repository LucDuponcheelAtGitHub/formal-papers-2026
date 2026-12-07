module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.DatalogDefs
public import Papers.arxiv_2604_15698.Heterogeneous

/-!
# Tag-Seeded Datalog, Order-Invariant EDB/IDB Stores, and Concrete Benchmark

Formalization of Appendix B.2, Corollary 11.1 (Appendix C), and the tag-seeded Datalog benchmark
of Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure Fidelity*
(`arXiv:2604.15698v4`):

- **Tag-seeded Datalog and core-disjointness** (Appendix B.2):
  `exists_mem_hasTag_of_mem_datalogStep_iterate`, `exists_mem_hasTag_of_mem_datalogClosure`,
  Definition 10.2 (`TagSeededDatalog`), and Proposition 10.2
  (`TagSeededDatalog.notMem_datalogClosure_erase_of_hasTag`,
  `TagSeededDatalog.hasTag_of_mem_zeroDistortionSet`, `TagSeededDatalog.isCoreDisjoint`).
- **Order-invariant materialized EDB/IDB Datalog stores and joint non-vacuity** (Corollary 11.1,
  Appendix C):
  `edbStore`, `mem_datalogStep_iterate_iff_of_isEDB`, `mem_datalogClosure_iff_of_isEDB`,
  `edbStore_subset_essentialSet`, `datalogClosure_edbStore_eq`, `essentialSet_eq_edbStore`,
  `atomCore_eq_edbStore_of_subset_toFinset`, `atomCore_eq_edbStore_of_isCanonicalOrder`,
  `isOrderRobustCore_of_edb_idb`, and the concrete tag-seeded materialized EDB/IDB benchmark
  (`exDatalogInst`, `exIsEDB`, `exDatalogTau`, `exDatalogHasTag`, `exTagSeededDatalog`,
  `exDatalog_isCoreDisjoint`, `exDatalog_atomCore_eq`, `exDatalog_zeroRate`,
  `exDatalogDeductiveSource`, `exDatalogDeductiveSource_zeroRate`).

## Main declarations

- `Papers.arxiv_2604_15698.TagSeededDatalog`,
  `Papers.arxiv_2604_15698.TagSeededDatalog.notMem_datalogClosure_erase_of_hasTag`,
  `Papers.arxiv_2604_15698.TagSeededDatalog.hasTag_of_mem_zeroDistortionSet`,
  `Papers.arxiv_2604_15698.TagSeededDatalog.isCoreDisjoint`,
  `Papers.arxiv_2604_15698.edbStore`,
  `Papers.arxiv_2604_15698.essentialSet_eq_edbStore`,
  `Papers.arxiv_2604_15698.atomCore_eq_edbStore_of_isCanonicalOrder`,
  `Papers.arxiv_2604_15698.isOrderRobustCore_of_edb_idb`,
  `Papers.arxiv_2604_15698.exDatalogInst`,
  `Papers.arxiv_2604_15698.exTagSeededDatalog`,
  `Papers.arxiv_2604_15698.exDatalog_zeroRate`,
  `Papers.arxiv_2604_15698.exDatalogDeductiveSource`,
  `Papers.arxiv_2604_15698.exDatalogDeductiveSource_zeroRate`.

## Source correspondence

- Appendix B.2 (`main.tex:3256-3316`): Definition 10.2, Proposition 10.2.
- Appendix C (`main.tex:3426-3468`): Corollary 11.1.
-/

public section

open Finset

namespace Papers.arxiv_2604_15698

/-! ### Appendix B.2: Tag-Seeded Datalog & Core-Disjointness -/

section TagSeededDatalog

variable {S Dom : Type*} [DecidableEq S]

/-- If every rule in `inst.rules` never creates a tag `t` absent from its premises
(`ts2_no_create`), then any atom `w ∈ (datalogStep inst)^[k] Γ` carrying tag `t` must have an
ancestor `s ∈ Γ` already carrying tag `t`. -/
theorem exists_mem_hasTag_of_mem_datalogStep_iterate {inst : FiniteDatalogInstance S}
    {hasTag : S → Dom → Prop}
    (hno_create : ∀ r ∈ inst.rules, ∀ t : Dom, hasTag r.head t → ∃ b ∈ r.body, hasTag b t)
    {k : ℕ} {Γ : Finset S} {w : S} {t : Dom}
    (hw : w ∈ (datalogStep inst)^[k] Γ) (htag : hasTag w t) :
    ∃ s ∈ Γ, hasTag s t := by
  induction k generalizing w with
  | zero => exact ⟨w, hw, htag⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_datalogStep_iff] at hw
    rcases hw with hprev | ⟨r, hr, hbody, rfl⟩
    · exact ih hprev htag
    · obtain ⟨b, hb_body, hb_tag⟩ := hno_create r hr t htag
      exact ih (hbody hb_body) hb_tag

variable [Fintype S]

/-- If no rule in `inst.rules` creates a tag `t` absent from its premises, then any
`w ∈ datalogClosure inst Γ` carrying tag `t` must trace back to some premise `s ∈ Γ` carrying
tag `t`. -/
theorem exists_mem_hasTag_of_mem_datalogClosure {inst : FiniteDatalogInstance S}
    {hasTag : S → Dom → Prop}
    (hno_create : ∀ r ∈ inst.rules, ∀ t : Dom, hasTag r.head t → ∃ b ∈ r.body, hasTag b t)
    {Γ : Finset S} {w : S} {t : Dom}
    (hw : w ∈ datalogClosure inst Γ) (htag : hasTag w t) :
    ∃ s ∈ Γ, hasTag s t := by
  rw [datalogClosure_apply] at hw
  exact exists_mem_hasTag_of_mem_datalogStep_iterate hno_create hw htag

end TagSeededDatalog

namespace TagSeededDatalog

variable {S Dom : Type*} [Fintype S] [DecidableEq S]
variable {inst : FiniteDatalogInstance S} {order : List S}

/-- In a tag-seeded Datalog instance, no fact carrying tag `τ a` (for `a ∈ \Atom(S_O)`) is
derivable from `S_O \ {a}`. -/
theorem notMem_datalogClosure_erase_of_hasTag (ts : TagSeededDatalog S Dom inst order)
    {a w : S} (ha : a ∈ atomCore (datalogClosure inst) inst.sO order)
    (htag : ts.hasTag w (ts.τ a)) :
    w ∉ datalogClosure inst (inst.sO.erase a) := by
  intro hw
  obtain ⟨s, hs_erase, hs_tag⟩ :=
    exists_mem_hasTag_of_mem_datalogClosure (hasTag := ts.hasTag) ts.ts2_no_create hw htag
  exact (mem_erase.mp hs_erase).1
    (ts.ts1_unique_in_store a ha s (mem_erase.mp hs_erase).2 hs_tag)

/-- Key step of **Proposition 10.2** (Appendix B.2): in a tag-seeded Datalog
instance, every zero-distortion reconstruction `\hat s ∈ R_{\Cn}(a)` for a core fact
`a ∈ \Atom(S_O)` must carry the tag `τ a`. -/
theorem hasTag_of_mem_zeroDistortionSet (ts : TagSeededDatalog S Dom inst order)
    {S_hat : Finset S} {a s_hat : S}
    (ha : a ∈ atomCore (datalogClosure inst) inst.sO order)
    (hsh : s_hat ∈ zeroDistortionSet (datalogClosure inst) inst.sO S_hat a) :
    ts.hasTag s_hat (ts.τ a) := by
  have ha_SO : a ∈ inst.sO := atomCore_subset (datalogClosure inst) inst.sO order ha
  have hCn_eq : datalogClosure inst (insert s_hat (inst.sO.erase a)) =
      datalogClosure inst inst.sO :=
    (closureDistortion_eq_zero_iff_of_mem (datalogClosure inst) ha_SO s_hat).mp
      (mem_zeroDistortionSet_iff.mp hsh).2
  obtain ⟨w_a, hw_Cn, hw_tag, _⟩ := ts.ts3_witness a ha
  rw [← hCn_eq] at hw_Cn
  obtain ⟨s, hs_ins, hs_tag⟩ :=
    exists_mem_hasTag_of_mem_datalogClosure (hasTag := ts.hasTag) ts.ts2_no_create hw_Cn hw_tag
  rcases mem_insert.mp hs_ins with rfl | hs_erase
  · exact hs_tag
  · exact False.elim ((mem_erase.mp hs_erase).1
      (ts.ts1_unique_in_store a ha s (mem_erase.mp hs_erase).2 hs_tag))

/-- **Proposition 10.2 (Tag seeding implies core-disjointness, Appendix B.2)**: for every
tag-seeded finite active-domain Datalog instance
and any reconstruction alphabet `\hat S_O`, Assumption 3.1 (`IsCoreDisjoint`) holds. -/
theorem isCoreDisjoint (ts : TagSeededDatalog S Dom inst order) (S_hat : Finset S) :
    IsCoreDisjoint (datalogClosure inst) inst.sO S_hat order := by
  rw [isCoreDisjoint_iff]
  intro a₁ ha₁ a₂ ha₂ hne
  refine Finset.disjoint_left.mpr fun s_hat h₁ h₂ ↦ hne ?_
  have htag₁ := ts.hasTag_of_mem_zeroDistortionSet ha₁ h₁
  have htag₂ := ts.hasTag_of_mem_zeroDistortionSet ha₂ h₂
  exact ts.τ_injOn ha₁ ha₂ (ts.tag_unique s_hat _ _ htag₁ htag₂)

end TagSeededDatalog

/-! ### Corollary 11.1 (Appendix C): Order-Invariant Materialized EDB/IDB Stores -/

section MaterializedEdbIdbStores

variable {S : Type*}

/-- The stored extensional database (EDB) part `S_O \cap \mathrm{EDB}` of a Datalog store
`inst.sO` with respect to an EDB predicate indicator `isEDB : S → Bool`
(**Corollary 11.1**, Appendix C). -/
@[expose] def edbStore (inst : FiniteDatalogInstance S) (isEDB : S → Bool) : Finset S :=
  inst.sO.filter fun s ↦ isEDB s = true

theorem edbStore_def (inst : FiniteDatalogInstance S) (isEDB : S → Bool) :
    edbStore inst isEDB = inst.sO.filter fun s ↦ isEDB s = true := rfl

@[grind =]
theorem mem_edbStore_iff {inst : FiniteDatalogInstance S} {isEDB : S → Bool} {s : S} :
    s ∈ edbStore inst isEDB ↔ s ∈ inst.sO ∧ isEDB s = true := by
  rw [edbStore_def, mem_filter]

theorem edbStore_subset_S_O (inst : FiniteDatalogInstance S) (isEDB : S → Bool) :
    edbStore inst isEDB ⊆ inst.sO := by
  rw [edbStore_def (inst := inst)]; exact filter_subset _ _

variable [DecidableEq S]

/-- If all rule heads are IDB predicates (`isEDB r.head = false`), then no rule ever derives an
EDB fact: an EDB fact `e` belongs to `(datalogStep inst)^[k] Γ` if and only if `e ∈ Γ`. -/
theorem mem_datalogStep_iterate_iff_of_isEDB {inst : FiniteDatalogInstance S}
    {isEDB : S → Bool} (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (k : ℕ) (Γ : Finset S) {e : S} (he : isEDB e = true) :
    e ∈ (datalogStep inst)^[k] Γ ↔ e ∈ Γ := by
  refine ⟨?_, fun h ↦ subset_datalogStep_iterate inst k Γ h⟩
  induction k with
  | zero => exact id
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_datalogStep_iff]
    rintro (hprev | ⟨r, hr, _, rfl⟩)
    · exact ih hprev
    · rw [hIDB r hr] at he; cases he

variable [Fintype S]

/-- If all rule heads are IDB predicates, an EDB fact `e` belongs to `datalogClosure inst Γ` if and
only if `e ∈ Γ`. -/
theorem mem_datalogClosure_iff_of_isEDB {inst : FiniteDatalogInstance S}
    {isEDB : S → Bool} (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (Γ : Finset S) {e : S} (he : isEDB e = true) :
    e ∈ datalogClosure inst Γ ↔ e ∈ Γ := by
  rw [datalogClosure_apply]
  exact mem_datalogStep_iterate_iff_of_isEDB hIDB (Fintype.card S) Γ he

/-- When all rule heads are IDB predicates, every stored EDB fact is essential:
`edbStore inst isEDB ⊆ essentialSet (datalogClosure inst) inst.sO`. -/
theorem edbStore_subset_essentialSet {inst : FiniteDatalogInstance S}
    {isEDB : S → Bool} (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false) :
    edbStore inst isEDB ⊆ essentialSet (datalogClosure inst) inst.sO := by
  intro e he
  rcases mem_edbStore_iff.mp he with ⟨he_SO, he_edb⟩
  rw [mem_essentialSet_iff, mem_datalogClosure_iff_of_isEDB hIDB (inst.sO.erase e) he_edb]
  exact ⟨he_SO, notMem_erase e inst.sO⟩

/-- When all stored facts in `inst.sO` are materialized from the stored EDB facts
(`inst.sO ⊆ datalogClosure inst (edbStore inst isEDB)`), the EDB subset generates the full closure
`datalogClosure inst inst.sO`. -/
theorem datalogClosure_edbStore_eq {inst : FiniteDatalogInstance S} {isEDB : S → Bool}
    (hmat : inst.sO ⊆ datalogClosure inst (edbStore inst isEDB)) :
    datalogClosure inst (edbStore inst isEDB) = datalogClosure inst inst.sO :=
  Subset.antisymm ((datalogClosure inst).monotone (edbStore_subset_S_O inst isEDB))
    ((datalogClosure inst).idempotent (edbStore inst isEDB) ▸
      (datalogClosure inst).monotone hmat)

/-- In a materialized EDB/IDB store whose rule heads are all IDB predicates, the essential set
`\Ess(S_O)` equals `edbStore inst isEDB`. -/
theorem essentialSet_eq_edbStore {inst : FiniteDatalogInstance S} {isEDB : S → Bool}
    (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (hmat : inst.sO ⊆ datalogClosure inst (edbStore inst isEDB)) :
    essentialSet (datalogClosure inst) inst.sO = edbStore inst isEDB := by
  refine Subset.antisymm (fun s hs ↦ ?_) (edbStore_subset_essentialSet hIDB)
  rcases mem_essentialSet_iff.mp hs with ⟨hs_SO, hs_not_Cn⟩
  by_contra hs_not_edb
  have hsub : edbStore inst isEDB ⊆ inst.sO.erase s :=
    fun e he ↦ mem_erase.mpr ⟨fun h ↦ hs_not_edb (h ▸ he), (mem_edbStore_iff.mp he).1⟩
  exact hs_not_Cn ((datalogClosure inst).monotone hsub (hmat hs_SO))

/-- **Corollary 11.1 (Order invariance of `\Atom(S_O)` on materialized EDB/IDB stores,
Appendix C)**: if `inst.sO` consists of EDB facts together with
materialized IDB facts of a function-free Datalog program whose rule heads are all IDB predicates,
then `\Atom(S_O) = edbStore inst isEDB` for every scan order covering `inst.sO`. -/
theorem atomCore_eq_edbStore_of_subset_toFinset {inst : FiniteDatalogInstance S}
    {isEDB : S → Bool} {order : List S}
    (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (hmat : inst.sO ⊆ datalogClosure inst (edbStore inst isEDB))
    (hcov : inst.sO ⊆ order.toFinset) :
    atomCore (datalogClosure inst) inst.sO order = edbStore inst isEDB := by
  have hess := essentialSet_eq_edbStore hIDB hmat
  have hgen : datalogClosure inst (essentialSet (datalogClosure inst) inst.sO) =
      datalogClosure inst inst.sO := by
    rw [hess, datalogClosure_edbStore_eq hmat]
  rw [atomCore_eq_essentialSet_of_closure_eq hcov hgen, hess]

/-- **Corollary 11.1** (Appendix C): for every canonical order `order` of
`inst.sO`, `\Atom(S_O) = edbStore inst isEDB`. -/
theorem atomCore_eq_edbStore_of_isCanonicalOrder {inst : FiniteDatalogInstance S}
    {isEDB : S → Bool} {order : List S}
    (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (hmat : inst.sO ⊆ datalogClosure inst (edbStore inst isEDB))
    (hord : IsCanonicalOrder inst.sO order) :
    atomCore (datalogClosure inst) inst.sO order = edbStore inst isEDB :=
  atomCore_eq_edbStore_of_subset_toFinset hIDB hmat
    (subset_toFinset_of_isCanonicalOrder hord)

/-- **Corollary 11.1 (Order-robust core on materialized EDB/IDB stores, Appendix C)**: every
materialized EDB/IDB Datalog store whose rule heads
are all IDB predicates satisfies `IsOrderRobustCore (datalogClosure inst) inst.sO`. -/
theorem isOrderRobustCore_of_edb_idb {inst : FiniteDatalogInstance S} {isEDB : S → Bool}
    (hIDB : ∀ r ∈ inst.rules, isEDB r.head = false)
    (hmat : inst.sO ⊆ datalogClosure inst (edbStore inst isEDB)) :
    IsOrderRobustCore (datalogClosure inst) inst.sO := by
  refine isOrderRobustCore_of_closure_essentialSet_eq ?_
  rw [essentialSet_eq_edbStore hIDB hmat, datalogClosure_edbStore_eq hmat]

end MaterializedEdbIdbStores

/-! ### Concrete Joint Non-Vacuity Witness: Tag-Seeded Materialized EDB/IDB Datalog Store -/

section ConcreteTagSeededDatalogBenchmark

/-- Concrete 3-atom function-free Datalog instance on `Fin 3` (`0 = a₁, 1 = a₂, 2 = c`) with stored
EDB facts `0, 1`, materialized join IDB fact `2`, and ground rule `2 ← 0, 1`. -/
@[expose] def exDatalogInst : FiniteDatalogInstance (Fin 3) where
  rules := {⟨{0, 1}, 2⟩}
  sO := {0, 1, 2}

/-- EDB predicate indicator on `Fin 3` selecting the extensional facts `{0, 1}`. -/
@[expose] def exIsEDB (s : Fin 3) : Bool :=
  decide (s = 0 ∨ s = 1)

/-- Provenance tag map assigning tag `0 : Fin 2` to `0` and tag `1 : Fin 2` to `1`. -/
@[expose] def exDatalogTau (s : Fin 3) : Fin 2 :=
  if s = 0 then 0 else 1

/-- Distinguished tag predicate on `Fin 3`: EDB facts `0` and `1` carry tags `0` and `1`
respectively, while the multi-premise join IDB fact `2` carries no single tag. -/
@[expose] def exDatalogHasTag (s : Fin 3) (t : Fin 2) : Prop :=
  (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

instance instDecidableExDatalogHasTag (s : Fin 3) (t : Fin 2) :
    Decidable (exDatalogHasTag s t) :=
  inferInstanceAs (Decidable ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)))

@[simp, grind =]
theorem edbStore_exDatalogInst :
    edbStore exDatalogInst exIsEDB = ({0, 1} : Finset (Fin 3)) := by
  decide

theorem exDatalogInst_rules_head_idb :
    ∀ r ∈ exDatalogInst.rules, exIsEDB r.head = false := by
  decide

theorem exDatalogInst_materialized :
    exDatalogInst.sO ⊆ datalogClosure exDatalogInst (edbStore exDatalogInst exIsEDB) := by
  decide

/-- By **Corollary 11.1** (Appendix C), for every canonical order `order` of `exDatalogInst.sO`,
`\Atom(S_O) = {0, 1}`, and `IsOrderRobustCore` holds. -/
theorem exDatalog_atomCore_eq :
    (∀ order : List (Fin 3), IsCanonicalOrder exDatalogInst.sO order →
      atomCore (datalogClosure exDatalogInst) exDatalogInst.sO order = {0, 1}) ∧
      IsOrderRobustCore (datalogClosure exDatalogInst) exDatalogInst.sO :=
  ⟨fun _ hord ↦ (atomCore_eq_edbStore_of_isCanonicalOrder exDatalogInst_rules_head_idb
      exDatalogInst_materialized hord).trans edbStore_exDatalogInst,
   isOrderRobustCore_of_edb_idb exDatalogInst_rules_head_idb exDatalogInst_materialized⟩

/-- Concrete instantiation of `TagSeededDatalog` on `exDatalogInst`, witnessing the joint
satisfiability of Definition 10.1, Proposition 10.1, Definition 10.2, Proposition 10.2, and
Corollary 11.1. -/
def exTagSeededDatalog : TagSeededDatalog (Fin 3) (Fin 2) exDatalogInst [0, 1, 2] where
  τ := exDatalogTau
  tagRel := {p : Fin 3 × Fin 2 | exDatalogHasTag p.1 p.2}
  τ_injOn := by
    have hA : atomCore (datalogClosure exDatalogInst) exDatalogInst.sO [0, 1, 2] = {0, 1} := by
      decide
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ ∈ ({0, 1} : Finset (Fin 3)) := hA ▸ ha₁
    have h2 : a₂ ∈ ({0, 1} : Finset (Fin 3)) := hA ▸ ha₂
    revert a₁ a₂ h1 h2 heq; decide
  tag_unique := by simp only [Set.mem_ofPred_eq]; decide
  ts1_core := by simp only [Set.mem_ofPred_eq]; decide
  ts1_unique_in_store := by simp only [Set.mem_ofPred_eq]; decide
  ts2_propagate := by simp only [Set.mem_ofPred_eq]; decide
  ts2_no_create := by simp only [Set.mem_ofPred_eq]; decide
  ts3_witness := by simp only [Set.mem_ofPred_eq]; decide

/-- By **Proposition 10.2** (Appendix B.2), `exTagSeededDatalog` satisfies `IsCoreDisjoint` for
every reconstruction alphabet `S_hat`. -/
theorem exDatalog_isCoreDisjoint (S_hat : Finset (Fin 3)) :
    IsCoreDisjoint (datalogClosure exDatalogInst) exDatalogInst.sO S_hat [0, 1, 2] :=
  exTagSeededDatalog.isCoreDisjoint S_hat

/-- Joint evaluation of **Theorem 3.1**, **Corollary 7.2**, **Proposition 10.2**, and
**Corollary 11.1** on `exDatalogInst` under the uniform source on `S_O = {0, 1, 2}`: both the full
reconstruction alphabet `S_O = {0, 1, 2}` and the restricted EDB-only receiver alphabet
`V = {0, 1}` achieve the exact zero-distortion rate `2 / 3` bits per sample. -/
theorem exDatalog_zeroRate :
    let S_O := exDatalogInst.sO
    let V : Finset (Fin 3) := {0, 1}
    let hS_O : S_O.Nonempty := ⟨0, by decide⟩
    let P_O := uniformOnFinset S_O hS_O
    semanticRateDistortion (datalogClosure exDatalogInst) S_O S_O P_O 0 = 2 / 3 ∧
      restrictedRateDistortion (datalogClosure exDatalogInst) S_O V P_O 0 = 2 / 3 := by
  intro S_O V hS_O P_O
  have hsupp : P_O.support ⊆ (S_O : Set (Fin 3)) := by rw [support_uniformOnFinset]
  have hA : atomCore (datalogClosure exDatalogInst) S_O [0, 1, 2] = {0, 1} := by decide
  have hA_ne : (atomCore (datalogClosure exDatalogInst) S_O [0, 1, 2]).Nonempty := by
    rw [hA]; exact ⟨0, by decide⟩
  have hA_sub_SO : atomCore (datalogClosure exDatalogInst) S_O [0, 1, 2] ⊆ S_O :=
    atomCore_subset _ _ _
  have hA_sub_V : atomCore (datalogClosure exDatalogInst) S_O [0, 1, 2] ⊆ V := by
    rw [hA]
  have hR_full :
      semanticRateDistortion (datalogClosure exDatalogInst) S_O S_O P_O 0 = 2 / 3 := by
    have hunif := semanticRateDistortion_zero_uniform hA_ne hA_sub_SO (exDatalog_isCoreDisjoint S_O)
    dsimp only at hunif
    rw [hunif, hA]
    have hcardA : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hcardS : S_O.card = 3 := by decide
    rw [hcardA, hcardS, Nat.cast_ofNat, Real.logb, div_self (Real.log_pos (by norm_num)).ne']
    norm_num
  have hR_rest :
      restrictedRateDistortion (datalogClosure exDatalogInst) S_O V P_O 0 = 2 / 3 := by
    rw [restrictedRateDistortion_zero_eq_of_subset hsupp hA_ne hA_sub_V
        (exDatalog_isCoreDisjoint V),
      ← semanticRateDistortion_zero_eq hsupp hA_ne hA_sub_SO (exDatalog_isCoreDisjoint S_O),
      hR_full]
  exact ⟨hR_full, hR_rest⟩

/-- Concrete `DeductiveSource` instantiation of the tag-seeded materialized EDB/IDB Datalog
benchmark `exDatalogInst` under the uniform source on `{0, 1, 2}`. -/
noncomputable def exDatalogDeductiveSource : DeductiveSource (Fin 3) where
  Cn := datalogClosure exDatalogInst
  sO := exDatalogInst.sO
  order := [0, 1, 2]
  isCanonicalOrder := isCanonicalOrder_iff.mpr ⟨by decide, by decide⟩
  pO := uniformOnFinset exDatalogInst.sO ⟨0, by decide⟩
  support_subset := (support_uniformOnFinset exDatalogInst.sO ⟨0, by decide⟩).subset

/-- Zero-distortion rate of `exDatalogDeductiveSource` evaluated via the `DeductiveSource` API. -/
theorem exDatalogDeductiveSource_zeroRate :
    exDatalogDeductiveSource.semanticRateDistortion exDatalogInst.sO 0 = 2 / 3 := by
  rw [DeductiveSource.semanticRateDistortion_def]
  unfold exDatalogDeductiveSource
  exact exDatalog_zeroRate.1

end ConcreteTagSeededDatalogBenchmark

end Papers.arxiv_2604_15698

end
