module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TransitiveReduction
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Topology.Order.PelegNachbin
public import Papers.arxiv_2606_26582.ContinuumExtensiveGames

import Mathlib.Analysis.Real.Cardinality

/-!
# Section 9 & Appendix: Continuous Representations and Borel Time Labelings

Formalization of Section 9 and the Debreu, Polish labeling, and
Kuratowski–Ryll-Nardzewski appendix results of Shravan Luckraz, "Time Structure in Infinite
Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsOrderDenseSub`, `isOrderDenseSub_def`, `isOrderDenseSub_iff`,
  `empty_of_isClosed_strictOrder_orderDense_compact`,
  `empty_of_isClosed_strictOrder_orderDense_excursionTree`: order-dense separability and vacuity of
  closed order-dense strict partial orders on compact spaces (delegated to
  `PaperLib.Topology.Order.PelegNachbin`).
- `peleg_debreu_continuous_strictMono`, `nachbin_debreu_continuous_strictMono`,
  `exists_continuous_strictMono_excursionTree`: Peleg–Debreu and Nachbin continuous strict
  representations (and unconditional application to `ExcursionTree g`).
- `not_isIntervalFinite_of_nontrivial_excursionTree`: failure of interval-finiteness on nontrivial
  excursion trees (Section 9 Remark).
- `borel_isSCCWeakTimeStructure_of_countable_scc`,
  `borel_isSCCWeakTimeStructure_of_countable_separating_downsets`: Borel SCC-weak time labelings.
- `krn_measurable_selector`, `krn_measurable_selector_excursionTree`,
  `exists_borel_infoSet_representatives`, `exists_borel_minimal_selector`:
  Kuratowski–Ryll-Nardzewski measurable selectors under Effros measurability (see
  `BorelKrnCounterexample.lean` for the failure under Borel graph alone).

## Source correspondence

- `newtreeinfinite.tex` (`arXiv:2606.26582v3`, compiled before
  `\end{document}`):
  - Section 9 (`\label{sec:continuum_time}`, lines 602–660).
  - Appendix (`\label{thm:debure_continuum}`, `Borel measurable labeling in Polish spaces`, and
    `Measurable selection lemmas used`, lines 1347–1478).
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

section OrderDensityAndDebreu

/-- A countable subset $D \subseteq V$ is order-dense for a strict relation $r$ if for every
$x, y$ with $r\ x\ y$ there exists $d \in D$ with $r\ x\ d$ and $r\ d\ y$. -/
abbrev IsOrderDenseSub {V : Type*} (r : V → V → Prop) (D : Set V) : Prop :=
  Order.IsOrderDenseSub r D

/-- Definitional expansion of `IsOrderDenseSub`. -/
theorem isOrderDenseSub_def {V : Type*} (r : V → V → Prop) (D : Set V) :
    IsOrderDenseSub r D = (D.Countable ∧ ∀ x y : V, r x y → ∃ d ∈ D, r x d ∧ r d y) :=
  Order.isOrderDenseSub_def r D

/-- Characterization of `IsOrderDenseSub`. -/
@[grind =]
theorem isOrderDenseSub_iff {V : Type*} {r : V → V → Prop} {D : Set V} :
    IsOrderDenseSub r D ↔ D.Countable ∧ ∀ x y : V, r x y → ∃ d ∈ D, r x d ∧ r d y :=
  Order.isOrderDenseSub_iff

/-- Vacuity of literal closedness for order-dense strict orders on compact spaces: if $V$ is
compact and a strict partial order $r$ is closed in $V \times V$ and order-dense, then $r$ is
empty. -/
theorem empty_of_isClosed_strictOrder_orderDense_compact {V : Type*} [TopologicalSpace V]
    [CompactSpace V] {r : V → V → Prop} [IsStrictOrder V r]
    (hcl : IsClosed {p : V × V | r p.1 p.2})
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y) :
    ∀ x y : V, ¬ r x y :=
  Order.empty_of_isClosed_strictOrder_orderDense_compact hcl hdense

/-- Specialization of `empty_of_isClosed_strictOrder_orderDense_compact` to `ExcursionTree g`. -/
theorem empty_of_isClosed_strictOrder_orderDense_excursionTree (g : ExcursionFn)
    (r : ExcursionTree g → ExcursionTree g → Prop) [IsStrictOrder (ExcursionTree g) r]
    (hcl : IsClosed {p : ExcursionTree g × ExcursionTree g | r p.1 p.2})
    {D : Set (ExcursionTree g)} (hD : IsOrderDenseSub r D) :
    ∀ x y : ExcursionTree g, ¬ r x y :=
  Order.empty_of_isClosed_strictOrder_isOrderDenseSub_compact hcl hD

/-- **Peleg–Debreu continuous strict representation**: on any topological space with open lower
contours `{x | r x y}`, spaciousness `closure {z | r z x} ⊆ {z | r z y}` for `r x y`, and a
countable order-dense subset `D`, there exists a continuous strictly `r`-monotone `f : V → ℝ`. -/
theorem peleg_debreu_continuous_strictMono {V : Type*} [TopologicalSpace V] {r : V → V → Prop}
    [IsStrictOrder V r] (hopen : ∀ y : V, IsOpen {x : V | r x y})
    (hspac : ∀ ⦃x y : V⦄, r x y → closure {z : V | r z x} ⊆ {z : V | r z y})
    {D : Set V} (hD : IsOrderDenseSub r D) :
    ∃ f : V → ℝ, Continuous f ∧ ∀ ⦃x y : V⦄, r x y → f x < f y :=
  Order.peleg_debreu_continuous_strictMono hopen hspac hD

/-- **Nachbin compact representation**: any second-countable compact partially ordered space with
an order-closed topology admits a continuous strictly monotone function `f : V → ℝ`. -/
theorem nachbin_debreu_continuous_strictMono (V : Type*) [PartialOrder V] [TopologicalSpace V]
    [CompactSpace V] [SecondCountableTopology V] [OrderClosedTopology V] :
    ∃ f : V → ℝ, Continuous f ∧ StrictMono f :=
  Order.nachbin_debreu_continuous_strictMono V

/-- Corollary: every excursion tree `ExcursionTree g` admits a continuous strictly monotone
real-valued representation. -/
theorem exists_continuous_strictMono_excursionTree (g : ExcursionFn) :
    ∃ f : ExcursionTree g → ℝ, Continuous f ∧ StrictMono f :=
  nachbin_debreu_continuous_strictMono (ExcursionTree g)

/-- Failure of interval-finiteness (Section 9 Remark): every nontrivial excursion tree
`ExcursionTree g` fails `IsIntervalFinite (ExcursionTree g)`. -/
theorem not_isIntervalFinite_of_nontrivial_excursionTree {g : ExcursionFn}
    (hnt : Nontrivial (ExcursionTree g)) :
    ¬ IsIntervalFinite (ExcursionTree g) := by
  intro hfin
  obtain ⟨a, b, hab⟩ := hnt
  have hx : ∃ x : ExcursionTree g, x ≠ excursionRoot g := by
    by_cases ha : a = excursionRoot g
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨x, hxroot⟩ := hx
  have hlt : excursionRoot g < x := by
    refine lt_of_le_of_ne ?_ hxroot.symm
    rw [excursionTree_le_iff]
    exact Metric.left_mem_metricSegment (excursionRoot g) x
  have hIcc_fin : (Icc (excursionRoot g) x).Finite :=
    (isIntervalFinite_iff (ExcursionTree g)).mp hfin (excursionRoot g) x hlt
  have hpos : 0 < dist (excursionRoot g) x := dist_pos.mpr hxroot.symm
  let e := Metric.IsRealTree.metricSegmentIsometryEquiv (excursionRoot g) x
  let ι : Icc (0 : ℝ) (dist (excursionRoot g) x) → Icc (excursionRoot g) x := fun s ↦
    ⟨(e s).1, by
      rw [mem_Icc, excursionTree_le_iff, excursionTree_le_iff]
      exact ⟨Metric.left_mem_metricSegment _ _, (e s).2⟩⟩
  have hinj : Function.Injective ι := fun s₁ s₂ h ↦
    e.injective (Subtype.ext (congrArg (fun p : Icc (excursionRoot g) x ↦ p.1) h))
  have : Finite (Icc (excursionRoot g) x) := hIcc_fin
  have : Finite (Icc (0 : ℝ) (dist (excursionRoot g) x)) := Finite.of_injective ι hinj
  exact Set.Icc_infinite hpos (Set.finite_coe_iff.mp inferInstance)

end OrderDensityAndDebreu

section BorelLabelingsAndKRN

/-- Borel measurable SCC-weak time labeling when the SCC quotient is countable (repairing
`thm:polish` when the SCC quotient is countable and standard Borel / measurable-singleton). -/
theorem borel_isSCCWeakTimeStructure_of_countable_scc {V : Type*} [MeasurableSpace V]
    (D : Digraph V) [MeasurableSpace D.SCC] [MeasurableSingletonClass D.SCC]
    [Countable D.SCC] (hm : Measurable D.toSCC) :
    ∃ f : V → ℝ, Measurable f ∧ IsSCCWeakTimeStructure D f := by
  obtain ⟨g, hg⟩ := Digraph.exists_rat_labeling_of_isAcyclic (Digraph.isAcyclic_condensation D)
  let q : D.SCC → ℝ := fun C ↦ ((g C : ℚ) : ℝ)
  refine ⟨q ∘ D.toSCC, (measurable_of_countable q).comp hm, ?_⟩
  rw [isSCCWeakTimeStructure_iff]
  refine ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩
  · by_cases heq : D.toSCC u = D.toSCC v
    · simp only [Function.comp_apply, q, heq, le_rfl]
    · exact (Rat.cast_lt.mpr (hg _ _ (Digraph.condensation_adj D _ _ |>.mpr
        ⟨heq, u, v, rfl, rfl, huv⟩))).le
  · exact Rat.cast_lt.mpr (hg _ _ (Digraph.condensation_adj D _ _ |>.mpr
      ⟨hne, u, v, rfl, rfl, huv⟩))

/-- Borel measurable SCC-weak time labeling on arbitrary measurable digraphs admitting a
countable family of measurable downsets separating every cross-SCC directed edge (repairing
`thm:polish` for uncountable Borel orders such as Polish trees). -/
theorem borel_isSCCWeakTimeStructure_of_countable_separating_downsets {V : Type*}
    [MeasurableSpace V] (D : Digraph V) (A : ℕ → Set V)
    (hAm : ∀ n, MeasurableSet (A n))
    (hdown : ∀ n u v, D.Adj u v → v ∈ A n → u ∈ A n)
    (hsep : ∀ u v, D.toSCC u ≠ D.toSCC v → D.Adj u v → ∃ n, u ∈ A n ∧ v ∉ A n) :
    ∃ f : V → ℝ, Measurable f ∧ IsSCCWeakTimeStructure D f := by
  let χ : ℕ → V → ℝ := fun n v ↦ Set.indicator (A n)ᶜ (fun _ ↦ (1 : ℝ)) v
  let term : ℕ → V → ℝ := fun n v ↦ (2⁻¹ : ℝ) ^ (n + 1) * χ n v
  let f : V → ℝ := fun v ↦ ∑' n : ℕ, term n v
  have hχ_meas : ∀ n, Measurable (χ n) := fun n ↦
    measurable_const.indicator (hAm n).compl
  have hterm_meas : ∀ n, Measurable (term n) := fun n ↦
    measurable_const.mul (hχ_meas n)
  have hχ_bnd : ∀ n v, 0 ≤ χ n v ∧ χ n v ≤ 1 := fun n v ↦ by
    by_cases hv : v ∈ (A n)ᶜ
    · simp [χ, Set.indicator_of_mem hv]
    · simp [χ, Set.indicator_of_notMem hv]
  have hsum_w : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) = fun n ↦ (2⁻¹ : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [pow_succ']; norm_num
    rw [heq]
    exact summable_geometric_two.mul_left _
  have hsum_v : ∀ v : V, Summable (fun n : ℕ ↦ term n v) := fun v ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hχ_bnd n v).1)
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hχ_bnd n v).2) hsum_w
  have hf_meas : Measurable f := by
    refine measurable_of_tendsto_metrizable
      (f := fun N v ↦ ∑ n ∈ Finset.range N, term n v)
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hterm_meas n) ?_
    rw [tendsto_pi_nhds]
    intro v
    exact (hsum_v v).hasSum.tendsto_sum_nat
  refine ⟨f, hf_meas, ?_⟩
  rw [isSCCWeakTimeStructure_iff]
  have hχ_mono : ∀ n {u v : V}, D.Adj u v → χ n u ≤ χ n v := fun n u v huv ↦ by
    by_cases hu : u ∈ A n
    · have : χ n u = 0 := Set.indicator_of_notMem (notMem_compl_iff.mpr hu) _
      rw [this]
      exact (hχ_bnd n v).1
    · have hv : v ∉ A n := fun hvA ↦ hu (hdown n u v huv hvA)
      dsimp [χ]
      rw [Set.indicator_of_mem (mem_compl hu), Set.indicator_of_mem (mem_compl hv)]
  refine ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩
  · exact (hsum_v u).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hχ_mono n huv) (by positivity))
      (hsum_v v)
  · obtain ⟨n₀, hu₀, hv₀⟩ := hsep u v hne huv
    refine (hsum_v v).tsum_lt_tsum_of_nonneg (i := n₀)
      (fun n ↦ mul_nonneg (by positivity) (hχ_bnd n u).1)
      (fun n ↦ mul_le_mul_of_nonneg_left (hχ_mono n huv) (by positivity)) ?_
    have h0 : χ n₀ u = 0 := Set.indicator_of_notMem (notMem_compl_iff.mpr hu₀) _
    have h1 : χ n₀ v = 1 := Set.indicator_of_mem (mem_compl hv₀) _
    dsimp [term]
    rw [h0, h1, mul_zero, mul_one]
    positivity

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem** (Appendix, repaired via
`MeasureTheory.IsEffrosMeasurable`): for any measurable space `X` and Polish Borel space `Y`, every
Effros-measurable correspondence `F : X → Set Y` with nonempty closed values admits a measurable
selector `s : X → Y`. (See `BorelKrnCounterexample.lean` for why Borel graph alone does not
suffice on general Polish spaces such as `Bool × (ℕ → ℕ)`.) -/
theorem krn_measurable_selector {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : X → Set Y) (h_ne : ∀ x, (F x).Nonempty) (h_closed : ∀ x, IsClosed (F x))
    (h_meas : MeasureTheory.IsEffrosMeasurable F) :
    ∃ s : X → Y, Measurable s ∧ ∀ x, s x ∈ F x := by
  obtain ⟨s, hs⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable h_ne h_closed h_meas
  exact ⟨s, (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).1,
    (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).2⟩

/-- Specialization of Kuratowski–Ryll-Nardzewski measurable selection to correspondences valued
in `ExcursionTree g`. -/
theorem krn_measurable_selector_excursionTree {X : Type*} [MeasurableSpace X] (g : ExcursionFn)
    (F : X → Set (ExcursionTree g))
    (h_ne : ∀ x, (F x).Nonempty) (h_closed : ∀ x, IsClosed (F x))
    (h_meas : MeasureTheory.IsEffrosMeasurable F) :
    ∃ s : X → ExcursionTree g, Measurable s ∧ ∀ x, s x ∈ F x :=
  krn_measurable_selector F h_ne h_closed h_meas

/-- Existence of Borel measurable information-set representatives (Appendix Remark): for any
`ContinuumExtensiveGame g P ι` on a measurable index space `ι` whose closed information-set
correspondence `G.infoSet` is Effros-measurable, there exists a Borel measurable representative
selector `s : ι → ExcursionTree g`. -/
theorem exists_borel_infoSet_representatives {g : ExcursionFn} {P ι : Type*}
    [MeasurableSpace P] [MeasurableSpace ι] (G : ContinuumExtensiveGame g P ι)
    (h_closed : ∀ i : ι, IsClosed (G.infoSet i))
    (h_meas : MeasureTheory.IsEffrosMeasurable G.infoSet) :
    ∃ s : ι → ExcursionTree g, Measurable s ∧ ∀ i : ι, s i ∈ G.infoSet i := by
  have h_ne : ∀ i : ι, (G.infoSet i).Nonempty := fun i ↦
    let ⟨h, hh⟩ := G.info_nonempty i
    ⟨h, ContinuumExtensiveGame.mem_infoSet_iff.mpr hh⟩
  obtain ⟨s, hs⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable h_ne h_closed h_meas
  exact ⟨s, (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).1,
    (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).2⟩

/-- Existence of Borel measurable minimal-element selectors (Appendix Remark): for any measurable
space `X`, Polish Borel space `V`, relation `r` with open upper sets `{m | r w m}`, and closed
correspondence `S : X → Set V`, the minimal-element sets `M x = {m ∈ S x | ∀ w ∈ S x, ¬ r w m}`
are closed; hence whenever `M` has nonempty values and is Effros-measurable, there exists a Borel
measurable minimal-element selector `s : X → V`. -/
theorem exists_borel_minimal_selector {X V : Type*} [MeasurableSpace X]
    [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]
    (r : V → V → Prop) (hr_open : ∀ w : V, IsOpen {m : V | r w m})
    (S : X → Set V) (hS_closed : ∀ x, IsClosed (S x))
    (hM_ne : ∀ x, {m ∈ S x | ∀ w ∈ S x, ¬ r w m}.Nonempty)
    (hM_meas : MeasureTheory.IsEffrosMeasurable (fun x ↦ {m ∈ S x | ∀ w ∈ S x, ¬ r w m})) :
    ∃ s : X → V, Measurable s ∧ ∀ x, s x ∈ S x ∧ ∀ w ∈ S x, ¬ r w (s x) := by
  let M : X → Set V := fun x ↦ {m ∈ S x | ∀ w ∈ S x, ¬ r w m}
  have hM_closed : ∀ x, IsClosed (M x) := fun x ↦ by
    have heq : M x = S x ∩ ⋂ w : S x, {m : V | r w.1 m}ᶜ := by
      ext m
      simp [M]
    rw [heq]
    exact (hS_closed x).inter (isClosed_iInter fun w ↦ (hr_open w.1).isClosed_compl)
  exact krn_measurable_selector M hM_ne hM_closed hM_meas

end BorelLabelingsAndKRN

section NonVacuityWitnesses

/-- Non-vacuity witness for `peleg_debreu_continuous_strictMono` on `(ℝ, <)` with countable
order-dense subset `ℚ`. -/
theorem peleg_debreu_real_witness :
    (∀ y : ℝ, IsOpen {x : ℝ | x < y}) ∧
      (∀ ⦃x y : ℝ⦄, x < y → closure {z : ℝ | z < x} ⊆ {z : ℝ | z < y}) ∧
      IsOrderDenseSub (· < · : ℝ → ℝ → Prop) (Set.range ((↑) : ℚ → ℝ)) ∧
      ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ⦃x y : ℝ⦄, x < y → f x < f y := by
  have hopen : ∀ y : ℝ, IsOpen {x : ℝ | x < y} := fun _ ↦ isOpen_Iio
  have hspac : ∀ ⦃x y : ℝ⦄, x < y → closure {z : ℝ | z < x} ⊆ {z : ℝ | z < y} := by
    intro x y hxy z hz
    have hzx : z ≤ x := isClosed_Iic.closure_subset_iff.mpr (fun _ h ↦ le_of_lt h) hz
    exact lt_of_le_of_lt hzx hxy
  exact ⟨hopen, hspac, Order.isOrderDenseSub_rat,
    peleg_debreu_continuous_strictMono hopen hspac Order.isOrderDenseSub_rat⟩

/-- Non-vacuity witness for `borel_isSCCWeakTimeStructure_of_countable_separating_downsets` on the
uncountable Polish space `(ℝ, <)` with rational closed-downset separators. -/
theorem borel_isSCCWeakTimeStructure_uncountable_witness :
    let D : Digraph ℝ := ⟨(· < ·)⟩
    let A : ℕ → Set ℝ := fun n ↦ Set.Iic (((Encodable.decode₂ ℚ n).getD 0 : ℚ) : ℝ)
    Uncountable ℝ ∧
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n u v, D.Adj u v → v ∈ A n → u ∈ A n) ∧
      (∀ u v, D.toSCC u ≠ D.toSCC v → D.Adj u v → ∃ n, u ∈ A n ∧ v ∉ A n) ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ IsSCCWeakTimeStructure D f := by
  intro D A
  have hunc : Uncountable ℝ := inferInstance
  have hAm : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Iic
  have hdown : ∀ n u v, D.Adj u v → v ∈ A n → u ∈ A n :=
    fun _ _ _ huv hv ↦ (le_of_lt huv).trans hv
  have hsep : ∀ u v, D.toSCC u ≠ D.toSCC v → D.Adj u v → ∃ n, u ∈ A n ∧ v ∉ A n := by
    intro u v _ huv
    obtain ⟨q, huq, hqv⟩ := exists_rat_btwn huv
    refine ⟨Encodable.encode q, ?_, ?_⟩
    · dsimp only [A]
      rw [Encodable.decode₂_encode]
      exact le_of_lt huq
    · dsimp only [A]
      rw [Encodable.decode₂_encode]
      exact not_le_of_gt hqv
  exact ⟨hunc, hAm, hdown, hsep,
    borel_isSCCWeakTimeStructure_of_countable_separating_downsets D A hAm hdown hsep⟩

/-- Non-vacuity witness for `exists_borel_minimal_selector` on the uncountable Polish space
`Set.Icc (0 : ℝ) 1` with `S x = Set.Icc x 1` and minimal-element correspondence `{x}`. -/
theorem exists_borel_minimal_selector_witness :
    let X := Set.Icc (0 : ℝ) 1
    let r : X → X → Prop := (· < ·)
    let S : X → Set X := fun x ↦ Set.Icc x 1
    Uncountable X ∧
      (∀ w : X, IsOpen {m : X | r w m}) ∧
      (∀ x : X, IsClosed (S x)) ∧
      (∀ x : X, {m ∈ S x | ∀ w ∈ S x, ¬ r w m}.Nonempty) ∧
      MeasureTheory.IsEffrosMeasurable (fun x : X ↦ {m ∈ S x | ∀ w ∈ S x, ¬ r w m}) ∧
      ∃ s : X → X, Measurable s ∧ ∀ x : X, s x ∈ S x ∧ ∀ w ∈ S x, ¬ r w (s x) := by
  intro X r S
  have hunc : Uncountable X :=
    Cardinal.aleph0_lt_mk_iff.mp
      ((Cardinal.mk_Icc_real (zero_lt_one' ℝ)).symm ▸ Cardinal.aleph0_lt_continuum)
  have : PolishSpace X := isClosed_Icc.polishSpace
  have hr_open : ∀ w : X, IsOpen {m : X | r w m} := fun _ ↦
    isOpen_Ioi.preimage continuous_subtype_val
  have hS_closed : ∀ x : X, IsClosed (S x) := fun _ ↦
    isClosed_Icc.preimage continuous_subtype_val
  have hM_eq : (fun x : X ↦ {m ∈ S x | ∀ w ∈ S x, ¬ r w m}) = fun x ↦ {x} := by
    ext x m
    simp only [S, r, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff, not_lt]
    constructor
    · rintro ⟨⟨hxm, _⟩, hmin⟩
      exact le_antisymm (hmin x ⟨le_rfl, x.2.2⟩) hxm
    · rintro rfl
      exact ⟨⟨le_rfl, m.2.2⟩, fun _ hw ↦ hw.1⟩
  have hM_ne : ∀ x : X, {m ∈ S x | ∀ w ∈ S x, ¬ r w m}.Nonempty := fun x ↦ by
    rw [congrFun hM_eq x]
    exact ⟨x, rfl⟩
  have hM_meas : MeasureTheory.IsEffrosMeasurable (fun x : X ↦ {m ∈ S x | ∀ w ∈ S x, ¬ r w m}) := by
    rw [hM_eq]
    exact MeasureTheory.isEffrosMeasurable_singleton measurable_id
  exact ⟨hunc, hr_open, hS_closed, hM_ne, hM_meas,
    exists_borel_minimal_selector r hr_open S hS_closed hM_ne hM_meas⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_26582
