module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.RandomSumsetsAnalytic

/-!
# Non-Borelness Within Vanishing Probability Sequences and the Full Non-Borel Theorem
(`thm_nonborel`, Part (c) and Combined Statement)

This module completes Section 12 (`sections/integers_B.tex`) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), proving Part (c) (`thm_nonborel_c`) and the full three-part non-Borel
theorem (`thm_nonborel`) unconditionally under standard Lean axioms using
`PaperLib.SetTheory.Descriptive.IllFoundedTree`:

* **Decorated tree poset `𝒩` (`DecoratedNode`, `nodeEll`, `InDecoratedPoset`, `LeDecorated`,
  `CompDecorated`)**: pairs `x = (s, η)` with `s : List ℕ` and `η : List Bool` of length
  `ℓ(s) = |s| + ∑_i s_i`, ordered coordinatewise by initial segments, where every node has finitely
  many predecessors and each sublevel `{x ∈ 𝒩 : ℓ(x) ≤ L}` is finite.
* **Continuous reduction into vanishing sequences (`frakCOpen`, `frakCUnit`, `vanishingTreeMap`,
  `vanishingSubtreeMap`)**: for `θ_L = 1 / (L + 2)`, the map `g : Tr → 𝔆` (`vanishingSubtreeMap`)
  is continuous into `𝔆 = {p ∈ (0, 1)^ℕ : p_n → 0}` (`frakCOpen`) and satisfies
  `g⁻¹(𝔄_{BC}) = IF` (`Descriptive.illFoundedSubtreeSet`).
* **Part (c) (`thm_nonborel_c`)**: unconditionally (via
  `Descriptive.not_measurableSet_borel_illFoundedSubtreeSet`), there is no Borel subset
  `W ⊆ [0, 1]^ℕ` (`ℕ → unitInterval`) with `W ∩ 𝔆 = 𝔄_{BC} ∩ 𝔆`, nor any Borel subset
  `W ⊆ (0, 1)^ℕ` (`ℕ → Set.Ioo (0 : ℝ) 1`) with `W ∩ 𝔆 = (𝔄_{BC} ∩ (0, 1)^ℕ) ∩ 𝔆`.
* **Combined theorem (`thm_nonborel`)**: packages all three parts `(a)`, `(b)`, and `(c)`
  unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_39637.frakCOpen`, `Papers.arxiv_2610_39637.frakCUnit`,
  `Papers.arxiv_2610_39637.frakCPos`: vanishing positive probability families in `(0, 1)^ℕ` and
  `[0, 1]^ℕ`.
* `Papers.arxiv_2610_39637.vanishingTreeMap`, `Papers.arxiv_2610_39637.vanishingSubtreeMap`:
  continuous tree reduction `g : Tr → 𝔆`.
* `Papers.arxiv_2610_39637.thm_nonborel_c`: unconditional proof of Part (c) of the non-Borel
  theorem.
* `Papers.arxiv_2610_39637.thm_nonborel`: combined unconditional statement of Parts (a), (b),
  and (c).

## Source correspondence

* `sections/integers_B.tex`:
  * `\label{IB:thm:nonborel}\ref{IB:nb3}` (lines 692–695, 925–959): `frakCOpen`, `frakCUnit`,
    `vanishingSubtreeMap`, `thm_nonborel_c`.
  * `\label{IB:thm:nonborel}` (lines 681–696): `thm_nonborel`.

## Formalization Notes

None.
-/

public section

open Descriptive Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. The Decorated Sequence Poset `𝒩` and Cross-Comparability Branch Extraction -/

section DecoratedPoset

private abbrev DecoratedNode := List ℕ × List Bool

private def nodeEll (s : List ℕ) : ℕ :=
  s.length + s.sum

private def InDecoratedPoset (x : DecoratedNode) : Prop :=
  x.2.length = nodeEll x.1

private def LeDecorated (x y : DecoratedNode) : Prop :=
  x.1 <+: y.1 ∧ x.2 <+: y.2

private def CompDecorated (x y : DecoratedNode) : Prop :=
  LeDecorated x y ∨ LeDecorated y x

private lemma LeDecorated.refl (x : DecoratedNode) : LeDecorated x x :=
  ⟨List.prefix_refl _, List.prefix_refl _⟩

private lemma LeDecorated.trans {x y z : DecoratedNode} (h1 : LeDecorated x y)
    (h2 : LeDecorated y z) : LeDecorated x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma nodeEll_mono {s s' : List ℕ} (h : s <+: s') : nodeEll s ≤ nodeEll s' := by
  obtain ⟨r, rfl⟩ := h
  simp only [nodeEll, List.length_append, List.sum_append]
  omega

private lemma length_le_nodeEll (s : List ℕ) : s.length ≤ nodeEll s :=
  Nat.le_add_right _ _

private lemma le_nodeEll_seqPrefix (z : ℕ → ℕ) (m : ℕ) : m ≤ nodeEll (seqPrefix z m) := by
  have h := length_le_nodeEll (seqPrefix z m)
  rwa [length_seqPrefix] at h

private lemma eq_of_leDecorated_of_nodeEll_le {x y : DecoratedNode} (hx : InDecoratedPoset x)
    (hy : InDecoratedPoset y) (h : LeDecorated x y) (he : nodeEll y.1 ≤ nodeEll x.1) :
    x = y := by
  have h2 : x.2 = y.2 := h.2.eq_of_length_le (by rw [hx, hy]; exact he)
  have h1 : x.1 = y.1 := by
    obtain ⟨r, hr⟩ := h.1
    have hsum : nodeEll y.1 = nodeEll x.1 + r.length + r.sum := by
      rw [← hr]
      simp only [nodeEll, List.length_append, List.sum_append]
      ring
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [← hr, hr0, List.append_nil]
  exact Prod.ext h1 h2

private lemma finite_decorated_preds (y : DecoratedNode) :
    {x : DecoratedNode | LeDecorated x y}.Finite := by
  refine ((List.finite_toSet y.1.inits).prod (List.finite_toSet y.2.inits)).subset ?_
  rintro x ⟨h1, h2⟩
  exact ⟨by simpa using h1, by simpa using h2⟩

private lemma finite_list_length_le (α : Type*) [Finite α] (L : ℕ) :
    {l : List α | l.length ≤ L}.Finite := by
  refine ((Set.finite_Iic L).biUnion fun k _ ↦
    Set.finite_range (List.ofFn : (Fin k → α) → List α)).subset ?_
  intro l hl
  exact Set.mem_biUnion hl ⟨fun i : Fin l.length ↦ l[i.1], List.ofFn_getElem (xs := l)⟩

private lemma finite_nodeEll_le (L : ℕ) : {s : List ℕ | nodeEll s ≤ L}.Finite := by
  refine ((finite_list_length_le (Fin (L + 1)) L).image (List.map Fin.val)).subset ?_
  intro s hs
  change s.length + s.sum ≤ L at hs
  have hlt : ∀ i : Fin s.length, s[i.1] < L + 1 := fun i ↦ by
    have := List.le_sum_of_mem (List.getElem_mem i.2)
    omega
  refine ⟨List.ofFn fun i : Fin s.length ↦ ⟨s[i.1], hlt i⟩, ?_, ?_⟩
  · change (List.ofFn _).length ≤ L
    rw [List.length_ofFn]
    omega
  · simpa only [List.map_ofFn, Function.comp_def] using List.ofFn_getElem (xs := s)

private lemma finite_inDecoratedPoset_nodeEll_le (L : ℕ) :
    {x : DecoratedNode | InDecoratedPoset x ∧ nodeEll x.1 ≤ L}.Finite := by
  refine ((finite_nodeEll_le L).prod (finite_list_length_le Bool L)).subset ?_
  rintro x ⟨hx, hL⟩
  exact ⟨hL, by change x.2.length ≤ L; rwa [hx]⟩

private lemma compDecorated_of_common_upper {x x' r : DecoratedNode} (hx : InDecoratedPoset x)
    (hx' : InDecoratedPoset x') (h : LeDecorated x r) (h' : LeDecorated x' r) :
    CompDecorated x x' := by
  rcases List.prefix_or_prefix_of_prefix h.1 h'.1 with a | a
  · have hl : x.2.length ≤ x'.2.length := by rw [hx, hx']; exact nodeEll_mono a
    exact Or.inl ⟨a, List.prefix_of_prefix_length_le h.2 h'.2 hl⟩
  · have hl : x'.2.length ≤ x.2.length := by rw [hx, hx']; exact nodeEll_mono a
    exact Or.inr ⟨a, List.prefix_of_prefix_length_le h'.2 h.2 hl⟩

private lemma chainDecorated_of_cross {Q₁ Q₂ : Set DecoratedNode}
    (hQ₁ : ∀ q ∈ Q₁, InDecoratedPoset q) (h2 : Q₂.Infinite)
    (hc : ∀ q ∈ Q₁, ∀ q' ∈ Q₂, CompDecorated q q') :
    ∀ q ∈ Q₁, ∀ q' ∈ Q₁, CompDecorated q q' := by
  intro q hq q' hq'
  by_contra hnc
  apply h2
  refine (finite_decorated_preds q).subset fun r hr ↦ ?_
  change LeDecorated r q
  rcases hc q hq r hr with h | h
  · rcases hc q' hq' r hr with h' | h'
    · exact absurd (compDecorated_of_common_upper (hQ₁ q hq) (hQ₁ q' hq') h h') hnc
    · exact absurd (Or.inl (h.trans h')) hnc
  · exact h

private lemma branch_of_crossDecorated {T : List ℕ → Bool} (hT : T ∈ treeBoolSet)
    {Q₁ Q₂ : Set DecoratedNode} (h1 : Q₁.Infinite) (h2 : Q₂.Infinite)
    (hQ₁ : ∀ q ∈ Q₁, InDecoratedPoset q) (hQT : ∀ q ∈ Q₁, T q.1 = true)
    (hc : ∀ q ∈ Q₁, ∀ q' ∈ Q₂, CompDecorated q q') :
    T ∈ illFoundedTreeSet := by
  have hch := chainDecorated_of_cross hQ₁ h2 hc
  have hinj : Set.InjOn Prod.fst Q₁ := by
    intro q hq q' hq' heq
    rcases hch q hq q' hq' with h | h
    · exact eq_of_leDecorated_of_nodeEll_le (hQ₁ q hq) (hQ₁ q' hq') h (by rw [heq])
    · exact (eq_of_leDecorated_of_nodeEll_le (hQ₁ q' hq') (hQ₁ q hq) h (by rw [heq])).symm
  refine branch_of_chain hT (h1.image hinj) (by rintro _ ⟨q, hq, rfl⟩; exact hQT q hq) ?_
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  rw [prefixComparable_iff]
  rcases hch q hq q' hq' with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

end DecoratedPoset

/-! ### 2. Continuous Reduction `g : Tr → 𝔆` and Proof of Part (c) (`thm_nonborel_c`) -/

section NonBorelPartC

/-- Family `𝔆 = {p ∈ (0, 1)^ℕ : p_n → 0}` of vanishing strictly-open probability sequences in
`ℕ → Set.Ioo (0 : ℝ) 1`. -/
def frakCOpen : Set (ℕ → Set.Ioo (0 : ℝ) 1) :=
  {p : ℕ → Set.Ioo (0 : ℝ) 1 | Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0)}

@[simp, grind =]
lemma mem_frakCOpen_iff {p : ℕ → Set.Ioo (0 : ℝ) 1} :
    p ∈ frakCOpen ↔ Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
  rfl

/-- Family `𝔆` embedded inside `[0, 1]^ℕ` (`ℕ → unitInterval`) as sequences with all coordinates
in `(0, 1)` tending to `0` (`openCubeIncl '' frakCOpen`). -/
def frakCUnit : Set (ℕ → unitInterval) :=
  {p : ℕ → unitInterval |
    (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧ Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0)}

@[simp, grind =]
lemma mem_frakCUnit_iff {p : ℕ → unitInterval} :
    p ∈ frakCUnit ↔
      (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧ Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
  rfl

/-- Positive-integer variant of `𝔆` inside `ℕ → unitInterval`: sequences with `(p n : ℝ) ∈ (0, 1)`
for all `n ∈ posNatSet` (`n ≥ 1`) and `(p n : ℝ) → 0`. -/
def frakCPos : Set (ℕ → unitInterval) :=
  {p : ℕ → unitInterval |
    (∀ n ∈ posNatSet, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧
      Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0)}

@[simp, grind =]
lemma mem_frakCPos_iff {p : ℕ → unitInterval} :
    p ∈ frakCPos ↔
      (∀ n ∈ posNatSet, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) ∧
        Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
  rfl

/-- `frakCUnit` equals the image `openCubeIncl '' frakCOpen`. -/
theorem frakCUnit_eq_image_frakCOpen : frakCUnit = openCubeIncl '' frakCOpen := by
  ext p
  constructor
  · rintro ⟨hIoo, ht⟩
    refine ⟨fun n ↦ ⟨(p n : ℝ), (hIoo n).1, (hIoo n).2⟩, ht, ?_⟩
    ext n
    simp
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun n ↦ by simpa only [coe_openCubeIncl_apply, Set.mem_Ioo] using (q n).2,
      by simpa only [coe_openCubeIncl_apply, mem_frakCOpen_iff] using hq⟩

private def betaDecorated (lam : ℕ → ℕ) (x : DecoratedNode) : ℕ :=
  lam (2 * Encodable.encode x)

private def gammaDecorated (lam : ℕ → ℕ) (x : DecoratedNode) : ℕ :=
  lam (2 * Encodable.encode x + 1)

private lemma betaDecorated_injective {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    Function.Injective (betaDecorated lam) := fun _ _ heq ↦
  Encodable.encode_injective (by have := h.injective heq; omega)

private lemma gammaDecorated_injective {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    Function.Injective (gammaDecorated lam) := fun _ _ heq ↦
  Encodable.encode_injective (by have := h.injective heq; omega)

private lemma decorated_rep_unique {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {x y x' y' : DecoratedNode}
    (heq : betaDecorated lam x + gammaDecorated lam y =
      betaDecorated lam x' + gammaDecorated lam y') :
    x = x' ∧ y = y' := by
  rcases lem_rigid_pair h heq with ⟨e1, e2⟩ | ⟨e1, -⟩
  · exact ⟨Encodable.encode_injective (by omega), Encodable.encode_injective (by omega)⟩
  · omega

private def ValidDecoratedPair (x y : DecoratedNode) : Prop :=
  InDecoratedPoset x ∧ InDecoratedPoset y ∧ CompDecorated x y

private noncomputable def thetaTwoReal (L : ℕ) : ℝ :=
  ((L : ℝ) + 2)⁻¹

private lemma thetaTwoReal_mem_Ioo (L : ℕ) : thetaTwoReal L ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by unfold thetaTwoReal; positivity,
    inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])⟩

private noncomputable def thetaTwoENN (L : ℕ) : ℝ≥0∞ :=
  ((L : ℝ≥0∞) + 2)⁻¹

private noncomputable def vanishingCoordVal (T : List ℕ → Bool) (n : ℕ)
    (q : DecoratedNode × DecoratedNode) : Set.Ioo (0 : ℝ) 1 :=
  if T q.1.1 = true ∧ T q.2.1 = true then
    ⟨thetaTwoReal (max (nodeEll q.1.1) (nodeEll q.2.1)), thetaTwoReal_mem_Ioo _⟩
  else ⟨(1 / 2 : ℝ) ^ (n + 2), half_pow_succ_mem_Ioo n⟩

/-- Continuous map `T ↦ p^T` from `List ℕ → Bool` into `ℕ → Set.Ioo (0 : ℝ) 1` used in Part (c)
of `thm_nonborel`. -/
noncomputable def vanishingTreeMap (lam : ℕ → ℕ) (T : List ℕ → Bool) :
    ℕ → Set.Ioo (0 : ℝ) 1 := fun n ↦ by
  classical
  exact if hn : ∃ q : DecoratedNode × DecoratedNode,
      ValidDecoratedPair q.1 q.2 ∧ n = betaDecorated lam q.1 + gammaDecorated lam q.2 then
    vanishingCoordVal T n hn.choose
  else ⟨(1 / 2 : ℝ) ^ (n + 2), half_pow_succ_mem_Ioo n⟩

/-- `vanishingTreeMap lam` is continuous on `List ℕ → Bool`. -/
theorem continuous_vanishingTreeMap (lam : ℕ → ℕ) : Continuous (vanishingTreeMap lam) := by
  classical
  refine continuous_pi fun n ↦ ?_
  unfold vanishingTreeMap
  split_ifs with hn
  · exact (continuous_of_discreteTopology (f := fun u : Bool × Bool ↦
      if u.1 = true ∧ u.2 = true then
        (⟨thetaTwoReal (max (nodeEll hn.choose.1.1) (nodeEll hn.choose.2.1)),
          thetaTwoReal_mem_Ioo _⟩ : Set.Ioo (0 : ℝ) 1)
      else ⟨(1 / 2 : ℝ) ^ (n + 2), half_pow_succ_mem_Ioo n⟩)).comp
      ((continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.1.1).prodMk
        (continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.2.1))
  · exact continuous_const

/-- For every `T : List ℕ → Bool`, `vanishingTreeMap lam T` belongs to `frakCOpen` (`p^T_n → 0`).
-/
theorem vanishingTreeMap_mem_frakCOpen (lam : ℕ → ℕ) (T : List ℕ → Bool) :
    vanishingTreeMap lam T ∈ frakCOpen := by
  classical
  rw [mem_frakCOpen_iff, tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans (vanishingTreeMap lam T n).2.1,
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).eventually (gt_mem_nhds hε) |>.exists_forall_of_atTop
  set L₀ : ℕ := ⌈ε⁻¹⌉₊
  set F : Set DecoratedNode := {x : DecoratedNode | InDecoratedPoset x ∧ nodeEll x.1 ≤ L₀}
  have hF : (F ×ˢ F).Finite :=
    (finite_inDecoratedPoset_nodeEll_le L₀).prod (finite_inDecoratedPoset_nodeEll_le L₀)
  have hfin : {n : ℕ | ε ≤ (vanishingTreeMap lam T n : ℝ)}.Finite := by
    refine ((Set.finite_Iio (N + 2)).union
      (hF.image fun q ↦ betaDecorated lam q.1 + gammaDecorated lam q.2)).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    by_cases hsmall : n < N + 2
    · exact Or.inl hsmall
    right
    have hnot : ¬ ε ≤ (1 / 2 : ℝ) ^ (n + 2) := not_le.mpr (hN _ (by omega))
    unfold vanishingTreeMap at hn
    split_ifs at hn with h1
    · unfold vanishingCoordVal at hn
      split_ifs at hn with h2
      · refine ⟨h1.choose, ⟨⟨h1.choose_spec.1.1, ?_⟩, ⟨h1.choose_spec.1.2.1, ?_⟩⟩,
          h1.choose_spec.2.symm⟩
        all_goals
          by_contra hL
          push Not at hL
          have hlt : ((L₀ : ℝ) + 2)⁻¹ < ε := by
            have h3 : ε⁻¹ ≤ (L₀ : ℝ) := Nat.le_ceil _
            rw [inv_lt_comm₀ (by positivity) hε]
            linarith
          have hmono :
              thetaTwoReal (max (nodeEll h1.choose.1.1) (nodeEll h1.choose.2.1)) ≤
                ((L₀ : ℝ) + 2)⁻¹ := by
            unfold thetaTwoReal
            refine inv_anti₀ (by positivity) ?_
            have hcast :
                (L₀ : ℝ) ≤ (max (nodeEll h1.choose.1.1) (nodeEll h1.choose.2.1) : ℕ) := by
              exact_mod_cast
                (show L₀ ≤ max (nodeEll h1.choose.1.1) (nodeEll h1.choose.2.1) by omega)
            linarith
          exact absurd hn (not_le.mpr (hmono.trans_lt hlt))
      · exact absurd hn hnot
    · exact absurd hn hnot
  filter_upwards [hfin.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
  exact not_le.mp hn

/-- Continuous subspace-to-subspace reduction `g : Tr → 𝔆` (`Descriptive.treeBoolSet → frakCOpen`)
for a rigid sequence `lam`. -/
noncomputable def vanishingSubtreeMap (lam : ℕ → ℕ) (T : treeBoolSet) : frakCOpen :=
  ⟨vanishingTreeMap lam T.1, vanishingTreeMap_mem_frakCOpen lam T.1⟩

/-- `vanishingSubtreeMap lam` is continuous from `Descriptive.treeBoolSet` to `frakCOpen`. -/
theorem continuous_vanishingSubtreeMap (lam : ℕ → ℕ) : Continuous (vanishingSubtreeMap lam) :=
  ((continuous_vanishingTreeMap lam).comp continuous_subtype_val).subtype_mk _

private def suppDecorated (lam : ℕ → ℕ) (T : List ℕ → Bool) : Set ℕ :=
  {n : ℕ | ∃ x y : DecoratedNode, ValidDecoratedPair x y ∧ T x.1 = true ∧ T y.1 = true ∧
    n = betaDecorated lam x + gammaDecorated lam y}

private lemma probNat_vanishingTreeMap_of_valid {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {T : List ℕ → Bool} {x y : DecoratedNode} (hv : ValidDecoratedPair x y)
    (hx : T x.1 = true) (hy : T y.1 = true) :
    probNat (openCubeIncl (vanishingTreeMap lam T)) (betaDecorated lam x + gammaDecorated lam y) =
      thetaTwoENN (max (nodeEll x.1) (nodeEll y.1)) := by
  classical
  have hpos : 1 ≤ betaDecorated lam x + gammaDecorated lam y := by
    have h1 := h.one_le (2 * Encodable.encode x)
    have h2 := h.one_le (2 * Encodable.encode y + 1)
    dsimp [betaDecorated, gammaDecorated]
    omega
  have hn : ∃ q : DecoratedNode × DecoratedNode,
      ValidDecoratedPair q.1 q.2 ∧
        betaDecorated lam x + gammaDecorated lam y =
          betaDecorated lam q.1 + gammaDecorated lam q.2 :=
    ⟨(x, y), hv, rfl⟩
  obtain ⟨e1, e2⟩ := decorated_rep_unique h hn.choose_spec.2
  rw [probNat_of_one_le _ hpos]
  set M : ℕ := max (nodeEll x.1) (nodeEll y.1)
  have hval : (openCubeIncl (vanishingTreeMap lam T)
      (betaDecorated lam x + gammaDecorated lam y) : ℝ) = ((M : ℝ) + 2)⁻¹ := by
    simp only [coe_openCubeIncl_apply, vanishingTreeMap, hn, ↓reduceDIte, vanishingCoordVal,
      ← e1, ← e2, hx, hy, and_self, ↓reduceIte, thetaTwoReal, M]
  have hnn : toNNReal (openCubeIncl (vanishingTreeMap lam T)
      (betaDecorated lam x + gammaDecorated lam y)) = ((M : NNReal) + 2)⁻¹ := by
    ext
    simp only [coe_toNNReal, hval, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_ofNat]
  rw [hnn, ENNReal.coe_inv (by positivity), thetaTwoENN]
  push_cast
  rfl

private lemma probNat_vanishingTreeMap_le_outside (lam : ℕ → ℕ) (T : List ℕ → Bool) {n : ℕ}
    (hn : n ∉ suppDecorated lam T) :
    probNat (openCubeIncl (vanishingTreeMap lam T)) n ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [probNat_of_one_le _ hpos]
    have hval : (openCubeIncl (vanishingTreeMap lam T) n : ℝ) = (1 / 2 : ℝ) ^ (n + 2) := by
      simp only [coe_openCubeIncl_apply, vanishingTreeMap]
      split_ifs with h1
      · simp only [vanishingCoordVal]
        split_ifs with h2
        · exact absurd ⟨h1.choose.1, h1.choose.2, h1.choose_spec.1, h2.1, h2.2,
            h1.choose_spec.2⟩ hn
        · rfl
      · rfl
    have hnn : toNNReal (openCubeIncl (vanishingTreeMap lam T) n) = 2⁻¹ ^ (n + 2) := by
      ext
      simp only [coe_toNNReal, hval]
      norm_num
    rw [hnn, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero]
    exact pow_le_pow_of_le_one (by simp) (ENNReal.inv_le_one.mpr (by norm_num)) (by omega)

private lemma vanishingTreeMap_converse {lam : ℕ → ℕ} (h : IsRigidSeq lam) {T : List ℕ → Bool}
    (hT : T ∈ treeBoolSet) (hp1 : vanishingTreeMap lam T ∈ frakABCOpen) :
    T ∈ illFoundedTreeSet := by
  rw [mem_frakABCOpen_iff] at hp1
  have hae := (prob_eq_one_iff_ae (nullMeasurableSet_eventBC _)).mp hp1
  have hfin := ae_finite_sdiff_of_geometric_bound _ (suppDecorated lam T)
    (fun _ hn ↦ probNat_vanishingTreeMap_le_outside lam T hn)
  obtain ⟨ω, h1, h2⟩ := (hae.and hfin).exists
  have hsub : randPosSet ω \ (randPosSet ω \ suppDecorated lam T) ⊆ suppDecorated lam T :=
    fun n hn ↦ by by_contra hnot; exact hn.2 ⟨hn.1, hnot⟩
  have hsupp : HasPosSumset (suppDecorated lam T) :=
    ((mem_eventBC_iff.mp h1).sdiff_finite h2).mono hsub
  rw [hasPosSumset_def] at hsupp
  rcases hsupp with ⟨B, C, _, _, hB, hC, hBC⟩
  have hmem : ∀ b ∈ B, ∀ c ∈ C, ∃ x y : DecoratedNode,
      (InDecoratedPoset x ∧ T x.1 = true) ∧ (InDecoratedPoset y ∧ T y.1 = true) ∧
        CompDecorated x y ∧
        b + c = lam (2 * Encodable.encode x) + lam (2 * Encodable.encode y + 1) := by
    intro b hb c hc
    obtain ⟨x, y, ⟨hx, hy, hxy⟩, hTx, hTy, heq⟩ := hBC ⟨b, hb, c, hc, rfl⟩
    exact ⟨x, y, ⟨hx, hTx⟩, ⟨hy, hTy⟩, hxy, heq⟩
  obtain ⟨t, jb, jc, hjb, hjc⟩ := cor_R_nat h hB hC fun b hb c hc ↦ by
    obtain ⟨x, y, -, -, -, heq⟩ := hmem b hb c hc
    exact ⟨2 * Encodable.encode x, 2 * Encodable.encode y + 1, heq⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hP, hc⟩ :=
    cross_of_rigid_shift h hjb hjc CompDecorated
      (fun x ↦ InDecoratedPoset x ∧ T x.1 = true) hmem hB hC
  exact branch_of_crossDecorated hT hQ₁ hQ₂ (fun q hq ↦ (hP q hq).1) (fun q hq ↦ (hP q hq).2) hc

private lemma eventually_two_pow_ge_poly_two (M a k : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, M * (a + j + 2) ^ k ≤ 2 ^ j := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < ((M : ℝ) * 2 ^ (a + 2) + 1)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  refine ⟨N, fun j hj ↦ ?_⟩
  have h1 := hN (a + j + 2) (by omega)
  rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
  set b : ℝ := 2 ^ (a + 2)
  set X : ℝ := ((a + j + 2 : ℕ) : ℝ) ^ k
  have hb : 0 < b := by positivity
  have hX : 0 ≤ X := by positivity
  have heq : (2 : ℝ) ^ (a + j + 2) = 2 ^ j * b := by rw [← pow_add]; ring_nf
  rw [heq] at h1
  have h2 : (M : ℝ) * X * b < 2 ^ j * b := by nlinarith
  have h3 : (M : ℝ) * X < 2 ^ j := lt_of_mul_lt_mul_right h2 hb.le
  have h4 : ((M * (a + j + 2) ^ k : ℕ) : ℝ) = (M : ℝ) * X := by
    simp only [X]
    push_cast
    ring
  exact_mod_cast (h4 ▸ h3).le

private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (g : β → ℝ≥0∞) : ∑' a : α, g (f a) ≤ ∑' b : β, g b := by
  have heq : ∑' a : α, g (f a) = ∑' b : Set.range f, g b := by
    simpa only [Equiv.ofInjective_apply] using
      (Equiv.ofInjective f hf).tsum_eq (fun b : Set.range f ↦ g b)
  rw [heq, _root_.tsum_subtype]
  exact Summable.tsum_le_tsum (fun b ↦ Set.indicator_le_self _ _ b)
    CompleteLattice.summable CompleteLattice.summable

private lemma tsum_decorated_candidates (z : ℕ → ℕ) (d : ℕ) (δ : DecoratedNode)
    (hδ1 : δ.1 = seqPrefix z d) (hδ2 : InDecoratedPoset δ) (k : ℕ)
    (F : DecoratedNode → ℕ) (hF : Function.Injective F) (g : ℕ → ℝ≥0∞)
    (hg : ∀ m : ℕ, d < m → ∀ y : DecoratedNode, InDecoratedPoset y →
      y.1 = seqPrefix z m → LeDecorated δ y → thetaTwoENN (nodeEll y.1) ^ k ≤ g (F y)) :
    ∑' n : ℕ, g n = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (r : ℝ)
  set a : ℕ := nodeEll (seqPrefix z d)
  obtain ⟨J, hJ⟩ := eventually_two_pow_ge_poly_two M a k
  set m : ℕ := d + 1 + a + J
  set ℓm : ℕ := nodeEll (seqPrefix z m)
  have hℓm : m ≤ ℓm := le_nodeEll_seqPrefix z m
  have ha : a ≤ ℓm := nodeEll_mono (seqPrefix_prefix_of_le z (by omega))
  set j : ℕ := ℓm - a
  have hδlen : δ.2.length = a := by rw [hδ2, hδ1]
  let y : (Fin j → Bool) → DecoratedNode := fun ζ ↦ (seqPrefix z m, δ.2 ++ List.ofFn ζ)
  have hyN : ∀ ζ : Fin j → Bool, InDecoratedPoset (y ζ) := fun ζ ↦ by
    change (δ.2 ++ List.ofFn ζ).length = nodeEll (seqPrefix z m)
    rw [List.length_append, hδlen, List.length_ofFn]
    omega
  have hyle : ∀ ζ : Fin j → Bool, LeDecorated δ (y ζ) := fun ζ ↦
    ⟨by rw [hδ1]; exact seqPrefix_prefix_of_le z (by omega), List.prefix_append _ _⟩
  have hinj : Function.Injective fun ζ : Fin j → Bool ↦ F (y ζ) := by
    intro ζ ζ' heq
    have h2 := congrArg Prod.snd (hF heq)
    exact List.ofFn_injective (List.append_cancel_left h2)
  have h1 : ∑' ζ : Fin j → Bool, g (F (y ζ)) ≤ ∑' n : ℕ, g n :=
    tsum_comp_le_tsum_of_inj hinj g
  have h2 : ∑' _ζ : Fin j → Bool, thetaTwoENN ℓm ^ k ≤ ∑' ζ : Fin j → Bool, g (F (y ζ)) :=
    Summable.tsum_le_tsum (fun ζ ↦ hg m (by omega) (y ζ) (hyN ζ) rfl (hyle ζ))
      CompleteLattice.summable CompleteLattice.summable
  have h3 : ∑' _ζ : Fin j → Bool, thetaTwoENN ℓm ^ k =
      ((2 ^ j : ℕ) : ℝ≥0∞) * thetaTwoENN ℓm ^ k := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have h4 : ((M : ℕ) : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) * thetaTwoENN ℓm ^ k := by
    rw [thetaTwoENN, ← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
    have hj := hJ j (by omega)
    have heq : a + j + 2 = ℓm + 2 := by omega
    rw [heq] at hj
    have hcast : ((M * (ℓm + 2) ^ k : ℕ) : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) := by exact_mod_cast hj
    simpa using hcast
  have hr : (r : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hM.le
  exact hr.trans (h4.trans (h3 ▸ h2 |>.trans h1))

private def branchDecoratedStrategy (lam : ℕ → ℕ) (z : ℕ → ℕ) : Set (Finset ℕ × Finset ℕ) :=
  {q : Finset ℕ × Finset ℕ |
    ∃ P Q : Finset DecoratedNode,
      (∀ x ∈ P ∪ Q, InDecoratedPoset x ∧ ∃ m : ℕ, x.1 = seqPrefix z m) ∧
      q.1 = P.image (betaDecorated lam) ∧
      q.2 = Q.image (gammaDecorated lam) ∧
      ∀ x ∈ P ∪ Q, ∀ y ∈ P ∪ Q, CompDecorated x y}

private lemma chainDecorated_ub (z : ℕ → ℕ) {R : Finset DecoratedNode}
    (hR : ∀ x ∈ R, InDecoratedPoset x ∧ ∃ m : ℕ, x.1 = seqPrefix z m)
    (hc : ∀ x ∈ R, ∀ y ∈ R, CompDecorated x y) :
    ∃ (δ : DecoratedNode) (d : ℕ),
      δ.1 = seqPrefix z d ∧ InDecoratedPoset δ ∧ ∀ x ∈ R, LeDecorated x δ := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · have h0 : seqPrefix z 0 = [] := List.eq_nil_of_length_eq_zero (length_seqPrefix z 0)
    exact ⟨([], []), 0, h0.symm, by simp [InDecoratedPoset, nodeEll], by simp⟩
  · obtain ⟨δ, hδ, hmax⟩ := R.exists_max_image (fun x ↦ nodeEll x.1) hne
    obtain ⟨hδN, d, hd⟩ := hR δ hδ
    refine ⟨δ, d, hd, hδN, fun x hx ↦ ?_⟩
    rcases hc x hx δ hδ with h1 | h1
    · exact h1
    · rw [eq_of_leDecorated_of_nodeEll_le hδN (hR x hx).1 h1 (hmax x hx)]
      exact LeDecorated.refl _

private lemma prod_probNat_vanishingTreeMap_eq {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {T : List ℕ → Bool} (z : ℕ → ℕ) (hz : ∀ n : ℕ, T (seqPrefix z n) = true)
    {P : Finset DecoratedNode}
    (hP : ∀ x ∈ P, InDecoratedPoset x ∧ ∃ m : ℕ, x.1 = seqPrefix z m)
    {y : DecoratedNode} (hy : InDecoratedPoset y) (m : ℕ) (hym : y.1 = seqPrefix z m)
    (hle : ∀ x ∈ P, LeDecorated x y) :
    (∏ x ∈ P, probNat (openCubeIncl (vanishingTreeMap lam T))
        (betaDecorated lam x + gammaDecorated lam y) =
      thetaTwoENN (nodeEll y.1) ^ P.card) ∧
    (∏ x ∈ P, probNat (openCubeIncl (vanishingTreeMap lam T))
        (betaDecorated lam y + gammaDecorated lam x) =
      thetaTwoENN (nodeEll y.1) ^ P.card) := by
  have hTx : ∀ x ∈ P, T x.1 = true := fun x hx ↦ by
    obtain ⟨-, m', hm'⟩ := hP x hx
    rw [hm']
    exact hz m'
  have hTy : T y.1 = true := by rw [hym]; exact hz m
  have hmax : ∀ x ∈ P, max (nodeEll x.1) (nodeEll y.1) = nodeEll y.1 := fun x hx ↦
    max_eq_right (nodeEll_mono (hle x hx).1)
  constructor
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [probNat_vanishingTreeMap_of_valid h ⟨(hP x hx).1, hy, Or.inl (hle x hx)⟩ (hTx x hx) hTy,
      hmax x hx]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [probNat_vanishingTreeMap_of_valid h ⟨hy, (hP x hx).1, Or.inr (hle x hx)⟩ hTy (hTx x hx),
      max_comm, hmax x hx]

private lemma isBCStrategy_branchDecoratedStrategy {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {T : List ℕ → Bool} (z : ℕ → ℕ) (hz : ∀ n : ℕ, T (seqPrefix z n) = true) :
    IsBCStrategy (openCubeIncl (vanishingTreeMap lam T)) (branchDecoratedStrategy lam z) := by
  classical
  rw [isBCStrategy_def]
  refine ⟨?_, ⟨∅, ∅, by simp, by simp, by simp, by simp⟩, ?_⟩
  · rintro ⟨U, V⟩ ⟨P, Q, -, rfl, rfl, -⟩
    constructor <;>
      · intro n hn
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
        exact h.one_le _
  · rintro U V ⟨P, Q, hPQ, rfl, rfl, hch⟩
    obtain ⟨δ, d, hδ1, hδ2, hδ⟩ := chainDecorated_ub z hPQ hch
    have hnot : ∀ m : ℕ, d < m → ∀ y : DecoratedNode,
        y.1 = seqPrefix z m → LeDecorated δ y → y ∉ P ∪ Q := by
      intro m hm y hym hδy hy
      have h1 := (hδ y hy).1
      have h2 := hδy.1
      rw [hym, hδ1] at h1 h2
      have hlen := congrArg List.length (h1.eq_of_length_le h2.length_le)
      rw [length_seqPrefix, length_seqPrefix] at hlen
      omega
    have hext : ∀ y : DecoratedNode, InDecoratedPoset y → (∃ m : ℕ, y.1 = seqPrefix z m) →
        LeDecorated δ y →
          (∀ x ∈ insert y (P ∪ Q), InDecoratedPoset x ∧ ∃ m : ℕ, x.1 = seqPrefix z m) ∧
          ∀ x ∈ insert y (P ∪ Q), ∀ x' ∈ insert y (P ∪ Q), CompDecorated x x' := by
      intro y hy hym hδy
      refine ⟨fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hy, hym⟩
        · exact hPQ x hx
      · rcases Finset.mem_insert.mp hx with hx1 | hx1 <;>
          rcases Finset.mem_insert.mp hx' with hx2 | hx2
        · rw [hx1, hx2]
          exact Or.inl (LeDecorated.refl _)
        · rw [hx1]
          exact Or.inr ((hδ x' hx2).trans hδy)
        · rw [hx2]
          exact Or.inl ((hδ x hx1).trans hδy)
        · exact hch x hx1 x' hx2
    refine ⟨?_, ?_⟩
    · rw [weightSum_def]
      refine tsum_decorated_candidates z d δ hδ1 hδ2 P.card
        (gammaDecorated lam) (gammaDecorated_injective h) _ ?_
      intro m hm y hy hym hδy
      rw [Set.indicator_of_mem]
      · rw [weightPos_def, Finset.prod_image fun a _ b _ e ↦ betaDecorated_injective h e]
        simp_rw [add_comm (gammaDecorated lam y)]
        exact ((prod_probNat_vanishingTreeMap_eq h z hz
          (fun x hx ↦ hPQ x (Finset.mem_union_left _ hx)) hy m hym
          fun x hx ↦ (hδ x (Finset.mem_union_left _ hx)).trans hδy).1).ge
      · rw [mem_candX_iff, mem_posNatSet_iff]
        refine ⟨h.one_le _, fun hm' ↦ ?_, P, insert y Q, ?_, rfl, by rw [Finset.image_insert], ?_⟩
        · obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hm'
          exact hnot m hm y hym hδy (Finset.mem_union_right _ (gammaDecorated_injective h e ▸ hx))
        · rw [Finset.union_insert]
          exact (hext y hy ⟨m, hym⟩ hδy).1
        · rw [Finset.union_insert]
          exact (hext y hy ⟨m, hym⟩ hδy).2
    · rw [weightSum_def]
      refine tsum_decorated_candidates z d δ hδ1 hδ2 Q.card
        (betaDecorated lam) (betaDecorated_injective h) _ ?_
      intro m hm y hy hym hδy
      rw [Set.indicator_of_mem]
      · rw [weightPos_def, Finset.prod_image fun a _ b _ e ↦ gammaDecorated_injective h e]
        exact ((prod_probNat_vanishingTreeMap_eq h z hz
          (fun x hx ↦ hPQ x (Finset.mem_union_right _ hx)) hy m hym
          fun x hx ↦ (hδ x (Finset.mem_union_right _ hx)).trans hδy).2).ge
      · rw [mem_candY_iff, mem_posNatSet_iff]
        refine ⟨h.one_le _, fun hm' ↦ ?_, insert y P, Q, ?_, by rw [Finset.image_insert], rfl, ?_⟩
        · obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hm'
          exact hnot m hm y hym hδy (Finset.mem_union_left _ (betaDecorated_injective h e ▸ hx))
        · rw [Finset.insert_union]
          exact (hext y hy ⟨m, hym⟩ hδy).1
        · rw [Finset.insert_union]
          exact (hext y hy ⟨m, hym⟩ hδy).2

/-- Reduction equivalence for `vanishingTreeMap`: for every `T ∈ Descriptive.treeBoolSet`,
`vanishingTreeMap lam T ∈ frakABCOpen ↔ T ∈ Descriptive.illFoundedTreeSet`. -/
theorem vanishingTreeMap_mem_frakABCOpen_iff {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {T : List ℕ → Bool} (hT : T ∈ treeBoolSet) :
    vanishingTreeMap lam T ∈ frakABCOpen ↔ T ∈ illFoundedTreeSet := by
  refine ⟨vanishingTreeMap_converse h hT, ?_⟩
  rintro ⟨-, z, hz⟩
  rw [mem_frakABCOpen_iff]
  exact (thm_strategy _).2.mpr ⟨branchDecoratedStrategy lam z,
    isBCStrategy_branchDecoratedStrategy h z hz⟩

/-- Preimage identity `g⁻¹(𝔄_{BC}) = IF` on `Descriptive.treeBoolSet` for
`g = vanishingSubtreeMap lam : Descriptive.treeBoolSet → frakCOpen`. -/
theorem preimage_vanishingSubtreeMap_frakABC {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    vanishingSubtreeMap lam ⁻¹' {p : frakCOpen | p.1 ∈ frakABCOpen} =
      illFoundedSubtreeSet := by
  ext T
  exact vanishingTreeMap_mem_frakABCOpen_iff h T.2

/-- **Non-Borelness within vanishing positive sequences (`thm_nonborel`, Part (c))**:
1. There exists a continuous map `g : Descriptive.treeBoolSet → frakCOpen` (`g : Tr → 𝔆`) with
   `g⁻¹({p ∈ 𝔆 : p ∈ 𝔄_{BC}}) = Descriptive.illFoundedSubtreeSet` (`IF`).
2. There is no Borel subset `W ⊆ [0, 1]^ℕ` (`ℕ → unitInterval`) satisfying
   `W ∩ frakCUnit = frakABC ∩ frakCUnit` (nor `W ∩ frakCPos = frakABC ∩ frakCPos`), and no
   Borel subset `W ⊆ (0, 1)^ℕ` (`ℕ → Set.Ioo (0 : ℝ) 1`) satisfying
   `W ∩ frakCOpen = frakABCOpen ∩ frakCOpen`. -/
theorem thm_nonborel_c :
    (∃ g : treeBoolSet → frakCOpen, Continuous g ∧
      g ⁻¹' {p : frakCOpen | openCubeIncl p.1 ∈ frakABC} = illFoundedSubtreeSet) ∧
    (¬ ∃ W : Set (ℕ → unitInterval), MeasurableSet[borel (ℕ → unitInterval)] W ∧
      W ∩ frakCUnit = frakABC ∩ frakCUnit) ∧
    (¬ ∃ W : Set (ℕ → unitInterval), MeasurableSet[borel (ℕ → unitInterval)] W ∧
      W ∩ frakCPos = frakABC ∩ frakCPos) ∧
    (¬ ∃ W : Set (ℕ → Set.Ioo (0 : ℝ) 1),
      MeasurableSet[borel (ℕ → Set.Ioo (0 : ℝ) 1)] W ∧
        W ∩ frakCOpen = frakABCOpen ∩ frakCOpen) := by
  let g : treeBoolSet → frakCOpen := vanishingSubtreeMap nineRigidSeq
  have hg : Continuous g := continuous_vanishingSubtreeMap nineRigidSeq
  have hpre : g ⁻¹' {p : frakCOpen | openCubeIncl p.1 ∈ frakABC} = illFoundedSubtreeSet := by
    simpa only [mem_frakABC_iff, ← mem_frakABCOpen_iff] using
      preimage_vanishingSubtreeMap_frakABC isRigidSeq_nineRigidSeq
  have hno_unit : ∀ C : Set (ℕ → unitInterval), (∀ T : treeBoolSet, openCubeIncl (g T).1 ∈ C) →
      ¬ ∃ W : Set (ℕ → unitInterval), MeasurableSet[borel (ℕ → unitInterval)] W ∧
        W ∩ C = frakABC ∩ C := by
    rintro C hC ⟨W, hW, hWC⟩
    have hf : Continuous fun T : treeBoolSet ↦ openCubeIncl (g T).1 :=
      continuous_openCubeIncl.comp (continuous_subtype_val.comp hg)
    have hpreW : (fun T : treeBoolSet ↦ openCubeIncl (g T).1) ⁻¹' W = illFoundedSubtreeSet := by
      rw [← hpre]
      ext T
      have hmemC := hC T
      have hx := Set.ext_iff.mp hWC (openCubeIncl (g T).1)
      exact ⟨fun hw ↦ (hx.mp ⟨hw, hmemC⟩).1, fun ha ↦ (hx.mpr ⟨ha, hmemC⟩).1⟩
    have hBorel : MeasurableSet[borel treeBoolSet] illFoundedSubtreeSet := by
      rw [← hpreW]
      exact hf.borel_measurable hW
    exact not_measurableSet_borel_illFoundedSubtreeSet hBorel
  refine ⟨⟨g, hg, hpre⟩, hno_unit frakCUnit ?_, hno_unit frakCPos ?_, ?_⟩
  · intro T
    rw [frakCUnit_eq_image_frakCOpen]
    exact ⟨(g T).1, (g T).2, rfl⟩
  · intro T
    exact ⟨fun n _ ↦ by simpa only [coe_openCubeIncl_apply, Set.mem_Ioo] using ((g T).1 n).2,
      by simpa only [coe_openCubeIncl_apply, mem_frakCOpen_iff] using (g T).2⟩
  · rintro ⟨W, hW, hWC⟩
    have hf : Continuous fun T : treeBoolSet ↦ (g T).1 := continuous_subtype_val.comp hg
    have hpreW : (fun T : treeBoolSet ↦ (g T).1) ⁻¹' W = illFoundedSubtreeSet := by
      rw [← preimage_vanishingSubtreeMap_frakABC isRigidSeq_nineRigidSeq]
      ext T
      have hmemC : (g T).1 ∈ frakCOpen := (g T).2
      have hx := Set.ext_iff.mp hWC (g T).1
      exact ⟨fun hw ↦ (hx.mp ⟨hw, hmemC⟩).1, fun ha ↦ (hx.mpr ⟨ha, hmemC⟩).1⟩
    exact not_measurableSet_borel_illFoundedSubtreeSet (hpreW ▸ hf.borel_measurable hW)

/-- **Full unconditional non-Borel theorem (`thm_nonborel`)**: combines Parts (a), (b), and (c)
under standard Lean axioms. -/
theorem thm_nonborel :
    (IsSigma11Complete frakDBC ∧
      IsSigma11Complete frakDOplus ∧
      IsSigma11Complete frakDPlus) ∧
    (IsSigma11Complete frakABC ∧
      IsSigma11Complete frakAOplus ∧
      IsSigma11Complete frakAPlus ∧
      IsSigma11Complete frakABCOpen ∧
      IsSigma11Complete frakAOplusOpen ∧
      IsSigma11Complete frakAPlusOpen) ∧
    ((∃ g : treeBoolSet → frakCOpen, Continuous g ∧
        g ⁻¹' {p : frakCOpen | openCubeIncl p.1 ∈ frakABC} = illFoundedSubtreeSet) ∧
      ¬ ∃ W : Set (ℕ → unitInterval), MeasurableSet[borel (ℕ → unitInterval)] W ∧
        W ∩ frakCUnit = frakABC ∩ frakCUnit) :=
  ⟨⟨thm_nonborel_a.1, thm_nonborel_a.2.1, thm_nonborel_a.2.2.1⟩,
    ⟨thm_nonborel_b.1, thm_nonborel_b.2.1, thm_nonborel_b.2.2.1,
      thm_nonborel_b.2.2.2.2.2.2.1, thm_nonborel_b.2.2.2.2.2.2.2.1,
      thm_nonborel_b.2.2.2.2.2.2.2.2.1⟩,
    ⟨thm_nonborel_c.1, thm_nonborel_c.2.1⟩⟩

end NonBorelPartC

end Papers.arxiv_2610_39637
