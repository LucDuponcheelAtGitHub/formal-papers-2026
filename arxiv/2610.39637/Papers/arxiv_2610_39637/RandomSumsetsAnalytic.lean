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

public import PaperLib.SetTheory.Descriptive.IllFoundedTree
public import Papers.arxiv_2610_39637.RandomSumsetsMonotone

/-!
# $\boldsymbol{\Sigma}^1_1$-Completeness of Deterministic and Random Sumset Families
(`thm_nonborel`, Parts (a) and (b))

This module formalizes Parts (a) and (b) of the non-Borel characterization theorem
(`thm_nonborel_a`, `thm_nonborel_b`) from Section 12 (`sections/integers_B.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`),
proved unconditionally under standard Lean axioms
by reducing the canonical $\boldsymbol{\Sigma}^1_1$-complete set of ill-founded trees
(`Descriptive.illFoundedSubtreeSet`, `Descriptive.illFoundedTreeSet` in
`PaperLib.SetTheory.Descriptive.IllFoundedTree`):

* **Tree branch extraction from rigid sumset shifts (`branch_of_chain`, `branch_of_cross`,
  `cross_of_rigid_shift`)**: any Boolean-coded tree `T ∈ Descriptive.treeBoolSet` admitting two
  infinite cross-comparable families of nodes contains an infinite branch
  (`T ∈ Descriptive.illFoundedTreeSet`).
* **Part (a) (`thm_nonborel_a`)**: the deterministic sumset families `frakDBC` (`eventBC`),
  `frakDOplus` (`eventOplus`), and `frakDPlus` (`eventPlus`) in `ℕ → Bool` are
  `Descriptive.IsSigma11Complete`, and hence not Borel measurable.
* **Part (b) (`thm_nonborel_b`)**: the almost-sure sumset parameter families `frakABC`,
  `frakAOplus`, `frakAPlus` in `ℕ → unitInterval` (`[0, 1]^ℕ`) and `frakABCOpen`,
  `frakAOplusOpen`, `frakAPlusOpen` in `ℕ → Set.Ioo (0 : ℝ) 1` (`(0, 1)^ℕ`) are analytic
  (projections of Borel strategy relations via `thm_strategy` and `thm_strategy2`),
  `Descriptive.IsSigma11Complete`, and not Borel measurable.

## Main declarations

* `Papers.arxiv_2610_39637.frakDBC`, `Papers.arxiv_2610_39637.frakDOplus`,
  `Papers.arxiv_2610_39637.frakDPlus`, `Papers.arxiv_2610_39637.thm_nonborel_a`:
  unconditional $\boldsymbol{\Sigma}^1_1$-completeness and non-Borelness of `𝔇_{BC}`, `𝔇_⊕`,
  `𝔇_+` in `ℕ → Bool`.
* `Papers.arxiv_2610_39637.frakABC`, `Papers.arxiv_2610_39637.frakAOplus`,
  `Papers.arxiv_2610_39637.frakAPlus`, `Papers.arxiv_2610_39637.frakABCOpen`,
  `Papers.arxiv_2610_39637.frakAOplusOpen`, `Papers.arxiv_2610_39637.frakAPlusOpen`:
  almost-sure sumset parameter families in `[0, 1]^ℕ` and `(0, 1)^ℕ`.
* `Papers.arxiv_2610_39637.analyticSet_frakABC`,
  `Papers.arxiv_2610_39637.analyticSet_frakAOplus`,
  `Papers.arxiv_2610_39637.analyticSet_frakAPlus`: analyticity via Borel strategy projections.
* `Papers.arxiv_2610_39637.thm_nonborel_b`: unconditional $\boldsymbol{\Sigma}^1_1$-completeness
  and non-Borelness of `𝔄_*` in `[0, 1]^ℕ` and `(0, 1)^ℕ`.

## Source correspondence

* `sections/integers_B.tex`:
  * `\label{IB:thm:nonborel}\ref{IB:nb1}` (lines 684–687, 875–876, 883–908): `thm_nonborel_a`.
  * `\label{IB:thm:nonborel}\ref{IB:nb2}` (lines 688–691, 876–881, 910–923): `thm_nonborel_b`.

## Formalization Notes

None.
-/

public section

open Descriptive Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Infinite Branches from Cross-Comparable Families and Rigid Shifts -/

section TreeBranchHelpers

private lemma prefix_getD_eq {q q' : List ℕ} (h : q <+: q') {i : ℕ} (hi : i < q.length) :
    q.getD i 0 = q'.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Any tree `T ∈ Descriptive.treeBoolSet` containing an infinite pairwise prefix-comparable set of
nodes admits an infinite branch (`T ∈ Descriptive.illFoundedTreeSet`). -/
theorem branch_of_chain {T : List ℕ → Bool} (hT : T ∈ treeBoolSet) {Q : Set (List ℕ)}
    (hQ : Q.Infinite) (hQT : ∀ q ∈ Q, T q = true)
    (hc : ∀ q ∈ Q, ∀ q' ∈ Q, PrefixComparable q q') :
    T ∈ illFoundedTreeSet := by
  have hlen : ∀ n : ℕ, ∃ q : List ℕ, q ∈ Q ∧ n ≤ q.length := by
    intro n
    by_contra hn
    push Not at hn
    obtain ⟨q, hq, q', hq', hne, he⟩ := hQ.exists_ne_map_eq_of_mapsTo
      (f := List.length) (t := Set.Iio n) (fun q hq ↦ hn q hq) (Set.finite_Iio n)
    rcases prefixComparable_iff.mp (hc q hq q' hq') with h1 | h1
    · exact hne (h1.eq_of_length_le he.ge)
    · exact hne (h1.eq_of_length_le he.le).symm
  choose qn hqn hqlen using hlen
  have key : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ i : ℕ, i < q.length → i < q'.length →
      q.getD i 0 = q'.getD i 0 := by
    intro q hq q' hq' i hi hi'
    rcases prefixComparable_iff.mp (hc q hq q' hq') with h1 | h1
    · exact prefix_getD_eq h1 hi
    · exact (prefix_getD_eq h1 hi').symm
  refine ⟨hT, fun i ↦ (qn (i + 1)).getD i 0, fun n ↦ ?_⟩
  have heq : seqPrefix (fun i ↦ (qn (i + 1)).getD i 0) n = (qn n).take n := by
    apply List.ext_getElem
    · simp [length_seqPrefix, hqlen n]
    · intro i h1 h2
      rw [length_seqPrefix] at h1
      rw [getElem_seqPrefix _ _ _ (by rw [length_seqPrefix]; exact h1), List.getElem_take]
      rw [key _ (hqn (i + 1)) _ (hqn n) i (by have := hqlen (i + 1); omega)
        (by have := hqlen n; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := hqlen n; omega)]
      rfl
  rw [heq]
  exact hT (List.take_prefix n (qn n)) (hQT (qn n) (hqn n))

/-- Any tree `T ∈ Descriptive.treeBoolSet` containing two infinite node sets `Q₁, Q₂` with `Q₁ ⊆ T`
and every pair `(q₁, q₂) ∈ Q₁ × Q₂` prefix-comparable admits an infinite branch. -/
theorem branch_of_cross {T : List ℕ → Bool} (hT : T ∈ treeBoolSet) {Q₁ Q₂ : Set (List ℕ)}
    (h1 : Q₁.Infinite) (h2 : Q₂.Infinite) (hQ₁ : ∀ q ∈ Q₁, T q = true)
    (hc : ∀ q ∈ Q₁, ∀ q' ∈ Q₂, PrefixComparable q q') :
    T ∈ illFoundedTreeSet := by
  refine branch_of_chain hT h1 hQ₁ fun q hq q' hq' ↦ ?_
  by_contra hnc
  apply h2
  refine (List.finite_toSet q.inits).subset fun r hr ↦ ?_
  change r ∈ q.inits
  rw [List.mem_inits]
  rcases prefixComparable_iff.mp (hc q hq r hr) with h | h
  · rcases prefixComparable_iff.mp (hc q' hq' r hr) with h' | h'
    · exact absurd (prefixComparable_iff.mpr (List.prefix_or_prefix_of_prefix h h')) hnc
    · exact absurd (prefixComparable_iff.mpr (Or.inl (h.trans h'))) hnc
  · exact h

private lemma seqPrefix_comparable {α : Type*} (z : ℕ → α) (n m : ℕ) :
    PrefixComparable (seqPrefix z n) (seqPrefix z m) := by
  rw [prefixComparable_iff]
  rcases le_total n m with h | h
  · exact Or.inl (seqPrefix_prefix_of_le z h)
  · exact Or.inr (seqPrefix_prefix_of_le z h)

private lemma seqPrefix_injective {α : Type*} (z : ℕ → α) :
    Function.Injective (seqPrefix z) := fun n m heq ↦ by
  simpa only [length_seqPrefix] using congrArg List.length heq

/-- Generic node-pair extraction from a rigid sumset shift: if `b - t = λ_{jb b}` on infinite `B`,
`c + t = λ_{jc c}` on infinite `C`, and each `b + c` equals `λ_{2⌜x⌝} + λ_{2⌜y⌝ + 1}` for
`x, y : α` satisfying `P x`, `P y`, and `R x y`, then there exist infinite `Q₁, Q₂ ⊆ α` with
`P` holding on `Q₁` and `R q₁ q₂` for all `q₁ ∈ Q₁`, `q₂ ∈ Q₂`. -/
theorem cross_of_rigid_shift {α : Type*} [Encodable α] [Inhabited α] {lam : ℕ → ℕ}
    (h : IsRigidSeq lam) {B C : Set ℕ} {t : ℤ} {jb jc : ℕ → ℕ}
    (hjb : ∀ b ∈ B, (b : ℤ) - t = (lam (jb b) : ℤ))
    (hjc : ∀ c ∈ C, (c : ℤ) + t = (lam (jc c) : ℤ))
    (R : α → α → Prop) (P : α → Prop)
    (hmem : ∀ b ∈ B, ∀ c ∈ C, ∃ x y : α, P x ∧ P y ∧ R x y ∧
      b + c = lam (2 * Encodable.encode x) + lam (2 * Encodable.encode y + 1))
    (hB : B.Infinite) (hC : C.Infinite) :
    ∃ Q₁ Q₂ : Set α, Q₁.Infinite ∧ Q₂.Infinite ∧ (∀ q ∈ Q₁, P q) ∧
      ∀ q ∈ Q₁, ∀ q' ∈ Q₂, R q q' := by
  have hpair : ∀ b ∈ B, ∀ c ∈ C, ∃ x y : α, P x ∧ P y ∧ R x y ∧
      ((jb b = 2 * Encodable.encode x ∧ jc c = 2 * Encodable.encode y + 1) ∨
        (jb b = 2 * Encodable.encode y + 1 ∧ jc c = 2 * Encodable.encode x)) := by
    intro b hb c hc
    obtain ⟨x, y, h1, h2, h3, heq⟩ := hmem b hb c hc
    exact ⟨x, y, h1, h2, h3, rigid_pair_shift_nat h (hjb b hb) (hjc c hc) heq⟩
  have hinjB : ∀ b ∈ B, ∀ b' ∈ B, jb b = jb b' → b = b' := fun b hb b' hb' heq ↦ by
    have h1 := hjb b hb
    have h2 := hjb b' hb'
    rw [heq] at h1
    exact_mod_cast (by linarith : (b : ℤ) = (b' : ℤ))
  have hinjC : ∀ c ∈ C, ∀ c' ∈ C, jc c = jc c' → c = c' := fun c hc c' hc' heq ↦ by
    have h1 := hjc c hc
    have h2 := hjc c' hc'
    rw [heq] at h1
    exact_mod_cast (by linarith : (c : ℤ) = (c' : ℤ))
  obtain ⟨b1, hb1⟩ := hB.nonempty
  obtain ⟨c1, hc1⟩ := hC.nonempty
  rcases Nat.even_or_odd (jb b1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hCodd : ∀ c ∈ C, ∃ y : α, jc c = 2 * Encodable.encode y + 1 ∧ P y := by
      intro c hc
      obtain ⟨x, y, -, h2, -, ⟨-, e⟩ | ⟨e, -⟩⟩ := hpair b1 hb1 c hc
      · exact ⟨y, e, h2⟩
      · omega
    obtain ⟨r1, hr1, -⟩ := hCodd c1 hc1
    have hBev : ∀ b ∈ B, ∃ x : α, jb b = 2 * Encodable.encode x ∧ P x := by
      intro b hb
      obtain ⟨x, y, h1, -, -, ⟨e, -⟩ | ⟨-, e⟩⟩ := hpair b hb c1 hc1
      · exact ⟨x, e, h1⟩
      · omega
    choose! f hf hfP using hBev
    choose! g hg hgP using hCodd
    refine ⟨f '' B, g '' C,
      hB.image fun b hb b' hb' e ↦ hinjB b hb b' hb' (by rw [hf b hb, hf b' hb', e]),
      hC.image fun c hc c' hc' e ↦ hinjC c hc c' hc' (by rw [hg c hc, hg c' hc', e]),
      by rintro _ ⟨b, hb, rfl⟩; exact hfP b hb, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    obtain ⟨x, y, -, -, hxy, ⟨e1, e2⟩ | ⟨e1, -⟩⟩ := hpair b hb c hc
    · have h1 : f b = x := Encodable.encode_injective (by have := hf b hb; omega)
      have h2 : g c = y := Encodable.encode_injective (by have := hg c hc; omega)
      rwa [h1, h2]
    · have := hf b hb
      omega
  · have hCev : ∀ c ∈ C, ∃ x : α, jc c = 2 * Encodable.encode x ∧ P x := by
      intro c hc
      obtain ⟨x, y, h1, -, -, ⟨e, -⟩ | ⟨-, e⟩⟩ := hpair b1 hb1 c hc
      · omega
      · exact ⟨x, e, h1⟩
    obtain ⟨r1, hr1, -⟩ := hCev c1 hc1
    have hBodd : ∀ b ∈ B, ∃ y : α, jb b = 2 * Encodable.encode y + 1 ∧ P y := by
      intro b hb
      obtain ⟨x, y, -, h2, -, ⟨-, e⟩ | ⟨e, -⟩⟩ := hpair b hb c1 hc1
      · omega
      · exact ⟨y, e, h2⟩
    choose! f hf hfP using hBodd
    choose! g hg hgP using hCev
    refine ⟨g '' C, f '' B,
      hC.image fun c hc c' hc' e ↦ hinjC c hc c' hc' (by rw [hg c hc, hg c' hc', e]),
      hB.image fun b hb b' hb' e ↦ hinjB b hb b' hb' (by rw [hf b hb, hf b' hb', e]),
      by rintro _ ⟨c, hc, rfl⟩; exact hgP c hc, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨x, y, -, -, hxy, ⟨-, e2⟩ | ⟨e1, e2⟩⟩ := hpair b hb c hc
    · have := hg c hc
      omega
    · have h1 : f b = y := Encodable.encode_injective (by have := hf b hb; omega)
      have h2 : g c = x := Encodable.encode_injective (by have := hg c hc; omega)
      rwa [h1, h2]

end TreeBranchHelpers

/-! ### 2. Part (a): $\boldsymbol{\Sigma}^1_1$-Completeness of $\mathfrak{D}_\ast$ -/

section NonBorelPartA

/-- Deterministic family `𝔇_{BC} = {D ⊆ ℕ_{≥ 1} : ∃ infinite B, C, B + C ⊆ D}` in `ℕ → Bool`
(coinciding with `eventBC`). -/
abbrev frakDBC : Set (ℕ → Bool) := eventBC

/-- Deterministic family `𝔇_⊕ = {D ⊆ ℕ_{≥ 1} : ∃ infinite B, B ⊕ B ⊆ D}` in `ℕ → Bool`
(coinciding with `eventOplus`). -/
abbrev frakDOplus : Set (ℕ → Bool) := eventOplus

/-- Deterministic family `𝔇_+ = {D ⊆ ℕ_{≥ 1} : ∃ infinite B, B + B ⊆ D}` in `ℕ → Bool`
(coinciding with `eventPlus`). -/
abbrev frakDPlus : Set (ℕ → Bool) := eventPlus

private def labelBeta (lam : ℕ → ℕ) (s : List ℕ) : ℕ :=
  lam (2 * Encodable.encode s)

private def labelGamma (lam : ℕ → ℕ) (s : List ℕ) : ℕ :=
  lam (2 * Encodable.encode s + 1)

private lemma labelBeta_add_labelGamma_unique {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    {a b a' b' : List ℕ} (heq : labelBeta lam a + labelGamma lam b =
      labelBeta lam a' + labelGamma lam b') :
    a = a' ∧ b = b' := by
  rcases lem_rigid_pair h heq with ⟨e1, e2⟩ | ⟨e1, -⟩
  · exact ⟨Encodable.encode_injective (by omega), Encodable.encode_injective (by omega)⟩
  · omega

private noncomputable def treeMapBC (lam : ℕ → ℕ) (T : List ℕ → Bool) : ℕ → Bool := fun n ↦ by
  classical
  exact if hn : ∃ q : List ℕ × List ℕ,
      PrefixComparable q.1 q.2 ∧ n = labelBeta lam q.1 + labelGamma lam q.2 then
    T hn.choose.1 && T hn.choose.2
  else false

private lemma treeMapBC_eq_true {lam : ℕ → ℕ} (h : IsRigidSeq lam) (T : List ℕ → Bool) (n : ℕ) :
    treeMapBC lam T n = true ↔
      ∃ s s' : List ℕ, T s = true ∧ T s' = true ∧ PrefixComparable s s' ∧
        n = labelBeta lam s + labelGamma lam s' := by
  classical
  unfold treeMapBC
  split_ifs with hn
  · rw [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hn.choose.1, hn.choose.2, h1, h2, hn.choose_spec.1, hn.choose_spec.2⟩
    · rintro ⟨s, s', h1, h2, -, rfl⟩
      obtain ⟨e1, e2⟩ := labelBeta_add_labelGamma_unique h hn.choose_spec.2
      rw [← e1, ← e2]
      exact ⟨h1, h2⟩
  · simp only [false_iff]
    rintro ⟨s, s', -, -, hc, heq⟩
    exact hn ⟨(s, s'), hc, heq⟩

private lemma continuous_treeMapBC (lam : ℕ → ℕ) : Continuous (treeMapBC lam) := by
  classical
  refine continuous_pi fun n ↦ ?_
  unfold treeMapBC
  split_ifs with hn
  · exact (continuous_of_discreteTopology (f := fun x : Bool × Bool ↦ x.1 && x.2)).comp
      ((continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.1).prodMk
        (continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.2))
  · exact continuous_const

private lemma treeMapBC_reduction {lam : ℕ → ℕ} (h : IsRigidSeq lam) {T : List ℕ → Bool}
    (hT : T ∈ treeBoolSet) :
    treeMapBC lam T ∈ frakDBC ↔ T ∈ illFoundedTreeSet := by
  rw [frakDBC, mem_eventBC_iff, hasPosSumset_def]
  constructor
  · rintro ⟨B, C, _, _, hB, hC, hBC⟩
    have hmem : ∀ b ∈ B, ∀ c ∈ C, ∃ s s' : List ℕ,
        (T s = true) ∧ (T s' = true) ∧ PrefixComparable s s' ∧
          b + c = lam (2 * Encodable.encode s) + lam (2 * Encodable.encode s' + 1) := by
      intro b hb c hc
      exact (treeMapBC_eq_true h T (b + c)).mp
        (mem_randPosSet_iff.mp (hBC ⟨b, hb, c, hc, rfl⟩)).2
    obtain ⟨t, jb, jc, hjb, hjc⟩ := cor_R_nat h hB hC fun b hb c hc ↦ by
      obtain ⟨s, s', -, -, -, heq⟩ := hmem b hb c hc
      exact ⟨2 * Encodable.encode s, 2 * Encodable.encode s' + 1, heq⟩
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQT, hc⟩ :=
      cross_of_rigid_shift h hjb hjc PrefixComparable (fun s ↦ T s = true) hmem hB hC
    exact branch_of_cross hT hQ₁ hQ₂ hQT hc
  · rintro ⟨-, z, hz⟩
    have hβ_inj : Function.Injective (labelBeta lam ∘ seqPrefix z) :=
      Function.Injective.comp
        (fun a b heq ↦ Encodable.encode_injective (by have := h.injective heq; omega))
        (seqPrefix_injective z)
    have hγ_inj : Function.Injective (labelGamma lam ∘ seqPrefix z) :=
      Function.Injective.comp
        (fun a b heq ↦ Encodable.encode_injective (by have := h.injective heq; omega))
        (seqPrefix_injective z)
    refine ⟨Set.range (labelBeta lam ∘ seqPrefix z), Set.range (labelGamma lam ∘ seqPrefix z),
      by rintro _ ⟨n, rfl⟩; exact h.one_le _,
      by rintro _ ⟨n, rfl⟩; exact h.one_le _,
      Set.infinite_range_of_injective hβ_inj,
      Set.infinite_range_of_injective hγ_inj, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    have h1 := h.one_le (2 * Encodable.encode (seqPrefix z n))
    have h2 := h.one_le (2 * Encodable.encode (seqPrefix z m) + 1)
    exact mem_randPosSet_iff.mpr ⟨by dsimp [labelBeta, labelGamma]; omega,
      (treeMapBC_eq_true h T _).mpr ⟨_, _, hz n, hz m, seqPrefix_comparable z n m, rfl⟩⟩

private def labelDelta (lam : ℕ → ℕ) (s : List ℕ) : ℕ :=
  lam (Encodable.encode s)

private lemma labelDelta_add_unique {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b a' b' : List ℕ}
    (heq : labelDelta lam a + labelDelta lam b = labelDelta lam a' + labelDelta lam b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rcases lem_rigid_pair h heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨Encodable.encode_injective e1, Encodable.encode_injective e2⟩
  · exact Or.inr ⟨Encodable.encode_injective e1, Encodable.encode_injective e2⟩

private noncomputable def treeMapSingle (lam : ℕ → ℕ) (plus : Bool) (T : List ℕ → Bool) :
    ℕ → Bool := fun n ↦ by
  classical
  exact if hn : ∃ q : List ℕ × List ℕ,
      PrefixComparable q.1 q.2 ∧ (plus = true ∨ q.1 ≠ q.2) ∧
        n = labelDelta lam q.1 + labelDelta lam q.2 then
    T hn.choose.1 && T hn.choose.2
  else false

private lemma treeMapSingle_eq_true {lam : ℕ → ℕ} (h : IsRigidSeq lam) (plus : Bool)
    (T : List ℕ → Bool) (n : ℕ) :
    treeMapSingle lam plus T n = true ↔
      ∃ s s' : List ℕ, T s = true ∧ T s' = true ∧ PrefixComparable s s' ∧
        (plus = true ∨ s ≠ s') ∧ n = labelDelta lam s + labelDelta lam s' := by
  classical
  unfold treeMapSingle
  split_ifs with hn
  · rw [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hn.choose.1, hn.choose.2, h1, h2, hn.choose_spec.1,
        hn.choose_spec.2.1, hn.choose_spec.2.2⟩
    · rintro ⟨s, s', h1, h2, -, -, rfl⟩
      rcases labelDelta_add_unique h hn.choose_spec.2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]
        exact ⟨h1, h2⟩
      · rw [← e1, ← e2]
        exact ⟨h2, h1⟩
  · simp only [false_iff]
    rintro ⟨s, s', -, -, hc, hpl, heq⟩
    exact hn ⟨(s, s'), hc, hpl, heq⟩

private lemma continuous_treeMapSingle (lam : ℕ → ℕ) (plus : Bool) :
    Continuous (treeMapSingle lam plus) := by
  classical
  refine continuous_pi fun n ↦ ?_
  unfold treeMapSingle
  split_ifs with hn
  · exact (continuous_of_discreteTopology (f := fun x : Bool × Bool ↦ x.1 && x.2)).comp
      ((continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.1).prodMk
        (continuous_apply (A := fun _ : List ℕ ↦ Bool) hn.choose.2))
  · exact continuous_const

private lemma exists_two_disjoint_infinite {B : Set ℕ} (hB : B.Infinite) :
    ∃ B₁ B₂ : Set ℕ, B₁ ⊆ B ∧ B₂ ⊆ B ∧ B₁.Infinite ∧ B₂.Infinite ∧
      ∀ b ∈ B₁, ∀ c ∈ B₂, b ≠ c := by
  let e := hB.natEmbedding
  have hinj : Function.Injective fun i : ℕ ↦ (e i : ℕ) :=
    fun a b h' ↦ e.injective (Subtype.ext h')
  refine ⟨Set.range fun i : ℕ ↦ (e (2 * i) : ℕ), Set.range fun i : ℕ ↦ (e (2 * i + 1) : ℕ),
    by rintro _ ⟨i, rfl⟩; exact (e _).2,
    by rintro _ ⟨i, rfl⟩; exact (e _).2,
    Set.infinite_range_of_injective (hinj.comp fun _ _ (h' : 2 * _ = 2 * _) ↦ by omega),
    Set.infinite_range_of_injective (hinj.comp fun _ _ (h' : 2 * _ + 1 = 2 * _ + 1) ↦ by omega),
    ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h'
  have := hinj h'
  omega

private lemma branch_of_restrictedAdd_treeMapSingle {lam : ℕ → ℕ} (h : IsRigidSeq lam)
    (plus : Bool) {T : List ℕ → Bool} (hT : T ∈ treeBoolSet) {B : Set ℕ} (hB : B.Infinite)
    (hBB : Set.restrictedAdd B B ⊆ randPosSet (treeMapSingle lam plus T)) :
    T ∈ illFoundedTreeSet := by
  obtain ⟨B₁, B₂, h1, h2, hB₁, hB₂, hne⟩ := exists_two_disjoint_infinite hB
  have hmem : ∀ b ∈ B₁, ∀ c ∈ B₂, ∃ s s' : List ℕ,
      T s = true ∧ T s' = true ∧ PrefixComparable s s' ∧
        b + c = labelDelta lam s + labelDelta lam s' := by
    intro b hb c hc
    obtain ⟨s, s', hTs, hTs', hcomp, -, heq⟩ :=
      (treeMapSingle_eq_true h plus T (b + c)).mp
        (mem_randPosSet_iff.mp (hBB ⟨b, h1 hb, c, h2 hc, hne b hb c hc, rfl⟩)).2
    exact ⟨s, s', hTs, hTs', hcomp, heq⟩
  obtain ⟨t, jb, jc, hjb, hjc⟩ := cor_R_nat h hB₁ hB₂ fun b hb c hc ↦ by
    obtain ⟨s, s', -, -, -, heq⟩ := hmem b hb c hc
    exact ⟨Encodable.encode s, Encodable.encode s', heq⟩
  have hpair : ∀ b ∈ B₁, ∀ c ∈ B₂, ∃ s s' : List ℕ,
      T s = true ∧ T s' = true ∧ PrefixComparable s s' ∧
        ((jb b = Encodable.encode s ∧ jc c = Encodable.encode s') ∨
          (jb b = Encodable.encode s' ∧ jc c = Encodable.encode s)) := by
    intro b hb c hc
    obtain ⟨s, s', h1', h2', h3', heq⟩ := hmem b hb c hc
    exact ⟨s, s', h1', h2', h3', rigid_pair_shift_nat h (hjb b hb) (hjc c hc) heq⟩
  obtain ⟨b1, hb1⟩ := hB₁.nonempty
  obtain ⟨c1, hc1⟩ := hB₂.nonempty
  have hf_ex : ∀ b ∈ B₁, ∃ s : List ℕ, jb b = Encodable.encode s ∧ T s = true := by
    intro b hb
    obtain ⟨s, s', h1', h2', -, ⟨e, -⟩ | ⟨e, -⟩⟩ := hpair b hb c1 hc1
    · exact ⟨s, e, h1'⟩
    · exact ⟨s', e, h2'⟩
  have hg_ex : ∀ c ∈ B₂, ∃ s : List ℕ, jc c = Encodable.encode s ∧ T s = true := by
    intro c hc
    obtain ⟨s, s', h1', h2', -, ⟨-, e⟩ | ⟨-, e⟩⟩ := hpair b1 hb1 c hc
    · exact ⟨s', e, h2'⟩
    · exact ⟨s, e, h1'⟩
  choose! f hf hfT using hf_ex
  choose! g hg hgT using hg_ex
  have hinj1 : Set.InjOn f B₁ := fun b hb b' hb' heq ↦ by
    have e1 := hjb b hb
    have e2 := hjb b' hb'
    rw [hf b hb, heq, ← hf b' hb'] at e1
    exact_mod_cast (by linarith : (b : ℤ) = (b' : ℤ))
  have hinj2 : Set.InjOn g B₂ := fun c hc c' hc' heq ↦ by
    have e1 := hjc c hc
    have e2 := hjc c' hc'
    rw [hg c hc, heq, ← hg c' hc'] at e1
    exact_mod_cast (by linarith : (c : ℤ) = (c' : ℤ))
  refine branch_of_cross hT (hB₁.image hinj1) (hB₂.image hinj2)
    (by rintro _ ⟨b, hb, rfl⟩; exact hfT b hb) ?_
  rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  obtain ⟨s, s', -, -, hcomp, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hpair b hb c hc
  · rw [Encodable.encode_injective ((hf b hb).symm.trans e1),
      Encodable.encode_injective ((hg c hc).symm.trans e2)]
    exact hcomp
  · rw [Encodable.encode_injective ((hf b hb).symm.trans e1),
      Encodable.encode_injective ((hg c hc).symm.trans e2)]
    exact hcomp.symm

private lemma treeMapOplus_reduction {lam : ℕ → ℕ} (h : IsRigidSeq lam) {T : List ℕ → Bool}
    (hT : T ∈ treeBoolSet) :
    treeMapSingle lam false T ∈ frakDOplus ↔ T ∈ illFoundedTreeSet := by
  rw [frakDOplus, mem_eventOplus_iff, hasPosOplus_def]
  constructor
  · rintro ⟨B, _, hB, hBB⟩
    exact branch_of_restrictedAdd_treeMapSingle h false hT hB hBB
  · rintro ⟨-, z, hz⟩
    have hinj : Function.Injective (labelDelta lam ∘ seqPrefix z) :=
      Function.Injective.comp
        (fun a b heq ↦ Encodable.encode_injective (h.injective heq))
        (seqPrefix_injective z)
    refine ⟨Set.range (labelDelta lam ∘ seqPrefix z),
      by rintro _ ⟨n, rfl⟩; exact h.one_le _,
      Set.infinite_range_of_injective hinj, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, hnm, rfl⟩
    have h1 := h.one_le (Encodable.encode (seqPrefix z n))
    have h2 := h.one_le (Encodable.encode (seqPrefix z m))
    refine mem_randPosSet_iff.mpr ⟨by dsimp [labelDelta]; omega,
      (treeMapSingle_eq_true h false T _).mpr
        ⟨_, _, hz n, hz m, seqPrefix_comparable z n m, Or.inr fun heq ↦ hnm ?_, rfl⟩⟩
    simp only [Function.comp_apply, heq]

private lemma treeMapPlus_reduction {lam : ℕ → ℕ} (h : IsRigidSeq lam) {T : List ℕ → Bool}
    (hT : T ∈ treeBoolSet) :
    treeMapSingle lam true T ∈ frakDPlus ↔ T ∈ illFoundedTreeSet := by
  rw [frakDPlus, mem_eventPlus_iff, hasPosPlus_def]
  constructor
  · rintro ⟨B, _, hB, hBB⟩
    refine branch_of_restrictedAdd_treeMapSingle h true hT hB ?_
    rintro _ ⟨b, hb, c, hc, _, rfl⟩
    exact hBB ⟨b, hb, c, hc, rfl⟩
  · rintro ⟨-, z, hz⟩
    have hinj : Function.Injective (labelDelta lam ∘ seqPrefix z) :=
      Function.Injective.comp
        (fun a b heq ↦ Encodable.encode_injective (h.injective heq))
        (seqPrefix_injective z)
    refine ⟨Set.range (labelDelta lam ∘ seqPrefix z),
      by rintro _ ⟨n, rfl⟩; exact h.one_le _,
      Set.infinite_range_of_injective hinj, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    have h1 := h.one_le (Encodable.encode (seqPrefix z n))
    have h2 := h.one_le (Encodable.encode (seqPrefix z m))
    exact mem_randPosSet_iff.mpr ⟨by dsimp [labelDelta]; omega,
      (treeMapSingle_eq_true h true T _).mpr
        ⟨_, _, hz n, hz m, seqPrefix_comparable z n m, Or.inl rfl, rfl⟩⟩

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakDBC` (`eventBC`) in
`ℕ → Bool`. -/
theorem isSigma11Complete_eventBC : IsSigma11Complete frakDBC :=
  IsSigma11Complete.of_continuous_reduction analyticSet_eventBC
    (continuous_treeMapBC nineRigidSeq) fun _ hT ↦ treeMapBC_reduction isRigidSeq_nineRigidSeq hT

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakDOplus` (`eventOplus`) in
`ℕ → Bool`. -/
theorem isSigma11Complete_eventOplus : IsSigma11Complete frakDOplus :=
  IsSigma11Complete.of_continuous_reduction analyticSet_eventOplus
    (continuous_treeMapSingle nineRigidSeq false)
    fun _ hT ↦ treeMapOplus_reduction isRigidSeq_nineRigidSeq hT

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakDPlus` (`eventPlus`) in
`ℕ → Bool`. -/
theorem isSigma11Complete_eventPlus : IsSigma11Complete frakDPlus :=
  IsSigma11Complete.of_continuous_reduction analyticSet_eventPlus
    (continuous_treeMapSingle nineRigidSeq true)
    fun _ hT ↦ treeMapPlus_reduction isRigidSeq_nineRigidSeq hT

/-- **Non-Borelness of deterministic sumset families (`thm_nonborel`, Part (a))**: the families
`frakDBC`, `frakDOplus`, and `frakDPlus` are $\boldsymbol{\Sigma}^1_1$-complete subsets of
`ℕ → Bool`, and hence none of them is Borel measurable. -/
theorem thm_nonborel_a :
    IsSigma11Complete frakDBC ∧
      IsSigma11Complete frakDOplus ∧
      IsSigma11Complete frakDPlus ∧
      ¬ MeasurableSet[borel (ℕ → Bool)] frakDBC ∧
      ¬ MeasurableSet[borel (ℕ → Bool)] frakDOplus ∧
      ¬ MeasurableSet[borel (ℕ → Bool)] frakDPlus :=
  ⟨isSigma11Complete_eventBC,
    isSigma11Complete_eventOplus,
    isSigma11Complete_eventPlus,
    isSigma11Complete_eventBC.not_measurableSet_borel,
    isSigma11Complete_eventOplus.not_measurableSet_borel,
    isSigma11Complete_eventPlus.not_measurableSet_borel⟩

end NonBorelPartA

/-! ### 3. Part (b): Analyticity and Completeness of $\mathfrak{A}_\ast$ -/

section NonBorelPartB

/-- Family `𝔄_{BC} = {p ∈ [0, 1]^ℕ : P_p(E_{BC}) = 1}` in `ℕ → unitInterval`. -/
def frakABC : Set (ℕ → unitInterval) :=
  {p : ℕ → unitInterval | bernoulliProdMeasure p eventBC = 1}

@[simp, grind =]
lemma mem_frakABC_iff {p : ℕ → unitInterval} :
    p ∈ frakABC ↔ bernoulliProdMeasure p eventBC = 1 := by
  rfl

/-- Family `𝔄_⊕ = {p ∈ [0, 1]^ℕ : P_p(E_⊕) = 1}` in `ℕ → unitInterval`. -/
def frakAOplus : Set (ℕ → unitInterval) :=
  {p : ℕ → unitInterval | bernoulliProdMeasure p eventOplus = 1}

@[simp, grind =]
lemma mem_frakAOplus_iff {p : ℕ → unitInterval} :
    p ∈ frakAOplus ↔ bernoulliProdMeasure p eventOplus = 1 := by
  rfl

/-- Family `𝔄_+ = {p ∈ [0, 1]^ℕ : P_p(E_+) = 1}` in `ℕ → unitInterval`. -/
def frakAPlus : Set (ℕ → unitInterval) :=
  {p : ℕ → unitInterval | bernoulliProdMeasure p eventPlus = 1}

@[simp, grind =]
lemma mem_frakAPlus_iff {p : ℕ → unitInterval} :
    p ∈ frakAPlus ↔ bernoulliProdMeasure p eventPlus = 1 := by
  rfl

/-- Coordinatewise inclusion `(0, 1)^ℕ → [0, 1]^ℕ`. -/
def openCubeIncl (p : ℕ → Set.Ioo (0 : ℝ) 1) : ℕ → unitInterval :=
  fun n ↦ ⟨(p n).1, (p n).2.1.le, (p n).2.2.le⟩

@[simp]
lemma coe_openCubeIncl_apply (p : ℕ → Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (openCubeIncl p n : ℝ) = (p n : ℝ) := by
  rfl

/-- `openCubeIncl` is continuous from `ℕ → Set.Ioo (0 : ℝ) 1` to `ℕ → unitInterval`. -/
theorem continuous_openCubeIncl : Continuous openCubeIncl :=
  continuous_pi fun n ↦ (continuous_subtype_val.comp (continuous_apply n)).subtype_mk _

/-- Family `𝔄_{BC} ∩ (0, 1)^ℕ` viewed as a subset of `ℕ → Set.Ioo (0 : ℝ) 1`. -/
def frakABCOpen : Set (ℕ → Set.Ioo (0 : ℝ) 1) :=
  openCubeIncl ⁻¹' frakABC

@[simp, grind =]
lemma mem_frakABCOpen_iff {p : ℕ → Set.Ioo (0 : ℝ) 1} :
    p ∈ frakABCOpen ↔ bernoulliProdMeasure (openCubeIncl p) eventBC = 1 := by
  rfl

/-- Family `𝔄_⊕ ∩ (0, 1)^ℕ` viewed as a subset of `ℕ → Set.Ioo (0 : ℝ) 1`. -/
def frakAOplusOpen : Set (ℕ → Set.Ioo (0 : ℝ) 1) :=
  openCubeIncl ⁻¹' frakAOplus

@[simp, grind =]
lemma mem_frakAOplusOpen_iff {p : ℕ → Set.Ioo (0 : ℝ) 1} :
    p ∈ frakAOplusOpen ↔ bernoulliProdMeasure (openCubeIncl p) eventOplus = 1 := by
  rfl

/-- Family `𝔄_+ ∩ (0, 1)^ℕ` viewed as a subset of `ℕ → Set.Ioo (0 : ℝ) 1`. -/
def frakAPlusOpen : Set (ℕ → Set.Ioo (0 : ℝ) 1) :=
  openCubeIncl ⁻¹' frakAPlus

@[simp, grind =]
lemma mem_frakAPlusOpen_iff {p : ℕ → Set.Ioo (0 : ℝ) 1} :
    p ∈ frakAPlusOpen ↔ bernoulliProdMeasure (openCubeIncl p) eventPlus = 1 := by
  rfl

private lemma continuous_probNat (n : ℕ) : Continuous fun p : ℕ → unitInterval ↦ probNat p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [probNat_zero]
    exact continuous_const
  · have heq : (fun p : ℕ → unitInterval ↦ probNat p n) =
        fun p ↦ (toNNReal (p n) : ℝ≥0∞) :=
      funext fun p ↦ probNat_of_one_le p hpos
    rw [heq]
    exact ENNReal.continuous_coe.comp (toNNReal_continuous.comp (continuous_apply n))

private lemma measurable_weightPos {X : Type*} [MeasurableSpace X] {f : X → ℕ → unitInterval}
    (hf : Measurable f) (U : Finset ℕ) (x : ℕ) :
    Measurable fun y ↦ weightPos (f y) U x := by
  have heq : (fun y ↦ weightPos (f y) U x) = fun y ↦ ∏ u ∈ U, probNat (f y) (x + u) :=
    funext fun y ↦ weightPos_def (f y) U x
  rw [heq]
  exact Finset.measurable_prod U fun u _ ↦ (continuous_probNat (x + u)).measurable.comp hf

private lemma measurable_pi_eq_true {X ι : Type*} [MeasurableSpace X] {g : X → ι → Bool}
    (hg : Measurable g) (i : ι) :
    Measurable fun x ↦ g x i = true :=
  ((measurable_pi_apply i).comp hg).eq_const true

private lemma measurable_weightSum_candX (U V : Finset ℕ) :
    Measurable fun y : (Finset ℕ × Finset ℕ → Bool) × (ℕ → unitInterval) ↦
      weightSum y.2 U (candX {q | y.1 q = true} U V) := by
  classical
  have heq : (fun y : (Finset ℕ × Finset ℕ → Bool) × (ℕ → unitInterval) ↦
      weightSum y.2 U (candX {q | y.1 q = true} U V)) =
      fun y ↦ ∑' x : ℕ, (candX {q | y.1 q = true} U V).indicator (weightPos y.2 U) x :=
    funext fun y ↦ weightSum_def y.2 U _
  rw [heq]
  refine Measurable.tsum fun x ↦ ?_
  simp only [Set.indicator_apply]
  refine Measurable.ite ?_ (measurable_weightPos measurable_snd U x) measurable_const
  refine measurableSet_setOfPred.mpr ?_
  simp only [mem_candX_iff, Set.mem_ofPred_eq]
  exact (measurable_const (a := x ∈ posNatSet)).and
    ((measurable_const (a := x ∉ V)).and
      (measurable_pi_eq_true measurable_fst (U, insert x V)))

private lemma measurable_weightSum_candY (U V : Finset ℕ) :
    Measurable fun y : (Finset ℕ × Finset ℕ → Bool) × (ℕ → unitInterval) ↦
      weightSum y.2 V (candY {q | y.1 q = true} U V) := by
  classical
  have heq : (fun y : (Finset ℕ × Finset ℕ → Bool) × (ℕ → unitInterval) ↦
      weightSum y.2 V (candY {q | y.1 q = true} U V)) =
      fun y ↦ ∑' x : ℕ, (candY {q | y.1 q = true} U V).indicator (weightPos y.2 V) x :=
    funext fun y ↦ weightSum_def y.2 V _
  rw [heq]
  refine Measurable.tsum fun x ↦ ?_
  simp only [Set.indicator_apply]
  refine Measurable.ite ?_ (measurable_weightPos measurable_snd V x) measurable_const
  refine measurableSet_setOfPred.mpr ?_
  simp only [mem_candY_iff, Set.mem_ofPred_eq]
  exact (measurable_const (a := x ∈ posNatSet)).and
    ((measurable_const (a := x ∉ U)).and
      (measurable_pi_eq_true measurable_fst (insert x U, V)))

/-- **Analyticity of `frakABC`**: `frakABC` is an analytic subset of `ℕ → unitInterval`. -/
theorem analyticSet_frakABC : AnalyticSet frakABC := by
  classical
  let E : Set ((Finset ℕ × Finset ℕ → Bool) × (ℕ → unitInterval)) :=
    {y | IsBCStrategy y.2 {q | y.1 q = true}}
  have hE : MeasurableSet E := by
    refine measurableSet_setOfPred.mpr ?_
    simp only [isBCStrategy_def, Set.mem_ofPred_eq]
    refine (Measurable.forall fun q : Finset ℕ × Finset ℕ ↦
      (measurable_pi_eq_true measurable_fst q).imp
        (measurable_const (a := (q.1 : Set ℕ) ⊆ posNatSet ∧ (q.2 : Set ℕ) ⊆ posNatSet))).and ?_
    refine (measurable_pi_eq_true measurable_fst (∅, ∅)).and ?_
    refine Measurable.forall fun U : Finset ℕ ↦ Measurable.forall fun V : Finset ℕ ↦ ?_
    exact (measurable_pi_eq_true measurable_fst (U, V)).imp
      (((measurable_weightSum_candX U V).eq_const ∞).and
        ((measurable_weightSum_candY U V).eq_const ∞))
  have himg : frakABC = Prod.snd '' E := by
    ext p
    simp only [mem_frakABC_iff, (thm_strategy p).2, Set.mem_image, Prod.exists, E,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS⟩
      refine ⟨fun q ↦ decide (q ∈ S), p, ?_, rfl⟩
      simpa only [decide_eq_true_eq, Set.ofPred_mem_eq] using hS
    · rintro ⟨χ, _, hχ, rfl⟩
      exact ⟨{q | χ q = true}, hχ⟩
  rw [himg]
  exact hE.analyticSet_image measurable_snd

private lemma measurable_weightStar (plus : Bool) (U : Finset ℕ) (x : ℕ) :
    Measurable fun p : ℕ → unitInterval ↦ weightStar p plus U x := by
  cases plus
  · simp only [weightStar_false]
    exact measurable_weightPos measurable_id U x
  · simp only [weightStar_true]
    exact (continuous_probNat (2 * x)).measurable.mul (measurable_weightPos measurable_id U x)

private lemma analyticSet_frakA_single (plus : Bool) :
    AnalyticSet {p : ℕ → unitInterval | ∃ S, IsSingleStrategy p plus S} := by
  classical
  let E : Set ((Finset ℕ → Bool) × (ℕ → unitInterval)) :=
    {y | IsSingleStrategy y.2 plus {U | y.1 U = true}}
  have hE : MeasurableSet E := by
    refine measurableSet_setOfPred.mpr ?_
    simp only [isSingleStrategy_def, Set.mem_ofPred_eq]
    refine (Measurable.forall fun U : Finset ℕ ↦
      (measurable_pi_eq_true measurable_fst U).imp
        (measurable_const (a := (U : Set ℕ) ⊆ posNatSet))).and ?_
    refine (measurable_pi_eq_true measurable_fst ∅).and ?_
    refine Measurable.forall fun U : Finset ℕ ↦
      (measurable_pi_eq_true measurable_fst U).imp (Measurable.eq_const ?_ ∞)
    refine Measurable.tsum fun x ↦ ?_
    simp only [Set.indicator_apply]
    refine Measurable.ite ?_ ((measurable_weightStar plus U x).comp measurable_snd)
      measurable_const
    refine measurableSet_setOfPred.mpr ?_
    simp only [mem_candSingle_iff, Set.mem_ofPred_eq]
    exact (measurable_const (a := x ∈ posNatSet)).and
      ((measurable_const (a := x ∉ U)).and
        (measurable_pi_eq_true measurable_fst (insert x U)))
  have himg : {p : ℕ → unitInterval | ∃ S, IsSingleStrategy p plus S} = Prod.snd '' E := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, E]
    constructor
    · rintro ⟨S, hS⟩
      refine ⟨fun U ↦ decide (U ∈ S), p, ?_, rfl⟩
      simpa only [decide_eq_true_eq, Set.ofPred_mem_eq] using hS
    · rintro ⟨χ, _, hχ, rfl⟩
      exact ⟨{U | χ U = true}, hχ⟩
  rw [himg]
  exact hE.analyticSet_image measurable_snd

/-- **Analyticity of `frakAOplus`**: `frakAOplus` is an analytic subset of `ℕ → unitInterval`. -/
theorem analyticSet_frakAOplus : AnalyticSet frakAOplus := by
  have heq : frakAOplus = {p : ℕ → unitInterval | ∃ S, IsSingleStrategy p false S} := by
    ext p
    simp only [mem_frakAOplus_iff, (thm_strategy2_oplus p).2, isOplusStrategy_def,
      Set.mem_ofPred_eq]
  rw [heq]
  exact analyticSet_frakA_single false

/-- **Analyticity of `frakAPlus`**: `frakAPlus` is an analytic subset of `ℕ → unitInterval`. -/
theorem analyticSet_frakAPlus : AnalyticSet frakAPlus := by
  have heq : frakAPlus = {p : ℕ → unitInterval | ∃ S, IsSingleStrategy p true S} := by
    ext p
    simp only [mem_frakAPlus_iff, (thm_strategy2_plus p).2, isPlusStrategy_def,
      Set.mem_ofPred_eq]
  rw [heq]
  exact analyticSet_frakA_single true

/-- **Analyticity of `frakABCOpen`** in `ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem analyticSet_frakABCOpen : AnalyticSet frakABCOpen := by
  have : PolishSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  exact analyticSet_frakABC.preimage continuous_openCubeIncl

/-- **Analyticity of `frakAOplusOpen`** in `ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem analyticSet_frakAOplusOpen : AnalyticSet frakAOplusOpen := by
  have : PolishSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  exact analyticSet_frakAOplus.preimage continuous_openCubeIncl

/-- **Analyticity of `frakAPlusOpen`** in `ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem analyticSet_frakAPlusOpen : AnalyticSet frakAPlusOpen := by
  have : PolishSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  exact analyticSet_frakAPlus.preimage continuous_openCubeIncl

/-- Continuous indicator embedding `D ↦ 1_D` from `ℕ → Bool` into `ℕ → unitInterval`. -/
private def indEmb (x : ℕ → Bool) : ℕ → unitInterval := fun n ↦
  if x n = true then 1 else 0

private lemma continuous_indEmb : Continuous indEmb :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b = true then (1 : unitInterval) else 0)).comp (continuous_apply n)

private lemma probNat_indEmb_eq_indP (x : ℕ → Bool) :
    probNat (indEmb x) = probNat (indP (randPosSet x)) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · by_cases hx : x n = true
    · have hmem : n ∈ randPosSet x := mem_randPosSet_iff.mpr ⟨hpos, hx⟩
      rw [probNat_indP_of_mem hpos hmem, probNat_of_one_le _ hpos]
      simp [indEmb, hx]
    · have hnot : n ∉ randPosSet x := fun h ↦ hx (mem_randPosSet_iff.mp h).2
      rw [probNat_indP_of_notMem hnot, probNat_of_one_le _ hpos]
      simp [indEmb, hx]

private lemma preimage_indEmb_frakA :
    indEmb ⁻¹' frakABC = frakDBC ∧
      indEmb ⁻¹' frakAOplus = frakDOplus ∧
      indEmb ⁻¹' frakAPlus = frakDPlus := by
  have hw : ∀ (x : ℕ → Bool) (U : Finset ℕ) (m : ℕ),
      weightPos (indEmb x) U m = weightPos (indP (randPosSet x)) U m := by
    intro x U m
    rw [weightPos_def, weightPos_def, probNat_indEmb_eq_indP x]
  have hws : ∀ (x : ℕ → Bool) (U : Finset ℕ) (X : Set ℕ),
      weightSum (indEmb x) U X = weightSum (indP (randPosSet x)) U X := by
    intro x U X
    rw [weightSum_def, weightSum_def, funext (hw x U)]
  have hwstar : ∀ (x : ℕ → Bool) (plus : Bool) (U : Finset ℕ) (m : ℕ),
      weightStar (indEmb x) plus U m = weightStar (indP (randPosSet x)) plus U m := by
    intro x plus U m
    rw [weightStar_def, weightStar_def, probNat_indEmb_eq_indP x, hw x U m]
  have hBC : ∀ (x : ℕ → Bool) (S : Set (Finset ℕ × Finset ℕ)),
      IsBCStrategy (indEmb x) S ↔ IsBCStrategy (indP (randPosSet x)) S := by
    intro x S
    simp only [isBCStrategy_def, hws x]
  have hSingle : ∀ (x : ℕ → Bool) (plus : Bool) (S : Set (Finset ℕ)),
      IsSingleStrategy (indEmb x) plus S ↔ IsSingleStrategy (indP (randPosSet x)) plus S := by
    intro x plus S
    simp only [isSingleStrategy_def]
    refine and_congr_right' (and_congr_right' (forall_congr' fun U ↦ forall_congr' fun _ ↦ ?_))
    rw [funext (hwstar x plus U)]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_preimage, mem_frakABC_iff, (thm_strategy _).2, hBC x,
      strategy_deterministic, frakDBC, mem_eventBC_iff]
  · ext x
    rw [Set.mem_preimage, mem_frakAOplus_iff, (thm_strategy2_oplus _).2, frakDOplus,
      mem_eventOplus_iff, ← strategy_deterministic_oplus]
    exact exists_congr fun S ↦ by
      rw [isOplusStrategy_def, isOplusStrategy_def]
      exact hSingle x false S
  · ext x
    rw [Set.mem_preimage, mem_frakAPlus_iff, (thm_strategy2_plus _).2, frakDPlus,
      mem_eventPlus_iff, ← strategy_deterministic_plus]
    exact exists_congr fun S ↦ by
      rw [isPlusStrategy_def, isPlusStrategy_def]
      exact hSingle x true S

/-- General first Borel–Cantelli bound off a set `D`: if `probNat p n ≤ 2^{-n}` for every
`n ∉ D`, then almost surely `randPosSet ω \ D` is finite. -/
theorem ae_finite_sdiff_of_geometric_bound (p : ℕ → unitInterval) (D : Set ℕ)
    (hp : ∀ n : ℕ, n ∉ D → probNat p n ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, (randPosSet ω \ D).Finite := by
  classical
  let s : ℕ → Set (ℕ → Bool) := fun n ↦ if n ∈ D then ∅ else cylNat {n}
  have hs : ∑' n : ℕ, bernoulliProdMeasure p (s n) ≠ ∞ := by
    have hle : ∀ n : ℕ, bernoulliProdMeasure p (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      by_cases hn : n ∈ D
      · simp [s, hn]
      · simp only [s, hn, ↓reduceIte, measure_cylNat, Finset.prod_singleton]
        exact hp n hn
    refine ne_top_of_le_ne_top ?_
      (Summable.tsum_le_tsum hle CompleteLattice.summable CompleteLattice.summable)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_finite_setOfPred_mem hs] with ω hω
  refine hω.subset fun n hn ↦ ?_
  simp only [s, Set.mem_ofPred_eq, hn.2, ↓reduceIte, mem_cylNat_iff, Finset.mem_singleton,
    forall_eq]
  exact hn.1

private lemma half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

/-- `2^{-(n + 2)}` lies in `(0, 1)` for every `n : ℕ`. -/
theorem half_pow_succ_mem_Ioo (n : ℕ) : ((1 / 2 : ℝ) ^ (n + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

private noncomputable def openProbEmb (x : ℕ → Bool) : ℕ → Set.Ioo (0 : ℝ) 1 := fun n ↦
  if x n = true then ⟨1 / 2, half_mem_Ioo⟩
  else ⟨(1 / 2 : ℝ) ^ (n + 2), half_pow_succ_mem_Ioo n⟩

private lemma continuous_openProbEmb : Continuous openProbEmb :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b = true then (⟨1 / 2, half_mem_Ioo⟩ : Set.Ioo (0 : ℝ) 1)
      else ⟨(1 / 2 : ℝ) ^ (n + 2), half_pow_succ_mem_Ioo n⟩)).comp (continuous_apply n)

private lemma probNat_openProbEmb_of_mem {x : ℕ → Bool} {n : ℕ} (hn : n ∈ randPosSet x) :
    probNat (openProbEmb x |> openCubeIncl) n = 2⁻¹ := by
  rcases mem_randPosSet_iff.mp hn with ⟨hn1, hx⟩
  rw [probNat_of_one_le _ hn1]
  have hnn : toNNReal (openCubeIncl (openProbEmb x) n) = 2⁻¹ := by
    ext
    simp [toNNReal, openCubeIncl, openProbEmb, hx]
    rfl
  rw [hnn, ENNReal.coe_inv two_ne_zero]
  rfl

private lemma probNat_openProbEmb_le_outside (x : ℕ → Bool) {n : ℕ} (hn : n ∉ randPosSet x) :
    probNat (openCubeIncl (openProbEmb x)) n ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hx : x n ≠ true := fun h ↦ hn (mem_randPosSet_iff.mpr ⟨hpos, h⟩)
    rw [probNat_of_one_le _ hpos]
    have hnn : toNNReal (openCubeIncl (openProbEmb x) n) = 2⁻¹ ^ (n + 2) := by
      ext
      simp [toNNReal, openCubeIncl, openProbEmb, hx]
      rfl
    rw [hnn, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero]
    exact pow_le_pow_of_le_one (by simp) (ENNReal.inv_le_one.mpr (by norm_num)) (by omega)

private lemma two_inv_pow_ne_zero (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k ≠ 0 :=
  pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

private lemma preimage_openProbEmb_frakA :
    openProbEmb ⁻¹' frakABCOpen = frakDBC ∧
      openProbEmb ⁻¹' frakAOplusOpen = frakDOplus ∧
      openProbEmb ⁻¹' frakAPlusOpen = frakDPlus := by
  have hfin_out : ∀ x : ℕ → Bool,
      ∀ᵐ ω ∂bernoulliProdMeasure (openCubeIncl (openProbEmb x)),
        (randPosSet ω \ randPosSet x).Finite :=
    fun x ↦ ae_finite_sdiff_of_geometric_bound _ (randPosSet x)
      (fun _ hn ↦ probNat_openProbEmb_le_outside x hn)
  have hsub : ∀ A D : Set ℕ, A \ (A \ D) ⊆ D := fun A D n hn ↦ by
    by_contra hnot
    exact hn.2 ⟨hn.1, hnot⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_preimage, mem_frakABCOpen_iff, frakDBC, mem_eventBC_iff]
    constructor
    · intro hp1
      have hae := (prob_eq_one_iff_ae (nullMeasurableSet_eventBC _)).mp hp1
      obtain ⟨ω, h1, h2⟩ := (hae.and (hfin_out x)).exists
      exact ((mem_eventBC_iff.mp h1).sdiff_finite h2).mono (hsub _ _)
    · intro hx
      rw [hasPosSumset_def] at hx
      rcases hx with ⟨B, C, hBp, hCp, hB, hC, hBC⟩
      refine (thm_strategy _).2.mpr ⟨pairsOf B C, isBCStrategy_pairsOf hBp hCp fun U V hU hV ↦
        ⟨?_, ?_⟩⟩
      · rw [weightSum_def]
        refine tsum_indicator_eq_top (hC.sdiff V.finite_toSet) (two_inv_pow_ne_zero U.card)
          fun c hc ↦ le_of_eq ?_
        rw [weightPos_def, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun u hu ↦
          (probNat_openProbEmb_of_mem (by rw [add_comm]; exact hBC ⟨u, hU hu, c, hc.1, rfl⟩)).symm
      · rw [weightSum_def]
        refine tsum_indicator_eq_top (hB.sdiff U.finite_toSet) (two_inv_pow_ne_zero V.card)
          fun b hb ↦ le_of_eq ?_
        rw [weightPos_def, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun v hv ↦
          (probNat_openProbEmb_of_mem (hBC ⟨b, hb.1, v, hV hv, rfl⟩)).symm
  · ext x
    simp only [Set.mem_preimage, mem_frakAOplusOpen_iff, frakDOplus, mem_eventOplus_iff]
    constructor
    · intro hp1
      have hae := (prob_eq_one_iff_ae (nullMeasurableSet_eventOplus _)).mp hp1
      obtain ⟨ω, h1, h2⟩ := (hae.and (hfin_out x)).exists
      exact ((mem_eventOplus_iff.mp h1).sdiff_finite h2).mono (hsub _ _)
    · intro hx
      rw [hasPosOplus_def] at hx
      rcases hx with ⟨B, hBp, hB, hBB⟩
      refine (thm_strategy2_oplus _).2.mpr ⟨setsOf B, ?_⟩
      rw [isOplusStrategy_def]
      refine isSingleStrategy_setsOf hBp fun U hU ↦
        tsum_indicator_eq_top (hB.sdiff U.finite_toSet) (two_inv_pow_ne_zero U.card)
          fun y hy ↦ le_of_eq ?_
      rw [weightStar_false, weightPos_def, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun u hu ↦
        (probNat_openProbEmb_of_mem
          (hBB ⟨y, hy.1, u, hU hu, fun e ↦ hy.2 (e ▸ hu), rfl⟩)).symm
  · ext x
    simp only [Set.mem_preimage, mem_frakAPlusOpen_iff, frakDPlus, mem_eventPlus_iff]
    constructor
    · intro hp1
      have hae := (prob_eq_one_iff_ae (nullMeasurableSet_eventPlus _)).mp hp1
      obtain ⟨ω, h1, h2⟩ := (hae.and (hfin_out x)).exists
      exact ((mem_eventPlus_iff.mp h1).sdiff_finite h2).mono (hsub _ _)
    · intro hx
      rw [hasPosPlus_def] at hx
      rcases hx with ⟨B, hBp, hB, hBB⟩
      refine (thm_strategy2_plus _).2.mpr ⟨setsOf B, ?_⟩
      rw [isPlusStrategy_def]
      refine isSingleStrategy_setsOf hBp fun U hU ↦
        tsum_indicator_eq_top (hB.sdiff U.finite_toSet) (two_inv_pow_ne_zero (U.card + 1))
          fun y hy ↦ le_of_eq ?_
      rw [weightStar_true]
      have h2y : 2 * y ∈ randPosSet x := by
        rw [two_mul]
        exact hBB ⟨y, hy.1, y, hy.1, rfl⟩
      have hw : weightPos (openCubeIncl (openProbEmb x)) U y = (2⁻¹ : ℝ≥0∞) ^ U.card := by
        rw [weightPos_def, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun u hu ↦
          probNat_openProbEmb_of_mem (hBB ⟨y, hy.1, u, hU hu, rfl⟩)
      rw [probNat_openProbEmb_of_mem h2y, hw, pow_succ, mul_comm]

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakABC` in `ℕ → unitInterval`. -/
theorem isSigma11Complete_frakABC : IsSigma11Complete frakABC :=
  isSigma11Complete_eventBC.of_continuous_preimage analyticSet_frakABC
    continuous_indEmb preimage_indEmb_frakA.1.symm

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakAOplus` in `ℕ → unitInterval`. -/
theorem isSigma11Complete_frakAOplus : IsSigma11Complete frakAOplus :=
  isSigma11Complete_eventOplus.of_continuous_preimage analyticSet_frakAOplus
    continuous_indEmb preimage_indEmb_frakA.2.1.symm

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakAPlus` in `ℕ → unitInterval`. -/
theorem isSigma11Complete_frakAPlus : IsSigma11Complete frakAPlus :=
  isSigma11Complete_eventPlus.of_continuous_preimage analyticSet_frakAPlus
    continuous_indEmb preimage_indEmb_frakA.2.2.symm

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakABCOpen` in
`ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem isSigma11Complete_frakABCOpen : IsSigma11Complete frakABCOpen :=
  isSigma11Complete_eventBC.of_continuous_preimage analyticSet_frakABCOpen
    continuous_openProbEmb preimage_openProbEmb_frakA.1.symm

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakAOplusOpen` in
`ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem isSigma11Complete_frakAOplusOpen : IsSigma11Complete frakAOplusOpen :=
  isSigma11Complete_eventOplus.of_continuous_preimage analyticSet_frakAOplusOpen
    continuous_openProbEmb preimage_openProbEmb_frakA.2.1.symm

/-- Unconditional $\boldsymbol{\Sigma}^1_1$-completeness of `frakAPlusOpen` in
`ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem isSigma11Complete_frakAPlusOpen : IsSigma11Complete frakAPlusOpen :=
  isSigma11Complete_eventPlus.of_continuous_preimage analyticSet_frakAPlusOpen
    continuous_openProbEmb preimage_openProbEmb_frakA.2.2.symm

/-- **Non-Borelness of random sumset parameter families (`thm_nonborel`, Part (b))**: each of
`frakABC`, `frakAOplus`, `frakAPlus` is a $\boldsymbol{\Sigma}^1_1$-complete (hence non-Borel)
subset of `ℕ → unitInterval`, and each of `frakABCOpen`, `frakAOplusOpen`, `frakAPlusOpen` is
a $\boldsymbol{\Sigma}^1_1$-complete (hence non-Borel) subset of `ℕ → Set.Ioo (0 : ℝ) 1`. -/
theorem thm_nonborel_b :
    IsSigma11Complete frakABC ∧
      IsSigma11Complete frakAOplus ∧
      IsSigma11Complete frakAPlus ∧
      ¬ MeasurableSet[borel (ℕ → unitInterval)] frakABC ∧
      ¬ MeasurableSet[borel (ℕ → unitInterval)] frakAOplus ∧
      ¬ MeasurableSet[borel (ℕ → unitInterval)] frakAPlus ∧
      IsSigma11Complete frakABCOpen ∧
      IsSigma11Complete frakAOplusOpen ∧
      IsSigma11Complete frakAPlusOpen ∧
      ¬ MeasurableSet[borel (ℕ → Set.Ioo (0 : ℝ) 1)] frakABCOpen ∧
      ¬ MeasurableSet[borel (ℕ → Set.Ioo (0 : ℝ) 1)] frakAOplusOpen ∧
      ¬ MeasurableSet[borel (ℕ → Set.Ioo (0 : ℝ) 1)] frakAPlusOpen :=
  ⟨isSigma11Complete_frakABC,
    isSigma11Complete_frakAOplus,
    isSigma11Complete_frakAPlus,
    isSigma11Complete_frakABC.not_measurableSet_borel,
    isSigma11Complete_frakAOplus.not_measurableSet_borel,
    isSigma11Complete_frakAPlus.not_measurableSet_borel,
    isSigma11Complete_frakABCOpen,
    isSigma11Complete_frakAOplusOpen,
    isSigma11Complete_frakAPlusOpen,
    isSigma11Complete_frakABCOpen.not_measurableSet_borel,
    isSigma11Complete_frakAOplusOpen.not_measurableSet_borel,
    isSigma11Complete_frakAPlusOpen.not_measurableSet_borel⟩

end NonBorelPartB

end Papers.arxiv_2610_39637
