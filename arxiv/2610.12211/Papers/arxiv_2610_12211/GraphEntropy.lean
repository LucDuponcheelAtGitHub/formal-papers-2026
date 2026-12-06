module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectPolytope
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2610_12211.Frontier

import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Acceptance Sets, Graph Entropies, and Constructive Dyadic Interval-Order Gap

Formalizes the lower-bound and constructive-gap half of Proposition 5 (`\label{prop:general}`)
and its Appendix I proof (`\label{app:calls}`) from `arXiv:2610.12211v1` strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Independent-set acceptance `graphIndAcc`, proper colorings `SimpleGraph.IsProperColoring`,
  base-2 coloring entropy `coloringEntropy`, chromatic entropy `chromaticEntropy`, and Körner's
  graph entropy `kornerEntropy` with `Rn_zero_eq_kornerEntropy`.
- Finite-mixture derandomization `proto_derand` and the `n = 0` lower bound
  `prop5_ecalls_ge_chromaticEntropy`, plus index-pairing extension `prop5_pair_gap` to all `n`.
- Constructive dyadic interval-order comparability graphs `dyadicIntervalGraph m` ($I_{m+1}$ on
  $(m + 1) 2^m$ vertices) with explicit open-interval realization, $H_{\mathrm{K}} \le m / 2$,
  $H_\chi \ge \log_2(m + 1) + m / 2 - 2$, unbounded gap for every `n`, and $\Omega(\log \log M)$
  / $\Omega(\log H_{\mathrm{K}})$ logarithmic tightness.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section BasicHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]

private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]

private lemma logb_two_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma toReal_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    (PMF.uniformFintype X x).toReal = 1 / (Fintype.card X : ℝ) := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma toReal_pmf_map {Y Z : Type*} [Fintype Y] [DecidableEq Z] (p : PMF Y)
    (g : Y → Z) (z : Z) :
    (p.map g z).toReal = ∑ y ∈ Finset.univ.filter (g · = z), (p y).toReal := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by split_ifs <;> simp [p.apply_ne_top], Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases h : g y = z <;> [simp [h]; simp [h, Ne.symm h]]

private lemma pmfEntropyBase_map_le {X Y : Type*} [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X)
    (g : X → Y) :
    pmfEntropyBase D (p.map g) ≤ pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def]
  have hle := pmfShannonEntropyReal_map_le p g
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def] at hle
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right hle (Real.log_natCast_nonneg D)

end BasicHelpers

/-! ### Independent Sets, Colorings, Chromatic Entropy, and Körner Graph Entropy -/

section GraphEntropies

/-- The type of independent-set `Finset`s of a simple graph `G`. -/
abbrev GraphIndSet {Θ : Type*} (G : SimpleGraph Θ) : Type _ :=
  {I : Finset Θ // G.IsIndepSet (I : Set Θ)}

lemma GraphIndSet.ext_iff {Θ : Type*} {G : SimpleGraph Θ} {I J : GraphIndSet G} :
    I = J ↔ I.1 = J.1 :=
  Subtype.ext_iff

/-- The empty independent set. -/
def GraphIndSet.empty {Θ : Type*} (G : SimpleGraph Θ) : GraphIndSet G :=
  ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩

@[simp] lemma GraphIndSet.empty_val {Θ : Type*} (G : SimpleGraph Θ) :
    (GraphIndSet.empty G).1 = ∅ := by rfl

/-- The singleton independent set `{θ}`. -/
def GraphIndSet.single {Θ : Type*} (G : SimpleGraph Θ) (θ : Θ) : GraphIndSet G :=
  ⟨{θ}, by simp [SimpleGraph.isIndepSet_iff]⟩

@[simp] lemma GraphIndSet.single_val {Θ : Type*} (G : SimpleGraph Θ) (θ : Θ) :
    (GraphIndSet.single G θ).1 = {θ} := by rfl

instance instInhabitedGraphIndSet {Θ : Type*} (G : SimpleGraph Θ) :
    Inhabited (GraphIndSet G) :=
  ⟨GraphIndSet.empty G⟩

noncomputable instance instFintypeGraphIndSet {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) :
    Fintype (GraphIndSet G) := by
  classical exact Subtype.fintype fun I : Finset Θ ↦ G.IsIndepSet (I : Set Θ)

instance instDecidableEqGraphIndSet {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) :
    DecidableEq (GraphIndSet G) :=
  inferInstanceAs (DecidableEq {I : Finset Θ // G.IsIndepSet (I : Set Θ)})

/-- Acceptance predicate for graph independent sets: world `θ` accepts `I` iff `θ ∈ I`. -/
def graphIndAcc {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (θ : Θ) (I : GraphIndSet G) :
    Bool :=
  decide (θ ∈ I.1)

lemma graphIndAcc_def {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (θ : Θ)
    (I : GraphIndSet G) :
    graphIndAcc G θ I = decide (θ ∈ I.1) := by rfl

@[simp] lemma graphIndAcc_eq_true {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (θ : Θ)
    (I : GraphIndSet G) :
    graphIndAcc G θ I = true ↔ θ ∈ I.1 := by
  rw [graphIndAcc_def, decide_eq_true_eq]

@[simp] lemma graphIndAcc_single {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (θ : Θ) :
    graphIndAcc G θ (GraphIndSet.single G θ) = true := by
  simp

lemma graphIndAcc_exists {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (θ : Θ) :
    ∃ I : GraphIndSet G, graphIndAcc G θ I = true :=
  ⟨GraphIndSet.single G θ, graphIndAcc_single G θ⟩

private lemma isProperColoring_id {Θ : Type*} (G : SimpleGraph Θ) :
    G.IsProperColoring (id : Θ → Θ) :=
  fun _ _ h ↦ h.ne

/-- Base-2 Shannon entropy of a coloring `c : Θ → κ` under prior `q : PMF Θ`. -/
def coloringEntropy {Θ κ : Type*} [Fintype κ] (q : PMF Θ) (c : Θ → κ) : ℝ :=
  InformationTheory.pmfEntropyBase 2 (q.map c)

lemma coloringEntropy_def {Θ κ : Type*} [Fintype κ] (q : PMF Θ) (c : Θ → κ) :
    coloringEntropy q c = InformationTheory.pmfEntropyBase 2 (q.map c) := by rfl

lemma coloringEntropy_nonneg {Θ κ : Type*} [Fintype κ] (q : PMF Θ) (c : Θ → κ) :
    0 ≤ coloringEntropy q c :=
  pmfEntropyBase_nonneg 2 (q.map c)

lemma coloringEntropy_eq_sum {Θ κ : Type*} [Fintype κ] (q : PMF Θ) (c : Θ → κ) :
    coloringEntropy q c =
      ∑ k : κ, (q.map c k).toReal * Real.logb 2 (1 / (q.map c k).toReal) := by
  rw [coloringEntropy_def, pmfEntropyBase_def, Finset.sum_div, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb, one_div, Real.log_inv]; dsimp only; ring

lemma coloringEntropy_eq_pointwise {Θ κ : Type*} [Fintype Θ] [Fintype κ] [DecidableEq κ]
    (q : PMF Θ) (c : Θ → κ) :
    coloringEntropy q c =
      ∑ θ : Θ, (q θ).toReal *
        Real.logb 2 (1 / ∑ θ' ∈ Finset.univ.filter (c · = c θ), (q θ').toReal) := by
  rw [coloringEntropy_eq_sum]
  rw [← Finset.sum_fiberwise Finset.univ c
    (fun θ ↦ (q θ).toReal *
      Real.logb 2 (1 / ∑ θ' ∈ Finset.univ.filter (c · = c θ), (q θ').toReal))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toReal_pmf_map q c k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [(Finset.mem_filter.mp hθ).2]

lemma coloringEntropy_le_of_factor {Θ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (q : PMF Θ) {c₁ : Θ → κ₁} {c₂ : Θ → κ₂} (h : ∀ θ₁ θ₂, c₁ θ₁ = c₁ θ₂ → c₂ θ₁ = c₂ θ₂) :
    coloringEntropy q c₂ ≤ coloringEntropy q c₁ := by
  classical
  have hne : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
  let φ : κ₁ → κ₂ := fun k ↦
    if hk : ∃ θ : Θ, c₁ θ = k then c₂ (Classical.choose hk) else c₂ (Classical.arbitrary Θ)
  have hcomp : φ ∘ c₁ = c₂ := by
    funext θ; dsimp only [Function.comp_def, φ]
    have hex : ∃ θ' : Θ, c₁ θ' = c₁ θ := ⟨θ, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact h _ θ (Classical.choose_spec hex)
  rw [coloringEntropy_def, coloringEntropy_def, ← hcomp, ← PMF.map_comp]
  exact pmfEntropyBase_map_le 2 (q.map c₁) φ

lemma coloringEntropy_uniform_eq {Θ κ : Type*} [Fintype Θ] [Nonempty Θ] [Fintype κ]
    [DecidableEq κ] (c : Θ → κ) :
    coloringEntropy (PMF.uniformFintype Θ) c =
      Real.logb 2 (Fintype.card Θ : ℝ) -
        (∑ k : κ, ((Finset.univ.filter (c · = k)).card : ℝ) *
          Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ)) /
          (Fintype.card Θ : ℝ) := by
  let M : ℝ := Fintype.card Θ
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : ∑ k : κ, (Finset.univ.filter (c · = k)).card = Fintype.card Θ := by
    simpa [Finset.card_univ] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  have hsum_card : ∑ k : κ, ((Finset.univ.filter (c · = k)).card : ℝ) = M := by
    dsimp only [M]; exact_mod_cast hcard
  rw [coloringEntropy_eq_sum]
  have hterm (k : κ) :
      ((PMF.uniformFintype Θ).map c k).toReal *
          Real.logb 2 (1 / ((PMF.uniformFintype Θ).map c k).toReal) =
        ((Finset.univ.filter (c · = k)).card : ℝ) / M * Real.logb 2 M -
          (((Finset.univ.filter (c · = k)).card : ℝ) *
            Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ)) / M := by
    have hpk : ((PMF.uniformFintype Θ).map c k).toReal =
        ((Finset.univ.filter (c · = k)).card : ℝ) / M := by
      rw [toReal_pmf_map]
      simp_rw [toReal_uniformFintype, Finset.sum_const, nsmul_eq_mul, one_div]
      ring
    rw [hpk]
    set C : ℝ := ((Finset.univ.filter (c · = k)).card : ℝ)
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ C from Nat.cast_nonneg _) with h0 | hpos
    · simp [← h0]
    · rw [one_div_div, logb_two_div hM.ne' hpos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum_card]
  rw [div_self hM.ne', one_mul]

/-- Chromatic entropy $H_\chi(G, q)$: least base-2 entropy of a proper coloring of `G`. -/
def chromaticEntropy {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) : ℝ :=
  sInf {x : ℝ | ∃ c : Θ → Θ, G.IsProperColoring c ∧ x = coloringEntropy q c}

lemma chromaticEntropy_def {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    chromaticEntropy G q =
      sInf {x : ℝ | ∃ c : Θ → Θ, G.IsProperColoring c ∧ x = coloringEntropy q c} := by rfl

private lemma chromaticEntropy_set_finite {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ)
    (q : PMF Θ) :
    {x : ℝ | ∃ c : Θ → Θ, G.IsProperColoring c ∧ x = coloringEntropy q c}.Finite :=
  (Set.finite_range (fun c : Θ → Θ ↦ coloringEntropy q c)).subset fun _ ⟨c, _, hx⟩ ↦ ⟨c, hx.symm⟩

private lemma chromaticEntropy_set_nonempty {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ)
    (q : PMF Θ) :
    {x : ℝ | ∃ c : Θ → Θ, G.IsProperColoring c ∧ x = coloringEntropy q c}.Nonempty :=
  ⟨coloringEntropy q id, id, isProperColoring_id G, rfl⟩

/-- Chromatic entropy is attained by a proper coloring into `Θ`. -/
theorem chromaticEntropy_attained {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    ∃ c : Θ → Θ, G.IsProperColoring c ∧ chromaticEntropy G q = coloringEntropy q c :=
  Set.Nonempty.csInf_mem (chromaticEntropy_set_nonempty G q) (chromaticEntropy_set_finite G q)

lemma chromaticEntropy_nonneg {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    0 ≤ chromaticEntropy G q := by
  obtain ⟨c, _, hc⟩ := chromaticEntropy_attained G q
  rw [hc]; exact coloringEntropy_nonneg q c

/-- Every proper coloring `c : Θ → κ` into any finite color type has entropy at least
`chromaticEntropy G q`. -/
theorem chromaticEntropy_le_coloringEntropy {Θ κ : Type*} [Fintype Θ] [Fintype κ]
    (G : SimpleGraph Θ) (q : PMF Θ) {c : Θ → κ} (hc : G.IsProperColoring c) :
    chromaticEntropy G q ≤ coloringEntropy q c := by
  classical
  have : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
  let r : κ → Θ := fun k ↦ Classical.epsilon fun θ' : Θ ↦ c θ' = k
  have hr (θ : Θ) : c (r (c θ)) = c θ := Classical.epsilon_spec (p := fun θ' ↦ c θ' = c θ) ⟨θ, rfl⟩
  let c' : Θ → Θ := fun θ ↦ r (c θ)
  have hiff (θ₁ θ₂ : Θ) : c θ₁ = c θ₂ ↔ c' θ₁ = c' θ₂ := by
    refine ⟨fun h ↦ by simp only [c', h], fun h ↦ ?_⟩
    have := congrArg c h; simp only [c', hr] at this; exact this
  have hc' : G.IsProperColoring c' := fun u v huv heq ↦ hc huv ((hiff u v).mpr heq)
  have hle : chromaticEntropy G q ≤ coloringEntropy q c' :=
    csInf_le (chromaticEntropy_set_finite G q).bddBelow ⟨c', hc', rfl⟩
  exact hle.trans (coloringEntropy_le_of_factor q fun θ₁ θ₂ h ↦ (hiff θ₁ θ₂).mp h)

theorem chromaticEntropy_le_coloring {Θ κ : Type*} [Fintype Θ] [Fintype κ]
    (G : SimpleGraph Θ) (q : PMF Θ) (C : G.Coloring κ) :
    chromaticEntropy G q ≤ coloringEntropy q C :=
  chromaticEntropy_le_coloringEntropy G q C.isProperColoring

theorem chromaticEntropy_le_logb_card {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    chromaticEntropy G q ≤ Real.logb 2 (Fintype.card Θ : ℝ) := by
  have hle : chromaticEntropy G q ≤ coloringEntropy q (id : Θ → Θ) :=
    chromaticEntropy_le_coloringEntropy G q (isProperColoring_id G)
  refine hle.trans ?_
  rw [coloringEntropy_def, PMF.map_id, pmfEntropyBase_def, Nat.cast_ofNat]
  have hle_bits : ∑ θ : Θ, Real.negMulLog (q θ).toReal ≤ Real.log (Fintype.card Θ : ℝ) := by
    rw [← pmfShannonEntropyReal_def]
    exact pmfShannonEntropyReal_le_log_card q
  exact (div_le_div_of_nonneg_right hle_bits log_two_pos.le).trans_eq (by rw [Real.logb])

lemma chromaticEntropy_iso {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂]
    {G₁ : SimpleGraph Θ₁} {G₂ : SimpleGraph Θ₂} (e : G₁ ≃g G₂) (q : PMF Θ₁) :
    chromaticEntropy G₂ (q.map e) = chromaticEntropy G₁ q := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, hce⟩ := chromaticEntropy_attained G₁ q
    rw [hce]
    have hc' : G₂.IsProperColoring (c ∘ e.symm) := fun u v huv ↦
      hc (e.symm.map_adj_iff.mpr huv)
    refine (chromaticEntropy_le_coloringEntropy G₂ (q.map e) hc').trans_eq ?_
    rw [coloringEntropy_def, coloringEntropy_def, PMF.map_comp]
    congr 2; ext θ; simp
  · obtain ⟨c, hc, hce⟩ := chromaticEntropy_attained G₂ (q.map e)
    rw [hce]
    have hc' : G₁.IsProperColoring (c ∘ e) := fun u v huv ↦
      hc (e.map_adj_iff.mpr huv)
    refine (chromaticEntropy_le_coloringEntropy G₁ q hc').trans_eq ?_
    rw [coloringEntropy_def, coloringEntropy_def, PMF.map_comp]

lemma mem_stableSetPolytope_iff {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (G : SimpleGraph Θ)
    (a : Θ → ℝ) :
    a ∈ PaperLib.SimpleGraph.stableSetPolytope G ↔
      ∃ μ : PMF (GraphIndSet G),
        ∀ θ : Θ, a θ = ∑ I : GraphIndSet G, (μ I).toReal * if θ ∈ I.1 then 1 else 0 := by
  have himg : ((fun I : Set Θ ↦ Set.indicator I (1 : Θ → ℝ)) '' {I : Set Θ | G.IsIndepSet I}) =
      Set.range fun I : GraphIndSet G ↦ fun θ : Θ ↦ if θ ∈ I.1 then (1 : ℝ) else 0 := by
    classical
    ext x; constructor
    · rintro ⟨I, hI, rfl⟩
      refine ⟨⟨I.toFinset, by simpa using hI⟩, funext fun θ ↦ ?_⟩
      by_cases hθ : θ ∈ I <;> simp [hθ]
    · rintro ⟨I, rfl⟩
      refine ⟨(I.1 : Set Θ), I.2, funext fun θ ↦ ?_⟩
      by_cases hθ : θ ∈ I.1 <;> simp [hθ]
  rw [PaperLib.SimpleGraph.stableSetPolytope_def, himg,
    convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    let w' (I : GraphIndSet G) : ℝ := if I ∈ s then w I else 0
    have hw'0 (I : GraphIndSet G) : 0 ≤ w' I := by
      dsimp [w']; split_ifs <;> [exact hw0 I ‹_›; exact le_rfl]
    have hw'1 : ∑ I : GraphIndSet G, w' I = 1 := by
      rw [← hw1, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨PMF.ofFintype (fun I ↦ ENNReal.ofReal (w' I)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun I _ ↦ hw'0 I, hw'1, ENNReal.ofReal_one]),
      fun θ ↦ ?_⟩
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, PMF.ofFintype_apply]
    simp_rw [ENNReal.toReal_ofReal (hw'0 _)]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun I _ hIs ↦ by simp [w', hIs]]
    exact Finset.sum_congr rfl fun I hI ↦ by simp [w', hI]
  · rintro ⟨μ, hμ⟩
    refine ⟨Finset.univ, fun I ↦ (μ I).toReal, fun _ _ ↦ ENNReal.toReal_nonneg,
      μ.sum_toReal_eq_one, ?_⟩
    ext θ
    simpa [Finset.affineCombination_eq_linear_combination _ _ _ μ.sum_toReal_eq_one] using
      (hμ θ).symm

lemma stableSetPolytope_nonneg {Θ : Type*} (G : SimpleGraph Θ) {a : Θ → ℝ}
    (ha : a ∈ PaperLib.SimpleGraph.stableSetPolytope G) (θ : Θ) : 0 ≤ a θ :=
  (PaperLib.SimpleGraph.stableSetPolytope_subset_fractionalStableSetPolytope G ha).1 θ

lemma stableSetPolytope_le_one {Θ : Type*} (G : SimpleGraph Θ) {a : Θ → ℝ}
    (ha : a ∈ PaperLib.SimpleGraph.stableSetPolytope G) (θ : Θ) : a θ ≤ 1 :=
  PaperLib.SimpleGraph.le_one_of_mem_fractionalStableSetPolytope
    (PaperLib.SimpleGraph.stableSetPolytope_subset_fractionalStableSetPolytope G ha) θ

lemma stableSetPolytope_pair_sum_le_one {Θ : Type*} (G : SimpleGraph Θ) {a : Θ → ℝ}
    (ha : a ∈ PaperLib.SimpleGraph.stableSetPolytope G) {u v : Θ} (huv : G.Adj u v) :
    a u + a v ≤ 1 := by
  classical
  have hfrac := PaperLib.SimpleGraph.stableSetPolytope_subset_fractionalStableSetPolytope G ha
  have hK : G.IsClique (({u, v} : Finset Θ) : Set Θ) := by
    simp [SimpleGraph.isClique_iff, Set.Pairwise, huv.ne, huv, huv.symm]
  simpa [Finset.sum_pair huv.ne] using hfrac.2 {u, v} hK

/-- Körner's graph entropy $H_{\mathrm{K}}(G, q)$ in stable-set-polytope form. -/
def kornerEntropy {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) : ℝ :=
  sInf {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G, (∀ θ ∈ q.support, 0 < a θ) ∧
    x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)}

lemma kornerEntropy_def {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    kornerEntropy G q =
      sInf {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G, (∀ θ ∈ q.support, 0 < a θ) ∧
        x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)} := by rfl

private lemma kornerEntropy_set_nonneg {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    ∀ x ∈ {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G, (∀ θ ∈ q.support, 0 < a θ) ∧
      x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)}, 0 ≤ x := by
  rintro _ ⟨a, ha, hapos, rfl⟩
  refine Finset.sum_nonneg fun θ _ ↦ ?_
  by_cases hθ : θ ∈ q.support
  · have ha0 : 0 < a θ := hapos θ hθ
    have ha1 : a θ ≤ 1 := stableSetPolytope_le_one G ha θ
    exact mul_nonneg ENNReal.toReal_nonneg (logb_two_nonneg_of_one_le ((one_le_div ha0).mpr ha1))
  · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hθ
    simp [hq0]

private lemma kornerEntropy_set_bddBelow {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    BddBelow {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G, (∀ θ ∈ q.support, 0 < a θ) ∧
      x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)} :=
  ⟨0, kornerEntropy_set_nonneg G q⟩

private lemma unif_singleton_mem_stableSetPolytope {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (G : SimpleGraph Θ) :
    (fun _ : Θ ↦ (1 : ℝ) / Fintype.card Θ) ∈ PaperLib.SimpleGraph.stableSetPolytope G := by
  classical
  let μ : PMF (GraphIndSet G) := (PMF.uniformFintype Θ).map (GraphIndSet.single G)
  refine (mem_stableSetPolytope_iff G _).mpr ⟨μ, fun θ ↦ ?_⟩
  have hinj : Function.Injective (GraphIndSet.single G) := fun u v h ↦ by
    have hv := congrArg Subtype.val h
    simpa [GraphIndSet.single_val] using hv
  have hsingle (I : GraphIndSet G) :
      (μ I).toReal * (if θ ∈ I.1 then 1 else 0) =
        if I = GraphIndSet.single G θ then (1 : ℝ) / Fintype.card Θ else 0 := by
    by_cases hI : I = GraphIndSet.single G θ
    · subst hI
      rw [toReal_pmf_map]
      have hfil : Finset.univ.filter (GraphIndSet.single G · = GraphIndSet.single G θ) = {θ} := by
        ext u; simp [hinj.eq_iff]
      rw [hfil, Finset.sum_singleton, toReal_uniformFintype]; simp
    · by_cases hmem : θ ∈ I.1
      · have hne : ∀ u : Θ, GraphIndSet.single G u ≠ I := fun u hu ↦ by
          have : I.1 = {u} := by rw [← hu, GraphIndSet.single_val]
          have hθu : θ = u := by simpa [this] using hmem
          subst hθu; exact hI hu.symm
        rw [toReal_pmf_map]
        have hfil : Finset.univ.filter (GraphIndSet.single G · = I) = ∅ := by
          ext u; simp [hne u]
        simp [hfil, hI]
      · simp [hmem, hI]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma kornerEntropy_nonneg {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    0 ≤ kornerEntropy G q := by
  rw [kornerEntropy_def]
  exact Real.sInf_nonneg (kornerEntropy_set_nonneg G q)

lemma kornerEntropy_le_of_mem {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ)
    {a : Θ → ℝ} (ha : a ∈ PaperLib.SimpleGraph.stableSetPolytope G)
    (hpos : ∀ θ ∈ q.support, 0 < a θ) :
    kornerEntropy G q ≤ ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ) :=
  csInf_le (kornerEntropy_set_bddBelow G q) ⟨a, ha, hpos, rfl⟩

lemma kornerEntropy_le_logb_card {Θ : Type*} [Fintype Θ] (G : SimpleGraph Θ) (q : PMF Θ) :
    kornerEntropy G q ≤ Real.logb 2 (Fintype.card Θ : ℝ) := by
  have hne : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
  have hcard : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  refine (kornerEntropy_le_of_mem G q (unif_singleton_mem_stableSetPolytope G)
    fun _ _ ↦ by positivity).trans_eq ?_
  simp only [one_div_one_div, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]

lemma kornerEntropy_iso {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂]
    {G₁ : SimpleGraph Θ₁} {G₂ : SimpleGraph Θ₂} (e : G₁ ≃g G₂) (q : PMF Θ₁) :
    kornerEntropy G₂ (q.map e) = kornerEntropy G₁ q := by
  classical
  let mapInd : GraphIndSet G₁ → GraphIndSet G₂ := fun I ↦
    ⟨I.1.map e.toEquiv.toEmbedding, fun x hx y hy hxy ↦ by
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
      exact fun hadj ↦ I.2 hu hv (fun h ↦ hxy (by subst h; rfl)) (e.map_adj_iff.mp hadj)⟩
  let invInd : GraphIndSet G₂ → GraphIndSet G₁ := fun J ↦
    ⟨J.1.map e.symm.toEquiv.toEmbedding, fun x hx y hy hxy ↦ by
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
      exact fun hadj ↦ J.2 hu hv (fun h ↦ hxy (by subst h; rfl)) (e.symm.map_adj_iff.mp hadj)⟩
  have hset :
      {x : ℝ | ∃ b ∈ PaperLib.SimpleGraph.stableSetPolytope G₂,
        (∀ θ₂ ∈ (q.map e).support, 0 < b θ₂) ∧
        x = ∑ θ₂ : Θ₂, ((q.map e) θ₂).toReal * Real.logb 2 (1 / b θ₂)} =
      {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G₁,
        (∀ θ₁ ∈ q.support, 0 < a θ₁) ∧
        x = ∑ θ₁ : Θ₁, (q θ₁).toReal * Real.logb 2 (1 / a θ₁)} := by
    ext x; constructor
    · rintro ⟨b, hb, hbpos, rfl⟩
      obtain ⟨μ, hμ⟩ := (mem_stableSetPolytope_iff G₂ b).mp hb
      let a : Θ₁ → ℝ := fun θ₁ ↦ b (e θ₁)
      have ha_mem : a ∈ PaperLib.SimpleGraph.stableSetPolytope G₁ := by
        refine (mem_stableSetPolytope_iff G₁ a).mpr ⟨μ.map invInd, fun θ₁ ↦ ?_⟩
        dsimp only [a]; rw [hμ (e θ₁)]
        simp_rw [toReal_pmf_map]
        have hmem_iff (J : GraphIndSet G₂) : e θ₁ ∈ J.1 ↔ θ₁ ∈ (invInd J).1 := by
          simp only [invInd, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
          exact ⟨fun h ↦ ⟨e θ₁, h, e.symm_apply_apply θ₁⟩,
            fun ⟨x, hx, h⟩ ↦ by rw [← h, e.apply_symm_apply]; exact hx⟩
        simp_rw [hmem_iff]
        rw [← Finset.sum_fiberwise Finset.univ invInd
          (fun J ↦ (μ J).toReal * if θ₁ ∈ (invInd J).1 then 1 else 0)]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [(Finset.mem_filter.mp hJ).2]
      have hapos (θ₁ : Θ₁) (hθ₁ : θ₁ ∈ q.support) : 0 < a θ₁ := by
        refine hbpos (e θ₁) ?_
        rw [PMF.mem_support_iff] at hθ₁ ⊢
        rw [PMF.map_apply]
        intro h0
        have hle : q θ₁ ≤ ∑' x, if e θ₁ = e x then q x else 0 := by
          have : (if e θ₁ = e θ₁ then q θ₁ else 0) ≤
              ∑' x : Θ₁, if e θ₁ = e x then q x else 0 :=
            le_tsum (f := fun x : Θ₁ ↦ if e θ₁ = e x then q x else 0) θ₁
          simpa only [↓reduceIte] using this
        rw [h0, le_zero_iff] at hle
        exact hθ₁ hle
      refine ⟨a, ha_mem, hapos, ?_⟩
      rw [← Equiv.sum_comp e.toEquiv fun θ₂ ↦ ((q.map e) θ₂).toReal * Real.logb 2 (1 / b θ₂)]
      refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
      have hmap_eq : (q.map e (e θ₁)).toReal = (q θ₁).toReal := by
        rw [toReal_pmf_map]
        have hfil : Finset.univ.filter (fun y : Θ₁ ↦ e y = e θ₁) = {θ₁} := by
          ext y; simp [e.injective.eq_iff]
        rw [hfil, Finset.sum_singleton]
      simp only [RelIso.coe_fn_toEquiv]; dsimp only [a]; rw [hmap_eq]
    · rintro ⟨a, ha, hapos, rfl⟩
      obtain ⟨μ, hμ⟩ := (mem_stableSetPolytope_iff G₁ a).mp ha
      let b : Θ₂ → ℝ := fun θ₂ ↦ a (e.symm θ₂)
      have hb_mem : b ∈ PaperLib.SimpleGraph.stableSetPolytope G₂ := by
        refine (mem_stableSetPolytope_iff G₂ b).mpr ⟨μ.map mapInd, fun θ₂ ↦ ?_⟩
        dsimp only [b]; rw [hμ (e.symm θ₂)]
        simp_rw [toReal_pmf_map]
        have hmem_iff (I : GraphIndSet G₁) : e.symm θ₂ ∈ I.1 ↔ θ₂ ∈ (mapInd I).1 := by
          simp only [mapInd, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
          exact ⟨fun h ↦ ⟨e.symm θ₂, h, e.apply_symm_apply θ₂⟩,
            fun ⟨x, hx, h⟩ ↦ by rw [← h, e.symm_apply_apply]; exact hx⟩
        simp_rw [hmem_iff]
        rw [← Finset.sum_fiberwise Finset.univ mapInd
          (fun I ↦ (μ I).toReal * if θ₂ ∈ (mapInd I).1 then 1 else 0)]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [(Finset.mem_filter.mp hI).2]
      have hbpos (θ₂ : Θ₂) (hθ₂ : θ₂ ∈ (q.map e).support) : 0 < b θ₂ := by
        refine hapos (e.symm θ₂) ?_
        rw [PMF.mem_support_iff] at hθ₂ ⊢
        intro h0; apply hθ₂; rw [PMF.map_apply, tsum_eq_zero_iff]
        intro θ₁
        by_cases h : θ₂ = e θ₁
        · subst h; simp [e.symm_apply_apply] at h0; simp [h0]
        · simp [h]
      refine ⟨b, hb_mem, hbpos, ?_⟩
      rw [← Equiv.sum_comp e.toEquiv fun θ₂ ↦ ((q.map e) θ₂).toReal * Real.logb 2 (1 / b θ₂)]
      refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
      have hmap_eq : (q.map e (e θ₁)).toReal = (q θ₁).toReal := by
        rw [toReal_pmf_map]
        have hfil : Finset.univ.filter (fun y : Θ₁ ↦ e y = e θ₁) = {θ₁} := by
          ext y; simp [e.injective.eq_iff]
        rw [hfil, Finset.sum_singleton]
      simp only [RelIso.coe_fn_toEquiv]; dsimp only [b]; rw [hmap_eq, e.symm_apply_apply]
  rw [kornerEntropy_def, kornerEntropy_def, hset]

private noncomputable def pickIndSet {Θ : Type*} (G : SimpleGraph Θ)
    (L : ListCand (GraphIndSet G) 0) : GraphIndSet G := by
  classical exact if h : ∃ I : GraphIndSet G, L.val = {I} then h.choose else GraphIndSet.empty G

private lemma pickIndSet_singleton {Θ : Type*} (G : SimpleGraph Θ)
    (I : GraphIndSet G) :
    pickIndSet G ⟨{I}, by simp⟩ = I := by
  classical
  have h : ∃ J : GraphIndSet G, ({I} : Finset (GraphIndSet G)) = {J} := ⟨I, rfl⟩
  simp only [pickIndSet, h, ↓reduceDIte]
  exact (Finset.singleton_inj.mp h.choose_spec).symm

private lemma cov_graphIndAcc_eq_pick {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ)
    (θ : Θ) (L : ListCand (GraphIndSet G) 0) :
    cov (graphIndAcc G) θ L.val = if θ ∈ (pickIndSet G L).1 then 1 else 0 := by
  rcases listCand_zero_eq_empty_or_singleton L with h0 | ⟨I, hI⟩
  · have hno : ¬ ∃ J : GraphIndSet G, L.val = {J} := by
      rintro ⟨J, hJ⟩; rw [h0] at hJ; exact Finset.singleton_ne_empty J hJ.symm
    have hpick : pickIndSet G L = GraphIndSet.empty G := by simp [pickIndSet, hno]
    rw [h0, cov_empty, hpick, GraphIndSet.empty_val]; simp
  · have hL : L = ⟨{I}, by simp⟩ := ListCand.ext hI
    rw [hL, pickIndSet_singleton, cov_singleton, graphIndAcc_def]
    by_cases hmem : θ ∈ I.1 <;> simp [hmem]

/-- Positive coverage vectors at `n = 0` coincide with positive vectors in
`PaperLib.SimpleGraph.stableSetPolytope G`. -/
theorem covPolytopePos_graphIndAcc_eq {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) :
    covPolytopePos (graphIndAcc G) 0 =
      {a : Θ → ℝ | a ∈ PaperLib.SimpleGraph.stableSetPolytope G ∧ ∀ θ : Θ, 0 < a θ} := by
  ext a
  rw [mem_covPolytopePos_iff, Set.mem_ofPred_eq, and_comm (a := ∀ θ, 0 < a θ)]
  refine and_congr_left fun _ ↦ ?_
  rw [mem_stableSetPolytope_iff]
  constructor
  · rintro ⟨μ, rfl⟩
    refine ⟨μ.map (pickIndSet G), fun θ ↦ ?_⟩
    rw [covVec_def]
    simp_rw [toReal_pmf_map]
    rw [← Finset.sum_fiberwise Finset.univ (pickIndSet G)
      (fun L ↦ (μ L).toReal * cov (graphIndAcc G) θ L.val)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [cov_graphIndAcc_eq_pick, (Finset.mem_filter.mp hL).2]
  · rintro ⟨π, ha⟩
    let inj : GraphIndSet G → ListCand (GraphIndSet G) 0 := fun I ↦ ⟨{I}, by simp⟩
    have hinj : Function.Injective inj := fun I J h ↦
      Finset.singleton_injective (congrArg ListCand.val h)
    refine ⟨π.map inj, funext fun θ ↦ ?_⟩
    rw [ha θ, covVec_def]
    simp_rw [toReal_pmf_map]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := inj)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun I ↦ (π I).toReal * if θ ∈ I.1 then 1 else 0)]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    by_cases hL : ∃ I : GraphIndSet G, inj I = L
    · obtain ⟨I, rfl⟩ := hL
      have hfil : Finset.univ.filter (inj · = inj I) = {I} := by
        ext J; simp [hinj.eq_iff]
      rw [hfil, Finset.sum_singleton, cov_singleton, graphIndAcc_def]
      by_cases hmem : θ ∈ I.1 <;> simp [hmem]
    · push Not at hL
      have hfil : Finset.univ.filter (inj · = L) = ∅ := by
        ext J; simp [hL J]
      simp [hfil]

/-- Equivalence with the coverage-polytope characterization under full-support prior. -/
theorem kornerEntropy_eq_cor12_of_fullSupport {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0) :
    Rn (graphIndAcc G) 0 q 1 = kornerEntropy G q := by
  have hpoly := (cor12_polytope (graphIndAcc G) 0 q hq (graphIndAcc_exists G)).csInf_eq
  rw [← hpoly, kornerEntropy_def, covPolytopePos_graphIndAcc_eq]
  congr 1; ext x
  simp [PMF.mem_support_iff, hq, and_assoc]

/-- For general acceptance given by graph independent sets at `n = 0` and zero error,
$\mathcal{R}_0(q, 1) = H_{\mathrm{K}}(G, q)$ for every prior `q : PMF Θ`. -/
theorem Rn_zero_eq_kornerEntropy {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) :
    Rn (graphIndAcc G) 0 q 1 = kornerEntropy G q := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · have hne : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
      exact ⟨_, _, unif_singleton_mem_stableSetPolytope G, fun _ _ ↦ by positivity, rfl⟩
    · rintro _ ⟨a, ha_stab, hapos, rfl⟩
      obtain ⟨π, hπ⟩ := (mem_stableSetPolytope_iff G a).mp ha_stab
      let inj : GraphIndSet G → ListCand (GraphIndSet G) 0 := fun I ↦ ⟨{I}, by simp⟩
      let μ : PMF (ListCand (GraphIndSet G) 0) := π.map inj
      have hcov_a (θ : Θ) : covVec (graphIndAcc G) 0 μ θ = a θ := by
        rw [covVec_def, hπ θ]
        dsimp only [μ]
        simp_rw [toReal_pmf_map]
        have hinj : Function.Injective inj := fun I J h ↦
          Finset.singleton_injective (congrArg ListCand.val h)
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := inj)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun I ↦ (π I).toReal * if θ ∈ I.1 then 1 else 0)]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        by_cases hL : ∃ I : GraphIndSet G, inj I = L
        · obtain ⟨I, rfl⟩ := hL
          have hfil : Finset.univ.filter (inj · = inj I) = {I} := by
            ext J; simp [hinj.eq_iff]
          rw [hfil, Finset.sum_singleton, cov_singleton, graphIndAcc_def]
          by_cases hmem : θ ∈ I.1 <;> simp [hmem]
        · push Not at hL
          have hfil : Finset.univ.filter (inj · = L) = ∅ := by
            ext J; simp [hL J]
          simp [hfil]
      let W : DiscreteChannel Θ (ListCand (GraphIndSet G) 0) := fun θ ↦
        if hθ : θ ∈ q.support then
          PMF.ofFintype
            (fun L ↦ ENNReal.ofReal ((μ L).toReal * cov (graphIndAcc G) θ L.val / a θ))
            (by
              rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ div_nonneg
                  (mul_nonneg ENNReal.toReal_nonneg (cov_nonneg _ _ _)) (hapos θ hθ).le,
                ← Finset.sum_div, ← covVec_def, hcov_a θ, div_self (hapos θ hθ).ne',
                ENNReal.ofReal_one])
        else PMF.pure (inj (GraphIndSet.single G θ))
      have hW_toReal {θ : Θ} (hθ : θ ∈ q.support) (L : ListCand (GraphIndSet G) 0) :
          (W θ L).toReal = (μ L).toReal * cov (graphIndAcc G) θ L.val / a θ := by
        dsimp only [W]
        rw [dite_eq_left hθ, PMF.ofFintype_apply, ENNReal.toReal_ofReal
          (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (cov_nonneg _ _ _)) (hapos θ hθ).le)]
      have hW_cov : 1 ≤ listCov (graphIndAcc G) q W := by
        rw [listCov_def]
        have hrow (θ : Θ) : ∑ L : ListCand (GraphIndSet G) 0,
            (q θ).toReal * (W θ L).toReal * cov (graphIndAcc G) θ L.val = (q θ).toReal := by
          by_cases hθ : θ ∈ q.support
          · have hsq (L : ListCand (GraphIndSet G) 0) :
                cov (graphIndAcc G) θ L.val ^ 2 = cov (graphIndAcc G) θ L.val := by
              rw [cov_def]; split_ifs <;> simp
            have heq : ∑ L : ListCand (GraphIndSet G) 0,
                (q θ).toReal * (W θ L).toReal * cov (graphIndAcc G) θ L.val =
                (q θ).toReal / a θ * covVec (graphIndAcc G) 0 μ θ := by
              rw [covVec_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun L _ ↦ ?_
              rw [hW_toReal hθ L]
              calc (q θ).toReal * ((μ L).toReal * cov (graphIndAcc G) θ L.val / a θ) *
                    cov (graphIndAcc G) θ L.val
                  = (q θ).toReal / a θ * ((μ L).toReal * cov (graphIndAcc G) θ L.val ^ 2) := by
                    ring
                _ = (q θ).toReal / a θ * ((μ L).toReal * cov (graphIndAcc G) θ L.val) := by
                    rw [hsq L]
            rw [hcov_a θ] at heq
            exact heq.trans (div_mul_cancel₀ _ (hapos θ hθ).ne')
          · have hq0 : q θ = 0 := (q.apply_eq_zero_iff θ).mpr hθ
            simp [hq0]
        simp_rw [hrow, q.sum_toReal_eq_one, le_rfl]
      have hsupp : (channelOutputPMF q W).support ⊆ μ.support := fun L hL ↦ by
        by_contra hnot
        have hμ0 : (μ L).toReal = 0 := by simp [(μ.apply_eq_zero_iff L).mpr hnot]
        exact (toReal_pos_of_ne_zero ((PMF.mem_support_iff _ _).mp hL)).ne' (by
          rw [toReal_channelOutputPMF_apply]
          refine Finset.sum_eq_zero fun θ _ ↦ ?_
          by_cases hθ : θ ∈ q.support
          · simp [hW_toReal hθ L, hμ0]
          · simp [(q.apply_eq_zero_iff θ).mpr hθ])
      refine (Rn_le_of_le_listCov (graphIndAcc G) 0 q hW_cov).trans ?_
      refine ((channelMutualInfo_isLeast q W).2 ⟨μ, hsupp, rfl⟩).trans_eq ?_
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ q.support
      · rw [klPMF_eq_sum]
        congr 1
        have hpt (L : ListCand (GraphIndSet G) 0) :
            (W θ L).toReal * Real.logb 2 ((W θ L).toReal / (μ L).toReal) =
              (W θ L).toReal * Real.logb 2 (1 / a θ) := by
          by_cases hW0 : (W θ L).toReal = 0
          · simp [hW0]
          · have hμ0 : (μ L).toReal ≠ 0 := fun h0 ↦
              hW0 (by simp [hW_toReal hθ L, h0])
            have hcov1 : cov (graphIndAcc G) θ L.val = 1 := by
              rw [cov_def]; split_ifs with hc
              · rfl
              · exact (hW0 (by simp [hW_toReal hθ L, cov_of_not_covers hc])).elim
            rw [hW_toReal hθ L, hcov1, mul_one, div_div_cancel_left₀ hμ0, one_div]
        simp_rw [hpt, ← Finset.sum_mul, (W θ).sum_toReal_eq_one, one_mul]
      · simp [(q.apply_eq_zero_iff θ).mpr hθ]
  · obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained (graphIndAcc G) 0 q (graphIndAcc_exists G) le_rfl
    let μ : PMF (ListCand (GraphIndSet G) 0) := channelOutputPMF q W
    let a : Θ → ℝ := covVec (graphIndAcc G) 0 μ
    have ha_stab : a ∈ PaperLib.SimpleGraph.stableSetPolytope G := by
      refine (mem_stableSetPolytope_iff G a).mpr ⟨μ.map (pickIndSet G), fun θ ↦ ?_⟩
      change covVec (graphIndAcc G) 0 μ θ = _
      rw [covVec_def]
      simp_rw [toReal_pmf_map]
      rw [← Finset.sum_fiberwise Finset.univ (pickIndSet G)
        (fun L ↦ (μ L).toReal * cov (graphIndAcc G) θ L.val)]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rw [cov_graphIndAcc_eq_pick, (Finset.mem_filter.mp hL).2]
    have hW_ones (θ : Θ) (hqθ : 0 < (q θ).toReal) (L : ListCand (GraphIndSet G) 0)
        (hWL : (W θ L).toReal ≠ 0) : cov (graphIndAcc G) θ L.val = 1 := by
      have hdiff : ∑ θ' : Θ, ∑ L' : ListCand (GraphIndSet G) 0,
          (q θ').toReal * (W θ' L').toReal * (1 - cov (graphIndAcc G) θ' L'.val) = 0 := by
        have hsum1 : ∑ θ' : Θ, ∑ L' : ListCand (GraphIndSet G) 0,
            (q θ').toReal * (W θ' L').toReal = 1 := by
          simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, q.sum_toReal_eq_one]
        have hcov1 : listCov (graphIndAcc G) q W = 1 :=
          le_antisymm (listCov_le_one (graphIndAcc G) q W) hW_cov
        rw [listCov_def] at hcov1
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, hcov1, sub_self]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦ Finset.sum_nonneg fun L' _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (sub_nonneg.mpr (cov_le_one (graphIndAcc G) θ' L'.val))).mp hdiff
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun L' _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (sub_nonneg.mpr (cov_le_one (graphIndAcc G) θ L'.val))).mp
        (hall0 θ (Finset.mem_univ θ)) L (Finset.mem_univ L)
      linarith [(mul_eq_zero.mp ht).resolve_left (mul_ne_zero hqθ.ne' hWL)]
    have hμ_pos_of {θ : Θ} {L : ListCand (GraphIndSet G) 0}
        (hqθ : 0 < (q θ).toReal) (hWL : (W θ L).toReal ≠ 0) : 0 < (μ L).toReal := by
      change 0 < (channelOutputPMF q W L).toReal
      rw [toReal_channelOutputPMF_apply]
      exact lt_of_lt_of_le (mul_pos hqθ (lt_of_le_of_ne ENNReal.toReal_nonneg hWL.symm))
        (Finset.single_le_sum (f := fun θ' ↦ (q θ').toReal * (W θ' L).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ θ))
    have hapos (θ : Θ) (hθ : θ ∈ q.support) : 0 < a θ := by
      have hqθ : 0 < (q θ).toReal := toReal_pos_of_ne_zero ((q.mem_support_iff θ).mp hθ)
      obtain ⟨L₀, hL₀⟩ : ∃ L : ListCand (GraphIndSet G) 0, (W θ L).toReal ≠ 0 := by
        by_contra h; push Not at h
        linarith [(W θ).sum_toReal_eq_one,
          Finset.sum_eq_zero (s := (Finset.univ : Finset (ListCand (GraphIndSet G) 0))) fun L _ ↦
            h L]
      change 0 < covVec (graphIndAcc G) 0 μ θ
      rw [covVec_def]
      exact lt_of_lt_of_le
        (by rw [hW_ones θ hqθ L₀ hL₀, mul_one]; exact hμ_pos_of hqθ hL₀)
        (Finset.single_le_sum (fun L _ ↦
          mul_nonneg ENNReal.toReal_nonneg (cov_nonneg (graphIndAcc G) θ L.val))
          (Finset.mem_univ L₀))
    refine (kornerEntropy_le_of_mem G q ha_stab hapos).trans ?_
    rw [← hW_I, channelMutualInfo_eq_sum]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hqθ
    · simp [← hq0]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let Sθ : Finset (ListCand (GraphIndSet G) 0) :=
        Finset.univ.filter fun L ↦ cov (graphIndAcc G) θ L.val = 1
      have hsum_W : ∑ L ∈ Sθ, (W θ L).toReal = 1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
          by_contra h0
          exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h0⟩)).trans
          (W θ).sum_toReal_eq_one
      have hsum_μ : ∑ L ∈ Sθ, (μ L).toReal = a θ := by
        change ∑ L ∈ Sθ, (μ L).toReal = covVec (graphIndAcc G) 0 μ θ
        rw [covVec_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [cov_def]; split_ifs <;> simp_all
      have hlog := log_sum_le_bits Sθ (fun L ↦ (W θ L).toReal) (fun L ↦ (μ L).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
        fun L _ hWL ↦ (hμ_pos_of hqθ hWL).ne'
      rw [hsum_W, hsum_μ, one_mul] at hlog
      exact hlog.trans_eq <| Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
        by_contra h; simp only [mul_eq_zero, not_or] at h
        exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h.1⟩)

/-- `kornerEntropy` attains its minimum for every finite prior `q : PMF Θ`. -/
theorem kornerEntropy_isLeast {Θ : Type*} [Fintype Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) :
    IsLeast
      {x : ℝ | ∃ a ∈ PaperLib.SimpleGraph.stableSetPolytope G, (∀ θ ∈ q.support, 0 < a θ) ∧
        x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)}
      (kornerEntropy G q) := by
  classical
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained (graphIndAcc G) 0 q (graphIndAcc_exists G) le_rfl
  let μ : PMF (ListCand (GraphIndSet G) 0) := channelOutputPMF q W
  let a : Θ → ℝ := covVec (graphIndAcc G) 0 μ
  have ha_stab : a ∈ PaperLib.SimpleGraph.stableSetPolytope G := by
    refine (mem_stableSetPolytope_iff G a).mpr ⟨μ.map (pickIndSet G), fun θ ↦ ?_⟩
    change covVec (graphIndAcc G) 0 μ θ = _
    rw [covVec_def]; simp_rw [toReal_pmf_map]
    rw [← Finset.sum_fiberwise Finset.univ (pickIndSet G)
      (fun L ↦ (μ L).toReal * cov (graphIndAcc G) θ L.val)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [cov_graphIndAcc_eq_pick, (Finset.mem_filter.mp hL).2]
  have hW_ones (θ : Θ) (hqθ : 0 < (q θ).toReal) (L : ListCand (GraphIndSet G) 0)
      (hWL : (W θ L).toReal ≠ 0) : cov (graphIndAcc G) θ L.val = 1 := by
    have hdiff : ∑ θ' : Θ, ∑ L' : ListCand (GraphIndSet G) 0,
        (q θ').toReal * (W θ' L').toReal * (1 - cov (graphIndAcc G) θ' L'.val) = 0 := by
      have hsum1 : ∑ θ' : Θ, ∑ L' : ListCand (GraphIndSet G) 0,
          (q θ').toReal * (W θ' L').toReal = 1 := by
        simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, q.sum_toReal_eq_one]
      have hcov1 : listCov (graphIndAcc G) q W = 1 :=
        le_antisymm (listCov_le_one (graphIndAcc G) q W) hW_cov
      rw [listCov_def] at hcov1
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, hcov1, sub_self]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦ Finset.sum_nonneg fun L' _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr (cov_le_one (graphIndAcc G) θ' L'.val))).mp hdiff
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun L' _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr (cov_le_one (graphIndAcc G) θ L'.val))).mp
      (hall0 θ (Finset.mem_univ θ)) L (Finset.mem_univ L)
    linarith [(mul_eq_zero.mp ht).resolve_left (mul_ne_zero hqθ.ne' hWL)]
  have hμ_pos_of {θ : Θ} {L : ListCand (GraphIndSet G) 0}
      (hqθ : 0 < (q θ).toReal) (hWL : (W θ L).toReal ≠ 0) : 0 < (μ L).toReal := by
    change 0 < (channelOutputPMF q W L).toReal
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hqθ (lt_of_le_of_ne ENNReal.toReal_nonneg hWL.symm))
      (Finset.single_le_sum (f := fun θ' ↦ (q θ').toReal * (W θ' L).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ θ))
  have hapos (θ : Θ) (hθ : θ ∈ q.support) : 0 < a θ := by
    have hqθ : 0 < (q θ).toReal := toReal_pos_of_ne_zero ((q.mem_support_iff θ).mp hθ)
    obtain ⟨L₀, hL₀⟩ : ∃ L : ListCand (GraphIndSet G) 0, (W θ L).toReal ≠ 0 := by
      by_contra h; push Not at h
      linarith [(W θ).sum_toReal_eq_one,
        Finset.sum_eq_zero (s := (Finset.univ : Finset (ListCand (GraphIndSet G) 0))) fun L _ ↦ h L]
    change 0 < covVec (graphIndAcc G) 0 μ θ; rw [covVec_def]
    exact lt_of_lt_of_le (by rw [hW_ones θ hqθ L₀ hL₀, mul_one]; exact hμ_pos_of hqθ hL₀)
      (Finset.single_le_sum (fun L _ ↦
        mul_nonneg ENNReal.toReal_nonneg (cov_nonneg (graphIndAcc G) θ L.val))
        (Finset.mem_univ L₀))
  have hle : ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ) ≤ kornerEntropy G q := by
    rw [← Rn_zero_eq_kornerEntropy, ← hW_I, channelMutualInfo_eq_sum]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hqθ
    · simp [← hq0]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let Sθ : Finset (ListCand (GraphIndSet G) 0) :=
        Finset.univ.filter fun L ↦ cov (graphIndAcc G) θ L.val = 1
      have hsum_W : ∑ L ∈ Sθ, (W θ L).toReal = 1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
          by_contra h0
          exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h0⟩)).trans
          (W θ).sum_toReal_eq_one
      have hsum_μ : ∑ L ∈ Sθ, (μ L).toReal = a θ := by
        change ∑ L ∈ Sθ, (μ L).toReal = covVec (graphIndAcc G) 0 μ θ
        rw [covVec_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [cov_def]; split_ifs <;> simp_all
      have hlog := log_sum_le_bits Sθ (fun L ↦ (W θ L).toReal) (fun L ↦ (μ L).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
        fun L _ hWL ↦ (hμ_pos_of hqθ hWL).ne'
      rw [hsum_W, hsum_μ, one_mul] at hlog
      exact hlog.trans_eq <| Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
        by_contra h; simp only [mul_eq_zero, not_or] at h
        exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h.1⟩)
  have heq : kornerEntropy G q = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ) :=
    le_antisymm (kornerEntropy_le_of_mem G q ha_stab hapos) hle
  exact ⟨⟨a, ha_stab, hapos, heq⟩, fun _ ⟨a', ha', ha'pos, hx⟩ ↦
    hx ▸ kornerEntropy_le_of_mem G q ha' ha'pos⟩

end GraphEntropies

end Papers.arxiv_2610_12211

end
