module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2609_29597.DurationMin
public import Papers.arxiv_2609_29597.CompositionClosure
public import Papers.arxiv_2609_29597.EventMergeCorrectness

/-!
# Balanced Route Trees, Depot Clamp Invariance, LCA-BST, and Splice Ranking
Formalization under standard Lean axioms of balanced binary tree (BBT) route and path RTF
computation, origin depot waiting-clamp vs domain-restriction invariance, the balanced LCA-BST over
route leaves, exact move ranking via `rankSplice`, and a stepwise rounding non-associativity witness
for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and
Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
(`arXiv:2609.29597v3`).
## Main declarations
- **BBT RTF computation**: `bbtLevelStep`, `bbtLevelWork`, `chainListBreakpoints`, `buildBBTLevels`,
  `bbtLevels`, `bbtRoot`, `bbtTotalWork`, `bbtTotalBreakpoints`, `TemporalLeafList`, `bbtRoot_spec`,
  `RoutingInstance.bbtRoot_routeLeaves_spec`, `RoutingInstance.exists_routeLeafChains_and_bbtRoot`,
  `RoutingInstance.bbtRoot_path_spec`.
- **Origin depot clamp invariance**: `originDomIdentity`, `originWaitClamp`,
  `isNDCPWLF_originWaitClamp`, `isAnchoredTemporal_originWaitClamp`,
  `comp_originWaitClamp_ne_comp_originDomIdentity`, `minDurationPFun_comp_originWaitClamp_eq`,
  `dispatchTimePFun_comp_originWaitClamp_eq`.
- **Balanced LCA-BST**: `foldPFunRange`, `LCABST`, `buildSuffixFolds`, `buildPrefixFolds`,
  `buildLCABST`, `lcaBSTStoredCount`, `lcaBSTBuildCompositions`, `lcaPivot`, `queryLCABST`,
  `queryLCABST_compositions_le_one`, `queryLCABST_compositions_eq_zero_of_pivot`,
  `lcaBSTStoredCount_le`, `lcaBSTBuildCompositions_le`, `representsChain_queryLCABST`.
- **Splice evaluation and stepwise rounding discrepancy**: `spliceCustomers`, `spliceEvalChain`,
  `rankSplice`, `RoutingInstance.canonOriginChain`, `RoutingInstance.canonBridge`,
  `RoutingInstance.rankSplice`, `RoutingInstance.rankSplice_eq_top_iff`,
  `RoutingInstance.rankSplice_eq_routeMinDuration`, `stepwise_rounding_nonassociativity_witness`.
## Source correspondence
- `main.tex` (`arXiv:2609.29597v3`): `theorem:comp_of_rrtf`
  (`subsec:taxonomy`, `app:taxonomy`), `subsec:kayros-folding`, and `algo:splice`
  (`app:solver-splice`).
## Formalization Notes
None.
-/

@[expose] public section

open Filter Set
namespace Papers.arxiv_2609_29597
private lemma dom_res (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

/-! ### 1. Balanced Binary Tree (BBT) Route and Path RTF Calculation -/
/-- Bottom-up pairwise composition step for a BBT level over inner-to-outer breakpoint chains. -/
noncomputable def bbtLevelStep : List (List (ℝ × ℝ)) → List (List (ℝ × ℝ))
  | [] => []
  | [β] => [β]
  | β₁ :: β₂ :: rest => composeChain β₂ β₁ :: bbtLevelStep rest
/-- Total number of `composeChain` merge events performed during one `bbtLevelStep`. -/
noncomputable def bbtLevelWork : List (List (ℝ × ℝ)) → ℕ
  | [] | [_] => 0
  | β₁ :: β₂ :: rest => composeEventCount β₂ β₁ + bbtLevelWork rest
/-- Total number of stored breakpoints across a list of breakpoint chains. -/
def chainListBreakpoints (ls : List (List (ℝ × ℝ))) : ℕ := (ls.map List.length).sum
/-- Iterates `bbtLevelStep` `k` times, recording all `k + 1` levels from leaves to root. -/
noncomputable def buildBBTLevels : ℕ → List (List (ℝ × ℝ)) → List (List (List (ℝ × ℝ)))
  | 0, ls => [ls]
  | k + 1, ls => ls :: buildBBTLevels k (bbtLevelStep ls)
/-- All `Nat.clog 2 leaves.length + 1` BBT levels from leaves up to the root level. -/
noncomputable def bbtLevels (leaves : List (List (ℝ × ℝ))) : List (List (List (ℝ × ℝ))) :=
  buildBBTLevels (Nat.clog 2 leaves.length) leaves
private lemma buildBBTLevels_ne_nil (k : ℕ) (ls : List (List (ℝ × ℝ))) :
    buildBBTLevels k ls ≠ [] := by cases k <;> simp [buildBBTLevels]
private lemma length_buildBBTLevels (k : ℕ) (ls : List (List (ℝ × ℝ))) :
    (buildBBTLevels k ls).length = k + 1 := by
  induction k generalizing ls with | zero => rfl | succ k ih => simp [buildBBTLevels, ih]
/-- The root breakpoint chain of the balanced binary tree built over `leaves`. -/
noncomputable def bbtRoot (leaves : List (List (ℝ × ℝ))) : List (ℝ × ℝ) :=
  ((buildBBTLevels (Nat.clog 2 leaves.length) leaves).getLast?.getD []).head?.getD []
/-- Total `composeChain` sweep events across all composing levels of the BBT. -/
noncomputable def bbtTotalWork (leaves : List (List (ℝ × ℝ))) : ℕ :=
  ((bbtLevels leaves).dropLast.map bbtLevelWork).sum
/-- Total breakpoints stored across all `Nat.clog 2 leaves.length + 1` levels of the BBT. -/
noncomputable def bbtTotalBreakpoints (leaves : List (List (ℝ × ℝ))) : ℕ :=
  ((bbtLevels leaves).map chainListBreakpoints).sum
/-- Temporal leaf-list invariant at anchor `a`: non-empty list of valid breakpoint chains whose
head is `IsInnerTemporal a` and whose tail consists of `IsAnchoredTemporal a` maps. -/
def TemporalLeafList (a : ℝ) (ls : List (List (ℝ × ℝ))) : Prop :=
  ∃ hne : ls ≠ [], (∀ β ∈ ls, IsBreakpointChain β) ∧
    IsInnerTemporal a (selectedFun (ls.head hne)) ∧
    ∀ β ∈ ls.tail, IsAnchoredTemporal a (selectedFun β)
private lemma foldl_comp_pFun_init (fs : List (ℝ →. ℝ)) (init : ℝ →. ℝ) :
    fs.foldl (fun acc f ↦ f.comp acc) init =
      (fs.foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)).comp init := by
  induction fs generalizing init with
  | nil => exact (PFun.id_comp init).symm
  | cons f rest ih =>
    simp only [List.foldl_cons, PFun.comp_id]; rw [ih (f.comp init), ih f, PFun.comp_assoc]
private lemma foldl_map_selectedFun (ls : List (List (ℝ × ℝ))) (init : ℝ →. ℝ) :
    ls.foldl (fun acc β ↦ (selectedFun β).comp acc) init =
      (ls.map selectedFun).foldl (fun acc f ↦ f.comp acc) init := by
  induction ls generalizing init with
  | nil => rfl
  | cons β rest ih => simp only [List.foldl_cons, List.map_cons]; exact ih _
private lemma foldl_comp_selectedFun_init (ls : List (List (ℝ × ℝ))) (init : ℝ →. ℝ) :
    ls.foldl (fun acc β ↦ (selectedFun β).comp acc) init =
      (ls.foldl (fun acc β ↦ (selectedFun β).comp acc) (PFun.id ℝ)).comp init := by
  rw [foldl_map_selectedFun, foldl_map_selectedFun, foldl_comp_pFun_init]
private lemma foldl_selectedFun_eq_map {ls : List (List (ℝ × ℝ))} (hne : ls ≠ []) :
    ls.tail.foldl (fun acc β ↦ (selectedFun β).comp acc) (selectedFun (ls.head hne)) =
      (ls.map selectedFun).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) := by
  cases ls with | nil => exact False.elim (hne rfl) | cons β₀ rest => simp [foldl_map_selectedFun]
private lemma length_bbtLevelStep (ls : List (List (ℝ × ℝ))) :
    (bbtLevelStep ls).length = (ls.length + 1) / 2 := by
  match ls with
  | [] | [_] => simp [bbtLevelStep]
  | β₁ :: β₂ :: rest =>
    rw [bbtLevelStep, List.length_cons, length_bbtLevelStep rest]
    simp only [List.length_cons]; omega
private lemma bbtLevelStep_ne_nil {ls : List (List (ℝ × ℝ))} (hne : ls ≠ []) :
    bbtLevelStep ls ≠ [] := by
  match ls with | [] => exact False.elim (hne rfl) | [_] | _ :: _ :: _ => simp [bbtLevelStep]
private lemma chainListBreakpoints_bbtLevelStep_le (ls : List (List (ℝ × ℝ))) :
    chainListBreakpoints (bbtLevelStep ls) ≤ chainListBreakpoints ls := by
  match ls with
  | [] | [_] => simp [bbtLevelStep]
  | β₁ :: β₂ :: rest =>
    have ih := chainListBreakpoints_bbtLevelStep_le rest
    simp only [bbtLevelStep, chainListBreakpoints, List.map_cons, List.sum_cons] at ih ⊢
    linarith [length_composeChain_le β₂ β₁]
private lemma bbtLevelWork_le_chainListBreakpoints (ls : List (List (ℝ × ℝ))) :
    bbtLevelWork ls ≤ chainListBreakpoints ls := by
  match ls with
  | [] | [_] => simp [bbtLevelWork]
  | β₁ :: β₂ :: rest =>
    have ih := bbtLevelWork_le_chainListBreakpoints rest
    simp only [bbtLevelWork, chainListBreakpoints, List.map_cons, List.sum_cons] at ih ⊢
    linarith [composeEventCount_le β₂ β₁]
private lemma chainListBreakpoints_le_mul {ls : List (List (ℝ × ℝ))} {B : ℕ}
    (hB : ∀ β ∈ ls, β.length ≤ B) : chainListBreakpoints ls ≤ ls.length * B := by
  induction ls with
  | nil => simp [chainListBreakpoints]
  | cons β rest ih =>
    have ihr := ih fun x hx ↦ hB x (List.mem_cons_of_mem β hx)
    simp only [chainListBreakpoints, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at ihr ⊢
    linarith [hB β List.mem_cons_self]
private lemma bbtLevelStep_anchored_tail {a : ℝ} {ls : List (List (ℝ × ℝ))}
    (hch : ∀ β ∈ ls, IsBreakpointChain β) (hanc : ∀ β ∈ ls, IsAnchoredTemporal a (selectedFun β)) :
    (∀ β ∈ bbtLevelStep ls, IsBreakpointChain β) ∧
      (∀ β ∈ bbtLevelStep ls, IsAnchoredTemporal a (selectedFun β)) ∧
      (bbtLevelStep ls).foldl (fun acc β ↦ (selectedFun β).comp acc) (PFun.id ℝ) =
        ls.foldl (fun acc β ↦ (selectedFun β).comp acc) (PFun.id ℝ) := by
  match ls with
  | [] => simp [bbtLevelStep]
  | [β] => exact ⟨by simpa [bbtLevelStep] using hch, by simpa [bbtLevelStep] using hanc, rfl⟩
  | β₁ :: β₂ :: rest =>
    have hch₁ := hch β₁ List.mem_cons_self
    have hch₂ := hch β₂ (List.mem_cons_of_mem β₁ List.mem_cons_self)
    have ha₁ := hanc β₁ List.mem_cons_self
    have ha₂ := hanc β₂ (List.mem_cons_of_mem β₁ List.mem_cons_self)
    have hsel := selectedFun_composeChain hch₂ hch₁
      (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal ha₂.1 ha₁.2)
    obtain ⟨ih_ch, ih_anc, ih_fold⟩ := bbtLevelStep_anchored_tail (ls := rest)
      (fun β hβ ↦ hch β (List.mem_cons_of_mem β₁ (List.mem_cons_of_mem β₂ hβ)))
      (fun β hβ ↦ hanc β (List.mem_cons_of_mem β₁ (List.mem_cons_of_mem β₂ hβ)))
    refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_, ?_⟩
    · rcases List.mem_cons.1 hβ with rfl | hr
      · exact isBreakpointChain_composeChain hch₂ hch₁
      · exact ih_ch β hr
    · rcases List.mem_cons.1 hβ with rfl | hr
      · exact hsel ▸ isAnchoredTemporal_comp ha₂ ha₁
      · exact ih_anc β hr
    · simp only [bbtLevelStep, List.foldl_cons, PFun.comp_id]
      rw [foldl_comp_selectedFun_init, ih_fold, hsel]
      conv_rhs => rw [foldl_comp_selectedFun_init rest ((selectedFun β₂).comp (selectedFun β₁))]
private lemma bbtLevelStep_temporal_spec {a : ℝ} {ls : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a ls) : TemporalLeafList a (bbtLevelStep ls) ∧ ∀ hne : ls ≠ [],
      (bbtLevelStep ls).tail.foldl (fun acc β ↦ (selectedFun β).comp acc)
        (selectedFun ((bbtLevelStep ls).head (bbtLevelStep_ne_nil hne))) =
        ls.tail.foldl (fun acc β ↦ (selectedFun β).comp acc) (selectedFun (ls.head hne)) := by
  obtain ⟨hne, hch, hhead, htail⟩ := htl
  match ls with
  | [] => exact False.elim (hne rfl)
  | [β₀] => exact ⟨⟨by simp [bbtLevelStep], hch, hhead, htail⟩, fun _ ↦ rfl⟩
  | β₀ :: β₁ :: rest =>
    have hch₀ := hch β₀ List.mem_cons_self
    have hch₁ := hch β₁ (List.mem_cons_of_mem β₀ List.mem_cons_self)
    have ha₁ := htail β₁ List.mem_cons_self
    have hsel := selectedFun_composeChain hch₁ hch₀
      (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal ha₁.1 hhead)
    obtain ⟨ih_ch, ih_anc, ih_fold⟩ := bbtLevelStep_anchored_tail (ls := rest)
      (fun β hβ ↦ hch β (List.mem_cons_of_mem β₀ (List.mem_cons_of_mem β₁ hβ)))
      (fun β hβ ↦ htail β (List.mem_cons_of_mem β₁ hβ))
    refine ⟨⟨by simp [bbtLevelStep], fun β hβ ↦ ?_,
      hsel ▸ isInnerTemporal_comp_of_isOuterTemporal ha₁.1 hhead, ih_anc⟩, fun _ ↦ ?_⟩
    · rcases List.mem_cons.1 hβ with rfl | hr
      · exact isBreakpointChain_composeChain hch₁ hch₀
      · exact ih_ch β hr
    · simp only [bbtLevelStep, List.tail_cons, List.head_cons, List.foldl_cons]
      rw [foldl_comp_selectedFun_init, ih_fold, ← foldl_comp_selectedFun_init, hsel]
private lemma buildBBTLevels_spec {a : ℝ} (k : ℕ) (ls : List (List (ℝ × ℝ)))
    (htl : TemporalLeafList a ls) (hk : ls.length ≤ 2 ^ k) :
    let lvls := buildBBTLevels k ls
    let lastLvl := lvls.getLast (buildBBTLevels_ne_nil k ls)
    ∃ hroot_ne : lastLvl ≠ [], lastLvl.length = 1 ∧ IsBreakpointChain (lastLvl.head hroot_ne) ∧
      (∀ hne : ls ≠ [], selectedFun (lastLvl.head hroot_ne) =
        ls.tail.foldl (fun acc β ↦ (selectedFun β).comp acc) (selectedFun (ls.head hne))) ∧
      (∀ lvl ∈ lvls, chainListBreakpoints lvl ≤ chainListBreakpoints ls) ∧
      ((lvls.dropLast.map bbtLevelWork).sum ≤ k * chainListBreakpoints ls) ∧
      ((lvls.map chainListBreakpoints).sum ≤ (k + 1) * chainListBreakpoints ls) := by
  induction k generalizing ls with
  | zero =>
    obtain ⟨hne, hch, _, _⟩ := htl
    have hlen : ls.length = 1 := by
      have := List.length_pos_of_ne_nil hne; simp only [Nat.pow_zero] at hk; omega
    obtain ⟨β₀, rfl⟩ := List.length_eq_one_iff.1 hlen
    refine ⟨List.cons_ne_nil _ _, rfl, hch β₀ List.mem_cons_self, fun _ ↦ rfl, fun lvl hlvl ↦ ?_,
      by simp [buildBBTLevels], by simp [buildBBTLevels]⟩
    simp only [buildBBTLevels, List.mem_singleton] at hlvl; subst hlvl; exact le_rfl
  | succ k ih =>
    obtain ⟨htl_step, hfold_step⟩ := bbtLevelStep_temporal_spec htl
    have hlen_step : (bbtLevelStep ls).length ≤ 2 ^ k := by
      rw [length_bbtLevelStep]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    obtain ⟨hroot_ne, hlen_last, hch_root, hfold_root, hbp_lvl, hwork, htot_bp⟩ :=
      ih (bbtLevelStep ls) htl_step hlen_step
    have hlast_eq : (buildBBTLevels (k + 1) ls).getLast (buildBBTLevels_ne_nil (k + 1) ls) =
        (buildBBTLevels k (bbtLevelStep ls)).getLast (buildBBTLevels_ne_nil k (bbtLevelStep ls)) :=
      List.getLast_cons _
    have hbp_step := chainListBreakpoints_bbtLevelStep_le ls
    refine ⟨hlast_eq ▸ hroot_ne, hlast_eq ▸ hlen_last, by simpa only [hlast_eq] using hch_root,
      fun hne' ↦ ?_, fun lvl hlvl ↦ ?_, ?_, ?_⟩
    · have hhd : ((buildBBTLevels (k + 1) ls).getLast
            (buildBBTLevels_ne_nil (k + 1) ls)).head (hlast_eq ▸ hroot_ne) =
          ((buildBBTLevels k (bbtLevelStep ls)).getLast
            (buildBBTLevels_ne_nil k (bbtLevelStep ls))).head hroot_ne := by congr 1
      rw [hhd, hfold_root (bbtLevelStep_ne_nil hne'), hfold_step hne']
    · rcases List.mem_cons.1 hlvl with rfl | hrest
      · exact le_rfl
      · exact (hbp_lvl lvl hrest).trans hbp_step
    · rw [buildBBTLevels, List.dropLast_cons_of_ne_nil (buildBBTLevels_ne_nil k _),
        List.map_cons, List.sum_cons]
      have := bbtLevelWork_le_chainListBreakpoints ls; nlinarith [Nat.mul_le_mul_left k hbp_step]
    · rw [buildBBTLevels, List.map_cons, List.sum_cons]
      nlinarith [Nat.mul_le_mul_left (k + 1) hbp_step]
/-- Exactness and complexity of BBT evaluation for any non-empty temporal leaf list `leaves` with
leaf chains of length at most `B`. -/
theorem bbtRoot_spec {a : ℝ} {leaves : List (List (ℝ × ℝ))} {B : ℕ}
    (htl : TemporalLeafList a leaves) (hB : ∀ β ∈ leaves, β.length ≤ B) : ∃ hne : leaves ≠ [],
      RepresentsChain (bbtRoot leaves) (leaves.tail.foldl (fun acc β ↦ (selectedFun β).comp acc)
          (selectedFun (leaves.head hne))) ∧
      (bbtLevels leaves).length = Nat.clog 2 leaves.length + 1 ∧
      (bbtRoot leaves).length ≤ leaves.length * B ∧
      (∀ lvl ∈ bbtLevels leaves, chainListBreakpoints lvl ≤ leaves.length * B) ∧
      (∀ lvl ∈ (bbtLevels leaves).dropLast, bbtLevelWork lvl ≤ leaves.length * B) ∧
      bbtTotalWork leaves ≤ Nat.clog 2 leaves.length * (leaves.length * B) ∧
      bbtTotalBreakpoints leaves ≤ (Nat.clog 2 leaves.length + 1) * (leaves.length * B) := by
  have hne := htl.1
  let lvls := buildBBTLevels (Nat.clog 2 leaves.length) leaves
  obtain ⟨hroot_ne, hlen1, hch_root, hfold_root, hbp_lvl, hwork, htot_bp⟩ :=
    buildBBTLevels_spec (Nat.clog 2 leaves.length) leaves htl (Nat.le_pow_clog (by norm_num) _)
  obtain ⟨β, hβ⟩ := List.length_eq_one_iff.1 hlen1
  have hroot_eq : bbtRoot leaves = β := by
    change (lvls.getLast?.getD []).head?.getD [] = β
    rw [List.getLast?_eq_some_getLast (buildBBTLevels_ne_nil _ _)]; simp [hβ]
  have hcb_le := chainListBreakpoints_le_mul hB
  have h1 := hbp_lvl (lvls.getLast (buildBBTLevels_ne_nil _ _)) (List.getLast_mem _)
  rw [hβ] at h1; simp only [chainListBreakpoints, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at h1
  have hhd_eq : (lvls.getLast (buildBBTLevels_ne_nil _ _)).head hroot_ne = β := by
    rw [List.head_eq_getElem_zero]; simp only [lvls] at hβ ⊢; simp [hβ]
  refine ⟨hne, ⟨hroot_eq ▸ hhd_eq ▸ hch_root, hroot_eq ▸ hhd_eq ▸ hfold_root hne⟩,
    length_buildBBTLevels _ _, hroot_eq ▸ h1.trans hcb_le,
    fun lvl hlvl ↦ (hbp_lvl lvl hlvl).trans hcb_le, fun lvl hlvl ↦
      (bbtLevelWork_le_chainListBreakpoints lvl).trans
        ((hbp_lvl lvl (List.dropLast_subset _ hlvl)).trans hcb_le),
    hwork.trans (Nat.mul_le_mul_left _ hcb_le), htot_bp.trans (Nat.mul_le_mul_left _ hcb_le)⟩
private lemma representsChain_singleton_pt {x y : ℝ} {f : ℝ →. ℝ}
    (hdom : f.Dom = Set.Icc x x) (hval : evalTotal f x = y) : RepresentsChain [(x, y)] f := by
  refine ⟨isBreakpointChain_singleton _, ext_dom_evalTotal.2
    ⟨by rw [dom_selectedFun_of_ne_nil (by simp), hdom]; rfl, fun t ht ↦ ?_⟩⟩
  have htx : t = x := by rw [dom_selectedFun_of_ne_nil (by simp)] at ht; exact le_antisymm ht.2 ht.1
  subst htx; simpa [hval] using evalTotal_selectedFun_head (isBreakpointChain_singleton _) (by simp)
private lemma representsChain_pair_res {p q : ℝ × ℝ} (hlt : p.1 < q.1) (hle : p.2 ≤ q.2) :
    RepresentsChain [p, q] (PFun.res (linearInterp p q) (Set.Icc p.1 q.1)) := by
  have hch : IsBreakpointChain [p, q] := isBreakpointChain_iff.2
    (List.isChain_pair.2 ⟨hlt.le, hle, fun h ↦ hlt.ne (congrArg Prod.fst h)⟩)
  refine ⟨hch, ext_dom_evalTotal.2
    ⟨by rw [dom_selectedFun_of_ne_nil (by simp), dom_res]; rfl, fun t ht ↦ ?_⟩⟩
  have htI : t ∈ Set.Icc p.1 q.1 := by rwa [dom_selectedFun_of_ne_nil (by simp)] at ht
  rw [evalTotal_res htI]
  rcases eq_or_lt_of_le htI.1 with rfl | hgt
  · simpa [linearInterp_self_left] using evalTotal_selectedFun_head hch (by simp)
  · rcases eq_or_lt_of_le htI.2 with rfl | hlt'
    · rw [evalTotal_selectedFun_at_first hch (β₁ := [p]) (β₂ := []) rfl (by simp [hgt]),
        linearInterp_self_right hlt.ne]
    · exact evalTotal_selectedFun_between hch (β₁ := []) (β₂ := []) rfl ⟨hgt, hlt'⟩
private lemma exists_chain_clampShift (lo hi c s : ℝ) :
    ∃ β, RepresentsChain β (PFun.res (fun t ↦ max t c + s) (Set.Icc lo hi)) ∧
      HasNoVerticalRun β ∧ β.length ≤ 3 := by
  let g := PFun.res (fun t ↦ max t c + s) (Set.Icc lo hi)
  have hg_dom : g.Dom = Set.Icc lo hi := dom_res _ _
  rcases lt_trichotomy lo hi with hlt | rfl | hgt
  · by_cases hc_lo : c ≤ lo
    · have hp := representsChain_pair_res (p := (lo, lo + s)) (q := (hi, hi + s)) hlt (by linarith)
      refine ⟨[(lo, lo + s), (hi, hi + s)], ⟨hp.1, hp.2.trans (ext_dom_evalTotal.2
        ⟨by rw [dom_res, hg_dom], fun t ht ↦ ?_⟩)⟩,
        hasNoVerticalRun_iff.2 (List.pairwise_pair.2 hlt), by simp⟩
      have htI : t ∈ Set.Icc lo hi := by rwa [dom_res] at ht
      rw [evalTotal_res htI, evalTotal_res htI, max_eq_left (hc_lo.trans htI.1), linearInterp_def]
      dsimp only; have : hi - lo ≠ 0 := sub_ne_zero.2 hlt.ne'; field_simp; ring
    · by_cases hc_hi : hi ≤ c
      · have hp := representsChain_pair_res (p := (lo, c + s)) (q := (hi, c + s)) hlt le_rfl
        refine ⟨[(lo, c + s), (hi, c + s)], ⟨hp.1, hp.2.trans (ext_dom_evalTotal.2
          ⟨by rw [dom_res, hg_dom], fun t ht ↦ ?_⟩)⟩,
          hasNoVerticalRun_iff.2 (List.pairwise_pair.2 hlt), by simp⟩
        have htI : t ∈ Set.Icc lo hi := by rwa [dom_res] at ht
        rw [evalTotal_res htI, evalTotal_res htI, max_eq_right (htI.2.trans hc_hi),
          linearInterp_def]; dsimp only; ring
      · have h1 : lo < c := lt_of_not_ge hc_lo; have h2 : c < hi := lt_of_not_ge hc_hi
        let β := [(lo, c + s), (c, c + s), (hi, hi + s)]
        have hβ : IsBreakpointChain β := isBreakpointChain_iff.2 (List.isChain_cons_cons.2
          ⟨⟨h1.le, le_rfl, fun h ↦ h1.ne (congrArg Prod.fst h)⟩,
           List.isChain_pair.2 ⟨h2.le, by linarith, fun h ↦ h2.ne (congrArg Prod.fst h)⟩⟩)
        refine ⟨β, ⟨hβ, ext_dom_evalTotal.2
          ⟨by rw [dom_selectedFun_of_ne_nil (by simp [β]), hg_dom]; rfl, fun t ht ↦ ?_⟩⟩,
          hasNoVerticalRun_iff.2 (by simp [β, h1, h2, h1.trans h2]), by simp [β]⟩
        have htI : t ∈ Set.Icc lo hi := by rwa [dom_selectedFun_of_ne_nil (by simp [β])] at ht
        rw [evalTotal_res htI]
        rcases eq_or_lt_of_le htI.1 with rfl | hgt_lo
        · rw [max_eq_right h1.le]; simpa [β] using evalTotal_selectedFun_head hβ (by simp [β])
        · rcases lt_trichotomy t c with htc | htc_eq | hct
          · rw [max_eq_right htc.le, evalTotal_selectedFun_between hβ (β₁ := [])
              (β₂ := [(hi, hi + s)]) rfl ⟨hgt_lo, htc⟩, linearInterp_def]; dsimp only; ring
          · rw [htc_eq, max_self]
            exact evalTotal_selectedFun_at_first hβ (β₁ := [(lo, c + s)]) (β₂ := [(hi, hi + s)])
              rfl (fun r hr ↦ by rcases List.mem_cons.1 hr with rfl | h' <;> simp_all)
          · rcases eq_or_lt_of_le htI.2 with rfl | htl_hi
            · rw [max_eq_left h2.le]
              exact evalTotal_selectedFun_at_first hβ (β₁ := [(lo, c + s), (c, c + s)]) (β₂ := [])
                rfl (fun r hr ↦ by rcases List.mem_cons.1 hr with rfl | hr' <;> simp_all)
            · rw [max_eq_left hct.le, evalTotal_selectedFun_between hβ (β₁ := [(lo, c + s)])
                (β₂ := []) rfl ⟨hct, htl_hi⟩, linearInterp_def]; dsimp only
              have : hi - c ≠ 0 := sub_ne_zero.2 h2.ne'; field_simp; ring
  · exact ⟨[(lo, max lo c + s)], representsChain_singleton_pt hg_dom
      (evalTotal_res ⟨le_rfl, le_rfl⟩), hasNoVerticalRun_singleton _, by simp⟩
  · refine ⟨[], ⟨isBreakpointChain_nil, ?_⟩, hasNoVerticalRun_nil, by simp⟩
    rw [selectedFun_nil]
    exact (eq_emptyPFun_iff_dom_eq_empty.2 (by rw [hg_dom, Set.Icc_eq_empty_of_lt hgt])).symm
private lemma exists_chain_idOn_Icc (a u : ℝ) :
    ∃ β, RepresentsChain β (idOn (Set.Icc a u)) ∧ β.length ≤ 2 := by
  rcases lt_trichotomy a u with hlt | rfl | hgt
  · exact ⟨[(a, a), (u, u)], selectedFun_pair_id hlt, by simp⟩
  · exact ⟨[(a, a)], representsChain_singleton_pt (dom_idOn _) (evalTotal_idOn ⟨le_rfl, le_rfl⟩),
      by simp⟩
  · refine ⟨[], ⟨isBreakpointChain_nil, ?_⟩, by simp⟩
    rw [selectedFun_nil, Set.Icc_eq_empty_of_lt hgt, idOn_empty]
private lemma temporalLeafList_of_forall₂ {a : ℝ} {fs : List (ℝ →. ℝ)} (hne : fs ≠ [])
    (hhd : IsInnerTemporal a (fs.head hne)) (htail_f : ∀ f ∈ fs.tail, IsAnchoredTemporal a f)
    {ls : List (List (ℝ × ℝ))} (hrep : List.Forall₂ RepresentsChain ls fs) :
    TemporalLeafList a ls ∧ ls.map selectedFun = fs := by
  have hne_ls : ls ≠ [] := fun h ↦ hne (List.forall₂_nil_left_iff.1 (h ▸ hrep))
  have hget := (List.forall₂_iff_get.1 hrep).2
  have hmap : ls.map selectedFun = fs :=
    List.ext_getElem (by simp [hrep.length_eq]) fun k hk₁ hk₂ ↦ by
    simp only [List.getElem_map]; exact (hget k (by simpa using hk₁) hk₂).2
  have hch : ∀ β ∈ ls, IsBreakpointChain β := fun β hβ ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hβ; exact (hget k hk (hrep.length_eq ▸ hk)).1
  have hhd_eq : selectedFun (ls.head hne_ls) = fs.head hne := by
    have h0 := List.length_pos_of_ne_nil hne_ls
    rw [List.head_eq_getElem_zero hne_ls, List.head_eq_getElem_zero hne]
    exact (hget 0 h0 (hrep.length_eq ▸ h0)).2
  have htl : ∀ β ∈ ls.tail, IsAnchoredTemporal a (selectedFun β) := fun β hβ ↦ by
    obtain ⟨k, hk, hβeq⟩ := List.getElem_of_mem hβ
    have hk_ls : k + 1 < ls.length := by rw [List.length_tail] at hk; omega
    have hk_fs : k + 1 < fs.length := hrep.length_eq ▸ hk_ls
    have hβ_get : ls[k + 1]'hk_ls = β := by simpa using hβeq
    have hr := hget (k + 1) hk_ls hk_fs
    change RepresentsChain (ls[k + 1]'hk_ls) (fs[k + 1]'hk_fs) at hr
    rw [hβ_get] at hr; rw [hr.2]
    have hmem_tl : fs[k + 1]'hk_fs ∈ fs.tail := by
      have hk_tl : k < fs.tail.length := by rw [List.length_tail]; omega
      exact (show fs.tail[k]'hk_tl = fs[k + 1]'hk_fs by simp) ▸ List.getElem_mem hk_tl
    exact htail_f _ hmem_tl
  exact ⟨⟨hne_ls, hch, hhd_eq ▸ hhd, htl⟩, hmap⟩
namespace RoutingInstance
private noncomputable def arcRTFList {C : Type*} (I : RoutingInstance C) :
    List (Vertex C) → List (ℝ →. ℝ)
  | [] | [_] => []
  | u :: v :: rest => I.arcRTF u v :: arcRTFList I (v :: rest)
private lemma arcRTFList_append {C : Type*} (I : RoutingInstance C) {vs₁ vs₂ : List (Vertex C)}
    (h₁ : vs₁ ≠ []) (h₂ : vs₂ ≠ []) : arcRTFList I (vs₁ ++ vs₂) =
      arcRTFList I vs₁ ++ [I.arcRTF (vs₁.getLast h₁) (vs₂.head h₂)] ++ arcRTFList I vs₂ := by
  induction vs₁ with
  | nil => exact False.elim (h₁ rfl)
  | cons a rs ih =>
    cases rs with
    | nil => cases vs₂ with | nil => exact False.elim (h₂ rfl) | cons b bs => rfl
    | cons a' rs' =>
      have ih' := ih (List.cons_ne_nil a' rs'); simp only [List.cons_append] at ih' ⊢
      rw [arcRTFList, List.getLast_cons (List.cons_ne_nil a' rs'), ih', arcRTFList,
        List.cons_append, List.cons_append]
private lemma pathRTF_eq_foldl_arcRTFList {C : Type*} (I : RoutingInstance C)
    {vs : List (Vertex C)} (hvs : vs ≠ []) :
    I.pathRTF vs = ((arcRTFList I vs).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)).comp
      (idOn (I.pathBaseDom (vs.head hvs))) := by
  induction vs using List.reverseRecOn with
  | nil => exact False.elim (hvs rfl)
  | append_singleton p w ih =>
    cases p with
    | nil => simp [arcRTFList]
    | cons v₀ rest =>
      have hp : v₀ :: rest ≠ [] := List.cons_ne_nil _ _
      rw [I.pathRTF_append_singleton_eq_arcRTF hp w, ih hp,
        arcRTFList_append I hp (List.cons_ne_nil w []), List.head_cons]
      simp [arcRTFList, List.foldl_append, PFun.comp_assoc]
private lemma exists_chain_arcRTF {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {u v : Vertex C} (huv : (u, v) ∈ I.arcs) :
    ∃ β, RepresentsChain β (I.arcRTF u v) ∧ β.length ≤ I.bpBound + 3 := by
  obtain ⟨_, _, _, _, ⟨β_arc, hβ_arc, hlen_arc⟩⟩ :=
    (isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (u, v) huv
  have hv_ne_orig : v ≠ .orig := ((isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ huv).2.2
  have hv_chain : ∃ β_v, RepresentsChain β_v (I.vertexRTF v) ∧ β_v.length ≤ 3 := by
    cases v with
    | orig => exact False.elim (hv_ne_orig rfl)
    | dest =>
      obtain ⟨β_d, hβ_d, hlen_d⟩ := exists_chain_idOn_Icc 0 (I.latest .dest)
      exact ⟨β_d, I.vertexRTF_dest ▸ hβ_d, hlen_d.trans (by omega)⟩
    | cust c =>
      obtain ⟨β, hβ, _, hlen⟩ := exists_chain_clampShift 0 (I.latest (.cust c))
        (I.earliest (.cust c)) (I.service (.cust c))
      refine ⟨β, ⟨hβ.1, hβ.2.trans (ext_dom_evalTotal.2
        ⟨by rw [dom_res, I.dom_vertexRTF_cust], fun t ht ↦ ?_⟩)⟩, hlen⟩
      have htI : t ∈ Set.Icc 0 (I.latest (.cust c)) := by rwa [dom_res] at ht
      rw [evalTotal_res htI, I.evalTotal_vertexRTF_cust c htI]
  obtain ⟨β_v, hβ_v, hlen_v⟩ := hv_chain
  have hv_outer : IsOuterTemporal I.arcLower (I.vertexRTF v) := by
    cases v with
    | orig => exact False.elim (hv_ne_orig rfl)
    | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
    | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
  have hH := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hv_outer
    (isNDLCF_and_isAnchoredTemporal_arcATF I hI huv).2.2
  refine ⟨composeChain β_v β_arc, ?_, (length_composeChain_le β_v β_arc).trans (by omega)⟩
  rw [I.arcRTF_def]; exact representsChain_composeChain hH hβ_v hβ_arc
private lemma temporalLeafList_of_routeLeaves {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {rC : List C}
    (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {ls : List (List (ℝ × ℝ))} (hrep : List.Forall₂ RepresentsChain ls (I.routeLeaves rC)) :
    TemporalLeafList I.arcLower ls ∧ ls.map selectedFun = I.routeLeaves rC := by
  have hrl_ne : I.routeLeaves rC ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, I.length_routeLeaves]; omega
  have htax := isInnerTemporal_routeRTF_and_routeLeaves I hI hchain
  refine temporalLeafList_of_forall₂ hrl_ne ?_ (fun f hf ↦ ?_) hrep
  · rw [List.head_eq_getElem_zero hrl_ne]; simpa [routeLeaves_def] using htax.2.1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    have hk' : k + 1 < (I.routeLeaves rC).length := by rw [List.length_tail] at hk; omega
    have hfg : (I.routeLeaves rC).tail[k]'hk = I.routeLeaf rC (k + 1) := by simp [routeLeaves_def]
    rw [hfg]; exact htax.2.2 (k + 1) (by omega) (by rw [I.length_routeLeaves] at hk'; omega)
/-- Any breakpoint-chain list representing `I.routeLeaves rC` evaluates via `bbtRoot` to a chain
representing `I.routeRTF rC` within the linear breakpoint and `O(m p log_2 m)` event bounds. -/
theorem bbtRoot_routeLeaves_spec {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {rC : List C} (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {ls : List (List (ℝ × ℝ))} (hrep : List.Forall₂ RepresentsChain ls (I.routeLeaves rC))
    {B : ℕ} (hB : ∀ β ∈ ls, β.length ≤ B) : RepresentsChain (bbtRoot ls) (I.routeRTF rC) ∧
      (bbtLevels ls).length = Nat.clog 2 (rC.length + 1) + 1 ∧
      (bbtRoot ls).length ≤ (rC.length + 1) * B ∧
      (∀ lvl ∈ bbtLevels ls, chainListBreakpoints lvl ≤ (rC.length + 1) * B) ∧
      (∀ lvl ∈ (bbtLevels ls).dropLast, bbtLevelWork lvl ≤ (rC.length + 1) * B) ∧
      bbtTotalWork ls ≤ Nat.clog 2 (rC.length + 1) * ((rC.length + 1) * B) ∧
      bbtTotalBreakpoints ls ≤ (Nat.clog 2 (rC.length + 1) + 1) * ((rC.length + 1) * B) := by
  have hlen_eq : ls.length = rC.length + 1 := hrep.length_eq.trans (I.length_routeLeaves rC)
  obtain ⟨htl, hmap⟩ := temporalLeafList_of_routeLeaves I hI hchain hrep
  obtain ⟨hne, hroot_rep, hlvls, hroot_len, hbp_lvl, hwork_lvl, htot_work, htot_bp⟩ :=
    bbtRoot_spec htl hB
  have hfold_eq : ls.tail.foldl (fun acc β ↦ (selectedFun β).comp acc)
      (selectedFun (ls.head hne)) = I.routeRTF rC := by
    rw [foldl_selectedFun_eq_map hne, hmap, I.foldl_routeLeaves_eq_routeRTF rC]
  rw [hlen_eq] at hlvls hroot_len hbp_lvl hwork_lvl htot_work htot_bp
  exact ⟨hfold_eq ▸ hroot_rep, hlvls, hroot_len, hbp_lvl, hwork_lvl, htot_work, htot_bp⟩
/-- Existence of breakpoint chains representing `I.routeLeaves rC` with each leaf chain bounded in
length by `I.bpBound + 5`, instantiating BBT route RTF calculation on `I.routeRTF rC`. -/
theorem exists_routeLeafChains_and_bbtRoot {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {rC : List C} (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs)) :
    ∃ ls : List (List (ℝ × ℝ)),
      List.Forall₂ RepresentsChain ls (I.routeLeaves rC) ∧
      ls.length = rC.length + 1 ∧ (∀ β ∈ ls, β.length ≤ I.bpBound + 5) ∧
      RepresentsChain (bbtRoot ls) (I.routeRTF rC) ∧
      (bbtRoot ls).length ≤ (rC.length + 1) * (I.bpBound + 5) ∧
      bbtTotalWork ls ≤ Nat.clog 2 (rC.length + 1) * ((rC.length + 1) * (I.bpBound + 5)) ∧
      bbtTotalBreakpoints ls ≤
        (Nat.clog 2 (rC.length + 1) + 1) * ((rC.length + 1) * (I.bpBound + 5)) := by
  have hleaf_ex : ∀ k : Fin (rC.length + 1),
      ∃ β, RepresentsChain β (I.routeLeaf rC k.val) ∧ β.length ≤ I.bpBound + 5 := fun k ↦ by
    have hk_vs : k.val + 1 < (RouteVertices rC).length := by rw [length_routeVertices]; omega
    have harc := List.isChain_iff_getElem.1 hchain k.val hk_vs
    obtain ⟨β_rt, hβ_rt, hlen_rt⟩ := exists_chain_arcRTF I hI harc
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · obtain ⟨β_id, hβ_id, _⟩ := exists_chain_idOn_Icc
        (max (I.earliest .orig) I.arcLower) (min (I.latest .orig) I.arcUpper)
      have hdom_id : idOn (I.pathBaseDom .orig) =
          idOn (Set.Icc (max (I.earliest .orig) I.arcLower) (min (I.latest .orig) I.arcUpper)) := by
        rw [I.pathBaseDom_orig, I.arcDomain_def, Set.Icc_inter_Icc]
      have hbase_in : IsInnerTemporal I.arcLower (idOn (I.pathBaseDom .orig)) := by
        rw [I.pathBaseDom_orig, ← I.vertexRTF_orig]
        exact (isNDCPWLF_and_isInnerTemporal_vertexRTF_orig I).2
      have hH := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal
        (isNDLCF_and_isAnchoredTemporal_arcRTF I hI harc).2.1 hbase_in
      refine ⟨composeChain β_rt β_id, ?_, (length_composeChain_le β_rt β_id).trans (by omega)⟩
      rw [I.routeLeaf_def]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hk_vs), ite_eq_left_iff.2 fun h ↦ absurd hk0 h,
        ← PFun.comp_assoc, ← I.arcRTF_def]
      exact representsChain_composeChain hH hβ_rt (hdom_id ▸ hβ_id)
    · refine ⟨β_rt, ?_, hlen_rt.trans (by omega)⟩
      rw [I.routeLeaf_def]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hk_vs), ite_eq_right_iff.2 (by omega), ← I.arcRTF_def]
      exact hβ_rt
  choose f hf_rep hf_len using hleaf_ex
  let ls := (List.finRange (rC.length + 1)).map f
  have hfor₂ : List.Forall₂ RepresentsChain ls (I.routeLeaves rC) :=
    List.forall₂_iff_get.2 ⟨by simp [ls, routeLeaves_def], fun k hk₁ hk₂ ↦ by
      change RepresentsChain (ls[k]'hk₁) ((I.routeLeaves rC)[k]'hk₂)
      simp only [ls, routeLeaves_def, List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact hf_rep ⟨k, by simpa [ls] using hk₁⟩⟩
  have hB : ∀ β ∈ ls, β.length ≤ I.bpBound + 5 := fun β hβ ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hβ; exact hf_len k
  obtain ⟨hroot, _, hroot_len, _, _, hwork, htot⟩ := bbtRoot_routeLeaves_spec I hI hchain hfor₂ hB
  exact ⟨ls, hfor₂, hfor₂.length_eq.trans (I.length_routeLeaves rC), hB, hroot, hroot_len, hwork,
    htot⟩
private lemma length_arcRTFList {C : Type*} (I : RoutingInstance C) (vs : List (Vertex C)) :
    (arcRTFList I vs).length = vs.length - 1 := by
  induction vs with
  | nil => rfl
  | cons u rest ih => cases rest with | nil => rfl | cons v rs => simp [arcRTFList, ih]
private lemma getElem_arcRTFList {C : Type*} (I : RoutingInstance C) (vs : List (Vertex C))
    (k : ℕ) (hk : k < (arcRTFList I vs).length) : (arcRTFList I vs)[k] =
      I.arcRTF (vs[k]'(by rw [length_arcRTFList] at hk; omega))
        (vs[k + 1]'(by rw [length_arcRTFList] at hk; omega)) := by
  induction vs generalizing k with
  | nil => simp [arcRTFList] at hk
  | cons u rest ih =>
    cases rest with
    | nil => simp [arcRTFList] at hk
    | cons v rs =>
      cases k with
      | zero => rfl
      | succ k' => simp only [arcRTFList, List.length_cons] at hk ⊢; exact ih k' (by omega)
private lemma arcRTFList_eq_finRange {C : Type*} (I : RoutingInstance C) (vs : List (Vertex C)) :
    arcRTFList I vs = (List.finRange (vs.length - 1)).map
      fun k ↦ I.arcRTF (vs[k.val]'(by omega)) (vs[k.val + 1]'(by omega)) :=
  List.ext_getElem (by simp [length_arcRTFList]) fun k hk₁ _ ↦ by rw [getElem_arcRTFList]; simp
/-- Instantiation of BBT computation directly on the `p.length - 1` arc RTFs of any valid path `p`
(`2 ≤ p.length`), where every arc-RTF leaf chain has length at most `I.bpBound + 3`. -/
theorem bbtRoot_path_spec {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {p : List (Vertex C)} (hp_len : 2 ≤ p.length)
    (hchain : p.IsChain (fun u v ↦ (u, v) ∈ I.arcs)) : ∃ ls : List (List (ℝ × ℝ)),
      ls.length = p.length - 1 ∧ (∀ β ∈ ls, β.length ≤ I.bpBound + 3) ∧
      RepresentsChain (bbtRoot ls) (((List.finRange (p.length - 1)).map
          (fun k ↦ I.arcRTF (p[k.val]'(by omega)) (p[k.val + 1]'(by omega)))).foldl
          (fun acc f ↦ f.comp acc) (PFun.id ℝ)) ∧
      (selectedFun (bbtRoot ls)).comp (idOn (I.pathBaseDom (p.head (by
        intro h; rw [h, List.length_nil] at hp_len; omega)))) = I.pathRTF p ∧
      (bbtRoot ls).length ≤ (p.length - 1) * (I.bpBound + 3) ∧
      bbtTotalWork ls ≤ Nat.clog 2 (p.length - 1) * ((p.length - 1) * (I.bpBound + 3)) ∧
      bbtTotalBreakpoints ls ≤
        (Nat.clog 2 (p.length - 1) + 1) * ((p.length - 1) * (I.bpBound + 3)) := by
  let arcsF := (List.finRange (p.length - 1)).map
    fun k ↦ I.arcRTF (p[k.val]'(by omega)) (p[k.val + 1]'(by omega))
  have harcs_ne : arcsF ≠ [] := by
    rw [← List.length_pos_iff_ne_nil]
    simp only [arcsF, List.length_map, List.length_finRange]; omega
  have harcs_anc : ∀ f ∈ arcsF, IsAnchoredTemporal I.arcLower f := fun f hf ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hf
    exact (isNDLCF_and_isAnchoredTemporal_arcRTF I hI
      (List.isChain_iff_getElem.1 hchain k.val (by omega))).2
  choose f hf_rep hf_len using fun (k : Fin (p.length - 1)) ↦
    exists_chain_arcRTF I hI (List.isChain_iff_getElem.1 hchain k.val (by omega))
  let ls := (List.finRange (p.length - 1)).map f
  have hfor₂ : List.Forall₂ RepresentsChain ls arcsF :=
    List.forall₂_iff_get.2 ⟨by simp [ls, arcsF], fun k hk₁ hk₂ ↦ by
      change RepresentsChain (ls[k]'hk₁) (arcsF[k]'hk₂)
      simp only [ls, arcsF, List.getElem_map, List.getElem_finRange]
      exact hf_rep ⟨k, by simpa [ls] using hk₁⟩⟩
  obtain ⟨htl, hmap⟩ := temporalLeafList_of_forall₂ harcs_ne
    (harcs_anc _ (List.head_mem harcs_ne)).2 (fun x hx ↦ harcs_anc x (List.tail_subset _ hx)) hfor₂
  have hB : ∀ β ∈ ls, β.length ≤ I.bpBound + 3 := fun β hβ ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hβ; exact hf_len k
  obtain ⟨hne', hroot_rep, _, hroot_len, _, _, hwork, htot⟩ := bbtRoot_spec htl hB
  have hfold_arc : ls.tail.foldl (fun acc β ↦ (selectedFun β).comp acc)
      (selectedFun (ls.head hne')) = arcsF.foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) := by
    rw [foldl_selectedFun_eq_map hne', hmap]
  have hp_ne : p ≠ [] := fun h ↦ by rw [h, List.length_nil] at hp_len; omega
  have hroot_arcs : RepresentsChain (bbtRoot ls)
      (arcsF.foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)) := hfold_arc ▸ hroot_rep
  have hpath : (selectedFun (bbtRoot ls)).comp (idOn (I.pathBaseDom (p.head hp_ne))) =
      I.pathRTF p := by
    rw [hroot_arcs.2, pathRTF_eq_foldl_arcRTFList I hp_ne, arcRTFList_eq_finRange]
  exact ⟨ls, by simp [ls], hB, hroot_arcs, hpath, by simpa [ls] using hroot_len,
    by simpa [ls] using hwork, by simpa [ls] using htot⟩
end RoutingInstance

/-! ### 2. Origin Depot Waiting-Clamp vs Domain-Restriction Invariance -/
/-- Domain-restriction origin depot map $\theta_o = \mathrm{Id}_{[e_o, l_o] \cap [a_{\mathrm{arc}},
T_{\mathrm{arc}}]}$. -/
def originDomIdentity (e_o l_o a_arc T_arc : ℝ) : ℝ →. ℝ :=
  idOn (Set.Icc e_o l_o ∩ Set.Icc a_arc T_arc)
theorem RoutingInstance.vertexRTF_orig_eq_originDomIdentity {C : Type*} (I : RoutingInstance C) :
    I.vertexRTF .orig =
      originDomIdentity (I.earliest .orig) (I.latest .orig) I.arcLower I.arcUpper := by
  rw [I.vertexRTF_orig, I.arcDomain_def]; rfl
/-- Waiting-clamp origin depot map $\theta_o^{\mathrm{clamp}}(t) = \max(t, e_o)$ on
$[a_{\mathrm{arc}}, \min(l_o, T_{\mathrm{arc}})]$. -/
def originWaitClamp (e_o l_o a_arc T_arc : ℝ) : ℝ →. ℝ :=
  PFun.res (fun t ↦ max t e_o) (Set.Icc a_arc (min l_o T_arc))
@[simp, grind =] theorem dom_originWaitClamp (e_o l_o a_arc T_arc : ℝ) :
    (originWaitClamp e_o l_o a_arc T_arc).Dom = Set.Icc a_arc (min l_o T_arc) := dom_res _ _
theorem evalTotal_originWaitClamp {e_o l_o a_arc T_arc t : ℝ}
    (ht : t ∈ Set.Icc a_arc (min l_o T_arc)) :
    evalTotal (originWaitClamp e_o l_o a_arc T_arc) t = max t e_o := evalTotal_res ht
/-- The waiting-clamp origin map `originWaitClamp e_o l_o a_arc T_arc` belongs to `IsNDCPWLF`. -/
theorem isNDCPWLF_originWaitClamp (e_o l_o a_arc T_arc : ℝ) :
    IsNDCPWLF (originWaitClamp e_o l_o a_arc T_arc) := by
  obtain ⟨β, hβ, hnv, _⟩ := exists_chain_clampShift a_arc (min l_o T_arc) e_o 0
  have heq : selectedFun β = originWaitClamp e_o l_o a_arc T_arc :=
    hβ.2.trans (by simp [originWaitClamp])
  exact heq ▸ isNDCPWLF_selectedFun_of_hasNoVerticalRun hβ.1 hnv
private lemma isAnchoredTemporal_of_dom_Icc {a u : ℝ} {f : ℝ →. ℝ} (hf : IsNDLCF f) (hau : a ≤ u)
    (hdom : f.Dom = Set.Icc a u) (hge : ∀ t ∈ Set.Icc a u, t ≤ evalTotal f t) :
    IsAnchoredTemporal a f := by
  have hlow := domLower_of_dom_eq_Icc hau hdom
  have hge' : ∀ t ∈ f.Dom, t ≤ evalTotal f t := fun t ht ↦ hge t (hdom ▸ ht)
  exact ⟨⟨hf, fun _ ↦ hlow.le, hge'⟩, ⟨hf, fun _ ↦ hlow.ge, hge'⟩⟩
/-- When `a_arc ≤ min l_o T_arc`, `originWaitClamp e_o l_o a_arc T_arc` is
`IsAnchoredTemporal a_arc`. -/
theorem isAnchoredTemporal_originWaitClamp {e_o l_o a_arc T_arc : ℝ} (h : a_arc ≤ min l_o T_arc) :
    IsAnchoredTemporal a_arc (originWaitClamp e_o l_o a_arc T_arc) :=
  isAnchoredTemporal_of_dom_Icc (isNDCPWLF_originWaitClamp _ _ _ _).isNDLCF h
    (dom_originWaitClamp _ _ _ _) fun t ht ↦ by
      rw [evalTotal_originWaitClamp ht]; exact le_max_left t e_o
private lemma originDomIdentity_eq_idOn {e_o l_o a_arc T_arc : ℝ} (hae : a_arc ≤ e_o) :
    originDomIdentity e_o l_o a_arc T_arc = idOn (Set.Icc e_o (min l_o T_arc)) := by
  rw [originDomIdentity, Set.Icc_inter_Icc, max_eq_left hae]
private lemma mem_dom_comp_originWaitClamp_iff {F : ℝ →. ℝ} {e_o l_o a_arc T_arc t : ℝ}
    (hae : a_arc ≤ e_o) (hel : e_o ≤ min l_o T_arc) :
    t ∈ (F.comp (originWaitClamp e_o l_o a_arc T_arc)).Dom ↔
      (t ∈ Set.Ico a_arc e_o ∧ e_o ∈ F.Dom) ∨
        t ∈ (F.comp (originDomIdentity e_o l_o a_arc T_arc)).Dom := by
  rw [dom_comp_eq, dom_comp_eq, dom_originWaitClamp, originDomIdentity_eq_idOn hae, dom_idOn]
  constructor
  · rintro ⟨ht_dom, hFt⟩; rw [evalTotal_originWaitClamp ht_dom] at hFt
    rcases lt_or_ge t e_o with hlt | hge
    · left; rw [max_eq_right hlt.le] at hFt; exact ⟨⟨ht_dom.1, hlt⟩, hFt⟩
    · right; have ht_id : t ∈ Set.Icc e_o (min l_o T_arc) := ⟨hge, ht_dom.2⟩
      rw [max_eq_left hge] at hFt; exact ⟨ht_id, by rwa [evalTotal_idOn ht_id]⟩
  · rintro (⟨ht_lt, he_dom⟩ | ⟨ht_id, hFt⟩)
    · have ht_w : t ∈ Set.Icc a_arc (min l_o T_arc) := ⟨ht_lt.1, ht_lt.2.le.trans hel⟩
      exact ⟨ht_w, by rwa [evalTotal_originWaitClamp ht_w, max_eq_right ht_lt.2.le]⟩
    · have ht_w : t ∈ Set.Icc a_arc (min l_o T_arc) := ⟨hae.trans ht_id.1, ht_id.2⟩
      refine ⟨ht_w, ?_⟩
      rw [evalTotal_originWaitClamp ht_w, max_eq_left ht_id.1]; rwa [evalTotal_idOn ht_id] at hFt
private lemma originWaitClamp_comp_props {F : ℝ →. ℝ} {e_o l_o a_arc T_arc : ℝ}
    (hF : IsNDLCF F) (hae : a_arc ≤ e_o) (hel : e_o ≤ min l_o T_arc)
    (hH : MeetsDomainHyp F (originDomIdentity e_o l_o a_arc T_arc))
    (hne : (F.comp (originDomIdentity e_o l_o a_arc T_arc)).Dom.Nonempty) :
    let g_id := F.comp (originDomIdentity e_o l_o a_arc T_arc)
    let g_cl := F.comp (originWaitClamp e_o l_o a_arc T_arc)
    e_o ∈ g_id.Dom ∧ e_o ∈ F.Dom ∧ IsNDLCF g_id ∧ IsNDLCF g_cl ∧ g_id.Dom ⊆ g_cl.Dom ∧
      (∀ t ∈ g_id.Dom, evalTotal (durationFun g_cl) t = evalTotal (durationFun g_id) t) ∧
      (∀ t ∈ Set.Ico a_arc e_o,
        evalTotal (durationFun g_id) e_o < evalTotal (durationFun g_cl) t) := by
  let g_id := F.comp (originDomIdentity e_o l_o a_arc T_arc)
  let g_cl := F.comp (originWaitClamp e_o l_o a_arc T_arc)
  have hid_eq := originDomIdentity_eq_idOn (l_o := l_o) (T_arc := T_arc) hae
  have hid_dom : (originDomIdentity e_o l_o a_arc T_arc).Dom = Set.Icc e_o (min l_o T_arc) :=
    hid_eq ▸ dom_idOn _
  have hid_nd : IsNDLCF (originDomIdentity e_o l_o a_arc T_arc) :=
    hid_eq ▸ (isNDCPWLF_idOn_Icc e_o (min l_o T_arc)).isNDLCF
  have hcomp_id_nd := isNDLCF_comp_of_meetsDomainHyp hF hid_nd hH
  have hlow := domLower_comp_of_meetsDomainHyp hF hid_nd hH hne
  have hlow_id := domLower_of_dom_eq_Icc hel hid_dom
  have he_mem : e_o ∈ g_id.Dom := by
    obtain ⟨hdom_Icc, hlu⟩ := hcomp_id_nd.isLCPWL.dom_eq_Icc_of_nonempty hne
    rw [hdom_Icc, hlow, hlow_id]; exact Set.left_mem_Icc.2 (by rwa [hlow, hlow_id] at hlu)
  have he_F : e_o ∈ F.Dom := by
    have h := (dom_comp_eq F _ ▸ he_mem).2
    rwa [hid_eq, evalTotal_idOn (Set.left_mem_Icc.2 hel)] at h
  have hcl_H : MeetsDomainHyp F (originWaitClamp e_o l_o a_arc T_arc) := fun _ _ ↦ by
    rw [domLower_of_dom_eq_Icc (hae.trans hel) (dom_originWaitClamp _ _ _ _),
      evalTotal_originWaitClamp ⟨le_rfl, hae.trans hel⟩, max_eq_right hae]
    have hH' := hH ⟨e_o, he_F⟩ ⟨e_o, hid_dom ▸ ⟨le_rfl, hel⟩⟩
    rwa [hlow_id, hid_eq, evalTotal_idOn (Set.left_mem_Icc.2 hel)] at hH'
  have hsub : g_id.Dom ⊆ g_cl.Dom := fun t ht ↦
    (mem_dom_comp_originWaitClamp_iff hae hel).2 (Or.inr ht)
  have heq_on : ∀ t ∈ g_id.Dom, evalTotal (durationFun g_cl) t = evalTotal (durationFun g_id) t :=
    fun t ht ↦ by
      have ht_id : t ∈ Set.Icc e_o (min l_o T_arc) := by rw [dom_comp_eq, hid_dom] at ht; exact ht.1
      rw [evalTotal_durationFun (hsub ht), evalTotal_durationFun ht, evalTotal_comp (hsub ht),
        evalTotal_comp ht, evalTotal_originWaitClamp ⟨hae.trans ht_id.1, ht_id.2⟩,
        max_eq_left ht_id.1, hid_eq, evalTotal_idOn ht_id]
  refine ⟨he_mem, he_F, hcomp_id_nd,
    isNDLCF_comp_of_meetsDomainHyp hF (isNDCPWLF_originWaitClamp _ _ _ _).isNDLCF hcl_H, hsub,
    heq_on, fun t ht ↦ ?_⟩
  have ht_cl := (mem_dom_comp_originWaitClamp_iff hae hel).2 (Or.inl ⟨ht, he_F⟩)
  rw [evalTotal_durationFun he_mem, evalTotal_comp he_mem, hid_eq,
    evalTotal_idOn (Set.left_mem_Icc.2 hel), evalTotal_durationFun ht_cl, evalTotal_comp ht_cl,
    evalTotal_originWaitClamp ⟨ht.1, ht.2.le.trans hel⟩, max_eq_right ht.2.le]
  linarith [ht.2]
/-- When `a_arc < e_o ≤ min l_o T_arc` and `F.comp (originDomIdentity e_o l_o a_arc T_arc)` has a
non-empty domain, `F.comp (originWaitClamp e_o l_o a_arc T_arc)` differs as a partial function from
`F.comp (originDomIdentity e_o l_o a_arc T_arc)`. -/
theorem comp_originWaitClamp_ne_comp_originDomIdentity {F : ℝ →. ℝ} {e_o l_o a_arc T_arc : ℝ}
    (hF : IsNDLCF F) (hae : a_arc < e_o) (hel : e_o ≤ min l_o T_arc)
    (hH : MeetsDomainHyp F (originDomIdentity e_o l_o a_arc T_arc))
    (hne : (F.comp (originDomIdentity e_o l_o a_arc T_arc)).Dom.Nonempty) :
    F.comp (originWaitClamp e_o l_o a_arc T_arc) ≠
      F.comp (originDomIdentity e_o l_o a_arc T_arc) := by
  obtain ⟨_, he_F, _, _, _, _, _⟩ := originWaitClamp_comp_props hF hae.le hel hH hne
  have ha_in := (mem_dom_comp_originWaitClamp_iff hae.le hel).2 (Or.inl ⟨⟨le_rfl, hae⟩, he_F⟩)
  intro heq; rw [heq, dom_comp_eq, originDomIdentity_eq_idOn hae.le, dom_idOn] at ha_in
  exact hae.not_ge ha_in.1.1
private lemma minDurationPFun_le_evalTotal {h : ℝ →. ℝ} (hh : IsNDLCF h) {t : ℝ} (ht : t ∈ h.Dom) :
    minDurationPFun h ≤ evalTotal (durationFun h) t := by
  obtain ⟨hdom, hau⟩ := hh.isLCPWL.dom_eq_Icc_of_nonempty ⟨t, ht⟩
  rw [minDurationPFun_def]
  refine csInf_le ⟨evalTotal h (domLower h) - domUpper h, ?_⟩ (Set.mem_image_of_mem _ ht)
  rintro _ ⟨x, hx, rfl⟩; have hxI := hdom ▸ hx; rw [evalTotal_durationFun hx]
  exact sub_le_sub (hh.monotoneOn (hdom ▸ ⟨le_rfl, hau⟩) hx hxI.1) hxI.2
/-- Waiting-clamp invariance for minimum route duration: `minDurationPFun` agrees across
`originWaitClamp` and `originDomIdentity`. -/
theorem minDurationPFun_comp_originWaitClamp_eq {F : ℝ →. ℝ} {e_o l_o a_arc T_arc : ℝ}
    (hF : IsNDLCF F) (hae : a_arc ≤ e_o) (hel : e_o ≤ min l_o T_arc)
    (hH : MeetsDomainHyp F (originDomIdentity e_o l_o a_arc T_arc))
    (hne : (F.comp (originDomIdentity e_o l_o a_arc T_arc)).Dom.Nonempty) :
    minDurationPFun (F.comp (originWaitClamp e_o l_o a_arc T_arc)) =
      minDurationPFun (F.comp (originDomIdentity e_o l_o a_arc T_arc)) := by
  obtain ⟨he_mem, _, hid_nd, hcl_nd, hsub, heq_on, hlt_pre⟩ :=
    originWaitClamp_comp_props hF hae hel hH hne
  obtain ⟨hcl_m, hcl_eq⟩ := hcl_nd.attains_minDuration_at_dispatchTime ⟨e_o, hsub he_mem⟩
  obtain ⟨hid_m, hid_eq⟩ := hid_nd.attains_minDuration_at_dispatchTime hne
  refine le_antisymm ?_ ?_
  · rw [← hid_eq, ← heq_on _ hid_m]; exact minDurationPFun_le_evalTotal hcl_nd (hsub hid_m)
  · rw [← hcl_eq]
    rcases (mem_dom_comp_originWaitClamp_iff hae hel).1 hcl_m with ⟨ht_lt, _⟩ | ht_id
    · exact (minDurationPFun_le_evalTotal hid_nd he_mem).trans (hlt_pre _ ht_lt).le
    · rw [heq_on _ ht_id]; exact minDurationPFun_le_evalTotal hid_nd ht_id
/-- Waiting-clamp invariance for optimal dispatch time: since `(F ∘ θ_o^clamp)(t) - t > F(e_o) -
e_o` on `[a_arc, e_o)`, `dispatchTimePFun` agrees across `originWaitClamp` and `originDomIdentity`.
-/
theorem dispatchTimePFun_comp_originWaitClamp_eq {F : ℝ →. ℝ} {e_o l_o a_arc T_arc : ℝ}
    (hF : IsNDLCF F) (hae : a_arc ≤ e_o) (hel : e_o ≤ min l_o T_arc)
    (hH : MeetsDomainHyp F (originDomIdentity e_o l_o a_arc T_arc))
    (hne : (F.comp (originDomIdentity e_o l_o a_arc T_arc)).Dom.Nonempty) :
    dispatchTimePFun (F.comp (originWaitClamp e_o l_o a_arc T_arc)) =
      dispatchTimePFun (F.comp (originDomIdentity e_o l_o a_arc T_arc)) := by
  let g_id := F.comp (originDomIdentity e_o l_o a_arc T_arc)
  let g_cl := F.comp (originWaitClamp e_o l_o a_arc T_arc)
  obtain ⟨he_mem, _, hid_nd, hcl_nd, hsub, heq_on, hlt_pre⟩ :=
    originWaitClamp_comp_props hF hae hel hH hne
  obtain ⟨hcl_m, hcl_eq⟩ := hcl_nd.attains_minDuration_at_dispatchTime ⟨e_o, hsub he_mem⟩
  obtain ⟨hid_m, hid_eq⟩ := hid_nd.attains_minDuration_at_dispatchTime hne
  have hmin_eq := minDurationPFun_comp_originWaitClamp_eq hF hae hel hH hne
  rw [dispatchTimePFun_def, dispatchTimePFun_def]; congr 1; ext t; simp only [Set.mem_sep_iff]
  constructor
  · rintro ⟨ht_cl, ht_min⟩
    rcases (mem_dom_comp_originWaitClamp_iff hae hel).1 ht_cl with ⟨ht_lt, _⟩ | ht_id
    · exfalso; have h1 := ht_min (hsub he_mem)
      change evalTotal (durationFun g_cl) t ≤ evalTotal (durationFun g_cl) e_o at h1
      linarith [heq_on e_o he_mem, hlt_pre t ht_lt]
    · refine ⟨ht_id, fun u hu ↦ ?_⟩
      change evalTotal (durationFun g_id) t ≤ evalTotal (durationFun g_id) u
      rw [← heq_on t ht_id, ← heq_on u hu]; exact ht_min (hsub hu)
  · rintro ⟨ht_id, ht_min⟩
    refine ⟨hsub ht_id, fun u hu ↦ ?_⟩
    change evalTotal (durationFun g_cl) t ≤ evalTotal (durationFun g_cl) u
    have hval_id : evalTotal (durationFun g_id) t = minDurationPFun g_id :=
      le_antisymm ((ht_min hid_m).trans hid_eq.le) (minDurationPFun_le_evalTotal hid_nd ht_id)
    rw [heq_on t ht_id, hval_id, ← hmin_eq]; exact minDurationPFun_le_evalTotal hcl_nd hu

/-! ### 3. Balanced LCA-BST Over Route Leaves -/
/-- Contiguous composition $\mathit{fold}(b_1, b_2) = \mathit{lf}_{b_2 - 1} \circ \dots \circ
\mathit{lf}_{b_1}$ over leaf functions `fs` for boundary indices `[b₁, b₂)`. -/
noncomputable def foldPFunRange (fs : List (ℝ →. ℝ)) (b₁ b₂ : ℕ) : ℝ →. ℝ :=
  ((fs.drop b₁).take (b₂ - b₁)).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)
@[simp] theorem foldPFunRange_self (fs : List (ℝ →. ℝ)) (b : ℕ) :
    foldPFunRange fs b b = PFun.id ℝ := by simp [foldPFunRange]
private lemma list_take_add {α : Type*} (l : List α) (i j : ℕ) :
    l.take (i + j) = l.take i ++ (l.drop i).take j := by
  induction i generalizing l with
  | zero => simp
  | succ i ih => cases l with | nil => simp | cons x xs => simp [Nat.succ_add, ih xs]
theorem foldPFunRange_split (fs : List (ℝ →. ℝ)) {b₁ b₂ b₃ : ℕ} (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ b₃) :
    foldPFunRange fs b₁ b₃ = (foldPFunRange fs b₂ b₃).comp (foldPFunRange fs b₁ b₂) := by
  simp only [foldPFunRange]
  rw [show b₃ - b₁ = (b₂ - b₁) + (b₃ - b₂) by omega, list_take_add, List.drop_drop,
    show b₁ + (b₂ - b₁) = b₂ by omega, List.foldl_append, foldl_comp_pFun_init]
theorem foldPFunRange_singleton {fs : List (ℝ →. ℝ)} {b : ℕ} (hb : b < fs.length) :
    foldPFunRange fs b (b + 1) = fs[b]'hb := by
  have hdrop : (fs.drop b).take 1 = [fs[b]'hb] := by rw [List.drop_eq_getElem_cons hb]; rfl
  simp [foldPFunRange, hdrop]
private lemma foldPFunRange_temporal {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) {b₁ b₂ : ℕ} (hlt : b₁ < b₂) (hb₂ : b₂ ≤ leaves.length) :
    IsInnerTemporal a (foldPFunRange (leaves.map selectedFun) b₁ b₂) ∧
      (1 ≤ b₁ → IsAnchoredTemporal a (foldPFunRange (leaves.map selectedFun) b₁ b₂)) := by
  obtain ⟨hne, _, hhead, htail⟩ := htl
  let fs := leaves.map selectedFun
  have hfs_len : fs.length = leaves.length := List.length_map _
  have hanc_at : ∀ k, 1 ≤ k → (hk : k < leaves.length) →
      IsAnchoredTemporal a (fs[k]'(by rw [hfs_len]; exact hk)) := by
    intro k hk1 hk; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_tl : m < leaves.tail.length := by rw [List.length_tail]; omega
    have hfg : leaves.tail[m]'hm_tl = leaves[m + 1]'hk := by simp
    simpa [fs] using htail _ (hfg ▸ List.getElem_mem hm_tl)
  have hanc_range : ∀ u v, 1 ≤ u → u < v → v ≤ leaves.length →
      IsAnchoredTemporal a (foldPFunRange fs u v) := by
    intro u v hu huv hv; obtain ⟨d, rfl⟩ : ∃ d, v = u + (d + 1) := ⟨v - u - 1, by omega⟩
    induction d with
    | zero =>
      rw [Nat.add_zero, foldPFunRange_singleton (by rw [hfs_len]; omega)]
      exact hanc_at u hu (by omega)
    | succ d ih =>
      have h12 : u ≤ u + (d + 1) := by omega
      rw [show u + (d + 1 + 1) = (u + (d + 1)) + 1 by omega,
        foldPFunRange_split fs h12 (by omega), foldPFunRange_singleton (by rw [hfs_len]; omega)]
      exact isAnchoredTemporal_comp (hanc_at _ (by omega) (by omega)) (ih (by omega) (by omega))
  rcases Nat.eq_zero_or_pos b₁ with rfl | hb₁_pos
  · refine ⟨?_, fun h ↦ False.elim (by omega)⟩
    have hf0 : IsInnerTemporal a (foldPFunRange fs 0 1) := by
      rw [foldPFunRange_singleton (by rw [hfs_len]; omega)]
      have h0 : fs[0]'(by rw [hfs_len]; omega) = selectedFun (leaves.head hne) := by
        rw [List.head_eq_getElem_zero hne]; simp [fs]
      exact h0 ▸ hhead
    rcases eq_or_lt_of_le (show 1 ≤ b₂ by omega) with rfl | hb₂_gt
    · exact hf0
    · rw [foldPFunRange_split fs (b₂ := 1) (by omega) hb₂_gt.le]
      exact isInnerTemporal_comp_of_isOuterTemporal (hanc_range 1 b₂ le_rfl hb₂_gt hb₂).1 hf0
  · have hanc := hanc_range b₁ b₂ hb₁_pos hlt hb₂; exact ⟨hanc.2, fun _ ↦ hanc⟩
/-- Static balanced LCA-BST over boundary keys `[lo, hi]`. -/
inductive LCABST where
  /-- Empty boundary subtree. -/
  | empty : LCABST
  /-- Internal node at boundary `pivot ∈ [lo, hi]` with left suffix and right prefix tables. -/
  | node (lo pivot hi : ℕ) (leftFolds rightFolds : List (List (ℝ × ℝ)))
      (left right : LCABST) : LCABST
/-- Right-to-left suffix scan producing `[fold(lo, lo + len), ..., fold(lo + len - 1, lo + len)]`
using `len - 1` `composeChain` invocations. -/
noncomputable def buildSuffixFolds (leaves : List (List (ℝ × ℝ))) : ℕ → ℕ → List (List (ℝ × ℝ))
  | _, 0 => []
  | lo, 1 => [leaves.getD lo []]
  | lo, k + 2 =>
    let rest := buildSuffixFolds leaves (lo + 1) (k + 1)
    composeChain (rest.head?.getD []) (leaves.getD lo []) :: rest
/-- Tail helper for `buildPrefixFolds`, accumulating forward compositions. -/
noncomputable def buildPrefixFoldsAux (leaves : List (List (ℝ × ℝ))) (idx : ℕ)
    (acc : List (ℝ × ℝ)) : ℕ → List (List (ℝ × ℝ))
  | 0 => []
  | k + 1 =>
    let nxt := composeChain (leaves.getD idx []) acc
    nxt :: buildPrefixFoldsAux leaves (idx + 1) nxt k
/-- Left-to-right prefix scan producing `[fold(pivot, pivot + 1), ..., fold(pivot, pivot + len)]`
using `len - 1` `composeChain` invocations. -/
noncomputable def buildPrefixFolds (leaves : List (List (ℝ × ℝ))) (pivot : ℕ) :
    ℕ → List (List (ℝ × ℝ))
  | 0 => []
  | k + 1 =>
    let first := leaves.getD pivot []
    first :: buildPrefixFoldsAux leaves (pivot + 1) first k
/-- Builds the balanced LCA-BST over `n` contiguous boundary keys `[lo, lo + n)`. -/
noncomputable def buildLCABSTRange (leaves : List (List (ℝ × ℝ))) (lo : ℕ) : ℕ → LCABST
  | 0 => .empty
  | m + 1 =>
    let leftLen := m / 2; let pivot := lo + leftLen; let rightLen := m - leftLen
    .node lo pivot (lo + m) (buildSuffixFolds leaves lo leftLen)
      (buildPrefixFolds leaves pivot rightLen) (buildLCABSTRange leaves lo leftLen)
      (buildLCABSTRange leaves (pivot + 1) rightLen)
termination_by n => n
/-- Builds the balanced LCA-BST over all `leaves.length + 1` boundaries `0, ..., leaves.length`. -/
noncomputable def buildLCABST (leaves : List (List (ℝ × ℝ))) : LCABST :=
  buildLCABSTRange leaves 0 (leaves.length + 1)
/-- Total number of stored suffix and prefix chains across all nodes of an `LCABST`. -/
def lcaBSTStoredCount : LCABST → ℕ
  | .empty => 0
  | .node _ _ _ lf rf l r => lf.length + rf.length + lcaBSTStoredCount l + lcaBSTStoredCount r
/-- Number of `composeChain` calls executed when building an `LCABST` over `n` boundaries. -/
def lcaBSTBuildCompositionsRange : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let leftLen := m / 2; let rightLen := m - leftLen
    (leftLen - 1) + (rightLen - 1) +
      lcaBSTBuildCompositionsRange leftLen + lcaBSTBuildCompositionsRange rightLen
termination_by n => n
/-- Total number of `composeChain` calls executed by `buildLCABST leaves`. -/
def lcaBSTBuildCompositions (leaves : List (List (ℝ × ℝ))) : ℕ :=
  lcaBSTBuildCompositionsRange (leaves.length + 1)
/-- Lowest common ancestor pivot key reached when querying range `[b₁, b₂]` in `LCABST`. -/
def lcaPivot : LCABST → ℕ → ℕ → Option ℕ
  | .empty, _, _ => none
  | .node _ pivot _ _ _ l r, b₁, b₂ =>
    if b₂ < pivot then lcaPivot l b₁ b₂ else if pivot < b₁ then lcaPivot r b₁ b₂ else some pivot
/-- Evaluates contiguous range `[b₁, b₂]` on an `LCABST`, returning `(chain, composeCount)`. -/
noncomputable def queryLCABST : LCABST → ℕ → ℕ → List (ℝ × ℝ) × ℕ
  | .empty, _, _ => ([], 0)
  | .node lo pivot _ lf rf l r, b₁, b₂ =>
    if b₂ < pivot then queryLCABST l b₁ b₂ else if pivot < b₁ then queryLCABST r b₁ b₂
    else if b₁ = pivot then (rf.getD (b₂ - pivot - 1) [], 0)
    else if b₂ = pivot then (lf.getD (b₁ - lo) [], 0)
    else (composeChain (rf.getD (b₂ - pivot - 1) []) (lf.getD (b₁ - lo) []), 1)
/-- Every `queryLCABST` range query performs at most `1` `composeChain` invocation. -/
theorem queryLCABST_compositions_le_one (t : LCABST) (b₁ b₂ : ℕ) : (queryLCABST t b₁ b₂).2 ≤ 1 := by
  induction t with
  | empty => simp [queryLCABST]
  | node lo pivot hi lf rf l r ihl ihr => simp only [queryLCABST]; split_ifs <;> omega
/-- When either query boundary `b₁` or `b₂` coincides with `lcaPivot t b₁ b₂`, `queryLCABST`
performs `0` `composeChain` invocations. -/
theorem queryLCABST_compositions_eq_zero_of_pivot (t : LCABST) (b₁ b₂ p : ℕ)
    (hp : lcaPivot t b₁ b₂ = some p) (hb : b₁ = p ∨ b₂ = p) : (queryLCABST t b₁ b₂).2 = 0 := by
  induction t with
  | empty => simp [lcaPivot] at hp
  | node lo pivot hi lf rf l r ihl ihr =>
    simp only [lcaPivot] at hp
    split_ifs at hp with h1 h2
    · simp only [queryLCABST, h1, ↓reduceIte]; exact ihl hp
    · simp only [queryLCABST, h1, h2, ↓reduceIte]; exact ihr hp
    · simp only [Option.some.injEq] at hp; subst hp
      simp only [queryLCABST, h1, h2, ↓reduceIte]
      rcases hb with rfl | rfl <;> split_ifs <;> first | rfl | contradiction
private lemma length_buildSuffixFolds (leaves : List (List (ℝ × ℝ))) (lo len : ℕ) :
    (buildSuffixFolds leaves lo len).length = len := by
  induction len using Nat.strong_induction_on generalizing lo with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 => simp [buildSuffixFolds, ih (k + 1) (by omega) (lo + 1)]
private lemma length_buildPrefixFoldsAux (leaves : List (List (ℝ × ℝ))) (idx : ℕ)
    (acc : List (ℝ × ℝ)) (k : ℕ) : (buildPrefixFoldsAux leaves idx acc k).length = k := by
  induction k generalizing idx acc with | zero => rfl | succ k ih => simp [buildPrefixFoldsAux, ih]
private lemma length_buildPrefixFolds (leaves : List (List (ℝ × ℝ))) (pivot len : ℕ) :
    (buildPrefixFolds leaves pivot len).length = len := by
  cases len with | zero => rfl | succ k => simp [buildPrefixFolds, length_buildPrefixFoldsAux]
private lemma lcaBSTStoredCount_range_le (leaves : List (List (ℝ × ℝ))) (lo n k : ℕ)
    (hn : n ≤ 2 ^ k) : lcaBSTStoredCount (buildLCABSTRange leaves lo n) ≤ (n - 1) * k := by
  induction k generalizing lo n with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hn) with rfl | rfl
    · simp [buildLCABSTRange, lcaBSTStoredCount]
    · simp [buildLCABSTRange, lcaBSTStoredCount, buildSuffixFolds, buildPrefixFolds]
  | succ k ih =>
    cases n with
    | zero => simp [buildLCABSTRange, lcaBSTStoredCount]
    | succ m =>
      rw [buildLCABSTRange]
      simp only [lcaBSTStoredCount, length_buildSuffixFolds, length_buildPrefixFolds,
        Nat.add_sub_cancel]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have ihl := ih lo (m / 2) (by omega); have ihr := ih (lo + m / 2 + 1) (m - m / 2) (by omega)
      have hsum : (m / 2 - 1) * k + (m - m / 2 - 1) * k ≤ m * k := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k (by omega)
      have : m * (k + 1) = m + m * k := by ring
      omega
private lemma lcaBSTBuildCompositionsRange_le_stored (leaves : List (List (ℝ × ℝ))) (lo n : ℕ) :
    lcaBSTBuildCompositionsRange n ≤ lcaBSTStoredCount (buildLCABSTRange leaves lo n) := by
  induction n using Nat.strong_induction_on generalizing lo with
  | ind n ih =>
    cases n with
    | zero => simp [lcaBSTBuildCompositionsRange, buildLCABSTRange, lcaBSTStoredCount]
    | succ m =>
      rw [lcaBSTBuildCompositionsRange, buildLCABSTRange]
      simp only [lcaBSTStoredCount, length_buildSuffixFolds, length_buildPrefixFolds]
      have ihl := ih (m / 2) (by omega) lo; have ihr := ih (m - m / 2) (by omega) (lo + m / 2 + 1)
      omega
/-- Total stored chains in `buildLCABST leaves` is at most
`leaves.length * Nat.clog 2 (leaves.length + 1)` (`O(L log_2 L)`). -/
theorem lcaBSTStoredCount_le (leaves : List (List (ℝ × ℝ))) :
    lcaBSTStoredCount (buildLCABST leaves) ≤ leaves.length * Nat.clog 2 (leaves.length + 1) :=
  lcaBSTStoredCount_range_le leaves 0 (leaves.length + 1) (Nat.clog 2 (leaves.length + 1))
    (Nat.le_pow_clog (by norm_num) _)
/-- Total `composeChain` invocations in `buildLCABST leaves` is at most
`leaves.length * Nat.clog 2 (leaves.length + 1)` (`O(L log_2 L)`). -/
theorem lcaBSTBuildCompositions_le (leaves : List (List (ℝ × ℝ))) :
    lcaBSTBuildCompositions leaves ≤ leaves.length * Nat.clog 2 (leaves.length + 1) :=
  (lcaBSTBuildCompositionsRange_le_stored leaves 0 (leaves.length + 1)).trans
    (lcaBSTStoredCount_le leaves)
private lemma leaf_getD_representsChain {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) {idx : ℕ} (hidx : idx < leaves.length) :
    RepresentsChain (leaves.getD idx [])
      (foldPFunRange (leaves.map selectedFun) idx (idx + 1)) := by
  obtain ⟨_, hch, _, _⟩ := htl
  rw [show leaves.getD idx [] = leaves[idx]'hidx by simp [hidx],
    foldPFunRange_singleton (by simp [hidx]), List.getElem_map]
  exact ⟨hch _ (List.getElem_mem hidx), rfl⟩
private lemma buildSuffixFolds_getD_spec {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) (lo len : ℕ) (hbnd : lo + len ≤ leaves.length)
    {j : ℕ} (hj : j < len) : RepresentsChain ((buildSuffixFolds leaves lo len).getD j [])
      (foldPFunRange (leaves.map selectedFun) (lo + j) (lo + len)) := by
  induction len using Nat.strong_induction_on generalizing lo j with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hj0 : j = 0 := by omega
      subst hj0; simpa [buildSuffixFolds] using leaf_getD_representsChain htl (by omega)
    | k + 2 =>
      have hk_bnd : (lo + 1) + (k + 1) ≤ leaves.length := by omega
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hhd_eq : (buildSuffixFolds leaves (lo + 1) (k + 1)).head?.getD [] =
            (buildSuffixFolds leaves (lo + 1) (k + 1)).getD 0 [] := by
          cases buildSuffixFolds leaves (lo + 1) (k + 1) <;> rfl
        have h_in := (foldPFunRange_temporal htl (b₁ := lo) (b₂ := lo + 1) (by omega) (by omega)).1
        have h_anc := (foldPFunRange_temporal htl (b₁ := lo + 1) (b₂ := lo + 1 + (k + 1))
          (by omega) hk_bnd).2 (by omega)
        simp only [buildSuffixFolds, List.getD_cons_zero, Nat.add_zero, hhd_eq]
        rw [show lo + (k + 2) = lo + 1 + (k + 1) by omega,
          foldPFunRange_split _ (b₂ := lo + 1) (by omega) (by omega)]
        exact representsChain_composeChain
          (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal h_anc.1 h_in)
          (by simpa using ih (k + 1) (by omega) (lo + 1) hk_bnd (j := 0) (by omega))
          (leaf_getD_representsChain htl (by omega))
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simpa [buildSuffixFolds, show lo + (j' + 1) = lo + 1 + j' by omega,
          show lo + (k + 2) = lo + 1 + (k + 1) by omega] using
          ih (k + 1) (by omega) (lo + 1) hk_bnd (j := j') (by omega)
private lemma buildPrefixFoldsAux_getD_spec {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) (pivot idx : ℕ) (acc : List (ℝ × ℝ)) (k : ℕ)
    (hpiv : pivot < idx) (hbnd : idx + k ≤ leaves.length)
    (hacc : RepresentsChain acc (foldPFunRange (leaves.map selectedFun) pivot idx))
    {j : ℕ} (hj : j < k) : RepresentsChain ((buildPrefixFoldsAux leaves idx acc k).getD j [])
      (foldPFunRange (leaves.map selectedFun) pivot (idx + 1 + j)) := by
  induction k generalizing idx acc j with
  | zero => omega
  | succ k ih =>
    have h_in := (foldPFunRange_temporal htl hpiv (by omega)).1
    have h_anc := (foldPFunRange_temporal htl (b₁ := idx) (b₂ := idx + 1) (by omega)
      (by omega)).2 (by omega)
    have hnxt : RepresentsChain (composeChain (leaves.getD idx []) acc)
        (foldPFunRange (leaves.map selectedFun) pivot (idx + 1)) := by
      rw [foldPFunRange_split _ hpiv.le (by omega)]
      exact representsChain_composeChain
        (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal h_anc.1 h_in)
        (leaf_getD_representsChain htl (by omega)) hacc
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa [buildPrefixFoldsAux] using hnxt
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa [buildPrefixFoldsAux, show idx + 1 + (j' + 1) = (idx + 1) + 1 + j' by omega] using
        ih (idx + 1) _ (by omega) (by omega) hnxt (j := j') (by omega)
private lemma buildPrefixFolds_getD_spec {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) (pivot len : ℕ) (hbnd : pivot + len ≤ leaves.length)
    {j : ℕ} (hj : j < len) : RepresentsChain ((buildPrefixFolds leaves pivot len).getD j [])
      (foldPFunRange (leaves.map selectedFun) pivot (pivot + 1 + j)) := by
  cases len with
  | zero => omega
  | succ k =>
    have hfirst := leaf_getD_representsChain htl (idx := pivot) (by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa [buildPrefixFolds] using hfirst
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa [buildPrefixFolds, show pivot + 1 + (j' + 1) = (pivot + 1) + 1 + j' by omega] using
        buildPrefixFoldsAux_getD_spec htl pivot (pivot + 1) _ k (by omega) (by omega) hfirst
          (j := j') (by omega)
private lemma representsChain_queryLCABSTRange {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) (lo n : ℕ) (hbnd : lo + n ≤ leaves.length + 1)
    (b₁ b₂ : ℕ) (hb₁ : lo ≤ b₁) (h12 : b₁ < b₂) (hb₂ : b₂ < lo + n) :
    RepresentsChain (queryLCABST (buildLCABSTRange leaves lo n) b₁ b₂).1
      (foldPFunRange (leaves.map selectedFun) b₁ b₂) := by
  induction n using Nat.strong_induction_on generalizing lo b₁ b₂ with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [buildLCABSTRange]; simp only [queryLCABST]
      let leftLen := m / 2; let pivot := lo + leftLen; let rightLen := m - leftLen
      split_ifs with hlt1 hlt2 heq1 heq2
      · exact ih leftLen (by omega) lo (by omega) b₁ b₂ hb₁ h12 hlt1
      · exact ih rightLen (by omega) (pivot + 1) (by omega) b₁ b₂ (by omega) h12 (by omega)
      · subst heq1; simpa [show pivot + 1 + (b₂ - pivot - 1) = b₂ by omega] using
          buildPrefixFolds_getD_spec htl pivot rightLen (by omega) (j := b₂ - pivot - 1) (by omega)
      · subst heq2; simpa [show lo + (b₁ - lo) = b₁ by omega] using
          buildSuffixFolds_getD_spec htl lo leftLen (by omega) (j := b₁ - lo) (by omega)
      · have hrep_l : RepresentsChain ((buildSuffixFolds leaves lo leftLen).getD (b₁ - lo) [])
            (foldPFunRange (leaves.map selectedFun) b₁ pivot) := by
          simpa [show lo + (b₁ - lo) = b₁ by omega] using
            buildSuffixFolds_getD_spec htl lo leftLen (by omega) (j := b₁ - lo) (by omega)
        have hrep_r :
            RepresentsChain ((buildPrefixFolds leaves pivot rightLen).getD (b₂ - pivot - 1) [])
              (foldPFunRange (leaves.map selectedFun) pivot b₂) := by
          simpa [show pivot + 1 + (b₂ - pivot - 1) = b₂ by omega] using
            buildPrefixFolds_getD_spec htl pivot rightLen (by omega)
              (j := b₂ - pivot - 1) (by omega)
        have h_in := (foldPFunRange_temporal htl (b₁ := b₁) (b₂ := pivot) (by omega) (by omega)).1
        have h_anc := (foldPFunRange_temporal htl (b₁ := pivot) (b₂ := b₂) (by omega)
          (by omega)).2 (by omega)
        rw [foldPFunRange_split _ (b₂ := pivot) (by omega) (by omega)]
        exact representsChain_composeChain
          (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal h_anc.1 h_in) hrep_r hrep_l
/-- Exactness of `queryLCABST` over any temporal leaf list `leaves` and contiguous boundary range
`0 ≤ b₁ < b₂ ≤ leaves.length`. -/
theorem representsChain_queryLCABST {a : ℝ} {leaves : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList a leaves) {b₁ b₂ : ℕ} (h12 : b₁ < b₂) (hb₂ : b₂ ≤ leaves.length) :
    RepresentsChain (queryLCABST (buildLCABST leaves) b₁ b₂).1
      (foldPFunRange (leaves.map selectedFun) b₁ b₂) :=
  representsChain_queryLCABSTRange htl 0 (leaves.length + 1) (by omega) b₁ b₂ (Nat.zero_le _) h12
    (by omega)

/-! ### 4. Splice Evaluation (`rankSplice`) and Stepwise Rounding Non-Associativity -/
/-- Customer sequence obtained by replacing window `[i₁, j₁)` of receiving route `r₁` with donated
window `[i₂, j₂)` from donor route `r₂`. -/
def spliceCustomers {C : Type*} (r₁ r₂ : List C) (i₁ j₁ i₂ j₂ : ℕ) : List C :=
  r₁.take i₁ ++ (r₂.drop i₂).take (j₂ - i₂) ++ r₁.drop j₁
/-- Tree-queried splice chain evaluating the spliced route RTF from `originChain`, `LCABST`s
`t₁, t₂`, window bounds `(i₁, j₁)` and `(i₂, j₂)`, and seam bridges `bridgeIn`, `bridgeOut`. -/
noncomputable def spliceEvalChain (originChain : List (ℝ × ℝ)) (t₁ t₂ : LCABST)
    (n₁ i₁ j₁ i₂ j₂ : ℕ) (bridgeIn bridgeOut : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let h₀ := if 0 < i₁ then (queryLCABST t₁ 0 i₁).1 else originChain
  let h₂ := if i₂ < j₂ then
    let h₁ := composeChain bridgeIn h₀
    if i₂ + 1 < j₂ then composeChain (queryLCABST t₂ (i₂ + 1) j₂).1 h₁ else h₁ else h₀
  if j₁ < n₁ then composeChain (queryLCABST t₁ (j₁ + 1) (n₁ + 1)).1 (composeChain bridgeOut h₂)
  else composeChain bridgeOut h₂
/-- Tree-ranked move cost (`WithTop ℝ`): `⊤` when `spliceEvalChain` is `[]`, else
`↑(chainMinDuration h)`. -/
noncomputable def rankSplice (originChain : List (ℝ × ℝ)) (t₁ t₂ : LCABST)
    (n₁ i₁ j₁ i₂ j₂ : ℕ) (bridgeIn bridgeOut : List (ℝ × ℝ)) : WithTop ℝ :=
  match spliceEvalChain originChain t₁ t₂ n₁ i₁ j₁ i₂ j₂ bridgeIn bridgeOut with
  | [] => ⊤
  | β => (chainMinDuration β : WithTop ℝ)
namespace RoutingInstance
/-- Canonical breakpoint chain representing `idOn (I.pathBaseDom .orig)`. -/
noncomputable def canonOriginChain {C : Type*} (I : RoutingInstance C) : List (ℝ × ℝ) :=
  canonicalChain (idOn (I.pathBaseDom .orig))
/-- Canonical breakpoint chain representing a seam or closing arc RTF `I.arcRTF u v`. -/
noncomputable def canonBridge {C : Type*} (I : RoutingInstance C) (u v : Vertex C) :
    List (ℝ × ℝ) := canonicalChain (I.arcRTF u v)
/-- Tree-ranked move evaluation `I.rankSplice t₁ t₂ r₁ r₂ i₁ j₁ i₂ j₂`. -/
noncomputable def rankSplice {C : Type*} (I : RoutingInstance C) (t₁ t₂ : LCABST)
    (r₁ r₂ : List C) (i₁ j₁ i₂ j₂ : ℕ) : WithTop ℝ :=
  let pfx := .orig :: (r₁.take i₁).map Vertex.cust
  let wnd := ((r₂.drop i₂).take (j₂ - i₂)).map Vertex.cust
  let sfx := (r₁.drop j₁).map Vertex.cust ++ [Vertex.dest]
  Papers.arxiv_2609_29597.rankSplice I.canonOriginChain t₁ t₂ r₁.length i₁ j₁ i₂ j₂
    (I.canonBridge (pfx.getLast (List.cons_ne_nil _ _)) (wnd.head?.getD Vertex.dest))
    (I.canonBridge ((pfx ++ wnd).getLast (by simp [pfx])) (sfx.head (by simp [sfx])))
theorem rankSplice_def {C : Type*} (I : RoutingInstance C) (t₁ t₂ : LCABST)
    (r₁ r₂ : List C) (i₁ j₁ i₂ j₂ : ℕ) : I.rankSplice t₁ t₂ r₁ r₂ i₁ j₁ i₂ j₂ =
      let pfx := .orig :: (r₁.take i₁).map Vertex.cust
      let wnd := ((r₂.drop i₂).take (j₂ - i₂)).map Vertex.cust
      let sfx := (r₁.drop j₁).map Vertex.cust ++ [Vertex.dest]
      Papers.arxiv_2609_29597.rankSplice I.canonOriginChain t₁ t₂ r₁.length i₁ j₁ i₂ j₂
        (I.canonBridge (pfx.getLast (List.cons_ne_nil _ _)) (wnd.head?.getD Vertex.dest))
        (I.canonBridge ((pfx ++ wnd).getLast (by simp [pfx])) (sfx.head (by simp [sfx]))) := rfl
private lemma pathRTF_append_nonempty {C : Type*} (I : RoutingInstance C)
    {vs₁ vs₂ : List (Vertex C)} (h₁ : vs₁ ≠ []) (h₂ : vs₂ ≠ []) : I.pathRTF (vs₁ ++ vs₂) =
      ((arcRTFList I vs₂).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)).comp
        ((I.arcRTF (vs₁.getLast h₁) (vs₂.head h₂)).comp (I.pathRTF vs₁)) := by
  have h12 : vs₁ ++ vs₂ ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ vs₂
  rw [pathRTF_eq_foldl_arcRTFList I h12, List.head_append_of_ne_nil h₁,
    arcRTFList_append I h₁ h₂, List.foldl_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, foldl_comp_pFun_init (arcRTFList I vs₂), PFun.comp_assoc, PFun.comp_assoc,
    ← pathRTF_eq_foldl_arcRTFList I h₁]
private lemma foldPFunRange_routeLeaves_mid {C : Type*} (I : RoutingInstance C)
    (rC : List C) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ rC.length + 1) :
    foldPFunRange (I.routeLeaves rC) a b =
      (arcRTFList I (((RouteVertices rC).drop a).take (b - a + 1))).foldl
        (fun acc f ↦ f.comp acc) (PFun.id ℝ) := by
  rw [arcRTFList_eq_finRange]; simp only [foldPFunRange]; congr 1
  have hlen_sl : (((RouteVertices rC).drop a).take (b - a + 1)).length - 1 = b - a := by
    rw [List.length_take, List.length_drop, length_routeVertices]; omega
  refine List.ext_getElem (by simp [I.length_routeLeaves]; omega) fun k hk₁ hk₂ ↦ ?_
  simp only [routeLeaves_def, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_range, List.getElem_finRange]
  have hlt : a + k + 1 < (RouteVertices rC).length := by
    simp only [List.length_map, List.length_finRange, hlen_sl] at hk₂
    rw [length_routeVertices]; omega
  rw [I.routeLeaf_def]
  simp only [hlt, ↓reduceDIte, show a + k ≠ 0 by omega, ↓reduceIte, I.arcRTF_def, Fin.val_cast]
  simp only [Nat.add_assoc]
private lemma foldPFunRange_routeLeaves_prefix {C : Type*} (I : RoutingInstance C)
    (rC : List C) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ rC.length) :
    foldPFunRange (I.routeLeaves rC) 0 i = I.pathRTF (.orig :: (rC.take i).map Vertex.cust) := by
  have htake_rv : (RouteVertices rC).take (i + 1) = .orig :: (rC.take i).map Vertex.cust := by
    rw [routeVertices_def, List.cons_append, List.take_succ_cons,
      List.take_append_of_le_length (by simp [hi]), ← List.map_take]
  have hlt0 : 1 < (RouteVertices rC).length := by rw [length_routeVertices]; omega
  have hleaf0 : foldPFunRange (I.routeLeaves rC) 0 1 =
      (I.arcRTF .orig ((RouteVertices rC)[1]'hlt0)).comp (idOn (I.pathBaseDom .orig)) := by
    rw [foldPFunRange_singleton (by rw [I.length_routeLeaves]; omega)]
    simp only [routeLeaves_def, List.getElem_map, List.getElem_range, I.routeLeaf_def, hlt0,
      ↓reduceDIte, ↓reduceIte, ← PFun.comp_assoc, ← I.arcRTF_def]; rfl
  rw [← htake_rv]
  have htk_ne : (RouteVertices rC).take (i + 1) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
  have htk_hd : ((RouteVertices rC).take (i + 1)).head htk_ne = .orig := by
    simp only [htake_rv, List.head_cons]
  have hcons2 : (RouteVertices rC)[1]'hlt0 :: (((RouteVertices rC).drop 2).take (i - 1)) =
      ((RouteVertices rC).drop 1).take i := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hd1 : (RouteVertices rC).drop 1 =
        (RouteVertices rC)[1]'hlt0 :: (RouteVertices rC).drop 2 := List.drop_eq_getElem_cons hlt0
    rw [hd1, List.take_succ_cons]; simp
  have htk_eq : (RouteVertices rC).take (i + 1) =
      .orig :: (RouteVertices rC)[1]'hlt0 :: (((RouteVertices rC).drop 2).take (i - 1)) := by
    rw [hcons2, show i + 1 = 1 + i by omega, list_take_add]
    rw [show (RouteVertices rC).take 1 = [.orig] by rw [routeVertices_def]; rfl]; rfl
  rw [pathRTF_eq_foldl_arcRTFList I htk_ne, htk_hd, htk_eq, arcRTFList, hcons2, List.foldl_cons,
    PFun.comp_id, foldl_comp_pFun_init]
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl | hi_gt1
  · have h1 : ((RouteVertices rC).drop 1).take 1 = [(RouteVertices rC)[1]'hlt0] := by
      rw [List.drop_eq_getElem_cons hlt0]; rfl
    rw [h1, hleaf0]; simp [arcRTFList]
  · rw [foldPFunRange_split _ (b₂ := 1) (by omega) hi_gt1.le, hleaf0,
      foldPFunRange_routeLeaves_mid I rC le_rfl hi_gt1 (by omega),
      show i - 1 + 1 = i by omega, PFun.comp_assoc]
private lemma representsChain_append_slice {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {vs₁ vs₂ : List (Vertex C)} (h₁ : vs₁ ≠ []) (h₂ : vs₂ ≠ [])
    (hch : (vs₁ ++ vs₂).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {r : List C} {ls : List (List (ℝ × ℝ))}
    (htl : TemporalLeafList I.arcLower ls) (hmap : ls.map selectedFun = I.routeLeaves r)
    (hlen_ls : ls.length = r.length + 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r.length + 1)
    (hvs₂ : ((RouteVertices r).drop a).take (b - a + 1) = vs₂)
    {h_in : List (ℝ × ℝ)} (hh_in : RepresentsChain h_in (I.pathRTF vs₁))
    {br : List (ℝ × ℝ)} (hbr_eq : br = I.canonBridge (vs₁.getLast h₁) (vs₂.head h₂)) :
    RepresentsChain
      (if a < b then composeChain (queryLCABST (buildLCABST ls) a b).1 (composeChain br h_in)
       else composeChain br h_in) (I.pathRTF (vs₁ ++ vs₂)) := by
  have hch₁ := (List.isChain_append.1 hch).1
  have harc := (List.isChain_append.1 hch).2.2 _ (List.getLast?_eq_some_getLast h₁) _
    (List.head?_eq_some_head h₂)
  have hbr_anc := (isNDLCF_and_isAnchoredTemporal_arcRTF I hI harc).2
  have hbr_rep : RepresentsChain br (I.arcRTF (vs₁.getLast h₁) (vs₂.head h₂)) :=
    hbr_eq ▸ representsChain_canonicalChain hbr_anc.1.1
  have hp₁_in := isInnerTemporal_pathRTF I hI hch₁
  have hstep_rep := representsChain_composeChain
    (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hbr_anc.1 hp₁_in) hbr_rep hh_in
  have hstep_in := isInnerTemporal_comp_of_isOuterTemporal hbr_anc.1 hp₁_in
  rw [pathRTF_append_nonempty I h₁ h₂]
  split_ifs with hlt
  · have hq := representsChain_queryLCABST htl hlt (hlen_ls ▸ hb)
    have hq_anc := (foldPFunRange_temporal htl hlt (hlen_ls ▸ hb)).2 ha
    rw [hmap, foldPFunRange_routeLeaves_mid I r ha hlt hb, hvs₂] at hq hq_anc
    exact representsChain_composeChain
      (meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hq_anc.1 hstep_in) hq hstep_rep
  · have hlen1 : vs₂.length = 1 := by
      rw [← hvs₂, List.length_take, List.length_drop, length_routeVertices]; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 hlen1
    rw [show arcRTFList I vs₂ = [] by rw [hw]; rfl]; simpa using hstep_rep
private noncomputable def spliceChain {C : Type*} (I : RoutingInstance C) (t₁ t₂ : LCABST)
    (r₁ r₂ : List C) (i₁ j₁ i₂ j₂ : ℕ) : List (ℝ × ℝ) :=
  let pfx := .orig :: (r₁.take i₁).map Vertex.cust
  let wnd := ((r₂.drop i₂).take (j₂ - i₂)).map Vertex.cust
  let sfx := (r₁.drop j₁).map Vertex.cust ++ [Vertex.dest]
  spliceEvalChain I.canonOriginChain t₁ t₂ r₁.length i₁ j₁ i₂ j₂
    (I.canonBridge (pfx.getLast (List.cons_ne_nil _ _)) (wnd.head?.getD Vertex.dest))
    (I.canonBridge ((pfx ++ wnd).getLast (by simp [pfx])) (sfx.head (by simp [sfx])))
private lemma rankSplice_eq_match_spliceChain {C : Type*} (I : RoutingInstance C) (t₁ t₂ : LCABST)
    (r₁ r₂ : List C) (i₁ j₁ i₂ j₂ : ℕ) : I.rankSplice t₁ t₂ r₁ r₂ i₁ j₁ i₂ j₂ =
      match spliceChain I t₁ t₂ r₁ r₂ i₁ j₁ i₂ j₂ with
      | [] => ⊤ | β => (chainMinDuration β : WithTop ℝ) := rfl
private lemma representsChain_spliceChain {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {r₁ r₂ : List C}
    (hch₁ : (RouteVertices r₁).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    (hch₂ : (RouteVertices r₂).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {ls₁ ls₂ : List (List (ℝ × ℝ))}
    (hrep₁ : List.Forall₂ RepresentsChain ls₁ (I.routeLeaves r₁))
    (hrep₂ : List.Forall₂ RepresentsChain ls₂ (I.routeLeaves r₂))
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ r₁.length)
    (hi₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ r₂.length)
    (hchS : (RouteVertices (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)).IsChain
      (fun u v ↦ (u, v) ∈ I.arcs)) :
    RepresentsChain (spliceChain I (buildLCABST ls₁) (buildLCABST ls₂) r₁ r₂ i₁ j₁ i₂ j₂)
      (I.routeRTF (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)) := by
  dsimp only [spliceChain, spliceEvalChain]
  let pfx := .orig :: (r₁.take i₁).map Vertex.cust
  let wnd := ((r₂.drop i₂).take (j₂ - i₂)).map Vertex.cust
  let sfx := (r₁.drop j₁).map Vertex.cust ++ [Vertex.dest]
  have hpfx_ne : pfx ≠ [] := List.cons_ne_nil _ _; have hsfx_ne : sfx ≠ [] := by simp [sfx]
  have hpws_ne : pfx ++ wnd ≠ [] := List.append_ne_nil_of_left_ne_nil hpfx_ne wnd
  have hrv_eq : RouteVertices (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂) = (pfx ++ wnd) ++ sfx := by
    simp [routeVertices_def, spliceCustomers, pfx, wnd, sfx, List.map_append, List.append_assoc]
  have hch_all : ((pfx ++ wnd) ++ sfx).IsChain (fun u v ↦ (u, v) ∈ I.arcs) := hrv_eq ▸ hchS
  obtain ⟨htl₁, hmap₁⟩ := temporalLeafList_of_routeLeaves I hI hch₁ hrep₁
  obtain ⟨htl₂, hmap₂⟩ := temporalLeafList_of_routeLeaves I hI hch₂ hrep₂
  have hlen₁ : ls₁.length = r₁.length + 1 := hrep₁.length_eq.trans (I.length_routeLeaves r₁)
  have hlen₂ : ls₂.length = r₂.length + 1 := hrep₂.length_eq.trans (I.length_routeLeaves r₂)
  let h₀ := if 0 < i₁ then (queryLCABST (buildLCABST ls₁) 0 i₁).1 else I.canonOriginChain
  have hh₀_rep : RepresentsChain h₀ (I.pathRTF pfx) := by
    dsimp only [h₀]; split_ifs with hi₁_pos
    · have hq := representsChain_queryLCABST htl₁ hi₁_pos (by omega)
      rwa [hmap₁, foldPFunRange_routeLeaves_prefix I r₁ hi₁_pos (hi₁.trans hj₁)] at hq
    · have hpfx0 : pfx = [.orig] := by simp [pfx, show i₁ = 0 by omega]
      rw [hpfx0, I.pathRTF_singleton]
      exact representsChain_canonicalChain (by
        rw [I.pathBaseDom_orig, ← I.vertexRTF_orig]
        exact (isNDCPWLF_and_isInnerTemporal_vertexRTF_orig I).1.isNDLCF)
  let brIn := I.canonBridge (pfx.getLast hpfx_ne) (wnd.head?.getD Vertex.dest)
  let h₂ := if i₂ < j₂ then
      if i₂ + 1 < j₂ then composeChain (queryLCABST (buildLCABST ls₂) (i₂ + 1) j₂).1
        (composeChain brIn h₀) else composeChain brIn h₀
    else h₀
  have hh₂_rep : RepresentsChain h₂ (I.pathRTF (pfx ++ wnd)) := by
    dsimp only [h₂]; by_cases hlt₂ : i₂ < j₂
    · simp only [hlt₂, ↓reduceIte]
      have hwnd_ne : wnd ≠ [] := by
        rw [← List.length_pos_iff_ne_nil]
        simp only [wnd, List.length_map, List.length_take, List.length_drop]; omega
      have hbr_eq : brIn = I.canonBridge (pfx.getLast hpfx_ne) (wnd.head hwnd_ne) := by
        dsimp only [brIn]; rw [List.head?_eq_some_head hwnd_ne]; rfl
      have hwnd_eq : ((RouteVertices r₂).drop (i₂ + 1)).take (j₂ - (i₂ + 1) + 1) = wnd := by
        have hsub : (RouteVertices r₂).drop (i₂ + 1) = (r₂.drop i₂).map Vertex.cust ++ [.dest] := by
          rw [routeVertices_def, List.cons_append, List.drop_succ_cons,
            List.drop_append_of_le_length (by simp [hi₂.trans hj₂]), ← List.map_drop]
        rw [hsub, show j₂ - (i₂ + 1) + 1 = j₂ - i₂ by omega,
          List.take_append_of_le_length (by simp; omega)]; simp [wnd]
      exact representsChain_append_slice I hI hpfx_ne hwnd_ne (List.isChain_append.1 hch_all).1
        htl₂ hmap₂ hlen₂ (a := i₂ + 1) (b := j₂) (by omega) (by omega) (by omega) hwnd_eq hh₀_rep
        hbr_eq
    · simp only [hlt₂, ↓reduceIte]
      simpa [show wnd = [] by simp [wnd, show j₂ - i₂ = 0 by omega]] using hh₀_rep
  have hsfx_eq :
      ((RouteVertices r₁).drop (j₁ + 1)).take (r₁.length + 1 - (j₁ + 1) + 1) = sfx := by
    have hsub : (RouteVertices r₁).drop (j₁ + 1) = sfx := by
      rw [routeVertices_def, List.cons_append, List.drop_succ_cons,
        List.drop_append_of_le_length (by simp [hj₁]), ← List.map_drop]
    rw [hsub, List.take_of_length_le (by simp [sfx])]
  have hend := representsChain_append_slice I hI hpws_ne hsfx_ne hch_all htl₁ hmap₁ hlen₁
    (a := j₁ + 1) (b := r₁.length + 1) (by omega) (by omega) le_rfl hsfx_eq hh₂_rep rfl
  rw [I.routeRTF_def, hrv_eq]
  have hiff : (j₁ + 1 < r₁.length + 1) ↔ (j₁ < r₁.length) := by omega
  by_cases hjlt : j₁ < r₁.length
  · simp only [hjlt, ↓reduceIte]; simp only [hiff.2 hjlt, ↓reduceIte] at hend; exact hend
  · simp only [hjlt, ↓reduceIte]; simp only [mt hiff.1 hjlt, ↓reduceIte] at hend; exact hend
/-- In exact real arithmetic under `I.IsWellPosed`, `I.rankSplice` returns `⊤` if and only if the
spliced route has empty feasible departure domain `(I.routeRTF rSpliced).Dom = ∅`. -/
theorem rankSplice_eq_top_iff {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {r₁ r₂ : List C} (hch₁ : (RouteVertices r₁).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    (hch₂ : (RouteVertices r₂).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {ls₁ ls₂ : List (List (ℝ × ℝ))}
    (hrep₁ : List.Forall₂ RepresentsChain ls₁ (I.routeLeaves r₁))
    (hrep₂ : List.Forall₂ RepresentsChain ls₂ (I.routeLeaves r₂))
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ r₁.length)
    (hi₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ r₂.length)
    (hchS : (RouteVertices (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)).IsChain
      (fun u v ↦ (u, v) ∈ I.arcs)) :
    I.rankSplice (buildLCABST ls₁) (buildLCABST ls₂) r₁ r₂ i₁ j₁ i₂ j₂ = ⊤ ↔
      (I.routeRTF (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)).Dom = ∅ := by
  have hrep := representsChain_spliceChain I hI hch₁ hch₂ hrep₁ hrep₂ hi₁ hj₁ hi₂ hj₂ hchS
  rw [rankSplice_eq_match_spliceChain]
  cases hβ : spliceChain I (buildLCABST ls₁) (buildLCABST ls₂) r₁ r₂ i₁ j₁ i₂ j₂ with
  | nil =>
    rw [hβ] at hrep; simp only [true_iff, ← eq_emptyPFun_iff_dom_eq_empty]
    exact representsChain_nil_iff.1 hrep
  | cons p ps =>
    rw [hβ] at hrep; simp only [WithTop.coe_ne_top, false_iff]
    intro hdom
    have hmem : p.1 ∈ (selectedFun (p :: ps)).Dom := by
      rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
      exact hrep.1.fst_mem_Icc (List.cons_ne_nil _ _) List.mem_cons_self
    rw [hrep.2, hdom] at hmem; exact hmem
/-- When the spliced route has non-empty feasible departure domain `(I.routeRTF rSpliced).Dom`,
`I.rankSplice` equals `(I.routeMinDuration rSpliced : WithTop ℝ)`. -/
theorem rankSplice_eq_routeMinDuration {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {r₁ r₂ : List C} (hch₁ : (RouteVertices r₁).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    (hch₂ : (RouteVertices r₂).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {ls₁ ls₂ : List (List (ℝ × ℝ))}
    (hrep₁ : List.Forall₂ RepresentsChain ls₁ (I.routeLeaves r₁))
    (hrep₂ : List.Forall₂ RepresentsChain ls₂ (I.routeLeaves r₂))
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ r₁.length)
    (hi₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ r₂.length)
    (hchS : (RouteVertices (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)).IsChain
      (fun u v ↦ (u, v) ∈ I.arcs))
    (hne_dom : (I.routeRTF (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂)).Dom.Nonempty) :
    I.rankSplice (buildLCABST ls₁) (buildLCABST ls₂) r₁ r₂ i₁ j₁ i₂ j₂ =
      (I.routeMinDuration (spliceCustomers r₁ r₂ i₁ j₁ i₂ j₂) : WithTop ℝ) := by
  have hrep := representsChain_spliceChain I hI hch₁ hch₂ hrep₁ hrep₂ hi₁ hj₁ hi₂ hj₂ hchS
  rw [rankSplice_eq_match_spliceChain]
  cases hβ : spliceChain I (buildLCABST ls₁) (buildLCABST ls₂) r₁ r₂ i₁ j₁ i₂ j₂ with
  | nil =>
    rw [hβ] at hrep
    exact False.elim (hne_dom.ne_empty ((representsChain_nil_iff.1 hrep) ▸ dom_emptyPFun))
  | cons p ps =>
    rw [hβ] at hrep; simp only [WithTop.coe_inj]
    rw [← minDurationPFun_eq_chainMinDuration hrep, minDurationPFun_def, I.routeMinDuration_def,
      I.routeRDF_def]
end RoutingInstance
private lemma const_chain_spec (c : ℝ) :
    let β := [(0, c), (1, c)]
    RepresentsChain β (selectedFun β) ∧ (selectedFun β).Dom = Set.Icc 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, evalTotal (selectedFun β) t = c) ∧
      minDurationPFun (selectedFun β) = c - 1 := by
  have hp := representsChain_pair_res (p := (0, c)) (q := (1, c)) zero_lt_one le_rfl
  have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1, evalTotal (selectedFun [(0, c), (1, c)]) t = c :=
    fun t ht ↦ by rw [hp.2, evalTotal_res ht, linearInterp_def]; dsimp only; ring
  have hmin : minDurationPFun (selectedFun [(0, c), (1, c)]) = c - 1 := by
    rw [minDurationPFun_eq_chainMinDuration ⟨hp.1, rfl⟩, chainMinDuration_def]
    simp only [List.foldl_cons, List.foldl_nil]; rw [min_eq_right (by linarith)]
  exact ⟨⟨hp.1, rfl⟩, dom_selectedFun_of_ne_nil (by simp), hval, hmin⟩
private lemma comp_const_chain_eq {f : ℝ →. ℝ} {c : ℝ} (hc : c ∈ f.Dom) :
    f.comp (selectedFun [(0, c), (1, c)]) =
      selectedFun [(0, evalTotal f c), (1, evalTotal f c)] := by
  obtain ⟨_, hg_dom, hg_val, _⟩ := const_chain_spec c
  obtain ⟨_, hd_dom, hd_val, _⟩ := const_chain_spec (evalTotal f c)
  refine ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩
  · rw [dom_comp_eq, hg_dom, hd_dom]; ext t
    exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, by rw [hg_val t ht]; exact hc⟩⟩
  · have htI : t ∈ Set.Icc (0 : ℝ) 1 := by rw [dom_comp_eq, hg_dom] at ht; exact ht.1
    rw [evalTotal_comp ht, hg_val t htI, hd_val t htI]
/-- Stepwise rounding non-associativity witness: for every positive step height `H > 0`, there exist
three anchored temporal `IsNDLCF` maps `(f₃, f₂, f₁)` (`f₃` jumping by `H` at `t = 1`) whose two
exact bracketings `(f₃ ∘ f₂) ∘ f₁` and `f₃ ∘ (f₂ ∘ f₁)` both have minimum duration `0`, yet for
every positive ordinate rounding perturbation `0 < ε ≤ H` on `f₂ ∘ f₁`, the perturbed
right-bracketing `f₃ ∘ (f₂ ∘ f₁)^ε` remains anchored temporal while its minimum duration jumps to
`H`, disagreeing with `(f₃ ∘ f₂) ∘ f₁` by the full step height `H`. -/
theorem stepwise_rounding_nonassociativity_witness {H : ℝ} (hH_pos : 0 < H) :
    let β₃ : List (ℝ × ℝ) := [(0, 0), (1, 1), (1, 1 + H), (1 + H, 1 + H)]
    let β₂ : List (ℝ × ℝ) := [(0, 0), (1 + H, 1 + H)]
    let β₁ : List (ℝ × ℝ) := [(0, 1), (1, 1)]
    let f₃ := selectedFun β₃; let f₂ := selectedFun β₂; let f₁ := selectedFun β₁
    IsAnchoredTemporal 0 f₃ ∧ IsAnchoredTemporal 0 f₂ ∧ IsAnchoredTemporal 0 f₁ ∧
      minDurationPFun ((f₃.comp f₂).comp f₁) = 0 ∧ minDurationPFun (f₃.comp (f₂.comp f₁)) = 0 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ H →
        let g_pert := selectedFun [(0, 1 + ε), (1, 1 + ε)]
        IsAnchoredTemporal 0 g_pert ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, evalTotal g_pert t = evalTotal (f₂.comp f₁) t + ε) ∧
          minDurationPFun (f₃.comp g_pert) - minDurationPFun ((f₃.comp f₂).comp f₁) = H := by
  intro β₃ β₂ β₁ f₃ f₂ f₁
  have hβ₃ : IsBreakpointChain β₃ := isBreakpointChain_iff.2 (List.isChain_cons_cons.2
    ⟨⟨zero_le_one, zero_le_one, by simp⟩, List.isChain_cons_cons.2 ⟨⟨le_rfl, by linarith,
      fun h ↦ by linarith [congrArg Prod.snd h]⟩, List.isChain_pair.2 ⟨by linarith, le_rfl,
        fun h ↦ by linarith [congrArg Prod.fst h]⟩⟩⟩)
  have hf₂_id : f₂ = idOn (Set.Icc 0 (1 + H)) :=
    (selectedFun_pair_id (by linarith : (0 : ℝ) < 1 + H)).2
  obtain ⟨hp₁, hf₁_dom, hf₁_val, hmin_f₁⟩ := const_chain_spec 1
  have hf₃_dom : f₃.Dom = Set.Icc 0 (1 + H) := dom_selectedFun_of_ne_nil (by simp [β₃])
  have hf₃_at_1 : evalTotal f₃ 1 = 1 :=
    evalTotal_selectedFun_at_first hβ₃ (β₁ := [(0, 0)]) (β₂ := [(1, 1 + H), (1 + H,
      1 + H)]) rfl (by simp)
  have hf₃_gt_1 : ∀ x ∈ Set.Ioc 1 (1 + H), evalTotal f₃ x = 1 + H := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact evalTotal_selectedFun_at_first hβ₃ (β₁ := [(0, 0), (1, 1), (1, 1 + H)]) (β₂ := []) rfl
        (fun r hr ↦ by
          rcases List.mem_cons.1 hr with rfl | h1
          · simp; linarith
          · rcases List.mem_cons.1 h1 with rfl | h2 <;> simp_all)
    · rw [evalTotal_selectedFun_between hβ₃ (β₁ := [(0, 0), (1, 1)]) (β₂ := []) rfl ⟨hx.1, hlt⟩,
        linearInterp_def]; dsimp only; ring
  have hf₃_anc : IsAnchoredTemporal 0 f₃ :=
    isAnchoredTemporal_of_dom_Icc (isNDLCF_selectedFun hβ₃) (by linarith) hf₃_dom fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt0
      · simpa [β₃] using (evalTotal_selectedFun_head hβ₃ (by simp [β₃])).symm.le
      · rcases lt_trichotomy t 1 with ht1 | rfl | h1t
        · rw [evalTotal_selectedFun_between hβ₃ (β₁ := [])
            (β₂ := [(1, 1 + H), (1 + H, 1 + H)]) rfl ⟨hgt0, ht1⟩, linearInterp_def]
          dsimp only; linarith
        · exact hf₃_at_1.symm.le
        · rw [hf₃_gt_1 t ⟨h1t, ht.2⟩]; exact ht.2
  have hf₂_anc : IsAnchoredTemporal 0 f₂ := hf₂_id ▸ isAnchoredTemporal_of_dom_Icc
    (isNDCPWLF_idOn_Icc 0 (1 + H)).isNDLCF (by linarith) (dom_idOn _)
    fun t ht ↦ (evalTotal_idOn ht).symm.le
  have hf₁_anc : IsAnchoredTemporal 0 f₁ := isAnchoredTemporal_of_dom_Icc
    (isNDLCF_selectedFun hp₁.1) zero_le_one hf₁_dom fun t ht ↦ hf₁_val t ht ▸ ht.2
  have hg_ex : f₂.comp f₁ = f₁ := by
    rw [hf₂_id, comp_const_chain_eq (by rw [dom_idOn]; exact ⟨zero_le_one, by linarith⟩),
      evalTotal_idOn (S := Set.Icc 0 (1 + H)) ⟨zero_le_one, by linarith⟩]
  have hf₃f₁ : f₃.comp f₁ = f₁ := by
    rw [comp_const_chain_eq (by rw [hf₃_dom]; exact ⟨zero_le_one, by linarith⟩), hf₃_at_1]
  have hcomp_eq : (f₃.comp f₂).comp f₁ = f₁ := by rw [PFun.comp_assoc, hg_ex, hf₃f₁]
  refine ⟨hf₃_anc, hf₂_anc, hf₁_anc, by rw [hcomp_eq, hmin_f₁, sub_self],
    by rw [hg_ex, hf₃f₁, hmin_f₁, sub_self], fun {ε} hε_pos hε_le ↦ ?_⟩
  obtain ⟨hp_p, hdom_p, hval_p, _⟩ := const_chain_spec (1 + ε)
  have hg_pert_anc : IsAnchoredTemporal 0 (selectedFun [(0, 1 + ε), (1, 1 + ε)]) :=
    isAnchoredTemporal_of_dom_Icc (isNDLCF_selectedFun hp_p.1) zero_le_one hdom_p fun t ht ↦ by
      rw [hval_p t ht]; linarith [ht.2]
  have hcomp_pert : f₃.comp (selectedFun [(0, 1 + ε), (1, 1 + ε)]) =
      selectedFun [(0, 1 + H), (1, 1 + H)] := by
    rw [comp_const_chain_eq (by rw [hf₃_dom]; exact ⟨by linarith, by linarith⟩),
      hf₃_gt_1 (1 + ε) ⟨by linarith, by linarith⟩]
  refine ⟨hg_pert_anc, fun t ht ↦ by rw [hval_p t ht, hg_ex, hf₁_val t ht], ?_⟩
  rw [hcomp_pert, (const_chain_spec (1 + H)).2.2.2, hcomp_eq, hmin_f₁]; ring
end Papers.arxiv_2609_29597
