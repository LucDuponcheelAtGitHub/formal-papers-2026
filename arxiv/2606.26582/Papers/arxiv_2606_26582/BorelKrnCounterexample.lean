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

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.SetTheory.Descriptive.UniversalProjective
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.SetTheory.Descriptive.Tree

/-!
# Erratum 9: Borel-Graph Counterexample to Kuratowski–Ryll-Nardzewski

Formal counterexample demonstrating that replacing Effros measurability by a Borel (even closed)
graph in the Kuratowski–Ryll-Nardzewski measurable selection theorem (Appendix,
`newtreeinfinite.tex`, lines 1469–1473) is false on general
non-$K_\sigma$ Polish spaces such as $\mathrm{Bool} \times \mathbb{N}^{\mathbb{N}}$.

## Main declarations

- `krnBorelCounterEx`: closed-graph correspondence from `ℕ → ℕ` to nonempty closed subsets of
  `Bool × (ℕ → ℕ)` encoding the Lusin reduction obstruction for universal $\boldsymbol{\Pi}^1_1$
  sets via well-founded descriptive trees.
- `krnBorelCounterEx_nonempty`, `krnBorelCounterEx_isClosed`,
  `krnBorelCounterEx_graph_isClosed_and_borel`: nonempty closed fibers and closed (hence Borel)
  graph of `krnBorelCounterEx`.
- `erratum9_app_krn_borelGraph_no_selector`: proof that `krnBorelCounterEx` satisfies every
  literal hypothesis of the paper's Appendix Kuratowski–Ryll-Nardzewski statement (standard
  Borel domain `ℕ → ℕ`, Polish codomain `Bool × (ℕ → ℕ)`, nonempty closed values, and closed—hence
  Borel—graph), yet admits no Borel measurable selector and fails
  `MeasureTheory.IsEffrosMeasurable`.
-/

public section

namespace Papers.arxiv_2606_26582

open Descriptive Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

section TreeEncoding

private def encodeListNat : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeListNat l) + 1

private def decodeListNat : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    have : (Nat.unpair k).2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
    (Nat.unpair k).1 :: decodeListNat (Nat.unpair k).2

private lemma decodeListNat_encodeListNat (l : List ℕ) : decodeListNat (encodeListNat l) = l := by
  induction l with
  | nil => simp [encodeListNat, decodeListNat]
  | cons a l ih =>
    simp [encodeListNat, decodeListNat, Nat.unpair_pair, ih]

private lemma encodeListNat_decodeListNat (n : ℕ) : encodeListNat (decodeListNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [decodeListNat, encodeListNat]
    | succ k =>
      have hk : (Nat.unpair k).2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      simp only [decodeListNat, encodeListNat, ih _ hk, Nat.pair_unpair]

private def listNatEquivNat : List ℕ ≃ ℕ where
  toFun := encodeListNat
  invFun := decodeListNat
  left_inv := decodeListNat_encodeListNat
  right_inv := encodeListNat_decodeListNat

private def decodeMap (σ : ℕ → ℕ) (u : List ℕ) : List ℕ :=
  listNatEquivNat.symm (σ (listNatEquivNat u))

private def IsTreeHom (U V : Descriptive.tree ℕ) (σ : ℕ → ℕ) : Prop :=
  decodeMap σ [] = [] ∧
    (∀ u : List ℕ, u ∈ U → decodeMap σ u ∈ V) ∧
    (∀ u : List ℕ, ∀ a : ℕ, u ++ [a] ∈ U →
      ∃ b : ℕ, decodeMap σ (u ++ [a]) = decodeMap σ u ++ [b])

private lemma not_isWellFounded_of_isTreeHom {U V : Descriptive.tree ℕ} {σ : ℕ → ℕ}
    (hHom : IsTreeHom U V σ) (hU : ¬ Descriptive.Tree.IsWellFounded U) :
    ¬ Descriptive.Tree.IsWellFounded V := by
  rw [Descriptive.Tree.not_isWellFounded_iff] at hU ⊢
  obtain ⟨f, hf⟩ := hU
  let pref : ℕ → List ℕ := fun n ↦ List.ofFn (fun i : Fin n ↦ f i)
  have hstep : ∀ n : ℕ, ∃ b : ℕ, decodeMap σ (pref (n + 1)) = decodeMap σ (pref n) ++ [b] := by
    intro n
    have hmem : pref n ++ [f n] ∈ U := by
      have hn1 := hf (n + 1)
      dsimp [pref]
      rwa [List.ofFn_succ', List.concat_eq_append] at hn1
    have heq : pref (n + 1) = pref n ++ [f n] := by
      dsimp [pref]
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
    rw [heq]
    exact hHom.2.2 (pref n) (f n) hmem
  choose g hg using hstep
  refine ⟨g, fun n ↦ ?_⟩
  have hpath : decodeMap σ (pref n) = List.ofFn (fun i : Fin n ↦ g i) := by
    induction n with
    | zero => simpa [pref] using hHom.1
    | succ n ih =>
      rw [hg n, ih, List.ofFn_succ', List.concat_eq_append]
      simp
  exact hpath ▸ hHom.2.1 (pref n) (hf n)

private lemma exists_isTreeHom_of_not_isWellFounded (U : Descriptive.tree ℕ)
    {V : Descriptive.tree ℕ} (hV : ¬ Descriptive.Tree.IsWellFounded V) :
    ∃ σ : ℕ → ℕ, IsTreeHom U V σ := by
  rw [Descriptive.Tree.not_isWellFounded_iff] at hV
  obtain ⟨g, hg⟩ := hV
  refine ⟨fun n ↦ listNatEquivNat (List.ofFn (fun i : Fin (listNatEquivNat.symm n).length ↦ g i)),
    ?_, ?_, ?_⟩
  · simp [decodeMap]
  · intro u _
    simpa [decodeMap] using hg u.length
  · intro u a _
    refine ⟨g u.length, ?_⟩
    simp only [decodeMap, listNatEquivNat.symm_apply_apply, List.length_append,
      List.length_singleton]
    change List.ofFn (fun i : Fin (u.length + 1) ↦ g i.1) =
      List.ofFn (fun i : Fin u.length ↦ g i.1) ++ [g u.length]
    rw [List.ofFn_succ', List.concat_eq_append]
    simp

private lemma exists_child_rank_le {U V : Descriptive.tree ℕ}
    (hU : Descriptive.Tree.IsWellFounded U) (hV : Descriptive.Tree.IsWellFounded V)
    {u v : List ℕ} (hu : u ∈ U) (hv : v ∈ V)
    (hrank : Descriptive.Tree.rank (Descriptive.Tree.subAt U u) ≤
      Descriptive.Tree.rank (Descriptive.Tree.subAt V v))
    {a : ℕ} (hua : u ++ [a] ∈ U) :
    ∃ b : ℕ, v ++ [b] ∈ V ∧
      Descriptive.Tree.rank (Descriptive.Tree.subAt U (u ++ [a])) ≤
        Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b])) := by
  have hU_eq : Descriptive.Tree.rank (Descriptive.Tree.subAt U u) =
      Order.succ (⨆ x : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt U (u ++ [x]))) :=
    hU.rank_subAt_eq_succ_iSup hu
  have hV_eq : Descriptive.Tree.rank (Descriptive.Tree.subAt V v) =
      Order.succ (⨆ b : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b]))) :=
    hV.rank_subAt_eq_succ_iSup hv
  have hua_succ :
      Descriptive.Tree.rank (Descriptive.Tree.subAt U (u ++ [a])) =
        Order.succ
          (⨆ y : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt U ((u ++ [a]) ++ [y]))) :=
    hU.rank_subAt_eq_succ_iSup hua
  set α : Ordinal.{0} :=
    ⨆ y : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt U ((u ++ [a]) ++ [y]))
  have hle_sup : Order.succ α ≤
      ⨆ x : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt U (u ++ [x])) := by
    rw [← hua_succ]
    exact Ordinal.le_iSup
      (fun x : ℕ ↦ Descriptive.Tree.rank (Descriptive.Tree.subAt U (u ++ [x]))) a
  have hlt_V : Order.succ α < Descriptive.Tree.rank (Descriptive.Tree.subAt V v) :=
    (hle_sup.trans_lt (hU_eq ▸ Order.lt_succ _)).trans_le hrank
  rw [hV_eq, Order.lt_succ_iff] at hlt_V
  have hlt_sup : α < ⨆ b : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b])) :=
    (Order.lt_succ α).trans_le hlt_V
  have hex : ∃ b : ℕ, α < Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b])) := by
    by_contra! hle
    exact not_lt_of_ge (Ordinal.iSup_le hle) hlt_sup
  obtain ⟨b, hb⟩ := hex
  have hle_b : Order.succ α ≤ Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b])) :=
    Order.succ_le_of_lt hb
  have hvb_pos : 0 < Descriptive.Tree.rank (Descriptive.Tree.subAt V (v ++ [b])) :=
    (zero_le.trans_lt (Order.lt_succ α)).trans_le hle_b
  have hvb : v ++ [b] ∈ V := by
    by_contra hnot
    rw [Descriptive.Tree.rank_subAt_eq_zero_of_notMem hnot] at hvb_pos
    exact lt_irrefl _ hvb_pos
  exact ⟨b, hvb, hua_succ ▸ hle_b⟩

private noncomputable def homRec {U V : Descriptive.tree ℕ}
    (hU : Descriptive.Tree.IsWellFounded U) (hV : Descriptive.Tree.IsWellFounded V)
    (hrootV : [] ∈ V) (hr : Descriptive.Tree.rank U ≤ Descriptive.Tree.rank V) :
    ∀ (n : ℕ) (w : List ℕ),
      {v : List ℕ // w.length = n → w ∈ U → v ∈ V ∧
        Descriptive.Tree.rank (Descriptive.Tree.subAt U w) ≤
          Descriptive.Tree.rank (Descriptive.Tree.subAt V v)}
  | 0, w =>
    ⟨[], fun hw _ ↦ by
      cases w with
      | nil => exact ⟨hrootV, by simpa using hr⟩
      | cons _ _ => simp at hw⟩
  | n + 1, w => by
    classical
    exact match hrev : w.reverse with
    | [] => ⟨[], fun hw _ ↦ by
        have : w = [] := List.reverse_eq_nil_iff.mp hrev
        simp [this] at hw⟩
    | a :: r =>
      let u := r.reverse
      let prev := homRec hU hV hrootV hr n u
      let pick : ℕ :=
        if h : u.length = n ∧ u ++ [a] ∈ U then
          have huU : u ∈ U := Descriptive.Tree.mem_of_append h.2
          (exists_child_rank_le hU hV huU (prev.2 h.1 huU).1 (prev.2 h.1 huU).2 h.2).choose
        else 0
      ⟨prev.1 ++ [pick], fun hw hwU ↦ by
        have hwa : w = u ++ [a] := by
          have := congrArg List.reverse hrev
          simpa [u] using this
        have hu_len : u.length = n := by
          have := congrArg List.length hwa
          simp only [hw, List.length_append, List.length_singleton] at this
          omega
        have hua : u ++ [a] ∈ U := hwa ▸ hwU
        have huU : u ∈ U := Descriptive.Tree.mem_of_append hua
        have hcond : u.length = n ∧ u ++ [a] ∈ U := ⟨hu_len, hua⟩
        rw [hwa]
        dsimp [pick]
        split_ifs
        exact (exists_child_rank_le hU hV huU (prev.2 hu_len huU).1
          (prev.2 hu_len huU).2 hua).choose_spec⟩

private lemma exists_isTreeHom_of_rank_le {U V : Descriptive.tree ℕ}
    (hU : Descriptive.Tree.IsWellFounded U) (hV : Descriptive.Tree.IsWellFounded V)
    (hr : Descriptive.Tree.rank U ≤ Descriptive.Tree.rank V) :
    ∃ σ : ℕ → ℕ, IsTreeHom U V σ := by
  classical
  by_cases hroot : [] ∈ U
  · have hposV : 0 < Descriptive.Tree.rank V := (hU.rank_pos hroot).trans_le hr
    have hrootV : [] ∈ V := by
      by_contra hnot
      rw [Descriptive.Tree.rank_eq_zero_of_notMem hnot] at hposV
      exact lt_irrefl _ hposV
    let φ : List ℕ → List ℕ := fun u ↦ (homRec hU hV hrootV hr u.length u).1
    refine ⟨fun n ↦ listNatEquivNat (φ (listNatEquivNat.symm n)), ?_, ?_, ?_⟩
    · simp [decodeMap, φ, homRec]
    · intro u huU
      have hspec := (homRec hU hV hrootV hr u.length u).2 rfl huU
      simpa [decodeMap, φ] using hspec.1
    · intro u a hua
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      have hrev : (u ++ [a]).reverse = a :: u.reverse := by simp
      have hcongr : ∀ m : ℕ, (u ++ [a]).length = m →
          (homRec hU hV hrootV hr (u ++ [a]).length (u ++ [a])).1 =
            (homRec hU hV hrootV hr m (u ++ [a])).1 := fun m hm ↦ by
        subst hm; rfl
      have hstep : ∃ b : ℕ, φ (u ++ [a]) = φ u ++ [b] := by
        dsimp only [φ]
        rw [hcongr (u.length + 1) hlen, homRec.eq_2]
        split
        next heq => rw [hrev] at heq; cases heq
        next a' r' heq =>
          rw [hrev] at heq
          injection heq with ha' hr'
          have hu' : r'.reverse = u := by rw [← hr', List.reverse_reverse]
          cases hu'
          exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hstep
      refine ⟨b, ?_⟩
      simpa [decodeMap] using hb
  · refine ⟨fun _ ↦ listNatEquivNat [], ?_, ?_, ?_⟩
    · simp [decodeMap]
    · intro u hu
      exact absurd (Descriptive.Tree.mem_of_prefix u.nil_prefix hu) hroot
    · intro u a hua
      exact absurd (Descriptive.Tree.mem_of_prefix (u ++ [a]).nil_prefix hua) hroot

end TreeEncoding

section ClosedTreeReduction

private def KUniv : Set (((ℕ → ℕ) × (ℕ → ℕ)) × (ℕ → ℕ)) :=
  (fun q : ((ℕ → ℕ) × (ℕ → ℕ)) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
    Descriptive.universalClosedSet ((ℕ → ℕ) × (ℕ → ℕ))

private lemma isClosed_KUniv : IsClosed KUniv := by
  refine Descriptive.isClosed_universalClosedSet.preimage ?_
  exact (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

private lemma mem_universalProjectivePi_one_iff {α z : ℕ → ℕ} :
    (α, z) ∈ Descriptive.universalProjectivePi 1 (ℕ → ℕ) ↔ (α, z) ∉ Prod.fst '' KUniv := by
  rw [Descriptive.mem_universalProjectivePi, Descriptive.universalProjectiveSigma_one_def]
  rfl

private def treeOfClosed (α z : ℕ → ℕ) : Descriptive.tree ℕ where
  val := {u : List ℕ | ∃ α' z' β' : ℕ → ℕ, ((α', z'), β') ∈ KUniv ∧
    ∀ i : ℕ, ∀ hi : i < u.length, α' i = α i ∧ z' i = z i ∧ β' i = u[i]}
  property := by
    rintro u a ⟨α', z', β', hK, hmatch⟩
    refine ⟨α', z', β', hK, fun i hi ↦ ?_⟩
    have hi' : i < (u ++ [a]).length := Nat.lt_of_lt_of_le hi (by simp)
    obtain ⟨h1, h2, h3⟩ := hmatch i hi'
    refine ⟨h1, h2, ?_⟩
    simpa [List.getElem_append_left hi] using h3

private lemma isClopen_treeOfClosed_mem (u : List ℕ) :
    IsClopen {p : (ℕ → ℕ) × (ℕ → ℕ) | u ∈ treeOfClosed p.1 p.2} := by
  have hnb : ∀ p₀ : (ℕ → ℕ) × (ℕ → ℕ),
      ∃ U : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsOpen U ∧ p₀ ∈ U ∧
        ∀ q ∈ U, (u ∈ treeOfClosed q.1 q.2 ↔ u ∈ treeOfClosed p₀.1 p₀.2) := by
    intro p₀
    let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
      ⋂ i ∈ Finset.range u.length,
        (((fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.1 i) ⁻¹' {p₀.1 i}) ∩
          ((fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.2 i) ⁻¹' {p₀.2 i}))
    have hU : IsOpen U := isOpen_biInter_finset fun i _ ↦
      ((isOpen_discrete {p₀.1 i}).preimage ((continuous_apply i).comp continuous_fst)).inter
        ((isOpen_discrete {p₀.2 i}).preimage ((continuous_apply i).comp continuous_snd))
    have hp₀ : p₀ ∈ U := by
      simp [U]
    refine ⟨U, hU, hp₀, fun q hq ↦ ?_⟩
    have hagree : ∀ i < u.length, q.1 i = p₀.1 i ∧ q.2 i = p₀.2 i := fun i hi ↦
      Set.mem_iInter₂.mp hq i (Finset.mem_range.mpr hi)
    constructor
    · rintro ⟨α', z', β', hK, hmatch⟩
      exact ⟨α', z', β', hK, fun i hi ↦ by
        obtain ⟨h1, h2, h3⟩ := hmatch i hi
        obtain ⟨hq1, hq2⟩ := hagree i hi
        exact ⟨h1.trans hq1, h2.trans hq2, h3⟩⟩
    · rintro ⟨α', z', β', hK, hmatch⟩
      exact ⟨α', z', β', hK, fun i hi ↦ by
        obtain ⟨h1, h2, h3⟩ := hmatch i hi
        obtain ⟨hq1, hq2⟩ := hagree i hi
        exact ⟨h1.trans hq1.symm, h2.trans hq2.symm, h3⟩⟩
  have hopen : IsOpen {p : (ℕ → ℕ) × (ℕ → ℕ) | u ∈ treeOfClosed p.1 p.2} := by
    rw [isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    obtain ⟨U, hU, hp₀U, hiff⟩ := hnb p₀
    exact ⟨U, fun q hq ↦ (hiff q hq).mpr hp₀, hU, hp₀U⟩
  have hopen_c : IsOpen ({p : (ℕ → ℕ) × (ℕ → ℕ) | u ∈ treeOfClosed p.1 p.2}ᶜ) := by
    rw [isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    obtain ⟨U, hU, hp₀U, hiff⟩ := hnb p₀
    exact ⟨U, fun q hq hmem ↦ hp₀ ((hiff q hq).mp hmem), hU, hp₀U⟩
  exact ⟨isOpen_compl_iff.mp hopen_c, hopen⟩

private lemma isWellFounded_treeOfClosed_iff {α z : ℕ → ℕ} :
    Descriptive.Tree.IsWellFounded (treeOfClosed α z) ↔
      (α, z) ∈ Descriptive.universalProjectivePi 1 (ℕ → ℕ) := by
  rw [mem_universalProjectivePi_one_iff, ← not_iff_not, not_not,
    Descriptive.Tree.not_isWellFounded_iff]
  constructor
  · rintro ⟨β, hβ⟩
    have hstep : ∀ n : ℕ, ∃ α' z' β' : ℕ → ℕ, ((α', z'), β') ∈ KUniv ∧
        ∀ i < n, α' i = α i ∧ z' i = z i ∧ β' i = β i := by
      intro n
      have hn : List.ofFn (fun i : Fin n ↦ β i.1) ∈ treeOfClosed α z := hβ n
      obtain ⟨α', z', β', hK, hmatch⟩ := hn
      refine ⟨α', z', β', hK, fun i hi ↦ ?_⟩
      have hi' : i < (List.ofFn (fun j : Fin n ↦ β j.1)).length := by simpa using hi
      obtain ⟨h1, h2, h3⟩ := hmatch i hi'
      refine ⟨h1, h2, ?_⟩
      simpa [List.getElem_ofFn] using h3
    choose αs hstep1 using hstep
    choose zs hstep2 using hstep1
    choose βs hK hmatch using hstep2
    have hα_lim : Tendsto αs atTop (𝓝 α) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦
        (hmatch n i (by omega)).1
    have hz_lim : Tendsto zs atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦
        (hmatch n i (by omega)).2.1
    have hβ_lim : Tendsto βs atTop (𝓝 β) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦
        (hmatch n i (by omega)).2.2
    have hlim : Tendsto (fun n ↦ ((αs n, zs n), βs n)) atTop (𝓝 ((α, z), β)) :=
      (hα_lim.prodMk_nhds hz_lim).prodMk_nhds hβ_lim
    exact ⟨((α, z), β), isClosed_KUniv.mem_of_tendsto hlim (Eventually.of_forall hK), rfl⟩
  · rintro ⟨⟨⟨α', z'⟩, β⟩, hK, hfst⟩
    dsimp only at hfst
    cases hfst
    refine ⟨β, fun n ↦ ⟨α, z, β, hK, fun i hi ↦ ?_⟩⟩
    simp only [List.getElem_ofFn, and_self]

private def treeS (γ : ℕ → ℕ) : Descriptive.tree ℕ :=
  treeOfClosed (Descriptive.baireProdHomeomorph.symm γ).1 γ

private def treeT (γ : ℕ → ℕ) : Descriptive.tree ℕ :=
  treeOfClosed (Descriptive.baireProdHomeomorph.symm γ).2 γ

private lemma isClopen_treeS_mem (u : List ℕ) :
    IsClopen {γ : ℕ → ℕ | u ∈ treeS γ} := by
  have hcont : Continuous (fun γ : ℕ → ℕ ↦ ((Descriptive.baireProdHomeomorph.symm γ).1, γ)) :=
    (continuous_fst.comp Descriptive.baireProdHomeomorph.symm.continuous).prodMk continuous_id
  exact (isClopen_treeOfClosed_mem u).preimage hcont

private lemma isClopen_treeT_mem (u : List ℕ) :
    IsClopen {γ : ℕ → ℕ | u ∈ treeT γ} := by
  have hcont : Continuous (fun γ : ℕ → ℕ ↦ ((Descriptive.baireProdHomeomorph.symm γ).2, γ)) :=
    (continuous_snd.comp Descriptive.baireProdHomeomorph.symm.continuous).prodMk continuous_id
  exact (isClopen_treeOfClosed_mem u).preimage hcont

private lemma isClosed_setOf_isTreeHom {α : Type*} [TopologicalSpace α]
    (U V : α → Descriptive.tree ℕ)
    (hU : ∀ u : List ℕ, IsClopen {x : α | u ∈ U x})
    (hV : ∀ u : List ℕ, IsClopen {x : α | u ∈ V x}) :
    IsClosed {p : α × (ℕ → ℕ) | IsTreeHom (U p.1) (V p.1) p.2} := by
  let A₀ : Set (α × (ℕ → ℕ)) :=
    (fun p : α × (ℕ → ℕ) ↦ p.2 (listNatEquivNat [])) ⁻¹' {listNatEquivNat []}
  let A₁ : List ℕ → ℕ → Set (α × (ℕ → ℕ)) := fun u k ↦
    {p | u ∈ U p.1 → p.2 (listNatEquivNat u) = k → listNatEquivNat.symm k ∈ V p.1}
  let A₂ : List ℕ → ℕ → Set (α × (ℕ → ℕ)) := fun u a ↦
    {p | u ++ [a] ∈ U p.1 → ∃ b : ℕ,
      listNatEquivNat.symm (p.2 (listNatEquivNat (u ++ [a]))) =
        listNatEquivNat.symm (p.2 (listNatEquivNat u)) ++ [b]}
  have heq : {p : α × (ℕ → ℕ) | IsTreeHom (U p.1) (V p.1) p.2} =
      A₀ ∩ (⋂ u : List ℕ, ⋂ k : ℕ, A₁ u k) ∩ (⋂ u : List ℕ, ⋂ a : ℕ, A₂ u a) := by
    ext ⟨x, σ⟩
    simp only [A₀, A₁, A₂, IsTreeHom, decodeMap, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨?_, fun u k hu hk ↦ ?_⟩, fun u a hua ↦ h2 u a hua⟩
      · simpa [listNatEquivNat.right_inv] using congrArg listNatEquivNat h0
      · exact hk ▸ h1 u hu
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨?_, fun u hu ↦ h1 u (σ (listNatEquivNat u)) hu rfl, h2⟩
      simpa [listNatEquivNat.left_inv] using congrArg listNatEquivNat.symm h0
  rw [heq]
  have hA₀ : IsClosed A₀ :=
    (isClosed_discrete {listNatEquivNat []}).preimage
      ((continuous_apply (listNatEquivNat [])).comp continuous_snd)
  have hA₁ : ∀ u k, IsClosed (A₁ u k) := fun u k ↦ by
    have heq₁ : A₁ u k =
        ({p : α × (ℕ → ℕ) | u ∈ U p.1}ᶜ) ∪
          (((fun p : α × (ℕ → ℕ) ↦ p.2 (listNatEquivNat u)) ⁻¹' {k})ᶜ) ∪
          {p : α × (ℕ → ℕ) | listNatEquivNat.symm k ∈ V p.1} := by
      ext p; simp only [A₁, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]; tauto
    rw [heq₁]
    have c1 : IsClosed {p : α × (ℕ → ℕ) | u ∈ U p.1}ᶜ :=
      ((hU u).preimage continuous_fst).isOpen.isClosed_compl
    have c2 : IsClosed (((fun p : α × (ℕ → ℕ) ↦ p.2 (listNatEquivNat u)) ⁻¹' {k})ᶜ) :=
      ((isOpen_discrete {k}).preimage
        ((continuous_apply (listNatEquivNat u)).comp continuous_snd)).isClosed_compl
    have c3 : IsClosed {p : α × (ℕ → ℕ) | listNatEquivNat.symm k ∈ V p.1} :=
      ((hV (listNatEquivNat.symm k)).preimage continuous_fst).isClosed
    exact (c1.union c2).union c3
  have hA₂ : ∀ u a, IsClosed (A₂ u a) := fun u a ↦ by
    let P : Set (ℕ × ℕ) :=
      {q | ∃ b : ℕ, listNatEquivNat.symm q.2 = listNatEquivNat.symm q.1 ++ [b]}
    have heq₂ : A₂ u a =
        ({p : α × (ℕ → ℕ) | u ++ [a] ∈ U p.1}ᶜ) ∪
          ((fun p : α × (ℕ → ℕ) ↦
              (p.2 (listNatEquivNat u), p.2 (listNatEquivNat (u ++ [a])))) ⁻¹' P) := by
      ext p; simp only [A₂, P, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_ofPred_eq]; tauto
    rw [heq₂]
    have c1 : IsClosed {p : α × (ℕ → ℕ) | u ++ [a] ∈ U p.1}ᶜ :=
      ((hU (u ++ [a])).preimage continuous_fst).isOpen.isClosed_compl
    have c2 : IsClosed ((fun p : α × (ℕ → ℕ) ↦
        (p.2 (listNatEquivNat u), p.2 (listNatEquivNat (u ++ [a])))) ⁻¹' P) :=
      (isClosed_discrete P).preimage
        (((continuous_apply (listNatEquivNat u)).comp continuous_snd).prodMk
          ((continuous_apply (listNatEquivNat (u ++ [a]))).comp continuous_snd))
    exact c1.union c2
  exact (hA₀.inter (isClosed_iInter fun u ↦ isClosed_iInter (hA₁ u))).inter
    (isClosed_iInter fun u ↦ isClosed_iInter (hA₂ u))

private def closedBranchZero : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | IsTreeHom (treeT p.1) (treeS p.1) p.2}

private def closedBranchOne : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | ([] ∈ treeT p.1 ∧ [] ∉ treeS p.1) ∨
    ([p.2 0] ∈ treeT p.1 ∧
      IsTreeHom (treeS p.1) (Descriptive.Tree.subAt (treeT p.1) [p.2 0])
        (fun n ↦ p.2 (n + 1)))}

private lemma isClosed_closedBranchZero : IsClosed closedBranchZero :=
  isClosed_setOf_isTreeHom treeT treeS isClopen_treeT_mem isClopen_treeS_mem

private lemma isClosed_closedBranchOne : IsClosed closedBranchOne := by
  let L : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | [] ∈ treeT p.1 ∧ [] ∉ treeS p.1}
  let R : ℕ → Set ((ℕ → ℕ) × (ℕ → ℕ)) := fun b₀ ↦
    {p | p.2 0 = b₀ → [b₀] ∈ treeT p.1 ∧
      IsTreeHom (treeS p.1) (Descriptive.Tree.subAt (treeT p.1) [b₀])
        (fun n ↦ p.2 (n + 1))}
  have heq : closedBranchOne = L ∪ (⋂ b₀ : ℕ, R b₀) := by
    ext ⟨γ, β⟩
    simp only [closedBranchOne, L, R, Set.mem_union, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro (hL | ⟨hT, hHom⟩)
      · exact Or.inl hL
      · exact Or.inr fun b₀ hb₀ ↦ hb₀ ▸ ⟨hT, hHom⟩
    · rintro (hL | hR)
      · exact Or.inl hL
      · exact Or.inr (hR (β 0) rfl)
  rw [heq]
  have hL : IsClosed L :=
    ((isClopen_treeT_mem []).isClosed.preimage continuous_fst).inter
      ((isClopen_treeS_mem []).isOpen.isClosed_compl.preimage continuous_fst)
  have hR : ∀ b₀ : ℕ, IsClosed (R b₀) := fun b₀ ↦ by
    let shift : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ) :=
      fun p ↦ (p.1, fun n ↦ p.2 (n + 1))
    have hshift : Continuous shift :=
      continuous_fst.prodMk (continuous_pi fun n ↦ (continuous_apply (n + 1)).comp continuous_snd)
    have hHomClosed : IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) |
        IsTreeHom (treeS p.1) (Descriptive.Tree.subAt (treeT p.1) [b₀]) p.2} :=
      isClosed_setOf_isTreeHom treeS (fun γ ↦ Descriptive.Tree.subAt (treeT γ) [b₀])
        isClopen_treeS_mem fun u ↦ by
          simpa only [Descriptive.Tree.mem_subAt] using isClopen_treeT_mem ([b₀] ++ u)
    have heqR : R b₀ =
        (((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.2 0) ⁻¹' {b₀})ᶜ) ∪
          (({p : (ℕ → ℕ) × (ℕ → ℕ) | [b₀] ∈ treeT p.1}) ∩
            (shift ⁻¹' {p : (ℕ → ℕ) × (ℕ → ℕ) |
              IsTreeHom (treeS p.1) (Descriptive.Tree.subAt (treeT p.1) [b₀]) p.2})) := by
      ext p; simp only [R, shift, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]; tauto
    rw [heqR]
    have c1 : IsClosed (((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.2 0) ⁻¹' {b₀})ᶜ) :=
      ((isOpen_discrete {b₀}).preimage ((continuous_apply 0).comp continuous_snd)).isClosed_compl
    have c2 : IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) | [b₀] ∈ treeT p.1} :=
      (isClopen_treeT_mem [b₀]).isClosed.preimage continuous_fst
    exact c1.union (c2.inter (hHomClosed.preimage hshift))
  exact hL.union (isClosed_iInter hR)

end ClosedTreeReduction

section PublicCounterexample

/-- Borel-graph (in fact closed-graph) nonempty closed-valued correspondence
`krnBorelCounterEx : (ℕ → ℕ) → Set (Bool × (ℕ → ℕ))` witnessing the failure of the Borel-graph
formulation of Kuratowski–Ryll-Nardzewski (`newtreeinfinite.tex`, lines 1469–1473) on the
non-$K_\sigma$ Polish space `Bool × (ℕ → ℕ)`. -/
def krnBorelCounterEx (γ : ℕ → ℕ) : Set (Bool × (ℕ → ℕ)) :=
  {p | (p.1 = false ∧ (γ, p.2) ∈ closedBranchZero) ∨
    (p.1 = true ∧ (γ, p.2) ∈ closedBranchOne)}

private lemma mem_krnBorelCounterEx_iff {γ : ℕ → ℕ} {p : Bool × (ℕ → ℕ)} :
    p ∈ krnBorelCounterEx γ ↔
      (p.1 = false ∧ (γ, p.2) ∈ closedBranchZero) ∨
        (p.1 = true ∧ (γ, p.2) ∈ closedBranchOne) :=
  Iff.rfl

/-- Every fiber `krnBorelCounterEx γ` is nonempty. -/
theorem krnBorelCounterEx_nonempty (γ : ℕ → ℕ) : (krnBorelCounterEx γ).Nonempty := by
  by_cases hS : Descriptive.Tree.IsWellFounded (treeS γ)
  · by_cases hT : Descriptive.Tree.IsWellFounded (treeT γ)
    · rcases le_or_gt (Descriptive.Tree.rank (treeT γ)) (Descriptive.Tree.rank (treeS γ)) with
        hle | hlt
      · obtain ⟨σ, hσ⟩ := exists_isTreeHom_of_rank_le hT hS hle
        exact ⟨(false, σ), Or.inl ⟨rfl, hσ⟩⟩
      · have hposT : 0 < Descriptive.Tree.rank (treeT γ) := zero_le.trans_lt hlt
        have hrootT : [] ∈ treeT γ := by
          by_contra hnot
          rw [Descriptive.Tree.rank_eq_zero_of_notMem hnot] at hposT
          exact lt_irrefl _ hposT
        by_cases hrootS : [] ∈ treeS γ
        · have hS_eq : Descriptive.Tree.rank (treeS γ) =
              Order.succ (⨆ x : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt (treeS γ) [x])) :=
            hS.rank_eq_succ_iSup hrootS
          have hT_eq : Descriptive.Tree.rank (treeT γ) =
              Order.succ (⨆ b : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt (treeT γ) [b])) :=
            hT.rank_eq_succ_iSup hrootT
          set α : Ordinal.{0} :=
            ⨆ x : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt (treeS γ) [x])
          rw [hS_eq, hT_eq, Order.succ_lt_succ_iff] at hlt
          have hex : ∃ b : ℕ,
              α < Descriptive.Tree.rank (Descriptive.Tree.subAt (treeT γ) [b]) := by
            by_contra! hle
            exact not_lt_of_ge (Ordinal.iSup_le hle) hlt
          obtain ⟨b₀, hb₀⟩ := hex
          have hle_b₀ : Descriptive.Tree.rank (treeS γ) ≤
              Descriptive.Tree.rank (Descriptive.Tree.subAt (treeT γ) [b₀]) := by
            rw [hS_eq]
            exact Order.succ_le_of_lt hb₀
          have hpos_b₀ : 0 < Descriptive.Tree.rank (Descriptive.Tree.subAt (treeT γ) [b₀]) :=
            (hS.rank_pos hrootS).trans_le hle_b₀
          have hmem_b₀ : [b₀] ∈ treeT γ := by
            by_contra hnot
            rw [Descriptive.Tree.rank_subAt_eq_zero_of_notMem hnot] at hpos_b₀
            exact lt_irrefl _ hpos_b₀
          obtain ⟨τ, hτ⟩ := exists_isTreeHom_of_rank_le hS (hT.subAt [b₀]) hle_b₀
          let β : ℕ → ℕ := fun n ↦ match n with | 0 => b₀ | k + 1 => τ k
          exact ⟨(true, β), Or.inr ⟨rfl, Or.inr ⟨hmem_b₀, hτ⟩⟩⟩
        · exact ⟨(true, fun _ ↦ 0), Or.inr ⟨rfl, Or.inl ⟨hrootT, hrootS⟩⟩⟩
    · obtain ⟨f, hf⟩ := Descriptive.Tree.not_isWellFounded_iff.mp hT
      have hrootT : [] ∈ treeT γ := by simpa using hf 0
      by_cases hrootS : [] ∈ treeS γ
      · have hb₀ : [f 0] ∈ treeT γ := by
          have h1 := hf 1
          simpa using h1
        have hnot_sub :
            ¬ Descriptive.Tree.IsWellFounded (Descriptive.Tree.subAt (treeT γ) [f 0]) := by
          rw [Descriptive.Tree.not_isWellFounded_iff]
          refine ⟨fun n ↦ f (n + 1), fun n ↦ ?_⟩
          rw [Descriptive.Tree.mem_subAt]
          have hfn1 := hf (n + 1)
          have heq : [f 0] ++ List.ofFn (fun i : Fin n ↦ f (i + 1)) =
              List.ofFn (fun i : Fin (n + 1) ↦ f i) := by
            rw [List.ofFn_succ]
            rfl
          exact heq ▸ hfn1
        obtain ⟨τ, hτ⟩ := exists_isTreeHom_of_not_isWellFounded (treeS γ) hnot_sub
        let β : ℕ → ℕ := fun n ↦ match n with | 0 => f 0 | k + 1 => τ k
        exact ⟨(true, β), Or.inr ⟨rfl, Or.inr ⟨hb₀, hτ⟩⟩⟩
      · exact ⟨(true, fun _ ↦ 0), Or.inr ⟨rfl, Or.inl ⟨hrootT, hrootS⟩⟩⟩
  · obtain ⟨σ, hσ⟩ := exists_isTreeHom_of_not_isWellFounded (treeT γ) hS
    exact ⟨(false, σ), Or.inl ⟨rfl, hσ⟩⟩

/-- Every fiber `krnBorelCounterEx γ` is closed in `Bool × (ℕ → ℕ)`. -/
theorem krnBorelCounterEx_isClosed (γ : ℕ → ℕ) : IsClosed (krnBorelCounterEx γ) := by
  have heq : krnBorelCounterEx γ =
      (({false} : Set Bool) ×ˢ {σ : ℕ → ℕ | (γ, σ) ∈ closedBranchZero}) ∪
      (({true} : Set Bool) ×ˢ {σ : ℕ → ℕ | (γ, σ) ∈ closedBranchOne}) := by
    ext ⟨b, σ⟩
    simp [krnBorelCounterEx]
  rw [heq]
  have h0 : IsClosed {σ : ℕ → ℕ | (γ, σ) ∈ closedBranchZero} :=
    isClosed_closedBranchZero.preimage (continuous_const.prodMk continuous_id)
  have h1 : IsClosed {σ : ℕ → ℕ | (γ, σ) ∈ closedBranchOne} :=
    isClosed_closedBranchOne.preimage (continuous_const.prodMk continuous_id)
  exact (isClosed_singleton.prod h0).union (isClosed_singleton.prod h1)

/-- The graph of `krnBorelCounterEx` is closed (and hence Borel measurable) in
`(ℕ → ℕ) × (Bool × (ℕ → ℕ))`. -/
theorem krnBorelCounterEx_graph_isClosed_and_borel :
    IsClosed {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2 ∈ krnBorelCounterEx p.1} ∧
      MeasurableSet {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2 ∈ krnBorelCounterEx p.1} := by
  have heq : {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2 ∈ krnBorelCounterEx p.1} =
      ({p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = false} ∩
        ((fun p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) ↦ (p.1, p.2.2)) ⁻¹' closedBranchZero)) ∪
      ({p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = true} ∩
        ((fun p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) ↦ (p.1, p.2.2)) ⁻¹' closedBranchOne)) := by
    ext ⟨γ, b, σ⟩
    simp [krnBorelCounterEx]
  have hclosed : IsClosed {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2 ∈ krnBorelCounterEx p.1} := by
    rw [heq]
    have hmap : Continuous (fun p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) ↦ (p.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hf : IsClosed {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = false} :=
      isClosed_singleton.preimage (continuous_fst.comp continuous_snd)
    have ht : IsClosed {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2.1 = true} :=
      isClosed_singleton.preimage (continuous_fst.comp continuous_snd)
    exact (hf.inter (isClosed_closedBranchZero.preimage hmap)).union
      (ht.inter (isClosed_closedBranchOne.preimage hmap))
  exact ⟨hclosed, hclosed.measurableSet⟩

/-- **Erratum 9** (Appendix Kuratowski–Ryll-Nardzewski): on the standard Borel space `ℕ → ℕ` and
Polish space `Bool × (ℕ → ℕ)`, `krnBorelCounterEx` has nonempty closed values and closed (hence
Borel) graph, yet admits no Borel measurable selector and is not `MeasureTheory.IsEffrosMeasurable`.
-/
theorem erratum9_app_krn_borelGraph_no_selector :
    StandardBorelSpace (ℕ → ℕ) ∧
      PolishSpace (Bool × (ℕ → ℕ)) ∧
      (∀ γ : ℕ → ℕ, (krnBorelCounterEx γ).Nonempty) ∧
      (∀ γ : ℕ → ℕ, IsClosed (krnBorelCounterEx γ)) ∧
      MeasurableSet {p : (ℕ → ℕ) × (Bool × (ℕ → ℕ)) | p.2 ∈ krnBorelCounterEx p.1} ∧
      (¬ ∃ s : (ℕ → ℕ) → Bool × (ℕ → ℕ),
        Measurable s ∧ ∀ γ : ℕ → ℕ, s γ ∈ krnBorelCounterEx γ) ∧
      ¬ MeasureTheory.IsEffrosMeasurable krnBorelCounterEx := by
  have hno : ¬ ∃ s : (ℕ → ℕ) → Bool × (ℕ → ℕ),
      Measurable s ∧ ∀ γ : ℕ → ℕ, s γ ∈ krnBorelCounterEx γ := by
    rintro ⟨s, hs_meas, hs_mem⟩
    let B : Set (ℕ → ℕ) := {γ | (s γ).1 = false}
    have hB_meas : MeasurableSet B :=
      (measurableSet_singleton false).preimage (measurable_fst.comp hs_meas)
    have hB_pi : Descriptive.IsProjectivePi 1 B := by
      rw [Descriptive.isProjectivePi_iff, Descriptive.isProjectiveSigma_one_iff_analyticSet]
      exact hB_meas.compl.analyticSet
    have hBc_pi : Descriptive.IsProjectivePi 1 Bᶜ := by
      rw [Descriptive.isProjectivePi_iff, compl_compl,
        Descriptive.isProjectiveSigma_one_iff_analyticSet]
      exact hB_meas.analyticSet
    obtain ⟨α₀, hα₀⟩ := Descriptive.exists_section_universalProjectivePi_eq hB_pi
    obtain ⟨α₁, hα₁⟩ := Descriptive.exists_section_universalProjectivePi_eq hBc_pi
    let γ : ℕ → ℕ := Descriptive.baireProdHomeomorph (α₀, α₁)
    have hS_wf : Descriptive.Tree.IsWellFounded (treeS γ) ↔ γ ∈ B := by
      change Descriptive.Tree.IsWellFounded
          (treeOfClosed (Descriptive.baireProdHomeomorph.symm γ).1 γ) ↔ γ ∈ B
      rw [isWellFounded_treeOfClosed_iff]
      have h1 : (Descriptive.baireProdHomeomorph.symm γ).1 = α₀ := by
        dsimp [γ]; simp
      rw [h1]
      exact Set.ext_iff.mp hα₀ γ
    have hT_wf : Descriptive.Tree.IsWellFounded (treeT γ) ↔ γ ∉ B := by
      change Descriptive.Tree.IsWellFounded
          (treeOfClosed (Descriptive.baireProdHomeomorph.symm γ).2 γ) ↔ γ ∈ Bᶜ
      rw [isWellFounded_treeOfClosed_iff]
      have h2 : (Descriptive.baireProdHomeomorph.symm γ).2 = α₁ := by
        dsimp [γ]; simp
      rw [h2]
      exact Set.ext_iff.mp hα₁ γ
    by_cases hγ : γ ∈ B
    · have hs0 : (s γ).1 = false := hγ
      have hmem : (γ, (s γ).2) ∈ closedBranchZero := by
        rcases mem_krnBorelCounterEx_iff.mp (hs_mem γ) with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · rw [hs0] at h1; cases h1
      have hnT : ¬ Descriptive.Tree.IsWellFounded (treeT γ) := fun h ↦ (hT_wf.mp h) hγ
      exact not_isWellFounded_of_isTreeHom hmem hnT (hS_wf.mpr hγ)
    · have hs1 : (s γ).1 = true := by
        cases h : (s γ).1
        · exact absurd h hγ
        · rfl
      have hmem : (γ, (s γ).2) ∈ closedBranchOne := by
        rcases mem_krnBorelCounterEx_iff.mp (hs_mem γ) with ⟨h0, _⟩ | ⟨_, h⟩
        · rw [hs1] at h0; cases h0
        · exact h
      have hnS : ¬ Descriptive.Tree.IsWellFounded (treeS γ) := fun h ↦ hγ (hS_wf.mp h)
      have hrootS : [] ∈ treeS γ := by
        obtain ⟨f, hf⟩ := Descriptive.Tree.not_isWellFounded_iff.mp hnS
        simpa using hf 0
      rcases hmem with ⟨_, hnotS⟩ | ⟨_, hHom⟩
      · exact hnotS hrootS
      · have hT : Descriptive.Tree.IsWellFounded (treeT γ) := hT_wf.mpr hγ
        exact not_isWellFounded_of_isTreeHom hHom hnS (hT.subAt [(s γ).2 0])
  refine ⟨inferInstance, inferInstance, krnBorelCounterEx_nonempty, krnBorelCounterEx_isClosed,
    krnBorelCounterEx_graph_isClosed_and_borel.2, hno, fun hEffros ↦ ?_⟩
  obtain ⟨s, hs⟩ := MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    krnBorelCounterEx_nonempty krnBorelCounterEx_isClosed hEffros
  exact hno ⟨s, (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).1,
    (MeasureTheory.isEverywhereMeasurableSelection_iff.mp hs).2⟩

end PublicCounterexample

end Papers.arxiv_2606_26582
