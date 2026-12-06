module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityCwSep

import Mathlib.Tactic.Linarith

/-!
# Top-Down Width-`12w` Binary Cut-Rank Decomposition (`arXiv:2604.15274`)

This module constructs `cwBuildDecomp G V w P`, a padded polynomial-time algorithm (in
`(G, V, w, P)` with unary `w, P`) that builds a flat-array binary partition tree of `V` whose every
node `W` has `GF(4)` cut-rank at most `12 * w`. Whenever `G` is acyclic with
`G.HasMixedCliqueWidth w` (`1 ≤ w`) and `2 ^ (12 * w) ≤ P`, the algorithm is guaranteed to succeed
via balanced centroid splits, Oum–Seymour cut-rank submodularity, and the 2-approximation
`gf4SepCut`.

## Main definitions

* `Papers.«arxiv-2604.15274».cwCutRank`: executable `GF(4)` cut-rank of `W ⊆ V`.
* `Papers.«arxiv-2604.15274».IsValidCwDecomp`: flat-array binary cut-rank decomposition predicate.
* `Papers.«arxiv-2604.15274».cwBuildDecomp`: padded top-down binary decomposition builder.

## Main results

* `Papers.«arxiv-2604.15274».cwCutRank_eq_cutRank`: `cwCutRank` equals `(mixedGF4Matrix G).cutRank`.
* `Papers.«arxiv-2604.15274».cwBuildDecomp_sound`: success implies `IsValidCwDecomp G V (12 * w)`.
* `Papers.«arxiv-2604.15274».cwBuildDecomp_complete`: acyclic `HasMixedCliqueWidth w` (`1 ≤ w`) and
  `2 ^ (12 * w) ≤ P` imply success.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Executable Cut-Rank, Row Basis, and Bitstring Enumeration -/

/-- `GF4` cut matrix `M_G[W, V \ W]` as a list of rows. -/
@[expose] def cwCutMatrix (G : MixedGraphInstance) (V W : List ℕ) : List (List GF4) :=
  let Wc := V.filter fun v ↦ !(decide (v ∈ W))
  W.map fun u ↦ Wc.map fun v ↦ gf4Entry G u v

/-- A row basis of `M_G[W, V \ W]` returned as a list of vertices in `W`. -/
@[expose] def cwCutBasis (G : MixedGraphInstance) (V W : List ℕ) : List ℕ :=
  let Wc := V.filter fun v ↦ !(decide (v ∈ W))
  (gf4RowBasis Wc.length (cwCutMatrix G V W)).map fun i ↦ W.getD i 0

/-- Executable `GF(4)` cut-rank of `W` in `(G, V)`. -/
@[expose] def cwCutRank (G : MixedGraphInstance) (V W : List ℕ) : ℕ :=
  (cwCutBasis G V W).length

/-- Enumerates all bitstrings of length `m`, capped at `P`. -/
@[expose] def cwBitstrings (m P : ℕ) : List (List Bool) :=
  (List.range m).foldl
    (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P) [[]]

private theorem cwBitstrings_complete (m P : ℕ) (hP : 2 ^ m ≤ P) :
    ∀ b : List Bool, b.length = m → b ∈ cwBitstrings m P := by
  have hflat_two : ∀ l : List (List Bool),
      (l.flatMap fun s ↦ [s ++ [false], s ++ [true]]).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ xs ih => simp [List.flatMap_cons, ih]; omega
  induction m with
  | zero =>
    intro b hb; rw [List.length_eq_zero_iff.mp hb]; simp [cwBitstrings]
  | succ m ih =>
    intro b hb
    have hP' : 2 ^ m ≤ P := (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)).trans hP
    have hlen_le : ∀ t, (cwBitstrings t P).length ≤ 2 ^ t := by
      intro t; induction t with
      | zero => simp [cwBitstrings]
      | succ t iht =>
        unfold cwBitstrings at iht ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have htake : ((List.flatMap (fun s ↦ [s ++ [false], s ++ [true]])
            ((List.range t).foldl
              (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P)
              [[]])).take P).length ≤
            (List.flatMap (fun s ↦ [s ++ [false], s ++ [true]])
              ((List.range t).foldl
                (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P)
                [[]])).length := by simp [List.length_take]
        rw [hflat_two] at htake
        rw [pow_succ']; omega
    have hne : b ≠ [] := fun h ↦ by simp [h] at hb
    let pre := b.dropLast
    let lst := b.getLast hne
    have hpre_len : pre.length = m := by simp [pre, hb]
    have hb_eq : b = pre ++ [lst] := (List.dropLast_append_getLast hne).symm
    have hpre_mem : pre ∈ cwBitstrings m P := ih hP' pre hpre_len
    have hflat_len :
        ((cwBitstrings m P).flatMap fun s ↦ [s ++ [false], s ++ [true]]).length ≤ P := by
      rw [hflat_two]
      have h1 := hlen_le m
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      omega
    unfold cwBitstrings at hpre_mem hflat_len ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.take_of_length_le hflat_len, List.mem_flatMap]
    refine ⟨pre, hpre_mem, ?_⟩
    rw [hb_eq]; cases lst <;> simp

/-! ### 2. Exact `cwCutBasis` / `cwCutRank` Spec and Submodularity Split Bound -/

/-- Full linear-algebraic specification of `cwCutBasis` and `cwCutRank`. -/
theorem cwCutBasis_spec (G : MixedGraphInstance) (V : List ℕ) (hV_nd : V.Nodup)
    (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices) (W : List ℕ) (hW_sub : List.Sublist W V) :
    let VG := {v // v ∈ G.vertices}
    let Ws : Set VG := {v | v.1 ∈ W}
    let S := cwCutBasis G V W
    let Ss : Set VG := {v | v.1 ∈ S}
    S.Nodup ∧
    (∀ u ∈ S, u ∈ W) ∧
    S.length = (mixedGF4Matrix G.toMixedGraph).cutRank Ws ∧
    (∀ T : Set VG, T ⊆ Ss → (mixedGF4Matrix G.toMixedGraph).blockRank T Wsᶜ = T.ncard) := by
  classical
  let VG := {v // v ∈ G.vertices}
  let _ : Fintype VG := Fintype.ofFinite VG
  let Ws : Set VG := {v | v.1 ∈ W}
  let Wc := V.filter fun v ↦ !(decide (v ∈ W))
  have hW_nd : W.Nodup := hV_nd.sublist hW_sub
  have hWc_nd : Wc.Nodup := hV_nd.filter _
  let rows := cwCutMatrix G V W
  have hrows_len : ∀ r ∈ rows, r.length = Wc.length := by
    intro r hr; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; simp [Wc]
  obtain ⟨hB_nd, hB_lt, hB_span, hB_fr⟩ := gf4RowBasis_spec rows hrows_len
  set B := gf4RowBasis Wc.length rows
  have hrows_length : rows.length = W.length := by simp [rows, cwCutMatrix]
  have hB_ltW : ∀ i ∈ B, i < W.length := fun i hi ↦ hrows_length ▸ hB_lt i hi
  let S := cwCutBasis G V W
  have hS_eq : S = B.map fun i ↦ W.getD i 0 := rfl
  have hS_nd : S.Nodup := by
    rw [hS_eq, List.nodup_map_iff_inj_on hB_nd]
    intro i hi j hj heq
    have hiW := hB_ltW i hi; have hjW := hB_ltW j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW, Option.getD_some] at heq
    exact (List.Nodup.getElem_inj_iff hW_nd).mp heq
  have hS_sub : ∀ u ∈ S, u ∈ W := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have hiW := hB_ltW i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW, Option.getD_some]
    exact List.getElem_mem hiW
  -- Bijection between `Fin Wc.length` and `Wsᶜ`:
  let colEqv : Fin Wc.length ≃ ↥Wsᶜ :=
    { toFun := fun j ↦
        have hjV : Wc[j] ∈ V := (List.mem_filter.mp (List.getElem_mem j.2)).1
        have hjW : Wc[j] ∉ W := by
          have := (List.mem_filter.mp (List.getElem_mem j.2)).2
          simpa using this
        ⟨⟨Wc[j], (hV_mem _).mp hjV⟩, hjW⟩
      invFun := fun y ↦
        have hyW : y.1.1 ∉ W := y.2
        have hyWc : y.1.1 ∈ Wc :=
          List.mem_filter.mpr ⟨(hV_mem _).mpr y.1.2, by simp [hyW]⟩
        ⟨Wc.idxOf y.1.1, List.idxOf_lt_length_iff.mpr hyWc⟩
      left_inv := fun j ↦ Fin.ext (List.Nodup.idxOf_getElem hWc_nd j.1 j.2)
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (List.getElem_idxOf _)) }
  let φ : (Fin Wc.length → GF4) ≃ₗ[GF4] (↥Wsᶜ → GF4) :=
    LinearEquiv.funCongrLeft GF4 GF4 colEqv.symm
  have hφ : ∀ (f : Fin Wc.length → GF4) (y : ↥Wsᶜ), φ f y = f (colEqv.symm y) := fun _ _ ↦ rfl
  have hrow_phi : ∀ (i : ℕ) (hi : i < W.length),
      φ (gf4ToVec Wc.length (rows.getD i [])) =
        fun y : ↥Wsᶜ ↦ mixedGF4Matrix G.toMixedGraph
          ⟨W[i], (hV_mem _).mp (hW_sub.subset (List.getElem_mem hi))⟩ y.1 := by
    intro i hi
    ext y
    rw [hφ]
    change (rows.getD i []).getD (colEqv.symm y).1 0 = _
    have hrow_get : rows.getD i [] = Wc.map fun v ↦ gf4Entry G W[i] v := by
      have hiR : i < rows.length := hrows_length ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR, Option.getD_some]
      change (W.map fun u ↦ Wc.map fun v ↦ gf4Entry G u v)[i]'(by simp [hi]) = _
      rw [List.getElem_map]
    rw [hrow_get, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_map]
    have hy_eq : Wc[(colEqv.symm y).1] = y.1.1 :=
      congrArg (fun z : ↥Wsᶜ ↦ z.1.1) (colEqv.apply_symm_apply y)
    rw [hy_eq]
    exact gf4Entry_eq_mixedGF4Matrix G
      ⟨W[i], (hV_mem _).mp (hW_sub.subset (List.getElem_mem hi))⟩ y.1
  have hmap_all : (Submodule.span GF4 (Set.range fun i : Fin rows.length ↦
      gf4ToVec Wc.length (rows.getD i.1 []))).map φ.toLinearMap =
      Submodule.span GF4 (Set.range ((mixedGF4Matrix G.toMixedGraph).submatrix
        ((↑) : Ws → VG) ((↑) : ↥Wsᶜ → VG)).row) := by
    rw [Submodule.map_span]
    congr 1; ext f; constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      have hiW : i < W.length := hrows_length ▸ hi
      exact ⟨⟨⟨W[i], (hV_mem _).mp (hW_sub.subset (List.getElem_mem hiW))⟩, List.getElem_mem hiW⟩,
        (hrow_phi i hiW).symm⟩
    · rintro ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨i, hiW, hui⟩ := List.getElem_of_mem hu
      refine ⟨gf4ToVec Wc.length (rows.getD i []), ⟨⟨i, hrows_length ▸ hiW⟩, rfl⟩, ?_⟩
      change φ (gf4ToVec Wc.length (rows.getD i [])) = _
      rw [hrow_phi i hiW]
      ext y; congr 1; exact Subtype.ext hui
  have hcut_eq : S.length = (mixedGF4Matrix G.toMixedGraph).cutRank Ws := by
    rw [hS_eq, List.length_map, hB_fr, ← φ.finrank_map_eq, hmap_all]; rfl
  refine ⟨hS_nd, hS_sub, hcut_eq, fun T hT ↦ ?_⟩
  -- Every vertex in `Ss` corresponds to an index in `B`, whose rows are linearly independent:
  let Ss : Set VG := {v | v.1 ∈ S}
  have hSs_card : Ss.ncard = B.length := by
    have himg : (Subtype.val : VG → ℕ) '' Ss = (S.toFinset : Set ℕ) := by
      ext u
      simp only [Set.mem_image, Ss, Finset.mem_coe, List.mem_toFinset]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv,
        fun hu ↦ ⟨⟨u, (hV_mem u).mp (hW_sub.subset (hS_sub u hu))⟩, hu, rfl⟩⟩
    rw [← Set.ncard_image_of_injective Ss Subtype.val_injective, himg, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hS_nd, hS_eq, List.length_map]
  have hmap_B : (Submodule.span GF4 (Set.range fun i : {x // x ∈ B} ↦
      gf4ToVec Wc.length (rows.getD i.1 []))).map φ.toLinearMap =
      Submodule.span GF4 (Set.range ((mixedGF4Matrix G.toMixedGraph).submatrix
        ((↑) : Ss → VG) ((↑) : ↥Wsᶜ → VG)).row) := by
    rw [Submodule.map_span]
    congr 1; ext f; constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      have hiW := hB_ltW i hi
      have hmemS : W[i] ∈ S := by
        rw [hS_eq, List.mem_map]
        exact ⟨i, hi,
          by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW, Option.getD_some]⟩
      exact ⟨⟨⟨W[i], (hV_mem _).mp (hW_sub.subset (List.getElem_mem hiW))⟩, hmemS⟩,
        (hrow_phi i hiW).symm⟩
    · rintro ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨i, hi, hui⟩ := List.mem_map.mp hu
      have hiW := hB_ltW i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW, Option.getD_some] at hui
      refine ⟨gf4ToVec Wc.length (rows.getD i []), ⟨⟨i, hi⟩, rfl⟩, ?_⟩
      change φ (gf4ToVec Wc.length (rows.getD i [])) = _
      rw [hrow_phi i hiW]
      ext y; congr 1; exact Subtype.ext hui
  have hSs_rk : (mixedGF4Matrix G.toMixedGraph).blockRank Ss Wsᶜ = Ss.ncard := by
    rw [Matrix.blockRank, ← hmap_B, φ.finrank_map_eq, hB_span, ← hB_fr, hSs_card]
  -- Since `blockRank Ss Wsᶜ = Ss.ncard` and `T ⊆ Ss`, subadditivity forces equality on `T`:
  have hle1 : (mixedGF4Matrix G.toMixedGraph).blockRank T Wsᶜ ≤ T.ncard :=
    Matrix.blockRank_le_ncard _ _ _
  have hle2 : (mixedGF4Matrix G.toMixedGraph).blockRank (Ss \ T) Wsᶜ ≤ (Ss \ T).ncard :=
    Matrix.blockRank_le_ncard _ _ _
  have hunion : T ∪ (Ss \ T) = Ss := Set.union_sdiff_cancel hT
  have hsubadd : (mixedGF4Matrix G.toMixedGraph).blockRank Ss Wsᶜ ≤
      (mixedGF4Matrix G.toMixedGraph).blockRank T Wsᶜ +
        (mixedGF4Matrix G.toMixedGraph).blockRank (Ss \ T) Wsᶜ := by
    calc (mixedGF4Matrix G.toMixedGraph).blockRank Ss Wsᶜ
        = (mixedGF4Matrix G.toMixedGraph).blockRank (T ∪ (Ss \ T)) Wsᶜ := by rw [hunion]
      _ ≤ _ := blockRank_union_left_le _ _ _ _
  have hcard_add : T.ncard + (Ss \ T).ncard = Ss.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite T) (Set.toFinite (Ss \ T)),
      hunion]
  change (mixedGF4Matrix G.toMixedGraph).blockRank T Wsᶜ = T.ncard
  omega

theorem cwCutRank_eq_cutRank (G : MixedGraphInstance) (V : List ℕ) (hV_nd : V.Nodup)
    (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices) (W : List ℕ) (hW_sub : List.Sublist W V) :
    cwCutRank G V W =
      (mixedGF4Matrix G.toMixedGraph).cutRank {v : {u // u ∈ G.vertices} | v.1 ∈ W} :=
  (cwCutBasis_spec G V hV_nd hV_mem W hW_sub).2.2.1

/-- **Oum–Seymour split-rank inequality**: if `S ⊆ W` is a `GF(4)` row basis of `M[W, Wᶜ]`
(`|S| = cutRank W`, every `T ⊆ S` has `blockRank T Wᶜ = |T|`), and `X` separates `A = S ∩ X` from
`B = S \ X`, then `cutRank (W ∩ X) ≤ |A| + 2 * cutRank X` and
`cutRank (W \ X) ≤ |B| + 2 * cutRank X`. -/
private theorem cutRank_split_le_of_basis {V : Type*} [Finite V] {G : MixedGraph V}
    (hacyc : G.IsAcyclic) {W S X : Set V} (hSW : S ⊆ W)
    (hS_card : S.ncard = (mixedGF4Matrix G).cutRank W)
    (hS_ind : ∀ T : Set V, T ⊆ S → (mixedGF4Matrix G).blockRank T Wᶜ = T.ncard) :
    (mixedGF4Matrix G).cutRank (W ∩ X) ≤ (S ∩ X).ncard + 2 * (mixedGF4Matrix G).cutRank X ∧
    (mixedGF4Matrix G).cutRank (W \ X) ≤ (S \ X).ncard + 2 * (mixedGF4Matrix G).cutRank X := by
  let M := mixedGF4Matrix G
  have hhalf : ∀ Y : Set V,
      M.cutRank (W ∩ Y) ≤ (S ∩ Y).ncard + 2 * M.cutRank Y := by
    intro Y
    let B := S \ Y
    have hB_rk : M.blockRank B Wᶜ = B.ncard := hS_ind B Set.sdiff_subset
    have hWc_eq : Wᶜ = (Wᶜ ∩ Y) ∪ (Wᶜ ∩ Yᶜ) := by
      ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hB_le : B.ncard ≤ M.cutRank Y + M.cutRank (W ∪ Y) := by
      rw [← hB_rk, hWc_eq]
      calc M.blockRank B ((Wᶜ ∩ Y) ∪ (Wᶜ ∩ Yᶜ))
          ≤ M.blockRank B (Wᶜ ∩ Y) + M.blockRank B (Wᶜ ∩ Yᶜ) :=
            blockRank_union_right_le M B _ _
        _ ≤ M.blockRank Yᶜ Y + M.blockRank (W ∪ Y) (W ∪ Y)ᶜ := by
            refine Nat.add_le_add ?_ ?_
            · exact Matrix.blockRank_mono M (fun _ hv ↦ hv.2) Set.inter_subset_right
            · exact Matrix.blockRank_mono M (fun _ hv ↦ Or.inl (hSW hv.1))
                (by rw [Set.compl_union])
        _ = M.cutRank Y + M.cutRank (W ∪ Y) := by
            rw [mixedGF4Matrix_blockRank_symm hacyc Yᶜ Y]; rfl
    have hsub : M.cutRank (W ∪ Y) + M.cutRank (W ∩ Y) ≤ M.cutRank W + M.cutRank Y :=
      mixedGF4Matrix_cutRank_submodular hacyc W Y
    have hS_card' : S.ncard = M.cutRank W := hS_card
    have hpart : (S ∩ Y).ncard + B.ncard = S.ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_of_subset_left Set.inter_subset_right
          disjoint_sdiff_self_right) (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]
    omega
  refine ⟨hhalf X, ?_⟩
  have h1 := hhalf Xᶜ
  rw [mixedGF4Matrix_cutRank_compl hacyc X] at h1
  simpa only [Set.sdiff_eq] using h1

/-! ### 3. Node Splitting and Flat-Array Top-Down Decomposition Builder -/

/-- Candidate partition `(W₁, W₂)` of `W` induced by bitstring `b` on row basis `S`. -/
@[expose] def cwCandSplit (G : MixedGraphInstance) (V W S : List ℕ) (b : List Bool) :
    List ℕ × List ℕ :=
  let A := ((List.range S.length).filter fun i ↦ b.getD i false).map fun i ↦ S.getD i 0
  let B := ((List.range S.length).filter fun i ↦ !(b.getD i false)).map fun i ↦ S.getD i 0
  let X := gf4SepCut G V A B
  (W.filter fun v ↦ decide (v ∈ X), W.filter fun v ↦ !(decide (v ∈ X)))

/-- Checks whether candidate bitstring `b` yields a valid width-`12 * w` split of `W`. -/
@[expose] def cwCandOk (G : MixedGraphInstance) (V W S : List ℕ) (w : ℕ) (b : List Bool) : Bool :=
  let A := ((List.range S.length).filter fun i ↦ b.getD i false).map fun i ↦ S.getD i 0
  let sp := cwCandSplit G V W S b
  decide (4 * w ≤ A.length) && decide (A.length ≤ 8 * w) &&
    !sp.1.isEmpty && !sp.2.isEmpty &&
    decide (cwCutRank G V sp.1 ≤ 12 * w) && decide (cwCutRank G V sp.2 ≤ 12 * w)

/-- Attempts to split node `W` (`2 ≤ W.length`) into two nonempty parts of cut-rank `≤ 12 * w`. -/
@[expose] def cwSplitNode (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) (W : List ℕ) :
    Bool × (List ℕ × List ℕ) :=
  let R := 12 * w
  let S := cwCutBasis G V W
  if decide (S.length < R) then
    let W₁ := [W.headD 0]
    let W₂ := W.tail
    if !(W₁.isEmpty) && !(W₂.isEmpty) &&
        decide (cwCutRank G V W₁ ≤ R) && decide (cwCutRank G V W₂ ≤ R) then
      (true, (W₁, W₂))
    else (false, ([], []))
  else
    let bits := cwBitstrings R P
    (bits.find? (cwCandOk G V W S w)).elim (false, ([], []))
      (fun b ↦ (true, cwCandSplit G V W S b))

/-- A node in the flat-array binary cut-rank decomposition: `(W, (leftIdx, rightIdx))`. -/
abbrev CwNode := List ℕ × (ℕ × ℕ)

/-- Binary encoding of a flat-array decomposition node `CwNode`. -/
@[expose] def encCwNode : CwNode ↪ List Bool :=
  encPair (encList encNat) (encPair encUnary encUnary)

/-- Parameter tuple `((G, V), (w, P))` for top-down cut-rank decomposition construction. -/
abbrev CwDecompPar := (MixedGraphInstance × List ℕ) × (ℕ × ℕ)

/-- State `((ok, cursor), nodes)` for top-down flat-array cut-rank decomposition construction. -/
abbrev CwDecompState := (Bool × ℕ) × List CwNode

/-- One top-down queue expansion step of the decomposition builder. -/
@[expose] def cwDecompStep (par : CwDecompPar) (st : CwDecompState) : CwDecompState :=
  let ok := st.1.1
  let cur := st.1.2
  let nodes := st.2
  if !ok || decide (nodes.length ≤ cur) then st
  else
    let W := (nodes.getD cur ([], (0, 0))).1
    if decide (W.length ≤ 1) then ((true, cur + 1), nodes)
    else
      let sp := cwSplitNode par.1.1 par.1.2 par.2.1 par.2.2 W
      if !sp.1 then ((false, cur), nodes)
      else
        let l := nodes.length
        let r := nodes.length + 1
        let upd := (List.range nodes.length).map fun j ↦
          if decide (j = cur) then (W, (l, r)) else nodes.getD j ([], (0, 0))
        ((true, cur + 1), upd ++ [(sp.2.1, (0, 0)), (sp.2.2, (0, 0))])

/-- Padded top-down builder returning `(ok, nodes)` where `nodes` is a flat-array binary
decomposition of `V` of `GF(4)` cut-rank at most `12 * w`. -/
@[expose] def cwBuildDecomp (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) :
    Bool × List CwNode :=
  if V.isEmpty then (true, [])
  else
    let fin := (cwDecompStep ((G, V), (w, P)))^[2 * V.length] ((true, 0), [(V, (0, 0))])
    (fin.1.1 && decide (fin.2.length ≤ fin.1.2), fin.2)

/-- Flat-array binary cut-rank decomposition invariant at width bound `R`. -/
@[expose] def IsValidCwDecomp (G : MixedGraphInstance) (V : List ℕ) (R : ℕ)
    (nodes : List CwNode) : Prop :=
  (V ≠ [] → 0 < nodes.length ∧ (nodes.getD 0 ([], (0, 0))).1 = V) ∧
  ∀ j (hj : j < nodes.length),
    let nd := nodes[j]
    List.Sublist nd.1 V ∧
    1 ≤ nd.1.length ∧
    cwCutRank G V nd.1 ≤ R ∧
    (2 ≤ nd.1.length →
      ∃ (hl : nd.2.1 < nodes.length) (hr : nd.2.2 < nodes.length),
        j < nd.2.1 ∧ j < nd.2.2 ∧
        (∀ v, v ∈ nd.1 ↔ v ∈ nodes[nd.2.1].1 ∨ v ∈ nodes[nd.2.2].1) ∧
        (∀ v, v ∈ nodes[nd.2.1].1 → v ∉ nodes[nd.2.2].1))

/-! ### 4. Soundness and Completeness of `cwSplitNode` and `cwBuildDecomp` -/

private theorem cwSplitNode_sound (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) (W : List ℕ)
    (hW_nd : W.Nodup) (hW_len : 2 ≤ W.length)
    (hok : (cwSplitNode G V w P W).1 = true) :
    let sp := (cwSplitNode G V w P W).2
    List.Sublist sp.1 W ∧ List.Sublist sp.2 W ∧
    1 ≤ sp.1.length ∧ 1 ≤ sp.2.length ∧
    cwCutRank G V sp.1 ≤ 12 * w ∧ cwCutRank G V sp.2 ≤ 12 * w ∧
    (∀ v, v ∈ W ↔ v ∈ sp.1 ∨ v ∈ sp.2) ∧
    (∀ v, v ∈ sp.1 → v ∉ sp.2) := by
  unfold cwSplitNode at hok ⊢
  dsimp only at hok ⊢
  set S := cwCutBasis G V W
  by_cases hlt : S.length < 12 * w
  · simp only [decide_eq_true hlt, ↓reduceIte] at hok ⊢
    by_cases hchk : (!([W.headD 0].isEmpty) && !(W.tail.isEmpty) &&
        decide (cwCutRank G V [W.headD 0] ≤ 12 * w) &&
        decide (cwCutRank G V W.tail ≤ 12 * w)) = true
    · simp only [hchk, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hchk
      cases W with
      | nil => simp at hW_len
      | cons a rest =>
        simp only [List.headD_cons, List.tail_cons] at hchk ⊢
        obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hW_nd
        refine ⟨List.Sublist.cons_cons a (List.nil_sublist rest),
          List.Sublist.cons a (List.Sublist.refl rest), by simp, ?_, hchk.1.2, hchk.2, ?_, ?_⟩
        · cases rest with
          | nil => simp at hW_len
          | cons _ _ => simp
        · intro v; simp
        · intro v hv; rw [List.mem_singleton.mp hv]; exact ha_not
    · simp only [Bool.eq_false_iff.mpr hchk, Bool.false_eq_true, ↓reduceIte] at hok
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hfind : (cwBitstrings (12 * w) P).find? (cwCandOk G V W S w) with
    | none => simp [hfind] at hok
    | some b =>
      simp only [Option.elim_some]
      have hok_b : cwCandOk G V W S w b = true := List.find?_some hfind
      unfold cwCandOk at hok_b
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hok_b
      set X := gf4SepCut G V
        (((List.range S.length).filter fun i ↦ b.getD i false).map fun i ↦ S.getD i 0)
        (((List.range S.length).filter fun i ↦ !(b.getD i false)).map fun i ↦ S.getD i 0)
      change List.Sublist (W.filter fun v ↦ decide (v ∈ X)) W ∧
        List.Sublist (W.filter fun v ↦ !(decide (v ∈ X))) W ∧ _
      refine ⟨List.filter_sublist, List.filter_sublist, ?_, ?_, hok_b.1.2, hok_b.2, ?_, ?_⟩
      · exact List.length_pos_of_ne_nil hok_b.1.1.1.2
      · exact List.length_pos_of_ne_nil hok_b.1.1.2
      · intro v; dsimp only [cwCandSplit]
        simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        tauto
      · intro v hv1 hv2
        dsimp only [cwCandSplit] at hv1 hv2
        simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hv1 hv2
        exact hv2.2 hv1.2

private theorem cwSplitNode_complete (G : MixedGraphInstance) (hacyc : G.toMixedGraph.IsAcyclic)
    (V : List ℕ) (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    {w P : ℕ} (hw : 1 ≤ w) (hmcw : G.toMixedGraph.HasMixedCliqueWidth w) (hP : 2 ^ (12 * w) ≤ P)
    (W : List ℕ) (hW_sub : List.Sublist W V) (hW_len : 2 ≤ W.length)
    (hW_rk : cwCutRank G V W ≤ 12 * w) :
    (cwSplitNode G V w P W).1 = true := by
  classical
  let VG := {v // v ∈ G.vertices}
  let _ : Fintype VG := Fintype.ofFinite VG
  let Ws : Set VG := {v | v.1 ∈ W}
  obtain ⟨hS_nd, hS_sub, hS_len, hS_ind⟩ := cwCutBasis_spec G V hV_nd hV_mem W hW_sub
  set S := cwCutBasis G V W
  unfold cwSplitNode; dsimp only
  rw [show cwCutBasis G V W = S from rfl]
  by_cases hlt : S.length < 12 * w
  · simp only [decide_eq_true hlt, ↓reduceIte]
    cases hW : W with
    | nil => simp [hW] at hW_len
    | cons a rest =>
      have hrest_ne : rest ≠ [] := by intro h; simp [hW, h] at hW_len
      have ha_sub : List.Sublist [a] V :=
        (List.Sublist.cons_cons a (List.nil_sublist rest)).trans (hW ▸ hW_sub)
      have hrest_sub : List.Sublist rest V :=
        (List.Sublist.cons a (List.Sublist.refl rest)).trans (hW ▸ hW_sub)
      have hrk1 : cwCutRank G V [a] ≤ 12 * w := by
        rw [cwCutRank_eq_cutRank G V hV_nd hV_mem [a] ha_sub]
        have h1 := Matrix.cutRank_le_ncard (mixedGF4Matrix G.toMixedGraph)
          {v : VG | v.1 ∈ ([a] : List ℕ)}
        have hcard1 : ({v : VG | v.1 ∈ ([a] : List ℕ)}).ncard ≤ 1 := by
          have haV : a ∈ V := hW_sub.subset (hW ▸ List.mem_cons_self)
          have hsub : {v : VG | v.1 ∈ ([a] : List ℕ)} ⊆ {⟨a, (hV_mem a).mp haV⟩} := by
            intro v hv; exact Set.mem_singleton_iff.mpr (Subtype.ext (List.mem_singleton.mp hv))
          exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
        change (mixedGF4Matrix G.toMixedGraph).cutRank {v : VG | v.1 ∈ ([a] : List ℕ)} ≤ 12 * w
        omega
      have hrk2 : cwCutRank G V rest ≤ 12 * w := by
        rw [cwCutRank_eq_cutRank G V hV_nd hV_mem rest hrest_sub]
        let Rset : Set VG := {v | v.1 ∈ rest}
        have hsubR : Rset ⊆ Ws := fun v hv ↦ by
          change v.1 ∈ W; rw [hW]; exact List.mem_cons_of_mem a hv
        have hdiff_card : (Ws \ Rset).ncard ≤ 1 := by
          have haV : a ∈ V := hW_sub.subset (hW ▸ List.mem_cons_self)
          have hsub : Ws \ Rset ⊆ {⟨a, (hV_mem a).mp haV⟩} := by
            rintro v ⟨hvW, hvR⟩
            have : v.1 = a ∨ v.1 ∈ rest := by simpa [Ws, hW] using hvW
            exact Set.mem_singleton_iff.mpr (Subtype.ext (this.resolve_right hvR))
          exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
        have hle := Matrix.cutRank_le_add_ncard_sdiff (mixedGF4Matrix G.toMixedGraph)
          (Set.compl_subset_compl.mpr hsubR)
        rw [mixedGF4Matrix_cutRank_compl hacyc Rset,
          mixedGF4Matrix_cutRank_compl hacyc Ws] at hle
        have hcompl_diff : Rsetᶜ \ Wsᶜ = Ws \ Rset := by ext v; simp [and_comm]
        rw [hcompl_diff] at hle
        have hW_rk_eq : (mixedGF4Matrix G.toMixedGraph).cutRank Ws = S.length := hS_len.symm
        change (mixedGF4Matrix G.toMixedGraph).cutRank Rset ≤ 12 * w
        omega
      simp [hrest_ne, hrk1, hrk2]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    have hS_eq12 : S.length = 12 * w := by
      change S.length ≤ 12 * w at hW_rk; omega
    -- Build `Sfin : Finset VG` of cardinality `12 * w ≥ 3`:
    let Sfin : Finset VG := Finset.univ.filter fun v : VG ↦ v.1 ∈ S
    have hSfin_mem : ∀ v : VG, v ∈ Sfin ↔ v.1 ∈ S := fun v ↦ by simp [Sfin]
    have hSfin_card : Sfin.card = 12 * w := by
      have himg : Sfin.image Subtype.val = S.toFinset := by
        ext u; simp only [Finset.mem_image, hSfin_mem, List.mem_toFinset]
        exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv,
          fun hu ↦ ⟨⟨u, (hV_mem u).mp (hW_sub.subset (hS_sub u hu))⟩, hu, rfl⟩⟩
      rw [← Finset.card_image_of_injective Sfin Subtype.val_injective, himg,
        List.toFinset_card_of_nodup hS_nd, hS_eq12]
    obtain ⟨Xstar, hXs_rk, hXs_lo, hXs_hi⟩ :=
      exists_balanced_cut_of_hasMixedCliqueWidth hacyc hmcw Sfin (by omega)
    -- Encode `S ∩ Xstar` as a bitstring `b` of length `12 * w`:
    let b : List Bool := (List.range S.length).map fun i ↦
      if hi : i < S.length then
        decide (⟨S[i], (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ ∈ Xstar)
      else false
    have hb_len : b.length = 12 * w := by simp [b, hS_eq12]
    have hb_mem : b ∈ cwBitstrings (12 * w) P := cwBitstrings_complete (12 * w) P hP b hb_len
    have hb_getD : ∀ (i : ℕ) (hi : i < S.length),
        b.getD i false = decide (⟨S[i],
          (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ ∈ Xstar) := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [b, hi]), Option.getD_some]
      simp [b, hi]
    let A := ((List.range S.length).filter fun i ↦ b.getD i false).map fun i ↦ S.getD i 0
    let B := ((List.range S.length).filter fun i ↦ !(b.getD i false)).map fun i ↦ S.getD i 0
    have hA_mem : ∀ v : VG, v.1 ∈ A ↔ v.1 ∈ S ∧ v ∈ Xstar := by
      intro v; simp only [A, List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hbi⟩, heq⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at heq
        rw [hb_getD i hi, decide_eq_true_eq] at hbi
        have hv_eq : (⟨S[i],
            (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ : VG) = v :=
          Subtype.ext heq
        exact ⟨heq ▸ List.getElem_mem hi, hv_eq ▸ hbi⟩
      · rintro ⟨hvS, hvX⟩
        obtain ⟨i, hi, hSi⟩ := List.getElem_of_mem hvS
        refine ⟨i, ⟨hi, ?_⟩, ?_⟩
        · rw [hb_getD i hi, decide_eq_true_eq]
          have hv_eq : (⟨S[i],
              (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ : VG) = v :=
            Subtype.ext hSi
          exact hv_eq.symm ▸ hvX
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hSi]
    have hB_mem : ∀ v : VG, v.1 ∈ B ↔ v.1 ∈ S ∧ v ∉ Xstar := by
      intro v; simp only [B, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
      constructor
      · rintro ⟨i, ⟨hi, hbi⟩, heq⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at heq
        rw [hb_getD i hi, decide_eq_false_iff_not] at hbi
        have hv_eq : (⟨S[i],
            (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ : VG) = v :=
          Subtype.ext heq
        exact ⟨heq ▸ List.getElem_mem hi, hv_eq ▸ hbi⟩
      · rintro ⟨hvS, hvX⟩
        obtain ⟨i, hi, hSi⟩ := List.getElem_of_mem hvS
        refine ⟨i, ⟨hi, ?_⟩, ?_⟩
        · rw [hb_getD i hi, decide_eq_false_iff_not]
          have hv_eq : (⟨S[i],
              (hV_mem _).mp (hW_sub.subset (hS_sub _ (List.getElem_mem hi)))⟩ : VG) = v :=
            Subtype.ext hSi
          exact hv_eq.symm ▸ hvX
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hSi]
    have hA_sub_S : ∀ a ∈ A, a ∈ S := fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have hiS := List.mem_range.mp (List.mem_filter.mp hi).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some]
      exact List.getElem_mem hiS
    have hB_sub_S : ∀ a ∈ B, a ∈ S := fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have hiS := List.mem_range.mp (List.mem_filter.mp hi).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some]
      exact List.getElem_mem hiS
    have hA_sub_V : ∀ a ∈ A, a ∈ V := fun a ha ↦ hW_sub.subset (hS_sub a (hA_sub_S a ha))
    have hB_sub_V : ∀ a ∈ B, a ∈ V := fun a ha ↦ hW_sub.subset (hS_sub a (hB_sub_S a ha))
    have hAB_disj : ∀ v, v ∈ A → v ∉ B := fun v hvA hvB ↦ by
      have hvG := (hV_mem v).mp (hA_sub_V v hvA)
      exact ((hB_mem ⟨v, hvG⟩).mp hvB).2 ((hA_mem ⟨v, hvG⟩).mp hvA).2
    have hA_nd : A.Nodup := by
      refine (List.nodup_map_iff_inj_on ((List.nodup_range).filter _)).mpr fun i hi j hj heq ↦ ?_
      have hiS := List.mem_range.mp (List.mem_filter.mp hi).1
      have hjS := List.mem_range.mp (List.mem_filter.mp hj).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjS, Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff hS_nd).mp heq
    have hB_nd : B.Nodup := by
      refine (List.nodup_map_iff_inj_on ((List.nodup_range).filter _)).mpr fun i hi j hj heq ↦ ?_
      have hiS := List.mem_range.mp (List.mem_filter.mp hi).1
      have hjS := List.mem_range.mp (List.mem_filter.mp hj).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjS, Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff hS_nd).mp heq
    have hA_len_eq : A.length = ((Sfin : Set VG) ∩ Xstar).ncard := by
      have himg : (Subtype.val : VG → ℕ) '' ((Sfin : Set VG) ∩ Xstar) = (A.toFinset : Set ℕ) := by
        ext u
        simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, hSfin_mem, List.mem_toFinset]
        constructor
        · rintro ⟨v, ⟨hvS, hvX⟩, rfl⟩; exact (hA_mem v).mpr ⟨hvS, hvX⟩
        · intro hu
          have hvG := (hV_mem u).mp (hA_sub_V u hu)
          exact ⟨⟨u, hvG⟩, (hA_mem ⟨u, hvG⟩).mp hu, rfl⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hA_nd]
    have hA_lo : 4 * w ≤ A.length := by rw [hA_len_eq]; omega
    have hA_hi : A.length ≤ 8 * w := by rw [hA_len_eq]; omega
    have hB_len : A.length + B.length = 12 * w := by
      have h1 : A.length = ((List.range S.length).filter fun i ↦ b.getD i false).length := by
        simp [A]
      have h2 : B.length = ((List.range S.length).filter fun i ↦ !(b.getD i false)).length := by
        simp [B]
      rw [h1, h2, ← hS_eq12]
      have hpart : ∀ (l : List ℕ) (p : ℕ → Bool),
          (l.filter p).length + (l.filter fun x ↦ !(p x)).length = l.length := by
        intro l p; induction l with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
      simpa using hpart (List.range S.length) (fun i ↦ b.getD i false)
    -- Apply `gf4SepCut_spec` to `(A, B)`:
    obtain ⟨hX_A, hX_B, hX_rk⟩ := gf4SepCut_spec G hacyc V hV_nd hV_mem A B
      hAB_disj Xstar w (fun v hv ↦ ((hA_mem v).mp hv).2) (fun v hv ↦ ((hB_mem v).mp hv).2) hXs_rk
    set X := gf4SepCut G V A B
    let Xs : Set VG := {v | v.1 ∈ X}
    let Ss : Set VG := {v | v.1 ∈ S}
    have hSs_eq_A : Ss ∩ Xs = {v : VG | v.1 ∈ A} := by
      ext v; constructor
      · rintro ⟨hvS, hvX⟩
        by_contra hnotA
        have hvB : v.1 ∈ B := (hB_mem v).mpr ⟨hvS, fun hx ↦ hnotA ((hA_mem v).mpr ⟨hvS, hx⟩)⟩
        exact hX_B v hvB hvX
      · intro hvA; exact ⟨hA_sub_S v.1 hvA, hX_A v hvA⟩
    have hSs_diff_B : Ss \ Xs = {v : VG | v.1 ∈ B} := by
      ext v; constructor
      · rintro ⟨hvS, hvX⟩
        by_contra hnotB
        have hvA : v.1 ∈ A := (hA_mem v).mpr ⟨hvS, by
          by_contra hx; exact hnotB ((hB_mem v).mpr ⟨hvS, hx⟩)⟩
        exact hvX (hX_A v hvA)
      · intro hvB; exact ⟨hB_sub_S v.1 hvB, hX_B v hvB⟩
    have hSs_ncard : Ss.ncard = (mixedGF4Matrix G.toMixedGraph).cutRank Ws := by
      have heq : Ss = (Sfin : Set VG) := by ext v; exact (hSfin_mem v).symm
      rw [heq, Set.ncard_coe_finset, hSfin_card, ← hS_eq12, hS_len]
    obtain ⟨hrk_inter, hrk_diff⟩ := cutRank_split_le_of_basis hacyc (W := Ws) (S := Ss) (X := Xs)
      (fun v hv ↦ hS_sub v.1 hv) hSs_ncard hS_ind
    have hA_ncard : (Ss ∩ Xs).ncard = A.length := by
      rw [hSs_eq_A]
      have himg : (Subtype.val : VG → ℕ) '' {v : VG | v.1 ∈ A} = (A.toFinset : Set ℕ) := by
        ext u; simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        exact ⟨fun ⟨_, hv, hvu⟩ ↦ hvu ▸ hv,
          fun hu ↦ ⟨⟨u, (hV_mem u).mp (hA_sub_V u hu)⟩, hu, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hA_nd]
    have hB_ncard : (Ss \ Xs).ncard = B.length := by
      rw [hSs_diff_B]
      have himg : (Subtype.val : VG → ℕ) '' {v : VG | v.1 ∈ B} = (B.toFinset : Set ℕ) := by
        ext u; simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        exact ⟨fun ⟨_, hv, hvu⟩ ↦ hvu ▸ hv,
          fun hu ↦ ⟨⟨u, (hV_mem u).mp (hB_sub_V u hu)⟩, hu, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hB_nd]
    let W₁ := W.filter fun v ↦ decide (v ∈ X)
    let W₂ := W.filter fun v ↦ !(decide (v ∈ X))
    have hW₁_ne : W₁ ≠ [] := by
      have hAne : A ≠ [] := fun h ↦ by simp [h] at hA_lo; omega
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hAne
      have haG := (hV_mem a).mp (hA_sub_V a ha)
      have haW : a ∈ W := hS_sub a (hA_sub_S a ha)
      have haX : a ∈ X := hX_A ⟨a, haG⟩ ha
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨haW, decide_eq_true haX⟩)
    have hW₂_ne : W₂ ≠ [] := by
      have hBne : B ≠ [] := fun h ↦ by simp [h] at hB_len; omega
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil B hBne
      have haG := (hV_mem a).mp (hB_sub_V a ha)
      have haW : a ∈ W := hS_sub a (hB_sub_S a ha)
      have haX : a ∉ X := hX_B ⟨a, haG⟩ ha
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨haW, by simp [haX]⟩)
    have hX_rk' : (mixedGF4Matrix G.toMixedGraph).cutRank Xs ≤ 2 * w := hX_rk
    have hW₁_rk : cwCutRank G V W₁ ≤ 12 * w := by
      rw [cwCutRank_eq_cutRank G V hV_nd hV_mem W₁ (List.filter_sublist.trans hW_sub)]
      have heq : {v : VG | v.1 ∈ W₁} = Ws ∩ Xs := by
        ext v; simp [W₁, Ws, Xs]
      rw [heq]; omega
    have hW₂_rk : cwCutRank G V W₂ ≤ 12 * w := by
      rw [cwCutRank_eq_cutRank G V hV_nd hV_mem W₂ (List.filter_sublist.trans hW_sub)]
      have heq : {v : VG | v.1 ∈ W₂} = Ws \ Xs := by
        ext v; simp [W₂, Ws, Xs]
      rw [heq]; omega
    have hcand_ok : cwCandOk G V W S w b = true := by
      unfold cwCandOk cwCandSplit
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hA_lo, hA_hi⟩, List.isEmpty_eq_false_iff.mpr hW₁_ne⟩,
        List.isEmpty_eq_false_iff.mpr hW₂_ne⟩, hW₁_rk⟩, hW₂_rk⟩
    have hsome : ((cwBitstrings (12 * w) P).find? (cwCandOk G V W S w)).isSome :=
      List.find?_isSome.mpr ⟨b, hb_mem, hcand_ok⟩
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
    simp [hb']

/-- Step invariant for `cwDecompStep` proving both soundness and completeness. -/
private def DecompStepInv (G : MixedGraphInstance) (V : List ℕ) (w : ℕ) (t : ℕ)
    (st : CwDecompState) : Prop :=
  let ok := st.1.1
  let cur := st.1.2
  let nodes := st.2
  ok = true →
    cur ≤ nodes.length ∧
    (0 < nodes.length ∧ (nodes.getD 0 ([], (0, 0))).1 = V) ∧
    (cur < nodes.length → cur = t) ∧
    ((nodes.take cur).filter fun nd ↦ decide (nd.1.length ≤ 1)).length +
      ((nodes.drop cur).map fun nd ↦ nd.1.length).sum = V.length ∧
    nodes.length = 1 + 2 * ((nodes.take cur).filter fun nd ↦ decide (2 ≤ nd.1.length)).length ∧
    (∀ j (hj : j < nodes.length),
      List.Sublist nodes[j].1 V ∧ 1 ≤ nodes[j].1.length ∧ cwCutRank G V nodes[j].1 ≤ 12 * w) ∧
    (∀ j (hj : j < nodes.length), j < cur → 2 ≤ nodes[j].1.length →
      let nd := nodes[j]
      ∃ (hl : nd.2.1 < nodes.length) (hr : nd.2.2 < nodes.length),
        j < nd.2.1 ∧ j < nd.2.2 ∧
        (∀ v, v ∈ nd.1 ↔ v ∈ nodes[nd.2.1].1 ∨ v ∈ nodes[nd.2.2].1) ∧
        (∀ v, v ∈ nodes[nd.2.1].1 → v ∉ nodes[nd.2.2].1))

private theorem cwDecompStep_preserves (G : MixedGraphInstance) (V : List ℕ) (hV_nd : V.Nodup)
    (_hV_ne : V ≠ []) (w P : ℕ) (t : ℕ) (st : CwDecompState)
    (hinv : DecompStepInv G V w t st) :
    DecompStepInv G V w (t + 1) (cwDecompStep ((G, V), (w, P)) st) := by
  rcases st with ⟨⟨ok, cur⟩, nodes⟩
  dsimp only [DecompStepInv] at hinv
  intro hok_next
  unfold cwDecompStep at hok_next ⊢
  dsimp only at hok_next ⊢
  by_cases hstop : (!ok || decide (nodes.length ≤ cur)) = true
  · simp only [hstop, ↓reduceIte] at hok_next ⊢
    obtain ⟨hcur, hroot, _, hsum, hlen2, hall, hdone⟩ := hinv hok_next
    have hge : nodes.length ≤ cur := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hok_next] at hstop
      exact hstop.resolve_left (by decide)
    exact ⟨hcur, hroot, fun hlt ↦ by omega, hsum, hlen2, hall, hdone⟩
  · have hstopf : (!ok || decide (nodes.length ≤ cur)) = false := Bool.eq_false_iff.mpr hstop
    simp only [hstopf, Bool.false_eq_true, ↓reduceIte] at hok_next ⊢
    have hok : ok = true := by
      cases h : ok with
      | true => rfl
      | false => simp [h] at hstopf
    have hlt_cur : cur < nodes.length := by
      have : ¬ nodes.length ≤ cur := by simpa [hok] using hstopf
      omega
    obtain ⟨hcur, hroot, hcur_t, hsum, hlen2, hall, hdone⟩ := hinv hok
    set W := (nodes.getD cur ([], (0, 0))).1
    have hW_eq : W = nodes[cur].1 := by
      simp [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_cur]
    have hdrop_cons : nodes.drop cur = nodes[cur] :: nodes.drop (cur + 1) :=
      List.drop_eq_getElem_cons hlt_cur
    have htake_succ : nodes.take (cur + 1) = nodes.take cur ++ [nodes[cur]] :=
      List.take_succ_eq_append_getElem hlt_cur
    by_cases hleaf : W.length ≤ 1
    · simp only [decide_eq_true hleaf, ↓reduceIte]
      have hnd_len1 : nodes[cur].1.length = 1 := by
        have := (hall cur hlt_cur).2.1; rw [hW_eq] at hleaf; omega
      refine ⟨by omega, hroot, fun _ ↦ by have := hcur_t hlt_cur; omega, ?_, ?_, hall, ?_⟩
      · rw [htake_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        rw [hdrop_cons, List.map_cons, List.sum_cons] at hsum
        simp only [hnd_len1, le_refl, decide_true, ↓reduceIte, List.length_singleton]
        omega
      · rw [htake_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        have hnot2 : ¬ 2 ≤ nodes[cur].1.length := by omega
        simp only [decide_eq_false hnot2, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
        exact hlen2
      · intro j hj hjlt h2
        by_cases hjc : j < cur
        · exact hdone j hj hjc h2
        · have : j = cur := by omega
          subst this; omega
    · simp only [decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte] at hok_next ⊢
      set sp := cwSplitNode G V w P W
      by_cases hsp_ok : sp.1 = true
      · simp only [hsp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hW_nd : W.Nodup := hV_nd.sublist (hW_eq ▸ (hall cur hlt_cur).1)
        obtain ⟨hsub1, hsub2, hlen1, hlen2', hrk1, hrk2, hcov, hdisj⟩ :=
          cwSplitNode_sound G V w P W hW_nd (by omega) hsp_ok
        let l := nodes.length
        let r := nodes.length + 1
        let upd := (List.range nodes.length).map fun j ↦
          if decide (j = cur) then (W, (l, r)) else nodes.getD j ([], (0, 0))
        let nodes' := upd ++ [(sp.2.1, (0, 0)), (sp.2.2, (0, 0))]
        have hupd_len : upd.length = nodes.length := by simp [upd]
        have hnodes'_len : nodes'.length = nodes.length + 2 := by simp [nodes', hupd_len]
        have hupd_get : ∀ j (hj : j < nodes.length),
            upd[j]'(hupd_len.symm ▸ hj) = if j = cur then (W, (l, r)) else nodes[j] := by
          intro j hj
          simp only [upd, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hj, Option.getD_some]
          by_cases h : j = cur <;> simp [h]
        have hnodes'_get_old : ∀ j (hj : j < nodes.length),
            nodes'[j]'(by omega) = if j = cur then (W, (l, r)) else nodes[j] := by
          intro j hj
          have hj' : j < upd.length := hupd_len.symm ▸ hj
          rw [show nodes'[j]'(by omega) = upd[j]'hj' from List.getElem_append_left hj']
          exact hupd_get j hj
        have hnodes'_get_l : nodes'[l]'(by omega) = (sp.2.1, (0, 0)) := by
          simp [nodes', l, hupd_len]
        have hnodes'_get_r : nodes'[r]'(by omega) = (sp.2.2, (0, 0)) := by
          dsimp only [nodes']
          rw [List.getElem_append_right (by omega : upd.length ≤ r)]
          have hidx : r - upd.length = 1 := by omega
          simp [hidx]
        have hsp_sum : sp.2.1.length + sp.2.2.length = W.length := by
          have hnd1 : sp.2.1.Nodup := hW_nd.sublist hsub1
          have hnd2 : sp.2.2.Nodup := hW_nd.sublist hsub2
          rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2,
            ← List.toFinset_card_of_nodup hW_nd, ← Finset.card_union_of_disjoint]
          · congr 1; ext v; simpa using (hcov v).symm
          · rw [Finset.disjoint_left]; intro v hv1 hv2
            exact hdisj v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
        have htake_eq : nodes'.take (cur + 1) = nodes.take cur ++ [(W, (l, r))] := by
          refine List.ext_getElem (by simp [hnodes'_len]; omega) fun j hj1 hj2 ↦ ?_
          rw [List.getElem_take]
          by_cases hjc : j < cur
          · rw [hnodes'_get_old j (by omega), ite_eq_right (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hjeq : j = cur := by simp [hnodes'_len] at hj1; omega
            subst j
            rw [hnodes'_get_old cur hlt_cur, ite_eq_left rfl,
              List.getElem_append_right (by simp)]
            simp [Nat.min_eq_left hcur]
        have hdrop_eq : nodes'.drop (cur + 1) =
            nodes.drop (cur + 1) ++ [(sp.2.1, (0, 0)), (sp.2.2, (0, 0))] := by
          refine List.ext_getElem (by simp [hnodes'_len]; omega) fun j hj1 hj2 ↦ ?_
          rw [List.getElem_drop]
          by_cases hjb : cur + 1 + j < nodes.length
          · rw [hnodes'_get_old (cur + 1 + j) hjb, ite_eq_right (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_drop]
          · have hge : (nodes.drop (cur + 1)).length ≤ j := by simp; omega
            rw [List.getElem_append_right hge]
            have hge2 : upd.length ≤ cur + 1 + j := by omega
            dsimp only [nodes']
            rw [List.getElem_append_right hge2]
            have hidx : cur + 1 + j - upd.length = j - (nodes.drop (cur + 1)).length := by
              simp [hupd_len]; omega
            simp [hidx]
        suffices hgoal : DecompStepInv G V w (t + 1) ((true, cur + 1), nodes') from hgoal rfl
        intro _
        dsimp only
        refine ⟨by omega, ⟨by omega, ?_⟩, fun _ ↦ by have := hcur_t hlt_cur; omega, ?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
            hnodes'_get_old 0 hroot.1]
          by_cases hc0 : 0 = cur
          · subst hc0
            simp only [↓reduceIte, hW_eq]
            have h0 : nodes[0] = nodes.getD 0 ([], (0, 0)) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hroot.1, Option.getD_some]
            rw [h0]; exact hroot.2
          · simp [hc0, ← hroot.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hroot.1]
        · rw [htake_eq, hdrop_eq, List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil, List.map_append, List.sum_append]
          rw [hdrop_cons, List.map_cons, List.sum_cons] at hsum
          simp only [decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [← hW_eq] at hsum
          omega
        · rw [hnodes'_len, htake_eq, List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil]
          have hW2 : 2 ≤ W.length := by omega
          simp only [decide_eq_true hW2, ↓reduceIte, List.length_singleton]
          omega
        · intro j hj
          by_cases hjo : j < nodes.length
          · rw [hnodes'_get_old j hjo]
            by_cases hjc : j = cur
            · subst j; simp only [↓reduceIte, hW_eq]; exact hall cur hjo
            · simp only [hjc, ↓reduceIte]; exact hall j hjo
          · by_cases hjl : j = l
            · subst hjl; rw [hnodes'_get_l]
              exact ⟨hsub1.trans (hW_eq ▸ (hall cur hlt_cur).1), hlen1, hrk1⟩
            · have hjr : j = r := by omega
              subst hjr; rw [hnodes'_get_r]
              exact ⟨hsub2.trans (hW_eq ▸ (hall cur hlt_cur).1), hlen2', hrk2⟩
        · intro j hj hjlt h2
          by_cases hjc : j < cur
          · have hjo : j < nodes.length := by omega
            have hne : j ≠ cur := by omega
            have hndj : nodes'[j]'(by omega) = nodes[j] := by
              rw [hnodes'_get_old j hjo, ite_eq_right hne]
            rw [hndj] at h2 ⊢
            obtain ⟨hl, hr, hjl, hjr, hcov_j, hdisj_j⟩ := hdone j hjo hjc h2
            refine ⟨by omega, by omega, hjl, hjr, ?_, ?_⟩
            · intro v
              have hgl : (nodes'[nodes[j].2.1]'(by omega)).1 = nodes[nodes[j].2.1].1 := by
                rw [hnodes'_get_old _ hl]; split_ifs with h <;> simp [h, hW_eq]
              have hgr : (nodes'[nodes[j].2.2]'(by omega)).1 = nodes[nodes[j].2.2].1 := by
                rw [hnodes'_get_old _ hr]; split_ifs with h <;> simp [h, hW_eq]
              rw [hgl, hgr]; exact hcov_j v
            · intro v
              have hgl : (nodes'[nodes[j].2.1]'(by omega)).1 = nodes[nodes[j].2.1].1 := by
                rw [hnodes'_get_old _ hl]; split_ifs with h <;> simp [h, hW_eq]
              have hgr : (nodes'[nodes[j].2.2]'(by omega)).1 = nodes[nodes[j].2.2].1 := by
                rw [hnodes'_get_old _ hr]; split_ifs with h <;> simp [h, hW_eq]
              rw [hgl, hgr]; exact hdisj_j v
          · have hjeq : j = cur := by omega
            subst j
            have hndc : nodes'[cur]'(by omega) = (W, (l, r)) := by
              rw [hnodes'_get_old cur hlt_cur, ite_eq_left rfl]
            rw [hndc]; dsimp only
            have hl_def : l = nodes.length := rfl
            have hr_def : r = nodes.length + 1 := rfl
            refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
            · intro v; rw [hnodes'_get_l, hnodes'_get_r]; exact hcov v
            · intro v; rw [hnodes'_get_l, hnodes'_get_r]; exact hdisj v
      · have hspf : sp.1 = false := Bool.eq_false_iff.mpr hsp_ok
        simp only [hspf, Bool.not_false, ↓reduceIte] at hok_next
        cases hok_next

private theorem cwDecompStep_base (G : MixedGraphInstance) (V : List ℕ) (hV_nd : V.Nodup)
    (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices) (hV_ne : V ≠ []) (w : ℕ) :
    DecompStepInv G V w 0 ((true, 0), [(V, (0, 0))]) := by
  intro _
  refine ⟨by simp, ⟨by simp, rfl⟩, fun _ ↦ rfl, by simp, by simp, fun j hj ↦ ?_,
    fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  refine ⟨List.Sublist.refl V, List.length_pos_of_ne_nil hV_ne, ?_⟩
  change cwCutRank G V V ≤ 12 * w
  rw [cwCutRank_eq_cutRank G V hV_nd hV_mem V (List.Sublist.refl V)]
  have hall : {v : {u // u ∈ G.vertices} | v.1 ∈ V} = Set.univ := by
    ext v; simp [(hV_mem v.1).mpr v.2]
  rw [hall, Matrix.cutRank, Set.compl_univ]
  have h0 :
      (mixedGF4Matrix G.toMixedGraph).blockRank Set.univ (∅ : Set {u // u ∈ G.vertices}) = 0 := by
    rw [← Matrix.blockRank_transpose]
    exact Nat.eq_zero_of_le_zero (by simpa using Matrix.blockRank_le_ncard _ (∅ : Set _) Set.univ)
  omega

/-- **Soundness of `cwBuildDecomp`**: whenever `(cwBuildDecomp G V w P).1 = true`, the returned
flat-array tree satisfies `IsValidCwDecomp G V (12 * w)`. -/
theorem cwBuildDecomp_sound (G : MixedGraphInstance) (V : List ℕ) (hV_nd : V.Nodup)
    (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices) (w P : ℕ)
    (hok : (cwBuildDecomp G V w P).1 = true) :
    IsValidCwDecomp G V (12 * w) (cwBuildDecomp G V w P).2 := by
  unfold cwBuildDecomp at hok ⊢
  by_cases hV : V.isEmpty = true
  · simp only [hV, ↓reduceIte]
    exact ⟨fun hne ↦ absurd (List.isEmpty_iff.mp hV) hne, fun _ hj ↦ by simp at hj⟩
  · have hVf : V.isEmpty = false := Bool.eq_false_iff.mpr hV
    have hV_ne : V ≠ [] := fun h ↦ hV (by simp [h])
    simp only [hVf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hstep_all : ∀ k, DecompStepInv G V w k
        ((cwDecompStep ((G, V), (w, P)))^[k] ((true, 0), [(V, (0, 0))])) := by
      intro k; induction k with
      | zero => exact cwDecompStep_base G V hV_nd hV_mem hV_ne w
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact cwDecompStep_preserves G V hV_nd hV_ne w P k _ ih
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hroot, _, _, _, hall, hdone⟩ := hstep_all (2 * V.length) hok.1
    refine ⟨fun _ ↦ hroot, fun j hj ↦ ?_⟩
    obtain ⟨hsub, hlen, hrk⟩ := hall j hj
    exact ⟨hsub, hlen, hrk, fun h2 ↦ hdone j hj (by omega) h2⟩

/-- **Completeness of `cwBuildDecomp`**: if `G` is acyclic with `G.HasMixedCliqueWidth w` (`1 ≤ w`)
and `2 ^ (12 * w) ≤ P`, then `cwBuildDecomp G V w P` always succeeds. -/
theorem cwBuildDecomp_complete (G : MixedGraphInstance) (hacyc : G.toMixedGraph.IsAcyclic)
    (V : List ℕ) (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    {w P : ℕ} (hw : 1 ≤ w) (hmcw : G.toMixedGraph.HasMixedCliqueWidth w) (hP : 2 ^ (12 * w) ≤ P) :
    (cwBuildDecomp G V w P).1 = true := by
  unfold cwBuildDecomp
  by_cases hV : V.isEmpty = true
  · simp [hV]
  · have hVf : V.isEmpty = false := Bool.eq_false_iff.mpr hV
    have hV_ne : V ≠ [] := fun h ↦ hV (by simp [h])
    simp only [hVf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have hinv_ok : ∀ k,
        let st := (cwDecompStep ((G, V), (w, P)))^[k] ((true, 0), [(V, (0, 0))])
        st.1.1 = true ∧ DecompStepInv G V w k st := by
      intro k; induction k with
      | zero => exact ⟨rfl, cwDecompStep_base G V hV_nd hV_mem hV_ne w⟩
      | succ k ih =>
        obtain ⟨hok_k, hinv_k⟩ := ih
        rw [Function.iterate_succ_apply']
        set st := (cwDecompStep ((G, V), (w, P)))^[k] ((true, 0), [(V, (0, 0))])
        have hok_next : (cwDecompStep ((G, V), (w, P)) st).1.1 = true := by
          unfold cwDecompStep; dsimp only
          by_cases hge : st.2.length ≤ st.1.2
          · simp [hok_k, hge]
          · simp only [hok_k, Bool.not_true, decide_eq_false hge, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte]
            have hlt : st.1.2 < st.2.length := by omega
            set W := (st.2.getD st.1.2 ([], (0, 0))).1
            by_cases hl1 : W.length ≤ 1
            · simp [hl1]
            · simp only [decide_eq_false hl1, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, _, _, _, _, hall, _⟩ := hinv_k hok_k
              have hW_eq : W = st.2[st.1.2].1 := by
                simp [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              have hsp := cwSplitNode_complete G hacyc V hV_nd hV_mem hw hmcw hP W
                (hW_eq ▸ (hall st.1.2 hlt).1) (by omega) (hW_eq ▸ (hall st.1.2 hlt).2.2)
              simp [hsp]
        exact ⟨hok_next, cwDecompStep_preserves G V hV_nd hV_ne w P k st hinv_k⟩
    obtain ⟨hok_fin, hinv_fin⟩ := hinv_ok (2 * V.length)
    obtain ⟨hcur, _, hcur_t, hsum, hlen2, hall, _⟩ := hinv_fin hok_fin
    refine ⟨hok_fin, ?_⟩
    by_contra hlt
    have hlt' : ((cwDecompStep ((G, V), (w, P)))^[2 * V.length] ((true, 0), [(V, (0, 0))])).1.2 <
        ((cwDecompStep ((G, V), (w, P)))^[2 * V.length] ((true, 0), [(V, (0, 0))])).2.length := by
      omega
    set st := (cwDecompStep ((G, V), (w, P)))^[2 * V.length] ((true, 0), [(V, (0, 0))])
    have hcur_eq : st.1.2 = 2 * V.length := hcur_t hlt'
    -- Count leaves + internal nodes in `st.2.take st.1.2` and frontier lower bound:
    have htake_part :
        ((st.2.take st.1.2).filter fun nd ↦ decide (nd.1.length ≤ 1)).length +
        ((st.2.take st.1.2).filter fun nd ↦ decide (2 ≤ nd.1.length)).length = st.1.2 := by
      have hpart : ∀ l : List CwNode,
          (l.filter fun nd ↦ decide (nd.1.length ≤ 1)).length +
          (l.filter fun nd ↦ decide (2 ≤ nd.1.length)).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          by_cases h1 : x.1.length ≤ 1
          · have h2 : ¬ 2 ≤ x.1.length := by omega
            simp [h1, h2]; omega
          · have h2 : 2 ≤ x.1.length := by omega
            simp [h1, h2]; omega
      rw [hpart, List.length_take, Nat.min_eq_left hcur]
    have hdrop_le :
        (st.2.drop st.1.2).length ≤ ((st.2.drop st.1.2).map fun nd ↦ nd.1.length).sum := by
      have hge1 : ∀ nd ∈ st.2.drop st.1.2, 1 ≤ nd.1.length := by
        intro nd hnd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnd
        rw [List.getElem_drop]
        exact (hall (st.1.2 + j) (by simp at hj; omega)).2.1
      have hsum_ge : ∀ l : List CwNode, (∀ nd ∈ l, 1 ≤ nd.1.length) →
          l.length ≤ (l.map fun nd ↦ nd.1.length).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := h x List.mem_cons_self
          have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
          omega
      exact hsum_ge _ hge1
    rw [List.length_drop] at hdrop_le
    omega

/-- Exact bit-length of `encCwNode`. -/
theorem length_encCwNode (nd : CwNode) :
    (encCwNode nd).length = 2 * (encList encNat nd.1).length + 2 * nd.2.1 + nd.2.2 + 2 := by
  simp only [encCwNode, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Bounded-growth invariant for `cwDecompStep` used in polynomial-time complexity bounds. -/
theorem cwDecompStep_iter_bounds (p : CwDecompPar) (t : ℕ) :
    let st := (cwDecompStep p)^[t] ((true, 0), [(p.1.2, (0, 0))])
    st.1.2 ≤ t ∧ st.2.length ≤ 2 * t + 1 ∧
    ∀ nd ∈ st.2, List.Sublist nd.1 p.1.2 ∧ nd.2.1 ≤ 2 * t + 1 ∧ nd.2.2 ≤ 2 * t + 1 := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, le_refl, List.length_singleton, mul_zero, zero_add,
      List.mem_singleton, forall_eq, List.Sublist.refl, Nat.zero_le, and_self]
  | succ t iht =>
    obtain ⟨h1, h2, h3⟩ := iht
    rw [Function.iterate_succ_apply']
    set st := (cwDecompStep p)^[t] ((true, 0), [(p.1.2, (0, 0))])
    unfold cwDecompStep; dsimp only
    split_ifs with hstop hleaf hfail
    · exact ⟨by omega, by omega, fun nd hnd ↦
        ⟨(h3 nd hnd).1, by have := (h3 nd hnd).2.1; omega, by have := (h3 nd hnd).2.2; omega⟩⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, fun nd hnd ↦
        ⟨(h3 nd hnd).1, by have := (h3 nd hnd).2.1; omega, by have := (h3 nd hnd).2.2; omega⟩⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, fun nd hnd ↦
        ⟨(h3 nd hnd).1, by have := (h3 nd hnd).2.1; omega, by have := (h3 nd hnd).2.2; omega⟩⟩
    · have hcur_lt : st.1.2 < st.2.length := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hstop
        omega
      have hW_sub : List.Sublist (st.2.getD st.1.2 ([], (0, 0))).1 p.1.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur_lt, Option.getD_some]
        exact (h3 _ (List.getElem_mem hcur_lt)).1
      have hW_len_gt : 1 < (st.2.getD st.1.2 ([], (0, 0))).1.length := by
        simp only [decide_eq_true_eq] at hleaf; omega
      have hsp_sub : List.Sublist
          (cwSplitNode p.1.1 p.1.2 p.2.1 p.2.2 (st.2.getD st.1.2 ([], (0, 0))).1).2.1
          (st.2.getD st.1.2 ([], (0, 0))).1 ∧
          List.Sublist
          (cwSplitNode p.1.1 p.1.2 p.2.1 p.2.2 (st.2.getD st.1.2 ([], (0, 0))).1).2.2
          (st.2.getD st.1.2 ([], (0, 0))).1 := by
        unfold cwSplitNode; dsimp only
        split_ifs
        · cases hw : (st.2.getD st.1.2 ([], (0, 0))).1 with
          | nil => rw [hw] at hW_len_gt; simp at hW_len_gt
          | cons a rest =>
            exact ⟨List.Sublist.cons_cons a (List.nil_sublist rest),
              List.Sublist.cons a (List.Sublist.refl rest)⟩
        · exact ⟨List.nil_sublist _, List.nil_sublist _⟩
        · cases hf : (cwBitstrings (12 * p.2.1) p.2.2).find? _ with
          | none => exact ⟨List.nil_sublist _, List.nil_sublist _⟩
          | some b => exact ⟨List.filter_sublist, List.filter_sublist⟩
      refine ⟨by dsimp only; omega, by dsimp only; simp; omega, fun nd hnd ↦ ?_⟩
      rcases List.mem_append.mp hnd with hm1 | hm2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm1
        have hjlt := List.mem_range.mp hj
        split_ifs
        · exact ⟨hW_sub, by dsimp only; omega, by dsimp only; omega⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          have := h3 _ (List.getElem_mem hjlt)
          exact ⟨this.1, by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with rfl | rfl
        · exact ⟨hsp_sub.1.trans hW_sub, by dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨hsp_sub.2.trans hW_sub, by dsimp only; omega, by dsimp only; omega⟩

end Papers.arxiv_2604_15274
