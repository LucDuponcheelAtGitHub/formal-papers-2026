module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Jayabalan Geetha,
   Kanagasabapathi Somasundaram, "Adjacent vertex distinguishing total chromatic number of graph
   products", arXiv:2609.03411v1, https://arxiv.org/abs/2609.03411v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring
public import Papers.arxiv_2609_03411.Preliminaries

/-!
# AVD Total Coloring of Indu--Bala Products (`arXiv:2609.03411`, Section 8)

Formalization of Section 8 of Amitayu Banerjee, J. Geetha, and K. Somasundaram,
*Adjacent vertex distinguishing total chromatic number of graph products* (`arXiv:2609.03411`),
staged in `AVD_total_coloring_of_Product.tex`.

Let $G_1$ and $G_2$ be finite simple graphs on $V$ ($m = |V|$) and $W$ ($n = |W|$) satisfying
$m > n + 1$, $\Delta(G_1) \le \Delta(G_2)$, and $\chi''(G_2) \le \Delta(G_2) + 2$. Using
`Δ(G₁ ⧬ G₂) = Δ(G₂) + m + 1` (`maxDegree_induBalaProd_eq`) when $W$ is nonempty, we
explicitly color $G_1 \blacktriangledown G_2$ over the disjoint palette
`Fin (m + 1) ⊕ (Fin (Δ(G₂) + 2) ⊕ Unit)` of cardinality `Δ(G₁ ⧬ G₂) + 3`:
- The two cross-bipartite subgraphs $B(H_1)$ and $B(H_2)$ and the left-copy vertices $V(G_1)$,
  $V(G_1')$ are colored from `Fin (m + 1)` via `antiCirculantEntry (m + 1)` (with a
  1-column shift between $H_1$ and $H_2$), giving `claim8_bipartite_subcoloring_properties`
  and `claim9_cross_copy_edgeColorSet_ne`.
- $G_2$ receives a total coloring `g₂` in `Fin (Δ(G₂) + 2)`, $G_2'$ receives `g₂` shifted by `1`,
  $G_1$ and $G_1'$ receive proper `(Δ(G₂) + 2)`-edge colorings `g₃, g₃'`, and the matching
  `{v v' : v ∈ W}` receives the unique extra color in `Unit`.
- Claim 10 (`claim10_induBalaProd_avd_total_coloring`) verifies the AVD property across all four
  edge types, yielding Theorem 8.1 (`satisfiesAvdTotalColoringConjecture_induBalaProd` and its
  `AvdTotalColorable` and `avdTotalChromaticNumber` forms, including `IsEmpty W`). A concrete
  `[Nontrivial]` witness on $P_5 \blacktriangledown P_3$ is also established.

## Main declarations

- **Construction**: `induBalaProdEdgeColor`, `induBalaProdColoringFun`,
  `induBalaProdColoringFun_valid`, `induBalaProdColoring`.
- **Claims 8–10**: `claim8_bipartite_subcoloring_properties`,
  `claim9_cross_copy_edgeColorSet_ne`, `claim10_induBalaProd_avd_total_coloring`.
- **Main theorem (Theorem 8.1)**: `avdTotalColorable_induBalaProd`,
  `avdTotalChromaticNumber_induBalaProd_le`, `satisfiesAvdTotalColoringConjecture_induBalaProd`.
- **Concrete witness ($P_5 \blacktriangledown P_3$)**: `maxDegree_pathGraph_five`,
  `satisfiesAvdTotalColoringConjecture_pathGraph_five_induBalaProd_three`.

## Source correspondence

- `AVD_total_coloring_of_Product.tex`, Section 1.2 (lines 223–230)
  and Section 8 (lines 1352–1618):
  - Claim 8 (`AVD_total_coloring_of_Product.tex:1476-1491`):
    `claim8_bipartite_subcoloring_properties`.
  - Claim 9 (`AVD_total_coloring_of_Product.tex:1552-1557`):
    `claim9_cross_copy_edgeColorSet_ne`.
  - Claim 10 (`AVD_total_coloring_of_Product.tex:1559-1618`):
    `claim10_induBalaProd_avd_total_coloring`.
  - Theorem 8.1 (`AVD_total_coloring_of_Product.tex:1354-1363`): `avdTotalColorable_induBalaProd`,
    `avdTotalChromaticNumber_induBalaProd_le`, `satisfiesAvdTotalColoringConjecture_induBalaProd`.
-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### Explicit AVD total coloring construction on Indu--Bala products -/

section Construction

variable {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}

private lemma addRight_one_ne_self (n : ℕ) (x : Fin (n + 2)) :
    Equiv.addRight (1 : Fin (n + 2)) x ≠ x := by
  intro heq
  have hval := congrArg Fin.val heq
  change (x.val + (1 : Fin (n + 2)).val) % (n + 2) = x.val at hval
  have h1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one n
  rw [h1] at hval
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt x.isLt) with htop | hlt
  · rw [Nat.mod_eq_zero_of_dvd ⟨1, by omega⟩] at hval; omega
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega

/-- Ordered edge color assignment on `induBalaProd G₁ G₂` into
`Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)`. -/
@[expose] def induBalaProdEdgeColor [DecidableRel G₂.Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2)))
    (x y : (V ⊕ W) ⊕ (V ⊕ W)) (hxy : (induBalaProd G₁ G₂).Adj x y) :
    Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit) :=
  let m := Fintype.card V
  match x, y with
  | .inl (.inl u₁), .inl (.inl u₂) =>
    Sum.inr (Sum.inl (g₃ ⟨s(u₁, u₂), by simpa using hxy⟩))
  | .inl (.inr v₁), .inl (.inr v₂) =>
    Sum.inr (Sum.inl (g₂ (Sum.inr ⟨s(v₁, v₂), by simpa using hxy⟩)))
  | .inl (.inl u), .inl (.inr v) =>
    Sum.inl (antiCirculantEntry (m + 1)
      ⟨(eV u).val, by omega⟩ ⟨(eW v).val, by omega⟩)
  | .inl (.inr v), .inl (.inl u) =>
    Sum.inl (antiCirculantEntry (m + 1)
      ⟨(eV u).val, by omega⟩ ⟨(eW v).val, by omega⟩)
  | .inr (.inl u₁), .inr (.inl u₂) =>
    Sum.inr (Sum.inl (g₃' ⟨s(u₁, u₂), by simpa using hxy⟩))
  | .inr (.inr v₁), .inr (.inr v₂) =>
    Sum.inr (Sum.inl (Equiv.addRight 1 (g₂ (Sum.inr ⟨s(v₁, v₂), by simpa using hxy⟩))))
  | .inr (.inl u), .inr (.inr v) =>
    Sum.inl (antiCirculantEntry (m + 1)
      ⟨(eV u).val, by omega⟩ ⟨(eW v).val + 1, by omega⟩)
  | .inr (.inr v), .inr (.inl u) =>
    Sum.inl (antiCirculantEntry (m + 1)
      ⟨(eV u).val, by omega⟩ ⟨(eW v).val + 1, by omega⟩)
  | .inl (.inr _), .inr (.inr _) => Sum.inr (Sum.inr ())
  | .inr (.inr _), .inl (.inr _) => Sum.inr (Sum.inr ())
  | .inl (.inl _), .inr (.inl _) => (by simp at hxy : False).elim
  | .inl (.inl _), .inr (.inr _) => (by simp at hxy : False).elim
  | .inl (.inr _), .inr (.inl _) => (by simp at hxy : False).elim
  | .inr (.inl _), .inl (.inl _) => (by simp at hxy : False).elim
  | .inr (.inl _), .inl (.inr _) => (by simp at hxy : False).elim
  | .inr (.inr _), .inl (.inl _) => (by simp at hxy : False).elim

lemma induBalaProdEdgeColor_symm [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))) (x y : (V ⊕ W) ⊕ (V ⊕ W))
    (hxy : (induBalaProd G₁ G₂).Adj x y) :
    induBalaProdEdgeColor hm eV eW g₂ g₃ g₃' y x hxy.symm =
      induBalaProdEdgeColor hm eV eW g₂ g₃ g₃' x y hxy := by
  rcases x with (u | v) | (u | v) <;> rcases y with (u' | v') | (u' | v') <;>
    simp only [induBalaProdEdgeColor]
  all_goals first
    | exact congrArg (fun e ↦ Sum.inr (Sum.inl (g₃ e))) (Subtype.ext Sym2.eq_swap)
    | exact congrArg (fun e ↦ Sum.inr (Sum.inl (g₂ (Sum.inr e)))) (Subtype.ext Sym2.eq_swap)
    | exact congrArg (fun e ↦ Sum.inr (Sum.inl (g₃' e))) (Subtype.ext Sym2.eq_swap)
    | exact congrArg (fun e ↦ Sum.inr (Sum.inl (Equiv.addRight 1 (g₂ (Sum.inr e)))))
        (Subtype.ext Sym2.eq_swap)

/-- Underlying color assignment on `((V ⊕ W) ⊕ (V ⊕ W)) ⊕ (induBalaProd G₁ G₂).edgeSet` into
`Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)`. -/
@[expose]
def induBalaProdColoringFun [DecidableRel G₂.Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))) :
    ((V ⊕ W) ⊕ (V ⊕ W)) ⊕ (induBalaProd G₁ G₂).edgeSet →
      Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)
  | Sum.inl (.inl (.inl u)) =>
    Sum.inl (antiCirculantEntry (Fintype.card V + 1)
      ⟨(eV u).val, by omega⟩ ⟨Fintype.card W, by omega⟩)
  | Sum.inl (.inl (.inr v)) => Sum.inr (Sum.inl (g₂ (Sum.inl v)))
  | Sum.inl (.inr (.inl u)) =>
    Sum.inl (antiCirculantEntry (Fintype.card V + 1)
      ⟨(eV u).val, by omega⟩ ⟨Fintype.card W + 1, by omega⟩)
  | Sum.inl (.inr (.inr v)) => Sum.inr (Sum.inl (Equiv.addRight 1 (g₂ (Sum.inl v))))
  | Sum.inr e =>
    EdgeLabeling.mk (induBalaProdEdgeColor hm eV eW g₂ g₃ g₃')
      (induBalaProdEdgeColor_symm hm eV eW g₂ g₃ g₃') e

lemma induBalaProdColoringFun_def [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2)))
    (z : ((V ⊕ W) ⊕ (V ⊕ W)) ⊕ (induBalaProd G₁ G₂).edgeSet) :
    induBalaProdColoringFun hm eV eW g₂ g₃ g₃' z = match z with
      | Sum.inl (.inl (.inl u)) =>
        Sum.inl (antiCirculantEntry (Fintype.card V + 1)
          ⟨(eV u).val, by omega⟩ ⟨Fintype.card W, by omega⟩)
      | Sum.inl (.inl (.inr v)) => Sum.inr (Sum.inl (g₂ (Sum.inl v)))
      | Sum.inl (.inr (.inl u)) =>
        Sum.inl (antiCirculantEntry (Fintype.card V + 1)
          ⟨(eV u).val, by omega⟩ ⟨Fintype.card W + 1, by omega⟩)
      | Sum.inl (.inr (.inr v)) => Sum.inr (Sum.inl (Equiv.addRight 1 (g₂ (Sum.inl v))))
      | Sum.inr e =>
        EdgeLabeling.mk (induBalaProdEdgeColor hm eV eW g₂ g₃ g₃')
          (induBalaProdEdgeColor_symm hm eV eW g₂ g₃ g₃') e := by
  rcases z with ((u | v) | (u | v)) | e <;> rfl

private lemma induBalaProdColoringFun_inr_eq [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))) {x y : (V ⊕ W) ⊕ (V ⊕ W)}
    (hadj : (induBalaProd G₁ G₂).Adj x y) :
    induBalaProdColoringFun hm eV eW g₂ g₃ g₃' (Sum.inr ⟨s(x, y), hadj⟩) =
      induBalaProdEdgeColor hm eV eW g₂ g₃ g₃' x y hadj := rfl

private lemma exists_edge_eq_of_mem {U : Type*} {K : SimpleGraph U} {u : U}
    (e : K.edgeSet) (hmem : u ∈ (e : Sym2 U)) :
    ∃ (u' : U) (hK : K.Adj u u'), e = ⟨s(u, u'), hK⟩ := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  exacts [⟨b, he, rfl⟩, ⟨a, he.symm, Subtype.ext Sym2.eq_swap⟩]

private lemma antiCirculantEntry_row_inj {k : ℕ} (r : Fin k) {c₁ c₂ : Fin k}
    (h : antiCirculantEntry k r c₁ = antiCirculantEntry k r c₂) :
    c₁ = c₂ := (antiCirculantLatinSquare k).row_injective r h

private lemma antiCirculantEntry_col_inj {k : ℕ} (c : Fin k) {r₁ r₂ : Fin k}
    (h : antiCirculantEntry k r₁ c = antiCirculantEntry k r₂ c) :
    r₁ = r₂ := (antiCirculantLatinSquare k).col_injective c h

private lemma induBala_inl_inr_ne [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    (g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2)))
    {x : (V ⊕ W) ⊕ (V ⊕ W)} {e : (induBalaProd G₁ G₂).edgeSet}
    (hx : x ∈ (e : Sym2 ((V ⊕ W) ⊕ (V ⊕ W)))) :
    induBalaProdColoringFun hm eV eW g₂ g₃ g₃' (Sum.inl x) ≠
      induBalaProdColoringFun hm eV eW g₂ g₃ g₃' (Sum.inr e) := by
  obtain ⟨y, hadj, rfl⟩ := exists_edge_eq_of_mem e hx
  rw [induBalaProdColoringFun_inr_eq]
  rcases x with (u | v) | (u | v) <;> rcases y with (u' | v') | (u' | v') <;>
    simp only [induBalaProdColoringFun, induBalaProdEdgeColor]
  · exact Sum.inl_ne_inr
  · intro h
    have hval := congrArg Fin.val
      (antiCirculantEntry_row_inj ⟨(eV u).val, by omega⟩ (Sum.inl.inj h))
    have hlt := (eW v').isLt; dsimp only at hval; omega
  · simp at hadj
  · simp at hadj
  · exact Sum.inr_ne_inl
  · intro h
    exact g₂.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v v'))
      (Sum.inl.inj (Sum.inr.inj h))
  · simp at hadj
  · exact fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
  · simp at hadj
  · simp at hadj
  · exact Sum.inl_ne_inr
  · intro h
    have hval := congrArg Fin.val
      (antiCirculantEntry_row_inj ⟨(eV u).val, by omega⟩ (Sum.inl.inj h))
    have hlt := (eW v').isLt; dsimp only at hval; omega
  · simp at hadj
  · exact fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
  · exact Sum.inr_ne_inl
  · intro h
    exact g₂.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v v'))
      ((Equiv.addRight 1).injective (Sum.inl.inj (Sum.inr.inj h)))

private lemma edgeSet_ne_of_adj_ne {U : Type*} {K : SimpleGraph U} {u w₁ w₂ : U}
    (hw : w₁ ≠ w₂) (h₁ : K.Adj u w₁) (h₂ : K.Adj u w₂) :
    (⟨s(u, w₁), h₁⟩ : K.edgeSet) ≠ ⟨s(u, w₂), h₂⟩ := fun heq ↦ by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
  exacts [hw h, K.loopless.irrefl u (h ▸ h₂)]

/-- Proper total coloring property for `induBalaProdColoringFun`. -/
theorem induBalaProdColoringFun_valid [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') :
    ∀ {p q : ((V ⊕ W) ⊕ (V ⊕ W)) ⊕ (induBalaProd G₁ G₂).edgeSet},
      (induBalaProd G₁ G₂).totalGraph.Adj p q →
      induBalaProdColoringFun hm eV eW g₂ g₃ g₃' p ≠
        induBalaProdColoringFun hm eV eW g₂ g₃ g₃' q := by
  rintro (p | e₁) (q | e₂) hadj
  · rw [totalGraph_adj_inl_inl] at hadj
    rcases p with (u₁ | v₁) | (u₁ | v₁) <;> rcases q with (u₂ | v₂) | (u₂ | v₂) <;>
      simp only [induBalaProdColoringFun]
    · intro h
      have hu := congrArg Fin.val
        (antiCirculantEntry_col_inj ⟨Fintype.card W, by omega⟩ (Sum.inl.inj h))
      exact (G₁.ne_of_adj (by simpa using hadj)) (eV.injective (Fin.ext hu))
    · exact Sum.inl_ne_inr
    · simp at hadj
    · simp at hadj
    · exact Sum.inr_ne_inl
    · intro h; exact g₂.valid (totalGraph_adj_inl_inl.mpr (by simpa using hadj))
        (Sum.inl.inj (Sum.inr.inj h))
    · simp at hadj
    · simp only [induBalaProd_adj_inl_inr, Sum.inr.injEq, exists_eq_left'] at hadj
      subst v₂
      exact fun h ↦ addRight_one_ne_self G₂.maxDegree _ (Sum.inl.inj (Sum.inr.inj h)).symm
    · simp at hadj
    · simp at hadj
    · intro h
      have hu := congrArg Fin.val
        (antiCirculantEntry_col_inj ⟨Fintype.card W + 1, by omega⟩ (Sum.inl.inj h))
      exact (G₁.ne_of_adj (by simpa using hadj)) (eV.injective (Fin.ext hu))
    · exact Sum.inl_ne_inr
    · simp at hadj
    · simp only [induBalaProd_adj_inr_inl, Sum.inr.injEq, exists_eq_left'] at hadj
      subst v₂
      exact fun h ↦ addRight_one_ne_self G₂.maxDegree _ (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inr_ne_inl
    · intro h
      exact g₂.valid (totalGraph_adj_inl_inl.mpr (by simpa using hadj))
        ((Equiv.addRight 1).injective (Sum.inl.inj (Sum.inr.inj h)))
  · exact induBala_inl_inr_ne hm eV eW g₂ g₃ g₃' (totalGraph_adj_inl_inr.mp hadj)
  · exact (induBala_inl_inr_ne hm eV eW g₂ g₃ g₃' (totalGraph_adj_inr_inl.mp hadj)).symm
  · obtain ⟨hne, x, hmem₁, hmem₂⟩ := totalGraph_adj_inr_inr.mp hadj
    obtain ⟨y₁, hadj₁, rfl⟩ := exists_edge_eq_of_mem e₁ hmem₁
    obtain ⟨y₂, hadj₂, rfl⟩ := exists_edge_eq_of_mem e₂ hmem₂
    have hxy : y₁ ≠ y₂ := fun heq ↦ hne (Subtype.ext (heq ▸ rfl))
    rw [induBalaProdColoringFun_inr_eq, induBalaProdColoringFun_inr_eq]
    rcases x with (u | v) | (u | v)
    · rcases y₁ with (u₁ | v₁) | (u₁ | v₁) <;> rcases y₂ with (u₂ | v₂) | (u₂ | v₂)
      all_goals try (exfalso; simp at hadj₁; done)
      all_goals try (exfalso; simp at hadj₂; done)
      all_goals simp only [induBalaProdEdgeColor]
      · exact fun h ↦ hxy (congrArg (Sum.inl ∘ Sum.inl) <|
          (isProperEdgeColoring_iff_forall_adj.mp hg₃) u u₁ u₂
            (by simpa using hadj₁) (by simpa using hadj₂) (Sum.inl.inj (Sum.inr.inj h)))
      · exact Sum.inr_ne_inl
      · exact Sum.inl_ne_inr
      · exact fun h ↦ by
          have hv := congrArg Fin.val (antiCirculantEntry_row_inj (k := Fintype.card V + 1)
            ⟨(eV u).val, by omega⟩ (Sum.inl.inj h))
          exact hxy (congrArg (Sum.inl ∘ Sum.inr) (eW.injective (Fin.ext hv)))
    · rcases y₁ with (u₁ | v₁) | (u₁ | v₁) <;> rcases y₂ with (u₂ | v₂) | (u₂ | v₂)
      all_goals try (exfalso; simp at hadj₁; done)
      all_goals try (exfalso; simp at hadj₂; done)
      all_goals simp only [induBalaProdEdgeColor]
      · exact fun h ↦ by
          have hu := congrArg Fin.val (antiCirculantEntry_col_inj (k := Fintype.card V + 1)
            ⟨(eW v).val, by omega⟩ (Sum.inl.inj h))
          exact hxy (congrArg (Sum.inl ∘ Sum.inl) (eV.injective (Fin.ext hu)))
      · exact Sum.inl_ne_inr
      · exact Sum.inl_ne_inr
      · exact Sum.inr_ne_inl
      · exact fun h ↦ by
          have hneG₂ := edgeSet_ne_of_adj_ne (fun hv ↦ hxy (congrArg (Sum.inl ∘ Sum.inr) hv))
            (by simpa using hadj₁ : G₂.Adj v v₁) (by simpa using hadj₂ : G₂.Adj v v₂)
          exact g₂.valid (totalGraph_adj_inr_inr.mpr ⟨hneG₂, v, Sym2.mem_mk_left v v₁,
            Sym2.mem_mk_left v v₂⟩) (Sum.inl.inj (Sum.inr.inj h))
      · exact fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
      · exact Sum.inr_ne_inl
      · exact fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
      · simp only [induBalaProd_adj_inl_inr, Sum.inr.injEq, exists_eq_left'] at hadj₁ hadj₂
        exact absurd (congrArg (Sum.inr ∘ Sum.inr) (hadj₁.trans hadj₂.symm)) hxy
    · rcases y₁ with (u₁ | v₁) | (u₁ | v₁) <;> rcases y₂ with (u₂ | v₂) | (u₂ | v₂)
      all_goals try (exfalso; simp at hadj₁; done)
      all_goals try (exfalso; simp at hadj₂; done)
      all_goals simp only [induBalaProdEdgeColor]
      · exact fun h ↦ hxy (congrArg (Sum.inr ∘ Sum.inl) <|
          (isProperEdgeColoring_iff_forall_adj.mp hg₃') u u₁ u₂
            (by simpa using hadj₁) (by simpa using hadj₂) (Sum.inl.inj (Sum.inr.inj h)))
      · exact Sum.inr_ne_inl
      · exact Sum.inl_ne_inr
      · exact fun h ↦ by
          have hv := congrArg Fin.val (antiCirculantEntry_row_inj (k := Fintype.card V + 1)
            ⟨(eV u).val, by omega⟩ (Sum.inl.inj h))
          dsimp only at hv
          exact hxy (congrArg (Sum.inr ∘ Sum.inr) (eW.injective (Fin.ext (by omega))))
    · rcases y₁ with (u₁ | v₁) | (u₁ | v₁) <;> rcases y₂ with (u₂ | v₂) | (u₂ | v₂)
      all_goals try (exfalso; simp at hadj₁; done)
      all_goals try (exfalso; simp at hadj₂; done)
      all_goals simp only [induBalaProdEdgeColor]
      · simp only [induBalaProd_adj_inr_inl, Sum.inr.injEq, exists_eq_left'] at hadj₁ hadj₂
        exact absurd (congrArg (Sum.inl ∘ Sum.inr) (hadj₁.trans hadj₂.symm)) hxy
      · exact Sum.inr_ne_inl
      · exact fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
      · exact Sum.inl_ne_inr
      · exact fun h ↦ by
          have hu := congrArg Fin.val (antiCirculantEntry_col_inj (k := Fintype.card V + 1)
            ⟨(eW v).val + 1, by omega⟩ (Sum.inl.inj h))
          exact hxy (congrArg (Sum.inr ∘ Sum.inl) (eV.injective (Fin.ext hu)))
      · exact Sum.inl_ne_inr
      · exact fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
      · exact Sum.inr_ne_inl
      · exact fun h ↦ by
          have hneG₂ := edgeSet_ne_of_adj_ne (fun hv ↦ hxy (congrArg (Sum.inr ∘ Sum.inr) hv))
            (by simpa using hadj₁ : G₂.Adj v v₁) (by simpa using hadj₂ : G₂.Adj v v₂)
          exact g₂.valid (totalGraph_adj_inr_inr.mpr ⟨hneG₂, v, Sym2.mem_mk_left v v₁,
            Sym2.mem_mk_left v v₂⟩) ((Equiv.addRight 1).injective (Sum.inl.inj (Sum.inr.inj h)))

/-- Explicit proper total coloring of `induBalaProd G₁ G₂` into
`Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)`. -/
@[expose] def induBalaProdColoring [DecidableRel G₂.Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') :
    (induBalaProd G₁ G₂).totalGraph.Coloring
      (Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)) :=
  Coloring.mk (induBalaProdColoringFun hm eV eW g₂ g₃ g₃')
    (induBalaProdColoringFun_valid hm eV eW g₂ hg₃ hg₃')

lemma induBalaProdColoring_def [DecidableRel G₂.Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') :
    induBalaProdColoring hm eV eW g₂ hg₃ hg₃' =
      Coloring.mk (induBalaProdColoringFun hm eV eW g₂ g₃ g₃')
        (induBalaProdColoringFun_valid hm eV eW g₂ hg₃ hg₃') := rfl

@[simp, grind =] theorem induBalaProdColoring_apply [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (eV : V ≃ Fin (Fintype.card V))
    (eW : W ≃ Fin (Fintype.card W)) (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃')
    (z : ((V ⊕ W) ⊕ (V ⊕ W)) ⊕ (induBalaProd G₁ G₂).edgeSet) :
    induBalaProdColoring hm eV eW g₂ hg₃ hg₃' z =
      induBalaProdColoringFun hm eV eW g₂ g₃ g₃' z := rfl

end Construction

/-! ### Claims 8–10: Submatrix color-set separation and AVD verification -/

section Claims

variable {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
  [DecidableRel G₂.Adj]

private lemma mem_preimage_inl_totalColorSet_iff (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃')
    (x : (V ⊕ W) ⊕ (V ⊕ W)) (c : Fin (Fintype.card V + 1)) :
    Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') x ↔
      induBalaProdColoringFun hm eV eW g₂ g₃ g₃' (Sum.inl x) = Sum.inl c ∨
        ∃ y, ∃ hadj : (induBalaProd G₁ G₂).Adj x y,
          induBalaProdEdgeColor hm eV eW g₂ g₃ g₃' x y hadj = Sum.inl c := by
  rw [mem_totalColorSet_iff, induBalaProdColoring_apply]
  constructor
  · rintro (h | ⟨e, hmem, hedge⟩)
    · exact Or.inl h
    · obtain ⟨y, hadj, rfl⟩ := exists_edge_eq_of_mem e hmem
      exact Or.inr ⟨y, hadj, by simpa [induBalaProdColoring_apply, induBalaProdColoringFun_inr_eq]
        using hedge⟩
  · rintro (h | ⟨y, hadj, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨s(x, y), hadj⟩, Sym2.mem_mk_left x y, by
        simpa [induBalaProdColoring_apply, induBalaProdColoringFun_inr_eq] using hy⟩

private lemma preimage_inl_totalColorSet_inl_inl (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') (u : V) :
    {c : Fin (Fintype.card V + 1) |
      Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inl u))} =
      (submatrixRowSet (Fintype.card V + 1) (Fintype.card W + 1) 0
        ⟨(eV u).val, by omega⟩ : Set (Fin (Fintype.card V + 1))) := by
  ext c
  rw [Set.mem_ofPred_eq, mem_preimage_inl_totalColorSet_iff, Finset.mem_coe,
    mem_submatrixRowSet_iff]
  constructor
  · rintro (h | ⟨(u' | v') | (u' | v'), hadj, hedge⟩)
    · refine ⟨⟨Fintype.card W, Nat.lt_succ_self _⟩, ?_⟩
      simpa [Nat.mod_eq_of_lt (by omega : Fintype.card W < Fintype.card V + 1)]
        using (Sum.inl.inj h)
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
    · simp only [induBalaProdEdgeColor] at hedge
      refine ⟨⟨(eW v').val, Nat.lt_succ_of_lt (eW v').isLt⟩, ?_⟩
      simpa [Nat.mod_eq_of_lt (by omega : (eW v').val < Fintype.card V + 1)]
        using (Sum.inl.inj hedge)
    · simp at hadj
    · simp at hadj
  · rintro ⟨⟨j, hj⟩, rfl⟩
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : j < Fintype.card V + 1)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · refine Or.inr ⟨.inl (.inr (eW.symm ⟨j, hj'⟩)), by simp, ?_⟩
      simp [induBalaProdEdgeColor]
    · exact Or.inl rfl

private lemma preimage_inl_totalColorSet_inr_inl (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') (u : V) :
    {c : Fin (Fintype.card V + 1) |
      Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inl u))} =
      (submatrixRowSet (Fintype.card V + 1) (Fintype.card W + 1) 1
        ⟨(eV u).val, by omega⟩ : Set (Fin (Fintype.card V + 1))) := by
  ext c
  rw [Set.mem_ofPred_eq, mem_preimage_inl_totalColorSet_iff, Finset.mem_coe,
    mem_submatrixRowSet_iff]
  constructor
  · rintro (h | ⟨(u' | v') | (u' | v'), hadj, hedge⟩)
    · refine ⟨⟨Fintype.card W, Nat.lt_succ_self _⟩, ?_⟩
      convert (Sum.inl.inj h) using 2
      exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · simp at hadj
    · simp at hadj
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
    · simp only [induBalaProdEdgeColor] at hedge
      refine ⟨⟨(eW v').val, Nat.lt_succ_of_lt (eW v').isLt⟩, ?_⟩
      convert (Sum.inl.inj hedge) using 2
      exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · rintro ⟨⟨j, hj⟩, rfl⟩
    have hfin : (⟨(1 + j) % (Fintype.card V + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (Fintype.card V + 1)) = ⟨j + 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · refine Or.inr ⟨.inr (.inr (eW.symm ⟨j, hj'⟩)), by simp, ?_⟩
      simp only [induBalaProdEdgeColor, Equiv.apply_symm_apply]
      congr 2; exact hfin.symm
    · refine Or.inl ?_
      change Sum.inl (antiCirculantEntry _ _ _) = _
      congr 2; exact hfin.symm

private lemma preimage_inl_totalColorSet_inl_inr (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') (v : W) :
    {c : Fin (Fintype.card V + 1) |
      Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inr v))} =
      (submatrixColSet (Fintype.card V + 1) (Fintype.card V) 0
        ⟨(eW v).val, by omega⟩ : Set (Fin (Fintype.card V + 1))) := by
  ext c
  rw [Set.mem_ofPred_eq, mem_preimage_inl_totalColorSet_iff, Finset.mem_coe,
    mem_submatrixColSet_iff]
  constructor
  · rintro (h | ⟨(u' | v') | (u' | v'), hadj, hedge⟩)
    · simp only [induBalaProdColoringFun] at h; exact absurd h Sum.inr_ne_inl
    · refine ⟨eV u', ?_⟩
      simp only [induBalaProdEdgeColor, Sum.inl.injEq] at hedge
      simpa [Nat.mod_eq_of_lt (by omega : (eV u').val < Fintype.card V + 1)] using hedge
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
    · simp at hadj
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
  · rintro ⟨i, rfl⟩
    refine Or.inr ⟨.inl (.inl (eV.symm i)), by simp, ?_⟩
    simp [induBalaProdEdgeColor, Nat.mod_eq_of_lt (by omega : i.val < Fintype.card V + 1)]

private lemma preimage_inl_totalColorSet_inr_inr (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') (v : W) :
    {c : Fin (Fintype.card V + 1) |
      Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inr v))} =
      (submatrixColSet (Fintype.card V + 1) (Fintype.card V) 0
        ⟨(eW v).val + 1, by omega⟩ : Set (Fin (Fintype.card V + 1))) := by
  ext c
  rw [Set.mem_ofPred_eq, mem_preimage_inl_totalColorSet_iff, Finset.mem_coe,
    mem_submatrixColSet_iff]
  constructor
  · rintro (h | ⟨(u' | v') | (u' | v'), hadj, hedge⟩)
    · simp only [induBalaProdColoringFun] at h; exact absurd h Sum.inr_ne_inl
    · simp at hadj
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
    · refine ⟨eV u', ?_⟩
      simp only [induBalaProdEdgeColor, Sum.inl.injEq] at hedge
      simpa [Nat.mod_eq_of_lt (by omega : (eV u').val < Fintype.card V + 1)] using hedge
    · simp only [induBalaProdEdgeColor] at hedge; exact absurd hedge Sum.inr_ne_inl
  · rintro ⟨i, rfl⟩
    refine Or.inr ⟨.inr (.inl (eV.symm i)), by simp, ?_⟩
    simp [induBalaProdEdgeColor, Nat.mod_eq_of_lt (by omega : i.val < Fintype.card V + 1)]

/-- Submatrix separation properties on the bipartite cross-edges of $H_1$ and $H_2$: distinct
vertices within $G_1$, $G_1'$, $G_2$, or $G_2'$ have distinct `Fin (m + 1)` color-set traces. -/
theorem claim8_bipartite_subcoloring_properties (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') :
    let h := induBalaProdColoring hm eV eW g₂ hg₃ hg₃'
    let P := induBalaProd G₁ G₂
    (∀ {u₁ u₂ : V}, u₁ ≠ u₂ →
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inl (.inl u₁))} ≠
        {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inl (.inl u₂))}) ∧
    (∀ {u₁ u₂ : V}, u₁ ≠ u₂ →
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inr (.inl u₁))} ≠
        {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inr (.inl u₂))}) ∧
    (∀ {v₁ v₂ : W}, v₁ ≠ v₂ →
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inl (.inr v₁))} ≠
        {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inl (.inr v₂))}) ∧
    (∀ {v₁ v₂ : W}, v₁ ≠ v₂ →
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inr (.inr v₁))} ≠
        {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inr (.inr v₂))}) := by
  refine ⟨fun {u₁ u₂} hu ↦ ?_, fun {u₁ u₂} hu ↦ ?_, fun {v₁ v₂} hv ↦ ?_, fun {v₁ v₂} hv ↦ ?_⟩
  · rw [preimage_inl_totalColorSet_inl_inl, preimage_inl_totalColorSet_inl_inl]
    exact mt Finset.coe_inj.mp <|
      submatrixRowSet_ne_of_ne (by omega) (by omega) 0
        fun h ↦ hu (eV.injective (Fin.ext (by simpa using congrArg Fin.val h)))
  · rw [preimage_inl_totalColorSet_inr_inl, preimage_inl_totalColorSet_inr_inl]
    exact mt Finset.coe_inj.mp <|
      submatrixRowSet_ne_of_ne (by omega) (by omega) 1
        fun h ↦ hu (eV.injective (Fin.ext (by simpa using congrArg Fin.val h)))
  · rw [preimage_inl_totalColorSet_inl_inr, preimage_inl_totalColorSet_inl_inr]
    exact mt Finset.coe_inj.mp <|
      submatrixColSet_ne_of_ne (by omega) (by omega) 0
        fun h ↦ hv (eW.injective (Fin.ext (by simpa using congrArg Fin.val h)))
  · rw [preimage_inl_totalColorSet_inr_inr, preimage_inl_totalColorSet_inr_inr]
    exact mt Finset.coe_inj.mp <|
      submatrixColSet_ne_of_ne (by omega) (by omega) 0
        fun h ↦ hv (eW.injective (Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val h))))

/-- Cross-copy separation: for every `v : W`, the `Fin (m + 1)` edge color sets at `.inl (.inr v)`
and `.inr (.inr v)` are distinct. -/
theorem claim9_cross_copy_edgeColorSet_ne (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') (v : W) :
    let h := induBalaProdColoring hm eV eW g₂ hg₃ hg₃'
    let P := induBalaProd G₁ G₂
    {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inl (.inr v))} ≠
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ P.totalColorSet h (.inr (.inr v))} := by
  dsimp only
  rw [preimage_inl_totalColorSet_inl_inr hm eV eW g₂ hg₃ hg₃' v,
    preimage_inl_totalColorSet_inr_inr hm eV eW g₂ hg₃ hg₃' v]
  exact mt Finset.coe_inj.mp <|
    submatrixColSet_ne_of_ne (by omega) (by omega) 0
      fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega

/-- Adjacent-vertex-distinguishing property: `induBalaProdColoring` is an AVD total coloring of
`induBalaProd G₁ G₂`. -/
theorem claim10_induBalaProd_avd_total_coloring (hm : Fintype.card W + 1 < Fintype.card V)
    (eV : V ≃ Fin (Fintype.card V)) (eW : W ≃ Fin (Fintype.card W))
    (g₂ : G₂.totalGraph.Coloring (Fin (G₂.maxDegree + 2)))
    {g₃ g₃' : G₁.EdgeLabeling (Fin (G₂.maxDegree + 2))}
    (hg₃ : G₁.IsProperEdgeColoring g₃) (hg₃' : G₁.IsProperEdgeColoring g₃') :
    (induBalaProd G₁ G₂).IsAvdTotalColoring (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') := by
  classical
  have h8 := claim8_bipartite_subcoloring_properties hm eV eW g₂ hg₃ hg₃'
  rintro ((u₁ | v₁) | (u₁ | v₁)) ((u₂ | v₂) | (u₂ | v₂)) hadj heq
  · have hne : u₁ ≠ u₂ := G₁.ne_of_adj (by simpa using hadj)
    exact h8.1 hne (by ext c; simp [heq])
  · have hL : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inl u₁))}.ncard =
        Fintype.card W + 1 := by
      rw [preimage_inl_totalColorSet_inl_inl hm eV eW g₂ hg₃ hg₃' u₁, Set.ncard_coe_finset,
        card_submatrixRowSet (by omega)]
    have hR : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inr v₂))}.ncard =
        Fintype.card V := by
      rw [preimage_inl_totalColorSet_inl_inr hm eV eW g₂ hg₃ hg₃' v₂, Set.ncard_coe_finset,
        card_submatrixColSet (by omega)]
    have hEq := congrArg (fun S : Set _ ↦
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ S}.ncard) heq
    rw [hL, hR] at hEq; omega
  · simp at hadj
  · simp at hadj
  · have hL : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inr v₁))}.ncard =
        Fintype.card V := by
      rw [preimage_inl_totalColorSet_inl_inr hm eV eW g₂ hg₃ hg₃' v₁, Set.ncard_coe_finset,
        card_submatrixColSet (by omega)]
    have hR : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inl (.inl u₂))}.ncard =
        Fintype.card W + 1 := by
      rw [preimage_inl_totalColorSet_inl_inl hm eV eW g₂ hg₃ hg₃' u₂, Set.ncard_coe_finset,
        card_submatrixRowSet (by omega)]
    have hEq := congrArg (fun S : Set _ ↦
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ S}.ncard) heq
    rw [hL, hR] at hEq; omega
  · have hne : v₁ ≠ v₂ := G₂.ne_of_adj (by simpa using hadj)
    exact h8.2.2.1 hne (by ext c; simp [heq])
  · simp at hadj
  · simp only [induBalaProd_adj_inl_inr, Sum.inr.injEq, exists_eq_left'] at hadj
    subst v₂
    exact claim9_cross_copy_edgeColorSet_ne hm eV eW g₂ hg₃ hg₃' v₁ (by ext c; simp [heq])
  · simp at hadj
  · simp at hadj
  · have hne : u₁ ≠ u₂ := G₁.ne_of_adj (by simpa using hadj)
    exact h8.2.1 hne (by ext c; simp [heq])
  · have hL : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inl u₁))}.ncard =
        Fintype.card W + 1 := by
      rw [preimage_inl_totalColorSet_inr_inl hm eV eW g₂ hg₃ hg₃' u₁, Set.ncard_coe_finset,
        card_submatrixRowSet (by omega)]
    have hR : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inr v₂))}.ncard =
        Fintype.card V := by
      rw [preimage_inl_totalColorSet_inr_inr hm eV eW g₂ hg₃ hg₃' v₂, Set.ncard_coe_finset,
        card_submatrixColSet (by omega)]
    have hEq := congrArg (fun S : Set _ ↦
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ S}.ncard) heq
    rw [hL, hR] at hEq; omega
  · simp at hadj
  · simp only [induBalaProd_adj_inr_inl, Sum.inr.injEq, exists_eq_left'] at hadj
    subst v₂
    exact (claim9_cross_copy_edgeColorSet_ne hm eV eW g₂ hg₃ hg₃' v₁).symm (by ext c; simp [heq])
  · have hL : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inr v₁))}.ncard =
        Fintype.card V := by
      rw [preimage_inl_totalColorSet_inr_inr hm eV eW g₂ hg₃ hg₃' v₁, Set.ncard_coe_finset,
        card_submatrixColSet (by omega)]
    have hR : {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ (induBalaProd G₁ G₂).totalColorSet
        (induBalaProdColoring hm eV eW g₂ hg₃ hg₃') (.inr (.inl u₂))}.ncard =
        Fintype.card W + 1 := by
      rw [preimage_inl_totalColorSet_inr_inl hm eV eW g₂ hg₃ hg₃' u₂, Set.ncard_coe_finset,
        card_submatrixRowSet (by omega)]
    have hEq := congrArg (fun S : Set _ ↦
      {c : Fin (Fintype.card V + 1) | Sum.inl c ∈ S}.ncard) heq
    rw [hL, hR] at hEq; omega
  · have hne : v₁ ≠ v₂ := G₂.ne_of_adj (by simpa using hadj)
    exact h8.2.2.2 hne (by ext c; simp [heq])

end Claims

/-! ### Main theorem (Theorem 8.1) -/

section MainTheorem

variable {V W : Type*}

private lemma induBalaProd_eq_bot_of_isEmpty [Fintype V] [Fintype W] [IsEmpty W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg : G₁.maxDegree ≤ G₂.maxDegree) :
    induBalaProd G₁ G₂ = ⊥ := by
  have hG₂_zero : G₂.maxDegree = 0 :=
    Nat.eq_zero_of_le_zero (maxDegree_le_of_forall_degree_le _ _ fun w ↦ isEmptyElim w)
  have hG₁_zero : G₁.maxDegree = 0 := Nat.eq_zero_of_le_zero (hdeg.trans hG₂_zero.le)
  have hG₁_bot : G₁ = ⊥ := by
    ext u v; refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim⟩
    have hpos : 0 < G₁.degree u := by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (mem_neighborFinset G₁ u v).mpr hadj⟩
    have := G₁.degree_le_maxDegree u; omega
  ext ((u | v) | (u | v)) ((u' | v') | (u' | v'))
  · simp [hG₁_bot]
  · exact isEmptyElim v'
  · simp
  · exact isEmptyElim v'
  · exact isEmptyElim v
  · exact isEmptyElim v
  · exact isEmptyElim v
  · exact isEmptyElim v
  · simp
  · exact isEmptyElim v'
  · simp [hG₁_bot]
  · exact isEmptyElim v'
  · exact isEmptyElim v
  · exact isEmptyElim v
  · exact isEmptyElim v
  · exact isEmptyElim v

/-- Explicit AVD `(Δ(G₁ ⧬ G₂) + 3)`-total-colorability of `induBalaProd G₁ G₂`. -/
theorem avdTotalColorable_induBalaProd [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (induBalaProd G₁ G₂).Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (hdeg : G₁.maxDegree ≤ G₂.maxDegree) (hG₂ : G₂.SatisfiesTotalColoringConjecture) :
    (induBalaProd G₁ G₂).AvdTotalColorable ((induBalaProd G₁ G₂).maxDegree + 3) := by
  classical
  rcases isEmpty_or_nonempty W with hW | _
  · have hbot := induBalaProd_eq_bot_of_isEmpty G₁ G₂ hdeg
    have hmax : (induBalaProd G₁ G₂).maxDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_)
      rw [← card_neighborFinset_eq_degree, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hadj : (induBalaProd G₁ G₂).Adj x y := (mem_neighborFinset _ x y).mp hy
      exact absurd hadj (by simp [hbot])
    rw [hmax]; exact (avdTotalColorable_one_iff.mpr hbot).mono (by omega)
  · have _ : Nonempty V := ⟨(Fintype.equivFin V).symm ⟨0, by omega⟩⟩
    obtain ⟨g₂⟩ := satisfiesTotalColoringConjecture_iff_colorable.mp hG₂
    obtain ⟨g₃, hg₃⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
      G₁.colorable_lineGraph_maxDegree_add_one
    have hinj : Function.Injective (Fin.castLE (by omega : G₁.maxDegree + 1 ≤ G₂.maxDegree + 2)) :=
      Fin.castLE_injective _
    have hc := claim10_induBalaProd_avd_total_coloring hm (Fintype.equivFin V)
      (Fintype.equivFin W) g₂ (hg₃.compRight_of_injective hinj) (hg₃.compRight_of_injective hinj)
    have hcard : Fintype.card
        (Fin (Fintype.card V + 1) ⊕ (Fin (G₂.maxDegree + 2) ⊕ Unit)) =
        (induBalaProd G₁ G₂).maxDegree + 3 := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_unit, maxDegree_induBalaProd_eq G₁ G₂ hdeg hm]
      omega
    exact hcard ▸ hc.avdTotalColorable

/-- AVD total chromatic bound for `induBalaProd G₁ G₂`:
`χ''_a(G₁ ⧬ G₂) ≤ Δ(G₁ ⧬ G₂) + 3`. -/
theorem avdTotalChromaticNumber_induBalaProd_le [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (induBalaProd G₁ G₂).Adj] (hm : Fintype.card W + 1 < Fintype.card V)
    (hdeg : G₁.maxDegree ≤ G₂.maxDegree) (hG₂ : G₂.SatisfiesTotalColoringConjecture) :
    (induBalaProd G₁ G₂).avdTotalChromaticNumber ≤ (induBalaProd G₁ G₂).maxDegree + 3 := by
  simpa [Nat.cast_add] using
    (avdTotalColorable_induBalaProd G₁ G₂ hm hdeg hG₂).avdTotalChromaticNumber_le

/-- If `G₁` and `G₂` are finite simple graphs of orders `m` and `n` with `n + 1 < m`,
`Δ(G₁) ≤ Δ(G₂)`, and `G₂` satisfies the Total Coloring Conjecture, then `induBalaProd G₁ G₂`
satisfies the AVD Total Coloring Conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_induBalaProd [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hm : Fintype.card W + 1 < Fintype.card V) (hdeg : G₁.maxDegree ≤ G₂.maxDegree)
    (hG₂ : G₂.SatisfiesTotalColoringConjecture) :
    (induBalaProd G₁ G₂).SatisfiesAvdTotalColoringConjecture := by
  classical
  rw [satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable]
  exact avdTotalColorable_induBalaProd G₁ G₂ hm hdeg hG₂

end MainTheorem

/-! ### Concrete `[Nontrivial]` witness on $P_5 \blacktriangledown P_3$ -/

section Witness

/-- The path graph $P_5$ (`pathGraph 5`) has maximum degree `2`. -/
theorem maxDegree_pathGraph_five : (pathGraph 5).maxDegree = 2 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide
  · calc 2 = (pathGraph 5).degree 1 := by decide
      _ ≤ (pathGraph 5).maxDegree := (pathGraph 5).degree_le_maxDegree 1

/-- Non-vacuity witness: the Indu--Bala product $P_5 \blacktriangledown P_3$ (`m = 5 > 3 + 1`,
`Δ(P_5) = 2 ≤ 2 = Δ(P_3)`) satisfies the AVD total coloring conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_pathGraph_five_induBalaProd_three :
    (induBalaProd (pathGraph 5) (pathGraph 3)).SatisfiesAvdTotalColoringConjecture :=
  satisfiesAvdTotalColoringConjecture_induBalaProd (pathGraph 5) (pathGraph 3) (by decide)
    (by rw [maxDegree_pathGraph_five, maxDegree_pathGraph_three])
    (isTree_pathGraph_add_one 2).satisfiesTotalColoringConjecture

end Witness

end Papers.arxiv_2609_03411
