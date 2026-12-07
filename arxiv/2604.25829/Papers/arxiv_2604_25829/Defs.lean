module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.InducedPlanarTuran
public import PaperLib.Combinatorics.PlanarExtremal.PlanarTuran
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions for Induced Planar Turán Numbers

Builds on the induced planar Turán definitions
`Papers.arxiv_2604_25829.inducedPlanarExtremalNumber`,
`Papers.arxiv_2604_25829.IsInducedPlanarExtremal`, and
`Papers.arxiv_2604_25829.triangulatedPentagonGraph` (imported from
`Papers.arxiv_2604_25829.InducedPlanarTuran`), proves the paper's monotonicity
comparison `planarExtremalNumber_le_inducedPlanarExtremalNumber`, and defines the paper-specific
forbidden and extremal graphs $\Theta_k$ (`thetaGraph`, `IsThetaGraph`), $\Theta_4$
(`thetaFourGraph`), and $H_{n,4}$ (`pathFourExtremalGraph`), plus `@[simp]` / `_def` / `_iff`
interfaces.

## Main declarations

* `planarExtremalNumber_le_inducedPlanarExtremalNumber`: comparison
  $\mathrm{ex}_{\mathcal{P}}(n, H) \le \mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}})$.
* `thetaGraph`, `IsThetaGraph`, `thetaFourGraph`: cycles with one chord $\Theta_k$, the
  collection predicate `IsThetaGraph`, and the diamond graph $\Theta_4$.
* `pathFourExtremalGraph`: the extremal graph $H_{n,4} = (a P_3 \sqcup P_b) + K_2$ for `n ≥ 2`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 1):
* Line 220 (`\ex_\cP(n, F^\ind)`): `inducedPlanarExtremalNumber`,
  `IsInducedPlanarExtremal` (via `InducedPlanarTuran`).
* Line 229 (`\ex_\cP(n, F^\ind) \ge \ex_\cP(n, F)`):
  `planarExtremalNumber_le_inducedPlanarExtremalNumber`.
* Line 264 ($\Theta_k$, $\Theta_4$): `thetaGraph`, `IsThetaGraph`, `thetaFourGraph`.
* Line 305 ($H_{n,4}$, also line 605): `pathFourExtremalGraph`.
* Line 1245 ($C_{5,2}$): `triangulatedPentagonGraph` (via `InducedPlanarTuran`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section InducedPlanarExtremal

/-- Monotonicity with respect to non-induced planar Turán numbers:
`planarExtremalNumber n H ≤ inducedPlanarExtremalNumber n H` (`main.tex:229`). -/
theorem planarExtremalNumber_le_inducedPlanarExtremalNumber {W : Type*} (n : ℕ)
    (H : SimpleGraph W) :
    planarExtremalNumber n H ≤ inducedPlanarExtremalNumber n H := by
  rw [planarExtremalNumber_le_iff]
  intro G hpl hfree
  have hind : G.IsInducedSubgraphFree H := fun ⟨f⟩ ↦ hfree ⟨f.toCopy⟩
  have hle := ncard_edgeSet_le_inducedPlanarExtremalNumber hpl hind
  rwa [Nat.card_fin] at hle

end InducedPlanarExtremal

section PaperGraphs

/-! ### $\Theta_k$, $\Theta_4$, and $H_{n,4}$ -/

/-- A cycle graph `cycleGraph k` with an added chord between distinct non-consecutive vertices
`i, j : Fin k`, provided `4 ≤ k` and `¬ (cycleGraph k).Adj i j`. When `i` and `j` are already
adjacent or equal, no chord is added beyond `cycleGraph k`. -/
@[expose] def thetaGraph (k : ℕ) (i j : Fin k) : SimpleGraph (Fin k) :=
  cycleGraph k ⊔ SimpleGraph.fromRel (fun a b ↦ a = i ∧ b = j)

/-- Definitional expansion of `thetaGraph`. -/
theorem thetaGraph_def (k : ℕ) (i j : Fin k) :
    thetaGraph k i j = cycleGraph k ⊔ SimpleGraph.fromRel (fun a b ↦ a = i ∧ b = j) := rfl

instance instDecidableRelThetaGraphAdj (k : ℕ) (i j : Fin k) :
    DecidableRel (thetaGraph k i j).Adj :=
  inferInstanceAs (DecidableRel
    (cycleGraph k ⊔ SimpleGraph.fromRel (fun a b : Fin k ↦ a = i ∧ b = j)).Adj)

@[simp]
theorem thetaGraph_adj (k : ℕ) (i j u v : Fin k) :
    (thetaGraph k i j).Adj u v ↔
      (cycleGraph k).Adj u v ∨ (u ≠ v ∧ ((u = i ∧ v = j) ∨ (v = i ∧ u = j))) := by
  simp [thetaGraph_def, SimpleGraph.fromRel]

/-- Predicate characterizing members of the collection $\Theta_k$: `G` is isomorphic to
`thetaGraph k i j` for some non-consecutive distinct vertices `i, j : Fin k` (with `4 ≤ k`). -/
@[expose] def IsThetaGraph (k : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  4 ≤ k ∧ ∃ i j : Fin k, i ≠ j ∧ ¬ (cycleGraph k).Adj i j ∧ Nonempty (G ≃g thetaGraph k i j)

/-- Definitional expansion of `IsThetaGraph`. -/
theorem isThetaGraph_def (k : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsThetaGraph k G =
      (4 ≤ k ∧ ∃ i j : Fin k, i ≠ j ∧ ¬ (cycleGraph k).Adj i j ∧
        Nonempty (G ≃g thetaGraph k i j)) := rfl

@[simp]
theorem isThetaGraph_iff (k : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsThetaGraph k G ↔
      4 ≤ k ∧ ∃ i j : Fin k, i ≠ j ∧ ¬ (cycleGraph k).Adj i j ∧
        Nonempty (G ≃g thetaGraph k i j) := Iff.rfl

/-- The canonical diamond graph $\Theta_4$: a $4$-cycle `0 - 1 - 2 - 3 - 0` with chord `0 - 2`. -/
@[expose] def thetaFourGraph : SimpleGraph (Fin 4) :=
  thetaGraph 4 0 2

/-- Definitional expansion of `thetaFourGraph`. -/
theorem thetaFourGraph_def : thetaFourGraph = thetaGraph 4 0 2 := rfl

instance instDecidableRelThetaFourGraphAdj : DecidableRel thetaFourGraph.Adj :=
  instDecidableRelThetaGraphAdj 4 0 2

@[simp]
theorem thetaFourGraph_adj (u v : Fin 4) :
    thetaFourGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(1, 3) := by
  fin_cases u <;> fin_cases v <;> decide

theorem isThetaGraph_thetaFourGraph : IsThetaGraph 4 thetaFourGraph := by
  refine ⟨le_rfl, 0, 2, by decide, by decide, ⟨Iso.refl⟩⟩

theorem thetaFourGraph_card_edgeFinset : thetaFourGraph.edgeFinset.card = 5 := by
  decide

theorem thetaFourGraph_ncard_edgeSet : thetaFourGraph.edgeSet.ncard = 5 := by
  rw [← thetaFourGraph.coe_edgeFinset, Set.ncard_coe_finset, thetaFourGraph_card_edgeFinset]

/-- An induced copy of $\Theta_4$ in `G` is equivalent to four distinct vertices `a, b, c, d`
forming cycle `a - b - c - d - a` with diagonal `a - c` and non-edge `b - d`. -/
theorem exists_thetaFourGraph_embedding_iff {V : Type*} {G : SimpleGraph V} :
    Nonempty (thetaFourGraph ↪g G) ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ G.Adj a c ∧ ¬ G.Adj b d := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, f 1, f 2, f 3, f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      f.map_adj_iff.mpr (by decide), fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda, eac, nbd⟩
    let toFun : Fin 4 → V
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
    have hinj : Function.Injective toFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [toFun] at hij
      all_goals first
        | rfl | exact (hab hij).elim | exact (hac hij).elim | exact (had hij).elim
        | exact (hab hij.symm).elim | exact (hbc hij).elim | exact (hbd hij).elim
        | exact (hac hij.symm).elim | exact (hbc hij.symm).elim | exact (hcd hij).elim
        | exact (had hij.symm).elim | exact (hbd hij.symm).elim | exact (hcd hij.symm).elim
    refine ⟨⟨⟨toFun, hinj⟩, ?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp only [thetaFourGraph_adj, toFun, ne_eq, Sym2.eq_iff]
    all_goals first
      | exact iff_of_false (fun h ↦ G.loopless.irrefl _ h) (by decide)
      | exact iff_of_true eab (by decide)
      | exact iff_of_true eab.symm (by decide)
      | exact iff_of_true eac (by decide)
      | exact iff_of_true eac.symm (by decide)
      | exact iff_of_true eda.symm (by decide)
      | exact iff_of_true eda (by decide)
      | exact iff_of_true ebc (by decide)
      | exact iff_of_true ebc.symm (by decide)
      | exact iff_of_false nbd (by decide)
      | exact iff_of_false (fun h ↦ nbd h.symm) (by decide)
      | exact iff_of_true ecd (by decide)
      | exact iff_of_true ecd.symm (by decide)

/-- Convenient characterization of `G.IsInducedSubgraphFree thetaFourGraph`: common neighbors of
every edge in `G` are pairwise adjacent. -/
theorem isInducedSubgraphFree_thetaFourGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsInducedSubgraphFree thetaFourGraph ↔
      ∀ ⦃a c b d : V⦄, G.Adj a c → b ≠ d →
        G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d → G.Adj b d := by
  constructor
  · intro hfree a c b d hac hbd hab hcb had hcd
    by_contra hnbd
    apply hfree
    rw [IsIndContained, exists_thetaFourGraph_embedding_iff]
    exact ⟨a, b, c, d, hab.ne, hac.ne, had.ne, hcb.ne.symm, hbd, hcd.ne,
      hab, hcb.symm, hcd, had.symm, hac, hnbd⟩
  · intro hall ⟨f⟩
    obtain ⟨a, b, c, d, -, -, -, -, hbd, -, eab, ebc, ecd, eda, eac, nbd⟩ :=
      exists_thetaFourGraph_embedding_iff.mp ⟨f⟩
    exact nbd (hall eac hbd eab ebc.symm eda.symm ecd)

/-- The $P_4^{\mathrm{ind}}$-extremal construction $H_{n,4} = (a P_3 \sqcup P_b) + K_2$ for
`2 ≤ n`, where `n - 2 = 3 * a + b` (`a = (n - 2) / 3`, `b = (n - 2) % 3`). Vertices `Fin 2` form
the universal spine `K_2` and the remaining `n - 2` vertices form `a` disjoint copies of `P_3` and
one remainder path `P_b`. -/
@[expose] def pathFourExtremalGraph (n : ℕ) :
    SimpleGraph (Fin 2 ⊕ ((Fin ((n - 2) / 3) × Fin 3) ⊕ Fin ((n - 2) % 3))) :=
  (⊤ : SimpleGraph (Fin 2)).join
    ((SimpleGraph.fromRel (fun x y : Fin ((n - 2) / 3) × Fin 3 ↦
        x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)) ⊕g
      pathGraph ((n - 2) % 3))

/-- Definitional expansion of `pathFourExtremalGraph`. -/
theorem pathFourExtremalGraph_def (n : ℕ) :
    pathFourExtremalGraph n =
      (⊤ : SimpleGraph (Fin 2)).join
        ((SimpleGraph.fromRel (fun x y : Fin ((n - 2) / 3) × Fin 3 ↦
            x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)) ⊕g
          pathGraph ((n - 2) % 3)) := rfl

instance instDecidableRelPathFourExtremalAdj (n : ℕ) :
    DecidableRel (pathFourExtremalGraph n).Adj :=
  let _ : DecidableRel (SimpleGraph.fromRel (fun x y : Fin ((n - 2) / 3) × Fin 3 ↦
      x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)).Adj :=
    inferInstance
  let _ : DecidableRel ((SimpleGraph.fromRel (fun x y : Fin ((n - 2) / 3) × Fin 3 ↦
      x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2)) ⊕g pathGraph ((n - 2) % 3)).Adj := by
    rintro (x | x) (y | y) <;> dsimp [SimpleGraph.sum] <;> infer_instance
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin 2)) _

@[simp]
theorem pathFourExtremalGraph_adj_inl (n : ℕ) (u v : Fin 2) :
    (pathFourExtremalGraph n).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [pathFourExtremalGraph_def]

@[simp]
theorem pathFourExtremalGraph_adj_inl_inr (n : ℕ) (u : Fin 2)
    (v : (Fin ((n - 2) / 3) × Fin 3) ⊕ Fin ((n - 2) % 3)) :
    (pathFourExtremalGraph n).Adj (.inl u) (.inr v) := trivial

@[simp]
theorem pathFourExtremalGraph_adj_inr_inl (n : ℕ)
    (v : (Fin ((n - 2) / 3) × Fin 3) ⊕ Fin ((n - 2) % 3)) (u : Fin 2) :
    (pathFourExtremalGraph n).Adj (.inr v) (.inl u) := trivial

@[simp]
theorem pathFourExtremalGraph_adj_inr_inl_inr_inl (n : ℕ)
    (x y : Fin ((n - 2) / 3) × Fin 3) :
    (pathFourExtremalGraph n).Adj (.inr (.inl x)) (.inr (.inl y)) ↔
      x.1 = y.1 ∧ (pathGraph 3).Adj x.2 y.2 := by
  simp only [pathFourExtremalGraph_def, join_adj_inr, sum_adj_inl, SimpleGraph.fromRel, ne_eq]
  constructor
  · rintro ⟨hne, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun heq ↦ h2.ne (congrArg Prod.snd heq), Or.inl ⟨h1, h2⟩⟩

@[simp]
theorem pathFourExtremalGraph_adj_inr_inr_inr_inr (n : ℕ) (x y : Fin ((n - 2) % 3)) :
    (pathFourExtremalGraph n).Adj (.inr (.inr x)) (.inr (.inr y)) ↔
      (pathGraph ((n - 2) % 3)).Adj x y := by
  simp [pathFourExtremalGraph_def]

@[simp]
theorem pathFourExtremalGraph_not_adj_inr_inl_inr_inr (n : ℕ)
    (x : Fin ((n - 2) / 3) × Fin 3) (y : Fin ((n - 2) % 3)) :
    ¬ (pathFourExtremalGraph n).Adj (.inr (.inl x)) (.inr (.inr y)) := by
  simp [pathFourExtremalGraph_def]

@[simp]
theorem pathFourExtremalGraph_not_adj_inr_inr_inr_inl (n : ℕ)
    (y : Fin ((n - 2) % 3)) (x : Fin ((n - 2) / 3) × Fin 3) :
    ¬ (pathFourExtremalGraph n).Adj (.inr (.inr y)) (.inr (.inl x)) := by
  simp [pathFourExtremalGraph_def]

end PaperGraphs

end Papers.arxiv_2604_25829
