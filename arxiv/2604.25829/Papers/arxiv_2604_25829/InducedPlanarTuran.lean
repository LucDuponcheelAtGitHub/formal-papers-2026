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

public import PaperLib.Combinatorics.PlanarExtremal.PlanarTuran
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

/-!
# Induced Planar Turán Numbers and Section 5 Conjectures

Defines the induced planar Turán number `Papers.arxiv_2604_25829.inducedPlanarExtremalNumber`, the
induced planar extremality predicate `Papers.arxiv_2604_25829.IsInducedPlanarExtremal`, the
triangulated pentagon $C_{5,2}$ (`Papers.arxiv_2604_25829.triangulatedPentagonGraph`), and the
three Section 1/5 conjecture statements
(`Papers.arxiv_2604_25829.InducedPlanarTuranThreeMulSubSixConjecture`,
`Papers.arxiv_2604_25829.TriangulatedPentagonPlanarTuranConjecture`, and
`Papers.arxiv_2604_25829.InducedPathSixPlanarTuranConjecture`) from `arXiv:2604.25829`, together
with their basic order, congruence, monotonicity, and Euler upper-bound interfaces.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section InducedPlanarExtremalNumber

variable {V W W₁ W₂ : Type*}

/-- The *induced planar Turán number* $\mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}})$ is the
maximum number of edges in an induced-`H`-free topologically planar simple graph on `n` vertices
(equal to `0` if no induced-`H`-free topologically planar graph on `n` vertices exists). -/
@[expose] noncomputable def inducedPlanarExtremalNumber (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧
    G.IsInducedSubgraphFree H ∧ G.edgeSet.ncard = m}

/-- Definitional expansion of `inducedPlanarExtremalNumber`. -/
theorem inducedPlanarExtremalNumber_def (n : ℕ) (H : SimpleGraph W) :
    inducedPlanarExtremalNumber n H =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧
        G.IsInducedSubgraphFree H ∧ G.edgeSet.ncard = m} := rfl

/-- A simple graph `G` on `V` is *induced-planar-extremal* for forbidding `H` if `G` is
topologically planar, induced-`H`-free, and has at least as many edges (`edgeSet.ncard`) as every
other induced-`H`-free topologically planar simple graph on `V`. -/
@[expose] def IsInducedPlanarExtremal (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.IsTopologicallyPlanar ∧ G.IsInducedSubgraphFree H ∧
    ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → G'.IsInducedSubgraphFree H →
      G'.edgeSet.ncard ≤ G.edgeSet.ncard

/-- Definitional expansion of `IsInducedPlanarExtremal`. -/
theorem isInducedPlanarExtremal_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsInducedPlanarExtremal G H =
      (G.IsTopologicallyPlanar ∧ G.IsInducedSubgraphFree H ∧
        ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → G'.IsInducedSubgraphFree H →
          G'.edgeSet.ncard ≤ G.edgeSet.ncard) := rfl

@[simp, grind =]
theorem isInducedPlanarExtremal_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedPlanarExtremal G H ↔
      G.IsTopologicallyPlanar ∧ G.IsInducedSubgraphFree H ∧
        ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → G'.IsInducedSubgraphFree H →
          G'.edgeSet.ncard ≤ G.edgeSet.ncard := Iff.rfl

private lemma ncard_edgeSet_eq_of_iso_ind {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma bddAbove_inducedPlanarExtremalSet (n : ℕ) (H : SimpleGraph W) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧
      G.IsInducedSubgraphFree H ∧ G.edgeSet.ncard = m} := by
  classical
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, _, rfl⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact Finset.card_le_univ G.edgeFinset

/-- On any finite vertex type `V`, every induced-`H`-free topologically planar simple graph `G` has
at most `inducedPlanarExtremalNumber (Nat.card V) H` edges. -/
theorem ncard_edgeSet_le_inducedPlanarExtremalNumber [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree H) :
    G.edgeSet.ncard ≤ inducedPlanarExtremalNumber (Nat.card V) H := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  refine le_csSup (bddAbove_inducedPlanarExtremalSet (Nat.card V) H)
    ⟨G.map e.toEmbedding, ?_, ?_, ?_⟩
  · exact iso.isTopologicallyPlanar_iff.mp hpl
  · exact (iso.isInducedSubgraphFree_iff_left H).mp hfree
  · exact (ncard_edgeSet_eq_of_iso_ind iso).symm

/-- Unconditional upper-bound characterization on `ℕ`: `inducedPlanarExtremalNumber n H ≤ m` holds
if and only if every induced-`H`-free topologically planar simple graph on `Fin n` has at most `m`
edges. -/
theorem inducedPlanarExtremalNumber_le_iff {n m : ℕ} {H : SimpleGraph W} :
    inducedPlanarExtremalNumber n H ≤ m ↔
      ∀ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar → G.IsInducedSubgraphFree H →
        G.edgeSet.ncard ≤ m := by
  constructor
  · intro hle G hpl hfree
    have hcard := ncard_edgeSet_le_inducedPlanarExtremalNumber hpl hfree
    rw [Nat.card_fin] at hcard
    exact hcard.trans hle
  · intro hall
    refine csSup_le' ?_
    rintro _ ⟨G, hpl, hfree, rfl⟩
    exact hall G hpl hfree

/-- Lower-bound witness principle across arbitrary universes: if `G : SimpleGraph V` on a finite
vertex type with `Nat.card V = n` is topologically planar, induced-`H`-free, and satisfies
`m ≤ G.edgeSet.ncard`, then `m ≤ inducedPlanarExtremalNumber n H`. -/
theorem le_inducedPlanarExtremalNumber_of_exists [Finite V] {n m : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (hcard : Nat.card V = n) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree H) (hm : m ≤ G.edgeSet.ncard) :
    m ≤ inducedPlanarExtremalNumber n H := by
  subst hcard
  exact hm.trans (ncard_edgeSet_le_inducedPlanarExtremalNumber hpl hfree)

/-- Euler's universal upper bound on induced planar Turán numbers: for `3 ≤ n`,
`inducedPlanarExtremalNumber n H ≤ 3 * n - 6`. -/
theorem inducedPlanarExtremalNumber_le_three_mul_sub_six {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph W) :
    inducedPlanarExtremalNumber n H ≤ 3 * n - 6 := by
  rw [inducedPlanarExtremalNumber_le_iff]
  intro G hpl _
  have hEuler := hpl.ncard_edgeSet_add_six_le (by simpa only [Nat.card_fin] using hn)
  rw [Nat.card_fin] at hEuler
  omega

/-- Graph-isomorphic forbidden graphs have equal induced planar Turán numbers. -/
@[congr]
theorem inducedPlanarExtremalNumber_congr {n₁ n₂ : ℕ} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hn : n₁ = n₂) (e : H₁ ≃g H₂) :
    inducedPlanarExtremalNumber n₁ H₁ = inducedPlanarExtremalNumber n₂ H₂ := by
  subst hn
  have hiff : ∀ G : SimpleGraph (Fin n₁),
      G.IsInducedSubgraphFree H₁ ↔ G.IsInducedSubgraphFree H₂ :=
    fun G ↦ e.isInducedSubgraphFree_iff_right G
  simp only [inducedPlanarExtremalNumber_def, hiff]

/-- Induced-subgraph monotonicity of induced planar Turán numbers: if `H₁ ⊴ H₂`, then
`inducedPlanarExtremalNumber n H₁ ≤ inducedPlanarExtremalNumber n H₂`. -/
theorem inducedPlanarExtremalNumber_mono {n : ℕ} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : H₁ ⊴ H₂) : inducedPlanarExtremalNumber n H₁ ≤ inducedPlanarExtremalNumber n H₂ := by
  rw [inducedPlanarExtremalNumber_le_iff]
  intro G hpl hfree
  have hle := ncard_edgeSet_le_inducedPlanarExtremalNumber hpl (hfree.mono_right h)
  rwa [Nat.card_fin] at hle

end InducedPlanarExtremalNumber

section TriangulatedPentagonAndConjectures

/-- The triangulated pentagon $C_{5,2}$ on `Fin 5`: the $5$-cycle `0 - 1 - 2 - 3 - 4 - 0` with
chords `0 - 2` and `0 - 3` (`7` edges). -/
@[expose] def triangulatedPentagonGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelTriangulatedPentagonGraphAdj :
    DecidableRel triangulatedPentagonGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0 ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))))

@[simp]
theorem triangulatedPentagonGraph_adj (u v : Fin 5) :
    triangulatedPentagonGraph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := Iff.rfl

/-- `triangulatedPentagonGraph` has `7` edges. -/
theorem triangulatedPentagonGraph_card_edgeFinset :
    triangulatedPentagonGraph.edgeFinset.card = 7 := by
  decide

/-- Conjecture from Section 1 (`main.tex:257`) of `arXiv:2604.25829`: characterization of finite
graphs `F` with $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ for all `6 ≤ n` as
those satisfying one of the four conditions of Proposition 1.2 (refuted in
`ConjecturesDisproofs.lean`). -/
@[expose] def InducedPlanarTuranThreeMulSubSixConjecture : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)),
    (∀ n : ℕ, 6 ≤ n → inducedPlanarExtremalNumber n F = 3 * n - 6) ↔
      ((⊤ : SimpleGraph (Fin 4)) ⊑ F ∨ ¬ F.IsChordal ∨ ¬ F.IsClawFree ∨
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ⊴ F)

/-- Definitional expansion of `InducedPlanarTuranThreeMulSubSixConjecture`. -/
theorem inducedPlanarTuranThreeMulSubSixConjecture_iff :
    InducedPlanarTuranThreeMulSubSixConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)),
        (∀ n : ℕ, 6 ≤ n → inducedPlanarExtremalNumber n F = 3 * n - 6) ↔
          ((⊤ : SimpleGraph (Fin 4)) ⊑ F ∨ ¬ F.IsChordal ∨ ¬ F.IsClawFree ∨
            ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ⊴ F) := Iff.rfl

/-- Conjecture from Section 5 (`main.tex:1245`) of `arXiv:2604.25829`:
$\mathrm{ex}_{\mathcal{P}}(n, C_{5,2}^{\mathrm{ind}}) \le \frac{48}{17}(n - 2)$ for all `5 ≤ n`
(refuted at `n = 5, 6, 8` in `ConjecturesDisproofs.lean`). -/
@[expose] def TriangulatedPentagonPlanarTuranConjecture : Prop :=
  ∀ n : ℕ, 5 ≤ n → 17 * inducedPlanarExtremalNumber n triangulatedPentagonGraph ≤ 48 * (n - 2)

/-- Definitional expansion of `TriangulatedPentagonPlanarTuranConjecture`. -/
theorem triangulatedPentagonPlanarTuranConjecture_iff :
    TriangulatedPentagonPlanarTuranConjecture ↔
      ∀ n : ℕ, 5 ≤ n →
        17 * inducedPlanarExtremalNumber n triangulatedPentagonGraph ≤ 48 * (n - 2) := Iff.rfl

/-- Open **Conjecture 5.1** (`main.tex:1248-1255`) of `arXiv:2604.25829`:
for every `3 ≤ n`, $\mathrm{ex}_{\mathcal{P}}(n, P_6^{\mathrm{ind}}) = 3n - 6$ for `n ≤ 19` and
$\lfloor \frac{50}{17}(n - 2) \rfloor + 1$ for `n ≥ 20`. -/
@[expose] def InducedPathSixPlanarTuranConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    inducedPlanarExtremalNumber n (pathGraph 6) =
      if n ≤ 19 then 3 * n - 6 else 50 * (n - 2) / 17 + 1

/-- Definitional expansion of `InducedPathSixPlanarTuranConjecture`. -/
theorem inducedPathSixPlanarTuranConjecture_iff :
    InducedPathSixPlanarTuranConjecture ↔
      ∀ n : ℕ, 3 ≤ n →
        inducedPlanarExtremalNumber n (pathGraph 6) =
          if n ≤ 19 then 3 * n - 6 else 50 * (n - 2) / 17 + 1 := Iff.rfl

end TriangulatedPentagonAndConjectures

end Papers.arxiv_2604_25829
