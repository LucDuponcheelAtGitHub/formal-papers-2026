module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushko Chattopadhyay, Ambuj, Rakesh Das,
   Smritikana Patra, Chitrak Roychowdhury, Manik Banik, Amit Mukherjee, "Conclusive
   Identification Via Noisy Classical Channel: Superactivation and Quantum Advantage",
   arXiv:2604.00089 (v1), https://arxiv.org/abs/2604.00089v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoNormalProduct
public import Papers.arxiv_2604_00089.Defs

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Contextuality-Driven Quantum Advantage in Conclusive Identification

Formalization of Sections 4.1–4.2 of `arXiv:2604.00089v1` under standard Lean axioms:

1. **KS configurations and orthogonality graphs**:
   `orthoGraphOfVecs`, `IsKSColoring`, `IsKochenSpeckerFamily`, `IsKSGraph`,
   `not_colorable_of_isKochenSpeckerFamily`.
2. **Cabello 18-vector KS graph** (Theorem 5, Figs. 6–7, `arXiv.tex:791–898`): `ks18Graph`,
   `ks18Contexts`, parity KS proof, degree `7`, `63` edges, diameter `2`, $\xi = 4$, $\chi = 5$,
   $\alpha = 4$, $9 / 2 \le \chi_f$, `theo5_ks18_channel`, `theo5_exists_quantum_advantage`.
3. **Hypergraph clique subgraph** (Observation 4, `arXiv.tex:855–857`): `tildeKS18Graph`
   (`54` edges, strict subgraph), $\chi = 5$, $\xi = 4$, `obs4_tildeKS18_quantum_advantage`, and
   verified discrepancy counterexample `obs4_zeroErrorCap_counterexample` ($\mathrm{ediam} = 3$,
   $\alpha(\mathtt{G}_N) = 2$, $c_\circ(N) = 1 \neq 0$).
4. **Yu–Oh 13-ray SI-C graph** (Theorem 6, Fig. 8, `arXiv.tex:909–976`): `yo13Graph`,
   `yo13Contexts`, non-KS witness, unweighted/weighted operator identities ($13 / 3$ and
   $35 / 3 > 11$), diameter `2`, $\xi = 3$, $\chi = 4$, $\alpha = 5$, $35 / 11 \le \chi_f$,
   `theo6_yo13_channel`.
5. **Yu–Oh + hub 14-ray SD contextuality graph** (Theorem 7, Table 2, `arXiv.tex:931–987`):
   `yo14Graph`, universal hub, diameter `2`, $\xi = 4$, $\chi = 5$, $46 / 11 \le \chi_f$, SD
   violation vs. non-SI witness, `theo7_yo14_channel`, `theo7_exists_sd_quantum_advantage`,
   `table_quantum_advantage_summary`.

## Formalization notes

- Observation 4 (`arXiv.tex:855–857`) claims Theorem 5 (including $c_\circ(N) = 0$) still holds
  for $\tilde{\mathtt{KS}}^4_{18}$ (`54` edges). While $\mathrm{ci}_\circ = 0$, $\chi = 5$,
  $\xi = 4$, and strict quantum advantage hold, $\mathrm{ediam}(\tilde{\mathtt{KS}}^4_{18}) = 3$
  (vertices $v_1$ and $v_{10}$ have disjoint closed neighborhoods), so $\alpha(\mathtt{G}_N) = 2$
  and $c_\circ(N) = 1 \neq 0$ (`obs4_zeroErrorCap_counterexample`).
-/

public section

namespace Papers.arxiv_2604_00089

open InformationTheory
open scoped BigOperators ComplexOrder

/-! ### 1. Kochen–Specker Configurations and Orthogonality Graphs -/

section KochenSpecker

/-- Orthogonality graph of `v : V → Fin d → ℂ`: distinct vertices `i, j` are adjacent iff
$\sum_k \overline{v_{i,k}} v_{j,k} = 0$. -/
@[nolint defsWithUnderscore]
def orthoGraphOfVecs {V : Type*} {d : ℕ} (v : V → Fin d → ℂ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∑ k : Fin d, star (v i k) * v j k = 0
  symm := ⟨fun i j ⟨hne, horth⟩ ↦ ⟨hne.symm, by
    have hstar : star (∑ k : Fin d, star (v i k) * v j k) = 0 := by rw [horth, star_zero]
    simpa [star_sum, star_mul, mul_comm] using hstar⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `orthoGraphOfVecs`. -/
theorem orthoGraphOfVecs_def {V : Type*} {d : ℕ} (v : V → Fin d → ℂ) (i j : V) :
    (orthoGraphOfVecs v).Adj i j = (i ≠ j ∧ ∑ k : Fin d, star (v i k) * v j k = 0) := (rfl)

/-- Adjacency characterization for `orthoGraphOfVecs`. -/
@[simp, grind =] theorem orthoGraphOfVecs_adj {V : Type*} {d : ℕ} {v : V → Fin d → ℂ} {i j : V} :
    (orthoGraphOfVecs v).Adj i j ↔ i ≠ j ∧ ∑ k : Fin d, star (v i k) * v j k = 0 := Iff.rfl

/-- Any family of nonzero vectors in $\mathbb{C}^d$ yields a `d`-dimensional orthogonal
representation of its orthogonality graph. -/
theorem hasOrthogonalRep_orthoGraphOfVecs {V : Type*} {d : ℕ} {v : V → Fin d → ℂ}
    (hv : ∀ i, v i ≠ 0) : (orthoGraphOfVecs v).HasOrthogonalRep d :=
  (SimpleGraph.hasOrthogonalRep_def _ _).mpr ⟨v, hv, fun _ _ h ↦ h.2⟩

private def vec4 (a b c d : ℤ) (k : Fin 4) : ℤ :=
  match k.val with | 0 => a | 1 => b | 2 => c | _ => d

private def vec3 (a b c : ℤ) (k : Fin 3) : ℤ :=
  match k.val with | 0 => a | 1 => b | _ => c

private lemma intVec_ortho_iff {V : Type*} {d : ℕ} (w : V → Fin d → ℤ) {i j : V} :
    (orthoGraphOfVecs fun x k ↦ (w x k : ℂ)).Adj i j ↔
      i ≠ j ∧ ∑ k : Fin d, w i k * w j k = 0 := by
  rw [orthoGraphOfVecs_adj]
  refine and_congr_right fun _ ↦ ?_
  have hcast : ∑ k : Fin d, star (w i k : ℂ) * (w j k : ℂ) =
      ((∑ k : Fin d, w i k * w j k : ℤ) : ℂ) := by
    rw [Int.cast_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Int.cast_mul]
  rw [hcast, Int.cast_eq_zero]

private lemma intVec_ne_zero {d : ℕ} {u : Fin d → ℤ} (hu : ∃ k : Fin d, u k ≠ 0) :
    (fun k ↦ (u k : ℂ)) ≠ 0 := by
  obtain ⟨k, hk⟩ := hu
  exact fun h0 ↦ hk (by simpa using congrFun h0 k)

/-- A $\{0, 1\}$-coloring `c : V → Bool` satisfies KS exclusivity and completeness on `contexts`
iff every context contains a unique vertex colored `true`. -/
@[nolint defsWithUnderscore]
def IsKSColoring {V ι : Type*} (contexts : ι → Finset V) (c : V → Bool) : Prop :=
  ∀ j : ι, ((contexts j).filter fun v ↦ c v = true).card = 1

/-- Definitional unfolding of `IsKSColoring`. -/
theorem isKSColoring_def {V ι : Type*} (contexts : ι → Finset V) (c : V → Bool) :
    IsKSColoring contexts c =
      ∀ j : ι, ((contexts j).filter fun v ↦ c v = true).card = 1 := (rfl)

/-- Equivalence characterization of `IsKSColoring`. -/
@[simp, grind =] theorem isKSColoring_iff {V ι : Type*} {contexts : ι → Finset V} {c : V → Bool} :
    IsKSColoring contexts c ↔
      ∀ j : ι, ((contexts j).filter fun v ↦ c v = true).card = 1 := Iff.rfl

/-- Indicator-sum characterization of `IsKSColoring`. -/
theorem isKSColoring_iff_sum_eq_one {V ι : Type*} {contexts : ι → Finset V} {c : V → Bool} :
    IsKSColoring contexts c ↔
      ∀ j : ι, ∑ v ∈ contexts j, (if c v = true then (1 : ℕ) else 0) = 1 := by
  simp only [isKSColoring_iff, Finset.card_filter]

/-- A Kochen–Specker configuration in dimension `d`: nonzero vectors in $\mathbb{C}^d$ and
covering `d`-element pairwise-orthogonal contexts admitting no KS coloring. -/
@[nolint defsWithUnderscore]
def IsKochenSpeckerFamily {V ι : Type*} {d : ℕ} (v : V → Fin d → ℂ)
    (contexts : ι → Finset V) : Prop :=
  (∀ i : V, v i ≠ 0) ∧
  (∀ j : ι, (contexts j).card = d ∧
    ∀ x ∈ contexts j, ∀ y ∈ contexts j, x ≠ y → ∑ k : Fin d, star (v x k) * v y k = 0) ∧
  (∀ i : V, ∃ j : ι, i ∈ contexts j) ∧
  ¬ ∃ c : V → Bool, IsKSColoring contexts c

/-- Definitional unfolding of `IsKochenSpeckerFamily`. -/
theorem isKochenSpeckerFamily_def {V ι : Type*} {d : ℕ} (v : V → Fin d → ℂ)
    (contexts : ι → Finset V) :
    IsKochenSpeckerFamily v contexts =
      ((∀ i : V, v i ≠ 0) ∧
      (∀ j : ι, (contexts j).card = d ∧
        ∀ x ∈ contexts j, ∀ y ∈ contexts j, x ≠ y → ∑ k : Fin d, star (v x k) * v y k = 0) ∧
      (∀ i : V, ∃ j : ι, i ∈ contexts j) ∧
      ¬ ∃ c : V → Bool, IsKSColoring contexts c) := (rfl)

/-- Equivalence characterization of `IsKochenSpeckerFamily`. -/
@[simp, grind =] theorem isKochenSpeckerFamily_iff {V ι : Type*} {d : ℕ}
    {v : V → Fin d → ℂ} {contexts : ι → Finset V} :
    IsKochenSpeckerFamily v contexts ↔
      (∀ i : V, v i ≠ 0) ∧
      (∀ j : ι, (contexts j).card = d ∧
        ∀ x ∈ contexts j, ∀ y ∈ contexts j, x ≠ y → ∑ k : Fin d, star (v x k) * v y k = 0) ∧
      (∀ i : V, ∃ j : ι, i ∈ contexts j) ∧
      ¬ ∃ c : V → Bool, IsKSColoring contexts c := Iff.rfl

/-- A simple graph `G` is a Kochen–Specker graph in dimension `d` if it is the orthogonality graph
of a finite-context Kochen–Specker family in $\mathbb{C}^d$. -/
@[nolint defsWithUnderscore]
def IsKSGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (v : V → Fin d → ℂ) (m : ℕ) (contexts : Fin m → Finset V),
    IsKochenSpeckerFamily v contexts ∧ G = orthoGraphOfVecs v

/-- Equivalence characterization of `IsKSGraph`. -/
@[simp, grind =] theorem isKSGraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    IsKSGraph G d ↔
      ∃ (v : V → Fin d → ℂ) (m : ℕ) (contexts : Fin m → Finset V),
        IsKochenSpeckerFamily v contexts ∧ G = orthoGraphOfVecs v := Iff.rfl

/-- If `(v, contexts)` is a Kochen–Specker family in dimension `d > 0` and every context is a
clique of `G`, then `G` is not `d`-colorable. -/
theorem not_colorable_of_isKochenSpeckerFamily {V ι : Type*} {d : ℕ} {v : V → Fin d → ℂ}
    {contexts : ι → Finset V} (hks : IsKochenSpeckerFamily v contexts) {G : SimpleGraph V}
    (hclique : ∀ j : ι, G.IsClique (contexts j : Set V)) (hd : 0 < d) : ¬ G.Colorable d := by
  classical
  rintro ⟨C⟩
  let c0 : Fin d := ⟨0, hd⟩
  refine hks.2.2.2 ⟨fun i ↦ decide (C i = c0), fun j ↦ ?_⟩
  have hinj : Set.InjOn C (contexts j : Set V) := fun x hx y hy hCxy ↦
    by_contra fun hne ↦ C.valid (hclique j hx hy hne) hCxy
  have hcard : ((contexts j).image C).card = Fintype.card (Fin d) := by
    rw [Finset.card_image_of_injOn hinj, (hks.2.1 j).1, Fintype.card_fin]
  obtain ⟨u, hu_mem, hu_col⟩ := Finset.mem_image.mp
    ((Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ c0)
  have hfilt : (contexts j).filter (fun i ↦ decide (C i = c0) = true) = {u} := by
    ext w; simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hCw⟩ ↦ hinj hw hu_mem (hCw.trans hu_col.symm), fun hw ↦ hw ▸ ⟨hu_mem, hu_col⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma edist_le_two_of_two_step {α : Type*} {G : SimpleGraph α} {u v : α}
    (h : u = v ∨ G.Adj u v ∨ ∃ w : α, G.Adj u w ∧ G.Adj w v) : G.edist u v ≤ 2 := by
  rcases h with rfl | hadj | ⟨w, h1, h2⟩
  · simp
  · exact (G.edist_le (.cons hadj .nil)).trans (by norm_num)
  · exact (G.edist_le (.cons h1 (.cons h2 .nil))).trans (by norm_num)

private lemma two_le_edist_of_ne_not_adj {α : Type*} {G : SimpleGraph α} {u v : α}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.edist u v := by
  by_contra hlt; push Not at hlt
  have hle1 : G.edist u v ≤ 1 := by
    rw [← one_add_one_eq_two] at hlt; exact (ENat.lt_add_one_iff ENat.one_ne_top).mp hlt
  rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
  · exact hnadj hadj
  · exact hne heq

private lemma diam_eq_two_of_ediam_eq_two {V : Type*} {G : SimpleGraph V}
    (hed : G.ediam = 2) : G.diam = 2 := by
  have hne : G.ediam ≠ ⊤ := by rw [hed]; simp
  exact_mod_cast (G.natCast_diam_eq_ediam_iff.mpr hne).trans hed

private lemma chromaticNumber_eq_of_colorable_not_colorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable (k + 1)) (hnc : ¬ G.Colorable k) :
    G.chromaticNumber = (k + 1 : ℕ) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm hc.chromaticNumber_le ?_
  by_contra hlt; push Not at hlt
  have hle : G.chromaticNumber ≤ (k : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one] at hlt
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp hlt
  have hto : G.chromaticNumber.toNat ≤ k := by
    rw [← ENat.natCast_le_natCast,
      ENat.natCast_toNat (lt_of_le_of_lt hle (ENat.natCast_lt_top k)).ne]
    exact hle
  exact hnc (G.colorable_chromaticNumber_of_fintype.mono hto)

private lemma indep_inter_clique_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S C : Finset V} (hS : G.IsIndepSet (S : Set V)) (hC : G.IsClique (C : Set V)) :
    (S ∩ C).card ≤ 1 :=
  Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦ by
    rw [Finset.mem_inter] at ha hb; exact hS ha.1 hb.1 hne (hC ha.2 hb.2 hne)

private lemma not_isIsolated_of_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hdeg : 0 < G.degree v) : ¬ G.IsIsolated v := fun hiso ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg; exact hiso w ((G.mem_neighborFinset v w).mp hw)

private lemma snfc_channel_ci_summary {n χ ξ : ℕ} {G : SimpleGraph (Fin n)}
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N) (hS : supportGraph N = G)
    (hiso : ∀ v, ¬ G.IsIsolated v) (hχ : G.chromaticNumber = χ) (hξ : G.orthogonalRank = ξ) :
    ciUnassisted N = 0 ∧ (supportGraph N).chromaticNumber.toNat = χ ∧
    ciClassicalAssisted ⟨N, hN⟩ χ = n ∧ (∀ k < χ, ciClassicalAssisted ⟨N, hN⟩ k < n) ∧
    (supportGraph N).orthogonalRank = ξ ∧ ciQuantumAssisted ⟨N, hN⟩ ξ = n := by
  have hci0 := (ciUnassisted_eq_zero_iff_no_isolated hN).mpr fun v ↦ hS ▸ hiso v
  have hchi : (supportGraph N).chromaticNumber.toNat = χ := by rw [hS, hχ]; simp
  have hxi : (supportGraph N).orthogonalRank = ξ := by rw [hS, hξ]
  have hcl := theo1_ciClassicalAssisted_chromaticNumber hN
  rw [hchi, Fintype.card_fin] at hcl
  have hqu := theo4_ciQuantumAssisted_orthogonalRank hN
  rw [hxi, Fintype.card_fin] at hqu
  exact ⟨hci0, hchi, hcl.1, hcl.2, hxi, hqu⟩

end KochenSpecker

/-! ### 2. Cabello's 18-Vector KS Graph and Theorem 5 -/

section CabelloKS18

/-- Integer coordinates of Cabello's 18-vector 4D Kochen–Specker set (0-indexed). -/
@[nolint defsWithUnderscore]
def ks18IntVec (i : Fin 18) : Fin 4 → ℤ := match i.val with
  | 0 => vec4 1 0 0 0 | 1 => vec4 0 1 0 0 | 2 => vec4 0 0 1 1
  | 3 => vec4 0 0 1 (-1) | 4 => vec4 1 (-1) 0 0 | 5 => vec4 1 1 (-1) (-1)
  | 6 => vec4 1 1 1 1 | 7 => vec4 1 (-1) 1 (-1) | 8 => vec4 1 0 (-1) 0
  | 9 => vec4 0 1 0 (-1) | 10 => vec4 1 0 1 0 | 11 => vec4 1 1 (-1) 1
  | 12 => vec4 (-1) 1 1 1 | 13 => vec4 1 1 1 (-1) | 14 => vec4 1 0 0 1
  | 15 => vec4 0 1 (-1) 0 | 16 => vec4 0 1 1 0 | _ => vec4 0 0 0 1

/-- Complex vector family for Cabello's 18-vector KS configuration in $\mathbb{C}^4$. -/
@[nolint defsWithUnderscore]
def ks18Vec (i : Fin 18) (k : Fin 4) : ℂ := (ks18IntVec i k : ℂ)

/-- Pointwise evaluation of `ks18Vec`. -/
@[simp, grind =] theorem ks18Vec_apply (i : Fin 18) (k : Fin 4) :
    ks18Vec i k = (ks18IntVec i k : ℂ) := (rfl)

/-- The 18-vertex orthogonality graph $\mathtt{KS}^4_{18}$ of Cabello's KS configuration. -/
@[nolint defsWithUnderscore]
def ks18Graph : SimpleGraph (Fin 18) := orthoGraphOfVecs ks18Vec

/-- Definitional unfolding of `ks18Graph`. -/
theorem ks18Graph_def : ks18Graph = orthoGraphOfVecs ks18Vec := (rfl)

/-- Integer dot-product adjacency characterization of `ks18Graph`. -/
theorem ks18Graph_adj_iff_intDot {i j : Fin 18} :
    ks18Graph.Adj i j ↔ i ≠ j ∧ ∑ k : Fin 4, ks18IntVec i k * ks18IntVec j k = 0 :=
  intVec_ortho_iff ks18IntVec

/-- Decidable adjacency for `ks18Graph` via expanded integer dot products. -/
@[nolint defsWithUnderscore]
instance instDecidableRelKs18GraphAdj : DecidableRel ks18Graph.Adj := fun i j ↦
  decidable_of_iff
    (i ≠ j ∧ ks18IntVec i 0 * ks18IntVec j 0 + ks18IntVec i 1 * ks18IntVec j 1 +
      ks18IntVec i 2 * ks18IntVec j 2 + ks18IntVec i 3 * ks18IntVec j 3 = 0)
    (by rw [ks18Graph_adj_iff_intDot, Fin.sum_univ_four])

/-- The 9 four-vector contexts $\mathcal{C}_1, \ldots, \mathcal{C}_9$ of Cabello's KS hypergraph
(0-indexed). -/
@[nolint defsWithUnderscore]
def ks18Contexts (j : Fin 9) : Finset (Fin 18) := match j.val with
  | 0 => {0, 1, 2, 3} | 1 => {3, 4, 5, 6} | 2 => {6, 7, 8, 9}
  | 3 => {9, 10, 11, 12} | 4 => {12, 13, 14, 15} | 5 => {15, 16, 17, 0}
  | 6 => {1, 8, 10, 17} | 7 => {2, 4, 11, 13} | _ => {5, 7, 14, 16}

/-- Every vector in `ks18Vec` is nonzero. -/
theorem ks18Vec_ne_zero (i : Fin 18) : ks18Vec i ≠ 0 := intVec_ne_zero (by revert i; decide)

/-- Each of the 9 contexts of Cabello's KS family has cardinality `4`. -/
theorem ks18Contexts_card (j : Fin 9) : (ks18Contexts j).card = 4 := by revert j; decide

/-- Each of the 9 contexts of Cabello's KS family is a clique in `ks18Graph`. -/
theorem ks18Contexts_isClique (j : Fin 9) :
    ks18Graph.IsClique (ks18Contexts j : Set (Fin 18)) := fun x hx y hy hne ↦
  (show ∀ c : Fin 9, ∀ a ∈ ks18Contexts c, ∀ b ∈ ks18Contexts c,
    a ≠ b → ks18Graph.Adj a b by decide) j x hx y hy hne

/-- Every vertex of `ks18Graph` lies in exactly `2` of the `9` contexts. -/
theorem ks18Contexts_count (i : Fin 18) :
    (Finset.univ.filter fun j : Fin 9 ↦ i ∈ ks18Contexts j).card = 2 := by revert i; decide

/-- Cabello's 18 vectors and 9 contexts form a Kochen–Specker family in $\mathbb{C}^4$
(parity double-counting proof: `2 * k = 9` is impossible). -/
theorem isKochenSpeckerFamily_ks18 : IsKochenSpeckerFamily ks18Vec ks18Contexts := by
  rw [isKochenSpeckerFamily_iff]
  refine ⟨ks18Vec_ne_zero, fun j ↦ ⟨ks18Contexts_card j, fun x hx y hy hne ↦
    ((ks18Graph_def ▸ ks18Contexts_isClique j hx hy hne) : (orthoGraphOfVecs ks18Vec).Adj x y).2⟩,
    fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [ks18Contexts_count i]; omega)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨c, hc⟩
    have hsum1 : ∑ j : Fin 9, ∑ i ∈ ks18Contexts j, (if c i = true then (1 : ℕ) else 0) = 9 := by
      simp [isKSColoring_iff_sum_eq_one.mp hc]
    have hsum2 :
        ∑ j : Fin 9, ∑ i ∈ ks18Contexts j, (if c i = true then (1 : ℕ) else 0) =
          2 * (Finset.univ.filter fun i : Fin 18 ↦ c i = true).card := by
      calc ∑ j : Fin 9, ∑ i ∈ ks18Contexts j, (if c i = true then (1 : ℕ) else 0)
          = ∑ j : Fin 9, ∑ i : Fin 18,
              (if i ∈ ks18Contexts j then (if c i = true then (1 : ℕ) else 0) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by symm; rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin 18, ∑ j : Fin 9,
              (if i ∈ ks18Contexts j then (if c i = true then (1 : ℕ) else 0) else 0) :=
            Finset.sum_comm
        _ = ∑ i : Fin 18, (if c i = true then 2 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases hci : c i = true
              · simp only [hci, ↓reduceIte, ← Finset.card_filter, ks18Contexts_count i]
              · simp [hci]
        _ = 2 * (Finset.univ.filter fun i : Fin 18 ↦ c i = true).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- `ks18Graph` is a Kochen–Specker graph in dimension `4`. -/
theorem isKSGraph_ks18Graph : IsKSGraph ks18Graph 4 :=
  ⟨ks18Vec, 9, ks18Contexts, isKochenSpeckerFamily_ks18, rfl⟩

/-- Every vertex of `ks18Graph` has degree `7`. -/
theorem ks18Graph_degree (v : Fin 18) : ks18Graph.degree v = 7 := by
  have hcard : (Finset.univ.filter fun w : Fin 18 ↦ ks18Graph.Adj v w).card = 7 := by
    fin_cases v <;> decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert hcard using 2; ext w; simp [SimpleGraph.mem_neighborFinset]

/-- `ks18Graph` has `63` edges. -/
theorem ks18Graph_edgeFinset_card : ks18Graph.edgeFinset.card = 63 := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges ks18Graph
  simp only [ks18Graph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- `ks18Graph` has no isolated vertices. -/
theorem ks18Graph_not_isIsolated (v : Fin 18) : ¬ ks18Graph.IsIsolated v :=
  not_isIsolated_of_degree_pos (by rw [ks18Graph_degree v]; omega)

/-- The complex orthogonal rank of `ks18Graph` is `4`. -/
theorem ks18Graph_orthogonalRank : ks18Graph.orthogonalRank = 4 :=
  le_antisymm
    (SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
      (ks18Graph_def ▸ hasOrthogonalRep_orthoGraphOfVecs ks18Vec_ne_zero))
    (PaperLib.SimpleGraph.le_orthogonalRank_of_isNClique
      ⟨ks18Contexts_isClique 0, ks18Contexts_card 0⟩)

private def ks18ColorFun (i : Fin 18) : Fin 5 := match i.val with
  | 0 | 4 | 7 | 10 => 0 | 1 | 5 | 9 | 13 => 1 | 2 | 6 | 12 | 16 => 2
  | 3 | 8 | 11 | 15 => 3 | _ => 4

/-- Explicit proper 5-coloring of `ks18Graph`. -/
@[nolint defsWithUnderscore]
def ks18Coloring : ks18Graph.Coloring (Fin 5) :=
  SimpleGraph.Coloring.mk ks18ColorFun fun {u v} hadj ↦
    (show ∀ b : Fin 18, ks18Graph.Adj u b → ks18ColorFun u ≠ ks18ColorFun b by
      fin_cases u <;> decide) v hadj

/-- The chromatic number of `ks18Graph` is `5`. -/
theorem ks18Graph_chromaticNumber : ks18Graph.chromaticNumber = 5 :=
  chromaticNumber_eq_of_colorable_not_colorable ⟨ks18Coloring⟩
    (not_colorable_of_isKochenSpeckerFamily isKochenSpeckerFamily_ks18 ks18Contexts_isClique
      (by decide))

/-- Every independent set of `ks18Graph` has cardinality at most `4`. -/
theorem ks18Graph_indepNum_le_four : ks18Graph.indepNum ≤ 4 := by
  obtain ⟨I, hIind, hIcard⟩ := ks18Graph.exists_isNIndepSet_indepNum
  have hle : ∑ j : Fin 9, (I ∩ ks18Contexts j).card ≤ 9 :=
    (Finset.sum_le_sum fun j _ ↦ indep_inter_clique_le_one hIind (ks18Contexts_isClique j)).trans
      (by simp)
  have heq : ∑ j : Fin 9, (I ∩ ks18Contexts j).card = 2 * I.card := by
    calc ∑ j : Fin 9, (I ∩ ks18Contexts j).card
        = ∑ j : Fin 9, ∑ i ∈ I, (if i ∈ ks18Contexts j then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      _ = ∑ i ∈ I, ∑ j : Fin 9, (if i ∈ ks18Contexts j then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ i ∈ I, 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.card_filter, ks18Contexts_count i]
      _ = 2 * I.card := by simp [mul_comm]
  omega

/-- The exact independence number of `ks18Graph` is `4` (witnessed by `{0, 4, 7, 10}`). -/
theorem ks18Graph_indepNum : ks18Graph.indepNum = 4 := by
  refine le_antisymm ks18Graph_indepNum_le_four ?_
  let S : Finset (Fin 18) := {0, 4, 7, 10}
  have hSind : ks18Graph.IsIndepSet (S : Set (Fin 18)) := fun a ha b hb hne ↦
    (show ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ ks18Graph.Adj x y by decide) a ha b hb hne
  simpa [S] using hSind.card_le_indepNum

/-- Fractional chromatic number lower bound $9 / 2 \le \chi_f(\mathtt{KS}^4_{18})$. -/
theorem ks18Graph_fractionalChromaticNumber_ge :
    (9 / 2 : ℝ) ≤ ks18Graph.fractionalChromaticNumber := by
  let μ : Fin 18 → ℝ := fun _ ↦ 1 / 4
  have hμ : ks18Graph.IsFractionalClique μ := by
    rw [SimpleGraph.isFractionalClique_def]
    refine ⟨fun _ ↦ by positivity, fun S hS ↦ ?_⟩
    have hcard : S.card ≤ 4 :=
      ks18Graph_indepNum ▸ (SimpleGraph.mem_indepSets_iff.mp hS).card_le_indepNum
    have hcardR : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    simp only [μ, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hle := SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ
  rw [ks18Graph.fractionalCliqueNumber_eq_fractionalChromaticNumber] at hle
  have hsum : (9 / 2 : ℝ) = ∑ v : Fin 18, μ v := by norm_num [μ]
  exact hsum.le.trans hle

/-- Strict fractional-to-orthogonal-rank separation for `ks18Graph`:
$9 / 8 \le \chi_f(\mathtt{KS}^4_{18}) / \xi(\mathtt{KS}^4_{18})$ and $1 < \chi_f / \xi$. -/
theorem ks18Graph_fractionalChromaticNumber_div_orthogonalRank_gt_one :
    (9 / 8 : ℝ) ≤ ks18Graph.fractionalChromaticNumber / (ks18Graph.orthogonalRank : ℝ) ∧
      1 < ks18Graph.fractionalChromaticNumber / (ks18Graph.orthogonalRank : ℝ) := by
  have := ks18Graph_fractionalChromaticNumber_ge; rw [ks18Graph_orthogonalRank]
  constructor <;> norm_num <;> linarith

end CabelloKS18

/-! ### 3. Observation 4: `tildeKS18Graph`, Diameter of `ks18Graph`, Theorem 5, and Discrepancy -/

section Observation4AndTheo5

/-- The 54-edge context-clique graph $\tilde{\mathtt{KS}}^4_{18}$ obtained by replacing each of
the 9 contexts of Cabello's KS hypergraph with a $K_4$. -/
@[nolint defsWithUnderscore]
def tildeKS18Graph : SimpleGraph (Fin 18) where
  Adj i j := i ≠ j ∧ ∃ c : Fin 9, i ∈ ks18Contexts c ∧ j ∈ ks18Contexts c
  symm := ⟨fun _ _ ⟨hne, c, hi, hj⟩ ↦ ⟨hne.symm, c, hj, hi⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `tildeKS18Graph`. -/
theorem tildeKS18Graph_def (i j : Fin 18) :
    tildeKS18Graph.Adj i j = (i ≠ j ∧ ∃ c : Fin 9, i ∈ ks18Contexts c ∧ j ∈ ks18Contexts c) :=
  (rfl)

/-- Adjacency characterization for `tildeKS18Graph`. -/
@[simp, grind =] theorem tildeKS18Graph_adj {i j : Fin 18} :
    tildeKS18Graph.Adj i j ↔ i ≠ j ∧ ∃ c : Fin 9, i ∈ ks18Contexts c ∧ j ∈ ks18Contexts c :=
  Iff.rfl

private def tildeNbrs (u : Fin 18) : List (Fin 18) := match u.val with
  | 0 => [1, 2, 3, 15, 16, 17] | 1 => [0, 2, 3, 8, 10, 17] | 2 => [0, 1, 3, 4, 11, 13]
  | 3 => [0, 1, 2, 4, 5, 6] | 4 => [2, 3, 5, 6, 11, 13] | 5 => [3, 4, 6, 7, 14, 16]
  | 6 => [3, 4, 5, 7, 8, 9] | 7 => [5, 6, 8, 9, 14, 16] | 8 => [1, 6, 7, 9, 10, 17]
  | 9 => [6, 7, 8, 10, 11, 12] | 10 => [1, 8, 9, 11, 12, 17] | 11 => [2, 4, 9, 10, 12, 13]
  | 12 => [9, 10, 11, 13, 14, 15] | 13 => [2, 4, 11, 12, 14, 15] | 14 => [5, 7, 12, 13, 15, 16]
  | 15 => [0, 12, 13, 14, 16, 17] | 16 => [0, 5, 7, 14, 15, 17] | _ => [0, 1, 8, 10, 15, 16]

private lemma tildeKS18Graph_adj_iff_mem_nbrs {i j : Fin 18} :
    tildeKS18Graph.Adj i j ↔ j ∈ tildeNbrs i := by
  constructor
  · rintro ⟨hne, c, hi, hj⟩
    exact (show ∀ x : Fin 9, ∀ a ∈ ks18Contexts x, ∀ b ∈ ks18Contexts x,
      a ≠ b → b ∈ tildeNbrs a by decide) c i hi j hj hne
  · intro hmem
    exact (show ∀ a : Fin 18, ∀ b ∈ tildeNbrs a,
      a ≠ b ∧ ∃ c : Fin 9, a ∈ ks18Contexts c ∧ b ∈ ks18Contexts c by decide) i j hmem

/-- Decidable adjacency for `tildeKS18Graph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTildeKS18GraphAdj : DecidableRel tildeKS18Graph.Adj := fun i j ↦
  decidable_of_iff (i ≠ j ∧ ∃ c : Fin 9, i ∈ ks18Contexts c ∧ j ∈ ks18Contexts c)
    tildeKS18Graph_adj.symm

/-- `tildeKS18Graph` is a subgraph of `ks18Graph`. -/
theorem tildeKS18Graph_le_ks18Graph : tildeKS18Graph ≤ ks18Graph :=
  fun _ _ ⟨hne, c, hi, hj⟩ ↦ ks18Contexts_isClique c hi hj hne

private def tildeKS18Partner (u : Fin 18) : Fin 18 := match u.val with
  | 0 => 9 | 1 => 14 | 2 => 7 | 3 => 12 | 4 => 17 | 5 => 10 | 6 => 15 | 7 => 2 | 8 => 13
  | 9 => 0 | 10 => 5 | 11 => 16 | 12 => 3 | 13 => 8 | 14 => 1 | 15 => 6 | 16 => 11 | _ => 4

private def tildeKS18Step1 (u : Fin 18) : Fin 18 := match u.val with
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 16 | 8 => 1
  | 9 => 8 | 10 => 1 | 11 => 2 | 12 => 15 | 13 => 2 | 14 => 15 | 15 => 0 | 16 => 0 | _ => 0

private def tildeKS18Step2 (u : Fin 18) : Fin 18 := match u.val with
  | 0 => 8 | 1 => 15 | 2 => 16 | 3 => 15 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 0 | 8 => 2
  | 9 => 1 | 10 => 3 | 11 => 0 | 12 => 0 | 13 => 1 | 14 => 0 | 15 => 3 | 16 => 2 | _ => 2

private lemma tildeKS18Graph_two_step_of_ne_partner (u v : Fin 18) (hneq : v ≠ tildeKS18Partner u) :
    u = v ∨ tildeKS18Graph.Adj u v ∨
      ∃ w : Fin 18, tildeKS18Graph.Adj u w ∧ tildeKS18Graph.Adj w v := by
  have hdec : ∀ b : Fin 18, b ≠ tildeKS18Partner u →
      u = b ∨ b ∈ tildeNbrs u ∨ ∃ w ∈ tildeNbrs u, b ∈ tildeNbrs w := by
    fin_cases u <;> decide
  rcases hdec v hneq with rfl | hadj | ⟨w, hw1, hw2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (tildeKS18Graph_adj_iff_mem_nbrs.mpr hadj))
  · exact Or.inr (Or.inr ⟨w, tildeKS18Graph_adj_iff_mem_nbrs.mpr hw1,
      tildeKS18Graph_adj_iff_mem_nbrs.mpr hw2⟩)

/-- `ks18Graph` has extended diameter `2`. -/
theorem ks18Graph_ediam : ks18Graph.ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
    (le_trans (two_le_edist_of_ne_not_adj (u := (0 : Fin 18)) (v := 4)
      (by decide) (by decide)) ks18Graph.edist_le_ediam)
  by_cases hvp : v = tildeKS18Partner u
  · subst hvp
    exact edist_le_two_of_two_step (Or.inr (Or.inl
      ((by decide : ∀ x : Fin 18, ks18Graph.Adj x (tildeKS18Partner x)) u)))
  · refine edist_le_two_of_two_step ?_
    rcases tildeKS18Graph_two_step_of_ne_partner u v hvp with rfl | hadj | ⟨w, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (tildeKS18Graph_le_ks18Graph hadj))
    · exact Or.inr (Or.inr ⟨w, tildeKS18Graph_le_ks18Graph h1, tildeKS18Graph_le_ks18Graph h2⟩)

/-- `ks18Graph` has diameter `2`. -/
theorem ks18Graph_diam : ks18Graph.diam = 2 := diam_eq_two_of_ediam_eq_two ks18Graph_ediam

/-- Conclusive identification quantum advantage for any SNFC channel with support graph
`ks18Graph`: $c_\circ(N) = 0$, $\mathrm{ci}_\circ(N) = 0$, $\chi = 5 < 18$, and $\xi = 4 < 5$. -/
theorem theo5_ks18_channel {N : DiscreteChannel (Fin 18) (Fin 18)} (hN : IsSNFC N)
    (hS : supportGraph N = ks18Graph) :
    singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 ∧
    (supportGraph N).chromaticNumber.toNat = 5 ∧
    (supportGraph N).chromaticNumber.toNat < Fintype.card (Fin 18) ∧
    ciClassicalAssisted ⟨N, hN⟩ 5 = 18 ∧ (∀ k < 5, ciClassicalAssisted ⟨N, hN⟩ k < 18) ∧
    (supportGraph N).orthogonalRank = 4 ∧
    (supportGraph N).orthogonalRank < (supportGraph N).chromaticNumber.toNat ∧
    ciQuantumAssisted ⟨N, hN⟩ 4 = 18 := by
  have hc0 := (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr
    ((prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr (by rw [hS, ks18Graph_ediam]))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := snfc_channel_ci_summary (χ := 5) hN hS
    ks18Graph_not_isIsolated ks18Graph_chromaticNumber ks18Graph_orthogonalRank
  exact ⟨hc0, h1, h2, by rw [h2, Fintype.card_fin]; omega, h3, h4, h5, by omega, h6⟩

/-- Existence of an SNFC channel with $c_\circ(N) = 0$, $\mathrm{ci}_\circ(N) = 0$, and
$\chi(\mathtt{S}_N) < |X|$ achieving full conclusive identification with quantum assistance of
dimension $d < \chi(\mathtt{S}_N)$. -/
theorem theo5_exists_quantum_advantage :
    ∃ (N : DiscreteChannel (Fin 18) (Fin 18)) (hN : IsSNFC N),
      singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 ∧
      (supportGraph N).chromaticNumber.toNat < Fintype.card (Fin 18) ∧
      ∃ d < (supportGraph N).chromaticNumber.toNat,
        ciQuantumAssisted ⟨N, hN⟩ d = Fintype.card (Fin 18) := by
  have h := theo5_ks18_channel (isSNFC_snfcOfGraph ks18Graph) (supportGraph_snfcOfGraph ks18Graph)
  exact ⟨snfcOfGraph ks18Graph, isSNFC_snfcOfGraph ks18Graph, h.1, h.2.1, h.2.2.2.1, 4,
    by rw [h.2.2.1]; omega, by rw [Fintype.card_fin]; exact h.2.2.2.2.2.2.2.2⟩

/-- `tildeKS18Graph` is a strict subgraph of `ks18Graph`. -/
theorem tildeKS18Graph_lt_ks18Graph : tildeKS18Graph < ks18Graph :=
  lt_of_le_of_ne tildeKS18Graph_le_ks18Graph fun hEq ↦
    (by decide : ¬ tildeKS18Graph.Adj 0 9) (hEq.symm ▸ (by decide : ks18Graph.Adj 0 9))

/-- Every vertex of `tildeKS18Graph` has degree `6`. -/
theorem tildeKS18Graph_degree (v : Fin 18) : tildeKS18Graph.degree v = 6 := by
  have hcard : (tildeNbrs v).toFinset.card = 6 := by revert v; decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert hcard using 2
  ext w; rw [SimpleGraph.mem_neighborFinset, tildeKS18Graph_adj_iff_mem_nbrs, List.mem_toFinset]

/-- `tildeKS18Graph` has `54` edges (`9` fewer than `ks18Graph`). -/
theorem tildeKS18Graph_edgeFinset_card : tildeKS18Graph.edgeFinset.card = 54 := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges tildeKS18Graph
  simp only [tildeKS18Graph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- `tildeKS18Graph` has no isolated vertices. -/
theorem tildeKS18Graph_not_isIsolated (v : Fin 18) : ¬ tildeKS18Graph.IsIsolated v :=
  not_isIsolated_of_degree_pos (by rw [tildeKS18Graph_degree v]; omega)

/-- The chromatic number of `tildeKS18Graph` is `5`. -/
theorem tildeKS18Graph_chromaticNumber : tildeKS18Graph.chromaticNumber = 5 :=
  chromaticNumber_eq_of_colorable_not_colorable
    ⟨SimpleGraph.Coloring.mk ks18Coloring fun hadj ↦
      ks18Coloring.valid (tildeKS18Graph_le_ks18Graph hadj)⟩
    (not_colorable_of_isKochenSpeckerFamily isKochenSpeckerFamily_ks18
      (fun c _ hx _ hy hne ↦ ⟨hne, c, hx, hy⟩) (by decide))

/-- The complex orthogonal rank of `tildeKS18Graph` is `4`. -/
theorem tildeKS18Graph_orthogonalRank : tildeKS18Graph.orthogonalRank = 4 :=
  le_antisymm
    ((SimpleGraph.orthogonalRank_mono tildeKS18Graph_le_ks18Graph).trans_eq
      ks18Graph_orthogonalRank)
    (PaperLib.SimpleGraph.le_orthogonalRank_of_isNClique
      ⟨fun _ hx _ hy hne ↦ ⟨hne, 0, hx, hy⟩, ks18Contexts_card 0⟩)

/-- Strict quantum advantage in conclusive identification holds for any SNFC channel with
support graph `tildeKS18Graph`. -/
theorem obs4_tildeKS18_quantum_advantage {N : DiscreteChannel (Fin 18) (Fin 18)} (hN : IsSNFC N)
    (hS : supportGraph N = tildeKS18Graph) :
    ciUnassisted N = 0 ∧ (supportGraph N).chromaticNumber.toNat = 5 ∧
    ciClassicalAssisted ⟨N, hN⟩ 5 = 18 ∧ (∀ k < 5, ciClassicalAssisted ⟨N, hN⟩ k < 18) ∧
    (supportGraph N).orthogonalRank = 4 ∧
    (supportGraph N).orthogonalRank < (supportGraph N).chromaticNumber.toNat ∧
    ciQuantumAssisted ⟨N, hN⟩ 4 = 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := snfc_channel_ci_summary (χ := 5) hN hS
    tildeKS18Graph_not_isIsolated tildeKS18Graph_chromaticNumber tildeKS18Graph_orthogonalRank
  exact ⟨h1, h2, h3, h4, h5, by omega, h6⟩

/-- `tildeKS18Graph` has extended diameter `3`. -/
theorem tildeKS18Graph_ediam : tildeKS18Graph.ediam = 3 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · by_cases hvp : v = tildeKS18Partner u
    · subst hvp
      have h3 : tildeKS18Graph.Adj u (tildeKS18Step1 u) ∧
          tildeKS18Graph.Adj (tildeKS18Step1 u) (tildeKS18Step2 u) ∧
          tildeKS18Graph.Adj (tildeKS18Step2 u) (tildeKS18Partner u) :=
        (by decide : ∀ x : Fin 18, tildeKS18Graph.Adj x (tildeKS18Step1 x) ∧
          tildeKS18Graph.Adj (tildeKS18Step1 x) (tildeKS18Step2 x) ∧
          tildeKS18Graph.Adj (tildeKS18Step2 x) (tildeKS18Partner x)) u
      exact (tildeKS18Graph.edist_le (.cons h3.1 (.cons h3.2.1 (.cons h3.2.2 .nil)))).trans
        (by norm_num)
    · exact (edist_le_two_of_two_step (tildeKS18Graph_two_step_of_ne_partner u v hvp)).trans
        (by norm_num)
  · refine le_trans ?_ (tildeKS18Graph.edist_le_ediam (u := 0) (v := 9))
    by_contra hlt; push Not at hlt
    have hle2 : tildeKS18Graph.edist 0 9 ≤ 2 := by
      rw [show (3 : ℕ∞) = 2 + 1 by norm_num] at hlt
      exact (ENat.lt_add_one_iff (by simp)).mp hlt
    rcases lt_or_eq_of_le hle2 with hlt2 | heq2
    · exact not_lt_of_ge (two_le_edist_of_ne_not_adj (by decide) (by decide)) hlt2
    · obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp heq2).2.2
      rw [SimpleGraph.mem_commonNeighbors] at hw
      exact (by decide : ∀ z : Fin 18, ¬ (tildeKS18Graph.Adj 0 z ∧ tildeKS18Graph.Adj z 9))
        w ⟨hw.1, hw.2.symm⟩

/-- Vertices `0` ($v_1$) and `9` ($v_{10}$) have disjoint closed neighborhoods in
`tildeKS18Graph`, so $\mathrm{ediam}(\tilde{\mathtt{KS}}^4_{18}) = 3$, the confusability graph of
`snfcOfGraph tildeKS18Graph` is incomplete with independence number `2`, and
$c_\circ(\mathrm{snfcOfGraph}\,\tilde{\mathtt{KS}}^4_{18}) = 1 \neq 0$. -/
theorem obs4_zeroErrorCap_counterexample :
    ¬ tildeKS18Graph.Adj 0 9 ∧
    (∀ w : Fin 18, ¬ (tildeKS18Graph.Adj 0 w ∧ tildeKS18Graph.Adj w 9)) ∧
    tildeKS18Graph.ediam = 3 ∧
    confusabilityGraph (snfcOfGraph tildeKS18Graph) ≠ ⊤ ∧
    (confusabilityGraph (snfcOfGraph tildeKS18Graph)).indepNum = 2 ∧
    singleShotZeroErrorCap (snfcOfGraph tildeKS18Graph) = 1 ∧
    singleShotZeroErrorCap (snfcOfGraph tildeKS18Graph) ≠ 0 := by
  let N := snfcOfGraph tildeKS18Graph
  have hN := isSNFC_snfcOfGraph tildeKS18Graph
  have hS := supportGraph_snfcOfGraph tildeKS18Graph
  have hnadj : ¬ tildeKS18Graph.Adj 0 9 := by decide
  have hnocmn : ∀ w : Fin 18, ¬ (tildeKS18Graph.Adj 0 w ∧ tildeKS18Graph.Adj w 9) := by decide
  have hnotTop : confusabilityGraph N ≠ ⊤ := fun htop ↦ by
    have hle2 := hS ▸ (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mp htop
    rw [tildeKS18Graph_ediam] at hle2; norm_num at hle2
  have hind2 : (confusabilityGraph N).indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hSind, hScard⟩ := (confusabilityGraph N).exists_isNIndepSet_indepNum
      rw [← hScard]
      rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · refine (Finset.card_le_card (t := {u, tildeKS18Partner u}) fun v hv ↦ ?_).trans
          Finset.card_le_two
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        refine hSind hu hv (Ne.symm hnot.1) ?_
        rw [prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN (Ne.symm hnot.1), hS]
        rcases tildeKS18Graph_two_step_of_ne_partner u v hnot.2 with rfl | h1 | ⟨w, hw1, hw2⟩
        · exact absurd rfl hnot.1
        · exact ⟨v, Or.inr h1, Or.inl rfl⟩
        · exact ⟨w, Or.inr hw1, Or.inr hw2.symm⟩
    · have hind09 :
          (confusabilityGraph N).IsIndepSet (({0, 9} : Finset (Fin 18)) : Set (Fin 18)) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        have h09 : (confusabilityGraph N).Adj 0 9 := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hab
        rw [prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN (by decide), hS] at h09
        obtain ⟨w, hw0 | h1, hw9 | h2⟩ := h09
        · exact (by decide : (9 : Fin 18) ≠ 0) (hw9.trans hw0.symm)
        · exact hnadj (hw0 ▸ h2.symm)
        · exact hnadj (hw9 ▸ h1)
        · exact hnocmn w ⟨h1, h2.symm⟩
      simpa using hind09.card_le_indepNum
  have hc0 : singleShotZeroErrorCap N = 1 := by rw [singleShotZeroErrorCap_def, hind2]; norm_num
  exact ⟨hnadj, hnocmn, tildeKS18Graph_ediam, hnotTop, hind2, hc0, by rw [hc0]; norm_num⟩

end Observation4AndTheo5

/-! ### 4. Yu–Oh 13-Ray Graph, SI-C Operator Identity, and Theorem 6 -/

section YuOh13

/-- Integer coordinates of the 13 Yu–Oh rays in $\mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
def yo13IntVec (i : Fin 13) : Fin 3 → ℤ := match i.val with
  | 0 => vec3 1 0 0 | 1 => vec3 0 1 0 | 2 => vec3 0 0 1
  | 3 => vec3 0 1 1 | 4 => vec3 0 1 (-1) | 5 => vec3 1 0 1
  | 6 => vec3 1 0 (-1) | 7 => vec3 1 1 0 | 8 => vec3 1 (-1) 0
  | 9 => vec3 1 1 1 | 10 => vec3 (-1) 1 1 | 11 => vec3 1 (-1) 1
  | _ => vec3 1 1 (-1)

/-- Complex vector family for the Yu–Oh 13-ray construction in $\mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
def yo13Vec (i : Fin 13) (k : Fin 3) : ℂ := (yo13IntVec i k : ℂ)

/-- Pointwise evaluation of `yo13Vec`. -/
@[simp, grind =] theorem yo13Vec_apply (i : Fin 13) (k : Fin 3) :
    yo13Vec i k = (yo13IntVec i k : ℂ) := (rfl)

/-- The 13-vertex orthogonality graph $\mathtt{YO}^3_{13}$ of the Yu–Oh rays. -/
@[nolint defsWithUnderscore]
def yo13Graph : SimpleGraph (Fin 13) := orthoGraphOfVecs yo13Vec

/-- Definitional unfolding of `yo13Graph`. -/
theorem yo13Graph_def : yo13Graph = orthoGraphOfVecs yo13Vec := (rfl)

/-- Integer dot-product adjacency characterization of `yo13Graph`. -/
theorem yo13Graph_adj_iff_intDot {i j : Fin 13} :
    yo13Graph.Adj i j ↔ i ≠ j ∧ ∑ k : Fin 3, yo13IntVec i k * yo13IntVec j k = 0 :=
  intVec_ortho_iff yo13IntVec

/-- Decidable adjacency for `yo13Graph` via expanded integer dot products. -/
@[nolint defsWithUnderscore]
instance instDecidableRelYo13GraphAdj : DecidableRel yo13Graph.Adj := fun i j ↦
  decidable_of_iff
    (i ≠ j ∧ yo13IntVec i 0 * yo13IntVec j 0 + yo13IntVec i 1 * yo13IntVec j 1 +
      yo13IntVec i 2 * yo13IntVec j 2 = 0)
    (by rw [yo13Graph_adj_iff_intDot, Fin.sum_univ_three])

/-- The 4 mutually orthogonal triples (contexts) of the Yu–Oh 13-ray set. -/
@[nolint defsWithUnderscore]
def yo13Contexts (j : Fin 4) : Finset (Fin 13) := match j.val with
  | 0 => {0, 1, 2} | 1 => {0, 3, 4} | 2 => {1, 5, 6} | _ => {2, 7, 8}

/-- Every vector in `yo13Vec` is nonzero. -/
theorem yo13Vec_ne_zero (i : Fin 13) : yo13Vec i ≠ 0 := intVec_ne_zero (by revert i; decide)

/-- The Yu–Oh 13-ray set is NOT a Kochen–Specker family: rays `{9, 10, 11, 12}` are uncovered
and the 4 contexts admit an explicit valid KS $\{0, 1\}$-coloring. -/
theorem yo13_not_isKochenSpeckerFamily :
    (∀ j : Fin 4, (9 : Fin 13) ∉ yo13Contexts j) ∧
    (∃ c : Fin 13 → Bool, IsKSColoring yo13Contexts c) ∧
    ¬ IsKochenSpeckerFamily yo13Vec yo13Contexts := by
  have hcol : IsKSColoring yo13Contexts (fun i ↦ decide (i = 0 ∨ i = 5 ∨ i = 7)) := by
    rw [isKSColoring_iff]; decide
  exact ⟨by decide, ⟨_, hcol⟩, fun hks ↦ hks.2.2.2 ⟨_, hcol⟩⟩

/-- Reciprocal squared Euclidean norms (`1`, `1 / 2`, `1 / 3`) of the 13 Yu–Oh integer vectors. -/
@[nolint defsWithUnderscore]
def yo13NormSqInvQ (i : Fin 13) : ℚ :=
  if i.val < 3 then 1 else if i.val < 9 then 1 / 2 else 1 / 3

/-- Normalized unit vectors of the Yu–Oh 13-ray set in $\mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def yo13UnitVec (i : Fin 13) (k : Fin 3) : ℂ :=
  ((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ) * yo13Vec i k

/-- Pointwise evaluation of `yo13UnitVec`. -/
@[simp, grind =] theorem yo13UnitVec_apply (i : Fin 13) (k : Fin 3) :
    yo13UnitVec i k = ((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ) * yo13Vec i k := (rfl)

/-- Optimal Yu–Oh / Cabello–Kleinmann–Budroni SI-C vertex weights: `3` on `0..8`, `2` on
`9..12`. -/
@[nolint defsWithUnderscore]
def yo13Weight (i : Fin 13) : ℕ := if i.val < 9 then 3 else 2

/-- Pointwise evaluation of `yo13Weight`. -/
@[simp, grind =] theorem yo13Weight_apply (i : Fin 13) :
    yo13Weight i = if i.val < 9 then 3 else 2 := (rfl)

private def yo13ScaleInt (i : Fin 13) : ℤ :=
  if i.val < 3 then 6 else if i.val < 9 then 3 else 2

private lemma yo13NormSqInvQ_nonneg (i : Fin 13) : (0 : ℝ) ≤ (yo13NormSqInvQ i : ℝ) := by
  fin_cases i <;> norm_num [yo13NormSqInvQ]

private lemma yo13NormSqInvQ_eq_scale (i : Fin 13) :
    (yo13NormSqInvQ i : ℝ) = (yo13ScaleInt i : ℝ) / 6 := by
  fin_cases i <;> norm_num [yo13NormSqInvQ, yo13ScaleInt]

/-- Every vector in `yo13UnitVec` has unit Euclidean norm. -/
theorem yo13UnitVec_norm_sq (i : Fin 13) :
    ∑ k : Fin 3, Complex.normSq (yo13UnitVec i k) = 1 := by
  have hint : ∀ x : Fin 13,
      yo13ScaleInt x * ∑ k : Fin 3, yo13IntVec x k * yo13IntVec x k = 6 := by decide
  have hsum : ∑ k : Fin 3, Complex.normSq (yo13UnitVec i k) =
      ((yo13ScaleInt i * ∑ k : Fin 3, yo13IntVec i k * yo13IntVec i k : ℤ) : ℝ) / 6 := by
    simp_rw [yo13UnitVec_apply, yo13Vec_apply, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (yo13NormSqInvQ_nonneg i), ← Finset.mul_sum, yo13NormSqInvQ_eq_scale,
      div_mul_eq_mul_div]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_intCast, Complex.normSq_ofReal]
  rw [hsum, hint i]
  norm_num

private lemma pureState_yo13UnitVec_apply (i : Fin 13) (a b : Fin 3) :
    CStarMatrix.pureState (yo13UnitVec i) a b =
      ((yo13ScaleInt i * yo13IntVec i a * yo13IntVec i b : ℤ) : ℂ) / 6 := by
  rw [CStarMatrix.pureState_apply, yo13UnitVec_apply, yo13UnitVec_apply, yo13Vec_apply,
    yo13Vec_apply, star_mul, Complex.star_def, Complex.conj_ofReal, map_intCast]
  have hsq : ((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ) *
      ((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ) = ((yo13ScaleInt i : ℤ) : ℂ) / 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (yo13NormSqInvQ_nonneg i),
      yo13NormSqInvQ_eq_scale]
    push_cast; rfl
  calc _ = (((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ) *
            ((Real.sqrt (yo13NormSqInvQ i : ℝ)) : ℂ)) *
            (yo13IntVec i a : ℂ) * (yo13IntVec i b : ℂ) := by ring
    _ = (((yo13ScaleInt i : ℤ) : ℂ) / 6) * (yo13IntVec i a : ℂ) * (yo13IntVec i b : ℂ) := by
          rw [hsq]
    _ = _ := by push_cast; ring

/-- Unweighted Yu–Oh operator identity: the 13 rank-one projectors sum to $(13 / 3) I_3$. -/
theorem yo13UnitVec_pureState_sum :
    ∑ i : Fin 13, CStarMatrix.pureState (yo13UnitVec i) =
      ((13 / 3 : ℝ) : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  have hZ : ∀ a b : Fin 3,
      ∑ i : Fin 13, yo13ScaleInt i * yo13IntVec i a * yo13IntVec i b =
        if a = b then 26 else 0 := by decide
  ext a b
  rw [CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply]
  simp_rw [pureState_yo13UnitVec_apply, ← Finset.sum_div, ← Int.cast_sum, hZ a b]
  split_ifs <;> norm_num

/-- Weighted Yu–Oh / Cabello–Kleinmann–Budroni SI-C operator identity:
$\sum_i w_i |u_i\rangle\langle u_i| = (35 / 3) I_3$. -/
theorem yo13UnitVec_weighted_pureState_sum :
    ∑ i : Fin 13, (yo13Weight i : ℂ) • CStarMatrix.pureState (yo13UnitVec i) =
      ((35 / 3 : ℝ) : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  have hZ : ∀ a b : Fin 3,
      ∑ i : Fin 13, (yo13Weight i : ℤ) * yo13ScaleInt i * yo13IntVec i a * yo13IntVec i b =
        if a = b then 70 else 0 := by decide
  ext a b
  rw [CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply]
  have hterm : ∀ i : Fin 13, ((yo13Weight i : ℂ) • CStarMatrix.pureState (yo13UnitVec i)) a b =
      (((yo13Weight i : ℤ) * yo13ScaleInt i * yo13IntVec i a * yo13IntVec i b : ℤ) : ℂ) / 6 :=
    fun i ↦ by
      rw [CStarMatrix.smul_apply, smul_eq_mul, pureState_yo13UnitVec_apply]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, hZ a b]
  split_ifs <;> norm_num

private lemma born_sum_eq_of_weighted_pureState_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (u : ι → Fin d → ℂ) (w : ι → ℝ) (c : ℝ)
    (hid : ∑ i : ι, (w i : ℂ) • CStarMatrix.pureState (u i) =
      (c : ℂ) • (1 : CStarMatrix (Fin d) (Fin d) ℂ))
    {ψ : Fin d → ℂ} (hψ : ∑ k : Fin d, Complex.normSq (ψ k) = 1) :
    ∑ i : ι, w i * Complex.normSq (∑ k : Fin d, star (u i k) * ψ k) = c := by
  have hrhs : ∑ a : Fin d, ∑ b : Fin d,
      star (ψ a) * ((c : ℂ) • (1 : CStarMatrix (Fin d) (Fin d) ℂ)) a b * ψ b = (c : ℂ) := by
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, star (ψ a) * ((c : ℂ) • (1 : CStarMatrix (Fin d) (Fin d) ℂ)) a b * ψ b =
          (c : ℂ) * ((Complex.normSq (ψ a) : ℝ) : ℂ) := fun a ↦ by
      rw [Finset.sum_eq_single a]
      · simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        rw [← Complex.mul_conj (ψ a), Complex.star_def]; ring
      · intro b _ hba; simp [CStarMatrix.smul_apply, Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, hψ, Complex.ofReal_one, mul_one]
  have hlhs : ∑ a : Fin d, ∑ b : Fin d,
      star (ψ a) * (∑ i : ι, (w i : ℂ) • CStarMatrix.pureState (u i)) a b * ψ b =
        ((∑ i : ι, w i * Complex.normSq (∑ k : Fin d, star (u i k) * ψ k) : ℝ) : ℂ) := by
    have hstep : ∀ a b : Fin d,
        star (ψ a) * (∑ i : ι, (w i : ℂ) • CStarMatrix.pureState (u i)) a b * ψ b =
          ∑ i : ι, (w i : ℂ) * ((star (ψ a) * u i a) * (star (u i b) * ψ b)) := fun a b ↦ by
      rw [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.pureState_apply]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum, Complex.ofReal_mul]
    congr 1
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
    have hconj : ∑ a : Fin d, star (ψ a) * u i a = star (∑ k : Fin d, star (u i k) * ψ k) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, star_star]
    rw [mul_comm, hconj, Complex.star_def, Complex.mul_conj]
  rw [hid] at hlhs
  exact Complex.ofReal_inj.mp (hlhs.symm.trans hrhs)

/-- `yo13Graph` has extended diameter `2`. -/
theorem yo13Graph_ediam : yo13Graph.ediam = 2 :=
  le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ edist_le_two_of_two_step
      ((show ∀ b : Fin 13, u = b ∨ yo13Graph.Adj u b ∨
        ∃ w : Fin 13, yo13Graph.Adj u w ∧ yo13Graph.Adj w b by fin_cases u <;> decide) v))
    (le_trans (two_le_edist_of_ne_not_adj (u := (0 : Fin 13)) (v := 9)
      (by decide) (by decide)) yo13Graph.edist_le_ediam)

/-- `yo13Graph` has diameter `2`. -/
theorem yo13Graph_diam : yo13Graph.diam = 2 := diam_eq_two_of_ediam_eq_two yo13Graph_ediam

/-- `yo13Graph` has no isolated vertices. -/
theorem yo13Graph_not_isIsolated (v : Fin 13) : ¬ yo13Graph.IsIsolated v := by
  obtain ⟨w, hw⟩ := (by decide : ∀ x : Fin 13, ∃ w : Fin 13, yo13Graph.Adj x w) v
  exact fun hiso ↦ hiso w hw

/-- The complex orthogonal rank of `yo13Graph` is `3`. -/
theorem yo13Graph_orthogonalRank : yo13Graph.orthogonalRank = 3 :=
  le_antisymm
    (SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
      (yo13Graph_def ▸ hasOrthogonalRep_orthoGraphOfVecs yo13Vec_ne_zero))
    (PaperLib.SimpleGraph.le_orthogonalRank_of_isNClique
      ⟨fun x hx y hy hne ↦ (show ∀ a ∈ ({0, 1, 2} : Finset (Fin 13)),
        ∀ b ∈ ({0, 1, 2} : Finset (Fin 13)), a ≠ b → yo13Graph.Adj a b by decide) x hx y hy hne,
        by decide⟩)

private def yo13ColorFun (i : Fin 13) : Fin 4 := match i.val with
  | 0 | 6 | 8 | 10 => 0 | 1 | 3 | 7 | 9 => 1 | 2 | 4 | 5 | 11 => 2 | _ => 3

/-- Explicit proper 4-coloring of `yo13Graph`. -/
@[nolint defsWithUnderscore]
def yo13Coloring : yo13Graph.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk yo13ColorFun fun {u v} hadj ↦
    (show ∀ b : Fin 13, yo13Graph.Adj u b → yo13ColorFun u ≠ yo13ColorFun b by
      fin_cases u <;> decide) v hadj

private lemma fin3_pair_cases {a b c x y : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) : (y = b ∧ x = c) ∨ (y = c ∧ x = b) := by omega

private lemma fin3_false_of_ne_three {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : False := by omega

/-- `yo13Graph` is not 3-colorable. -/
theorem yo13Graph_not_colorable_three : ¬ yo13Graph.Colorable 3 := by
  rintro ⟨C⟩
  have h01 : C 0 ≠ C 1 := C.valid (by decide)
  have h02 : C 0 ≠ C 2 := C.valid (by decide)
  have h12 : C 1 ≠ C 2 := C.valid (by decide)
  have hkill : ∀ v a b c : Fin 13, yo13Graph.Adj v a → yo13Graph.Adj v b → yo13Graph.Adj v c →
      C a = C 0 → C b = C 1 → C c = C 2 → False := fun v a b c ha hb hc ea eb ec ↦
    fin3_false_of_ne_three h01 h02 h12 (ea ▸ C.valid ha) (eb ▸ C.valid hb) (ec ▸ C.valid hc)
  have h4 := fin3_pair_cases h01 h02 h12 (C.valid (by decide : yo13Graph.Adj 3 0))
    (C.valid (by decide : yo13Graph.Adj 4 0)) (C.valid (by decide : yo13Graph.Adj 3 4))
  have h6 := fin3_pair_cases h01.symm h12 h02 (C.valid (by decide : yo13Graph.Adj 5 1))
    (C.valid (by decide : yo13Graph.Adj 6 1)) (C.valid (by decide : yo13Graph.Adj 5 6))
  have h8 := fin3_pair_cases h02.symm h12.symm h01 (C.valid (by decide : yo13Graph.Adj 7 2))
    (C.valid (by decide : yo13Graph.Adj 8 2)) (C.valid (by decide : yo13Graph.Adj 7 8))
  rcases h4 with ⟨h4, h3⟩ | ⟨h4, h3⟩ <;> rcases h6 with ⟨h6, h5⟩ | ⟨h6, h5⟩ <;>
    rcases h8 with ⟨h8, h7⟩ | ⟨h8, h7⟩
  · exact hkill 11 6 7 3 (by decide) (by decide) (by decide) h6 h7 h3
  · exact hkill 10 7 4 5 (by decide) (by decide) (by decide) h7 h4 h5
  · exact hkill 9 8 4 6 (by decide) (by decide) (by decide) h8 h4 h6
  · exact hkill 12 5 8 3 (by decide) (by decide) (by decide) h5 h8 h3
  · exact hkill 12 8 3 5 (by decide) (by decide) (by decide) h8 h3 h5
  · exact hkill 9 6 8 4 (by decide) (by decide) (by decide) h6 h8 h4
  · exact hkill 10 5 7 4 (by decide) (by decide) (by decide) h5 h7 h4
  · exact hkill 11 7 3 6 (by decide) (by decide) (by decide) h7 h3 h6

/-- The chromatic number of `yo13Graph` is `4`. -/
theorem yo13Graph_chromaticNumber : yo13Graph.chromaticNumber = 4 :=
  chromaticNumber_eq_of_colorable_not_colorable ⟨yo13Coloring⟩ yo13Graph_not_colorable_three

private lemma yo13Graph_indep_bounds {S : Finset (Fin 13)}
    (hS : yo13Graph.IsIndepSet (S : Set (Fin 13))) :
    S.card ≤ 5 ∧ ∑ i ∈ S, yo13Weight i ≤ 11 := by
  let A : Finset (Fin 13) := {0, 1, 2}
  let B : Finset (Fin 13) := {3, 4, 5, 6, 7, 8}
  let D : Finset (Fin 13) := {9, 10, 11, 12}
  let SA := S ∩ A; let SB := S ∩ B; let SD := S ∩ D
  have hcl : ∀ C : Finset (Fin 13), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → yo13Graph.Adj x y) →
      (S ∩ C).card ≤ 1 := fun C hC ↦ indep_inter_clique_le_one hS fun x hx y hy ↦ hC x hx y hy
  have hdisjAB : Disjoint SA SB :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hdisjABD : Disjoint (SA ∪ SB) SD :=
    Disjoint.mono (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
      (Finset.inter_subset_right.trans Finset.subset_union_right))
      Finset.inter_subset_right (by decide)
  have hunion : SA ∪ SB ∪ SD = S := by
    ext x; simp only [SA, SB, SD, A, B, D, Finset.mem_union, Finset.mem_inter]
    have hx : x ∈ ({0, 1, 2} : Finset (Fin 13)) ∨ x ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 13)) ∨
        x ∈ ({9, 10, 11, 12} : Finset (Fin 13)) := by fin_cases x <;> decide
    tauto
  have hpart : S.card = SA.card + SB.card + SD.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisjABD, Finset.card_union_of_disjoint hdisjAB]
  have hwsum : ∑ i ∈ S, yo13Weight i = 3 * (SA.card + SB.card) + 2 * SD.card := by
    have hA : ∀ i ∈ A, yo13Weight i = 3 := by decide
    have hB : ∀ i ∈ B, yo13Weight i = 3 := by decide
    have hD : ∀ i ∈ D, yo13Weight i = 2 := by decide
    rw [← hunion, Finset.sum_union hdisjABD, Finset.sum_union hdisjAB,
      Finset.sum_congr rfl (fun i hi ↦ hA i (Finset.mem_inter.mp hi).2),
      Finset.sum_congr rfl (fun i hi ↦ hB i (Finset.mem_inter.mp hi).2),
      Finset.sum_congr rfl (fun i hi ↦ hD i (Finset.mem_inter.mp hi).2)]
    simp only [Finset.sum_const, smul_eq_mul]; ring
  have hSA : SA.card ≤ 1 := hcl A (by decide)
  have hAB : SA.card + SB.card ≤ 3 := by
    have hT0 := hcl {0, 3, 4} (by decide)
    have hT1 := hcl {1, 5, 6} (by decide)
    have hT2 := hcl {2, 7, 8} (by decide)
    have hsub : SA ∪ SB ⊆ (S ∩ {0, 3, 4}) ∪ (S ∩ {1, 5, 6}) ∪ (S ∩ {2, 7, 8}) := by
      intro x hx; simp only [SA, SB, A, B, Finset.mem_union, Finset.mem_inter] at hx ⊢
      have : x ∈ ({0, 1, 2} : Finset (Fin 13)) ∨ x ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 13)) →
          x ∈ ({0, 3, 4} : Finset (Fin 13)) ∨ x ∈ ({1, 5, 6} : Finset (Fin 13)) ∨
          x ∈ ({2, 7, 8} : Finset (Fin 13)) := by fin_cases x <;> decide
      tauto
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_union_of_disjoint hdisjAB] at hc; omega
  have hSD : SD.card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  by_cases hle1 : SD.card ≤ 1
  · omega
  · by_cases hge3 : 3 ≤ SD.card
    · have hbn : ∀ b ∈ B, (D.filter fun d ↦ ¬ yo13Graph.Adj b d).card ≤ 2 := by decide
      have hSB0 : SB.card = 0 := Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr
        fun b hb ↦ by
          have := (Finset.card_le_card (s := SD) (t := D.filter fun d ↦ ¬ yo13Graph.Adj b d)
            fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hd).2, fun hadj ↦
              hS (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hd).1 hadj.ne hadj⟩).trans
            (hbn b (Finset.mem_inter.mp hb).2)
          omega
      omega
    · have hbn : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
          (D.filter fun d ↦ ¬ yo13Graph.Adj b1 d ∧ ¬ yo13Graph.Adj b2 d).card ≤ 1 := by decide
      have hSB1 : SB.card ≤ 1 := Finset.card_le_one.mpr fun b1 hb1 b2 hb2 ↦ by_contra fun hne ↦ by
        have := (Finset.card_le_card (s := SD)
          (t := D.filter fun d ↦ ¬ yo13Graph.Adj b1 d ∧ ¬ yo13Graph.Adj b2 d)
          fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hd).2,
            fun h1 ↦ hS (Finset.mem_inter.mp hb1).1 (Finset.mem_inter.mp hd).1 h1.ne h1,
            fun h2 ↦ hS (Finset.mem_inter.mp hb2).1 (Finset.mem_inter.mp hd).1 h2.ne h2⟩).trans
          (hbn b1 (Finset.mem_inter.mp hb1).2 b2 (Finset.mem_inter.mp hb2).2 hne)
        omega
      omega

/-- Every independent set of `yo13Graph` has total `yo13Weight` at most `11`. -/
theorem yo13Graph_weighted_indep_le {S : Finset (Fin 13)}
    (hS : yo13Graph.IsIndepSet (S : Set (Fin 13))) : ∑ i ∈ S, yo13Weight i ≤ 11 :=
  (yo13Graph_indep_bounds hS).2

/-- The exact independence number of `yo13Graph` is `5` (witnessed by `{0, 9, 10, 11, 12}`). -/
theorem yo13Graph_indepNum : yo13Graph.indepNum = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSind, hScard⟩ := yo13Graph.exists_isNIndepSet_indepNum
    exact hScard ▸ (yo13Graph_indep_bounds hSind).1
  · let S : Finset (Fin 13) := {0, 9, 10, 11, 12}
    have hSind : yo13Graph.IsIndepSet (S : Set (Fin 13)) := fun a ha b hb hne ↦
      (show ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ yo13Graph.Adj x y by decide) a ha b hb hne
    simpa [S] using hSind.card_le_indepNum

/-- Fractional chromatic number lower bound $35 / 11 \le \chi_f(\mathtt{YO}^3_{13})$ via the
weighted fractional clique `yo13Weight i / 11`. -/
theorem yo13Graph_fractionalChromaticNumber_ge :
    (35 / 11 : ℝ) ≤ yo13Graph.fractionalChromaticNumber := by
  let μ : Fin 13 → ℝ := fun i ↦ (yo13Weight i : ℝ) / 11
  have hμ : yo13Graph.IsFractionalClique μ := by
    rw [SimpleGraph.isFractionalClique_def]
    refine ⟨fun _ ↦ by positivity, fun S hS ↦ ?_⟩
    have hleR : (∑ i ∈ S, (yo13Weight i : ℝ)) ≤ 11 := by
      exact_mod_cast yo13Graph_weighted_indep_le (SimpleGraph.mem_indepSets_iff.mp hS)
    simp only [μ, ← Finset.sum_div]; linarith
  have hsum : ∑ i : Fin 13, μ i = 35 / 11 := by
    have hR : ∑ i : Fin 13, (yo13Weight i : ℝ) = 35 := by
      exact_mod_cast (by decide : ∑ i : Fin 13, yo13Weight i = 35)
    simp only [μ, ← Finset.sum_div, hR]
  rw [← yo13Graph.fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum]
  exact SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- Strict fractional-to-orthogonal-rank separation for `yo13Graph`:
$35 / 33 \le \chi_f(\mathtt{YO}^3_{13}) / \xi(\mathtt{YO}^3_{13})$ and $1 < \chi_f / \xi$. -/
theorem yo13Graph_fractionalChromaticNumber_div_orthogonalRank_gt_one :
    (35 / 33 : ℝ) ≤ yo13Graph.fractionalChromaticNumber / (yo13Graph.orthogonalRank : ℝ) ∧
      1 < yo13Graph.fractionalChromaticNumber / (yo13Graph.orthogonalRank : ℝ) := by
  have := yo13Graph_fractionalChromaticNumber_ge; rw [yo13Graph_orthogonalRank]
  constructor <;> norm_num <;> linarith

/-- Algebraic state-independent contextuality (SI-C) of the Yu–Oh 13 rays: for every unit vector
$\psi \in \mathbb{C}^3$, the weighted Born sum equals $35 / 3 > 11$, strictly exceeding every
exclusivity-respecting $\{0, 1\}$-assignment. -/
theorem yo13_sic_violation {ψ : Fin 3 → ℂ} (hψ : ∑ k : Fin 3, Complex.normSq (ψ k) = 1) :
    (∑ i : Fin 13, Complex.normSq (∑ k : Fin 3, star (yo13UnitVec i k) * ψ k) = 13 / 3) ∧
    (∑ i : Fin 13, (yo13Weight i : ℝ) *
        Complex.normSq (∑ k : Fin 3, star (yo13UnitVec i k) * ψ k) = 35 / 3) ∧
    (∀ μ : Fin 13 → Bool,
      (∀ i j : Fin 13, yo13Graph.Adj i j → ¬ (μ i = true ∧ μ j = true)) →
      (∑ i : Fin 13, (if μ i = true then (yo13Weight i : ℝ) else 0)) ≤ 11) ∧
    (11 : ℝ) < 35 / 3 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simpa using born_sum_eq_of_weighted_pureState_sum yo13UnitVec (fun _ ↦ 1) (13 / 3)
      (by simpa using yo13UnitVec_pureState_sum) hψ
  · exact born_sum_eq_of_weighted_pureState_sum yo13UnitVec (fun i ↦ (yo13Weight i : ℝ)) (35 / 3)
      (by simpa only [Complex.ofReal_natCast] using yo13UnitVec_weighted_pureState_sum) hψ
  · intro μ hμ
    let S : Finset (Fin 13) := Finset.univ.filter fun i ↦ μ i = true
    have hSind : yo13Graph.IsIndepSet (S : Set (Fin 13)) := fun a ha b hb _ hadj ↦
      hμ a b hadj ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    rw [show ∑ i : Fin 13, (if μ i = true then (yo13Weight i : ℝ) else 0) =
      ∑ i ∈ S, (yo13Weight i : ℝ) from (Finset.sum_filter _ _).symm]
    exact_mod_cast yo13Graph_weighted_indep_le hSind

/-- Any SNFC channel with support graph `yo13Graph` satisfies $c_\circ(N) = 0$ and
$\mathrm{ci}_\circ(N) = 0$, has optimal classical assistance `4`, and achieves full conclusive
identification with 3-dimensional quantum assistance. -/
theorem theo6_yo13_channel {N : DiscreteChannel (Fin 13) (Fin 13)} (hN : IsSNFC N)
    (hS : supportGraph N = yo13Graph) :
    singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 ∧
    (supportGraph N).chromaticNumber.toNat = 4 ∧ ciClassicalAssisted ⟨N, hN⟩ 4 = 13 ∧
    (∀ k < 4, ciClassicalAssisted ⟨N, hN⟩ k < 13) ∧ (supportGraph N).orthogonalRank = 3 ∧
    (supportGraph N).orthogonalRank < (supportGraph N).chromaticNumber.toNat ∧
    ciQuantumAssisted ⟨N, hN⟩ 3 = 13 := by
  have hc0 := (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr
    ((prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr (by rw [hS, yo13Graph_ediam]))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := snfc_channel_ci_summary (χ := 4) hN hS
    yo13Graph_not_isIsolated yo13Graph_chromaticNumber yo13Graph_orthogonalRank
  exact ⟨hc0, h1, h2, h3, h4, h5, by omega, h6⟩

/-- Existence of a non-KS state-independently contextual SNFC channel exhibiting strict quantum
advantage in conclusive identification. -/
theorem theo6_exists_quantum_advantage :
    ∃ (N : DiscreteChannel (Fin 13) (Fin 13)) (hN : IsSNFC N),
      supportGraph N = yo13Graph ∧ singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧ ciClassicalAssisted ⟨N, hN⟩ 4 = 13 ∧
      (∀ k < 4, ciClassicalAssisted ⟨N, hN⟩ k < 13) ∧
      ciQuantumAssisted ⟨N, hN⟩ 3 = 13 := by
  have h := theo6_yo13_channel (isSNFC_snfcOfGraph yo13Graph) (supportGraph_snfcOfGraph yo13Graph)
  exact ⟨snfcOfGraph yo13Graph, isSNFC_snfcOfGraph yo13Graph, supportGraph_snfcOfGraph yo13Graph,
    h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end YuOh13

/-! ### 5. Yu–Oh + Hub 14-Ray Graph, State-Dependent Contextuality, Theorem 7, and Table 2 -/

section YuOh14

/-- Integer coordinates of the 14 rays in $\mathbb{C}^4$: the 13 Yu–Oh rays in the first 3
coordinates plus the orthogonal hub ray $v_{14} = (0, 0, 0, 1)$. -/
@[nolint defsWithUnderscore]
def yo14IntVec (i : Fin 14) (k : Fin 4) : ℤ :=
  if hi : i.val < 13 then if hk : k.val < 3 then yo13IntVec ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
  else if k = 3 then 1 else 0

/-- Definitional unfolding of `yo14IntVec`. -/
theorem yo14IntVec_def :
    yo14IntVec = fun i k ↦
      if hi : i.val < 13 then if hk : k.val < 3 then yo13IntVec ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
      else if k = 3 then 1 else 0 := (rfl)

/-- Complex vector family for the 14-ray state-dependent contextuality set in $\mathbb{C}^4$. -/
@[nolint defsWithUnderscore]
def yo14Vec (i : Fin 14) (k : Fin 4) : ℂ := (yo14IntVec i k : ℂ)

/-- Pointwise evaluation of `yo14Vec`. -/
@[simp, grind =] theorem yo14Vec_apply (i : Fin 14) (k : Fin 4) :
    yo14Vec i k = (yo14IntVec i k : ℂ) := (rfl)

/-- The 14-vertex orthogonality graph $\mathtt{YO}^4_{14}$. -/
@[nolint defsWithUnderscore]
def yo14Graph : SimpleGraph (Fin 14) := orthoGraphOfVecs yo14Vec

/-- Definitional unfolding of `yo14Graph`. -/
theorem yo14Graph_def : yo14Graph = orthoGraphOfVecs yo14Vec := (rfl)

/-- Integer dot-product adjacency characterization of `yo14Graph`. -/
theorem yo14Graph_adj_iff_intDot {i j : Fin 14} :
    yo14Graph.Adj i j ↔ i ≠ j ∧ ∑ k : Fin 4, yo14IntVec i k * yo14IntVec j k = 0 :=
  intVec_ortho_iff yo14IntVec

/-- Decidable adjacency for `yo14Graph` via expanded integer dot products. -/
@[nolint defsWithUnderscore]
instance instDecidableRelYo14GraphAdj : DecidableRel yo14Graph.Adj := fun i j ↦
  decidable_of_iff
    (i ≠ j ∧ yo14IntVec i 0 * yo14IntVec j 0 + yo14IntVec i 1 * yo14IntVec j 1 +
      yo14IntVec i 2 * yo14IntVec j 2 + yo14IntVec i 3 * yo14IntVec j 3 = 0)
    (by rw [yo14Graph_adj_iff_intDot, Fin.sum_univ_four])

/-- Every vector in `yo14Vec` is nonzero. -/
theorem yo14Vec_ne_zero (i : Fin 14) : yo14Vec i ≠ 0 := intVec_ne_zero (by revert i; decide)

/-- The hub vertex `13` is universal in `yo14Graph`. -/
theorem yo14Graph_adj_last {i : Fin 14} (hi : i ≠ 13) : yo14Graph.Adj i 13 := by
  rw [yo14Graph_adj_iff_intDot]
  have hlt : i.val < 13 := by omega
  exact ⟨hi, by rw [Fin.sum_univ_four]; simp [yo14IntVec_def, hlt]⟩

/-- On the first 13 vertices, `yo14Graph` induces `yo13Graph`. -/
theorem yo14Graph_adj_castSucc {i j : Fin 13} :
    yo14Graph.Adj i.castSucc j.castSucc ↔ yo13Graph.Adj i j := by
  rw [yo14Graph_adj_iff_intDot, yo13Graph_adj_iff_intDot]
  refine and_congr (not_congr Fin.castSucc_inj) ?_
  rw [Fin.sum_univ_four, Fin.sum_univ_three]; simp [yo14IntVec_def, i.isLt, j.isLt]

/-- `yo14Graph` has extended diameter `2`. -/
theorem yo14Graph_ediam : yo14Graph.ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ edist_le_two_of_two_step ?_)
    (le_trans (two_le_edist_of_ne_not_adj (u := (0 : Fin 14)) (v := 9)
      (by decide) (by decide)) yo14Graph.edist_le_ediam)
  by_cases huv : u = v
  · exact Or.inl huv
  · by_cases hu : u = 13
    · subst hu; exact Or.inr (Or.inl (yo14Graph_adj_last (Ne.symm huv)).symm)
    · by_cases hv : v = 13
      · subst hv; exact Or.inr (Or.inl (yo14Graph_adj_last hu))
      · exact Or.inr (Or.inr ⟨13, yo14Graph_adj_last hu, (yo14Graph_adj_last hv).symm⟩)

/-- `yo14Graph` has diameter `2`. -/
theorem yo14Graph_diam : yo14Graph.diam = 2 := diam_eq_two_of_ediam_eq_two yo14Graph_ediam

/-- `yo14Graph` has no isolated vertices. -/
theorem yo14Graph_not_isIsolated (v : Fin 14) : ¬ yo14Graph.IsIsolated v := fun hiso ↦ by
  by_cases hv : v = 13
  · subst hv; exact hiso 0 (yo14Graph_adj_last (by decide)).symm
  · exact hiso 13 (yo14Graph_adj_last hv)

/-- The complex orthogonal rank of `yo14Graph` is `4`. -/
theorem yo14Graph_orthogonalRank : yo14Graph.orthogonalRank = 4 :=
  le_antisymm
    (SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
      (yo14Graph_def ▸ hasOrthogonalRep_orthoGraphOfVecs yo14Vec_ne_zero))
    (PaperLib.SimpleGraph.le_orthogonalRank_of_isNClique
      ⟨fun x hx y hy hne ↦ (show ∀ a ∈ ({0, 1, 2, 13} : Finset (Fin 14)),
        ∀ b ∈ ({0, 1, 2, 13} : Finset (Fin 14)), a ≠ b → yo14Graph.Adj a b by decide) x hx y hy hne,
        by decide⟩)

/-- The chromatic number of `yo14Graph` is `5` ($\chi(\mathtt{YO}^3_{13}) + 1$). -/
theorem yo14Graph_chromaticNumber : yo14Graph.chromaticNumber = 5 := by
  refine chromaticNumber_eq_of_colorable_not_colorable ?_ ?_
  · refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin 14 ↦ if h : i.val < 13 then (yo13Coloring ⟨i.val, h⟩).castSucc else 4)
      fun {u v} hadj ↦ ?_⟩
    by_cases hu : u.val < 13 <;> by_cases hv : v.val < 13
    · simp only [hu, hv, ↓reduceDIte]
      exact fun hEq ↦ yo13Coloring.valid (yo14Graph_adj_castSucc.mp
        (show yo14Graph.Adj (⟨u.val, hu⟩ : Fin 13).castSucc (⟨v.val, hv⟩ : Fin 13).castSucc
          from hadj)) (Fin.castSucc_inj.mp hEq)
    · simp only [hu, hv, ↓reduceDIte]; exact Fin.castSucc_ne_last _
    · simp only [hu, hv, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
    · exact absurd (Fin.ext (by omega)) hadj.ne
  · rintro ⟨C⟩
    have hne : ∀ i : Fin 13, C i.castSucc ≠ C 13 := fun i ↦
      C.valid (yo14Graph_adj_last (Fin.castSucc_ne_last i))
    let f : Fin 13 → Fin 3 := fun i ↦
      if h : (C i.castSucc).val < (C 13).val then ⟨(C i.castSucc).val, by omega⟩
      else ⟨(C i.castSucc).val - 1, by
        have := fun hv ↦ hne i (Fin.ext hv); omega⟩
    refine yo13Graph_not_colorable_three ⟨SimpleGraph.Coloring.mk f fun {i j} hij hEq ↦ ?_⟩
    have hCij : C i.castSucc ≠ C j.castSucc := C.valid (yo14Graph_adj_castSucc.mpr hij)
    have hni : (C i.castSucc).val ≠ (C 13).val := fun hv ↦ hne i (Fin.ext hv)
    have hnj : (C j.castSucc).val ≠ (C 13).val := fun hv ↦ hne j (Fin.ext hv)
    have hval : (f i).val = (f j).val := congrArg Fin.val hEq
    dsimp only [f] at hval
    split_ifs at hval with hi hj hj <;> dsimp only at hval
    · exact hCij (Fin.ext hval)
    · omega
    · omega
    · exact hCij (Fin.ext (by omega))

/-- Fractional chromatic number lower bound $46 / 11 \le \chi_f(\mathtt{YO}^4_{14})$ via the
extended weighted fractional clique (`yo13Weight i / 11` on `0..12`, `1` on hub `13`). -/
theorem yo14Graph_fractionalChromaticNumber_ge :
    (46 / 11 : ℝ) ≤ yo14Graph.fractionalChromaticNumber := by
  let μ : Fin 14 → ℝ := fun i ↦ if h : i.val < 13 then (yo13Weight ⟨i.val, h⟩ : ℝ) / 11 else 1
  have hμ : yo14Graph.IsFractionalClique μ := by
    rw [SimpleGraph.isFractionalClique_def]
    refine ⟨fun i ↦ by dsimp only [μ]; split_ifs <;> positivity, fun S hS ↦ ?_⟩
    have hSind : yo14Graph.IsIndepSet (S : Set (Fin 14)) := SimpleGraph.mem_indepSets_iff.mp hS
    by_cases h13 : (13 : Fin 14) ∈ S
    · have hsub : S = {13} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by_contra fun hne ↦ hSind hx h13 hne (yo14Graph_adj_last hne),
          fun hx ↦ hx ▸ h13⟩
      rw [hsub, Finset.sum_singleton]; simp [μ]
    · let S' : Finset (Fin 13) := Finset.univ.filter fun j : Fin 13 ↦ j.castSucc ∈ S
      have hS'ind : yo13Graph.IsIndepSet (S' : Set (Fin 13)) := fun a ha b hb hne hadj ↦
        hSind (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (fun h ↦ hne (Fin.castSucc_inj.mp h)) (yo14Graph_adj_castSucc.mpr hadj)
      have hsum_eq : ∑ i ∈ S, μ i = ∑ j ∈ S', (yo13Weight j : ℝ) / 11 :=
        Finset.sum_bij (fun i hi ↦ ⟨i.val, by have : i ≠ 13 := fun h ↦ h13 (h ▸ hi); omega⟩)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hlt : i.val < 13 := by have : i ≠ 13 := fun h ↦ h13 (h ▸ hi); omega
            have heq : (⟨i.val, hlt⟩ : Fin 13).castSucc = i := Fin.ext rfl
            rwa [heq]⟩)
          (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
          (fun j hj ↦ ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
          (fun i hi ↦ by
            have : i ≠ 13 := fun h ↦ h13 (h ▸ hi)
            have hlt : i.val < 13 := by omega
            simp [μ, hlt])
      have hleR : (∑ j ∈ S', (yo13Weight j : ℝ)) ≤ 11 := by
        exact_mod_cast yo13Graph_weighted_indep_le hS'ind
      rw [hsum_eq, ← Finset.sum_div]; linarith
  have hsum : ∑ i : Fin 14, μ i = 46 / 11 := by
    rw [Fin.sum_univ_castSucc]
    have hR : ∑ j : Fin 13, (yo13Weight j : ℝ) = 35 := by
      exact_mod_cast (by decide : ∑ j : Fin 13, yo13Weight j = 35)
    have hfirst : ∑ j : Fin 13, μ j.castSucc = 35 / 11 := by
      simp_rw [show ∀ j : Fin 13, μ j.castSucc = (yo13Weight j : ℝ) / 11 from
        fun j ↦ by simp [μ, j.isLt], ← Finset.sum_div, hR]
    have hlast : μ (Fin.last 13) = 1 := by simp [μ]
    rw [hfirst, hlast]; norm_num
  rw [← yo14Graph.fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum]
  exact SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- Strict fractional-to-orthogonal-rank separation for `yo14Graph`:
$23 / 22 \le \chi_f(\mathtt{YO}^4_{14}) / \xi(\mathtt{YO}^4_{14})$ and $1 < \chi_f / \xi$. -/
theorem yo14Graph_fractionalChromaticNumber_div_orthogonalRank_gt_one :
    (23 / 22 : ℝ) ≤ yo14Graph.fractionalChromaticNumber / (yo14Graph.orthogonalRank : ℝ) ∧
      1 < yo14Graph.fractionalChromaticNumber / (yo14Graph.orthogonalRank : ℝ) := by
  have := yo14Graph_fractionalChromaticNumber_ge; rw [yo14Graph_orthogonalRank]
  constructor <;> norm_num <;> linarith

/-- Normalized unit vectors of the 14-ray state-dependent contextuality set in $\mathbb{C}^4$. -/
@[nolint defsWithUnderscore]
noncomputable def yo14UnitVec (i : Fin 14) (k : Fin 4) : ℂ :=
  if hi : i.val < 13 then if hk : k.val < 3 then yo13UnitVec ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
  else if k = 3 then 1 else 0

/-- Definitional unfolding of `yo14UnitVec`. -/
theorem yo14UnitVec_def :
    yo14UnitVec = fun i k ↦
      if hi : i.val < 13 then if hk : k.val < 3 then yo13UnitVec ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
      else if k = 3 then 1 else 0 := (rfl)

/-- Every vector in `yo14UnitVec` has unit Euclidean norm. -/
theorem yo14UnitVec_norm_sq (i : Fin 14) :
    ∑ k : Fin 4, Complex.normSq (yo14UnitVec i k) = 1 := by
  by_cases hi : i.val < 13
  · rw [Fin.sum_univ_castSucc]
    have h3 : yo14UnitVec i (Fin.last 3) = 0 := by simp [yo14UnitVec_def, hi]
    simp_rw [show ∀ k : Fin 3, yo14UnitVec i k.castSucc = yo13UnitVec ⟨i.val, hi⟩ k from
      fun k ↦ by simp [yo14UnitVec_def, hi, k.isLt], h3, map_zero, add_zero]
    exact yo13UnitVec_norm_sq ⟨i.val, hi⟩
  · have hi13 : i = 13 := Fin.ext (by omega)
    subst hi13; rw [Fin.sum_univ_four]; simp [yo14UnitVec_def]

/-- State-dependent (SD) contextuality witness for `yo14UnitVec`: on $\psi_1 = (1, 0, 0, 0)$,
the weighted Born sum over the 13 rim rays equals $35 / 3 > 11$, violating the classical NCHV
exclusivity bound on `yo14Graph`. -/
theorem yo14_stateDependent_violation :
    let ψ₁ : Fin 4 → ℂ := ![1, 0, 0, 0]
    (∑ k : Fin 4, Complex.normSq (ψ₁ k) = 1) ∧
    (∑ i : Fin 13, (yo13Weight i : ℝ) *
        Complex.normSq (∑ k : Fin 4, star (yo14UnitVec i.castSucc k) * ψ₁ k) = 35 / 3) ∧
    (∀ μ : Fin 14 → Bool,
      (∀ a b : Fin 14, yo14Graph.Adj a b → ¬ (μ a = true ∧ μ b = true)) →
      (∑ i : Fin 13, (if μ i.castSucc = true then (yo13Weight i : ℝ) else 0)) ≤ 11) ∧
    (11 : ℝ) < 35 / 3 := by
  dsimp only
  let φ₁ : Fin 3 → ℂ := ![1, 0, 0]
  have hφ₁ : ∑ k : Fin 3, Complex.normSq (φ₁ k) = 1 := by rw [Fin.sum_univ_three]; simp [φ₁]
  refine ⟨by rw [Fin.sum_univ_four]; simp, ?_, ?_, by norm_num⟩
  · simp_rw [show ∀ i : Fin 13,
      ∑ k : Fin 4, star (yo14UnitVec i.castSucc k) * (![1, 0, 0, 0] : Fin 4 → ℂ) k =
        ∑ k : Fin 3, star (yo13UnitVec i k) * φ₁ k from fun i ↦ by
      rw [Fin.sum_univ_four, Fin.sum_univ_three]
      simp [yo14UnitVec_def, Fin.val_castSucc, i.isLt, φ₁]]
    exact (yo13_sic_violation hφ₁).2.1
  · exact fun μ hμ ↦ (yo13_sic_violation hφ₁).2.2.1 (fun i ↦ μ i.castSucc) fun a b hab ↦
      hμ a.castSucc b.castSucc (yo14Graph_adj_castSucc.mpr hab)

/-- Failure of state-independent contextuality (non-SI) for `yo14UnitVec`: on
$\psi_{14} = (0, 0, 0, 1)$, the deterministic NCHV assignment `μ 13 = true`, `μ i = false`
(`i < 13`) respects exclusivity on `yo14Graph` and reproduces every Born probability. -/
theorem yo14_stateIndependent_fails :
    let ψ₁₄ : Fin 4 → ℂ := ![0, 0, 0, 1]
    (∑ k : Fin 4, Complex.normSq (ψ₁₄ k) = 1) ∧
    ∃ μ : Fin 14 → Bool,
      (∀ a b : Fin 14, yo14Graph.Adj a b → ¬ (μ a = true ∧ μ b = true)) ∧
      ∀ i : Fin 14,
        Complex.normSq (∑ k : Fin 4, star (yo14UnitVec i k) * ψ₁₄ k) =
          if μ i = true then 1 else 0 := by
  dsimp only
  refine ⟨by rw [Fin.sum_univ_four]; simp, fun i ↦ decide (i = 13), ?_, fun i ↦ ?_⟩
  · rintro a b hadj ⟨ha, hb⟩
    rw [decide_eq_true_eq] at ha hb; exact hadj.ne (ha.trans hb.symm)
  · by_cases hi : i = 13
    · subst hi; rw [Fin.sum_univ_four]; simp [yo14UnitVec_def]
    · have hlt : i.val < 13 := by omega
      rw [Fin.sum_univ_four]; simp [yo14UnitVec_def, hlt, hi]

/-- Any SNFC channel with support graph `yo14Graph` satisfies $c_\circ(N) = 0$ and
$\mathrm{ci}_\circ(N) = 0$, has optimal classical assistance `5`, and achieves full conclusive
identification with 4-dimensional quantum assistance. -/
theorem theo7_yo14_channel {N : DiscreteChannel (Fin 14) (Fin 14)} (hN : IsSNFC N)
    (hS : supportGraph N = yo14Graph) :
    singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 ∧
    (supportGraph N).chromaticNumber.toNat = 5 ∧ ciClassicalAssisted ⟨N, hN⟩ 5 = 14 ∧
    (∀ k < 5, ciClassicalAssisted ⟨N, hN⟩ k < 14) ∧ (supportGraph N).orthogonalRank = 4 ∧
    (supportGraph N).orthogonalRank < (supportGraph N).chromaticNumber.toNat ∧
    ciQuantumAssisted ⟨N, hN⟩ 4 = 14 := by
  have hc0 := (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr
    ((prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr (by rw [hS, yo14Graph_ediam]))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := snfc_channel_ci_summary (χ := 5) hN hS
    yo14Graph_not_isIsolated yo14Graph_chromaticNumber yo14Graph_orthogonalRank
  exact ⟨hc0, h1, h2, h3, h4, h5, by omega, h6⟩

/-- Existence of an SNFC channel arising from a state-dependent (non-SI) contextuality
construction exhibiting strict quantum advantage in conclusive identification. -/
theorem theo7_exists_sd_quantum_advantage :
    ∃ (N : DiscreteChannel (Fin 14) (Fin 14)) (hN : IsSNFC N),
      supportGraph N = yo14Graph ∧ singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧ ciClassicalAssisted ⟨N, hN⟩ 5 = 14 ∧
      (∀ k < 5, ciClassicalAssisted ⟨N, hN⟩ k < 14) ∧
      ∃ d < (supportGraph N).chromaticNumber.toNat,
        ciQuantumAssisted ⟨N, hN⟩ d = Fintype.card (Fin 14) := by
  have h := theo7_yo14_channel (isSNFC_snfcOfGraph yo14Graph) (supportGraph_snfcOfGraph yo14Graph)
  exact ⟨snfcOfGraph yo14Graph, isSNFC_snfcOfGraph yo14Graph, supportGraph_snfcOfGraph yo14Graph,
    h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, 4, by rw [h.2.2.1]; omega,
    by rw [Fintype.card_fin]; exact h.2.2.2.2.2.2.2⟩

/-- Summary of alphabet sizes, chromatic numbers, orthogonal ranks, and unit gaps
$\chi(\mathtt{S}_N) - \xi(\mathtt{S}_N) = 1$ for $\mathtt{KS}^4_{18}$, $\mathtt{YO}^3_{13}$,
and $\mathtt{YO}^4_{14}$. -/
theorem table_quantum_advantage_summary :
    (Fintype.card (Fin 18) = 18 ∧ ks18Graph.chromaticNumber.toNat = 5 ∧
      ks18Graph.orthogonalRank = 4 ∧
      ks18Graph.chromaticNumber.toNat - ks18Graph.orthogonalRank = 1) ∧
    (Fintype.card (Fin 13) = 13 ∧ yo13Graph.chromaticNumber.toNat = 4 ∧
      yo13Graph.orthogonalRank = 3 ∧
      yo13Graph.chromaticNumber.toNat - yo13Graph.orthogonalRank = 1) ∧
    (Fintype.card (Fin 14) = 14 ∧ yo14Graph.chromaticNumber.toNat = 5 ∧
      yo14Graph.orthogonalRank = 4 ∧
      yo14Graph.chromaticNumber.toNat - yo14Graph.orthogonalRank = 1) := by
  simp [ks18Graph_chromaticNumber, ks18Graph_orthogonalRank,
    yo13Graph_chromaticNumber, yo13Graph_orthogonalRank,
    yo14Graph_chromaticNumber, yo14Graph_orthogonalRank]

end YuOh14

end Papers.arxiv_2604_00089
