module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno
   Clerckx, "Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory",
   arXiv:2601.03831 (v1), https://arxiv.org/abs/2601.03831. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.Cayley

/-!
# Beyond-Diagonal RIS Multiport Network and Graph-Theoretical Model

Formalizes Section II of *Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph
Theory* (`arXiv:2601.03831v2`) by M. Nerini, Z. Wu, S. Shen, and B. Clerckx, together with
the canonical simple-graph carriers for the existing and newly proposed BD-RIS architectures
analyzed in Sections III–V:

1. **Multiport network scattering and admittance matrices**:
   - Reference impedance `refImpedance : ℂ := 50` ($Z_0 = 50\;\Omega$).
   - Scattering matrix $\boldsymbol{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1}
     (\mathbf{I} - Z_0 \mathbf{Y})$ (`scatteringMatrix`), linked to `Matrix.cayley` via
     `scatteringMatrix_eq_cayley`, with two-sided linear-system identities guarded by
     `IsUnit (1 + Z₀ • Y).det` and factor commutativity.
   - Admittance matrix $\mathbf{Y} \in \mathbb{C}^{N \times N}$ constructed from the ground
     admittances $Y_n$ and reciprocal interconnecting admittances $Y_{n,m} = Y_{m,n}$
     (`admittanceMatrix`), proving symmetry (`admittanceMatrix_isSymm`) and the off-diagonal
     vanishing equivalence $[\mathbf{Y}]_{n,m} = 0 \iff Y_{n,m} = 0$ for $n \neq m$.
2. **Associated circuit topology graph (Eq. (3)) and circuit complexity**:
   - Associated simple graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ on `Fin N` (`bdrisGraph`)
     with adjacency $(v_n, v_m) \in \mathcal{E} \iff Y_{n,m} \neq 0 \land n \neq m$, and its
     equivalence with non-vanishing off-diagonal admittance entries $[\mathbf{Y}]_{n,m} \neq 0$.
   - Circuit complexity `circuitComplexity G := G.edgeSet.ncard + N` counting the total number of
     tunable admittance components (interconnections plus $N$ ground admittances).
3. **Canonical BD-RIS architecture graph families**:
   - `singleConnectedGraph N` ($\mathcal{E} = \emptyset$),
   - `fullyConnectedGraph N` ($K_N$),
   - `groupConnectedGraph N_G N` (disjoint union of complete groups of size $N_G$, guarded by
     $0 < N_G$),
   - `stemConnectedGraph Q N` ($Q$ central elements connected to all other elements),
   - `bandConnectedGraph Q N` (banded interconnections $0 < |n - m| \le Q$),
   - `example1Graph N` ($3$-band-connected RIS, heptadiagonal admittance matrix),
   - `example2Graph N` ($1$-central + $2$-band-connected RIS),
   - `example3Graph N` ($2$-central + $1$-band-connected RIS),
   with complete `@[simp, grind =]` adjacency APIs, decidability instances, subgraph inclusions,
   and full admittance-matrix sparsity characterizations corresponding to Fig. 3(a)–(c).

## Main declarations

* `Papers.arxiv_2601_03831.refImpedance`
* `Papers.arxiv_2601_03831.scatteringMatrix`
* `Papers.arxiv_2601_03831.scatteringMatrix_eq_cayley`
* `Papers.arxiv_2601_03831.admittanceMatrix`
* `Papers.arxiv_2601_03831.bdrisGraph`
* `Papers.arxiv_2601_03831.circuitComplexity`
* `Papers.arxiv_2601_03831.singleConnectedGraph`
* `Papers.arxiv_2601_03831.fullyConnectedGraph`
* `Papers.arxiv_2601_03831.groupConnectedGraph`
* `Papers.arxiv_2601_03831.stemConnectedGraph`
* `Papers.arxiv_2601_03831.bandConnectedGraph`
* `Papers.arxiv_2601_03831.example1Graph`
* `Papers.arxiv_2601_03831.example2Graph`
* `Papers.arxiv_2601_03831.example3Graph`

## Source correspondence

* `main.tex` (`arXiv:2601.03831v2`), Section II
  (`\label{eq:T(Y)}`, Eq. (3)), Section III (architecture definitions), and
  Section IV (Examples 1–3 and Fig. 3 `\label{fig:y}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03831

open Matrix SimpleGraph

/-! ### 1. Multiport Network Model: Scattering and Admittance Matrices -/

section MultiportNetwork

variable {N : ℕ}

/-- The standard reference impedance $Z_0 = 50\;\Omega$ of an $N$-port microwave network. -/
def refImpedance : ℂ := 50

/-- Definitional expansion of `refImpedance`. -/
theorem refImpedance_def : refImpedance = (50 : ℂ) := rfl

/-- `refImpedance` is nonzero. -/
theorem refImpedance_ne_zero : refImpedance ≠ 0 := by
  rw [refImpedance_def]
  norm_num

/-- **BD-RIS Scattering Matrix**: for reference impedance $Z_0 \in \mathbb{C}$ and admittance
matrix $\mathbf{Y} \in \mathbb{C}^{N \times N}$, the scattering matrix is
$\boldsymbol{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1} (\mathbf{I} - Z_0 \mathbf{Y})$. -/
noncomputable def scatteringMatrix (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 + Z₀ • Y)⁻¹ * (1 - Z₀ • Y)

/-- Definitional expansion of `scatteringMatrix`. -/
theorem scatteringMatrix_def (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    scatteringMatrix Z₀ Y = (1 + Z₀ • Y)⁻¹ * (1 - Z₀ • Y) := rfl

/-- Expresses `scatteringMatrix Z₀ Y` via `TauCeti`'s `Matrix.cayley`:
`scatteringMatrix Z₀ Y = Matrix.cayley (Complex.I • (Z₀ • Y))`. -/
theorem scatteringMatrix_eq_cayley (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    scatteringMatrix Z₀ Y = Matrix.cayley (Complex.I • (Z₀ • Y)) := by
  have hI : Complex.I • (Complex.I • (Z₀ • Y)) = -(Z₀ • Y) := by
    ext i j
    simp [← mul_assoc]
  rw [scatteringMatrix_def, Matrix.cayley_eq_inv_mul, hI, sub_neg_eq_add, ← sub_eq_add_neg]

/-- At zero admittance $\mathbf{Y} = \mathbf{0}$, the scattering matrix equals the identity matrix
$\mathbf{I}$. -/
@[simp, grind =]
theorem scatteringMatrix_zero (Z₀ : ℂ) :
    scatteringMatrix Z₀ (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  simp [scatteringMatrix]

/-- When $\mathbf{I} + Z_0 \mathbf{Y}$ is nonsingular (`IsUnit (1 + Z₀ • Y).det`), left-multiplying
$\boldsymbol{\Theta}$ by $\mathbf{I} + Z_0 \mathbf{Y}$ recovers $\mathbf{I} - Z_0 \mathbf{Y}$. -/
theorem mul_scatteringMatrix_of_isUnit_det (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnit (1 + Z₀ • Y).det) :
    (1 + Z₀ • Y) * scatteringMatrix Z₀ Y = 1 - Z₀ • Y := by
  rw [scatteringMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 + Z₀ • Y) hU,
    Matrix.one_mul]

/-- The factors $\mathbf{I} + Z_0 \mathbf{Y}$ and $\mathbf{I} - Z_0 \mathbf{Y}$ commute. -/
theorem add_smul_mul_sub_smul_comm (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    (1 + Z₀ • Y) * (1 - Z₀ • Y) = (1 - Z₀ • Y) * (1 + Z₀ • Y) := by
  rw [add_mul, one_mul, mul_sub, mul_one, sub_mul, one_mul, mul_add, mul_one]
  abel

/-- When $\mathbf{I} + Z_0 \mathbf{Y}$ is nonsingular, the two matrix factors
$(\mathbf{I} + Z_0 \mathbf{Y})^{-1}$ and $\mathbf{I} - Z_0 \mathbf{Y}$ commute. -/
theorem scatteringMatrix_eq_sub_mul_inv (Z₀ : ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnit (1 + Z₀ • Y).det) :
    scatteringMatrix Z₀ Y = (1 - Z₀ • Y) * (1 + Z₀ • Y)⁻¹ := by
  rw [scatteringMatrix_def]
  have h1 : (1 + Z₀ • Y) * ((1 + Z₀ • Y)⁻¹ * (1 - Z₀ • Y)) =
      (1 + Z₀ • Y) * ((1 - Z₀ • Y) * (1 + Z₀ • Y)⁻¹) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, ← Matrix.mul_assoc,
      add_smul_mul_sub_smul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
  have h2 := congrArg ((1 + Z₀ • Y)⁻¹ * ·) h1
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU] using h2

/-- If the admittance matrix $\mathbf{Y}$ is symmetric ($\mathbf{Y}^T = \mathbf{Y}$) and
$\mathbf{I} + Z_0 \mathbf{Y}$ is nonsingular, then the scattering matrix $\boldsymbol{\Theta}$ is
symmetric ($\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$). -/
theorem scatteringMatrix_isSymm (Z₀ : ℂ) {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) (hU : IsUnit (1 + Z₀ • Y).det) :
    (scatteringMatrix Z₀ Y).IsSymm := by
  have hplus : (1 + Z₀ • Y).IsSymm := by
    rw [Matrix.IsSymm, transpose_add, transpose_one, transpose_smul, hY.eq]
  have hminus : (1 - Z₀ • Y).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_one, transpose_smul, hY.eq]
  rw [Matrix.IsSymm, scatteringMatrix_def, transpose_mul, transpose_nonsing_inv, hplus.eq,
    hminus.eq, ← scatteringMatrix_eq_sub_mul_inv Z₀ Y hU, scatteringMatrix_def]

/-- **BD-RIS Admittance Matrix**: given ground admittances $Y_{\mathrm{gnd}} : \mathrm{Fin}\,N \to
\mathbb{C}$ ($Y_n$) and pairwise interconnecting admittances $Y_{\mathrm{int}} :
\mathrm{Matrix}\,(\mathrm{Fin}\,N)\,(\mathrm{Fin}\,N)\,\mathbb{C}$ ($Y_{n,m}$), the admittance
matrix $\mathbf{Y} \in \mathbb{C}^{N \times N}$ has entries
$[\mathbf{Y}]_{n,m} = -Y_{n,m}$ for $n \neq m$ and
$[\mathbf{Y}]_{n,n} = Y_n + \sum_{k \neq n} Y_{n,k}$. -/
def admittanceMatrix (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then Y_gnd n + ∑ k ∈ Finset.univ.erase n, Y_int n k else -Y_int n m

/-- Definitional expansion of `admittanceMatrix`. -/
theorem admittanceMatrix_def (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ) :
    admittanceMatrix Y_gnd Y_int =
      Matrix.of fun n m ↦
        if n = m then Y_gnd n + ∑ k ∈ Finset.univ.erase n, Y_int n k else -Y_int n m := rfl

/-- Entrywise evaluation of `admittanceMatrix`. -/
@[simp, grind =]
theorem admittanceMatrix_apply (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ)
    (n m : Fin N) :
    admittanceMatrix Y_gnd Y_int n m =
      if n = m then Y_gnd n + ∑ k ∈ Finset.univ.erase n, Y_int n k else -Y_int n m := rfl

/-- Diagonal entry of `admittanceMatrix`: $[\mathbf{Y}]_{n,n} = Y_n + \sum_{k \neq n} Y_{n,k}$. -/
@[grind =]
theorem admittanceMatrix_apply_self (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ)
    (n : Fin N) :
    admittanceMatrix Y_gnd Y_int n n = Y_gnd n + ∑ k ∈ Finset.univ.erase n, Y_int n k := by
  simp [admittanceMatrix]

/-- Off-diagonal entry of `admittanceMatrix`: for $n \neq m$, $[\mathbf{Y}]_{n,m} = -Y_{n,m}$. -/
theorem admittanceMatrix_apply_of_ne (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ)
    {n m : Fin N} (hnm : n ≠ m) :
    admittanceMatrix Y_gnd Y_int n m = -Y_int n m := by
  simp [admittanceMatrix, hnm]

/-- Off-diagonal vanishing observation: for $n \neq m$, the $(n,m)$-th entry of the admittance
matrix $\mathbf{Y}$ is zero if and only if the interconnecting admittance $Y_{n,m}$ is zero. -/
theorem admittanceMatrix_apply_eq_zero_iff_of_ne (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) {n m : Fin N} (hnm : n ≠ m) :
    admittanceMatrix Y_gnd Y_int n m = 0 ↔ Y_int n m = 0 := by
  rw [admittanceMatrix_apply_of_ne Y_gnd Y_int hnm, neg_eq_zero]

/-- Reciprocity ($Y_{n,m} = Y_{m,n}$, i.e., `Y_int.IsSymm`) implies that the BD-RIS admittance
matrix $\mathbf{Y}$ is symmetric ($\mathbf{Y}^T = \mathbf{Y}$). -/
theorem admittanceMatrix_isSymm (Y_gnd : Fin N → ℂ) {Y_int : Matrix (Fin N) (Fin N) ℂ}
    (hSymm : Y_int.IsSymm) :
    (admittanceMatrix Y_gnd Y_int).IsSymm := by
  ext n m
  simp only [transpose_apply, admittanceMatrix_apply]
  by_cases hnm : m = n
  · subst hnm
    simp
  · have hmn : n ≠ m := Ne.symm hnm
    simp only [hnm, hmn, ↓reduceIte, neg_inj]
    exact congrFun (congrFun hSymm n) m

end MultiportNetwork

/-! ### 2. BD-RIS Circuit Topology Graph and Circuit Complexity -/

section CircuitTopologyGraph

variable {N : ℕ}

/-- **Associated Graph of a BD-RIS**: for a reciprocal interconnecting admittance matrix
$Y_{\mathrm{int}} \in \mathbb{C}^{N \times N}$ (`Y_int.IsSymm`), the circuit topology graph
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$ on $\mathcal{V} = \mathrm{Fin}\,N$ has an edge between
$v_n$ and $v_m$ if and only if $Y_{n,m} \neq 0$ and $n \neq m$. -/
def bdrisGraph (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm) :
    SimpleGraph (Fin N) where
  Adj n m := Y_int n m ≠ 0 ∧ n ≠ m
  symm := ⟨fun n m h ↦ by
    refine ⟨?_, h.2.symm⟩
    have hmn : Y_int m n = Y_int n m := congrFun (congrFun hSymm n) m
    rw [hmn]
    exact h.1⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `bdrisGraph`. -/
theorem bdrisGraph_def (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm) :
    (bdrisGraph Y_int hSymm).Adj = fun n m ↦ Y_int n m ≠ 0 ∧ n ≠ m := rfl

/-- Adjacency characterization for `bdrisGraph`. -/
@[simp, grind =]
theorem bdrisGraph_adj (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm) (n m : Fin N) :
    (bdrisGraph Y_int hSymm).Adj n m ↔ Y_int n m ≠ 0 ∧ n ≠ m := Iff.rfl

/-- Decidable adjacency instance for `bdrisGraph`. -/
noncomputable instance instDecidableRelBdrisGraphAdj (Y_int : Matrix (Fin N) (Fin N) ℂ)
    (hSymm : Y_int.IsSymm) : DecidableRel (bdrisGraph Y_int hSymm).Adj :=
  fun _ _ ↦ Classical.dec _

/-- Vertices $n \neq m$ are adjacent in `bdrisGraph Y_int hSymm` if and only if the $(n,m)$-th
entry of the admittance matrix $\mathbf{Y}$ is nonzero. -/
theorem bdrisGraph_adj_iff_admittanceMatrix_ne_zero (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm) {n m : Fin N} (hnm : n ≠ m) :
    (bdrisGraph Y_int hSymm).Adj n m ↔ admittanceMatrix Y_gnd Y_int n m ≠ 0 := by
  rw [bdrisGraph_adj, admittanceMatrix_apply_of_ne Y_gnd Y_int hnm, neg_ne_zero,
    and_iff_left hnm]

/-- **Circuit Complexity of a BD-RIS Architecture**: the total number of tunable admittance
components in an $N$-element BD-RIS with interconnection graph $G$, equal to the number of
inter-element tunable admittances $|E(G)|$ plus the $N$ tunable admittances to ground. -/
noncomputable def circuitComplexity (G : SimpleGraph (Fin N)) : ℕ :=
  G.edgeSet.ncard + N

/-- Definitional expansion of `circuitComplexity`. -/
theorem circuitComplexity_def (G : SimpleGraph (Fin N)) :
    circuitComplexity G = G.edgeSet.ncard + N := rfl

/-- `circuitComplexity` expressed via `G.edgeFinset.card`. -/
theorem circuitComplexity_eq_card_edgeFinset_add (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    circuitComplexity G = G.edgeFinset.card + N := by
  rw [circuitComplexity_def, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Monotonicity of circuit complexity with respect to subgraph inclusion $G_1 \le G_2$. -/
theorem circuitComplexity_mono {G₁ G₂ : SimpleGraph (Fin N)} (h : G₁ ≤ G₂) :
    circuitComplexity G₁ ≤ circuitComplexity G₂ := by
  rw [circuitComplexity_def, circuitComplexity_def]
  exact Nat.add_le_add_right (Set.ncard_le_ncard (edgeSet_mono h) (Set.toFinite _)) N

end CircuitTopologyGraph

/-! ### 3. Existing and Maximal-Planar BD-RIS Architecture Graph Families -/

section Architectures

/-- **Single-Connected RIS Graph**: conventional diagonal RIS with no inter-element admittances
($\mathcal{E} = \emptyset$). -/
def singleConnectedGraph (N : ℕ) : SimpleGraph (Fin N) := ⊥

/-- Definitional expansion of `singleConnectedGraph`. -/
theorem singleConnectedGraph_def (N : ℕ) : singleConnectedGraph N = ⊥ := rfl

/-- No two elements are adjacent in `singleConnectedGraph N`. -/
@[simp]
theorem singleConnectedGraph_adj (N : ℕ) (u v : Fin N) :
    ¬ (singleConnectedGraph N).Adj u v :=
  (bot_adj u v).mp

/-- Decidable adjacency instance for `singleConnectedGraph N`. -/
instance instDecidableRelSingleConnectedGraphAdj (N : ℕ) :
    DecidableRel (singleConnectedGraph N).Adj :=
  fun u v ↦ isFalse (singleConnectedGraph_adj N u v)

/-- **Fully-Connected RIS Graph**: all pairs of distinct RIS elements are interconnected
($\mathcal{G} = K_N$). -/
def fullyConnectedGraph (N : ℕ) : SimpleGraph (Fin N) := completeGraph (Fin N)

/-- Definitional expansion of `fullyConnectedGraph`. -/
theorem fullyConnectedGraph_def (N : ℕ) : fullyConnectedGraph N = completeGraph (Fin N) := rfl

/-- Distinct elements are always adjacent in `fullyConnectedGraph N`. -/
@[simp, grind =]
theorem fullyConnectedGraph_adj (N : ℕ) (u v : Fin N) :
    (fullyConnectedGraph N).Adj u v ↔ u ≠ v := Iff.rfl

/-- Decidable adjacency instance for `fullyConnectedGraph N`. -/
instance instDecidableRelFullyConnectedGraphAdj (N : ℕ) :
    DecidableRel (fullyConnectedGraph N).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (fullyConnectedGraph_adj N u v).symm

/-- Every architecture graph on `Fin N` contains `singleConnectedGraph N`. -/
theorem singleConnectedGraph_le {N : ℕ} (G : SimpleGraph (Fin N)) :
    singleConnectedGraph N ≤ G :=
  bot_le

/-- Every architecture graph on `Fin N` is a spanning subgraph of `fullyConnectedGraph N`. -/
theorem le_fullyConnectedGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    G ≤ fullyConnectedGraph N := by
  rw [fullyConnectedGraph_def, completeGraph_eq_top]
  exact le_top

/-- **Group-Connected RIS Graph**: for group size $N_G$, the $N$ RIS elements are partitioned into
groups of size $N_G$ by quotient index `u.val / N_G` (guarded by $0 < N_G$ so $N_G = 0$ has no
edges), and two distinct elements are interconnected if and only if they belong to the same
group. -/
def groupConnectedGraph (N_G N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ 0 < N_G ∧ u.val / N_G = v.val / N_G
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `groupConnectedGraph`. -/
theorem groupConnectedGraph_def (N_G N : ℕ) :
    (groupConnectedGraph N_G N).Adj =
      fun u v : Fin N ↦ u ≠ v ∧ 0 < N_G ∧ u.val / N_G = v.val / N_G := rfl

/-- Adjacency characterization for `groupConnectedGraph N_G N`. -/
@[simp, grind =]
theorem groupConnectedGraph_adj (N_G N : ℕ) (u v : Fin N) :
    (groupConnectedGraph N_G N).Adj u v ↔ u ≠ v ∧ 0 < N_G ∧ u.val / N_G = v.val / N_G := Iff.rfl

/-- Decidable adjacency instance for `groupConnectedGraph N_G N`. -/
instance instDecidableRelGroupConnectedGraphAdj (N_G N : ℕ) :
    DecidableRel (groupConnectedGraph N_G N).Adj :=
  fun u v ↦ by rw [groupConnectedGraph_adj]; infer_instance

/-- A group-connected RIS with group size $N_G = 1$ coincides with the single-connected RIS. -/
@[simp]
theorem groupConnectedGraph_one (N : ℕ) :
    groupConnectedGraph 1 N = singleConnectedGraph N := by
  ext u v
  simp only [groupConnectedGraph_adj, Nat.div_one, singleConnectedGraph_def, bot_adj, iff_false,
    not_and]
  intro huv _ hval
  exact huv (Fin.ext hval)

/-- When $N \le N_G$, a group-connected RIS with group size $N_G$ coincides with the
fully-connected RIS on $N$ elements. -/
theorem groupConnectedGraph_eq_fullyConnectedGraph_of_le {N_G N : ℕ} (h : N ≤ N_G) :
    groupConnectedGraph N_G N = fullyConnectedGraph N := by
  ext u v
  simp only [groupConnectedGraph_adj, fullyConnectedGraph_adj]
  refine ⟨fun h' ↦ h'.1, fun huv ↦ ⟨huv, by have := u.isLt; omega, ?_⟩⟩
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le u.isLt h), Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt h)]

/-- **$Q$-Stem-Connected RIS Graph**: the first $Q$ elements (central vertices, index $< Q$) are
interconnected with all other elements. -/
def stemConnectedGraph (Q N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ (u.val < Q ∨ v.val < Q)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `stemConnectedGraph`. -/
theorem stemConnectedGraph_def (Q N : ℕ) :
    (stemConnectedGraph Q N).Adj = fun u v : Fin N ↦ u ≠ v ∧ (u.val < Q ∨ v.val < Q) := rfl

/-- Adjacency characterization for `stemConnectedGraph Q N`. -/
@[simp, grind =]
theorem stemConnectedGraph_adj (Q N : ℕ) (u v : Fin N) :
    (stemConnectedGraph Q N).Adj u v ↔ u ≠ v ∧ (u.val < Q ∨ v.val < Q) := Iff.rfl

/-- Decidable adjacency instance for `stemConnectedGraph Q N`. -/
instance instDecidableRelStemConnectedGraphAdj (Q N : ℕ) :
    DecidableRel (stemConnectedGraph Q N).Adj :=
  fun u v ↦ by rw [stemConnectedGraph_adj]; infer_instance

/-- Monotonicity of `stemConnectedGraph Q N` in the stem width $Q$. -/
theorem stemConnectedGraph_mono {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) (N : ℕ) :
    stemConnectedGraph Q₁ N ≤ stemConnectedGraph Q₂ N := by
  intro u v ⟨hne, hor⟩
  exact ⟨hne, hor.imp (fun h ↦ lt_of_lt_of_le h hQ) (fun h ↦ lt_of_lt_of_le h hQ)⟩

/-- For $Q = 0$, `stemConnectedGraph 0 N` coincides with `singleConnectedGraph N`. -/
@[simp]
theorem stemConnectedGraph_zero (N : ℕ) :
    stemConnectedGraph 0 N = singleConnectedGraph N := by
  ext u v
  simp [stemConnectedGraph_adj, singleConnectedGraph_def]

/-- **$Q$-Band-Connected RIS Graph**: distinct elements $n$ and $m$ are interconnected if and only
if $|n - m| \le Q$ (expressed as `u.val ≤ v.val + Q ∧ v.val ≤ u.val + Q`). -/
def bandConnectedGraph (Q N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ u.val ≤ v.val + Q ∧ v.val ≤ u.val + Q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `bandConnectedGraph`. -/
theorem bandConnectedGraph_def (Q N : ℕ) :
    (bandConnectedGraph Q N).Adj =
      fun u v : Fin N ↦ u ≠ v ∧ u.val ≤ v.val + Q ∧ v.val ≤ u.val + Q := rfl

/-- Adjacency characterization for `bandConnectedGraph Q N`. -/
@[simp, grind =]
theorem bandConnectedGraph_adj (Q N : ℕ) (u v : Fin N) :
    (bandConnectedGraph Q N).Adj u v ↔ u ≠ v ∧ u.val ≤ v.val + Q ∧ v.val ≤ u.val + Q := Iff.rfl

/-- Absolute-value characterization of adjacency in `bandConnectedGraph Q N`:
$(v_n, v_m) \in \mathcal{E} \iff n \neq m \land |n - m| \le Q$. -/
theorem bandConnectedGraph_adj_iff_abs_sub_le (Q N : ℕ) (u v : Fin N) :
    (bandConnectedGraph Q N).Adj u v ↔
      u ≠ v ∧ |(u.val : ℤ) - (v.val : ℤ)| ≤ (Q : ℤ) := by
  rw [bandConnectedGraph_adj, abs_le]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- Decidable adjacency instance for `bandConnectedGraph Q N`. -/
instance instDecidableRelBandConnectedGraphAdj (Q N : ℕ) :
    DecidableRel (bandConnectedGraph Q N).Adj :=
  fun u v ↦ by rw [bandConnectedGraph_adj]; infer_instance

/-- Monotonicity of `bandConnectedGraph Q N` in the bandwidth $Q$. -/
theorem bandConnectedGraph_mono {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) (N : ℕ) :
    bandConnectedGraph Q₁ N ≤ bandConnectedGraph Q₂ N := by
  intro u v ⟨hne, h1, h2⟩
  exact ⟨hne, by omega, by omega⟩

/-- For $Q = 0$, `bandConnectedGraph 0 N` coincides with `singleConnectedGraph N`. -/
@[simp]
theorem bandConnectedGraph_zero (N : ℕ) :
    bandConnectedGraph 0 N = singleConnectedGraph N := by
  ext u v
  simp only [bandConnectedGraph_adj, add_zero, singleConnectedGraph_def, bot_adj, iff_false,
    not_and]
  intro huv h1 h2
  exact huv (Fin.ext (le_antisymm h1 h2))

/-- When $N \le Q + 1$, `bandConnectedGraph Q N` coincides with `fullyConnectedGraph N`. -/
theorem bandConnectedGraph_eq_fullyConnectedGraph_of_le {Q N : ℕ} (h : N ≤ Q + 1) :
    bandConnectedGraph Q N = fullyConnectedGraph N := by
  ext u v
  simp only [bandConnectedGraph_adj, fullyConnectedGraph_adj]
  have hu := u.isLt
  have hv := v.isLt
  exact ⟨fun h' ↦ h'.1, fun huv ↦ ⟨huv, by omega, by omega⟩⟩

/-- **Example 1 of Maximal-Planar-Connected RIS ($3$-Band-Connected RIS)**: elements $n \neq m$ are
interconnected if and only if $|n - m| \le 3$. -/
def example1Graph (N : ℕ) : SimpleGraph (Fin N) :=
  bandConnectedGraph 3 N

/-- Definitional expansion of `example1Graph`. -/
theorem example1Graph_def (N : ℕ) : example1Graph N = bandConnectedGraph 3 N := rfl

/-- Adjacency characterization for `example1Graph N`. -/
@[simp, grind =]
theorem example1Graph_adj (N : ℕ) (u v : Fin N) :
    (example1Graph N).Adj u v ↔ u ≠ v ∧ u.val ≤ v.val + 3 ∧ v.val ≤ u.val + 3 := Iff.rfl

/-- Decidable adjacency instance for `example1Graph N`. -/
instance instDecidableRelExample1GraphAdj (N : ℕ) :
    DecidableRel (example1Graph N).Adj :=
  inferInstanceAs (DecidableRel (bandConnectedGraph 3 N).Adj)

/-- **Example 2 of Maximal-Planar-Connected RIS**: one central element (element $0$) is
interconnected to all other elements, and elements $n \neq m$ are additionally interconnected if
$|n - m| \le 2$. -/
def example2Graph (N : ℕ) : SimpleGraph (Fin N) :=
  stemConnectedGraph 1 N ⊔ bandConnectedGraph 2 N

/-- Definitional expansion of `example2Graph`. -/
theorem example2Graph_def (N : ℕ) :
    example2Graph N = stemConnectedGraph 1 N ⊔ bandConnectedGraph 2 N := rfl

/-- Adjacency characterization for `example2Graph N`. -/
@[simp, grind =]
theorem example2Graph_adj (N : ℕ) (u v : Fin N) :
    (example2Graph N).Adj u v ↔
      u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val ≤ v.val + 2 ∧ v.val ≤ u.val + 2)) := by
  simp only [example2Graph_def, sup_adj, stemConnectedGraph_adj, bandConnectedGraph_adj]
  omega

/-- Decidable adjacency instance for `example2Graph N`. -/
instance instDecidableRelExample2GraphAdj (N : ℕ) :
    DecidableRel (example2Graph N).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val ≤ v.val + 2 ∧ v.val ≤ u.val + 2)))
    (example2Graph_adj N u v).symm

/-- **Example 3 of Maximal-Planar-Connected RIS**: two central elements (elements $0$ and $1$) are
interconnected to all other elements, and elements $n \neq m$ are additionally interconnected if
$|n - m| = 1$. -/
def example3Graph (N : ℕ) : SimpleGraph (Fin N) :=
  stemConnectedGraph 2 N ⊔ bandConnectedGraph 1 N

/-- Definitional expansion of `example3Graph`. -/
theorem example3Graph_def (N : ℕ) :
    example3Graph N = stemConnectedGraph 2 N ⊔ bandConnectedGraph 1 N := rfl

/-- Adjacency characterization for `example3Graph N`. -/
@[simp, grind =]
theorem example3Graph_adj (N : ℕ) (u v : Fin N) :
    (example3Graph N).Adj u v ↔
      u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1)) := by
  simp only [example3Graph_def, sup_adj, stemConnectedGraph_adj, bandConnectedGraph_adj]
  tauto

/-- Decidable adjacency instance for `example3Graph N`. -/
instance instDecidableRelExample3GraphAdj (N : ℕ) :
    DecidableRel (example3Graph N).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1)))
    (example3Graph_adj N u v).symm

/-- **Figure 3(a) Sparsity Pattern (Heptadiagonal Admittance Matrix of Example 1)**: for any
admittance matrix $\mathbf{Y}$ whose associated BD-RIS graph is `example1Graph N`, every entry
with $|n - m| > 3$ vanishes ($[\mathbf{Y}]_{n,m} = 0$). -/
theorem admittanceMatrix_eq_zero_of_example1Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example1Graph N) {n m : Fin N}
    (hband : 3 < |(n.val : ℤ) - (m.val : ℤ)|) :
    admittanceMatrix Y_gnd Y_int n m = 0 := by
  have hnm : n ≠ m := by
    intro h
    subst h
    simp at hband
  rw [admittanceMatrix_apply_eq_zero_iff_of_ne Y_gnd Y_int hnm]
  by_contra hne
  have hadj : (example1Graph N).Adj n m := by
    rw [← hG, bdrisGraph_adj]
    exact ⟨hne, hnm⟩
  rw [example1Graph_adj] at hadj
  rcases lt_abs.mp hband with hlt | hlt <;> omega

/-- **Figure 3(b) Sparsity Pattern (Admittance Matrix of Example 2)**: for any admittance matrix
$\mathbf{Y}$ whose associated BD-RIS graph is `example2Graph N`, every off-diagonal entry outside
the first row/column (`0 < n.val`, `0 < m.val`) and outside the two nearest upper/lower diagonals
($|n - m| > 2$) vanishes. -/
theorem admittanceMatrix_eq_zero_of_example2Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example2Graph N) {n m : Fin N}
    (hn : 0 < n.val) (hm : 0 < m.val) (hband : 2 < |(n.val : ℤ) - (m.val : ℤ)|) :
    admittanceMatrix Y_gnd Y_int n m = 0 := by
  have hnm : n ≠ m := by
    intro h
    subst h
    simp at hband
  rw [admittanceMatrix_apply_eq_zero_iff_of_ne Y_gnd Y_int hnm]
  by_contra hne
  have hadj : (example2Graph N).Adj n m := by
    rw [← hG, bdrisGraph_adj]
    exact ⟨hne, hnm⟩
  rw [example2Graph_adj] at hadj
  rcases lt_abs.mp hband with hlt | hlt <;> omega

/-- **Figure 3(c) Sparsity Pattern (Admittance Matrix of Example 3)**: for any admittance matrix
$\mathbf{Y}$ whose associated BD-RIS graph is `example3Graph N`, every off-diagonal entry outside
the first two rows/columns (`2 ≤ n.val`, `2 ≤ m.val`) and outside the first upper/lower diagonal
($|n - m| > 1$) vanishes. -/
theorem admittanceMatrix_eq_zero_of_example3Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example3Graph N) {n m : Fin N}
    (hn : 2 ≤ n.val) (hm : 2 ≤ m.val) (hband : 1 < |(n.val : ℤ) - (m.val : ℤ)|) :
    admittanceMatrix Y_gnd Y_int n m = 0 := by
  have hnm : n ≠ m := by
    intro h
    subst h
    simp at hband
  rw [admittanceMatrix_apply_eq_zero_iff_of_ne Y_gnd Y_int hnm]
  by_contra hne
  have hadj : (example3Graph N).Adj n m := by
    rw [← hG, bdrisGraph_adj]
    exact ⟨hne, hnm⟩
  rw [example3Graph_adj] at hadj
  rcases lt_abs.mp hband with hlt | hlt <;> omega

/-- For $N \le 4$, `example1Graph N` coincides with `completeGraph (Fin N)`. -/
theorem example1Graph_eq_completeGraph_of_le_four {N : ℕ} (hN : N ≤ 4) :
    example1Graph N = completeGraph (Fin N) := by
  rw [example1Graph_def, bandConnectedGraph_eq_fullyConnectedGraph_of_le (by omega),
    fullyConnectedGraph_def]

/-- For $N \le 3$, `example2Graph N` coincides with `completeGraph (Fin N)`. -/
theorem example2Graph_eq_completeGraph_of_le_three {N : ℕ} (hN : N ≤ 3) :
    example2Graph N = completeGraph (Fin N) := by
  ext u v
  simp only [example2Graph_adj, completeGraph_eq_top, top_adj, ne_eq]
  have hu := u.isLt
  have hv := v.isLt
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩⟩

/-- For $N \le 3$, `example3Graph N` coincides with `completeGraph (Fin N)`. -/
theorem example3Graph_eq_completeGraph_of_le_three {N : ℕ} (hN : N ≤ 3) :
    example3Graph N = completeGraph (Fin N) := by
  ext u v
  simp only [example3Graph_adj, completeGraph_eq_top, top_adj, ne_eq]
  have hu := u.isLt
  have hv := v.isLt
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  by_cases h1 : u.val < 2
  · exact Or.inl h1
  · by_cases h2 : v.val < 2
    · exact Or.inr (Or.inl h2)
    · exact absurd (Fin.ext (by omega)) h

/-- **Figure 3(a) Full Off-Diagonal Sparsity Characterization (Example 1)**: for $n \neq m$ and
`bdrisGraph Y_int hSymm = example1Graph N`, $[\mathbf{Y}]_{n,m} \neq 0 \iff |n - m| \le 3$. -/
theorem admittanceMatrix_ne_zero_iff_of_example1Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example1Graph N) {n m : Fin N} (hnm : n ≠ m) :
    admittanceMatrix Y_gnd Y_int n m ≠ 0 ↔ |(n.val : ℤ) - (m.val : ℤ)| ≤ 3 := by
  rw [← bdrisGraph_adj_iff_admittanceMatrix_ne_zero Y_gnd Y_int hSymm hnm, hG, example1Graph_def,
    bandConnectedGraph_adj_iff_abs_sub_le]
  exact and_iff_right hnm

/-- **Figure 3(b) Full Off-Diagonal Sparsity Characterization (Example 2)**: for $n \neq m$ and
`bdrisGraph Y_int hSymm = example2Graph N`, $[\mathbf{Y}]_{n,m} \neq 0$ if and only if
$n = 0 \lor m = 0 \lor |n - m| \le 2$. -/
theorem admittanceMatrix_ne_zero_iff_of_example2Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example2Graph N) {n m : Fin N} (hnm : n ≠ m) :
    admittanceMatrix Y_gnd Y_int n m ≠ 0 ↔
      n.val = 0 ∨ m.val = 0 ∨ |(n.val : ℤ) - (m.val : ℤ)| ≤ 2 := by
  rw [← bdrisGraph_adj_iff_admittanceMatrix_ne_zero Y_gnd Y_int hSymm hnm, hG, example2Graph_adj]
  rw [and_iff_right hnm, abs_le]
  omega

/-- **Figure 3(c) Full Off-Diagonal Sparsity Characterization (Example 3)**: for $n \neq m$ and
`bdrisGraph Y_int hSymm = example3Graph N`, $[\mathbf{Y}]_{n,m} \neq 0$ if and only if
$n < 2 \lor m < 2 \lor |n - m| \le 1$. -/
theorem admittanceMatrix_ne_zero_iff_of_example3Graph {N : ℕ} (Y_gnd : Fin N → ℂ)
    (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hSymm = example3Graph N) {n m : Fin N} (hnm : n ≠ m) :
    admittanceMatrix Y_gnd Y_int n m ≠ 0 ↔
      n.val < 2 ∨ m.val < 2 ∨ |(n.val : ℤ) - (m.val : ℤ)| ≤ 1 := by
  rw [← bdrisGraph_adj_iff_admittanceMatrix_ne_zero Y_gnd Y_int hSymm hnm, hG, example3Graph_adj]
  rw [and_iff_right hnm, abs_le]
  omega

end Architectures

end Papers.arxiv_2601_03831
