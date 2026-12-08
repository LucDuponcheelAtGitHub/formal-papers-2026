module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.Ring

/-!
# Difference Vectors, Shift Operators, and Diagonal Projections

Formalization under standard Lean axioms of Section 5.0–5.1, the twin-power inner-product
identity from Section 5.3, and the diagonal projection `diagProj` (`\Pi`) for Section 5.2 of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Configuration basis & shift operator**: `tokenBasisVec` (`e_P`), `tokenShiftOp`
  (`T_G = A_{F_2(G)} + 2I`), `dotProduct_tokenShiftOp`, `isoPermVec` (`\phi`),
  `isoPermVec_dotProduct`, `isoPermVec_tokenShiftOp`, `isoPermVec_tokenShiftOp_pow`.
- **Difference vectors & twin invariance (`\label{lem:difference-vectors}`,
  `\eqref{eq:root-difference}`)**: `diffVec` (`d_x`), `sumVec` (`s_x`), `diffAdj` (`\Delta_x`),
  `deletedShiftMat` (`B`), `remVec` (`r_x`), `diffSubspace` (`W^-_{a, b}`),
  `tokenShiftOp_diffVec`, `remVec_dotProduct_diffVec`, `remVec_dotProduct_self`,
  `twin_iff_remVec_eq_zero`, `twin_iff_diffSubspace_invariant`,
  `tokenShiftOp_pow_diffVec_dotProduct`.
- **Diagonal projection**: `diagProj` (`\Pi`), `diagProj_dotProduct`, `diagProj_symm`,
  `diagProj_idem`, `sub_diagProj_dotProduct_of_mem_span`, `isoPermVec_diagProj_of_pair_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Matrix

/-! ### 1. Configuration Basis, Two-Token Shift Operator, and Intertwining -/

section TokenShiftOperator

variable {V W : Type*}

/-- Standard basis vector `e_P` on `{s : Finset V // s.card = 2} → ℝ`, taking value `1` at `P`
and `0` elsewhere. -/
noncomputable def tokenBasisVec (P : {s : Finset V // s.card = 2}) :
    {s : Finset V // s.card = 2} → ℝ :=
  fun Q ↦ let _ := Classical.propDecidable; if Q = P then 1 else 0

/-- Definitional unfolding of `tokenBasisVec`. -/
theorem tokenBasisVec_def (P : {s : Finset V // s.card = 2}) :
    tokenBasisVec P = fun Q ↦ let _ := Classical.propDecidable; if Q = P then 1 else 0 := by
  rfl

@[simp, grind =]
theorem tokenBasisVec_apply_self (P : {s : Finset V // s.card = 2}) :
    tokenBasisVec P P = 1 := by
  classical simp [tokenBasisVec]

@[simp, grind =]
theorem tokenBasisVec_apply_ne {P Q : {s : Finset V // s.card = 2}} (h : Q ≠ P) :
    tokenBasisVec P Q = 0 := by
  classical simp [tokenBasisVec, h]

/-- Pointwise conditional evaluation of `tokenBasisVec` with a decidable equality instance. -/
theorem tokenBasisVec_apply_ite [DecidableEq {s : Finset V // s.card = 2}]
    (P Q : {s : Finset V // s.card = 2}) :
    tokenBasisVec P Q = if Q = P then 1 else 0 := by
  by_cases h : Q = P <;> simp [h]

@[simp]
theorem dotProduct_tokenBasisVec [Fintype {s : Finset V // s.card = 2}]
    (u : {s : Finset V // s.card = 2} → ℝ) (P : {s : Finset V // s.card = 2}) :
    u ⬝ᵥ tokenBasisVec P = u P := by
  classical
  simp only [dotProduct]
  rw [Finset.sum_eq_single P (fun Q _ hQ ↦ by simp [hQ]) (fun h ↦ (h (Finset.mem_univ P)).elim)]
  simp

@[simp]
theorem tokenBasisVec_dotProduct [Fintype {s : Finset V // s.card = 2}]
    (P : {s : Finset V // s.card = 2}) (u : {s : Finset V // s.card = 2} → ℝ) :
    tokenBasisVec P ⬝ᵥ u = u P := by
  rw [dotProduct_comm, dotProduct_tokenBasisVec]

/-- Orthonormality of the configuration basis `(e_P)`. -/
theorem tokenBasisVec_dotProduct_tokenBasisVec [Fintype {s : Finset V // s.card = 2}]
    [DecidableEq V] (P Q : {s : Finset V // s.card = 2}) :
    tokenBasisVec P ⬝ᵥ tokenBasisVec Q = if P = Q then 1 else 0 := by
  rw [dotProduct_tokenBasisVec, tokenBasisVec_apply_ite]
  simp [eq_comm]

private lemma finite_tokenPair [Finite V] : Finite {s : Finset V // s.card = 2} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact inferInstance

private lemma finsum_token_add_distrib [Finite V]
    (f g : {s : Finset V // s.card = 2} → ℝ) :
    ∑ᶠ Q, (f Q + g Q) = (∑ᶠ Q, f Q) + ∑ᶠ Q, g Q := by
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

private lemma finsum_token_smul [Finite V] (c : ℝ)
    (f : {s : Finset V // s.card = 2} → ℝ) :
    ∑ᶠ Q, c * f Q = c * ∑ᶠ Q, f Q := by
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  exact (smul_finsum' c (Set.toFinite _)).symm

/-- The shifted adjacency operator `T_G = A_{F_2(G)} + 2I` on `{s : Finset V // s.card = 2} → ℝ`.
-/
noncomputable def tokenShiftOp (G : SimpleGraph V) [Finite V] :
    ({s : Finset V // s.card = 2} → ℝ) →ₗ[ℝ] ({s : Finset V // s.card = 2} → ℝ) where
  toFun u P :=
    (∑ᶠ Q : {s : Finset V // s.card = 2},
      let _ := Classical.propDecidable; if G.twoTokenGraph.Adj P Q then u Q else 0) + 2 * u P
  map_add' u v := by
    ext P; simp only [Pi.add_apply]
    have hsplit : (fun Q ↦ let _ := Classical.propDecidable;
        if G.twoTokenGraph.Adj P Q then u Q + v Q else 0) =
        fun Q ↦ (let _ := Classical.propDecidable; if G.twoTokenGraph.Adj P Q then u Q else 0) +
          (let _ := Classical.propDecidable; if G.twoTokenGraph.Adj P Q then v Q else 0) := by
      ext Q; classical split_ifs <;> simp
    rw [hsplit, finsum_token_add_distrib]; ring
  map_smul' c u := by
    ext P; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsplit : (fun Q ↦ let _ := Classical.propDecidable;
        if G.twoTokenGraph.Adj P Q then c * u Q else 0) =
        fun Q ↦ c * (let _ := Classical.propDecidable;
          if G.twoTokenGraph.Adj P Q then u Q else 0) := by
      ext Q; classical split_ifs <;> simp
    rw [hsplit, finsum_token_smul]; ring

/-- Definitional `finsum` evaluation of `tokenShiftOp`. -/
theorem tokenShiftOp_apply_finsum (G : SimpleGraph V) [Finite V]
    (u : {s : Finset V // s.card = 2} → ℝ) (P : {s : Finset V // s.card = 2}) :
    (tokenShiftOp G u) P =
      (∑ᶠ Q : {s : Finset V // s.card = 2},
        let _ := Classical.propDecidable; if G.twoTokenGraph.Adj P Q then u Q else 0) +
        2 * u P := by
  rfl

/-- Pointwise formula `(T_G u)(P) = ∑_{Q ∈ N_{F_2(G)}(P)} u(Q) + 2 u(P)`. -/
@[simp]
theorem tokenShiftOp_apply (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] [DecidableRel G.twoTokenGraph.Adj]
    (u : {s : Finset V // s.card = 2} → ℝ) (P : {s : Finset V // s.card = 2}) :
    (tokenShiftOp G u) P = (∑ Q ∈ G.twoTokenGraph.neighborFinset P, u Q) + 2 * u P := by
  rw [tokenShiftOp_apply_finsum, finsum_eq_sum_of_fintype]
  congr 1
  have hset : Finset.univ.filter (G.twoTokenGraph.Adj P) = G.twoTokenGraph.neighborFinset P := by
    ext Q; simp [mem_neighborFinset]
  rw [← hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases h : G.twoTokenGraph.Adj P Q <;> simp [h]

/-- Matrix representation `T_G u = A_{F_2(G)} u + 2 u`. -/
theorem tokenShiftOp_eq_adjMatrix_mulVec (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] [DecidableRel G.twoTokenGraph.Adj]
    (u : {s : Finset V // s.card = 2} → ℝ) :
    tokenShiftOp G u = G.twoTokenGraph.adjMatrix ℝ *ᵥ u + (2 : ℝ) • u := by
  ext P; simp [tokenShiftOp_apply]

/-- Symmetry of `tokenShiftOp G`: `u ⬝ᵥ T_G v = T_G u ⬝ᵥ v`. -/
theorem dotProduct_tokenShiftOp (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}]
    (u v : {s : Finset V // s.card = 2} → ℝ) :
    u ⬝ᵥ tokenShiftOp G v = tokenShiftOp G u ⬝ᵥ v := by
  classical
  rw [tokenShiftOp_eq_adjMatrix_mulVec, tokenShiftOp_eq_adjMatrix_mulVec]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix]

/-- Symmetry of iterated powers `tokenShiftOp G ^ k`. -/
theorem dotProduct_tokenShiftOp_pow (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] (k : ℕ)
    (u v : {s : Finset V // s.card = 2} → ℝ) :
    u ⬝ᵥ (tokenShiftOp G ^ k) v = (tokenShiftOp G ^ k) u ⬝ᵥ v := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [dotProduct_tokenShiftOp, ih, ← mul_apply_eq_comp, ← pow_succ]

@[simp]
theorem tokenShiftOp_tokenBasisVec_apply_self (G : SimpleGraph V) [Finite V]
    (R : {s : Finset V // s.card = 2}) :
    (tokenShiftOp G (tokenBasisVec R)) R = 2 := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  rw [tokenShiftOp_apply]
  have h0 : ∑ Q ∈ G.twoTokenGraph.neighborFinset R, tokenBasisVec R Q = 0 :=
    Finset.sum_eq_zero fun Q hQ ↦
      tokenBasisVec_apply_ne (G.twoTokenGraph.ne_of_adj ((mem_neighborFinset _ _ _).mp hQ)).symm
  simp [h0]

@[simp]
theorem tokenShiftOp_tokenBasisVec_apply_of_adj (G : SimpleGraph V) [Finite V]
    {P R : {s : Finset V // s.card = 2}} (h : G.twoTokenGraph.Adj P R) :
    (tokenShiftOp G (tokenBasisVec R)) P = 1 := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  rw [tokenShiftOp_apply]
  have hsum : ∑ Q ∈ G.twoTokenGraph.neighborFinset P, tokenBasisVec R Q = 1 := by
    rw [Finset.sum_eq_single R (fun Q _ hQ ↦ tokenBasisVec_apply_ne hQ)
      (fun hn ↦ (hn ((mem_neighborFinset _ _ _).mpr h)).elim), tokenBasisVec_apply_self]
  simp [hsum, h.ne]

@[simp]
theorem tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj (G : SimpleGraph V) [Finite V]
    {P R : {s : Finset V // s.card = 2}} (hne : P ≠ R) (hn : ¬ G.twoTokenGraph.Adj P R) :
    (tokenShiftOp G (tokenBasisVec R)) P = 0 := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  rw [tokenShiftOp_apply]
  have h0 : ∑ Q ∈ G.twoTokenGraph.neighborFinset P, tokenBasisVec R Q = 0 :=
    Finset.sum_eq_zero fun Q hQ ↦ tokenBasisVec_apply_ne (fun heq ↦ hn (heq ▸
      ((mem_neighborFinset _ _ _).mp hQ)))
  simp [h0, hne]

/-- Conditional evaluation of `(tokenShiftOp G (tokenBasisVec R)) P`. -/
theorem tokenShiftOp_tokenBasisVec_apply (G : SimpleGraph V) [Finite V]
    [DecidableRel G.twoTokenGraph.Adj] [DecidableEq {s : Finset V // s.card = 2}]
    (P R : {s : Finset V // s.card = 2}) :
    (tokenShiftOp G (tokenBasisVec R)) P =
      (if G.twoTokenGraph.Adj P R then (1 : ℝ) else 0) + (if P = R then 2 else 0) := by
  by_cases hPR : P = R
  · subst hPR; simp
  · by_cases hadj : G.twoTokenGraph.Adj P R
    · simp [hadj, hPR]
    · simp [hadj, hPR]

/-- Linear permutation operator `φ(e_P) = e_{φ(P)}` induced by an isomorphism
`φ : G.twoTokenGraph ≃g H.twoTokenGraph`. -/
def isoPermVec {G : SimpleGraph V} {H : SimpleGraph W} (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (u : {s : Finset V // s.card = 2} → ℝ) : {s : Finset W // s.card = 2} → ℝ :=
  fun Q ↦ u (φ.symm Q)

/-- Definitional unfolding of `isoPermVec`. -/
theorem isoPermVec_def {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) :
    isoPermVec φ = fun u Q ↦ u (φ.symm Q) := by rfl

@[simp, grind =]
theorem isoPermVec_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (u : {s : Finset V // s.card = 2} → ℝ)
    (Q : {s : Finset W // s.card = 2}) :
    isoPermVec φ u Q = u (φ.symm Q) := by rfl

@[simp]
theorem isoPermVec_add {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (u v : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (u + v) = isoPermVec φ u + isoPermVec φ v := by rfl

@[simp]
theorem isoPermVec_sub {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (u v : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (u - v) = isoPermVec φ u - isoPermVec φ v := by rfl

@[simp]
theorem isoPermVec_smul {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (c : ℝ) (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (c • u) = c • isoPermVec φ u := by rfl

@[simp]
theorem isoPermVec_tokenBasisVec {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (P : {s : Finset V // s.card = 2}) :
    isoPermVec φ (tokenBasisVec P) = tokenBasisVec (φ P) := by
  ext Q; by_cases h : Q = φ P
  · subst h; simp
  · have h' : φ.symm Q ≠ P := fun heq ↦ h (φ.symm_apply_eq.mp heq)
    simp [h, h']

/-- Orthogonality of `isoPermVec φ`: `φ u ⬝ᵥ φ v = u ⬝ᵥ v`. -/
theorem isoPermVec_dotProduct {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype {s : Finset V // s.card = 2}] [Fintype {s : Finset W // s.card = 2}]
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (u v : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ u ⬝ᵥ isoPermVec φ v = u ⬝ᵥ v := by
  change u ∘ φ.symm ⬝ᵥ v ∘ φ.symm = u ⬝ᵥ v
  exact comp_equiv_dotProduct_comp_equiv u v φ.symm.toEquiv

/-- Intertwining `φ T_G = T_H φ`. -/
theorem isoPermVec_tokenShiftOp {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (tokenShiftOp G u) = tokenShiftOp H (isoPermVec φ u) := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  have : Finite {s : Finset W // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  let _ : Fintype {s : Finset W // s.card = 2} := Fintype.ofFinite _
  ext Q
  simp only [isoPermVec_apply, tokenShiftOp_apply]
  congr 1
  refine Finset.sum_bij (fun R _ ↦ φ R) (fun R hR ↦ ?_) (fun R₁ _ R₂ _ h ↦ φ.injective h)
    (fun S hS ↦ ⟨φ.symm S, ?_, φ.apply_symm_apply S⟩) (fun R _ ↦ by simp)
  · simp only [mem_neighborFinset] at hR ⊢
    exact φ.symm.map_adj_iff.mp (by simpa using hR)
  · simp only [mem_neighborFinset] at hS ⊢
    exact φ.symm.map_adj_iff.mpr hS

/-- Iterated intertwining `φ T_G^k = T_H^k φ`. -/
theorem isoPermVec_tokenShiftOp_pow {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (k : ℕ)
    (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ ((tokenShiftOp G ^ k) u) = (tokenShiftOp H ^ k) (isoPermVec φ u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [isoPermVec_tokenShiftOp, ih]

end TokenShiftOperator

/-! ### 2. Difference Vectors and Twin Invariance (`lem:difference-vectors`) -/

section DifferenceVectors

variable {V : Type*}

/-- First distinguished vertex `a` is distinct from any `x : ↥({a, b} : Set V)ᶜ`. -/
theorem ne_fst_of_mem_compl {a b : V} (x : ↥({a, b} : Set V)ᶜ) : a ≠ x.1 :=
  fun h ↦ x.2 (by simp [h])

/-- Second distinguished vertex `b` is distinct from any `x : ↥({a, b} : Set V)ᶜ`. -/
theorem ne_snd_of_mem_compl {a b : V} (x : ↥({a, b} : Set V)ᶜ) : b ≠ x.1 :=
  fun h ↦ x.2 (by simp [h])

private lemma mem_complPair_of_ne {a b x : V} (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ ({a, b} : Set V)ᶜ := by
  simp [ha, hb]

private lemma tokenPair_fst_ne_snd {a b : V} (hab : a ≠ b) (x y : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair (ne_snd_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hab h1
  · exact ne_fst_of_mem_compl y h1

private lemma tokenPair_fst_ne_self {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact ne_snd_of_mem_compl x h1.symm
  · exact hab h1

private lemma tokenPair_snd_ne_self {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_snd_of_mem_compl x) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact hab h1.symm
  · exact ne_fst_of_mem_compl x h1.symm

private lemma tokenPair_compl_ne_fst {a b : V} {i j y : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) :
    tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair (ne_fst_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact ne_fst_of_mem_compl i h1.symm
  · exact ne_fst_of_mem_compl j h1.symm

private lemma tokenPair_compl_ne_snd {a b : V} {i j y : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) :
    tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair (ne_snd_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact ne_snd_of_mem_compl i h1.symm
  · exact ne_snd_of_mem_compl j h1.symm

private lemma tokenPair_compl_ne_self {a b : V} {i j : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j)
    (hab : a ≠ b) : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ne_fst_of_mem_compl i h1.symm
  · exact ne_snd_of_mem_compl i h1.symm

private lemma tokenPair_fst_inj {a b : V} {x y : ↥({a, b} : Set V)ᶜ}
    (h : tokenPair (ne_fst_of_mem_compl x) = tokenPair (ne_fst_of_mem_compl y)) : x = y := by
  rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact (ne_fst_of_mem_compl y h1).elim

private lemma tokenPair_snd_inj {a b : V} {x y : ↥({a, b} : Set V)ᶜ}
    (h : tokenPair (ne_snd_of_mem_compl x) = tokenPair (ne_snd_of_mem_compl y)) : x = y := by
  rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact (ne_snd_of_mem_compl y h1).elim

private lemma tokenPair_partition {a b : V} (hab : a ≠ b) (P : {s : Finset V // s.card = 2}) :
    P = tokenPair hab ∨
      (∃ i : ↥({a, b} : Set V)ᶜ, P = tokenPair (ne_fst_of_mem_compl i)) ∨
      (∃ i : ↥({a, b} : Set V)ᶜ, P = tokenPair (ne_snd_of_mem_compl i)) ∨
      (∃ (i j : ↥({a, b} : Set V)ᶜ) (hij : i ≠ j),
        P = tokenPair (Subtype.coe_ne_coe.mpr hij)) := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_tokenPair_eq P
  by_cases hpa : p = a
  · subst hpa; by_cases hqb : q = b
    · subst hqb; exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨⟨q, mem_complPair_of_ne hpq.symm hqb⟩, rfl⟩)
  · by_cases hpb : p = b
    · subst hpb; by_cases hqa : q = a
      · subst hqa; exact Or.inl (tokenPair_comm hpq)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨q, mem_complPair_of_ne hqa hpq.symm⟩, rfl⟩))
    · have hp_mem : p ∈ ({a, b} : Set V)ᶜ := mem_complPair_of_ne hpa hpb
      by_cases hqa : q = a
      · subst hqa; exact Or.inr (Or.inl ⟨⟨p, hp_mem⟩, tokenPair_comm hpq⟩)
      · by_cases hqb : q = b
        · subst hqb; exact Or.inr (Or.inr (Or.inl ⟨⟨p, hp_mem⟩, tokenPair_comm hpq⟩))
        · have hq_mem : q ∈ ({a, b} : Set V)ᶜ := mem_complPair_of_ne hqa hqb
          have hij : (⟨p, hp_mem⟩ : ↥({a, b} : Set V)ᶜ) ≠ ⟨q, hq_mem⟩ :=
            fun h ↦ hpq (congrArg Subtype.val h)
          exact Or.inr (Or.inr (Or.inr ⟨⟨p, hp_mem⟩, ⟨q, hq_mem⟩, hij, rfl⟩))

/-- Difference vector `d_x = e_{ax} - e_{bx}` for `x ∈ ↥({a, b} : Set V)ᶜ`. -/
noncomputable def diffVec {a b : V} (_ : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    {s : Finset V // s.card = 2} → ℝ :=
  tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) -
    tokenBasisVec (tokenPair (ne_snd_of_mem_compl x))

/-- Definitional unfolding of `diffVec`. -/
theorem diffVec_def {a b : V} (hab : a ≠ b) :
    diffVec hab = fun x ↦ tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) -
      tokenBasisVec (tokenPair (ne_snd_of_mem_compl x)) := by rfl

@[simp]
theorem diffVec_apply {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ)
    (P : {s : Finset V // s.card = 2}) :
    diffVec hab x P = tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) P -
      tokenBasisVec (tokenPair (ne_snd_of_mem_compl x)) P := by rfl

@[simp]
theorem diffVec_dotProduct [Fintype {s : Finset V // s.card = 2}] {a b : V} (hab : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) (u : {s : Finset V // s.card = 2} → ℝ) :
    diffVec hab x ⬝ᵥ u =
      u (tokenPair (ne_fst_of_mem_compl x)) - u (tokenPair (ne_snd_of_mem_compl x)) := by
  simp [diffVec, sub_dotProduct]

@[simp]
theorem dotProduct_diffVec [Fintype {s : Finset V // s.card = 2}] {a b : V} (hab : a ≠ b)
    (u : {s : Finset V // s.card = 2} → ℝ) (x : ↥({a, b} : Set V)ᶜ) :
    u ⬝ᵥ diffVec hab x =
      u (tokenPair (ne_fst_of_mem_compl x)) - u (tokenPair (ne_snd_of_mem_compl x)) := by
  rw [dotProduct_comm, diffVec_dotProduct]

theorem diffVec_dotProduct_diffVec_self [Fintype {s : Finset V // s.card = 2}]
    {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    diffVec hab x ⬝ᵥ diffVec hab x = 2 := by
  rw [diffVec_dotProduct, diffVec_apply, tokenBasisVec_apply_self,
    tokenBasisVec_apply_ne (tokenPair_fst_ne_snd hab x x),
    diffVec_apply, tokenBasisVec_apply_ne (tokenPair_fst_ne_snd hab x x).symm,
    tokenBasisVec_apply_self]
  norm_num

theorem diffVec_dotProduct_diffVec_ne [Fintype {s : Finset V // s.card = 2}]
    {a b : V} (hab : a ≠ b) {x y : ↥({a, b} : Set V)ᶜ} (hxy : x ≠ y) :
    diffVec hab x ⬝ᵥ diffVec hab y = 0 := by
  rw [diffVec_dotProduct, diffVec_apply, diffVec_apply]
  have h1 : tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair (ne_fst_of_mem_compl y) :=
    fun h ↦ hxy (tokenPair_fst_inj h)
  have h2 : tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair (ne_snd_of_mem_compl y) :=
    tokenPair_fst_ne_snd hab x y
  have h3 : tokenPair (ne_snd_of_mem_compl x) ≠ tokenPair (ne_fst_of_mem_compl y) :=
    (tokenPair_fst_ne_snd hab y x).symm
  have h4 : tokenPair (ne_snd_of_mem_compl x) ≠ tokenPair (ne_snd_of_mem_compl y) :=
    fun h ↦ hxy (tokenPair_snd_inj h)
  simp [h1, h2, h3, h4]

/-- Orthogonality of difference vectors: `⟨d_x, d_y⟩ = 2 δ_{xy}`. -/
theorem diffVec_dotProduct_diffVec [Fintype {s : Finset V // s.card = 2}]
    {a b : V} [DecidableEq ↥({a, b} : Set V)ᶜ] (hab : a ≠ b) (x y : ↥({a, b} : Set V)ᶜ) :
    diffVec hab x ⬝ᵥ diffVec hab y = if x = y then 2 else 0 := by
  split_ifs with h
  · subst h; exact diffVec_dotProduct_diffVec_self hab x
  · exact diffVec_dotProduct_diffVec_ne hab h

/-- Sum vector `s_x = e_{ax} + e_{bx}` for `x ∈ ↥({a, b} : Set V)ᶜ`. -/
noncomputable def sumVec {a b : V} (_ : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    {s : Finset V // s.card = 2} → ℝ :=
  tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) +
    tokenBasisVec (tokenPair (ne_snd_of_mem_compl x))

/-- Definitional unfolding of `sumVec`. -/
theorem sumVec_def {a b : V} (hab : a ≠ b) :
    sumVec hab = fun x ↦ tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) +
      tokenBasisVec (tokenPair (ne_snd_of_mem_compl x)) := by rfl

@[simp]
theorem sumVec_apply {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ)
    (P : {s : Finset V // s.card = 2}) :
    sumVec hab x P = tokenBasisVec (tokenPair (ne_fst_of_mem_compl x)) P +
      tokenBasisVec (tokenPair (ne_snd_of_mem_compl x)) P := by rfl

/-- Adjacency difference `Δ_x = A_G(a, x) - A_G(b, x)` for `x ∈ ↥({a, b} : Set V)ᶜ`. -/
noncomputable def diffAdj (G : SimpleGraph V) {a b : V} (_ : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) : ℝ :=
  let _ := Classical.propDecidable
  (if G.Adj a x.1 then 1 else 0) - (if G.Adj b x.1 then 1 else 0)

/-- Definitional unfolding of `diffAdj`. -/
theorem diffAdj_def (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    diffAdj G hab = fun x ↦ let _ := Classical.propDecidable;
      (if G.Adj a x.1 then 1 else 0) - (if G.Adj b x.1 then 1 else 0) := by rfl

/-- Conditional evaluation of `diffAdj` using supplied decidability instances. -/
theorem diffAdj_eq_ite (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ)
    [Decidable (G.Adj a x.1)] [Decidable (G.Adj b x.1)] :
    diffAdj G hab x = (if G.Adj a x.1 then 1 else 0) - (if G.Adj b x.1 then 1 else 0) := by
  classical simp only [diffAdj_def]; congr!

@[simp]
theorem diffAdj_eq_zero_of_adj {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {x : ↥({a, b} : Set V)ᶜ} (ha : G.Adj a x.1) (hb : G.Adj b x.1) :
    diffAdj G hab x = 0 := by
  classical simp [diffAdj_def, ha, hb]

@[simp]
theorem diffAdj_eq_zero_of_not_adj {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {x : ↥({a, b} : Set V)ᶜ} (ha : ¬ G.Adj a x.1) (hb : ¬ G.Adj b x.1) :
    diffAdj G hab x = 0 := by
  classical simp [diffAdj_def, ha, hb]

theorem diffAdj_eq_zero_iff {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) :
    diffAdj G hab x = 0 ↔ (G.Adj a x.1 ↔ G.Adj b x.1) := by
  classical
  rw [diffAdj_def]
  by_cases ha : G.Adj a x.1 <;> by_cases hb : G.Adj b x.1 <;> simp [ha, hb]

/-- Characterization of twinness via vanishing of `diffAdj`. -/
theorem isTwins_iff_forall_diffAdj_eq_zero {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    G.IsTwin a b ↔ ∀ x : ↥({a, b} : Set V)ᶜ, diffAdj G hab x = 0 := by
  rw [isTwin_iff_neighborSet_sdiff_eq, and_iff_right hab]
  constructor
  · intro h x
    rw [diffAdj_eq_zero_iff]
    have hx := Set.ext_iff.mp h x.1
    simpa [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
      (ne_fst_of_mem_compl x).symm, (ne_snd_of_mem_compl x).symm] using hx
  · intro h; ext z
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    by_cases hza : z = a
    · subst hza; simp
    · by_cases hzb : z = b
      · subst hzb; simp
      · have hx := (diffAdj_eq_zero_iff hab ⟨z, mem_complPair_of_ne hza hzb⟩).mp
          (h ⟨z, mem_complPair_of_ne hza hzb⟩)
        simpa [hza, hzb] using hx

/-- The deleted shifted adjacency matrix `B = A_{G[U]} + (2 - A_G(a, b)) I` on
`U = ↥({a, b} : Set V)ᶜ`. -/
noncomputable def deletedShiftMat (G : SimpleGraph V) {a b : V} (_ : a ≠ b) :
    Matrix ↥({a, b} : Set V)ᶜ ↥({a, b} : Set V)ᶜ ℝ :=
  Matrix.of fun i j ↦ let _ := Classical.propDecidable;
    (if G.Adj i.1 j.1 then 1 else 0) +
      (if i = j then 2 - (if G.Adj a b then 1 else 0) else 0)

/-- Definitional unfolding of `deletedShiftMat`. -/
theorem deletedShiftMat_def (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    deletedShiftMat G hab = Matrix.of fun i j ↦ let _ := Classical.propDecidable;
      (if G.Adj i.1 j.1 then 1 else 0) +
        (if i = j then 2 - (if G.Adj a b then 1 else 0) else 0) := by rfl

/-- Conditional entry evaluation of `deletedShiftMat`. -/
theorem deletedShiftMat_apply_ite (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (i j : ↥({a, b} : Set V)ᶜ) [Decidable (G.Adj i.1 j.1)] [Decidable (i = j)]
    [Decidable (G.Adj a b)] :
    deletedShiftMat G hab i j =
      (if G.Adj i.1 j.1 then 1 else 0) +
        (if i = j then 2 - (if G.Adj a b then 1 else 0) else 0) := by
  classical simp only [deletedShiftMat_def, Matrix.of_apply]; congr!

@[simp]
theorem deletedShiftMat_apply_ne {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {i j : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) [Decidable (G.Adj i.1 j.1)] :
    deletedShiftMat G hab i j = if G.Adj i.1 j.1 then 1 else 0 := by
  classical rw [deletedShiftMat_apply_ite]; simp [hij]

theorem deletedShiftMat_apply_self {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (i : ↥({a, b} : Set V)ᶜ) [Decidable (G.Adj a b)] :
    deletedShiftMat G hab i i = 2 - (if G.Adj a b then 1 else 0) := by
  classical rw [deletedShiftMat_apply_ite]; simp

theorem deletedShiftMat_symm (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (deletedShiftMat G hab)ᵀ = deletedShiftMat G hab := by
  classical
  ext i j
  simp only [transpose_apply, deletedShiftMat_apply_ite, G.adj_comm, eq_comm]

theorem deletedShiftMat_pow_symm (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    [Fintype ↥({a, b} : Set V)ᶜ] [DecidableEq V] (k : ℕ) :
    (deletedShiftMat G hab ^ k)ᵀ = deletedShiftMat G hab ^ k := by
  rw [Matrix.transpose_pow, deletedShiftMat_symm]

theorem deletedShiftMat_nonneg (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (i j : ↥({a, b} : Set V)ᶜ) : 0 ≤ deletedShiftMat G hab i j := by
  classical
  rw [deletedShiftMat_apply_ite]
  split_ifs <;> norm_num

theorem deletedShiftMat_pow_nonneg (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    [Fintype ↥({a, b} : Set V)ᶜ] [DecidableEq V] (k : ℕ)
    (i j : ↥({a, b} : Set V)ᶜ) : 0 ≤ (deletedShiftMat G hab ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (deletedShiftMat_nonneg G hab i m) (ih m j)

/-- Along any walk in `G - {a, b}` of length `k`, the corresponding entry of `B ^ k` is at least
`1`. -/
theorem one_le_deletedShiftMat_pow_of_walk (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    [Fintype ↥({a, b} : Set V)ᶜ] [DecidableEq V] :
    ∀ {z z' : ↥({a, b} : Set V)ᶜ} (p : (G.induce ({a, b} : Set V)ᶜ).Walk z z'),
      1 ≤ (deletedShiftMat G hab ^ p.length) z z'
  | z, _, .nil => by simp
  | z, z', .cons (v := w) hadj q => by
    classical
    rw [Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hzw : z ≠ w := fun h ↦ G.loopless.irrefl z.1 (h ▸ hadj)
    have hBz : 1 ≤ deletedShiftMat G hab z w := by
      rw [deletedShiftMat_apply_ne hab hzw]; simp [show G.Adj z.1 w.1 from hadj]
    have hsingle : deletedShiftMat G hab z w * (deletedShiftMat G hab ^ q.length) w z' ≤
        ∑ m : ↥({a, b} : Set V)ᶜ,
          deletedShiftMat G hab z m * (deletedShiftMat G hab ^ q.length) m z' :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg (deletedShiftMat_nonneg G hab z m)
        (deletedShiftMat_pow_nonneg G hab q.length m z')) (Finset.mem_univ w)
    have hrec := one_le_deletedShiftMat_pow_of_walk G hab q
    have hmul : 1 ≤ deletedShiftMat G hab z w * (deletedShiftMat G hab ^ q.length) w z' :=
      one_le_mul_of_one_le_of_one_le hBz hrec
    exact hmul.trans hsingle

/-- Remainder vector `r_x = ∑_{i ∈ U \ {x}} Δ_i e_{xi} - Δ_x e_{ab}` in
`\label{lem:difference-vectors}`. -/
noncomputable def remVec (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) : {s : Finset V // s.card = 2} → ℝ :=
  (∑ᶠ i : ↥({a, b} : Set V)ᶜ, let _ := Classical.propDecidable;
    if hix : i = x then 0
    else diffAdj G hab i •
      tokenBasisVec (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hix)))) -
    diffAdj G hab x • tokenBasisVec (tokenPair hab)

/-- Definitional `finsum` unfolding of `remVec`. -/
theorem remVec_def (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x = (∑ᶠ i : ↥({a, b} : Set V)ᶜ, let _ := Classical.propDecidable;
      if hix : i = x then 0
      else diffAdj G hab i •
        tokenBasisVec (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hix)))) -
      diffAdj G hab x • tokenBasisVec (tokenPair hab) := by rfl

/-- Sum representation of `remVec` over `↥({a, b} : Set V)ᶜ`. -/
theorem remVec_eq_sum (G : SimpleGraph V) {a b : V} [Fintype ↥({a, b} : Set V)ᶜ]
    (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x = (∑ i : ↥({a, b} : Set V)ᶜ, let _ := Classical.propDecidable;
      if hix : i = x then 0
      else diffAdj G hab i •
        tokenBasisVec (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hix)))) -
      diffAdj G hab x • tokenBasisVec (tokenPair hab) := by
  rw [remVec_def, finsum_eq_sum_of_fintype]

@[simp]
theorem remVec_apply_tokenPair_self (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b)
    (x : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x (tokenPair hab) = -diffAdj G hab x := by
  classical
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [remVec_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tokenBasisVec_apply_self,
    mul_one]
  rw [Finset.sum_eq_zero, zero_sub]
  intro i _
  split_ifs with hix
  · simp
  · simp [(tokenPair_compl_ne_self (Ne.symm hix) hab).symm]

@[simp]
theorem remVec_apply_tokenPair_compl (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b)
    {x i : ↥({a, b} : Set V)ᶜ} (hxi : x ≠ i) :
    remVec G hab x (tokenPair (Subtype.coe_ne_coe.mpr hxi)) = diffAdj G hab i := by
  classical
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [remVec_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [tokenBasisVec_apply_ne (tokenPair_compl_ne_self hxi hab), mul_zero, sub_zero,
    Finset.sum_eq_single i]
  · simp [hxi.symm]
  · intro j _ hji
    split_ifs with hjx
    · simp
    · have hne : tokenPair (Subtype.coe_ne_coe.mpr hxi) ≠
          tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hjx)) := by
        intro h; rw [tokenPair_eq_iff] at h
        rcases h with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hji (Subtype.ext h1.symm)
        · exact hxi (Subtype.ext h1.symm)
      simp [hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp]
theorem remVec_apply_tokenPair_fst (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b)
    (x y : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x (tokenPair (ne_fst_of_mem_compl y)) = 0 := by
  classical
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [remVec_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [tokenBasisVec_apply_ne (tokenPair_fst_ne_self hab y), mul_zero, sub_zero,
    Finset.sum_eq_zero]
  intro i _
  split_ifs with hix
  · simp
  · simp [(tokenPair_compl_ne_fst (Ne.symm hix) (y := y)).symm]

@[simp]
theorem remVec_apply_tokenPair_snd (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b)
    (x y : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x (tokenPair (ne_snd_of_mem_compl y)) = 0 := by
  classical
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [remVec_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [tokenBasisVec_apply_ne (tokenPair_snd_ne_self hab y), mul_zero, sub_zero,
    Finset.sum_eq_zero]
  intro i _
  split_ifs with hix
  · simp
  · simp [(tokenPair_compl_ne_snd (Ne.symm hix) (y := y)).symm]

theorem remVec_apply_tokenPair_compl_of_ne (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b)
    {x i j : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) (hix : i ≠ x) (hjx : j ≠ x) :
    remVec G hab x (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 := by
  classical
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [remVec_eq_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [tokenBasisVec_apply_ne (tokenPair_compl_ne_self hij hab), mul_zero, sub_zero,
    Finset.sum_eq_zero]
  intro k _
  split_ifs with hkx
  · simp
  · have hne : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠
        tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hkx)) := by
      intro h; rw [tokenPair_eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact hix (Subtype.ext h1)
      · exact hjx (Subtype.ext h1)
    simp [hne]

/-- General inner product `remVec G hab x ⬝ᵥ u`. -/
theorem remVec_dotProduct (G : SimpleGraph V)
    [Fintype {s : Finset V // s.card = 2}] {a b : V} [Fintype ↥({a, b} : Set V)ᶜ]
    (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) (u : {s : Finset V // s.card = 2} → ℝ) :
    remVec G hab x ⬝ᵥ u =
      (∑ i : ↥({a, b} : Set V)ᶜ, let _ := Classical.propDecidable;
        if hix : i = x then 0
        else diffAdj G hab i * u (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hix)))) -
        diffAdj G hab x * u (tokenPair hab) := by
  rw [remVec_eq_sum, sub_dotProduct, sum_dotProduct, smul_dotProduct, tokenBasisVec_dotProduct,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  split_ifs with hix
  · simp
  · simp only [smul_dotProduct, tokenBasisVec_dotProduct, smul_eq_mul]

/-- Orthogonality of `remVec G hab x` to every `diffVec hab y`. -/
theorem remVec_dotProduct_diffVec (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {a b : V} (hab : a ≠ b)
    (x y : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x ⬝ᵥ diffVec hab y = 0 := by
  simp

/-- Squared norm identity `‖r_x‖² = ‖Δ‖²`. -/
theorem remVec_dotProduct_self (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {a b : V} [Fintype ↥({a, b} : Set V)ᶜ]
    (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    remVec G hab x ⬝ᵥ remVec G hab x = ∑ i : ↥({a, b} : Set V)ᶜ, (diffAdj G hab i) ^ 2 := by
  classical
  rw [remVec_dotProduct, remVec_apply_tokenPair_self]
  have hsum : (∑ i : ↥({a, b} : Set V)ᶜ, let _ := Classical.propDecidable;
      if hix : i = x then 0
      else diffAdj G hab i *
        remVec G hab x (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hix)))) =
      ∑ i : ↥({a, b} : Set V)ᶜ, if i = x then 0 else (diffAdj G hab i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    split_ifs with hix
    · rfl
    · rw [remVec_apply_tokenPair_compl G hab (Ne.symm hix), sq]
  rw [hsum]
  have hite : (∑ i : ↥({a, b} : Set V)ᶜ, if i = x then (0 : ℝ) else (diffAdj G hab i) ^ 2) +
      (diffAdj G hab x) ^ 2 = ∑ i : ↥({a, b} : Set V)ᶜ, (diffAdj G hab i) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (diffAdj G hab i) ^ 2) (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ if i = x then (0 : ℝ) else (diffAdj G hab i) ^ 2) (Finset.mem_univ x)]
    simp only [ite_true, zero_add]
    have hcongr : ∑ i ∈ (Finset.univ : Finset ↥({a, b} : Set V)ᶜ).erase x,
        (if i = x then (0 : ℝ) else (diffAdj G hab i) ^ 2) =
        ∑ i ∈ (Finset.univ : Finset ↥({a, b} : Set V)ᶜ).erase x, (diffAdj G hab i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hcongr, add_comm]
  rw [← hite]; ring

/-- Root-difference identity:
`T_G d_x = ∑_{i ∈ U} B_{ix} d_i + r_x`. -/
theorem tokenShiftOp_diffVec (G : SimpleGraph V) [Finite V] {a b : V} [Fintype ↥({a, b} : Set V)ᶜ]
    (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    tokenShiftOp G (diffVec hab x) =
      (∑ i : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab i x • diffVec hab i) +
        remVec G hab x := by
  classical
  ext P
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [diffVec, map_sub, Pi.sub_apply]
  rcases tokenPair_partition hab P with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · -- Case `P = ab`
    have hax : G.twoTokenGraph.Adj (tokenPair hab) (tokenPair (ne_fst_of_mem_compl x)) ↔
        G.Adj b x.1 :=
      tokenGraph_two_adj_tokenPair_left G hab (ne_fst_of_mem_compl x)
    have hbx : G.twoTokenGraph.Adj (tokenPair hab) (tokenPair (ne_snd_of_mem_compl x)) ↔
        G.Adj a x.1 := by
      rw [tokenPair_comm hab]
      exact tokenGraph_two_adj_tokenPair_left G hab.symm (ne_snd_of_mem_compl x)
    simp only [tokenShiftOp_tokenBasisVec_apply, hax, hbx, (tokenPair_fst_ne_self hab x).symm,
      (tokenPair_snd_ne_self hab x).symm, ite_false, add_zero, remVec_apply_tokenPair_self]
    have h0 : ∑ k : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab k x *
        diffVec hab k (tokenPair hab) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [diffVec_apply, (tokenPair_fst_ne_self hab k).symm,
          (tokenPair_snd_ne_self hab k).symm]
    rw [h0, zero_add, diffAdj_eq_ite]; ring
  · -- Case `P = a i`
    simp only [tokenShiftOp_tokenBasisVec_apply, remVec_apply_tokenPair_fst, add_zero]
    have hsum : ∑ k : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab k x *
        diffVec hab k (tokenPair (ne_fst_of_mem_compl i)) = deletedShiftMat G hab i x := by
      rw [Finset.sum_eq_single i]
      · simp [diffVec_apply, tokenBasisVec_apply_ne (tokenPair_fst_ne_snd hab i i)]
      · intro k _ hki
        have h1 : tokenPair (ne_fst_of_mem_compl i) ≠ tokenPair (ne_fst_of_mem_compl k) :=
          fun h ↦ hki (tokenPair_fst_inj h).symm
        have h2 : tokenPair (ne_fst_of_mem_compl i) ≠ tokenPair (ne_snd_of_mem_compl k) :=
          tokenPair_fst_ne_snd hab i k
        simp [diffVec_apply, h1, h2]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum, deletedShiftMat_apply_ite]
    by_cases hix : i = x
    · subst hix
      have hadj2 : G.twoTokenGraph.Adj (tokenPair (ne_fst_of_mem_compl i))
          (tokenPair (ne_snd_of_mem_compl i)) ↔ G.Adj a b := by
        rw [tokenPair_comm (ne_fst_of_mem_compl i), tokenPair_comm (ne_snd_of_mem_compl i),
          tokenGraph_two_adj_tokenPair_left]
      simp [hadj2, tokenPair_fst_ne_snd hab i i]
    · have hpi : tokenPair (ne_fst_of_mem_compl i) ≠ tokenPair (ne_fst_of_mem_compl x) :=
        fun h ↦ hix (tokenPair_fst_inj h)
      have hadj1 : G.twoTokenGraph.Adj (tokenPair (ne_fst_of_mem_compl i))
          (tokenPair (ne_fst_of_mem_compl x)) ↔ G.Adj i.1 x.1 :=
        tokenGraph_two_adj_tokenPair_left G _ _
      have hnad2 : ¬ G.twoTokenGraph.Adj (tokenPair (ne_fst_of_mem_compl i))
          (tokenPair (ne_snd_of_mem_compl x)) :=
        not_adj_tokenPair_of_ne G _ _ hab (ne_fst_of_mem_compl x) (ne_snd_of_mem_compl i).symm
          (Subtype.coe_ne_coe.mpr hix)
      simp [hix, hpi, hadj1, hnad2, tokenPair_fst_ne_snd hab i x]
  · -- Case `P = b i`
    simp only [tokenShiftOp_tokenBasisVec_apply, remVec_apply_tokenPair_snd, add_zero]
    have hsum : ∑ k : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab k x *
        diffVec hab k (tokenPair (ne_snd_of_mem_compl i)) = -deletedShiftMat G hab i x := by
      rw [Finset.sum_eq_single i]
      · simp [diffVec_apply, tokenBasisVec_apply_ne (tokenPair_fst_ne_snd hab i i).symm]
      · intro k _ hki
        have h1 : tokenPair (ne_snd_of_mem_compl i) ≠ tokenPair (ne_fst_of_mem_compl k) :=
          (tokenPair_fst_ne_snd hab k i).symm
        have h2 : tokenPair (ne_snd_of_mem_compl i) ≠ tokenPair (ne_snd_of_mem_compl k) :=
          fun h ↦ hki (tokenPair_snd_inj h).symm
        simp [diffVec_apply, h1, h2]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum, deletedShiftMat_apply_ite]
    by_cases hix : i = x
    · subst hix
      have hadj1 : G.twoTokenGraph.Adj (tokenPair (ne_snd_of_mem_compl i))
          (tokenPair (ne_fst_of_mem_compl i)) ↔ G.Adj a b := by
        rw [tokenPair_comm (ne_snd_of_mem_compl i), tokenPair_comm (ne_fst_of_mem_compl i),
          tokenGraph_two_adj_tokenPair_left, G.adj_comm]
      simp [hadj1, (tokenPair_fst_ne_snd hab i i).symm]
    · have hpi : tokenPair (ne_snd_of_mem_compl i) ≠ tokenPair (ne_snd_of_mem_compl x) :=
        fun h ↦ hix (tokenPair_snd_inj h)
      have hnad1 : ¬ G.twoTokenGraph.Adj (tokenPair (ne_snd_of_mem_compl i))
          (tokenPair (ne_fst_of_mem_compl x)) :=
        not_adj_tokenPair_of_ne G _ _ hab.symm (ne_snd_of_mem_compl x)
          (ne_fst_of_mem_compl i).symm (Subtype.coe_ne_coe.mpr hix)
      have hadj2 : G.twoTokenGraph.Adj (tokenPair (ne_snd_of_mem_compl i))
          (tokenPair (ne_snd_of_mem_compl x)) ↔ G.Adj i.1 x.1 :=
        tokenGraph_two_adj_tokenPair_left G _ _
      simp [hix, hpi, hnad1, hadj2, (tokenPair_fst_ne_snd hab x i).symm]
  · -- Case `P = i j`
    rw [tokenShiftOp_tokenBasisVec_apply, tokenShiftOp_tokenBasisVec_apply]
    have hsum : ∑ k : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab k x *
        diffVec hab k (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [diffVec_apply, tokenPair_compl_ne_fst hij (y := k),
          tokenPair_compl_ne_snd hij (y := k)]
    rw [hsum, zero_add]
    have hne1 := tokenPair_compl_ne_fst hij (y := x)
    have hne2 := tokenPair_compl_ne_snd hij (y := x)
    simp only [hne1, hne2, ite_false, add_zero]
    by_cases hix : i = x
    · subst hix
      have h1 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
          (tokenPair (ne_fst_of_mem_compl i)) ↔ G.Adj a j.1 := by
        rw [tokenPair_comm (ne_fst_of_mem_compl i), tokenGraph_two_adj_tokenPair_left, G.adj_comm]
      have h2 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
          (tokenPair (ne_snd_of_mem_compl i)) ↔ G.Adj b j.1 := by
        rw [tokenPair_comm (ne_snd_of_mem_compl i), tokenGraph_two_adj_tokenPair_left, G.adj_comm]
      simp only [h1, h2, remVec_apply_tokenPair_compl G hab hij, diffAdj_eq_ite]
    · by_cases hjx : j = x
      · subst hjx
        rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij)]
        have h1 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij.symm))
            (tokenPair (ne_fst_of_mem_compl j)) ↔ G.Adj a i.1 := by
          rw [tokenPair_comm (ne_fst_of_mem_compl j), tokenGraph_two_adj_tokenPair_left, G.adj_comm]
        have h2 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij.symm))
            (tokenPair (ne_snd_of_mem_compl j)) ↔ G.Adj b i.1 := by
          rw [tokenPair_comm (ne_snd_of_mem_compl j), tokenGraph_two_adj_tokenPair_left, G.adj_comm]
        simp only [h1, h2, remVec_apply_tokenPair_compl G hab hij.symm, diffAdj_eq_ite]
      · have hn1 : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
            (tokenPair (ne_fst_of_mem_compl x)) :=
          not_adj_tokenPair_of_ne G _ _ (ne_fst_of_mem_compl i).symm (Subtype.coe_ne_coe.mpr hix)
            (ne_fst_of_mem_compl j).symm (Subtype.coe_ne_coe.mpr hjx)
        have hn2 : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
            (tokenPair (ne_snd_of_mem_compl x)) :=
          not_adj_tokenPair_of_ne G _ _ (ne_snd_of_mem_compl i).symm (Subtype.coe_ne_coe.mpr hix)
            (ne_snd_of_mem_compl j).symm (Subtype.coe_ne_coe.mpr hjx)
        rw [remVec_apply_tokenPair_compl_of_ne G hab hij hix hjx]
        simp [hn1, hn2]

/-- The subspace `W⁻_{a, b} = span {d_i : i ∈ U}`. -/
noncomputable def diffSubspace {a b : V} (hab : a ≠ b) :
    Submodule ℝ ({s : Finset V // s.card = 2} → ℝ) :=
  Submodule.span ℝ (Set.range (diffVec hab))

/-- Definitional unfolding of `diffSubspace`. -/
theorem diffSubspace_def {a b : V} (hab : a ≠ b) :
    diffSubspace hab = Submodule.span ℝ (Set.range (diffVec hab)) := by rfl

/-- Characterization of twinness via vanishing of all remainders `r_x`. -/
theorem twin_iff_remVec_eq_zero (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b) :
    G.IsTwin a b ↔ ∀ x : ↥({a, b} : Set V)ᶜ, remVec G hab x = 0 := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  rw [isTwins_iff_forall_diffAdj_eq_zero hab]
  constructor
  · intro h x; apply dotProduct_self_eq_zero.mp
    rw [remVec_dotProduct_self]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [h i]
  · intro h x
    have hnorm := congrArg (fun v ↦ v ⬝ᵥ v) (h x)
    rw [zero_dotProduct, remVec_dotProduct_self] at hnorm
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (diffAdj G hab i)).mp
      hnorm x (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp hsq

/-- Twinness equivalence for `T_G`-invariance of `W⁻_{a, b}`. -/
theorem twin_iff_diffSubspace_invariant (G : SimpleGraph V) [Finite V] {a b : V} (hab : a ≠ b) :
    G.IsTwin a b ↔ ∀ u ∈ diffSubspace hab, tokenShiftOp G u ∈ diffSubspace hab := by
  classical
  have : Finite {s : Finset V // s.card = 2} := finite_tokenPair
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  let _ : Fintype ↥({a, b} : Set V)ᶜ := Fintype.ofFinite _
  constructor
  · intro htw u hu
    rw [diffSubspace_def] at hu ⊢
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      rw [tokenShiftOp_diffVec G hab x, (twin_iff_remVec_eq_zero G hab).mp htw x, add_zero]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  · intro hinv
    rw [twin_iff_remVec_eq_zero G hab]
    have h_ortho : ∀ v ∈ diffSubspace hab, ∀ x : ↥({a, b} : Set V)ᶜ, remVec G hab x ⬝ᵥ v = 0 := by
      intro v hv x
      rw [diffSubspace_def] at hv
      induction hv using Submodule.span_induction with
      | mem w hw => obtain ⟨y, rfl⟩ := hw; exact remVec_dotProduct_diffVec G hab x y
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
      | smul c _ _ h1 => rw [dotProduct_smul, h1, smul_zero]
    intro x
    have hTx : tokenShiftOp G (diffVec hab x) ∈ diffSubspace hab :=
      hinv _ (Submodule.subset_span ⟨x, rfl⟩)
    have hsum : (∑ i : ↥({a, b} : Set V)ᶜ, deletedShiftMat G hab i x • diffVec hab i) ∈
        diffSubspace hab :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrx : remVec G hab x ∈ diffSubspace hab := by
      have h := Submodule.sub_mem _ hTx hsum
      rwa [tokenShiftOp_diffVec G hab x, add_sub_cancel_left] at h
    exact dotProduct_self_eq_zero.mp (h_ortho (remVec G hab x) hrx x)

/-- Twin `T^k` expansion: when `a` and `b` are twins, `T_G^k d_z = ∑_i (B^k)_{i z} d_i`. -/
theorem tokenShiftOp_pow_diffVec_of_isTwins (G : SimpleGraph V) [Finite V] {a b : V}
    [Fintype ↥({a, b} : Set V)ᶜ] [DecidableEq V]
    (htw : G.IsTwin a b) (k : ℕ) (z : ↥({a, b} : Set V)ᶜ) :
    (tokenShiftOp G ^ k) (diffVec htw.ne z) =
      ∑ i : ↥({a, b} : Set V)ᶜ, (deletedShiftMat G htw.ne ^ k) i z • diffVec htw.ne i := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Matrix.one_apply]
    rw [Finset.sum_eq_single z (fun i _ hiz ↦ by simp [hiz])
      (fun h ↦ (h (Finset.mem_univ z)).elim)]
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp_rw [map_smul, tokenShiftOp_diffVec G htw.ne,
      (twin_iff_remVec_eq_zero G htw.ne).mp htw, add_zero, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply]
    ext P; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Twin `T^k` inner-product formula: `⟨d_z, T_G^k d_{z'}⟩ = 2 (B^k)_{z z'}`. -/
theorem tokenShiftOp_pow_diffVec_dotProduct (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {a b : V}
    [Fintype ↥({a, b} : Set V)ᶜ] [DecidableEq V]
    (htw : G.IsTwin a b) (k : ℕ) (z z' : ↥({a, b} : Set V)ᶜ) :
    diffVec htw.ne z ⬝ᵥ (tokenShiftOp G ^ k) (diffVec htw.ne z') =
      2 * (deletedShiftMat G htw.ne ^ k) z z' := by
  rw [tokenShiftOp_pow_diffVec_of_isTwins G htw k z', dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul, diffVec_dotProduct_diffVec]
  rw [Finset.sum_eq_single z]
  · simp [mul_comm]
  · intro i _ hiz; simp [hiz.symm]
  · intro h; exact (h (Finset.mem_univ z)).elim

end DifferenceVectors

/-! ### 3. Diagonal Projection and the Corrected Fourth Moment (`lem:corrected-moment`) -/

section CorrectedFourthMoment

variable {V W : Type*}

/-- Orthogonal projection `Π` onto `span {e_{vw}, e_{xy}}`. -/
noncomputable def diagProj {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y) :
    ({s : Finset V // s.card = 2} → ℝ) →ₗ[ℝ] ({s : Finset V // s.card = 2} → ℝ) where
  toFun u := u (tokenPair hvw) • tokenBasisVec (tokenPair hvw) +
    u (tokenPair hxy) • tokenBasisVec (tokenPair hxy)
  map_add' u₁ u₂ := by ext P; simp [add_smul]; ring
  map_smul' c u := by ext P; simp [mul_assoc, mul_add]

/-- Definitional unfolding of `diagProj`. -/
theorem diagProj_def {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y) :
    ⇑(diagProj hvw hxy) = fun u ↦ u (tokenPair hvw) • tokenBasisVec (tokenPair hvw) +
      u (tokenPair hxy) • tokenBasisVec (tokenPair hxy) := by rfl

@[simp]
theorem diagProj_apply {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    (u : {s : Finset V // s.card = 2} → ℝ) :
    diagProj hvw hxy u = u (tokenPair hvw) • tokenBasisVec (tokenPair hvw) +
      u (tokenPair hxy) • tokenBasisVec (tokenPair hxy) := by rfl

theorem diagProj_comm {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y) :
    diagProj hvw hxy = diagProj hxy hvw := by
  ext u P; simp [add_comm]

theorem diagProj_dotProduct [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y) (u₁ u₂ : {s : Finset V // s.card = 2} → ℝ) :
    u₁ ⬝ᵥ diagProj hvw hxy u₂ =
      u₁ (tokenPair hvw) * u₂ (tokenPair hvw) + u₁ (tokenPair hxy) * u₂ (tokenPair hxy) := by
  simp [dotProduct_add, dotProduct_smul, mul_comm]

theorem diagProj_symm [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y) (u₁ u₂ : {s : Finset V // s.card = 2} → ℝ) :
    u₁ ⬝ᵥ diagProj hvw hxy u₂ = diagProj hvw hxy u₁ ⬝ᵥ u₂ := by
  rw [diagProj_dotProduct, dotProduct_comm, diagProj_dotProduct]
  ring

theorem diagProj_idem {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    (hne : tokenPair hvw ≠ tokenPair hxy) (u : {s : Finset V // s.card = 2} → ℝ) :
    diagProj hvw hxy (diagProj hvw hxy u) = diagProj hvw hxy u := by
  ext P
  simp [hne, hne.symm]

theorem diagProj_mem_span {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    (u : {s : Finset V // s.card = 2} → ℝ) :
    diagProj hvw hxy u ∈
      Submodule.span ℝ ({tokenBasisVec (tokenPair hvw), tokenBasisVec (tokenPair hxy)} :
        Set ({s : Finset V // s.card = 2} → ℝ)) := by
  rw [diagProj_apply]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

theorem sub_diagProj_dotProduct_of_mem_span [Fintype {s : Finset V // s.card = 2}]
    {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y) (hne : tokenPair hvw ≠ tokenPair hxy)
    (u z : {s : Finset V // s.card = 2} → ℝ)
    (hz : z ∈ Submodule.span ℝ
      ({tokenBasisVec (tokenPair hvw), tokenBasisVec (tokenPair hxy)} :
        Set ({s : Finset V // s.card = 2} → ℝ))) :
    (u - diagProj hvw hxy u) ⬝ᵥ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w' hw' =>
    rcases Set.mem_insert_iff.mp hw' with rfl | hw''
    · simp only [sub_dotProduct, diagProj_apply, add_dotProduct, smul_dotProduct,
        dotProduct_tokenBasisVec, tokenBasisVec_apply_self, tokenBasisVec_apply_ne hne,
        smul_eq_mul, mul_one, mul_zero, add_zero, sub_self]
    · rw [Set.mem_singleton_iff.mp hw'']
      simp only [sub_dotProduct, diagProj_apply, add_dotProduct, smul_dotProduct,
        dotProduct_tokenBasisVec, tokenBasisVec_apply_ne hne.symm, tokenBasisVec_apply_self,
        smul_eq_mul, mul_zero, mul_one, zero_add, sub_self]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
  | smul c _ _ h1 => rw [dotProduct_smul, h1, smul_zero]

theorem isoPermVec_diagProj {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    {P Q R S : W} (hPQ : P ≠ Q) (hRS : R ≠ S)
    (h1 : φ (tokenPair hvw) = tokenPair hPQ) (h2 : φ (tokenPair hxy) = tokenPair hRS)
    (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (diagProj hvw hxy u) = diagProj hPQ hRS (isoPermVec φ u) := by
  simp only [diagProj_apply, isoPermVec_add, isoPermVec_smul, isoPermVec_tokenBasisVec, h1, h2]
  have h1' : φ.symm (tokenPair hPQ) = tokenPair hvw := φ.symm_apply_eq.mpr h1.symm
  have h2' : φ.symm (tokenPair hRS) = tokenPair hxy := φ.symm_apply_eq.mpr h2.symm
  simp [isoPermVec_apply, h1', h2']

theorem isoPermVec_diagProj_of_pair_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    {P Q R S : W} (hPQ : P ≠ Q) (hRS : R ≠ S) (hneq : tokenPair hPQ ≠ tokenPair hRS)
    (hset : ({φ (tokenPair hvw), φ (tokenPair hxy)} : Set {s : Finset W // s.card = 2}) =
      {tokenPair hPQ, tokenPair hRS})
    (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (diagProj hvw hxy u) = diagProj hPQ hRS (isoPermVec φ u) := by
  have hp : φ (tokenPair hvw) ∈
      ({tokenPair hPQ, tokenPair hRS} : Set {s : Finset W // s.card = 2}) := by
    rw [← hset]; exact Set.mem_insert _ _
  have hq : φ (tokenPair hxy) ∈
      ({tokenPair hPQ, tokenPair hRS} : Set {s : Finset W // s.card = 2}) := by
    rw [← hset]; exact Set.mem_insert_of_mem _ rfl
  have hp' : tokenPair hPQ ∈
      ({φ (tokenPair hvw), φ (tokenPair hxy)} : Set {s : Finset W // s.card = 2}) := by
    rw [hset]; exact Set.mem_insert _ _
  have hq' : tokenPair hRS ∈
      ({φ (tokenPair hvw), φ (tokenPair hxy)} : Set {s : Finset W // s.card = 2}) := by
    rw [hset]; exact Set.mem_insert_of_mem _ rfl
  rcases Set.mem_insert_iff.mp hp with hp1 | hp2
  · rcases Set.mem_insert_iff.mp hq with hq1 | hq2
    · exfalso
      rcases Set.mem_insert_iff.mp hq' with hr1 | hr2
      · exact hneq (hp1.symm.trans hr1.symm)
      · exact hneq (hq1.symm.trans hr2.symm)
    · exact isoPermVec_diagProj φ hvw hxy hPQ hRS hp1 (Set.mem_singleton_iff.mp hq2) u
  · have hp2' := Set.mem_singleton_iff.mp hp2
    rcases Set.mem_insert_iff.mp hq with hq1 | hq2
    · rw [diagProj_comm hPQ hRS]
      exact isoPermVec_diagProj φ hvw hxy hRS hPQ hp2' hq1 u
    · exfalso
      rcases Set.mem_insert_iff.mp hp' with hr1 | hr2
      · exact hneq (hr1.trans hp2')
      · exact hneq (hr2.trans (Set.mem_singleton_iff.mp hq2))

end CorrectedFourthMoment

end Papers.arxiv_2610_14135
