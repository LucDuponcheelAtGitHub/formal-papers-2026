module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.TableIIReduction
public import Papers.arxiv_2607_02617.ModularDynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dimension Accounting, Functional Independence, and Intended-Domain Non-Vacuity

Proves the dimension accounting formulas `N = n + q` (Section III.C, lines 640-651 of
`paper_partial_integration.tex`), the functional independence of the
`q = (m - 1) + ∑_γ (n_γ - 3)` constants of motion (both gradient linear independence on `ℝ^N`
and independent realization / injective reconstruction on the invariant manifold), and an explicit
joint intended-domain non-vacuity witness (`N = 8`, `m = 2`, `c = 1`, `n_1 = 4`, `p = 1`)
satisfying all Table I and Table II hypotheses simultaneously under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate

/-! ### 1. Dimension accounting `N = n + q` (Sec. III.C) -/

/-- Original dimension `N = ∑_τ d_τ + ∑_γ n_γ + p` of the Kuramoto system. -/
def VertexMotifPartition.origDim {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : ℕ :=
  (∑ τ : Fin m, (P.monomialPart τ).card) +
    (∑ γ : Fin c, (P.crossRatioPart γ).card) + P.nonIntegrablePart.card

/-- Reduced dimension `n = ∑_{τ < m - 1} (d_τ - 1) + d_m + 3c + p` (with `m = 0` giving
`3c + p`) of the partially integrated Table II system. -/
def VertexMotifPartition.reducedDim {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : ℕ :=
  (∑ τ : Fin m, (P.monomialPart τ).card) - (m - 1) + 3 * c + P.nonIntegrablePart.card

/-- Number of functionally independent constants of motion `q = (m - 1) + ∑_γ (n_γ - 3)`. -/
def VertexMotifPartition.numConstantsOfMotion {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : ℕ :=
  (m - 1) + ∑ γ : Fin c, ((P.crossRatioPart γ).card - 3)

@[simp]
theorem VertexMotifPartition.origDim_eq_card {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : P.origDim = Fintype.card V := by
  classical
  have hMP : Disjoint (P.monomialUnion ∪ P.crossRatioUnion) P.nonIntegrablePart :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ hM ↦ Finset.disjoint_left.mp
      (P.disjoint_monomial_nonIntegrable _) ((P.mem_monomialUnion _).mp hM).choose_spec,
      Finset.disjoint_left.mpr fun _ hC ↦ Finset.disjoint_left.mp
        (P.disjoint_crossRatio_nonIntegrable _) ((P.mem_crossRatioUnion _).mp hC).choose_spec⟩
  have hMC : Disjoint P.monomialUnion P.crossRatioUnion := Finset.disjoint_left.mpr fun _ hM hC ↦
    Finset.disjoint_left.mp (P.disjoint_monomial_crossRatio _ _)
      ((P.mem_monomialUnion _).mp hM).choose_spec ((P.mem_crossRatioUnion _).mp hC).choose_spec
  have huniv : (Finset.univ : Finset V) =
      (P.monomialUnion ∪ P.crossRatioUnion) ∪ P.nonIntegrablePart := by
    ext v; simp [P.mem_parts v]
  have hcardM : P.monomialUnion.card = ∑ τ : Fin m, (P.monomialPart τ).card := by
    rw [show P.monomialUnion = Finset.univ.biUnion P.monomialPart by ext v; simp]
    exact Finset.card_biUnion fun _ _ _ _ h ↦ P.disjoint_monomial h
  have hcardC : P.crossRatioUnion.card = ∑ γ : Fin c, (P.crossRatioPart γ).card := by
    rw [show P.crossRatioUnion = Finset.univ.biUnion P.crossRatioPart by ext v; simp]
    exact Finset.card_biUnion fun _ _ _ _ h ↦ P.disjoint_crossRatio h
  rw [origDim, ← hcardM, ← hcardC, ← Finset.card_union_of_disjoint hMC,
    ← Finset.card_union_of_disjoint hMP, ← huniv, Finset.card_univ]

/-- Exact Table II form of the reduced dimension for `m ≥ 1`:
`n = ∑_{η : Fin (m - 1)} (d_η - 1) + d_m + 3c + p`. -/
theorem VertexMotifPartition.reducedDim_eq_sum_sub_one {V : Type*} [Fintype V] {m c : ℕ}
    (hm : 1 ≤ m) (P : VertexMotifPartition V m c) :
    P.reducedDim = (∑ η : Fin (m - 1), ((P.monomialPart ⟨η.1, by omega⟩).card - 1)) +
      (P.monomialPart ⟨m - 1, by omega⟩).card + 3 * c + P.nonIntegrablePart.card := by
  have hge1 : ∀ τ : Fin m, 1 ≤ (P.monomialPart τ).card := fun τ ↦
    Finset.one_le_card.mpr (P.monomialPart_nonempty τ)
  have hsplit : (∑ τ : Fin m, (P.monomialPart τ).card) =
      (∑ η : Fin (m - 1), (P.monomialPart ⟨η.1, by omega⟩).card) +
        (P.monomialPart ⟨m - 1, by omega⟩).card := by
    cases m with
    | zero => omega
    | succ k =>
      have hs := Fin.sum_univ_castSucc (fun τ : Fin (k + 1) ↦ (P.monomialPart τ).card)
      exact hs.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl)
  have hsub : (∑ η : Fin (m - 1), ((P.monomialPart ⟨η.1, by omega⟩).card - 1)) + (m - 1) =
      ∑ η : Fin (m - 1), (P.monomialPart ⟨η.1, by omega⟩).card := by
    calc (∑ η : Fin (m - 1), ((P.monomialPart ⟨η.1, by omega⟩).card - 1)) + (m - 1)
        = (∑ η : Fin (m - 1), ((P.monomialPart ⟨η.1, by omega⟩).card - 1)) +
            ∑ _η : Fin (m - 1), (1 : ℕ) := by simp
      _ = ∑ η : Fin (m - 1), (((P.monomialPart ⟨η.1, by omega⟩).card - 1) + 1) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ η : Fin (m - 1), (P.monomialPart ⟨η.1, by omega⟩).card :=
            Finset.sum_congr rfl fun η _ ↦ Nat.sub_add_cancel (hge1 _)
  rw [reducedDim, hsplit]
  omega

/-- Dimension conservation `N = n + q` (and `q = N - n`) of Section III.C:
`Fintype.card V = P.reducedDim + P.numConstantsOfMotion`. -/
theorem VertexMotifPartition.card_eq_reducedDim_add_numConstantsOfMotion {V : Type*} [Fintype V]
    {m c : ℕ} (P : VertexMotifPartition V m c) :
    Fintype.card V = P.reducedDim + P.numConstantsOfMotion ∧
      P.numConstantsOfMotion = Fintype.card V - P.reducedDim := by
  have hM : m - 1 ≤ ∑ τ : Fin m, (P.monomialPart τ).card := by
    calc m - 1 ≤ m := Nat.sub_le m 1
      _ = ∑ _τ : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ τ : Fin m, (P.monomialPart τ).card :=
          Finset.sum_le_sum fun τ _ ↦ Finset.one_le_card.mpr (P.monomialPart_nonempty τ)
  have hC : (∑ γ : Fin c, ((P.crossRatioPart γ).card - 3)) + 3 * c =
      ∑ γ : Fin c, (P.crossRatioPart γ).card := by
    calc (∑ γ : Fin c, ((P.crossRatioPart γ).card - 3)) + 3 * c
        = (∑ γ : Fin c, ((P.crossRatioPart γ).card - 3)) + ∑ _γ : Fin c, (3 : ℕ) := by
            simp [mul_comm]
      _ = ∑ γ : Fin c, (((P.crossRatioPart γ).card - 3) + 3) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ γ : Fin c, (P.crossRatioPart γ).card :=
            Finset.sum_congr rfl fun γ _ ↦ Nat.sub_add_cancel (by
              have := P.four_le_crossRatioCard γ; omega)
  have hN := P.origDim_eq_card
  rw [origDim] at hN
  rw [reducedDim, numConstantsOfMotion]
  constructor <;> omega

/-! ### 2. Functional independence of the `q = (m - 1) + ∑_γ (n_γ - 3)` constants of motion -/

/-- A choice of three distinct base oscillators `(a_γ, b_γ, c_γ)` in each cross-ratio motif `C_γ`,
yielding `n_γ - 3` anchored cross-ratio invariants `c_{a_γ, b_γ, c_γ, d}` for
`d ∈ C_γ \ {a_γ, b_γ, c_γ}`. -/
structure CrossRatioAnchor {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (P : VertexMotifPartition V m c) where
  /-- First base oscillator `a_γ ∈ 𝒞_γ` in each cross-ratio motif. -/
  a : Fin c → V
  /-- Second base oscillator `b_γ ∈ 𝒞_γ` in each cross-ratio motif. -/
  b : Fin c → V
  /-- Third base oscillator `c_γ ∈ 𝒞_γ` in each cross-ratio motif. -/
  cPt : Fin c → V
  ha : ∀ γ, a γ ∈ P.crossRatioPart γ
  hb : ∀ γ, b γ ∈ P.crossRatioPart γ
  hc : ∀ γ, cPt γ ∈ P.crossRatioPart γ
  hab : ∀ γ, a γ ≠ b γ
  hac : ∀ γ, a γ ≠ cPt γ
  hbc : ∀ γ, b γ ≠ cPt γ

/-- The `n_γ - 3` free (non-anchor) vertices in cross-ratio motif `C_γ`. -/
def CrossRatioAnchor.freeSet {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    {P : VertexMotifPartition V m c} (anc : CrossRatioAnchor P) (γ : Fin c) : Finset V :=
  ((P.crossRatioPart γ).erase (anc.a γ)).erase (anc.b γ) |>.erase (anc.cPt γ)

theorem CrossRatioAnchor.card_freeSet {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    {P : VertexMotifPartition V m c} (anc : CrossRatioAnchor P) (γ : Fin c) :
    (anc.freeSet γ).card = (P.crossRatioPart γ).card - 3 := by
  have h1 : anc.cPt γ ∈ ((P.crossRatioPart γ).erase (anc.a γ)).erase (anc.b γ) :=
    Finset.mem_erase.mpr ⟨(anc.hbc γ).symm,
      Finset.mem_erase.mpr ⟨(anc.hac γ).symm, anc.hc γ⟩⟩
  have h2 : anc.b γ ∈ (P.crossRatioPart γ).erase (anc.a γ) :=
    Finset.mem_erase.mpr ⟨(anc.hab γ).symm, anc.hb γ⟩
  rw [freeSet, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2,
    Finset.card_erase_of_mem (anc.ha γ)]
  omega

/-- Every `VertexMotifPartition` admits a `CrossRatioAnchor` since `|C_γ| ≥ 4`. -/
theorem VertexMotifPartition.exists_crossRatioAnchor {V : Type*} [Fintype V] [DecidableEq V]
    {m c : ℕ} (P : VertexMotifPartition V m c) : Nonempty (CrossRatioAnchor P) := by
  have hex : ∀ γ : Fin c, ∃ a b cPt : V, a ∈ P.crossRatioPart γ ∧ b ∈ P.crossRatioPart γ ∧
      cPt ∈ P.crossRatioPart γ ∧ a ≠ b ∧ a ≠ cPt ∧ b ≠ cPt := fun γ ↦ by
    have h4 : 4 ≤ (P.crossRatioPart γ).card := P.four_le_crossRatioCard γ
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (P.crossRatioPart γ).card)
    have h3 : 0 < ((P.crossRatioPart γ).erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp h3
    obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
    have h2 : 0 < (((P.crossRatioPart γ).erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    obtain ⟨cPt, hc'⟩ := Finset.card_pos.mp h2
    obtain ⟨hcb, hc''⟩ := Finset.mem_erase.mp hc'
    obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc''
    exact ⟨a, b, cPt, ha, hb, hc, hba.symm, hca.symm, hcb.symm⟩
  choose a b cPt ha hb hc hab hac hbc using hex
  exact ⟨⟨a, b, cPt, ha, hb, hc, hab, hac, hbc⟩⟩

/-- Disjoint union of the `(m - 1)` monomial invariants and the `∑_γ (n_γ - 3)` anchored
cross-ratio invariants. -/
abbrev InvariantIndex {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    {P : VertexMotifPartition V m c} (anc : CrossRatioAnchor P) :=
  Fin (m - 1) ⊕ Σ γ : Fin c, {d : V // d ∈ anc.freeSet γ}

theorem card_invariantIndex {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    {P : VertexMotifPartition V m c} (anc : CrossRatioAnchor P) :
    Fintype.card (InvariantIndex anc) = P.numConstantsOfMotion := by
  simp only [InvariantIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_coe, anc.card_freeSet, VertexMotifPartition.numConstantsOfMotion]

/-- Phase-space cross-ratio invariant `c_{a,b,c,d}(e^{iθ})` as a function of real phases `θ`. -/
noncomputable def phaseCrossRatio {V : Type*} (a b cPt d : V) (θ : V → ℝ) : ℂ :=
  oscillatorCrossRatio a b cPt d (torusPoint θ)

private lemma phaseCrossRatio_partial_d {V : Type*} [DecidableEq V] {a b cPt d : V}
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ cPt) (θ : V → ℝ)
    (hcb : torusPoint θ cPt ≠ torusPoint θ b) (hda_z : torusPoint θ d ≠ torusPoint θ a) :
    HasDerivAt (fun t : ℝ ↦ phaseCrossRatio a b cPt d (Function.update θ d t))
      (I * torusPoint θ d *
        ((torusPoint θ cPt - torusPoint θ a) * (torusPoint θ b - torusPoint θ a)) /
        ((torusPoint θ cPt - torusPoint θ b) * (torusPoint θ d - torusPoint θ a) ^ 2))
      (θ d) := by
  have hz : ∀ t : ℝ, torusPoint (Function.update θ d t) a = torusPoint θ a ∧
      torusPoint (Function.update θ d t) b = torusPoint θ b ∧
      torusPoint (Function.update θ d t) cPt = torusPoint θ cPt ∧
      torusPoint (Function.update θ d t) d = Complex.exp (I * (t : ℂ)) := fun t ↦ by
    simp [torusPoint_apply, Function.update_of_ne hda.symm, Function.update_of_ne hdb.symm,
      Function.update_of_ne hdc.symm]
  have hfun : (fun t : ℝ ↦ phaseCrossRatio a b cPt d (Function.update θ d t)) =
      fun t : ℝ ↦ ((torusPoint θ cPt - torusPoint θ a) / (torusPoint θ cPt - torusPoint θ b)) *
        ((Complex.exp (I * (t : ℂ)) - torusPoint θ b) /
          (Complex.exp (I * (t : ℂ)) - torusPoint θ a)) := funext fun t ↦ by
    simp only [phaseCrossRatio, oscillatorCrossRatio_apply, (hz t).1, (hz t).2.1,
      (hz t).2.2.1, (hz t).2.2.2, div_mul_div_comm]
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ))) (I * torusPoint θ d) (θ d) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I (θ d) := by
      have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (θ d) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (θ d) (hasDerivAt_id (θ d))).congr_deriv
          (by simp)
      simpa using hof.const_mul I
    simpa [torusPoint_apply, mul_comm] using h1.cexp
  have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ)) - torusPoint θ b)
      (I * torusPoint θ d) (θ d) := hexp.sub_const _
  have hden : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ)) - torusPoint θ a)
      (I * torusPoint θ d) (θ d) := hexp.sub_const _
  have hne : Complex.exp (I * (θ d : ℂ)) - torusPoint θ a ≠ 0 := by
    simpa [torusPoint_apply] using sub_ne_zero.mpr hda_z
  have hquot := (hnum.fun_div hden hne).const_mul
    ((torusPoint θ cPt - torusPoint θ a) / (torusPoint θ cPt - torusPoint θ b))
  refine hquot.congr_deriv ?_
  have hcb' : torusPoint θ cPt - torusPoint θ b ≠ 0 := sub_ne_zero.mpr hcb
  have hda' : torusPoint θ d - torusPoint θ a ≠ 0 := sub_ne_zero.mpr hda_z
  simp only [torusPoint_apply] at hcb' hda' ⊢
  field_simp [hcb', hda']
  ring

private lemma phaseCrossRatio_partial_d_ne_zero {V : Type*} {a b cPt d : V} (θ : V → ℝ)
    (hca : torusPoint θ cPt ≠ torusPoint θ a) (hcb : torusPoint θ cPt ≠ torusPoint θ b)
    (hba : torusPoint θ b ≠ torusPoint θ a) (hda_z : torusPoint θ d ≠ torusPoint θ a) :
    I * torusPoint θ d *
      ((torusPoint θ cPt - torusPoint θ a) * (torusPoint θ b - torusPoint θ a)) /
      ((torusPoint θ cPt - torusPoint θ b) * (torusPoint θ d - torusPoint θ a) ^ 2) ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_)
    (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hba)))
    (mul_ne_zero (sub_ne_zero.mpr hcb) (pow_ne_zero 2 (sub_ne_zero.mpr hda_z)))
  rw [torusPoint_apply]
  exact Complex.exp_ne_zero _

/-- Complex Jacobian / gradient row of the `q = (m - 1) + ∑_γ (n_γ - 3)` constants of motion
at phase vector `θ : V → ℝ` (for monomial invariants: `ν_η`; for anchored cross-ratio
invariants: partial derivatives `∂(c_{a_γ,b_γ,c_γ,d} ∘ torusPoint) / ∂θ_j`). -/
noncomputable def invariantGradRow {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (anc : CrossRatioAnchor M.part) (θ : V → ℝ) :
    InvariantIndex anc → V → ℂ
  | Sum.inl η, j => (M.consecMonomialExp η j : ℂ)
  | Sum.inr ⟨γ, d⟩, j =>
      deriv (fun t : ℝ ↦ phaseCrossRatio (anc.a γ) (anc.b γ) (anc.cPt γ) d.1
        (Function.update θ j t)) (θ j)

/-- **Functional independence (Jacobian full row rank)** of the
`q = (m - 1) + ∑_γ (n_γ - 3)` constants of motion (Section III.C, Eq. for `q = N - n`):
whenever the consecutive monomial frequencies are nonzero and the oscillators in each cross-ratio
motif have pairwise distinct phases on `S^1`, the `q` complex gradient vectors
`invariantGradRow M anc θ` are `ℂ`-linearly independent in `V → ℂ`. -/
theorem ModularKuramotoGraph.linearIndependent_invariantGradRow {V : Type*} [Fintype V]
    [DecidableEq V] {m c : ℕ} (M : ModularKuramotoGraph V m c) (anc : CrossRatioAnchor M.part)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) (θ : V → ℝ)
    (hdist : ∀ γ : Fin c, ∀ u ∈ M.part.crossRatioPart γ, ∀ v ∈ M.part.crossRatioPart γ,
      u ≠ v → torusPoint θ u ≠ torusPoint θ v) :
    LinearIndependent ℂ (invariantGradRow M anc θ) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  have hcr_zero : ∀ γ : Fin c, ∀ d : {d : V // d ∈ anc.freeSet γ},
      coeff (Sum.inr ⟨γ, d⟩) = 0 := by
    intro γ d
    have hd_mem : d.1 ∈ M.part.crossRatioPart γ :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2))
    have hdc : d.1 ≠ anc.cPt γ := (Finset.mem_erase.mp d.2).1
    have hdb : d.1 ≠ anc.b γ := (Finset.mem_erase.mp (Finset.mem_erase.mp d.2).2).1
    have hda : d.1 ≠ anc.a γ :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp d.2).2).2).1
    have hpt := congr_fun hsum d.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have hmono0 : ∀ η : Fin (m - 1), invariantGradRow M anc θ (Sum.inl η) d.1 = 0 := fun η ↦ by
      simp only [invariantGradRow, ModularKuramotoGraph.consecMonomialExp_apply]
      have hnot : ∀ τ : Fin m, M.monomialExp τ d.1 = 0 := fun τ ↦ by
        by_contra hne
        have hM := (M.monomialExp_ne_zero_iff τ d.1).mp hne
        exact Finset.disjoint_left.mp (M.part.disjoint_monomial_crossRatio τ γ) hM hd_mem
      simp [hnot]
    have hother0 : ∀ γ' : Fin c, ∀ d' : {d : V // d ∈ anc.freeSet γ'},
        (⟨γ', d'⟩ : Σ γ : Fin c, {d : V // d ∈ anc.freeSet γ}) ≠ ⟨γ, d⟩ →
        invariantGradRow M anc θ (Sum.inr ⟨γ', d'⟩) d.1 = 0 := fun γ' d' hne ↦ by
      have hna : d.1 ≠ anc.a γ' := fun h ↦ by
        have hγ : γ = γ' := M.part.crossRatioPart_unique hd_mem (h ▸ anc.ha γ')
        subst hγ; exact hda h
      have hnb : d.1 ≠ anc.b γ' := fun h ↦ by
        have hγ : γ = γ' := M.part.crossRatioPart_unique hd_mem (h ▸ anc.hb γ')
        subst hγ; exact hdb h
      have hnc : d.1 ≠ anc.cPt γ' := fun h ↦ by
        have hγ : γ = γ' := M.part.crossRatioPart_unique hd_mem (h ▸ anc.hc γ')
        subst hγ; exact hdc h
      have hnd : d.1 ≠ d'.1 := fun h ↦ by
        have hd'_mem : d'.1 ∈ M.part.crossRatioPart γ' :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d'.2))
        have hγ : γ = γ' := M.part.crossRatioPart_unique hd_mem (h ▸ hd'_mem)
        subst hγ; exact hne (congrArg (Sigma.mk γ) (Subtype.ext h.symm))
      have hconst : (fun t : ℝ ↦ phaseCrossRatio (anc.a γ') (anc.b γ') (anc.cPt γ') d'.1
          (Function.update θ d.1 t)) = fun _ ↦ phaseCrossRatio (anc.a γ') (anc.b γ') (anc.cPt γ')
          d'.1 θ := funext fun t ↦ by
        simp [phaseCrossRatio, oscillatorCrossRatio_apply, torusPoint_apply,
          Function.update_of_ne hna.symm, Function.update_of_ne hnb.symm,
          Function.update_of_ne hnc.symm, Function.update_of_ne hnd.symm]
      simp [invariantGradRow, hconst]
    have hterm : ∑ i : InvariantIndex anc, coeff i * invariantGradRow M anc θ i d.1 =
        coeff (Sum.inr ⟨γ, d⟩) * invariantGradRow M anc θ (Sum.inr ⟨γ, d⟩) d.1 := by
      rw [Finset.sum_eq_single (Sum.inr ⟨γ, d⟩)]
      · rintro (η | ⟨γ', d'⟩) _ hne
        · simp [hmono0 η]
        · have hne' : (⟨γ', d'⟩ : Σ γ : Fin c, {d : V // d ∈ anc.freeSet γ}) ≠ ⟨γ, d⟩ :=
            fun h ↦ hne (congrArg Sum.inr h)
          simp [hother0 γ' d' hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm] at hpt
    have hderiv_eq : invariantGradRow M anc θ (Sum.inr ⟨γ, d⟩) d.1 =
        I * torusPoint θ d.1 *
          ((torusPoint θ (anc.cPt γ) - torusPoint θ (anc.a γ)) *
            (torusPoint θ (anc.b γ) - torusPoint θ (anc.a γ))) /
          ((torusPoint θ (anc.cPt γ) - torusPoint θ (anc.b γ)) *
            (torusPoint θ d.1 - torusPoint θ (anc.a γ)) ^ 2) :=
      (phaseCrossRatio_partial_d hda hdb hdc θ
        (hdist γ _ (anc.hc γ) _ (anc.hb γ) (anc.hbc γ).symm)
        (hdist γ _ hd_mem _ (anc.ha γ) hda)).deriv
    have hderiv_ne : invariantGradRow M anc θ (Sum.inr ⟨γ, d⟩) d.1 ≠ 0 := by
      rw [hderiv_eq]
      exact phaseCrossRatio_partial_d_ne_zero θ
        (hdist γ _ (anc.hc γ) _ (anc.ha γ) (anc.hac γ).symm)
        (hdist γ _ (anc.hc γ) _ (anc.hb γ) (anc.hbc γ).symm)
        (hdist γ _ (anc.hb γ) _ (anc.ha γ) (anc.hab γ).symm)
        (hdist γ _ hd_mem _ (anc.ha γ) hda)
    exact (mul_eq_zero.mp hpt).resolve_right hderiv_ne
  have hmono_c : ∀ j : V,
      ∑ ε : Fin (m - 1), coeff (Sum.inl ε) * (M.consecMonomialExp ε j : ℂ) = 0 := fun j ↦ by
    have hj := congr_fun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type] at hj
    have hcr0 : ∑ x : Σ γ : Fin c, {d : V // d ∈ anc.freeSet γ},
        coeff (Sum.inr x) * invariantGradRow M anc θ (Sum.inr x) j = 0 :=
      Finset.sum_eq_zero fun ⟨γ, d⟩ _ ↦ by simp [hcr_zero γ d]
    rw [hcr0, add_zero] at hj
    simpa [invariantGradRow] using hj
  rintro (η | ⟨γ, d⟩)
  · have hsum_re : ∑ ε : Fin (m - 1), (coeff (Sum.inl ε)).re • M.consecMonomialExp ε = 0 := by
      ext j
      have hj := congrArg Complex.re (hmono_c j)
      simpa [Complex.re_sum, Complex.mul_re] using hj
    have hsum_im : ∑ ε : Fin (m - 1), (coeff (Sum.inl ε)).im • M.consecMonomialExp ε = 0 := by
      ext j
      have hj := congrArg Complex.im (hmono_c j)
      simpa [Complex.im_sum, Complex.mul_im] using hj
    have hli := (M.linearIndependent_consecMonomialExp hfreq).2
    have hre0 := Fintype.linearIndependent_iff.mp hli _ hsum_re η
    have him0 := Fintype.linearIndependent_iff.mp hli _ hsum_im η
    exact Complex.ext hre0 him0
  · exact hcr_zero γ d

/-- Unique reconstruction of an oscillator `z d` from its anchored cross-ratio
`c_{a_γ,b_γ,c_γ,d}` and the anchor values (in particular recovering the `∑_γ (n_γ - 3)` non-anchor
oscillators `d ∈ anc.freeSet γ`). -/
theorem CrossRatioAnchor.free_eq_of_crossRatio_eq {V : Type*} [Fintype V] [DecidableEq V]
    {m c : ℕ} {P : VertexMotifPartition V m c} (anc : CrossRatioAnchor P)
    {z z' : V → ℂ} (γ : Fin c)
    (ha : z (anc.a γ) = z' (anc.a γ)) (hb : z (anc.b γ) = z' (anc.b γ))
    (hc : z (anc.cPt γ) = z' (anc.cPt γ))
    (hab : z (anc.a γ) ≠ z (anc.b γ)) (hac : z (anc.a γ) ≠ z (anc.cPt γ))
    (hbc : z (anc.b γ) ≠ z (anc.cPt γ))
    {d : V} (hda : z d ≠ z (anc.a γ)) (hda' : z' d ≠ z' (anc.a γ))
    (hcr : oscillatorCrossRatio (anc.a γ) (anc.b γ) (anc.cPt γ) d z =
      oscillatorCrossRatio (anc.a γ) (anc.b γ) (anc.cPt γ) d z') :
    z d = z' d := by
  simp only [oscillatorCrossRatio_apply, ← ha, ← hb, ← hc] at hcr
  have h1 : z (anc.cPt γ) - z (anc.a γ) ≠ 0 := sub_ne_zero.mpr hac.symm
  have h2 : z (anc.cPt γ) - z (anc.b γ) ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h3 : z d - z (anc.a γ) ≠ 0 := sub_ne_zero.mpr hda
  have h4 : z' d - z (anc.a γ) ≠ 0 := sub_ne_zero.mpr (ha ▸ hda')
  have hmul : (z (anc.cPt γ) - z (anc.a γ)) * (z d - z (anc.b γ)) *
      ((z (anc.cPt γ) - z (anc.b γ)) * (z' d - z (anc.a γ))) =
      (z (anc.cPt γ) - z (anc.a γ)) * (z' d - z (anc.b γ)) *
      ((z (anc.cPt γ) - z (anc.b γ)) * (z d - z (anc.a γ))) := by
    have := (div_eq_div_iff (mul_ne_zero h2 h3) (mul_ne_zero h2 h4)).mp hcr
    exact this
  have hfac : (z (anc.cPt γ) - z (anc.a γ)) * (z (anc.cPt γ) - z (anc.b γ)) *
      (z (anc.b γ) - z (anc.a γ)) * (z d - z' d) = 0 := by
    linear_combination hmul
  have hnz : (z (anc.cPt γ) - z (anc.a γ)) * (z (anc.cPt γ) - z (anc.b γ)) *
      (z (anc.b γ) - z (anc.a γ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) (sub_ne_zero.mpr hab.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)

/-! ### 3. Joint intended-domain non-vacuity witness (`N = 8, m = 2, c = 1, p = 1`) -/

/-- Explicit 8-vertex partition into two monomial motifs `M_0 = {0, 1}`, `M_1 = {2}`, one
cross-ratio motif `C_0 = {3, 4, 5, 6}` of size 4, and one non-integrable vertex `P = {7}`
(`N = 8`, `m = 2`, `c = 1`, `n = 6`, `q = 2`). -/
def jointWitnessPartition : VertexMotifPartition (Fin 8) 2 1 where
  monomialPart := ![({0, 1} : Finset (Fin 8)), ({2} : Finset (Fin 8))]
  crossRatioPart := ![({3, 4, 5, 6} : Finset (Fin 8))]
  nonIntegrablePart := ({7} : Finset (Fin 8))
  monomialPart_nonempty := fun τ ↦ by fin_cases τ <;> decide
  four_le_crossRatioCard := fun γ ↦ by fin_cases γ; decide
  disjoint_monomial := fun {τ₁ τ₂} h ↦ by
    fin_cases τ₁ <;> fin_cases τ₂ <;> first | exact absurd rfl h | decide
  disjoint_crossRatio := fun {γ₁ γ₂} h ↦ by
    fin_cases γ₁; fin_cases γ₂; exact absurd rfl h
  disjoint_monomial_crossRatio := fun τ γ ↦ by fin_cases τ <;> fin_cases γ <;> decide
  disjoint_monomial_nonIntegrable := fun τ ↦ by fin_cases τ <;> decide
  disjoint_crossRatio_nonIntegrable := fun γ ↦ by fin_cases γ; decide
  mem_parts := fun v ↦ by
    fin_cases v
    · exact Or.inl ⟨0, by decide⟩
    · exact Or.inl ⟨0, by decide⟩
    · exact Or.inl ⟨1, by decide⟩
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inr (by decide))

/-- Non-degenerate `ModularKuramotoGraph` on `Fin 8` with nonzero couplings, nonzero natural
frequencies, and all three motif classes (`M`, `C`, `P`) simultaneously nonempty. -/
noncomputable def jointWitnessGraph : ModularKuramotoGraph (Fin 8) 2 1 where
  part := jointWitnessPartition
  monomialExp := fun τ j ↦
    if τ = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 2 then 1 else 0)
  monomialExp_ne_zero_iff := fun τ j ↦ by
    fin_cases τ <;> fin_cases j <;> simp [jointWitnessPartition]
  blockMatB := Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0
  blockMatB_blockDiag := fun j k h ↦ by
    simp only [Matrix.of_apply]
    split_ifs with h01
    · exfalso; exact h 0 ⟨by simp [h01.1, jointWitnessPartition],
        by simp [h01.2, jointWitnessPartition]⟩
    · rfl
  diag_blockMatB := fun j ↦ by fin_cases j <;> simp
  blockLagBeta := 0
  blockLagBeta_blockDiag := fun _ _ _ ↦ rfl
  blockLagBeta_lt_pi_div_two := fun _ _ _ _ _ ↦ by
    simp only [Matrix.zero_apply, sub_self, abs_zero]
    positivity
  crossWeightC := Matrix.of fun k _ ↦ if k = 7 then 1 else 0
  crossLagChi := 0
  crossLagChi_lt_pi_div_two := fun _ _ ↦ by
    simp only [Matrix.zero_apply, abs_zero]
    positivity
  refVertex := fun _ ↦ 3
  refVertex_mem := fun γ ↦ by fin_cases γ; decide
  baseFreq := fun j ↦ if j.1 < 3 then 1 else if j.1 < 7 then 2 else 3
  nonIntegrableWeight := Matrix.of fun j k ↦ if j = 7 ∧ k = 0 then 1 else 0
  diag_nonIntegrableWeight := fun j ↦ by fin_cases j <;> simp
  nonIntegrableLag := 0
  diag_nonIntegrableLag := fun _ ↦ rfl

/-- Joint intended-domain non-vacuity witness: `jointWitnessGraph` satisfies every hypothesis of
Table I, Table II, dimension accounting (`N = 8 = 6 + 2`), and full-rank functional independence
of the `q = 2` constants of motion simultaneously on explicit `(M, elimIdx, anc, θ₀)`. -/
theorem table2_joint_intended_domain_nonvacuity :
    ∃ (M : ModularKuramotoGraph (Fin 8) 2 1) (elimIdx : Fin 1 → Fin 8)
      (anc : CrossRatioAnchor M.part) (θ₀ : Fin 8 → ℝ),
      (∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) ∧
      (∀ η : Fin 1, M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) ∧
      M.part.origDim = 8 ∧
      M.part.reducedDim = 6 ∧
      M.part.numConstantsOfMotion = 2 ∧
      Fintype.card (InvariantIndex anc) = 2 ∧
      LinearIndependent ℂ (invariantGradRow M anc θ₀) ∧
      (∀ τ : Fin 2, IsMonomialMotif M.toKuramotoGraph (M.part.monomialPart τ)) ∧
      (∀ γ : Fin 1, IsCrossRatioMotif (interactionMatrix M.toKuramotoGraph) M.natFreq
        (M.part.crossRatioPart γ) (M.crossCouplingA γ)) := by
  let M := jointWitnessGraph
  let elimIdx : Fin 1 → Fin 8 := fun _ ↦ 0
  let anc : CrossRatioAnchor M.part :=
    { a := fun _ ↦ 3, b := fun _ ↦ 4, cPt := fun _ ↦ 5,
      ha := fun γ ↦ by fin_cases γ; decide,
      hb := fun γ ↦ by fin_cases γ; decide,
      hc := fun γ ↦ by fin_cases γ; decide,
      hab := fun _ ↦ by decide,
      hac := fun _ ↦ by decide,
      hbc := fun _ ↦ by decide }
  let θ₀ : Fin 8 → ℝ := fun j ↦ (j.1 : ℝ) * (Real.pi / 4)
  have hfreq : ∀ η : Fin 1, M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0 := fun η ↦ by
    fin_cases η
    have hnotC : (2 : Fin 8) ∉ M.part.crossRatioUnion := by
      simp [M, jointWitnessGraph, jointWitnessPartition]
    have hnat2 : M.natFreq 2 = 1 := by
      rw [M.natFreq_of_not_mem_crossRatioUnion hnotC]
      simp [M, jointWitnessGraph]
    have hm : M.monomialFreq ⟨1, by omega⟩ = 1 := by
      rw [ModularKuramotoGraph.monomialFreq_apply, Finset.sum_eq_single 2]
      · have he2 : M.monomialExp ⟨1, by omega⟩ 2 = 1 := by simp [M, jointWitnessGraph]
        rw [he2, hnat2, one_mul]
      · intro b _ hb2
        have heb : M.monomialExp ⟨1, by omega⟩ b = 0 := by simp [M, jointWitnessGraph, hb2]
        rw [heb, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hm.symm ▸ one_ne_zero
  have hdist : ∀ γ : Fin 1, ∀ u ∈ M.part.crossRatioPart γ, ∀ v ∈ M.part.crossRatioPart γ,
      u ≠ v → torusPoint θ₀ u ≠ torusPoint θ₀ v := by
    intro γ u hu v hv huv hEq
    fin_cases γ
    have hu' : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
      simpa [M, jointWitnessGraph, jointWitnessPartition] using hu
    have hv' : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
      simpa [M, jointWitnessGraph, jointWitnessPartition] using hv
    rw [torusPoint_apply, torusPoint_apply, Complex.exp_eq_exp_iff_exists_int] at hEq
    obtain ⟨k, hk⟩ := hEq
    have hdiff : (u.1 : ℝ) * (Real.pi / 4) - (v.1 : ℝ) * (Real.pi / 4) = k * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero,
        add_zero, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, θ₀] at him
      linarith
    have hdiv : ((u.1 : ℝ) - (v.1 : ℝ)) = 8 * (k : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      apply mul_right_cancel₀ hpi
      linarith
    have hcast : ((u.1 : ℤ) - (v.1 : ℤ)) = 8 * k := by
      exact_mod_cast hdiv
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | omega
  have hli : LinearIndependent ℂ (invariantGradRow M anc θ₀) :=
    M.linearIndependent_invariantGradRow anc hfreq θ₀ hdist
  exact ⟨M, elimIdx, anc, θ₀, fun η ↦ by fin_cases η; decide, hfreq,
    by simp [M, jointWitnessGraph, VertexMotifPartition.origDim_eq_card],
    by simp [M, jointWitnessGraph, jointWitnessPartition, VertexMotifPartition.reducedDim],
    by simp [M, jointWitnessGraph, jointWitnessPartition,
      VertexMotifPartition.numConstantsOfMotion],
    by rw [card_invariantIndex]; simp [M, jointWitnessGraph, jointWitnessPartition,
      VertexMotifPartition.numConstantsOfMotion],
    hli, fun τ ↦ M.isMonomialMotif τ, fun γ ↦ M.isCrossRatioMotif γ⟩

end Papers.arxiv_2607_02617
