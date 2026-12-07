module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2606_07852.Characters
public import Papers.arxiv_2606_07852.QuditOperators
public import Papers.arxiv_2606_07852.Subspaces
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Quantum Channels, Affine Filtering POVMs, Subspaces, and LPs

This module defines all primary mathematical structures and optimization problems studied in
Sections 2.2 and 3 of arXiv:2606.07852v2:

1. Classical-quantum channels `CQChannel`, pure-state channels `PureStateChannel`, and the codeword
   channel `codewordPureStateChannel`.
2. Unambiguous state discrimination (`USDPOVM`, `optimalUSDInconclusiveProb`) and codeword
   filtering (`CodewordFilteringPOVM`).
3. Affine filtering measurements `AffineFilteringPOVM`, feasibility
   `AffineFilteringPOVM.IsFeasible`, reward functions `canonicalReward`, the SDP objective
   `affineFilteringSDPObj`, and `optimalAffineFilteringSDP`.
4. Euclidean codeword spans `codewordSpan`, `notCosetCodewordSpan`, orthogonal projection matrices
   `projMatrix`, and the subspace-operator predicate `ActsOnSubspace`.
5. Gram correlation `gramCorr`, Gram eigenvalues `gramEigenvalue`, inverse-eigenvalue coset weights
   `etaValue`, and the primal (`betaLP`, `thetaLP`) and dual (`dualLP`) linear programs.

## Main declarations

- `Papers.arxiv_2606_07852.CQChannel`, `PureStateChannel`, `codewordPureStateChannel`
- `Papers.arxiv_2606_07852.USDPOVM`, `CodewordFilteringPOVM`, `AffineFilteringPOVM`
- `Papers.arxiv_2606_07852.canonicalReward`, `affineFilteringSDPObj`,
  `optimalAffineFilteringSDP`
- `Papers.arxiv_2606_07852.codewordSpan`, `notCosetCodewordSpan`, `projMatrix`,
  `ActsOnSubspace`
- `Papers.arxiv_2606_07852.gramCorr`, `gramEigenvalue`, `etaValue`
- `Papers.arxiv_2606_07852.betaLPObj`, `IsBetaLPFeasible`, `optimalBetaLP`
- `Papers.arxiv_2606_07852.thetaLPObj`, `IsThetaLPFeasible`, `optimalThetaLP`
- `Papers.arxiv_2606_07852.dualLPObj`, `IsDualLPFeasible`, `optimalDualLP`

## Source correspondence

- `main.tex` (lines 558–622): Definitions 2.1–2.6.
- `affine_povm_lp.tex`: Definition 3.1,
  `SDP main`, `W`, `W_{~V_s}`, `\kappa_\chi`, `\eta_V`, `\beta`-LP, `\theta`-LP, Dual LP.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Classical-quantum channels and pure-state channels -/

/-- A classical-quantum (CQ) channel mapping inputs `x : 𝒳` to density matrices on `n`. -/
@[ext]
structure CQChannel (𝒳 n : Type*) [Fintype n] [DecidableEq n] where
  /-- Output density matrix `ρ_x` associated with classical input `x : 𝒳`. -/
  state : 𝒳 → Matrix n n ℂ
  /-- Every output state `ρ_x` is a density matrix (PSD with unit trace). -/
  isDensityMatrix : ∀ x, (state x).IsDensityMatrix

/-- A pure-state classical-quantum channel (PSC) mapping inputs `x : 𝒳` to unit vectors. -/
@[ext]
structure PureStateChannel (𝒳 n : Type*) [Fintype n] [DecidableEq n] where
  /-- Output pure-state vector `|ψ_x⟩` associated with classical input `x : 𝒳`. -/
  vec : 𝒳 → n → ℂ
  /-- Every output vector `|ψ_x⟩` has unit norm (`⟨ψ_x | ψ_x⟩ = 1`). -/
  inner_self_eq_one : ∀ x, star (vec x) ⬝ᵥ vec x = 1

namespace PureStateChannel

variable {𝒳 n : Type*} [Fintype n] [DecidableEq n]

/-- Coercion of a pure-state channel `x ↦ |ψ_x⟩` to the CQ channel `x ↦ |ψ_x⟩⟨ψ_x|`. -/
def toCQChannel (W : PureStateChannel 𝒳 n) : CQChannel 𝒳 n where
  state x := pureStateProjector (W.vec x)
  isDensityMatrix x := isDensityMatrix_pureStateProjector (W.inner_self_eq_one x)

theorem toCQChannel_def (W : PureStateChannel 𝒳 n) :
    W.toCQChannel =
      ⟨fun x ↦ pureStateProjector (W.vec x),
        fun x ↦ isDensityMatrix_pureStateProjector (W.inner_self_eq_one x)⟩ := by rfl

@[simp, grind =]
theorem toCQChannel_state (W : PureStateChannel 𝒳 n) (x : 𝒳) :
    W.toCQChannel.state x = pureStateProjector (W.vec x) := by rfl

end PureStateChannel

section CodewordChannel

variable {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]

/-- The canonical pure-state channel `c ↦ |ψ_c⟩ = X^c QFT^{⊗ |I|} |ψ⟩` for a linear code `C`
and normalized seed state `ψ`. -/
def codewordPureStateChannel (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) : PureStateChannel C (I → ZMod q) where
  vec c := codewordState ψ c.1
  inner_self_eq_one c := inner_codewordState_self_eq_one hψ c.1

theorem codewordPureStateChannel_def (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) :
    codewordPureStateChannel C ψ hψ =
      ⟨fun c ↦ codewordState ψ c.1, fun c ↦ inner_codewordState_self_eq_one hψ c.1⟩ := by rfl

@[simp, grind =]
theorem codewordPureStateChannel_vec (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) (c : C) :
    (codewordPureStateChannel C ψ hψ).vec c = codewordState ψ c.1 := by rfl

end CodewordChannel

/-! ### USD POVMs and codeword filtering measurements -/

/-- Unambiguous state discrimination (USD) POVM `({Π_x}_{x ∈ 𝒳}, Π_e)`. -/
@[ext]
structure USDPOVM (𝒳 n : Type*) [Fintype n] where
  /-- Measurement operator `Π_x` identifying input `x : 𝒳`. -/
  «Π» : 𝒳 → Matrix n n ℂ
  /-- Inconclusive (erasure) measurement operator `Π_e`. -/
  «Π_e» : Matrix n n ℂ

namespace USDPOVM

variable {𝒳 n : Type*} [Fintype 𝒳] [Fintype n] [DecidableEq n]

/-- Feasibility predicates for a USD POVM `M` on a pure-state channel `W`. -/
structure IsFeasible (M : USDPOVM 𝒳 n) (W : PureStateChannel 𝒳 n) : Prop where
  /-- Zero error probability of misidentifying `x'` as `x ≠ x'`. -/
  unambiguous : ∀ x x' : 𝒳, x ≠ x' → (M.«Π» x * pureStateProjector (W.vec x')).trace = 0
  /-- POVM completeness relation `∑_x Π_x + Π_e = 1`. -/
  complete : (∑ x : 𝒳, M.«Π» x) + M.«Π_e» = 1
  /-- Every identification operator `Π_x` is positive semidefinite. -/
  posSemidef : ∀ x : 𝒳, (M.«Π» x).PosSemidef
  /-- The inconclusive outcome operator `Π_e` is positive semidefinite. -/
  posSemidef_erasure : M.«Π_e».PosSemidef

theorem isFeasible_iff (M : USDPOVM 𝒳 n) (W : PureStateChannel 𝒳 n) :
    M.IsFeasible W ↔
      (∀ x x' : 𝒳, x ≠ x' → (M.«Π» x * pureStateProjector (W.vec x')).trace = 0) ∧
        (∑ x : 𝒳, M.«Π» x) + M.«Π_e» = 1 ∧
        (∀ x : 𝒳, (M.«Π» x).PosSemidef) ∧
        M.«Π_e».PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end USDPOVM

section OptimalUSD

variable {𝒳 n : Type*} [Fintype n] [DecidableEq n]

/-- The trivial USD POVM that always outputs the inconclusive outcome (`Π_x = 0`, `Π_e = 1`). -/
def trivialUSDPOVM : USDPOVM 𝒳 n where
  «Π» _ := 0
  «Π_e» := 1

@[simp, grind =]
theorem «trivialUSDPOVM_Π» (x : 𝒳) : (trivialUSDPOVM : USDPOVM 𝒳 n).«Π» x = 0 := by rfl

@[simp, grind =]
theorem «trivialUSDPOVM_Π_e» : (trivialUSDPOVM : USDPOVM 𝒳 n).«Π_e» = 1 := by rfl

variable [Fintype 𝒳]

/-- Average inconclusive probability `|𝒳|⁻¹ ∑_x Re Tr(Π_e |ψ_x⟩⟨ψ_x|)` of a USD POVM. -/
def usdInconclusiveProb (W : PureStateChannel 𝒳 n) (M : USDPOVM 𝒳 n) : ℝ :=
  (Fintype.card 𝒳 : ℝ)⁻¹ * ∑ x : 𝒳, RCLike.re (M.«Π_e» * pureStateProjector (W.vec x)).trace

theorem usdInconclusiveProb_def (W : PureStateChannel 𝒳 n) (M : USDPOVM 𝒳 n) :
    usdInconclusiveProb W M =
      (Fintype.card 𝒳 : ℝ)⁻¹ *
        ∑ x : 𝒳, RCLike.re (M.«Π_e» * pureStateProjector (W.vec x)).trace := by rfl

/-- Optimal USD SDP value: infimum of average inconclusive probability over feasible USD POVMs. -/
def optimalUSDInconclusiveProb (W : PureStateChannel 𝒳 n) : ℝ :=
  sInf (usdInconclusiveProb W '' {M : USDPOVM 𝒳 n | M.IsFeasible W})

theorem optimalUSDInconclusiveProb_def (W : PureStateChannel 𝒳 n) :
    optimalUSDInconclusiveProb W =
      sInf (usdInconclusiveProb W '' {M : USDPOVM 𝒳 n | M.IsFeasible W}) := by rfl

end OptimalUSD

section CodewordFiltering

variable {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]

/-- A codeword filtering measurement POVM `({Π_c}_{c ∈ C}, Π_e)` for a local linear code `C`. -/
abbrev CodewordFilteringPOVM (C : TauCeti.LinearCode (ZMod q) I) :=
  USDPOVM C (I → ZMod q)

namespace CodewordFilteringPOVM

variable {C : TauCeti.LinearCode (ZMod q) I} [Fintype C]

/-- Feasibility of a codeword filtering POVM `M` for `C` and seed state `ψ`. -/
structure IsFeasibleForSeed (M : CodewordFilteringPOVM C) (ψ : (I → ZMod q) → ℂ) : Prop where
  /-- Zero error probability of misidentifying codeword `c'` as `c ≠ c'`. -/
  unambiguous :
    ∀ c c' : C, c ≠ c' → (M.«Π» c * pureStateProjector (codewordState ψ c'.1)).trace = 0
  /-- POVM completeness relation `∑_c Π_c + Π_e = 1`. -/
  complete : (∑ c : C, M.«Π» c) + M.«Π_e» = 1
  /-- Every codeword identification operator `Π_c` is positive semidefinite. -/
  posSemidef : ∀ c : C, (M.«Π» c).PosSemidef
  /-- The inconclusive outcome operator `Π_e` is positive semidefinite. -/
  posSemidef_erasure : M.«Π_e».PosSemidef

theorem isFeasibleForSeed_iff (M : CodewordFilteringPOVM C) (ψ : (I → ZMod q) → ℂ) :
    M.IsFeasibleForSeed ψ ↔
      (∀ c c' : C, c ≠ c' → (M.«Π» c * pureStateProjector (codewordState ψ c'.1)).trace = 0) ∧
        (∑ c : C, M.«Π» c) + M.«Π_e» = 1 ∧
        (∀ c : C, (M.«Π» c).PosSemidef) ∧
        M.«Π_e».PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end CodewordFilteringPOVM

end CodewordFiltering

/-! ### Affine filtering POVMs and SDP (Definition 3.1) -/

/-- An affine filtering measurement POVM `({Π_{V, s}}, Π_e)` indexed by subspaces
`V : Submodule (ZMod q) C` and syndrome cosets `s : C ⧸ V` (Definition 3.1). -/
@[ext]
structure AffineFilteringPOVM {q : ℕ} (I : Type*) [Fintype I] [DecidableEq I]
    (C : TauCeti.LinearCode (ZMod q) I) where
  /-- Measurement operator `Π_{V, s}` for affine subspace `affineCoset V s`. -/
  «Π» : (V : Submodule (ZMod q) C) → (C ⧸ V) → Matrix (I → ZMod q) (I → ZMod q) ℂ
  /-- Erasure (inconclusive) measurement operator `Π_e`. -/
  «Π_e» : Matrix (I → ZMod q) (I → ZMod q) ℂ

section AffineFiltering

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

namespace AffineFilteringPOVM

variable {C : TauCeti.LinearCode (ZMod q) I}

/-- The aggregated subspace measurement operator `Π_V = ∑_{s ∈ C ⧸ V} Π_{V, s}`. -/
def subspaceOp (M : AffineFilteringPOVM I C) (V : Submodule (ZMod q) C) :
    Matrix (I → ZMod q) (I → ZMod q) ℂ :=
  ∑ s ∈ syndromeCosets V, M.«Π» V s

theorem subspaceOp_def (M : AffineFilteringPOVM I C) (V : Submodule (ZMod q) C) :
    M.subspaceOp V = ∑ s ∈ syndromeCosets V, M.«Π» V s := by rfl

/-- Feasibility predicates for an affine filtering POVM `M` on codeword states generated by `ψ`
(Eq. `(SDP main)`). -/
structure IsFeasible (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) : Prop where
  /-- Affine filtering unambiguity: `Tr(Π_{V, s} |ψ_c⟩⟨ψ_c|) = 0` whenever `c ∉ V_s`. -/
  unambiguous :
    ∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V, ∀ c : C,
      c ∉ affineCoset V s →
      (M.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace = 0
  /-- POVM completeness: `∑_{V < ⊤} ∑_{s} Π_{V, s} + Π_e = 1`. -/
  complete :
    (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, M.«Π» V s) + M.«Π_e» = 1
  /-- Every conclusive operator `Π_{V, s}` is positive semidefinite. -/
  posSemidef :
    ∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V, (M.«Π» V s).PosSemidef
  /-- The erasure operator `Π_e` is positive semidefinite. -/
  posSemidef_erasure : M.«Π_e».PosSemidef

theorem isFeasible_iff (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) :
    M.IsFeasible ψ ↔
      (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V, ∀ c : C,
        c ∉ affineCoset V s →
        (M.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace = 0) ∧
      ((∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, M.«Π» V s) + M.«Π_e» = 1) ∧
      (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V, (M.«Π» V s).PosSemidef) ∧
      M.«Π_e».PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsFeasible.posSemidef_subspaceOp {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hM : M.IsFeasible ψ) {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) :
    (M.subspaceOp V).PosSemidef := by
  rw [subspaceOp_def]
  exact Finset.sum_induction (fun s ↦ M.«Π» V s) Matrix.PosSemidef
    (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero (fun s hs ↦ hM.posSemidef V hV s hs)

theorem IsFeasible.sum_subspaceOp_add_erasure {M : AffineFilteringPOVM I C}
    {ψ : (I → ZMod q) → ℂ} (hM : M.IsFeasible ψ) :
    (∑ V ∈ properCodeSubspaces C, M.subspaceOp V) + M.«Π_e» = 1 := by
  simpa only [subspaceOp_def] using hM.complete

end AffineFilteringPOVM

/-- The trivial affine filtering POVM that always outputs the erasure outcome. -/
def trivialAffineFilteringPOVM (C : TauCeti.LinearCode (ZMod q) I) : AffineFilteringPOVM I C where
  «Π» _ _ := 0
  «Π_e» := 1

@[simp, grind =]
theorem «trivialAffineFilteringPOVM_Π» (C : TauCeti.LinearCode (ZMod q) I)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (trivialAffineFilteringPOVM C).«Π» V s = 0 := by rfl

@[simp, grind =]
theorem «trivialAffineFilteringPOVM_Π_e» (C : TauCeti.LinearCode (ZMod q) I) :
    (trivialAffineFilteringPOVM C).«Π_e» = 1 := by rfl

theorem isFeasible_trivialAffineFilteringPOVM (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) :
    (trivialAffineFilteringPOVM C).IsFeasible ψ where
  unambiguous _ _ _ _ _ _ := by simp
  complete := by simp
  posSemidef _ _ _ _ := PosSemidef.zero
  posSemidef_erasure := PosSemidef.one

end AffineFiltering

section CanonicalReward

variable {q : ℕ} {I : Type*}

/-- The canonical linear-equation reward `R(V) = dim(C) - dim(V)`. -/
def canonicalReward (C : TauCeti.LinearCode (ZMod q) I) (V : Submodule (ZMod q) C) : ℝ :=
  ((Module.finrank (ZMod q) C - Module.finrank (ZMod q) V : ℕ) : ℝ)

theorem canonicalReward_def (C : TauCeti.LinearCode (ZMod q) I) (V : Submodule (ZMod q) C) :
    canonicalReward C V =
      ((Module.finrank (ZMod q) C - Module.finrank (ZMod q) V : ℕ) : ℝ) := by rfl

theorem canonicalReward_nonneg (C : TauCeti.LinearCode (ZMod q) I) (V : Submodule (ZMod q) C) :
    0 ≤ canonicalReward C V :=
  Nat.cast_nonneg _

end CanonicalReward

section AffineFilteringObjective

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The SDP objective `f_SDP(M)` for an affine filtering POVM `M` and reward function `R`. -/
def affineFilteringSDPObj (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) (M : AffineFilteringPOVM I C) : ℝ :=
  (((codewords C).card : ℝ))⁻¹ *
    ∑ c ∈ codewords C, ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
      RCLike.re (M.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace * R V

theorem affineFilteringSDPObj_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) (M : AffineFilteringPOVM I C) :
    affineFilteringSDPObj C ψ R M =
      (((codewords C).card : ℝ))⁻¹ *
        ∑ c ∈ codewords C, ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
          RCLike.re (M.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace * R V := by
  rfl

/-- The optimal affine filtering SDP value `OPT_SDP` (`sSup` over feasible POVMs). -/
def optimalAffineFilteringSDP (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) : ℝ :=
  sSup (affineFilteringSDPObj C ψ R '' {M : AffineFilteringPOVM I C | M.IsFeasible ψ})

theorem optimalAffineFilteringSDP_def (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (R : Submodule (ZMod q) C → ℝ) :
    optimalAffineFilteringSDP C ψ R =
      sSup (affineFilteringSDPObj C ψ R ''
        {M : AffineFilteringPOVM I C | M.IsFeasible ψ}) := by
  rfl

end AffineFilteringObjective

/-! ### Codeword spans, orthogonal projectors, and `ℒ(U)` operators -/

section SubspaceProjectors

/-- Orthogonal projection matrix `P_U` onto a subspace `U ≤ EuclideanSpace ℂ n`. -/
def projMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  Matrix.toEuclideanLin.symm (U.starProjection : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)

theorem projMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMatrix U =
      Matrix.toEuclideanLin.symm
        (U.starProjection : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := by rfl

section ProjMatrixAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp, grind =]
theorem toEuclideanLin_projMatrix (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    Matrix.toEuclideanLin (projMatrix U) = (U.starProjection : _ →ₗ[ℂ] _) := by
  rw [projMatrix_def, LinearEquiv.apply_symm_apply]

theorem toEuclideanLin_projMatrix_apply (U : Submodule ℂ (EuclideanSpace ℂ n))
    (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (projMatrix U) v = U.starProjection v := by
  simp

theorem projMatrix_mulVec (U : Submodule ℂ (EuclideanSpace ℂ n)) (v : EuclideanSpace ℂ n) :
    projMatrix U *ᵥ v.ofLp = (U.starProjection v).ofLp := by
  have h := congrArg WithLp.ofLp (toEuclideanLin_projMatrix_apply U v)
  change (Matrix.toLpLin 2 2 (projMatrix U) v).ofLp = (U.starProjection v).ofLp at h
  rwa [Matrix.toLpLin_apply] at h

theorem isHermitian_projMatrix (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMatrix U).IsHermitian :=
  Matrix.isSymmetric_toEuclideanLin_iff.mp (by
    rw [toEuclideanLin_projMatrix]
    exact U.starProjection_isSymmetric)

@[simp, grind =]
theorem projMatrix_conjTranspose (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMatrix U)ᴴ = projMatrix U :=
  isHermitian_projMatrix U

@[simp, grind =]
theorem projMatrix_mul_projMatrix (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMatrix U * projMatrix U = projMatrix U := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (projMatrix U * projMatrix U) = Matrix.toLpLin 2 2 (projMatrix U)
  rw [Matrix.toLpLin_mul_same]
  refine LinearMap.ext fun v ↦ ?_
  change Matrix.toEuclideanLin (projMatrix U) (Matrix.toEuclideanLin (projMatrix U) v) =
    Matrix.toEuclideanLin (projMatrix U) v
  rw [toEuclideanLin_projMatrix_apply, toEuclideanLin_projMatrix_apply,
    U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem v)]

theorem projMatrix_orthogonal (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMatrix Uᗮ = 1 - projMatrix U := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_projMatrix, map_sub]
  refine LinearMap.ext fun v ↦ ?_
  change Uᗮ.starProjection v =
    Matrix.toLpLin 2 2 (1 : Matrix n n ℂ) v - Matrix.toEuclideanLin (projMatrix U) v
  rw [Matrix.toLpLin_one, toEuclideanLin_projMatrix_apply]
  simp [Submodule.starProjection_orthogonal_val]

theorem posSemidef_projMatrix (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMatrix U).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_projMatrix U) fun x ↦ ?_
  let vx : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ (projMatrix U *ᵥ x) = ⟪vx, U.starProjection vx⟫_ℂ := by
    have hmul : star x ⬝ᵥ (projMatrix U *ᵥ x) = star vx.ofLp ⬝ᵥ (U.starProjection vx).ofLp := by
      rw [projMatrix_mulVec]
    rw [hmul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  have hidem : ⟪vx, U.starProjection vx⟫_ℂ = ⟪U.starProjection vx, U.starProjection vx⟫_ℂ := by
    calc ⟪vx, U.starProjection vx⟫_ℂ
        = ⟪vx, U.starProjection (U.starProjection vx)⟫_ℂ := by
            rw [U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem vx)]
      _ = ⟪U.starProjection vx, U.starProjection vx⟫_ℂ :=
          (U.starProjection_isSymmetric vx (U.starProjection vx)).symm
  rw [hdot, hidem, inner_self_eq_norm_sq_to_K]
  positivity

theorem posSemidef_one_sub_projMatrix (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    (1 - projMatrix U).PosSemidef := by
  rw [← projMatrix_orthogonal]
  exact posSemidef_projMatrix Uᗮ

theorem projMatrix_mul_pureStateProjector_mul_of_mem {U : Submodule ℂ (EuclideanSpace ℂ n)}
    {v : EuclideanSpace ℂ n} (hv : v ∈ U) :
    projMatrix U * pureStateProjector v.ofLp * projMatrix U = pureStateProjector v.ofLp := by
  nth_rw 2 [← projMatrix_conjTranspose U]
  rw [mul_pureStateProjector_mul_conjTranspose, projMatrix_mulVec,
    U.starProjection_eq_self_iff.mpr hv]

end ProjMatrixAPI

/-- Predicate stating that `A : Matrix n n ℂ` lies in `ℒ(U)`: its range is contained in `U` and
it vanishes on `Uᗮ`. -/
def ActsOnSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℂ (EuclideanSpace ℂ n)) (A : Matrix n n ℂ) : Prop :=
  (∀ v : EuclideanSpace ℂ n, Matrix.toEuclideanLin A v ∈ U) ∧
    (∀ v ∈ Uᗮ, Matrix.toEuclideanLin A v = 0)

theorem actsOnSubspace_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℂ (EuclideanSpace ℂ n)) (A : Matrix n n ℂ) :
    ActsOnSubspace U A =
      ((∀ v : EuclideanSpace ℂ n, Matrix.toEuclideanLin A v ∈ U) ∧
        (∀ v ∈ Uᗮ, Matrix.toEuclideanLin A v = 0)) := by rfl

theorem actsOnSubspace_iff_projMatrix_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Submodule ℂ (EuclideanSpace ℂ n)) (A : Matrix n n ℂ) :
    ActsOnSubspace U A ↔ projMatrix U * A * projMatrix U = A := by
  constructor
  · rintro ⟨hrange, hker⟩
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun v ↦ ?_
    have hprojv : v - U.starProjection v ∈ Uᗮ := U.sub_starProjection_mem_orthogonal v
    have hAv : Matrix.toEuclideanLin A (U.starProjection v) = Matrix.toEuclideanLin A v := by
      have hsub : Matrix.toEuclideanLin A (v - U.starProjection v) = 0 := hker _ hprojv
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub.symm
    change Matrix.toLpLin 2 2 (projMatrix U * A * projMatrix U) v = Matrix.toEuclideanLin A v
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    change Matrix.toEuclideanLin (projMatrix U)
      (Matrix.toEuclideanLin A (Matrix.toEuclideanLin (projMatrix U) v)) =
      Matrix.toEuclideanLin A v
    simp_rw [toEuclideanLin_projMatrix_apply]
    rw [hAv, U.starProjection_eq_self_iff.mpr (hrange v)]
  · intro h
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [← h]
      change Matrix.toLpLin 2 2 (projMatrix U * A * projMatrix U) v ∈ U
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      change Matrix.toEuclideanLin (projMatrix U)
        (Matrix.toEuclideanLin A (Matrix.toEuclideanLin (projMatrix U) v)) ∈ U
      rw [toEuclideanLin_projMatrix_apply]
      exact U.starProjection_apply_mem _
    · rw [← h]
      change Matrix.toLpLin 2 2 (projMatrix U * A * projMatrix U) v = 0
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      change Matrix.toEuclideanLin (projMatrix U)
        (Matrix.toEuclideanLin A (Matrix.toEuclideanLin (projMatrix U) v)) = 0
      simp_rw [toEuclideanLin_projMatrix_apply]
      rw [(U.starProjection_apply_eq_zero_iff).mpr hv, map_zero, map_zero]

section CodewordSpans

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The complex span `W = span { |ψ_c⟩ : c ∈ C }` inside `EuclideanSpace ℂ (I → ZMod q)`. -/
def codewordSpan (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (I → ZMod q)) :=
  Submodule.span ℂ (Set.range fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1))

theorem codewordSpan_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    codewordSpan C ψ =
      Submodule.span ℂ (Set.range fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) := by rfl

theorem mem_codewordSpan_of_codeword (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (c : C) :
    WithLp.toLp 2 (codewordState ψ c.1) ∈ codewordSpan C ψ :=
  Submodule.subset_span ⟨c, rfl⟩

/-- The span `W_{~V_s} = span { |ψ_c⟩ : c ∈ C \ V_s }` of codewords outside `affineCoset V s`. -/
def notCosetCodewordSpan (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    Submodule ℂ (EuclideanSpace ℂ (I → ZMod q)) :=
  Submodule.span ℂ
    ((fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) '' {c : C | c ∉ affineCoset V s})

theorem notCosetCodewordSpan_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    notCosetCodewordSpan C ψ V s =
      Submodule.span ℂ
        ((fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) ''
          {c : C | c ∉ affineCoset V s}) := by rfl

theorem notCosetCodewordSpan_le_codewordSpan (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    notCosetCodewordSpan C ψ V s ≤ codewordSpan C ψ := by
  rw [notCosetCodewordSpan_def, codewordSpan_def]
  exact Submodule.span_mono (Set.image_subset_range _ _)

end CodewordSpans

end SubspaceProjectors

/-! ### Gram eigenvalues and LP formulations -/

section GramCorrelation

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- The codeword correlation function `g(c) = ⟨ψ_0 | ψ_c⟩`. -/
def gramCorr (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) : ℂ :=
  star (codewordState ψ 0) ⬝ᵥ codewordState ψ c

theorem gramCorr_def (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) :
    gramCorr ψ c = star (codewordState ψ 0) ⬝ᵥ codewordState ψ c := by rfl

/-- The Gram eigenvalue `κ_χ = Re ∑_{c ∈ C} g(c) χ(c)` (proved real and nonnegative in
`CharacterBasis.lean`). -/
def gramEigenvalue (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) : ℝ :=
  RCLike.re (∑ c ∈ codewords C, gramCorr ψ c.1 * χ c)

theorem gramEigenvalue_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) :
    gramEigenvalue C ψ χ = RCLike.re (∑ c ∈ codewords C, gramCorr ψ c.1 * χ c) := by rfl

end GramCorrelation

section LPDefinitions

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- Inverse-eigenvalue weight `η_V(M) = ∑_{χ ∈ V_M^⊥} κ_χ⁻¹` for dual coset `M`. -/
def etaValue (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (V : Submodule (ZMod q) C) (M : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  ∑ χ ∈ dualCosetFinset V M, (κ χ)⁻¹

theorem etaValue_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (V : Submodule (ZMod q) C) (M : AddChar C ℂ ⧸ charAnnihilator V) :
    etaValue C κ V M = ∑ χ ∈ dualCosetFinset V M, (κ χ)⁻¹ := by rfl

/-- Objective of the `β`-LP (Eq. `(LP: final form)`). -/
def betaLPObj (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) : ℝ :=
  ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
    β V M *
      (((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) /
        (etaValue C κ V M * ((codewords C).card : ℝ))) * R V

theorem betaLPObj_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    betaLPObj C κ R β =
      ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
        β V M *
          (((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) /
            (etaValue C κ V M * ((codewords C).card : ℝ))) * R V := by rfl

/-- Feasibility for the `β`-LP (Eq. `(LP: final form)`). -/
def IsBetaLPFeasible (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) : Prop :=
  (∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V, 0 ≤ β V M) ∧
    (∀ χ ∈ dualChars C,
      ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
        (if χ ∈ dualCosetFinset V M then
          β V M * ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
            (etaValue C κ V M * κ χ)
        else 0) ≤ 1)

theorem isBetaLPFeasible_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    IsBetaLPFeasible C κ β =
      ((∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V, 0 ≤ β V M) ∧
        (∀ χ ∈ dualChars C,
          ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
            (if χ ∈ dualCosetFinset V M then
              β V M *
                ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
                  (etaValue C κ V M * κ χ)
            else 0) ≤ 1)) := by rfl

/-- Optimal value of the `β`-LP. -/
def optimalBetaLP (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) : ℝ :=
  sSup (betaLPObj C κ R '' {β | IsBetaLPFeasible C κ β})

theorem optimalBetaLP_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) :
    optimalBetaLP C κ R = sSup (betaLPObj C κ R '' {β | IsBetaLPFeasible C κ β}) := by rfl

/-- Objective of the `θ`-LP (Eq. `(eq:theta-LP form)`). -/
def thetaLPObj (C : TauCeti.LinearCode (ZMod q) I) (R : Submodule (ZMod q) C → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) : ℝ :=
  ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
    θ V M *
      (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
        ((codewords C).card : ℝ)) * R V

theorem thetaLPObj_def (C : TauCeti.LinearCode (ZMod q) I) (R : Submodule (ZMod q) C → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    thetaLPObj C R θ =
      ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
        θ V M *
          (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
            ((codewords C).card : ℝ)) * R V := by rfl

/-- Feasibility for the `θ`-LP (Eq. `(eq:theta-LP form)`). -/
def IsThetaLPFeasible (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) : Prop :=
  (∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V, 0 ≤ θ V M) ∧
    (∀ χ ∈ dualChars C,
      ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
        (if χ ∈ dualCosetFinset V M then θ V M else 0) ≤ κ χ)

theorem isThetaLPFeasible_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    IsThetaLPFeasible C κ θ =
      ((∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V, 0 ≤ θ V M) ∧
        (∀ χ ∈ dualChars C,
          ∑ V ∈ properCodeSubspaces C, ∑ M ∈ dualCosets V,
            (if χ ∈ dualCosetFinset V M then θ V M else 0) ≤ κ χ)) := by rfl

/-- Optimal value of the `θ`-LP. -/
def optimalThetaLP (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) : ℝ :=
  sSup (thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ})

theorem optimalThetaLP_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) :
    optimalThetaLP C κ R = sSup (thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ}) := by rfl

/-- Dual LP objective `∑_{χ ∈ \hat C} ν_χ` (Section 3.6). -/
def dualLPObj (C : TauCeti.LinearCode (ZMod q) I) (ν : AddChar C ℂ → ℝ) : ℝ :=
  ∑ χ ∈ dualChars C, ν χ

theorem dualLPObj_def (C : TauCeti.LinearCode (ZMod q) I) (ν : AddChar C ℂ → ℝ) :
    dualLPObj C ν = ∑ χ ∈ dualChars C, ν χ := by rfl

/-- Feasibility for the dual LP (Section 3.6). -/
def IsDualLPFeasible (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) (ν : AddChar C ℂ → ℝ) : Prop :=
  (∀ χ ∈ dualChars C, 0 ≤ ν χ) ∧
    (∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V,
      R V / ((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ) ≤
        ∑ χ ∈ dualCosetFinset V M, ν χ / κ χ)

theorem isDualLPFeasible_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) (ν : AddChar C ℂ → ℝ) :
    IsDualLPFeasible C κ R ν =
      ((∀ χ ∈ dualChars C, 0 ≤ ν χ) ∧
        (∀ V ∈ properCodeSubspaces C, ∀ M ∈ dualCosets V,
          R V / ((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ) ≤
            ∑ χ ∈ dualCosetFinset V M, ν χ / κ χ)) := by rfl

/-- Optimal value of the dual LP. -/
def optimalDualLP (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) : ℝ :=
  sInf (dualLPObj C '' {ν | IsDualLPFeasible C κ R ν})

theorem optimalDualLP_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) :
    optimalDualLP C κ R = sInf (dualLPObj C '' {ν | IsDualLPFeasible C κ R ν}) := by rfl

end LPDefinitions

end

end Papers.arxiv_2606_07852
