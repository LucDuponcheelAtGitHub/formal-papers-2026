module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# AC Power Network Carrier, Variable Indices, and Bus-Injection Power-Flow Equations

Core decision/constraint index types, Euclidean state spaces, and bus-injection AC power-flow
network carrier for `arXiv:2609.30173v2`:

1. **Decision and constraint indices**: unlifted state `UnliftedState`, lifted state `LiftedState`
   of dimension `2 * n_b + 1 + 2 * n_g + 2 * n_ℓ`, equality indices `EqConIdx`, inequality indices
   `IneqConIdx`, and lifted/unlifted elastic states `ElasticState` / `UnliftedElasticState`.
2. **Power network model (`ACOPFGrid`)**: slack bus `0`, non-slack buses `1..n_b`, generator
   placements, branch endpoints, complex bus admittance `G + j B`, operational bounds, and
   generation cost functions.
3. **Branch flows and nodal injections**: pairwise/branch active and reactive flows (`(2)`) and
   nodal active/reactive power injections (`(3)`, `(A28a)`–`(A28b)`).

## Main declarations

- `Papers.arxiv_2609_30173.LiftedVar`, `UnliftedVar`, `EqConIdx`, `UnliftedEqIdx`, `IneqConIdx`
- `Papers.arxiv_2609_30173.LiftedState`, `UnliftedState`, `ElasticState`, `liftedStateEquivFin`
- `Papers.arxiv_2609_30173.posPart`, `busAngle`, `unliftedBusAngle`
- `Papers.arxiv_2609_30173.ACOPFGrid`
- `Papers.arxiv_2609_30173.ACOPFGrid.admittanceMag`, `branchActiveFlow`, `branchReactiveFlow`,
  `nodalActiveInjection`, `nodalReactiveInjection`, `busGenSum`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{sec:formulation}`, `\label{eq:nodal-injections}`:
  `ACOPFGrid`, `admittanceMag`, `pairActiveFlow`, `pairReactiveFlow`, `branchActiveFlow`,
  `branchReactiveFlow`, `nodalActiveInjection`, `nodalReactiveInjection`, `busGenSum`.
- `\label{sec:theoretical}` (lifted state vector `(17)`): `LiftedVar`, `card_liftedVar`,
  `LiftedState`, `liftedStateEquivFin`, `EqConIdx`, `IneqConIdx`, `ElasticState`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open scoped BigOperators

/-! ### 1. Decision Variables, Constraint Indices, and Ambient Euclidean Spaces -/

/-- Coordinate indices for the lifted AC-OPF decision vector
`x = col(v, θ, p^g, q^g, p̃_L, q̃_L)` with slack-bus angle fixed to `θ_0 = 0`. -/
inductive LiftedVar (n_b n_g n_ℓ : ℕ) : Type
  /-- Bus voltage magnitude `v_i` for `i ∈ N_0` (`0` is the slack bus). -/
  | v (i : Fin (n_b + 1))
  /-- Non-slack bus voltage angle `θ_i` for `i ∈ N = {1, ..., n_b}`. -/
  | theta (i : Fin n_b)
  /-- Generator active power dispatch `p_g^g` for `g ∈ G`. -/
  | pGen (g : Fin n_g)
  /-- Generator reactive power dispatch `q_g^g` for `g ∈ G`. -/
  | qGen (g : Fin n_g)
  /-- Auxiliary lifted active branch power flow `p̃_ℓ` for `ℓ ∈ L`. -/
  | pFlow (ℓ : Fin n_ℓ)
  /-- Auxiliary lifted reactive branch power flow `q̃_ℓ` for `ℓ ∈ L`. -/
  | qFlow (ℓ : Fin n_ℓ)
  deriving DecidableEq

/-- Explicit sum-type decomposition of `LiftedVar n_b n_g n_ℓ`. -/
def liftedVarEquivSum (n_b n_g n_ℓ : ℕ) :
    LiftedVar n_b n_g n_ℓ ≃
      Fin (n_b + 1) ⊕ Fin n_b ⊕ Fin n_g ⊕ Fin n_g ⊕ Fin n_ℓ ⊕ Fin n_ℓ where
  toFun
    | .v i => .inl i
    | .theta i => .inr (.inl i)
    | .pGen g => .inr (.inr (.inl g))
    | .qGen g => .inr (.inr (.inr (.inl g)))
    | .pFlow ℓ => .inr (.inr (.inr (.inr (.inl ℓ))))
    | .qFlow ℓ => .inr (.inr (.inr (.inr (.inr ℓ))))
  invFun
    | .inl i => .v i
    | .inr (.inl i) => .theta i
    | .inr (.inr (.inl g)) => .pGen g
    | .inr (.inr (.inr (.inl g))) => .qGen g
    | .inr (.inr (.inr (.inr (.inl ℓ)))) => .pFlow ℓ
    | .inr (.inr (.inr (.inr (.inr ℓ)))) => .qFlow ℓ
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with i | i | g | g | ℓ | ℓ <;> rfl

/-- Finite-type instance on lifted decision variable indices. -/
instance instFintypeLiftedVar (n_b n_g n_ℓ : ℕ) : Fintype (LiftedVar n_b n_g n_ℓ) :=
  Fintype.ofEquiv _ (liftedVarEquivSum n_b n_g n_ℓ).symm

/-- The lifted state vector has dimension `2 * n_b + 1 + 2 * n_g + 2 * n_ℓ`. -/
@[simp]
theorem card_liftedVar (n_b n_g n_ℓ : ℕ) :
    Fintype.card (LiftedVar n_b n_g n_ℓ) = 2 * n_b + 1 + 2 * n_g + 2 * n_ℓ := by
  rw [Fintype.card_congr (liftedVarEquivSum n_b n_g n_ℓ)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Decomposition of a finite sum over `LiftedVar` into sums over voltage magnitudes, angles,
generator powers, and lifted branch flows. -/
theorem sum_liftedVar {n_b n_g n_ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : LiftedVar n_b n_g n_ℓ → M) :
    (∑ v : LiftedVar n_b n_g n_ℓ, f v) =
      (∑ i : Fin (n_b + 1), f (.v i)) + (∑ j : Fin n_b, f (.theta j)) +
        ((∑ g : Fin n_g, f (.pGen g)) + (∑ g : Fin n_g, f (.qGen g)) +
          (∑ ℓ : Fin n_ℓ, f (.pFlow ℓ)) + (∑ ℓ : Fin n_ℓ, f (.qFlow ℓ))) := by
  rw [← (liftedVarEquivSum n_b n_g n_ℓ).symm.sum_comp]
  simp only [Fintype.sum_sum_type, liftedVarEquivSum, Equiv.coe_fn_symm_mk]
  abel

/-- Coordinate indices for the unlifted AC-OPF decision vector `(v, θ, p^g, q^g)`. -/
inductive UnliftedVar (n_b n_g : ℕ) : Type
  /-- Bus voltage magnitude `v_i` for `i ∈ N_0`. -/
  | v (i : Fin (n_b + 1))
  /-- Non-slack bus voltage angle `θ_i` for `i ∈ N`. -/
  | theta (i : Fin n_b)
  /-- Generator active power dispatch `p_g^g`. -/
  | pGen (g : Fin n_g)
  /-- Generator reactive power dispatch `q_g^g`. -/
  | qGen (g : Fin n_g)
  deriving DecidableEq

/-- Explicit sum-type decomposition of `UnliftedVar n_b n_g`. -/
def unliftedVarEquivSum (n_b n_g : ℕ) :
    UnliftedVar n_b n_g ≃ Fin (n_b + 1) ⊕ Fin n_b ⊕ Fin n_g ⊕ Fin n_g where
  toFun
    | .v i => .inl i
    | .theta i => .inr (.inl i)
    | .pGen g => .inr (.inr (.inl g))
    | .qGen g => .inr (.inr (.inr g))
  invFun
    | .inl i => .v i
    | .inr (.inl i) => .theta i
    | .inr (.inr (.inl g)) => .pGen g
    | .inr (.inr (.inr g)) => .qGen g
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with i | i | g | g <;> rfl

/-- Finite-type instance on unlifted decision variable indices. -/
instance instFintypeUnliftedVar (n_b n_g : ℕ) : Fintype (UnliftedVar n_b n_g) :=
  Fintype.ofEquiv _ (unliftedVarEquivSum n_b n_g).symm

/-- The unlifted state vector has dimension `2 * n_b + 1 + 2 * n_g`. -/
@[simp]
theorem card_unliftedVar (n_b n_g : ℕ) :
    Fintype.card (UnliftedVar n_b n_g) = 2 * n_b + 1 + 2 * n_g := by
  rw [Fintype.card_congr (unliftedVarEquivSum n_b n_g)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Equality constraint indices for the lifted AC-OPF problem (`g̃(x) = 0`). -/
inductive EqConIdx (n_b n_ℓ : ℕ) : Type
  /-- Active branch flow consistency `p̃_ℓ - p_ℓ(v, θ) = 0`. -/
  | pFlowDef (ℓ : Fin n_ℓ)
  /-- Reactive branch flow consistency `q̃_ℓ - q_ℓ(v, θ) = 0`. -/
  | qFlowDef (ℓ : Fin n_ℓ)
  /-- Active nodal power balance `p_i^g - p_i^d - p_i(v, θ) = 0`. -/
  | pBalance (i : Fin (n_b + 1))
  /-- Reactive nodal power balance `q_i^g - q_i^d - q_i(v, θ) = 0`. -/
  | qBalance (i : Fin (n_b + 1))
  deriving DecidableEq

/-- Explicit sum-type decomposition of `EqConIdx n_b n_ℓ`. -/
def eqConIdxEquivSum (n_b n_ℓ : ℕ) :
    EqConIdx n_b n_ℓ ≃ Fin n_ℓ ⊕ Fin n_ℓ ⊕ Fin (n_b + 1) ⊕ Fin (n_b + 1) where
  toFun
    | .pFlowDef ℓ => .inl ℓ
    | .qFlowDef ℓ => .inr (.inl ℓ)
    | .pBalance i => .inr (.inr (.inl i))
    | .qBalance i => .inr (.inr (.inr i))
  invFun
    | .inl ℓ => .pFlowDef ℓ
    | .inr (.inl ℓ) => .qFlowDef ℓ
    | .inr (.inr (.inl i)) => .pBalance i
    | .inr (.inr (.inr i)) => .qBalance i
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with ℓ | ℓ | i | i <;> rfl

/-- Finite-type instance on lifted equality constraint indices. -/
instance instFintypeEqConIdx (n_b n_ℓ : ℕ) : Fintype (EqConIdx n_b n_ℓ) :=
  Fintype.ofEquiv _ (eqConIdxEquivSum n_b n_ℓ).symm

/-- Nonemptiness of `EqConIdx n_b n_ℓ` (via the slack-bus active power balance). -/
instance instNonemptyEqConIdx (n_b n_ℓ : ℕ) : Nonempty (EqConIdx n_b n_ℓ) :=
  ⟨.pBalance 0⟩

/-- Decomposition of a finite sum over `EqConIdx` into flow definitions and nodal balances. -/
theorem sum_eqConIdx {n_b n_ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : EqConIdx n_b n_ℓ → M) :
    (∑ j : EqConIdx n_b n_ℓ, f j) =
      (∑ ℓ : Fin n_ℓ, f (.pFlowDef ℓ)) + (∑ ℓ : Fin n_ℓ, f (.qFlowDef ℓ)) +
        ((∑ i : Fin (n_b + 1), f (.pBalance i)) + (∑ i : Fin (n_b + 1), f (.qBalance i))) := by
  rw [← (eqConIdxEquivSum n_b n_ℓ).symm.sum_comp]
  simp only [Fintype.sum_sum_type, eqConIdxEquivSum, Equiv.coe_fn_symm_mk]
  abel

/-- Equality constraint indices for the unlifted AC-OPF problem (`g(x) = 0`). -/
inductive UnliftedEqIdx (n_b : ℕ) : Type
  /-- Active nodal power balance at bus `i`. -/
  | pBalance (i : Fin (n_b + 1))
  /-- Reactive nodal power balance at bus `i`. -/
  | qBalance (i : Fin (n_b + 1))
  deriving DecidableEq

/-- Explicit sum-type decomposition of `UnliftedEqIdx n_b`. -/
def unliftedEqIdxEquivSum (n_b : ℕ) :
    UnliftedEqIdx n_b ≃ Fin (n_b + 1) ⊕ Fin (n_b + 1) where
  toFun
    | .pBalance i => .inl i
    | .qBalance i => .inr i
  invFun
    | .inl i => .pBalance i
    | .inr i => .qBalance i
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with i | i <;> rfl

/-- Finite-type instance on unlifted equality constraint indices. -/
instance instFintypeUnliftedEqIdx (n_b : ℕ) : Fintype (UnliftedEqIdx n_b) :=
  Fintype.ofEquiv _ (unliftedEqIdxEquivSum n_b).symm

/-- Inequality constraint indices for AC-OPF (`h(x) ≤ 0` and lifted `h̃(x) ≤ 0`). -/
inductive IneqConIdx (n_b n_g n_ℓ : ℕ) : Type
  /-- Generator active lower bound `p̲_g^g - p_g^g ≤ 0`. -/
  | pGenLower (g : Fin n_g)
  /-- Generator active upper bound `p_g^g - p̄_g^g ≤ 0`. -/
  | pGenUpper (g : Fin n_g)
  /-- Generator reactive lower bound `q̲_g^g - q_g^g ≤ 0`. -/
  | qGenLower (g : Fin n_g)
  /-- Generator reactive upper bound `q_g^g - q̄_g^g ≤ 0`. -/
  | qGenUpper (g : Fin n_g)
  /-- Bus voltage magnitude lower bound `v̲_i - v_i ≤ 0`. -/
  | vLower (i : Fin (n_b + 1))
  /-- Bus voltage magnitude upper bound `v_i - v̄_i ≤ 0`. -/
  | vUpper (i : Fin (n_b + 1))
  /-- Apparent branch thermal limit `(p_ℓ)^2 + (q_ℓ)^2 - S̄_ℓ^2 ≤ 0`. -/
  | branchApparent (ℓ : Fin n_ℓ)
  deriving DecidableEq

/-- Explicit sum-type decomposition of `IneqConIdx n_b n_g n_ℓ`. -/
def ineqConIdxEquivSum (n_b n_g n_ℓ : ℕ) :
    IneqConIdx n_b n_g n_ℓ ≃
      Fin n_g ⊕ Fin n_g ⊕ Fin n_g ⊕ Fin n_g ⊕ Fin (n_b + 1) ⊕ Fin (n_b + 1) ⊕ Fin n_ℓ where
  toFun
    | .pGenLower g => .inl g
    | .pGenUpper g => .inr (.inl g)
    | .qGenLower g => .inr (.inr (.inl g))
    | .qGenUpper g => .inr (.inr (.inr (.inl g)))
    | .vLower i => .inr (.inr (.inr (.inr (.inl i))))
    | .vUpper i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .branchApparent ℓ => .inr (.inr (.inr (.inr (.inr (.inr ℓ)))))
  invFun
    | .inl g => .pGenLower g
    | .inr (.inl g) => .pGenUpper g
    | .inr (.inr (.inl g)) => .qGenLower g
    | .inr (.inr (.inr (.inl g))) => .qGenUpper g
    | .inr (.inr (.inr (.inr (.inl i)))) => .vLower i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .vUpper i
    | .inr (.inr (.inr (.inr (.inr (.inr ℓ))))) => .branchApparent ℓ
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with g | g | g | g | i | i | ℓ <;> rfl

/-- Finite-type instance on inequality constraint indices. -/
instance instFintypeIneqConIdx (n_b n_g n_ℓ : ℕ) : Fintype (IneqConIdx n_b n_g n_ℓ) :=
  Fintype.ofEquiv _ (ineqConIdxEquivSum n_b n_g n_ℓ).symm

/-- Euclidean decision space `ℝ^{2 n_b + 1 + 2 n_g + 2 n_ℓ}` of the lifted AC-OPF problem. -/
abbrev LiftedState (n_b n_g n_ℓ : ℕ) : Type :=
  EuclideanSpace ℝ (LiftedVar n_b n_g n_ℓ)

/-- Euclidean decision space `ℝ^{2 n_b + 1 + 2 n_g}` of the unlifted AC-OPF problem. -/
abbrev UnliftedState (n_b n_g : ℕ) : Type :=
  EuclideanSpace ℝ (UnliftedVar n_b n_g)

/-- Euclidean equality-slack space `ℝ^{n_e}` for the lifted elastic AC-OPF problem. -/
abbrev EqSlack (n_b n_ℓ : ℕ) : Type :=
  EuclideanSpace ℝ (EqConIdx n_b n_ℓ)

/-- Euclidean inequality-slack space `ℝ^{n_i}` for the elastic AC-OPF problem. -/
abbrev IneqSlack (n_b n_g n_ℓ : ℕ) : Type :=
  EuclideanSpace ℝ (IneqConIdx n_b n_g n_ℓ)

/-- Ambient triple `(x, s^{g̃}, s^{h̃})` of the lifted elastic AC-OPF problem. -/
abbrev ElasticState (n_b n_g n_ℓ : ℕ) : Type :=
  LiftedState n_b n_g n_ℓ × EqSlack n_b n_ℓ × IneqSlack n_b n_g n_ℓ

/-- Ambient triple `(x, s^g, s^h)` of the unlifted elastic AC-OPF problem. -/
abbrev UnliftedElasticState (n_b n_g n_ℓ : ℕ) : Type :=
  UnliftedState n_b n_g × EuclideanSpace ℝ (UnliftedEqIdx n_b) × IneqSlack n_b n_g n_ℓ

/-- Canonical linear isometry identifying `LiftedState n_b n_g n_ℓ` with
`EuclideanSpace ℝ (Fin (2 * n_b + 1 + 2 * n_g + 2 * n_ℓ))`. -/
noncomputable def liftedStateEquivFin (n_b n_g n_ℓ : ℕ) :
    LiftedState n_b n_g n_ℓ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * n_b + 1 + 2 * n_g + 2 * n_ℓ)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Fintype.equivFinOfCardEq (card_liftedVar n_b n_g n_ℓ))

/-- Scalar positive part `[t]_+ := max(t, 0)`. -/
def posPart (t : ℝ) : ℝ := max t 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (t : ℝ) : posPart t = max t 0 := by rfl

@[simp]
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := by exact le_max_right t 0

@[simp]
theorem le_posPart_self (t : ℝ) : t ≤ posPart t := by exact le_max_left t 0

@[simp]
theorem posPart_eq_zero_iff (t : ℝ) : posPart t = 0 ↔ t ≤ 0 := by
  exact max_eq_right_iff

@[simp]
theorem posPart_le_iff (t s : ℝ) : posPart t ≤ s ↔ t ≤ s ∧ 0 ≤ s := by
  exact max_le_iff

/-- Bus voltage angle extracted from a lifted state `x`, fixing slack bus `θ_0 = 0`. -/
def busAngle {n_b n_g n_ℓ : ℕ} (x : LiftedState n_b n_g n_ℓ) (i : Fin (n_b + 1)) : ℝ :=
  Fin.cases 0 (fun j ↦ x (.theta j)) i

/-- Definitional unfolding of `busAngle`. -/
theorem busAngle_def {n_b n_g n_ℓ : ℕ} (x : LiftedState n_b n_g n_ℓ) (i : Fin (n_b + 1)) :
    busAngle x i = Fin.cases 0 (fun j ↦ x (.theta j)) i := by rfl

@[simp]
theorem busAngle_zero {n_b n_g n_ℓ : ℕ} (x : LiftedState n_b n_g n_ℓ) :
    busAngle x 0 = 0 := by rfl

@[simp]
theorem busAngle_succ {n_b n_g n_ℓ : ℕ} (x : LiftedState n_b n_g n_ℓ) (j : Fin n_b) :
    busAngle x j.succ = x (.theta j) := by rfl

/-- Bus voltage angle extracted from an unlifted state `u`, fixing slack bus `θ_0 = 0`. -/
def unliftedBusAngle {n_b n_g : ℕ} (u : UnliftedState n_b n_g) (i : Fin (n_b + 1)) : ℝ :=
  Fin.cases 0 (fun j ↦ u (.theta j)) i

/-- Definitional unfolding of `unliftedBusAngle`. -/
theorem unliftedBusAngle_def {n_b n_g : ℕ} (u : UnliftedState n_b n_g) (i : Fin (n_b + 1)) :
    unliftedBusAngle u i = Fin.cases 0 (fun j ↦ u (.theta j)) i := by rfl

@[simp]
theorem unliftedBusAngle_zero {n_b n_g : ℕ} (u : UnliftedState n_b n_g) :
    unliftedBusAngle u 0 = 0 := by rfl

@[simp]
theorem unliftedBusAngle_succ {n_b n_g : ℕ} (u : UnliftedState n_b n_g) (j : Fin n_b) :
    unliftedBusAngle u j.succ = u (.theta j) := by rfl

/-! ### 2. AC Power Network Carrier and Power-Flow Equations -/

/-- Bus-injection AC optimal power flow network data on `n_b + 1` buses (`0` is the slack bus),
`n_g` generator buses, and `n_ℓ` branches. -/
structure ACOPFGrid (n_b n_g n_ℓ : ℕ) where
  /-- Injection mapping each generator index `g` to its host bus in `N_0`. -/
  genBus : Fin n_g ↪ Fin (n_b + 1)
  /-- From-bus endpoint `i` of each branch `ℓ = (i, k) ∈ L`. -/
  branchSrc : Fin n_ℓ → Fin (n_b + 1)
  /-- To-bus endpoint `k` of each branch `ℓ = (i, k) ∈ L`. -/
  branchDst : Fin n_ℓ → Fin (n_b + 1)
  /-- Every branch connects two distinct buses (`branchSrc ℓ ≠ branchDst ℓ`). -/
  branch_ne : ∀ ℓ : Fin n_ℓ, branchSrc ℓ ≠ branchDst ℓ
  /-- Each unordered bus pair `{i, k}` is connected by at most one branch `ℓ ∈ L`. -/
  branch_undirected_inj :
    ∀ ℓ₁ ℓ₂ : Fin n_ℓ,
      ({branchSrc ℓ₁, branchDst ℓ₁} : Finset (Fin (n_b + 1))) =
        {branchSrc ℓ₂, branchDst ℓ₂} → ℓ₁ = ℓ₂
  /-- Conductance matrix `G` (real part of bus admittance `Y = G + j B`). -/
  G : Matrix (Fin (n_b + 1)) (Fin (n_b + 1)) ℝ
  /-- Susceptance matrix `B` (imaginary part of bus admittance `Y = G + j B`). -/
  B : Matrix (Fin (n_b + 1)) (Fin (n_b + 1)) ℝ
  /-- Off-diagonal admittances vanish whenever no branch connects `i` and `k`. -/
  offDiag_zero_of_no_branch :
    ∀ i k : Fin (n_b + 1), i ≠ k →
      (∀ ℓ : Fin n_ℓ,
        ¬((branchSrc ℓ = i ∧ branchDst ℓ = k) ∨ (branchSrc ℓ = k ∧ branchDst ℓ = i))) →
      G i k = 0 ∧ B i k = 0
  /-- Off-diagonal admittance magnitudes are symmetric (`|Y_{ik}|^2 = |Y_{ki}|^2`). -/
  admittanceMag_sq_symm :
    ∀ i k : Fin (n_b + 1), G i k ^ 2 + B i k ^ 2 = G k i ^ 2 + B k i ^ 2
  /-- Fixed active power demand `p_i^d` at bus `i`. -/
  pDemand : Fin (n_b + 1) → ℝ
  /-- Fixed reactive power demand `q_i^d` at bus `i`. -/
  qDemand : Fin (n_b + 1) → ℝ
  /-- Lower active power limit `p̲_g^g` at generator `g`. -/
  pGenMin : Fin n_g → ℝ
  /-- Upper active power limit `p̄_g^g` at generator `g`. -/
  pGenMax : Fin n_g → ℝ
  /-- Active generation bounds are consistent (`p̲_g^g ≤ p̄_g^g`). -/
  pGenMin_le : ∀ g : Fin n_g, pGenMin g ≤ pGenMax g
  /-- Lower reactive power limit `q̲_g^g` at generator `g`. -/
  qGenMin : Fin n_g → ℝ
  /-- Upper reactive power limit `q̄_g^g` at generator `g`. -/
  qGenMax : Fin n_g → ℝ
  /-- Reactive generation bounds are consistent (`q̲_g^g ≤ q̄_g^g`). -/
  qGenMin_le : ∀ g : Fin n_g, qGenMin g ≤ qGenMax g
  /-- Lower voltage magnitude limit `v̲_i` at bus `i`. -/
  vMin : Fin (n_b + 1) → ℝ
  /-- Upper voltage magnitude limit `v̄_i` at bus `i`. -/
  vMax : Fin (n_b + 1) → ℝ
  /-- Voltage magnitude lower limits are nonnegative (`0 ≤ v̲_i`). -/
  vMin_nonneg : ∀ i : Fin (n_b + 1), 0 ≤ vMin i
  /-- Voltage magnitude bounds are consistent (`v̲_i ≤ v̄_i`). -/
  vMin_le : ∀ i : Fin (n_b + 1), vMin i ≤ vMax i
  /-- Apparent branch flow thermal limit `S̄_ℓ` on branch `ℓ`. -/
  sMax : Fin n_ℓ → ℝ
  /-- Apparent branch thermal limits are nonnegative (`0 ≤ S̄_ℓ`). -/
  sMax_nonneg : ∀ ℓ : Fin n_ℓ, 0 ≤ sMax ℓ
  /-- Generation cost function `c_g : ℝ → ℝ` at generator `g`. -/
  genCost : Fin n_g → ℝ → ℝ

namespace ACOPFGrid

section PowerFlow
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Admittance magnitude `|Y_{ik}| = √(G_{ik}^2 + B_{ik}^2)`. -/
noncomputable def admittanceMag (i k : Fin (n_b + 1)) : ℝ :=
  Real.sqrt (grid.G i k ^ 2 + grid.B i k ^ 2)

/-- Definitional unfolding of `ACOPFGrid.admittanceMag`. -/
theorem admittanceMag_def (i k : Fin (n_b + 1)) :
    grid.admittanceMag i k = Real.sqrt (grid.G i k ^ 2 + grid.B i k ^ 2) := by rfl

@[simp]
theorem admittanceMag_nonneg (i k : Fin (n_b + 1)) : 0 ≤ grid.admittanceMag i k := by
  exact Real.sqrt_nonneg _

theorem admittanceMag_symm (i k : Fin (n_b + 1)) :
    grid.admittanceMag i k = grid.admittanceMag k i := by
  rw [admittanceMag_def, admittanceMag_def, grid.admittanceMag_sq_symm i k]

theorem sq_admittanceMag (i k : Fin (n_b + 1)) :
    grid.admittanceMag i k ^ 2 = grid.G i k ^ 2 + grid.B i k ^ 2 := by
  rw [admittanceMag_def]
  exact Real.sq_sqrt (by positivity)

/-- Admittance magnitude `|Y_{ik}|` along branch `ℓ = (i, k)`. -/
noncomputable def branchAdmittanceMag (ℓ : Fin n_ℓ) : ℝ :=
  grid.admittanceMag (grid.branchSrc ℓ) (grid.branchDst ℓ)

/-- Definitional unfolding of `ACOPFGrid.branchAdmittanceMag`. -/
theorem branchAdmittanceMag_def (ℓ : Fin n_ℓ) :
    grid.branchAdmittanceMag ℓ = grid.admittanceMag (grid.branchSrc ℓ) (grid.branchDst ℓ) := by rfl

/-- Set `L_i` of branches incident to bus `i`. -/
def incidentBranches (i : Fin (n_b + 1)) : Finset (Fin n_ℓ) :=
  Finset.univ.filter fun ℓ ↦ grid.branchSrc ℓ = i ∨ grid.branchDst ℓ = i

/-- Definitional unfolding of `ACOPFGrid.incidentBranches`. -/
theorem incidentBranches_def (i : Fin (n_b + 1)) :
    grid.incidentBranches i =
      Finset.univ.filter fun ℓ ↦ grid.branchSrc ℓ = i ∨ grid.branchDst ℓ = i := by rfl

@[simp]
theorem mem_incidentBranches_iff {i : Fin (n_b + 1)} {ℓ : Fin n_ℓ} :
    ℓ ∈ grid.incidentBranches i ↔ grid.branchSrc ℓ = i ∨ grid.branchDst ℓ = i := by
  simp [incidentBranches]

/-- Pairwise active power flow term `v_i v_k (G_{ik} cos(θ_i - θ_k) + B_{ik} sin(θ_i - θ_k))`. -/
noncomputable def pairActiveFlow (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) : ℝ :=
  v i * v k * (grid.G i k * Real.cos (θ i - θ k) + grid.B i k * Real.sin (θ i - θ k))

/-- Definitional unfolding of `ACOPFGrid.pairActiveFlow`. -/
theorem pairActiveFlow_def (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) :
    grid.pairActiveFlow v θ i k =
      v i * v k * (grid.G i k * Real.cos (θ i - θ k) + grid.B i k * Real.sin (θ i - θ k)) := by rfl

/-- Pairwise reactive power flow term `v_i v_k (G_{ik} sin(θ_i - θ_k) - B_{ik} cos(θ_i - θ_k))`. -/
noncomputable def pairReactiveFlow (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) : ℝ :=
  v i * v k * (grid.G i k * Real.sin (θ i - θ k) - grid.B i k * Real.cos (θ i - θ k))

/-- Definitional unfolding of `ACOPFGrid.pairReactiveFlow`. -/
theorem pairReactiveFlow_def (v θ : Fin (n_b + 1) → ℝ) (i k : Fin (n_b + 1)) :
    grid.pairReactiveFlow v θ i k =
      v i * v k * (grid.G i k * Real.sin (θ i - θ k) - grid.B i k * Real.cos (θ i - θ k)) := by rfl

@[simp]
theorem pairActiveFlow_self (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) :
    grid.pairActiveFlow v θ i i = grid.G i i * v i ^ 2 := by
  simp [pairActiveFlow_def]
  ring

@[simp]
theorem pairReactiveFlow_self (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) :
    grid.pairReactiveFlow v θ i i = -grid.B i i * v i ^ 2 := by
  simp [pairReactiveFlow_def]
  ring

/-- Active power flow `p_ℓ(v, θ)` on branch `ℓ = (i, k)`. -/
noncomputable def branchActiveFlow (v θ : Fin (n_b + 1) → ℝ) (ℓ : Fin n_ℓ) : ℝ :=
  grid.pairActiveFlow v θ (grid.branchSrc ℓ) (grid.branchDst ℓ)

/-- Definitional unfolding of `ACOPFGrid.branchActiveFlow`. -/
theorem branchActiveFlow_def (v θ : Fin (n_b + 1) → ℝ) (ℓ : Fin n_ℓ) :
    grid.branchActiveFlow v θ ℓ =
      grid.pairActiveFlow v θ (grid.branchSrc ℓ) (grid.branchDst ℓ) := by rfl

/-- Reactive power flow `q_ℓ(v, θ)` on branch `ℓ = (i, k)`. -/
noncomputable def branchReactiveFlow (v θ : Fin (n_b + 1) → ℝ) (ℓ : Fin n_ℓ) : ℝ :=
  grid.pairReactiveFlow v θ (grid.branchSrc ℓ) (grid.branchDst ℓ)

/-- Definitional unfolding of `ACOPFGrid.branchReactiveFlow`. -/
theorem branchReactiveFlow_def (v θ : Fin (n_b + 1) → ℝ) (ℓ : Fin n_ℓ) :
    grid.branchReactiveFlow v θ ℓ =
      grid.pairReactiveFlow v θ (grid.branchSrc ℓ) (grid.branchDst ℓ) := by rfl

/-- Nodal active power injection `p_i(v, θ) = ∑_k v_i v_k (G_{ik} cos θ_{ik} + B_{ik} sin θ_{ik})`
at bus `i`. -/
noncomputable def nodalActiveInjection (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) : ℝ :=
  ∑ k : Fin (n_b + 1), grid.pairActiveFlow v θ i k

/-- Definitional unfolding of `ACOPFGrid.nodalActiveInjection`. -/
theorem nodalActiveInjection_def (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) :
    grid.nodalActiveInjection v θ i = ∑ k : Fin (n_b + 1), grid.pairActiveFlow v θ i k := by rfl

/-- Nodal reactive power injection `q_i(v, θ) = ∑_k v_i v_k (G_{ik} sin θ_{ik} - B_{ik} cos θ_{ik})`
at bus `i`. -/
noncomputable def nodalReactiveInjection (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) : ℝ :=
  ∑ k : Fin (n_b + 1), grid.pairReactiveFlow v θ i k

/-- Definitional unfolding of `ACOPFGrid.nodalReactiveInjection`. -/
theorem nodalReactiveInjection_def (v θ : Fin (n_b + 1) → ℝ) (i : Fin (n_b + 1)) :
    grid.nodalReactiveInjection v θ i = ∑ k : Fin (n_b + 1), grid.pairReactiveFlow v θ i k := by rfl

/-- Active or reactive generation injected at bus `i` (`genVal g` if `i = genBus g`, `0` else). -/
def busGenSum (genVal : Fin n_g → ℝ) (i : Fin (n_b + 1)) : ℝ :=
  ∑ g : Fin n_g, if grid.genBus g = i then genVal g else 0

/-- Definitional unfolding of `ACOPFGrid.busGenSum`. -/
theorem busGenSum_def (genVal : Fin n_g → ℝ) (i : Fin (n_b + 1)) :
    grid.busGenSum genVal i = ∑ g : Fin n_g, if grid.genBus g = i then genVal g else 0 := by rfl

@[simp]
theorem busGenSum_genBus (genVal : Fin n_g → ℝ) (g : Fin n_g) :
    grid.busGenSum genVal (grid.genBus g) = genVal g := by
  rw [busGenSum_def, Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    simp [grid.genBus.injective.ne hg']
  · intro hg
    exact absurd (Finset.mem_univ g) hg

end PowerFlow

end ACOPFGrid

end Papers.arxiv_2609_30173
