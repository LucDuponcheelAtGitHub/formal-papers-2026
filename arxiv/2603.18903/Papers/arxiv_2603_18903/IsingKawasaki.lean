module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Ising Lattice Gas under Kawasaki Dynamics and Robust Configurations

Formalization of the lattice-gas Kawasaki dynamics and robustness framework of Baldassarri and
de Jongh: the lattice box $\Lambda = \{0, 1, \dots, L\}^2$, interior boundary
$\partial^- \Lambda$, interior $\Lambda_0$, Hamiltonian $H(\eta)$, partition function $Z_\beta$,
Gibbs measure $\mu(\eta)$, oriented bond updates $T_b$, Metropolis kernel $P_\beta(\eta, \eta')$,
communication height $\Phi$, stability level $V_\eta$, robust configurations (`IsRobust`), the
boundary-touching rectangle counterexample (`not_lemma_robust_rectangle_boundary_counterexample`),
and interior confinement `isRobust_subset_interiorBox` (Section 2.2, Definition 2.1, Lemma 2.1,
`Final_2.0__October_2025_.tex:280-439`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2603_18903

open Finset

public section

/-! ## 1. Lattice Box, Boundary, Interior, and Configurations -/

/-- The finite two-dimensional square lattice box $\Lambda = \{0, 1, \dots, L\}^2$. -/
abbrev Box (L : ℕ) : Type := Fin (L + 1) × Fin (L + 1)

/-- The $\ell^1$ (Manhattan) distance between two lattice sites in $\Lambda$. -/
@[expose]
def manhattanDist {L : ℕ} (x y : Box L) : ℕ :=
  Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val)
theorem manhattanDist_def {L : ℕ} :
    @manhattanDist L = fun x y ↦
      Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) := by rfl
@[simp] theorem manhattanDist_apply {L : ℕ} (x y : Box L) :
    manhattanDist x y =
      Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) := by rfl

theorem manhattanDist_symm {L : ℕ} (x y : Box L) : manhattanDist x y = manhattanDist y x := by
  simp only [manhattanDist_apply]; omega
theorem manhattanDist_eq_zero_iff {L : ℕ} (x y : Box L) : manhattanDist x y = 0 ↔ x = y := by
  simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff]; omega

/-- The interior boundary $\partial^- \Lambda$ of sites in $\Lambda$ adjacent to $\mathbb{Z}^2
\setminus \Lambda$. -/
def interiorBoundary (L : ℕ) : Finset (Box L) :=
  Finset.univ.filter fun x ↦ x.1.val = 0 ∨ x.1.val = L ∨ x.2.val = 0 ∨ x.2.val = L
theorem interiorBoundary_def (L : ℕ) :
    interiorBoundary L =
      Finset.univ.filter fun x ↦ x.1.val = 0 ∨ x.1.val = L ∨ x.2.val = 0 ∨ x.2.val = L := by rfl
@[simp] theorem mem_interiorBoundary {L : ℕ} (x : Box L) :
    x ∈ interiorBoundary L ↔ x.1.val = 0 ∨ x.1.val = L ∨ x.2.val = 0 ∨ x.2.val = L := by
  simp [interiorBoundary]

/-- The interior $\Lambda_0 = \Lambda \setminus \partial^- \Lambda$ of the box. -/
def interiorBox (L : ℕ) : Finset (Box L) :=
  Finset.univ.filter fun x ↦ 1 ≤ x.1.val ∧ x.1.val < L ∧ 1 ≤ x.2.val ∧ x.2.val < L
theorem interiorBox_def (L : ℕ) :
    interiorBox L =
      Finset.univ.filter fun x ↦ 1 ≤ x.1.val ∧ x.1.val < L ∧ 1 ≤ x.2.val ∧ x.2.val < L := by rfl
@[simp] theorem mem_interiorBox {L : ℕ} (x : Box L) :
    x ∈ interiorBox L ↔ 1 ≤ x.1.val ∧ x.1.val < L ∧ 1 ≤ x.2.val ∧ x.2.val < L := by
  simp [interiorBox]
theorem interiorBox_eq_sdiff (L : ℕ) : interiorBox L = Finset.univ \ interiorBoundary L := by
  ext x; simp only [mem_interiorBox, mem_sdiff, mem_univ, true_and, mem_interiorBoundary]
  have hx1 : x.1.val ≤ L := Nat.lt_succ_iff.mp x.1.isLt
  have hx2 : x.2.val ≤ L := Nat.lt_succ_iff.mp x.2.isLt
  omega

/-- A lattice-gas occupation configuration $\eta \in \mathcal{X} = \{0, 1\}^\Lambda$. -/
abbrev Config (L : ℕ) : Type := Box L → Bool
/-- The all-empty configuration $\eta \equiv 0$. -/
def emptyConfig (L : ℕ) : Config L := fun _ ↦ false
@[simp] theorem emptyConfig_apply (L : ℕ) (x : Box L) : emptyConfig L x = false := by rfl
/-- The all-occupied configuration $\eta^* \equiv 1$ on $\Lambda$. -/
def fullConfig (L : ℕ) : Config L := fun _ ↦ true
@[simp] theorem fullConfig_apply (L : ℕ) (x : Box L) : fullConfig L x = true := by rfl

/-! ## 2. Interior Bonds, Hamiltonian, Partition Function, and Gibbs Measure -/

/-- Predicate characterizing unoriented nearest-neighbor bonds $\{x, y\} \in \Lambda_0^*$. -/
@[expose]
def IsInteriorBond (L : ℕ) (e : Sym2 (Box L)) : Prop :=
  Sym2.lift ⟨fun x y ↦ x ∈ interiorBox L ∧ y ∈ interiorBox L ∧ manhattanDist x y = 1,
    fun x y ↦ propext
      ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, by rw [manhattanDist_symm]; exact h⟩,
       fun ⟨hy, hx, h⟩ ↦ ⟨hx, hy, by rw [manhattanDist_symm]; exact h⟩⟩⟩ e
@[simp] theorem isInteriorBond_mk {L : ℕ} (x y : Box L) :
    IsInteriorBond L s(x, y) ↔
      x ∈ interiorBox L ∧ y ∈ interiorBox L ∧ manhattanDist x y = 1 := by rfl
/-- Decidability of `IsInteriorBond L e`. -/
scoped instance instDecidableIsInteriorBond (L : ℕ) (e : Sym2 (Box L)) :
    Decidable (IsInteriorBond L e) :=
  Sym2.recOnSubsingleton e fun x y ↦ by rw [isInteriorBond_mk]; infer_instance
/-- Unoriented nearest-neighbor bonds $\Lambda_0^*$ inside the interior $\Lambda_0$. -/
abbrev InteriorBond (L : ℕ) : Type := {e : Sym2 (Box L) // IsInteriorBond L e}

/-- The finite set of sites in $\Lambda$ occupied by $\eta$. -/
def occupiedSites (L : ℕ) (η : Config L) : Finset (Box L) :=
  Finset.univ.filter fun x ↦ η x = true
@[simp] theorem mem_occupiedSites {L : ℕ} {η : Config L} {x : Box L} :
    x ∈ occupiedSites L η ↔ η x = true := by simp [occupiedSites]
/-- The finite set of interior bonds $\{x, y\} \in \Lambda_0^*$ with both endpoints occupied. -/
def occupiedBonds (L : ℕ) (η : Config L) : Finset (InteriorBond L) :=
  Finset.univ.filter fun b ↦ ∀ x ∈ b.1, η x = true
@[simp] theorem mem_occupiedBonds {L : ℕ} {η : Config L} {b : InteriorBond L} :
    b ∈ occupiedBonds L η ↔ ∀ x ∈ b.1, η x = true := by simp [occupiedBonds]

/-- The Ising lattice-gas Hamiltonian
$H(\eta) = -U \sum_{\{x, y\} \in \Lambda_0^*} \eta(x)\eta(y) + \Delta \sum_{x \in \Lambda} \eta(x)$.
-/
def hamiltonian (U Δ : ℝ) {L : ℕ} (η : Config L) : ℝ :=
  -U * ((occupiedBonds L η).card : ℝ) + Δ * ((occupiedSites L η).card : ℝ)
theorem hamiltonian_def (U Δ : ℝ) {L : ℕ} :
    @hamiltonian U Δ L = fun η ↦
      -U * ((occupiedBonds L η).card : ℝ) + Δ * ((occupiedSites L η).card : ℝ) := by rfl
@[simp] theorem hamiltonian_empty (U Δ : ℝ) (L : ℕ) :
    hamiltonian U Δ (emptyConfig L) = 0 := by
  have hb : occupiedBonds L (emptyConfig L) = ∅ := by
    ext ⟨e, _⟩; induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_occupiedBonds, emptyConfig_apply, notMem_empty, iff_false, not_forall]
      exact ⟨x, Sym2.mem_mk_left x y, by decide⟩
  simp [hamiltonian, hb, occupiedSites]

/-- The partition function $Z_\beta = \sum_{\eta \in \mathcal{X}} e^{-\beta H(\eta)}$. -/
noncomputable def partitionFunction (U Δ β : ℝ) (L : ℕ) : ℝ :=
  ∑ η : Config L, Real.exp (-β * hamiltonian U Δ η)
theorem partitionFunction_def (U Δ β : ℝ) (L : ℕ) :
    partitionFunction U Δ β L = ∑ η : Config L, Real.exp (-β * hamiltonian U Δ η) := by rfl
theorem partitionFunction_pos (U Δ β : ℝ) (L : ℕ) : 0 < partitionFunction U Δ β L :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨emptyConfig L, Finset.mem_univ _⟩
/-- The grand-canonical Gibbs measure $\mu(\eta) = e^{-\beta H(\eta)} / Z_\beta$. -/
noncomputable def gibbsMeasure (U Δ β : ℝ) {L : ℕ} (η : Config L) : ℝ :=
  Real.exp (-β * hamiltonian U Δ η) / partitionFunction U Δ β L
theorem gibbsMeasure_def (U Δ β : ℝ) {L : ℕ} :
    @gibbsMeasure U Δ β L = fun η ↦
      Real.exp (-β * hamiltonian U Δ η) / partitionFunction U Δ β L := by rfl
theorem gibbsMeasure_nonneg (U Δ β : ℝ) {L : ℕ} (η : Config L) : 0 ≤ gibbsMeasure U Δ β η :=
  div_nonneg (Real.exp_nonneg _) (partitionFunction_pos U Δ β L).le
theorem sum_gibbsMeasure_eq_one (U Δ β : ℝ) (L : ℕ) :
    ∑ η : Config L, gibbsMeasure U Δ β η = 1 := by
  simp only [gibbsMeasure, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (partitionFunction_pos U Δ β L).ne'

/-! ## 3. Oriented Bonds, Kawasaki Updates, and Metropolis Transition Kernel -/

/-- Step from a site in $\Lambda$ in one of the four cardinal directions in $\mathbb{Z}^2$. -/
@[expose]
def stepZ2 {L : ℕ} (x : Box L) (d : Fin 4) : ℤ × ℤ :=
  match d with
  | ⟨0, _⟩ => ((x.1.val : ℤ) + 1, (x.2.val : ℤ))
  | ⟨1, _⟩ => ((x.1.val : ℤ) - 1, (x.2.val : ℤ))
  | ⟨2, _⟩ => ((x.1.val : ℤ), (x.2.val : ℤ) + 1)
  | ⟨3, _⟩ => ((x.1.val : ℤ), (x.2.val : ℤ) - 1)

/-- Predicate asserting that an integer lattice point lies outside $\Lambda = \{0, \dots, L\}^2$. -/
@[expose]
def outsideBox (L : ℕ) (p : ℤ × ℤ) : Prop :=
  p.1 < 0 ∨ (L : ℤ) < p.1 ∨ p.2 < 0 ∨ (L : ℤ) < p.2
/-- Decidability of `outsideBox L p`. -/
scoped instance instDecidableOutsideBox (L : ℕ) (p : ℤ × ℤ) : Decidable (outsideBox L p) := by
  unfold outsideBox; infer_instance
/-- Decidability of unit Manhattan distance `manhattanDist x y = 1`. -/
scoped instance instDecidableManhattanEqOne {L : ℕ} (x y : Box L) :
    Decidable (manhattanDist x y = 1) := by
  rw [manhattanDist_apply]; infer_instance

/-- Oriented nearest-neighbor bonds $\bar{\Lambda}^{*, \mathrm{orie}} = \Lambda^{*, \mathrm{orie}}
\cup \partial^* \Lambda^{\mathrm{out}} \cup \partial^* \Lambda^{\mathrm{in}}$. -/
inductive OrientedBond (L : ℕ) : Type
  | box (x y : Box L) (h : manhattanDist x y = 1) : OrientedBond L
  | exit (x : Box L) (d : Fin 4) (h : outsideBox L (stepZ2 x d)) : OrientedBond L
  | entry (y : Box L) (d : Fin 4) (h : outsideBox L (stepZ2 y d)) : OrientedBond L
  deriving DecidableEq
/-- Finite type instance for `OrientedBond L`. -/
noncomputable scoped instance instFintypeOrientedBond (L : ℕ) : Fintype (OrientedBond L) :=
  Fintype.ofEquiv
    ({p : Box L × Box L // manhattanDist p.1 p.2 = 1} ⊕
      {p : Box L × Fin 4 // outsideBox L (stepZ2 p.1 p.2)} ⊕
      {p : Box L × Fin 4 // outsideBox L (stepZ2 p.1 p.2)})
    { toFun := fun
        | Sum.inl ⟨(x, y), h⟩ => .box x y h
        | Sum.inr (Sum.inl ⟨(x, d), h⟩) => .exit x d h
        | Sum.inr (Sum.inr ⟨(y, d), h⟩) => .entry y d h
      invFun := fun
        | .box x y h => Sum.inl ⟨(x, y), h⟩
        | .exit x d h => Sum.inr (Sum.inl ⟨(x, d), h⟩)
        | .entry y d h => Sum.inr (Sum.inr ⟨(y, d), h⟩)
      left_inv := fun s ↦ by rcases s with ⟨⟨x, y⟩, h⟩ | ⟨⟨x, d⟩, h⟩ | ⟨⟨y, d⟩, h⟩ <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
theorem orientedBond_card_pos (L : ℕ) : 0 < Fintype.card (OrientedBond L) := by
  let x0 : Box L := ⟨⟨0, Nat.zero_lt_succ L⟩, ⟨0, Nat.zero_lt_succ L⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨.exit x0 ⟨1, by decide⟩ (Or.inl (by simp [stepZ2]))⟩

/-- The Kawasaki bond update $T_b \eta$ associated to an oriented bond
$b \in \bar{\Lambda}^{*, \mathrm{orie}}$. -/
@[expose]
def applyBond {L : ℕ} (b : OrientedBond L) (η : Config L) : Config L :=
  match b with
  | .box x y _ => fun z ↦ if z = x then η y else if z = y then η x else η z
  | .exit x _ _ => fun z ↦ if z = x then false else η z
  | .entry y _ _ => fun z ↦ if z = y then true else η z
@[simp] theorem applyBond_box_apply {L : ℕ} (x y z : Box L) (h : manhattanDist x y = 1)
    (η : Config L) :
    applyBond (.box x y h) η z = if z = x then η y else if z = y then η x else η z := by rfl
@[simp] theorem applyBond_exit_apply {L : ℕ} (x z : Box L) (d : Fin 4)
    (h : outsideBox L (stepZ2 x d)) (η : Config L) :
    applyBond (.exit x d h) η z = if z = x then false else η z := by rfl
@[simp] theorem applyBond_entry_apply {L : ℕ} (y z : Box L) (d : Fin 4)
    (h : outsideBox L (stepZ2 y d)) (η : Config L) :
    applyBond (.entry y d h) η z = if z = y then true else η z := by rfl

/-- Off-diagonal Metropolis transition rate along valid Kawasaki bond updates. -/
noncomputable def kawasakiOffDiag (U Δ β : ℝ) {L : ℕ} (η η' : Config L) : ℝ :=
  if ∃ b : OrientedBond L, η' = applyBond b η then
    (Fintype.card (OrientedBond L) : ℝ)⁻¹ *
      Real.exp (-β * max (hamiltonian U Δ η' - hamiltonian U Δ η) 0)
  else 0
theorem kawasakiOffDiag_def (U Δ β : ℝ) {L : ℕ} (η η' : Config L) :
    kawasakiOffDiag U Δ β η η' =
      if ∃ b : OrientedBond L, η' = applyBond b η then
        (Fintype.card (OrientedBond L) : ℝ)⁻¹ *
          Real.exp (-β * max (hamiltonian U Δ η' - hamiltonian U Δ η) 0)
      else 0 := by rfl
/-- The Kawasaki–Metropolis transition kernel $P_\beta(\eta, \eta')$. -/
noncomputable def kawasakiProb (U Δ β : ℝ) {L : ℕ} (η η' : Config L) : ℝ :=
  if η' = η then
    1 - ∑ ζ ∈ Finset.univ.erase η, kawasakiOffDiag U Δ β η ζ
  else
    kawasakiOffDiag U Δ β η η'
theorem kawasakiProb_def (U Δ β : ℝ) {L : ℕ} :
    @kawasakiProb U Δ β L = fun η η' ↦
      if η' = η then
        1 - ∑ ζ ∈ Finset.univ.erase η, kawasakiOffDiag U Δ β η ζ
      else
        kawasakiOffDiag U Δ β η η' := by rfl

theorem kawasakiProb_nonneg {U Δ β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (η η' : Config L) :
    0 ≤ kawasakiProb U Δ β η η' := by
  have hoff_nonneg : ∀ ζ, 0 ≤ kawasakiOffDiag U Δ β η ζ := fun ζ ↦ by
    unfold kawasakiOffDiag; split_ifs <;> positivity
  unfold kawasakiProb; split_ifs with h_eq
  · rw [sub_nonneg]
    let p : Config L → Prop := fun ζ ↦ ∃ b : OrientedBond L, ζ = applyBond b η
    let S := (Finset.univ.erase η).filter p
    have hsum_eq : ∑ ζ ∈ Finset.univ.erase η, kawasakiOffDiag U Δ β η ζ =
        ∑ ζ ∈ S, kawasakiOffDiag U Δ β η ζ := by
      rw [← Finset.sum_filter_of_ne (p := p)]
      intro ζ _ hne; unfold kawasakiOffDiag at hne; split_ifs at hne with hex
      · exact hex
      · exact False.elim (hne rfl)
    have hterm_le : ∀ ζ ∈ S,
        kawasakiOffDiag U Δ β η ζ ≤ (Fintype.card (OrientedBond L) : ℝ)⁻¹ := by
      intro ζ hζ; unfold kawasakiOffDiag
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_filter.mp hζ).2)]
      have hexp_le : Real.exp (-β * max (hamiltonian U Δ ζ - hamiltonian U Δ η) 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [le_max_right (hamiltonian U Δ ζ - hamiltonian U Δ η) 0]
      exact mul_le_of_le_one_right (by positivity) hexp_le
    have hcard_le : S.card ≤ Fintype.card (OrientedBond L) := by
      have hsub : S ⊆ Finset.univ.image (fun b : OrientedBond L ↦ applyBond b η) := fun ζ hζ ↦ by
        rcases (Finset.mem_filter.mp hζ).2 with ⟨b, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcard_pos : (0 : ℝ) < (Fintype.card (OrientedBond L) : ℝ) := by
      exact_mod_cast orientedBond_card_pos L
    calc
      ∑ ζ ∈ Finset.univ.erase η, kawasakiOffDiag U Δ β η ζ
        = ∑ ζ ∈ S, kawasakiOffDiag U Δ β η ζ := hsum_eq
      _ ≤ ∑ _ζ ∈ S, (Fintype.card (OrientedBond L) : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (Fintype.card (OrientedBond L) : ℝ)⁻¹ := by simp
      _ ≤ (Fintype.card (OrientedBond L) : ℝ) * (Fintype.card (OrientedBond L) : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  · exact hoff_nonneg η'

theorem sum_kawasakiProb_eq_one (U Δ β : ℝ) {L : ℕ} (η : Config L) :
    ∑ η' : Config L, kawasakiProb U Δ β η η' = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ η)]
  simp only [kawasakiProb, ↓reduceIte]
  rw [Finset.sum_congr rfl fun η' hη' ↦ ite_eq_right (Finset.ne_of_mem_erase hη')]
  ring

/-! ## 4. Susceptible Bonds, Downhill Configurations, Communication Height, and Stability Level -/

/-- A bond $b \in \bar{\Lambda}^{*, \mathrm{orie}}$ is susceptible in $\eta$ if
$H(T_b \eta) \le H(\eta)$. -/
def IsSusceptible (U Δ : ℝ) {L : ℕ} (η : Config L) (b : OrientedBond L) : Prop :=
  hamiltonian U Δ (applyBond b η) ≤ hamiltonian U Δ η
theorem isSusceptible_def (U Δ : ℝ) {L : ℕ} :
    @IsSusceptible U Δ L = fun η b ↦ hamiltonian U Δ (applyBond b η) ≤ hamiltonian U Δ η := by rfl
@[simp] theorem isSusceptible_iff (U Δ : ℝ) {L : ℕ} (η : Config L) (b : OrientedBond L) :
    IsSusceptible U Δ η b ↔ hamiltonian U Δ (applyBond b η) ≤ hamiltonian U Δ η := by rfl

/-- Single-step Kawasaki transition relation $\eta' = T_b \eta$ for some
$b \in \bar{\Lambda}^{*, \mathrm{orie}}$. -/
@[expose]
def KawasakiStep {L : ℕ} (η η' : Config L) : Prop :=
  ∃ b : OrientedBond L, η' = applyBond b η
theorem kawasakiStep_def {L : ℕ} :
    @KawasakiStep L = fun η η' ↦ ∃ b : OrientedBond L, η' = applyBond b η := by rfl
@[simp] theorem kawasakiStep_iff {L : ℕ} (η η' : Config L) :
    KawasakiStep η η' ↔ ∃ b : OrientedBond L, η' = applyBond b η := by rfl

theorem kawasakiStep_symm {L : ℕ} {η η' : Config L} (h : KawasakiStep η η') :
    KawasakiStep η' η := by
  rcases h with ⟨b, rfl⟩; cases b with
  | box x y hxy =>
      have hne : x ≠ y := by intro heq; subst heq; simp [manhattanDist] at hxy
      exact ⟨.box x y hxy, funext fun z ↦ by
        by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hne.symm]⟩
  | exit x d hd =>
      by_cases hx : η x = true
      · exact ⟨.entry x d hd, funext fun z ↦ by by_cases hzx : z = x <;> simp [hzx, hx]⟩
      · exact ⟨.exit x d hd, funext fun z ↦ by
          by_cases hzx : z = x <;> simp [hzx, Bool.eq_false_iff.mpr hx]⟩
  | entry y d hd =>
      by_cases hy : η y = true
      · exact ⟨.entry y d hd, funext fun z ↦ by by_cases hzy : z = y <;> simp [hzy, hy]⟩
      · exact ⟨.exit y d hd, funext fun z ↦ by
          by_cases hzy : z = y <;> simp [hzy, Bool.eq_false_iff.mpr hy]⟩

theorem kawasakiStep_refl {L : ℕ} (η : Config L) : KawasakiStep η η := by
  let x0 : Box L := ⟨⟨0, Nat.zero_lt_succ L⟩, ⟨0, Nat.zero_lt_succ L⟩⟩
  have hout : outsideBox L (stepZ2 x0 ⟨1, by decide⟩) := Or.inl (by simp [stepZ2])
  by_cases hx : η x0 = true
  · exact ⟨.entry x0 ⟨1, by decide⟩ hout,
      funext fun z ↦ by by_cases hzx : z = x0 <;> simp [hzx, hx]⟩
  · exact ⟨.exit x0 ⟨1, by decide⟩ hout,
      funext fun z ↦ by by_cases hzx : z = x0 <;> simp [hzx, Bool.eq_false_iff.mpr hx]⟩

/-- A configuration $\eta'$ is a downhill configuration of $\eta$ if it is reachable by a chain
of Kawasaki transitions with non-increasing energy. -/
def IsDownhill (U Δ : ℝ) {L : ℕ} (η η' : Config L) : Prop :=
  Relation.ReflTransGen
    (fun ζ₁ ζ₂ ↦ KawasakiStep ζ₁ ζ₂ ∧ hamiltonian U Δ ζ₂ ≤ hamiltonian U Δ ζ₁) η η'
theorem isDownhill_def (U Δ : ℝ) {L : ℕ} :
    @IsDownhill U Δ L =
      Relation.ReflTransGen
        (fun ζ₁ ζ₂ ↦ KawasakiStep ζ₁ ζ₂ ∧ hamiltonian U Δ ζ₂ ≤ hamiltonian U Δ ζ₁) := by rfl

/-- A valid discrete-time Kawasaki path $\omega : \eta \to \xi$ of bond transitions. -/
inductive KawasakiPath {L : ℕ} : Config L → Config L → Type
  | nil (η : Config L) : KawasakiPath η η
  | cons {η ζ ξ : Config L} (h : KawasakiStep η ζ) (ω : KawasakiPath ζ ξ) : KawasakiPath η ξ
/-- The maximum energy $\max_{\zeta \in \omega} H(\zeta)$ attained along a Kawasaki path. -/
@[expose]
def pathMaxEnergy (U Δ : ℝ) {L : ℕ} {η ξ : Config L} : KawasakiPath η ξ → ℝ
  | .nil η => hamiltonian U Δ η
  | .cons (η := η) _ ω => max (hamiltonian U Δ η) (pathMaxEnergy U Δ ω)
@[simp] theorem pathMaxEnergy_nil (U Δ : ℝ) {L : ℕ} (η : Config L) :
    pathMaxEnergy U Δ (KawasakiPath.nil η) = hamiltonian U Δ η := rfl
@[simp] theorem pathMaxEnergy_cons (U Δ : ℝ) {L : ℕ} {η ζ ξ : Config L}
    (h : KawasakiStep η ζ) (ω : KawasakiPath ζ ξ) :
    pathMaxEnergy U Δ (KawasakiPath.cons h ω) =
      max (hamiltonian U Δ η) (pathMaxEnergy U Δ ω) := rfl

/-- Concatenation of two Kawasaki paths. -/
def KawasakiPath.append {L : ℕ} {η ζ ξ : Config L} :
    KawasakiPath η ζ → KawasakiPath ζ ξ → KawasakiPath η ξ
  | .nil _, ω₂ => ω₂
  | .cons h ω₁, ω₂ => .cons h (ω₁.append ω₂)

theorem hamiltonian_left_le_pathMaxEnergy (U Δ : ℝ) {L : ℕ} {η ξ : Config L}
    (ω : KawasakiPath η ξ) : hamiltonian U Δ η ≤ pathMaxEnergy U Δ ω := by
  cases ω with | nil _ => exact le_rfl | cons _ _ => exact le_max_left _ _

theorem hamiltonian_right_le_pathMaxEnergy (U Δ : ℝ) {L : ℕ} {η ξ : Config L}
    (ω : KawasakiPath η ξ) : hamiltonian U Δ ξ ≤ pathMaxEnergy U Δ ω := by
  induction ω with
  | nil _ => exact le_rfl
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

theorem pathMaxEnergy_append (U Δ : ℝ) {L : ℕ} {η ζ ξ : Config L}
    (ω₁ : KawasakiPath η ζ) (ω₂ : KawasakiPath ζ ξ) :
    pathMaxEnergy U Δ (ω₁.append ω₂) = max (pathMaxEnergy U Δ ω₁) (pathMaxEnergy U Δ ω₂) := by
  induction ω₁ with
  | nil _ => simp [KawasakiPath.append, max_eq_right (hamiltonian_left_le_pathMaxEnergy U Δ ω₂)]
  | cons _ _ ih => simp [KawasakiPath.append, ih, max_assoc]

/-- Reversal of a Kawasaki path using symmetry of `KawasakiStep`. -/
def KawasakiPath.reverse {L : ℕ} {η ξ : Config L} : KawasakiPath η ξ → KawasakiPath ξ η
  | .nil η => .nil η
  | .cons h ω => ω.reverse.append (.cons (kawasakiStep_symm h) (.nil _))

theorem swap_occupiedSites_card {L : ℕ} (η : Config L) {x y : Box L}
    (hxy : manhattanDist x y = 1) (hx : η x = true) (hy : η y = false) :
    (occupiedSites L (applyBond (.box x y hxy) η)).card = (occupiedSites L η).card := by
  have hne : x ≠ y := by intro h; subst h; simp [manhattanDist] at hxy
  have hset : occupiedSites L (applyBond (.box x y hxy) η) =
      insert y ((occupiedSites L η).erase x) := by
    ext z; simp only [mem_occupiedSites, applyBond_box_apply, mem_insert, mem_erase]
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all [hne.symm]
  have hx_mem : x ∈ occupiedSites L η := mem_occupiedSites.mpr hx
  rw [hset, Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_of_mem hx_mem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx_mem⟩)

private theorem exists_kawasakiPath_to_empty {L : ℕ} (η : Config L) :
    Nonempty (KawasakiPath η (emptyConfig L)) := by
  suffices h : ∀ n : ℕ, ∀ ζ : Config L, (occupiedSites L ζ).card = n →
      Nonempty (KawasakiPath ζ (emptyConfig L)) from h _ η rfl
  intro n; induction n with
  | zero =>
      intro ζ hcard
      have hemp : ζ = emptyConfig L := funext fun x ↦ by
        by_contra hne
        have := Finset.card_pos.mpr ⟨x, mem_occupiedSites.mpr (Bool.eq_true_of_not_eq_false hne)⟩
        omega
      subst hemp; exact ⟨.nil _⟩
  | succ n ih =>
      have hmove : ∀ k : ℕ, ∀ ζ : Config L, (occupiedSites L ζ).card = n + 1 →
          ∀ y : Box L, y.1.val = k → ζ y = true →
            ∃ ζ', Nonempty (KawasakiPath ζ ζ') ∧ (occupiedSites L ζ').card = n := by
        intro k; induction k with
        | zero =>
            intro ζ hcard y hy1 hy_occ
            let b := OrientedBond.exit y ⟨1, by decide⟩ (Or.inl (by simp [stepZ2, hy1]))
            refine ⟨applyBond b ζ, ⟨.cons ⟨b, rfl⟩ (.nil _)⟩, ?_⟩
            have hset : occupiedSites L (applyBond b ζ) = (occupiedSites L ζ).erase y := by
              ext z; simp only [mem_occupiedSites, mem_erase, b]
              by_cases hzy : z = y <;> simp [hzy]
            rw [hset, Finset.card_erase_of_mem (mem_occupiedSites.mpr hy_occ), hcard]; simp
        | succ k ihk =>
            intro ζ hcard y hy1 hy_occ
            let y' : Box L := (⟨k, by omega⟩, y.2)
            have hadj : manhattanDist y y' = 1 := by simp [manhattanDist_apply, y', hy1]
            by_cases hy'_occ : ζ y' = true
            · exact ihk ζ hcard y' rfl hy'_occ
            · let b := OrientedBond.box y y' hadj
              have hne : y ≠ y' := by intro h; simp [h, manhattanDist] at hadj
              have hcard_b :=
                (swap_occupiedSites_card ζ hadj hy_occ (Bool.eq_false_iff.mpr hy'_occ)).trans hcard
              obtain ⟨ζ', ⟨ω'⟩, hcard'⟩ :=
                ihk (applyBond b ζ) hcard_b y' rfl (by simp [b, hne.symm, hy_occ])
              exact ⟨ζ', ⟨.cons ⟨b, rfl⟩ ω'⟩, hcard'⟩
      intro ζ hcard
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (occupiedSites L ζ).card)
      obtain ⟨ζ', ⟨ω'⟩, hcard'⟩ := hmove x.1.val ζ hcard x rfl (mem_occupiedSites.mp hx)
      obtain ⟨ω''⟩ := ih ζ' hcard'; exact ⟨ω'.append ω''⟩

theorem nonempty_kawasakiPath {L : ℕ} (η ξ : Config L) : Nonempty (KawasakiPath η ξ) := by
  obtain ⟨ω₁⟩ := exists_kawasakiPath_to_empty η; obtain ⟨ω₂⟩ := exists_kawasakiPath_to_empty ξ
  exact ⟨ω₁.append ω₂.reverse⟩

private theorem exists_config_pathMaxEnergy_eq (U Δ : ℝ) {L : ℕ} {η ξ : Config L}
    (ω : KawasakiPath η ξ) : ∃ ζ : Config L, pathMaxEnergy U Δ ω = hamiltonian U Δ ζ := by
  induction ω with
  | nil η => exact ⟨η, rfl⟩
  | @cons η' _ _ _ _ ih =>
      rcases ih with ⟨ζ, hζ⟩; simp only [pathMaxEnergy_cons, hζ]
      rcases le_total (hamiltonian U Δ η') (hamiltonian U Δ ζ) with hle | hle
      · exact ⟨ζ, max_eq_right hle⟩
      · exact ⟨η', max_eq_left hle⟩

private noncomputable def energyLevels (U Δ : ℝ) (L : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Config L)).image (hamiltonian U Δ)
private noncomputable def achievableHeights (U Δ : ℝ) {L : ℕ} (η η' : Config L) : Finset ℝ := by
  classical
  exact (energyLevels U Δ L).filter fun e ↦ ∃ ω : KawasakiPath η η', pathMaxEnergy U Δ ω ≤ e
private theorem achievableHeights_nonempty (U Δ : ℝ) {L : ℕ} (η η' : Config L) :
    (achievableHeights U Δ η η').Nonempty := by
  classical
  obtain ⟨ω⟩ := nonempty_kawasakiPath η η'
  obtain ⟨ζ, hζ⟩ := exists_config_pathMaxEnergy_eq U Δ ω
  exact ⟨pathMaxEnergy U Δ ω,
    Finset.mem_filter.mpr ⟨hζ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ζ), ⟨ω, le_rfl⟩⟩⟩

/-- The communication height $\Phi(\eta, \eta') = \min_{\omega : \eta \to \eta'}
\max_{\zeta \in \omega} H(\zeta)$. -/
noncomputable def commHeight (U Δ : ℝ) {L : ℕ} (η η' : Config L) : ℝ :=
  (achievableHeights U Δ η η').min' (achievableHeights_nonempty U Δ η η')
theorem commHeight_le (U Δ : ℝ) {L : ℕ} {η η' : Config L} (ω : KawasakiPath η η') :
    commHeight U Δ η η' ≤ pathMaxEnergy U Δ ω := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_config_pathMaxEnergy_eq U Δ ω
  exact Finset.min'_le _ _
    (Finset.mem_filter.mpr ⟨hζ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ζ), ⟨ω, le_rfl⟩⟩)
theorem exists_kawasakiPath_commHeight (U Δ : ℝ) {L : ℕ} (η η' : Config L) :
    ∃ ω : KawasakiPath η η', pathMaxEnergy U Δ ω = commHeight U Δ η η' := by
  classical
  obtain ⟨ω, hle⟩ := (Finset.mem_filter.mp
    (Finset.min'_mem (achievableHeights U Δ η η') (achievableHeights_nonempty U Δ η η'))).2
  exact ⟨ω, le_antisymm hle (commHeight_le U Δ ω)⟩

/-- The set $\mathcal{I}_\eta = \{\zeta \in \mathcal{X} : H(\zeta) < H(\eta)\}$ of configurations
with strictly lower energy than $\eta$. -/
noncomputable def lowerEnergySet (U Δ : ℝ) {L : ℕ} (η : Config L) : Finset (Config L) :=
  Finset.univ.filter fun ζ ↦ hamiltonian U Δ ζ < hamiltonian U Δ η
@[simp] theorem mem_lowerEnergySet {U Δ : ℝ} {L : ℕ} {η ζ : Config L} :
    ζ ∈ lowerEnergySet U Δ η ↔ hamiltonian U Δ ζ < hamiltonian U Δ η := by
  simp [lowerEnergySet]
/-- Communication height $\Phi(\eta, \mathcal{I}_\eta)$ to a nonempty target set of
configurations. -/
noncomputable def commHeightToSet (U Δ : ℝ) {L : ℕ} (η : Config L)
    (S : Finset (Config L)) (hS : S.Nonempty) : ℝ :=
  (S.image (commHeight U Δ η)).min' (hS.image _)
theorem commHeightToSet_def (U Δ : ℝ) {L : ℕ} (η : Config L)
    (S : Finset (Config L)) (hS : S.Nonempty) :
    commHeightToSet U Δ η S hS = (S.image (commHeight U Δ η)).min' (hS.image _) := by rfl
/-- The stability level $V_\eta = \Phi(\eta, \mathcal{I}_\eta) - H(\eta)$ (with $V_\eta = \top$
when $\mathcal{I}_\eta = \emptyset$). -/
noncomputable def stabilityLevel (U Δ : ℝ) {L : ℕ} (η : Config L) : WithTop ℝ :=
  if h : (lowerEnergySet U Δ η).Nonempty then
    ↑(commHeightToSet U Δ η (lowerEnergySet U Δ η) h - hamiltonian U Δ η)
  else ⊤
theorem stabilityLevel_eq_top_of_empty {U Δ : ℝ} {L : ℕ} {η : Config L}
    (h : lowerEnergySet U Δ η = ∅) : stabilityLevel U Δ η = ⊤ := by simp [stabilityLevel, h]
theorem stabilityLevel_le_of_path {U Δ : ℝ} {L : ℕ} {η η' : Config L}
    (hη' : η' ∈ lowerEnergySet U Δ η) (ω : KawasakiPath η η') :
    stabilityLevel U Δ η ≤ ↑(pathMaxEnergy U Δ ω - hamiltonian U Δ η) := by
  have hne : (lowerEnergySet U Δ η).Nonempty := ⟨η', hη'⟩
  unfold stabilityLevel; split_ifs
  exact WithTop.coe_le_coe.mpr <| sub_le_sub_right
    (le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hη')) (commHeight_le U Δ ω)) _
theorem le_stabilityLevel_iff {U Δ : ℝ} {L : ℕ} {η : Config L} {r : ℝ} :
    (r : WithTop ℝ) ≤ stabilityLevel U Δ η ↔
      ∀ η' ∈ lowerEnergySet U Δ η, ∀ ω : KawasakiPath η η',
        r + hamiltonian U Δ η ≤ pathMaxEnergy U Δ ω := by
  unfold stabilityLevel; split_ifs with hne
  · simp only [WithTop.coe_le_coe, le_sub_iff_add_le]
    refine ⟨fun h η' hη' ω ↦ le_trans h
      (le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hη')) (commHeight_le U Δ ω)),
      fun hall ↦ ?_⟩
    rcases Finset.mem_image.mp
      (Finset.min'_mem ((lowerEnergySet U Δ η).image (commHeight U Δ η)) (hne.image _)) with
      ⟨η', hη', heq⟩
    obtain ⟨ω, hω⟩ := exists_kawasakiPath_commHeight U Δ η η'
    have hmin_eq : commHeightToSet U Δ η (lowerEnergySet U Δ η) hne = commHeight U Δ η η' :=
      heq.symm
    rw [hmin_eq, ← hω]; exact hall η' hη' ω
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-! ## 5. Single-Site Update Energy Differences -/

/-- The interior nearest neighbors of $x$ that are occupied in $\eta$. -/
def interiorOccupiedNeighbors (L : ℕ) (η : Config L) (x : Box L) : Finset (Box L) :=
  (interiorBox L).filter fun y ↦ manhattanDist x y = 1 ∧ η y = true
@[simp] theorem mem_interiorOccupiedNeighbors {L : ℕ} {η : Config L} {x y : Box L} :
    y ∈ interiorOccupiedNeighbors L η x ↔
      y ∈ interiorBox L ∧ manhattanDist x y = 1 ∧ η y = true := by
  simp [interiorOccupiedNeighbors]
theorem occupiedSites_update_true {L : ℕ} (η : Config L) {x : Box L} (hx : η x = false) :
    occupiedSites L (Function.update η x true) = insert x (occupiedSites L η) := by
  ext z; simp only [mem_occupiedSites, mem_insert]
  by_cases hzx : z = x <;> simp [hzx, hx]
theorem occupiedSites_update_false {L : ℕ} (η : Config L) {x : Box L} :
    occupiedSites L (Function.update η x false) = (occupiedSites L η).erase x := by
  ext z; simp only [mem_occupiedSites, mem_erase]
  by_cases hzx : z = x <;> simp [hzx]

private theorem occupiedBonds_update_boundary {L : ℕ} (η : Config L) {x : Box L}
    (hx_bd : x ∈ interiorBoundary L) (bval : Bool) :
    occupiedBonds L (Function.update η x bval) = occupiedBonds L η := by
  ext ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v =>
    rw [isInteriorBond_mk] at he
    simp only [mem_occupiedBonds, Sym2.mem_iff, mem_interiorBoundary, mem_interiorBox] at hx_bd he ⊢
    refine forall₂_congr fun z hz ↦ ?_
    have hzx : z ≠ x := fun h ↦ by subst z; rcases hz with rfl | rfl <;> omega
    simp [hzx]

theorem hamiltonian_update_boundary_true (U Δ : ℝ) {L : ℕ} (η : Config L) {x : Box L}
    (hx_bd : x ∈ interiorBoundary L) (hx : η x = false) :
    hamiltonian U Δ (Function.update η x true) = hamiltonian U Δ η + Δ := by
  have hx_nmem : x ∉ occupiedSites L η := by simp [hx]
  simp only [hamiltonian, occupiedBonds_update_boundary η hx_bd true,
    occupiedSites_update_true η hx, Finset.card_insert_of_notMem hx_nmem,
    Nat.cast_add, Nat.cast_one]; ring

theorem hamiltonian_update_boundary_false (U Δ : ℝ) {L : ℕ} (η : Config L) {x : Box L}
    (hx_bd : x ∈ interiorBoundary L) (hx : η x = true) :
    hamiltonian U Δ (Function.update η x false) = hamiltonian U Δ η - Δ := by
  have hmem : x ∈ occupiedSites L η := mem_occupiedSites.mpr hx
  simp only [hamiltonian, occupiedBonds_update_boundary η hx_bd false,
    occupiedSites_update_false η, Finset.card_erase_of_mem hmem,
    Nat.cast_sub (Finset.card_pos.mpr ⟨x, hmem⟩), Nat.cast_one]; ring

private theorem occupiedBonds_update_interior_true {L : ℕ} (η : Config L) {x : Box L}
    (hx_int : x ∈ interiorBox L) :
    occupiedBonds L (Function.update η x true) =
      occupiedBonds L η ∪
        (interiorOccupiedNeighbors L η x).attach.image
          (fun y ↦ ⟨s(x, y.1), by
            have hy := mem_interiorOccupiedNeighbors.mp y.2
            exact ⟨hx_int, hy.1, hy.2.1⟩⟩) := by
  ext ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v =>
    rw [isInteriorBond_mk] at he
    simp only [mem_occupiedBonds, mem_union, mem_image, mem_attach, true_and, Subtype.exists,
      Sym2.mem_iff]
    constructor
    · intro hall
      by_cases hxb : x = u ∨ x = v
      · right; rcases hxb with rfl | rfl
        · have hv_ne : v ≠ x := fun h ↦ by subst v; simp [manhattanDist] at he
          refine ⟨v, mem_interiorOccupiedNeighbors.mpr
            ⟨he.2.1, he.2.2, by simpa [hv_ne] using hall v (Or.inr rfl)⟩, rfl⟩
        · have hu_ne : u ≠ x := fun h ↦ by subst u; simp [manhattanDist] at he
          refine ⟨u, mem_interiorOccupiedNeighbors.mpr
            ⟨he.1, by rw [manhattanDist_symm]; exact he.2.2,
              by simpa [hu_ne] using hall u (Or.inl rfl)⟩, Subtype.ext Sym2.eq_swap⟩
      · left; intro z hz; have hzx : z ≠ x := fun h ↦ hxb (by subst z; exact hz)
        simpa [hzx] using hall z hz
    · rintro (hold | ⟨y, hy, hbond⟩) z hz
      · by_cases hzx : z = x
        · subst z; simp
        · simpa [hzx] using hold z hz
      · have hval : s(x, y) = s(u, v) := congrArg Subtype.val hbond
        have hy' := mem_interiorOccupiedNeighbors.mp hy
        have hyx : y ≠ x := fun h ↦ by subst y; simp [manhattanDist] at hy'
        have hmem : z ∈ s(x, y) := hval ▸ Sym2.mem_iff.mpr hz
        rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp [hyx, hy'.2.2]

private theorem card_occupiedBonds_update_interior_true {L : ℕ} (η : Config L) {x : Box L}
    (hx_int : x ∈ interiorBox L) (hx : η x = false) :
    (occupiedBonds L (Function.update η x true)).card =
      (occupiedBonds L η).card + (interiorOccupiedNeighbors L η x).card := by
  rw [occupiedBonds_update_interior_true η hx_int, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective, Finset.card_attach]
  · intro y₁ y₂ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1', _⟩
    · exact Subtype.ext h2
    · have hdist : manhattanDist x y₂.1 = 1 := (mem_interiorOccupiedNeighbors.mp y₂.2).2.1
      rw [← h1'] at hdist; simp [manhattanDist] at hdist
  · rw [Finset.disjoint_left]; intro b hb1 hb2
    rcases Finset.mem_image.mp hb2 with ⟨y, _, rfl⟩
    have hx_occ := mem_occupiedBonds.mp hb1 x (Sym2.mem_mk_left _ _)
    simp [hx] at hx_occ

theorem hamiltonian_update_interior_true (U Δ : ℝ) {L : ℕ} (η : Config L) {x : Box L}
    (hx_int : x ∈ interiorBox L) (hx : η x = false) :
    hamiltonian U Δ (Function.update η x true) =
      hamiltonian U Δ η + Δ - U * ((interiorOccupiedNeighbors L η x).card : ℝ) := by
  have hx_nmem : x ∉ occupiedSites L η := by simp [hx]
  simp only [hamiltonian, card_occupiedBonds_update_interior_true η hx_int hx,
    occupiedSites_update_true η hx, Finset.card_insert_of_notMem hx_nmem,
    Nat.cast_add, Nat.cast_one]; ring

theorem hamiltonian_update_interior_false (U Δ : ℝ) {L : ℕ} (η : Config L) {x : Box L}
    (hx_int : x ∈ interiorBox L) (hx : η x = true) :
    hamiltonian U Δ (Function.update η x false) =
      hamiltonian U Δ η - Δ + U * ((interiorOccupiedNeighbors L η x).card : ℝ) := by
  let η' := Function.update η x false
  have hback : Function.update η' x true = η := funext fun z ↦ by
    by_cases hzx : z = x <;> simp [η', hzx, hx]
  have hnb : interiorOccupiedNeighbors L η' x = interiorOccupiedNeighbors L η x := by
    ext y; simp only [mem_interiorOccupiedNeighbors]
    by_cases hyx : y = x <;> simp [η', hyx, manhattanDist]
  have h := hamiltonian_update_interior_true U Δ η' hx_int (by simp [η'])
  rw [hback, hnb] at h; linarith

/-! ## 6. Occupied Clusters, Circumscribing Rectangle, and Robust Configurations -/

/-- Occupied nearest-neighbor connectivity on $\Lambda$. -/
@[expose]
def ClusterConnected (L : ℕ) (η : Config L) (x y : Box L) : Prop :=
  Relation.ReflTransGen
    (fun u v ↦ η u = true ∧ η v = true ∧ manhattanDist u v = 1) x y
theorem clusterConnected_def (L : ℕ) (η : Config L) :
    ClusterConnected L η =
      Relation.ReflTransGen
        (fun u v ↦ η u = true ∧ η v = true ∧ manhattanDist u v = 1) := by rfl
/-- Predicate asserting that $\eta$ has a single non-empty occupied nearest-neighbor cluster. -/
@[expose]
def HasUniqueCluster (L : ℕ) (η : Config L) : Prop :=
  (occupiedSites L η).Nonempty ∧
    ∀ x ∈ occupiedSites L η, ∀ y ∈ occupiedSites L η, ClusterConnected L η x y
theorem hasUniqueCluster_def (L : ℕ) :
    HasUniqueCluster L = fun η ↦
      (occupiedSites L η).Nonempty ∧
        ∀ x ∈ occupiedSites L η, ∀ y ∈ occupiedSites L η, ClusterConnected L η x y := by rfl
/-- Predicate asserting that the occupied sites of $\eta$ form a non-empty axis-aligned
rectangle $[x_0, x_1] \times [y_0, y_1] \subseteq \Lambda$. -/
def IsSingleRectCluster (L : ℕ) (η : Config L) : Prop :=
  ∃ (x₀ x₁ y₀ y₁ : ℕ), x₀ ≤ x₁ ∧ x₁ ≤ L ∧ y₀ ≤ y₁ ∧ y₁ ≤ L ∧
    ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)
/-- Predicate asserting that the occupied sites of $\eta$ form a non-empty axis-aligned
rectangle $[x_0, x_1] \times [y_0, y_1] \subseteq \Lambda_0$ strictly inside the interior. -/
def IsInteriorRectCluster (L : ℕ) (η : Config L) : Prop :=
  ∃ (x₀ x₁ y₀ y₁ : ℕ), 1 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ < L ∧ 1 ≤ y₀ ∧ y₀ ≤ y₁ ∧ y₁ < L ∧
    ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)
theorem isSingleRectCluster_def (L : ℕ) :
    IsSingleRectCluster L = fun η ↦
      ∃ (x₀ x₁ y₀ y₁ : ℕ), x₀ ≤ x₁ ∧ x₁ ≤ L ∧ y₀ ≤ y₁ ∧ y₁ ≤ L ∧
        ∀ z : Box L, η z = true ↔
          (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁) := by rfl
@[simp] theorem isSingleRectCluster_iff (L : ℕ) (η : Config L) :
    IsSingleRectCluster L η ↔
      ∃ (x₀ x₁ y₀ y₁ : ℕ), x₀ ≤ x₁ ∧ x₁ ≤ L ∧ y₀ ≤ y₁ ∧ y₁ ≤ L ∧
        ∀ z : Box L, η z = true ↔
          (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁) := by rfl
theorem isInteriorRectCluster_def (L : ℕ) :
    IsInteriorRectCluster L = fun η ↦
      ∃ (x₀ x₁ y₀ y₁ : ℕ), 1 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ < L ∧ 1 ≤ y₀ ∧ y₀ ≤ y₁ ∧ y₁ < L ∧
        ∀ z : Box L, η z = true ↔
          (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁) := by rfl
@[simp] theorem isInteriorRectCluster_iff (L : ℕ) (η : Config L) :
    IsInteriorRectCluster L η ↔
      ∃ (x₀ x₁ y₀ y₁ : ℕ), 1 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ < L ∧ 1 ≤ y₀ ∧ y₀ ≤ y₁ ∧ y₁ < L ∧
        ∀ z : Box L, η z = true ↔
          (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁) := by rfl

/-- The minimal side length of the smallest axis-aligned rectangle $\mathrm{CR}(\eta)$
circumscribing the occupied sites of $\eta$ (and $0$ if $\eta \equiv 0$). -/
def circumscribingMinSide (L : ℕ) (η : Config L) : ℕ :=
  if h : (occupiedSites L η).Nonempty then
    let xMin := ((occupiedSites L η).image fun z ↦ z.1.val).min' (h.image _)
    let xMax := ((occupiedSites L η).image fun z ↦ z.1.val).max' (h.image _)
    let yMin := ((occupiedSites L η).image fun z ↦ z.2.val).min' (h.image _)
    let yMax := ((occupiedSites L η).image fun z ↦ z.2.val).max' (h.image _)
    min (xMax - xMin + 1) (yMax - yMin + 1)
  else 0

theorem circumscribingMinSide_def (L : ℕ) (η : Config L) :
    circumscribingMinSide L η =
      if h : (occupiedSites L η).Nonempty then
        let xMin := ((occupiedSites L η).image fun z ↦ z.1.val).min' (h.image _)
        let xMax := ((occupiedSites L η).image fun z ↦ z.1.val).max' (h.image _)
        let yMin := ((occupiedSites L η).image fun z ↦ z.2.val).min' (h.image _)
        let yMax := ((occupiedSites L η).image fun z ↦ z.2.val).max' (h.image _)
        min (xMax - xMin + 1) (yMax - yMin + 1)
      else 0 := by rfl

theorem circumscribingMinSide_of_rect {L : ℕ} {η : Config L} {x₀ x₁ y₀ y₁ : ℕ}
    (hx01 : x₀ ≤ x₁) (hx1 : x₁ ≤ L) (hy01 : y₀ ≤ y₁) (hy1 : y₁ ≤ L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)) :
    circumscribingMinSide L η = min (x₁ - x₀ + 1) (y₁ - y₀ + 1) := by
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  let p11 : Box L := (⟨x₁, by omega⟩, ⟨y₁, by omega⟩)
  have hp00 : p00 ∈ occupiedSites L η :=
    mem_occupiedSites.mpr ((hrect p00).mpr (by simp [p00]; omega))
  have hp11 : p11 ∈ occupiedSites L η :=
    mem_occupiedSites.mpr ((hrect p11).mpr (by simp [p11]; omega))
  have hne : (occupiedSites L η).Nonempty := ⟨p00, hp00⟩
  unfold circumscribingMinSide; split_ifs; dsimp only
  have hmin_eq {f : Box L → ℕ} {v : ℕ} (hv : f p00 = v)
      (hlo : ∀ z : Box L, η z = true → v ≤ f z) :
      ((occupiedSites L η).image f).min' (hne.image _) = v :=
    le_antisymm (hv ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hp00))
      (Finset.le_min' _ _ _ fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩; exact hlo z (mem_occupiedSites.mp hz))
  have hmax_eq {f : Box L → ℕ} {v : ℕ} (hv : f p11 = v)
      (hhi : ∀ z : Box L, η z = true → f z ≤ v) :
      ((occupiedSites L η).image f).max' (hne.image _) = v :=
    le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩; exact hhi z (mem_occupiedSites.mp hz))
      (hv ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hp11))
  rw [hmin_eq rfl fun z hz ↦ ((hrect z).mp hz).1, hmax_eq rfl fun z hz ↦ ((hrect z).mp hz).2.1,
    hmin_eq rfl fun z hz ↦ ((hrect z).mp hz).2.2.1, hmax_eq rfl fun z hz ↦ ((hrect z).mp hz).2.2.2]

/-- A configuration $\eta \in \mathcal{X}$ is *robust* if it has a unique cluster and either
$V_\eta > 2U$, or $V_\eta = 2U$ and the minimal side length of $\mathrm{CR}(\eta)$ equals $2$. -/
@[expose]
def IsRobust (U Δ : ℝ) {L : ℕ} (η : Config L) : Prop :=
  HasUniqueCluster L η ∧
    (((2 * U : ℝ) : WithTop ℝ) < stabilityLevel U Δ η ∨
      (stabilityLevel U Δ η = ((2 * U : ℝ) : WithTop ℝ) ∧ circumscribingMinSide L η = 2))
theorem isRobust_def (U Δ : ℝ) {L : ℕ} :
    @IsRobust U Δ L = fun η ↦
      HasUniqueCluster L η ∧
        (((2 * U : ℝ) : WithTop ℝ) < stabilityLevel U Δ η ∨
          (stabilityLevel U Δ η = ((2 * U : ℝ) : WithTop ℝ) ∧ circumscribingMinSide L η = 2)) := by
  rfl

private theorem exit_dir_of_mem_interiorBoundary {L : ℕ} {x : Box L}
    (hx : x ∈ interiorBoundary L) : ∃ d : Fin 4, outsideBox L (stepZ2 x d) := by
  simp only [mem_interiorBoundary] at hx
  rcases hx with h | h | h | h
  · exact ⟨⟨1, by decide⟩, Or.inl (by simp [stepZ2, h])⟩
  · exact ⟨⟨0, by decide⟩, Or.inr (Or.inl (by simp [stepZ2, h]))⟩
  · exact ⟨⟨3, by decide⟩, Or.inr (Or.inr (Or.inl (by simp [stepZ2, h])))⟩
  · exact ⟨⟨2, by decide⟩, Or.inr (Or.inr (Or.inr (by simp [stepZ2, h])))⟩
/-- Any configuration with an occupied site on the interior boundary $\partial^- \Lambda$ has
stability level at most $0$, hence is not robust when $U > 0$ and $\Delta > 0$. -/
theorem stabilityLevel_le_zero_of_boundary_occupied {U Δ : ℝ} (hΔ : 0 < Δ) {L : ℕ}
    {η : Config L} {x : Box L} (hx_bd : x ∈ interiorBoundary L) (hx_occ : η x = true) :
    stabilityLevel U Δ η ≤ (0 : ℝ) := by
  obtain ⟨d, hd⟩ := exit_dir_of_mem_interiorBoundary hx_bd
  let b := OrientedBond.exit x d hd
  have hupd : applyBond b η = Function.update η x false :=
    funext fun z ↦ by by_cases hzx : z = x <;> simp [b, hzx]
  have hH : hamiltonian U Δ (applyBond b η) = hamiltonian U Δ η - Δ := by
    rw [hupd]; exact hamiltonian_update_boundary_false U Δ η hx_bd hx_occ
  have hlow : applyBond b η ∈ lowerEnergySet U Δ η := by rw [mem_lowerEnergySet, hH]; linarith
  let ω : KawasakiPath η (applyBond b η) := .cons ⟨b, rfl⟩ (.nil _)
  have hmax : pathMaxEnergy U Δ ω = hamiltonian U Δ η := by
    change max (hamiltonian U Δ η) (hamiltonian U Δ (applyBond b η)) = hamiltonian U Δ η
    rw [hH]; exact max_eq_left (by linarith)
  have hle := stabilityLevel_le_of_path hlow ω; rw [hmax, sub_self] at hle; exact hle
theorem not_isRobust_of_boundary_occupied {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ) {L : ℕ}
    {η : Config L} {x : Box L} (hx_bd : x ∈ interiorBoundary L) (hx_occ : η x = true) :
    ¬ IsRobust U Δ η := by
  intro hrob
  have hle := stabilityLevel_le_zero_of_boundary_occupied (U := U) hΔ hx_bd hx_occ
  have h2U : ((2 * U : ℝ) : WithTop ℝ) ≤ stabilityLevel U Δ η := by
    rcases hrob.2 with hgt | ⟨heq, _⟩
    · exact hgt.le
    · exact heq.ge
  have hcmp := WithTop.coe_le_coe.mp (le_trans h2U hle); linarith
/-- Every robust configuration has all occupied sites strictly inside the interior $\Lambda_0$
when $U > 0$ and $\Delta > 0$. -/
theorem isRobust_subset_interiorBox {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ) {L : ℕ}
    {η : Config L} (hrob : IsRobust U Δ η) : occupiedSites L η ⊆ interiorBox L := by
  intro x hx; rw [interiorBox_eq_sdiff]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx_bd ↦
    not_isRobust_of_boundary_occupied hU hΔ hx_bd (mem_occupiedSites.mp hx) hrob⟩
/-- The all-occupied configuration $\eta^* \equiv 1$ on $\Lambda$ is not robust under open
boundary conditions, because particles on $\partial^- \Lambda$ exit at energy change $-\Delta < 0$.
-/
theorem not_isRobust_fullConfig {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ) (L : ℕ) :
    ¬ IsRobust U Δ (fullConfig L) := by
  let x0 : Box L := ⟨⟨0, Nat.zero_lt_succ L⟩, ⟨0, Nat.zero_lt_succ L⟩⟩
  exact not_isRobust_of_boundary_occupied hU hΔ (by simp [x0]) (fullConfig_apply L x0)
/-- Counterexample to the literal rectangular-cluster robustness claim: for $L \ge 3$, $U > 0$,
and $\frac{3}{2} U < \Delta < 2U$, the configuration supported on the $2 \times 2$
boundary-touching rectangle $\{0, 1\} \times \{1, 2\} \subseteq \Lambda$ has a single
rectangular cluster with minimal side length $2 > 1$, yet its stability level is at most $0$
(because site $(0, 1) \in \partial^- \Lambda$ has zero interior bonds in $\Lambda_0^*$ and exits
the box at cost $-\Delta < 0$), so it is not robust. -/
theorem not_lemma_robust_rectangle_boundary_counterexample
    {L : ℕ} (hL : 3 ≤ L) {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U) :
    ∃ η : Config L,
      IsSingleRectCluster L η ∧ 1 < circumscribingMinSide L η ∧ ¬ IsRobust U Δ η := by
  let η : Config L := fun z ↦ decide (z.1.val ≤ 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 2)
  have hrect : ∀ z : Box L, η z = true ↔
      (0 ≤ z.1.val ∧ z.1.val ≤ 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 2) := fun z ↦ by simp [η]
  refine ⟨η, ⟨0, 1, 1, 2, by omega, by omega, by omega, by omega, hrect⟩, ?_, ?_⟩
  · rw [circumscribingMinSide_of_rect (by omega) (by omega) (by omega) (by omega) hrect]; decide
  · let x01 : Box L := (⟨0, by omega⟩, ⟨1, by omega⟩)
    exact not_isRobust_of_boundary_occupied hU (by linarith [hU, hΔ_low, hΔ_high]) (by simp [x01])
      ((hrect x01).mpr (by simp [x01]))

end
end Papers.arxiv_2603_18903
