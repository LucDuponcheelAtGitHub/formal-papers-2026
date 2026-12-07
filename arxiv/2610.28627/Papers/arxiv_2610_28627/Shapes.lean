module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v2),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Batteries.Tactic.Lint
import Mathlib.Tactic.FinCases

/-!
# Selected Matrix-Polynomial Product Shapes and Effort

Monomial supports, shapes `P = (I, J, K)`, role exchanges `P^σ` (`σ ∈ S_3`), duality `P^{23}`,
univariate full and middle product shapes `Full_{a,b}` and `Mid_{a,b}`, tensor products and tensor
powers, variable-renaming isomorphism, selected matrix-polynomial products `Prod_{I,J,K}[p,q,r]`,
effort, and compression rate for Rafael Pass, *"Matrix Multiplication from Polynomial Packings:
A Constructive and Elementary Proof of $\omega \le 9/4$"* (`arXiv:2610.28627v2`), Section 2.1
(`sec:selected-products`, Definitions 2.1 and 2.6, equations (1), (2), (4), and (9)), formalized
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2610_28627.Shape`: Monomial-support triple `(I, J, K)` in `m` Laurent variables
  (`MM-rewritten-updated.tex:647`, Definition 2.1).
* `Papers.arxiv_2610_28627.Shape.roleExchange`, `Shape.swap12`, `Shape.dual`, `Shape.swap13`:
  Role exchanges `P^σ` for `σ ∈ S_3` and duality `P^{23}` (`MM-rewritten-updated.tex:682`).
* `Papers.arxiv_2610_28627.fullShape`, `midShape`: Univariate full and middle shapes
  (`MM-rewritten-updated.tex:715`, eq. (2)).
* `Papers.arxiv_2610_28627.Shape.tprod`, `Shape.tpow`, `Shape.Iso`, `Shape.effort`: Tensor
  products, isomorphism, and effort (`MM-rewritten-updated.tex:780,854,929`).
* `Papers.arxiv_2610_28627.SelectedProd`, `SelectedProd.eval`, `totalEffort`, `compressionRate`:
  Selected matrix-polynomial products and their evaluation (`MM-rewritten-updated.tex:647,792`).

## Main results

* `Papers.arxiv_2610_28627.Shape.roleExchange_roleExchange`,
  `SelectedProd.roleExchange_roleExchange`: Composition law `(P^σ)^τ = P^{τ σ}`.
* `Papers.arxiv_2610_28627.fullShape_swap12`: `Full_{a,b}^{12} = Full_{b,a}` (eq. (9)).
* `Papers.arxiv_2610_28627.midShape_mem_supports`: Explicit support intervals of `Mid_{a,b}`.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix

/-! ### Monomials and Shapes (Section 2.1, Definition 2.1) -/

/-- Negation (monomial inversion `u ↦ u⁻¹`) of a Laurent exponent vector `u : Fin m → ℤ`. -/
def negMonomialEmb (m : ℕ) : (Fin m → ℤ) ↪ (Fin m → ℤ) where
  toFun u := -u
  inj' _ _ h := neg_inj.mp h

@[simp]
theorem negMonomialEmb_apply (m : ℕ) (u : Fin m → ℤ) : negMonomialEmb m u = -u := by
  rfl

/-- Invert every monomial in a finite support `S⁻¹ = {u⁻¹ : u ∈ S}`. -/
def invSupp {m : ℕ} (S : Finset (Fin m → ℤ)) : Finset (Fin m → ℤ) :=
  S.map (negMonomialEmb m)

@[simp]
theorem mem_invSupp {m : ℕ} {S : Finset (Fin m → ℤ)} {u : Fin m → ℤ} :
    u ∈ invSupp S ↔ -u ∈ S := by
  simp only [invSupp, mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨-u, hu, by simp⟩

@[simp]
theorem invSupp_invSupp {m : ℕ} (S : Finset (Fin m → ℤ)) : invSupp (invSupp S) = S := by
  ext u
  simp

@[simp]
theorem card_invSupp {m : ℕ} (S : Finset (Fin m → ℤ)) : (invSupp S).card = S.card :=
  card_map _

@[simp]
theorem invSupp_nonempty {m : ℕ} {S : Finset (Fin m → ℤ)} :
    (invSupp S).Nonempty ↔ S.Nonempty :=
  map_nonempty

/-- Variable renaming `π(z_1^{e_1} ⋯ z_m^{e_m}) = z_{π(1)}^{e_1} ⋯ z_{π(m)}^{e_m}` along an
equivalence `e : Fin m ≃ Fin m'` of variable indices (`MM-rewritten-updated.tex:626`). -/
def renameMonomialEmb {m m' : ℕ} (e : Fin m ≃ Fin m') : (Fin m → ℤ) ↪ (Fin m' → ℤ) where
  toFun u k := u (e.symm k)
  inj' u v h := funext fun i ↦ by
    have hi := congrFun h (e i)
    simpa using hi

@[simp]
theorem renameMonomialEmb_apply {m m' : ℕ} (e : Fin m ≃ Fin m') (u : Fin m → ℤ) (k : Fin m') :
    renameMonomialEmb e u k = u (e.symm k) := by
  rfl

@[simp]
theorem renameMonomialEmb_refl (m : ℕ) (u : Fin m → ℤ) :
    renameMonomialEmb (Equiv.refl (Fin m)) u = u := by
  rfl

/-- Composing variable renamings composes the underlying equivalences. -/
theorem renameMonomialEmb_trans {m₁ m₂ m₃ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin m₂ ≃ Fin m₃)
    (u : Fin m₁ → ℤ) :
    renameMonomialEmb e₂ (renameMonomialEmb e₁ u) = renameMonomialEmb (e₁.trans e₂) u := by
  rfl

/-- Variable renaming preserves monomial multiplication (exponent addition). -/
theorem renameMonomialEmb_add {m m' : ℕ} (e : Fin m ≃ Fin m') (u v : Fin m → ℤ) :
    renameMonomialEmb e (u + v) = renameMonomialEmb e u + renameMonomialEmb e v := by
  rfl

/-- Variable renaming commutes with monomial inversion (exponent negation). -/
theorem renameMonomialEmb_neg {m m' : ℕ} (e : Fin m ≃ Fin m') (u : Fin m → ℤ) :
    renameMonomialEmb e (-u) = -renameMonomialEmb e u := by
  rfl

/-- Concatenation embedding `(u, v) ↦ u · v` on disjoint variable lists of sizes `m` and `m'`
(`MM-rewritten-updated.tex:854`, Definition 2.6). -/
def concatMonomialEmb (m m' : ℕ) : ((Fin m → ℤ) × (Fin m' → ℤ)) ↪ (Fin (m + m') → ℤ) where
  toFun p := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
  inj' p q h := by
    ext i
    · have hi := congrFun h (finSumFinEquiv (Sum.inl i))
      simpa using hi
    · have hi := congrFun h (finSumFinEquiv (Sum.inr i))
      simpa using hi

@[simp]
theorem concatMonomialEmb_castAdd {m m' : ℕ} (p : (Fin m → ℤ) × (Fin m' → ℤ)) (i : Fin m) :
    concatMonomialEmb m m' p (Fin.castAdd m' i) = p.1 i := by
  change (Sum.elim p.1 p.2) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = p.1 i
  simp

@[simp]
theorem concatMonomialEmb_natAdd {m m' : ℕ} (p : (Fin m → ℤ) × (Fin m' → ℤ)) (j : Fin m') :
    concatMonomialEmb m m' p (Fin.natAdd m j) = p.2 j := by
  change (Sum.elim p.1 p.2) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = p.2 j
  simp

/-- Concatenation of monomials preserves exponent addition. -/
theorem concatMonomialEmb_add {m m' : ℕ} (p q : (Fin m → ℤ) × (Fin m' → ℤ)) :
    concatMonomialEmb m m' (p.1 + q.1, p.2 + q.2) =
      concatMonomialEmb m m' p + concatMonomialEmb m m' q := by
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Concatenation of monomials preserves exponent negation. -/
theorem concatMonomialEmb_neg {m m' : ℕ} (p : (Fin m → ℤ) × (Fin m' → ℤ)) :
    concatMonomialEmb m m' (-p.1, -p.2) = -concatMonomialEmb m m' p := by
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Embedding of `d`-tuples of `m`-variable monomials into `(d * m)`-variable monomials. -/
def powMonomialEmb (d m : ℕ) : (Fin d → Fin m → ℤ) ↪ (Fin (d * m) → ℤ) where
  toFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  inj' f g h := funext fun i ↦ funext fun j ↦ by
    have hij := congrFun h (finProdFinEquiv (i, j))
    simpa using hij

@[simp]
theorem powMonomialEmb_apply (d m : ℕ) (f : Fin d → Fin m → ℤ) (i : Fin d) (j : Fin m) :
    powMonomialEmb d m f (finProdFinEquiv (i, j)) = f i j := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

/-- Tuple-monomial embedding preserves exponent addition. -/
theorem powMonomialEmb_add (d m : ℕ) (f g : Fin d → Fin m → ℤ) :
    powMonomialEmb d m (f + g) = powMonomialEmb d m f + powMonomialEmb d m g := by
  funext k
  rfl

/-- Tuple-monomial embedding preserves exponent negation. -/
theorem powMonomialEmb_neg (d m : ℕ) (f : Fin d → Fin m → ℤ) :
    powMonomialEmb d m (-f) = -powMonomialEmb d m f := by
  funext k
  rfl

/-- A polynomial-product **shape** `P = (I, J, K)` in `m` Laurent variables `z_1, …, z_m`
(`MM-rewritten-updated.tex:647`, Definition 2.1): finite sets of allowed exponent vectors in the
left input, right input, and output. -/
@[ext]
structure Shape (m : ℕ) where
  /-- Allowed monomials `I` in the left input `A(z)`. -/
  leftSupp : Finset (Fin m → ℤ)
  /-- Allowed monomials `J` in the right input `B(z)`. -/
  rightSupp : Finset (Fin m → ℤ)
  /-- Retained monomials `K` in the output `AB`. -/
  outSupp : Finset (Fin m → ℤ)
  deriving DecidableEq

/-- Rename the variables of a shape along `e : Fin m ≃ Fin m'`
(`MM-rewritten-updated.tex:929`). -/
def Shape.rename {m m' : ℕ} (e : Fin m ≃ Fin m') (P : Shape m) : Shape m' where
  leftSupp := P.leftSupp.map (renameMonomialEmb e)
  rightSupp := P.rightSupp.map (renameMonomialEmb e)
  outSupp := P.outSupp.map (renameMonomialEmb e)

@[simp]
theorem Shape.rename_leftSupp {m m' : ℕ} (e : Fin m ≃ Fin m') (P : Shape m) :
    (P.rename e).leftSupp = P.leftSupp.map (renameMonomialEmb e) := by rfl

@[simp]
theorem Shape.rename_rightSupp {m m' : ℕ} (e : Fin m ≃ Fin m') (P : Shape m) :
    (P.rename e).rightSupp = P.rightSupp.map (renameMonomialEmb e) := by rfl

@[simp]
theorem Shape.rename_outSupp {m m' : ℕ} (e : Fin m ≃ Fin m') (P : Shape m) :
    (P.rename e).outSupp = P.outSupp.map (renameMonomialEmb e) := by rfl

@[simp]
theorem Shape.rename_refl {m : ℕ} (P : Shape m) : P.rename (Equiv.refl (Fin m)) = P := by
  rcases P with ⟨L, R, O⟩
  ext u <;> simp [Shape.rename]

/-- Composing variable renamings on a shape composes the equivalences. -/
theorem Shape.rename_rename {m₁ m₂ m₃ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin m₂ ≃ Fin m₃)
    (P : Shape m₁) : (P.rename e₁).rename e₂ = P.rename (e₁.trans e₂) := by
  rcases P with ⟨L, R, O⟩
  ext u <;> simp [Shape.rename, Finset.map_map] <;> rfl

/-- Two shapes are **isomorphic** (`P ≅ Q`, `MM-rewritten-updated.tex:929`) when a bijection of
their variable lists maps the three supports of `P` to those of `Q`. -/
def Shape.Iso {m m' : ℕ} (P : Shape m) (Q : Shape m') : Prop :=
  ∃ e : Fin m ≃ Fin m', Q = P.rename e

/-- The three-leg support tuple `(I, J, K⁻¹)` permuted by `S_3` under role exchanges
(`MM-rewritten-updated.tex:703`). -/
def Shape.legSupp {m : ℕ} (P : Shape m) : Fin 3 → Finset (Fin m → ℤ)
  | 0 => P.leftSupp
  | 1 => P.rightSupp
  | 2 => invSupp P.outSupp

/-- Role exchange `P^σ` for `σ ∈ S_3` (`MM-rewritten-updated.tex:703`): permutes `(I, J, K⁻¹)`
moving position `i` to `σ(i)` and inverts the resulting third support. -/
def Shape.roleExchange {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) : Shape m where
  leftSupp := P.legSupp (σ.symm 0)
  rightSupp := P.legSupp (σ.symm 1)
  outSupp := invSupp (P.legSupp (σ.symm 2))

/-- Left support of a role-exchanged shape `P^σ`. -/
theorem Shape.roleExchange_leftSupp {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.roleExchange σ).leftSupp = P.legSupp (σ.symm 0) := by rfl

/-- Right support of a role-exchanged shape `P^σ`. -/
theorem Shape.roleExchange_rightSupp {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.roleExchange σ).rightSupp = P.legSupp (σ.symm 1) := by rfl

/-- Output support of a role-exchanged shape `P^σ`. -/
theorem Shape.roleExchange_outSupp {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.roleExchange σ).outSupp = invSupp (P.legSupp (σ.symm 2)) := by rfl

/-- Action of `Shape.roleExchange` on the three-leg tuple `(I, J, K⁻¹)`. -/
theorem Shape.legSupp_roleExchange {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) (i : Fin 3) :
    (P.roleExchange σ).legSupp i = P.legSupp (σ.symm i) := by
  rcases P with ⟨L, R, O⟩
  fin_cases i <;> simp [Shape.legSupp, Shape.roleExchange]

@[simp]
theorem Shape.roleExchange_one {m : ℕ} (P : Shape m) : P.roleExchange 1 = P := by
  rcases P with ⟨L, R, O⟩
  refine Shape.ext ?_ ?_ ?_ <;> simp [Shape.legSupp, Shape.roleExchange, Equiv.Perm.one_def]

/-- Successive role exchanges satisfy `(P^σ)^τ = P^{τ σ}` (`MM-rewritten-updated.tex:708`). -/
theorem Shape.roleExchange_roleExchange {m : ℕ} (σ τ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.roleExchange σ).roleExchange τ = P.roleExchange (τ * σ) := by
  refine Shape.ext
    (by simp [Shape.roleExchange_leftSupp, Shape.legSupp_roleExchange, Equiv.Perm.mul_def])
    (by simp [Shape.roleExchange_rightSupp, Shape.legSupp_roleExchange, Equiv.Perm.mul_def])
    (by simp [Shape.roleExchange_outSupp, Shape.legSupp_roleExchange, Equiv.Perm.mul_def])

/-- Exchange `(12)` of the two input roles (`MM-rewritten-updated.tex:284,693`). -/
abbrev Shape.swap12 {m : ℕ} (P : Shape m) : Shape m :=
  P.roleExchange (Equiv.swap 0 1)

/-- Duality `P̂ = P^{23}`, exchanging the right input and output roles while keeping the left
support unchanged (`MM-rewritten-updated.tex:285,695,701`). -/
abbrev Shape.dual {m : ℕ} (P : Shape m) : Shape m :=
  P.roleExchange (Equiv.swap 1 2)

/-- Exchange `(13)` of the left input and output roles (`MM-rewritten-updated.tex:286,697`). -/
abbrev Shape.swap13 {m : ℕ} (P : Shape m) : Shape m :=
  P.roleExchange (Equiv.swap 0 2)

@[simp]
theorem Shape.swap12_leftSupp {m : ℕ} (P : Shape m) : P.swap12.leftSupp = P.rightSupp := by rfl

@[simp]
theorem Shape.swap12_rightSupp {m : ℕ} (P : Shape m) : P.swap12.rightSupp = P.leftSupp := by rfl

@[simp]
theorem Shape.swap12_outSupp {m : ℕ} (P : Shape m) : P.swap12.outSupp = P.outSupp := by
  change invSupp (P.legSupp ((Equiv.swap (0 : Fin 3) 1).symm 2)) = P.outSupp
  have h2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  rw [h2]
  simp [Shape.legSupp]

@[simp]
theorem Shape.dual_leftSupp {m : ℕ} (P : Shape m) : P.dual.leftSupp = P.leftSupp := by
  change P.legSupp ((Equiv.swap (1 : Fin 3) 2).symm 0) = P.leftSupp
  have h0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
  rw [h0]
  rfl

@[simp]
theorem Shape.dual_rightSupp {m : ℕ} (P : Shape m) : P.dual.rightSupp = invSupp P.outSupp := by
  change P.legSupp ((Equiv.swap (1 : Fin 3) 2).symm 1) = invSupp P.outSupp
  have h1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
  rw [h1]
  rfl

@[simp]
theorem Shape.dual_outSupp {m : ℕ} (P : Shape m) : P.dual.outSupp = invSupp P.rightSupp := by
  change invSupp (P.legSupp ((Equiv.swap (1 : Fin 3) 2).symm 2)) = invSupp P.rightSupp
  have h2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
  rw [h2]
  rfl

@[simp]
theorem Shape.swap13_leftSupp {m : ℕ} (P : Shape m) : P.swap13.leftSupp = invSupp P.outSupp := by
  change P.legSupp ((Equiv.swap (0 : Fin 3) 2).symm 0) = invSupp P.outSupp
  have h0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
  rw [h0]
  rfl

@[simp]
theorem Shape.swap13_rightSupp {m : ℕ} (P : Shape m) : P.swap13.rightSupp = P.rightSupp := by
  change P.legSupp ((Equiv.swap (0 : Fin 3) 2).symm 1) = P.rightSupp
  have h1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
  rw [h1]
  rfl

@[simp]
theorem Shape.swap13_outSupp {m : ℕ} (P : Shape m) : P.swap13.outSupp = invSupp P.leftSupp := by
  change invSupp (P.legSupp ((Equiv.swap (0 : Fin 3) 2).symm 2)) = invSupp P.leftSupp
  have h2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
  rw [h2]
  rfl

@[simp]
theorem Shape.dual_dual {m : ℕ} (P : Shape m) : P.dual.dual = P := by
  rcases P with ⟨L, R, O⟩
  simp [Shape.dual, Shape.roleExchange_roleExchange]

@[simp]
theorem Shape.swap12_swap12 {m : ℕ} (P : Shape m) : P.swap12.swap12 = P := by
  rcases P with ⟨L, R, O⟩
  simp [Shape.swap12, Shape.roleExchange_roleExchange]

@[simp]
theorem Shape.swap13_swap13 {m : ℕ} (P : Shape m) : P.swap13.swap13 = P := by
  rcases P with ⟨L, R, O⟩
  simp [Shape.swap13, Shape.roleExchange_roleExchange]

/-- Tensor product `P ⊗ Q` of shapes on disjoint variable lists (`MM-rewritten-updated.tex:854`,
Definition 2.6). -/
def Shape.tprod {m m' : ℕ} (P : Shape m) (Q : Shape m') : Shape (m + m') where
  leftSupp := (P.leftSupp ×ˢ Q.leftSupp).map (concatMonomialEmb m m')
  rightSupp := (P.rightSupp ×ˢ Q.rightSupp).map (concatMonomialEmb m m')
  outSupp := (P.outSupp ×ˢ Q.outSupp).map (concatMonomialEmb m m')

@[simp]
theorem Shape.tprod_leftSupp {m m' : ℕ} (P : Shape m) (Q : Shape m') :
    (P.tprod Q).leftSupp = (P.leftSupp ×ˢ Q.leftSupp).map (concatMonomialEmb m m') := by rfl

@[simp]
theorem Shape.tprod_rightSupp {m m' : ℕ} (P : Shape m) (Q : Shape m') :
    (P.tprod Q).rightSupp = (P.rightSupp ×ˢ Q.rightSupp).map (concatMonomialEmb m m') := by rfl

@[simp]
theorem Shape.tprod_outSupp {m m' : ℕ} (P : Shape m) (Q : Shape m') :
    (P.tprod Q).outSupp = (P.outSupp ×ˢ Q.outSupp).map (concatMonomialEmb m m') := by rfl

/-- Iterated tensor power `P^{⊗ d}` on `d` disjoint variable blocks
(`MM-rewritten-updated.tex:445`). -/
def Shape.tpow (d : ℕ) {m : ℕ} (P : Shape m) : Shape (d * m) where
  leftSupp := (Fintype.piFinset fun _ : Fin d ↦ P.leftSupp).map (powMonomialEmb d m)
  rightSupp := (Fintype.piFinset fun _ : Fin d ↦ P.rightSupp).map (powMonomialEmb d m)
  outSupp := (Fintype.piFinset fun _ : Fin d ↦ P.outSupp).map (powMonomialEmb d m)

@[simp]
theorem Shape.tpow_leftSupp (d : ℕ) {m : ℕ} (P : Shape m) :
    (P.tpow d).leftSupp =
      (Fintype.piFinset fun _ : Fin d ↦ P.leftSupp).map (powMonomialEmb d m) := by rfl

@[simp]
theorem Shape.tpow_rightSupp (d : ℕ) {m : ℕ} (P : Shape m) :
    (P.tpow d).rightSupp =
      (Fintype.piFinset fun _ : Fin d ↦ P.rightSupp).map (powMonomialEmb d m) := by rfl

@[simp]
theorem Shape.tpow_outSupp (d : ℕ) {m : ℕ} (P : Shape m) :
    (P.tpow d).outSupp =
      (Fintype.piFinset fun _ : Fin d ↦ P.outSupp).map (powMonomialEmb d m) := by rfl

/-- Univariate exponent embedding `e ↦ (fun _ : Fin 1 ↦ e)`. -/
def uniMonomialEmb : ℤ ↪ (Fin 1 → ℤ) where
  toFun e _ := e
  inj' _ _ h := congrFun h 0

@[simp]
theorem uniMonomialEmb_apply (e : ℤ) (k : Fin 1) : uniMonomialEmb e k = e := by rfl

/-- Univariate monomial interval `{z^j : lo ≤ j < hi}` as a `Finset (Fin 1 → ℤ)`. -/
def uniIntervalSupp (lo hi : ℤ) : Finset (Fin 1 → ℤ) :=
  (Finset.Ico lo hi).map uniMonomialEmb

@[simp]
theorem mem_uniIntervalSupp {lo hi : ℤ} {u : Fin 1 → ℤ} :
    u ∈ uniIntervalSupp lo hi ↔ lo ≤ u 0 ∧ u 0 < hi := by
  simp only [uniIntervalSupp, mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact he
  · intro hu
    exact ⟨u 0, hu, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩

/-- The univariate **full product** shape `Full_{a,b}` (`MM-rewritten-updated.tex:715`):
`I = {z^i : 0 ≤ i < a}`, `J = {z^j : 0 ≤ j < b}`, `K = {z^k : 0 ≤ k < a + b - 1}`. -/
def fullShape (a b : ℕ) : Shape 1 where
  leftSupp := uniIntervalSupp 0 a
  rightSupp := uniIntervalSupp 0 b
  outSupp := uniIntervalSupp 0 ((a + b - 1 : ℕ) : ℤ)

@[simp]
theorem fullShape_leftSupp (a b : ℕ) : (fullShape a b).leftSupp = uniIntervalSupp 0 a := by rfl

@[simp]
theorem fullShape_rightSupp (a b : ℕ) : (fullShape a b).rightSupp = uniIntervalSupp 0 b := by rfl

@[simp]
theorem fullShape_outSupp (a b : ℕ) :
    (fullShape a b).outSupp = uniIntervalSupp 0 ((a + b - 1 : ℕ) : ℤ) := by rfl

/-- The univariate **middle product** shape `Mid_{a,b} := Full_{a,b}^{23}`
(`MM-rewritten-updated.tex:721`, eq. (2)). -/
def midShape (a b : ℕ) : Shape 1 :=
  (fullShape a b).dual

@[simp]
theorem midShape_eq_dual (a b : ℕ) : midShape a b = (fullShape a b).dual := by rfl

/-- Exchanging input roles on `Full_{a,b}` exchanges the lengths `a` and `b`
(`MM-rewritten-updated.tex:1285`, eq. (9)). -/
theorem fullShape_swap12 (a b : ℕ) : (fullShape a b).swap12 = fullShape b a := by
  refine Shape.ext ?_ ?_ ?_
  · rw [Shape.swap12_leftSupp]; rfl
  · rw [Shape.swap12_rightSupp]; rfl
  · rw [Shape.swap12_outSupp]; simp [Nat.add_comm a b]

/-- Explicit support table of `Mid_{a,b}` (`MM-rewritten-updated.tex:733`):
`I = {z^i : 0 ≤ i < a}`, `J = {z^j : 1 - s ≤ j ≤ 0}`, `K = {z^k : 1 - b ≤ k ≤ 0}`
where `s = a + b - 1`. -/
theorem midShape_mem_supports (a b : ℕ) (u : Fin 1 → ℤ) :
    (u ∈ (midShape a b).leftSupp ↔ 0 ≤ u 0 ∧ u 0 < (a : ℤ)) ∧
      (u ∈ (midShape a b).rightSupp ↔ 1 - ((a + b - 1 : ℕ) : ℤ) ≤ u 0 ∧ u 0 ≤ 0) ∧
      (u ∈ (midShape a b).outSupp ↔ 1 - (b : ℤ) ≤ u 0 ∧ u 0 ≤ 0) := by
  refine ⟨by rw [midShape_eq_dual, Shape.dual_leftSupp]; simp, ?_, ?_⟩
  · simp only [midShape_eq_dual, Shape.dual_rightSupp, fullShape_outSupp, mem_invSupp,
      mem_uniIntervalSupp, Pi.neg_apply]
    omega
  · simp only [midShape_eq_dual, Shape.dual_outSupp, fullShape_rightSupp, mem_invSupp,
      mem_uniIntervalSupp, Pi.neg_apply]
    omega

/-- Singleton `{1}` unit shape `{z^0}` in `m` variables (`MM-rewritten-updated.tex:676`). -/
def unitShape (m : ℕ) : Shape m where
  leftSupp := {0}
  rightSupp := {0}
  outSupp := {0}

@[simp]
theorem unitShape_leftSupp (m : ℕ) : (unitShape m).leftSupp = {0} := by rfl

@[simp]
theorem unitShape_rightSupp (m : ℕ) : (unitShape m).rightSupp = {0} := by rfl

@[simp]
theorem unitShape_outSupp (m : ℕ) : (unitShape m).outSupp = {0} := by rfl

/-! ### Effort of a Shape (`MM-rewritten-updated.tex:774`, eq. (4)) -/

/-- Exponent range length `max_{u ∈ S} u_k - min_{u ∈ S} u_k + 1` along variable `k` for a nonempty
support `S` (`MM-rewritten-updated.tex:775`). -/
def suppRangeLen {m : ℕ} (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (k : Fin m) : ℕ :=
  let proj := S.image (fun u ↦ u k)
  have hproj : proj.Nonempty := hS.image _
  (proj.max' hproj - proj.min' hproj + 1).toNat

/-- Every nonempty support has range length at least `1` along each variable. -/
theorem one_le_suppRangeLen {m : ℕ} (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (k : Fin m) :
    1 ≤ suppRangeLen S hS k := by
  dsimp only [suppRangeLen]
  have hle : (S.image fun u ↦ u k).min' (hS.image _) ≤ (S.image fun u ↦ u k).max' (hS.image _) :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  omega

/-- The **effort** `eff(P) = ∏_{k=1}^m min{a_k + b_k - 1, a_k + h_k - 1, b_k + h_k - 1}` of a
shape `P`, or `0` if any support is empty (`MM-rewritten-updated.tex:780`, eq. (4)). -/
def Shape.effort {m : ℕ} (P : Shape m) : ℕ :=
  if h : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty then
    ∏ k : Fin m,
      let a := suppRangeLen P.leftSupp h.1 k
      let b := suppRangeLen P.rightSupp h.2.1 k
      let hk := suppRangeLen P.outSupp h.2.2 k
      min (min (a + b - 1) (a + hk - 1)) (b + hk - 1)
  else 0

/-! ### Selected Matrix-Polynomial Products (Section 2.1, Definition 2.1) -/

/-- Dimension permutation helper `[r, p, q]` opposite to roles `(1, 2, 3)`
(`MM-rewritten-updated.tex:688`): `r` links roles `{2,3}`, `p` links `{1,3}`, `q` links `{1,2}`. -/
@[expose]
def dimAtRole (p q r : ℕ) : Fin 3 → ℕ
  | 0 => r
  | 1 => p
  | 2 => q

/-- A **selected matrix-polynomial product** `Prod_{I,J,K}[p,q,r]` (`MM-rewritten-updated.tex:647`,
Definition 2.1): a shape `P = (I, J, K)` in `numVars` variables together with matrix dimensions
`p, q, r`. -/
@[ext]
structure SelectedProd where
  /-- Number of Laurent variables `m`. -/
  numVars : ℕ
  /-- Underlying monomial-support shape `P = (I, J, K)`. -/
  shape : Shape numVars
  /-- Row count `p` of left input `A_u` and output `[w](AB)`. -/
  p : ℕ
  /-- Inner dimension `q` (column count of `A_u` and row count of `B_v`). -/
  q : ℕ
  /-- Column count `r` of right input `B_v` and output `[w](AB)`. -/
  r : ℕ
  deriving DecidableEq

/-- Attach matrix dimensions `[p, q, r]` to a shape `P`, written `P[p, q, r]` in the source
(`MM-rewritten-updated.tex:671`). -/
@[expose, simps]
def Shape.withDims {m : ℕ} (P : Shape m) (p q r : ℕ) : SelectedProd where
  numVars := m
  shape := P
  p := p
  q := q
  r := r

/-- Scalar selected product `P[1, 1, 1]` (`MM-rewritten-updated.tex:678`). -/
abbrev Shape.toScalarProd {m : ℕ} (P : Shape m) : SelectedProd :=
  P.withDims 1 1 1

/-- Ordinary `p × q × r` matrix multiplication `Prod_{{1},{1},{1}}[p,q,r]`
(`MM-rewritten-updated.tex:676`). -/
@[expose]
def matMulProd (p q r : ℕ) : SelectedProd :=
  (unitShape 1).withDims p q r

/-- Single scalar multiplication `Prod_{{1},{1},{1}}[1,1,1]` (`MM-rewritten-updated.tex:810`). -/
abbrev scalarMulProd : SelectedProd :=
  matMulProd 1 1 1

/-- Allowed left matrix-polynomial inputs `A(z) = ∑_{u ∈ I} A_u u` over `R`
(`MM-rewritten-updated.tex:653`). -/
abbrev SelectedProd.LeftInput (P : SelectedProd) (R : Type*) : Type _ :=
  P.shape.leftSupp → Matrix (Fin P.p) (Fin P.q) R

/-- Allowed right matrix-polynomial inputs `B(z) = ∑_{v ∈ J} B_v v` over `R`
(`MM-rewritten-updated.tex:654`). -/
abbrev SelectedProd.RightInput (P : SelectedProd) (R : Type*) : Type _ :=
  P.shape.rightSupp → Matrix (Fin P.q) (Fin P.r) R

/-- Selected output coefficient lists `∑_{w ∈ K} [w](AB) w` over `R`
(`MM-rewritten-updated.tex:664`, eq. (1)). -/
abbrev SelectedProd.OutCoeff (P : SelectedProd) (R : Type*) : Type _ :=
  P.shape.outSupp → Matrix (Fin P.p) (Fin P.r) R

/-- Evaluate the selected matrix-polynomial product `Prod_{I,J,K}[p,q,r](A, B)`
(`MM-rewritten-updated.tex:664`, eq. (1)): for each `w ∈ K`, returns
`[w](AB) = ∑_{u ∈ I, v ∈ J, u + v = w} A_u B_v`. -/
def SelectedProd.eval {R : Type*} [Semiring R] (P : SelectedProd)
    (A : P.LeftInput R) (B : P.RightInput R) : P.OutCoeff R :=
  fun w ↦ ∑ u : P.shape.leftSupp, ∑ v : P.shape.rightSupp,
    if u.1 + v.1 = w.1 then A u * B v else 0

/-- Additivity of `SelectedProd.eval` in the left input. -/
theorem SelectedProd.eval_add_left {R : Type*} [Semiring R] (P : SelectedProd)
    (A₁ A₂ : P.LeftInput R) (B : P.RightInput R) :
    P.eval (A₁ + A₂) B = P.eval A₁ B + P.eval A₂ B := by
  funext w
  simp only [SelectedProd.eval, Pi.add_apply, Matrix.add_mul, ite_add_zero,
    Finset.sum_add_distrib]

/-- Homogeneity of `SelectedProd.eval` in the left input. -/
theorem SelectedProd.eval_smul_left {R : Type*} [CommSemiring R] (P : SelectedProd)
    (c : R) (A : P.LeftInput R) (B : P.RightInput R) :
    P.eval (c • A) B = c • P.eval A B := by
  funext w
  simp only [SelectedProd.eval, Pi.smul_apply, Matrix.smul_mul, Finset.smul_sum, smul_ite,
    smul_zero]

/-- Additivity of `SelectedProd.eval` in the right input. -/
theorem SelectedProd.eval_add_right {R : Type*} [Semiring R] (P : SelectedProd)
    (A : P.LeftInput R) (B₁ B₂ : P.RightInput R) :
    P.eval A (B₁ + B₂) = P.eval A B₁ + P.eval A B₂ := by
  funext w
  simp only [SelectedProd.eval, Pi.add_apply, Matrix.mul_add, ite_add_zero,
    Finset.sum_add_distrib]

/-- Homogeneity of `SelectedProd.eval` in the right input. -/
theorem SelectedProd.eval_smul_right {R : Type*} [CommSemiring R] (P : SelectedProd)
    (c : R) (A : P.LeftInput R) (B : P.RightInput R) :
    P.eval A (c • B) = c • P.eval A B := by
  funext w
  simp only [SelectedProd.eval, Pi.smul_apply, Matrix.mul_smul, Finset.smul_sum, smul_ite,
    smul_zero]

/-- Role exchange `P^σ` on a selected product for `σ ∈ S_3` (`MM-rewritten-updated.tex:691`). -/
@[expose, simps]
def SelectedProd.roleExchange (σ : Equiv.Perm (Fin 3)) (P : SelectedProd) : SelectedProd where
  numVars := P.numVars
  shape := P.shape.roleExchange σ
  p := dimAtRole P.p P.q P.r (σ.symm 1)
  q := dimAtRole P.p P.q P.r (σ.symm 2)
  r := dimAtRole P.p P.q P.r (σ.symm 0)

/-- Action of `SelectedProd.roleExchange` on the dimension vector `[r, p, q]`. -/
theorem SelectedProd.dimAtRole_roleExchange (σ : Equiv.Perm (Fin 3)) (P : SelectedProd)
    (i : Fin 3) :
    dimAtRole (P.roleExchange σ).p (P.roleExchange σ).q (P.roleExchange σ).r i =
      dimAtRole P.p P.q P.r (σ.symm i) := by
  fin_cases i <;> rfl

@[simp]
theorem SelectedProd.roleExchange_one (P : SelectedProd) : P.roleExchange 1 = P := by
  rcases P with ⟨m, sh, p, q, r⟩
  dsimp only [SelectedProd.roleExchange]
  rw [Shape.roleExchange_one]
  rfl

/-- Successive role exchanges on selected products satisfy `(P^σ)^τ = P^{τ σ}`
(`MM-rewritten-updated.tex:708`). -/
theorem SelectedProd.roleExchange_roleExchange (σ τ : Equiv.Perm (Fin 3)) (P : SelectedProd) :
    (P.roleExchange σ).roleExchange τ = P.roleExchange (τ * σ) := by
  have hd1 := P.dimAtRole_roleExchange σ (τ.symm 1)
  have hd2 := P.dimAtRole_roleExchange σ (τ.symm 2)
  have hd0 := P.dimAtRole_roleExchange σ (τ.symm 0)
  dsimp only [SelectedProd.roleExchange] at hd1 hd2 hd0 ⊢
  rw [Shape.roleExchange_roleExchange, hd1, hd2, hd0]
  rfl

/-- Exchange `(12)` on selected products: `(P[p,q,r])^{12} = P^{12}[r,q,p]`
(`MM-rewritten-updated.tex:693`). -/
abbrev SelectedProd.swap12 (P : SelectedProd) : SelectedProd :=
  P.roleExchange (Equiv.swap 0 1)

/-- Duality `(23)` on selected products: `(P[p,q,r])^{23} = P^{23}[q,p,r]`
(`MM-rewritten-updated.tex:695`). -/
abbrev SelectedProd.dual (P : SelectedProd) : SelectedProd :=
  P.roleExchange (Equiv.swap 1 2)

/-- Exchange `(13)` on selected products: `(P[p,q,r])^{13} = P^{13}[p,r,q]`
(`MM-rewritten-updated.tex:697`). -/
abbrev SelectedProd.swap13 (P : SelectedProd) : SelectedProd :=
  P.roleExchange (Equiv.swap 0 2)

@[simp]
theorem SelectedProd.swap12_withDims {m : ℕ} (P : Shape m) (p q r : ℕ) :
    (P.withDims p q r).swap12 = P.swap12.withDims r q p := by rfl

@[simp]
theorem SelectedProd.dual_withDims {m : ℕ} (P : Shape m) (p q r : ℕ) :
    (P.withDims p q r).dual = P.dual.withDims q p r := by rfl

@[simp]
theorem SelectedProd.swap13_withDims {m : ℕ} (P : Shape m) (p q r : ℕ) :
    (P.withDims p q r).swap13 = P.swap13.withDims p r q := by rfl

/-- Tensor product `P ⊗ P'` of selected products (`MM-rewritten-updated.tex:854`, Definition 2.6):
tensors the shapes on disjoint variable lists and multiplies matrix dimensions
`[p p', q q', r r']`. -/
@[expose, simps]
def SelectedProd.tprod (P P' : SelectedProd) : SelectedProd where
  numVars := P.numVars + P'.numVars
  shape := P.shape.tprod P'.shape
  p := P.p * P'.p
  q := P.q * P'.q
  r := P.r * P'.r

/-- Isomorphism `P ≅ Q` of selected products (`MM-rewritten-updated.tex:938`): isomorphic shapes
and equal matrix dimensions. -/
def SelectedProd.Iso (P Q : SelectedProd) : Prop :=
  P.shape.Iso Q.shape ∧ P.p = Q.p ∧ P.q = Q.q ∧ P.r = Q.r

/-- Effort `eff(P[p,q,r]) = p q r · eff(P)` of a selected product (`MM-rewritten-updated.tex:785`,
eq. (4)). -/
def SelectedProd.effort (P : SelectedProd) : ℕ :=
  P.p * P.q * P.r * P.shape.effort

/-- Total effort `∑_i eff(T_i)` of a finite list of selected products
(`MM-rewritten-updated.tex:792`). -/
def totalEffort {m : ℕ} (T : Fin m → SelectedProd) : ℕ :=
  ∑ i : Fin m, (T i).effort

/-- Compression rate `(∑_i eff(T_i)) / (∑_j eff(S_j))` of packing `T` using `S`
(`MM-rewritten-updated.tex:792`). -/
noncomputable def compressionRate {m n : ℕ} (T : Fin m → SelectedProd)
    (S : Fin n → SelectedProd) : ℝ :=
  (totalEffort T : ℝ) / (totalEffort S : ℝ)


/-- Characterization of `Shape.Iso`. -/
theorem Shape.iso_iff {m m' : ℕ} {P : Shape m} {Q : Shape m'} :
    P.Iso Q ↔ ∃ e : Fin m ≃ Fin m', Q = P.rename e := by rfl

/-- Characterization of `SelectedProd.Iso`. -/
theorem SelectedProd.iso_iff {P Q : SelectedProd} :
    P.Iso Q ↔ P.shape.Iso Q.shape ∧ P.p = Q.p ∧ P.q = Q.q ∧ P.r = Q.r := by rfl

/-- Formula for `suppRangeLen`. -/
theorem suppRangeLen_eq {m : ℕ} (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (k : Fin m) :
    suppRangeLen S hS k =
      ((S.image fun u ↦ u k).max' (hS.image _) -
        (S.image fun u ↦ u k).min' (hS.image _) + 1).toNat := by rfl

/-- Effort of a shape with nonempty supports. -/
theorem Shape.effort_of_nonempty {m : ℕ} {P : Shape m}
    (h : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty) :
    P.effort = ∏ k : Fin m,
      min (min (suppRangeLen P.leftSupp h.1 k + suppRangeLen P.rightSupp h.2.1 k - 1)
          (suppRangeLen P.leftSupp h.1 k + suppRangeLen P.outSupp h.2.2 k - 1))
        (suppRangeLen P.rightSupp h.2.1 k + suppRangeLen P.outSupp h.2.2 k - 1) := by
  simp [Shape.effort, h]

/-- Effort of a shape with an empty support is `0`. -/
theorem Shape.effort_of_not_nonempty {m : ℕ} {P : Shape m}
    (h : ¬(P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty)) :
    P.effort = 0 := by
  simp [Shape.effort, h]

@[simp]
theorem SelectedProd.effort_eq (P : SelectedProd) :
    P.effort = P.p * P.q * P.r * P.shape.effort := by rfl

/-- Total effort as a sum of individual efforts. -/
theorem totalEffort_eq {m : ℕ} (T : Fin m → SelectedProd) :
    totalEffort T = ∑ i : Fin m, (T i).effort := by rfl

/-- Compression rate as the ratio of total efforts. -/
theorem compressionRate_eq {m n : ℕ} (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) :
    compressionRate T S = (totalEffort T : ℝ) / (totalEffort S : ℝ) := by rfl

/-- Evaluation formula for `SelectedProd.eval` at an output monomial `w ∈ K`. -/
theorem SelectedProd.eval_apply {R : Type*} [Semiring R] (P : SelectedProd)
    (A : P.LeftInput R) (B : P.RightInput R) (w : P.shape.outSupp) :
    P.eval A B w = ∑ u : P.shape.leftSupp, ∑ v : P.shape.rightSupp,
      if u.1 + v.1 = w.1 then A u * B v else 0 := by rfl

attribute [nolint defsWithUnderscore]
  SelectedProd.Iso SelectedProd.LeftInput SelectedProd.OutCoeff SelectedProd.RightInput
  SelectedProd.dual SelectedProd.effort SelectedProd.eval SelectedProd.numVars SelectedProd.p
  SelectedProd.q SelectedProd.r SelectedProd.roleExchange SelectedProd.shape SelectedProd.swap12
  SelectedProd.swap13 SelectedProd.tprod Shape.Iso Shape.dual Shape.effort Shape.leftSupp
  Shape.legSupp Shape.outSupp Shape.rename Shape.rightSupp Shape.roleExchange Shape.swap12
  Shape.swap13 Shape.toScalarProd Shape.tpow Shape.tprod Shape.withDims compressionRate
  concatMonomialEmb dimAtRole fullShape instDecidableEqSelectedProd
  instDecidableEqSelectedProd.decEq instDecidableEqShape instDecidableEqShape.decEq invSupp
  matMulProd midShape negMonomialEmb powMonomialEmb renameMonomialEmb scalarMulProd suppRangeLen
  totalEffort uniIntervalSupp uniMonomialEmb unitShape

end Papers.arxiv_2610_28627
