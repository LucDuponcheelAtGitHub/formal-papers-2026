module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v1),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28627.ComputablePoly
public import Papers.arxiv_2610_28627.PackingBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Batteries.Tactic.Lint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Fixed Matrix Multiplication Identity for Any Rational `τ > 9/4`

Constructs, purely computably (zero `Classical.choice` or `noncomputable` data dependencies),
an explicit `(v, r)` with `v ≥ 2`, `r ≥ 1`, `r < v^τ`, and an exact `ℚ`-bilinear algorithm
`MatMulBilinearScheme v r` for `v × v` matrix multiplication using `r` scalar multiplications for
every rational exponent `τ > 9 / 4` (Pass, `arXiv:2610.28627v1`, Corollary 4.4 / `thm:identity`).

## Main definitions

* `Papers.arxiv_2610_28627.MatMulBilinearScheme`: Computable exact `ℚ`-bilinear algorithm for
  `v × v` matrix multiplication using `r` products (with `.toHasMatMulBilinearAlgo` bridge).
* `Papers.arxiv_2610_28627.FixedMatMulWitness`: Output record `(v, r, scheme)` for Corollary 4.4.
* `Papers.arxiv_2610_28627.fixedMatMulIdentity`: Computable function mapping `(τ : ℚ)` with
  `9 / 4 < τ` to a `FixedMatMulWitness τ` via inline computable primal packing, balanced-word
  amplification, Lagrange separation, iterated rounds, and Bini conversion.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix

private local instance instDecidableEqFun {α β : Type*} [Fintype α] [DecidableEq β] :
    DecidableEq (α → β) :=
  fun f g ↦ decidable_of_iff (∀ x, f x = g x) funext_iff.symm

private local instance instDecidableEqCanon {d m : ℕ} :
    DecidableEq ((Fin d → Fin m) × (Fin d → Fin m)) :=
  inferInstance

private local instance instDecidableEqQ {d m : ℕ} :
    DecidableEq (((Fin d → Fin m) × (Fin d → Fin m)) ×
      ((Fin d → Fin m) × (Fin d → Fin m)) × ((Fin d → Fin m) × (Fin d → Fin m))) :=
  inferInstance

private local instance instDecidableEqMm1 {k : ℕ} :
    DecidableEq ((Fin 1 × Fin 1) × ((Fin 1 × Fin k) × (Fin 1 × Fin k))) := inferInstance

private local instance instDecidableEqMm2 {k : ℕ} :
    DecidableEq ((Fin 1 × Fin k) × ((Fin 1 × Fin 1) × (Fin 1 × Fin k))) := inferInstance

private local instance instDecidableEqMm3 {k : ℕ} :
    DecidableEq ((Fin 1 × Fin k) × ((Fin 1 × Fin k) × (Fin 1 × Fin 1))) := inferInstance

/-! ### Explicit `ℚ`-Bilinear Schemes and Tensor Combinators -/

/-- A computable exact bilinear algorithm for `v × v` matrix multiplication over `ℚ` using `r`
scalar multiplications (`MM-rewritten-updated.tex:1506–1510`). -/
structure MatMulBilinearScheme (v r : ℕ) where
  /-- Left linear encoding matrix `α : Fin r × (Fin v × Fin v) → ℚ`. -/
  α : Matrix (Fin r) (Fin v × Fin v) ℚ
  /-- Right linear encoding matrix `β : Fin r × (Fin v × Fin v) → ℚ`. -/
  β : Matrix (Fin r) (Fin v × Fin v) ℚ
  /-- Output linear decoding matrix `γ : (Fin v × Fin v) × Fin r → ℚ`. -/
  γ : Matrix (Fin v × Fin v) (Fin r) ℚ
  /-- Exact tensor-restriction specification `restrict α β γ (unit r) = mm v v v`. -/
  spec : Cslib.Tensor.restrict α β γ (Cslib.Tensor.unit r) = Cslib.Tensor.mm v v v

/-- Convert a `RankData r (mm v v v)` witness into a `MatMulBilinearScheme v r`. -/
def MatMulBilinearScheme.ofRankData {v r : ℕ}
    (D : RankData r (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _)) :
    MatMulBilinearScheme v r where
  α := D.α; β := D.β; γ := D.γ; spec := D.spec

/-- Every `MatMulBilinearScheme v r` witnesses `HasMatMulBilinearAlgo v r`. -/
theorem MatMulBilinearScheme.toHasMatMulBilinearAlgo {v r : ℕ}
    (S : MatMulBilinearScheme v r) : HasMatMulBilinearAlgo v r := by
  rw [hasMatMulBilinearAlgo_iff]
  let ℓ : Fin r → Matrix (Fin v) (Fin v) ℚ →ₗ[ℚ] ℚ := fun ν ↦
    { toFun := fun A ↦ ∑ x : Fin v × Fin v, S.α ν x * A x.1 x.2
      map_add' := fun A₁ A₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let m : Fin r → Matrix (Fin v) (Fin v) ℚ →ₗ[ℚ] ℚ := fun ν ↦
    { toFun := fun B ↦ ∑ y : Fin v × Fin v, S.β ν y * B y.1 y.2
      map_add' := fun B₁ B₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c B ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let W : Fin r → Matrix (Fin v) (Fin v) ℚ := fun ν ↦ Matrix.of fun i k ↦ S.γ (i, k) ν
  refine ⟨ℓ, m, W, fun A B ↦ ?_⟩; ext i k
  have hbil := congrFun (congrArg (fun M : Cslib.Tensor ℚ _ _ _ ↦
    M.bil (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2)) S.spec) (i, k)
  have hmm : (Cslib.Tensor.mm v v v : Cslib.Tensor ℚ _ _ _).bil
      (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2) (i, k) = (A * B) i k := by
    rw [bil_mm_apply, Matrix.mul_apply]
  have hbu : ∀ u w : Fin r → ℚ, ∀ ν,
      (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _).bil u w ν = u ν * w ν := fun u w ν ↦ by
    simp [Cslib.Tensor.bil, Cslib.Tensor.unit_apply, ite_and, ite_mul]
  rw [← hmm, ← hbil, Cslib.Tensor.bil_restrict]
  simp only [Matrix.mulVec, dotProduct, hbu, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, W, Matrix.of_apply, ℓ, m, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private def DegenData.congrTarget {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T T' : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (hT : T = T') (D : DegenData h T S) : DegenData h T' S := ⟨D.α, D.β, D.γ, hT ▸ D.spec⟩

private def DegenData.unreindexTarget {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {T' : Cslib.Tensor ℚ X'' Y'' Z''} {S : Cslib.Tensor ℚ X' Y' Z'}
    (e₁ : X'' ≃ X) (e₂ : Y'' ≃ Y) (e₃ : Z'' ≃ Z)
    (hT : T = Cslib.Tensor.reindex e₁ e₂ e₃ T') (D : DegenData h T S) : DegenData h T' S :=
  ((D.congrTarget hT).reindexTarget e₁.symm e₂.symm e₃.symm).congrTarget
    (Cslib.Tensor.reindex_symm_reindex e₁ e₂ e₃ T')

private def DegenData.unreindexSource {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z'']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    {S' : Cslib.Tensor ℚ X'' Y'' Z''} (e₁ : X'' ≃ X') (e₂ : Y'' ≃ Y') (e₃ : Z'' ≃ Z')
    (hS : S = Cslib.Tensor.reindex e₁ e₂ e₃ S') (D : DegenData h T S) : DegenData h T S' :=
  ((D.congrSource hS).reindexSource e₁.symm e₂.symm e₃.symm).congrSource
    (Cslib.Tensor.reindex_symm_reindex e₁ e₂ e₃ S')

private def DegenData.refl {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (T : Cslib.Tensor ℚ X Y Z) :
    DegenData 0 T T := DegenData.ofIncl id id id T

private def DegenData.castOrder {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h h' : ℕ} (hh : h = h') {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : DegenData h T S) : DegenData h' T S := ⟨D.α, D.β, D.γ, hh ▸ D.spec⟩

private def SLDegenData.congrTarget {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {f : X → X'} {h : ℕ} {T T' : Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'} (hT : T = T') (D : SLDegenData f h T S) :
    SLDegenData f h T' S := ⟨D.β, D.γ, hT ▸ D.spec⟩

private def SLDegenData.congrSource {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {S S' : Cslib.Tensor ℚ X' Y' Z'} (hS : S = S') (D : SLDegenData f h T S) :
    SLDegenData f h T S' := ⟨D.β, D.γ, hS ▸ D.spec⟩

private def SLDegenData.slSumSourceEquiv {ι κ X Y Z X' Y' Z' : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : ι → Cslib.Tensor ℚ X' Y' Z'}
    (e : κ ≃ ι) (D : SLDegenData f h T (Cslib.Tensor.slSum S)) :
    SLDegenData f h T (Cslib.Tensor.slSum (S ∘ e)) where
  β := D.β.submatrix (Prod.map e id) id; γ := D.γ.submatrix id (Prod.map e id)
  spec := by
    rcases D.spec with ⟨E, hE⟩; refine ⟨E, ?_⟩; rw [← hE]; funext x y z
    simp only [Cslib.Tensor.restrict, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Cslib.Tensor.map_apply, Cslib.Tensor.slSum_apply]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    conv_rhs => rw [← Equiv.sum_comp (Equiv.prodCongr e (Equiv.refl Y'))]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    conv_rhs => rw [← Equiv.sum_comp (Equiv.prodCongr e (Equiv.refl Z'))]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_; simp [e.injective.eq_iff]

private def DegenData.ofDsumConstLe {m n : ℕ} {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (hmn : m ≤ n) (S : Cslib.Tensor ℚ X Y Z) :
    DegenData 0 (Cslib.Tensor.dsum fun _ : Fin m ↦ S) (Cslib.Tensor.dsum fun _ : Fin n ↦ S) :=
  let g := Prod.map (Fin.castLE hmn) (id : _ → X); let gY := Prod.map (Fin.castLE hmn) (id : _ → Y)
  let gZ := Prod.map (Fin.castLE hmn) (id : _ → Z)
  (DegenData.ofIncl g gY gZ _).congrTarget (by
    funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩; simp [g, gY, gZ, Cslib.Tensor.dsum_apply, Fin.ext_iff])

private def DegenData.ofDsumConstEquiv {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] (e : ι ≃ κ) (S : Cslib.Tensor ℚ X Y Z) :
    DegenData 0 (Cslib.Tensor.dsum fun _ : ι ↦ S) (Cslib.Tensor.dsum fun _ : κ ↦ S) :=
  (DegenData.ofIncl (Prod.map e id) (Prod.map e id) (Prod.map e id) _).congrTarget (by
    funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩; simp [Cslib.Tensor.dsum_apply, e.injective.eq_iff])

private def DegenData.mmOfEq {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂) :
    DegenData 0 (Cslib.Tensor.mm p₁ q₁ r₁ : Cslib.Tensor ℚ _ _ _) (Cslib.Tensor.mm p₂ q₂ r₂) :=
  (DegenData.ofIncl (Prod.map (finCongr hp) (finCongr hq))
    (Prod.map (finCongr hq) (finCongr hr)) (Prod.map (finCongr hp) (finCongr hr)) _).congrTarget
    (by funext ⟨a₁, b₁⟩ ⟨b₂, c₂⟩ ⟨a₃, c₃⟩; simp [Cslib.Tensor.mm_apply, Fin.ext_iff])

private def DegenData.mmOfLe {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    DegenData 0 (Cslib.Tensor.mm p q r : Cslib.Tensor ℚ _ _ _) (Cslib.Tensor.mm p' q' r') :=
  (DegenData.ofIncl (Prod.map (Fin.castLE hp) (Fin.castLE hq))
    (Prod.map (Fin.castLE hq) (Fin.castLE hr)) (Prod.map (Fin.castLE hp) (Fin.castLE hr))
    _).congrTarget (by funext ⟨a₁, b₁⟩ ⟨b₂, c₂⟩ ⟨a₃, c₃⟩; simp [Cslib.Tensor.mm_apply, Fin.ext_iff])

private def RankData.mmPowOfTpow {v m R : ℕ}
    (B : RankData R (Cslib.Tensor.tpow m (Cslib.Tensor.mm v v v))) :
    RankData R (Cslib.Tensor.mm (v ^ m) (v ^ m) (v ^ m) : Cslib.Tensor ℚ _ _ _) :=
  let f : Fin (v ^ m) × Fin (v ^ m) → Fin m → Fin v × Fin v :=
    fun p i ↦ (finFunctionFinEquiv.symm p.1 i, finFunctionFinEquiv.symm p.2 i)
  { α := B.α * Cslib.Tensor.incl f
    β := B.β * Cslib.Tensor.incl f
    γ := (Cslib.Tensor.incl f)ᵀ * B.γ
    spec := by
      rw [← Cslib.Tensor.restrict_restrict, B.spec, Cslib.Tensor.restrict_incl]
      funext ⟨a₁, b₁⟩ ⟨b₂, c₂⟩ ⟨a₃, c₃⟩
      simp only [f, Cslib.Tensor.tpow_apply, Cslib.Tensor.mm_apply]
      have hiff : (∀ i : Fin m, finFunctionFinEquiv.symm a₁ i = finFunctionFinEquiv.symm a₃ i ∧
          finFunctionFinEquiv.symm b₁ i = finFunctionFinEquiv.symm b₂ i ∧
          finFunctionFinEquiv.symm c₂ i = finFunctionFinEquiv.symm c₃ i) ↔
          a₁ = a₃ ∧ b₁ = b₂ ∧ c₂ = c₃ := by
        simp only [← finFunctionFinEquiv.symm.injective.eq_iff, funext_iff]; exact
          ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
           fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩
      by_cases h : ∀ i : Fin m, finFunctionFinEquiv.symm a₁ i = finFunctionFinEquiv.symm a₃ i ∧
          finFunctionFinEquiv.symm b₁ i = finFunctionFinEquiv.symm b₂ i ∧
          finFunctionFinEquiv.symm c₂ i = finFunctionFinEquiv.symm c₃ i
      · rw [Finset.prod_eq_one fun i _ ↦ ite_eq_left (h i), ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right fun h' ↦ h (hiff.mpr h')]
        rw [not_forall] at h; rcases h with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi) }

/-! ### Canonical `Q` Tensor and Column-Packing / Round Combinators -/

/-- Canonical balanced tensor `(Full_{a,b})^{⊗ d} ⊗ (Mid_{a,b})^{⊗ d}`. -/
private def canonTensor (d a b : ℕ) :
    Cslib.Tensor ℚ ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)))
      ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)))
      ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) :=
  Cslib.Tensor.tprod (Cslib.Tensor.tpow d (Cslib.Tensor.full a b))
    (Cslib.Tensor.tpow d (Cslib.Tensor.mid a b))

/-- Symmetric round tensor `Q_{a,b} = T ⊗ T^{12} ⊗ T^{13}` (`lem:round-shape`). -/
private def qTensor (d a b : ℕ) :
    Cslib.Tensor ℚ
      (((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))))
      (((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))))
      (((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)))) :=
  Cslib.Tensor.tprod (canonTensor d a b)
    (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (canonTensor d a b))
      (Cslib.Tensor.swap13 (canonTensor d a b)))

private def RankData.qTensorData (d a b : ℕ) : RankData ((a + b - 1) ^ (6 * d)) (qTensor d a b) :=
  let dc : RankData ((a + b - 1) ^ d * (a + b - 1) ^ d) (canonTensor d a b) :=
    ((RankData.full a b).tpow d).tprod ((RankData.mid a b).tpow d)
  let r := (a + b - 1) ^ d * (a + b - 1) ^ d
  have hr : r * (r * r) = (a + b - 1) ^ (6 * d) := by dsimp only [r]; ring
  { α := (dc.tprod (dc.swap12.tprod dc.swap13)).α.submatrix (finCongr hr.symm) id
    β := (dc.tprod (dc.swap12.tprod dc.swap13)).β.submatrix (finCongr hr.symm) id
    γ := (dc.tprod (dc.swap12.tprod dc.swap13)).γ.submatrix id (finCongr hr.symm)
    spec := by
      have h0 := (dc.tprod (dc.swap12.tprod dc.swap13)).spec
      change Cslib.Tensor.restrict
          ((dc.tprod (dc.swap12.tprod dc.swap13)).α.submatrix (finCongr hr.symm) id)
          ((dc.tprod (dc.swap12.tprod dc.swap13)).β.submatrix (finCongr hr.symm) id)
          ((dc.tprod (dc.swap12.tprod dc.swap13)).γ.submatrix id (finCongr hr.symm))
          (Cslib.Tensor.unit ((a + b - 1) ^ (6 * d))) =
        Cslib.Tensor.tprod (canonTensor d a b)
          (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (canonTensor d a b))
            (Cslib.Tensor.swap13 (canonTensor d a b)))
      conv_rhs => rw [← h0]
      funext x y z
      simp only [Cslib.Tensor.restrict_unit, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv (finCongr hr.symm) _ _ fun _ ↦ rfl }

private def RankData.dsumQAndMm (n d a b p : ℕ) :
    RankData (n * ((a + b - 1) ^ (6 * d) * (p * p * p)))
      (Cslib.Tensor.dsum fun _ : Fin n ↦ Cslib.Tensor.tprod (qTensor d a b)
        (Cslib.Tensor.mm p p p)) :=
  let dq := RankData.qTensorData d a b
  let e : Fin p × Fin p × Fin p ≃ Fin (p * p * p) :=
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans
      finProdFinEquiv
  let dmm : RankData (p * p * p) (Cslib.Tensor.mm p p p : Cslib.Tensor ℚ _ _ _) :=
    { α := Matrix.of fun ν x ↦ if (e.symm ν).1 = x.1 ∧ (e.symm ν).2.1 = x.2 then 1 else 0
      β := Matrix.of fun ν y ↦ if (e.symm ν).2.1 = y.1 ∧ (e.symm ν).2.2 = y.2 then 1 else 0
      γ := Matrix.of fun z ν ↦ if z.1 = (e.symm ν).1 ∧ z.2 = (e.symm ν).2.2 then 1 else 0
      spec := by
        funext ⟨a₁, b₁⟩ ⟨b₂, c₂⟩ ⟨a₃, c₃⟩
        rw [Cslib.Tensor.restrict_unit, ← Equiv.sum_comp e]
        simp only [Matrix.of_apply, Equiv.symm_apply_apply, Cslib.Tensor.mm_apply,
          Fintype.sum_prod_type, ite_and, mul_ite, mul_one, mul_zero]
        by_cases ha : a₁ = a₃ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₂ = c₃ <;>
          simp [ha, hb, hc, eq_comm] }
  let d1 := dq.tprod dmm
  { α := (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.α).submatrix finProdFinEquiv.symm id
    β := (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.β).submatrix finProdFinEquiv.symm id
    γ := (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.γ).submatrix id finProdFinEquiv.symm
    spec := by
      have h1 : Cslib.Tensor.restrict (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.α)
          (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.β)
          (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.γ)
          (Cslib.Tensor.dsum fun _ : Fin n ↦ Cslib.Tensor.unit _) =
          Cslib.Tensor.dsum fun _ : Fin n ↦
            Cslib.Tensor.tprod (qTensor d a b) (Cslib.Tensor.mm p p p) := by
        rw [← Cslib.Tensor.restrict_dsum]; simp only [d1.spec]
      have hdu := (Cslib.Tensor.dsum_unit (R := ℚ) n
        ((a + b - 1) ^ (6 * d) * (p * p * p)))
      funext x y z
      have h2 : Cslib.Tensor.restrict
          ((Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.α).submatrix finProdFinEquiv.symm id)
          ((Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.β).submatrix finProdFinEquiv.symm id)
          ((Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.γ).submatrix id finProdFinEquiv.symm)
          (Cslib.Tensor.unit _) x y z =
          Cslib.Tensor.restrict (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.α)
            (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.β)
            (Cslib.Tensor.blockDiag fun _ : Fin n ↦ d1.γ)
            (Cslib.Tensor.reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
              (Cslib.Tensor.unit _)) x y z := by
        simp only [Cslib.Tensor.restrict, Matrix.submatrix_apply, id_eq, Cslib.Tensor.reindex_apply]
        rw [← finProdFinEquiv.sum_comp]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [← finProdFinEquiv.sum_comp]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [← finProdFinEquiv.sum_comp]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
        simp only [Equiv.symm_apply_apply]; rfl
      rw [h2, ← hdu, h1] }

private def DegenData.swap23_qTensor (d a b : ℕ) : DegenData 0 (qTensor d a b) (qTensor d b a) :=
  let hba : a + b - 1 = b + a - 1 := by omega
  let e : (Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)) ≃
      (Fin d → Fin (b + a - 1)) × (Fin d → Fin (b + a - 1)) :=
    Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (finCongr hba))
      (Equiv.arrowCongr (Equiv.refl _) (finCongr hba))
  let f : (((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ×
        ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)))) →
      (((Fin d → Fin (b + a - 1)) × (Fin d → Fin (b + a - 1))) ×
        ((Fin d → Fin (b + a - 1)) × (Fin d → Fin (b + a - 1))) ×
        ((Fin d → Fin (b + a - 1)) × (Fin d → Fin (b + a - 1)))) :=
    fun p ↦ (e (p.2.1.1, p.2.2.2), e (p.1.1, p.2.2.1), e (p.2.1.2, p.1.2))
  (DegenData.ofIncl f f f (qTensor d b a)).congrTarget (by
    funext x y z
    simp only [f, e, qTensor, canonTensor, Cslib.Tensor.tprod_apply, Cslib.Tensor.swap12_apply,
      Cslib.Tensor.swap13_apply, Cslib.Tensor.tpow_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.arrowCongr_apply, Cslib.Tensor.mid_apply, Cslib.Tensor.full_apply]
    have hsw : ∀ u v w : ℕ, (if u < b ∧ v < a ∧ u + v = w then (1 : ℚ) else 0) =
        if v < a ∧ u < b ∧ v + u = w then 1 else 0 := fun u v w ↦
      ite_congr (propext (by rw [add_comm u]; tauto)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp [hsw]; ring)

private def DegenData.mmTprodQOne (d p q r : ℕ) :
    DegenData 0 (Cslib.Tensor.mm p q r)
      (Cslib.Tensor.tprod (qTensor d 1 1) (Cslib.Tensor.mm p q r)) :=
  let x₀ : ((Fin d → Fin (1 + 1 - 1)) × (Fin d → Fin (1 + 1 - 1))) ×
      ((Fin d → Fin (1 + 1 - 1)) × (Fin d → Fin (1 + 1 - 1))) ×
      ((Fin d → Fin (1 + 1 - 1)) × (Fin d → Fin (1 + 1 - 1))) :=
    ((fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 0, fun _ ↦ 0))
  (DegenData.ofIncl (fun x ↦ (x₀, x)) (fun y ↦ (x₀, y)) (fun z ↦ (x₀, z))
    (Cslib.Tensor.tprod (qTensor d 1 1) (Cslib.Tensor.mm p q r))).congrTarget (by
      funext x y z
      have hq : qTensor d 1 1 x₀ x₀ x₀ = (1 : ℚ) := by
        simp [qTensor, canonTensor, x₀, Cslib.Tensor.tprod_apply, Cslib.Tensor.tpow_apply,
          Cslib.Tensor.full_apply, Cslib.Tensor.mid_apply]
      simp [Cslib.Tensor.tprod_apply, hq])

private def DegenData.tprodMmMul {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (T : Cslib.Tensor ℚ X Y Z) (k p : ℕ) :
    DegenData 0 (Cslib.Tensor.tprod T (Cslib.Tensor.mm (k * p) (k * p) (k * p)))
      (Cslib.Tensor.tprod
        (Cslib.Tensor.tprod T (Cslib.Tensor.tprod (Cslib.Tensor.mm 1 1 k)
          (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (Cslib.Tensor.mm 1 1 k))
            (Cslib.Tensor.swap13 (Cslib.Tensor.mm 1 1 k)))))
        (Cslib.Tensor.mm p p p)) :=
  let fX : X × (Fin (k * p) × Fin (k * p)) →
      (X × ((Fin 1 × Fin 1) × ((Fin 1 × Fin k) × (Fin 1 × Fin k)))) × (Fin p × Fin p) :=
    fun ⟨t, a, b⟩ ↦
      let da := finProdFinEquiv.symm a; let db := finProdFinEquiv.symm b
      ((t, ((0, 0), ((0, da.1), (0, db.1)))), (da.2, db.2))
  let fY : Y × (Fin (k * p) × Fin (k * p)) →
      (Y × ((Fin 1 × Fin k) × ((Fin 1 × Fin 1) × (Fin 1 × Fin k)))) × (Fin p × Fin p) :=
    fun ⟨t, b, c⟩ ↦
      let db := finProdFinEquiv.symm b; let dc := finProdFinEquiv.symm c
      ((t, ((0, dc.1), ((0, 0), (0, db.1)))), (db.2, dc.2))
  let fZ : Z × (Fin (k * p) × Fin (k * p)) →
      (Z × ((Fin 1 × Fin k) × ((Fin 1 × Fin k) × (Fin 1 × Fin 1)))) × (Fin p × Fin p) :=
    fun ⟨t, a, c⟩ ↦
      let da := finProdFinEquiv.symm a; let dc := finProdFinEquiv.symm c
      ((t, ((0, dc.1), ((0, da.1), (0, 0)))), (da.2, dc.2))
  (DegenData.ofIncl fX fY fZ _).congrTarget (by
    funext ⟨tx, a₁, b₁⟩ ⟨ty, b₂, c₂⟩ ⟨tz, a₃, c₃⟩
    simp only [fX, fY, fZ, Cslib.Tensor.tprod_apply, Cslib.Tensor.swap12_apply,
      Cslib.Tensor.swap13_apply, Cslib.Tensor.mm_apply, true_and]
    have ha : ((finProdFinEquiv.symm a₁).1 = (finProdFinEquiv.symm a₃).1 ∧
        (finProdFinEquiv.symm a₁).2 = (finProdFinEquiv.symm a₃).2) ↔ a₁ = a₃ := by
      rw [← Prod.mk.injEq]; exact finProdFinEquiv.symm.injective.eq_iff
    have hb : ((finProdFinEquiv.symm b₁).1 = (finProdFinEquiv.symm b₂).1 ∧
        (finProdFinEquiv.symm b₁).2 = (finProdFinEquiv.symm b₂).2) ↔ b₁ = b₂ := by
      rw [← Prod.mk.injEq]; exact finProdFinEquiv.symm.injective.eq_iff
    have hc : ((finProdFinEquiv.symm c₂).1 = (finProdFinEquiv.symm c₃).1 ∧
        (finProdFinEquiv.symm c₂).2 = (finProdFinEquiv.symm c₃).2) ↔ c₂ = c₃ := by
      rw [← Prod.mk.injEq]; exact finProdFinEquiv.symm.injective.eq_iff
    by_cases h : a₁ = a₃ ∧ b₁ = b₂ ∧ c₂ = c₃
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · rw [ite_eq_right h]
      by_cases h1 : (finProdFinEquiv.symm a₁).1 = (finProdFinEquiv.symm a₃).1 <;>
      by_cases h2 : (finProdFinEquiv.symm c₂).1 = (finProdFinEquiv.symm c₃).1 <;>
      by_cases h3 : (finProdFinEquiv.symm b₂).1 = (finProdFinEquiv.symm b₁).1 <;>
      by_cases h4 : (finProdFinEquiv.symm a₁).2 = (finProdFinEquiv.symm a₃).2 ∧
        (finProdFinEquiv.symm b₁).2 = (finProdFinEquiv.symm b₂).2 ∧
        (finProdFinEquiv.symm c₂).2 = (finProdFinEquiv.symm c₃).2 <;>
      simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, zero_mul, mul_one]
      exact absurd ⟨ha.mp ⟨h1, h4.1⟩, hb.mp ⟨h3.symm, h4.2.1⟩, hc.mp ⟨h2, h4.2.2⟩⟩ h)

private def DegenData.tprodMmMul' {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (T : Cslib.Tensor ℚ X Y Z) (k p : ℕ) :
    DegenData 0
      (Cslib.Tensor.tprod
        (Cslib.Tensor.tprod T (Cslib.Tensor.tprod (Cslib.Tensor.mm 1 1 k)
          (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (Cslib.Tensor.mm 1 1 k))
            (Cslib.Tensor.swap13 (Cslib.Tensor.mm 1 1 k)))))
        (Cslib.Tensor.mm p p p))
      (Cslib.Tensor.tprod T (Cslib.Tensor.mm (k * p) (k * p) (k * p))) :=
  let gX : (X × ((Fin 1 × Fin 1) × ((Fin 1 × Fin k) × (Fin 1 × Fin k)))) × (Fin p × Fin p) →
      X × (Fin (k * p) × Fin (k * p)) :=
    fun ⟨⟨t, _, ⟨_, ak⟩, ⟨_, bk⟩⟩, ap, bp⟩ ↦
      (t, (finProdFinEquiv (ak, ap), finProdFinEquiv (bk, bp)))
  let gY : (Y × ((Fin 1 × Fin k) × ((Fin 1 × Fin 1) × (Fin 1 × Fin k)))) × (Fin p × Fin p) →
      Y × (Fin (k * p) × Fin (k * p)) :=
    fun ⟨⟨t, ⟨_, ck⟩, _, ⟨_, bk⟩⟩, bp, cp⟩ ↦
      (t, (finProdFinEquiv (bk, bp), finProdFinEquiv (ck, cp)))
  let gZ : (Z × ((Fin 1 × Fin k) × ((Fin 1 × Fin k) × (Fin 1 × Fin 1)))) × (Fin p × Fin p) →
      Z × (Fin (k * p) × Fin (k * p)) :=
    fun ⟨⟨t, ⟨_, ck⟩, ⟨_, ak⟩, _⟩, ap, cp⟩ ↦
      (t, (finProdFinEquiv (ak, ap), finProdFinEquiv (ck, cp)))
  (DegenData.ofIncl gX gY gZ _).congrTarget (by
    funext ⟨⟨tx, s₁, ⟨t₁, ak₁⟩, ⟨u₁, bk₁⟩⟩, ap₁, bp₁⟩
      ⟨⟨ty, ⟨s₂, ck₂⟩, t₂, ⟨u₂, bk₂⟩⟩, bp₂, cp₂⟩
      ⟨⟨tz, ⟨s₃, ck₃⟩, ⟨t₃, ak₃⟩, u₃⟩, ap₃, cp₃⟩
    have hs1 : s₁ = (0, 0) := Subsingleton.elim _ _
    have ht1 : t₁ = 0 := Subsingleton.elim _ _; have hu1 : u₁ = 0 := Subsingleton.elim _ _
    have hs2 : s₂ = 0 := Subsingleton.elim _ _; have ht2 : t₂ = (0, 0) := Subsingleton.elim _ _
    have hu2 : u₂ = 0 := Subsingleton.elim _ _; have hs3 : s₃ = 0 := Subsingleton.elim _ _
    have ht3 : t₃ = 0 := Subsingleton.elim _ _; have hu3 : u₃ = (0, 0) := Subsingleton.elim _ _
    subst hs1 ht1 hu1 hs2 ht2 hu2 hs3 ht3 hu3
    simp only [gX, gY, gZ, Cslib.Tensor.tprod_apply, Cslib.Tensor.swap12_apply,
      Cslib.Tensor.swap13_apply, Cslib.Tensor.mm_apply, true_and, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
    split_ifs <;> simp_all [eq_comm])

private def cubeEquiv (ι X X' X'' X₂ X₃ X₄ : Type*) :
    (ι × ι × ι) × ((X × (X'' × X₃)) × (X' × (X₂ × X₄))) ≃
      (ι × (X × X')) × ((ι × (X'' × X₂)) × (ι × (X₃ × X₄))) where
  toFun p := ((p.1.1, (p.2.1.1, p.2.2.1)),
    ((p.1.2.1, (p.2.1.2.1, p.2.2.2.1)), (p.1.2.2, (p.2.1.2.2, p.2.2.2.2))))
  invFun q := ((q.1.1, q.2.1.1, q.2.2.1),
    ((q.1.2.1, (q.2.1.2.1, q.2.2.2.1)), (q.1.2.2, (q.2.1.2.2, q.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tprod_dsum_cube {ι : Type*} [DecidableEq ι]
    {X Y Z X' Y' Z' X'' Y'' Z'' X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : Type*}
    (A : Cslib.Tensor ℚ X Y Z) (B : Cslib.Tensor ℚ X' Y' Z')
    (A' : Cslib.Tensor ℚ X'' Y'' Z'') (B' : Cslib.Tensor ℚ X₂ Y₂ Z₂)
    (A'' : Cslib.Tensor ℚ X₃ Y₃ Z₃) (B'' : Cslib.Tensor ℚ X₄ Y₄ Z₄) :
    Cslib.Tensor.tprod (Cslib.Tensor.dsum fun _ : ι ↦ Cslib.Tensor.tprod A B)
        (Cslib.Tensor.tprod (Cslib.Tensor.dsum fun _ : ι ↦ Cslib.Tensor.tprod A' B')
          (Cslib.Tensor.dsum fun _ : ι ↦ Cslib.Tensor.tprod A'' B'')) =
      Cslib.Tensor.reindex (cubeEquiv ι X X' X'' X₂ X₃ X₄) (cubeEquiv ι Y Y' Y'' Y₂ Y₃ Y₄)
        (cubeEquiv ι Z Z' Z'' Z₂ Z₃ Z₄)
        (Cslib.Tensor.dsum fun _ : ι × ι × ι ↦
          Cslib.Tensor.tprod (Cslib.Tensor.tprod A (Cslib.Tensor.tprod A' A''))
            (Cslib.Tensor.tprod B (Cslib.Tensor.tprod B' B''))) := by
  ext ⟨⟨i, x, x'⟩, ⟨⟨j, x'', x₂⟩, ⟨l, x₃, x₄⟩⟩⟩ ⟨⟨i', y, y'⟩, ⟨⟨j', y'', y₂⟩, ⟨l', y₃, y₄⟩⟩⟩
    ⟨⟨i'', z, z'⟩, ⟨⟨j'', z'', z₂⟩, ⟨l'', z₃, z₄⟩⟩⟩
  simp only [Cslib.Tensor.tprod_apply, Cslib.Tensor.dsum_apply, Cslib.Tensor.reindex_apply,
    cubeEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  split_ifs <;> simp_all
  ring

/-- Computable column packing `DegenData H` from `2 w` copies of `canonTensor d a b' ⊗ mm 1 1 u`
to `w` copies of `canonTensor d a b ⊗ mm 1 1 w`. -/
private abbrev ColumnPackingData (d a b b' w u H : ℕ) :=
  DegenData H
    (Cslib.Tensor.dsum fun _ : Fin w ↦
      Cslib.Tensor.tprod (canonTensor d a b) (Cslib.Tensor.mm 1 1 w))
    (Cslib.Tensor.dsum fun _ : Fin (2 * w) ↦
      Cslib.Tensor.tprod (canonTensor d a b') (Cslib.Tensor.mm 1 1 u))

private theorem cube_dsum_canon (n d a b u : ℕ) :
    Cslib.Tensor.tprod (Cslib.Tensor.dsum fun _ : Fin n ↦
          Cslib.Tensor.tprod (canonTensor d a b) (Cslib.Tensor.mm 1 1 u))
        (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (Cslib.Tensor.dsum fun _ : Fin n ↦
            Cslib.Tensor.tprod (canonTensor d a b) (Cslib.Tensor.mm 1 1 u)))
          (Cslib.Tensor.swap13 (Cslib.Tensor.dsum fun _ : Fin n ↦
            Cslib.Tensor.tprod (canonTensor d a b) (Cslib.Tensor.mm 1 1 u)))) =
      Cslib.Tensor.reindex (cubeEquiv _ _ _ _ _ _ _) (cubeEquiv _ _ _ _ _ _ _)
        (cubeEquiv _ _ _ _ _ _ _)
        (Cslib.Tensor.dsum fun _ : Fin n × Fin n × Fin n ↦
          Cslib.Tensor.tprod (qTensor d a b) (Cslib.Tensor.tprod (Cslib.Tensor.mm 1 1 u)
            (Cslib.Tensor.tprod (Cslib.Tensor.swap12 (Cslib.Tensor.mm 1 1 u))
              (Cslib.Tensor.swap13 (Cslib.Tensor.mm 1 1 u))))) := by
  simp only [Cslib.Tensor.swap12_dsum, Cslib.Tensor.swap13_dsum, Cslib.Tensor.swap12_tprod,
    Cslib.Tensor.swap13_tprod, tprod_dsum_cube, qTensor]

private def ColumnPackingData.cubeMm {d a b b' w u H : ℕ}
    (D : ColumnPackingData d a b b' w u H) (p : ℕ) :
    DegenData (3 * H)
      (Cslib.Tensor.dsum fun _ : Fin (w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d a b) (Cslib.Tensor.mm (w * p) (w * p) (w * p)))
      (Cslib.Tensor.dsum fun _ : Fin ((2 * w) ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d a b') (Cslib.Tensor.mm (u * p) (u * p) (u * p))) :=
  let D₃ := D.tprod (D.swap12.tprod D.swap13)
  let D₃''' := (D₃.unreindexTarget _ _ _ (cube_dsum_canon w d a b w)).unreindexSource _ _ _
    (cube_dsum_canon (2 * w) d a b' u)
  let D₄ := (D₃'''.tprod (DegenData.refl (Cslib.Tensor.mm p p p))).castOrder (by ring :
    H + (H + H) + 0 = 3 * H)
  let D₅'' := (D₄.unreindexTarget (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm (Cslib.Tensor.tprod_dsum_left _ _)).unreindexSource
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    (Cslib.Tensor.tprod_dsum_left _ _)
  let eW : Fin (w ^ 3) ≃ Fin w × Fin w × Fin w :=
    (finCongr (by ring : w ^ 3 = w * (w * w))).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))
  let e2W : Fin (2 * w) × Fin (2 * w) × Fin (2 * w) ≃ Fin ((2 * w) ^ 3) :=
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
      (finCongr (by ring : 2 * w * (2 * w * (2 * w)) = (2 * w) ^ 3))
  let stepL := (DegenData.ofDsumConstEquiv eW _).trans
    (DegenData.dsum fun _ ↦ DegenData.tprodMmMul (qTensor d a b) w p)
  let stepR := (DegenData.dsum fun _ ↦ DegenData.tprodMmMul' (qTensor d a b') u p).trans
    (DegenData.ofDsumConstEquiv e2W _)
  ((stepL.trans D₅'').trans stepR).castOrder (by ring)

private def roundDegenData {d L L' w u H₁ H₂ Λ : ℕ}
    (D₁ : ColumnPackingData d L L L' w u H₁) (D₂ : ColumnPackingData d L' L L' w u H₂)
    (hΛ : u ^ 2 * Λ ≤ w ^ 2) (x : ℕ) :
    Σ H', DegenData H'
      (Cslib.Tensor.dsum fun _ : Fin (w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d L L) (Cslib.Tensor.mm (w ^ 2 * Λ * x) (w ^ 2 * Λ * x)
          (w ^ 2 * Λ * x)))
      (Cslib.Tensor.dsum fun _ : Fin (64 * w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d L' L')
          (Cslib.Tensor.mm (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x))) :=
  let hA := (D₁.cubeMm (w * Λ * x)).trans (DegenData.dsum fun _ ↦
    (DegenData.swap23_qTensor d L L').tprod (DegenData.refl _))
  let hB := ((DegenData.dsum fun _ : Fin 8 ↦ D₂.cubeMm (u * Λ * x)).unreindexTarget
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
    (Cslib.Tensor.dsum_dsum _)).unreindexSource (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
    (Equiv.prodAssoc _ _ _) (Cslib.Tensor.dsum_dsum _)
  let e8 : Fin ((2 * w) ^ 3) ≃ Fin 8 × Fin (w ^ 3) :=
    (finCongr (by ring : (2 * w) ^ 3 = 8 * w ^ 3)).trans finProdFinEquiv.symm
  let hmid := (DegenData.dsum fun _ : Fin ((2 * w) ^ 3) ↦
    (DegenData.refl (qTensor d L' L)).tprod
      (DegenData.mmOfEq (by ring) (by ring) (by ring))).trans
    (DegenData.ofDsumConstEquiv e8 _)
  let hle : u * (u * Λ * x) ≤ w ^ 2 * x := by
    calc u * (u * Λ * x) = u ^ 2 * Λ * x := by ring
      _ ≤ w ^ 2 * x := Nat.mul_le_mul_right x hΛ
  let e64 : Fin 8 × Fin ((2 * w) ^ 3) ≃ Fin (64 * w ^ 3) :=
    finProdFinEquiv.trans (finCongr (by ring : 8 * (2 * w) ^ 3 = 64 * w ^ 3))
  let hend := (DegenData.dsum fun _ : Fin 8 × Fin ((2 * w) ^ 3) ↦
    (DegenData.refl (qTensor d L' L')).tprod (DegenData.mmOfLe hle hle hle)).trans
    (DegenData.ofDsumConstEquiv e64 _)
  let hstart := DegenData.dsum fun _ : Fin (w ^ 3) ↦
    (DegenData.refl (qTensor d L L)).tprod (DegenData.mmOfEq (by ring) (by ring) (by ring))
  ⟨_, (hstart.trans ((hA.trans hmid).trans (hB.trans hend)))⟩

/-- Round length step `L ↦ L + ⌈(3L - 1) / (c - 1)⌉` (`thm:packing-identity`). -/
def roundNextLen (c L : ℕ) : ℕ := L + (3 * L - 1 + (c - 2)) / (c - 1)

/-- Round lengths `L₀ = 1`, `L_{j+1} = roundNextLen c L_j`. -/
def roundLen (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => roundNextLen c (roundLen c j)

private theorem one_le_roundLen (c : ℕ) : ∀ j, 1 ≤ roundLen c j
  | 0 => le_rfl
  | j + 1 => (one_le_roundLen c j).trans (Nat.le_add_right _ _)

private theorem roundNextLen_spec {c L : ℕ} (hc : 2 ≤ c) (hL : 1 ≤ L) :
    1 ≤ roundNextLen c L - L ∧ L + 2 * L - 1 ≤ c * (roundNextLen c L - L) ∧
      roundNextLen c L + 2 * L - 1 ≤ c * (roundNextLen c L - L) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
  have e₁ : m + 2 - 1 = m + 1 := by omega
  have e₂ : m + 2 - 2 = m := by omega
  simp only [roundNextLen, e₁, e₂, Nat.add_sub_cancel_left]
  have hdm := Nat.div_add_mod (3 * L - 1 + m) (m + 1)
  have hml := Nat.mod_lt (3 * L - 1 + m) (Nat.succ_pos m)
  have h2 : (m + 2) * ((3 * L - 1 + m) / (m + 1)) =
      (m + 1) * ((3 * L - 1 + m) / (m + 1)) + (3 * L - 1 + m) / (m + 1) := by ring
  rw [h2]
  generalize (3 * L - 1 + m) / (m + 1) = q at hdm h2 ⊢
  generalize (3 * L - 1 + m) % (m + 1) = r at hdm hml
  generalize hP : (m + 1) * q = P at hdm h2 ⊢
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hq ↦ by subst hq; rw [mul_zero] at hP; omega
  omega

private def roundsLoopDegen {c d w u Λ : ℕ}
    (hpack : ∀ L, 1 ≤ L →
      (Σ H₁, ColumnPackingData d L L (roundNextLen c L) w u H₁) ×
      (Σ H₂, ColumnPackingData d (roundNextLen c L) L (roundNextLen c L) w u H₂))
    (hΛ : u ^ 2 * Λ ≤ w ^ 2) :
    ∀ j x : ℕ, Σ H', DegenData H'
      (Cslib.Tensor.dsum fun _ : Fin (w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d 1 1) (Cslib.Tensor.mm (w ^ 2 * Λ ^ j * x)
          (w ^ 2 * Λ ^ j * x) (w ^ 2 * Λ ^ j * x)))
      (Cslib.Tensor.dsum fun _ : Fin (64 ^ j * w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d (roundLen c j) (roundLen c j))
          (Cslib.Tensor.mm (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)))
  | 0, x =>
    let e0 : Fin (w ^ 3) ≃ Fin (64 ^ 0 * w ^ 3) := finCongr (by ring)
    ⟨0, (DegenData.dsum fun _ : Fin (w ^ 3) ↦ (DegenData.refl (qTensor d 1 1)).tprod
        (DegenData.mmOfEq (by ring) (by ring) (by ring))).trans
      (DegenData.ofDsumConstEquiv e0 _)⟩
  | j + 1, x =>
    let D₁ := roundsLoopDegen hpack hΛ j (Λ * x)
    let p := hpack (roundLen c j) (one_le_roundLen c j)
    let D₂ := roundDegenData p.1.2 p.2.2 hΛ x
    let h4 := ((DegenData.dsum fun _ : Fin (64 ^ j) ↦ D₂.2).unreindexTarget (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Cslib.Tensor.dsum_dsum _)).unreindexSource
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
      (Cslib.Tensor.dsum_dsum _)
    let hmid := (DegenData.dsum fun _ : Fin (64 ^ j * w ^ 3) ↦
      (DegenData.refl (qTensor d (roundLen c j) (roundLen c j))).tprod
        (DegenData.mmOfEq (by ring) (by ring) (by ring))).trans
      (DegenData.ofDsumConstEquiv finProdFinEquiv.symm _)
    let e64 : Fin (64 ^ j) × Fin (64 * w ^ 3) ≃ Fin (64 ^ (j + 1) * w ^ 3) :=
      finProdFinEquiv.trans (finCongr (by ring : 64 ^ j * (64 * w ^ 3) = 64 ^ (j + 1) * w ^ 3))
    let hend := DegenData.ofDsumConstEquiv e64 _
    let hstart := DegenData.dsum fun _ : Fin (w ^ 3) ↦
      (DegenData.refl (qTensor d 1 1)).tprod (DegenData.mmOfEq (by ring) (by ring) (by ring))
    ⟨_, hstart.trans ((D₁.2.trans hmid).trans (h4.trans hend))⟩

private def roundsDegenData {c d w u Λ : ℕ} (hw : 1 ≤ w)
    (hpack : ∀ L, 1 ≤ L →
      (Σ H₁, ColumnPackingData d L L (roundNextLen c L) w u H₁) ×
      (Σ H₂, ColumnPackingData d (roundNextLen c L) L (roundNextLen c L) w u H₂))
    (hΛ : u ^ 2 * Λ ≤ w ^ 2) (k : ℕ) :
    Σ H', DegenData H'
      (Cslib.Tensor.mm (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k) : Cslib.Tensor ℚ _ _ _)
      (Cslib.Tensor.unit (64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d))) :=
  let Dk := roundsLoopDegen hpack hΛ k 1
  let w0 : Fin (w ^ 3) := ⟨0, Nat.pow_pos hw⟩
  let Dstart := ((DegenData.mmTprodQOne d (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k)).trans
    ((DegenData.refl (qTensor d 1 1)).tprod (DegenData.mmOfEq
      (p₂ := w ^ 2 * Λ ^ k * 1) (q₂ := w ^ 2 * Λ ^ k * 1) (r₂ := w ^ 2 * Λ ^ k * 1)
      (by ring) (by ring) (by ring)))).trans
    ((DegenData.ofIncl (Prod.mk w0) (Prod.mk w0) (Prod.mk w0)
      (Cslib.Tensor.dsum fun _ : Fin (w ^ 3) ↦
        Cslib.Tensor.tprod (qTensor d 1 1)
          (Cslib.Tensor.mm (w ^ 2 * Λ ^ k * 1) (w ^ 2 * Λ ^ k * 1)
            (w ^ 2 * Λ ^ k * 1)))).congrTarget
      (by funext x y z; simp [Cslib.Tensor.dsum_apply]))
  let dr := RankData.dsumQAndMm (64 ^ k * w ^ 3) d (roundLen c k) (roundLen c k) (w ^ 2 * 1)
  have hr_eq : 64 ^ k * w ^ 3 * ((roundLen c k + roundLen c k - 1) ^ (6 * d) *
      (w ^ 2 * 1 * (w ^ 2 * 1) * (w ^ 2 * 1))) =
      64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d) := by
    rw [show roundLen c k + roundLen c k - 1 = 2 * roundLen c k - 1 by omega]; ring
  let Dend := (dr.toDegenData.reindexSource (finCongr hr_eq) (finCongr hr_eq)
    (finCongr hr_eq)).congrSource (by
      funext a b c'
      simp only [Cslib.Tensor.reindex_apply, Cslib.Tensor.unit_apply, finCongr_symm,
        finCongr_apply, Fin.ext_iff, Fin.val_cast])
  ⟨_, (Dstart.trans Dk.2).trans Dend⟩

/-! ### Computable Balanced-Word Enumeration and Column Packing -/

/-- Exact count of words `Fin d → Fin (c + 2)` with `h` occurrences of `Fin.last (c + 1)`. -/
def balWordCount (c d h : ℕ) : ℕ := Nat.choose d h * (c + 1) ^ (d - h)

private theorem sum_balWordCount (c d : ℕ) :
    (∑ h : Fin (d + 1), balWordCount c d h.val) = (c + 2) ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun h ↦ balWordCount c d h)]
  have hbin := add_pow 1 (c + 1) d
  rw [show 1 + (c + 1) = c + 2 by omega] at hbin
  rw [hbin]; refine Finset.sum_congr rfl fun h _ ↦ ?_; simp [balWordCount, mul_comm]

/-- Computable maximizer `h : Fin (d + 1)` of `balWordCount c d h`. -/
def chooseBalWordCount (c d : ℕ) : Fin (d + 1) :=
  (List.finRange (d + 1)).foldl
    (fun best h ↦ if balWordCount c d best.val ≤ balWordCount c d h.val then h else best)
    ⟨0, Nat.succ_pos d⟩

private theorem balWordCount_le_chooseBalWordCount (c d : ℕ) (h : Fin (d + 1)) :
    balWordCount c d h.val ≤ balWordCount c d (chooseBalWordCount c d).val := by
  let step : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) := fun best h ↦
    if balWordCount c d best.val ≤ balWordCount c d h.val then h else best
  have hgen : ∀ (l : List (Fin (d + 1))) (init : Fin (d + 1)),
      balWordCount c d init.val ≤ balWordCount c d (l.foldl step init).val ∧
      ∀ x ∈ l, balWordCount c d x.val ≤ balWordCount c d (l.foldl step init).val := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ hx ↦ by simp at hx⟩
    | cons a l ih =>
      intro init; rcases ih (step init a) with ⟨h1, h2⟩
      change _ ≤ balWordCount c d (List.foldl step init (a :: l)).val at h1
      change ∀ x ∈ l, _ ≤ balWordCount c d (List.foldl step init (a :: l)).val at h2
      by_cases hcmp : balWordCount c d init.val ≤ balWordCount c d a.val
      · have h1' : balWordCount c d a.val ≤
            balWordCount c d (List.foldl step init (a :: l)).val := by
          simpa only [step, ite_eq_left hcmp] using h1
        exact ⟨le_trans hcmp h1', fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h.symm ▸ h1') (h2 x)⟩
      · have h1' : balWordCount c d init.val ≤
            balWordCount c d (List.foldl step init (a :: l)).val := by
          simpa only [step, ite_eq_right hcmp] using h1
        exact ⟨h1', fun x hx ↦
          (List.mem_cons.mp hx).elim
            (fun h ↦ h.symm ▸ le_trans (Nat.le_of_not_le hcmp) h1') (h2 x)⟩
  exact (hgen (List.finRange (d + 1)) ⟨0, Nat.succ_pos d⟩).2 h (List.mem_finRange h)

private theorem chooseBalWordCount_spec (c d : ℕ) :
    (c + 2) ^ d ≤ (d + 1) * balWordCount c d (chooseBalWordCount c d).val :=
  calc (c + 2) ^ d = ∑ h : Fin (d + 1), balWordCount c d h.val := (sum_balWordCount c d).symm
    _ ≤ ∑ _h : Fin (d + 1), balWordCount c d (chooseBalWordCount c d).val :=
        Finset.sum_le_sum fun h _ ↦ balWordCount_le_chooseBalWordCount c d h
    _ = (d + 1) * balWordCount c d (chooseBalWordCount c d).val := by simp

/-- Computable duplicate-free list of all words `Fin d → Fin (c + 2)` with `h` middle letters. -/
private def balWordsList (c : ℕ) : (d h : ℕ) → List (Fin d → Fin (c + 2))
  | 0, 0 => [fun i ↦ i.elim0]
  | 0, _ + 1 => []
  | d + 1, 0 =>
    (List.finRange (c + 1)).flatMap fun k ↦ (balWordsList c d 0).map (Fin.cons k.castSucc)
  | d + 1, h + 1 =>
    (balWordsList c d h).map (Fin.cons (Fin.last (c + 1))) ++
      (List.finRange (c + 1)).flatMap fun k ↦ (balWordsList c d (h + 1)).map (Fin.cons k.castSucc)

private theorem balWordsList_length (c : ℕ) :
    ∀ d h : ℕ, (balWordsList c d h).length = balWordCount c d h
  | 0, 0 => by simp [balWordsList, balWordCount]
  | 0, h + 1 => by simp [balWordsList, balWordCount]
  | d + 1, 0 => by
    simp only [balWordsList, List.length_flatMap, List.length_map, List.length_finRange,
      balWordsList_length c d 0, balWordCount, Nat.choose_zero_right, Nat.sub_zero, one_mul,
      List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']
  | d + 1, h + 1 => by
    simp only [balWordsList, List.length_append, List.length_map, List.length_flatMap,
      List.length_finRange, balWordsList_length c d h, balWordsList_length c d (h + 1),
      balWordCount, Nat.choose_succ_succ, Nat.succ_sub_succ, List.map_const', List.sum_replicate,
      smul_eq_mul]
    by_cases hhd : h + 1 ≤ d
    · rw [show d - h = (d - (h + 1)) + 1 by omega, pow_succ']; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hhd), zero_mul, mul_zero, add_zero, add_zero]

private theorem finConsInj {n : ℕ} {α : Type*} (a : α) :
    Function.Injective (fun w : Fin n → α ↦ Fin.cons (α := fun _ ↦ α) a w) := fun _ _ huv ↦
  funext fun i ↦ congrFun huv i.succ

private theorem balWordsList_nodup (c : ℕ) : ∀ d h : ℕ, (balWordsList c d h).Nodup
  | 0, 0 => by simp [balWordsList]
  | 0, _ + 1 => by simp [balWordsList]
  | d + 1, 0 => by
    refine List.nodup_flatMap.mpr ⟨fun k _ ↦ (balWordsList_nodup c d 0).map (finConsInj _), ?_⟩
    refine (List.nodup_finRange (c + 1)).pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
    dsimp only [Function.onFun]; rw [List.disjoint_left]; rintro _ h1 h2
    rcases List.mem_map.mp h1 with ⟨w₁, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨w₂, _, heq⟩
    exact hne (Fin.castSucc_injective (c + 1) (by simpa using (congrFun heq 0).symm))
  | d + 1, h + 1 => by
    refine List.nodup_append.mpr ⟨(balWordsList_nodup c d h).map (finConsInj _), ?_, ?_⟩
    · refine List.nodup_flatMap.mpr
        ⟨fun k _ ↦ (balWordsList_nodup c d (h + 1)).map (finConsInj _), ?_⟩
      refine (List.nodup_finRange (c + 1)).pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
      dsimp only [Function.onFun]; rw [List.disjoint_left]; rintro _ h1 h2
      rcases List.mem_map.mp h1 with ⟨w₁, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨w₂, _, heq⟩
      exact hne (Fin.castSucc_injective (c + 1) (by simpa using (congrFun heq 0).symm))
    · rintro _ h1 _ h2 heq
      rcases List.mem_map.mp h1 with ⟨w₁, _, rfl⟩; rcases List.mem_flatMap.mp h2 with ⟨k, _, hk⟩
      rcases List.mem_map.mp hk with ⟨w₂, _, rfl⟩
      have h0 : Fin.last (c + 1) = k.castSucc := by simpa using congrFun heq 0
      exact absurd (congrArg Fin.val h0) (by have := k.isLt; simp; omega)

private theorem balWordsList_count (c : ℕ) :
    ∀ (d h : ℕ) (w : Fin d → Fin (c + 2)), w ∈ balWordsList c d h →
      (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h
  | 0, 0, _, _ => by simp
  | 0, _ + 1, _, hw => by simp [balWordsList] at hw
  | d + 1, 0, _, hw => by
    rcases List.mem_flatMap.mp hw with ⟨k, _, hk⟩; rcases List.mem_map.mp hk with ⟨w', hw', rfl⟩
    rw [Fin.univ_succ, Finset.filter_cons, ite_eq_right (fun h0 ↦ by
      have := k.isLt; have := congrArg Fin.val h0; simp at this; omega), Finset.filter_map]
    rw [Finset.card_map]
    change (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = 0
    exact balWordsList_count c d 0 w' hw'
  | d + 1, h + 1, _, hw => by
    rcases List.mem_append.mp hw with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨w', hw', rfl⟩
      rw [Fin.univ_succ, Finset.filter_cons, ite_eq_left (by simp), Finset.card_cons,
        Finset.filter_map, Finset.card_map]
      change (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card + 1 = h + 1
      rw [balWordsList_count c d h w' hw']
    · rcases List.mem_flatMap.mp h2 with ⟨k, _, hk⟩; rcases List.mem_map.mp hk with ⟨w', hw', rfl⟩
      rw [Fin.univ_succ, Finset.filter_cons, ite_eq_right (fun h0 ↦ by
        have := k.isLt; have := congrArg Fin.val h0; simp at this; omega), Finset.filter_map,
        Finset.card_map]
      change (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h + 1
      exact balWordsList_count c d (h + 1) w' hw'

/-- Computable index-to-word map into `balWordsList c d h`. -/
private def balWordAt (c d h : ℕ) (i : Fin (balWordCount c d h)) : Fin d → Fin (c + 2) :=
  (balWordsList c d h)[i.val]'(by rw [balWordsList_length]; exact i.isLt)

private theorem balWordAt_injective (c d h : ℕ) : Function.Injective (balWordAt c d h) := by
  intro i j hij
  exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp (balWordsList_nodup c d h)
    (a₁ := ⟨i.val, by rw [balWordsList_length]; exact i.isLt⟩)
    (a₂ := ⟨j.val, by rw [balWordsList_length]; exact j.isLt⟩) hij))

private theorem balWordAt_count (c d h : ℕ) (i : Fin (balWordCount c d h)) :
    (Finset.univ.filter fun j ↦ balWordAt c d h i j = Fin.last (c + 1)).card = h :=
  balWordsList_count c d h _ (List.getElem_mem _)

private theorem list_filter_finRange_card {d : ℕ} (p : Fin d → Bool) :
    ((List.finRange d).filter p).length = (Finset.univ.filter fun i ↦ p i = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter p)]
  congr 1; ext i; simp

private theorem list_filter_not_card {c d h : ℕ} {w : Fin d → Fin (c + 2)}
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h) :
    ((List.finRange d).filter fun i ↦ !(w i == Fin.last (c + 1))).length = d - h := by
  rw [list_filter_finRange_card]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun i ↦ w i = Fin.last (c + 1))
  simp only [Finset.card_univ, Fintype.card_fin, hw] at hc
  have hset : (Finset.univ.filter fun i ↦ (!(w i == Fin.last (c + 1))) = true) =
      Finset.univ.filter fun i ↦ w i ≠ Fin.last (c + 1) := by ext i; simp
  change h + (Finset.univ.filter fun i ↦ w i ≠ Fin.last (c + 1)).card = d at hc
  rw [hset]; omega

private def balPairLists {c d : ℕ} (w w' : Fin d → Fin (c + 2)) :
    List (Fin d ⊕ Fin d) × List (Fin d ⊕ Fin d) :=
  (((List.finRange d).filter fun i ↦ !(w i == Fin.last (c + 1))).map Sum.inl ++
      ((List.finRange d).filter fun i ↦ w' i == Fin.last (c + 1)).map Sum.inr,
    ((List.finRange d).filter fun i ↦ w i == Fin.last (c + 1)).map Sum.inl ++
      ((List.finRange d).filter fun i ↦ !(w' i == Fin.last (c + 1))).map Sum.inr)

private theorem balPairLists_length {c d h : ℕ} {w w' : Fin d → Fin (c + 2)}
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) :
    (balPairLists w w').1.length = d ∧ (balPairLists w w').2.length = d := by
  have hl2 : ((List.finRange d).filter fun i ↦ w' i == Fin.last (c + 1)).length = h := by
    rw [list_filter_finRange_card]; simpa [beq_iff_eq] using hw'
  have hr1 : ((List.finRange d).filter fun i ↦ w i == Fin.last (c + 1)).length = h := by
    rw [list_filter_finRange_card]; simpa [beq_iff_eq] using hw
  have hle : h ≤ d := by rw [← hw]; exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_⟩ <;>
    · simp only [balPairLists, List.length_append, List.length_map, hl2, hr1,
        list_filter_not_card hw, list_filter_not_card hw']; omega

private theorem sum_filter_nodup {d : ℕ} (p₁ p₂ : Fin d → Bool) :
    (((List.finRange d).filter p₁).map Sum.inl ++
      ((List.finRange d).filter p₂).map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨((List.nodup_finRange d).filter _).map Sum.inl_injective,
    ((List.nodup_finRange d).filter _).map Sum.inr_injective, ?_⟩
  rintro _ h1 _ h2 heq
  rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
  exact Sum.inl_ne_inr heq

private def canonicalWordPerm {c d h : ℕ} (w w' : Fin d → Fin (c + 2))
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) :
    Fin d ⊕ Fin d ≃ Fin d ⊕ Fin d :=
  let fullList := (balPairLists w w').1
  let midList := (balPairLists w w').2
  have hfl : fullList.length = d := (balPairLists_length hw hw').1
  have hml : midList.length = d := (balPairLists_length hw hw').2
  have hfull_nodup : fullList.Nodup := sum_filter_nodup _ _
  have hmid_nodup : midList.Nodup := sum_filter_nodup _ _
  have hdisj : ∀ p, p ∈ fullList → p ∉ midList := by
    rintro (i | i) h1 h2 <;>
      simp only [fullList, midList, balPairLists, List.mem_append, List.mem_map, Sum.inl.injEq,
        Sum.inr_ne_inl, Sum.inl_ne_inr, Sum.inr.injEq, and_false, exists_false, or_false,
        false_or] at h1 h2
    · rcases h1 with ⟨a, ha, rfl⟩; rcases h2 with ⟨b, hb, hab⟩
      simp only [List.mem_filter, List.mem_finRange, true_and] at ha hb hab
      subst hab; simp [hb] at ha
    · rcases h1 with ⟨a, ha, rfl⟩; rcases h2 with ⟨b, hb, hab⟩
      simp only [List.mem_filter, List.mem_finRange, true_and] at ha hb hab
      subst hab; simp [ha] at hb
  have hcov : ∀ p, p ∉ fullList → p ∈ midList := by
    rintro (i | i) hp <;>
      simp only [fullList, midList, balPairLists, List.mem_append, List.mem_map, Sum.inl.injEq,
        Sum.inr_ne_inl, Sum.inl_ne_inr, Sum.inr.injEq, and_false, exists_false, or_false,
        false_or, not_exists, not_and] at hp ⊢
    · refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
      by_contra hnot
      simp only [Bool.not_eq_true] at hnot
      exact hp i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hnot]⟩) rfl
    · refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
      by_contra hnot
      have hb : (w' i == Fin.last (c + 1)) = true := by
        cases h : (w' i == Fin.last (c + 1)) <;> simp_all
      exact hp i (List.mem_filter.mpr ⟨List.mem_finRange i, hb⟩) rfl
  { toFun := Sum.elim (fun k ↦ fullList[k.val]'(by rw [hfl]; exact k.isLt))
      (fun k ↦ midList[k.val]'(by rw [hml]; exact k.isLt))
    invFun := fun p ↦
      if hp : p ∈ fullList then
        Sum.inl ⟨fullList.idxOf p, by have := List.idxOf_lt_length_iff.mpr hp; omega⟩
      else
        Sum.inr ⟨midList.idxOf p, by have := List.idxOf_lt_length_iff.mpr (hcov p hp); omega⟩
    left_inv := by
      rintro (k | k) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · split_ifs with hp
        · exact congrArg Sum.inl (Fin.ext (hfull_nodup.idxOf_getElem k.val _))
        · exact absurd (List.getElem_mem _) hp
      · split_ifs with hp
        · exact absurd (List.getElem_mem _) (hdisj _ hp)
        · exact congrArg Sum.inr (Fin.ext (hmid_nodup.idxOf_getElem k.val _))
    right_inv := fun p ↦ by
      dsimp only; split_ifs with hp
      · exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp)
      · exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hcov p hp)) }

private theorem canonicalWordPerm_mem_left {c d h : ℕ} (w w' : Fin d → Fin (c + 2))
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) (i : Fin d) :
    match canonicalWordPerm w w' hw hw' (Sum.inl i) with
    | Sum.inl j => w j ≠ Fin.last (c + 1)
    | Sum.inr j => w' j = Fin.last (c + 1) := by
  have hmem : canonicalWordPerm w w' hw hw' (Sum.inl i) ∈ (balPairLists w w').1 := by
    simp only [canonicalWordPerm, Equiv.coe_fn_mk, Sum.elim_inl]
    exact List.getElem_mem _
  rcases List.mem_append.mp hmem with h1 | h1 <;>
    rcases List.mem_map.mp h1 with ⟨j, hj, heq⟩ <;>
    · rw [← heq]; simpa [List.mem_filter, beq_iff_eq] using hj

private theorem canonicalWordPerm_mem_right {c d h : ℕ} (w w' : Fin d → Fin (c + 2))
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) (i : Fin d) :
    match canonicalWordPerm w w' hw hw' (Sum.inr i) with
    | Sum.inl j => w j = Fin.last (c + 1)
    | Sum.inr j => w' j ≠ Fin.last (c + 1) := by
  have hmem : canonicalWordPerm w w' hw hw' (Sum.inr i) ∈ (balPairLists w w').2 := by
    simp only [canonicalWordPerm, Equiv.coe_fn_mk, Sum.elim_inr]
    exact List.getElem_mem _
  rcases List.mem_append.mp hmem with h1 | h1 <;>
    rcases List.mem_map.mp h1 with ⟨j, hj, heq⟩ <;>
    · rw [← heq]; simpa [List.mem_filter, beq_iff_eq] using hj

private def canonicalWordEquiv (a b c d h : ℕ) (w w' : Fin d → Fin (c + 2))
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) :
    ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) ≃
      ((Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1))) :=
  let σ := canonicalWordPerm w w' hw hw'
  ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((Equiv.arrowCongr σ (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _))).symm

private theorem tprod_words_eq_reindex_canonTensor (a b c d h : ℕ) (w w' : Fin d → Fin (c + 2))
    (hw : (Finset.univ.filter fun i ↦ w i = Fin.last (c + 1)).card = h)
    (hw' : (Finset.univ.filter fun i ↦ w' i = Fin.last (c + 1)).card = h) :
    Cslib.Tensor.tprod
        (Cslib.Tensor.tprodPi (primalTargetsTensor a b c ∘ w))
        (Cslib.Tensor.tprodPi (Cslib.Tensor.swap23 ∘ primalTargetsTensor a b c ∘ w')) =
      Cslib.Tensor.reindex (canonicalWordEquiv a b c d h w w' hw hw')
        (canonicalWordEquiv a b c d h w w' hw hw')
        (canonicalWordEquiv a b c d h w w' hw hw') (canonTensor d a b) := by
  let σ := canonicalWordPerm w w' hw hw'
  let g : Fin d ⊕ Fin d →
      Cslib.Tensor ℚ (Fin (a + b - 1)) (Fin (a + b - 1)) (Fin (a + b - 1)) :=
    Sum.elim (primalTargetsTensor a b c ∘ w) (Cslib.Tensor.swap23 ∘ primalTargetsTensor a b c ∘ w')
  have hgL : ∀ i, g (σ (Sum.inl i)) = Cslib.Tensor.full a b := fun i ↦ by
    have hm := canonicalWordPerm_mem_left w w' hw hw' i
    cases hσ : σ (Sum.inl i) with
    | inl j =>
      simp only [hσ, σ] at hm
      have hjc : (w j).val ≤ c := Nat.lt_succ_iff.mp (Fin.lt_last_iff_ne_last.mpr hm)
      simp [g, primalTargetsTensor_of_le hjc]
    | inr j =>
      simp only [hσ, σ] at hm
      have hnot : ¬(w' j).val ≤ c := by rw [hm]; simp [Fin.last]
      simp [g, primalTargetsTensor_of_gt hnot, Cslib.Tensor.mid]
  have hgR : ∀ i, g (σ (Sum.inr i)) = Cslib.Tensor.mid a b := fun i ↦ by
    have hm := canonicalWordPerm_mem_right w w' hw hw' i
    cases hσ : σ (Sum.inr i) with
    | inl j =>
      simp only [hσ, σ] at hm
      have hnot : ¬(w j).val ≤ c := by rw [hm]; simp [Fin.last]
      simp [g, primalTargetsTensor_of_gt hnot]
    | inr j =>
      simp only [hσ, σ] at hm
      have hjc : (w' j).val ≤ c := Nat.lt_succ_iff.mp (Fin.lt_last_iff_ne_last.mpr hm)
      simp [g, primalTargetsTensor_of_le hjc, Cslib.Tensor.mid]
  funext x y z
  have he : ∀ p : (Fin d → Fin (a + b - 1)) × (Fin d → Fin (a + b - 1)),
      (canonicalWordEquiv a b c d h w w' hw hw').symm p =
        (fun i ↦ Sum.elim p.1 p.2 (σ (Sum.inl i)),
          fun i ↦ Sum.elim p.1 p.2 (σ (Sum.inr i))) := fun _ ↦ rfl
  rw [Cslib.Tensor.reindex_apply, he, he, he]
  simp only [canonTensor, Cslib.Tensor.tprod_apply, Cslib.Tensor.tpow_apply,
    Cslib.Tensor.tprodPi_apply, Function.comp_apply]
  calc (∏ i, primalTargetsTensor (K := ℚ) a b c (w i) (x.1 i) (y.1 i) (z.1 i)) *
        ∏ i, Cslib.Tensor.swap23 (primalTargetsTensor (K := ℚ) a b c (w' i))
          (x.2 i) (y.2 i) (z.2 i)
      = ∏ p, g p (Sum.elim x.1 x.2 p) (Sum.elim y.1 y.2 p) (Sum.elim z.1 z.2 p) := by
        rw [Fintype.prod_sum_type]; rfl
    _ = ∏ p, g (σ p) (Sum.elim x.1 x.2 (σ p)) (Sum.elim y.1 y.2 (σ p))
          (Sum.elim z.1 z.2 (σ p)) := (Equiv.prod_comp σ _).symm
    _ = (∏ i, Cslib.Tensor.full a b (Sum.elim x.1 x.2 (σ (Sum.inl i)))
          (Sum.elim y.1 y.2 (σ (Sum.inl i))) (Sum.elim z.1 z.2 (σ (Sum.inl i)))) *
        ∏ i, Cslib.Tensor.mid a b (Sum.elim x.1 x.2 (σ (Sum.inr i)))
          (Sum.elim y.1 y.2 (σ (Sum.inr i))) (Sum.elim z.1 z.2 (σ (Sum.inr i))) := by
        rw [Fintype.prod_sum_type]
        congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
        · rw [hgL i]
        · rw [hgR i]

private def SLDegenData.unreindexTargetId {X Y Z X' Y' Z' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'} {h : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} {T' : Cslib.Tensor ℚ X Y'' Z''} {S : Cslib.Tensor ℚ X' Y' Z'}
    (e₂ : Y'' ≃ Y) (e₃ : Z'' ≃ Z) (hT : T = Cslib.Tensor.reindex (Equiv.refl _) e₂ e₃ T')
    (D : SLDegenData f h T S) : SLDegenData f h T' S :=
  let D' := ((D.congrTarget hT).reindexTarget (Equiv.refl _) e₂.symm e₃.symm).congrTarget
    (Cslib.Tensor.reindex_symm_reindex _ _ _ _)
  { β := D'.β, γ := D'.γ, spec := by
      rcases D'.spec with ⟨E, hE⟩
      exact ⟨E, by simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using hE⟩ }

private def SLDegenData.unreindexSourceId {X Y Z X' Y' Z' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype Y''] [Fintype Z''] [DecidableEq X']
    {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    {S' : Cslib.Tensor ℚ X' Y'' Z''} (e₂ : Y'' ≃ Y') (e₃ : Z'' ≃ Z')
    (hS : S = Cslib.Tensor.reindex (Equiv.refl _) e₂ e₃ S') (D : SLDegenData f h T S) :
    SLDegenData f h T S' :=
  ((D.congrSource hS).reindexSource (Equiv.refl _) e₂.symm e₃.symm).congrSource
    (Cslib.Tensor.reindex_symm_reindex _ _ _ _)

private def SLDegenData.amplify {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {m n h : ℕ} {f : X → X'} {F : Fin m → Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : SLDegenData f h (Cslib.Tensor.slSum F) (Cslib.Tensor.slSum fun _ : Fin n ↦ S)) (d : ℕ) :
    SLDegenData (Prod.map (fun x i ↦ f (x i)) (fun x i ↦ f (x i))) (2 * d * h)
      (Cslib.Tensor.slSum fun w : (Fin d → Fin m) × (Fin d → Fin m) ↦
        Cslib.Tensor.tprod (Cslib.Tensor.tprodPi (F ∘ w.1))
          (Cslib.Tensor.tprodPi (Cslib.Tensor.swap23 ∘ F ∘ w.2)))
      (Cslib.Tensor.slSum fun _ : Fin (n ^ (2 * d)) ↦
        Cslib.Tensor.tprod (Cslib.Tensor.tpow d S)
          (Cslib.Tensor.tpow d (Cslib.Tensor.swap23 S))) :=
  let D' := (D.swap23.congrTarget (Cslib.Tensor.swap23_slSum F)).congrSource
    (Cslib.Tensor.swap23_slSum (fun _ : Fin n ↦ S))
  let D1 := ((D.tpow d).unreindexTargetId _ _ (Cslib.Tensor.tpow_slSum d F)).unreindexSourceId
    _ _ (Cslib.Tensor.tpow_slSum d (fun _ : Fin n ↦ S))
  let D2 := ((D'.tpow d).unreindexTargetId _ _ (Cslib.Tensor.tpow_slSum d _)).unreindexSourceId
    _ _ (Cslib.Tensor.tpow_slSum d _)
  let D3 := ((D1.tprod D2).unreindexTargetId _ _ (Cslib.Tensor.tprod_slSum _ _)).unreindexSourceId
    _ _ (Cslib.Tensor.tprod_slSum _ _)
  let eSrc : Fin (n ^ (2 * d)) ≃ (Fin d → Fin n) × (Fin d → Fin n) :=
    ((finCongr (by rw [two_mul, pow_add])).trans finProdFinEquiv.symm).trans
      (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm)
  let D4 := D3.slSumSourceEquiv eSrc
  { β := D4.β, γ := D4.γ, spec := by
      rcases D4.spec with ⟨E, hE⟩
      refine ⟨E, ?_⟩; rw [show 2 * d * h = d * h + d * h by ring]
      simpa only [Function.comp_def, Cslib.Tensor.tpow, Function.comp_id, Function.id_comp]
        using hE }

private def columnPackingOfCount {a b c t d h : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hc : a + 2 * b - 1 ≤ c * t) :
    Σ H, ColumnPackingData d a b (b + t) (balWordCount c d h ^ 2) (c ^ (2 * d)) H :=
  let w₀ := balWordCount c d h
  let Dprim := primalSLDegenData ha hb ht hc
  let Damp := Dprim.amplify d
  let e : Fin (w₀ ^ 2) → (Fin d → Fin (c + 2)) × (Fin d → Fin (c + 2)) := fun i ↦
    let p := finProdFinEquiv.symm (finCongr (sq w₀) i)
    (balWordAt c d h p.1, balWordAt c d h p.2)
  have he : Function.Injective e := fun i j hij ↦ by
    have hp := Prod.ext (balWordAt_injective c d h (congrArg Prod.fst hij))
      (balWordAt_injective c d h (congrArg Prod.snd hij))
    exact (finCongr (sq w₀)).injective (finProdFinEquiv.symm.injective hp)
  let Dcomp := Damp.slSumComp e he
  let Dsep := Dcomp.separate
  let hT := fun i : Fin (w₀ ^ 2) ↦ tprod_words_eq_reindex_canonTensor a b c d h (e i).1 (e i).2
    (balWordAt_count c d h _) (balWordAt_count c d h _)
  let Dleft := DegenData.dsum fun i : Fin (w₀ ^ 2) ↦
    let eqv := canonicalWordEquiv a b c d h (e i).1 (e i).2
      (balWordAt_count c d h _) (balWordAt_count c d h _)
    ((DegenData.ofIncl eqv eqv eqv
      (Cslib.Tensor.tprod (Cslib.Tensor.tprodPi (primalTargetsTensor a b c ∘ (e i).1))
        (Cslib.Tensor.tprodPi
          (Cslib.Tensor.swap23 ∘ primalTargetsTensor a b c ∘ (e i).2)))).congrTarget (by
      funext x y z
      dsimp only [eqv]; rw [hT i, Cslib.Tensor.reindex_apply]
      simp only [Equiv.symm_apply_apply])).tprod (DegenData.refl (Cslib.Tensor.mm 1 1 (w₀ ^ 2)))
  let Dright := DegenData.ofDsumConstLe (by omega : 2 * w₀ ^ 2 - 1 ≤ 2 * w₀ ^ 2)
    (Cslib.Tensor.tprod (canonTensor d a (b + t)) (Cslib.Tensor.mm 1 1 (c ^ (2 * d))))
  ⟨_, (Dleft.trans (Dsep.congrSource rfl)).trans Dright⟩

/-! ### Computable Closed-Form Parameter Selection for Any Rational `τ > 9 / 4` -/

private theorem rat_eq_toNat_div_den {τ : ℚ} (hτ : 0 < τ) :
    τ = (τ.num.toNat : ℚ) / (τ.den : ℚ) := by
  have hn : (τ.num.toNat : ℤ) = τ.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hτ).le
  (conv_lhs => rw [← Rat.num_div_den τ, ← hn]); push_cast; rfl

private theorem one_add_pow_ge_choose {x : ℚ} (hx : 0 ≤ x) (d k : ℕ) (hk : k ≤ d) :
    (Nat.choose d k : ℚ) * x ^ k ≤ (1 + x) ^ d := by
  rw [add_comm 1 x, add_pow x 1 d]
  have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hterm : (Nat.choose d k : ℚ) * x ^ k =
      x ^ k * 1 ^ (d - k) * (Nat.choose d k : ℚ) := by simp; ring
  rw [hterm]
  exact Finset.single_le_sum (f := fun j ↦ x ^ j * 1 ^ (d - j) * (Nat.choose d j : ℚ))
    (fun j _ ↦ by positivity) hmem

private theorem two_pow_mul_descFactorial_ge (d : ℕ) :
    ∀ j : ℕ, 2 * j ≤ d → d ^ j ≤ 2 ^ j * Nat.descFactorial d j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := two_pow_mul_descFactorial_ge d j (by omega)
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    have h2 : d ≤ 2 * (d - j) := by omega
    calc d ^ j * d ≤ (2 ^ j * Nat.descFactorial d j) * (2 * (d - j)) := Nat.mul_le_mul ih h2
      _ = 2 ^ j * 2 * ((d - j) * Nat.descFactorial d j) := by ring

private def chooseExpAbovePoly (δ C : ℚ) (N : ℕ) : ℕ :=
  let K := N + 1
  max (2 * K) (Nat.ceil (C * ((2 ^ K * K.factorial : ℕ) : ℚ) / δ ^ K) + 1)

private theorem one_le_chooseExpAbovePoly (δ C : ℚ) (N : ℕ) : 1 ≤ chooseExpAbovePoly δ C N :=
  le_trans (by omega : 1 ≤ 2 * (N + 1)) (le_max_left _ _)

private theorem chooseExpAbovePoly_spec_ge {δ C : ℚ} (hδ : 0 < δ) (_hC : 0 ≤ C) (N m : ℕ)
    (hm : chooseExpAbovePoly δ C N ≤ m) : C * (m : ℚ) ^ N < (1 + δ) ^ m := by
  let K := N + 1; have hm2K : 2 * K ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (one_le_chooseExpAbovePoly δ C N) hm
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm1
  have hceil : C * ((2 ^ K * K.factorial : ℕ) : ℚ) / δ ^ K < (m : ℚ) := by
    have hc : Nat.ceil (C * ((2 ^ K * K.factorial : ℕ) : ℚ) / δ ^ K) + 1 ≤ m :=
      le_trans (le_max_right _ _) hm
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega :
      Nat.ceil (C * ((2 ^ K * K.factorial : ℕ) : ℚ) / δ ^ K) < m))
  have hden : (0 : ℚ) < ((2 ^ K * K.factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos K)
  have hstep1 : C * (m : ℚ) ^ N < (m : ℚ) ^ K / ((2 ^ K * K.factorial : ℕ) : ℚ) * δ ^ K := by
    have h2 : C * ((2 ^ K * K.factorial : ℕ) : ℚ) * (m : ℚ) ^ N <
        (m : ℚ) * δ ^ K * (m : ℚ) ^ N :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hδ K)).mp hceil) (pow_pos hm0 N)
    have hpow : (m : ℚ) * (m : ℚ) ^ N = (m : ℚ) ^ K := by simp [K, pow_succ']
    have h2' : C * (m : ℚ) ^ N * ((2 ^ K * K.factorial : ℕ) : ℚ) < (m : ℚ) ^ K * δ ^ K := by
      calc C * (m : ℚ) ^ N * ((2 ^ K * K.factorial : ℕ) : ℚ)
          = C * ((2 ^ K * K.factorial : ℕ) : ℚ) * (m : ℚ) ^ N := by ring
        _ < (m : ℚ) * δ ^ K * (m : ℚ) ^ N := h2
        _ = (m : ℚ) ^ K * δ ^ K := by rw [← hpow]; ring
    rw [div_mul_eq_mul_div]; exact (lt_div_iff₀ hden).mpr h2'
  have hdesc : (m : ℚ) ^ K ≤ ((2 ^ K * K.factorial : ℕ) : ℚ) * (Nat.choose m K : ℚ) := by
    have hnat : m ^ K ≤ 2 ^ K * (K.factorial * Nat.choose m K) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact two_pow_mul_descFactorial_ge m K hm2K
    exact_mod_cast (by linarith [hnat] : m ^ K ≤ (2 ^ K * K.factorial) * Nat.choose m K)
  have hstep2 : (m : ℚ) ^ K / ((2 ^ K * K.factorial : ℕ) : ℚ) * δ ^ K ≤
      (Nat.choose m K : ℚ) * δ ^ K :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mpr (by simpa [mul_comm] using hdesc))
      (pow_nonneg hδ.le K)
  exact lt_of_lt_of_le (lt_of_lt_of_le hstep1 hstep2)
    (one_add_pow_ge_choose hδ.le m K (by omega))

private def rhoQ (c : ℕ) : ℚ := ((c : ℚ) + 2) / ((c : ℚ) - 1)

private theorem rhoQ_pos {c : ℕ} (hc : 2 ≤ c) : 0 < rhoQ c := by
  have hc2 : (2 : ℚ) ≤ c := Nat.cast_le.mpr hc
  have h1 : (0 : ℚ) < (c : ℚ) - 1 := by linarith
  dsimp [rhoQ]; positivity

/-- Computable choice of alphabet parameter `c ≥ 2` from `τ > 9 / 4`. -/
def chooseC (τ : ℚ) : ℕ := Nat.ceil ((8 * τ + 36) / (8 * τ - 18)) + 2

private theorem c_ratio_lt {τ : ℚ} (hτ : (9 : ℚ) / 4 < τ) :
    rhoQ (chooseC τ) ^ (6 * τ.den) <
      (((chooseC τ : ℚ) + 2) / (chooseC τ : ℚ)) ^ (4 * τ.num.toNat) := by
  let c := chooseC τ
  have hc2 : 2 ≤ c := by dsimp [c, chooseC]; omega
  have h18R : (0 : ℝ) < 8 * (τ : ℝ) - 18 := by exact_mod_cast (by linarith : (0 : ℚ) < 8 * τ - 18)
  have hcR : (8 * (τ : ℝ) + 36) / (8 * (τ : ℝ) - 18) < (c : ℝ) := by
    have hq : (8 * τ + 36) / (8 * τ - 18) ≤ Nat.ceil ((8 * τ + 36) / (8 * τ - 18)) := Nat.le_ceil _
    exact_mod_cast (show (8 * τ + 36) / (8 * τ - 18) < (c : ℚ) by
      dsimp only [c, chooseC]; push_cast; linarith)
  have hc2R : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hc1R : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hc0R : (0 : ℝ) < (c : ℝ) := by linarith
  have hr : 2 / ((c : ℝ) + 2) ≤ Real.log (((c : ℝ) + 2) / (c : ℝ)) := by
    have hinv := Real.log_le_sub_one_of_pos (x := (c : ℝ) / ((c : ℝ) + 2)) (by positivity)
    have hlog_inv : Real.log ((c : ℝ) / ((c : ℝ) + 2)) = -Real.log (((c : ℝ) + 2) / (c : ℝ)) := by
      rw [Real.log_div hc0R.ne' (by positivity), Real.log_div (by positivity) hc0R.ne']; ring
    have hsub : (c : ℝ) / ((c : ℝ) + 2) - 1 = -(2 / ((c : ℝ) + 2)) := by field_simp; ring
    linarith
  have hlog_rho : Real.log ((rhoQ c : ℚ) : ℝ) ≤ 3 / ((c : ℝ) - 1) := by
    have hrq : ((rhoQ c : ℚ) : ℝ) = ((c : ℝ) + 2) / ((c : ℝ) - 1) := by push_cast [rhoQ]; ring
    rw [hrq]
    have hle := Real.log_le_sub_one_of_pos (x := ((c : ℝ) + 2) / ((c : ℝ) - 1)) (by positivity)
    have hsub : ((c : ℝ) + 2) / ((c : ℝ) - 1) - 1 = 3 / ((c : ℝ) - 1) := by field_simp; ring
    linarith
  have hkey : 18 / ((c : ℝ) - 1) < 8 * (τ : ℝ) / ((c : ℝ) + 2) := by
    rw [div_lt_div_iff₀ hc1R (by linarith)]; have := (div_lt_iff₀ h18R).mp hcR; nlinarith
  have hτposQ : (0 : ℚ) < τ := by linarith
  have hlog : 6 * Real.log ((rhoQ c : ℚ) : ℝ) <
      4 * (τ : ℝ) * Real.log (((c : ℝ) + 2) / (c : ℝ)) := by
    have hτpos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτposQ
    calc 6 * Real.log ((rhoQ c : ℚ) : ℝ) ≤ 6 * (3 / ((c : ℝ) - 1)) := by linarith
      _ = 18 / ((c : ℝ) - 1) := by ring
      _ < 8 * (τ : ℝ) / ((c : ℝ) + 2) := hkey
      _ = 4 * (τ : ℝ) * (2 / ((c : ℝ) + 2)) := by ring
      _ ≤ 4 * (τ : ℝ) * Real.log (((c : ℝ) + 2) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (by linarith)
  have hτeq : (τ : ℝ) = (τ.num.toNat : ℝ) / (τ.den : ℝ) := by
    simpa [Rat.cast_div] using congrArg ((↑) : ℚ → ℝ) (rat_eq_toNat_div_den hτposQ)
  have hmul := mul_lt_mul_of_pos_right hlog (by exact_mod_cast τ.pos : (0 : ℝ) < τ.den)
  rw [hτeq] at hmul
  have hmul' : ((6 * τ.den : ℕ) : ℝ) * Real.log ((rhoQ c : ℚ) : ℝ) <
      ((4 * τ.num.toNat : ℕ) : ℝ) * Real.log (((c : ℝ) + 2) / (c : ℝ)) := by
    push_cast; field_simp at hmul ⊢; linarith
  rw [← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (by
    exact_mod_cast pow_pos (rhoQ_pos hc2) _) (by positivity)] at hmul'
  exact_mod_cast (by push_cast; exact hmul' : ((rhoQ c ^ (6 * τ.den) : ℚ) : ℝ) <
    (((((c : ℚ) + 2) / (c : ℚ)) ^ (4 * τ.num.toNat) : ℚ) : ℝ))

/-- Computable choice of word-length parameter `d ≥ 1`. -/
def chooseD (τ : ℚ) : ℕ :=
  let c := chooseC τ
  let A : ℚ := (((c : ℚ) + 2) / (c : ℚ)) ^ (4 * τ.num.toNat)
  let B : ℚ := rhoQ c ^ (6 * τ.den)
  max (c ^ 2 + 3)
    (chooseExpAbovePoly (A / B - 1) ((64 : ℚ) ^ τ.den * 4 ^ (4 * τ.num.toNat)) (4 * τ.num.toNat))

private theorem chooseD_spec {τ : ℚ} (hτ : (9 : ℚ) / 4 < τ) :
    let c := chooseC τ; let d := chooseD τ
    1 ≤ d ∧ (d + 1) * c ^ d < (c + 2) ^ d ∧
      (64 : ℚ) ^ τ.den * rhoQ c ^ (6 * τ.den * d) * (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat) <
        (((c : ℚ) + 2) / (c : ℚ)) ^ (4 * τ.num.toNat * d) := by
  let c := chooseC τ; let d := chooseD τ
  have hc2 : 2 ≤ c := by dsimp [c, chooseC]; omega
  have hc0 : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have hd_c2 : c ^ 2 + 3 ≤ d := le_max_left _ _
  have hd1 : 1 ≤ d := by omega
  have hd_gt : (d + 1 : ℚ) < (1 + 2 / (c : ℚ)) ^ d := by
    have hbin := one_add_pow_ge_choose (x := 2 / (c : ℚ)) (by positivity) d 2 (by omega)
    have hch : (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
      have : 2 * Nat.choose d 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hsub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub hd1]; simp
      have hq : 2 * (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) := by
        rw [← hsub]; exact_mod_cast this
      linarith
    have hc2_lt : (c : ℚ) ^ 2 < (d : ℚ) - 1 := by
      have : (c : ℚ) ^ 2 + 2 ≤ (d : ℚ) - 1 := by exact_mod_cast (by omega : c ^ 2 + 2 ≤ d - 1)
      linarith
    have hlt1 : (d + 1 : ℚ) < (Nat.choose d 2 : ℚ) * (2 / (c : ℚ)) ^ 2 := by
      have h1 : (Nat.choose d 2 : ℚ) * (2 / (c : ℚ)) ^ 2 =
          2 * (d : ℚ) * (((d : ℚ) - 1) / (c : ℚ) ^ 2) := by rw [hch]; field_simp
      have hfrac : 1 < ((d : ℚ) - 1) / (c : ℚ) ^ 2 := (one_lt_div (pow_pos hc0 2)).mpr hc2_lt
      have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 2 ≤ d)
      nlinarith
    exact lt_of_lt_of_le hlt1 hbin
  have hword : (d + 1) * c ^ d < (c + 2) ^ d := by
    have h12 : (1 + 2 / (c : ℚ)) ^ d = ((c : ℚ) + 2) ^ d / (c : ℚ) ^ d := by
      rw [show 1 + 2 / (c : ℚ) = ((c : ℚ) + 2) / (c : ℚ) by field_simp, div_pow]
    rw [h12, lt_div_iff₀ (pow_pos hc0 d)] at hd_gt; exact_mod_cast hd_gt
  let A : ℚ := (((c : ℚ) + 2) / (c : ℚ)) ^ (4 * τ.num.toNat)
  let B : ℚ := rhoQ c ^ (6 * τ.den)
  have hBpos : 0 < B := pow_pos (rhoQ_pos hc2) _
  have hexp := chooseExpAbovePoly_spec_ge (sub_pos.mpr ((one_lt_div hBpos).mpr (c_ratio_lt hτ)))
    (by positivity : 0 ≤ (64 : ℚ) ^ τ.den * 4 ^ (4 * τ.num.toNat)) (4 * τ.num.toNat) d
    (le_max_right _ _)
  rw [show 1 + (A / B - 1) = A / B by ring, div_pow] at hexp
  have hexp' := (lt_div_iff₀ (pow_pos hBpos d)).mp hexp
  have hd1Q : (1 : ℚ) ≤ d := by exact_mod_cast hd1
  have h2d : (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat) ≤ (4 * (d : ℚ)) ^ (4 * τ.num.toNat) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h64 : (64 : ℚ) ^ τ.den * B ^ d * (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat) < A ^ d := by
    calc (64 : ℚ) ^ τ.den * B ^ d * (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat)
        ≤ (64 : ℚ) ^ τ.den * B ^ d * (4 * (d : ℚ)) ^ (4 * τ.num.toNat) := by gcongr
      _ = (64 : ℚ) ^ τ.den * 4 ^ (4 * τ.num.toNat) * (d : ℚ) ^ (4 * τ.num.toNat) * B ^ d := by
          rw [mul_pow]; ring
      _ < A ^ d := hexp'
  exact ⟨hd1, hword, by simpa [A, B, pow_mul, mul_assoc] using h64⟩

private theorem roundLen_le_rat {c : ℕ} (hc : 2 ≤ c) (j : ℕ) :
    (roundLen c j : ℚ) ≤ ((c : ℚ) + 2) / 3 * rhoQ c ^ j - ((c : ℚ) - 1) / 3 := by
  have hc2Q : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hc1 : (0 : ℚ) < (c : ℚ) - 1 := by linarith
  have hρpos : 0 ≤ rhoQ c := (rhoQ_pos hc).le
  have hρeq : rhoQ c * ((c : ℚ) - 1) / 3 = ((c : ℚ) - 1) / 3 + 1 := by
    dsimp [rhoQ]; field_simp; ring
  have hnext : ∀ L : ℕ, 1 ≤ L → (roundNextLen c L : ℚ) ≤ rhoQ c * L + 1 := fun L hL ↦ by
    have h1 : ((3 * L - 1 + (c - 2) : ℕ) : ℚ) = 3 * L + c - 3 := by
      rw [show 3 * L - 1 + (c - 2) = 3 * L + c - 3 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have h2 : ((c - 1 : ℕ) : ℚ) = c - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (((3 * L - 1 + (c - 2)) / (c - 1) : ℕ) : ℚ) ≤
        ((3 * L - 1 + (c - 2) : ℕ) : ℚ) / ((c - 1 : ℕ) : ℚ) := Nat.cast_div_le
    rw [h1, h2] at h3; rw [roundNextLen, Nat.cast_add, rhoQ]
    calc (L : ℚ) + (((3 * L - 1 + (c - 2)) / (c - 1) : ℕ) : ℚ)
        ≤ L + (3 * L + c - 3) / ((c : ℚ) - 1) := by linarith
      _ = ((c : ℚ) + 2) / ((c : ℚ) - 1) * L + 1 - 2 / ((c : ℚ) - 1) := by field_simp; ring
      _ ≤ ((c : ℚ) + 2) / ((c : ℚ) - 1) * L + 1 := by
        linarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 2) hc1.le]
  induction j with
  | zero => rw [roundLen, pow_zero, mul_one]; push_cast; linarith
  | succ j ih =>
    rw [roundLen]; have := mul_le_mul_of_nonneg_left ih hρpos
    rw [pow_succ]; nlinarith [hρeq, this, hnext _ (one_le_roundLen c j)]

/-- Output witness of Corollary 4.4 (`thm:identity`) for a rational exponent `τ > 9 / 4`. -/
structure FixedMatMulWitness (τ : ℚ) where
  /-- Matrix dimension `v ≥ 2`. -/
  v : ℕ
  /-- Multiplication count `r ≥ 1`. -/
  r : ℕ
  /-- Non-trivial dimension guard `2 ≤ v`. -/
  hv : 2 ≤ v
  /-- Non-trivial rank guard `1 ≤ r`. -/
  hr : 1 ≤ r
  /-- Exact rational exponent inequality `r ^ τ.den < v ^ τ.num.toNat`. -/
  hrv_rat : r ^ τ.den < v ^ τ.num.toNat
  /-- Real exponent inequality `(r : ℝ) < (v : ℝ) ^ (τ : ℝ)`. -/
  hrv : (r : ℝ) < (v : ℝ) ^ (τ : ℝ)
  /-- Computable exact `ℚ`-bilinear algorithm for `v × v` matrix multiplication of rank `r`. -/
  scheme : MatMulBilinearScheme v r

private theorem rpow_bound_of_k {c d w Λ k : ℕ} {τ : ℚ} (hc2 : 2 ≤ c)
    (haK_pos : 0 < ((64 : ℚ) * rhoQ c ^ (6 * d)) ^ τ.den)
    (hw_pos : 0 < (w : ℚ) ^ (2 * τ.num.toNat))
    (hk_spec : ((w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d)) ^ τ.den /
        (w : ℚ) ^ (2 * τ.num.toNat) <
      (((Λ : ℚ) ^ τ.num.toNat) / (((64 : ℚ) * rhoQ c ^ (6 * d)) ^ τ.den)) ^ k) :
    ((64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d) : ℕ) : ℚ) ^ τ.den <
      ((w ^ 2 * Λ ^ k : ℕ) : ℚ) ^ τ.num.toNat := by
  let aK : ℚ := ((64 : ℚ) * rhoQ c ^ (6 * d)) ^ τ.den
  let bK : ℚ := (Λ : ℚ) ^ τ.num.toNat
  have hLk : ((2 * roundLen c k - 1 : ℕ) : ℚ) ≤ 2 * ((c : ℚ) + 2) / 3 * rhoQ c ^ k := by
    have h1 : ((2 * roundLen c k - 1 : ℕ) : ℚ) ≤ 2 * (roundLen c k : ℚ) :=
      by exact_mod_cast Nat.sub_le (2 * roundLen c k) 1
    have h2 := roundLen_le_rat hc2 k
    have hc2Q : (2 : ℚ) ≤ c := by exact_mod_cast hc2
    have h3 : (0 : ℚ) ≤ ((c : ℚ) - 1) / 3 := by linarith
    nlinarith
  have hr'le : ((64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d) : ℕ) : ℚ) ≤
      (w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d) * ((64 : ℚ) * rhoQ c ^ (6 * d)) ^ k := by
    push_cast
    calc (64 : ℚ) ^ k * (w : ℚ) ^ 9 * ((2 * roundLen c k - 1 : ℕ) : ℚ) ^ (6 * d)
        ≤ (64 : ℚ) ^ k * (w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3 * rhoQ c ^ k) ^ (6 * d) := by gcongr
      _ = (w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d) *
          ((64 : ℚ) * rhoQ c ^ (6 * d)) ^ k := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hr'pow : ((64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d) : ℕ) : ℚ) ^ τ.den ≤
      ((w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d)) ^ τ.den * aK ^ k := by
    have h1 := pow_le_pow_left₀ (by positivity) hr'le τ.den
    rw [mul_pow] at h1
    rw [show (((64 : ℚ) * rhoQ c ^ (6 * d)) ^ k) ^ τ.den = aK ^ k by
      dsimp only [aK]; rw [← pow_mul, mul_comm k τ.den, pow_mul]] at h1
    exact h1
  have hlt1 : ((w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d)) ^ τ.den * aK ^ k <
      (w : ℚ) ^ (2 * τ.num.toNat) * bK ^ k := by
    rw [div_pow bK aK k, div_lt_div_iff₀ hw_pos (pow_pos haK_pos k), mul_comm (bK ^ k)] at hk_spec
    exact hk_spec
  have hVpow : ((w ^ 2 * Λ ^ k : ℕ) : ℚ) ^ τ.num.toNat =
      (w : ℚ) ^ (2 * τ.num.toNat) * bK ^ k := by
    dsimp only [bK]; push_cast; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k _]; ring
  exact lt_of_le_of_lt hr'pow (hlt1.trans_eq hVpow.symm)

private theorem final_bound_of_m {D r' V m : ℕ} {τ : ℚ} (hm1 : 1 ≤ m)
    (hr'q_pos : (0 : ℚ) < (r' : ℚ) ^ τ.den)
    (hexp : (((D + 1 : ℕ) : ℚ) ^ τ.den) * (m : ℚ) ^ τ.den <
      ((V : ℚ) ^ τ.num.toNat / (r' : ℚ) ^ τ.den) ^ m) :
    ((D * m + 1) * r' ^ m) ^ τ.den < (V ^ m) ^ τ.num.toNat := by
  rw [div_pow] at hexp
  have hm1Q : (1 : ℚ) ≤ m := by exact_mod_cast hm1
  have hDm : ((D * m + 1 : ℕ) : ℚ) ≤ ((D + 1 : ℕ) : ℚ) * (m : ℚ) := by push_cast; nlinarith
  have hDmp : ((D * m + 1 : ℕ) : ℚ) ^ τ.den ≤ ((D + 1 : ℕ) : ℚ) ^ τ.den * (m : ℚ) ^ τ.den := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hDm τ.den
  have hm_spec : ((D * m + 1 : ℕ) : ℚ) ^ τ.den * ((r' : ℚ) ^ τ.den) ^ m <
      ((V : ℚ) ^ τ.num.toNat) ^ m :=
    (lt_div_iff₀ (pow_pos hr'q_pos m)).mp (lt_of_le_of_lt hDmp hexp)
  have hq : (((D * m + 1) * r' ^ m : ℕ) : ℚ) ^ τ.den < ((V ^ m : ℕ) : ℚ) ^ τ.num.toNat := by
    push_cast; rw [mul_pow, ← pow_mul, mul_comm m τ.den, pow_mul]
    simpa [← pow_mul, mul_comm m τ.num.toNat] using hm_spec
  exact_mod_cast hq

private def ColumnPackingData.congrB' {d a b b₁ b₂ w u H : ℕ} (h : b₁ = b₂)
    (D : ColumnPackingData d a b b₁ w u H) : ColumnPackingData d a b b₂ w u H := by
  subst h; exact D

private def roundPackPair (c d h L : ℕ) (hc2 : 2 ≤ c) (hL : 1 ≤ L) :
    (Σ H₁, ColumnPackingData d L L (roundNextLen c L) (balWordCount c d h ^ 2)
        (c ^ (2 * d)) H₁) ×
      (Σ H₂, ColumnPackingData d (roundNextLen c L) L (roundNextLen c L)
        (balWordCount c d h ^ 2) (c ^ (2 * d)) H₂) :=
  let hsp := roundNextLen_spec hc2 hL; have hle : L ≤ roundNextLen c L := Nat.le_add_right _ _
  have hsub : L + (roundNextLen c L - L) = roundNextLen c L := Nat.add_sub_cancel' hle
  let p₁ := columnPackingOfCount (a := L) (b := L) (c := c) (t := roundNextLen c L - L)
    (d := d) (h := h) hL hL hsp.1 hsp.2.1
  let p₂ := columnPackingOfCount (a := roundNextLen c L) (b := L) (c := c)
    (t := roundNextLen c L - L) (d := d) (h := h) (hL.trans hle) hL hsp.1 hsp.2.2
  (⟨p₁.1, p₁.2.congrB' hsub⟩, ⟨p₂.1, p₂.2.congrB' hsub⟩)

/-- **Corollary 4.4 (`thm:identity`, computable explicit construction)**:
for any rational `τ > 9 / 4`, explicitly constructs integers `v ≥ 2`, `r ≥ 1` with `r < v^τ`
and a computable exact rational bilinear algorithm `scheme : MatMulBilinearScheme v r` for
`v × v` matrix multiplication using `r` scalar multiplications (`MM-rewritten-updated.tex:1506`). -/
def fixedMatMulIdentity (τ : ℚ) (hτ : (9 : ℚ) / 4 < τ) : FixedMatMulWitness τ :=
  let c := chooseC τ; let d := chooseD τ; let h := chooseBalWordCount c d
  let w₀ := balWordCount c d h.val; let y := w₀ / c ^ d; let w := w₀ ^ 2
  let u := c ^ (2 * d); let Λ := y ^ 4
  have hc2 : 2 ≤ c := by dsimp [c, chooseC]; omega
  have hDspec := chooseD_spec hτ; have hd1 : 1 ≤ d := hDspec.1
  have hcd_pos : 0 < c ^ d := Nat.pow_pos (by omega)
  have hw₀_gt : c ^ d < w₀ := Nat.lt_of_mul_lt_mul_left
    (lt_of_lt_of_le hDspec.2.1 (chooseBalWordCount_spec c d))
  have hy1 : 1 ≤ y := (Nat.le_div_iff_mul_le hcd_pos).mpr (by simpa using hw₀_gt.le)
  have hy2 : w₀ < (y + 1) * c ^ d := (Nat.div_lt_iff_lt_mul hcd_pos).mp (Nat.lt_succ_self _)
  have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
  have hΛ : u ^ 2 * Λ ≤ w ^ 2 := by
    calc u ^ 2 * Λ = (y * c ^ d) ^ 4 := by dsimp only [u, Λ]; ring
      _ ≤ w₀ ^ 4 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 4
      _ = w ^ 2 := by dsimp only [w]; ring
  have hΛτ : (64 : ℚ) ^ τ.den * rhoQ c ^ (6 * d * τ.den) < (Λ : ℚ) ^ τ.num.toNat := by
    have hlt : ((c : ℚ) + 2) ^ d < 2 * ((d : ℚ) + 1) * y * (c : ℚ) ^ d := by
      have h1 : (w₀ : ℚ) < ((y : ℚ) + 1) * (c : ℚ) ^ d := by exact_mod_cast hy2
      have hy1Q : (1 : ℚ) ≤ y := by exact_mod_cast hy1
      have h2 : (y : ℚ) + 1 ≤ 2 * (y : ℚ) := by linarith
      have h3 : (0 : ℚ) < (c : ℚ) ^ d := by exact_mod_cast hcd_pos
      have hcnt : ((c : ℚ) + 2) ^ d ≤ ((d : ℚ) + 1) * w₀ := by
        exact_mod_cast chooseBalWordCount_spec c d
      nlinarith [mul_le_mul_of_nonneg_right h2 h3.le,
        mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℚ) < (d : ℚ) + 1)]
    have hpow : (((c : ℚ) + 2) / (c : ℚ)) ^ d < 2 * ((d : ℚ) + 1) * y := by
      rw [div_pow, div_lt_iff₀ (by exact_mod_cast hcd_pos)]; simpa [mul_assoc] using hlt
    have hpow4 : (((c : ℚ) + 2) / (c : ℚ)) ^ (4 * τ.num.toNat * d) <
        ((2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat)) * (Λ : ℚ) ^ τ.num.toNat := by
      have h4 := pow_lt_pow_left₀ hpow (by positivity)
        (by have : 0 < τ.num := Rat.num_pos.mpr (by linarith); omega : 4 * τ.num.toNat ≠ 0)
      rw [← pow_mul, show d * (4 * τ.num.toNat) = 4 * τ.num.toNat * d by ring, mul_pow] at h4
      rw [show (Λ : ℚ) ^ τ.num.toNat = (y : ℚ) ^ (4 * τ.num.toNat) by
        dsimp [Λ]; push_cast; rw [← pow_mul, mul_comm 4 τ.num.toNat]]
      exact h4
    have hlt' : (64 : ℚ) ^ τ.den * rhoQ c ^ (6 * τ.den * d) *
          (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat) <
        (Λ : ℚ) ^ τ.num.toNat * (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat) := by
      rw [mul_comm ((Λ : ℚ) ^ τ.num.toNat)]; exact hDspec.2.2.trans hpow4
    have hmul := lt_of_mul_lt_mul_right hlt'
      (by positivity : (0 : ℚ) ≤ (2 * ((d : ℚ) + 1)) ^ (4 * τ.num.toNat))
    rw [show 6 * d * τ.den = 6 * τ.den * d by ring]; exact hmul
  have hΛ2 : 2 ≤ Λ := by
    by_contra hcon
    have h1 : (Λ : ℚ) ^ τ.num.toNat ≤ 1 :=
      pow_le_one₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : Λ ≤ 1))
    have h2 : (1 : ℚ) ≤ rhoQ c := by
      have : (2 : ℚ) ≤ c := Nat.cast_le.mpr hc2; dsimp [rhoQ]
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith [hΛτ, one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := τ.den) (by norm_num : (1 : ℚ) ≤ 64))
      (one_le_pow₀ (n := 6 * d * τ.den) h2)]
  let aK : ℚ := ((64 : ℚ) * rhoQ c ^ (6 * d)) ^ τ.den; let bK : ℚ := (Λ : ℚ) ^ τ.num.toNat
  have haK_lt_bK : aK < bK := by dsimp [aK, bK]; rw [mul_pow, ← pow_mul]; exact hΛτ
  have haK_pos : 0 < aK := by have := rhoQ_pos hc2; dsimp [aK]; positivity
  let CK : ℚ :=
    ((w : ℚ) ^ 9 * (2 * ((c : ℚ) + 2) / 3) ^ (6 * d)) ^ τ.den / (w : ℚ) ^ (2 * τ.num.toNat)
  let k := chooseExpAbovePoly (bK / aK - 1) CK 0
  have hk_spec : CK < (bK / aK) ^ k := by
    have := chooseExpAbovePoly_spec_ge (sub_pos.mpr ((one_lt_div haK_pos).mpr haK_lt_bK))
      (by positivity : 0 ≤ CK) 0 k le_rfl
    simpa [pow_zero, mul_one, show 1 + (bK / aK - 1) = bK / aK by ring] using this
  let V : ℕ := w ^ 2 * Λ ^ k; let r' : ℕ := 64 ^ k * w ^ 9 * (2 * roundLen c k - 1) ^ (6 * d)
  have hr'V_rat : (r' : ℚ) ^ τ.den < (V : ℚ) ^ τ.num.toNat :=
    rpow_bound_of_k hc2 haK_pos (by positivity) hk_spec
  let Ddeg := roundsDegenData hw1 (fun L hL ↦ roundPackPair c d h.val L hc2 hL) hΛ k
  let D := Ddeg.2.unitDegBound
  have hr'_pos : 0 < r' := Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity))
    (Nat.pow_pos (by have := one_le_roundLen c k; omega))
  have hr'q_pos : (0 : ℚ) < (r' : ℚ) ^ τ.den := by positivity
  let δm : ℚ := (V : ℚ) ^ τ.num.toNat / (r' : ℚ) ^ τ.den - 1
  let Cm : ℚ := ((D + 1 : ℕ) : ℚ) ^ τ.den; let m := chooseExpAbovePoly δm Cm τ.den
  have hm1 : 1 ≤ m := one_le_chooseExpAbovePoly δm Cm τ.den
  have hfinal_rat : ((D * m + 1) * r' ^ m) ^ τ.den < (V ^ m) ^ τ.num.toNat := by
    have hexp := chooseExpAbovePoly_spec_ge (sub_pos.mpr ((one_lt_div hr'q_pos).mpr hr'V_rat))
      (by positivity : 0 ≤ Cm) τ.den m le_rfl
    rw [show 1 + δm = (V : ℚ) ^ τ.num.toNat / (r' : ℚ) ^ τ.den by ring] at hexp
    exact final_bound_of_m hm1 hr'q_pos hexp
  have hV2 : 2 ≤ V :=
    (Nat.le_self_pow (by have := one_le_chooseExpAbovePoly (bK / aK - 1) CK 0; omega) 2).trans
      ((Nat.pow_le_pow_left hΛ2 k).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hw1)))
  have hv2 : 2 ≤ V ^ m := hV2.trans (Nat.le_self_pow (by omega) V)
  have hr1 : 1 ≤ (D * m + 1) * r' ^ m := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hr'_pos)
  have hrvR : (((D * m + 1) * r' ^ m : ℕ) : ℝ) < ((V ^ m : ℕ) : ℝ) ^ (τ : ℝ) := by
    have hτeq : (τ : ℝ) = (τ.num.toNat : ℝ) / (τ.den : ℝ) := by
      simpa [Rat.cast_div] using congrArg ((↑) : ℚ → ℝ) (rat_eq_toNat_div_den (by linarith))
    have hR : ((((D * m + 1) * r' ^ m : ℕ) : ℝ) ^ τ.den) < ((V ^ m : ℕ) : ℝ) ^ τ.num.toNat :=
      by exact_mod_cast hfinal_rat
    rw [hτeq, div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
      Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast τ.pos),
      Real.rpow_natCast]
    exact hR
  { v := V ^ m, r := (D * m + 1) * r' ^ m, hv := hv2, hr := hr1, hrv_rat := hfinal_rat,
    hrv := hrvR, scheme := MatMulBilinearScheme.ofRankData ((Ddeg.2.biniRank m).mmPowOfTpow) }

attribute [nolint defsWithUnderscore]
  FixedMatMulWitness.r FixedMatMulWitness.scheme FixedMatMulWitness.v
  MatMulBilinearScheme.ofRankData MatMulBilinearScheme.α MatMulBilinearScheme.β
  MatMulBilinearScheme.γ balWordCount chooseBalWordCount chooseC chooseD fixedMatMulIdentity
  roundLen roundNextLen

end Papers.arxiv_2610_28627
