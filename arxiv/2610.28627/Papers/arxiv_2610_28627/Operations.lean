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

public import Papers.arxiv_2610_28627.BasicOps
import Batteries.Tactic.Lint
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tensoring, Role Exchanges, Duality, and Isomorphisms of Polynomial Packings

Formalizes Lemma 2.7 (`lem:combine`), Lemma 2.8 (`lem:role-exchanges`), and Lemma 2.10
(`lem:isomorphism`), together with the Appendix A.2 proofs (`MM-rewritten-updated.tex:876–952` and
`1745–1889`), of Rafael Pass, *"Matrix Multiplication from Polynomial Packings: A Constructive and
Elementary Proof of $\omega \le 9/4$"* (`arXiv:2610.28627v2`), under standard Lean axioms.

## Main definitions & results

* `tprodFamily`, `SameLeftWitness.tprod`, `HasExactPP.tprod`, `HasModEpsPP.tprod`,
  `HasExactSLPP.tprod`, `HasModEpsSLPP.tprod`, `compressionRate_tprodFamily`: Lemma 2.7.
* `SameLeftWitness.dual`, `HasExactPP.roleExchange`, `HasModEpsPP.roleExchange`,
  `compressionRate_roleExchange`, `HasExactSLPP.dual`, `HasModEpsSLPP.dual`: Lemma 2.8.
* `SelectedProd.rename`, `SameLeftWitness.rename`, `HasExactPP.congr_iso`, `HasModEpsPP.congr_iso`,
  `compressionRate_congr_iso`, `HasExactSLPP.rename`, `HasModEpsSLPP.rename`: Lemma 2.10.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial
open scoped Kronecker

/-! ### Shared Reindexing Helpers -/

private theorem cast_finset_symm_val {α : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂) (x : S₂) :
    ((Equiv.cast (congrArg (fun S : Finset α ↦ (S : Type _)) h)).symm x).1 = x.1 := by
  subst h; rfl

private theorem ite_one_zero_congr {R : Type*} [Zero R] [One R] {P Q : Prop}
    [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : R) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem ite_one_zero_mul {R : Type*} [MulZeroOneClass R] {P₁ P₂ Q : Prop}
    [Decidable P₁] [Decidable P₂] [Decidable Q] (h : Q ↔ P₁ ∧ P₂) :
    (if P₁ then (1 : R) else 0) * (if P₂ then 1 else 0) = if Q then 1 else 0 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · simp [h1, h2, h.mpr ⟨h1, h2⟩]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).2) h2]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).1) h1]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).1) h1]

private theorem add_neg_eq_neg_iff {G : Type*} [AddCommGroup G] (a b c : G) :
    a + -b = -c ↔ a + c = b :=
  ⟨fun h ↦ by calc
    a + c = (a + -b) + b + c := by abel
    _ = -c + b + c := by rw [h]
    _ = b := by abel,
    fun h ↦ by rw [← h]; abel⟩

private theorem isSLDegen_id_reindex_all {K X X' Y Y' Z Z' Y₂ Y₂' Z₂ Z₂' : Type*} [CommRing K]
    [Fintype X] [Fintype X'] [Fintype Y₂] [Fintype Y₂'] [Fintype Z₂] [Fintype Z₂']
    [DecidableEq X] [DecidableEq X'] {h : ℕ}
    {T : Cslib.Tensor K X Y Z} {S : Cslib.Tensor K X Y₂ Z₂}
    (eL : X ≃ X') (eTR : Y ≃ Y') (eTO : Z ≃ Z') (eSR : Y₂ ≃ Y₂') (eSO : Z₂ ≃ Z₂')
    (hdeg : Cslib.Tensor.IsSLDegen id h T S) :
    Cslib.Tensor.IsSLDegen id h (Cslib.Tensor.reindex eL eTR eTO T)
      (Cslib.Tensor.reindex eL eSR eSO S) := by
  have h1 := (hdeg.reindex_target eL eTR eTO).reindex_source eL eSR eSO
  have hcomp : eL ∘ id ∘ eL.symm = (id : X' → X') := by funext x'; simp
  rwa [hcomp] at h1

private theorem tensor_tprod_map {R R' X Y Z X' Y' Z' : Type*} [Semiring R] [Semiring R']
    (f : R →+* R') (A : Cslib.Tensor R X Y Z) (B : Cslib.Tensor R X' Y' Z') :
    (A.tprod B).map f = (A.map f).tprod (B.map f) := by
  funext x y z
  simp [Cslib.Tensor.tprod_apply, Cslib.Tensor.map_apply]

private def sigmaProdFamilyEquiv {m₁ m₂ : ℕ} (F₁ : Fin m₁ → Type*) (F₂ : Fin m₂ → Type*)
    (G : Fin m₁ → Fin m₂ → Type*) (e : ∀ i₁ i₂, F₁ i₁ × F₂ i₂ ≃ G i₁ i₂) :
    ((Σ i₁, F₁ i₁) × (Σ i₂, F₂ i₂)) ≃
      (Σ p : Fin (m₁ * m₂), G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :=
  let step1 : ((Σ i₁, F₁ i₁) × (Σ i₂, F₂ i₂)) ≃ (Σ q : Fin m₁ × Fin m₂, F₁ q.1 × F₂ q.2) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
      invFun := fun s ↦ (⟨s.1.1, s.2.1⟩, ⟨s.1.2, s.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let step2 : (Σ q : Fin m₁ × Fin m₂, F₁ q.1 × F₂ q.2) ≃ (Σ q : Fin m₁ × Fin m₂, G q.1 q.2) :=
    Equiv.sigmaCongrRight fun q ↦ e q.1 q.2
  let step3 : (Σ q : Fin m₁ × Fin m₂, G q.1 q.2) ≃
      (Σ p : Fin (m₁ * m₂), G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :=
    (@Equiv.sigmaCongrLeft _ _ (fun q : Fin m₁ × Fin m₂ ↦ G q.1 q.2) finProdFinEquiv.symm).symm
  step1.trans (step2.trans step3)

private theorem sigmaProdFamilyEquiv_symm {m₁ m₂ : ℕ} (F₁ : Fin m₁ → Type*) (F₂ : Fin m₂ → Type*)
    (G : Fin m₁ → Fin m₂ → Type*) (e : ∀ i₁ i₂, F₁ i₁ × F₂ i₂ ≃ G i₁ i₂)
    (p : Fin (m₁ * m₂)) (g : G (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :
    (sigmaProdFamilyEquiv F₁ F₂ G e).symm ⟨p, g⟩ =
      let q := finProdFinEquiv.symm p
      let r := (e q.1 q.2).symm g
      (⟨q.1, r.1⟩, ⟨q.2, r.2⟩) := rfl

/-! ### Lemma 2.7: Tensoring Polynomial Packings (`lem:combine`) -/

/-- Pairwise tensor product family `(T₁ i₁ ⊗ T₂ i₂)` indexed by `Fin (m₁ * m₂)`
(`MM-rewritten-updated.tex:876`, Lemma 2.7). -/
@[expose]
def tprodFamily {m₁ m₂ : ℕ} (T₁ : Fin m₁ → SelectedProd) (T₂ : Fin m₂ → SelectedProd) :
    Fin (m₁ * m₂) → SelectedProd :=
  fun p ↦ (T₁ (finProdFinEquiv.symm p).1).tprod (T₂ (finProdFinEquiv.symm p).2)

/-- Combined tensor-leg equivalence for a tensored monomial support `S` equal to
`(S₁ ×ˢ S₂).map (concatMonomialEmb v₁ v₂)`. -/
def tprodLegEquiv {v₁ v₂ a₁ b₁ a₂ b₂ : ℕ} {S₁ : Finset (Fin v₁ → ℤ)} {S₂ : Finset (Fin v₂ → ℤ)}
    {S : Finset (Fin (v₁ + v₂) → ℤ)} (hS : S = (S₁ ×ˢ S₂).map (concatMonomialEmb v₁ v₂)) :
    ((S₁ × (Fin a₁ × Fin b₁)) × (S₂ × (Fin a₂ × Fin b₂))) ≃
      (S × (Fin (a₁ * a₂) × Fin (b₁ * b₂))) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr
      ((tprodSuppEquiv S₁ S₂).trans
        (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) hS.symm)))
      ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)))

private theorem tprodLegEquiv_symm_spec {v₁ v₂ a₁ b₁ a₂ b₂ : ℕ} {S₁ : Finset (Fin v₁ → ℤ)}
    {S₂ : Finset (Fin v₂ → ℤ)} {S : Finset (Fin (v₁ + v₂) → ℤ)}
    (hS : S = (S₁ ×ˢ S₂).map (concatMonomialEmb v₁ v₂))
    (x : S × (Fin (a₁ * a₂) × Fin (b₁ * b₂))) :
    let q := (tprodLegEquiv hS).symm x
    concatMonomialEmb v₁ v₂ (q.1.1.1, q.2.1.1) = x.1.1 ∧
      finProdFinEquiv (q.1.2.1, q.2.2.1) = x.2.1 ∧
      finProdFinEquiv (q.1.2.2, q.2.2.2) = x.2.2 := by
  subst hS
  have h1 := congrArg Subtype.val ((tprodSuppEquiv S₁ S₂).apply_symm_apply x.1)
  rw [tprodSuppEquiv_apply_val] at h1
  exact ⟨h1, finProdFinEquiv.apply_symm_apply x.2.1, finProdFinEquiv.apply_symm_apply x.2.2⟩

/-- Reindexing `(P.toTensor R).tprod (Q.toTensor R)` produces `(P.tprod Q).toTensor R`. -/
theorem reindex_tprod_toTensor (R : Type*) [CommSemiring R] (P Q : SelectedProd) :
    Cslib.Tensor.reindex
      (tprodLegEquiv (Shape.tprod_leftSupp P.shape Q.shape))
      (tprodLegEquiv (Shape.tprod_rightSupp P.shape Q.shape))
      (tprodLegEquiv (Shape.tprod_outSupp P.shape Q.shape))
      ((P.toTensor R).tprod (Q.toTensor R)) = (P.tprod Q).toTensor R := by
  funext x y z
  rw [Cslib.Tensor.reindex_apply]
  rcases tprodLegEquiv_symm_spec (Shape.tprod_leftSupp P.shape Q.shape) x with ⟨hx1, hx2, hx3⟩
  rcases tprodLegEquiv_symm_spec (Shape.tprod_rightSupp P.shape Q.shape) y with ⟨hy1, hy2, hy3⟩
  rcases tprodLegEquiv_symm_spec (Shape.tprod_outSupp P.shape Q.shape) z with ⟨hz1, hz2, hz3⟩
  set x' := (tprodLegEquiv (Shape.tprod_leftSupp P.shape Q.shape)).symm x
  set y' := (tprodLegEquiv (Shape.tprod_rightSupp P.shape Q.shape)).symm y
  set z' := (tprodLegEquiv (Shape.tprod_outSupp P.shape Q.shape)).symm z
  rw [Cslib.Tensor.tprod_apply, SelectedProd.toTensor_eq, SelectedProd.toTensor_eq,
    SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply, Cslib.Tensor.tprod_apply]
  refine (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (P.shape.toTensor_apply R x'.1.1 y'.1.1 z'.1.1)
        (Cslib.Tensor.mm_apply P.p P.q P.r x'.1.2 y'.1.2 z'.1.2))
      (congrArg₂ (· * ·) (Q.shape.toTensor_apply R x'.2.1 y'.2.1 z'.2.1)
        (Cslib.Tensor.mm_apply Q.p Q.q Q.r x'.2.2 y'.2.2 z'.2.2))).trans
    (Eq.trans ?_ (Cslib.Tensor.tprod_apply ((P.tprod Q).shape.toTensor R)
      (Cslib.Tensor.mm (P.tprod Q).p (P.tprod Q).q (P.tprod Q).r) x y z).symm)
  refine Eq.trans ?_ (congrArg₂ (· * ·) ((P.shape.tprod Q.shape).toTensor_apply R x.1 y.1 z.1)
    (Cslib.Tensor.mm_apply (P.p * Q.p) (P.q * Q.q) (P.r * Q.r) x.2 y.2 z.2)).symm
  have hm' : (x.1.1 + y.1.1 = z.1.1) ↔
      (x'.1.1.1 + y'.1.1.1 = z'.1.1.1 ∧ x'.2.1.1 + y'.2.1.1 = z'.2.1.1) := by
    rw [← hx1, ← hy1, ← hz1, ← concatMonomialEmb_add, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have ha' : (x.2.1 = z.2.1 ∧ x.2.2 = y.2.1 ∧ y.2.2 = z.2.2) ↔
      ((x'.1.2.1 = z'.1.2.1 ∧ x'.1.2.2 = y'.1.2.1 ∧ y'.1.2.2 = z'.1.2.2) ∧
        (x'.2.2.1 = z'.2.2.1 ∧ x'.2.2.2 = y'.2.2.1 ∧ y'.2.2.2 = z'.2.2.2)) := by
    rw [← hx2, ← hx3, ← hy2, ← hy3, ← hz2, ← hz3]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    tauto
  exact (mul_mul_mul_comm _ _ _ _).trans
    (congrArg₂ (· * ·) (ite_one_zero_mul hm') (ite_one_zero_mul ha'))

private def tprodFamLeftEquiv {m₁ m₂ : ℕ} (T₁ : Fin m₁ → SelectedProd)
    (T₂ : Fin m₂ → SelectedProd) :
    (FamilyLeftIdx T₁ × FamilyLeftIdx T₂) ≃ FamilyLeftIdx (tprodFamily T₁ T₂) :=
  sigmaProdFamilyEquiv (fun i ↦ (T₁ i).LeftIdx) (fun j ↦ (T₂ j).LeftIdx)
    (fun i j ↦ ((T₁ i).tprod (T₂ j)).LeftIdx)
    (fun i j ↦ tprodLegEquiv (Shape.tprod_leftSupp (T₁ i).shape (T₂ j).shape))

private def tprodFamRightEquiv {m₁ m₂ : ℕ} (T₁ : Fin m₁ → SelectedProd)
    (T₂ : Fin m₂ → SelectedProd) :
    (FamilyRightIdx T₁ × FamilyRightIdx T₂) ≃ FamilyRightIdx (tprodFamily T₁ T₂) :=
  sigmaProdFamilyEquiv (fun i ↦ (T₁ i).RightIdx) (fun j ↦ (T₂ j).RightIdx)
    (fun i j ↦ ((T₁ i).tprod (T₂ j)).RightIdx)
    (fun i j ↦ tprodLegEquiv (Shape.tprod_rightSupp (T₁ i).shape (T₂ j).shape))

private def tprodFamOutEquiv {m₁ m₂ : ℕ} (T₁ : Fin m₁ → SelectedProd)
    (T₂ : Fin m₂ → SelectedProd) :
    (FamilyOutIdx T₁ × FamilyOutIdx T₂) ≃ FamilyOutIdx (tprodFamily T₁ T₂) :=
  sigmaProdFamilyEquiv (fun i ↦ (T₁ i).OutIdx) (fun j ↦ (T₂ j).OutIdx)
    (fun i j ↦ ((T₁ i).tprod (T₂ j)).OutIdx)
    (fun i j ↦ tprodLegEquiv (Shape.tprod_outSupp (T₁ i).shape (T₂ j).shape))

private theorem reindex_tprod_familyTensor (R : Type*) [CommSemiring R] {m₁ m₂ : ℕ}
    (T₁ : Fin m₁ → SelectedProd) (T₂ : Fin m₂ → SelectedProd) :
    Cslib.Tensor.reindex (tprodFamLeftEquiv T₁ T₂) (tprodFamRightEquiv T₁ T₂)
      (tprodFamOutEquiv T₁ T₂) ((familyTensor R T₁).tprod (familyTensor R T₂)) =
      familyTensor R (tprodFamily T₁ T₂) := by
  funext ⟨p₁, x⟩ ⟨p₂, y⟩ ⟨p₃, z⟩
  let q₁ := finProdFinEquiv.symm p₁
  let q₂ := finProdFinEquiv.symm p₂
  let q₃ := finProdFinEquiv.symm p₃
  let rx := (tprodLegEquiv (Shape.tprod_leftSupp (T₁ q₁.1).shape (T₂ q₁.2).shape)).symm x
  let ry := (tprodLegEquiv (Shape.tprod_rightSupp (T₁ q₂.1).shape (T₂ q₂.2).shape)).symm y
  let rz := (tprodLegEquiv (Shape.tprod_outSupp (T₁ q₃.1).shape (T₂ q₃.2).shape)).symm z
  change familyTensor R T₁ ⟨q₁.1, rx.1⟩ ⟨q₂.1, ry.1⟩ ⟨q₃.1, rz.1⟩ *
      familyTensor R T₂ ⟨q₁.2, rx.2⟩ ⟨q₂.2, ry.2⟩ ⟨q₃.2, rz.2⟩ =
    familyTensor R (tprodFamily T₁ T₂) ⟨p₁, x⟩ ⟨p₂, y⟩ ⟨p₃, z⟩
  by_cases hp : p₁ = p₂ ∧ p₂ = p₃
  · rcases hp with ⟨rfl, rfl⟩
    rw [familyTensor_apply_same R T₁, familyTensor_apply_same R T₂,
      familyTensor_apply_same R (tprodFamily T₁ T₂) p₁ x y z]
    exact congrFun (congrFun (congrFun (reindex_tprod_toTensor R (T₁ q₁.1) (T₂ q₁.2)) x) y) z
  · rw [familyTensor_apply_of_ne R (tprodFamily T₁ T₂) hp x y z]
    by_cases h1 : q₁.1 = q₂.1 ∧ q₂.1 = q₃.1
    · have h2 : ¬(q₁.2 = q₂.2 ∧ q₂.2 = q₃.2) := fun ⟨hb1, hb2⟩ ↦
        hp ⟨finProdFinEquiv.symm.injective (Prod.ext h1.1 hb1),
          finProdFinEquiv.symm.injective (Prod.ext h1.2 hb2)⟩
      rw [familyTensor_apply_of_ne R T₂ h2, mul_zero]
    · rw [familyTensor_apply_of_ne R T₁ h1, zero_mul]

/-- **Lemma 2.7: Tensoring exact PPs** (`MM-rewritten-updated.tex:876`, `lem:combine`). -/
theorem HasExactPP.tprod {K : Type*} [CommRing K] {m₁ n₁ m₂ n₂ : ℕ}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    (h₁ : HasExactPP K T₁ S₁) (h₂ : HasExactPP K T₂ S₂) :
    HasExactPP K (tprodFamily T₁ T₂) (tprodFamily S₁ S₂) := by
  rw [hasExactPP_iff_isRestriction] at h₁ h₂ ⊢
  rw [← reindex_tprod_familyTensor K T₁ T₂, ← reindex_tprod_familyTensor K S₁ S₂]
  exact ((h₁.tprod h₂).reindex_target _ _ _).reindex_source _ _ _

/-- **Lemma 2.7: Tensoring modulo-`ε` PPs** (`MM-rewritten-updated.tex:876`, `lem:combine`). -/
theorem HasModEpsPP.tprod {K : Type*} [CommRing K] {m₁ n₁ m₂ n₂ : ℕ}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    (h₁ : HasModEpsPP K T₁ S₁) (h₂ : HasModEpsPP K T₂ S₂) :
    HasModEpsPP K (tprodFamily T₁ T₂) (tprodFamily S₁ S₂) := by
  rw [hasModEpsPP_iff_exists_isDegen] at h₁ h₂ ⊢
  rcases h₁ with ⟨k₁, d₁⟩
  rcases h₂ with ⟨k₂, d₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [← reindex_tprod_familyTensor K T₁ T₂, ← reindex_tprod_familyTensor K S₁ S₂]
  exact ((d₁.tprod d₂).reindex_target _ _ _).reindex_source _ _ _

/-- **Lemma 2.7 (with output `ε`-degree additivity)**: tensoring modulo-`ε` PPs with output
`ε`-degrees at most `d₁` and `d₂` yields a modulo-`ε` PP with output `ε`-degree at most `d₁ + d₂`
(`MM-rewritten-updated.tex:884,1820`, `lem:combine`). -/
theorem PolyPackingModEps.tprod_with_deg {K : Type*} [CommRing K] {m₁ n₁ m₂ n₂ d₁ d₂ : ℕ}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    (P₁ : PolyPackingModEps K T₁ S₁) (hd₁ : P₁.HasOutputDegLe d₁)
    (P₂ : PolyPackingModEps K T₂ S₂) (hd₂ : P₂.HasOutputDegLe d₂) :
    ∃ P : PolyPackingModEps K (tprodFamily T₁ T₂) (tprodFamily S₁ S₂),
      P.HasOutputDegLe (d₁ + d₂) := by
  classical
  obtain ⟨h₁, α₁, β₁, γ₁, hdeg₁⟩ := P₁.exists_restrict_eq
  obtain ⟨h₂, α₂, β₂, γ₂, hdeg₂⟩ := P₂.exists_restrict_eq
  let eTL := tprodFamLeftEquiv T₁ T₂
  let eTR := tprodFamRightEquiv T₁ T₂
  let eTO := tprodFamOutEquiv T₁ T₂
  let eSL := tprodFamLeftEquiv S₁ S₂
  let eSR := tprodFamRightEquiv S₁ S₂
  let eSO := tprodFamOutEquiv S₁ S₂
  let Eprod := Cslib.Tensor.tprod ((familyTensor K T₁).map Polynomial.C) P₂.err +
    Cslib.Tensor.tprod P₁.err ((familyTensor K T₂).map Polynomial.C) +
    (Polynomial.X : K[X]) • Cslib.Tensor.tprod P₁.err P₂.err
  let E := Cslib.Tensor.reindex eTL eTR eTO Eprod
  have hprod : Cslib.Tensor.restrict (α₁ ⊗ₖ α₂) (β₁ ⊗ₖ β₂) (γ₁ ⊗ₖ γ₂)
      (((familyTensor K S₁).tprod (familyTensor K S₂)).map Polynomial.C) =
      (Polynomial.X ^ (h₁ + h₂) : K[X]) •
        ((familyTensor K T₁).tprod (familyTensor K T₂)).map Polynomial.C +
      (Polynomial.X ^ (h₁ + h₂ + 1) : K[X]) • Eprod := by
    rw [tensor_tprod_map, ← Cslib.Tensor.restrict_tprod, hdeg₁, hdeg₂]
    funext x y z
    simp only [Eprod, Cslib.Tensor.tprod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply, map_mul, pow_add, pow_one]
    ring
  have hSincl : Cslib.Tensor.restrict (Cslib.Tensor.incl eSL) (Cslib.Tensor.incl eSR)
      (Cslib.Tensor.incl eSO)ᵀ ((familyTensor K (tprodFamily S₁ S₂)).map Polynomial.C) =
      ((familyTensor K S₁).tprod (familyTensor K S₂)).map Polynomial.C := by
    rw [Cslib.Tensor.restrict_incl]
    funext x y z
    have hS := congrArg Polynomial.C
      (congrFun (congrFun (congrFun (reindex_tprod_familyTensor K S₁ S₂) (eSL x)) (eSR y)) (eSO z))
    rw [Cslib.Tensor.reindex_apply, eSL.symm_apply_apply, eSR.symm_apply_apply,
      eSO.symm_apply_apply] at hS
    exact hS.symm
  have hfinal : Cslib.Tensor.restrict
      ((Cslib.Tensor.incl eSL * (α₁ ⊗ₖ α₂)).submatrix id eTL.symm)
      ((Cslib.Tensor.incl eSR * (β₁ ⊗ₖ β₂)).submatrix id eTR.symm)
      (((γ₁ ⊗ₖ γ₂) * (Cslib.Tensor.incl eSO)ᵀ).submatrix eTO.symm id)
      ((familyTensor K (tprodFamily S₁ S₂)).map Polynomial.C) =
      (Polynomial.X ^ (h₁ + h₂) : K[X]) •
        (familyTensor K (tprodFamily T₁ T₂)).map Polynomial.C +
      (Polynomial.X ^ (h₁ + h₂ + 1) : K[X]) • E := by
    rw [← Cslib.Tensor.reindex_restrict, ← Cslib.Tensor.restrict_restrict, hSincl, hprod]
    funext x y z
    have hT := congrArg Polynomial.C
      (congrFun (congrFun (congrFun (reindex_tprod_familyTensor K T₁ T₂) x) y) z)
    simp only [Cslib.Tensor.reindex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply, E] at hT ⊢
    rw [hT]
  refine ⟨PolyPackingModEps.ofRestrictEq _ _ _ E hfinal, ?_⟩
  rw [PolyPackingModEps.hasOutputDegLe_iff, PolyPackingModEps.ofRestrictEq_err]
  rw [PolyPackingModEps.hasOutputDegLe_iff] at hd₁ hd₂
  intro x y z
  have hT := congrFun (congrFun (congrFun (reindex_tprod_familyTensor K T₁ T₂) x) y) z
  have hfac : Polynomial.C (familyTensor K (tprodFamily T₁ T₂) x y z) + Polynomial.X * E x y z =
      (Polynomial.C (familyTensor K T₁ (eTL.symm x).1 (eTR.symm y).1 (eTO.symm z).1) +
        Polynomial.X * P₁.err (eTL.symm x).1 (eTR.symm y).1 (eTO.symm z).1) *
      (Polynomial.C (familyTensor K T₂ (eTL.symm x).2 (eTR.symm y).2 (eTO.symm z).2) +
        Polynomial.X * P₂.err (eTL.symm x).2 (eTR.symm y).2 (eTO.symm z).2) := by
    rw [← hT]
    simp only [Cslib.Tensor.reindex_apply, Cslib.Tensor.tprod_apply, E, Eprod, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, map_mul]
    ring
  rw [hfac]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd₁ _ _ _) (hd₂ _ _ _))

/-- Same-left witness for the pairwise tensor product `tprodFamily T₁ T₂`. -/
theorem SameLeftWitness.tprod {v₁ v₂ p₁ q₁ p₂ q₂ m₁ m₂ : ℕ}
    {I₁ : Finset (Fin v₁ → ℤ)} {I₂ : Finset (Fin v₂ → ℤ)}
    {T₁ : Fin m₁ → SelectedProd} {T₂ : Fin m₂ → SelectedProd}
    (h₁ : SameLeftWitness v₁ I₁ p₁ q₁ T₁) (h₂ : SameLeftWitness v₂ I₂ p₂ q₂ T₂) :
    SameLeftWitness (v₁ + v₂) ((I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂))
      (p₁ * p₂) (q₁ * q₂) (tprodFamily T₁ T₂) where
  numVars_eq idx := by
    rw [tprodFamily, SelectedProd.tprod_numVars, h₁.numVars_eq, h₂.numVars_eq]
  leftSupp_eq idx := by
    suffices ∀ (A B : SelectedProd) (hv1 : A.numVars = v₁) (hI1 : A.shape.leftSupp = hv1.symm ▸ I₁)
        (hv2 : B.numVars = v₂) (hI2 : B.shape.leftSupp = hv2.symm ▸ I₂),
        (A.tprod B).shape.leftSupp =
          (by rw [SelectedProd.tprod_numVars, hv1, hv2] : (A.tprod B).numVars = v₁ + v₂).symm ▸
            ((I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂)) from
      this _ _ (h₁.numVars_eq _) (h₁.leftSupp_eq _) (h₂.numVars_eq _) (h₂.leftSupp_eq _)
    rintro ⟨vA, ⟨IA, JA, KA⟩, pA, qA, rA⟩ ⟨vB, ⟨IB, JB, KB⟩, pB, qB, rB⟩ hv1 hI1 hv2 hI2
    dsimp only at hv1 hv2 ⊢
    subst hv1 hv2
    dsimp only at hI1 hI2
    subst hI1 hI2
    exact Shape.tprod_leftSupp _ _
  p_eq idx := by rw [tprodFamily, SelectedProd.tprod_p, h₁.p_eq, h₂.p_eq]
  q_eq idx := by rw [tprodFamily, SelectedProd.tprod_q, h₁.q_eq, h₂.q_eq]

private theorem reindex_tprod_slTensor (R : Type*) [CommSemiring R]
    {v₁ v₂ p₁ q₁ p₂ q₂ m₁ m₂ : ℕ}
    {I₁ : Finset (Fin v₁ → ℤ)} {I₂ : Finset (Fin v₂ → ℤ)}
    {T₁ : Fin m₁ → SelectedProd} {T₂ : Fin m₂ → SelectedProd}
    (h₁ : SameLeftWitness v₁ I₁ p₁ q₁ T₁) (h₂ : SameLeftWitness v₂ I₂ p₂ q₂ T₂) :
    Cslib.Tensor.reindex
      (tprodLegEquiv (rfl : (I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂) = _))
      (tprodFamRightEquiv T₁ T₂) (tprodFamOutEquiv T₁ T₂)
      ((h₁.slTensor R).tprod (h₂.slTensor R)) = (h₁.tprod h₂).slTensor R := by
  funext x ⟨idx₂, y⟩ ⟨idx₃, z⟩
  let q₂ := finProdFinEquiv.symm idx₂
  let q₃ := finProdFinEquiv.symm idx₃
  let x' := (tprodLegEquiv (rfl : (I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂) = _)).symm x
  let y' := (tprodLegEquiv (Shape.tprod_rightSupp (T₁ q₂.1).shape (T₂ q₂.2).shape)).symm y
  let z' := (tprodLegEquiv (Shape.tprod_outSupp (T₁ q₃.1).shape (T₂ q₃.2).shape)).symm z
  change h₁.slTensor R x'.1 ⟨q₂.1, y'.1⟩ ⟨q₃.1, z'.1⟩ *
      h₂.slTensor R x'.2 ⟨q₂.2, y'.2⟩ ⟨q₃.2, z'.2⟩ =
    (h₁.tprod h₂).slTensor R x ⟨idx₂, y⟩ ⟨idx₃, z⟩
  by_cases hidx : idx₂ = idx₃
  · subst hidx
    rw [(h₁.tprod h₂).slTensor_apply_same R x idx₂ y z, h₁.slTensor_apply_same R,
      h₂.slTensor_apply_same R, h₁.toTensor_leftIdxEquiv_symm R, h₂.toTensor_leftIdxEquiv_symm R,
      (h₁.tprod h₂).toTensor_leftIdxEquiv_symm R idx₂ x y z]
    rcases tprodLegEquiv_symm_spec (rfl : (I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂) = _) x with
      ⟨hx1, hx2, hx3⟩
    rcases tprodLegEquiv_symm_spec (Shape.tprod_rightSupp (T₁ q₂.1).shape (T₂ q₂.2).shape) y with
      ⟨hy1, hy2, hy3⟩
    rcases tprodLegEquiv_symm_spec (Shape.tprod_outSupp (T₁ q₂.1).shape (T₂ q₂.2).shape) z with
      ⟨hz1, hz2, hz3⟩
    have hc : (fun k ↦ x.1.1 (Fin.cast ((h₁.tprod h₂).numVars_eq idx₂) k)) =
        concatMonomialEmb (T₁ q₂.1).numVars (T₂ q₂.2).numVars
          ((fun k ↦ x'.1.1.1 (Fin.cast (h₁.numVars_eq q₂.1) k)),
            (fun k ↦ x'.2.1.1 (Fin.cast (h₂.numVars_eq q₂.2) k))) := by
      funext k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · have hcast : (Fin.cast ((h₁.tprod h₂).numVars_eq idx₂)
            (Fin.castAdd (T₂ q₂.2).numVars a)).val =
            (Fin.castAdd v₂ (Fin.cast (h₁.numVars_eq q₂.1) a)).val := rfl
        rw [concatMonomialEmb_castAdd, Fin.ext hcast, ← hx1, concatMonomialEmb_castAdd]
      · have hcast : (Fin.cast ((h₁.tprod h₂).numVars_eq idx₂)
            (Fin.natAdd (T₁ q₂.1).numVars b)).val =
            (Fin.natAdd v₁ (Fin.cast (h₂.numVars_eq q₂.2) b)).val := by
          change (T₁ q₂.1).numVars + b.val = v₁ + b.val
          rw [h₁.numVars_eq q₂.1]
        rw [concatMonomialEmb_natAdd, Fin.ext hcast, ← hx1, concatMonomialEmb_natAdd]
    have hm' : ((fun k ↦ x.1.1 (Fin.cast ((h₁.tprod h₂).numVars_eq idx₂) k)) + y.1.1 = z.1.1) ↔
        (((fun k ↦ x'.1.1.1 (Fin.cast (h₁.numVars_eq q₂.1) k)) + y'.1.1.1 = z'.1.1.1) ∧
          ((fun k ↦ x'.2.1.1 (Fin.cast (h₂.numVars_eq q₂.2) k)) + y'.2.1.1 = z'.2.1.1)) := by
      have hadd := concatMonomialEmb_add (m := (T₁ q₂.1).numVars) (m' := (T₂ q₂.2).numVars)
        ((fun k ↦ x'.1.1.1 (Fin.cast (h₁.numVars_eq q₂.1) k)),
          (fun k ↦ x'.2.1.1 (Fin.cast (h₂.numVars_eq q₂.2) k)))
        (y'.1.1.1, y'.2.1.1)
      have hgoal : concatMonomialEmb (T₁ q₂.1).numVars (T₂ q₂.2).numVars
            ((fun k ↦ x'.1.1.1 (Fin.cast (h₁.numVars_eq q₂.1) k)),
              (fun k ↦ x'.2.1.1 (Fin.cast (h₂.numVars_eq q₂.2) k))) +
          concatMonomialEmb (T₁ q₂.1).numVars (T₂ q₂.2).numVars (y'.1.1.1, y'.2.1.1) =
          concatMonomialEmb (T₁ q₂.1).numVars (T₂ q₂.2).numVars (z'.1.1.1, z'.2.1.1) ↔
          (((fun k ↦ x'.1.1.1 (Fin.cast (h₁.numVars_eq q₂.1) k)) + y'.1.1.1 = z'.1.1.1) ∧
            ((fun k ↦ x'.2.1.1 (Fin.cast (h₂.numVars_eq q₂.2) k)) + y'.2.1.1 = z'.2.1.1)) := by
        rw [← hadd, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      exact (iff_of_eq (congrArg₂ (· = ·)
        (congrArg₂ (fun a b : Fin ((T₁ q₂.1).numVars + (T₂ q₂.2).numVars) → ℤ ↦ a + b) hc hy1.symm)
        hz1.symm)).trans hgoal
    have hfinVal : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = b₁) (hb : a₂ = b₂)
        (u₁ : Fin a₁) (u₂ : Fin a₂) (w₁ : Fin b₁) (w₂ : Fin b₂),
        (finProdFinEquiv (u₁, u₂)).val = (finProdFinEquiv (w₁, w₂)).val ↔
          u₁.val = w₁.val ∧ u₂.val = w₂.val := by
      intro a₁ a₂ b₁ b₂ ha hb u₁ u₂ w₁ w₂
      subst ha hb
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    have ha' : (x.2.1.val = z.2.1.val ∧ x.2.2.val = y.2.1.val ∧ y.2.2.val = z.2.2.val) ↔
        ((x'.1.2.1.val = z'.1.2.1.val ∧ x'.1.2.2.val = y'.1.2.1.val ∧
            y'.1.2.2.val = z'.1.2.2.val) ∧
          (x'.2.2.1.val = z'.2.2.1.val ∧ x'.2.2.2.val = y'.2.2.1.val ∧
            y'.2.2.2.val = z'.2.2.2.val)) := by
      rw [← hx2, ← hx3, ← hy2, ← hy3, ← hz2, ← hz3,
        hfinVal (h₁.p_eq q₂.1).symm (h₂.p_eq q₂.2).symm,
        hfinVal (h₁.q_eq q₂.1).symm (h₂.q_eq q₂.2).symm,
        hfinVal rfl rfl]
      tauto
    rw [mul_mul_mul_comm]
    exact congrArg₂ (· * ·) (ite_one_zero_mul hm') (ite_one_zero_mul ha')
  · rw [(h₁.tprod h₂).slTensor_apply_of_ne R x hidx y z]
    by_cases h1eq : q₂.1 = q₃.1
    · have h2ne : q₂.2 ≠ q₃.2 := fun h2eq ↦
        hidx (finProdFinEquiv.symm.injective (Prod.ext h1eq h2eq))
      rw [h₂.slTensor_apply_of_ne R _ h2ne, mul_zero]
    · rw [h₁.slTensor_apply_of_ne R _ h1eq, zero_mul]

/-- **Lemma 2.7: Tensoring exact SL-PPs** (`MM-rewritten-updated.tex:881`, `lem:combine`). -/
theorem HasExactSLPP.tprod {K : Type*} [CommRing K]
    {v₁ v₂ p₁ q₁ p₂ q₂ m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {I₁ : Finset (Fin v₁ → ℤ)} {I₂ : Finset (Fin v₂ → ℤ)}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    {hT₁ : SameLeftWitness v₁ I₁ p₁ q₁ T₁} {hS₁ : SameLeftWitness v₁ I₁ p₁ q₁ S₁}
    {hT₂ : SameLeftWitness v₂ I₂ p₂ q₂ T₂} {hS₂ : SameLeftWitness v₂ I₂ p₂ q₂ S₂}
    (h₁ : HasExactSLPP K hT₁ hS₁) (h₂ : HasExactSLPP K hT₂ hS₂) :
    HasExactSLPP K (hT₁.tprod hT₂) (hS₁.tprod hS₂) := by
  classical
  have hm : 1 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂
  rw [hasExactSLPP_iff_isSLDegen_zero hm₁] at h₁
  rw [hasExactSLPP_iff_isSLDegen_zero hm₂] at h₂
  rw [hasExactSLPP_iff_isSLDegen_zero hm, ← reindex_tprod_slTensor K hT₁ hT₂,
    ← reindex_tprod_slTensor K hS₁ hS₂]
  have hp := h₁.tprod h₂
  have hid : Prod.map (id : I₁ × (Fin p₁ × Fin q₁) → _) (id : I₂ × (Fin p₂ × Fin q₂) → _) = id :=
    by funext ⟨_, _⟩; rfl
  rw [hid, zero_add] at hp
  exact isSLDegen_id_reindex_all _ _ _ _ _ hp

/-- **Lemma 2.7: Tensoring modulo-`ε` SL-PPs** (`MM-rewritten-updated.tex:881`, `lem:combine`). -/
theorem HasModEpsSLPP.tprod {K : Type*} [CommRing K]
    {v₁ v₂ p₁ q₁ p₂ q₂ m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {I₁ : Finset (Fin v₁ → ℤ)} {I₂ : Finset (Fin v₂ → ℤ)}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    {hT₁ : SameLeftWitness v₁ I₁ p₁ q₁ T₁} {hS₁ : SameLeftWitness v₁ I₁ p₁ q₁ S₁}
    {hT₂ : SameLeftWitness v₂ I₂ p₂ q₂ T₂} {hS₂ : SameLeftWitness v₂ I₂ p₂ q₂ S₂}
    (h₁ : HasModEpsSLPP K hT₁ hS₁) (h₂ : HasModEpsSLPP K hT₂ hS₂) :
    HasModEpsSLPP K (hT₁.tprod hT₂) (hS₁.tprod hS₂) := by
  classical
  have hm : 1 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm₁] at h₁
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm₂] at h₂
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm]
  rcases h₁ with ⟨k₁, d₁⟩
  rcases h₂ with ⟨k₂, d₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [← reindex_tprod_slTensor K hT₁ hT₂, ← reindex_tprod_slTensor K hS₁ hS₂]
  have hp := d₁.tprod d₂
  have hid : Prod.map (id : I₁ × (Fin p₁ × Fin q₁) → _) (id : I₂ × (Fin p₂ × Fin q₂) → _) = id :=
    by funext ⟨_, _⟩; rfl
  rw [hid] at hp
  exact isSLDegen_id_reindex_all _ _ _ _ _ hp

/-- **Lemma 2.7 (SL-PP with output `ε`-degree additivity)**: tensoring modulo-`ε` SL-PPs with
output `ε`-degrees at most `d₁` and `d₂` yields a modulo-`ε` SL-PP with output `ε`-degree at most
`d₁ + d₂` (`MM-rewritten-updated.tex:884,1820,1838`, `lem:combine`). -/
theorem SameLeftPolyPackingModEps.tprod_with_deg {K : Type*} [CommRing K]
    {v₁ v₂ p₁ q₁ p₂ q₂ m₁ n₁ m₂ n₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {I₁ : Finset (Fin v₁ → ℤ)} {I₂ : Finset (Fin v₂ → ℤ)}
    {T₁ : Fin m₁ → SelectedProd} {S₁ : Fin n₁ → SelectedProd}
    {T₂ : Fin m₂ → SelectedProd} {S₂ : Fin n₂ → SelectedProd}
    {hT₁ : SameLeftWitness v₁ I₁ p₁ q₁ T₁} {hS₁ : SameLeftWitness v₁ I₁ p₁ q₁ S₁}
    {hT₂ : SameLeftWitness v₂ I₂ p₂ q₂ T₂} {hS₂ : SameLeftWitness v₂ I₂ p₂ q₂ S₂}
    (P₁ : SameLeftPolyPackingModEps K hT₁ hS₁) (hd₁ : P₁.HasOutputDegLe d₁)
    (P₂ : SameLeftPolyPackingModEps K hT₂ hS₂) (hd₂ : P₂.HasOutputDegLe d₂) :
    ∃ P : SameLeftPolyPackingModEps K (hT₁.tprod hT₂) (hS₁.tprod hS₂),
      P.HasOutputDegLe (d₁ + d₂) := by
  classical
  have hm : 1 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂
  obtain ⟨h₁, β₁, γ₁, hdeg₁⟩ := P₁.exists_restrict_eq
  obtain ⟨h₂, β₂, γ₂, hdeg₂⟩ := P₂.exists_restrict_eq
  let eL : ((I₁ × (Fin p₁ × Fin q₁)) × (I₂ × (Fin p₂ × Fin q₂))) ≃ _ :=
    tprodLegEquiv (rfl : (I₁ ×ˢ I₂).map (concatMonomialEmb v₁ v₂) = _)
  let eTR := tprodFamRightEquiv T₁ T₂
  let eTO := tprodFamOutEquiv T₁ T₂
  let eSR := tprodFamRightEquiv S₁ S₂
  let eSO := tprodFamOutEquiv S₁ S₂
  let Eprod := Cslib.Tensor.tprod ((hT₁.slTensor K).map Polynomial.C) P₂.err +
    Cslib.Tensor.tprod P₁.err ((hT₂.slTensor K).map Polynomial.C) +
    (Polynomial.X : K[X]) • Cslib.Tensor.tprod P₁.err P₂.err
  let E := Cslib.Tensor.reindex eL eTR eTO Eprod
  have hkron_id : (Cslib.Tensor.incl (id : I₁ × (Fin p₁ × Fin q₁) → _) : Matrix _ _ K[X]) ⊗ₖ
      (Cslib.Tensor.incl (id : I₂ × (Fin p₂ × Fin q₂) → _) : Matrix _ _ K[X]) =
      Cslib.Tensor.incl id := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kroneckerMap_apply, Cslib.Tensor.incl_apply, id_eq, Prod.mk.injEq, ite_and,
      ite_mul, one_mul, zero_mul]
  have hprod : Cslib.Tensor.restrict (Cslib.Tensor.incl id) (β₁ ⊗ₖ β₂) (γ₁ ⊗ₖ γ₂)
      (((hS₁.slTensor K).tprod (hS₂.slTensor K)).map Polynomial.C) =
      (Polynomial.X ^ (h₁ + h₂) : K[X]) •
        ((hT₁.slTensor K).tprod (hT₂.slTensor K)).map Polynomial.C +
      (Polynomial.X ^ (h₁ + h₂ + 1) : K[X]) • Eprod := by
    have hd1' : Cslib.Tensor.restrict (Cslib.Tensor.incl id) β₁ γ₁
        ((hS₁.slTensor K).map Polynomial.C) =
        (Polynomial.X ^ h₁ : K[X]) • (hT₁.slTensor K).map Polynomial.C +
          (Polynomial.X ^ (h₁ + 1) : K[X]) • P₁.err := by convert hdeg₁
    have hd2' : Cslib.Tensor.restrict (Cslib.Tensor.incl id) β₂ γ₂
        ((hS₂.slTensor K).map Polynomial.C) =
        (Polynomial.X ^ h₂ : K[X]) • (hT₂.slTensor K).map Polynomial.C +
          (Polynomial.X ^ (h₂ + 1) : K[X]) • P₂.err := by convert hdeg₂
    rw [tensor_tprod_map, ← hkron_id, ← Cslib.Tensor.restrict_tprod, hd1', hd2']
    funext x y z
    simp only [Eprod, Cslib.Tensor.tprod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply, map_mul, pow_add, pow_one]
    ring
  have hSincl : Cslib.Tensor.restrict (Cslib.Tensor.incl eL) (Cslib.Tensor.incl eSR)
      (Cslib.Tensor.incl eSO)ᵀ (((hS₁.tprod hS₂).slTensor K).map Polynomial.C) =
      ((hS₁.slTensor K).tprod (hS₂.slTensor K)).map Polynomial.C := by
    rw [Cslib.Tensor.restrict_incl]
    funext x y z
    have hS := congrArg Polynomial.C
      (congrFun (congrFun (congrFun (reindex_tprod_slTensor K hS₁ hS₂) (eL x)) (eSR y)) (eSO z))
    rw [Cslib.Tensor.reindex_apply, eL.symm_apply_apply, eSR.symm_apply_apply,
      eSO.symm_apply_apply] at hS
    exact hS.symm
  have hLincl : (Cslib.Tensor.incl eL * Cslib.Tensor.incl id : Matrix _ _ K[X]).submatrix
      id eL.symm = Cslib.Tensor.incl id := by
    ext x' x
    simp [Cslib.Tensor.incl_id, Matrix.submatrix_apply, eq_comm]
  have hfinal : Cslib.Tensor.restrict (Cslib.Tensor.incl id)
      ((Cslib.Tensor.incl eSR * (β₁ ⊗ₖ β₂)).submatrix id eTR.symm)
      (((γ₁ ⊗ₖ γ₂) * (Cslib.Tensor.incl eSO)ᵀ).submatrix eTO.symm id)
      (((hS₁.tprod hS₂).slTensor K).map Polynomial.C) =
      (Polynomial.X ^ (h₁ + h₂) : K[X]) • ((hT₁.tprod hT₂).slTensor K).map Polynomial.C +
      (Polynomial.X ^ (h₁ + h₂ + 1) : K[X]) • E := by
    rw [← hLincl, ← Cslib.Tensor.reindex_restrict, ← Cslib.Tensor.restrict_restrict, hSincl, hprod]
    funext x y z
    have hT := congrArg Polynomial.C
      (congrFun (congrFun (congrFun (reindex_tprod_slTensor K hT₁ hT₂) x) y) z)
    simp only [Cslib.Tensor.reindex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply, E] at hT ⊢
    rw [hT]
  refine ⟨SameLeftPolyPackingModEps.ofRestrictEq hm (hT₁.tprod hT₂) (hS₁.tprod hS₂) _ _ E hfinal,
    ?_⟩
  rw [SameLeftPolyPackingModEps.hasOutputDegLe_iff, SameLeftPolyPackingModEps.ofRestrictEq_err]
  rw [SameLeftPolyPackingModEps.hasOutputDegLe_iff] at hd₁ hd₂
  intro x y z
  have hT := congrFun (congrFun (congrFun (reindex_tprod_slTensor K hT₁ hT₂) x) y) z
  have hfac : Polynomial.C ((hT₁.tprod hT₂).slTensor K x y z) + Polynomial.X * E x y z =
      (Polynomial.C (hT₁.slTensor K (eL.symm x).1 (eTR.symm y).1 (eTO.symm z).1) +
        Polynomial.X * P₁.err (eL.symm x).1 (eTR.symm y).1 (eTO.symm z).1) *
      (Polynomial.C (hT₂.slTensor K (eL.symm x).2 (eTR.symm y).2 (eTO.symm z).2) +
        Polynomial.X * P₂.err (eL.symm x).2 (eTR.symm y).2 (eTO.symm z).2) := by
    rw [← hT]
    simp only [Cslib.Tensor.reindex_apply, Cslib.Tensor.tprod_apply, E, Eprod, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, map_mul]
    ring
  rw [hfac]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd₁ _ _ _) (hd₂ _ _ _))

/-- Total effort of `tprodFamily T₁ T₂` multiplies the two total efforts. -/
theorem totalEffort_tprodFamily {m₁ m₂ : ℕ} (T₁ : Fin m₁ → SelectedProd)
    (T₂ : Fin m₂ → SelectedProd) :
    totalEffort (tprodFamily T₁ T₂) = totalEffort T₁ * totalEffort T₂ := by
  simp only [totalEffort_eq, tprodFamily, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Equiv.symm_apply_apply, SelectedProd.effort_tprod, Finset.sum_mul_sum]

/-- **Lemma 2.7: Compression rates multiply under tensoring** (`MM-rewritten-updated.tex:887`,
`lem:combine`). -/
theorem compressionRate_tprodFamily {m₁ n₁ m₂ n₂ : ℕ} (T₁ : Fin m₁ → SelectedProd)
    (S₁ : Fin n₁ → SelectedProd) (T₂ : Fin m₂ → SelectedProd) (S₂ : Fin n₂ → SelectedProd) :
    compressionRate (tprodFamily T₁ T₂) (tprodFamily S₁ S₂) =
      compressionRate T₁ S₁ * compressionRate T₂ S₂ := by
  simp only [compressionRate_eq, totalEffort_tprodFamily, Nat.cast_mul, div_mul_div_comm]

/-! ### Lemma 2.8: Role Exchanges and Duality (`lem:role-exchanges`) -/

private def swap12LeftEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyRightIdx T ≃ FamilyLeftIdx (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.swap12_leftSupp.symm))
      (Equiv.prodComm (Fin (T i).q) (Fin (T i).r))

private def swap12RightEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyLeftIdx T ≃ FamilyRightIdx (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.swap12_rightSupp.symm))
      (Equiv.prodComm (Fin (T i).p) (Fin (T i).q))

private def swap12OutEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyOutIdx T ≃ FamilyOutIdx (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.swap12_outSupp.symm))
      (Equiv.prodComm (Fin (T i).p) (Fin (T i).r))

private theorem reindex_swap12_familyTensor (R : Type*) [CommSemiring R] {m : ℕ}
    (T : Fin m → SelectedProd) :
    Cslib.Tensor.reindex (swap12LeftEquiv T) (swap12RightEquiv T) (swap12OutEquiv T)
      (Cslib.Tensor.swap12 (familyTensor R T)) =
      familyTensor R (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) := by
  funext ⟨i₁, v, a⟩ ⟨i₂, u, b⟩ ⟨i₃, w, c⟩
  rw [Cslib.Tensor.reindex_apply, Cslib.Tensor.swap12_apply]
  dsimp only [swap12LeftEquiv, swap12RightEquiv, swap12OutEquiv, Equiv.sigmaCongrRight,
    Equiv.coe_fn_symm_mk]
  by_cases h : i₁ = i₂ ∧ i₂ = i₃
  · rcases h with ⟨rfl, rfl⟩
    let v' : (T i₁).shape.rightSupp :=
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.swap12_leftSupp.symm)).symm v
    let u' : (T i₁).shape.leftSupp :=
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.swap12_rightSupp.symm)).symm u
    let w' : (T i₁).shape.outSupp :=
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.swap12_outSupp.symm)).symm w
    change familyTensor R T ⟨i₁, u', b.swap⟩ ⟨i₁, v', a.swap⟩ ⟨i₁, w', c.swap⟩ =
      familyTensor R (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) ⟨i₁, v, a⟩ ⟨i₁, u, b⟩ ⟨i₁, w, c⟩
    rw [familyTensor_apply_same R T,
      familyTensor_apply_same R (fun i ↦ (T i).roleExchange (Equiv.swap 0 1)) i₁ (v, a) (u, b)
        (w, c)]
    have hv : v'.1 = v.1 := cast_finset_symm_val (T i₁).shape.swap12_leftSupp.symm v
    have hu : u'.1 = u.1 := cast_finset_symm_val (T i₁).shape.swap12_rightSupp.symm u
    have hw : w'.1 = w.1 := cast_finset_symm_val (T i₁).shape.swap12_outSupp.symm w
    rw [SelectedProd.toTensor_eq, SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply,
      Cslib.Tensor.tprod_apply]
    refine (congrArg₂ (· * ·) ((T i₁).shape.toTensor_apply R u' v' w')
        (Cslib.Tensor.mm_apply (T i₁).p (T i₁).q (T i₁).r (b.2, b.1) (a.2, a.1) (c.2, c.1))).trans
      (Eq.trans ?_ (congrArg₂ (· * ·)
        (((T i₁).shape.roleExchange (Equiv.swap 0 1)).toTensor_apply R v u w)
        (Cslib.Tensor.mm_apply (T i₁).r (T i₁).q (T i₁).p a b c)).symm)
    refine congrArg₂ (· * ·) (ite_one_zero_congr ?_) (ite_one_zero_congr ?_)
    · change u'.1 + v'.1 = w'.1 ↔ v.1 + u.1 = w.1
      rw [hu, hv, hw, add_comm]; exact Iff.rfl
    · change (b.2 = c.2 ∧ b.1 = a.2 ∧ a.1 = c.1) ↔ (a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2)
      tauto
  · have h' : ¬(i₂ = i₁ ∧ i₁ = i₃) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h1.trans h2⟩
    rw [familyTensor_apply_of_ne R T h', familyTensor_apply_of_ne R _ h]

private def dualLeftEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyLeftIdx T ≃ FamilyLeftIdx (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.dual_leftSupp.symm))
      (Equiv.prodComm (Fin (T i).p) (Fin (T i).q))

private def dualRightEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyOutIdx T ≃ FamilyRightIdx (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      ((invSuppEquiv (T i).shape.outSupp).trans
        (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.dual_rightSupp.symm)))
      (Equiv.refl (Fin (T i).p × Fin (T i).r))

private def dualOutEquiv {m : ℕ} (T : Fin m → SelectedProd) :
    FamilyRightIdx T ≃ FamilyOutIdx (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) :=
  Equiv.sigmaCongrRight fun i ↦
    Equiv.prodCongr
      ((invSuppEquiv (T i).shape.rightSupp).trans
        (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _)) (T i).shape.dual_outSupp.symm)))
      (Equiv.refl (Fin (T i).q × Fin (T i).r))

private theorem reindex_swap23_familyTensor (R : Type*) [CommSemiring R] {m : ℕ}
    (T : Fin m → SelectedProd) :
    Cslib.Tensor.reindex (dualLeftEquiv T) (dualRightEquiv T) (dualOutEquiv T)
      (Cslib.Tensor.swap23 (familyTensor R T)) =
      familyTensor R (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) := by
  funext ⟨i₁, u, a⟩ ⟨i₂, w, c⟩ ⟨i₃, v, b⟩
  rw [Cslib.Tensor.reindex_apply, Cslib.Tensor.swap23_apply]
  dsimp only [dualLeftEquiv, dualRightEquiv, dualOutEquiv, Equiv.sigmaCongrRight,
    Equiv.coe_fn_symm_mk]
  by_cases h : i₁ = i₂ ∧ i₂ = i₃
  · rcases h with ⟨rfl, rfl⟩
    let u' : (T i₁).shape.leftSupp :=
      (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.dual_leftSupp.symm)).symm u
    let w' : (T i₁).shape.outSupp := (invSuppEquiv (T i₁).shape.outSupp).symm
      ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.dual_rightSupp.symm)).symm w)
    let v' : (T i₁).shape.rightSupp := (invSuppEquiv (T i₁).shape.rightSupp).symm
      ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₁).shape.dual_outSupp.symm)).symm v)
    change familyTensor R T ⟨i₁, u', a.swap⟩ ⟨i₁, v', b⟩ ⟨i₁, w', c⟩ =
      familyTensor R (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) ⟨i₁, u, a⟩ ⟨i₁, w, c⟩ ⟨i₁, v, b⟩
    rw [familyTensor_apply_same R T,
      familyTensor_apply_same R (fun i ↦ (T i).roleExchange (Equiv.swap 1 2)) i₁ (u, a) (w, c)
        (v, b)]
    have hu : u'.1 = u.1 := cast_finset_symm_val (T i₁).shape.dual_leftSupp.symm u
    have hw : w'.1 = -w.1 :=
      (invSuppEquiv_symm_val _ _).trans
        (congrArg Neg.neg (cast_finset_symm_val (T i₁).shape.dual_rightSupp.symm w))
    have hv : v'.1 = -v.1 :=
      (invSuppEquiv_symm_val _ _).trans
        (congrArg Neg.neg (cast_finset_symm_val (T i₁).shape.dual_outSupp.symm v))
    rw [SelectedProd.toTensor_eq, SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply,
      Cslib.Tensor.tprod_apply]
    refine (congrArg₂ (· * ·) ((T i₁).shape.toTensor_apply R u' v' w')
        (Cslib.Tensor.mm_apply (T i₁).p (T i₁).q (T i₁).r (a.2, a.1) b c)).trans
      (Eq.trans ?_ (congrArg₂ (· * ·)
        (((T i₁).shape.roleExchange (Equiv.swap 1 2)).toTensor_apply R u w v)
        (Cslib.Tensor.mm_apply (T i₁).q (T i₁).p (T i₁).r a c b)).symm)
    have hmon : (u'.1 + v'.1 = w'.1) ↔ ((u.1 : Fin (T i₁).numVars → ℤ) + w.1 = v.1) :=
      (iff_of_eq (congrArg₂ (· = ·) (congrArg₂ (· + ·) hu hv) hw)).trans
        (add_neg_eq_neg_iff (u.1 : Fin (T i₁).numVars → ℤ) v.1 w.1)
    refine congrArg₂ (· * ·) (ite_one_zero_congr hmon) (ite_one_zero_congr ?_)
    change (a.2 = c.1 ∧ a.1 = b.1 ∧ b.2 = c.2) ↔ (a.1 = b.1 ∧ a.2 = c.1 ∧ c.2 = b.2)
    tauto
  · have h' : ¬(i₁ = i₃ ∧ i₃ = i₂) := fun ⟨h1, h2⟩ ↦ h ⟨h1.trans h2, h2.symm⟩
    rw [familyTensor_apply_of_ne R T h', familyTensor_apply_of_ne R _ h]

/-- **Lemma 2.8: Role exchange on exact PPs** (`MM-rewritten-updated.tex:902`,
`lem:role-exchanges`). -/
theorem HasExactPP.roleExchange {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin 3)) {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasExactPP K T S) :
    HasExactPP K (fun i ↦ (T i).roleExchange σ) (fun j ↦ (S j).roleExchange σ) := by
  have h12 : ∀ {T' : Fin m → SelectedProd} {S' : Fin n → SelectedProd},
      HasExactPP K T' S' →
        HasExactPP K (fun i ↦ (T' i).roleExchange (Equiv.swap 0 1))
          (fun j ↦ (S' j).roleExchange (Equiv.swap 0 1)) := by
    intro T' S' h'
    rw [hasExactPP_iff_isRestriction] at h' ⊢
    rw [← reindex_swap12_familyTensor K T', ← reindex_swap12_familyTensor K S']
    exact (h'.swap12.reindex_target _ _ _).reindex_source _ _ _
  have h23 : ∀ {T' : Fin m → SelectedProd} {S' : Fin n → SelectedProd},
      HasExactPP K T' S' →
        HasExactPP K (fun i ↦ (T' i).roleExchange (Equiv.swap 1 2))
          (fun j ↦ (S' j).roleExchange (Equiv.swap 1 2)) := by
    intro T' S' h'
    rw [hasExactPP_iff_isRestriction] at h' ⊢
    rw [← reindex_swap23_familyTensor K T', ← reindex_swap23_familyTensor K S']
    exact (h'.swap23.reindex_target _ _ _).reindex_source _ _ _
  refine perm_fin3_ind
    (P := fun τ ↦ HasExactPP K (fun i ↦ (T i).roleExchange τ) (fun j ↦ (S j).roleExchange τ))
    (by simpa using h) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · simpa only [← SelectedProd.roleExchange_roleExchange] using h12 ih
  · simpa only [← SelectedProd.roleExchange_roleExchange] using h23 ih

/-- **Lemma 2.8: Role exchange on modulo-`ε` PPs** (`MM-rewritten-updated.tex:902`,
`lem:role-exchanges`). -/
theorem HasModEpsPP.roleExchange {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin 3)) {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasModEpsPP K T S) :
    HasModEpsPP K (fun i ↦ (T i).roleExchange σ) (fun j ↦ (S j).roleExchange σ) := by
  have h12 : ∀ {T' : Fin m → SelectedProd} {S' : Fin n → SelectedProd},
      HasModEpsPP K T' S' →
        HasModEpsPP K (fun i ↦ (T' i).roleExchange (Equiv.swap 0 1))
          (fun j ↦ (S' j).roleExchange (Equiv.swap 0 1)) := by
    intro T' S' h'
    rw [hasModEpsPP_iff_exists_isDegen] at h' ⊢
    rcases h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← reindex_swap12_familyTensor K T', ← reindex_swap12_familyTensor K S']
    exact (hk.swap12.reindex_target _ _ _).reindex_source _ _ _
  have h23 : ∀ {T' : Fin m → SelectedProd} {S' : Fin n → SelectedProd},
      HasModEpsPP K T' S' →
        HasModEpsPP K (fun i ↦ (T' i).roleExchange (Equiv.swap 1 2))
          (fun j ↦ (S' j).roleExchange (Equiv.swap 1 2)) := by
    intro T' S' h'
    rw [hasModEpsPP_iff_exists_isDegen] at h' ⊢
    rcases h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← reindex_swap23_familyTensor K T', ← reindex_swap23_familyTensor K S']
    exact (hk.swap23.reindex_target _ _ _).reindex_source _ _ _
  refine perm_fin3_ind
    (P := fun τ ↦ HasModEpsPP K (fun i ↦ (T i).roleExchange τ) (fun j ↦ (S j).roleExchange τ))
    (by simpa using h) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · simpa only [← SelectedProd.roleExchange_roleExchange] using h12 ih
  · simpa only [← SelectedProd.roleExchange_roleExchange] using h23 ih

/-- Role exchanges preserve the compression rate (`MM-rewritten-updated.tex:905`, Lemma 2.8). -/
theorem compressionRate_roleExchange (σ : Equiv.Perm (Fin 3)) {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) :
    compressionRate (fun i ↦ (T i).roleExchange σ) (fun j ↦ (S j).roleExchange σ) =
      compressionRate T S := by
  simp only [compressionRate_eq, totalEffort_eq, SelectedProd.effort_roleExchange]

/-- Dualized `SameLeftWitness`: duality `(23)` keeps common left support `I` and swaps common left
matrix dimensions `[p, q]` to `[q, p]` (`MM-rewritten-updated.tex:695,906`). -/
theorem SameLeftWitness.dual {v p q m : ℕ} {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd}
    (hT : SameLeftWitness v I p q T) :
    SameLeftWitness v I q p (fun i ↦ (T i).dual) where
  numVars_eq i := hT.numVars_eq i
  leftSupp_eq i := ((T i).shape.dual_leftSupp).trans (hT.leftSupp_eq i)
  p_eq i := hT.q_eq i
  q_eq i := hT.p_eq i

private theorem reindex_swap23_slTensor (R : Type*) [CommSemiring R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T) :
    Cslib.Tensor.reindex (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm (Fin p) (Fin q)))
      (dualRightEquiv T) (dualOutEquiv T) (Cslib.Tensor.swap23 (hT.slTensor R)) =
      hT.dual.slTensor R := by
  funext ⟨u, a⟩ ⟨i₂, w, c⟩ ⟨i₃, v', b⟩
  rw [Cslib.Tensor.reindex_apply, Cslib.Tensor.swap23_apply]
  dsimp only [dualRightEquiv, dualOutEquiv, Equiv.sigmaCongrRight, Equiv.coe_fn_symm_mk]
  by_cases h : i₂ = i₃
  · subst h
    let w' : (T i₂).shape.outSupp := (invSuppEquiv (T i₂).shape.outSupp).symm
      ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₂).shape.dual_rightSupp.symm)).symm w)
    let v'' : (T i₂).shape.rightSupp := (invSuppEquiv (T i₂).shape.rightSupp).symm
      ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
        (T i₂).shape.dual_outSupp.symm)).symm v')
    change hT.slTensor R (u, a.swap) ⟨i₂, v'', b⟩ ⟨i₂, w', c⟩ =
      hT.dual.slTensor R (u, a) ⟨i₂, w, c⟩ ⟨i₂, v', b⟩
    rw [hT.slTensor_apply_same R, hT.dual.slTensor_apply_same R (u, a) i₂ (w, c) (v', b),
      hT.toTensor_leftIdxEquiv_symm R, hT.dual.toTensor_leftIdxEquiv_symm R i₂ (u, a) (w, c)
        (v', b)]
    have hw : w'.1 = -w.1 :=
      (invSuppEquiv_symm_val _ _).trans
        (congrArg Neg.neg (cast_finset_symm_val (T i₂).shape.dual_rightSupp.symm w))
    have hv : v''.1 = -v'.1 :=
      (invSuppEquiv_symm_val _ _).trans
        (congrArg Neg.neg (cast_finset_symm_val (T i₂).shape.dual_outSupp.symm v'))
    have hmon : ((fun k ↦ u.1 (Fin.cast (hT.numVars_eq i₂) k)) + v''.1 = w'.1) ↔
        ((fun k ↦ u.1 (Fin.cast (hT.dual.numVars_eq i₂) k)) + w.1 = v'.1) :=
      (iff_of_eq (congrArg₂ (· = ·) (congrArg₂ (· + ·) rfl hv) hw)).trans
        (add_neg_eq_neg_iff (fun k : Fin (T i₂).numVars ↦ u.1 (Fin.cast (hT.numVars_eq i₂) k))
          (v'.1 : Fin (T i₂).numVars → ℤ) (w.1 : Fin (T i₂).numVars → ℤ))
    exact congrArg₂ (· * ·) (ite_one_zero_congr hmon)
      (ite_one_zero_congr (by dsimp only [Prod.swap]; tauto))
  · rw [hT.slTensor_apply_of_ne R _ (Ne.symm h), hT.dual.slTensor_apply_of_ne R _ h]

/-- **Lemma 2.8: Duality `(23)` on exact SL-PPs** (`MM-rewritten-updated.tex:906`,
`lem:role-exchanges`). -/
theorem HasExactSLPP.dual {K : Type*} [CommRing K] {v p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (h : HasExactSLPP K hT hS) : HasExactSLPP K hT.dual hS.dual := by
  classical
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at h ⊢
  rw [← reindex_swap23_slTensor K hT, ← reindex_swap23_slTensor K hS]
  exact isSLDegen_id_reindex_all _ _ _ _ _ h.swap23

/-- **Lemma 2.8: Duality `(23)` on modulo-`ε` SL-PPs** (`MM-rewritten-updated.tex:906`,
`lem:role-exchanges`). -/
theorem HasModEpsSLPP.dual {K : Type*} [CommRing K] {v p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (h : HasModEpsSLPP K hT hS) : HasModEpsSLPP K hT.dual hS.dual := by
  classical
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm] at h ⊢
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← reindex_swap23_slTensor K hT, ← reindex_swap23_slTensor K hS]
  exact isSLDegen_id_reindex_all _ _ _ _ _ hk.swap23

/-! ### Lemma 2.10: Isomorphism Laws and Invariance (`lem:isomorphism`) -/

/-- Reflexivity of `Shape.Iso`. -/
theorem Shape.Iso.refl {m : ℕ} (P : Shape m) : P.Iso P :=
  Shape.iso_iff.mpr ⟨Equiv.refl (Fin m), P.rename_refl.symm⟩

/-- Symmetry of `Shape.Iso`. -/
theorem Shape.Iso.symm {m m' : ℕ} {P : Shape m} {Q : Shape m'} (h : P.Iso Q) : Q.Iso P := by
  rw [Shape.iso_iff] at h ⊢
  rcases h with ⟨e, rfl⟩
  exact ⟨e.symm, by rw [Shape.rename_rename, Equiv.self_trans_symm, Shape.rename_refl]⟩

/-- Transitivity of `Shape.Iso`. -/
theorem Shape.Iso.trans {m₁ m₂ m₃ : ℕ} {P : Shape m₁} {Q : Shape m₂} {R : Shape m₃}
    (h₁ : P.Iso Q) (h₂ : Q.Iso R) : P.Iso R := by
  rw [Shape.iso_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨e₁, rfl⟩
  rcases h₂ with ⟨e₂, rfl⟩
  exact ⟨e₁.trans e₂, Shape.rename_rename e₁ e₂ P⟩

/-- Reflexivity of `SelectedProd.Iso`. -/
theorem SelectedProd.Iso.refl (P : SelectedProd) : P.Iso P :=
  SelectedProd.iso_iff.mpr ⟨Shape.Iso.refl P.shape, rfl, rfl, rfl⟩

/-- Symmetry of `SelectedProd.Iso`. -/
theorem SelectedProd.Iso.symm {P Q : SelectedProd} (h : P.Iso Q) : Q.Iso P := by
  rw [SelectedProd.iso_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Transitivity of `SelectedProd.Iso`. -/
theorem SelectedProd.Iso.trans {P Q R : SelectedProd} (h₁ : P.Iso Q) (h₂ : Q.Iso R) : P.Iso R := by
  rw [SelectedProd.iso_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- Associativity of `Shape.tprod` up to isomorphism (`MM-rewritten-updated.tex:941`, Lemma 2.10).
-/
theorem Shape.Iso.tprod_assoc {m₁ m₂ m₃ : ℕ} (P : Shape m₁) (Q : Shape m₂) (R : Shape m₃) :
    ((P.tprod Q).tprod R).Iso (P.tprod (Q.tprod R)) := by
  rw [Shape.iso_iff]
  let e : Fin (m₁ + m₂ + m₃) ≃ Fin (m₁ + (m₂ + m₃)) := finCongr (Nat.add_assoc m₁ m₂ m₃)
  refine ⟨e, ?_⟩
  have heq : ∀ (u₁ : Fin m₁ → ℤ) (u₂ : Fin m₂ → ℤ) (u₃ : Fin m₃ → ℤ),
      concatMonomialEmb m₁ (m₂ + m₃) (u₁, concatMonomialEmb m₂ m₃ (u₂, u₃)) =
      renameMonomialEmb e
        (concatMonomialEmb (m₁ + m₂) m₃ (concatMonomialEmb m₁ m₂ (u₁, u₂), u₃)) := by
    intro u₁ u₂ u₃
    funext k
    refine Fin.addCases (fun i₁ ↦ ?_) (fun k' ↦ Fin.addCases (fun i₂ ↦ ?_) (fun i₃ ↦ ?_) k') k
    · have hk : e.symm (Fin.castAdd (m₂ + m₃) i₁) =
          Fin.castAdd m₃ (Fin.castAdd m₂ i₁) := by ext; simp [e]
      rw [concatMonomialEmb_castAdd, renameMonomialEmb_apply, hk]
      simp
    · have hk : e.symm (Fin.natAdd m₁ (Fin.castAdd m₃ i₂)) =
          Fin.castAdd m₃ (Fin.natAdd m₁ i₂) := by ext; simp [e]
      rw [concatMonomialEmb_natAdd, renameMonomialEmb_apply, hk]
      simp
    · have hk : e.symm (Fin.natAdd m₁ (Fin.natAdd m₂ i₃)) = Fin.natAdd (m₁ + m₂) i₃ := by
        ext; simp [e, Nat.add_assoc]
      rw [concatMonomialEmb_natAdd, renameMonomialEmb_apply, hk]
      simp
  have hsupp : ∀ (S₁ : Finset (Fin m₁ → ℤ)) (S₂ : Finset (Fin m₂ → ℤ)) (S₃ : Finset (Fin m₃ → ℤ)),
      (S₁ ×ˢ ((S₂ ×ˢ S₃).map (concatMonomialEmb m₂ m₃))).map (concatMonomialEmb m₁ (m₂ + m₃)) =
      ((((S₁ ×ˢ S₂).map (concatMonomialEmb m₁ m₂)) ×ˢ S₃).map
        (concatMonomialEmb (m₁ + m₂) m₃)).map (renameMonomialEmb e) := by
    intro S₁ S₂ S₃
    ext w
    simp only [mem_map, mem_product]
    constructor
    · rintro ⟨⟨u₁, _⟩, ⟨hu₁, ⟨u₂, u₃⟩, ⟨hu₂, hu₃⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨_, u₃⟩, ⟨⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩, hu₃⟩, rfl⟩, (heq u₁ u₂ u₃).symm⟩
    · rintro ⟨_, ⟨⟨_, u₃⟩, ⟨⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩, hu₃⟩, rfl⟩, rfl⟩
      exact ⟨⟨u₁, _⟩, ⟨hu₁, ⟨u₂, u₃⟩, ⟨hu₂, hu₃⟩, rfl⟩, heq u₁ u₂ u₃⟩
  exact Shape.ext (by simp [hsupp]) (by simp [hsupp]) (by simp [hsupp])

/-- Commutativity of `Shape.tprod` up to isomorphism (`MM-rewritten-updated.tex:942`, Lemma 2.10).
-/
theorem Shape.Iso.tprod_comm {m₁ m₂ : ℕ} (P : Shape m₁) (Q : Shape m₂) :
    (P.tprod Q).Iso (Q.tprod P) := by
  rw [Shape.iso_iff]
  let e : Fin (m₁ + m₂) ≃ Fin (m₂ + m₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m₁) (Fin m₂)).trans finSumFinEquiv)
  refine ⟨e, ?_⟩
  have heq : ∀ (u : Fin m₁ → ℤ) (v : Fin m₂ → ℤ),
      concatMonomialEmb m₂ m₁ (v, u) = renameMonomialEmb e (concatMonomialEmb m₁ m₂ (u, v)) := by
    intro u v
    funext k
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
    · have hk : e.symm (Fin.castAdd m₁ j) = Fin.natAdd m₁ j := by
        change finSumFinEquiv ((Equiv.sumComm _ _)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))) = finSumFinEquiv (Sum.inr j)
        simp
      rw [concatMonomialEmb_castAdd, renameMonomialEmb_apply, hk, concatMonomialEmb_natAdd]
    · have hk : e.symm (Fin.natAdd m₂ i) = Fin.castAdd m₂ i := by
        change finSumFinEquiv ((Equiv.sumComm _ _)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) = finSumFinEquiv (Sum.inl i)
        simp
      rw [concatMonomialEmb_natAdd, renameMonomialEmb_apply, hk, concatMonomialEmb_castAdd]
  have hsupp : ∀ (S₁ : Finset (Fin m₁ → ℤ)) (S₂ : Finset (Fin m₂ → ℤ)),
      (S₂ ×ˢ S₁).map (concatMonomialEmb m₂ m₁) =
        ((S₁ ×ˢ S₂).map (concatMonomialEmb m₁ m₂)).map (renameMonomialEmb e) := by
    intro S₁ S₂
    ext w
    simp only [mem_map, mem_product]
    constructor
    · rintro ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
      exact ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, (heq u v).symm⟩
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      exact ⟨⟨v, u⟩, ⟨hv, hu⟩, heq u v⟩
  exact Shape.ext (by simp [hsupp]) (by simp [hsupp]) (by simp [hsupp])

/-- Role exchanges distribute over `Shape.tprod` (`MM-rewritten-updated.tex:943`, Lemma 2.10). -/
theorem Shape.roleExchange_tprod {m₁ m₂ : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m₁)
    (Q : Shape m₂) :
    (P.tprod Q).roleExchange σ = (P.roleExchange σ).tprod (Q.roleExchange σ) := by
  have hinv_tprod : ∀ (S₁ : Finset (Fin m₁ → ℤ)) (S₂ : Finset (Fin m₂ → ℤ)),
      invSupp ((S₁ ×ˢ S₂).map (concatMonomialEmb m₁ m₂)) =
        (invSupp S₁ ×ˢ invSupp S₂).map (concatMonomialEmb m₁ m₂) := by
    intro S₁ S₂
    ext w
    simp only [mem_invSupp, mem_map, mem_product]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hw⟩
      exact ⟨(-u, -v), ⟨by simpa using hu, by simpa using hv⟩,
        by rw [concatMonomialEmb_neg (u, v), hw, neg_neg]⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨(-u, -v), ⟨hu, hv⟩, concatMonomialEmb_neg (u, v)⟩
  have h12 : ∀ (A : Shape m₁) (B : Shape m₂),
      (A.tprod B).roleExchange (Equiv.swap 0 1) =
        (A.roleExchange (Equiv.swap 0 1)).tprod (B.roleExchange (Equiv.swap 0 1)) :=
    fun A B ↦ Shape.ext
      (by rw [(A.tprod B).swap12_leftSupp, Shape.tprod_leftSupp, A.swap12_leftSupp,
            B.swap12_leftSupp, Shape.tprod_rightSupp])
      (by rw [(A.tprod B).swap12_rightSupp, Shape.tprod_rightSupp, A.swap12_rightSupp,
            B.swap12_rightSupp, Shape.tprod_leftSupp])
      (by rw [(A.tprod B).swap12_outSupp, Shape.tprod_outSupp, Shape.tprod_outSupp,
            A.swap12_outSupp, B.swap12_outSupp])
  have h23 : ∀ (A : Shape m₁) (B : Shape m₂),
      (A.tprod B).roleExchange (Equiv.swap 1 2) =
        (A.roleExchange (Equiv.swap 1 2)).tprod (B.roleExchange (Equiv.swap 1 2)) :=
    fun A B ↦ Shape.ext
      (by rw [(A.tprod B).dual_leftSupp, Shape.tprod_leftSupp, Shape.tprod_leftSupp,
            A.dual_leftSupp, B.dual_leftSupp])
      (by rw [(A.tprod B).dual_rightSupp, Shape.tprod_rightSupp, A.dual_rightSupp,
            B.dual_rightSupp, Shape.tprod_outSupp, hinv_tprod])
      (by rw [(A.tprod B).dual_outSupp, Shape.tprod_outSupp, A.dual_outSupp,
            B.dual_outSupp, Shape.tprod_rightSupp, hinv_tprod])
  refine perm_fin3_ind
    (P := fun τ ↦ (P.tprod Q).roleExchange τ = (P.roleExchange τ).tprod (Q.roleExchange τ))
    (by simp) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · rw [← Shape.roleExchange_roleExchange, ih, h12, Shape.roleExchange_roleExchange,
      Shape.roleExchange_roleExchange]
  · rw [← Shape.roleExchange_roleExchange, ih, h23, Shape.roleExchange_roleExchange,
      Shape.roleExchange_roleExchange]

/-- Role exchanges commute with variable renaming (`MM-rewritten-updated.tex:943`, Lemma 2.10). -/
theorem Shape.roleExchange_rename {m m' : ℕ} (σ : Equiv.Perm (Fin 3)) (e : Fin m ≃ Fin m')
    (P : Shape m) : (P.rename e).roleExchange σ = (P.roleExchange σ).rename e := by
  have hinv : ∀ S : Finset (Fin m → ℤ),
      invSupp (S.map (renameMonomialEmb e)) = (invSupp S).map (renameMonomialEmb e) := fun S ↦ by
    ext w
    simp only [mem_invSupp, mem_map]
    constructor
    · rintro ⟨u, hu, hw⟩
      exact ⟨-u, by simpa using hu, by rw [renameMonomialEmb_neg, hw, neg_neg]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, hu, renameMonomialEmb_neg e u⟩
  have h12 : ∀ Q : Shape m,
      (Q.rename e).roleExchange (Equiv.swap 0 1) = (Q.roleExchange (Equiv.swap 0 1)).rename e :=
    fun Q ↦ Shape.ext
      (by rw [(Q.rename e).swap12_leftSupp, Shape.rename_leftSupp, Q.swap12_leftSupp,
            Shape.rename_rightSupp])
      (by rw [(Q.rename e).swap12_rightSupp, Shape.rename_rightSupp, Q.swap12_rightSupp,
            Shape.rename_leftSupp])
      (by rw [(Q.rename e).swap12_outSupp, Shape.rename_outSupp, Shape.rename_outSupp,
            Q.swap12_outSupp])
  have h23 : ∀ Q : Shape m,
      (Q.rename e).roleExchange (Equiv.swap 1 2) = (Q.roleExchange (Equiv.swap 1 2)).rename e :=
    fun Q ↦ Shape.ext
      (by rw [(Q.rename e).dual_leftSupp, Shape.rename_leftSupp, Shape.rename_leftSupp,
            Q.dual_leftSupp])
      (by rw [(Q.rename e).dual_rightSupp, Shape.rename_rightSupp, Q.dual_rightSupp,
            Shape.rename_outSupp, hinv])
      (by rw [(Q.rename e).dual_outSupp, Shape.rename_outSupp, Q.dual_outSupp,
            Shape.rename_rightSupp, hinv])
  refine perm_fin3_ind
    (P := fun τ ↦ (P.rename e).roleExchange τ = (P.roleExchange τ).rename e)
    (by simp) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · rw [← Shape.roleExchange_roleExchange, ih, h12, Shape.roleExchange_roleExchange]
  · rw [← Shape.roleExchange_roleExchange, ih, h23, Shape.roleExchange_roleExchange]

/-- Role exchange preserves `Shape.Iso` (`MM-rewritten-updated.tex:943`, Lemma 2.10). -/
theorem Shape.Iso.roleExchange {m m' : ℕ} {P : Shape m} {Q : Shape m'} (h : P.Iso Q)
    (σ : Equiv.Perm (Fin 3)) : (P.roleExchange σ).Iso (Q.roleExchange σ) := by
  rw [Shape.iso_iff] at h ⊢
  rcases h with ⟨e, rfl⟩
  exact ⟨e, Shape.roleExchange_rename σ e P⟩

/-- Tensor product preserves `Shape.Iso` (`MM-rewritten-updated.tex:944`, Lemma 2.10). -/
theorem Shape.Iso.tprod {m₁ m₁' m₂ m₂' : ℕ} {P₁ : Shape m₁} {Q₁ : Shape m₁'}
    {P₂ : Shape m₂} {Q₂ : Shape m₂'} (h₁ : P₁.Iso Q₁) (h₂ : P₂.Iso Q₂) :
    (P₁.tprod P₂).Iso (Q₁.tprod Q₂) := by
  rw [Shape.iso_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨e₁, rfl⟩
  rcases h₂ with ⟨e₂, rfl⟩
  let e : Fin (m₁ + m₂) ≃ Fin (m₁' + m₂') :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
  refine ⟨e, ?_⟩
  have heq : ∀ (u : Fin m₁ → ℤ) (v : Fin m₂ → ℤ),
      concatMonomialEmb m₁' m₂' (renameMonomialEmb e₁ u, renameMonomialEmb e₂ v) =
        renameMonomialEmb e (concatMonomialEmb m₁ m₂ (u, v)) := by
    intro u v
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hk : e.symm (Fin.castAdd m₂' i) = Fin.castAdd m₂ (e₁.symm i) := by
        change finSumFinEquiv ((Equiv.sumCongr e₁.symm e₂.symm)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))) =
          finSumFinEquiv (Sum.inl (e₁.symm i))
        simp
      rw [concatMonomialEmb_castAdd, renameMonomialEmb_apply, hk]
      simp
    · have hk : e.symm (Fin.natAdd m₁' j) = Fin.natAdd m₁ (e₂.symm j) := by
        change finSumFinEquiv ((Equiv.sumCongr e₁.symm e₂.symm)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) =
          finSumFinEquiv (Sum.inr (e₂.symm j))
        simp
      rw [concatMonomialEmb_natAdd, renameMonomialEmb_apply, hk]
      simp
  have hsupp : ∀ (S₁ : Finset (Fin m₁ → ℤ)) (S₂ : Finset (Fin m₂ → ℤ)),
      (S₁.map (renameMonomialEmb e₁) ×ˢ S₂.map (renameMonomialEmb e₂)).map
        (concatMonomialEmb m₁' m₂') =
      ((S₁ ×ˢ S₂).map (concatMonomialEmb m₁ m₂)).map (renameMonomialEmb e) := by
    intro S₁ S₂
    ext w
    simp only [mem_map, mem_product]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl⟩
      exact ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, (heq u v).symm⟩
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      exact ⟨⟨_, _⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, heq u v⟩
  exact Shape.ext (by simp [hsupp]) (by simp [hsupp]) (by simp [hsupp])

/-- Tensor power preserves `Shape.Iso`. -/
theorem Shape.Iso.tpow {m m' : ℕ} {P : Shape m} {Q : Shape m'} (h : P.Iso Q) (d : ℕ) :
    (P.tpow d).Iso (Q.tpow d) := by
  rw [Shape.iso_iff] at h ⊢
  rcases h with ⟨e, rfl⟩
  let ed : Fin (d * m) ≃ Fin (d * m') :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin d)) e).trans finProdFinEquiv)
  refine ⟨ed, ?_⟩
  have heq : ∀ f : Fin d → Fin m → ℤ,
      powMonomialEmb d m' (fun i ↦ renameMonomialEmb e (f i)) =
        renameMonomialEmb ed (powMonomialEmb d m f) := by
    intro f
    funext k
    have hk : ed.symm k =
        finProdFinEquiv ((finProdFinEquiv.symm k).1, e.symm (finProdFinEquiv.symm k).2) := by
      simp [ed]
    have hk' : k = finProdFinEquiv (finProdFinEquiv.symm k) :=
      (finProdFinEquiv.apply_symm_apply k).symm
    rw [renameMonomialEmb_apply, hk, powMonomialEmb_apply]
    conv_lhs => rw [hk', powMonomialEmb_apply]
    simp
  have hsupp : ∀ S : Finset (Fin m → ℤ),
      (Fintype.piFinset fun _ : Fin d ↦ S.map (renameMonomialEmb e)).map (powMonomialEmb d m') =
      ((Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)).map
        (renameMonomialEmb ed) := fun S ↦ by
    ext w
    simp only [mem_map, Fintype.mem_piFinset]
    constructor
    · rintro ⟨g, hg, rfl⟩
      choose f hf hfg using hg
      have hg' : g = fun i ↦ renameMonomialEmb e (f i) := funext fun i ↦ (hfg i).symm
      rw [hg']
      exact ⟨_, ⟨f, hf, rfl⟩, (heq f).symm⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨fun i ↦ renameMonomialEmb e (f i), fun i ↦ ⟨f i, hf i, rfl⟩, heq f⟩
  exact Shape.ext (by simp [hsupp]) (by simp [hsupp]) (by simp [hsupp])

/-- Role exchanges distribute over `Shape.tpow`. -/
theorem Shape.roleExchange_tpow (d : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.tpow d).roleExchange σ = (P.roleExchange σ).tpow d := by
  have hinv : ∀ S : Finset (Fin m → ℤ),
      invSupp ((Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)) =
        (Fintype.piFinset fun _ : Fin d ↦ invSupp S).map (powMonomialEmb d m) := fun S ↦ by
    ext w
    simp only [mem_invSupp, mem_map, Fintype.mem_piFinset]
    constructor
    · rintro ⟨f, hf, hw⟩
      exact ⟨-f, fun i ↦ by simpa using hf i, by rw [powMonomialEmb_neg, hw, neg_neg]⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨-f, hf, powMonomialEmb_neg d m f⟩
  have h12 : ∀ Q : Shape m,
      (Q.tpow d).roleExchange (Equiv.swap 0 1) = (Q.roleExchange (Equiv.swap 0 1)).tpow d :=
    fun Q ↦ Shape.ext
      (by rw [(Q.tpow d).swap12_leftSupp, Shape.tpow_leftSupp, Q.swap12_leftSupp,
            Shape.tpow_rightSupp])
      (by rw [(Q.tpow d).swap12_rightSupp, Shape.tpow_rightSupp, Q.swap12_rightSupp,
            Shape.tpow_leftSupp])
      (by rw [(Q.tpow d).swap12_outSupp, Shape.tpow_outSupp, Shape.tpow_outSupp, Q.swap12_outSupp])
  have h23 : ∀ Q : Shape m,
      (Q.tpow d).roleExchange (Equiv.swap 1 2) = (Q.roleExchange (Equiv.swap 1 2)).tpow d :=
    fun Q ↦ Shape.ext
      (by rw [(Q.tpow d).dual_leftSupp, Shape.tpow_leftSupp, Shape.tpow_leftSupp, Q.dual_leftSupp])
      (by rw [(Q.tpow d).dual_rightSupp, Shape.tpow_rightSupp, Q.dual_rightSupp,
            Shape.tpow_outSupp, hinv])
      (by rw [(Q.tpow d).dual_outSupp, Shape.tpow_outSupp, Q.dual_outSupp,
            Shape.tpow_rightSupp, hinv])
  refine perm_fin3_ind
    (P := fun τ ↦ (P.tpow d).roleExchange τ = (P.roleExchange τ).tpow d)
    (by simp) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · rw [← Shape.roleExchange_roleExchange, ih, h12, Shape.roleExchange_roleExchange]
  · rw [← Shape.roleExchange_roleExchange, ih, h23, Shape.roleExchange_roleExchange]

/-- `(P ⊗ Q)^{⊗ d} ≅ P^{⊗ d} ⊗ Q^{⊗ d}` for all shapes `P, Q` and `d ≥ 0`. -/
theorem Shape.Iso.tpow_tprod (d : ℕ) {m₁ m₂ : ℕ} (P : Shape m₁) (Q : Shape m₂) :
    ((P.tprod Q).tpow d).Iso ((P.tpow d).tprod (Q.tpow d)) := by
  rw [Shape.iso_iff]
  let eSum : Fin d × Fin (m₁ + m₂) ≃ (Fin d × Fin m₁) ⊕ (Fin d × Fin m₂) :=
    (Equiv.prodCongr (Equiv.refl (Fin d)) finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib (Fin d) (Fin m₁) (Fin m₂))
  let e : Fin (d * (m₁ + m₂)) ≃ Fin (d * m₁ + d * m₂) :=
    finProdFinEquiv.symm.trans (eSum.trans
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv))
  refine ⟨e, ?_⟩
  have heq : ∀ (f : Fin d → Fin m₁ → ℤ) (g : Fin d → Fin m₂ → ℤ),
      concatMonomialEmb (d * m₁) (d * m₂) (powMonomialEmb d m₁ f, powMonomialEmb d m₂ g) =
        renameMonomialEmb e
          (powMonomialEmb d (m₁ + m₂) fun i ↦ concatMonomialEmb m₁ m₂ (f i, g i)) := by
    intro f g
    funext k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · set ia := finProdFinEquiv.symm a
      have ha : a = finProdFinEquiv ia := (finProdFinEquiv.apply_symm_apply a).symm
      have hk : e.symm (Fin.castAdd (d * m₂) (finProdFinEquiv ia)) =
          finProdFinEquiv (ia.1, Fin.castAdd m₂ ia.2) := by
        change finProdFinEquiv (eSum.symm
          ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl (finProdFinEquiv ia)))))) = _
        simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      rw [concatMonomialEmb_castAdd, renameMonomialEmb_apply, ha, hk, powMonomialEmb_apply]
      dsimp only
      rw [powMonomialEmb_apply, concatMonomialEmb_castAdd]
    · set ib := finProdFinEquiv.symm b
      have hb : b = finProdFinEquiv ib := (finProdFinEquiv.apply_symm_apply b).symm
      have hk : e.symm (Fin.natAdd (d * m₁) (finProdFinEquiv ib)) =
          finProdFinEquiv (ib.1, Fin.natAdd m₁ ib.2) := by
        change finProdFinEquiv (eSum.symm
          ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (finProdFinEquiv ib)))))) = _
        simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
        rfl
      rw [concatMonomialEmb_natAdd, renameMonomialEmb_apply, hb, hk, powMonomialEmb_apply]
      dsimp only
      rw [powMonomialEmb_apply, concatMonomialEmb_natAdd]
  have hsupp : ∀ (S₁ : Finset (Fin m₁ → ℤ)) (S₂ : Finset (Fin m₂ → ℤ)),
      (((Fintype.piFinset fun _ : Fin d ↦ S₁).map (powMonomialEmb d m₁)) ×ˢ
        ((Fintype.piFinset fun _ : Fin d ↦ S₂).map (powMonomialEmb d m₂))).map
          (concatMonomialEmb (d * m₁) (d * m₂)) =
      ((Fintype.piFinset fun _ : Fin d ↦ (S₁ ×ˢ S₂).map (concatMonomialEmb m₁ m₂)).map
        (powMonomialEmb d (m₁ + m₂))).map (renameMonomialEmb e) := by
    intro S₁ S₂
    ext w
    simp only [mem_map, mem_product, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩, rfl⟩
      exact ⟨_, ⟨fun i ↦ concatMonomialEmb m₁ m₂ (f i, g i),
        fun i ↦ ⟨(f i, g i), ⟨hf i, hg i⟩, rfl⟩, rfl⟩, (heq f g).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      choose fg hfg hhfg using hh
      have hh' : h = fun i ↦ concatMonomialEmb m₁ m₂ ((fg i).1, (fg i).2) :=
        funext fun i ↦ (hhfg i).symm
      rw [hh']
      exact ⟨⟨_, _⟩, ⟨⟨fun i ↦ (fg i).1, fun i ↦ (hfg i).1, rfl⟩,
        ⟨fun i ↦ (fg i).2, fun i ↦ (hfg i).2, rfl⟩⟩, heq _ _⟩
  exact Shape.ext (by simp [hsupp]) (by simp [hsupp]) (by simp [hsupp])

/-- **Lemma 2.10: Associativity of `SelectedProd.tprod` up to isomorphism**
(`MM-rewritten-updated.tex:941`, `lem:isomorphism`). -/
theorem SelectedProd.Iso.tprod_assoc (P Q R : SelectedProd) :
    ((P.tprod Q).tprod R).Iso (P.tprod (Q.tprod R)) :=
  SelectedProd.iso_iff.mpr
    ⟨Shape.Iso.tprod_assoc P.shape Q.shape R.shape, Nat.mul_assoc _ _ _, Nat.mul_assoc _ _ _,
      Nat.mul_assoc _ _ _⟩

/-- **Lemma 2.10: Commutativity of `SelectedProd.tprod` up to isomorphism**
(`MM-rewritten-updated.tex:942`, `lem:isomorphism`). -/
theorem SelectedProd.Iso.tprod_comm (P Q : SelectedProd) :
    (P.tprod Q).Iso (Q.tprod P) :=
  SelectedProd.iso_iff.mpr
    ⟨Shape.Iso.tprod_comm P.shape Q.shape, Nat.mul_comm _ _, Nat.mul_comm _ _, Nat.mul_comm _ _⟩

/-- **Lemma 2.10: Role exchange distributes over `SelectedProd.tprod` up to isomorphism**
(`MM-rewritten-updated.tex:943`, `lem:isomorphism`). -/
theorem SelectedProd.Iso.roleExchange_tprod (σ : Equiv.Perm (Fin 3)) (P Q : SelectedProd) :
    ((P.tprod Q).roleExchange σ).Iso ((P.roleExchange σ).tprod (Q.roleExchange σ)) := by
  have hd : ∀ i : Fin 3,
      dimAtRole (P.p * Q.p) (P.q * Q.q) (P.r * Q.r) i =
        dimAtRole P.p P.q P.r i * dimAtRole Q.p Q.q Q.r i := fun i ↦ by
    fin_cases i <;> rfl
  rw [SelectedProd.iso_iff]
  refine ⟨?_, hd (σ.symm 1), hd (σ.symm 2), hd (σ.symm 0)⟩
  change ((P.shape.tprod Q.shape).roleExchange σ).Iso
    ((P.shape.roleExchange σ).tprod (Q.shape.roleExchange σ))
  rw [Shape.roleExchange_tprod]; exact Shape.Iso.refl _

/-- **Lemma 2.10: Role exchange respects `SelectedProd.Iso`**
(`MM-rewritten-updated.tex:943`, `lem:isomorphism`). -/
theorem SelectedProd.Iso.roleExchange {P Q : SelectedProd} (h : P.Iso Q)
    (σ : Equiv.Perm (Fin 3)) : (P.roleExchange σ).Iso (Q.roleExchange σ) := by
  rw [SelectedProd.iso_iff] at h ⊢
  rcases h with ⟨hsh, hp, hq, hr⟩
  exact ⟨hsh.roleExchange σ, by simp [hp, hq, hr], by simp [hp, hq, hr], by simp [hp, hq, hr]⟩

/-- **Lemma 2.10: Tensor product respects `SelectedProd.Iso`**
(`MM-rewritten-updated.tex:944`, `lem:isomorphism`). -/
theorem SelectedProd.Iso.tprod {P₁ Q₁ P₂ Q₂ : SelectedProd} (h₁ : P₁.Iso Q₁) (h₂ : P₂.Iso Q₂) :
    (P₁.tprod P₂).Iso (Q₁.tprod Q₂) := by
  rw [SelectedProd.iso_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.tprod h₂.1, by simp only [SelectedProd.tprod_p, h₁.2.1, h₂.2.1],
    by simp only [SelectedProd.tprod_q, h₁.2.2.1, h₂.2.2.1],
    by simp only [SelectedProd.tprod_r, h₁.2.2.2, h₂.2.2.2]⟩

/-- Isomorphic selected products give tensor restrictions. -/
theorem SelectedProd.Iso.isRestriction {R : Type*} [CommSemiring R] {P Q : SelectedProd}
    (h : P.Iso Q) : Cslib.Tensor.IsRestriction (Q.toTensor R) (P.toTensor R) := by
  rw [SelectedProd.iso_iff] at h
  rcases h with ⟨hsh, hp, hq, hr⟩
  rw [Shape.iso_iff] at hsh
  rcases hsh with ⟨e, hQsh⟩
  rcases P with ⟨vP, shP, pP, qP, rP⟩
  rcases Q with ⟨vQ, shQ, pQ, qQ, rQ⟩
  dsimp only at e hQsh hp hq hr
  subst hQsh hp hq hr
  let mapLeg : ∀ (S : Finset (Fin vP → ℤ)) (S' : Finset (Fin vQ → ℤ)),
      S' = S.map (renameMonomialEmb e) → S ≃ S' := fun S S' hS' ↦
    (renameSuppEquiv e S).trans (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) hS'.symm))
  have hre : ((shP.rename e).withDims pP qP rP).toTensor R =
      Cslib.Tensor.reindex
        (Equiv.prodCongr (mapLeg _ _ (Shape.rename_leftSupp e shP)) (Equiv.refl _))
        (Equiv.prodCongr (mapLeg _ _ (Shape.rename_rightSupp e shP)) (Equiv.refl _))
        (Equiv.prodCongr (mapLeg _ _ (Shape.rename_outSupp e shP)) (Equiv.refl _))
        ((shP.withDims pP qP rP).toTensor R) := by
    funext ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩
    change ((shP.rename e).withDims pP qP rP).toTensor R (u, a) (v, b) (w, c) =
      ((shP.withDims pP qP rP).toTensor R)
        ((mapLeg _ _ (Shape.rename_leftSupp e shP)).symm u, a)
        ((mapLeg _ _ (Shape.rename_rightSupp e shP)).symm v, b)
        ((mapLeg _ _ (Shape.rename_outSupp e shP)).symm w, c)
    rw [SelectedProd.toTensor_eq, SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply,
      Cslib.Tensor.tprod_apply]
    refine congrArg₂ (· * ·) ?_ rfl
    refine ((shP.rename e).toTensor_apply R u v w).trans (Eq.trans ?_
      (shP.toTensor_apply R ((mapLeg _ _ (Shape.rename_leftSupp e shP)).symm u)
        ((mapLeg _ _ (Shape.rename_rightSupp e shP)).symm v)
        ((mapLeg _ _ (Shape.rename_outSupp e shP)).symm w)).symm)
    refine ite_one_zero_congr ?_
    have hL : ((mapLeg _ _ (Shape.rename_leftSupp e shP)).symm u).1 =
        renameMonomialEmb e.symm u.1 :=
      (renameSuppEquiv_symm_val _ _ _).trans
        (congrArg _ (cast_finset_symm_val (Shape.rename_leftSupp e shP).symm u))
    have hR : ((mapLeg _ _ (Shape.rename_rightSupp e shP)).symm v).1 =
        renameMonomialEmb e.symm v.1 :=
      (renameSuppEquiv_symm_val _ _ _).trans
        (congrArg _ (cast_finset_symm_val (Shape.rename_rightSupp e shP).symm v))
    have hO : ((mapLeg _ _ (Shape.rename_outSupp e shP)).symm w).1 =
        renameMonomialEmb e.symm w.1 :=
      (renameSuppEquiv_symm_val _ _ _).trans
        (congrArg _ (cast_finset_symm_val (Shape.rename_outSupp e shP).symm w))
    let u₀ : Fin vQ → ℤ := u.1; let v₀ : Fin vQ → ℤ := v.1; let w₀ : Fin vQ → ℤ := w.1
    refine Iff.trans ?_ (iff_of_eq (congrArg₂ (· = ·) (congrArg₂ (· + ·) hL hR) hO)).symm
    change u₀ + v₀ = w₀ ↔ renameMonomialEmb e.symm u₀ + renameMonomialEmb e.symm v₀ =
      renameMonomialEmb e.symm w₀
    rw [← renameMonomialEmb_add, EmbeddingLike.apply_eq_iff_eq]
  exact hre ▸ Cslib.Tensor.isRestriction_reindex _ _ _ _

/-- **Lemma 2.10: Replacing targets and sources by isomorphic selected products preserves exact
PPs** (`MM-rewritten-updated.tex:947`, `lem:isomorphism`). -/
theorem HasExactPP.congr_iso {K : Type*} [CommRing K] {m n : ℕ}
    {T T' : Fin m → SelectedProd} {S S' : Fin n → SelectedProd}
    (hT : ∀ i, (T i).Iso (T' i)) (hS : ∀ j, (S j).Iso (S' j))
    (h : HasExactPP K T S) : HasExactPP K T' S' := by
  rw [hasExactPP_iff_isRestriction] at h ⊢
  exact (isRestriction_familyTensor_of_forall fun i ↦ (hT i).isRestriction).trans
    (h.trans (isRestriction_familyTensor_of_forall fun j ↦ (hS j).symm.isRestriction))

/-- **Lemma 2.10: Replacing targets and sources by isomorphic selected products preserves
modulo-`ε` PPs** (`MM-rewritten-updated.tex:947`, `lem:isomorphism`). -/
theorem HasModEpsPP.congr_iso {K : Type*} [CommRing K] {m n : ℕ}
    {T T' : Fin m → SelectedProd} {S S' : Fin n → SelectedProd}
    (hT : ∀ i, (T i).Iso (T' i)) (hS : ∀ j, (S j).Iso (S' j))
    (h : HasModEpsPP K T S) : HasModEpsPP K T' S' := by
  rw [hasModEpsPP_iff_exists_isDegen] at h ⊢
  rcases h with ⟨k, hk⟩
  exact ⟨k, ((isRestriction_familyTensor_of_forall fun i ↦ (hT i).isRestriction).trans_isDegen
    hk).trans_isRestriction (isRestriction_familyTensor_of_forall fun j ↦
      (hS j).symm.isRestriction)⟩

/-- Replacing targets and sources by isomorphic ones preserves compression rate
(`MM-rewritten-updated.tex:946`, Lemma 2.10). -/
theorem compressionRate_congr_iso {m n : ℕ} {T T' : Fin m → SelectedProd}
    {S S' : Fin n → SelectedProd} (hT : ∀ i, (T i).Iso (T' i)) (hS : ∀ j, (S j).Iso (S' j)) :
    compressionRate T' S' = compressionRate T S := by
  simp only [compressionRate_eq, totalEffort_eq, fun i ↦ ((hT i).effort_eq).symm,
    fun j ↦ ((hS j).effort_eq).symm]

/-- Rename the variables of a selected product along `e : Fin P.numVars ≃ Fin v'`. -/
@[expose, simps]
def SelectedProd.rename (P : SelectedProd) {v' : ℕ} (e : Fin P.numVars ≃ Fin v') :
    SelectedProd where
  numVars := v'
  shape := P.shape.rename e
  p := P.p
  q := P.q
  r := P.r

/-- Common variable renaming `e : Fin v ≃ Fin v'` applied to a `SameLeftWitness`
(`MM-rewritten-updated.tex:949`, Lemma 2.10). -/
theorem SameLeftWitness.rename {v v' p q m : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T) (e : Fin v ≃ Fin v') :
    SameLeftWitness v' (I.map (renameMonomialEmb e)) p q
      (fun i ↦ (T i).rename ((finCongr (hT.numVars_eq i)).trans e)) where
  numVars_eq _ := rfl
  leftSupp_eq i := by
    suffices ∀ (A : SelectedProd) (hv : A.numVars = v) (hI : A.shape.leftSupp = hv.symm ▸ I),
        (A.shape.rename ((finCongr hv).trans e)).leftSupp = I.map (renameMonomialEmb e) from
      this (T i) (hT.numVars_eq i) (hT.leftSupp_eq i)
    rintro ⟨vA, ⟨IA, JA, KA⟩, pA, qA, rA⟩ hv hI
    dsimp only at hv ⊢
    subst hv
    dsimp only at hI
    subst hI
    exact Shape.rename_leftSupp e _
  p_eq i := hT.p_eq i
  q_eq i := hT.q_eq i

private theorem reindex_rename_slTensor (R : Type*) [CommSemiring R] {v v' p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (e : Fin v ≃ Fin v') :
    let ei := fun i ↦ (finCongr (hT.numVars_eq i)).trans e
    Cslib.Tensor.reindex
      (Equiv.prodCongr (renameSuppEquiv e I) (Equiv.refl _))
      (Equiv.sigmaCongrRight fun i ↦
        Equiv.prodCongr
          ((renameSuppEquiv (ei i) (T i).shape.rightSupp).trans
            (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
              (Shape.rename_rightSupp (ei i) (T i).shape).symm)))
          (Equiv.refl _))
      (Equiv.sigmaCongrRight fun i ↦
        Equiv.prodCongr
          ((renameSuppEquiv (ei i) (T i).shape.outSupp).trans
            (Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
              (Shape.rename_outSupp (ei i) (T i).shape).symm)))
          (Equiv.refl _))
      (hT.slTensor R) = (hT.rename e).slTensor R := by
  intro ei
  funext ⟨u, a⟩ ⟨i₂, y, b⟩ ⟨i₃, z, c⟩
  let u' : I := (renameSuppEquiv e I).symm u
  let y' : (T i₂).shape.rightSupp := (renameSuppEquiv (ei i₂) (T i₂).shape.rightSupp).symm
    ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
      (Shape.rename_rightSupp (ei i₂) (T i₂).shape).symm)).symm y)
  let z' : (T i₃).shape.outSupp := (renameSuppEquiv (ei i₃) (T i₃).shape.outSupp).symm
    ((Equiv.cast (congrArg (fun S : Finset _ ↦ (S : Type _))
      (Shape.rename_outSupp (ei i₃) (T i₃).shape).symm)).symm z)
  change hT.slTensor R (u', a) ⟨i₂, y', b⟩ ⟨i₃, z', c⟩ =
    (hT.rename e).slTensor R (u, a) ⟨i₂, y, b⟩ ⟨i₃, z, c⟩
  by_cases h : i₂ = i₃
  · subst h
    rw [hT.slTensor_apply_same R, (hT.rename e).slTensor_apply_same R (u, a) i₂ (y, b) (z, c),
      hT.toTensor_leftIdxEquiv_symm R,
      (hT.rename e).toTensor_leftIdxEquiv_symm R i₂ (u, a) (y, b) (z, c)]
    have hu' : u'.1 = renameMonomialEmb e.symm u.1 := renameSuppEquiv_symm_val e I u
    have hy' : y'.1 = renameMonomialEmb (ei i₂).symm y.1 :=
      (renameSuppEquiv_symm_val _ _ _).trans (congrArg _
        (cast_finset_symm_val (Shape.rename_rightSupp (ei i₂) (T i₂).shape).symm y))
    have hz' : z'.1 = renameMonomialEmb (ei i₂).symm z.1 :=
      (renameSuppEquiv_symm_val _ _ _).trans (congrArg _
        (cast_finset_symm_val (Shape.rename_outSupp (ei i₂) (T i₂).shape).symm z))
    have hu : (fun k ↦ u'.1 (Fin.cast (hT.numVars_eq i₂) k)) =
        renameMonomialEmb (ei i₂).symm u.1 := by
      rw [hu']; funext k; simp [ei]
    have hmon : (renameMonomialEmb (ei i₂).symm u.1 + renameMonomialEmb (ei i₂).symm y.1 =
        renameMonomialEmb (ei i₂).symm z.1) ↔ (u.1 + y.1 = z.1) := by
      rw [← renameMonomialEmb_add, EmbeddingLike.apply_eq_iff_eq]
    refine congrArg₂ (· * ·) (if_congr ?_ rfl rfl) rfl
    change (fun k ↦ u'.1 (Fin.cast (hT.numVars_eq i₂) k)) + y'.1 = z'.1 ↔ u.1 + y.1 = z.1
    rw [hu, hy', hz', hmon]
  · rw [hT.slTensor_apply_of_ne R _ h, (hT.rename e).slTensor_apply_of_ne R _ h (y, b) (z, c)]

/-- **Lemma 2.10: Common variable renaming preserves exact SL-PPs**
(`MM-rewritten-updated.tex:949`, `lem:isomorphism`). -/
theorem HasExactSLPP.rename {K : Type*} [CommRing K] {v v' p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (e : Fin v ≃ Fin v') (h : HasExactSLPP K hT hS) :
    HasExactSLPP K (hT.rename e) (hS.rename e) := by
  classical
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at h ⊢
  rw [← reindex_rename_slTensor K hT e, ← reindex_rename_slTensor K hS e]
  exact isSLDegen_id_reindex_all _ _ _ _ _ h

/-- **Lemma 2.10: Common variable renaming preserves modulo-`ε` SL-PPs**
(`MM-rewritten-updated.tex:949`, `lem:isomorphism`). -/
theorem HasModEpsSLPP.rename {K : Type*} [CommRing K] {v v' p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (e : Fin v ≃ Fin v') (h : HasModEpsSLPP K hT hS) :
    HasModEpsSLPP K (hT.rename e) (hS.rename e) := by
  classical
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm] at h ⊢
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← reindex_rename_slTensor K hT e, ← reindex_rename_slTensor K hS e]
  exact isSLDegen_id_reindex_all _ _ _ _ _ hk

attribute [nolint defsWithUnderscore] SelectedProd.rename tprodFamily tprodLegEquiv

end Papers.arxiv_2610_28627
