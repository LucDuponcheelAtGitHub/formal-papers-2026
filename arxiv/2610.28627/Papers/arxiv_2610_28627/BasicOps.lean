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

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_28627.PackingBridge
import Batteries.Tactic.Lint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effort Identities, Evaluation Bound, Bini's Conversion, Elementary Operations, and Composition

Formalizes effort properties (eqs. (4)–(5)), Lemma 2.3 (`lem:evaluation`), Lemma 2.4 (`lem:bini`),
Observation 2.5 (`obs:elementary`), and Lemma 2.9 (`lem:composition`) from Section 2.2 of Rafael
Pass, *"Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of
$\omega \le 9/4$"* (`arXiv:2610.28627v2`, `MM-rewritten-updated.tex:814–852,919–926`), under
standard Lean axioms, building on `CslibFrontier.Foundations.LinearAlgebra.Tensor.{Basic,
Degeneration,Polynomial}`.

## Main definitions

* `Papers.arxiv_2610_28627.invSuppEquiv`, `renameSuppEquiv`, `tprodSuppEquiv`, `tpowSuppEquiv`:
  Canonical equivalences on inverted, renamed, tensored, and tensor-power monomial supports.
* `Papers.arxiv_2610_28627.repeatFamily`: `k`-fold repetition of a family of selected products
  (`MM-rewritten-updated.tex:849`, Observation 2.5).

## Main results

* `Papers.arxiv_2610_28627.Shape.effort_tprod`, `SelectedProd.effort_tprod`,
  `Shape.effort_tpow`, `Shape.effort_roleExchange`, `SelectedProd.effort_roleExchange`,
  `Shape.effort_fullShape`, `Shape.effort_midShape`: Effort multiplicativity, role-exchange
  invariance, and univariate full/middle product effort (`a + b - 1`).
* `Papers.arxiv_2610_28627.hasRationalBilinearAlgo_effort`: **Lemma 2.3** (`lem:evaluation`).
* `Papers.arxiv_2610_28627.bini_approx_to_exact`: **Lemma 2.4** (`lem:bini`).
* `Papers.arxiv_2610_28627.HasExactPP.padSource`, `HasModEpsPP.padSource`,
  `HasExactPP.deleteTargets`, `HasModEpsPP.deleteTargets`, `HasExactSLPP.deleteTargets`,
  `HasModEpsSLPP.deleteTargets`, `HasExactPP.addUnusedSources`, `HasModEpsPP.addUnusedSources`,
  `HasExactSLPP.addUnusedSources`, `HasModEpsSLPP.addUnusedSources`, `HasExactPP.repeat`,
  `HasModEpsPP.repeat`, `compressionRate_repeatFamily`: **Observation 2.5** (`obs:elementary`).
* `Papers.arxiv_2610_28627.HasExactPP.comp`, `HasModEpsPP.comp`, `compressionRate_comp`:
  **Lemma 2.9** (`lem:composition`).
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

/-! ### Generator Induction on `S_3` and Monomial Support Equivalences -/

/-- Induction on `S_3 = Equiv.Perm (Fin 3)` via the two adjacent transpositions `(12)` and `(23)`.
-/
theorem perm_fin3_ind {P : Equiv.Perm (Fin 3) → Prop} (h1 : P 1)
    (h12 : ∀ σ, P σ → P (Equiv.swap 0 1 * σ))
    (h23 : ∀ σ, P σ → P (Equiv.swap 1 2 * σ)) (σ : Equiv.Perm (Fin 3)) : P σ := by
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 * 1 ∨ σ = Equiv.swap 1 2 * 1 ∨
      σ = Equiv.swap 0 1 * (Equiv.swap 1 2 * 1) ∨
      σ = Equiv.swap 1 2 * (Equiv.swap 0 1 * 1) ∨
      σ = Equiv.swap 0 1 * (Equiv.swap 1 2 * (Equiv.swap 0 1 * 1)) := by
    revert σ
    decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h12 _ h1
  · exact h23 _ h1
  · exact h12 _ (h23 _ h1)
  · exact h23 _ (h12 _ h1)
  · exact h12 _ (h23 _ (h12 _ h1))

/-- Equivalence `S ≃ invSupp S` via monomial negation `u ↦ -u`. -/
def invSuppEquiv {m : ℕ} (S : Finset (Fin m → ℤ)) : S ≃ invSupp S where
  toFun u := ⟨-u.1, by simp [u.2]⟩
  invFun v := ⟨-v.1, mem_invSupp.mp v.2⟩
  left_inv u := Subtype.ext (neg_neg u.1)
  right_inv v := Subtype.ext (neg_neg v.1)

@[simp]
theorem invSuppEquiv_symm_val {m : ℕ} (S : Finset (Fin m → ℤ)) (v : invSupp S) :
    ((invSuppEquiv S).symm v).1 = -v.1 := by rfl

/-- Equivalence `S ≃ S.map (renameMonomialEmb e)` induced by a variable bijection `e`. -/
def renameSuppEquiv {m m' : ℕ} (e : Fin m ≃ Fin m') (S : Finset (Fin m → ℤ)) :
    S ≃ S.map (renameMonomialEmb e) where
  toFun u := ⟨renameMonomialEmb e u.1, mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨renameMonomialEmb e.symm v.1, by
    rcases mem_map.mp v.2 with ⟨u, hu, hvu⟩
    have heq : renameMonomialEmb e.symm v.1 = u := by
      rw [← hvu]; funext i; simp
    rwa [heq]⟩
  left_inv u := Subtype.ext (funext fun i ↦ by simp)
  right_inv v := Subtype.ext (funext fun k ↦ by simp)

@[simp]
theorem renameSuppEquiv_symm_val {m m' : ℕ} (e : Fin m ≃ Fin m') (S : Finset (Fin m → ℤ))
    (v : S.map (renameMonomialEmb e)) :
    ((renameSuppEquiv e S).symm v).1 = renameMonomialEmb e.symm v.1 := by rfl

/-- Equivalence `S × S' ≃ (S ×ˢ S').map (concatMonomialEmb m m')`. -/
def tprodSuppEquiv {m m' : ℕ} (S : Finset (Fin m → ℤ)) (S' : Finset (Fin m' → ℤ)) :
    (S × S') ≃ (S ×ˢ S').map (concatMonomialEmb m m') where
  toFun p := ⟨concatMonomialEmb m m' (p.1.1, p.2.1),
    mem_map.mpr ⟨(p.1.1, p.2.1), mem_product.mpr ⟨p.1.2, p.2.2⟩, rfl⟩⟩
  invFun w :=
    let u : Fin m → ℤ := fun i ↦ w.1 (Fin.castAdd m' i)
    let v : Fin m' → ℤ := fun j ↦ w.1 (Fin.natAdd m j)
    have hw : (u, v) ∈ S ×ˢ S' := by
      rcases mem_map.mp w.2 with ⟨⟨u₀, v₀⟩, huv, hEq⟩
      have hu : u = u₀ := funext fun i ↦ by
        change w.1 (Fin.castAdd m' i) = u₀ i
        rw [← hEq, concatMonomialEmb_castAdd]
      have hv : v = v₀ := funext fun j ↦ by
        change w.1 (Fin.natAdd m j) = v₀ j
        rw [← hEq, concatMonomialEmb_natAdd]
      rwa [hu, hv]
    (⟨u, (mem_product.mp hw).1⟩, ⟨v, (mem_product.mp hw).2⟩)
  left_inv p := by
    ext i
    · exact concatMonomialEmb_castAdd (p.1.1, p.2.1) i
    · exact concatMonomialEmb_natAdd (p.1.1, p.2.1) i
  right_inv w := Subtype.ext (funext fun k ↦
    Fin.addCases (fun i ↦ concatMonomialEmb_castAdd _ i) (fun j ↦ concatMonomialEmb_natAdd _ j) k)

@[simp]
theorem tprodSuppEquiv_apply_val {m m' : ℕ} (S : Finset (Fin m → ℤ)) (S' : Finset (Fin m' → ℤ))
    (p : S × S') :
    (tprodSuppEquiv S S' p).1 = concatMonomialEmb m m' (p.1.1, p.2.1) := by rfl

/-- Equivalence `(Fin d → S) ≃ (Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)`. -/
def tpowSuppEquiv (d : ℕ) {m : ℕ} (S : Finset (Fin m → ℤ)) :
    (Fin d → S) ≃ (Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m) where
  toFun f := ⟨powMonomialEmb d m (fun i ↦ (f i).1),
    mem_map.mpr ⟨fun i ↦ (f i).1, Fintype.mem_piFinset.mpr fun i ↦ (f i).2, rfl⟩⟩
  invFun w := fun i ↦ ⟨fun j ↦ w.1 (finProdFinEquiv (i, j)), by
    rcases mem_map.mp w.2 with ⟨g, hg, hgw⟩
    have hgi : (fun j ↦ w.1 (finProdFinEquiv (i, j))) = g i := funext fun j ↦ by
      rw [← hgw, powMonomialEmb_apply]
    rw [hgi]
    exact Fintype.mem_piFinset.mp hg i⟩
  left_inv f := funext fun i ↦ Subtype.ext (funext fun j ↦ powMonomialEmb_apply d m _ i j)
  right_inv w := Subtype.ext (funext fun k ↦ by
    dsimp only
    have hk : k = finProdFinEquiv (finProdFinEquiv.symm k) :=
      (finProdFinEquiv.apply_symm_apply k).symm
    conv_lhs => rw [hk, powMonomialEmb_apply]
    exact congrArg w.1 hk.symm)

@[simp]
theorem tpowSuppEquiv_apply_val (d : ℕ) {m : ℕ} (S : Finset (Fin m → ℤ)) (f : Fin d → S) :
    (tpowSuppEquiv d S f).1 = powMonomialEmb d m (fun i ↦ (f i).1) := by rfl

/-! ### Effort Formulas: Invariance, Multiplicativity, and Standard Shapes -/

/-- Range length is invariant under monomial negation `invSupp`. -/
theorem suppRangeLen_invSupp {m : ℕ} (S : Finset (Fin m → ℤ)) (hS : S.Nonempty)
    (hS' : (invSupp S).Nonempty) (k : Fin m) :
    suppRangeLen (invSupp S) hS' k = suppRangeLen S hS k := by
  simp only [suppRangeLen_eq]
  let A := S.image fun u ↦ u k
  let B := (invSupp S).image fun u ↦ u k
  have hA : A.Nonempty := hS.image _
  have hB : B.Nonempty := hS'.image _
  have hmem : ∀ z : ℤ, z ∈ B ↔ -z ∈ A := fun z ↦ by
    simp only [A, B, mem_image, mem_invSupp]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, hu, rfl⟩
    · rintro ⟨u, hu, huz⟩
      exact ⟨-u, by simpa using hu, by simp; omega⟩
  have hmax : B.max' hB = -A.min' hA := by
    apply le_antisymm
    · refine Finset.max'_le B hB (-A.min' hA) fun z hz ↦ ?_
      have := Finset.min'_le A (-z) ((hmem z).mp hz)
      omega
    · refine Finset.le_max' B (-A.min' hA) ((hmem _).mpr ?_)
      rw [neg_neg]
      exact Finset.min'_mem A hA
  have hmin : B.min' hB = -A.max' hA := by
    apply le_antisymm
    · refine Finset.min'_le B (-A.max' hA) ((hmem _).mpr ?_)
      rw [neg_neg]
      exact Finset.max'_mem A hA
    · refine Finset.le_min' B hB (-A.max' hA) fun z hz ↦ ?_
      have := Finset.le_max' A (-z) ((hmem z).mp hz)
      omega
  change (B.max' hB - B.min' hB + 1).toNat = (A.max' hA - A.min' hA + 1).toNat
  rw [hmax, hmin]
  omega

/-- Range length transforms by index composition under variable renaming. -/
theorem suppRangeLen_rename {m m' : ℕ} (e : Fin m ≃ Fin m') (S : Finset (Fin m → ℤ))
    (hS : S.Nonempty) (hS' : (S.map (renameMonomialEmb e)).Nonempty) (k : Fin m') :
    suppRangeLen (S.map (renameMonomialEmb e)) hS' k = suppRangeLen S hS (e.symm k) := by
  have himg : ((S.map (renameMonomialEmb e)).image fun u ↦ u k) =
      S.image fun u ↦ u (e.symm k) := by
    ext z
    simp [mem_image]
  simp only [suppRangeLen_eq, himg]

/-- Range length on the left variable block of a tensor-product support. -/
theorem suppRangeLen_tprod_castAdd {m m' : ℕ} (S : Finset (Fin m → ℤ)) (S' : Finset (Fin m' → ℤ))
    (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hP : ((S ×ˢ S').map (concatMonomialEmb m m')).Nonempty) (i : Fin m) :
    suppRangeLen ((S ×ˢ S').map (concatMonomialEmb m m')) hP (Fin.castAdd m' i) =
      suppRangeLen S hS i := by
  have himg : (((S ×ˢ S').map (concatMonomialEmb m m')).image fun w ↦ w (Fin.castAdd m' i)) =
      S.image fun u ↦ u i := by
    rcases hS' with ⟨v₀, hv₀⟩
    ext z
    simp only [mem_image, mem_map, mem_product]
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, (concatMonomialEmb_castAdd (u, v) i).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩, concatMonomialEmb_castAdd (u, v₀) i⟩
  simp only [suppRangeLen_eq, himg]

/-- Range length on the right variable block of a tensor-product support. -/
theorem suppRangeLen_tprod_natAdd {m m' : ℕ} (S : Finset (Fin m → ℤ)) (S' : Finset (Fin m' → ℤ))
    (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hP : ((S ×ˢ S').map (concatMonomialEmb m m')).Nonempty) (j : Fin m') :
    suppRangeLen ((S ×ˢ S').map (concatMonomialEmb m m')) hP (Fin.natAdd m j) =
      suppRangeLen S' hS' j := by
  have himg : (((S ×ˢ S').map (concatMonomialEmb m m')).image fun w ↦ w (Fin.natAdd m j)) =
      S'.image fun v ↦ v j := by
    rcases hS with ⟨u₀, hu₀⟩
    ext z
    simp only [mem_image, mem_map, mem_product]
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩, rfl⟩
      exact ⟨v, hv, (concatMonomialEmb_natAdd (u, v) j).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨(u₀, v), ⟨hu₀, hv⟩, rfl⟩, concatMonomialEmb_natAdd (u₀, v) j⟩
  simp only [suppRangeLen_eq, himg]

/-- Effort of a shape is invariant under variable renaming (`MM-rewritten-updated.tex:946`,
Lemma 2.10). -/
theorem Shape.effort_rename {m m' : ℕ} (e : Fin m ≃ Fin m') (P : Shape m) :
    (P.rename e).effort = P.effort := by
  by_cases h : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty
  · have h' : (P.rename e).leftSupp.Nonempty ∧ (P.rename e).rightSupp.Nonempty ∧
        (P.rename e).outSupp.Nonempty := by
      simpa only [Shape.rename_leftSupp, Shape.rename_rightSupp, Shape.rename_outSupp,
        map_nonempty] using h
    rw [Shape.effort_of_nonempty h', Shape.effort_of_nonempty h]
    refine Fintype.prod_equiv e.symm _ _ fun k ↦ ?_
    have hL := suppRangeLen_rename e P.leftSupp h.1 (by simpa using h'.1) k
    have hR := suppRangeLen_rename e P.rightSupp h.2.1 (by simpa using h'.2.1) k
    have hO := suppRangeLen_rename e P.outSupp h.2.2 (by simpa using h'.2.2) k
    simp only [Shape.rename_leftSupp, Shape.rename_rightSupp, Shape.rename_outSupp, hL, hR, hO]
  · have h' : ¬((P.rename e).leftSupp.Nonempty ∧ (P.rename e).rightSupp.Nonempty ∧
        (P.rename e).outSupp.Nonempty) := by
      simpa only [Shape.rename_leftSupp, Shape.rename_rightSupp, Shape.rename_outSupp,
        map_nonempty] using h
    rw [Shape.effort_of_not_nonempty h', Shape.effort_of_not_nonempty h]

/-- Isomorphic shapes have the same effort (`MM-rewritten-updated.tex:946`, Lemma 2.10). -/
theorem Shape.Iso.effort_eq {m m' : ℕ} {P : Shape m} {Q : Shape m'} (h : P.Iso Q) :
    P.effort = Q.effort := by
  rw [Shape.iso_iff] at h
  rcases h with ⟨e, rfl⟩
  exact (P.effort_rename e).symm

/-- Isomorphic selected products have the same effort (`MM-rewritten-updated.tex:946`,
Lemma 2.10). -/
theorem SelectedProd.Iso.effort_eq {P Q : SelectedProd} (h : P.Iso Q) : P.effort = Q.effort := by
  rw [SelectedProd.iso_iff] at h
  rcases h with ⟨hsh, hp, hq, hr⟩
  simp [hp, hq, hr, hsh.effort_eq]

/-- **Effort multiplicativity for shapes** (`MM-rewritten-updated.tex:873`, eq. (5)):
`eff(P ⊗ Q) = eff(P) · eff(Q)`. -/
theorem Shape.effort_tprod {m m' : ℕ} (P : Shape m) (Q : Shape m') :
    (P.tprod Q).effort = P.effort * Q.effort := by
  by_cases hP : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty
  · by_cases hQ : Q.leftSupp.Nonempty ∧ Q.rightSupp.Nonempty ∧ Q.outSupp.Nonempty
    · have hPQ : (P.tprod Q).leftSupp.Nonempty ∧ (P.tprod Q).rightSupp.Nonempty ∧
          (P.tprod Q).outSupp.Nonempty := by
        simp only [Shape.tprod_leftSupp, Shape.tprod_rightSupp, Shape.tprod_outSupp, map_nonempty]
        exact ⟨hP.1.product hQ.1, hP.2.1.product hQ.2.1, hP.2.2.product hQ.2.2⟩
      rw [Shape.effort_of_nonempty hPQ, Shape.effort_of_nonempty hP, Shape.effort_of_nonempty hQ,
        Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hL := suppRangeLen_tprod_castAdd P.leftSupp Q.leftSupp hP.1 hQ.1
          (by simpa using hPQ.1) i
        have hR := suppRangeLen_tprod_castAdd P.rightSupp Q.rightSupp hP.2.1 hQ.2.1
          (by simpa using hPQ.2.1) i
        have hO := suppRangeLen_tprod_castAdd P.outSupp Q.outSupp hP.2.2 hQ.2.2
          (by simpa using hPQ.2.2) i
        simp only [Shape.tprod_leftSupp, Shape.tprod_rightSupp, Shape.tprod_outSupp, hL, hR, hO]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hL := suppRangeLen_tprod_natAdd P.leftSupp Q.leftSupp hP.1 hQ.1
          (by simpa using hPQ.1) j
        have hR := suppRangeLen_tprod_natAdd P.rightSupp Q.rightSupp hP.2.1 hQ.2.1
          (by simpa using hPQ.2.1) j
        have hO := suppRangeLen_tprod_natAdd P.outSupp Q.outSupp hP.2.2 hQ.2.2
          (by simpa using hPQ.2.2) j
        simp only [Shape.tprod_leftSupp, Shape.tprod_rightSupp, Shape.tprod_outSupp, hL, hR, hO]
    · have hPQ : ¬((P.tprod Q).leftSupp.Nonempty ∧ (P.tprod Q).rightSupp.Nonempty ∧
          (P.tprod Q).outSupp.Nonempty) := by
        simp only [Shape.tprod_leftSupp, Shape.tprod_rightSupp, Shape.tprod_outSupp, map_nonempty]
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
        exact hQ ⟨⟨a.2, (mem_product.mp ha).2⟩, ⟨b.2, (mem_product.mp hb).2⟩,
          ⟨c.2, (mem_product.mp hc).2⟩⟩
      rw [Shape.effort_of_not_nonempty hPQ, Shape.effort_of_not_nonempty hQ, mul_zero]
  · have hPQ : ¬((P.tprod Q).leftSupp.Nonempty ∧ (P.tprod Q).rightSupp.Nonempty ∧
        (P.tprod Q).outSupp.Nonempty) := by
      simp only [Shape.tprod_leftSupp, Shape.tprod_rightSupp, Shape.tprod_outSupp, map_nonempty]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      exact hP ⟨⟨a.1, (mem_product.mp ha).1⟩, ⟨b.1, (mem_product.mp hb).1⟩,
        ⟨c.1, (mem_product.mp hc).1⟩⟩
    rw [Shape.effort_of_not_nonempty hPQ, Shape.effort_of_not_nonempty hP, zero_mul]

/-- **Effort multiplicativity for selected products** (`MM-rewritten-updated.tex:873`, eq. (5)):
`eff(P ⊗ P') = eff(P) · eff(P')`. -/
theorem SelectedProd.effort_tprod (P P' : SelectedProd) :
    (P.tprod P').effort = P.effort * P'.effort := by
  rw [SelectedProd.effort_eq, SelectedProd.effort_eq, SelectedProd.effort_eq]
  change (P.p * P'.p) * (P.q * P'.q) * (P.r * P'.r) * (P.shape.tprod P'.shape).effort = _
  rw [Shape.effort_tprod]
  ring

/-- **Effort of a tensor power of a shape**: `eff(P^{⊗ d}) = eff(P)^d`. -/
theorem Shape.effort_tpow (d : ℕ) {m : ℕ} (P : Shape m) :
    (P.tpow d).effort = P.effort ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (P.tpow 0).leftSupp.Nonempty ∧ (P.tpow 0).rightSupp.Nonempty ∧
        (P.tpow 0).outSupp.Nonempty := by
      simp only [Shape.tpow_leftSupp, Shape.tpow_rightSupp, Shape.tpow_outSupp, map_nonempty]
      refine ⟨⟨Fin.elim0, Fintype.mem_piFinset.mpr fun i ↦ i.elim0⟩,
        ⟨Fin.elim0, Fintype.mem_piFinset.mpr fun i ↦ i.elim0⟩,
        ⟨Fin.elim0, Fintype.mem_piFinset.mpr fun i ↦ i.elim0⟩⟩
    rw [Shape.effort_of_nonempty h0, pow_zero]
    exact Finset.prod_eq_one fun k _ ↦ (Nat.not_lt_zero k.1 (by simpa using k.2)).elim
  · by_cases hP : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty
    · have hPd : (P.tpow d).leftSupp.Nonempty ∧ (P.tpow d).rightSupp.Nonempty ∧
          (P.tpow d).outSupp.Nonempty := by
        rcases hP with ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
        simp only [Shape.tpow_leftSupp, Shape.tpow_rightSupp, Shape.tpow_outSupp, map_nonempty]
        exact ⟨⟨fun _ ↦ u, Fintype.mem_piFinset.mpr fun _ ↦ hu⟩,
          ⟨fun _ ↦ v, Fintype.mem_piFinset.mpr fun _ ↦ hv⟩,
          ⟨fun _ ↦ w, Fintype.mem_piFinset.mpr fun _ ↦ hw⟩⟩
      have hlen : ∀ (S : Finset (Fin m → ℤ)) (hS : S.Nonempty)
          (hSd : ((Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)).Nonempty)
          (i : Fin d) (j : Fin m),
          suppRangeLen ((Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)) hSd
            (finProdFinEquiv (i, j)) = suppRangeLen S hS j := by
        intro S hS hSd i j
        have himg : ((((Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d m)).image
            fun w ↦ w (finProdFinEquiv (i, j)))) = S.image fun u ↦ u j := by
          rcases hS with ⟨s₀, hs₀⟩
          ext z
          simp only [mem_image, mem_map, Fintype.mem_piFinset]
          constructor
          · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
            exact ⟨f i, hf i, (powMonomialEmb_apply d m f i j).symm⟩
          · rintro ⟨u, hu, rfl⟩
            let f : Fin d → Fin m → ℤ := fun i' ↦ if i' = i then u else s₀
            refine ⟨_, ⟨f, fun i' ↦ by by_cases h : i' = i <;> simp [f, h, hu, hs₀], rfl⟩, ?_⟩
            simp [f]
        simp only [suppRangeLen_eq, himg]
      rw [Shape.effort_of_nonempty hPd, Shape.effort_of_nonempty hP,
        ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
      have hrow : ∀ i : Fin d, (∏ j : Fin m,
          min (min (suppRangeLen (P.tpow d).leftSupp hPd.1 (finProdFinEquiv (i, j)) +
              suppRangeLen (P.tpow d).rightSupp hPd.2.1 (finProdFinEquiv (i, j)) - 1)
            (suppRangeLen (P.tpow d).leftSupp hPd.1 (finProdFinEquiv (i, j)) +
              suppRangeLen (P.tpow d).outSupp hPd.2.2 (finProdFinEquiv (i, j)) - 1))
            (suppRangeLen (P.tpow d).rightSupp hPd.2.1 (finProdFinEquiv (i, j)) +
              suppRangeLen (P.tpow d).outSupp hPd.2.2 (finProdFinEquiv (i, j)) - 1)) =
          ∏ j : Fin m,
          min (min (suppRangeLen P.leftSupp hP.1 j + suppRangeLen P.rightSupp hP.2.1 j - 1)
            (suppRangeLen P.leftSupp hP.1 j + suppRangeLen P.outSupp hP.2.2 j - 1))
            (suppRangeLen P.rightSupp hP.2.1 j + suppRangeLen P.outSupp hP.2.2 j - 1) := by
        intro i
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hL := hlen P.leftSupp hP.1 (by simpa using hPd.1) i j
        have hR := hlen P.rightSupp hP.2.1 (by simpa using hPd.2.1) i j
        have hO := hlen P.outSupp hP.2.2 (by simpa using hPd.2.2) i j
        simp only [Shape.tpow_leftSupp, Shape.tpow_rightSupp, Shape.tpow_outSupp, hL, hR, hO]
      simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · let i₀ : Fin d := ⟨0, hd⟩
      have hPd : ¬((P.tpow d).leftSupp.Nonempty ∧ (P.tpow d).rightSupp.Nonempty ∧
          (P.tpow d).outSupp.Nonempty) := by
        simp only [Shape.tpow_leftSupp, Shape.tpow_rightSupp, Shape.tpow_outSupp, map_nonempty]
        rintro ⟨⟨fL, hfL⟩, ⟨fR, hfR⟩, ⟨fO, hfO⟩⟩
        exact hP ⟨⟨fL i₀, Fintype.mem_piFinset.mp hfL i₀⟩,
          ⟨fR i₀, Fintype.mem_piFinset.mp hfR i₀⟩,
          ⟨fO i₀, Fintype.mem_piFinset.mp hfO i₀⟩⟩
      rw [Shape.effort_of_not_nonempty hPd, Shape.effort_of_not_nonempty hP, zero_pow hd.ne']

/-- **Effort invariance under role exchanges on shapes** (`MM-rewritten-updated.tex:902`,
Lemma 2.8): `eff(P^σ) = eff(P)` for every `σ ∈ S_3`. -/
theorem Shape.effort_roleExchange {m : ℕ} (σ : Equiv.Perm (Fin 3)) (P : Shape m) :
    (P.roleExchange σ).effort = P.effort := by
  have h12 : ∀ Q : Shape m, (Q.roleExchange (Equiv.swap 0 1)).effort = Q.effort := fun Q ↦ by
    have hL : (Q.roleExchange (Equiv.swap 0 1)).leftSupp = Q.rightSupp := Q.swap12_leftSupp
    have hR : (Q.roleExchange (Equiv.swap 0 1)).rightSupp = Q.leftSupp := Q.swap12_rightSupp
    have hO : (Q.roleExchange (Equiv.swap 0 1)).outSupp = Q.outSupp := Q.swap12_outSupp
    by_cases h : Q.leftSupp.Nonempty ∧ Q.rightSupp.Nonempty ∧ Q.outSupp.Nonempty
    · have h' : (Q.roleExchange (Equiv.swap 0 1)).leftSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 0 1)).rightSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 0 1)).outSupp.Nonempty := by
        rw [hL, hR, hO]; exact ⟨h.2.1, h.1, h.2.2⟩
      rw [Shape.effort_of_nonempty h', Shape.effort_of_nonempty h]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [hL, hR, hO]; omega
    · have h' : ¬((Q.roleExchange (Equiv.swap 0 1)).leftSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 0 1)).rightSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 0 1)).outSupp.Nonempty) := by
        rw [hL, hR, hO]; tauto
      rw [Shape.effort_of_not_nonempty h', Shape.effort_of_not_nonempty h]
  have h23 : ∀ Q : Shape m, (Q.roleExchange (Equiv.swap 1 2)).effort = Q.effort := fun Q ↦ by
    have hL : (Q.roleExchange (Equiv.swap 1 2)).leftSupp = Q.leftSupp := Q.dual_leftSupp
    have hR : (Q.roleExchange (Equiv.swap 1 2)).rightSupp = invSupp Q.outSupp := Q.dual_rightSupp
    have hO : (Q.roleExchange (Equiv.swap 1 2)).outSupp = invSupp Q.rightSupp := Q.dual_outSupp
    by_cases h : Q.leftSupp.Nonempty ∧ Q.rightSupp.Nonempty ∧ Q.outSupp.Nonempty
    · have h' : (Q.roleExchange (Equiv.swap 1 2)).leftSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 1 2)).rightSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 1 2)).outSupp.Nonempty := by
        rw [hL, hR, hO, invSupp_nonempty, invSupp_nonempty]; exact ⟨h.1, h.2.2, h.2.1⟩
      rw [Shape.effort_of_nonempty h', Shape.effort_of_nonempty h]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hrR := suppRangeLen_invSupp Q.outSupp h.2.2 (hR ▸ h'.2.1) k
      have hrO := suppRangeLen_invSupp Q.rightSupp h.2.1 (hO ▸ h'.2.2) k
      simp only [hL, hR, hO, hrR, hrO]; omega
    · have h' : ¬((Q.roleExchange (Equiv.swap 1 2)).leftSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 1 2)).rightSupp.Nonempty ∧
          (Q.roleExchange (Equiv.swap 1 2)).outSupp.Nonempty) := by
        rw [hL, hR, hO, invSupp_nonempty, invSupp_nonempty]; tauto
      rw [Shape.effort_of_not_nonempty h', Shape.effort_of_not_nonempty h]
  refine perm_fin3_ind (P := fun τ ↦ (P.roleExchange τ).effort = P.effort)
    (by rw [Shape.roleExchange_one]) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · rw [← Shape.roleExchange_roleExchange]
    exact (h12 _).trans ih
  · rw [← Shape.roleExchange_roleExchange]
    exact (h23 _).trans ih

/-- **Effort invariance under role exchanges on selected products** (`MM-rewritten-updated.tex:902`,
Lemma 2.8): `eff(P^σ) = eff(P)` for every `σ ∈ S_3`. -/
theorem SelectedProd.effort_roleExchange (σ : Equiv.Perm (Fin 3)) (P : SelectedProd) :
    (P.roleExchange σ).effort = P.effort := by
  have hdims : (P.roleExchange σ).p * (P.roleExchange σ).q * (P.roleExchange σ).r =
      P.p * P.q * P.r := by
    have hprod : ∏ i : Fin 3, dimAtRole P.p P.q P.r (σ.symm i) =
        ∏ i : Fin 3, dimAtRole P.p P.q P.r i := Equiv.prod_comp σ.symm _
    simp only [Fin.prod_univ_three] at hprod
    change dimAtRole P.p P.q P.r (σ.symm 1) * dimAtRole P.p P.q P.r (σ.symm 2) *
        dimAtRole P.p P.q P.r (σ.symm 0) = P.p * P.q * P.r
    have hrhs : dimAtRole P.p P.q P.r 0 * dimAtRole P.p P.q P.r 1 * dimAtRole P.p P.q P.r 2 =
        P.r * P.p * P.q := rfl
    rw [hrhs] at hprod
    linarith
  rw [SelectedProd.effort_eq, SelectedProd.effort_eq, hdims]
  exact congrArg (P.p * P.q * P.r * ·) (Shape.effort_roleExchange σ P.shape)

/-- Effort of `unitShape m` is `1`. -/
@[simp]
theorem Shape.effort_unitShape (m : ℕ) : (unitShape m).effort = 1 := by
  have h : (unitShape m).leftSupp.Nonempty ∧ (unitShape m).rightSupp.Nonempty ∧
      (unitShape m).outSupp.Nonempty := by simp
  rw [Shape.effort_of_nonempty h]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have h1 : ∀ h0 : ({0} : Finset (Fin m → ℤ)).Nonempty, suppRangeLen {0} h0 k = 1 := fun h0 ↦ by
    simp [suppRangeLen_eq]
  simp [h1]

/-- Effort of `matMulProd p q r` is `p * q * r` (`MM-rewritten-updated.tex:786`). -/
theorem effort_matMulProd (p q r : ℕ) : (matMulProd p q r).effort = p * q * r := by
  rw [SelectedProd.effort_eq]
  change p * q * r * (unitShape 1).effort = p * q * r
  rw [Shape.effort_unitShape, mul_one]

/-- Range length of the univariate interval `uniIntervalSupp 0 n` for `1 ≤ n` is `n`. -/
theorem suppRangeLen_uniIntervalSupp (n : ℕ) (hn : 1 ≤ n)
    (hS : (uniIntervalSupp 0 n).Nonempty) :
    suppRangeLen (uniIntervalSupp 0 n) hS 0 = n := by
  have himg : ((uniIntervalSupp 0 n).image fun u ↦ u 0) = Finset.Ico 0 (n : ℤ) := by
    ext z
    simp only [mem_image, mem_uniIntervalSupp, Finset.mem_Ico]
    exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ha, fun hz ↦ ⟨fun _ ↦ z, hz, rfl⟩⟩
  have hne : (Finset.Ico 0 (n : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hmax : (Finset.Ico 0 (n : ℤ)).max' hne = (n : ℤ) - 1 := by
    apply le_antisymm
    · refine Finset.max'_le _ hne ((n : ℤ) - 1) fun z hz ↦ ?_
      have := (Finset.mem_Ico.mp hz).2
      omega
    · exact Finset.le_max' _ ((n : ℤ) - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hmin : (Finset.Ico 0 (n : ℤ)).min' hne = 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ 0 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    · exact Finset.le_min' _ hne 0 fun z hz ↦ (Finset.mem_Ico.mp hz).1
  simp only [suppRangeLen_eq, himg, hmax, hmin]
  omega

/-- Effort of `fullShape a b` for `1 ≤ a`, `1 ≤ b` is `a + b - 1`
(`MM-rewritten-updated.tex:783`). -/
theorem Shape.effort_fullShape {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (fullShape a b).effort = a + b - 1 := by
  have hne : ∀ n : ℕ, 1 ≤ n → (uniIntervalSupp 0 (n : ℤ)).Nonempty := fun n hn ↦
    ⟨0, mem_uniIntervalSupp.mpr ⟨le_rfl, by change (0 : ℤ) < (n : ℤ); omega⟩⟩
  have h : (fullShape a b).leftSupp.Nonempty ∧ (fullShape a b).rightSupp.Nonempty ∧
      (fullShape a b).outSupp.Nonempty := by
    simp only [fullShape_leftSupp, fullShape_rightSupp, fullShape_outSupp]
    exact ⟨hne a ha, hne b hb, hne (a + b - 1) (by omega)⟩
  rw [Shape.effort_of_nonempty h, Fin.prod_univ_one]
  have hL := suppRangeLen_uniIntervalSupp a ha (by simpa using h.1)
  have hR := suppRangeLen_uniIntervalSupp b hb (by simpa using h.2.1)
  have hO := suppRangeLen_uniIntervalSupp (a + b - 1) (by omega) (by simpa using h.2.2)
  simp only [fullShape_leftSupp, fullShape_rightSupp, fullShape_outSupp, hL, hR, hO]
  omega

/-- Effort of `midShape a b` for `1 ≤ a`, `1 ≤ b` is `a + b - 1`
(`MM-rewritten-updated.tex:783`). -/
theorem Shape.effort_midShape {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (midShape a b).effort = a + b - 1 := by
  rw [midShape_eq_dual, Shape.effort_roleExchange, Shape.effort_fullShape ha hb]

/-! ### Lemma 2.3: Evaluation Upper Bound (`lem:evaluation`) -/

private def intervalTensor (lI : ℤ) (a : ℕ) (lJ : ℤ) (b : ℕ) (lK : ℤ) (h : ℕ) :
    Cslib.Tensor ℚ (Fin a) (Fin b) (Fin h) :=
  fun i j k ↦ if (lI + (i.val : ℤ)) + (lJ + (j.val : ℤ)) = lK + (k.val : ℤ) then 1 else 0

private theorem rank_intervalTensor_add_left (lI : ℤ) (a : ℕ) (lJ : ℤ) (b : ℕ) (lK : ℤ) (h : ℕ) :
    Cslib.Tensor.Rank (a + b - 1) (intervalTensor lI a lJ b lK h) := by
  by_cases hab : a = 0 ∨ b = 0
  · refine Cslib.Tensor.Rank.mono ⟨0, 0, 0, ?_⟩ (Nat.zero_le _)
    funext i j _
    rcases hab with rfl | rfl
    · exact i.elim0
    · exact j.elim0
  · push Not at hab
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr hab.1
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hab.2
    let s := a + b - 1
    let fI : Fin a → Fin s := fun i ↦ ⟨i.val, by omega⟩
    let fJ : Fin b → Fin s := fun j ↦ ⟨j.val, by omega⟩
    let γ : Matrix (Fin h) (Fin s) ℚ := Matrix.of fun k t ↦
      if lK + (k.val : ℤ) - (lI + lJ) = (t.val : ℤ) then 1 else 0
    have hres : Cslib.Tensor.IsRestriction (intervalTensor lI a lJ b lK h)
        (Cslib.Tensor.full a b : Cslib.Tensor ℚ _ _ _) := by
      refine ⟨Cslib.Tensor.incl fI, Cslib.Tensor.incl fJ, γ, ?_⟩
      funext i j k
      simp only [Cslib.Tensor.restrict, Cslib.Tensor.incl_apply, Cslib.Tensor.full_apply,
        intervalTensor, γ, Matrix.of_apply, fI, fJ]
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩
        (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hx.symm]) (by simp)]
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩
        (fun y _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hy.symm]) (by simp)]
      rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩
        (fun z _ hz ↦ by
          have hzv : i.val + j.val ≠ z.val := fun he ↦ hz (Fin.ext he.symm)
          simp [hzv]) (by simp)]
      simp only [↓reduceIte, one_mul, i.isLt, j.isLt, true_and, mul_one]
      exact if_congr (by omega) rfl rfl
    exact Cslib.Tensor.Rank.of_isRestriction hres (Cslib.Tensor.rank_full a b)

private theorem rank_intervalTensor_add_out_left (lI : ℤ) (a : ℕ) (lJ : ℤ) (b : ℕ)
    (lK : ℤ) (h : ℕ) :
    Cslib.Tensor.Rank (a + h - 1) (intervalTensor lI a lJ b lK h) := by
  let revB : Fin b ≃ Fin b := Fin.revPerm
  let revH : Fin h ≃ Fin h := Fin.revPerm
  have hswap : Cslib.Tensor.swap23 (intervalTensor lI a lJ b lK h) =
      Cslib.Tensor.reindex (Equiv.refl (Fin a)) revH revB
        (intervalTensor lI a (-lK - (h : ℤ) + 1) h (-lJ - (b : ℤ) + 1) b) := by
    funext i k j
    simp only [Cslib.Tensor.swap23_apply, Cslib.Tensor.reindex_apply, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, intervalTensor, revB, revH, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.val_rev]
    have hk : k.val < h := k.isLt
    have hj : j.val < b := j.isLt
    exact if_congr (by omega) rfl rfl
  have hr : Cslib.Tensor.Rank (a + h - 1)
      (Cslib.Tensor.swap23 (intervalTensor lI a lJ b lK h)) := by
    rw [hswap]
    exact (rank_intervalTensor_add_left lI a (-lK - (h : ℤ) + 1) h (-lJ - (b : ℤ) + 1) b).reindex
      _ _ _
  simpa using hr.swap23

private theorem rank_intervalTensor (lI : ℤ) (a : ℕ) (lJ : ℤ) (b : ℕ) (lK : ℤ) (h : ℕ) :
    Cslib.Tensor.Rank (min (min (a + b - 1) (a + h - 1)) (b + h - 1))
      (intervalTensor lI a lJ b lK h) := by
  have h1 := rank_intervalTensor_add_left lI a lJ b lK h
  have h2 := rank_intervalTensor_add_out_left lI a lJ b lK h
  have h3 : Cslib.Tensor.Rank (b + h - 1) (intervalTensor lI a lJ b lK h) := by
    have hsw : Cslib.Tensor.swap12 (intervalTensor lJ b lI a lK h) =
        intervalTensor lI a lJ b lK h := by
      funext i j k
      simp only [Cslib.Tensor.swap12_apply, intervalTensor]
      exact if_congr (by omega) rfl rfl
    rw [← hsw]
    exact (rank_intervalTensor_add_out_left lJ b lI a lK h).swap12
  rcases min_cases (min (a + b - 1) (a + h - 1)) (b + h - 1) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]
    rcases min_cases (a + b - 1) (a + h - 1) with ⟨hm', _⟩ | ⟨hm', _⟩ <;> rwa [hm']
  · rwa [hm]

private def depTprodPi {m : ℕ} {X Y Z : Fin m → Type*}
    (T : ∀ k, Cslib.Tensor ℚ (X k) (Y k) (Z k)) :
    Cslib.Tensor ℚ (∀ k, X k) (∀ k, Y k) (∀ k, Z k) :=
  fun x y z ↦ ∏ k : Fin m, T k (x k) (y k) (z k)

private theorem rank_depTprodPi {m : ℕ} {X Y Z : Fin m → Type*}
    (T : ∀ k, Cslib.Tensor ℚ (X k) (Y k) (Z k)) (r : Fin m → ℕ)
    (h : ∀ k, Cslib.Tensor.Rank (r k) (T k)) :
    Cslib.Tensor.Rank (∏ k : Fin m, r k) (depTprodPi T) := by
  classical
  choose α β γ hαβγ using h
  have e : (∀ k : Fin m, Fin (r k)) ≃ Fin (∏ k : Fin m, r k) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨Matrix.of fun t x ↦ ∏ k, α k (e.symm t k) (x k),
    Matrix.of fun t y ↦ ∏ k, β k (e.symm t k) (y k),
    Matrix.of fun z t ↦ ∏ k, γ k (z k) (e.symm t k), ?_⟩
  funext x y z
  simp only [depTprodPi, ← hαβγ, Cslib.Tensor.restrict_unit, Matrix.of_apply,
    Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Tensor-rank evaluation bound for a shape: `Rank P.effort (P.toTensor ℚ)`. -/
theorem Shape.rank_toTensor_effort {m : ℕ} (P : Shape m) :
    Cslib.Tensor.Rank P.effort (P.toTensor ℚ) := by
  by_cases h : P.leftSupp.Nonempty ∧ P.rightSupp.Nonempty ∧ P.outSupp.Nonempty
  · rw [Shape.effort_of_nonempty h]
    let lI : Fin m → ℤ := fun k ↦ (P.leftSupp.image fun u ↦ u k).min' (h.1.image _)
    let lJ : Fin m → ℤ := fun k ↦ (P.rightSupp.image fun u ↦ u k).min' (h.2.1.image _)
    let lK : Fin m → ℤ := fun k ↦ (P.outSupp.image fun u ↦ u k).min' (h.2.2.image _)
    let a : Fin m → ℕ := suppRangeLen P.leftSupp h.1
    let b : Fin m → ℕ := suppRangeLen P.rightSupp h.2.1
    let hk : Fin m → ℕ := suppRangeLen P.outSupp h.2.2
    let mapCoord : ∀ (S : Finset (Fin m → ℤ)) (hS : S.Nonempty),
        S → ∀ k : Fin m, Fin (suppRangeLen S hS k) := fun S hS u k ↦
      ⟨(u.1 k - (S.image fun x ↦ x k).min' (hS.image _)).toNat, by
        have hmin : (S.image fun x ↦ x k).min' (hS.image _) ≤ u.1 k :=
          Finset.min'_le _ (u.1 k) (mem_image_of_mem (fun x ↦ x k) u.2)
        have hmax : u.1 k ≤ (S.image fun x ↦ x k).max' (hS.image _) :=
          Finset.le_max' _ (u.1 k) (mem_image_of_mem (fun x ↦ x k) u.2)
        rw [suppRangeLen_eq]
        omega⟩
    have hcoord : ∀ (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (u : S) (k : Fin m),
        (S.image fun x ↦ x k).min' (hS.image _) + ((mapCoord S hS u k).val : ℤ) = u.1 k := by
      intro S hS u k
      have hmin : (S.image fun x ↦ x k).min' (hS.image _) ≤ u.1 k :=
        Finset.min'_le _ (u.1 k) (mem_image_of_mem (fun x ↦ x k) u.2)
      dsimp only [mapCoord]
      omega
    have hres : Cslib.Tensor.IsRestriction (P.toTensor ℚ)
        (depTprodPi fun k ↦ intervalTensor (lI k) (a k) (lJ k) (b k) (lK k) (hk k)) := by
      classical
      refine ⟨Cslib.Tensor.incl (mapCoord P.leftSupp h.1),
        Cslib.Tensor.incl (mapCoord P.rightSupp h.2.1),
        (Cslib.Tensor.incl (mapCoord P.outSupp h.2.2))ᵀ, ?_⟩
      funext u v w
      rw [Cslib.Tensor.restrict_incl, Shape.toTensor_apply]
      dsimp only [depTprodPi]
      simp only [intervalTensor, lI, lJ, lK, a, b, hk, hcoord, Fintype.prod_ite_zero,
        Finset.prod_const_one, funext_iff, Pi.add_apply]
    exact Cslib.Tensor.Rank.of_isRestriction hres
      (rank_depTprodPi _ _ fun k ↦ rank_intervalTensor (lI k) (a k) (lJ k) (b k) (lK k) (hk k))
  · rw [Shape.effort_of_not_nonempty h]
    refine ⟨0, 0, 0, ?_⟩
    funext u v w
    exfalso
    exact h ⟨⟨u.1, u.2⟩, ⟨v.1, v.2⟩, ⟨w.1, w.2⟩⟩

/-- **Evaluation upper bound** (`MM-rewritten-updated.tex:814`, Lemma 2.3, `lem:evaluation`):
every selected product `P` has an exact rational bilinear algorithm using at most `eff(P)` scalar
multiplications. -/
theorem hasRationalBilinearAlgo_effort (P : SelectedProd) :
    HasRationalBilinearAlgo P P.effort := by
  rw [hasRationalBilinearAlgo_iff_rank, SelectedProd.toTensor_eq, SelectedProd.effort_eq, mul_comm]
  exact P.shape.rank_toTensor_effort.tprod (Cslib.Tensor.rank_mm P.p P.q P.r)

/-! ### Lemma 2.4: Bini's Conversion (`lem:bini`) -/

/-- Non-trivial matrix multiplication (`2 ≤ s`) requires at least one scalar multiplication. -/
theorem one_le_of_hasMatMulBilinearAlgo {s r : ℕ} (hs : 2 ≤ s) (h : HasMatMulBilinearAlgo s r) :
    1 ≤ r := by
  by_contra hr
  have hr0 : r = 0 := by omega
  subst hr0
  rw [hasMatMulBilinearAlgo_iff] at h
  rcases h with ⟨_, _, _, heval⟩
  have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) ℚ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩)
    (heval 1 1)
  simp at h1

/-- **Bini's conversion from approximate to exact** (`MM-rewritten-updated.tex:823`, Lemma 2.4,
`lem:bini`): if `v × v` matrix multiplication has a rational bilinear algorithm modulo `ε` using
`r < v^τ` scalar multiplications (with `v ≥ 2`, `r ≥ 1`), then there exist integers `V ≥ 2` and
`R ≥ 1` with `R < V^τ` such that `V × V` matrix multiplication has an exact rational bilinear
algorithm using `R` scalar multiplications. -/
theorem bini_approx_to_exact {v r : ℕ} {τ : ℝ} (hv : 2 ≤ v) (hr : 1 ≤ r)
    (hrv : (r : ℝ) < (v : ℝ) ^ τ) (halgo : HasMatMulBilinearAlgoModEps v r) :
    ∃ V R : ℕ, 2 ≤ V ∧ 1 ≤ R ∧ (R : ℝ) < (V : ℝ) ^ τ ∧ HasMatMulBilinearAlgo V R := by
  rw [hasMatMulBilinearAlgoModEps_iff_isDegen] at halgo
  rcases halgo with ⟨h, hdeg⟩
  obtain ⟨D, hD⟩ := hdeg.exists_rank_tpow
  have hvpos : (0 : ℝ) < (v : ℝ) ^ τ := (by positivity : (0 : ℝ) < r).trans hrv
  let q : ℝ := (r : ℝ) / (v : ℝ) ^ τ
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg r) hvpos.le
  have hq1 : q < 1 := (div_lt_one hvpos).mpr hrv
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((D : ℝ) * (k : ℝ) + 1) * q ^ k)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (D : ℝ) * ((k : ℝ) ^ 1 * q ^ k))
        Filter.atTop (nhds ((D : ℝ) * 0)) :=
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1).const_mul (D : ℝ)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ q ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    simpa [add_mul, mul_assoc] using h1.add h2
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let k : ℕ := max K₀ 1
  have hk1 : 1 ≤ k := le_max_right K₀ 1
  have hklt : ((D : ℝ) * (k : ℝ) + 1) * q ^ k < 1 := hK₀ k (le_max_left K₀ 1)
  have hvpow_pos : (0 : ℝ) < ((v : ℝ) ^ τ) ^ k := pow_pos hvpos k
  have hRlt : (((D * k + 1) * r ^ k : ℕ) : ℝ) < ((v ^ k : ℕ) : ℝ) ^ τ := by
    have hmul := mul_lt_mul_of_pos_right hklt hvpow_pos
    rw [one_mul, mul_assoc, div_pow, div_mul_cancel₀ _ hvpow_pos.ne'] at hmul
    have hrpow : ((v : ℝ) ^ τ) ^ k = ((v ^ k : ℕ) : ℝ) ^ τ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (v : ℝ) k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((v : ℝ) ^ τ) k, ← Real.rpow_mul (by positivity), mul_comm]
    rw [← hrpow]
    push_cast
    exact hmul
  have hV2 : 2 ≤ v ^ k := hv.trans (Nat.le_self_pow (by omega) v)
  have hexact : HasMatMulBilinearAlgo (v ^ k) ((D * k + 1) * r ^ k) := by
    rw [hasMatMulBilinearAlgo_iff_rank]
    exact Cslib.Tensor.Rank.of_isRestriction (Cslib.Tensor.isRestriction_mm_pow_tpow v k) (hD k)
  exact ⟨v ^ k, (D * k + 1) * r ^ k, hV2, one_le_of_hasMatMulBilinearAlgo hV2 hexact, hRlt, hexact⟩

/-! ### Exact-to-Modulo-`ε` Coercion and Lemma 2.9: Composition (`lem:composition`) -/

/-- Every exact polynomial packing is also a valid polynomial packing modulo `ε` (with zero error).
-/
theorem HasExactPP.toHasModEpsPP {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasExactPP K T S) :
    HasModEpsPP K T S := by
  rw [hasExactPP_iff_isRestriction] at h
  rw [hasModEpsPP_iff_exists_isDegen]
  exact ⟨0, Cslib.Tensor.IsDegen.of_isRestriction h⟩

/-- Every exact same-left polynomial packing (for `1 ≤ m`) is also a valid SL-PP modulo `ε`. -/
theorem HasExactSLPP.toHasModEpsSLPP {K : Type*} [CommRing K] {v p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (h : HasExactSLPP K hT hS) : HasModEpsSLPP K hT hS := by
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at h
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm]
  exact ⟨0, h⟩

/-- **Composition of exact PPs** (`MM-rewritten-updated.tex:919`, Lemma 2.9, `lem:composition`):
composing an exact PP of `T` using `S` with an exact PP of `S` using `U` yields an exact PP of `T`
using `U`. -/
theorem HasExactPP.comp {K : Type*} [CommRing K] {m n l : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} {U : Fin l → SelectedProd}
    (hTS : HasExactPP K T S) (hSU : HasExactPP K S U) : HasExactPP K T U := by
  rw [hasExactPP_iff_isRestriction] at hTS hSU ⊢
  exact hTS.trans hSU

/-- **Composition of modulo-`ε` PPs** (`MM-rewritten-updated.tex:919`, Lemma 2.9,
`lem:composition`): composing a PP modulo `ε` of `T` using `S` with a PP modulo `ε` of `S` using
`U` yields a PP modulo `ε` of `T` using `U`. -/
theorem HasModEpsPP.comp {K : Type*} [CommRing K] {m n l : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} {U : Fin l → SelectedProd}
    (hTS : HasModEpsPP K T S) (hSU : HasModEpsPP K S U) : HasModEpsPP K T U := by
  rw [hasModEpsPP_iff_exists_isDegen] at hTS hSU ⊢
  rcases hTS with ⟨h₁, d₁⟩
  rcases hSU with ⟨h₂, d₂⟩
  exact ⟨_, d₁.trans d₂⟩

/-- **Compression rate under composition** (`MM-rewritten-updated.tex:923`, Lemma 2.9):
when the intermediate list `S` has positive total effort, compression rates multiply. -/
theorem compressionRate_comp {m n l : ℕ} (T : Fin m → SelectedProd) (S : Fin n → SelectedProd)
    (U : Fin l → SelectedProd) (hS : 0 < totalEffort S) :
    compressionRate T U = compressionRate T S * compressionRate S U := by
  simp only [compressionRate_eq]
  have hSne : (totalEffort S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  field_simp

/-! ### Observation 2.5: Elementary Operations (`obs:elementary`) -/

/-- Zero-padding restriction on rectangular matrix multiplication (`p ≤ p', q ≤ q', r ≤ r'`). -/
theorem isRestriction_mm_of_le_dims {R : Type*} [CommSemiring R] {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    Cslib.Tensor.IsRestriction (Cslib.Tensor.mm p q r : Cslib.Tensor R _ _ _)
      (Cslib.Tensor.mm p' q' r') := by
  refine ⟨Cslib.Tensor.incl (Prod.map (Fin.castLE hp) (Fin.castLE hq)),
    Cslib.Tensor.incl (Prod.map (Fin.castLE hq) (Fin.castLE hr)),
    (Cslib.Tensor.incl (Prod.map (Fin.castLE hp) (Fin.castLE hr)))ᵀ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  simp [Cslib.Tensor.restrict_incl, Fin.castLE_inj]

/-- Family-wise restriction lifts to `familyTensor`. -/
theorem isRestriction_familyTensor_of_forall {R : Type*} [CommSemiring R] {m : ℕ}
    {T S : Fin m → SelectedProd}
    (h : ∀ i, Cslib.Tensor.IsRestriction ((T i).toTensor R) ((S i).toTensor R)) :
    Cslib.Tensor.IsRestriction (familyTensor R T) (familyTensor R S) := by
  classical
  choose α β γ hres using h
  let bL : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) R := Matrix.of fun s t ↦
    if he : s.1 = t.1 then α t.1 (he ▸ s.2) t.2 else 0
  let bR : Matrix (FamilyRightIdx S) (FamilyRightIdx T) R := Matrix.of fun s t ↦
    if he : s.1 = t.1 then β t.1 (he ▸ s.2) t.2 else 0
  let bD : Matrix (FamilyOutIdx T) (FamilyOutIdx S) R := Matrix.of fun t s ↦
    if he : s.1 = t.1 then γ t.1 t.2 (he ▸ s.2) else 0
  refine ⟨bL, bR, bD, ?_⟩
  funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩
  simp only [Cslib.Tensor.restrict, bL, bR, bD, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i₁
    (fun j₁ _ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hj₁]) (by simp)]
  simp only [↓reduceDIte]
  have hcollapse : (∑ x' : (S i₁).LeftIdx, ∑ j₂ : Fin m, ∑ y' : (S j₂).RightIdx,
      ∑ j₃ : Fin m, ∑ z' : (S j₃).OutIdx,
        α i₁ x' x * (if he : j₂ = i₂ then β i₂ (he ▸ y') y else 0) *
          (if he : j₃ = i₃ then γ i₃ z (he ▸ z') else 0) *
          familyTensor R S ⟨i₁, x'⟩ ⟨j₂, y'⟩ ⟨j₃, z'⟩) =
      ∑ x' : (S i₁).LeftIdx, ∑ y' : (S i₂).RightIdx, ∑ z' : (S i₃).OutIdx,
        α i₁ x' x * β i₂ y' y * γ i₃ z z' *
          familyTensor R S ⟨i₁, x'⟩ ⟨i₂, y'⟩ ⟨i₃, z'⟩ := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single i₂
      (fun j₂ _ hj₂ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hj₂]) (by simp)]
    simp only [↓reduceDIte]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.sum_eq_single i₃
      (fun j₃ _ hj₃ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj₃]) (by simp)]
    simp only [↓reduceDIte]
  rw [hcollapse]
  by_cases hij : i₁ = i₂ ∧ i₂ = i₃
  · rcases hij with ⟨rfl, rfl⟩
    simp only [familyTensor_apply_same, ← hres i₁, Cslib.Tensor.restrict]
  · simp only [familyTensor_apply_of_ne R S hij, familyTensor_apply_of_ne R T hij, mul_zero,
      Finset.sum_const_zero]

/-- **Observation 2.5(1): Zero-padding source matrices in exact PPs**
(`MM-rewritten-updated.tex:843`, `obs:elementary`): increasing source matrix dimensions
`p_j ≤ p'_j, q_j ≤ q'_j, r_j ≤ r'_j` (on identical shapes) preserves exact PPs. -/
theorem HasExactPP.padSource {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S S' : Fin n → SelectedProd}
    (hsh : ∀ j, ∃ hv : (S j).numVars = (S' j).numVars, hv ▸ (S j).shape = (S' j).shape)
    (hp : ∀ j, (S j).p ≤ (S' j).p) (hq : ∀ j, (S j).q ≤ (S' j).q) (hr : ∀ j, (S j).r ≤ (S' j).r)
    (h : HasExactPP K T S) : HasExactPP K T S' := by
  refine h.comp ((hasExactPP_iff_isRestriction S S').mpr
    (isRestriction_familyTensor_of_forall fun j ↦ ?_))
  rcases hsh j with ⟨hv, hshape⟩
  have hpj := hp j; have hqj := hq j; have hrj := hr j
  generalize S j = A at hv hshape hpj hqj hrj ⊢
  generalize S' j = B at hv hshape hpj hqj hrj ⊢
  rcases A with ⟨vA, shA, pA, qA, rA⟩
  rcases B with ⟨vB, shB, pB, qB, rB⟩
  dsimp only at hv hpj hqj hrj
  subst hv
  dsimp only at hshape
  subst hshape
  rw [SelectedProd.toTensor_eq, SelectedProd.toTensor_eq]
  exact (Cslib.Tensor.IsRestriction.refl _).tprod (isRestriction_mm_of_le_dims hpj hqj hrj)

/-- **Observation 2.5(1): Zero-padding source matrices in modulo-`ε` PPs**
(`MM-rewritten-updated.tex:843`, `obs:elementary`). -/
theorem HasModEpsPP.padSource {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S S' : Fin n → SelectedProd}
    (hsh : ∀ j, ∃ hv : (S j).numVars = (S' j).numVars, hv ▸ (S j).shape = (S' j).shape)
    (hp : ∀ j, (S j).p ≤ (S' j).p) (hq : ∀ j, (S j).q ≤ (S' j).q) (hr : ∀ j, (S j).r ≤ (S' j).r)
    (h : HasModEpsPP K T S) : HasModEpsPP K T S' := by
  have hSS' : HasExactPP K S S' :=
    HasExactPP.padSource hsh hp hq hr
      ((hasExactPP_iff_isRestriction S S).mpr (Cslib.Tensor.IsRestriction.refl _))
  exact h.comp hSS'.toHasModEpsPP

/-- Restricting a family along an injective index map `e : Fin m' → Fin m` gives a tensor
restriction on `familyTensor`. -/
theorem isRestriction_familyTensor_comp {R : Type*} [CommSemiring R] {m m' : ℕ}
    (T : Fin m → SelectedProd) {e : Fin m' → Fin m} (he : Function.Injective e) :
    Cslib.Tensor.IsRestriction (familyTensor R (T ∘ e)) (familyTensor R T) := by
  classical
  let fL : FamilyLeftIdx (T ∘ e) → FamilyLeftIdx T := fun ⟨i, x⟩ ↦ ⟨e i, x⟩
  let fR : FamilyRightIdx (T ∘ e) → FamilyRightIdx T := fun ⟨i, y⟩ ↦ ⟨e i, y⟩
  let fO : FamilyOutIdx (T ∘ e) → FamilyOutIdx T := fun ⟨i, z⟩ ↦ ⟨e i, z⟩
  refine ⟨Cslib.Tensor.incl fL, Cslib.Tensor.incl fR, (Cslib.Tensor.incl fO)ᵀ, ?_⟩
  funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩
  rw [Cslib.Tensor.restrict_incl]
  dsimp only [fL, fR, fO]
  by_cases h : i₁ = i₂ ∧ i₂ = i₃
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have he' : ¬(e i₁ = e i₂ ∧ e i₂ = e i₃) := fun ⟨h1, h2⟩ ↦ h ⟨he h1, he h2⟩
    rw [familyTensor_apply_of_ne R T he', familyTensor_apply_of_ne R (T ∘ e) h]

/-- **Observation 2.5(2): Deleting (and reordering) targets in exact PPs**
(`MM-rewritten-updated.tex:846`, `obs:elementary`). -/
theorem HasExactPP.deleteTargets {K : Type*} [CommRing K] {m m' n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasExactPP K T S)
    (e : Fin m' → Fin m) (he : Function.Injective e) : HasExactPP K (T ∘ e) S :=
  ((hasExactPP_iff_isRestriction _ _).mpr (isRestriction_familyTensor_comp T he)).comp h

/-- **Observation 2.5(2): Deleting (and reordering) targets in modulo-`ε` PPs**
(`MM-rewritten-updated.tex:846`, `obs:elementary`). -/
theorem HasModEpsPP.deleteTargets {K : Type*} [CommRing K] {m m' n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasModEpsPP K T S)
    (e : Fin m' → Fin m) (he : Function.Injective e) : HasModEpsPP K (T ∘ e) S :=
  (((hasExactPP_iff_isRestriction _ _).mpr
    (isRestriction_familyTensor_comp T he)).toHasModEpsPP).comp h

/-- **Observation 2.5(3): Adding unused sources in exact PPs**
(`MM-rewritten-updated.tex:847`, `obs:elementary`). -/
theorem HasExactPP.addUnusedSources {K : Type*} [CommRing K] {m n n' : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n' → SelectedProd} (e : Fin n → Fin n')
    (he : Function.Injective e) (h : HasExactPP K T (S ∘ e)) : HasExactPP K T S :=
  h.comp ((hasExactPP_iff_isRestriction _ _).mpr (isRestriction_familyTensor_comp S he))

/-- **Observation 2.5(3): Adding unused sources in modulo-`ε` PPs**
(`MM-rewritten-updated.tex:847`, `obs:elementary`). -/
theorem HasModEpsPP.addUnusedSources {K : Type*} [CommRing K] {m n n' : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n' → SelectedProd} (e : Fin n → Fin n')
    (he : Function.Injective e) (h : HasModEpsPP K T (S ∘ e)) : HasModEpsPP K T S :=
  h.comp (((hasExactPP_iff_isRestriction _ _).mpr
    (isRestriction_familyTensor_comp S he)).toHasModEpsPP)

/-- Pull back a `SameLeftWitness` along an index map `e : Fin m' → Fin m`. -/
theorem SameLeftWitness.comp {v p q m m' : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T) (e : Fin m' → Fin m) :
    SameLeftWitness v I p q (T ∘ e) where
  numVars_eq i := hT.numVars_eq (e i)
  leftSupp_eq i := hT.leftSupp_eq (e i)
  p_eq i := hT.p_eq (e i)
  q_eq i := hT.q_eq (e i)

private theorem isSLDegen_slTensor_comp {K : Type*} [CommRing K] {v p q m m' n h : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S)
    (e : Fin m' → Fin m) (he : Function.Injective e)
    (hdeg : Cslib.Tensor.IsSLDegen id h (hT.slTensor K) (hS.slTensor K)) :
    Cslib.Tensor.IsSLDegen id h ((hT.comp e).slTensor K) (hS.slTensor K) := by
  classical
  rcases hdeg with ⟨β, γ, E, hE⟩
  let fR : FamilyRightIdx (T ∘ e) → FamilyRightIdx T := fun ⟨i, y⟩ ↦ ⟨e i, y⟩
  let fO : FamilyOutIdx (T ∘ e) → FamilyOutIdx T := fun ⟨i, z⟩ ↦ ⟨e i, z⟩
  have hpull : Cslib.Tensor.restrict (1 : Matrix _ _ K[X]) (Cslib.Tensor.incl fR)
      (Cslib.Tensor.incl fO)ᵀ ((hT.slTensor K).map Polynomial.C) =
      ((hT.comp e).slTensor K).map Polynomial.C := by
    rw [← Cslib.Tensor.incl_id]
    funext x ⟨i₂, y⟩ ⟨i₃, z⟩
    rw [Cslib.Tensor.restrict_incl]
    dsimp only [id, fR, fO, Cslib.Tensor.map_apply]
    by_cases hij : i₂ = i₃
    · subst hij
      rw [hT.slTensor_apply_same K, (hT.comp e).slTensor_apply_same K,
        hT.toTensor_leftIdxEquiv_symm K, (hT.comp e).toTensor_leftIdxEquiv_symm K]
      rfl
    · rw [hT.slTensor_apply_of_ne K x (fun h ↦ hij (he h)),
        (hT.comp e).slTensor_apply_of_ne K x hij]
  refine ⟨β * Cslib.Tensor.incl fR, (Cslib.Tensor.incl fO)ᵀ * γ,
    Cslib.Tensor.restrict 1 (Cslib.Tensor.incl fR) (Cslib.Tensor.incl fO)ᵀ E, ?_⟩
  rw [← hpull, ← Cslib.Tensor.restrict_smul, ← Cslib.Tensor.restrict_smul,
    ← Cslib.Tensor.restrict_add, ← hE, Cslib.Tensor.restrict_restrict, Matrix.mul_one]

private theorem isSLDegen_slTensor_source_comp {K : Type*} [CommRing K] {v p q m n n' h : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n' → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S)
    (e : Fin n → Fin n') (he : Function.Injective e)
    (hdeg : Cslib.Tensor.IsSLDegen id h (hT.slTensor K) ((hS.comp e).slTensor K)) :
    Cslib.Tensor.IsSLDegen id h (hT.slTensor K) (hS.slTensor K) := by
  classical
  rcases hdeg with ⟨β, γ, E, hE⟩
  let fR : FamilyRightIdx (S ∘ e) → FamilyRightIdx S := fun ⟨j, y⟩ ↦ ⟨e j, y⟩
  let fO : FamilyOutIdx (S ∘ e) → FamilyOutIdx S := fun ⟨j, z⟩ ↦ ⟨e j, z⟩
  have hpull : Cslib.Tensor.restrict (1 : Matrix _ _ K[X]) (Cslib.Tensor.incl fR)
      (Cslib.Tensor.incl fO)ᵀ ((hS.slTensor K).map Polynomial.C) =
      ((hS.comp e).slTensor K).map Polynomial.C := by
    rw [← Cslib.Tensor.incl_id]
    funext x ⟨j₂, y⟩ ⟨j₃, z⟩
    rw [Cslib.Tensor.restrict_incl]
    dsimp only [id, fR, fO, Cslib.Tensor.map_apply]
    by_cases hjj : j₂ = j₃
    · subst hjj
      rw [hS.slTensor_apply_same K, (hS.comp e).slTensor_apply_same K,
        hS.toTensor_leftIdxEquiv_symm K, (hS.comp e).toTensor_leftIdxEquiv_symm K]
      rfl
    · rw [hS.slTensor_apply_of_ne K x (fun h ↦ hjj (he h)),
        (hS.comp e).slTensor_apply_of_ne K x hjj]
  refine ⟨Cslib.Tensor.incl fR * β, γ * (Cslib.Tensor.incl fO)ᵀ, E, ?_⟩
  rw [← hE, ← hpull, Cslib.Tensor.restrict_restrict, Matrix.one_mul]

/-- **Observation 2.5(2): Deleting targets in exact SL-PPs**
(`MM-rewritten-updated.tex:846`, `obs:elementary`). -/
theorem HasExactSLPP.deleteTargets {K : Type*} [CommRing K] {v p q m m' n : ℕ} (hm' : 1 ≤ m')
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (h : HasExactSLPP K hT hS) (e : Fin m' → Fin m) (he : Function.Injective e) :
    HasExactSLPP K (hT.comp e) hS := by
  have hm : 1 ≤ m :=
    hm'.trans (Fintype.card_fin m' ▸ Fintype.card_fin m ▸ Fintype.card_le_of_injective e he)
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at h
  rw [hasExactSLPP_iff_isSLDegen_zero hm']
  exact isSLDegen_slTensor_comp hT hS e he h

/-- **Observation 2.5(2): Deleting targets in modulo-`ε` SL-PPs**
(`MM-rewritten-updated.tex:846`, `obs:elementary`). -/
theorem HasModEpsSLPP.deleteTargets {K : Type*} [CommRing K] {v p q m m' n : ℕ} (hm' : 1 ≤ m')
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (h : HasModEpsSLPP K hT hS) (e : Fin m' → Fin m) (he : Function.Injective e) :
    HasModEpsSLPP K (hT.comp e) hS := by
  have hm : 1 ≤ m :=
    hm'.trans (Fintype.card_fin m' ▸ Fintype.card_fin m ▸ Fintype.card_le_of_injective e he)
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm] at h
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm']
  rcases h with ⟨h₀, hdeg⟩
  exact ⟨h₀, isSLDegen_slTensor_comp hT hS e he hdeg⟩

/-- **Observation 2.5(3): Adding unused sources in exact SL-PPs**
(`MM-rewritten-updated.tex:847`, `obs:elementary`). -/
theorem HasExactSLPP.addUnusedSources {K : Type*} [CommRing K] {v p q m n n' : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n' → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (e : Fin n → Fin n') (he : Function.Injective e) (h : HasExactSLPP K hT (hS.comp e)) :
    HasExactSLPP K hT hS := by
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at h ⊢
  exact isSLDegen_slTensor_source_comp hT hS e he h

/-- **Observation 2.5(3): Adding unused sources in modulo-`ε` SL-PPs**
(`MM-rewritten-updated.tex:847`, `obs:elementary`). -/
theorem HasModEpsSLPP.addUnusedSources {K : Type*} [CommRing K] {v p q m n n' : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n' → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (e : Fin n → Fin n') (he : Function.Injective e) (h : HasModEpsSLPP K hT (hS.comp e)) :
    HasModEpsSLPP K hT hS := by
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm] at h ⊢
  rcases h with ⟨h₀, hdeg⟩
  exact ⟨h₀, isSLDegen_slTensor_source_comp hT hS e he hdeg⟩

/-- `k`-fold repetition of a family `T : Fin m → SelectedProd`, yielding `k * m` items
(`MM-rewritten-updated.tex:849`, Observation 2.5). -/
@[expose]
def repeatFamily (k : ℕ) {m : ℕ} (T : Fin m → SelectedProd) : Fin (k * m) → SelectedProd :=
  fun p ↦ T (finProdFinEquiv.symm p).2

private def sigmaFinProdEquiv {k m : ℕ} (F : Fin m → Type*) :
    (Fin k × Σ i : Fin m, F i) ≃ (Σ p : Fin (k * m), F (finProdFinEquiv.symm p).2) :=
  let step1 : (Fin k × Σ i : Fin m, F i) ≃ (Σ q : Fin k × Fin m, F q.2) :=
    { toFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      invFun := fun s ↦ (s.1.1, ⟨s.1.2, s.2⟩)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let step2 : (Σ q : Fin k × Fin m, F q.2) ≃ (Σ p : Fin (k * m), F (finProdFinEquiv.symm p).2) :=
    (@Equiv.sigmaCongrLeft _ _ (fun q : Fin k × Fin m ↦ F q.2) finProdFinEquiv.symm).symm
  step1.trans step2

private theorem reindex_dsum_eq_familyTensor_repeat (R : Type*) [MulZeroOneClass R] (k : ℕ)
    {m : ℕ} (T : Fin m → SelectedProd) :
    Cslib.Tensor.reindex
      (sigmaFinProdEquiv fun i ↦ (T i).LeftIdx)
      (sigmaFinProdEquiv fun i ↦ (T i).RightIdx)
      (sigmaFinProdEquiv fun i ↦ (T i).OutIdx)
      (Cslib.Tensor.dsum fun _ : Fin k ↦ familyTensor R T) =
      familyTensor R (repeatFamily k T) := by
  funext ⟨p₁, x⟩ ⟨p₂, y⟩ ⟨p₃, z⟩
  change (if (finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 ∧
      (finProdFinEquiv.symm p₂).1 = (finProdFinEquiv.symm p₃).1 then
      familyTensor R T ⟨(finProdFinEquiv.symm p₁).2, x⟩ ⟨(finProdFinEquiv.symm p₂).2, y⟩
        ⟨(finProdFinEquiv.symm p₃).2, z⟩
    else 0) = familyTensor R (repeatFamily k T) ⟨p₁, x⟩ ⟨p₂, y⟩ ⟨p₃, z⟩
  by_cases hp : p₁ = p₂ ∧ p₂ = p₃
  · rcases hp with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, familyTensor_apply_same R (repeatFamily k T) p₁ x y z,
      familyTensor_apply_same R T _ x y z]
    rfl
  · rw [familyTensor_apply_of_ne R (repeatFamily k T) hp x y z]
    by_cases ha : (finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 ∧
        (finProdFinEquiv.symm p₂).1 = (finProdFinEquiv.symm p₃).1
    · rw [ite_eq_left ha]
      have hb : ¬((finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 ∧
          (finProdFinEquiv.symm p₂).2 = (finProdFinEquiv.symm p₃).2) := by
        rintro ⟨hb1, hb2⟩
        exact hp ⟨finProdFinEquiv.symm.injective (Prod.ext ha.1 hb1),
          finProdFinEquiv.symm.injective (Prod.ext ha.2 hb2)⟩
      exact familyTensor_apply_of_ne R T hb x y z
    · exact ite_eq_right ha

/-- **Observation 2.5(4): `k`-fold repetition of exact PPs**
(`MM-rewritten-updated.tex:849`, `obs:elementary`). -/
theorem HasExactPP.repeat {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasExactPP K T S) (k : ℕ) :
    HasExactPP K (repeatFamily k T) (repeatFamily k S) := by
  rw [hasExactPP_iff_isRestriction] at h ⊢
  rw [← reindex_dsum_eq_familyTensor_repeat K k T, ← reindex_dsum_eq_familyTensor_repeat K k S]
  exact ((Cslib.Tensor.IsRestriction.dsum fun _ : Fin k ↦ h).reindex_target _ _ _).reindex_source
    _ _ _

/-- **Observation 2.5(4): `k`-fold repetition of modulo-`ε` PPs**
(`MM-rewritten-updated.tex:849`, `obs:elementary`). -/
theorem HasModEpsPP.repeat {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (h : HasModEpsPP K T S) (k : ℕ) :
    HasModEpsPP K (repeatFamily k T) (repeatFamily k S) := by
  rw [hasModEpsPP_iff_exists_isDegen] at h ⊢
  rcases h with ⟨h₀, hdeg⟩
  refine ⟨h₀, ?_⟩
  rw [← reindex_dsum_eq_familyTensor_repeat K k T, ← reindex_dsum_eq_familyTensor_repeat K k S]
  exact ((Cslib.Tensor.IsDegen.dsum fun _ : Fin k ↦ hdeg).reindex_target _ _ _).reindex_source
    _ _ _

/-- Total effort of a `k`-fold repetition is `k` times the original total effort. -/
theorem totalEffort_repeatFamily (k : ℕ) {m : ℕ} (T : Fin m → SelectedProd) :
    totalEffort (repeatFamily k T) = k * totalEffort T := by
  simp only [totalEffort_eq, repeatFamily, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Observation 2.5(4): `k`-fold repetition preserves the compression rate** for every `k ≥ 1`
(`MM-rewritten-updated.tex:851`, `obs:elementary`). -/
theorem compressionRate_repeatFamily {k m n : ℕ} (hk : 1 ≤ k) (T : Fin m → SelectedProd)
    (S : Fin n → SelectedProd) :
    compressionRate (repeatFamily k T) (repeatFamily k S) = compressionRate T S := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [compressionRate_eq, totalEffort_repeatFamily, Nat.cast_mul,
    mul_div_mul_left _ _ hkne]

attribute [nolint defsWithUnderscore]
  invSuppEquiv renameSuppEquiv repeatFamily tpowSuppEquiv tprodSuppEquiv

end Papers.arxiv_2610_28627
