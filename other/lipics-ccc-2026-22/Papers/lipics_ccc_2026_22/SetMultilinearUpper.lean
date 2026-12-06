module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_22.ABPDefs
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Papers.lipics_ccc_2026_22.BalancedChain
import Papers.lipics_ccc_2026_22.SetMultilinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear ABP Upper Bounds (Section 5.5) and Joint Non-Vacuity Witnesses

This module formalizes the balanced-chain-to-set-multilinear-ABP construction and tight
`N = n^{Θ(1)}` equivalence of Section 5.5 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
together with unconditional non-degenerate joint-hypothesis non-vacuity witnesses over `ℚ`.

## Main results

* `theorem_balanced_chain_to_smabp`: any `l`-balanced-chain set system over even `X` yields a
  full-rank set-multilinear polynomial computed by a `SetMultilinearABP X F N` over any infinite
  field `F`.
* `theorem_set_multilinear_tight_char`: tight polynomial-size (`n^{O(c)}`) characterization when
  `N = n ^ d`.
* `nonvacuity_fullRank_mlabp_and_formula`, `nonvacuity_setMultilinear_fullRank`: concrete
  non-degenerate joint-hypothesis witnesses over `ℚ`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial

/-! ### 3. Section 5.5 Part 2: Balanced-Chain Set System → Full-Rank Set-Multilinear ABP -/

section BalancedToSM

private theorem sm_rank_eq_card_of_det_ne_zero {α β F : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Field F] (M : Matrix α β F) (e : α ≃ β)
    (hdet : (M.submatrix id e).det ≠ 0) : M.rank = Fintype.card α := by
  have h1 : (M.submatrix id e).rank = Fintype.card α := by
    have hmul := Matrix.rank_mul_eq_left_of_det_ne_zero (M.submatrix id e) (1 : Matrix α α F) hdet
    rw [Matrix.one_mul, Matrix.rank_one] at hmul
    exact hmul
  have h2 : (M.submatrix id e).rank = M.rank := Matrix.rank_submatrix M (Equiv.refl α) e
  omega

/-- For a balanced partition `f` and matched pairs `(y j, z j)` (`f (y j) = true`,
`f (z j) = false`), the polynomial `∏ j, ∑ a : Fin N, X (y j, a) * X (z j, a)` has identity
set-multilinear coefficient matrix (after matching columns to rows via `ey` and `ez`). -/
private theorem smCoeffMatrix_pairProd_submatrix_eq_one {X F : Type*} {N m : ℕ}
    [Fintype X] [CommRing F]
    {f : X → Bool}
    (ey : Fin m ≃ {x : X // f x = true}) (ez : Fin m ≃ {x : X // f x = false}) :
    let φ : ({x : X // f x = true} → Fin N) ≃ ({x : X // f x = false} → Fin N) :=
      Equiv.arrowCongr (ey.symm.trans ez) (Equiv.refl (Fin N))
    (smCoeffMatrix N f (∏ j : Fin m, ∑ a : Fin N,
        (MvPolynomial.X ((ey j).1, a) : MvPolynomial (X × Fin N) F) *
          MvPolynomial.X ((ez j).1, a))).submatrix id φ = 1 := by
  classical
  intro φ
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, smCoeffMatrix_apply, Matrix.one_apply]
  rw [Fintype.prod_sum]
  simp only [MvPolynomial.coeff_sum]
  have hprod_mon : ∀ σ : Fin m → Fin N,
      (∏ j : Fin m, ((MvPolynomial.X ((ey j).1, σ j) : MvPolynomial (X × Fin N) F) *
          MvPolynomial.X ((ez j).1, σ j))) =
        MvPolynomial.monomial
          (∑ j : Fin m, Finsupp.single ((ey j).1, σ j) 1 +
            ∑ j : Fin m, Finsupp.single ((ez j).1, σ j) 1) (1 : F) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    have h1 : ∀ (g : Fin m → X × Fin N),
        (∏ j : Fin m, (MvPolynomial.X (g j) : MvPolynomial (X × Fin N) F)) =
          MvPolynomial.monomial (∑ j : Fin m, Finsupp.single (g j) 1) (1 : F) := by
      intro g
      have aux : ∀ s : Finset (Fin m),
          (∏ j ∈ s, (MvPolynomial.X (g j) : MvPolynomial (X × Fin N) F)) =
            MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (g j) 1) (1 : F) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      exact aux Finset.univ
    rw [h1 (fun j => ((ey j).1, σ j)), h1 (fun j => ((ez j).1, σ j)),
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [Finset.sum_congr rfl fun σ _ => by rw [hprod_mon σ, MvPolynomial.coeff_monomial]]
  -- Reindex `∑ x : {x // f x = true}` and `∑ x : {x // f x = false}` via `ey` and `ez`.
  have hrow_eq : (∑ x : {x : X // f x = true}, Finsupp.single (x.1, r x) (1 : ℕ)) =
      ∑ j : Fin m, Finsupp.single ((ey j).1, r (ey j)) 1 :=
    (Fintype.sum_equiv ey (fun j => Finsupp.single ((ey j).1, r (ey j)) (1 : ℕ))
      (fun x => Finsupp.single (x.1, r x) (1 : ℕ)) fun _ => rfl).symm
  have hcol_eq : (∑ x : {x : X // f x = false}, Finsupp.single (x.1, φ c x) (1 : ℕ)) =
      ∑ j : Fin m, Finsupp.single ((ez j).1, c (ey j)) 1 := by
    refine (Fintype.sum_equiv ez (fun j => Finsupp.single ((ez j).1, c (ey j)) (1 : ℕ))
      (fun x => Finsupp.single (x.1, φ c x) (1 : ℕ)) fun j => ?_).symm
    simp only [φ, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [hrow_eq, hcol_eq]
  have hmon_iff : ∀ σ : Fin m → Fin N,
      (∑ j : Fin m, Finsupp.single ((ey j).1, σ j) (1 : ℕ) +
        ∑ j : Fin m, Finsupp.single ((ez j).1, σ j) 1 =
      ∑ j : Fin m, Finsupp.single ((ey j).1, r (ey j)) 1 +
        ∑ j : Fin m, Finsupp.single ((ez j).1, c (ey j)) 1) ↔
      (σ = (fun j => r (ey j)) ∧ r = c) := by
    intro σ
    constructor
    · intro heq
      have h1 : ∀ j : Fin m, σ j = r (ey j) := by
        intro j
        have heval := congrArg (fun d : X × Fin N →₀ ℕ => d ((ey j).1, σ j)) heq
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at heval
        have hl1 : ∑ k : Fin m, (if ((ey k).1, σ k) = ((ey j).1, σ j) then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : (ey k).1 ≠ (ey j).1 := fun h => hkj (ey.injective (Subtype.ext h))
            simp [Prod.ext_iff, hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hl2 : ∑ k : Fin m, (if ((ez k).1, σ k) = ((ey j).1, σ j) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => by
            have hfx := congrArg (fun p : X × Fin N => f p.1) h
            rw [(ez k).2, (ey j).2] at hfx; exact Bool.noConfusion hfx
        have hr2 : ∑ k : Fin m,
            (if ((ez k).1, c (ey k)) = ((ey j).1, σ j) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => by
            have hfx := congrArg (fun p : X × Fin N => f p.1) h
            rw [(ez k).2, (ey j).2] at hfx; exact Bool.noConfusion hfx
        have hr1 : ∑ k : Fin m,
            (if ((ey k).1, r (ey k)) = ((ey j).1, σ j) then (1 : ℕ) else 0) =
            if r (ey j) = σ j then 1 else 0 := by
          rw [Finset.sum_eq_single j]
          · by_cases h : r (ey j) = σ j <;> simp [h, Prod.ext_iff]
          · intro k _ hkj
            have hne : (ey k).1 ≠ (ey j).1 := fun h => hkj (ey.injective (Subtype.ext h))
            simp [Prod.ext_iff, hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hl1, hl2, hr1, hr2] at heval
        by_contra hne
        simp [Ne.symm hne] at heval
      have h2 : ∀ j : Fin m, σ j = c (ey j) := by
        intro j
        have heval := congrArg (fun d : X × Fin N →₀ ℕ => d ((ez j).1, σ j)) heq
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at heval
        have hl1 : ∑ k : Fin m, (if ((ey k).1, σ k) = ((ez j).1, σ j) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => by
            have hfx := congrArg (fun p : X × Fin N => f p.1) h
            rw [(ey k).2, (ez j).2] at hfx; exact Bool.noConfusion hfx
        have hl2 : ∑ k : Fin m, (if ((ez k).1, σ k) = ((ez j).1, σ j) then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : (ez k).1 ≠ (ez j).1 := fun h => hkj (ez.injective (Subtype.ext h))
            simp [Prod.ext_iff, hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hr1 : ∑ k : Fin m,
            (if ((ey k).1, r (ey k)) = ((ez j).1, σ j) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => by
            have hfx := congrArg (fun p : X × Fin N => f p.1) h
            rw [(ey k).2, (ez j).2] at hfx; exact Bool.noConfusion hfx
        have hr2 : ∑ k : Fin m,
            (if ((ez k).1, c (ey k)) = ((ez j).1, σ j) then (1 : ℕ) else 0) =
            if c (ey j) = σ j then 1 else 0 := by
          rw [Finset.sum_eq_single j]
          · by_cases h : c (ey j) = σ j <;> simp [h, Prod.ext_iff]
          · intro k _ hkj
            have hne : (ez k).1 ≠ (ez j).1 := fun h => hkj (ez.injective (Subtype.ext h))
            simp [Prod.ext_iff, hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hl1, hl2, hr1, hr2] at heval
        by_contra hne
        simp [Ne.symm hne] at heval
      refine ⟨funext h1, funext fun x => ?_⟩
      have := (h1 (ey.symm x)).symm.trans (h2 (ey.symm x))
      simpa using this
    · rintro ⟨rfl, rfl⟩; rfl
  rw [Finset.sum_congr rfl fun σ _ => by rw [if_congr (hmon_iff σ) rfl rfl]]
  by_cases hrc : r = c
  · subst hrc
    simp
  · simp [hrc]

private abbrev smAffineLinearMap {X R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (ℓ : AffineLinear X R) : AffineLinear X S where
  const := φ ℓ.const
  coeff x := φ (ℓ.coeff x)

private theorem smAffineLinearMap_toMvPolynomial {X R S : Type*} [Fintype X]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (ℓ : AffineLinear X R) :
    (smAffineLinearMap φ ℓ).toMvPolynomial = MvPolynomial.map φ ℓ.toMvPolynomial := by
  simp [AffineLinear.toMvPolynomial_eq, map_add, map_sum, map_mul,
    MvPolynomial.map_C, MvPolynomial.map_X]

private abbrev smMlABPMap {X R S : Type*} [Fintype X] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (A : MlABP X R) : MlABP X S where
  size := A.size
  src := A.src
  snk := A.snk
  edge := A.edge
  acyclic := A.acyclic
  label u v := smAffineLinearMap φ (A.label u v)
  syntactic_multilinear p hp i j hi hj hij x hne := by
    have hne' : (A.label p[i] p[i + 1]).coeff x ≠ 0 := fun h0 => hne (by simp [h0])
    have h0 := A.syntactic_multilinear p hp i j hi hj hij x hne'
    simp [h0]

private theorem smMlABPMap_evalFromTo {X R S : Type*} [Fintype X]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (A : MlABP X R) (u v : Fin A.size) :
    (smMlABPMap φ A).evalFromTo u v = MvPolynomial.map φ (A.evalFromTo u v) := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [(smMlABPMap φ A).evalFromTo_eq u v, A.evalFromTo_eq u v, map_add, map_sum]
    congr 1
    · by_cases h : u = v <;> simp [h]
    · refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwv : A.edge w v = true
      · simp only [hwv, ↓reduceIte, map_mul]
        rw [ih w hwv, smAffineLinearMap_toMvPolynomial]
      · simp [hwv]

private theorem smMlABPMap_eval {X R S : Type*} [Fintype X] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (A : MlABP X R) :
    (smMlABPMap φ A).eval = MvPolynomial.map φ A.eval :=
  smMlABPMap_evalFromTo φ A A.src A.snk

private abbrev SetMultilinearABP.map {X R S : Type*} {N : ℕ} [Fintype X] [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (A : SetMultilinearABP X R N) : SetMultilinearABP X S N where
  toMlABP := smMlABPMap φ A.toMlABP
  block_disjoint p hp i j hi hj hij x a b hne := by
    have hne' : (A.label p[i] p[i + 1]).coeff (x, a) ≠ 0 := fun h0 => hne (by simp [h0])
    have h0 := A.block_disjoint p hp i j hi hj hij x a b hne'
    simp [h0]

private theorem isSetMultilinear_map {X R S : Type*} {N : ℕ} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {P : MvPolynomial (X × Fin N) R} (hP : IsSetMultilinear N P) :
    IsSetMultilinear N (MvPolynomial.map φ P) := by
  intro m hm x
  have hm' : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0; exact hm (by rw [MvPolynomial.coeff_map, h0, map_zero])
  exact hP m hm' x

/-- Specialization step of Section 5.5 part 2 for a `1`-balanced-chain set system `𝒴` over an
infinite field `F`. -/
private theorem full_rank_smabp_infinite_field_of_one_balanced {X F : Type*} {N : ℕ}
    [Fintype X] [DecidableEq X] [Field F] [Infinite F]
    (heven : Even (Fintype.card X)) {𝒴 : Finset (Finset X)} (h𝒴 : IsBalancedChain 1 𝒴) :
    ∃ (P : MvPolynomial (X × Fin N) F) (A : SetMultilinearABP X F N),
      IsSMFullRank N P ∧ A.size ≤ 𝒴.card + 𝒴.card ^ 2 * N ∧ A.toMlABP.eval = P := by
  classical
  set n := Fintype.card X
  obtain ⟨m, hm⟩ := heven
  have hn_eq : n = 2 * m := by omega
  -- Ensure `∅ ∈ 𝒴` and `Finset.univ ∈ 𝒴` from any balanced partition.
  obtain ⟨f₀, hf₀⟩ := balancedPartitions_nonempty_of_even ⟨m, hm⟩
  obtain ⟨C₀, hC₀, _⟩ := isBalancedChain_iff.mp h𝒴 f₀ (mem_balancedPartitions.mp hf₀)
  have hempty_mem : (∅ : Finset X) ∈ 𝒴 := by
    have : C₀ 0 = ∅ := Finset.card_eq_zero.mp (hC₀.2.1 0)
    exact this ▸ hC₀.1 0
  have huniv_mem : (Finset.univ : Finset X) ∈ 𝒴 := by
    have : C₀ (Fin.last n) = Finset.univ := Finset.eq_univ_of_card _ (hC₀.2.1 (Fin.last n))
    exact this ▸ hC₀.1 (Fin.last n)
  set K := 𝒴.card
  let eV : Fin K ≃ 𝒴 := (𝒴.equivFin).symm
  let src0 : Fin K := eV.symm ⟨∅, hempty_mem⟩
  let snk0 : Fin K := eV.symm ⟨Finset.univ, huniv_mem⟩
  have heV_src : (eV src0).1 = ∅ := by simp [src0]
  have heV_snk : (eV snk0).1 = Finset.univ := by simp [snk0]
  -- Vertex type: `V := Fin K ⊕ (Fin K × Fin K × Fin N)`, size `K + K * K * N`.
  let eIdx : Fin K ⊕ (Fin K × Fin K × Fin N) ≃ Fin (K + K * K * N) :=
    (Equiv.sumCongr (Equiv.refl (Fin K))
      ((Equiv.prodAssoc (Fin K) (Fin K) (Fin N)).symm.trans
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin N)) |>.trans finProdFinEquiv))).trans
      finSumFinEquiv
  let isStep2 (u v : Fin K) : Bool :=
    decide ((eV u).1 ⊆ (eV v).1 ∧ ((eV v).1 \ (eV u).1).card = 2)
  by_cases hn0 : n = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hn0
    let A0 : SetMultilinearABP X F N :=
      { size := 1
        src := 0
        snk := 0
        edge := fun _ _ => false
        acyclic := fun v hv => by cases hv with | single h => simp at h | tail _ h => simp at h
        label := fun _ _ => ⟨0, fun _ => 0⟩
        syntactic_multilinear := fun p hp i _ hi _ _ _ _ => by
          have := hp.2 i hi; simp at this
        block_disjoint := fun p hp i _ hi _ _ _ _ _ _ => by
          have := hp.2 i hi; simp at this }
    have hKpos : 1 ≤ K := Finset.card_pos.mpr ⟨∅, hempty_mem⟩
    refine ⟨1, A0, ⟨fun m _ x => IsEmpty.elim ‹IsEmpty X› x, fun f _ => ?_⟩,
      by dsimp only [A0]; nlinarith, ?_⟩
    · have hcard0 : Fintype.card ({x : X // f x = true} → Fin N) = 1 := by
        rw [Fintype.card_fun]; simp
      have he1 : ({x : X // f x = true} → Fin N) ≃ ({x : X // f x = false} → Fin N) :=
        { toFun := fun _ x => IsEmpty.elim ‹IsEmpty X› x.1
          invFun := fun _ x => IsEmpty.elim ‹IsEmpty X› x.1
          left_inv := fun g => funext fun x => IsEmpty.elim ‹IsEmpty X› x.1
          right_inv := fun g => funext fun x => IsEmpty.elim ‹IsEmpty X› x.1 }
      have hmat1 : (smCoeffMatrix N f (1 : MvPolynomial (X × Fin N) F)).submatrix id he1 = 1 := by
        ext r c
        have hrc : r = c := funext fun x => IsEmpty.elim ‹IsEmpty X› x.1
        subst hrc
        simp [smCoeffMatrix_apply]
      have hdet : ((smCoeffMatrix N f (1 : MvPolynomial (X × Fin N) F)).submatrix id he1).det ≠ 0 :=
        by rw [hmat1, Matrix.det_one]; exact one_ne_zero
      rw [sm_rank_eq_card_of_det_ne_zero _ he1 hdet, hcard0, show Fintype.card X / 2 = 0 by omega,
        pow_zero]
    · rw [MlABP.eval_eq_evalFromTo]
      simp only [A0]
      rw [MlABP.evalFromTo_eq]
      simp
  · -- Main case `n ≥ 2` (`X` is nonempty).
    have hXne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    let xDefault : X := Classical.choice hXne
    let pick1' (u v : Fin K) : X :=
      if h : isStep2 u v = true then
        ((eV v).1 \ (eV u).1).toList[0]'(by
          have h2 := (of_decide_eq_true h).2; rw [Finset.length_toList]; omega)
      else xDefault
    let pick2' (u v : Fin K) : X :=
      if h : isStep2 u v = true then
        ((eV v).1 \ (eV u).1).toList[1]'(by
          have h2 := (of_decide_eq_true h).2; rw [Finset.length_toList]; omega)
      else xDefault
    have hpick_spec : ∀ {u v : Fin K}, isStep2 u v = true →
        pick1' u v ≠ pick2' u v ∧
        (eV v).1 \ (eV u).1 = {pick1' u v, pick2' u v} := by
      intro u v h
      have hlen : ((eV v).1 \ (eV u).1).toList.length = 2 := by
        rw [Finset.length_toList]; exact (of_decide_eq_true h).2
      have hnd := Finset.nodup_toList ((eV v).1 \ (eV u).1)
      have hlist : ((eV v).1 \ (eV u).1).toList = [pick1' u v, pick2' u v] := by
        cases hl : ((eV v).1 \ (eV u).1).toList with
        | nil => simp [hl] at hlen
        | cons a l1 =>
          cases l1 with
          | nil => simp [hl] at hlen
          | cons b l2 =>
            cases l2 with
            | nil => simp [pick1', pick2', h, hl]
            | cons c l3 => simp [hl] at hlen
      rw [hlist] at hnd
      have hne : pick1' u v ≠ pick2' u v := by simpa using hnd
      refine ⟨hne, ?_⟩
      rw [← Finset.toList_toFinset ((eV v).1 \ (eV u).1), hlist]
      ext x; simp
    -- Ring of edge-pair weights `R = MvPolynomial (Fin K × Fin K) F`.
    let R := MvPolynomial (Fin K × Fin K) F
    let V := Fin K ⊕ (Fin K × Fin K × Fin N)
    let edgeV (w₁ w₂ : V) : Bool :=
      match w₁, w₂ with
      | Sum.inl u, Sum.inr (u', v, _) => decide (u = u' ∧ isStep2 u v = true)
      | Sum.inr (u, v, _), Sum.inl v' => decide (v = v' ∧ isStep2 u v = true)
      | _, _ => false
    let vsetV (w : V) : Finset X :=
      match w with
      | Sum.inl u => (eV u).1
      | Sum.inr (u, v, _) => insert (pick1' u v) (eV u).1
    have hstep_vset : ∀ w₁ w₂ : V, edgeV w₁ w₂ = true →
        vsetV w₁ ⊆ vsetV w₂ ∧ (vsetV w₂).card = (vsetV w₁).card + 1 := by
      intro w₁ w₂ h
      match w₁, w₂ with
      | Sum.inl u, Sum.inr (u', v, a) =>
        obtain ⟨rfl, h2⟩ := of_decide_eq_true h
        obtain ⟨_, hsdiff⟩ := hpick_spec h2
        have hx1_not : pick1' u v ∉ (eV u).1 := by
          have : pick1' u v ∈ (eV v).1 \ (eV u).1 := by rw [hsdiff]; simp
          exact (Finset.mem_sdiff.mp this).2
        exact ⟨Finset.subset_insert _ _, by simp [vsetV, hx1_not]⟩
      | Sum.inr (u, v, a), Sum.inl v' =>
        obtain ⟨rfl, h2⟩ := of_decide_eq_true h
        obtain ⟨hne, hsdiff⟩ := hpick_spec h2
        have hsub : (eV u).1 ⊆ (eV v).1 := (of_decide_eq_true h2).1
        have hx1_in : pick1' u v ∈ (eV v).1 := by
          have : pick1' u v ∈ (eV v).1 \ (eV u).1 := by rw [hsdiff]; simp
          exact (Finset.mem_sdiff.mp this).1
        have hx1_not : pick1' u v ∉ (eV u).1 := by
          have : pick1' u v ∈ (eV v).1 \ (eV u).1 := by rw [hsdiff]; simp
          exact (Finset.mem_sdiff.mp this).2
        have hcard_v : (eV v).1.card = (eV u).1.card + 2 := by
          have := Finset.card_sdiff_of_subset hsub
          have h2' := (of_decide_eq_true h2).2
          have hle := Finset.card_le_card hsub
          omega
        exact ⟨Finset.insert_subset hx1_in hsub, by simp [vsetV, hx1_not, hcard_v]⟩
      | Sum.inl _, Sum.inl _ => simp [edgeV] at h
      | Sum.inr _, Sum.inr _ => simp [edgeV] at h
    let labelV (w₁ w₂ : V) : AffineLinear (X × Fin N) R :=
      match w₁, w₂ with
      | Sum.inl u, Sum.inr (u', v, a) =>
        if u = u' ∧ isStep2 u v = true then
          ⟨0, fun p => if p = (pick1' u v, a) then MvPolynomial.X (u, v) else 0⟩
        else ⟨0, fun _ => 0⟩
      | Sum.inr (u, v, a), Sum.inl v' =>
        if v = v' ∧ isStep2 u v = true then
          ⟨0, fun p => if p = (pick2' u v, a) then 1 else 0⟩
        else ⟨0, fun _ => 0⟩
      | _, _ => ⟨0, fun _ => 0⟩
    have hlabel_block : ∀ w₁ w₂ : V, ∀ x a, edgeV w₁ w₂ = true →
        (labelV w₁ w₂).coeff (x, a) ≠ 0 → x ∈ vsetV w₂ \ vsetV w₁ := by
      intro w₁ w₂ x a he hne
      match w₁, w₂ with
      | Sum.inl u, Sum.inr (u', v, a') =>
        obtain ⟨rfl, h2⟩ := of_decide_eq_true he
        simp only [labelV, h2, and_self, ↓reduceIte] at hne
        have hp : (x, a) = (pick1' u v, a') := by
          by_contra hc; exact hne (by simp [hc])
        have hx : x = pick1' u v := congrArg Prod.fst hp
        subst hx
        obtain ⟨_, hsdiff⟩ := hpick_spec h2
        have hx1_not : pick1' u v ∉ (eV u).1 := by
          have : pick1' u v ∈ (eV v).1 \ (eV u).1 := by rw [hsdiff]; simp
          exact (Finset.mem_sdiff.mp this).2
        simp [vsetV, hx1_not]
      | Sum.inr (u, v, a'), Sum.inl v' =>
        obtain ⟨rfl, h2⟩ := of_decide_eq_true he
        simp only [labelV, h2, and_self, ↓reduceIte] at hne
        have hp : (x, a) = (pick2' u v, a') := by
          by_contra hc; exact hne (by simp [hc])
        have hx : x = pick2' u v := congrArg Prod.fst hp
        subst hx
        obtain ⟨hne12, hsdiff⟩ := hpick_spec h2
        have hx2_mem : pick2' u v ∈ (eV v).1 \ (eV u).1 := by rw [hsdiff]; simp
        simp [vsetV, (Finset.mem_sdiff.mp hx2_mem).1, (Finset.mem_sdiff.mp hx2_mem).2,
          Ne.symm hne12]
      | Sum.inl _, Sum.inl _ => simp [edgeV] at he
      | Sum.inr _, Sum.inr _ => simp [edgeV] at he
    -- Construct `A_R : SetMultilinearABP X R N`.
    let A_R : SetMultilinearABP X R N :=
      { size := K + K * K * N
        src := eIdx (Sum.inl src0)
        snk := eIdx (Sum.inl snk0)
        edge := fun i j => edgeV (eIdx.symm i) (eIdx.symm j)
        acyclic := fun i hi => by
          have hlt : ∀ a b, Relation.TransGen (fun x y => edgeV (eIdx.symm x) (eIdx.symm y) = true)
              a b → (vsetV (eIdx.symm a)).card < (vsetV (eIdx.symm b)).card := by
            intro a b h
            induction h with
            | single h1 => have := (hstep_vset _ _ h1).2; omega
            | tail _ h1 ih => have := (hstep_vset _ _ h1).2; omega
          exact lt_irrefl _ (hlt i i hi)
        label := fun i j => labelV (eIdx.symm i) (eIdx.symm j)
        syntactic_multilinear := fun p hp i j hi hj hij pair hne => by
          have hmono : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < p.length) →
              vsetV (eIdx.symm (p[a]'(by omega))) ⊆ vsetV (eIdx.symm p[b]) := by
            intro a b hab hb
            have aux : ∀ d, ∀ hd : a + d < p.length,
                vsetV (eIdx.symm (p[a]'(by omega))) ⊆ vsetV (eIdx.symm p[a + d]) := by
              intro d; induction d with
              | zero => intro _; exact Subset.rfl
              | succ d ih =>
                intro hd
                exact (ih (by omega)).trans (hstep_vset _ _ (hp.2 (a + d) hd)).1
            have hbeq : a + (b - a) = b := by omega
            have hres := aux (b - a) (by omega)
            simpa [hbeq] using hres
          have hx_i := hlabel_block _ _ pair.1 pair.2 (hp.2 i hi) hne
          by_contra hne2
          have hx_j := hlabel_block _ _ pair.1 pair.2 (hp.2 j hj) hne2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact (Finset.mem_sdiff.mp hx_j).2
              (hmono (i + 1) j (by omega) (by omega) (Finset.mem_sdiff.mp hx_i).1)
          · exact (Finset.mem_sdiff.mp hx_i).2
              (hmono (j + 1) i (by omega) (by omega) (Finset.mem_sdiff.mp hx_j).1)
        block_disjoint := fun p hp i j hi hj hij x a b hne => by
          have hmono : ∀ u v : ℕ, (huv : u ≤ v) → (hv : v < p.length) →
              vsetV (eIdx.symm (p[u]'(by omega))) ⊆ vsetV (eIdx.symm p[v]) := by
            intro u v huv hv
            have aux : ∀ d, ∀ hd : u + d < p.length,
                vsetV (eIdx.symm (p[u]'(by omega))) ⊆ vsetV (eIdx.symm p[u + d]) := by
              intro d; induction d with
              | zero => intro _; exact Subset.rfl
              | succ d ih =>
                intro hd
                exact (ih (by omega)).trans (hstep_vset _ _ (hp.2 (u + d) hd)).1
            have hveq : u + (v - u) = v := by omega
            have hres := aux (v - u) (by omega)
            simpa [hveq] using hres
          have hx_i := hlabel_block _ _ x a (hp.2 i hi) hne
          by_contra hne2
          have hx_j := hlabel_block _ _ x b (hp.2 j hj) hne2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact (Finset.mem_sdiff.mp hx_j).2
              (hmono (i + 1) j (by omega) (by omega) (Finset.mem_sdiff.mp hx_i).1)
          · exact (Finset.mem_sdiff.mp hx_i).2
              (hmono (j + 1) i (by omega) (by omega) (Finset.mem_sdiff.mp hx_j).1) }
    -- Prove set-multilinearity of `A_R.toMlABP.eval` by DAG induction on `w`.
    have hSM_eval : IsSetMultilinear N A_R.toMlABP.eval := by
      have hind : ∀ w : Fin A_R.size,
          ∀ d ∈ (A_R.toMlABP.evalFromTo A_R.src w).support,
          ∀ x : X, ∑ a : Fin N, d (x, a) = if x ∈ vsetV (eIdx.symm w) then 1 else 0 := by
        intro w
        induction w using A_R.toMlABP.wf_edge.induction with
        | h w ih =>
          intro d hd x
          rw [A_R.toMlABP.evalFromTo_eq] at hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
          · by_cases hsw : A_R.src = w
            · subst hsw
              simp only [↓reduceIte] at h1
              have hd0 : d = 0 := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at h1
                by_contra hne
                exact h1 (by simp [Ne.symm hne])
              subst hd0
              have hv0 : vsetV (eIdx.symm A_R.src) = ∅ := by simp [A_R, vsetV, heV_src]
              simp [hv0]
            · simp [hsw] at h1
          · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
            by_cases he : A_R.edge u w = true
            · simp only [he, ↓reduceIte] at hu
              obtain ⟨d₁, hd₁, d₂, hd₂, hadd⟩ :=
                Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
              have ih_u := ih u he d₁ hd₁ x
              -- Characterize `d₂` from `labelV (eIdx.symm u) (eIdx.symm w)`.
              have hd₂_gen : ∀ (uv wv : V), edgeV uv wv = true →
                  d₂ ∈ (labelV uv wv).toMvPolynomial.support →
                  ∃ (x₀ : X) (a₀ : Fin N),
                    x₀ ∈ vsetV wv \ vsetV uv ∧ d₂ = Finsupp.single (x₀, a₀) 1 := by
                intro uv wv he' hd₂'
                match uv, wv with
                | Sum.inl u0, Sum.inr (u0', v0, a0) =>
                  obtain ⟨rfl, h2⟩ := of_decide_eq_true he'
                  have hpoly : (labelV (Sum.inl u0) (Sum.inr (u0, v0, a0))).toMvPolynomial =
                      MvPolynomial.C (MvPolynomial.X (u0, v0) : R) *
                        MvPolynomial.X (pick1' u0 v0, a0) := by
                    simp only [AffineLinear.toMvPolynomial_eq, labelV, h2, and_self, ↓reduceIte,
                      map_zero, zero_add]
                    rw [Finset.sum_eq_single (pick1' u0 v0, a0)]
                    · simp
                    · intro p _ hp; simp [hp]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hpoly] at hd₂'
                  have hd₂_eq : d₂ = Finsupp.single (pick1' u0 v0, a0) 1 := by
                    by_contra hne
                    exact (MvPolynomial.mem_support_iff.mp hd₂')
                      (by simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Ne.symm hne])
                  obtain ⟨_, hsdiff⟩ := hpick_spec h2
                  have hx1_not : pick1' u0 v0 ∉ (eV u0).1 := by
                    have : pick1' u0 v0 ∈ (eV v0).1 \ (eV u0).1 := by rw [hsdiff]; simp
                    exact (Finset.mem_sdiff.mp this).2
                  exact ⟨pick1' u0 v0, a0, by simp [vsetV, hx1_not], hd₂_eq⟩
                | Sum.inr (u0, v0, a0), Sum.inl v0' =>
                  obtain ⟨rfl, h2⟩ := of_decide_eq_true he'
                  have hpoly : (labelV (Sum.inr (u0, v0, a0)) (Sum.inl v0)).toMvPolynomial =
                      MvPolynomial.X (pick2' u0 v0, a0) := by
                    simp only [AffineLinear.toMvPolynomial_eq, labelV, h2, and_self, ↓reduceIte,
                      map_zero, zero_add]
                    rw [Finset.sum_eq_single (pick2' u0 v0, a0)]
                    · simp
                    · intro p _ hp; simp [hp]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hpoly] at hd₂'
                  have hd₂_eq : d₂ = Finsupp.single (pick2' u0 v0, a0) 1 := by
                    by_contra hne
                    exact (MvPolynomial.mem_support_iff.mp hd₂')
                      (by simp [MvPolynomial.coeff_X, Ne.symm hne])
                  obtain ⟨hne12, hsdiff⟩ := hpick_spec h2
                  have hx2_mem : pick2' u0 v0 ∈ (eV v0).1 \ (eV u0).1 := by rw [hsdiff]; simp
                  exact ⟨pick2' u0 v0, a0, by
                    simp [vsetV, (Finset.mem_sdiff.mp hx2_mem).1,
                      (Finset.mem_sdiff.mp hx2_mem).2, Ne.symm hne12], hd₂_eq⟩
                | Sum.inl _, Sum.inl _ => simp [edgeV] at he'
                | Sum.inr _, Sum.inr _ => simp [edgeV] at he'
              obtain ⟨x₀, a₀, hx₀_sdiff, rfl⟩ := hd₂_gen (eIdx.symm u) (eIdx.symm w) he hd₂
              have hstep := hstep_vset (eIdx.symm u) (eIdx.symm w) he
              have hvset_eq : vsetV (eIdx.symm w) = insert x₀ (vsetV (eIdx.symm u)) := by
                have hx₀_mem := (Finset.mem_sdiff.mp hx₀_sdiff).1
                have hx₀_not := (Finset.mem_sdiff.mp hx₀_sdiff).2
                exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₀_mem hstep.1)
                  (by rw [Finset.card_insert_of_notMem hx₀_not, hstep.2])).symm
              rw [← hadd, hvset_eq]
              simp only [Finsupp.add_apply, Finset.sum_add_distrib, ih_u, Finsupp.single_apply]
              by_cases hxx : x = x₀
              · subst hxx
                have hxnot : x ∉ vsetV (eIdx.symm u) := (Finset.mem_sdiff.mp hx₀_sdiff).2
                simp [hxnot]
              · have hsum0 : ∑ a : Fin N, (if (x₀, a₀) = (x, a) then (1 : ℕ) else 0) = 0 :=
                  Finset.sum_eq_zero fun a _ => ite_eq_right_iff.mpr fun h =>
                    absurd (congrArg Prod.fst h).symm hxx
                rw [hsum0, add_zero]
                simp [hxx]
            · simp [he] at hu
      intro d hd x
      have h := hind A_R.snk d hd x
      have hsnk : vsetV (eIdx.symm A_R.snk) = Finset.univ := by simp [A_R, vsetV, heV_snk]
      rw [hsnk] at h
      simpa using h
    -- For every balanced partition `f`, exhibit a bijection `φ` making `det ≠ 0` in `R`.
    have hdet_each : ∀ f ∈ balancedPartitions X,
        ∃ φ : ({x : X // f x = true} → Fin N) ≃ ({x : X // f x = false} → Fin N),
          ((smCoeffMatrix N f A_R.toMlABP.eval).submatrix id φ).det ≠ 0 := by
      intro f hf_mem
      have hf : IsBalanced f := mem_balancedPartitions.mp hf_mem
      obtain ⟨C, hC, hCbal⟩ := isBalancedChain_iff.mp h𝒴 f hf
      -- Even-indexed sets `S r = C (2 * r)` satisfy `partSum f (S r) = 0`.
      let S (r : Fin (m + 1)) : Finset X := C ⟨2 * r.val, by simp [n, hn_eq]; omega⟩
      have hS_mem : ∀ r, S r ∈ 𝒴 := fun r => hC.1 _
      have hS_card : ∀ r, (S r).card = 2 * r.val := fun r => hC.2.1 _
      have hS_bal : ∀ r, partSum f (S r) = 0 := by
        intro r
        have h1 : (partSum f (S r)).natAbs ≤ 1 := hCbal _
        have h2 := partSum_eq_two_mul_filter_sub_card f (S r)
        rw [hS_card r] at h2
        omega
      have hS_pair : ∀ r : Fin m, ∃ (y : {x : X // f x = true}) (z : {x : X // f x = false}),
          S r.succ \ S r.castSucc = {y.1, z.1} := by
        intro r
        have hsub : S r.castSucc ⊆ S r.succ :=
          hC.2.2 _ _ (by change 2 * r.val ≤ 2 * (r.val + 1); omega)
        have hcard2 : (S r.succ \ S r.castSucc).card = 2 := by
          rw [Finset.card_sdiff_of_subset hsub, hS_card, hS_card]; simp; omega
        have hps0 : partSum f (S r.succ \ S r.castSucc) = 0 := by
          have hunion := Finset.union_sdiff_of_subset hsub
          have hdisj : Disjoint (S r.castSucc) (S r.succ \ S r.castSucc) :=
            disjoint_sdiff_self_right
          have hadd := partSum_union (f := f) hdisj
          rw [hunion, hS_bal, hS_bal] at hadd; omega
        obtain ⟨y, z, hne, heq⟩ := Finset.card_eq_two.mp hcard2
        have hsum_yz : signVal (f y) + signVal (f z) = 0 := by
          rw [heq, partSum_pair f hne] at hps0; exact hps0
        cases hfy : f y <;> cases hfz : f z <;> simp [hfy, hfz] at hsum_yz
        · exact ⟨⟨z, hfz⟩, ⟨y, hfy⟩, by rw [heq, Finset.pair_comm]⟩
        · exact ⟨⟨y, hfy⟩, ⟨z, hfz⟩, heq⟩
      choose y z hyz using hS_pair
      have hy_inj : Function.Injective y := by
        intro r₁ r₂ heq
        by_contra hne
        have hmem : ∀ r : Fin m, (y r).1 ∈ S r.succ \ S r.castSucc := fun r => by rw [hyz r]; simp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hsub : S r₁.succ ⊆ S r₂.castSucc :=
            hC.2.2 _ _ (by change 2 * (r₁.val + 1) ≤ 2 * r₂.val; omega)
          exact (Finset.mem_sdiff.mp (hmem r₂)).2
            (hsub (congrArg Subtype.val heq ▸ (Finset.mem_sdiff.mp (hmem r₁)).1))
        · have hsub : S r₂.succ ⊆ S r₁.castSucc :=
            hC.2.2 _ _ (by change 2 * (r₂.val + 1) ≤ 2 * r₁.val; omega)
          exact (Finset.mem_sdiff.mp (hmem r₁)).2
            (hsub (congrArg Subtype.val heq.symm ▸ (Finset.mem_sdiff.mp (hmem r₂)).1))
      have hz_inj : Function.Injective z := by
        intro r₁ r₂ heq
        by_contra hne
        have hmem : ∀ r : Fin m, (z r).1 ∈ S r.succ \ S r.castSucc := fun r => by rw [hyz r]; simp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hsub : S r₁.succ ⊆ S r₂.castSucc :=
            hC.2.2 _ _ (by change 2 * (r₁.val + 1) ≤ 2 * r₂.val; omega)
          exact (Finset.mem_sdiff.mp (hmem r₂)).2
            (hsub (congrArg Subtype.val heq ▸ (Finset.mem_sdiff.mp (hmem r₁)).1))
        · have hsub : S r₂.succ ⊆ S r₁.castSucc :=
            hC.2.2 _ _ (by change 2 * (r₂.val + 1) ≤ 2 * r₁.val; omega)
          exact (Finset.mem_sdiff.mp (hmem r₁)).2
            (hsub (congrArg Subtype.val heq.symm ▸ (Finset.mem_sdiff.mp (hmem r₂)).1))
      have hcard_y : Fintype.card {x : X // f x = true} = m := by
        rw [Fintype.card_subtype]; have := (isBalanced_iff_card_filter f).mp hf; omega
      have hcard_z : Fintype.card {x : X // f x = false} = m := by
        rw [Fintype.card_subtype]; have := (isBalanced_iff_card_false f).mp hf; omega
      let ey : Fin m ≃ {x : X // f x = true} :=
        Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card y).mpr
          ⟨hy_inj, by simp [hcard_y]⟩)
      let ez : Fin m ≃ {x : X // f x = false} :=
        Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr
          ⟨hz_inj, by simp [hcard_z]⟩)
      let φ : ({x : X // f x = true} → Fin N) ≃ ({x : X // f x = false} → Fin N) :=
        Equiv.arrowCongr (ey.symm.trans ez) (Equiv.refl (Fin N))
      refine ⟨φ, ?_⟩
      -- Specialize weights `a : Fin K × Fin K → F` to activate the chain `S 0 → … → S m`.
      let a : Fin K × Fin K → F := fun p =>
        if ∃ r : Fin m, (eV p.1).1 = S r.castSucc ∧ (eV p.2).1 = S r.succ then 1 else 0
      let A_F : SetMultilinearABP X F N := A_R.map (MvPolynomial.eval a)
      -- Prove by induction on `r ≤ m` that at `inl v` with `|(eV v).1| = 2r`, `evalFromTo` is
      -- the partial product if `(eV v).1 = S r`, and `0` otherwise.
      have hspec : ∀ r : Fin (m + 1), ∀ v : Fin K, (eV v).1.card = 2 * r.val →
          A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl v)) =
            if (eV v).1 = S r then
              ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r.val),
                ∑ c : Fin N, (MvPolynomial.X ((y j).1, c) : MvPolynomial (X × Fin N) F) *
                  MvPolynomial.X ((z j).1, c)
            else 0 := by
        have haux : ∀ r : ℕ, ∀ hr : r < m + 1, ∀ v : Fin K, (eV v).1.card = 2 * r →
            A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl v)) =
              if (eV v).1 = S ⟨r, hr⟩ then
                ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
                  ∑ c : Fin N, (MvPolynomial.X ((y j).1, c) : MvPolynomial (X × Fin N) F) *
                    MvPolynomial.X ((z j).1, c)
              else 0 := by
          intro r
          induction r with
          | zero =>
            intro hr v hv
            have hv0 : (eV v).1 = ∅ := Finset.card_eq_zero.mp hv
            have hS0 : S 0 = ∅ := Finset.card_eq_zero.mp (hS_card 0)
            have hv_src : eIdx (Sum.inl v) = A_F.src := by
              change eIdx (Sum.inl v) = eIdx (Sum.inl src0)
              congr 1; congr 1
              exact eV.injective (Subtype.ext (hv0.trans heV_src.symm))
            rw [hv_src, A_F.toMlABP.evalFromTo_eq]
            have hno_in : ∀ w : Fin A_F.size, A_F.edge w A_F.src = false := by
              intro w
              by_contra hne
              have he : A_F.edge w A_F.src = true := Bool.eq_true_of_not_eq_false hne
              have hcard := (hstep_vset (eIdx.symm w) (eIdx.symm A_F.src) he).2
              have hsrc_v : (vsetV (eIdx.symm A_F.src)).card = 0 := by
                simp [A_F, A_R, vsetV, heV_src]
              omega
            simp [hno_in, hv0, hS0]
          | succ r ih =>
            intro hr v hv
            let rk : Fin m := ⟨r, by omega⟩
            have hne_src : A_F.src ≠ eIdx (Sum.inl v) := by
              intro h
              have hv_eq : src0 = v := Sum.inl.inj (eIdx.injective h)
              rw [← hv_eq, heV_src, Finset.card_empty] at hv; omega
            rw [A_F.toMlABP.evalFromTo_eq]
            simp only [hne_src, ↓reduceIte, zero_add]
            -- Reindex the sum over `w : Fin A_F.size` to `w : V` via `eIdx`.
            rw [← Fintype.sum_equiv eIdx
              (fun w : V => if A_F.edge (eIdx w) (eIdx (Sum.inl v)) = true then
                A_F.toMlABP.evalFromTo A_F.src (eIdx w) *
                  (A_F.label (eIdx w) (eIdx (Sum.inl v))).toMvPolynomial else 0)
              (fun w : Fin A_F.size => if A_F.edge w (eIdx (Sum.inl v)) = true then
                A_F.toMlABP.evalFromTo A_F.src w *
                  (A_F.label w (eIdx (Sum.inl v))).toMvPolynomial else 0)
              fun _ => rfl]
            rw [Fintype.sum_sum_type]
            have hleft0 : ∑ u : Fin K,
                (if A_F.edge (eIdx (Sum.inl u)) (eIdx (Sum.inl v)) = true then
                  A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl u)) *
                    (A_F.label (eIdx (Sum.inl u)) (eIdx (Sum.inl v))).toMvPolynomial
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              have : A_F.edge (eIdx (Sum.inl u)) (eIdx (Sum.inl v)) = false := by
                simp [A_F, A_R, edgeV]
              simp [this]
            rw [hleft0, zero_add, Fintype.sum_prod_type]
            have hmid : ∀ u : Fin K,
                (∑ q : Fin K × Fin N,
                  if A_F.edge (eIdx (Sum.inr (u, q))) (eIdx (Sum.inl v)) = true then
                    A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inr (u, q))) *
                      (A_F.label (eIdx (Sum.inr (u, q))) (eIdx (Sum.inl v))).toMvPolynomial
                  else 0) =
                if isStep2 u v = true then
                  ∑ c : Fin N,
                    A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl u)) *
                      (MvPolynomial.C (a (u, v)) * MvPolynomial.X (pick1' u v, c)) *
                      MvPolynomial.X (pick2' u v, c)
                else 0 := by
              intro u
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
              · by_cases h2 : isStep2 u v = true
                · simp only [h2, ↓reduceIte]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  have he2 : A_F.edge (eIdx (Sum.inr (u, v, c))) (eIdx (Sum.inl v)) = true := by
                    simp [A_F, A_R, edgeV, h2]
                  simp only [he2, ↓reduceIte]
                  -- Evaluate `evalFromTo src (inr (u, v, c))`: unique in-neighbor is `inl u`!
                  have hmid_val : A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inr (u, v, c))) =
                      A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl u)) *
                        (MvPolynomial.C (a (u, v)) * MvPolynomial.X (pick1' u v, c)) := by
                    rw [A_F.toMlABP.evalFromTo_eq]
                    have hne : A_F.src ≠ eIdx (Sum.inr (u, v, c)) := fun h => by
                      have h' := eIdx.injective h
                      cases h'
                    simp only [hne, ↓reduceIte, zero_add]
                    rw [Finset.sum_eq_single (eIdx (Sum.inl u))]
                    · have he1 : A_F.edge (eIdx (Sum.inl u)) (eIdx (Sum.inr (u, v, c))) = true :=
                        by simp [A_F, A_R, edgeV, h2]
                      simp only [he1, ↓reduceIte]
                      congr 1
                      simp only [A_F, A_R, AffineLinear.toMvPolynomial_eq, Equiv.symm_apply_apply,
                        labelV, h2, and_self, ↓reduceIte, map_zero, zero_add]
                      rw [Finset.sum_eq_single (pick1' u v, c)]
                      · simp
                      · intro p _ hp; simp [hp]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro w _ hw
                      have hfalse : A_F.edge w (eIdx (Sum.inr (u, v, c))) = false := by
                        have : eIdx.symm w ≠ Sum.inl u := fun h =>
                          hw (eIdx.symm.injective (by simpa using h))
                        match hwm : eIdx.symm w with
                        | Sum.inl u' =>
                          have hu' : u' ≠ u := fun h => this (by rw [hwm, h])
                          simp [A_F, A_R, edgeV, hwm, hu']
                        | Sum.inr _ =>
                          simp [A_F, A_R, edgeV, hwm]
                      simp [hfalse]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  have hlab2 : (A_F.label (eIdx (Sum.inr (u, v, c)))
                      (eIdx (Sum.inl v))).toMvPolynomial = MvPolynomial.X (pick2' u v, c) := by
                    simp only [A_F, A_R, AffineLinear.toMvPolynomial_eq, Equiv.symm_apply_apply,
                      labelV, h2, and_self, ↓reduceIte, map_zero, zero_add]
                    rw [Finset.sum_eq_single (pick2' u v, c)]
                    · simp
                    · intro p _ hp; simp [hp]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hmid_val, hlab2]
                · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                  refine Finset.sum_eq_zero fun c _ => ?_
                  have : A_F.edge (eIdx (Sum.inr (u, v, c))) (eIdx (Sum.inl v)) = false := by
                    simp [A_F, A_R, edgeV, h2]
                  simp [this]
              · intro v' _ hv'
                refine Finset.sum_eq_zero fun c _ => ?_
                have : A_F.edge (eIdx (Sum.inr (u, v', c))) (eIdx (Sum.inl v)) = false := by
                  simp [A_F, A_R, edgeV, hv']
                simp [this]
              · intro h; exact absurd (Finset.mem_univ v) h
            rw [Finset.sum_congr rfl fun u _ => hmid u]
            let uStar : Fin K := eV.symm ⟨S rk.castSucc, hS_mem _⟩
            have huStar_eq : (eV uStar).1 = S rk.castSucc := by simp [uStar]
            have hterms0 : ∀ u : Fin K, u ≠ uStar →
                (if isStep2 u v = true then
                  ∑ c : Fin N, A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl u)) *
                    (MvPolynomial.C (a (u, v)) * MvPolynomial.X (pick1' u v, c)) *
                    MvPolynomial.X (pick2' u v, c) else 0) = 0 := by
              intro u hu
              by_cases h2 : isStep2 u v = true
              · simp only [h2, ↓reduceIte]
                have hcard_u : (eV u).1.card = 2 * r := by
                  have hsub := (of_decide_eq_true h2).1
                  have hd := (of_decide_eq_true h2).2
                  have := Finset.card_sdiff_of_subset hsub
                  have := Finset.card_le_card hsub
                  omega
                have hu_ne : (eV u).1 ≠ S ⟨r, by omega⟩ := fun heq =>
                  hu (eV.injective (Subtype.ext (heq.trans huStar_eq.symm)))
                rw [ih (by omega) u hcard_u]
                simp [hu_ne]
              · simp [h2]
            rw [Finset.sum_eq_single uStar (fun u _ hu => hterms0 u hu)
              (fun h => absurd (Finset.mem_univ uStar) h)]
            by_cases hv_eq : (eV v).1 = S ⟨r + 1, hr⟩
            · simp only [hv_eq, ↓reduceIte]
              have h2 : isStep2 uStar v = true := by
                simp only [isStep2, decide_eq_true_eq, huStar_eq, hv_eq]
                have hsub : S rk.castSucc ⊆ S ⟨r + 1, hr⟩ :=
                  hC.2.2 _ _ (by change 2 * r ≤ 2 * (r + 1); omega)
                refine ⟨hsub, ?_⟩
                rw [Finset.card_sdiff_of_subset hsub, hS_card, hS_card]; simp [rk]; omega
              have ha1 : a (uStar, v) = 1 := by
                have hex : ∃ r' : Fin m, (eV uStar).1 = S r'.castSucc ∧ (eV v).1 = S r'.succ :=
                  ⟨rk, huStar_eq, hv_eq⟩
                simp [a, hex]
              have hih_u : A_F.toMlABP.evalFromTo A_F.src (eIdx (Sum.inl uStar)) =
                  ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
                    ∑ c : Fin N, (MvPolynomial.X ((y j).1, c) : MvPolynomial (X × Fin N) F) *
                      MvPolynomial.X ((z j).1, c) := by
                have hcard_u : (eV uStar).1.card = 2 * r := by rw [huStar_eq, hS_card]; rfl
                have hceq : S rk.castSucc = S ⟨r, by omega⟩ := rfl
                rw [ih (by omega) uStar hcard_u, huStar_eq, hceq]
                simp
              have hpair_prod : ∀ c : Fin N,
                  (MvPolynomial.X (pick1' uStar v, c) : MvPolynomial (X × Fin N) F) *
                    MvPolynomial.X (pick2' uStar v, c) =
                  MvPolynomial.X ((y rk).1, c) * MvPolynomial.X ((z rk).1, c) := by
                intro c
                obtain ⟨hne12, hsdiff⟩ := hpick_spec h2
                rw [huStar_eq, hv_eq] at hsdiff
                have hyz_rk := hyz rk
                have hsdiff_eq : ({pick1' uStar v, pick2' uStar v} : Finset X) =
                    {(y rk).1, (z rk).1} := hsdiff.symm.trans hyz_rk
                have h1in : pick1' uStar v ∈ ({(y rk).1, (z rk).1} : Finset X) := by
                  rw [← hsdiff_eq]; simp
                have h2in : pick2' uStar v ∈ ({(y rk).1, (z rk).1} : Finset X) := by
                  rw [← hsdiff_eq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
                rcases h1in with h1y | h1z <;> rcases h2in with h2y | h2z
                · exact absurd (h1y.trans h2y.symm) hne12
                · rw [h1y, h2z]
                · rw [h1z, h2y, mul_comm]
                · exact absurd (h1z.trans h2z.symm) hne12
              have hfilt_eq : Finset.univ.filter (fun j : Fin m => j.val < r + 1) =
                  insert rk (Finset.univ.filter (fun j : Fin m => j.val < r)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hlt
                  by_cases hj : j.val = r
                  · exact Or.inl (Fin.ext hj)
                  · exact Or.inr (by omega)
                · rintro (rfl | hlt)
                  · simp [rk]
                  · omega
              have hrk_not : rk ∉ Finset.univ.filter (fun j : Fin m => j.val < r) := by
                simp [rk]
              simp only [h2, ↓reduceIte, ha1, map_one, one_mul, hih_u]
              rw [hfilt_eq, Finset.prod_insert hrk_not, mul_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_assoc, hpair_prod c]
            · simp only [hv_eq, ↓reduceIte]
              by_cases h2 : isStep2 uStar v = true
              · simp only [h2, ↓reduceIte]
                have ha0 : a (uStar, v) = 0 := by
                  have hnot : ¬ ∃ r' : Fin m,
                      (eV uStar).1 = S r'.castSucc ∧ (eV v).1 = S r'.succ := by
                    rintro ⟨r', hr'1, hr'2⟩
                    have hreq : r' = rk := by
                      have hc := congrArg Finset.card (huStar_eq.symm.trans hr'1)
                      rw [hS_card, hS_card] at hc
                      exact Fin.ext (by simp [rk] at hc ⊢; omega)
                    subst hreq
                    exact hv_eq hr'2
                  simp [a, hnot]
                simp [ha0]
              · simp [h2]
        exact fun r v hv => haux r.val r.isLt v hv
      have hsnk_eval : A_F.toMlABP.eval =
          ∏ j : Fin m, ∑ c : Fin N,
            (MvPolynomial.X ((y j).1, c) : MvPolynomial (X × Fin N) F) *
              MvPolynomial.X ((z j).1, c) := by
        have h := hspec (Fin.last m) snk0 (by rw [heV_snk, Finset.card_univ]; simp [n, hn_eq])
        have hSm : S (Fin.last m) = Finset.univ := by
          have : (⟨2 * (Fin.last m).val, by simp [n, hn_eq]⟩ : Fin (Fintype.card X + 1)) =
              Fin.last (Fintype.card X) := Fin.ext (by simp [n, hn_eq])
          exact Finset.eq_univ_of_card _ (hS_card (Fin.last m) |>.trans (by simp [n, hn_eq]))
        have hfilt : Finset.univ.filter (fun j : Fin m => j.val < (Fin.last m).val) = Finset.univ :=
          by ext j; simp
        simpa [MlABP.eval_eq_evalFromTo, A_F, A_R, heV_snk, hSm, hfilt] using h
      have hmat_eval :
          ((smCoeffMatrix N f A_R.toMlABP.eval).submatrix id φ).map (MvPolynomial.eval a) = 1 := by
        have h1 : ((smCoeffMatrix N f A_R.toMlABP.eval).submatrix id φ).map (MvPolynomial.eval a) =
            (smCoeffMatrix N f A_F.toMlABP.eval).submatrix id φ := by
          ext r c
          have hev : A_F.toMlABP.eval = MvPolynomial.map (MvPolynomial.eval a) A_R.toMlABP.eval :=
            smMlABPMap_eval (MvPolynomial.eval a) A_R.toMlABP
          simp [hev, smCoeffMatrix_map]
        rw [h1, hsnk_eval]
        exact smCoeffMatrix_pairProd_submatrix_eq_one ey ez
      intro hdet0
      have h1 := congrArg (MvPolynomial.eval a) hdet0
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmat_eval, Matrix.det_one, map_zero] at h1
      exact one_ne_zero h1
    choose φ hφ_det using hdet_each
    let Q : R := ∏ f ∈ (balancedPartitions X).attach,
      ((smCoeffMatrix N f.1 A_R.toMlABP.eval).submatrix id (φ f.1 f.2)).det
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hφ_det f.1 f.2
    obtain ⟨S_inf, hS_card⟩ := Infinite.exists_subset_card_eq F (Q.totalDegree + 1)
    obtain ⟨a, _, ha_ne⟩ :=
      MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hQ_ne
        (by omega : Q.totalDegree < S_inf.card)
    let A_F : SetMultilinearABP X F N := A_R.map (MvPolynomial.eval a)
    refine ⟨A_F.toMlABP.eval, A_F, ⟨?_, ?_⟩, ?_, rfl⟩
    · rw [show A_F.toMlABP.eval = MvPolynomial.map (MvPolynomial.eval a) A_R.toMlABP.eval from
        smMlABPMap_eval _ _]
      exact isSetMultilinear_map _ hSM_eval
    · intro f hf
      have hf_mem : f ∈ balancedPartitions X := mem_balancedPartitions.mpr hf
      have hdet_a : ((smCoeffMatrix N f A_F.toMlABP.eval).submatrix id (φ f hf_mem)).det ≠ 0 := by
        have hfactor_ne : MvPolynomial.eval a
            ((smCoeffMatrix N f A_R.toMlABP.eval).submatrix id (φ f hf_mem)).det ≠ 0 := by
          intro h0; apply ha_ne
          simp only [Q, map_prod]
          exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨f, hf_mem⟩) h0
        have hmat : (smCoeffMatrix N f A_F.toMlABP.eval).submatrix id (φ f hf_mem) =
            ((smCoeffMatrix N f A_R.toMlABP.eval).submatrix id (φ f hf_mem)).map
              (MvPolynomial.eval a) := by
          ext r c
          have hev : A_F.toMlABP.eval = MvPolynomial.map (MvPolynomial.eval a) A_R.toMlABP.eval :=
            smMlABPMap_eval _ _
          simp [hev, smCoeffMatrix_map]
        rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact hfactor_ne
      have hrank := sm_rank_eq_card_of_det_ne_zero (smCoeffMatrix N f A_F.toMlABP.eval)
        (φ f hf_mem) hdet_a
      rw [hrank, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
      have hbal := (isBalanced_iff_card_filter f).mp hf
      congr 1; omega
    · simp only [A_F, A_R, sq]; exact le_rfl

/-- **Section 5.5 (second part of Theorem 3, set-multilinear case)**: given an `l`-balanced-chain
set system `𝒳` over an even-sized finite variable set `X`, any block size `N`, and any infinite
field `F`, there exists a full-rank set-multilinear polynomial `P ∈ F[X × Fin N]` computed by a
`SetMultilinearABP X F N` of size at most `M + M² · N` where `M = |𝒳| · ∑_{j ≤ l} C(|X|, j)`. -/
theorem theorem_balanced_chain_to_smabp {X F : Type*} {N : ℕ} [Fintype X] [DecidableEq X] [Field F]
    [Infinite F] (heven : Even (Fintype.card X)) {l : ℕ} {𝒳 : Finset (Finset X)}
    (h𝒳 : IsBalancedChain l 𝒳) :
    let M := 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j
    ∃ (P : MvPolynomial (X × Fin N) F) (A : SetMultilinearABP X F N),
      IsSMFullRank N P ∧ A.size ≤ M + M ^ 2 * N ∧ A.toMlABP.eval = P := by
  intro M
  obtain ⟨𝒴, h𝒴_bal, h𝒴_card⟩ := lemma15_reduce_balance_to_one heven h𝒳
  obtain ⟨P, A, hfull, hA_size, hA_eval⟩ :=
    full_rank_smabp_infinite_field_of_one_balanced (F := F) (N := N) heven h𝒴_bal
  refine ⟨P, A, hfull, hA_size.trans ?_, hA_eval⟩
  have hsq : 𝒴.card ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h𝒴_card 2
  have hmul : 𝒴.card ^ 2 * N ≤ M ^ 2 * N := Nat.mul_le_mul_right N hsq
  omega

/-- **Section 5.5 (tight `N = n^{Θ(1)}` characterization)**: for even `n = |X| ≥ 2`, block size
`N = n ^ d` (`d ≥ 1`), and parameter `c ≥ 1` over any infinite field `F`:
1. Any `SetMultilinearABP X F N` of size `s ≤ n ^ c` computing a full-rank set-multilinear
   polynomial yields a `k`-balanced-chain set system of size `≤ 3 n^{2c + 1}` with
   `k ≤ 2 (c + 1) + 2`.
2. Conversely, any `c`-balanced-chain set system of size `≤ n ^ c` yields a full-rank
   set-multilinear polynomial computed by a `SetMultilinearABP X F N` of size at most
   `2 n^{4c + d + 2}`. -/
theorem theorem_set_multilinear_tight_char {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    [Infinite F] (heven : Even (Fintype.card X)) (hn : 2 ≤ Fintype.card X)
    {d c : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c) :
    let n := Fintype.card X
    let N := n ^ d
    (∀ (A : SetMultilinearABP X F N), A.size ≤ n ^ c →
        IsSMFullRank N A.toMlABP.eval →
        ∃ (𝒳 : Finset (Finset X)) (k : ℕ),
          𝒳.card ≤ 3 * n ^ (2 * c + 1) ∧ k ≤ 2 * (c + 1) + 2 ∧ IsBalancedChain k 𝒳) ∧
    (∀ {𝒳 : Finset (Finset X)}, IsBalancedChain c 𝒳 → 𝒳.card ≤ n ^ c →
        ∃ (P : MvPolynomial (X × Fin N) F) (A : SetMultilinearABP X F N),
          IsSMFullRank N P ∧ A.size ≤ 2 * n ^ (4 * c + d + 2) ∧ A.toMlABP.eval = P) := by
  classical
  intro n N
  constructor
  · intro A hs_hi hfull
    have hN : 2 ≤ N := le_trans hn (Nat.le_self_pow (by omega) n)
    have halmost : IsSMAlmostFullRank N 1 1 A.toMlABP.eval := by
      refine ⟨hfull.1, ?_⟩
      rw [balancedProb_eq_div]
      have hpos : (0 : ℝ) < (balancedPartitions X).card := by
        exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
      have hfilt : (balancedPartitions X).filter
          (fun f => (1 : ℝ) * (N : ℝ) ^ (n / 2) ≤ ((smCoeffMatrix N f A.toMlABP.eval).rank : ℝ)) =
          balancedPartitions X := by
        rw [Finset.filter_eq_self]
        intro f hf; rw [one_mul, hfull.2 f (mem_balancedPartitions.mp hf)]; norm_cast
      rw [hfilt, div_self hpos.ne']
    obtain ⟨𝒳, k, hcard, hk_log, havg⟩ :=
      theorem_smabp_to_balanced_chain hn hN (ε := 1) (by norm_num) le_rfl A halmost
    refine ⟨𝒳, k, ?_, ?_, ?_⟩
    · calc 𝒳.card ≤ 3 * A.size ^ 2 * n := hcard
        _ ≤ 3 * (n ^ c) ^ 2 * n := by
            have := Nat.pow_le_pow_left hs_hi 2; nlinarith
        _ = 3 * n ^ (2 * c + 1) := by rw [← pow_mul, mul_comm c 2, mul_assoc, ← pow_succ]
    · have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogN : Real.log (N : ℝ) = (d : ℝ) * Real.log (n : ℝ) := by
        simp only [N, Nat.cast_pow, Real.log_pow]
      have hsn_le : (A.size : ℝ) * (n : ℝ) / 1 ≤ (n : ℝ) ^ (c + 1) := by
        rw [div_one, pow_succ]
        have : (A.size : ℝ) ≤ (n : ℝ) ^ c := by exact_mod_cast hs_hi
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      have hlog_sn : Real.log ((A.size : ℝ) * (n : ℝ) / 1) ≤
          ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by
          have : 1 ≤ A.size := Fin.pos A.src; positivity) hsn_le
        rwa [Real.log_pow] at h1
      have hdiv_le : Real.log ((A.size : ℝ) * (n : ℝ) / 1) / Real.log (N : ℝ) ≤ (c + 1 : ℕ) := by
        rw [hlogN, div_le_iff₀ (by positivity)]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h1 : Real.log (n : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) := by nlinarith
        have h2 : ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
            ((c + 1 : ℕ) : ℝ) * ((d : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hk_log' : (k : ℝ) ≤
          2 * (Real.log ((A.size : ℝ) * (n : ℝ) / 1) / Real.log (N : ℝ)) + 2 := hk_log
      have hkR : (k : ℝ) ≤ ((2 * (c + 1) + 2 : ℕ) : ℝ) := by
        push_cast at hdiv_le ⊢; linarith
      exact_mod_cast hkR
    · rw [isBalancedChain_iff]
      intro f hf
      have hpos : (0 : ℝ) < (balancedPartitions X).card := by
        exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
      have hprob1 : balancedProb X (fun g => HasBalancedChainReal 𝒳 g (k : ℝ)) = 1 := by
        refine le_antisymm ?_ havg
        rw [balancedProb_eq_div, div_le_one hpos]
        exact_mod_cast Finset.card_filter_le _ _
      rw [balancedProb_eq_div] at hprob1
      have hcard_eq : ((balancedPartitions X).filter
          (fun g => HasBalancedChainReal 𝒳 g (k : ℝ))).card = (balancedPartitions X).card := by
        exact_mod_cast (div_eq_one_iff_eq hpos.ne').mp hprob1
      have hfilt_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (le_of_eq hcard_eq.symm)
      have hmem :
          f ∈ (balancedPartitions X).filter (fun g => HasBalancedChainReal 𝒳 g (k : ℝ)) := by
        rw [hfilt_eq]; exact mem_balancedPartitions.mpr hf
      exact hasBalancedChainReal_natCast_iff.mp (Finset.mem_filter.mp hmem).2
  · intro 𝒳 h𝒳 h𝒳_card
    obtain ⟨P, A, hfull, hA_size, hA_eval⟩ :=
      theorem_balanced_chain_to_smabp (F := F) (N := N) heven h𝒳
    refine ⟨P, A, hfull, hA_size.trans ?_, hA_eval⟩
    set M := 𝒳.card * ∑ j ∈ Finset.range (c + 1), n.choose j
    have hsum_ch' : ∑ j ∈ Finset.range (c + 1), n.choose j ≤ n ^ (c + 1) := by
      have hn_pos : 0 < n := by change 0 < Fintype.card X; omega
      by_cases hcn : c + 1 ≤ n
      · calc ∑ j ∈ Finset.range (c + 1), n.choose j
            ≤ ∑ _j ∈ Finset.range (c + 1), n ^ c := Finset.sum_le_sum fun j hj => by
              have hch : n.choose j ≤ n ^ j := by
                rw [Nat.choose_eq_descFactorial_div_factorial]
                exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n j)
              exact hch.trans (Nat.pow_le_pow_right hn_pos (by rw [Finset.mem_range] at hj; omega))
          _ = (c + 1) * n ^ c := by simp
          _ ≤ n * n ^ c := Nat.mul_le_mul_right _ hcn
          _ = n ^ (c + 1) := (pow_succ' n c).symm
      · have hsub : ∑ j ∈ Finset.range (c + 1), n.choose j =
            ∑ j ∈ Finset.range (n + 1), n.choose j := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
          rw [Finset.mem_range] at hj
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [hsub, Nat.sum_range_choose]
        exact (Nat.pow_le_pow_left hn n).trans (Nat.pow_le_pow_right hn_pos (by omega))
    have hM_le : M ≤ n ^ (2 * c + 1) := by
      calc M ≤ n ^ c * n ^ (c + 1) := Nat.mul_le_mul h𝒳_card hsum_ch'
        _ = n ^ (2 * c + 1) := by rw [← pow_add]; congr 1; omega
    have hM_le2 : M ≤ n ^ (4 * c + d + 2) :=
      hM_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hM2N_le : M ^ 2 * N ≤ n ^ (4 * c + d + 2) := by
      calc M ^ 2 * N ≤ (n ^ (2 * c + 1)) ^ 2 * n ^ d :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM_le 2)
        _ = n ^ (4 * c + d + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    omega

end BalancedToSM


/-! ### 5. Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint non-vacuity witness for `IsFullRank`, `MlABP`, and `ArithFormula`**: over `ℚ` on
`Fin 2`, `X 0 + X 1` is a full-rank multilinear polynomial computed simultaneously by an explicit
size-2 syntactically multilinear ABP and a size-3 syntactically multilinear formula. -/
theorem nonvacuity_fullRank_mlabp_and_formula :
    ∃ (P : MvPolynomial (Fin 2) ℚ) (A : MlABP (Fin 2) ℚ) (Φ : ArithFormula (Fin 2) ℚ),
      IsFullRank P ∧ A.eval = P ∧ A.size = 2 ∧
      Φ.IsSyntacticMultilinear ∧ Φ.eval = P ∧ Φ.size = 3 := by
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
  let A : MlABP (Fin 2) ℚ :=
    { size := 2
      src := 0
      snk := 1
      edge := fun i j => decide (i = 0 ∧ j = 1)
      acyclic := fun v hv => by
        have hlt : ∀ a b : Fin 2,
            Relation.TransGen (fun x y : Fin 2 => decide (x = 0 ∧ y = 1) = true) a b →
            a.val < b.val := by
          intro a b h; induction h with
          | single h1 => obtain ⟨rfl, rfl⟩ := of_decide_eq_true h1; decide
          | tail _ h1 ih => obtain ⟨rfl, rfl⟩ := of_decide_eq_true h1; omega
        exact lt_irrefl _ (hlt v v hv)
      label := fun _ _ => ⟨0, fun _ => 1⟩
      syntactic_multilinear := fun p hp i j hi hj hij _ _ => by
        have hi1 := of_decide_eq_true (hp.2 i hi)
        have hj1 := of_decide_eq_true (hp.2 j hj)
        have hlen : p.length ≤ 2 := by
          by_contra hgt
          have h01 := of_decide_eq_true (hp.2 0 (by omega))
          have h12 := of_decide_eq_true (hp.2 1 (by omega))
          have : p[1]'(by omega) = 1 := h01.2
          have : p[1]'(by omega) = 0 := h12.1
          omega
        omega }
  let Φ : ArithFormula (Fin 2) ℚ := ArithFormula.add (ArithFormula.var 0) (ArithFormula.var 1)
  have hA_eval : A.eval = P := by
    change A.evalFromTo 0 1 = P
    rw [A.evalFromTo_eq]
    have h0 : A.evalFromTo 0 0 = 1 := by
      rw [A.evalFromTo_eq]
      simp [A]
    simp only [A, Fin.zero_ne_one, ↓reduceIte, zero_add, Fin.sum_univ_two, Fin.isValue]
    simp only [and_self, decide_true, ↓reduceIte, one_ne_zero, false_and, decide_false,
      Bool.false_eq_true, add_zero]
    change A.evalFromTo 0 0 * (⟨0, fun _ => (1 : ℚ)⟩ : AffineLinear (Fin 2) ℚ).toMvPolynomial = P
    rw [h0, one_mul]
    simp [AffineLinear.toMvPolynomial_eq, Fin.sum_univ_two, P]
  have hP_ml : IsMultilinear P := by
    intro x
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h0 | h1
    · have hd0 : d = Finsupp.single 0 1 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp h0)
          (by rw [MvPolynomial.coeff_X]; simp [Ne.symm hne])
      subst hd0; fin_cases x <;> simp
    · have hd1 : d = Finsupp.single 1 1 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp h1)
          (by rw [MvPolynomial.coeff_X]; simp [Ne.symm hne])
      subst hd1; fin_cases x <;> simp
  have hP_full : IsFullRank P := by
    refine ⟨hP_ml, fun f hf => ?_⟩
    have hf_ne : f 0 ≠ f 1 := by
      rw [isBalanced_iff_partSum_univ, partSum_eq_sum] at hf
      rw [Fin.sum_univ_two] at hf
      cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1] at hf ⊢
    -- Build the unique matching `e : {x // f x = true} ≃ {x // f x = false}`.
    let e0 : Fin 1 ≃ {x : Fin 2 // f x = true} :=
      if h0 : f 0 = true then
        { toFun := fun _ => ⟨0, h0⟩
          invFun := fun _ => 0
          left_inv := fun i => Fin.ext (by omega)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            fin_cases x
            · rfl
            · exfalso; exact hf_ne (h0.trans hx.symm)) }
      else
        have h1 : f 1 = true := by cases hf0 : f 0 <;> cases hf1 : f 1 <;> simp_all
        { toFun := fun _ => ⟨1, h1⟩
          invFun := fun _ => 0
          left_inv := fun i => Fin.ext (by omega)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            fin_cases x
            · exact absurd hx h0
            · rfl) }
    let e1 : Fin 1 ≃ {x : Fin 2 // f x = false} :=
      if h0 : f 0 = false then
        { toFun := fun _ => ⟨0, h0⟩
          invFun := fun _ => 0
          left_inv := fun i => Fin.ext (by omega)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            fin_cases x
            · rfl
            · exfalso; exact hf_ne (h0.trans hx.symm)) }
      else
        have h1 : f 1 = false := by
          cases hf0 : f 0 <;> cases hf1 : f 1 <;>
            first | rfl | exact absurd (hf0.trans hf1.symm) hf_ne | exact absurd hf0 h0
        { toFun := fun _ => ⟨1, h1⟩
          invFun := fun _ => 0
          left_inv := fun i => Fin.ext (by omega)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            fin_cases x
            · exact absurd hx h0
            · rfl) }
    have hP_eq : P = MvPolynomial.X (e0 0).1 + MvPolynomial.X (e1 0).1 := by
      cases hf0 : f 0 <;> cases hf1 : f 1
      · exact absurd (hf0.trans hf1.symm) hf_ne
      · simp [e0, e1, P, hf0, add_comm]
      · simp [e0, e1, P, hf0]
      · exact absurd (hf0.trans hf1.symm) hf_ne
    -- `coeffMatrix f P` is `2 × 2` anti-diagonal `[0, 1; 1, 0]` of rank `2`.
    let eSwap : Finset {x : Fin 2 // f x = true} ≃ Finset {x : Fin 2 // f x = false} :=
      { toFun := fun A => if A = ∅ then {e1 0} else ∅
        invFun := fun B => if B = ∅ then {e0 0} else ∅
        left_inv := fun A => by
          by_cases hA : A = ∅
          · subst hA; simp
          · have hA1 : A = {e0 0} := by
              ext x
              have hx : x = e0 0 := by
                have := e0.apply_symm_apply x
                have h0 : e0.symm x = 0 := Fin.ext (by omega)
                rw [h0] at this; exact this.symm
              subst hx
              simp only [Finset.mem_singleton, iff_true]
              obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hA
              have hy0 : y = e0 0 := by
                have := e0.apply_symm_apply y
                have h0 : e0.symm y = 0 := Fin.ext (by omega)
                rw [h0] at this; exact this.symm
              exact hy0 ▸ hy
            simp [hA1]
        right_inv := fun B => by
          by_cases hB : B = ∅
          · subst hB; simp
          · have hB1 : B = {e1 0} := by
              ext x
              have hx : x = e1 0 := by
                have := e1.apply_symm_apply x
                have h0 : e1.symm x = 0 := Fin.ext (by omega)
                rw [h0] at this; exact this.symm
              subst hx
              simp only [Finset.mem_singleton, iff_true]
              obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hB
              have hy0 : y = e1 0 := by
                have := e1.apply_symm_apply y
                have h0 : e1.symm y = 0 := Fin.ext (by omega)
                rw [h0] at this; exact this.symm
              exact hy0 ▸ hy
            simp [hB1] }
    have hmat : (coeffMatrix f P).submatrix id eSwap = 1 := by
      ext A B
      simp only [Matrix.submatrix_apply, id_eq, coeffMatrix_apply, Matrix.one_apply, hP_eq,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X]
      have hne01 : (e0 0).1 ≠ (e1 0).1 := fun h => by
        have h1 := (e0 0).2; have h2 := (e1 0).2
        rw [h] at h1; rw [h1] at h2; exact Bool.noConfusion h2
      have hA_cases : A = ∅ ∨ A = {e0 0} := by
        by_cases hA : A = ∅
        · exact Or.inl hA
        · right; ext x
          have hx : x = e0 0 := by
            have := e0.apply_symm_apply x; have h0 : e0.symm x = 0 := Fin.ext (by omega)
            rw [h0] at this; exact this.symm
          subst hx; simp only [Finset.mem_singleton, iff_true]
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hA
          have hy0 : y = e0 0 := by
            have := e0.apply_symm_apply y; have h0 : e0.symm y = 0 := Fin.ext (by omega)
            rw [h0] at this; exact this.symm
          exact hy0 ▸ hy
      have hB_cases : B = ∅ ∨ B = {e0 0} := by
        by_cases hB : B = ∅
        · exact Or.inl hB
        · right; ext x
          have hx : x = e0 0 := by
            have := e0.apply_symm_apply x; have h0 : e0.symm x = 0 := Fin.ext (by omega)
            rw [h0] at this; exact this.symm
          subst hx; simp only [Finset.mem_singleton, iff_true]
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hB
          have hy0 : y = e0 0 := by
            have := e0.apply_symm_apply y; have h0 : e0.symm y = 0 := Fin.ext (by omega)
            rw [h0] at this; exact this.symm
          exact hy0 ▸ hy
      have hsub_empty : subsetMonomial (∅ : Finset (Fin 2)) = 0 := subsetMonomial_empty
      have hsub_single : ∀ x : Fin 2,
          subsetMonomial ({x} : Finset (Fin 2)) = Finsupp.single x 1 := subsetMonomial_singleton
      have hne_s0 : Finsupp.single (e0 0).1 (1 : ℕ) ≠ 0 := by
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d (e0 0).1) h; simp at this
      have hne_s1 : Finsupp.single (e1 0).1 (1 : ℕ) ≠ 0 := by
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d (e1 0).1) h; simp at this
      have hne_01_f : Finsupp.single (e0 0).1 (1 : ℕ) ≠ Finsupp.single (e1 0).1 1 := by
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d (e0 0).1) h
        simp [Ne.symm hne01] at this
      have hne_sum0 : Finsupp.single (e0 0).1 (1 : ℕ) ≠
          Finsupp.single (e0 0).1 1 + Finsupp.single (e1 0).1 1 := by
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d (e1 0).1) h
        simp [hne01] at this
      have hne_sum1 : Finsupp.single (e1 0).1 (1 : ℕ) ≠
          Finsupp.single (e0 0).1 1 + Finsupp.single (e1 0).1 1 := by
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d (e0 0).1) h
        simp [Ne.symm hne01] at this
      rcases hA_cases with rfl | rfl <;> rcases hB_cases with rfl | rfl
      · simp [eSwap, hsub_empty, hsub_single, hne_01_f]
      · simp [eSwap, hsub_empty, hne_s0, hne_s1]
      · simp [eSwap, hsub_single, hne_sum0, hne_sum1]
      · simp [eSwap, hsub_empty, hsub_single, Ne.symm hne_01_f]
    have hdet : ((coeffMatrix f P).submatrix id eSwap).det ≠ 0 := by
      rw [hmat, Matrix.det_one]; exact one_ne_zero
    have hcard_row : Fintype.card (Finset {x : Fin 2 // f x = true}) = 2 := by
      rw [Fintype.card_finset, Fintype.card_congr e0.symm, Fintype.card_fin]; norm_num
    rw [sm_rank_eq_card_of_det_ne_zero _ eSwap hdet, hcard_row]
    simp
  exact ⟨P, A, Φ, hP_full, hA_eval, rfl, ⟨trivial, trivial⟩, rfl, rfl⟩

/-- **Joint non-vacuity witness for `IsSMFullRank` and `SetMultilinearABP`**: over `ℚ` on
`Fin 2 × Fin 2`, there exists a full-rank set-multilinear polynomial computed by an explicit
set-multilinear ABP (instantiating `theorem_balanced_chain_to_smabp` on `intervalSetSystem 2 2`). -/
theorem nonvacuity_setMultilinear_fullRank :
    ∃ (P : MvPolynomial (Fin 2 × Fin 2) ℚ) (A : SetMultilinearABP (Fin 2) ℚ 2),
      IsSMFullRank 2 P ∧ A.toMlABP.eval = P := by
  have hbal : IsBalancedChain 1 (intervalSetSystem 2 2) := by
    have h := theorem12_interval_chainBalance (n := 2) ⟨1, rfl⟩ le_rfl
    have hclog : 2 * Nat.clog 2 2 = 2 := by decide
    rw [hclog] at h
    exact le_of_eq h
  obtain ⟨P, A, hfull, _, heval⟩ :=
    theorem_balanced_chain_to_smabp (X := Fin 2) (F := ℚ) (N := 2)
      (by simp) hbal
  exact ⟨P, A, hfull, heval⟩

end NonVacuity

end Papers.lipics_ccc_2026_22
