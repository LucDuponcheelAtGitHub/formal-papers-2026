module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.VolterraOperators
import all Papers.arxiv_2607_04361.BacksteppingKernels
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Controller Kernel $L^2$ and $L^1$ Slice Bounds

This module proves the measure-preserving shuffle coordinate partition and tensor-product integral
identity for the coupling operator $B_n^m$, establishes the unconditional $L^2(T_n(x))$
controller-kernel slice bound by characteristic integration and strong induction on $n \ge 2$
under standard Lean axioms, and deduces the $L^1(T_n(x))$ slice bound via Cauchy--Schwarz
cancellation of $\sqrt{n!}$.

## Source correspondence

Formalizes `arXiv:2607.04361v1` Proposition 1 (`prop:L2bound`, `eq:knL2`, `eq:knL2_endpoint`),
Lemma 3 (`lem:knL1`, `eq:knL1`), and the Appendix A shuffle Fubini identity
(`integral_couplingOp_mul_tensorProd`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Measure-Preserving Shuffle Coordinate Partition -/

private theorem shuffleRight_apply {n m : ℕ} (T : Finset (Fin n)) (hT : T.card = m)
    (ξ : Fin n → ℝ) (r : Fin m) :
    shuffleRight T hT ξ r = ξ (T.orderEmbOfFin hT r) := by rfl

private theorem shuffleEquiv_inr_unit {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) :
    shuffleEquiv hm hn hj S hS (Sum.inr ()) = Sum.inl ⟨j, hj⟩ := by rfl

private theorem shuffleEquiv_inl_mem_iff {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) {a : Fin n}
    (ha : a ∈ tailFin n j) :
    (∃ i : Fin p, shuffleEquiv hm hn hj S hS (Sum.inl a) = Sum.inl i) ↔ a ∈ S := by
  have hja : ¬ a.1 < j := not_lt.mpr (mem_tailFin_iff.mp ha)
  change (∃ i : Fin p,
      (if ha' : a.1 < j then Sum.inl ⟨a.1, by omega⟩
      else if haS : a ∈ S then
        Sum.inl ⟨j + 1 + ((S.orderIsoOfFin (mem_shuffles_iff.mp hS).2).symm ⟨a, haS⟩).1, by omega⟩
      else Sum.inr ((tailFin n j \ S).orderIsoOfFin (card_tailFin_sdiff hm hn hj hS) |>.symm
        ⟨a, Finset.mem_sdiff.mpr ⟨mem_tailFin_iff.mpr (by omega), haS⟩⟩)) = Sum.inl i) ↔ a ∈ S
  simp only [hja, ↓reduceDIte]
  split_ifs with haS <;> simp [haS]

private def shuffleCoordEquiv {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1) (hj : j < p)
    (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ ((Fin p → ℝ) × (Fin m → ℝ)) :=
  (((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
      (MeasurableEquiv.funUnique Unit ℝ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit ↦ ℝ)).symm).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin p ⊕ Fin m ↦ ℝ)
        (shuffleEquiv hm hn hj S hS)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)))

private theorem measurePreserving_shuffleCoordEquiv {n p m j : ℕ} (hm : 1 ≤ m)
    (hn : n = p + m - 1) (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) :
    MeasurePreserving (shuffleCoordEquiv hm hn hj S hS) volume volume :=
  ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin p ⊕ Fin m ↦ ℝ)
      (shuffleEquiv hm hn hj S hS))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Unit ↦ ℝ)).symm.comp
      ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
        (volume_preserving_funUnique Unit ℝ).symm))

private theorem shuffleCoordEquiv_sumElim {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) (q : (Fin n → ℝ) × ℝ) :
    Sum.elim (shuffleCoordEquiv hm hn hj S hS q).1 (shuffleCoordEquiv hm hn hj S hS q).2 =
      Sum.elim q.1 (fun _ : Unit ↦ q.2) ∘ (shuffleEquiv hm hn hj S hS).symm := by
  ext y
  have h1 : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Unit ↦ ℝ)).symm
      (((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
        (MeasurableEquiv.funUnique Unit ℝ).symm) q) = Sum.elim q.1 (fun _ : Unit ↦ q.2) := by
    ext x; rcases x with a | ⟨⟩ <;> rfl
  rcases y with i | r <;>
    simp only [shuffleCoordEquiv, MeasurableEquiv.trans_apply, h1, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply] <;>
    simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private theorem shuffleCoordEquiv_sumElim_comp {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) (q : (Fin n → ℝ) × ℝ) :
    Sum.elim (shuffleCoordEquiv hm hn hj S hS q).1 (shuffleCoordEquiv hm hn hj S hS q).2 ∘
      shuffleEquiv hm hn hj S hS = Sum.elim q.1 (fun _ : Unit ↦ q.2) := by
  ext x; rw [Function.comp_apply, shuffleCoordEquiv_sumElim, Function.comp_apply,
    Equiv.symm_apply_apply]

private theorem shuffleCoordEquiv_apply {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) (q : (Fin n → ℝ) × ℝ) :
    shuffleCoordEquiv hm hn hj S hS q =
      (shuffleLeft (by omega) S (mem_shuffles_iff.mp hS).2 q.2 q.1,
        shuffleRight (tailFin n j \ S) (card_tailFin_sdiff hm hn hj hS) q.1) := by
  have hse := congr_fun (shuffleCoordEquiv_sumElim hm hn hj S hS q)
  refine Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_)
  · dsimp only
    have hi0 := hse (Sum.inl i); simp only [Sum.elim_inl, Function.comp_apply] at hi0; rw [hi0]
    by_cases hi : i.1 < j
    · rw [shuffleLeft_of_lt _ _ _ _ _ hi]
      have hsymm : (shuffleEquiv hm hn hj S hS).symm (Sum.inl i) =
          (Sum.inl (⟨i.1, by omega⟩ : Fin n) : Fin n ⊕ Unit) := by
        change (if hi' : i.1 < j then (Sum.inl (⟨i.1, by omega⟩ : Fin n) : Fin n ⊕ Unit)
          else _) = _; simp [hi]
      rw [hsymm]; rfl
    · by_cases hieq : i.1 = j
      · rw [shuffleLeft_of_eq _ _ _ _ _ hieq]
        have hsymm : (shuffleEquiv hm hn hj S hS).symm (Sum.inl i) =
            (Sum.inr () : Fin n ⊕ Unit) := by
          change (if hi' : i.1 < j then _
            else if hieq' : i.1 = j then (Sum.inr () : Fin n ⊕ Unit) else _) = _; simp [hieq]
        rw [hsymm]; rfl
      · rw [shuffleLeft_of_gt _ _ _ _ _ (show j < i.1 by omega)]
        have hsymm : (shuffleEquiv hm hn hj S hS).symm (Sum.inl i) =
            (Sum.inl (S.orderEmbOfFin (mem_shuffles_iff.mp hS).2 ⟨i.1 - j - 1, by omega⟩) :
              Fin n ⊕ Unit) := by
          change (if hi' : i.1 < j then _ else if hieq' : i.1 = j then _ else _) = _
          simp [hi, hieq]
        rw [hsymm]; rfl
  · dsimp only
    have hr0 := hse (Sum.inr r); simp only [Sum.elim_inr, Function.comp_apply] at hr0
    rw [hr0, shuffleRight_apply]; rfl

private theorem tensorProd_eq_shuffleCoordEquiv {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) (v : ℝ → ℝ)
    (q : (Fin n → ℝ) × ℝ) :
    tensorProd n v q.1 =
      (∏ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin p),
          v ((shuffleCoordEquiv hm hn hj S hS q).1 i)) *
        tensorProd m v (shuffleCoordEquiv hm hn hj S hS q).2 := by
  set z := shuffleCoordEquiv hm hn hj S hS q
  set e := shuffleEquiv hm hn hj S hS
  have hcomp := congr_fun (shuffleCoordEquiv_sumElim_comp hm hn hj S hS q)
  rw [tensorProd_apply, tensorProd_apply]
  have hdisj : Disjoint
      ((Finset.univ.erase (⟨j, hj⟩ : Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_map.mp hy1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hy2 with ⟨_, _, h⟩; cases h
  have hL : (∏ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin p), v (z.1 i)) =
      ∏ y ∈ (Finset.univ.erase (⟨j, hj⟩ : Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩,
        v (Sum.elim z.1 z.2 y) := by rw [Finset.prod_map]; rfl
  have hR : (∏ r : Fin m, v (z.2 r)) =
      ∏ y ∈ (Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩,
        v (Sum.elim z.1 z.2 y) := by rw [Finset.prod_map]; rfl
  rw [hL, hR, ← Finset.prod_union hdisj]
  refine Finset.prod_bij (fun a _ ↦ e (Sum.inl a)) ?_ ?_ ?_ ?_
  · intro a _
    rcases hp : e (Sum.inl a) with i | r
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_erase.mpr ⟨?_,
        Finset.mem_univ _⟩, rfl⟩)
      rintro rfl; cases e.injective (hp.trans (shuffleEquiv_inr_unit hm hn hj S hS).symm)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  · intro a₁ _ a₂ _ heq; exact Sum.inl_injective (e.injective heq)
  · intro y hy
    rcases hx : e.symm y with a | ⟨⟩
    · exact ⟨a, Finset.mem_univ _, by rw [← hx, e.apply_symm_apply]⟩
    · exfalso
      have hy_eq : y = Sum.inl ⟨j, hj⟩ := by
        rw [← e.apply_symm_apply y, hx, shuffleEquiv_inr_unit]
      subst hy_eq
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_map.mp hy1 with ⟨i, hi, h⟩
        exact (Finset.mem_erase.mp hi).1 (Sum.inl_injective h)
      · rcases Finset.mem_map.mp hy2 with ⟨_, _, h⟩; cases h
  · intro a _; have ha := hcomp (Sum.inl a); dsimp at ha; rw [ha]

private theorem volume_not_injective_pi_eq_zero (d : ℕ) :
    volume {w : Fin d → ℝ | ¬ Function.Injective w} = 0 := by
  have hsub : {w : Fin d → ℝ | ¬ Function.Injective w} ⊆
      ⋃ i : Fin d, ⋃ j ∈ ({i}ᶜ : Finset (Fin d)), {w : Fin d → ℝ | w i = w j} := by
    intro w hw; dsimp only [Set.mem_ofPred_eq, Function.Injective] at hw; push Not at hw
    rcases hw with ⟨i, j, hij, hne⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨j, by simp [hne.symm], hij⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  refine (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun j hj ↦ ?_
  have hne : i ≠ j := fun h ↦ by subst h; simp at hj
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
  rw [show {w : Fin d → ℝ | w i = w j} = (LinearMap.ker L : Set (Fin d → ℝ)) by
    ext w; simp [L, sub_eq_zero]]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
  have hmem : (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
  rw [LinearMap.mem_ker] at hmem
  have hval : L (Pi.single i (1 : ℝ)) = 1 := by
    simp [L, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
  linarith

private theorem measurableSet_injective_pi (d : ℕ) :
    MeasurableSet {w : Fin d → ℝ | Function.Injective w} := by
  rw [show {w : Fin d → ℝ | Function.Injective w} =
      ⋂ i : Fin d, ⋂ j : Fin d, {w : Fin d → ℝ | w i = w j → i = j} by
    ext w; simp [Function.Injective]]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [show {w : Fin d → ℝ | w i = w j → i = j} = {w : Fin d → ℝ | w i = w j}ᶜ by ext; simp [hij]]
    exact (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet.compl

private def shuffleDomClosed (n j : ℕ) (hjn : j < n) (y : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {q | q.1 ∈ simplex n y ∧ q.2 ∈ Set.Icc (q.1 ⟨j, hjn⟩) (prevCoord y q.1 j)}

private def shuffleDomStrict (n j : ℕ) (hjn : j < n) (y : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {q | q.1 ∈ simplex n y ∧ StrictAnti q.1 ∧ q.2 ∈ Set.Icc (q.1 ⟨j, hjn⟩) (prevCoord y q.1 j)}

private def shuffleCodom (p m : ℕ) (j : Fin p) (y : ℝ) : Set ((Fin p → ℝ) × (Fin m → ℝ)) :=
  {z | z.1 ∈ simplex p y ∧ z.2 ∈ simplex m (z.1 j)}

private theorem measurableSet_shuffleDomClosed (n j : ℕ) (hjn : j < n) (y : ℝ) :
    MeasurableSet (shuffleDomClosed n j hjn y) := by
  have hprev : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ prevCoord y q.1 j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp only [prevCoord_zero]; exact continuous_const
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpos
      have hkn : k < n := by omega
      rw [show (fun q : (Fin n → ℝ) × ℝ ↦ prevCoord y q.1 (k + 1)) = fun q ↦ q.1 ⟨k, hkn⟩ by
        ext q; exact prevCoord_succ y q.1 hkn]
      exact (continuous_apply _).comp continuous_fst
  exact (((isClosed_simplex n y).preimage continuous_fst).inter
    ((isClosed_le ((continuous_apply _).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd hprev))).measurableSet

private theorem measurableSet_shuffleDomStrict (n j : ℕ) (hjn : j < n) (y : ℝ) :
    MeasurableSet (shuffleDomStrict n j hjn y) := by
  have hEq : shuffleDomStrict n j hjn y =
      shuffleDomClosed n j hjn y ∩ ({ξ : Fin n → ℝ | Function.Injective ξ} ×ˢ Set.univ) := by
    ext q
    simp only [shuffleDomStrict, shuffleDomClosed, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2.injective⟩,
      fun ⟨⟨h1, h3⟩, hinj⟩ ↦ ⟨h1, h1.2.strictAnti_of_injective hinj, h3⟩⟩
  rw [hEq]
  exact (measurableSet_shuffleDomClosed n j hjn y).inter
    ((measurableSet_injective_pi n).prod MeasurableSet.univ)

private theorem shuffleDomStrict_ae_eq (n j : ℕ) (hjn : j < n) (y : ℝ) :
    shuffleDomStrict n j hjn y =ᵐ[volume] shuffleDomClosed n j hjn y := by
  have hsub : shuffleDomStrict n j hjn y ⊆ shuffleDomClosed n j hjn y :=
    fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
  have hdiff : shuffleDomClosed n j hjn y \ shuffleDomStrict n j hjn y ⊆
      {ξ : Fin n → ℝ | ¬ Function.Injective ξ} ×ˢ (Set.univ : Set ℝ) :=
    fun _ ⟨⟨h1, h3⟩, hnot⟩ ↦ ⟨fun hinj ↦ hnot ⟨h1, h1.2.strictAnti_of_injective hinj, h3⟩, trivial⟩
  have hnull : volume (shuffleDomClosed n j hjn y \ shuffleDomStrict n j hjn y) = 0 := by
    refine measure_mono_null hdiff ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_not_injective_pi_eq_zero n, zero_mul]
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun _ h ↦ absurd (hsub h.1) h.2) measure_empty, hnull⟩

private theorem measurableSet_shuffleCodom (p m : ℕ) (j : Fin p) (y : ℝ) :
    MeasurableSet (shuffleCodom p m j y) := by
  have h1 : IsClosed {z : (Fin p → ℝ) × (Fin m → ℝ) | z.1 ∈ simplex p y} :=
    (isClosed_simplex p y).preimage continuous_fst
  have h2 : IsClosed {z : (Fin p → ℝ) × (Fin m → ℝ) | ∀ r : Fin m, 0 ≤ z.2 r ∧ z.2 r ≤ z.1 j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r ↦
      (isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply r).comp continuous_snd)
          ((continuous_apply j).comp continuous_fst))
  have h3 : IsClosed {z : (Fin p → ℝ) × (Fin m → ℝ) | Antitone z.2} := by
    change IsClosed {z : (Fin p → ℝ) × (Fin m → ℝ) | ∀ a b : Fin m, a ≤ b → z.2 b ≤ z.2 a}
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply b).comp continuous_snd)
        ((continuous_apply a).comp continuous_snd)
  rw [show shuffleCodom p m j y = {z | z.1 ∈ simplex p y} ∩
      ({z | ∀ r : Fin m, 0 ≤ z.2 r ∧ z.2 r ≤ z.1 j} ∩ {z | Antitone z.2}) by
    ext z; simp [shuffleCodom, mem_simplex_iff, Set.mem_Icc]]
  exact (h1.inter (h2.inter h3)).measurableSet

private theorem image_shuffleDomStrict_subset {n p m : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (j : Fin p) {S : Finset (Fin n)} (hS : S ∈ shuffles n p j.1) (y : ℝ) :
    shuffleCoordEquiv hm hn j.2 S hS '' shuffleDomStrict n j.1 (by omega) y ⊆
      shuffleCodom p m j y := by
  rintro _ ⟨q, ⟨hq1, _, hq3⟩, rfl⟩
  rw [shuffleCoordEquiv_apply]; dsimp only [shuffleCodom, Set.mem_ofPred_eq]
  refine ⟨shuffleLeft_mem_simplex hm hn j.2 hS hq1 hq3, ?_⟩
  rw [shuffleLeft_of_eq _ _ _ _ _ (rfl : j.1 = j.1)]
  exact shuffleRight_mem_simplex hm hn j.2 hS hq1 hq3

private theorem pairwiseDisjoint_image_shuffleDomStrict {n p m : ℕ} (hm : 1 ≤ m)
    (hn : n = p + m - 1) (j : Fin p) (y : ℝ) :
    Set.PairwiseDisjoint (↑(shuffles n p j.1))
      (fun S ↦ if hS : S ∈ shuffles n p j.1 then
        shuffleCoordEquiv hm hn j.2 S hS '' shuffleDomStrict n j.1 (by omega) y else ∅) := by
  intro S₁ hS₁ S₂ hS₂ hne
  dsimp only [Function.onFun]
  simp only [Finset.mem_coe.mp hS₁, Finset.mem_coe.mp hS₂, ↓reduceDIte]
  rw [Set.disjoint_left]
  rintro z ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
  have hS₁' : S₁ ∈ shuffles n p j.1 := Finset.mem_coe.mp hS₁
  have hS₂' : S₂ ∈ shuffles n p j.1 := Finset.mem_coe.mp hS₂
  set e₁ := shuffleEquiv hm hn j.2 S₁ hS₁'
  set e₂ := shuffleEquiv hm hn j.2 S₂ hS₂'
  have hc₁ := shuffleCoordEquiv_sumElim_comp hm hn j.2 S₁ hS₁' q₁
  have hc₂ := shuffleCoordEquiv_sumElim_comp hm hn j.2 S₂ hS₂' q₂
  rw [heq] at hc₂
  set ψ : Fin n ⊕ Unit ≃ Fin n ⊕ Unit := e₁.trans e₂.symm
  have hψ_unit : ψ (Sum.inr ()) = Sum.inr () := by
    simp [ψ, e₁, e₂, shuffleEquiv_inr_unit, Equiv.symm_apply_eq]
  have hψ_inl : ∀ a : Fin n, ∃ b : Fin n, ψ (Sum.inl a) = Sum.inl b := fun a ↦ by
    rcases h : ψ (Sum.inl a) with b | ⟨⟩
    · exact ⟨b, rfl⟩
    · cases ψ.injective (h.trans hψ_unit.symm)
  have hψ_symm_inl : ∀ b : Fin n, ∃ a : Fin n, ψ.symm (Sum.inl b) = Sum.inl a := fun b ↦ by
    rcases h : ψ.symm (Sum.inl b) with a | ⟨⟩
    · exact ⟨a, rfl⟩
    · have h1 := congrArg ψ h; rw [ψ.apply_symm_apply, hψ_unit] at h1; cases h1
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun a ↦ (hψ_inl a).choose
      invFun := fun b ↦ (hψ_symm_inl b).choose
      left_inv := fun a ↦ Sum.inl_injective ((hψ_symm_inl (hψ_inl a).choose).choose_spec.symm.trans
        (by rw [← (hψ_inl a).choose_spec, ψ.symm_apply_apply]))
      right_inv := fun b ↦ Sum.inl_injective ((hψ_inl (hψ_symm_inl b).choose).choose_spec.symm.trans
        (by rw [← (hψ_symm_inl b).choose_spec, ψ.apply_symm_apply])) }
  have hq_comp : q₂.1 ∘ σ = q₁.1 := by
    ext a
    have hσa : Sum.inl (σ a) = ψ (Sum.inl a) := (hψ_inl a).choose_spec.symm
    have hc₁a := congr_fun hc₁ (Sum.inl a)
    have hc₂a := congr_fun hc₂ (ψ (Sum.inl a))
    simp only [Function.comp_apply] at hc₁a hc₂a
    have heq12 : e₂ (ψ (Sum.inl a)) = e₁ (Sum.inl a) := by simp [ψ]
    rw [heq12, hc₁a, ← hσa] at hc₂a; exact hc₂a.symm
  have huniq : q₂.1 ∘ σ = q₂.1 ∘ Equiv.refl (Fin n) :=
    Tuple.unique_antitone (hq_comp.symm ▸ hq₁.2.1.antitone) hq₂.2.1.antitone
  have hσ_id : ∀ a : Fin n, σ a = a := fun a ↦ hq₂.2.1.injective (congr_fun huniq a)
  have he_eq : ∀ a : Fin n, e₁ (Sum.inl a) = e₂ (Sum.inl a) := fun a ↦ by
    have h1 : ψ (Sum.inl a) = Sum.inl a :=
      (hψ_inl a).choose_spec.trans (congrArg Sum.inl (hσ_id a))
    exact e₂.symm.injective (by simpa [ψ] using h1)
  refine hne (Finset.ext fun a ↦ ?_)
  by_cases ha : a ∈ tailFin n j.1
  · rw [← shuffleEquiv_inl_mem_iff hm hn j.2 S₁ hS₁' ha,
      ← shuffleEquiv_inl_mem_iff hm hn j.2 S₂ hS₂' ha, he_eq a]
  · exact ⟨fun h ↦ False.elim (ha ((mem_shuffles_iff.mp hS₁').1 h)),
      fun h ↦ False.elim (ha ((mem_shuffles_iff.mp hS₂').1 h))⟩

private theorem strictMono_eq_orderEmbOfFin {n d : ℕ} {A : Finset (Fin n)} (hA : A.card = d)
    {g : Fin d → Fin n} (hg_mem : ∀ k, g k ∈ A) (hg_mono : StrictMono g) :
    ∀ k : Fin d, A.orderEmbOfFin hA k = g k := by
  have himg : Finset.univ.image g = A :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ ↦ hg_mem k)
      (by rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_fin, hA])
  have hsurj : ∀ a ∈ A, ∃ k, g k = a := fun a ha ↦ by
    rcases Finset.mem_image.mp (himg ▸ ha) with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  let e : Fin d ≃o A :=
    { toFun := fun k ↦ ⟨g k, hg_mem k⟩
      invFun := fun a ↦ (hsurj a.1 a.2).choose
      left_inv := fun k ↦ hg_mono.injective (hsurj (g k) (hg_mem k)).choose_spec
      right_inv := fun a ↦ Subtype.ext (hsurj a.1 a.2).choose_spec
      map_rel_iff' := @fun k₁ k₂ ↦ hg_mono.le_iff_le }
  have he : e = A.orderIsoOfFin hA := Subsingleton.elim e (A.orderIsoOfFin hA)
  intro k; rw [← Finset.coe_orderIsoOfFin_apply, ← he]; rfl

private theorem biUnion_image_shuffleDomStrict_ae_eq {n p m : ℕ} (hm : 1 ≤ m)
    (hn : n = p + m - 1) (j : Fin p) (y : ℝ) :
    (⋃ S ∈ shuffles n p j.1,
      if hS : S ∈ shuffles n p j.1 then
        shuffleCoordEquiv hm hn j.2 S hS '' shuffleDomStrict n j.1 (by omega) y else ∅) =ᵐ[volume]
      shuffleCodom p m j y := by
  set U := shuffleCodom p m j y
  set Ustar := ⋃ S ∈ shuffles n p j.1, if hS : S ∈ shuffles n p j.1 then
    shuffleCoordEquiv hm hn j.2 S hS '' shuffleDomStrict n j.1 (by omega) y else ∅
  have hsub : Ustar ⊆ U := Set.iUnion₂_subset fun S hS ↦ by
    simp only [hS, ↓reduceDIte]; exact image_shuffleDomStrict_subset hm hn j hS y
  have hdiff_sub : U \ Ustar ⊆
      {z : (Fin p → ℝ) × (Fin m → ℝ) | ¬ Function.Injective (Sum.elim z.1 z.2)} := by
    intro z ⟨⟨hη, hζ⟩, hznot⟩ hinj
    have hη_anti : StrictAnti z.1 := hη.2.strictAnti_of_injective (hinj.comp Sum.inl_injective)
    have hζ_anti : StrictAnti z.2 := hζ.2.strictAnti_of_injective (hinj.comp Sum.inr_injective)
    let β : Fin (n - j.1) → ℝ := fun t ↦ if ht : t.1 < p - 1 - j.1 then
      z.1 ⟨j.1 + 1 + t.1, by omega⟩ else z.2 ⟨t.1 - (p - 1 - j.1), by omega⟩
    have hβ_inj : Function.Injective β := fun t₁ t₂ hbt ↦ by
      dsimp only [β] at hbt; split_ifs at hbt with ht₁ ht₂ ht₂
      · have h := Sum.inl_injective (hinj (a₁ := Sum.inl ⟨j.1 + 1 + t₁.1, by omega⟩)
          (a₂ := Sum.inl ⟨j.1 + 1 + t₂.1, by omega⟩) hbt)
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · nomatch hinj (a₁ := Sum.inl ⟨j.1 + 1 + t₁.1, by omega⟩)
          (a₂ := Sum.inr ⟨t₂.1 - (p - 1 - j.1), by omega⟩) hbt
      · nomatch hinj (a₁ := Sum.inr ⟨t₁.1 - (p - 1 - j.1), by omega⟩)
          (a₂ := Sum.inl ⟨j.1 + 1 + t₂.1, by omega⟩) hbt
      · have h := Sum.inr_injective (hinj (a₁ := Sum.inr ⟨t₁.1 - (p - 1 - j.1), by omega⟩)
          (a₂ := Sum.inr ⟨t₂.1 - (p - 1 - j.1), by omega⟩) hbt)
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hβ_bounds : ∀ t : Fin (n - j.1), 0 ≤ β t ∧ β t < z.1 j := fun t ↦ by
      dsimp only [β]; split_ifs with ht
      · exact ⟨(hη.1 _).1, hη_anti (Fin.mk_lt_mk.mpr (by omega))⟩
      · refine ⟨(hζ.1 _).1, lt_of_le_of_ne (hζ.1 _).2 fun heq ↦ ?_⟩
        nomatch hinj (a₁ := Sum.inr ⟨t.1 - (p - 1 - j.1), by omega⟩) (a₂ := Sum.inl j) heq
    set τ : Equiv.Perm (Fin (n - j.1)) := Tuple.sortDesc β
    have hβτ : StrictAnti (β ∘ τ) :=
      (Tuple.antitone_sortDesc β).strictAnti_of_injective (hβ_inj.comp τ.injective)
    let ξ : Fin n → ℝ := fun a ↦
      if ha : a.1 < j.1 then z.1 ⟨a.1, by omega⟩ else β (τ ⟨a.1 - j.1, by omega⟩)
    have hξ_anti : StrictAnti ξ := fun a b hab ↦ by
      have hab' : a.1 < b.1 := hab; dsimp only [ξ]; split_ifs with hb ha ha
      · exact hη_anti (Fin.mk_lt_mk.mpr hab')
      · omega
      · exact (hβ_bounds _).2.trans (hη_anti (Fin.mk_lt_mk.mpr ha))
      · exact hβτ (Fin.mk_lt_mk.mpr (by omega))
    have hξ_simp : ξ ∈ simplex n y := ⟨fun a ↦ by
      dsimp only [ξ]; split_ifs with ha
      · exact hη.1 _
      · exact ⟨(hβ_bounds _).1, (hβ_bounds _).2.le.trans (hη.1 j).2⟩, hξ_anti.antitone⟩
    have hs_mem : z.1 j ∈ Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1) := by
      refine ⟨by dsimp only [ξ]; simp only [lt_irrefl, ↓reduceDIte]; exact (hβ_bounds _).2.le, ?_⟩
      rcases hjp : j.1 with _ | k
      · rw [prevCoord_zero]; exact (hη.1 j).2
      · rw [prevCoord_succ y ξ (by omega)]; dsimp only [ξ]
        have hklt : k < j.1 := by omega
        simp only [hklt, ↓reduceDIte]; exact (hη_anti (Fin.mk_lt_mk.mpr hklt)).le
    let gS : Fin (p - 1 - j.1) → Fin n := fun k ↦ ⟨j.1 + (τ.symm ⟨k.1, by omega⟩).1, by omega⟩
    let gT : Fin m → Fin n := fun r ↦ ⟨j.1 + (τ.symm ⟨p - 1 - j.1 + r.1, by omega⟩).1, by omega⟩
    have hgS_mono : StrictMono gS := fun k₁ k₂ hk ↦ by
      have hk' : k₁.1 < k₂.1 := hk
      have hv : (β ∘ τ) (τ.symm ⟨k₂.1, by omega⟩) < (β ∘ τ) (τ.symm ⟨k₁.1, by omega⟩) := by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, β, k₁.2, k₂.2, ↓reduceDIte]
        exact hη_anti (Fin.mk_lt_mk.mpr (by omega))
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hβτ.lt_iff_gt.mp hv) j.1)
    have hgT_mono : StrictMono gT := fun r₁ r₂ hr ↦ by
      have h1 : ¬ p - 1 - j.1 + r₁.1 < p - 1 - j.1 := by omega
      have h2 : ¬ p - 1 - j.1 + r₂.1 < p - 1 - j.1 := by omega
      have hv : (β ∘ τ) (τ.symm ⟨p - 1 - j.1 + r₂.1, by omega⟩) <
          (β ∘ τ) (τ.symm ⟨p - 1 - j.1 + r₁.1, by omega⟩) := by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, β, h1, h2, ↓reduceDIte,
          Nat.add_sub_cancel_left]; exact hζ_anti hr
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hβτ.lt_iff_gt.mp hv) j.1)
    let S : Finset (Fin n) := Finset.univ.image gS
    have hS_sub : S ⊆ tailFin n j.1 :=
      Finset.image_subset_iff.mpr fun k _ ↦ mem_tailFin_iff.mpr (by dsimp [gS]; omega)
    have hSc : S.card = p - 1 - j.1 := by
      rw [Finset.card_image_of_injective _ hgS_mono.injective, Finset.card_fin]
    have hS : S ∈ shuffles n p j.1 := mem_shuffles_iff.mpr ⟨hS_sub, hSc⟩
    have hT_eq : tailFin n j.1 \ S = Finset.univ.image gT := by
      ext a
      simp only [Finset.mem_sdiff, mem_tailFin_iff, S, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hnotS⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨by rw [← hr]; dsimp [gT]; omega,
        fun ⟨k, hk⟩ ↦ ?_⟩⟩
      · set v := τ ⟨a.1 - j.1, by omega⟩
        have hτv : (τ.symm v).1 = a.1 - j.1 := by simp [v]
        by_cases hv : v.1 < p - 1 - j.1
        · refine False.elim (hnotS ⟨⟨v.1, hv⟩, Fin.ext ?_⟩); dsimp only [gS]
          rw [show (⟨v.1, by omega⟩ : Fin (n - j.1)) = v from Fin.ext rfl, hτv]; omega
        · refine ⟨⟨v.1 - (p - 1 - j.1), by omega⟩, Fin.ext ?_⟩; dsimp only [gT]
          rw [show (⟨p - 1 - j.1 + (v.1 - (p - 1 - j.1)), by omega⟩ : Fin (n - j.1)) = v from
            Fin.ext (by dsimp; omega), hτv]; omega
      · have h1 : (τ.symm ⟨k.1, by omega⟩).1 = (τ.symm ⟨p - 1 - j.1 + r.1, by omega⟩).1 := by
          have := congrArg Fin.val (hk.trans hr.symm); dsimp [gS, gT] at this; omega
        have h3 := congrArg Fin.val (τ.symm.injective (Fin.ext h1)); dsimp at h3; omega
    have hgS_ord := strictMono_eq_orderEmbOfFin hSc
      (fun k ↦ Finset.mem_image_of_mem gS (Finset.mem_univ k)) hgS_mono
    have hgT_ord := strictMono_eq_orderEmbOfFin (card_tailFin_sdiff hm hn j.2 hS)
      (fun r ↦ hT_eq ▸ Finset.mem_image_of_mem gT (Finset.mem_univ r)) hgT_mono
    refine hznot (Set.mem_iUnion₂.mpr ⟨S, hS, ?_⟩)
    simp only [hS, ↓reduceDIte]; refine ⟨(ξ, z.1 j), ⟨hξ_simp, hξ_anti, hs_mem⟩, ?_⟩
    rw [shuffleCoordEquiv_apply]; refine Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_)
    · dsimp only; by_cases hi : i.1 < j.1
      · rw [shuffleLeft_of_lt _ _ _ _ _ hi]; dsimp only [ξ]; simp [hi]
      · by_cases hieq : i.1 = j.1
        · rw [shuffleLeft_of_eq _ _ _ _ _ hieq]; exact congrArg z.1 (Fin.ext hieq.symm)
        · rw [shuffleLeft_of_gt _ _ _ _ _ (show j.1 < i.1 by omega), hgS_ord]; dsimp only [ξ, gS]
          simp only [show ¬ j.1 + (τ.symm ⟨i.1 - j.1 - 1, by omega⟩).1 < j.1 by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; dsimp only [β]
          simp only [show i.1 - j.1 - 1 < p - 1 - j.1 by omega, ↓reduceDIte]
          exact congrArg z.1 (Fin.ext (by dsimp; omega))
    · dsimp only; rw [shuffleRight_apply, hgT_ord]; dsimp only [ξ, gT]
      simp only [show ¬ j.1 + (τ.symm ⟨p - 1 - j.1 + r.1, by omega⟩).1 < j.1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; dsimp only [β]
      simp only [show ¬ p - 1 - j.1 + r.1 < p - 1 - j.1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
  have hnull : volume (U \ Ustar) = 0 := by
    let E : ((Fin p → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (p + m) → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + m) ↦ ℝ) finSumFinEquiv)
    have hmpE : MeasurePreserving E volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (p + m) ↦ ℝ) finSumFinEquiv).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)).symm
    have hpre : {z : (Fin p → ℝ) × (Fin m → ℝ) | ¬ Function.Injective (Sum.elim z.1 z.2)} ⊆
        E ⁻¹' {w : Fin (p + m) → ℝ | ¬ Function.Injective w} := fun z hz hinjE ↦
      hz fun x₁ x₂ hx ↦ by
        have hEval : ∀ x : Fin p ⊕ Fin m, E z (finSumFinEquiv x) = Sum.elim z.1 z.2 x := fun x ↦ by
          have hsum : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin m ↦ ℝ)).symm z =
              Sum.elim z.1 z.2 := by ext t; rcases t with i | r <;> rfl
          simp only [E, MeasurableEquiv.trans_apply, hsum]
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        exact finSumFinEquiv.injective (hinjE (by rw [hEval, hEval, hx]))
    refine measure_mono_null (hdiff_sub.trans hpre) ?_
    have hcompl : {w : Fin (p + m) → ℝ | ¬ Function.Injective w} =
        {w : Fin (p + m) → ℝ | Function.Injective w}ᶜ := by ext; simp
    rw [hcompl, hmpE.measure_preimage (measurableSet_injective_pi (p + m)).compl.nullMeasurableSet,
      ← hcompl, volume_not_injective_pi_eq_zero]
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun _ h ↦ absurd (hsub h.1) h.2) measure_empty, hnull⟩

private theorem integrableOn_of_meas_bdd_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} {s K : Set α} (hs : MeasurableSet s)
    (hK : μ K < ⊤) (hsub : s ⊆ K) (hF : Measurable F) {M : ℝ} (hb : ∀ x ∈ s, |F x| ≤ M) :
    IntegrableOn F s μ := by
  have : IsFiniteMeasure (μ.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hsub) hK⟩
  refine memLp_one_iff_integrable.mp
    ((memLp_top_of_bound hF.aestronglyMeasurable M ?_).mono_exponent le_top)
  rw [ae_restrict_iff' hs]
  exact Filter.Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hb x hx

private theorem fiber_fubini {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (A : Set α) (B : α → Set β) (hA : MeasurableSet A) (hB : ∀ a, MeasurableSet (B a))
    {S : Set (α × β)} (hS_eq : S = {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1})
    (hS : MeasurableSet S) {F : α × β → ℝ} (hF : IntegrableOn F S volume) :
    IntegrableOn (fun a ↦ ∫ b in B a, F (a, b)) A volume ∧
      (∫ p in S, F p) = ∫ a in A, ∫ b in B a, F (a, b) := by
  have hprod : Integrable (S.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hS).mpr hF
  have hslice : (fun a ↦ ∫ b, S.indicator F (a, b)) =
      A.indicator (fun a ↦ ∫ b in B a, F (a, b)) := by
    ext a; by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, ← integral_indicator (hB a)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_); dsimp only
      by_cases hb : b ∈ B a
      · rw [Set.indicator_of_mem (hS_eq ▸ ⟨ha, hb⟩), Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem (fun h ↦ hb (hS_eq ▸ h).2), Set.indicator_of_notMem hb]
    · rw [Set.indicator_of_notMem ha, show (fun b ↦ S.indicator F (a, b)) = fun _ ↦ 0 from
        funext fun _ ↦ Set.indicator_of_notMem (fun h : (a, _) ∈ S ↦ ha (hS_eq ▸ h).1) _,
        integral_zero]
  exact ⟨(integrable_indicator_iff hA).mp (hslice ▸ hprod.integral_prod_left), by
    rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hprod,
      ← integral_indicator hA]; exact congrArg (fun g ↦ ∫ a, g a) hslice⟩

private noncomputable def shuffleSlice {n p m : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (j : Fin p) (y : ℝ) (H : ((Fin p → ℝ) × (Fin m → ℝ)) → ℝ) (S : Finset (Fin n))
    (ξ : Fin n → ℝ) : ℝ :=
  if hSm : S ∈ shuffles n p j.1 then
    ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
      H (shuffleCoordEquiv hm hn j.2 S hSm (ξ, s))
  else 0

private theorem shuffleSlice_fubini {n p m : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (j : Fin p) (y : ℝ) {H : ((Fin p → ℝ) × (Fin m → ℝ)) → ℝ} (hH_meas : Measurable H)
    {M : ℝ} (hH_bdd : ∀ z ∈ shuffleCodom p m j y, |H z| ≤ M) :
    (∀ S ∈ shuffles n p j.1, IntegrableOn (shuffleSlice hm hn j y H S) (simplex n y) volume) ∧
      IntegrableOn (fun η ↦ ∫ ζ in simplex m (η j), H (η, ζ)) (simplex p y) volume ∧
      (∑ S ∈ shuffles n p j.1, ∫ ξ in simplex n y, shuffleSlice hm hn j y H S ξ) =
        ∫ η in simplex p y, ∫ ζ in simplex m (η j), H (η, ζ) := by
  have hH_int : IntegrableOn H (shuffleCodom p m j y) volume :=
    integrableOn_of_meas_bdd_subset (measurableSet_shuffleCodom p m j y)
      (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).measure_lt_top)
      (fun ⟨η, ζ⟩ ⟨hη, hζ⟩ ↦ ⟨simplex_subset_cube p y hη,
        simplex_subset_cube m y (simplex_mono m (hη.1 j).2 hζ)⟩) hH_meas hH_bdd
  obtain ⟨hcodom_slice_int, hcodom_eq⟩ := fiber_fubini (S := shuffleCodom p m j y) (simplex p y)
    (fun η ↦ simplex m (η j)) (measurableSet_simplex p y) (fun η ↦ measurableSet_simplex m (η j))
    rfl (measurableSet_shuffleCodom p m j y) hH_int
  have hdom_each : ∀ (S : Finset (Fin n)) (hSm : S ∈ shuffles n p j.1),
      IntegrableOn (shuffleSlice hm hn j y H S) (simplex n y) volume ∧
        (∫ ξ in simplex n y, shuffleSlice hm hn j y H S ξ) =
          ∫ z in shuffleCoordEquiv hm hn j.2 S hSm '' shuffleDomStrict n j.1 (by omega) y, H z := by
    intro S hSm
    have hcomp_int : IntegrableOn (fun q ↦ H (shuffleCoordEquiv hm hn j.2 S hSm q))
        (shuffleDomClosed n j.1 (by omega) y) volume := by
      refine integrableOn_of_meas_bdd_subset (measurableSet_shuffleDomClosed n j.1 (by omega) y)
        (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).measure_lt_top)
        (fun ⟨ξ, s⟩ ⟨hξ, hs⟩ ↦ ⟨simplex_subset_cube n y hξ, le_trans (hξ.1 _).1 hs.1,
          le_trans hs.2 (prevCoord_le hξ j.1)⟩)
        (hH_meas.comp (shuffleCoordEquiv hm hn j.2 S hSm).measurable) fun q hq ↦ hH_bdd _ ?_
      rw [shuffleCoordEquiv_apply]; dsimp only [shuffleCodom, Set.mem_ofPred_eq]
      refine ⟨shuffleLeft_mem_simplex hm hn j.2 hSm hq.1 hq.2, ?_⟩
      rw [shuffleLeft_of_eq _ _ _ _ _ (rfl : j.1 = j.1)]
      exact shuffleRight_mem_simplex hm hn j.2 hSm hq.1 hq.2
    obtain ⟨hslice_int, hdom_eq⟩ := fiber_fubini (S := shuffleDomClosed n j.1 (by omega) y)
      (simplex n y) (fun ξ ↦ Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1))
      (measurableSet_simplex n y) (fun _ ↦ measurableSet_Icc) rfl
      (measurableSet_shuffleDomClosed n j.1 (by omega) y) hcomp_int
    have hsl_eq : shuffleSlice hm hn j y H S = fun ξ ↦
        ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          H (shuffleCoordEquiv hm hn j.2 S hSm (ξ, s)) := by ext ξ; simp [shuffleSlice, hSm]
    refine ⟨hsl_eq ▸ hslice_int, ?_⟩
    rw [hsl_eq, ← hdom_eq, ← setIntegral_congr_set (shuffleDomStrict_ae_eq n j.1 (by omega) y)]
    set Φ := shuffleCoordEquiv hm hn j.2 S hSm
    set Ω := shuffleDomStrict n j.1 (by omega) y
    have hpre : Φ ⁻¹' (Φ '' Ω) = Ω := Set.preimage_image_eq Ω Φ.injective
    conv_lhs => rw [← hpre]
    exact (measurePreserving_shuffleCoordEquiv hm hn j.2 S hSm).setIntegral_preimage_emb
      Φ.measurableEmbedding H (Φ '' Ω)
  refine ⟨fun S hSm ↦ (hdom_each S hSm).1, hcodom_slice_int, ?_⟩
  rw [Finset.sum_congr rfl (fun S hSm ↦ show (∫ ξ in simplex n y, shuffleSlice hm hn j y H S ξ) =
      ∫ z in (if hS : S ∈ shuffles n p j.1 then
        shuffleCoordEquiv hm hn j.2 S hS '' shuffleDomStrict n j.1 (by omega) y else ∅), H z by
    simp only [hSm, ↓reduceDIte]; exact (hdom_each S hSm).2),
    ← integral_biUnion_finset (shuffles n p j.1)
      (fun S hSm ↦ by
        simp only [hSm, ↓reduceDIte]
        exact (shuffleCoordEquiv hm hn j.2 S hSm).measurableEmbedding.measurableSet_image.mpr
          (measurableSet_shuffleDomStrict n j.1 (by omega) y))
      (pairwiseDisjoint_image_shuffleDomStrict hm hn j y)
      (fun S hSm ↦ by
        simp only [hSm, ↓reduceDIte]
        exact hH_int.mono_set (image_shuffleDomStrict_subset hm hn j hSm y)),
    setIntegral_congr_set (biUnion_image_shuffleDomStrict_ae_eq hm hn j y), hcodom_eq]

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change f a x + (∑ i ∈ s, f i x) = ∑ i ∈ insert a s, f i x
    exact (Finset.sum_insert (M := ℝ) (f := fun i ↦ f i x) ha).symm

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Finset.sum_insert ha),
      integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hs_int),
      ih hs_int, Finset.sum_insert ha]

/-- Shuffle-partition Fubini identity expressing
$\int_{T_n(y)} B_n^m[k, g](y, \xi)\, v^{\otimes n}(\xi)\, d\xi$ as a sum over $j$ of nested
integrals over $T_{n-m+1}(y)$ and $T_m(\eta_j)$. -/
theorem integral_couplingOp_mul_tensorProd {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n - 1)
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkMeas : Measurable (Function.uncurry k)) (hgMeas : Measurable (Function.uncurry g))
    (hkBdd : ∃ Mk ≥ 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) z, |k z η| ≤ Mk)
    (hgBdd : ∃ Mg ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg)
    {v : ℝ → ℝ} (hvMeas : Measurable v)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hvBdd : ∃ Mv ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) y, |v s| ≤ Mv) :
    (∫ ξ in simplex n y, couplingOp n m k g y ξ * tensorProd n v ξ) =
      ∑ j : Fin (n - m + 1),
        ∫ η in simplex (n - m + 1) y,
          k y η * (∏ i ∈ Finset.univ.erase j, v (η i)) *
            (∫ ζ in simplex m (η j), g (η j) ζ * tensorProd m v ζ) := by
  obtain ⟨Mk, hMk, hkbd⟩ := hkBdd
  obtain ⟨Mg, hMg, hgbd⟩ := hgBdd
  obtain ⟨Mv, hMv, hvbd⟩ := hvBdd
  let p := n - m + 1
  have hm1 : 1 ≤ m := by omega
  have hnp : n = p + m - 1 := by omega
  let H : Fin p → ((Fin p → ℝ) × (Fin m → ℝ)) → ℝ := fun j z ↦
    k y z.1 * (∏ i ∈ Finset.univ.erase j, v (z.1 i)) * (g (z.1 j) z.2 * tensorProd m v z.2)
  have hH_meas : ∀ j : Fin p, Measurable (H j) := fun j ↦ by
    have h1 : Measurable (fun z : (Fin p → ℝ) × (Fin m → ℝ) ↦ k y z.1) :=
      hkMeas.comp ((measurable_const (a := y)).prodMk measurable_fst)
    have h2 : Measurable (fun z : (Fin p → ℝ) × (Fin m → ℝ) ↦
        ∏ i ∈ Finset.univ.erase j, v (z.1 i)) :=
      Finset.measurable_prod _ fun i _ ↦ hvMeas.comp ((measurable_pi_apply i).comp measurable_fst)
    have h31 : Measurable (fun z : (Fin p → ℝ) × (Fin m → ℝ) ↦ z.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have h3 : Measurable (fun z : (Fin p → ℝ) × (Fin m → ℝ) ↦ g (z.1 j) z.2) :=
      hgMeas.comp (h31.prodMk measurable_snd)
    have h4 : Measurable (fun z : (Fin p → ℝ) × (Fin m → ℝ) ↦ tensorProd m v z.2) :=
      Finset.measurable_prod _ fun r _ ↦ hvMeas.comp ((measurable_pi_apply r).comp measurable_snd)
    exact (h1.mul h2).mul (h3.mul h4)
  have hH_bdd : ∀ j : Fin p, ∀ z ∈ shuffleCodom p m j y,
      |H j z| ≤ Mk * Mv ^ (p - 1) * (Mg * Mv ^ m) := fun j z ⟨hη, hζ⟩ ↦ by
    dsimp only [H]; rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, abs_tensorProd]
    have h2 : (∏ i ∈ Finset.univ.erase j, |v (z.1 i)|) ≤ Mv ^ (p - 1) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hvbd _ (hη.1 i)).trans_eq
        (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin])
    have hj01 : z.1 j ∈ Set.Icc (0 : ℝ) 1 := ⟨(hη.1 j).1, (hη.1 j).2.trans hy.2⟩
    have h4 : (∏ r : Fin m, |v (z.2 r)|) ≤ Mv ^ m :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
        hvbd _ ⟨(hζ.1 r).1, (hζ.1 r).2.trans (hη.1 j).2⟩).trans_eq
        (by rw [Finset.prod_const, Finset.card_fin])
    exact mul_le_mul
      (mul_le_mul (hkbd y hy z.1 hη) h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMk)
      (mul_le_mul (hgbd (z.1 j) hj01 z.2 hζ) h4 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMg)
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg hMk (pow_nonneg hMv _))
  have hfub := fun j : Fin p ↦ shuffleSlice_fubini hm1 hnp j y (hH_meas j) (hH_bdd j)
  have hcongr : (∫ ξ in simplex n y, couplingOp n m k g y ξ * tensorProd n v ξ) =
      ∫ ξ in simplex n y,
        ∑ j : Fin p, ∑ S ∈ shuffles n p j.1, shuffleSlice hm1 hnp j y (H j) S ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [couplingOp_def]
    simp only [hm, hmn, and_self, ↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S hSm ↦ ?_
    have hSm' : S ∈ shuffles n (n - m + 1) j.1 := hSm
    simp only [shuffleSlice, hSm, hSm', ↓reduceDIte, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [tensorProd_eq_shuffleCoordEquiv hm1 hnp j.2 S hSm v (ξ, s)]
    dsimp only [H]; rw [shuffleCoordEquiv_apply]; dsimp only
    rw [shuffleLeft_of_eq _ _ _ _ _ (rfl : j.1 = j.1)]; ring
  rw [hcongr, integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ (hfub j).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_sum_finset _ (hfub j).1, (hfub j).2.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only [H]; rw [integral_const_mul]

/-! ## Section 2: Characteristic Integration Bound -/

private theorem measurable_uncurry_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → β → ℝ} (hF : Measurable (Function.uncurry F)) (a : α) :
    Measurable (F a) :=
  hF.comp ((measurable_const (a := a)).prodMk measurable_id)

private theorem memLp_two_simplex_of_meas_bdd {n : ℕ} {y M : ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (hb : ∀ ξ ∈ simplex n y, |g ξ| ≤ M) :
    MemLp g 2 (simplexMeasure n y) := by
  refine (memLp_top_of_bound hg.aestronglyMeasurable M ?_).mono_exponent le_top
  rw [simplexMeasure_def, ae_restrict_iff' (measurableSet_simplex n y)]
  exact Filter.Eventually.of_forall fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hb ξ hξ

private theorem controllerKernel_simplexL2Norm_le_integral_bound
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc 0 x) volume)
    (hφ_nn : ∀ y ∈ Set.Icc 0 x, 0 ≤ φ y)
    (hG : ∀ y ∈ Set.Icc 0 x, simplexL2Norm n y (rawKernelOp f n y) ≤ φ y) :
    simplexL2Norm n x (controllerKernel f n x) ≤ ∫ y in Set.Icc 0 x, φ y := by
  set h := controllerKernel f n x
  set G := rawKernelOp f n
  obtain ⟨Mk, _, hkbd⟩ := controllerKernel_bounded hf n
  obtain ⟨MG, hMG, hGbd⟩ := rawKernelOp_bounded hf n
  have hk_meas : Measurable h := measurable_uncurry_slice (measurable_controllerKernel hf n) x
  have hmem : MemLp h 2 (simplexMeasure n x) := controllerKernel_memLp_two hf n hx
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let E : Set ((Fin n → ℝ) × ℝ) := {q | q.1 ∈ simplex n x ∧ q.2 ∈ Set.Icc (x - q.1 lastIdx) x}
  have hE_meas : MeasurableSet E :=
    (((isClosed_simplex n x).preimage continuous_fst).inter
      ((isClosed_le (continuous_const.sub ((continuous_apply lastIdx).comp continuous_fst))
          continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).measurableSet
  have hE_sub : E ⊆ cube n x ×ˢ Set.Icc 0 x := fun ⟨ξ, _⟩ ⟨hξ, hy⟩ ↦
    ⟨simplex_subset_cube n x hξ, by linarith [(hξ.1 lastIdx).2, hy.1], hy.2⟩
  let K : (Fin n → ℝ) × ℝ → ℝ := fun q ↦ -G q.2 (fun i ↦ q.1 i + (q.2 - x)) * h q.1
  have hK_meas : Measurable K :=
    ((rawKernelOp_measurable hf n).comp
      (measurable_snd.prodMk (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).add
          (measurable_snd.sub measurable_const)))).neg.mul (hk_meas.comp measurable_fst)
  have hshift_simp : ∀ q ∈ E, (fun i : Fin n ↦ q.1 i + (q.2 - x)) ∈ simplex n q.2 := by
    rintro ⟨ξ, y⟩ ⟨hξ, hy⟩
    refine ⟨fun i ↦ ⟨?_, by linarith [(hξ.1 i).2]⟩, fun a b hab ↦ by linarith [hξ.2 hab]⟩
    have hi_le : i ≤ lastIdx := Fin.mk_le_mk.mpr (by omega)
    linarith [hξ.2 hi_le, hy.1]
  have hK_int : IntegrableOn K E volume := by
    refine integrableOn_of_meas_bdd_subset (M := MG * Mk) hE_meas
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).measure_lt_top
      hE_sub hK_meas fun q hq ↦ ?_
    dsimp only [K]; rw [abs_mul, abs_neg]
    exact mul_le_mul
      (hGbd q.2 ⟨by linarith [(hq.1.1 lastIdx).2, hq.2.1], hq.2.2.trans hx.2⟩ _ (hshift_simp q hq))
      (hkbd x hx q.1 hq.1) (abs_nonneg _) hMG
  have hprod_int : Integrable (E.indicator K) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hE_meas).mpr hK_int
  have hsq_eq : simplexL2Norm n x h ^ 2 = ∫ q, E.indicator K q ∂(volume.prod volume) := by
    rw [simplexL2Norm_sq_eq_integral hmem, ← Measure.volume_eq_prod, integral_indicator hE_meas,
      (fiber_fubini (simplex n x) (fun ξ ↦ Set.Icc (x - ξ lastIdx) x) (measurableSet_simplex n x)
        (fun _ ↦ measurableSet_Icc) rfl hE_meas hK_int).2]
    refine setIntegral_congr_ae (measurableSet_simplex n x)
      (Filter.Eventually.of_forall fun ξ _ ↦ ?_)
    rw [sq_abs, sq]
    have hk_eq : h ξ = -∫ s in Set.Icc (0 : ℝ) (ξ lastIdx),
        G (x - ξ lastIdx + s) (fun i ↦ ξ i - ξ lastIdx + s) :=
      controllerKernel_eq_integral_rawKernelOp f hn x ξ
    conv_lhs => arg 1; rw [hk_eq]
    rw [neg_mul, ← integral_mul_const, ← integral_neg]
    let es : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (x - ξ lastIdx)
    have hpre_s : es ⁻¹' Set.Icc (x - ξ lastIdx) x = Set.Icc 0 (ξ lastIdx) := by
      ext s; simp only [es, MeasurableEquiv.coe_addRight, Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro hs <;> constructor <;> linarith
    rw [← hpre_s]
    refine Eq.trans ?_
      ((measurePreserving_add_right volume (x - ξ lastIdx)).setIntegral_preimage_emb
        es.measurableEmbedding (fun y ↦ K (ξ, y)) (Set.Icc (x - ξ lastIdx) x))
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [K, es, MeasurableEquiv.coe_addRight]
    rw [show x - ξ lastIdx + s = s + (x - ξ lastIdx) by ring,
      show (fun i : Fin n ↦ ξ i - ξ lastIdx + s) =
        fun i ↦ ξ i + (s + (x - ξ lastIdx) - x) by ext i; ring]; ring
  have hswap : (∫ q, E.indicator K q ∂(volume.prod volume)) =
      ∫ y in Set.Icc 0 x, ∫ ξ, E.indicator K (ξ, y) := by
    rw [integral_prod_symm _ hprod_int, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Set.Icc 0 x
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun ξ : Fin n → ℝ ↦ E.indicator K (ξ, y)) = fun _ ↦ 0 :=
        funext fun _ ↦ Set.indicator_of_notMem (fun hq : (_, y) ∈ E ↦ hy (hE_sub hq).2) _
      rw [h0, integral_zero]
  have hslice_le : ∀ y ∈ Set.Icc 0 x,
      (∫ ξ, E.indicator K (ξ, y)) ≤ φ y * simplexL2Norm n x h := by
    intro y hy
    let τ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.addRight (fun _ : Fin n ↦ x - y)
    have hτ_mp : MeasurePreserving τ volume volume :=
      measurePreserving_add_right volume (fun _ : Fin n ↦ x - y)
    have hEy : {ξ : Fin n → ℝ | (ξ, y) ∈ E} = τ '' simplex n y := by
      ext ξ
      simp only [Set.mem_ofPred_eq, E, Set.mem_Icc, hy.2, and_true, Set.mem_image]
      constructor
      · rintro ⟨hξ, hy1⟩
        refine ⟨fun i ↦ ξ i + (y - x), ⟨fun i ↦ ⟨?_, by linarith [(hξ.1 i).2]⟩,
          fun a b hab ↦ by linarith [hξ.2 hab]⟩, by ext i; dsimp [τ]; ring⟩
        have hi_le : i ≤ lastIdx := Fin.mk_le_mk.mpr (by omega)
        linarith [hξ.2 hi_le, hy1]
      · rintro ⟨η, hη, rfl⟩
        exact ⟨⟨fun i ↦ ⟨by dsimp [τ]; linarith [(hη.1 i).1, hy.2],
          by dsimp [τ]; linarith [(hη.1 i).2]⟩,
          fun a b hab ↦ by dsimp [τ]; linarith [hη.2 hab]⟩,
          by dsimp [τ]; linarith [(hη.1 lastIdx).1]⟩
    have hslice_eq : (∫ ξ, E.indicator K (ξ, y)) =
        ∫ η in simplex n y, (-G y η) * h (τ η) := by
      have hind : (fun ξ : Fin n → ℝ ↦ E.indicator K (ξ, y)) =
          {ξ : Fin n → ℝ | (ξ, y) ∈ E}.indicator (fun ξ ↦ K (ξ, y)) := by
        ext ξ; by_cases hq : (ξ, y) ∈ E <;> simp [hq]
      rw [hind, hEy, integral_indicator (τ.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_simplex n y))]
      have hpre : τ ⁻¹' (τ '' simplex n y) = simplex n y := Set.preimage_image_eq _ τ.injective
      rw [← hτ_mp.setIntegral_preimage_emb τ.measurableEmbedding (fun ξ ↦ K (ξ, y))
        (τ '' simplex n y), hpre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      have hfun : (fun i : Fin n ↦ τ η i + (y - x)) = η := by ext i; dsimp [τ]; ring
      dsimp only [K]; rw [hfun]
    rw [hslice_eq]
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    have hG_lp : MemLp (-G y) 2 (simplexMeasure n y) := (rawKernelOp_memLp_two hf n hy01).neg
    have hτ_sub : τ '' simplex n y ⊆ simplex n x := by rw [← hEy]; exact fun _ hξ ↦ hξ.1
    have hh_lp : MemLp (fun η ↦ h (τ η)) 2 (simplexMeasure n y) :=
      memLp_two_simplex_of_meas_bdd (hk_meas.comp τ.measurable)
        fun η hη ↦ hkbd x hx (τ η) (hτ_sub ⟨η, hη, rfl⟩)
    have hh_norm : simplexL2Norm n y (fun η ↦ h (τ η)) ≤ simplexL2Norm n x h := by
      refine (sq_le_sq₀ (simplexL2Norm_nonneg n y _) (simplexL2Norm_nonneg n x h)).mp ?_
      rw [simplexL2Norm_sq_eq_integral hh_lp, simplexL2Norm_sq_eq_integral hmem]
      have hpre : τ ⁻¹' (τ '' simplex n y) = simplex n y := Set.preimage_image_eq _ τ.injective
      conv_lhs => rw [← hpre]
      rw [hτ_mp.setIntegral_preimage_emb τ.measurableEmbedding (fun ξ ↦ |h ξ| ^ 2)
        (τ '' simplex n y)]
      have hsq_int : IntegrableOn (fun ξ ↦ |h ξ| ^ 2) (simplex n x) volume := by
        simpa [IntegrableOn, simplexMeasure_def, sq_abs] using hmem.integrable_sq
      exact setIntegral_mono_set hsq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hτ_sub)
    have hG_norm : simplexL2Norm n y (-G y) = simplexL2Norm n y (G y) := by
      rw [simplexL2Norm_def, simplexL2Norm_def, eLpNorm_neg]
    calc
      (∫ η in simplex n y, (-G y η) * h (τ η))
          ≤ simplexL2Norm n y (-G y) * simplexL2Norm n y (fun η ↦ h (τ η)) :=
        integral_mul_le_simplexL2Norm_mul_simplexL2Norm hG_lp hh_lp
      _ = simplexL2Norm n y (G y) * simplexL2Norm n y (fun η ↦ h (τ η)) := by rw [hG_norm]
      _ ≤ φ y * simplexL2Norm n x h :=
        mul_le_mul (hG y hy) hh_norm (simplexL2Norm_nonneg n y _) (hφ_nn y hy)
  have htot : simplexL2Norm n x h ^ 2 ≤ (∫ y in Set.Icc 0 x, φ y) * simplexL2Norm n x h := by
    rw [hsq_eq, hswap, ← integral_mul_const]
    exact setIntegral_mono_on hprod_int.integral_prod_right.integrableOn
      (hφ_int.mul_const _) measurableSet_Icc hslice_le
  rcases eq_or_lt_of_le (simplexL2Norm_nonneg n x h) with h0 | hpos
  · rw [← h0]; exact setIntegral_nonneg measurableSet_Icc hφ_nn
  · exact le_of_mul_le_mul_right (by simpa [sq] using htot) hpos

/-! ## Section 3: Coupling $L^2$ Bound and Strong Induction for Proposition 1 -/

private theorem couplingOp_memLp_two {n m : ℕ}
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkMeas : Measurable (Function.uncurry k)) (hgMeas : Measurable (Function.uncurry g))
    {Mk Mg : ℝ} (hMk : 0 ≤ Mk) (hMg : 0 ≤ Mg)
    (hk : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) z, |k z η| ≤ Mk)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (couplingOp n m k g y) 2 (simplexMeasure n y) := by
  have hmeas : Measurable (couplingOp n m k g y) :=
    measurable_uncurry_slice (measurable_couplingOp hkMeas hgMeas) y
  obtain ⟨_, _, hbd⟩ := bounded_couplingOp hkMeas hgMeas hMk hMg hk hg
  exact memLp_two_simplex_of_meas_bdd hmeas fun ξ hξ ↦ hbd y hy ξ hξ

private theorem couplingOp_simplexL2Norm_sq_le {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n - 1)
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkMeas : Measurable (Function.uncurry k)) (hgMeas : Measurable (Function.uncurry g))
    (hkBdd : ∃ Mk ≥ 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) z, |k z η| ≤ Mk)
    {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    simplexL2Norm n y (couplingOp n m k g y) ^ 2 ≤
      Mg ^ 2 * (Nat.choose n m : ℝ) * ((n - m + 1 : ℕ) : ℝ) *
        (y ^ (m + 1) / (m.factorial : ℝ)) *
        simplexL2Norm (n - m + 1) y (k y) ^ 2 := by
  obtain ⟨Mk, hMk, hkbd⟩ := hkBdd
  let p := n - m + 1
  have hm1 : 1 ≤ m := by omega
  have hnp : n = p + m - 1 := by omega
  have hcop_lp : MemLp (couplingOp n m k g y) 2 (simplexMeasure n y) :=
    couplingOp_memLp_two hkMeas hgMeas hMk hMg hkbd hg hy
  have hk_slice_meas : Measurable (k y) := measurable_uncurry_slice hkMeas y
  have hk_lp : MemLp (k y) 2 (simplexMeasure p y) :=
    memLp_two_simplex_of_meas_bdd hk_slice_meas fun η hη ↦ hkbd y hy η hη
  let K0 : ((Fin p → ℝ) × (Fin m → ℝ)) → ℝ := fun z ↦ k y z.1 ^ 2
  have hK0_meas : Measurable K0 := (hk_slice_meas.comp measurable_fst).pow_const 2
  have hK0_bd : ∀ (j : Fin p), ∀ z ∈ shuffleCodom p m j y, |K0 z| ≤ Mk ^ 2 := fun _ z hz ↦ by
    dsimp only [K0]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hkbd y hy z.1 hz.1) 2
  have hsub_meas : ∀ (j : Fin p) (S : Finset (Fin n)) (hSm : S ∈ shuffles n p j.1) (ξ : Fin n → ℝ),
      Measurable (fun s : ℝ ↦ k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ)) :=
    fun j S hSm ξ ↦ hk_slice_meas.comp (Measurable.of_eval fun i ↦ by
      by_cases hi : i.1 < j.1
      · simp_rw [shuffleLeft_of_lt _ _ _ _ _ hi]; exact measurable_const
      · by_cases hieq : i.1 = j.1
        · simp_rw [shuffleLeft_of_eq _ _ _ _ _ hieq]; exact measurable_id
        · simp_rw [shuffleLeft_of_gt _ _ _ _ _ (show j.1 < i.1 by omega)]; exact measurable_const)
  let slSum : Fin p → (Fin n → ℝ) → ℝ := fun j ξ ↦
    ∑ S ∈ shuffles n p j.1, shuffleSlice hm1 hnp j y K0 S ξ
  have hpt : ∀ ξ ∈ simplex n y, |couplingOp n m k g y ξ| ^ 2 ≤
      Mg ^ 2 * y * (Nat.choose n m : ℝ) * ∑ j : Fin p, slSum j ξ := by
    intro ξ hξ
    let absSl : Fin p → Finset (Fin n) → ℝ := fun j S ↦
      if hSm : S ∈ shuffles n p j.1 then
        ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          |k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ)|
      else 0
    have habsSl_nn : ∀ (j : Fin p), ∀ S ∈ shuffles n p j.1, 0 ≤ absSl j S := fun j S hSm ↦ by
      simp only [absSl, hSm, ↓reduceDIte]; exact integral_nonneg fun _ ↦ abs_nonneg _
    have habs_le : |couplingOp n m k g y ξ| ≤
        Mg * ∑ j : Fin p, ∑ S ∈ shuffles n p j.1, absSl j S := by
      rw [couplingOp_def]; simp only [hm, hmn, and_self, ↓reduceDIte]; rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hSm ↦ ?_)
      have hSm_p : S ∈ shuffles n p j.1 := hSm
      simp only [absSl, hSm, hSm_p, ↓reduceDIte]
      have hs01 : ∀ s ∈ Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1), s ∈ Set.Icc (0 : ℝ) 1 :=
        fun s hs ↦ ⟨le_trans (hξ.1 _).1 hs.1, (hs.2.trans (prevCoord_le hξ j.1)).trans hy.2⟩
      have hg_m : Measurable (fun s : ℝ ↦
          g s (shuffleRight (tailFin n j.1 \ S) (card_tailFin_sdiff hm1 hnp j.2 hSm) ξ)) :=
        hgMeas.comp (measurable_id.prodMk (measurable_const (a := _)))
      have hprod_int : IntegrableOn (fun s ↦
          |k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S) (card_tailFin_sdiff hm1 hnp j.2 hSm) ξ)|)
          (Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1)) volume := by
        refine integrableOn_of_meas_bdd_subset (M := Mk * Mg) measurableSet_Icc
          isCompact_Icc.measure_lt_top Set.Subset.rfl
          (continuous_abs.measurable.comp ((hsub_meas j S hSm ξ).mul hg_m)) fun s hs ↦ ?_
        rw [abs_abs, abs_mul]
        exact mul_le_mul (hkbd y hy _ (shuffleLeft_mem_simplex hm1 hnp j.2 hSm hξ hs))
          (hg s (hs01 s hs) _ (shuffleRight_mem_simplex hm1 hnp j.2 hSm hξ hs)) (abs_nonneg _) hMk
      have hk_int : IntegrableOn (fun s ↦
          |k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ)|)
          (Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1)) volume := by
        refine integrableOn_of_meas_bdd_subset (M := Mk) measurableSet_Icc
          isCompact_Icc.measure_lt_top Set.Subset.rfl
          (continuous_abs.measurable.comp (hsub_meas j S hSm ξ)) fun s hs ↦ ?_
        rw [abs_abs]
        exact hkbd y hy _ (shuffleLeft_mem_simplex hm1 hnp j.2 hSm hξ hs)
      refine abs_integral_le_integral_abs.trans ?_; rw [← integral_const_mul]
      refine setIntegral_mono_on hprod_int (hk_int.const_mul Mg) measurableSet_Icc fun s hs ↦ ?_
      rw [abs_mul, mul_comm Mg]
      exact mul_le_mul_of_nonneg_left
        (hg s (hs01 s hs) _ (shuffleRight_mem_simplex hm1 hnp j.2 hSm hξ hs)) (abs_nonneg _)
    let len : Fin p → ℝ := fun j ↦ prevCoord y ξ j.1 - ξ ⟨j.1, by omega⟩
    have hlen_nn : ∀ j : Fin p, 0 ≤ len j :=
      fun _ ↦ sub_nonneg.mpr (coord_le_prevCoord hξ (by omega))
    have hsq_nn : ∀ (j : Fin p), ∀ S ∈ shuffles n p j.1,
        0 ≤ shuffleSlice hm1 hnp j y K0 S ξ := fun j S hSm ↦ by
      simp only [shuffleSlice, hSm, ↓reduceDIte]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hinner : ∀ j : Fin p, (∑ S ∈ shuffles n p j.1, absSl j S) ≤
        Real.sqrt (len j) * Real.sqrt ((Nat.choose n m : ℝ) * slSum j ξ) := fun j ↦ by
      have hcsS := Finset.sum_mul_sq_le_sq_mul_sq (shuffles n p j.1) (fun _ ↦ (1 : ℝ)) (absSl j)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcsS
      have hSsq : ∀ S ∈ shuffles n p j.1,
          absSl j S ^ 2 ≤ len j * shuffleSlice hm1 hnp j y K0 S ξ := fun S hSm ↦ by
        simp only [absSl, shuffleSlice, hSm, ↓reduceDIte]
        refine (sq_integral_le_len_mul_integral_sq (coord_le_prevCoord hξ (by omega))
          (continuous_abs.measurable.comp (hsub_meas j S hSm ξ)) (M := Mk)
          fun s hs ↦ ?_).trans_eq ?_
        · dsimp only [Function.comp_apply]; rw [abs_abs]
          exact hkbd y hy _ (shuffleLeft_mem_simplex hm1 hnp j.2 hSm hξ hs)
        · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only [Function.comp_apply, K0]; rw [abs_abs, sq_abs, shuffleCoordEquiv_apply]
      have hbound : (∑ S ∈ shuffles n p j.1, absSl j S) ^ 2 ≤
          len j * ((Nat.choose n m : ℝ) * slSum j ξ) := by
        refine hcsS.trans ?_
        have h1 := mul_le_mul (Nat.cast_le.mpr (card_shuffles_le hm1 hnp j.2))
          (Finset.sum_le_sum hSsq) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
        dsimp only [slSum]; rw [← Finset.mul_sum] at h1; linarith
      have hsqrt := Real.sqrt_le_sqrt hbound
      rwa [Real.sqrt_sq (Finset.sum_nonneg (habsSl_nn j)), Real.sqrt_mul (hlen_nn j)] at hsqrt
    have hsum_nn : 0 ≤ ∑ j : Fin p, ∑ S ∈ shuffles n p j.1, absSl j S :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg (habsSl_nn j)
    have hcsJ := (pow_le_pow_left₀ hsum_nn (Finset.sum_le_sum fun j _ ↦ hinner j) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin p ↦ Real.sqrt (len j))
        (fun j : Fin p ↦ Real.sqrt ((Nat.choose n m : ℝ) * slSum j ξ)))
    have hlen_sum : (∑ j : Fin p, Real.sqrt (len j) ^ 2) ≤ y := by
      rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hlen_nn j)]
      have htel := sum_prevCoord_sub (show p ≤ n by omega) y ξ
      simp only [show p ≠ 0 by omega, ↓reduceDIte] at htel
      change (∑ j : Fin p, (prevCoord y ξ j.1 - ξ ⟨j.1, by omega⟩)) ≤ y
      rw [htel]; linarith [(hξ.1 ⟨p - 1, by omega⟩).1]
    have hsq_sum : (∑ j : Fin p, Real.sqrt ((Nat.choose n m : ℝ) * slSum j ξ) ^ 2) =
        (Nat.choose n m : ℝ) * ∑ j : Fin p, slSum j ξ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (hsq_nn j)))
    have hsum_sq : (∑ j : Fin p, ∑ S ∈ shuffles n p j.1, absSl j S) ^ 2 ≤
        y * (Nat.choose n m : ℝ) * ∑ j : Fin p, slSum j ξ := by
      rw [hsq_sum] at hcsJ; refine hcsJ.trans ?_; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hlen_sum (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg (hsq_nn j)))
    refine (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans ?_; rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg Mg)).trans_eq (by ring)
  have hfub := fun j : Fin p ↦ shuffleSlice_fubini hm1 hnp j y hK0_meas (hK0_bd j)
  have hk2_int : IntegrableOn (fun η ↦ |k y η| ^ 2) (simplex p y) volume := by
    simpa [IntegrableOn, simplexMeasure_def, sq_abs] using hk_lp.integrable_sq
  have hsum_j_le : ∀ j : Fin p,
      (∑ S ∈ shuffles n p j.1, ∫ ξ in simplex n y, shuffleSlice hm1 hnp j y K0 S ξ) ≤
        (y ^ m / (m.factorial : ℝ)) * simplexL2Norm p y (k y) ^ 2 := fun j ↦ by
    rw [(hfub j).2.2]
    refine (setIntegral_mono_on (hfub j).2.1 (hk2_int.const_mul (y ^ m / (m.factorial : ℝ)))
      (measurableSet_simplex p y) fun η hη ↦ ?_).trans_eq ?_
    · dsimp only [K0]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_simplex (hη.1 j).1,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (hη.1 j).1 m) (Nat.cast_nonneg _)), sq_abs]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hη.1 j).1 (hη.1 j).2 m)
          (Nat.cast_nonneg _)) (sq_nonneg _)
    · rw [integral_const_mul, simplexL2Norm_sq_eq_integral hk_lp]
  rw [simplexL2Norm_sq_eq_integral hcop_lp]
  have hcop2_int : IntegrableOn (fun ξ ↦ |couplingOp n m k g y ξ| ^ 2) (simplex n y) volume := by
    simpa [IntegrableOn, simplexMeasure_def, sq_abs] using hcop_lp.integrable_sq
  have hR_int : IntegrableOn
      (fun ξ ↦ Mg ^ 2 * y * (Nat.choose n m : ℝ) * ∑ j : Fin p, slSum j ξ)
      (simplex n y) volume :=
    (integrable_sum_finset _ fun j _ ↦ integrable_sum_finset _ (hfub j).1).const_mul _
  refine (setIntegral_mono_on hcop2_int hR_int (measurableSet_simplex n y) hpt).trans ?_
  rw [integral_const_mul, integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ (hfub j).1]
  have hsum_all : (∑ j : Fin p, ∫ ξ in simplex n y, slSum j ξ) ≤
      (p : ℝ) * ((y ^ m / (m.factorial : ℝ)) * simplexL2Norm p y (k y) ^ 2) := by
    refine (Finset.sum_le_sum
      (g := fun _ : Fin p ↦ (y ^ m / (m.factorial : ℝ)) * simplexL2Norm p y (k y) ^ 2)
      fun j _ ↦ ?_).trans_eq (by simp [p])
    dsimp only [slSum]; rw [integral_sum_finset _ (hfub j).1]; exact hsum_j_le j
  refine (mul_le_mul_of_nonneg_left hsum_all
    (mul_nonneg (mul_nonneg (sq_nonneg Mg) hy.1) (Nat.cast_nonneg _))).trans_eq ?_
  dsimp only [p]; rw [pow_succ']; ring

private theorem sqrt_pow_eq_rpow_half {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    Real.sqrt (y ^ k) = y ^ ((k : ℝ) / 2) := by
  rw [show (k : ℝ) / 2 = (k : ℝ) * (1 / 2 : ℝ) by ring,
    Real.rpow_mul hy, Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem integrableOn_rpow_half_Icc (k : ℕ) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ ((k : ℝ) / 2)) (Set.Icc 0 x) volume :=
  (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity)).integrableOn_Icc

private theorem setIntegral_rpow_half_le (k n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y in Set.Icc 0 x, y ^ ((k : ℝ) / 2)) ≤ (2 / ((k : ℝ) + 2)) * x ^ ((n : ℝ) / 2) := by
  have hk_gt : (-1 : ℝ) < (k : ℝ) / 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1,
    integral_rpow (Or.inl hk_gt), Real.zero_rpow (by linarith), sub_zero]
  have hdiv : x ^ ((k : ℝ) / 2 + 1) / ((k : ℝ) / 2 + 1) =
      (2 / ((k : ℝ) + 2)) * x ^ (((k + 2 : ℕ) : ℝ) / 2) := by
    rw [show (k : ℝ) / 2 + 1 = ((k + 2 : ℕ) : ℝ) / 2 by push_cast; ring]
    have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    push_cast; field_simp [hden.ne']
  rw [hdiv]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [Real.zero_rpow (by positivity), Real.zero_rpow hn_pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by
      have : (n : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnk; linarith)

private theorem sum_inv_four_Df_add_two_le {D_f : ℝ} (hD : 0 < D_f) {n : ℕ} (hn : 2 ≤ n) :
    2 * D_f * (∑ m ∈ Finset.Icc 2 (n - 1), ((4 * D_f + 2) ^ (m - 1))⁻¹) ≤ 1 / 2 := by
  set q : ℝ := (4 * D_f + 2)⁻¹
  have hq_nn : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hmul_q : (4 * D_f + 2) * q = 1 := mul_inv_cancel₀ (by linarith)
  have hgeom : ∀ d : ℕ, (1 - q) * (∑ k ∈ Finset.range d, q ^ (k + 1)) = q * (1 - q ^ d) := by
    intro d; induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hreidx : (∑ m ∈ Finset.Icc 2 (n - 1), ((4 * D_f + 2) ^ (m - 1))⁻¹) =
      ∑ k ∈ Finset.range (n - 2), q ^ (k + 1) := by
    rw [show Finset.Icc 2 (n - 1) = Finset.Ico 2 n by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show 2 + k - 1 = k + 1 by omega, inv_pow]
  rw [hreidx]
  set S := ∑ k ∈ Finset.range (n - 2), q ^ (k + 1)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_nn _
  have h1 : (4 * D_f + 1) * S = 1 - q ^ (n - 2) := by
    calc
      (4 * D_f + 1) * S = (4 * D_f + 2) * ((1 - q) * S) := by
        rw [show 4 * D_f + 1 = (4 * D_f + 2) - (4 * D_f + 2) * q by rw [hmul_q]; ring]; ring
      _ = 1 - q ^ (n - 2) := by rw [hgeom, ← mul_assoc, hmul_q, one_mul]
  have hqd_nn : 0 ≤ q ^ (n - 2) := pow_nonneg hq_nn _
  have h4S : 4 * D_f * S ≤ (4 * D_f + 1) * S := (le_add_of_nonneg_right hS_nn).trans_eq (by ring)
  linarith

private theorem simplexL2Norm_add_le_local {n : ℕ} {y : ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (h1 : MemLp f₁ 2 (simplexMeasure n y)) (h2 : MemLp f₂ 2 (simplexMeasure n y)) :
    simplexL2Norm n y (f₁ + f₂) ≤ simplexL2Norm n y f₁ + simplexL2Norm n y f₂ := by
  rw [simplexL2Norm_def, simplexL2Norm_def, simplexL2Norm_def,
    ← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩) (eLpNorm_add_le one_le_two)

private theorem simplexL2Norm_sub_le_local {n : ℕ} {y : ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (h1 : MemLp f₁ 2 (simplexMeasure n y)) (h2 : MemLp f₂ 2 (simplexMeasure n y)) :
    simplexL2Norm n y (fun ξ ↦ f₁ ξ - f₂ ξ) ≤ simplexL2Norm n y f₁ + simplexL2Norm n y f₂ := by
  have hneg : simplexL2Norm n y (-f₂) = simplexL2Norm n y f₂ := by
    rw [simplexL2Norm_def, simplexL2Norm_def, eLpNorm_neg]
  rw [show (fun ξ ↦ f₁ ξ - f₂ ξ) = f₁ + (-f₂) from funext fun _ ↦ sub_eq_add_neg _ _, ← hneg]
  exact simplexL2Norm_add_le_local h1 h2.neg

private theorem memLp_and_simplexL2Norm_finset_sum_le {ι : Type*} (s : Finset ι)
    {n : ℕ} {y : ℝ} {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, MemLp (F i) 2 (simplexMeasure n y)) :
    MemLp (fun ξ ↦ ∑ i ∈ s, F i ξ) 2 (simplexMeasure n y) ∧
      simplexL2Norm n y (fun ξ ↦ ∑ i ∈ s, F i ξ) ≤ ∑ i ∈ s, simplexL2Norm n y (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = 0 := rfl
    simp [simplexL2Norm_def, h0, MemLp.zero]
  | insert a s ha ih =>
    have ha_lp := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs_lp, hs_le⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun ξ ↦ ∑ i ∈ insert a s, F i ξ) = F a + fun ξ ↦ ∑ i ∈ s, F i ξ from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_lp.add hs_lp,
      (simplexL2Norm_add_le_local ha_lp hs_lp).trans (add_le_add le_rfl hs_le)⟩

private theorem rawKernelOp_eq_sub_sum (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {n : ℕ}
    (hn : 2 ≤ n) (y : ℝ) :
    rawKernelOp f n y = fun ξ ↦ f n y ξ - ∑ m ∈ Finset.Icc 2 (n - 1),
      couplingOp n m (controllerKernel f (n - m + 1)) (f m) y ξ := by
  by_cases hn3 : 3 ≤ n
  · exact funext (rawKernelOp_succ_eq f hn3 y)
  · rcases n with _ | _ | k
    · omega
    · omega
    · have hk0 : k = 0 := by omega
      subst hk0; ext ξ; simp [rawKernelOp_two_eq]

private theorem controllerKernel_simplexL2Norm_le_sharp
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) :
    ∀ n ≥ 2, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      simplexL2Norm n x (controllerKernel f n x) ≤
        Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
          controllerCK D_f rho_f ^ (n - 1) * x ^ ((n : ℝ) / 2) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x hx
    have hDf := hf.D_f_pos; have hrho := hf.rho_f_pos
    have hDK := controllerDK_pos hDf; have hCK := controllerCK_pos hDf hrho
    let B : ℝ := Real.sqrt (n.factorial : ℝ) * controllerDK D_f * controllerCK D_f rho_f ^ (n - 1)
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hDK.le) (pow_nonneg hCK.le _)
    let C1 : ℝ := Real.sqrt (n.factorial : ℝ) * (D_f / rho_f ^ (n - 1))
    let Cm : ℕ → ℝ := fun m ↦ ((n - m + 1 : ℕ) : ℝ) * Real.sqrt (n.factorial : ℝ) *
      controllerDK D_f * controllerCK D_f rho_f ^ (n - m) * (D_f / rho_f ^ (m - 1))
    let C2 : ℝ := ∑ m ∈ Finset.Icc 2 (n - 1), Cm m
    let φ : ℝ → ℝ := fun y ↦ C1 * y ^ ((n : ℝ) / 2) + C2 * y ^ (((n + 2 : ℕ) : ℝ) / 2)
    have hC1_nn : 0 ≤ C1 :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hDf.le (pow_nonneg hrho.le _))
    have hCm_nn : ∀ m, 0 ≤ Cm m := fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        hDK.le) (pow_nonneg hCK.le _)) (div_nonneg hDf.le (pow_nonneg hrho.le _))
    have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun m _ ↦ hCm_nn m
    have hφ_int : IntegrableOn φ (Set.Icc 0 x) volume :=
      ((integrableOn_rpow_half_Icc n x).const_mul C1).add
        ((integrableOn_rpow_half_Icc (n + 2) x).const_mul C2)
    have hφ_nn : ∀ y ∈ Set.Icc 0 x, 0 ≤ φ y := fun _ hy ↦
      add_nonneg (mul_nonneg hC1_nn (Real.rpow_nonneg hy.1 _))
        (mul_nonneg hC2_nn (Real.rpow_nonneg hy.1 _))
    have hf_slice : ∀ y ∈ Set.Icc (0 : ℝ) x,
        simplexL2Norm n y (f n y) ≤ C1 * y ^ ((n : ℝ) / 2) := fun y hy ↦ by
      have hsqrt := Real.sqrt_le_sqrt (hf.simplexL2Norm_sq_le hn ⟨hy.1, hy.2.trans hx.2⟩)
      rwa [Real.sqrt_sq (simplexL2Norm_nonneg n y _),
        Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
        Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (div_nonneg hDf.le (pow_nonneg hrho.le _)),
        sqrt_pow_eq_rpow_half hy.1 n] at hsqrt
    have hG_le : ∀ y ∈ Set.Icc 0 x, simplexL2Norm n y (rawKernelOp f n y) ≤ φ y := by
      intro y hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      have hcop_lp_all : ∀ m ∈ Finset.Icc 2 (n - 1),
          MemLp (couplingOp n m (controllerKernel f (n - m + 1)) (f m) y)
            2 (simplexMeasure n y) := fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        obtain ⟨Mk, hMk, hkbd⟩ := controllerKernel_bounded hf (n - m + 1)
        exact couplingOp_memLp_two (measurable_controllerKernel hf (n - m + 1))
          (hf.measurable_uncurry m) hMk
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDf.le) (pow_nonneg hrho.le _))
          hkbd (fun s hs ζ hζ ↦ hf.bound hm.1 hs hζ) hy01
      obtain ⟨hsum_lp, hsum_le⟩ :=
        memLp_and_simplexL2Norm_finset_sum_le (Finset.Icc 2 (n - 1)) hcop_lp_all
      rw [rawKernelOp_eq_sub_sum f hn y]
      refine (simplexL2Norm_sub_le_local (hf.memLp_two_slice hn hy01) hsum_lp).trans
        (add_le_add (hf_slice y hy) (hsum_le.trans ?_))
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
      have hih_p := ih (n - m + 1) (by omega) (by omega) y hy01
      have hih_sq : simplexL2Norm (n - m + 1) y (controllerKernel f (n - m + 1) y) ^ 2 ≤
          ((n - m + 1).factorial : ℝ) * controllerDK D_f ^ 2 *
            controllerCK D_f rho_f ^ (2 * (n - m)) * y ^ (n - m + 1) := by
        refine (pow_le_pow_left₀ (simplexL2Norm_nonneg _ y _) hih_p 2).trans_eq ?_
        rw [← sqrt_pow_eq_rpow_half hy.1 (n - m + 1), mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (pow_nonneg hy.1 _),
          ← pow_mul, show (n - m + 1) - 1 = n - m by omega, mul_comm (n - m) 2]
      have hcop_sq := couplingOp_simplexL2Norm_sq_le hm.1 hm.2
        (measurable_controllerKernel hf (n - m + 1)) (hf.measurable_uncurry m)
        (controllerKernel_bounded hf (n - m + 1))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDf.le) (pow_nonneg hrho.le _))
        (fun s hs ζ hζ ↦ hf.bound hm.1 hs hζ) hy01
      have hcomb_fac : (m.factorial : ℝ) ^ 2 * (Nat.choose n m : ℝ) *
          ((n - m + 1 : ℕ) : ℝ) / (m.factorial : ℝ) * ((n - m + 1).factorial : ℝ) =
          ((n - m + 1 : ℕ) : ℝ) ^ 2 * (n.factorial : ℝ) := by
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hcast1 : (Nat.choose n m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
            (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
        have hcast2 : ((n - m + 1).factorial : ℝ) =
            ((n - m + 1 : ℕ) : ℝ) * ((n - m).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (n - m)
        calc
          (m.factorial : ℝ) ^ 2 * (Nat.choose n m : ℝ) * ((n - m + 1 : ℕ) : ℝ) /
              (m.factorial : ℝ) * ((n - m + 1).factorial : ℝ)
            = ((m.factorial : ℝ) / (m.factorial : ℝ)) * ((n - m + 1 : ℕ) : ℝ) ^ 2 *
                ((Nat.choose n m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
              rw [hcast2]; ring
          _ = ((n - m + 1 : ℕ) : ℝ) ^ 2 * (n.factorial : ℝ) := by
              rw [div_self hm_ne, one_mul, hcast1]
      have hcop_sq2 : simplexL2Norm n y
          (couplingOp n m (controllerKernel f (n - m + 1)) (f m) y) ^ 2 ≤
          (Cm m * y ^ (((n + 2 : ℕ) : ℝ) / 2)) ^ 2 := by
        refine (hcop_sq.trans (mul_le_mul_of_nonneg_left hih_sq
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)) (div_nonneg (pow_nonneg hy.1 _) (Nat.cast_nonneg _))))).trans_eq ?_
        have hypow : y ^ (m + 1) * y ^ (n - m + 1) = y ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        have hyrpow : (y ^ (((n + 2 : ℕ) : ℝ) / 2)) ^ 2 = y ^ (n + 2) := by
          rw [← sqrt_pow_eq_rpow_half hy.1 (n + 2), Real.sq_sqrt (pow_nonneg hy.1 _)]
        dsimp only [Cm]
        rw [mul_pow, hyrpow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (n - m) 2]
        have h1 : ((m.factorial : ℝ) * D_f / rho_f ^ (m - 1)) ^ 2 * (Nat.choose n m : ℝ) *
            ((n - m + 1 : ℕ) : ℝ) * (y ^ (m + 1) / (m.factorial : ℝ)) *
            (((n - m + 1).factorial : ℝ) * controllerDK D_f ^ 2 *
              controllerCK D_f rho_f ^ (2 * (n - m)) * y ^ (n - m + 1)) =
            ((m.factorial : ℝ) ^ 2 * (Nat.choose n m : ℝ) * ((n - m + 1 : ℕ) : ℝ) /
              (m.factorial : ℝ) * ((n - m + 1).factorial : ℝ)) *
              (controllerDK D_f ^ 2 * controllerCK D_f rho_f ^ (2 * (n - m)) *
                (D_f / rho_f ^ (m - 1)) ^ 2 * (y ^ (m + 1) * y ^ (n - m + 1))) := by ring
        rw [h1, hcomb_fac, hypow]; ring
      exact (sq_le_sq₀ (simplexL2Norm_nonneg n y _)
        (mul_nonneg (hCm_nn m) (Real.rpow_nonneg hy.1 _))).mp hcop_sq2
    refine (controllerKernel_simplexL2Norm_le_integral_bound hf hn hx hφ_int hφ_nn hG_le).trans ?_
    rw [show (∫ y in Set.Icc 0 x, φ y) = C1 * (∫ y in Set.Icc 0 x, y ^ ((n : ℝ) / 2)) +
        C2 * (∫ y in Set.Icc 0 x, y ^ (((n + 2 : ℕ) : ℝ) / 2)) by
      dsimp only [φ]; rw [integral_add ((integrableOn_rpow_half_Icc n x).const_mul C1)
        ((integrableOn_rpow_half_Icc (n + 2) x).const_mul C2),
        integral_const_mul, integral_const_mul]]
    have hxnn : 0 ≤ x ^ ((n : ℝ) / 2) := Real.rpow_nonneg hx.1 _
    have hterm1 : C1 * (∫ y in Set.Icc 0 x, y ^ ((n : ℝ) / 2)) ≤
        (1 / 2) * (B * x ^ ((n : ℝ) / 2)) := by
      have hint := setIntegral_rpow_half_le n n (by omega) (by omega) hx
      have h2n : 2 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
      have hC1_le : C1 ≤ B := by
        dsimp only [C1, B]; rw [mul_assoc, controllerDK_def, div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hrho.le)
            (by simpa [one_div] using inv_rho_f_le_controllerCK hDf hrho) (n - 1)) hDf.le)
          (Real.sqrt_nonneg _)
      exact (mul_le_mul hC1_le (hint.trans (mul_le_mul_of_nonneg_right h2n hxnn))
        (setIntegral_nonneg measurableSet_Icc fun _ hy ↦ Real.rpow_nonneg hy.1 _)
        hB_nn).trans_eq (by ring)
    have hterm2 : C2 * (∫ y in Set.Icc 0 x, y ^ (((n + 2 : ℕ) : ℝ) / 2)) ≤
        (1 / 2) * (B * x ^ ((n : ℝ) / 2)) := by
      refine (mul_le_mul_of_nonneg_left (setIntegral_rpow_half_le (n + 2) n (by omega) (by omega)
        hx) hC2_nn).trans ?_
      have hCm_le : ∀ m ∈ Finset.Icc 2 (n - 1), Cm m * (2 / (((n + 2 : ℕ) : ℝ) + 2)) ≤
          B * (2 * D_f * ((4 * D_f + 2) ^ (m - 1))⁻¹) := fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        have hp_ratio : ((n - m + 1 : ℕ) : ℝ) * (2 / (((n + 2 : ℕ) : ℝ) + 2)) ≤ 2 := by
          have hle : ((n - m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + 2 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]; push_cast at hle ⊢; linarith
        have hCK_split : controllerCK D_f rho_f ^ (n - m) * (D_f / rho_f ^ (m - 1)) =
            controllerCK D_f rho_f ^ (n - 1) * (D_f * ((4 * D_f + 2) ^ (m - 1))⁻¹) := by
          have hrne : rho_f ^ (m - 1) ≠ 0 := pow_ne_zero _ hrho.ne'
          have hCKne : controllerCK D_f rho_f ^ (m - 1) ≠ 0 := pow_ne_zero _ hCK.ne'
          rw [show n - 1 = (n - m) + (m - 1) by omega, pow_add,
            ← controllerCK_mul_rho_f (D_f := D_f) hrho, mul_pow]; field_simp [hrne, hCKne]
        let R := Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
          (controllerCK D_f rho_f ^ (n - m) * (D_f / rho_f ^ (m - 1)))
        have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hDK.le)
          (mul_nonneg (pow_nonneg hCK.le _) (div_nonneg hDf.le (pow_nonneg hrho.le _)))
        have hEqL : Cm m * (2 / (((n + 2 : ℕ) : ℝ) + 2)) =
            ((n - m + 1 : ℕ) : ℝ) * (2 / (((n + 2 : ℕ) : ℝ) + 2)) * R := by dsimp [Cm, R]; ring
        rw [hEqL]; refine (mul_le_mul_of_nonneg_right hp_ratio hR_nn).trans_eq ?_
        dsimp only [R, B]; rw [hCK_split]; ring
      have hC2_prod : C2 * (2 / (((n + 2 : ℕ) : ℝ) + 2)) ≤ (1 / 2) * B := by
        dsimp only [C2]; rw [Finset.sum_mul]; refine (Finset.sum_le_sum hCm_le).trans ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_inv_four_Df_add_two_le hDf hn) hB_nn).trans_eq
          (by ring)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hC2_prod hxnn).trans_eq (by ring)
    exact (add_le_add hterm1 hterm2).trans_eq (by dsimp [B]; ring)

/-- Unconditional $L^2(T_n(x))$ controller-kernel slice bound. -/
theorem controllerKernel_simplexL2Norm_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL2Norm n x (controllerKernel f n x) ≤
      Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
        controllerCK D_f rho_f ^ (n - 1) * Real.sqrt (x ^ n) *
        Real.exp (controllerUpsilonK * x) := by
  have hsharp := controllerKernel_simplexL2Norm_le_sharp hf n hn x hx
  rw [← sqrt_pow_eq_rpow_half hx.1 n] at hsharp
  have hexp : 1 ≤ Real.exp (controllerUpsilonK * x) :=
    Real.one_le_exp (mul_nonneg controllerUpsilonK_pos.le hx.1)
  exact hsharp.trans (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf.controllerDK_pos.le)
      (pow_nonneg hf.controllerCK_pos.le _)) (Real.sqrt_nonneg _)) hexp)

/-- Unconditional squared $L^2(T_n(x))$ controller-kernel slice bound. -/
theorem controllerKernel_simplexL2Norm_sq_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL2Norm n x (controllerKernel f n x) ^ 2 ≤
      (n.factorial : ℝ) * controllerDK D_f ^ 2 *
        controllerCK D_f rho_f ^ (2 * (n - 1)) * x ^ n *
        Real.exp (2 * controllerUpsilonK * x) := by
  refine (pow_le_pow_left₀ (simplexL2Norm_nonneg n x _)
    (controllerKernel_simplexL2Norm_le hf hn hx) 2).trans_eq ?_
  have hexp : Real.exp (controllerUpsilonK * x) ^ 2 = Real.exp (2 * controllerUpsilonK * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (pow_nonneg hx.1 n), ← pow_mul, mul_comm (n - 1) 2, hexp]

/-- Endpoint squared $L^2(T_n(1))$ trace-kernel bound. -/
theorem controllerKernel_simplexL2Norm_sq_unit_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) :
    simplexL2Norm n 1 (controllerKernel f n 1) ^ 2 ≤
      (n.factorial : ℝ) * controllerDK D_f ^ 2 *
        controllerCK D_f rho_f ^ (2 * (n - 1)) *
        Real.exp (2 * controllerUpsilonK) := by
  simpa using controllerKernel_simplexL2Norm_sq_le hf hn ⟨zero_le_one, le_rfl⟩

/-- Endpoint $L^2(T_n(1))$ trace-kernel norm bound. -/
theorem controllerKernel_simplexL2Norm_unit_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) :
    simplexL2Norm n 1 (controllerKernel f n 1) ≤
      Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
        controllerCK D_f rho_f ^ (n - 1) * Real.exp controllerUpsilonK := by
  simpa using controllerKernel_simplexL2Norm_le hf hn ⟨zero_le_one, le_rfl⟩

/-- Existence of positive constants $(D_K, C_K, \Upsilon_K)$ depending only on $(D_f, \rho_f)$
bounding every controller-kernel slice in $L^2(T_n(x))$. -/
theorem exists_controllerKernel_L2_bound (D_f rho_f : ℝ)
    (hDf : 0 < D_f) (hrho : 0 < rho_f) :
    ∃ D_K > 0, ∃ C_K > 0, ∃ Upsilon_K > 0,
      ∀ f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ, PlantAssump f D_f rho_f →
        ∀ n ≥ 2, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          simplexL2Norm n x (controllerKernel f n x) ^ 2 ≤
            (n.factorial : ℝ) * D_K ^ 2 * C_K ^ (2 * (n - 1)) * x ^ n *
              Real.exp (2 * Upsilon_K * x) :=
  ⟨controllerDK D_f, controllerDK_pos hDf,
    controllerCK D_f rho_f, controllerCK_pos hDf hrho,
    controllerUpsilonK, controllerUpsilonK_pos,
    fun _ hf _ hn _ hx ↦ controllerKernel_simplexL2Norm_sq_le hf hn hx⟩

/-! ## Section 4: $L^1(T_n(x))$ Controller Kernel Slice Bounds -/

/-- Each controller-kernel slice `controllerKernel f n x` is integrable on $T_n(x)$ for
$x \in [0, 1]$. -/
theorem controllerKernel_integrableOn_simplex
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (controllerKernel f n x) (simplex n x) volume := by
  have h1 := (controllerKernel_memLp_two hf n hx).mono_exponent one_le_two
  rw [memLp_one_iff_integrable, simplexMeasure_def] at h1; exact h1

/-- $L^1(T_n(x))$ controller-kernel slice bound obtained by Cauchy--Schwarz cancellation of
$\sqrt{n!}$ against $\mathrm{vol}(T_n(x))^{1/2} = x^{n/2} / \sqrt{n!}$. -/
theorem controllerKernel_simplexL1Norm_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL1Norm n x (controllerKernel f n x) ≤
      controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) * x ^ n *
        Real.exp (controllerUpsilonK * x) := by
  have hint := controllerKernel_integrableOn_simplex hf n hx
  have hlp := controllerKernel_memLp_two hf n hx
  have hnorm_eq : (fun ξ ↦ |controllerKernel f n x ξ|) =
      fun ξ ↦ ‖controllerKernel f n x ξ‖ := funext fun _ ↦ (Real.norm_eq_abs _).symm
  have habs_lp : MemLp (fun ξ ↦ |controllerKernel f n x ξ|) 2 (simplexMeasure n x) :=
    hnorm_eq ▸ hlp.norm
  have h1_lp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (simplexMeasure n x) := memLp_const 1
  have habs_norm : simplexL2Norm n x (fun ξ ↦ |controllerKernel f n x ξ|) =
      simplexL2Norm n x (controllerKernel f n x) := by
    rw [hnorm_eq, simplexL2Norm_def, simplexL2Norm_def, eLpNorm_norm]
    exact hlp.aestronglyMeasurable
  have h1_norm : simplexL2Norm n x (fun _ : Fin n → ℝ ↦ (1 : ℝ)) =
      Real.sqrt (x ^ n) / Real.sqrt (n.factorial : ℝ) := by
    refine (sq_eq_sq₀ (simplexL2Norm_nonneg n x _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [simplexL2Norm_sq_eq_integral h1_lp]
    have hconst : (∫ _ : Fin n → ℝ in simplex n x, |(1 : ℝ)| ^ 2) = x ^ n / (n.factorial : ℝ) := by
      simp only [abs_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        volume_simplex hx.1,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx.1 n) (Nat.cast_nonneg _))]
    rw [hconst, div_pow, Real.sq_sqrt (pow_nonneg hx.1 n), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [simplexL1Norm_eq_integral hint,
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_one _).symm)]
  have hcs := integral_mul_le_simplexL2Norm_mul_simplexL2Norm habs_lp h1_lp
  rw [habs_norm, h1_norm] at hcs
  refine hcs.trans ((mul_le_mul_of_nonneg_right (controllerKernel_simplexL2Norm_le hf hn hx)
    (div_nonneg (Real.sqrt_nonneg (x ^ n)) (Real.sqrt_nonneg (n.factorial : ℝ)))).trans_eq ?_)
  have hfac_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hx_sq : Real.sqrt (x ^ n) * Real.sqrt (x ^ n) = x ^ n :=
    Real.mul_self_sqrt (pow_nonneg hx.1 n)
  calc
    Real.sqrt (n.factorial : ℝ) * controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
        Real.sqrt (x ^ n) * Real.exp (controllerUpsilonK * x) *
        (Real.sqrt (x ^ n) / Real.sqrt (n.factorial : ℝ))
      = (Real.sqrt (n.factorial : ℝ) / Real.sqrt (n.factorial : ℝ)) *
          (controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
            (Real.sqrt (x ^ n) * Real.sqrt (x ^ n)) *
            Real.exp (controllerUpsilonK * x)) := by ring
    _ = controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) * x ^ n *
          Real.exp (controllerUpsilonK * x) := by rw [div_self hfac_ne, one_mul, hx_sq]

/-- Uniform-in-$x$ $L^1(T_n(x))$ controller-kernel slice bound on $[0, 1]$. -/
theorem controllerKernel_simplexL1Norm_le_const
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL1Norm n x (controllerKernel f n x) ≤
      controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
        Real.exp controllerUpsilonK := by
  refine (controllerKernel_simplexL1Norm_le hf hn hx).trans ?_
  have hbase_nn : 0 ≤ controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) :=
    mul_nonneg hf.controllerDK_pos.le (pow_nonneg hf.controllerCK_pos.le _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) hbase_nn)
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right controllerUpsilonK_pos.le hx.2))
    (Real.exp_nonneg _) (mul_nonneg hbase_nn zero_le_one)).trans_eq (by ring)

end Papers.arxiv_2607_04361
