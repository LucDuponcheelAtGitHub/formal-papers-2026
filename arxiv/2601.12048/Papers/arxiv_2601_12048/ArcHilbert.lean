module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.ArcSpace
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement
public import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

import PaperLib.Combinatorics.Enumerative.WeightedPartition
import PaperLib.RingTheory.KrullDimension.Product
import TauCeti.Data.Finsupp.Colex
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Initial-Ideal Conjecture, Bigraded Gröbner Skeleton, and Arc Hilbert–Poincaré Series

Commutative-algebraic formalization for `arXiv:2601.12048` of:
- Weighted monomial orders on countable positive-weight variable sets (`mkWeightedMonomialOrder`,
  `wrevlexOrder`, `leadingTerm_Hbar_self`), the Hilbert–Poincaré series of $\mathcal{S} / J_r$
  (`hilbertSeries_quotient_ideal_J`) and of
  $K[z_1, z_2, \dots] / (I_r, z_{j_1}\cdots z_{j_{\ell+1}})$ (`ideal_G`,
  `monomial_notMem_ideal_G_iff_isG`, `hilbertSeries_G_rl`), and the initial-ideal conjecture
  $\mathrm{in}_{\mathrm{wrevlex}}(\mathfrak{a}) = J_r$ in characteristic `0` for $r \ge 2$
  (`Conj_InitialIdeal`, `conj_implies_AHP_eq_F_r`).
- Single-variable bigraded differential-ideal Gröbner skeleton (`S1Ring`, `s1Deriv`, `I_diff`,
  `s1BiWeight`, `isHomogeneous_I_diff`, `wrevlex1`, `wlex1`, `order1`, `order2`,
  `initialIdeal_order1_eq_wrevlex1`, `initialIdeal_order2_eq_wlex1`, `dim_R'_eq_dim_R`,
  `dim_R''_eq_dim_R`, `dim_R'_eq_dim_R''`).
- Complete proof (under standard Lean axioms) of the repaired arc Hilbert–Poincaré series of
  $A_{r-1}$
  (`ringKrullDim_quotient_ideal_a_trunc_le`, `coeff_AHP_series_eq_twoThreeColorCount`,
  `theorem_RDP`, `conj_implies_F_r_series_eq`) and the discrepancy at $q^1$ of the literal printed
  display formula (`printedRDP_series`, `printed_RDP_counterexample`; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2601_12048

open MvPolynomial
open scoped Finset MonomialOrder PowerSeries

/-! ### 1. Weighted monomial orders on countable positive-weight variable sets -/

private theorem mul_weight_le {σ : Type*} (w : σ → ℕ) (c : σ →₀ ℕ) (x : σ) :
    c x * w x ≤ Finsupp.weight w c := by
  by_cases hne : c x = 0
  · simp [hne]
  · rw [Finsupp.weight_apply, Finsupp.sum, ← smul_eq_mul]
    exact Finset.single_le_sum (f := fun b ↦ c b • w b) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hne)

private theorem finite_setOf_weight_eq {σ : Type*} (w : σ → ℕ) (hw_pos : ∀ x, 0 < w x)
    (hw_fin : ∀ n, {x : σ | w x ≤ n}.Finite) (n : ℕ) :
    {a : σ →₀ ℕ | Finsupp.weight w a = n}.Finite := by
  classical
  let S : Finset σ := (hw_fin n).toFinset
  let B : Finset (S → ℕ) := Fintype.piFinset fun _ : S ↦ Finset.range (n + 1)
  have hzero {c : σ →₀ ℕ} (hc : Finsupp.weight w c = n) {x : σ} (hx : ¬ w x ≤ n) : c x = 0 := by
    by_contra hne
    have hle := mul_weight_le w c x
    have := Nat.mul_le_mul_right (w x) (Nat.pos_of_ne_zero hne); omega
  have hinj : Set.InjOn (fun (a : σ →₀ ℕ) (x : S) ↦ a x.1)
      {a : σ →₀ ℕ | Finsupp.weight w a = n} := fun a ha b hb heq ↦ by
    ext x
    by_cases hx : w x ≤ n
    · exact congrFun heq ⟨x, (hw_fin n).mem_toFinset.mpr hx⟩
    · rw [hzero ha hx, hzero hb hx]
  refine Set.Finite.of_finite_image (B.finite_toSet.subset ?_) hinj
  rintro _ ⟨a, ha, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro x; rw [Finset.mem_range]
  have hle := mul_weight_le w a x.1
  have := Nat.mul_le_mul_left (a x.1) (hw_pos x.1)
  rw [Set.mem_ofPred_eq] at ha; dsimp only; omega

/-- Construct a well-ordered `MonomialOrder σ` from a positive weight `w : σ → ℕ` with finite
sublevel sets `{x | w x ≤ n}` and any additive tie-breaker `g : (σ →₀ ℕ) ≃+ T` into a linearly
ordered cancellative additive monoid `T`. -/
noncomputable def mkWeightedMonomialOrder {σ T : Type*} [AddCommMonoid T] [LinearOrder T]
    [IsOrderedCancelAddMonoid T] (w : σ → ℕ) (hw_pos : ∀ x, 0 < w x)
    (hw_fin : ∀ n, {x : σ | w x ≤ n}.Finite) (g : (σ →₀ ℕ) ≃+ T) : MonomialOrder σ := by
  let f : (σ →₀ ℕ) →+ (ℕ ×ₗ T) :=
    (toLexAddEquiv (ℕ × T)).toAddMonoidHom.comp ((Finsupp.weight w).prod g.toAddMonoidHom)
  let M := AddMonoidHom.mrange f
  have hwf : WellFounded (· < · : M → M → Prop) := by
    let p₁ : M → ℕ := fun y ↦ (ofLex y.1).1
    let p₂ : M → T := fun y ↦ (ofLex y.1).2
    have hfib (n : ℕ) : (p₁ ⁻¹' {n}).WellFoundedOn (Function.onFun (· < ·) p₂) := by
      have : Std.Irrefl (Function.onFun (· < ·) p₂) := ⟨fun x ↦ lt_irrefl (p₂ x)⟩
      refine Set.Finite.wellFoundedOn (((finite_setOf_weight_eq w hw_pos hw_fin n).image
        fun a ↦ (⟨f a, a, rfl⟩ : M)).subset fun y hy ↦ ?_)
      obtain ⟨a, ha⟩ := y.2
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
      exact ⟨a, by simpa [p₁, f, ← ha] using hy, Subtype.ext ha⟩
    exact (WellFounded.prod_lex_of_wellFoundedOn_fiber (wellFounded_lt.onFun (f := p₁))
      hfib).mono fun a b (h : a < b) ↦ Prod.lex_def.2 (Prod.Lex.lt_iff.mp h)
  have : WellFoundedLT M := ⟨hwf.apply⟩
  exact
    { syn := M
      isOrderedAddMonoid_syn :=
        { add_le_add_left := fun a b h c ↦ add_le_add_left (α := ℕ ×ₗ T) h c.1 }
      toSyn := AddEquiv.ofLeftInverse' f (g := fun x ↦ g.symm (ofLex x).2)
        (fun a ↦ g.symm_apply_apply a)
      toSyn_monotone := fun a b hab ↦ by
        let c := b - a
        have hbc : b = a + c := by ext x; exact (Nat.add_sub_of_le (hab x)).symm
        rw [hbc]
        rcases eq_or_ne c 0 with hc0 | hc0
        · simp [hc0]
        · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hc0
          have hpos : 0 < Finsupp.weight w c := lt_of_lt_of_le
            (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) (hw_pos x))
            (mul_weight_le w c x)
          refine Prod.Lex.le_iff.mpr (Or.inl ?_)
          change (ofLex (f a)).1 < (ofLex (f (a + c))).1
          simp [f, hpos] }

private theorem mkWeightedMonomialOrder_lt_iff {σ T : Type*} [AddCommMonoid T] [LinearOrder T]
    [IsOrderedCancelAddMonoid T] {w : σ → ℕ} {hw_pos : ∀ x, 0 < w x}
    {hw_fin : ∀ n, {x : σ | w x ≤ n}.Finite} {g : (σ →₀ ℕ) ≃+ T} {a b : σ →₀ ℕ} :
    a ≺[mkWeightedMonomialOrder w hw_pos hw_fin g] b ↔
      Finsupp.weight w a < Finsupp.weight w b ∨
        Finsupp.weight w a = Finsupp.weight w b ∧ g a < g b := Prod.Lex.lt_iff

private theorem finite_posWeight_le (n : ℕ) : {x : ℕ+ | posWeight x ≤ n}.Finite := by
  refine (((Finset.range n).map ⟨Nat.succPNat, Nat.succPNat_injective⟩).finite_toSet).subset
    fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, posWeight_apply] at hx
  have hpos : 0 < x.1 := x.2
  exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1 - 1, Finset.mem_range.mpr (by omega),
    PNat.eq (by change (x.1 - 1) + 1 = x.1; omega)⟩)

private theorem finite_arcWeight_le (n : ℕ) : {p : ArcColor × ℕ+ | arcWeight p ≤ n}.Finite :=
  ((Set.finite_univ : (Set.univ : Set ArcColor).Finite).prod (finite_posWeight_le n)).subset
    fun ⟨c, i⟩ h ↦ ⟨Set.mem_univ c, by
      rw [Set.mem_ofPred_eq, arcWeight_apply] at h
      rw [Set.mem_ofPred_eq, posWeight_apply]; exact h⟩

/-- Canonical weighted reverse lexicographic monomial order on $\mathcal{S} = K[x_i, y_i, z_i :
i \ge 1]$, comparing `arcWeight` first and breaking ties by reverse colexicographic order on
`ArcColor ×ₗ ℕ+` (`z_1 > z_2 > \dots > y_1 > y_2 > \dots > x_1 > x_2 > \dots`). -/
noncomputable def wrevlexOrder : MonomialOrder (ArcColor × ℕ+) :=
  mkWeightedMonomialOrder arcWeight arcWeight_pos finite_arcWeight_le
    (((Finsupp.domCongr (toLex : ArcColor × ℕ+ ≃ ArcColor ×ₗ ℕ+)).trans
      ({ toEquiv := toColex, map_add' := fun _ _ ↦ rfl } :
        ((ArcColor ×ₗ ℕ+) →₀ ℕ) ≃+ Colex ((ArcColor ×ₗ ℕ+) →₀ ℕ))).trans
      { toEquiv := OrderDual.toDual, map_add' := fun _ _ ↦ rfl })

private theorem coeff_centeredSeries_pow_self (K : Type*) [CommSemiring K] (c : ArcColor) (k : ℕ) :
    (∀ m < k, PowerSeries.coeff m (centeredSeries K c ^ k) = 0) ∧
      PowerSeries.coeff k (centeredSeries K c ^ k) = X (c, 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcoeff0 : PowerSeries.coeff 0 (centeredSeries K c) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hpq
      rcases Nat.eq_zero_or_pos pq.2 with h0 | _
      · rw [h0, hcoeff0, mul_zero]
      · rw [ih.1 pq.1 (by omega), zero_mul]
    · rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
      · have hc1 : PowerSeries.coeff 1 (centeredSeries K c) = X (c, 1) :=
          coeff_centeredSeries_pos K c Nat.one_pos
        rw [ih.2, hc1, ← pow_succ]
      · intro pq hpq hne
        have hsum := Finset.mem_antidiagonal.mp hpq
        rcases Nat.eq_zero_or_pos pq.2 with h0 | _
        · rw [h0, hcoeff0, mul_zero]
        · have : 2 ≤ pq.2 := by by_contra! h1; exact hne (Prod.ext (by omega) (by omega))
          rw [ih.1 pq.1 (by omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hnot

/-- For $r \ge 2$ over any nontrivial commutative ring $K$, the `wrevlexOrder`-leading term of
$\overline{H}_r$ is the pure green generator $z_1^r$. -/
theorem leadingTerm_Hbar_self (K : Type*) [CommRing K] [Nontrivial K] {r : ℕ} (hr : 2 ≤ r) :
    wrevlexOrder.leadingTerm (Hbar K r ⟨r, by omega⟩) = X (.green, 1) ^ r := by
  classical
  let rp : ℕ+ := ⟨r, by omega⟩
  have hg := (coeff_centeredSeries_pow_self K .green r).2
  let S := ((Finset.antidiagonal r).filter fun ab : ℕ × ℕ ↦ 0 < ab.1 ∧ 0 < ab.2).attach
  let q : CenteredRing K := ∑ ab ∈ S,
    X (.black, ⟨ab.1.1, (Finset.mem_filter.mp ab.2).2.1⟩) *
      X (.red, ⟨ab.1.2, (Finset.mem_filter.mp ab.2).2.2⟩)
  have hH : Hbar K r rp = X (.green, 1) ^ r + (-q) := by
    rw [Hbar_eq_green_sub_sum, show rp.1 = r from rfl, hg, sub_eq_add_neg]
  have hdeg_z : wrevlexOrder.degree ((X (.green, 1) : CenteredRing K) ^ r) =
      Finsupp.single (.green, 1) r := by rw [X_pow_eq_monomial, wrevlexOrder.degree_monomial]; simp
  have hlc_z : wrevlexOrder.leadingCoeff ((X (.green, 1) : CenteredRing K) ^ r) = 1 := by
    rw [X_pow_eq_monomial, wrevlexOrder.leadingCoeff_monomial]
  have hlt_q : wrevlexOrder.degree (-q) ≺[wrevlexOrder] Finsupp.single (.green, 1) r := by
    rw [wrevlexOrder.degree_neg]
    have hw_s (c : ArcColor) (m : ℕ+) (k : ℕ) :
        Finsupp.weight arcWeight (Finsupp.single (c, m) k) = k * (m : ℕ) :=
      (Finsupp.sum_single_index (a := (c, m)) (b := k)
        (h := fun i e ↦ e • arcWeight i) (zero_smul ℕ _)).trans
        ((smul_eq_mul k _).trans (congrArg (k * ·) (arcWeight_apply c m)))
    have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
    by_cases hq0 : q = 0
    · rw [hq0, wrevlexOrder.degree_zero, wrevlexOrder, mkWeightedMonomialOrder_lt_iff]
      exact Or.inl (by rw [map_zero, hw_s, h1]; omega)
    · obtain ⟨ab, _, hab_mem⟩ := Finset.mem_biUnion.mp
        (support_sum (wrevlexOrder.degree_mem_support hq0))
      obtain ⟨hanti, ha, hb⟩ := Finset.mem_filter.mp ab.2
      have hsum : ab.1.1 + ab.1.2 = r := Finset.mem_antidiagonal.mp hanti
      let ia : ℕ+ := ⟨ab.1.1, ha⟩
      let ib : ℕ+ := ⟨ab.1.2, hb⟩
      let α : (ArcColor × ℕ+) →₀ ℕ :=
        Finsupp.single (ArcColor.black, ia) 1 + Finsupp.single (ArcColor.red, ib) 1
      have hα : wrevlexOrder.degree q = α := by
        rw [X, X, monomial_mul_monomial, one_mul, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_monomial] at hab_mem
        split_ifs at hab_mem with heq
        · exact heq.symm
        · exact absurd rfl hab_mem
      rw [hα, wrevlexOrder, mkWeightedMonomialOrder_lt_iff]
      refine Or.inr ⟨?_, ?_⟩
      · have hia : (ia : ℕ) = ab.1.1 := rfl
        have hib : (ib : ℕ) = ab.1.2 := rfl
        rw [map_add, hw_s, hw_s, hw_s, hia, hib, h1]; omega
      · change toColex (Finsupp.domCongr toLex (Finsupp.single (ArcColor.green, (1 : ℕ+)) r)) <
          toColex (Finsupp.domCongr toLex α)
        refine Finsupp.Colex.lt_iff.mpr ⟨toLex (ArcColor.black, ia), fun j hj ↦ ?_, ?_⟩
        · rcases j with ⟨col, m⟩
          rcases Prod.Lex.lt_iff.mp hj with hcol | ⟨rfl, hm⟩
          · exact absurd hcol (not_lt_of_ge (arcColor_le_black col))
          · have hne2 : ((ArcColor.black, ia) : ArcColor × ℕ+) ≠ (ArcColor.black, m) :=
              fun h ↦ hm.ne (Prod.mk.inj h).2
            have hne3 : ((ArcColor.red, ib) : ArcColor × ℕ+) ≠ (ArcColor.black, m) :=
              fun h ↦ nomatch h
            change (Finsupp.domCongr toLex (Finsupp.single (ArcColor.green, (1 : ℕ+)) r))
                (toLex (ArcColor.black, m)) =
              (Finsupp.domCongr toLex α) (toLex (ArcColor.black, m))
            simp [α, Finsupp.domCongr_apply, Finsupp.single_eq_of_ne hne2.symm,
              Finsupp.single_eq_of_ne hne3.symm]
        · change (Finsupp.domCongr toLex (Finsupp.single (ArcColor.green, (1 : ℕ+)) r))
              (toLex (ArcColor.black, ia)) <
            (Finsupp.domCongr toLex α) (toLex (ArcColor.black, ia))
          have hne_rb : ((ArcColor.red, ib) : ArcColor × ℕ+) ≠ (ArcColor.black, ia) :=
            fun h ↦ nomatch h
          simp [α, Finsupp.domCongr_apply, Finsupp.single_eq_of_ne hne_rb.symm]
  change wrevlexOrder.leadingTerm (Hbar K r rp) = _
  rw [hH]
  have hlt_q' : wrevlexOrder.degree (-q) ≺[wrevlexOrder]
      wrevlexOrder.degree ((X (.green, 1) : CenteredRing K) ^ r) := hdeg_z.symm ▸ hlt_q
  have hdeg_add : wrevlexOrder.degree ((X (.green, 1) : CenteredRing K) ^ r + -q) =
      wrevlexOrder.degree ((X (.green, 1) : CenteredRing K) ^ r) :=
    wrevlexOrder.degree_add_of_lt hlt_q'
  have hcoeff_add (d) (f g : CenteredRing K) : (f + g).coeff d = f.coeff d + g.coeff d := by
    simp [← lcoeff_apply]
  have hlc_add : wrevlexOrder.leadingCoeff ((X (.green, 1) : CenteredRing K) ^ r + -q) = 1 := by
    rw [MonomialOrder.leadingCoeff, hdeg_add, hcoeff_add, ← MonomialOrder.leadingCoeff, hlc_z,
      wrevlexOrder.coeff_eq_zero_of_lt hlt_q', add_zero]
  rw [MonomialOrder.leadingTerm, hdeg_add, hlc_add, hdeg_z, X_pow_eq_monomial]

/-! ### 2. Hilbert series of $\mathcal{S} / J_r$, Remark on $\mathcal{G}_{r,\ell}$, and
initial-ideal conjecture -/

private theorem initialIdeal_span_monomial_eq_self {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (S : Set (σ →₀ ℕ)) :
    m.initialIdeal (Ideal.span ((fun α ↦ monomial α (1 : K)) '' S)) =
      Ideal.span ((fun α ↦ monomial α (1 : K)) '' S) := by
  classical
  let I := Ideal.span ((fun α ↦ monomial α (1 : K)) '' S)
  refine le_antisymm (m.initialIdeal_le_iff.mpr fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · by_cases hf0 : f = 0
    · simp [hf0]
    · obtain ⟨α, hαS, hαf⟩ :=
        (mem_ideal_span_monomial_image.mp hf) (m.degree f) (m.degree_mem_support hf0)
      have hmul : m.leadingTerm f =
          (C (m.leadingCoeff f) * monomial (m.degree f - α) 1) * monomial α 1 := by
        rw [MonomialOrder.leadingTerm, mul_assoc, monomial_mul_monomial, one_mul,
          tsub_add_cancel_of_le hαf, C_mul_monomial, mul_one]
      exact hmul ▸ Ideal.mul_mem_left I _ (Ideal.subset_span ⟨α, hαS, rfl⟩)
  · rintro _ ⟨α, hα, rfl⟩
    simpa [MonomialOrder.leadingTerm, m.degree_monomial, one_ne_zero] using
      m.leadingTerm_mem_initialIdeal (Ideal.subset_span ⟨α, hα, rfl⟩ : monomial α (1 : K) ∈ I)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- **Hilbert–Poincaré series of $\mathcal{S} / J_r$**: for $r \ge 2$ over any field $K$, the
weighted Hilbert–Poincaré series of $\mathcal{S} / J_r$ equals $\sum_{n \ge 0} F_r(n) X^n$. -/
theorem hilbertSeries_quotient_ideal_J (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    (PowerSeries.mk fun n ↦ (Module.finrank K
        ((weightedHomogeneousSubmodule K arcWeight n).map
          (Ideal.Quotient.mkₐ K (ideal_J K r)).toLinearMap) : ℤ)) = F_r_series ℤ r := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_F_r_series]
  have hhom : (ideal_J K r).IsHomogeneous (weightedHomogeneousSubmodule K arcWeight) := by
    rw [ideal_J_eq_span_monomial]
    exact Ideal.homogeneous_span _ _ fun _ ⟨α, _, h⟩ ↦
      h ▸ ⟨_, isWeightedHomogeneous_monomial arcWeight α 1 rfl⟩
  rw [wrevlexOrder.finrank_map_weightedHomogeneousSubmodule hhom n, F_card_def]
  have hinit : wrevlexOrder.initialIdeal (ideal_J K r) = ideal_J K r := by
    rw [ideal_J_eq_span_monomial]
    exact initialIdeal_span_monomial_eq_self wrevlexOrder (exponents_J r)
  let e : ↥(wrevlexOrder.standardMonomials (ideal_J K r) ∩
      {c | Finsupp.weight arcWeight c = n}) ≃ {p : ThreeColoredPartition n // inF r p} :=
    { toFun := fun c ↦ ⟨monomialEquivThreeColoredPartition n ⟨c.1, c.2.2⟩, by
        have hstd := c.2.1
        rwa [wrevlexOrder.mem_standardMonomials_iff_monomial_notMem_initialIdeal (K := K),
          hinit, monomial_notMem_ideal_J_iff_inF hr c.1 c.2.2] at hstd⟩
      invFun := fun p ↦ ⟨((monomialEquivThreeColoredPartition n).symm p.1).1, ⟨by
        rw [wrevlexOrder.mem_standardMonomials_iff_monomial_notMem_initialIdeal (K := K), hinit,
          monomial_notMem_ideal_J_iff_inF hr _ ((monomialEquivThreeColoredPartition n).symm p.1).2]
        simpa using p.2, ((monomialEquivThreeColoredPartition n).symm p.1).2⟩⟩
      left_inv := fun c ↦ by
        ext1; dsimp only
        exact congrArg Subtype.val
          ((monomialEquivThreeColoredPartition n).symm_apply_apply ⟨c.1, c.2.2⟩)
      right_inv := fun p ↦ Subtype.ext
        ((monomialEquivThreeColoredPartition n).apply_symm_apply p.1) }
  exact congrArg Nat.cast
    ((Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)))

/-- Exponent set of the green monomial ideal $(I_r, z_{j_1}\cdots z_{j_{\ell+1}} \mid 2 \le j_1 \le
\dots \le j_{\ell+1})$ in $K[z_1, z_2, \dots]$. -/
def exponents_G (r l : ℕ) : Set (ℕ+ →₀ ℕ) :=
  {α | ∃ (i : ℕ+) (a : ℕ), a < r ∧ α = Finsupp.single i (r - a) + Finsupp.single (i + 1) a} ∪
  {α | ∃ zs : List ℕ+, zs.length = l + 1 ∧ zs.Pairwise (· ≤ ·) ∧ (∀ j ∈ zs, 2 ≤ j.1) ∧
    α = (zs.map fun j ↦ Finsupp.single j 1).sum}

/-- Monomial ideal $(I_r, z_{j_1}\cdots z_{j_{\ell+1}} \mid 2 \le j_1 \le \dots \le j_{\ell+1})$ in
$K[z_i : i \ge 1]$ whose quotient has Hilbert–Poincaré series $G_{r,\ell}(q)$. -/
noncomputable def ideal_G (K : Type*) [CommSemiring K] (r l : ℕ) : Ideal (MvPolynomial ℕ+ K) :=
  Ideal.span
    ({f | ∃ (i : ℕ+) (a : ℕ), a < r ∧ f = X i ^ (r - a) * X (i + 1) ^ a} ∪
     {f | ∃ zs : List ℕ+, zs.length = l + 1 ∧ zs.Pairwise (· ≤ ·) ∧ (∀ j ∈ zs, 2 ≤ j.1) ∧
        f = (zs.map fun j ↦ X j).prod})

theorem ideal_G_eq_span_monomial (K : Type*) [CommSemiring K] (r l : ℕ) :
    ideal_G K r l = Ideal.span ((fun α ↦ monomial α (1 : K)) '' exponents_G r l) := by
  rw [ideal_G]
  refine congrArg Ideal.span (Set.ext fun f ↦ ?_)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, exponents_G]
  constructor
  · rintro (⟨i, a, ha, rfl⟩ | ⟨zs, hlen, hp, hj2, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, a, ha, rfl⟩, by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]⟩
    · exact ⟨_, Or.inr ⟨zs, hlen, hp, hj2, rfl⟩, (prod_map_X_eq_monomial_sum K (fun j ↦ j) zs).symm⟩
  · rintro ⟨_, ⟨i, a, ha, rfl⟩ | ⟨zs, hlen, hp, hj2, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, a, ha, by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]⟩
    · exact Or.inr ⟨zs, hlen, hp, hj2, (prod_map_X_eq_monomial_sum K (fun j ↦ j) zs).symm⟩

/-- A monomial in $K[z_1, z_2, \dots]$ of weight $n$ lies outside `ideal_G K r l` ($r \ge 1$) if
and only if its associated partition belongs to $\mathcal{G}_{r,\ell}(n)$. -/
theorem monomial_notMem_ideal_G_iff_isG {K : Type*} [CommSemiring K] [Nontrivial K] {r l n : ℕ}
    (hr : 1 ≤ r) (f : ℕ+ →₀ ℕ) (hf : Finsupp.weight posWeight f = n) :
    monomial f (1 : K) ∉ ideal_G K r l ↔ isG r l (monomialEquivPartition n ⟨f, hf⟩) := by
  set p := monomialEquivPartition n ⟨f, hf⟩
  rw [ideal_G_eq_span_monomial, monomial_one_mem_span_monomial_iff, isG_iff,
    isGordonB_self_iff_forall_count_add_lt hr p]
  have h1 : (∃ α, (∃ (i : ℕ+) (a : ℕ), a < r ∧
      α = Finsupp.single i (r - a) + Finsupp.single (i + 1) a) ∧ α ≤ f) ↔
      ¬ ∀ v : ℕ, 1 ≤ v → p.parts.count v + p.parts.count (v + 1) < r := by
    rw [green_divisible_I_iff hr f]
    push Not
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨v, hv, hi⟩ ↦ ?_⟩
    · let i1 : ℕ+ := ⟨i.1 + 1, by omega⟩
      rw [show i + 1 = i1 from Subtype.ext rfl] at hi
      have c1 : p.parts.count i.1 = f i := count_monomialEquivPartition_parts ⟨f, hf⟩ i
      have c2 : p.parts.count (i.1 + 1) = f i1 := count_monomialEquivPartition_parts ⟨f, hf⟩ i1
      omega
    · let iv : ℕ+ := ⟨v, hv⟩; let iv1 : ℕ+ := ⟨v + 1, by omega⟩
      refine ⟨iv, ?_⟩
      rw [show iv + 1 = iv1 from Subtype.ext rfl]
      have c1 : p.parts.count v = f iv := count_monomialEquivPartition_parts ⟨f, hf⟩ iv
      have c2 : p.parts.count (v + 1) = f iv1 := count_monomialEquivPartition_parts ⟨f, hf⟩ iv1
      omega
  have h2 : (∃ α, (∃ zs : List ℕ+, zs.length = l + 1 ∧ zs.Pairwise (· ≤ ·) ∧
      (∀ j ∈ zs, 2 ≤ j.1) ∧ α = (zs.map fun j ↦ Finsupp.single j 1).sum) ∧ α ≤ f) ↔
      l + 1 ≤ p.parts.card - p.parts.count 1 := by
    rw [← exists_sorted_list_ge_two_iff p (l + 1)]
    refine ⟨fun ⟨_, ⟨zs, hlen, hp, hj2, rfl⟩, hle⟩ ↦ ⟨zs, hlen, hp, hj2, fun j ↦ ?_⟩,
      fun ⟨zs, hlen, hp, hj2, hcnt⟩ ↦ ⟨_, ⟨zs, hlen, hp, hj2, rfl⟩, fun j ↦ ?_⟩⟩
    · have := hle j
      rwa [sum_map_single_pos_apply, ← count_monomialEquivPartition_parts ⟨f, hf⟩ j] at this
    · rw [sum_map_single_pos_apply, ← count_monomialEquivPartition_parts ⟨f, hf⟩ j]
      exact hcnt j
  simp only [exponents_G, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]
  rw [h1, h2, not_or, Classical.not_not]
  exact and_congr_right fun _ ↦ by omega

/-- Weighted reverse lexicographic monomial order on $K[x_i : i \ge 1]$. -/
noncomputable def wrevlex1 : MonomialOrder ℕ+ :=
  mkWeightedMonomialOrder posWeight (fun i ↦ by rw [posWeight_apply]; exact i.2) finite_posWeight_le
    (({ toEquiv := toColex, map_add' := fun _ _ ↦ rfl } : (ℕ+ →₀ ℕ) ≃+ Colex (ℕ+ →₀ ℕ)).trans
      { toEquiv := OrderDual.toDual, map_add' := fun _ _ ↦ rfl })

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- **Hilbert–Poincaré series of $K[z_1, z_2, \dots] / (I_r, z_{j_1}\cdots z_{j_{\ell+1}})$**:
for $r \ge 1$ over any field $K$, the weighted Hilbert–Poincaré series of the quotient by
`ideal_G K r l` equals $G_{r,\ell}(q)$. -/
theorem hilbertSeries_G_rl (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r) (l : ℕ) :
    (PowerSeries.mk fun n ↦ (Module.finrank K
        ((weightedHomogeneousSubmodule K posWeight n).map
          (Ideal.Quotient.mkₐ K (ideal_G K r l)).toLinearMap) : ℤ)) = G_rl_series ℤ r l := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_G_rl_series, G_card_def]
  have hhom : (ideal_G K r l).IsHomogeneous (weightedHomogeneousSubmodule K posWeight) := by
    rw [ideal_G_eq_span_monomial]
    exact Ideal.homogeneous_span _ _ fun _ ⟨α, _, h⟩ ↦
      h ▸ ⟨_, isWeightedHomogeneous_monomial posWeight α 1 rfl⟩
  rw [wrevlex1.finrank_map_weightedHomogeneousSubmodule hhom n]
  have hinit : wrevlex1.initialIdeal (ideal_G K r l) = ideal_G K r l := by
    rw [ideal_G_eq_span_monomial]
    exact initialIdeal_span_monomial_eq_self wrevlex1 (exponents_G r l)
  let e : ↥(wrevlex1.standardMonomials (ideal_G K r l) ∩ {f | Finsupp.weight posWeight f = n}) ≃
      {p : n.Partition // isG r l p} :=
    { toFun := fun f ↦ ⟨monomialEquivPartition n ⟨f.1, f.2.2⟩, by
        have hstd := f.2.1
        rwa [wrevlex1.mem_standardMonomials_iff_monomial_notMem_initialIdeal (K := K),
          hinit, monomial_notMem_ideal_G_iff_isG hr f.1 f.2.2] at hstd⟩
      invFun := fun p ↦ ⟨((monomialEquivPartition n).symm p.1).1, ⟨by
        rw [wrevlex1.mem_standardMonomials_iff_monomial_notMem_initialIdeal (K := K),
          hinit, monomial_notMem_ideal_G_iff_isG hr _ ((monomialEquivPartition n).symm p.1).2]
        simpa using p.2, ((monomialEquivPartition n).symm p.1).2⟩⟩
      left_inv := fun f ↦ by
        ext1; dsimp only
        exact congrArg Subtype.val ((monomialEquivPartition n).symm_apply_apply ⟨f.1, f.2.2⟩)
      right_inv := fun p ↦ Subtype.ext ((monomialEquivPartition n).apply_symm_apply p.1) }
  exact congrArg Nat.cast
    ((Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)))

/-- **Initial-ideal conjecture for $A_{r-1}$ arcs**: for a characteristic-zero field `K` and
$r \ge 2$, the initial ideal of $\mathfrak{a} \subset \mathcal{S}$ under `wrevlexOrder` is $J_r$. -/
def Conj_InitialIdeal (K : Type*) [Field K] (r : ℕ) : Prop :=
  CharZero K ∧ 2 ≤ r ∧ wrevlexOrder.initialIdeal (ideal_a K r) = ideal_J K r

theorem Conj_InitialIdeal_iff (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    Conj_InitialIdeal K r ↔ 2 ≤ r ∧ wrevlexOrder.initialIdeal (ideal_a K r) = ideal_J K r :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Assuming `Conj_InitialIdeal K r` (char `0`, $r \ge 2$), the arc Hilbert–Poincaré series
$\mathrm{AHP}_{X_{r-1}}(q)$ coincides with the generating series $\sum_{n \ge 0} F_r(n) q^n$. -/
theorem conj_implies_AHP_eq_F_r (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r)
    (hconj : Conj_InitialIdeal K r) :
    AHP_series K r = F_r_series ℤ r := by
  rw [Conj_InitialIdeal_iff] at hconj
  rw [← hilbertSeries_quotient_ideal_J K hr]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_AHP_series, PowerSeries.coeff_mk, ← hconj.2, MonomialOrder.initialIdeal_def]
  exact (wrevlexOrder.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm
    (isHomogeneous_ideal_a K r) n).symm ▸ rfl

/-! ### 3. Single-variable bigraded differential-ideal Gröbner skeleton -/

/-- Single-color polynomial ring $\mathcal{S}_1 = K[x_i : i \ge 1]$. -/
abbrev S1Ring (K : Type*) [CommSemiring K] : Type _ := MvPolynomial ℕ+ K

/-- Jet derivation $D(x_i) = x_{i+1}$ on $\mathcal{S}_1$. -/
noncomputable def s1Deriv (K : Type*) [CommSemiring K] : Derivation K (S1Ring K) (S1Ring K) :=
  mkDerivation K fun i : ℕ+ ↦ (X (i + 1) : S1Ring K)

@[simp]
theorem s1Deriv_X (K : Type*) [CommSemiring K] (i : ℕ+) : s1Deriv K (X i) = X (i + 1) := by
  simp [s1Deriv]

/-- Differential ideal $\mathcal{I} = [x_1^r] \subset \mathcal{S}_1$ generated by $x_1^r$ and its
iterated $D$-derivatives $D^j(x_1^r)$. -/
noncomputable def I_diff (K : Type*) [CommRing K] (r : ℕ) : Ideal (S1Ring K) :=
  Ideal.differentialSpan (s1Deriv K) {X 1 ^ r}

/-- Bigrading weight $w_{\mathrm{bi}}(x_i) = (i, 1) \in \mathbb{N} \times \mathbb{N}$ recording
both the jet weight $i$ and the usual total degree $1$. -/
def s1BiWeight (i : ℕ+) : ℕ × ℕ := (i.1, 1)

@[simp]
theorem s1BiWeight_apply (i : ℕ+) : s1BiWeight i = (i.1, 1) := by rw [s1BiWeight]

private theorem isWeightedHomogeneous_s1Deriv {K : Type*} [CommSemiring K] :
    ∀ {f : S1Ring K} {wd : ℕ × ℕ}, IsWeightedHomogeneous s1BiWeight f wd →
      IsWeightedHomogeneous s1BiWeight (s1Deriv K f) (wd + (1, 0)) := by
  have hmon1 : ∀ c : ℕ+ →₀ ℕ, IsWeightedHomogeneous s1BiWeight (s1Deriv K (monomial c 1))
      (Finsupp.weight s1BiWeight c + (1, 0)) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
      change IsWeightedHomogeneous s1BiWeight (s1Deriv K 1) _
      rw [Derivation.map_one_eq_zero]; exact isWeightedHomogeneous_zero K s1BiWeight _
    | single i m =>
      induction m with
      | zero =>
        simp only [Finsupp.single_zero]
        change IsWeightedHomogeneous s1BiWeight (s1Deriv K 1) _
        rw [Derivation.map_one_eq_zero]; exact isWeightedHomogeneous_zero K s1BiWeight _
      | succ m ihm =>
        rw [show monomial (Finsupp.single i (m + 1)) (1 : K) =
              monomial (Finsupp.single i m) 1 * X i by
            rw [X, monomial_mul_monomial, one_mul, Finsupp.single_add],
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, s1Deriv_X]
        have hXi : IsWeightedHomogeneous s1BiWeight (X i : S1Ring K)
            (Finsupp.weight s1BiWeight (Finsupp.single i 1)) := by
          have hw1 : Finsupp.weight s1BiWeight (Finsupp.single i 1) = s1BiWeight i := by
            simp [Finsupp.weight_apply]
          exact hw1 ▸ isWeightedHomogeneous_X K s1BiWeight i
        have hXi1 : IsWeightedHomogeneous s1BiWeight (X (i + 1) : S1Ring K)
            (Finsupp.weight s1BiWeight (Finsupp.single i 1) + (1, 0)) := by
          have heq : s1BiWeight (i + 1) =
              Finsupp.weight s1BiWeight (Finsupp.single i 1) + (1, 0) :=
            Prod.ext (by simp [Finsupp.weight_apply, s1BiWeight_apply]; rfl)
              (by simp [Finsupp.weight_apply, s1BiWeight_apply])
          exact heq ▸ isWeightedHomogeneous_X K s1BiWeight (i + 1)
        have h1 := (isWeightedHomogeneous_monomial s1BiWeight (Finsupp.single i m)
          (1 : K) rfl).mul hXi1
        have h2 := hXi.mul ihm
        have heq1 : Finsupp.weight s1BiWeight (Finsupp.single i m) +
            (Finsupp.weight s1BiWeight (Finsupp.single i 1) + (1, 0)) =
            Finsupp.weight s1BiWeight (Finsupp.single i (m + 1)) + (1, 0) := by
          rw [Finsupp.single_add i m 1, map_add, add_assoc]
        have heq2 : Finsupp.weight s1BiWeight (Finsupp.single i 1) +
            (Finsupp.weight s1BiWeight (Finsupp.single i m) + (1, 0)) =
            Finsupp.weight s1BiWeight (Finsupp.single i (m + 1)) + (1, 0) := by
          rw [Finsupp.single_add i m 1, map_add, ← add_assoc,
            add_comm (Finsupp.weight s1BiWeight (Finsupp.single i 1))]
        exact (heq1 ▸ h1).add (heq2 ▸ h2)
    | add c₁ c₂ ih₁ ih₂ =>
      rw [show monomial (c₁ + c₂) (1 : K) = monomial c₁ 1 * monomial c₂ 1 by
          rw [monomial_mul_monomial, one_mul],
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 := (isWeightedHomogeneous_monomial s1BiWeight c₁ (1 : K) rfl).mul ih₂
      have h2 := (isWeightedHomogeneous_monomial s1BiWeight c₂ (1 : K) rfl).mul ih₁
      have heq1 : Finsupp.weight s1BiWeight c₁ + (Finsupp.weight s1BiWeight c₂ + (1, 0)) =
          Finsupp.weight s1BiWeight (c₁ + c₂) + (1, 0) := by rw [map_add, add_assoc]
      have heq2 : Finsupp.weight s1BiWeight c₂ + (Finsupp.weight s1BiWeight c₁ + (1, 0)) =
          Finsupp.weight s1BiWeight (c₁ + c₂) + (1, 0) := by
        rw [← add_assoc, add_comm (Finsupp.weight s1BiWeight c₂), ← map_add]
      exact (heq1 ▸ h1).add (heq2 ▸ h2)
  intro f wd hf; classical
  rw [f.as_sum, map_sum]; refine IsWeightedHomogeneous.sum _ _ _ fun c hc ↦ ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp hc),
    show monomial c (f.coeff c) = f.coeff c • monomial c 1 by
      rw [smul_monomial, smul_eq_mul, mul_one],
    (s1Deriv K).map_smul]
  exact Submodule.smul_mem (weightedHomogeneousSubmodule K s1BiWeight _) _ (hmon1 c)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The differential ideal $\mathcal{I} = [x_1^r]$ is bi-homogeneous for `(weight, degree)`. -/
theorem isHomogeneous_I_diff (K : Type*) [CommRing K] (r : ℕ) :
    (I_diff K r).IsHomogeneous (weightedHomogeneousSubmodule K s1BiWeight) := by
  rw [I_diff, Ideal.differentialSpan_def]; apply Ideal.homogeneous_span; rintro _ ⟨j, _, rfl, rfl⟩
  refine ⟨(r + j, r), ?_⟩
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    have hX1 : IsWeightedHomogeneous s1BiWeight (X 1 : S1Ring K) (1, 1) :=
      isWeightedHomogeneous_X K s1BiWeight 1
    simpa [nsmul_eq_mul] using hX1.pow r
  | succ j ih =>
    have hpair : (r + (j + 1), r) = (r + j, r) + (1, 0) := Prod.ext (by dsimp; omega) (by dsimp)
    rw [Function.iterate_succ_apply', hpair]
    exact isWeightedHomogeneous_s1Deriv ih

/-- Weighted lexicographic monomial order on $\mathcal{S}_1 = K[x_i : i \ge 1]$. -/
noncomputable def wlex1 : MonomialOrder ℕ+ :=
  mkWeightedMonomialOrder posWeight (fun i ↦ by rw [posWeight_apply]; exact i.2) finite_posWeight_le
    { toEquiv := toLex, map_add' := fun _ _ ↦ rfl }

/-- Degree-refined weighted reverse lexicographic monomial order $<_1$ on $\mathcal{S}_1$. -/
noncomputable def order1 : MonomialOrder ℕ+ := wrevlex1.weightRefinement (fun _ ↦ 1)

/-- Degree-refined weighted lexicographic monomial order $<_2$ on $\mathcal{S}_1$. -/
noncomputable def order2 : MonomialOrder ℕ+ := wlex1.weightRefinement (fun _ ↦ 1)

private theorem weight_const_one_eq_snd_s1BiWeight (c : ℕ+ →₀ ℕ) :
    Finsupp.weight (fun _ : ℕ+ ↦ 1) c = (Finsupp.weight s1BiWeight c).2 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | single i m => simp [Finsupp.weight_apply, s1BiWeight_apply]
  | add a b iha ihb => simp [map_add, iha, ihb]

private theorem leadingTerm_weightRefinement_const_one_of_biHomogeneous {K : Type*} [CommSemiring K]
    (m : MonomialOrder ℕ+) {g : S1Ring K} {wd : ℕ × ℕ}
    (hg : IsWeightedHomogeneous s1BiWeight g wd) :
    (m.weightRefinement (fun _ ↦ 1)).leadingTerm g = m.leadingTerm g := by
  classical
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hdeg_mem : m.degree g ∈ g.support := m.degree_mem_support hg0
    have hdeg'_mem : (m.weightRefinement (fun _ ↦ 1)).degree g ∈ g.support :=
      (m.weightRefinement (fun _ ↦ 1)).degree_mem_support hg0
    have hw_eq : Finsupp.weight (fun _ : ℕ+ ↦ 1) ((m.weightRefinement (fun _ ↦ 1)).degree g) =
        Finsupp.weight (fun _ : ℕ+ ↦ 1) (m.degree g) := by
      rw [weight_const_one_eq_snd_s1BiWeight, weight_const_one_eq_snd_s1BiWeight,
        hg (MvPolynomial.mem_support_iff.mp hdeg'_mem),
        hg (MvPolynomial.mem_support_iff.mp hdeg_mem)]
    have hdeg_eq : (m.weightRefinement (fun _ ↦ 1)).degree g = m.degree g :=
      m.toSyn.injective (le_antisymm (m.le_degree hdeg'_mem)
        ((m.weightRefinement_le_iff_of_weight_eq (fun _ ↦ 1) hw_eq.symm).mp
          ((m.weightRefinement (fun _ ↦ 1)).le_degree hdeg_mem)))
    simp only [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, hdeg_eq]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private theorem initialIdeal_weightRefinement_const_one_eq {K : Type*} [CommRing K]
    (m : MonomialOrder ℕ+) {I : Ideal (S1Ring K)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule K s1BiWeight)) :
    (m.weightRefinement (fun _ ↦ 1)).initialIdeal I = m.initialIdeal I := by
  let m' := m.weightRefinement (fun _ ↦ 1)
  refine le_antisymm (m'.initialIdeal_le_iff.mpr fun f hf ↦ ?_)
    (m.initialIdeal_le_iff.mpr fun f hf ↦ ?_)
  · have hgI := weightedHomogeneousComponent_mem_of_mem K s1BiWeight hI hf
      (Finsupp.weight s1BiWeight (m'.degree f))
    rw [← m'.leadingTerm_weightedHomogeneousComponent_weight_degree s1BiWeight f,
      leadingTerm_weightRefinement_const_one_of_biHomogeneous m
        (weightedHomogeneousComponent_isWeightedHomogeneous _ f)]
    exact m.leadingTerm_mem_initialIdeal hgI
  · have hgI := weightedHomogeneousComponent_mem_of_mem K s1BiWeight hI hf
      (Finsupp.weight s1BiWeight (m.degree f))
    rw [← m.leadingTerm_weightedHomogeneousComponent_weight_degree s1BiWeight f,
      ← leadingTerm_weightRefinement_const_one_of_biHomogeneous m
        (weightedHomogeneousComponent_isWeightedHomogeneous _ f)]
    exact m'.leadingTerm_mem_initialIdeal hgI

/-- Initial ideal $\mathcal{I}' = \mathrm{in}_{\mathrm{wrevlex}}(\mathcal{I})$ of $[x_1^r]$. -/
noncomputable def I_diff_prime (K : Type*) [CommRing K] (r : ℕ) : Ideal (S1Ring K) :=
  wrevlex1.initialIdeal (I_diff K r)

/-- Initial ideal $\mathcal{I}'' = \mathrm{in}_{\mathrm{wlex}}(\mathcal{I})$ of $[x_1^r]$. -/
noncomputable def I_diff_dprime (K : Type*) [CommRing K] (r : ℕ) : Ideal (S1Ring K) :=
  wlex1.initialIdeal (I_diff K r)

/-- Refining `wrevlex1` by total degree preserves the initial ideal of $\mathcal{I} = [x_1^r]$. -/
theorem initialIdeal_order1_eq_wrevlex1 (K : Type*) [CommRing K] (r : ℕ) :
    order1.initialIdeal (I_diff K r) = I_diff_prime K r :=
  initialIdeal_weightRefinement_const_one_eq wrevlex1 (isHomogeneous_I_diff K r)

/-- Refining `wlex1` by total degree preserves the initial ideal of $\mathcal{I} = [x_1^r]$. -/
theorem initialIdeal_order2_eq_wlex1 (K : Type*) [CommRing K] (r : ℕ) :
    order2.initialIdeal (I_diff K r) = I_diff_dprime K r :=
  initialIdeal_weightRefinement_const_one_eq wlex1 (isHomogeneous_I_diff K r)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Bi-graded $K$-dimension equality $\dim_K \mathcal{R}'_{n,m} = \dim_K \mathcal{R}_{n,m}$. -/
theorem dim_R'_eq_dim_R (K : Type*) [Field K] (r : ℕ) (nm : ℕ × ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff_prime K r)).toLinearMap) =
      Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff K r)).toLinearMap) := by
  rw [I_diff_prime, MonomialOrder.initialIdeal_def]
  exact wrevlex1.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm
    (isHomogeneous_I_diff K r) nm

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Bi-graded $K$-dimension equality $\dim_K \mathcal{R}''_{n,m} = \dim_K \mathcal{R}_{n,m}$. -/
theorem dim_R''_eq_dim_R (K : Type*) [Field K] (r : ℕ) (nm : ℕ × ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff_dprime K r)).toLinearMap) =
      Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff K r)).toLinearMap) := by
  rw [I_diff_dprime, MonomialOrder.initialIdeal_def]
  exact wlex1.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm
    (isHomogeneous_I_diff K r) nm

/-- Bi-graded $K$-dimension equality $\dim_K \mathcal{R}'_{n,m} = \dim_K \mathcal{R}''_{n,m}$. -/
theorem dim_R'_eq_dim_R'' (K : Type*) [Field K] (r : ℕ) (nm : ℕ × ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff_prime K r)).toLinearMap) =
      Module.finrank K ((weightedHomogeneousSubmodule K s1BiWeight nm).map
        (Ideal.Quotient.mkₐ K (I_diff_dprime K r)).toLinearMap) :=
  (dim_R'_eq_dim_R K r nm).trans (dim_R''_eq_dim_R K r nm).symm

/-! ### 4. Finite jet truncations and Krull dimension of $m$-jet schemes of $A_{r-1}$ -/

/-- Variable set `ArcColor × Fin N` of the level-$N$ centered jet polynomial ring. -/
abbrev TruncVar (N : ℕ) : Type := ArcColor × Fin N

/-- Positive weight $w(c, j) = j + 1$ on `TruncVar N`. -/
def truncWeight (N : ℕ) (p : TruncVar N) : ℕ := p.2.1 + 1

@[simp] theorem truncWeight_apply (N : ℕ) (c : ArcColor) (j : Fin N) :
    truncWeight N (c, j) = j.1 + 1 := by rw [truncWeight]

theorem truncWeight_pos (N : ℕ) (p : TruncVar N) : 0 < truncWeight N p := Nat.succ_pos _

/-- Level-$N$ centered jet coordinate ring $K[x_i, y_i, z_i : 1 \le i \le N]$. -/
abbrev TruncRing (K : Type*) [CommSemiring K] (N : ℕ) : Type _ := MvPolynomial (TruncVar N) K

/-- Canonical $K$-algebra inclusion `TruncRing K N →ₐ[K] CenteredRing K`. -/
noncomputable def inclTrunc (K : Type*) [CommSemiring K] (N : ℕ) :
    TruncRing K N →ₐ[K] CenteredRing K := rename fun p ↦ (p.1, p.2.1.succPNat)

/-- Canonical $K$-algebra projection `CenteredRing K →ₐ[K] TruncRing K N` killing weights $> N$. -/
noncomputable def projTrunc (K : Type*) [CommSemiring K] (N : ℕ) :
    CenteredRing K →ₐ[K] TruncRing K N :=
  aeval fun q ↦ if h : q.2.1 - 1 < N then X (q.1, ⟨q.2.1 - 1, h⟩) else 0

private theorem projTrunc_comp_inclTrunc (K : Type*) [CommSemiring K] (N : ℕ) :
    (projTrunc K N).comp (inclTrunc K N) = AlgHom.id K _ := by
  refine algHom_ext fun ⟨c, j⟩ ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, inclTrunc, projTrunc, rename_X, aeval_X]
  change (if h : (j.1 + 1) - 1 < N then X (c, ⟨(j.1 + 1) - 1, h⟩) else 0) = X (c, j)
  simp only [Nat.add_sub_cancel, j.2, ↓reduceDIte]

private theorem isWeightedHomogeneous_inclTrunc {K : Type*} [CommSemiring K] {N d : ℕ}
    {f : TruncRing K N} (hf : IsWeightedHomogeneous (truncWeight N) f d) :
    IsWeightedHomogeneous arcWeight (inclTrunc K N f) d := by
  classical
  rw [f.as_sum, map_sum]; refine IsWeightedHomogeneous.sum _ _ d fun m hm ↦ ?_
  rw [inclTrunc, rename_monomial]; refine isWeightedHomogeneous_monomial arcWeight _ _ ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun p e ↦ e • arcWeight p)
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finset.sum_congr rfl fun ⟨c, j⟩ _ ↦ ?_
  dsimp only; rw [smul_eq_mul, smul_eq_mul, arcWeight_apply, truncWeight_apply]; rfl

private theorem isWeightedHomogeneous_projTrunc {K : Type*} [CommSemiring K] {N d : ℕ}
    {f : CenteredRing K} (hf : IsWeightedHomogeneous arcWeight f d) :
    IsWeightedHomogeneous (truncWeight N) (projTrunc K N f) d := by
  rw [projTrunc]; refine hf.aeval fun ⟨c, i⟩ ↦ ?_; dsimp only; split_ifs with h
  · have hi := i.2
    have heq : arcWeight (c, i) = truncWeight N (c, ⟨i.1 - 1, h⟩) := by
      rw [arcWeight_apply, truncWeight_apply]; dsimp only; omega
    exact heq ▸ isWeightedHomogeneous_X K (truncWeight N) (c, ⟨i.1 - 1, h⟩)
  · exact isWeightedHomogeneous_zero K (truncWeight N) _

private theorem inclTrunc_projTrunc_eq_self_of_le {K : Type*} [CommSemiring K] {N d : ℕ}
    (hd : d ≤ N) {f : CenteredRing K} (hf : IsWeightedHomogeneous arcWeight f d) :
    inclTrunc K N (projTrunc K N f) = f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmw : Finsupp.weight arcWeight m = d := hf (MvPolynomial.mem_support_iff.mp hm)
  have hsupp : ∀ q ∈ m.support, q.2.1 - 1 < N := fun ⟨c, i⟩ hq ↦ by
    have hle := mul_weight_le arcWeight m (c, i)
    have hm_pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have hi_pos : 0 < i.1 := i.2
    have := Nat.mul_le_mul_right (arcWeight (c, i)) hm_pos
    rw [arcWeight_apply] at this hle; dsimp only; omega
  have hcomp : ∀ q ∈ m.support, ((inclTrunc K N).comp (projTrunc K N)) (X q) = X q :=
    fun ⟨c, i⟩ hq ↦ by
      have hh : i.1 - 1 < N := hsupp (c, i) hq
      have hi_pos : 0 < i.1 := i.2
      simp only [AlgHom.comp_apply, projTrunc, inclTrunc, aeval_X, hh, ↓reduceDIte, rename_X]
      exact congrArg (fun t : ℕ+ ↦ (X (c, t) : CenteredRing K))
        (PNat.eq (by change (i.1 - 1) + 1 = i.1; omega))
  change ((inclTrunc K N).comp (projTrunc K N)) (monomial m (f.coeff m)) = monomial m (f.coeff m)
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, Finsupp.prod, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun q hq ↦ by rw [map_pow, hcomp q hq])

/-- Truncated centered arc equation $\overline{H}_{j+2}^{(N)} \in K[x_1..x_N, y_1..y_N, z_1..z_N]$
of weight $j + 2$ for $j \in \{0, \dots, N - 2\}$. -/
noncomputable def HbarTrunc (K : Type*) [CommRing K] (r N : ℕ) (j : Fin (N - 1)) :
    TruncRing K N :=
  projTrunc K N (Hbar K r (j.1 + 1).succPNat)

theorem isWeightedHomogeneous_HbarTrunc (K : Type*) [CommRing K] (r N : ℕ) (j : Fin (N - 1)) :
    IsWeightedHomogeneous (truncWeight N) (HbarTrunc K r N j) (j.1 + 2) :=
  isWeightedHomogeneous_projTrunc (isWeightedHomogeneous_Hbar K r (j.1 + 1).succPNat)

private theorem inclTrunc_HbarTrunc (K : Type*) [CommRing K] (r N : ℕ) (j : Fin (N - 1)) :
    inclTrunc K N (HbarTrunc K r N j) = Hbar K r (j.1 + 1).succPNat :=
  inclTrunc_projTrunc_eq_self_of_le (by change (j.1 + 1) + 1 ≤ N; omega)
    (isWeightedHomogeneous_Hbar K r (j.1 + 1).succPNat)

private noncomputable def fs_trunc (K : Type*) [CommRing K] (r N : ℕ) :
    List (TruncRing K N × ℕ) :=
  (List.finRange (N - 1)).map fun j ↦ (HbarTrunc K r N j, j.1 + 2)

/-- Defining ideal $\mathfrak{a}_N = (\overline{H}_2, \dots, \overline{H}_N)$ of the truncated
centered jet scheme in `TruncRing K N`. -/
noncomputable def ideal_a_trunc (K : Type*) [CommRing K] (r N : ℕ) : Ideal (TruncRing K N) :=
  Ideal.ofList ((fs_trunc K r N).map Prod.fst)

private theorem mem_ideal_a_trunc_of_projTrunc {K : Type*} [CommRing K] {r N : ℕ} (hr : 2 ≤ r)
    (i : ℕ+) (hi : i.1 ≤ N) :
    projTrunc K N (Hbar K r i) ∈ ideal_a_trunc K r N := by
  by_cases hi1 : i.1 = 1
  · rw [show i = 1 from Subtype.ext hi1, Hbar_one_eq_zero K hr, map_zero]
    exact zero_mem _
  · have hi_pos : 0 < i.1 := i.2
    let j : Fin (N - 1) := ⟨i.1 - 2, by omega⟩
    have hij : (j.1 + 1).succPNat = i := PNat.eq (by change (i.1 - 2 + 1) + 1 = i.1; omega)
    rw [← hij]
    exact Ideal.subset_span (by simp [fs_trunc, HbarTrunc])

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private noncomputable def quotientPiece_trunc_equiv (K : Type*) [CommRing K] {r N d : ℕ}
    (hr : 2 ≤ r) (hd : d ≤ N) :
    TauCeti.GradedAlgebra.quotientPiece
        (weightedHomogeneousSubmodule K (truncWeight N)) (ideal_a_trunc K r N) d ≃ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece
        (weightedHomogeneousSubmodule K arcWeight) (ideal_a K r) d := by
  classical
  have hmap_le : Ideal.map (inclTrunc K N).toRingHom (ideal_a_trunc K r N) ≤ ideal_a K r := by
    rw [ideal_a_trunc, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, hmem, rfl⟩
    simp only [fs_trunc, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at hmem
    obtain ⟨j, rfl⟩ := hmem
    change inclTrunc K N (HbarTrunc K r N j) ∈ ideal_a K r
    rw [inclTrunc_HbarTrunc, ideal_a_def]
    exact Ideal.subset_span (Set.mem_range_self _)
  let P_N := weightedHomogeneousSubmodule K (truncWeight N) d
  let P_inf := weightedHomogeneousSubmodule K arcWeight d
  let f_N : P_N →ₗ[K] TruncRing K N ⧸ ideal_a_trunc K r N :=
    (Ideal.Quotient.mkₐ K (ideal_a_trunc K r N)).toLinearMap.comp P_N.subtype
  let f_inf : P_inf →ₗ[K] CenteredRing K ⧸ ideal_a K r :=
    (Ideal.Quotient.mkₐ K (ideal_a K r)).toLinearMap.comp P_inf.subtype
  let e_hom : P_N ≃ₗ[K] P_inf :=
    { toFun := fun x ↦ ⟨inclTrunc K N x.1, isWeightedHomogeneous_inclTrunc x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1)
      invFun := fun y ↦ ⟨projTrunc K N y.1, isWeightedHomogeneous_projTrunc y.2⟩
      left_inv := fun x ↦ Subtype.ext (AlgHom.congr_fun (projTrunc_comp_inclTrunc K N) x.1)
      right_inv := fun y ↦ Subtype.ext (inclTrunc_projTrunc_eq_self_of_le hd y.2) }
  have hker : (LinearMap.ker f_N).map e_hom.toLinearMap = LinearMap.ker f_inf := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, f_N, f_inf, LinearMap.comp_apply,
      Submodule.coe_subtype, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmap_le (Ideal.mem_map_of_mem (inclTrunc K N).toRingHom hx),
      fun hy ↦ ⟨e_hom.symm y, ?_, e_hom.apply_symm_apply y⟩⟩
    change projTrunc K N y.1 ∈ ideal_a_trunc K r N
    rw [ideal_a_def] at hy
    obtain ⟨g, hg_sum, hg_wt⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
      (isWeightedHomogeneous_Hbar K r) hy d
    rw [weightedHomogeneousComponent_eq_self y.2] at hg_sum
    rw [← hg_sum, Finsupp.sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    by_cases h0 : (g i).support = ∅
    · simp [show g i = 0 by rw [(g i).as_sum, h0, Finset.sum_empty]]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (mem_ideal_a_trunc_of_projTrunc hr i
        (by have := hg_wt i x hx; omega))
  have hrange_N : LinearMap.range f_N = TauCeti.GradedAlgebra.quotientPiece
      (weightedHomogeneousSubmodule K (truncWeight N)) (ideal_a_trunc K r N) d := by
    ext z; simp [TauCeti.GradedAlgebra.quotientPiece_def, f_N, P_N]
  have hrange_inf : LinearMap.range f_inf = TauCeti.GradedAlgebra.quotientPiece
      (weightedHomogeneousSubmodule K arcWeight) (ideal_a K r) d := by
    ext z; simp [TauCeti.GradedAlgebra.quotientPiece_def, f_inf, P_inf]
  exact (LinearEquiv.ofEq _ _ hrange_N.symm).trans <|
    f_N.quotKerEquivRange.symm.trans <|
      (Submodule.Quotient.equiv (LinearMap.ker f_N) (LinearMap.ker f_inf) e_hom hker).trans <|
        f_inf.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_inf)

private theorem green_term_mem_subring {K : Type*} [CommRing K] {N : ℕ} {S : Type*} [CommRing S]
    (φ : TruncRing K N →+* S) (U : Subring S)
    (hz : ∀ t : Fin N, φ (X (.green, t)) ∈ U) (r m : ℕ) :
    φ (projTrunc K N (PowerSeries.coeff m (centeredSeries K .green ^ r))) ∈ U := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · simp [U.one_mem]
    · simp [U.zero_mem]
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, map_sum, map_sum]
    refine U.sum_mem fun pq _ ↦ ?_
    rw [map_mul, map_mul]
    refine U.mul_mem (ih pq.1) ?_
    rcases Nat.eq_zero_or_pos pq.2 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_centeredSeries,
        map_zero, map_zero]
      exact U.zero_mem
    · rw [coeff_centeredSeries_pos K .green hpos]
      simp only [projTrunc, aeval_X]
      split_ifs with hlt
      · exact hz ⟨pq.2 - 1, hlt⟩
      · rw [map_zero]; exact U.zero_mem

/-- **Upper bound on the Krull dimension of truncated centered jet schemes of $A_{r-1}$**: for
every $r \in \mathbb{N}$ and $N \ge 1$ over any field $K$,
$\dim(\mathrm{TruncRing}\,K\,N / \mathfrak{a}_N) \le 2 N + 1$. -/
theorem ringKrullDim_quotient_ideal_a_trunc_le (K : Type*) [Field K] (r : ℕ) {N : ℕ}
    (hN : 1 ≤ N) :
    ringKrullDim (TruncRing K N ⧸ ideal_a_trunc K r N) ≤ (2 * N + 1 : ℕ) := by
  classical
  have hcard_all : Fintype.card (TruncVar N) = 3 * N := by
    rw [Fintype.card_prod, card_arcColor, Fintype.card_fin]
  suffices hprime : ∀ (P : Ideal (TruncRing K N)) [P.IsPrime], ideal_a_trunc K r N ≤ P →
      ringKrullDim (TruncRing K N ⧸ P) ≤ (2 * N + 1 : ℕ) by
    rw [ringKrullDim_eq_iSup_minimalPrimes]
    refine iSup₂_le fun q hq ↦ ?_
    have : q.IsPrime := hq.1.1
    let P := q.comap (Ideal.Quotient.mk (ideal_a_trunc K r N))
    have : P.IsPrime := Ideal.IsPrime.comap _
    have hle : ideal_a_trunc K r N ≤ P := fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact zero_mem q
    rw [(Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q).symm,
      ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)]
    exact hprime P hle
  intro P _ hIP
  let B := TruncRing K N ⧸ P
  by_cases hex : ∃ a : ℕ, ∃ haN : a < N, a < N - 1 ∧ X (.black, ⟨a, haN⟩) ∉ P
  · obtain ⟨haN, ha, hxa_not⟩ := Nat.find_spec hex
    let a := Nat.find hex
    have hmin : ∀ b (hb : b < a), X (.black, ⟨b, lt_trans hb haN⟩) ∈ P := fun b hb ↦ by
      by_contra hnot; exact Nat.find_min hex hb ⟨lt_trans hb haN, lt_trans hb ha, hnot⟩
    let v0_raw : TruncVar N := (.black, ⟨a, haN⟩)
    let xa : B := Ideal.Quotient.mk P (X v0_raw)
    have hxa0 : xa ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr hxa_not
    rw [(TauCeti.ringKrullDim_localization_away K hxa0 (Localization.Away xa)).symm]
    let excl : TruncVar N → Prop := fun v ↦
      (v.1 = .black ∧ v.2.1 < a) ∨ (v.1 = .red ∧ v.2.1 < N - 1 - a)
    let RemVars := {v : TruncVar N // ¬ excl v}
    have hcard_excl : Fintype.card {v : TruncVar N // excl v} = N - 1 := by
      have hrb : ArcColor.red ≠ .black := by decide
      let eqv : Fin a ⊕ Fin (N - 1 - a) ≃ {v : TruncVar N // excl v} :=
        { toFun := Sum.elim (fun i ↦ ⟨(.black, ⟨i.1, lt_trans i.2 haN⟩), Or.inl ⟨rfl, i.2⟩⟩)
            (fun j ↦ ⟨(.red, ⟨j.1, by omega⟩), Or.inr ⟨rfl, j.2⟩⟩)
          invFun := fun v ↦ if hb : v.1.1 = .black then
              Sum.inl ⟨v.1.2.1, v.2.elim And.right fun ⟨hr', _⟩ ↦ absurd hb (hr' ▸ hrb)⟩
            else
              Sum.inr ⟨v.1.2.1, v.2.elim (fun ⟨hb', _⟩ ↦ absurd hb' hb) And.right⟩
          left_inv := fun x ↦ by cases x <;> simp [hrb]
          right_inv := fun v ↦ Subtype.ext (by
            rcases v with ⟨⟨col, idx⟩, ⟨hcol, _⟩ | ⟨hcol, _⟩⟩ <;>
              (dsimp only at hcol; subst hcol; simp [hrb])) }
      rw [← Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hcard_rem : Nat.card RemVars = 2 * N + 1 := by
      rw [Nat.card_eq_fintype_card]
      have hcompl := Fintype.card_subtype_compl excl
      change Fintype.card RemVars = Fintype.card (TruncVar N) - Fintype.card {v // excl v} at hcompl
      rw [hcompl, hcard_all, hcard_excl]; omega
    let v0 : RemVars := ⟨v0_raw, by simp [excl, v0_raw]⟩
    let R_rem := MvPolynomial RemVars K
    let L_rem := Localization.Away (X v0 : R_rem)
    have hXv0 : (X v0 : R_rem) ≠ 0 := fun h ↦ one_ne_zero (α := K)
      (by simpa using congrArg (fun p : R_rem ↦ p.coeff (Finsupp.single v0 1)) h)
    have hdim_Lrem : ringKrullDim L_rem = (2 * N + 1 : ℕ) := by
      rw [TauCeti.ringKrullDim_localization_away K hXv0 L_rem,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, hcard_rem]
    let ιB : B →+* Localization.Away xa := algebraMap B (Localization.Away xa)
    let ψ : TruncRing K N →+* Localization.Away xa := ιB.comp (Ideal.Quotient.mk P)
    let φ0 : R_rem →ₐ[K] Localization.Away xa := aeval fun v : RemVars ↦ ψ (X v.1)
    let g0 : R_rem →+* Localization.Away xa := φ0.toRingHom
    let u_xa : (Localization.Away xa)ˣ := (IsLocalization.Away.algebraMap_isUnit xa).unit
    have hu_xa : (u_xa : Localization.Away xa) = ιB xa :=
      (IsLocalization.Away.algebraMap_isUnit xa).unit_spec
    have hg0_v0 : g0 (X v0) = (u_xa : Localization.Away xa) := by
      change φ0 (X v0) = _; rw [hu_xa]; exact aeval_X _ v0
    have hunit_xa : IsUnit (g0 (X v0)) := hg0_v0 ▸ u_xa.isUnit
    let Φ : L_rem →+* Localization.Away xa := IsLocalization.Away.lift (X v0) hunit_xa
    suffices hsurj : Function.Surjective Φ from hdim_Lrem ▸ ringKrullDim_le_of_surjective Φ hsurj
    let U : Subring (Localization.Away xa) := Φ.range
    have hrem_mem : ∀ v : RemVars, ψ (X v.1) ∈ U := fun v ↦
      ⟨algebraMap R_rem L_rem (X v), by
        dsimp [Φ]; rw [IsLocalization.Away.lift_eq]; exact aeval_X _ v⟩
    have hK_mem : ∀ c : K, ψ (C c) ∈ U := fun c ↦
      ⟨algebraMap R_rem L_rem (C c), by
        dsimp [Φ]; rw [IsLocalization.Away.lift_eq]
        calc g0 (C c) = φ0 (algebraMap K R_rem c) := rfl
          _ = algebraMap K (Localization.Away xa) c := φ0.commutes c
          _ = ιB (algebraMap K B c) := IsScalarTower.algebraMap_apply K B (Localization.Away xa) c
          _ = ιB (Ideal.Quotient.mkₐ K P (algebraMap K (TruncRing K N) c)) :=
              congrArg ιB ((Ideal.Quotient.mkₐ K P).commutes c).symm
          _ = ψ (C c) := rfl⟩
    have hinv_mem : ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa) ∈ U := by
      let uL : L_remˣ := (IsLocalization.Away.algebraMap_isUnit (X v0 : R_rem)).unit
      have hΦu : Φ (uL : L_rem) = (u_xa : Localization.Away xa) := by
        rw [(IsLocalization.Away.algebraMap_isUnit (X v0 : R_rem)).unit_spec, ← hg0_v0]
        exact IsLocalization.Away.lift_eq (X v0) hunit_xa (X v0)
      refine ⟨((uL⁻¹ : L_remˣ) : L_rem), ?_⟩
      calc Φ ((uL⁻¹ : L_remˣ) : L_rem)
          = Φ ((uL⁻¹ : L_remˣ) : L_rem) * ((u_xa : Localization.Away xa) *
              ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa)) := by
            rw [Units.mul_inv, mul_one]
        _ = ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa) := by
            rw [← mul_assoc, ← hΦu, ← map_mul, Units.inv_mul, map_one, one_mul]
    have hgreen_mem : ∀ t : Fin N, ψ (X (.green, t)) ∈ U := fun t ↦
      hrem_mem ⟨(.green, t), by simp [excl]⟩
    have hblack_mem : ∀ t : Fin N, ψ (X (.black, t)) ∈ U := fun t ↦ by
      by_cases hta : t.1 < a
      · have hP : X (.black, t) ∈ P := by simpa using hmin t.1 hta
        simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hP, U.zero_mem]
      · exact hrem_mem ⟨(.black, t), by simp [excl, hta]⟩
    have hred_low : ∀ m : ℕ, ∀ hm : m < N - 1 - a, ψ (X (.red, ⟨m, by omega⟩)) ∈ U := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hm
        let j : Fin (N - 1) := ⟨a + m, by omega⟩
        have hjP : HbarTrunc K r N j ∈ P := hIP (Ideal.subset_span (by simp [fs_trunc]))
        have hψ0 : ψ (HbarTrunc K r N j) = 0 := by simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hjP]
        have hval : ((j.1 + 1).succPNat : ℕ) = a + m + 2 := by simp [j]
        rw [HbarTrunc, Hbar_eq_green_sub_sum, show ((j.1 + 1).succPNat).1 = a + m + 2 from hval,
          map_sub, map_sub] at hψ0
        have hgU := green_term_mem_subring ψ U hgreen_mem r (a + m + 2)
        let Fset := (Finset.antidiagonal (a + m + 2)).filter fun ab : ℕ × ℕ ↦ 0 < ab.1 ∧ 0 < ab.2
        have hmem_am : (a + 1, m + 1) ∈ Fset := by simp [Fset, Finset.mem_antidiagonal]; omega
        let term : {ab // ab ∈ Fset} → TruncRing K N := fun ab ↦
          projTrunc K N (X (.black, ⟨ab.1.1, (Finset.mem_filter.mp ab.2).2.1⟩) *
            X (.red, ⟨ab.1.2, (Finset.mem_filter.mp ab.2).2.2⟩))
        rw [show ψ (projTrunc K N (∑ ab ∈ Fset.attach,
              X (.black, ⟨ab.1.1, (Finset.mem_filter.mp ab.2).2.1⟩) *
                X (.red, ⟨ab.1.2, (Finset.mem_filter.mp ab.2).2.2⟩))) =
              ∑ ab ∈ Fset.attach, ψ (term ab) by rw [map_sum, map_sum],
          sub_eq_zero] at hψ0
        have hsplit := Finset.add_sum_erase Fset.attach (fun ab ↦ ψ (term ab))
          (Finset.mem_attach _ ⟨(a + 1, m + 1), hmem_am⟩)
        have hrest : ∑ ab ∈ Fset.attach.erase ⟨(a + 1, m + 1), hmem_am⟩, ψ (term ab) ∈ U := by
          refine U.sum_mem fun ab hab ↦ ?_
          have hne : ab.1 ≠ (a + 1, m + 1) := fun h ↦ (Finset.mem_erase.mp hab).1 (Subtype.ext h)
          obtain ⟨hanti, hu, hv⟩ := Finset.mem_filter.mp ab.2
          have huv := Finset.mem_antidiagonal.mp hanti
          dsimp only [term]; rw [map_mul, map_mul]
          by_cases hlt_u : ab.1.1 ≤ a
          · have hlt_a : ab.1.1 - 1 < a := by omega
            have hltN : ab.1.1 - 1 < N := lt_trans hlt_a haN
            have hP0 : X (.black, ⟨ab.1.1 - 1, hltN⟩) ∈ P := hmin _ hlt_a
            simp [projTrunc, hltN, ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hP0, U.zero_mem]
          · have : a + 2 ≤ ab.1.1 := by by_contra! hle; exact hne (Prod.ext (by omega) (by omega))
            have hlt_v : ab.1.2 - 1 < m := by omega
            have hltN_v : ab.1.2 - 1 < N := by omega
            have hbx : ψ (projTrunc K N (X (.black, ⟨ab.1.1, hu⟩))) ∈ U := by
              simp only [projTrunc, aeval_X]; split_ifs with hltN_u
              · exact hblack_mem ⟨ab.1.1 - 1, hltN_u⟩
              · rw [map_zero]; exact U.zero_mem
            have hry : ψ (projTrunc K N (X (.red, ⟨ab.1.2, hv⟩))) ∈ U := by
              simp only [projTrunc, aeval_X, hltN_v, ↓reduceDIte]
              exact ihm (ab.1.2 - 1) hlt_v (by omega)
            exact U.mul_mem hbx hry
        have hmain_eq : ψ (term ⟨(a + 1, m + 1), hmem_am⟩) =
            (u_xa : Localization.Away xa) * ψ (X (.red, ⟨m, by omega⟩)) := by
          have hmN : m < N := by omega
          have haN' : a < N := haN
          dsimp only [term]; rw [map_mul, map_mul, hu_xa]
          simp only [projTrunc, aeval_X, Nat.add_sub_cancel]; split_ifs; rfl
        have htot : ψ (term ⟨(a + 1, m + 1), hmem_am⟩) +
            ∑ ab ∈ Fset.attach.erase ⟨(a + 1, m + 1), hmem_am⟩, ψ (term ab) ∈ U := by
          rw [hsplit, ← hψ0]; exact hgU
        have hprod_mem := U.sub_mem htot hrest
        rw [add_sub_cancel_right, hmain_eq] at hprod_mem
        have hmul_inv := U.mul_mem hinv_mem hprod_mem
        rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul_inv
    have hall_var : ∀ v : TruncVar N, ψ (X v) ∈ U := fun ⟨col, t⟩ ↦ by
      cases col
      · exact hblack_mem t
      · by_cases ht : t.1 < N - 1 - a
        · exact hred_low t.1 ht
        · exact hrem_mem ⟨(.red, t), by simp [excl, ht]⟩
      · exact hgreen_mem t
    have hall_B : ∀ b : B, ιB b ∈ U := fun b ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
      change ψ f ∈ U
      induction f using MvPolynomial.induction_on with
      | C c => exact hK_mem c
      | add p q ihp ihq => rw [map_add]; exact U.add_mem ihp ihq
      | mul_X p v ihp => rw [map_mul]; exact U.mul_mem ihp (hall_var v)
    intro z
    obtain ⟨⟨b, ⟨_, ⟨k, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers xa) z
    dsimp only at hz
    have hzk : z * (u_xa : Localization.Away xa) ^ k = ιB b := by rw [hu_xa, ← map_pow]; exact hz
    have hz_eq : z = ιB b * ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa) ^ k := by
      calc
        z = z * ((u_xa : Localization.Away xa) ^ k *
              ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa) ^ k) := by
            rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
        _ = ιB b * ((u_xa⁻¹ : (Localization.Away xa)ˣ) : Localization.Away xa) ^ k := by
            rw [← mul_assoc, hzk]
    rw [hz_eq]
    exact U.mul_mem (hall_B b) (U.pow_mem hinv_mem k)
  · push Not at hex
    let S_keep := {v : TruncVar N // ¬ (v.1 = .black ∧ v.2.1 < N - 1)}
    have hcard_compl : Fintype.card {v : TruncVar N // v.1 = .black ∧ v.2.1 < N - 1} = N - 1 := by
      let eqv : Fin (N - 1) ≃ {v : TruncVar N // v.1 = .black ∧ v.2.1 < N - 1} :=
        { toFun := fun i ↦ ⟨(.black, ⟨i.1, by omega⟩), ⟨rfl, i.2⟩⟩
          invFun := fun v ↦ ⟨v.1.2.1, v.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun v ↦ Subtype.ext (by
            rcases v with ⟨⟨col, idx⟩, hv⟩; dsimp only at hv; rcases hv with ⟨rfl, _⟩; rfl) }
      rw [← Fintype.card_congr eqv, Fintype.card_fin]
    have hcard_keep : Nat.card S_keep = 2 * N + 1 := by
      rw [Nat.card_eq_fintype_card]
      have hcompl := Fintype.card_subtype_compl (fun v : TruncVar N ↦ v.1 = .black ∧ v.2.1 < N - 1)
      change Fintype.card S_keep = Fintype.card (TruncVar N) - _ at hcompl
      rw [hcompl, hcard_all, hcard_compl]; omega
    let φ : MvPolynomial S_keep K →ₐ[K] B := aeval fun v ↦ Ideal.Quotient.mk P (X v.1)
    let ρ : TruncRing K N →ₐ[K] MvPolynomial S_keep K :=
      aeval fun v ↦ if hv : v.1 = .black ∧ v.2.1 < N - 1 then 0 else X ⟨v, hv⟩
    have hcomp : φ.comp ρ = Ideal.Quotient.mkₐ K P := by
      refine algHom_ext fun v ↦ ?_
      simp only [AlgHom.comp_apply, ρ, aeval_X]
      split_ifs with hv
      · rcases v with ⟨col, idx⟩; dsimp only at hv; rcases hv with ⟨rfl, hlt⟩
        rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hex idx.1 idx.2 hlt
      · simp only [φ, aeval_X]; rfl
    have hsurj : Function.Surjective φ.toRingHom := fun b ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨ρ f, AlgHom.congr_fun hcomp f⟩
    have hdim_keep : ringKrullDim (MvPolynomial S_keep K) = (2 * N + 1 : ℕ) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, hcard_keep]
    exact hdim_keep ▸ ringKrullDim_le_of_surjective φ.toRingHom hsurj

/-! ### 5. Cohen–Macaulay regular sequence at the origin and graded descent -/

private theorem constantCoeff_eq_zero_of_pos_weight {σ K : Type*} [CommSemiring K] {w : σ → ℕ}
    {f : MvPolynomial σ K} {d : ℕ} (hd : 0 < d) (hf : IsWeightedHomogeneous w f d) :
    MvPolynomial.constantCoeff f = 0 := by
  change f.coeff 0 = 0
  by_contra hne
  have := hf hne; simp at this; omega

private theorem weightedHomogeneousComponent_mul_antidiagonal {σ K : Type*} [CommSemiring K]
    (w : σ → ℕ) (p q : MvPolynomial σ K) (d : ℕ) :
    weightedHomogeneousComponent w d (p * q) =
      ∑ ab ∈ Finset.antidiagonal d,
        weightedHomogeneousComponent w ab.1 p * weightedHomogeneousComponent w ab.2 q := by
  classical
  ext c
  rw [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul, coeff_weightedHomogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hwc : Finsupp.weight w c = d
  · simp only [hwc, ↓reduceIte]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum : Finsupp.weight w kl.1 + Finsupp.weight w kl.2 = d := by
      rw [← map_add, Finset.mem_antidiagonal.mp hkl, hwc]
    rw [Finset.sum_eq_single (Finsupp.weight w kl.1, Finsupp.weight w kl.2)]
    · simp
    · intro ab _ hne; split_ifs with h1 h2
      · exact absurd (Prod.ext h1.symm h2.symm) hne
      · simp
      · simp
      · simp
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
  · simp only [hwc, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun kl hkl ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
    split_ifs with h1 h2
    · exfalso; apply hwc
      rw [← Finset.mem_antidiagonal.mp hkl, map_add, h1, h2, Finset.mem_antidiagonal.mp hab]
    · simp
    · simp
    · simp

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private theorem isWeaklyRegular_of_localization_at_constantCoeff {σ K : Type*} [Field K]
    {w : σ → ℕ} (hw : ∀ x, 0 < w x) {fs : List (MvPolynomial σ K × ℕ)}
    (hhom : ∀ p ∈ fs, p.1 ∈ weightedHomogeneousSubmodule K w p.2)
    (𝔪 : Ideal (MvPolynomial σ K)) [𝔪.IsPrime] (h𝔪 : 𝔪 = RingHom.ker MvPolynomial.constantCoeff)
    (hreg_loc : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime 𝔪)
      ((fs.map Prod.fst).map (algebraMap _ (Localization.AtPrime 𝔪)))) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) (fs.map Prod.fst) := by
  classical
  let R := MvPolynomial σ K
  let R𝔪 := Localization.AtPrime 𝔪
  induction fs using List.reverseRecOn with
  | nil => exact RingTheory.Sequence.IsWeaklyRegular.nil R R
  | append_singleton gs p ih =>
    have hhom_gs : ∀ q ∈ gs, q.1 ∈ weightedHomogeneousSubmodule K w q.2 :=
      fun q hq ↦ hhom q (List.mem_append_left _ hq)
    rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton] at hreg_loc
    have hreg_gs_loc := (RingTheory.Sequence.isWeaklyRegular_append_iff R𝔪 _ _).mp hreg_loc |>.1
    have hleft_loc : IsLeftRegular
        (Ideal.Quotient.mk (Ideal.ofList ((gs.map Prod.fst).map (algebraMap R R𝔪)))
          (algebraMap R R𝔪 p.1)) := hreg_loc.isLeftRegular_mk_ofList
    rw [List.map_append, List.map_singleton, RingTheory.Sequence.isWeaklyRegular_append_iff',
      List.map_singleton, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨ih hhom_gs hreg_gs_loc, ?_⟩
    let I := Ideal.ofList (gs.map Prod.fst)
    have hI_hom : I.IsHomogeneous (weightedHomogeneousSubmodule K w) :=
      TauCeti.GradedAlgebra.isHomogeneous_ofList _ hhom_gs
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro qbar hmul0
    induction qbar using Submodule.Quotient.induction_on with | H h => ?_
    change Submodule.Quotient.mk (p.1 * h) = 0 at hmul0
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at hmul0
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]
    have hloc_zero : Ideal.Quotient.mk (Ideal.ofList ((gs.map Prod.fst).map (algebraMap R R𝔪)))
        (algebraMap R R𝔪 p.1) * Ideal.Quotient.mk _ (algebraMap R R𝔪 h) = 0 := by
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList]
      exact Ideal.mem_map_of_mem _ hmul0
    have hh_loc : algebraMap R R𝔪 h ∈ I.map (algebraMap R R𝔪) := by
      have := hleft_loc (hloc_zero.trans (mul_zero _).symm)
      rwa [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList] at this
    obtain ⟨⟨⟨i_el, hiI⟩, ⟨u, hu𝔪⟩⟩, hueq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl R𝔪).mp hh_loc
    dsimp only at hueq
    have hdiff : algebraMap R R𝔪 (u * h - i_el) = 0 := by
      rw [map_sub, map_mul, mul_comm (algebraMap R R𝔪 u), hueq, sub_self]
    obtain ⟨⟨v, hv𝔪⟩, hv0⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl R𝔪 _).mp hdiff
    dsimp only at hv0
    have hvh : (v * u) * h ∈ I := by
      have hv_sub : v * (u * h - i_el) = 0 := hv0
      rw [mul_sub, sub_eq_zero, ← mul_assoc] at hv_sub
      exact hv_sub ▸ Ideal.mul_mem_left I v hiI
    have hvu_not : v * u ∉ 𝔪 := 𝔪.primeCompl.mul_mem hv𝔪 hu𝔪
    have hc0_ne : (v * u).coeff 0 ≠ 0 := by rwa [h𝔪, RingHom.mem_ker] at hvu_not
    by_contra hh_not
    have hex_comp : ∃ d : ℕ, weightedHomogeneousComponent w d h ∉ I := by
      by_contra! hall
      have hsum := sum_weightedHomogeneousComponent w h
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h)] at hsum
      exact hh_not (hsum ▸ sum_mem fun d _ ↦ hall d)
    let d0 := Nat.find hex_comp
    have hd0_not : weightedHomogeneousComponent w d0 h ∉ I := Nat.find_spec hex_comp
    have hd0_min : ∀ c < d0, weightedHomogeneousComponent w c h ∈ I := fun c hc ↦ by
      by_contra hnot; exact Nat.find_min hex_comp hc hnot
    have hcomp_mem : weightedHomogeneousComponent w d0 ((v * u) * h) ∈ I :=
      weightedHomogeneousComponent_mem_of_mem K w hI_hom hvh d0
    rw [weightedHomogeneousComponent_mul_antidiagonal] at hcomp_mem
    have hsplit := Finset.add_sum_erase (Finset.antidiagonal d0)
      (fun ab ↦ weightedHomogeneousComponent w ab.1 (v * u) *
        weightedHomogeneousComponent w ab.2 h)
      (show (0, d0) ∈ Finset.antidiagonal d0 by simp)
    have hrest_mem : ∑ ab ∈ (Finset.antidiagonal d0).erase (0, d0),
        weightedHomogeneousComponent w ab.1 (v * u) *
          weightedHomogeneousComponent w ab.2 h ∈ I := by
      refine sum_mem fun ab hab ↦ ?_
      have hne : ab ≠ (0, d0) := (Finset.mem_erase.mp hab).1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
      exact Ideal.mul_mem_left I _ (hd0_min ab.2 (by
        by_contra! hge; exact hne (Prod.ext (by omega) (by omega))))
    rw [← hsplit] at hcomp_mem
    have hlead_mem : weightedHomogeneousComponent w 0 (v * u) *
        weightedHomogeneousComponent w d0 h ∈ I := by simpa using sub_mem hcomp_mem hrest_mem
    rw [weightedHomogeneousComponent_zero (v * u) (fun x ↦ (hw x).ne')] at hlead_mem
    have hinv := Ideal.mul_mem_left I (C ((v * u).coeff 0)⁻¹) hlead_mem
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_ne, map_one, one_mul] at hinv
    exact hd0_not hinv

private theorem ringKrullDim_localization_quotient_le {R : Type*} [CommRing R] (𝔪 : Ideal R)
    [𝔪.IsPrime] (I : Ideal R) :
    ringKrullDim (Localization.AtPrime 𝔪 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔪))) ≤
      ringKrullDim (R ⧸ I) := by
  let R𝔪 := Localization.AtPrime 𝔪
  let φ := algebraMap R R𝔪
  let J := I.map φ
  let ψ : R →+* R𝔪 ⧸ J := (Ideal.Quotient.mk J).comp φ
  have hker : I ≤ RingHom.ker ψ := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem φ hx
  let ψbar : R ⧸ I →+* R𝔪 ⧸ J := Ideal.Quotient.lift I ψ hker
  refine Order.krullDim_le_of_strictMono (fun Q ↦ ⟨Ideal.comap ψbar Q.asIdeal, inferInstance⟩)
    (Monotone.strictMono_of_injective (fun _ _ hab ↦ Ideal.comap_mono hab) fun Q1 Q2 heq ↦ ?_)
  have h1 : Ideal.comap ψ Q1.asIdeal = Ideal.comap ψ Q2.asIdeal := by
    have hbar := congrArg PrimeSpectrum.asIdeal heq
    ext x
    exact Ideal.mem_comap.symm.trans ((Ideal.ext_iff.mp hbar (Ideal.Quotient.mk I x)).trans
      Ideal.mem_comap)
  let P1 : Ideal R𝔪 := Ideal.comap (Ideal.Quotient.mk J) Q1.asIdeal
  let P2 : Ideal R𝔪 := Ideal.comap (Ideal.Quotient.mk J) Q2.asIdeal
  have hle : ∀ (A B : Ideal R𝔪), A.comap φ ≤ B.comap φ → A ≤ B := fun A B h x hx ↦ by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔪.primeCompl x
    dsimp only at hrs
    have hrA : r ∈ A.comap φ := Ideal.mem_comap.mpr (hrs ▸ A.mul_mem_right (φ s) hx)
    have hrB : φ r ∈ B := Ideal.mem_comap.mp (h hrA)
    let u : R𝔪ˣ := (IsLocalization.map_units R𝔪 s).unit
    have hu : (u : R𝔪) = φ s := (IsLocalization.map_units R𝔪 s).unit_spec
    have hmul := B.mul_mem_right ((u⁻¹ : R𝔪ˣ) : R𝔪) hrB
    rwa [← hrs, ← hu, mul_assoc, Units.mul_inv, mul_one] at hmul
  exact PrimeSpectrum.ext_iff.mpr (Ideal.comap_injective_of_surjective _
    Ideal.Quotient.mk_surjective (le_antisymm (hle P1 P2 h1.le) (hle P2 P1 h1.ge)))

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private theorem isWeaklyRegular_fs_trunc (K : Type*) [Field K] (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    RingTheory.Sequence.IsWeaklyRegular (TruncRing K N) ((fs_trunc K r N).map Prod.fst) := by
  let R := TruncRing K N
  have hhom : ∀ p ∈ fs_trunc K r N, p.1 ∈ weightedHomogeneousSubmodule K (truncWeight N) p.2 := by
    rintro _ hmem
    simp only [fs_trunc, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    exact isWeightedHomogeneous_HbarTrunc K r N j
  let 𝔪 : Ideal R := RingHom.ker MvPolynomial.constantCoeff
  have hmax : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff
    fun c ↦ ⟨C c, by simp⟩
  have : 𝔪.IsPrime := hmax.isPrime
  refine isWeaklyRegular_of_localization_at_constantCoeff (truncWeight_pos N) hhom 𝔪 rfl ?_
  let R𝔪 := Localization.AtPrime 𝔪
  have hCM_base : ∀ (p : Ideal K) [p.IsPrime],
      Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := fun p _ ↦ by
    have : Ring.KrullDimLE 0 (Localization.AtPrime p) := by
      rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p,
        Ideal.eq_bot_of_prime p]; simp
    exact Module.isCohenMacaulay_of_krullDimLE_zero
  have hCM : Module.IsCohenMacaulay R𝔪 R𝔪 :=
    MvPolynomial.isCohenMacaulay_localization_atPrime hCM_base 𝔪
  let rs := ((fs_trunc K r N).map Prod.fst).map (algebraMap R R𝔪)
  have hrs_mem : ∀ g ∈ rs, g ∈ IsLocalRing.maximalIdeal R𝔪 := by
    intro g hg
    simp only [rs, fs_trunc, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at hg
    obtain ⟨j, rfl⟩ := hg
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _
      (constantCoeff_eq_zero_of_pos_weight (by omega) (isWeightedHomogeneous_HbarTrunc K r N j))
  have hdim_R𝔪 : Module.supportDim R𝔪 R𝔪 = (3 * N : ℕ) := by
    rw [Module.supportDim_self_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 R𝔪,
      MvPolynomial.height_eq_natCard_of_isMaximal 𝔪, Nat.card_eq_fintype_card,
      Fintype.card_prod, card_arcColor, Fintype.card_fin]
    norm_cast
  have hlen_rs : rs.length = N - 1 := by simp [rs, fs_trunc]
  have hquot_le : Module.supportDim R𝔪 (R𝔪 ⧸ Ideal.ofList rs • (⊤ : Submodule R𝔪 R𝔪)) ≤
      (2 * N + 1 : ℕ) := by
    rw [smul_eq_mul, Ideal.mul_top, Module.supportDim_quotient_eq_ringKrullDim, ← Ideal.map_ofList]
    exact (ringKrullDim_localization_quotient_le 𝔪 (ideal_a_trunc K r N)).trans
      (ringKrullDim_quotient_ideal_a_trunc_le K r hN)
  have heq_dim : Module.supportDim R𝔪 (R𝔪 ⧸ Ideal.ofList rs • (⊤ : Submodule R𝔪 R𝔪)) +
      rs.length = Module.supportDim R𝔪 R𝔪 := by
    refine le_antisymm ?_ (Module.supportDim_le_supportDim_quotient_add_length rs hrs_mem)
    rw [hdim_R𝔪, hlen_rs]
    calc Module.supportDim R𝔪 (R𝔪 ⧸ Ideal.ofList rs • (⊤ : Submodule R𝔪 R𝔪)) + (N - 1 : ℕ)
        ≤ (2 * N + 1 : ℕ) + (N - 1 : ℕ) := add_le_add_left hquot_le _
      _ = (3 * N : ℕ) := by norm_cast; omega
  exact ((hCM.isRegular_iff_supportDim_add_length_eq_supportDim rs hrs_mem).mpr
    heq_dim).toIsWeaklyRegular

/-! ### 6. Repaired `Theorem \ref{RDP}`, colored partition counts, and printed-formula erratum -/

private theorem twoThreeColorWeight_eq (m : ℕ) :
    twoThreeColorWeight m = if m = 1 then 3 else 2 := rfl

private theorem twoThreeColorCount_eq (n : ℕ) :
    twoThreeColorCount n = Combinatorics.weightedPartitionCount twoThreeColorWeight n := rfl

private theorem weightedPartitionSeries_twoThreeColorWeight (R : Type*) [CommRing R] :
    PowerSeries.weightedPartitionSeries R twoThreeColorWeight =
      H_series R ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let δ : ℕ → ℕ := fun m ↦ if m = 1 then 1 else 0
  have hsum : twoThreeColorWeight = fun m ↦ (1 + 1) + δ m := by
    ext m; rw [twoThreeColorWeight_eq]; dsimp only [δ]; split_ifs <;> omega
  have hδ : PowerSeries.weightedPartitionSeries R δ = (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod δ (Nat.le_max_left n 1)]
    have hprod : (∏ m ∈ Finset.range (max n 1),
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ δ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) =
        (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
      rw [Finset.prod_eq_single 0]
      · simp [δ]
      · intro m _ hm0; simp [δ, hm0]
      · intro h0
        exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right n 1))) h0
    have hunit_eq : PowerSeries.oneSubXPowUnit R 1 one_ne_zero = qPoch_unit R 1 := by
      ext; simp [qPoch_series_succ, qPoch_series_zero]
    rw [hprod, hunit_eq]
  rw [hsum, PowerSeries.weightedPartitionSeries_add, PowerSeries.weightedPartitionSeries_add,
     PowerSeries.weightedPartitionSeries_const_one, ← H_series_def, sq, hδ]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- **Coefficient formula for $\mathrm{AHP}_{X_{r-1}}$**: for every field $K$, integer $r \ge 2$,
and weight $n \in \mathbb{N}$, $[q^n]\mathrm{AHP}_{X_{r-1}}(q)$ equals the number of integer
partitions of $n$ in which $1$ may appear in $3$ colors and parts $\ge 2$ in $2$ colors. -/
theorem coeff_AHP_series_eq_twoThreeColorCount (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) :
    PowerSeries.coeff n (AHP_series K r) = (twoThreeColorCount n : ℤ) := by
  let N := max 2 (n + 1)
  have hN1 : 1 ≤ N := by omega
  have hnN : n ≤ N := by omega
  let 𝒜 := weightedHomogeneousSubmodule K (truncWeight N)
  have hfin (d : ℕ) : Module.Finite K (𝒜 d) := by
    have : Finite {e : TruncVar N →₀ ℕ | Finsupp.weight (truncWeight N) e = d} :=
      finite_setOf_weight_eq (truncWeight N) (truncWeight_pos N) (fun _ ↦ Set.toFinite _) d
    rw [show 𝒜 d = weightedHomogeneousSubmodule K (truncWeight N) d from rfl,
      weightedHomogeneousSubmodule_eq_finsupp_supported]
    exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm
  have hhom : ∀ p ∈ fs_trunc K r N, p.1 ∈ 𝒜 p.2 := by
    rintro _ hmem
    simp only [fs_trunc, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    exact isWeightedHomogeneous_HbarTrunc K r N j
  have hquot_hs := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular
    (S := ℤ) 𝒜 (fs_trunc K r N) hhom (isWeaklyRegular_fs_trunc K r hN1)
  have hpoly_hs := TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow
    𝒜 ℤ (fun i ↦ isWeightedHomogeneous_X K (truncWeight N) i)
    (by rw [aeval_X_left]; exact Function.bijective_id) (fun i ↦ (truncWeight_pos N i).ne')
  have hprod_vars : (∏ i : TruncVar N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ truncWeight N i)) =
      ∏ m ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero) ^ 3 : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    change (∏ i : ArcColor × Fin N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ truncWeight N i)) = _
    rw [Fintype.prod_prod_type_right]
    simp only [truncWeight_apply, Finset.prod_const, Finset.card_univ, card_arcColor,
      PowerSeries.val_oneSubXPowUnit, Units.val_pow_eq_pow_val]
    exact Fin.prod_univ_eq_prod_range (fun m ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) ^ 3) N
  have hprod_fs : ((fs_trunc K r N).map fun p ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ p.2)).prod =
      ∏ m ∈ Finset.range (N - 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 2)) := by
    rw [fs_trunc, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
    exact Fin.prod_univ_eq_prod_range (fun m ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 2))) (N - 1)
  let U_N : ℤ⟦X⟧ˣ := ∏ m ∈ Finset.range N,
    (PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero) ^ twoThreeColorWeight (m + 1)
  have hU_val : (U_N : ℤ⟦X⟧) = ∏ m ∈ Finset.range N,
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero) ^
        twoThreeColorWeight (m + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
    map_prod (Units.coeHom ℤ⟦X⟧) _ _
  have hcancel : ((fs_trunc K r N).map fun p ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ p.2)).prod *
      (U_N : ℤ⟦X⟧) = ∏ i : TruncVar N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ truncWeight N i) := by
    rw [hprod_vars, hprod_fs, hU_val]
    have hN_split : N = (N - 1) + 1 := by omega
    conv_rhs => rw [hN_split, Finset.prod_range_succ']
    conv_lhs => rw [hN_split, Finset.prod_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_add, twoThreeColorWeight_eq, ↓reduceIte,
      Units.val_pow_eq_pow_val, PowerSeries.val_oneSubXPowUnit]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * (1 - PowerSeries.X ^ 1) ^ 3) (Finset.prod_congr rfl fun m _ ↦ ?_)
    simp only [show m + 1 + 1 ≠ 1 by omega, ↓reduceIte, show m + 1 + 1 = m + 2 from rfl]
    ring
  have hquot_eq_inv : (PowerSeries.mk fun d ↦
      (Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 (ideal_a_trunc K r N) d) : ℤ)) =
      ((U_N⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    have hmul1 : (PowerSeries.mk fun d ↦
        (Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 (ideal_a_trunc K r N) d) : ℤ)) *
        (U_N : ℤ⟦X⟧) = 1 := by
      rw [ideal_a_trunc, hquot_hs, mul_assoc, hcancel, hpoly_hs]
    calc
      _ = _ * ((U_N : ℤ⟦X⟧) * ((U_N⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by rw [Units.mul_inv, mul_one]
      _ = ((U_N⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by rw [← mul_assoc, hmul1, one_mul]
  have hU_inv : ((U_N⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = ∏ m ∈ Finset.range N,
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
        twoThreeColorWeight (m + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    dsimp only [U_N]
    rw [← Finset.prod_inv_distrib, ← Units.coeHom_apply, map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [Units.coeHom_apply, inv_pow]
  have hdim_eq : Module.finrank K ((weightedHomogeneousSubmodule K arcWeight n).map
        (Ideal.Quotient.mkₐ K (ideal_a K r)).toLinearMap) =
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 (ideal_a_trunc K r N) n) := by
    rw [← TauCeti.GradedAlgebra.quotientPiece_def]
    exact (quotientPiece_trunc_equiv K hr hnN).symm.finrank_eq
  have hqn := congrArg (PowerSeries.coeff n) hquot_eq_inv
  rw [PowerSeries.coeff_mk] at hqn
  rw [coeff_AHP_series, hdim_eq, hqn, hU_inv,
    ← PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod twoThreeColorWeight hnN,
    PowerSeries.coeff_weightedPartitionSeries, twoThreeColorCount_eq]

/-- **Repaired arc Hilbert–Poincaré series of $A_{r-1}$**: for any field $K$ and integer $r \ge 2$,
$\mathrm{AHP}_{X_{r-1}}(q) = \frac{1}{(1 - q)^3}\prod_{i \ge 2}\frac{1}{(1 - q^i)^2} =
\frac{\mathbf{H}^2}{1 - q}$, independent of $r$. -/
theorem theorem_RDP (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    AHP_series K r = H_series ℤ ^ 2 * (((qPoch_unit ℤ 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [← weightedPartitionSeries_twoThreeColorWeight ℤ]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_AHP_series_eq_twoThreeColorCount K hr n, PowerSeries.coeff_weightedPartitionSeries,
    twoThreeColorCount_eq]

/-- Assuming `Conj_InitialIdeal K r` (char `0`, $r \ge 2$), the partition generating series
$\sum_{n \ge 0} F_r(n) q^n$ equals $\frac{\mathbf{H}^2}{1 - q}$. -/
theorem conj_implies_F_r_series_eq (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r)
    (hconj : Conj_InitialIdeal K r) :
    F_r_series ℤ r = H_series ℤ ^ 2 * (((qPoch_unit ℤ 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
  (conj_implies_AHP_eq_F_r K hr hconj).symm.trans (theorem_RDP K hr)

/-- Literal formal power series $\frac{1}{1 - q^3}\prod_{i \ge 2}\frac{1}{1 - q^i} =
\frac{1 - q}{1 - q^3}\mathbf{H}$ corresponding to the misprinted rational-double-point product. -/
noncomputable def printedRDP_series (R : Type*) [CommRing R] : R⟦X⟧ :=
  (((PowerSeries.oneSubXPowUnit R 3 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
    ((1 - PowerSeries.X) * H_series R)

/-- **Discrepancy of the printed display formula at $q^1$**: $[q^1]\mathrm{printedRDP\_series} = 0$
whereas $[q^1]\mathrm{AHP}_{X_{r-1}}(q) = 3$, so `AHP_series K r ≠ printedRDP_series ℤ`. -/
theorem printed_RDP_counterexample (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.coeff 1 (printedRDP_series ℤ) = 0 ∧
      PowerSeries.coeff 1 (AHP_series K r) = 3 ∧ AHP_series K r ≠ printedRDP_series ℤ := by
  have hc_ahp : PowerSeries.coeff 1 (AHP_series K r) = 3 := by
    rw [coeff_AHP_series_eq_twoThreeColorCount K hr 1, twoThreeColorCount_eq,
      Combinatorics.weightedPartitionCount_one, twoThreeColorWeight_eq]; rfl
  have hanti1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hc_inv3 : PowerSeries.coeff 1
      ((((PowerSeries.oneSubXPowUnit ℤ 3 (by decide))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) = 0 := by
    let u := PowerSeries.oneSubXPowUnit ℤ 3 (by decide)
    have hc1 := congrArg (PowerSeries.coeff 1) (Units.inv_mul u)
    rw [PowerSeries.coeff_mul, hanti1] at hc1
    simp only [Finset.sum_insert (by decide : ((0, 1) : ℕ × ℕ) ∉ {(1, 0)}), Finset.sum_singleton,
      PowerSeries.val_oneSubXPowUnit, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      one_ne_zero, (by decide : (1 : ℕ) ≠ 3), (by decide : (0 : ℕ) ≠ 3), ↓reduceIte, sub_self,
      mul_zero, zero_add, sub_zero, mul_one, u] at hc1; exact hc1
  have hc_h1 : PowerSeries.coeff 1 ((1 - (PowerSeries.X : ℤ⟦X⟧)) * H_series ℤ) = 0 := by
    rw [PowerSeries.coeff_mul, hanti1]
    simp only [Finset.sum_insert (by decide : ((0, 1) : ℕ × ℕ) ∉ {(1, 0)}), Finset.sum_singleton,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, one_ne_zero, ↓reduceIte, zero_sub,
      coeff_H_series, show Fintype.card (Nat.Partition 0) = 1 by decide,
      show Fintype.card (Nat.Partition 1) = 1 by decide]; norm_num
  have hc_printed : PowerSeries.coeff 1 (printedRDP_series ℤ) = 0 := by
    rw [printedRDP_series, PowerSeries.coeff_mul, hanti1]
    simp only [Finset.sum_insert (by decide : ((0, 1) : ℕ × ℕ) ∉ {(1, 0)}), Finset.sum_singleton,
      hc_inv3, hc_h1, mul_zero, zero_mul, add_zero]
  exact ⟨hc_printed, hc_ahp, fun heq ↦ by have := congrArg (PowerSeries.coeff 1) heq; omega⟩

end Papers.arxiv_2601_12048
