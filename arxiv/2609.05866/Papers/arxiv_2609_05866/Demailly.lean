module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05866.Amplification
public import Papers.arxiv_2609_05866.SupportKernel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 3 (Part 2): Quantum Amplification, Demailly's Inequality, and Sharpness Checks

This module formalizes Section 3 (Part 2) of Trung Hoa Dinh, *Demailly's Conjecture in Quantum
Language and Its Solution* (`arXiv:2609.05866v2`), under standard Lean axioms:

1. **Quantum constraint-operator formulation of Theorem 3.1**: trivial-kernel bridges
   `ker_constraintOp_eq_bot_of_deg_eq_zero` and `ker_constraintDensityOp_eq_bot_of_deg_eq_zero`,
   and `thm_3_1_quantum_amplification`.
2. **Demailly's inequality (`Corollary 3.2`, `cor:demailly`) and Chudnovsky's inequality**:
   `minimalSymbolicPow_projPointsIdeal_one`, `cor_3_2_demailly_inequality`, and
   `chudnovsky_inequality`.
3. **Intended-domain joint satisfiability and sharpness check**: the three non-collinear
   coordinate points `threeCoordPoints` in `ℙ²_ℂ` with `α(I₃) = 2`, `α(I₃^{(2)}) = 3`,
   `α̂(I₃) = 3 / 2`, and `threeCoordPoints_demailly_witness`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial
open scoped Topology

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Quantum Constraint-Operator Formulation of Amplification -/

/-- If `(fatPointIdeal P m)_d = 0` for `P_i = [ψ_i]` and `1 ≤ m_i`, then the constraint operator
`H_{d,m}` has trivial kernel (no dark states in sector `d`). -/
theorem ker_constraintOp_eq_bot_of_deg_eq_zero {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hvanish : ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d, f ∈ fatPointIdeal P m → f = 0) :
    LinearMap.ker (constraintOp n d ψ m) = ⊥ := by
  rw [← darkSubspace_def, darkSubspace_eq_orthogonal_iSup_jet n d ψ m hm,
    Submodule.orthogonal_eq_bot_iff]
  exact (fatPointIdeal_deg_eq_zero_iff_jet_eq_top hψ hP hm).mp hvanish

/-- If `(fatPointIdeal P m)_d = 0` for `P_i = [ψ_i]` and `1 ≤ m_i`, then the normalized
constraint density operator `ρ_{d,m}` has trivial kernel. -/
theorem ker_constraintDensityOp_eq_bot_of_deg_eq_zero {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hvanish : ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d, f ∈ fatPointIdeal P m → f = 0) :
    LinearMap.ker (constraintDensityOp n d ψ m) = ⊥ := by
  have : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have hX : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ d ∈
        homogeneousSubmodule (Fin (n + 1)) ℂ d :=
      (mem_homogeneousSubmodule d _).mpr
        (by simpa only [one_mul] using (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow d)
    have hXmem : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ d ∈
        fatPointIdeal P m :=
      mem_fatPointIdeal_iff.mpr fun i ↦ isEmptyElim i
    exact pow_ne_zero d (X_ne_zero 0) (hvanish _ hX hXmem)
  have hH : constraintOp n d ψ m ≠ 0 := constraintOp_ne_zero_of_forall hm hψ
  rw [ker_constraintDensityOp hH, darkSubspace_def]
  exact ker_constraintOp_eq_bot_of_deg_eq_zero hψ hP hm hvanish

/-- **Quantum constraint-operator amplification**: for `1 ≤ n`, nonempty finite `P_i ∈ ℙ^n(ℂ)`,
and positive multiplicities `u_i ≥ 1`, let `ψ_i` be the normalized representative of `P_i`,
`a = α(F_u)`, and `A = a - 1`. Then the source constraint operators `H_{A,u}` and `ρ_{A,u}` have
trivial kernel, and there exists a prime `p` such that for all `q = p^e` and all
`v_i ≥ max(1, q u_i + (n - 1)(q - 1))`, with `D_q = q A + n(q - 1)`, both `H_{D_q, v}` and
`ρ_{D_q, v}` have trivial kernel and `α(F_v) ≥ q a + (n - 1)(q - 1)`. -/
theorem thm_3_1_quantum_amplification {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    let ψ : ι → OneParticleSpace n := fun i ↦ unitRepOfProj (P i)
    let a := initialDegree (fatPointIdeal P u)
    let A := a - 1
    LinearMap.ker (constraintOp n A ψ u) = ⊥ ∧
      LinearMap.ker (constraintDensityOp n A ψ u) = ⊥ ∧
      ∃ p : ℕ, p.Prime ∧ ∀ (e : ℕ) (v : ι → ℕ),
        (∀ i, 1 ≤ v i) →
        (∀ i, p ^ e * u i + (n - 1) * (p ^ e - 1) ≤ v i) →
        let q := p ^ e
        let D_q := q * A + n * (q - 1)
        LinearMap.ker (constraintOp n D_q ψ v) = ⊥ ∧
          LinearMap.ker (constraintDensityOp n D_q ψ v) = ⊥ ∧
          q * a + (n - 1) * (q - 1) ≤ initialDegree (fatPointIdeal P v) := by
  intro ψ a A
  have hψ : ∀ i, (ψ i).ofLp ≠ 0 := fun i ↦ unitRepOfProj_ofLp_ne_zero (P i)
  have hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i :=
    fun i ↦ mk_unitRepOfProj_eq (P i)
  have hsrc_vanish := fatPointIdeal_deg_sub_one_eq_zero hn P hu
  have hsrc_op : LinearMap.ker (constraintOp n A ψ u) = ⊥ :=
    ker_constraintOp_eq_bot_of_deg_eq_zero hψ hP hu hsrc_vanish
  have hsrc_dens : LinearMap.ker (constraintDensityOp n A ψ u) = ⊥ :=
    ker_constraintDensityOp_eq_bot_of_deg_eq_zero hψ hP hu hsrc_vanish
  obtain ⟨p, hp, hamp⟩ := thm_3_1_bosonic_amplification hn P hu
  refine ⟨hsrc_op, hsrc_dens, p, hp, fun e v hv hv_bound ↦ ?_⟩
  obtain ⟨hinit, hvanish⟩ := hamp e v hv hv_bound
  exact ⟨ker_constraintOp_eq_bot_of_deg_eq_zero hψ hP hv hvanish,
    ker_constraintDensityOp_eq_bot_of_deg_eq_zero hψ hP hv hvanish, hinit⟩

/-! ### 2. Demailly's Inequality and Chudnovsky's Inequality -/

/-- For any set `Z ⊆ ℙ^n(K)` over a field `K`, the first minimal symbolic power of `I(Z)` equals
`I(Z)` itself: `I(Z)^{(1)} = I(Z)`. -/
theorem minimalSymbolicPow_projPointsIdeal_one {K : Type*} [Field K] {n : ℕ}
    (Z : Set (Projectivization K (Fin (n + 1) → K))) :
    ((projPointsIdeal Z).toIdeal).minimalSymbolicPow 1 = (projPointsIdeal Z).toIdeal := by
  rw [Ideal.minimalSymbolicPow_one_eq_radical, (isRadical_projPointsIdeal Z).radical]

/-- **Demailly's inequality**: for `1 ≤ n`, `1 ≤ m`, and a nonempty finite set `Z ⊆ ℙ^n(ℂ)` with
defining ideal `I = I(Z)`, `(α(I^{(m)}) + n - 1) / (m + n - 1) ≤ α̂(I)`. -/
theorem cor_3_2_demailly_inequality {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let I := (projPointsIdeal (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal
    ((initialDegree (I.minimalSymbolicPow m) : ℝ) + (n : ℝ) - 1) / ((m : ℝ) + (n : ℝ) - 1) ≤
      waldschmidtConstant I := by
  intro I
  have : Nonempty Z := hZ.coe_sort
  let P : Z → Projectivization ℂ (Fin (n + 1) → ℂ) := Subtype.val
  let a : ℕ := initialDegree (I.minimalSymbolicPow m)
  have ha_eq : a = initialDegree (fatPointIdeal P (fun _ ↦ m)) := by
    dsimp only [a, I]
    rw [minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal n m Z]
  obtain ⟨p, hp, hamp⟩ := thm_3_1_bosonic_amplification hn P (fun _ ↦ hm)
  let v : ℕ → ℕ := fun e ↦ p ^ e * m + (n - 1) * (p ^ e - 1)
  have hq_pos : ∀ e : ℕ, 1 ≤ p ^ e := fun e ↦ Nat.one_le_pow e p hp.pos
  have hv_pos : ∀ e : ℕ, 1 ≤ v e := fun e ↦ by
    have hqm : 1 ≤ p ^ e * m := by simpa only [one_mul] using Nat.mul_le_mul (hq_pos e) hm
    exact le_trans hqm (Nat.le_add_right _ _)
  have hv_atTop : Filter.Tendsto v Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun e ↦ ?_) Filter.tendsto_id
    have hpow : e ≤ p ^ e := (Nat.lt_pow_self hp.one_lt).le
    have hmul : p ^ e ≤ p ^ e * m := Nat.le_mul_of_pos_right (p ^ e) hm
    exact le_trans hpow (le_trans hmul (Nat.le_add_right _ _))
  have h_waldschmidt :
      Filter.Tendsto
        (fun e : ℕ ↦ (initialDegree (I.minimalSymbolicPow (v e)) : ℝ) / (v e : ℝ))
        Filter.atTop (nhds (waldschmidtConstant I)) :=
    (tendsto_div_waldschmidtConstant hn Z).comp hv_atTop
  have h_le : ∀ e : ℕ,
      (((a : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) /
          (((m : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) ≤
        (initialDegree (I.minimalSymbolicPow (v e)) : ℝ) / (v e : ℝ) := by
    intro e
    have hp_real_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq_real_pos : (0 : ℝ) < (p : ℝ) ^ e := by positivity
    have hv_real_pos : (0 : ℝ) < (v e : ℝ) := by exact_mod_cast hv_pos e
    have h_ratio_eq :
        (((a : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) /
            (((m : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) =
          ((p ^ e * a + (n - 1) * (p ^ e - 1) : ℕ) : ℝ) / (v e : ℝ) := by
      have hnum : ((p ^ e * a + (n - 1) * (p ^ e - 1) : ℕ) : ℝ) =
          (p : ℝ) ^ e * (((a : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
          Nat.cast_sub (hq_pos e), Nat.cast_pow, Nat.cast_one]
        field_simp [hq_real_pos.ne']
        ring
      have hden : (v e : ℝ) =
          (p : ℝ) ^ e * (((m : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹) := by
        dsimp only [v]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
          Nat.cast_sub (hq_pos e), Nat.cast_pow, Nat.cast_one]
        field_simp [hq_real_pos.ne']
        ring
      rw [hnum, hden, mul_div_mul_left _ _ hq_real_pos.ne']
    rw [h_ratio_eq]
    have hnat :
        p ^ e * a + (n - 1) * (p ^ e - 1) ≤ initialDegree (I.minimalSymbolicPow (v e)) := by
      have hamp_e := (hamp e (fun _ ↦ v e) (fun _ ↦ hv_pos e) (fun _ ↦ le_rfl)).1
      rw [← ha_eq] at hamp_e
      dsimp only [I]
      rwa [minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal n (v e) Z]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) hv_real_pos.le
  have h_inv_tendsto :
      Filter.Tendsto (fun e : ℕ ↦ ((p : ℝ) ^ e)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt))
  have h_num_tendsto :
      Filter.Tendsto
        (fun e : ℕ ↦ ((a : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹)
        Filter.atTop (nhds ((a : ℝ) + (n : ℝ) - 1)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_tendsto)
  have h_den_tendsto :
      Filter.Tendsto
        (fun e : ℕ ↦ ((m : ℝ) + (n : ℝ) - 1) - ((n : ℝ) - 1) * ((p : ℝ) ^ e)⁻¹)
        Filter.atTop (nhds ((m : ℝ) + (n : ℝ) - 1)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_tendsto)
  have h_den_ne : ((m : ℝ) + (n : ℝ) - 1) ≠ 0 := by
    have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact le_of_tendsto_of_tendsto (h_num_tendsto.div h_den_tendsto h_den_ne)
    h_waldschmidt (Filter.Eventually.of_forall h_le)

/-- **Chudnovsky's inequality** (`m = 1` specialization): for `1 ≤ n` and a nonempty finite set
`Z ⊆ ℙ^n(ℂ)` with defining ideal `I = I(Z)`, `(α(I) + n - 1) / n ≤ α̂(I)`. -/
theorem chudnovsky_inequality {n : ℕ} (hn : 1 ≤ n)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let I := (projPointsIdeal (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal
    ((initialDegree I : ℝ) + (n : ℝ) - 1) / (n : ℝ) ≤ waldschmidtConstant I := by
  intro I
  have h := cor_3_2_demailly_inequality hn (le_refl 1) hZ
  dsimp only at h
  rw [minimalSymbolicPow_projPointsIdeal_one, Nat.cast_one] at h
  rwa [show (1 : ℝ) + (n : ℝ) - 1 = (n : ℝ) by ring] at h

/-! ### 3. Intended-Domain Joint Satisfiability and Sharpness Check (`3` Points in `ℙ²_ℂ`) -/

/-- Standard coordinate point `[e_i] ∈ ℙ²(ℂ)` for `i : Fin 3`. -/
noncomputable def coordPoint (i : Fin 3) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (Pi.single i (1 : ℂ)) (Function.ne_iff.mpr ⟨i, by simp⟩)

/-- Definitional expansion of `coordPoint i`. -/
theorem coordPoint_def (i : Fin 3) :
    coordPoint i =
      Projectivization.mk ℂ (Pi.single i (1 : ℂ)) (Function.ne_iff.mpr ⟨i, by simp⟩) :=
  (rfl)

/-- Distinct indices yield distinct coordinate points in `ℙ²(ℂ)`. -/
theorem coordPoint_injective : Function.Injective coordPoint := by
  intro i j hij
  rw [coordPoint_def, coordPoint_def, Projectivization.mk_eq_mk_iff'] at hij
  obtain ⟨c, hc⟩ := hij
  have hci := congrFun hc i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hci
  by_contra hne
  simp [Pi.single_eq_of_ne hne] at hci

/-- The three non-collinear coordinate points `{[1:0:0], [0:1:0], [0:0:1]}` in `ℙ²(ℂ)`. -/
noncomputable def threeCoordPoints : Finset (Projectivization ℂ (Fin 3 → ℂ)) :=
  Finset.univ.map ⟨coordPoint, coordPoint_injective⟩

/-- Definitional expansion of `threeCoordPoints`. -/
theorem threeCoordPoints_def :
    threeCoordPoints = Finset.univ.map ⟨coordPoint, coordPoint_injective⟩ := (rfl)

/-- `threeCoordPoints` agrees with `Finset.univ.image coordPoint` for any `DecidableEq`. -/
theorem threeCoordPoints_eq_image (dec : DecidableEq (Projectivization ℂ (Fin 3 → ℂ))) :
    threeCoordPoints = @Finset.image _ _ dec coordPoint Finset.univ := by
  let _ := dec
  rw [threeCoordPoints_def, Finset.map_eq_image]; rfl

/-- Membership criterion for `threeCoordPoints`. -/
@[simp, grind =]
theorem mem_threeCoordPoints_iff (P : Projectivization ℂ (Fin 3 → ℂ)) :
    P ∈ threeCoordPoints ↔ ∃ i : Fin 3, coordPoint i = P := by
  simp [threeCoordPoints_def]

/-- `threeCoordPoints` has cardinality `3`. -/
theorem card_threeCoordPoints : threeCoordPoints.card = 3 := by
  rw [threeCoordPoints_def, Finset.card_map, Finset.card_fin]

/-- `threeCoordPoints` is nonempty. -/
theorem threeCoordPoints_nonempty : threeCoordPoints.Nonempty :=
  ⟨coordPoint 0, (mem_threeCoordPoints_iff _).mpr ⟨0, rfl⟩⟩

private def offCoordDeg {m : ℕ} (i : Fin m) (α : Fin m →₀ ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, α j

private lemma offCoordDeg_add {m : ℕ} (i : Fin m) (α β : Fin m →₀ ℕ) :
    offCoordDeg i (α + β) = offCoordDeg i α + offCoordDeg i β := by
  simp [offCoordDeg, Finset.sum_add_distrib]

private lemma degree_eq_apply_add_offCoordDeg {m : ℕ} (i : Fin m) (α : Fin m →₀ ℕ) :
    α.degree = α i + offCoordDeg i α := by
  rw [Finsupp.degree_eq_sum, offCoordDeg,
    Finset.add_sum_erase Finset.univ (fun j ↦ α j) (Finset.mem_univ i)]

private lemma eval_single_coord_monomial {m : ℕ} (i : Fin m) (α : Fin m →₀ ℕ) (c : ℂ) :
    eval (Pi.single i (1 : ℂ)) (monomial α c) =
      if offCoordDeg i α = 0 then c else 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : ∏ j : Fin m, (Pi.single i (1 : ℂ) : Fin m → ℂ) j ^ α j =
      (Pi.single i (1 : ℂ) : Fin m → ℂ) i ^ α i *
        ∏ j ∈ Finset.univ.erase i, (Pi.single i (1 : ℂ) : Fin m → ℂ) j ^ α j :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hprod, Pi.single_eq_same, one_pow, one_mul]
  by_cases h : offCoordDeg i α = 0
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    have hall : ∀ j ∈ Finset.univ.erase i, α j = 0 :=
      fun j hj ↦ (Finset.sum_eq_zero_iff.mp h) j hj
    rw [Finset.prod_eq_one fun j hj ↦ by rw [hall j hj, pow_zero], mul_one]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    obtain ⟨j, hj, hj0⟩ : ∃ j ∈ Finset.univ.erase i, α j ≠ 0 := by
      by_contra! hall; exact h (Finset.sum_eq_zero hall)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Finset.prod_eq_zero hj (by rw [Pi.single_eq_of_ne hji, zero_pow hj0]), mul_zero]

private lemma mem_projPointIdeal_coordPoint_support (i : Fin 3)
    {g : MvPolynomial (Fin 3) ℂ} (hg : g ∈ (projPointIdeal (coordPoint i)).toIdeal) :
    ∀ α ∈ g.support, 1 ≤ offCoordDeg i α := by
  intro α hα
  by_contra! hlt
  have h0 : offCoordDeg i α = 0 := by omega
  have hev : eval (Pi.single i (1 : ℂ)) (homogeneousComponent α.degree g) = 0 :=
    (eval_homogeneousComponent_eq_zero_iff_of_mk_eq
      (Function.ne_iff.mpr ⟨i, by simp⟩) (coordPoint_def i).symm α.degree g).mp
      (mem_projPointIdeal_iff.mp (HomogeneousIdeal.mem_iff.mp hg) α.degree)
  rw [homogeneousComponent_apply, map_sum] at hev
  have hsum : ∑ β ∈ g.support with β.degree = α.degree,
      eval (Pi.single i (1 : ℂ)) (monomial β (g.coeff β)) = g.coeff α := by
    rw [Finset.sum_eq_single α]
    · simp [eval_single_coord_monomial, h0]
    · intro β hβ hβα
      have hβdeg : β.degree = α.degree := (Finset.mem_filter.mp hβ).2
      have hβ0 : offCoordDeg i β ≠ 0 := fun h0' ↦ hβα <| by
        ext j
        by_cases hji : j = i
        · subst hji
          have := degree_eq_apply_add_offCoordDeg j β
          have := degree_eq_apply_add_offCoordDeg j α
          omega
        · have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [(Finset.sum_eq_zero_iff.mp h0') j hj_mem,
            (Finset.sum_eq_zero_iff.mp h0) j hj_mem]
      simp [eval_single_coord_monomial, hβ0]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hα, rfl⟩))
  rw [hsum] at hev
  exact mem_support_iff.mp hα hev

private def offCoordIdeal (i : Fin 3) (r : ℕ) : Ideal (MvPolynomial (Fin 3) ℂ) where
  carrier := { f | ∀ α ∈ f.support, r ≤ offCoordDeg i α }
  add_mem' hf hg α hα := (Finset.mem_union.mp (support_add hα)).elim (hf α) (hg α)
  zero_mem' α hα := by simp at hα
  smul_mem' p {f} hf α hα := by
    rw [smul_eq_mul] at hα
    obtain ⟨_, _, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul p f hα)
    rw [← hadd, offCoordDeg_add]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (hf γ hγ)

private lemma pow_projPointIdeal_coordPoint_le (i : Fin 3) (r : ℕ) :
    (projPointIdeal (coordPoint i)).toIdeal ^ r ≤ offCoordIdeal i r := by
  induction r with
  | zero => rw [pow_zero, Ideal.one_eq_top]; intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    rw [pow_succ']
    refine Ideal.mul_le.mpr fun p hp q hq α hα ↦ ?_
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul p q hα)
    have hβ1 := mem_projPointIdeal_coordPoint_support i hp β hβ
    have hγk := ih hq γ hγ
    rw [← hadd, offCoordDeg_add]
    omega

private lemma X_mem_projPointIdeal_coordPoint {i j : Fin 3} (hji : j ≠ i) :
    (X j : MvPolynomial (Fin 3) ℂ) ∈ (projPointIdeal (coordPoint i)).toIdeal := by
  rw [HomogeneousIdeal.mem_iff,
    mem_projPointIdeal_iff_of_isHomogeneous (Function.ne_iff.mpr ⟨i, by simp⟩)
      (coordPoint_def i).symm (isHomogeneous_X ℂ j),
    eval_X, Pi.single_eq_of_ne hji]

/-- Every minimal symbolic power `I₃^{(r)}` of the three coordinate points in `ℙ²(ℂ)` satisfies
`3 * r ≤ 2 * α(I₃^{(r)})`. -/
theorem three_mul_le_two_mul_initialDegree_threeCoordPoints (r : ℕ) :
    3 * r ≤ 2 * initialDegree
      ((projPointsIdeal
          (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal.minimalSymbolicPow
        r) := by
  set I₃ := (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal
  have hne : ∃ d : ℕ, ∃ f ∈ I₃.minimalSymbolicPow r, f ≠ 0 ∧ f.IsHomogeneous d := by
    rw [show I₃.minimalSymbolicPow r =
        fatPointIdeal (fun P : threeCoordPoints ↦ P.1) (fun _ ↦ r) from
      minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal 2 r threeCoordPoints]
    exact exists_nonzero_homogeneous_mem_fatPointIdeal (by decide : 1 ≤ 2) _ _
  obtain ⟨f, hfI, hf0, hfhom⟩ := exists_mem_initialDegree hne
  obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hf0)
  have hαdeg : α 0 + α 1 + α 2 = initialDegree (I₃.minimalSymbolicPow r) := by
    have hd : (Finsupp.weight 1) α = initialDegree (I₃.minimalSymbolicPow r) :=
      hfhom (mem_support_iff.mp hα)
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum,
      Fin.sum_univ_three] at hd
    exact hd
  have hcoord : ∀ i : Fin 3, r ≤ offCoordDeg i α := fun i ↦ by
    have hpow : f ∈ (projPointIdeal (coordPoint i)).toIdeal ^ r := by
      have hf' := hfI
      rw [show I₃ = (projPointsIdeal
          (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal from rfl,
        minimalSymbolicPow_projPointsIdeal_eq_iInf_pow 2 r threeCoordPoints,
        Ideal.mem_iInf] at hf'
      exact Ideal.mem_iInf.mp (hf' (coordPoint i)) ((mem_threeCoordPoints_iff _).mpr ⟨i, rfl⟩)
    exact pow_projPointIdeal_coordPoint_le i r hpow α hα
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have hd0 := degree_eq_apply_add_offCoordDeg 0 α
  have hd1 := degree_eq_apply_add_offCoordDeg 1 α
  have hd2 := degree_eq_apply_add_offCoordDeg 2 α
  have hd_sum : α.degree = α 0 + α 1 + α 2 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  omega

/-- The defining ideal `I₃` of `threeCoordPoints` in `ℙ²(ℂ)` has initial degree `2`. -/
theorem initialDegree_threeCoordPoints :
    initialDegree
      (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal =
      2 := by
  set I₃ := (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal
  have hf_hom : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)
  have hf_ne : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
    mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hf_mem : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ) ∈ I₃ := by
    rw [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff]
    intro P hP
    obtain ⟨i, rfl⟩ := (mem_threeCoordPoints_iff P).mp hP
    fin_cases i
    · exact Ideal.mul_mem_left _ _
        (X_mem_projPointIdeal_coordPoint (by decide : (1 : Fin 3) ≠ 0))
    · exact Ideal.mul_mem_right _ _
        (X_mem_projPointIdeal_coordPoint (by decide : (0 : Fin 3) ≠ 1))
    · exact Ideal.mul_mem_right _ _
        (X_mem_projPointIdeal_coordPoint (by decide : (0 : Fin 3) ≠ 2))
  have hle : initialDegree I₃ ≤ 2 := initialDegree_le_of_mem hf_mem hf_ne hf_hom
  dsimp only [I₃] at hle ⊢
  have hge := three_mul_le_two_mul_initialDegree_threeCoordPoints 1
  rw [minimalSymbolicPow_projPointsIdeal_one] at hge
  omega

/-- The second symbolic power `I₃^{(2)}` of `threeCoordPoints` in `ℙ²(ℂ)` has initial
degree `3`. -/
theorem initialDegree_threeCoordPoints_sq :
    initialDegree
      ((projPointsIdeal
        (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal.minimalSymbolicPow 2) =
      3 := by
  set I₃ := (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal
  have hf_hom : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)
  have hf_ne : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)
  have hf_mem : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ∈ I₃.minimalSymbolicPow 2 := by
    dsimp only [I₃]
    rw [minimalSymbolicPow_projPointsIdeal_eq_iInf_pow 2 2 threeCoordPoints]
    refine Ideal.mem_iInf.mpr fun P ↦ Ideal.mem_iInf.mpr fun hP ↦ ?_
    obtain ⟨i, rfl⟩ := (mem_threeCoordPoints_iff P).mp hP
    fin_cases i
    · rw [mul_assoc, pow_two]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (X_mem_projPointIdeal_coordPoint (by decide : (1 : Fin 3) ≠ 0))
          (X_mem_projPointIdeal_coordPoint (by decide : (2 : Fin 3) ≠ 0)))
    · rw [mul_right_comm, pow_two]
      exact Ideal.mul_mem_right _ _
        (Ideal.mul_mem_mul (X_mem_projPointIdeal_coordPoint (by decide : (0 : Fin 3) ≠ 1))
          (X_mem_projPointIdeal_coordPoint (by decide : (2 : Fin 3) ≠ 1)))
    · rw [pow_two]
      exact Ideal.mul_mem_right _ _
        (Ideal.mul_mem_mul (X_mem_projPointIdeal_coordPoint (by decide : (0 : Fin 3) ≠ 2))
          (X_mem_projPointIdeal_coordPoint (by decide : (1 : Fin 3) ≠ 2)))
  have hle : initialDegree (I₃.minimalSymbolicPow 2) ≤ 3 :=
    initialDegree_le_of_mem hf_mem hf_ne hf_hom
  dsimp only [I₃] at hle ⊢
  have hge := three_mul_le_two_mul_initialDegree_threeCoordPoints 2
  omega

/-- The Waldschmidt constant of `threeCoordPoints` in `ℙ²(ℂ)` equals `3 / 2`. -/
theorem waldschmidtConstant_threeCoordPoints :
    waldschmidtConstant
      (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal =
      3 / 2 := by
  set I₃ := (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal
  have hle : waldschmidtConstant I₃ ≤ 3 / 2 := by
    have h2 := waldschmidtConstant_le_div I₃ (by decide : 1 ≤ 2)
    rwa [initialDegree_threeCoordPoints_sq, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  have hge : 3 / 2 ≤ waldschmidtConstant I₃ := by
    refine le_waldschmidtConstant fun r hr ↦ ?_
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hnat : (3 : ℝ) * r ≤ 2 * initialDegree (I₃.minimalSymbolicPow r) := by
      exact_mod_cast three_mul_le_two_mul_initialDegree_threeCoordPoints r
    rw [div_le_div_iff₀ (by norm_num) hr_pos]
    linarith
  exact le_antisymm hle hge

/-- Joint intended-domain witness on `threeCoordPoints` in `ℙ²(ℂ)`: verifies Demailly's inequality
at `m = 2` (`4 / 3 ≤ 3 / 2`), sharpness of Chudnovsky's inequality (`(2 + 2 - 1) / 2 = 3 / 2`),
and quantum no-dark-state amplification on `threeCoordPoints`. -/
theorem threeCoordPoints_demailly_witness :
    let I₃ :=
      (projPointsIdeal (threeCoordPoints : Set (Projectivization ℂ (Fin 3 → ℂ)))).toIdeal
    let ψ : threeCoordPoints → OneParticleSpace 2 := fun P ↦ unitRepOfProj P.1
    threeCoordPoints.card = 3 ∧
      ((initialDegree (I₃.minimalSymbolicPow 2) : ℝ) + 2 - 1) / (2 + 2 - 1) = 4 / 3 ∧
      (4 : ℝ) / 3 ≤ waldschmidtConstant I₃ ∧
      ((initialDegree I₃ : ℝ) + 2 - 1) / 2 = waldschmidtConstant I₃ ∧
      waldschmidtConstant I₃ = 3 / 2 ∧
      LinearMap.ker (constraintOp 2 2 ψ (fun _ ↦ 2)) = ⊥ ∧
      LinearMap.ker (constraintDensityOp 2 2 ψ (fun _ ↦ 2)) = ⊥ ∧
      ∃ p : ℕ, p.Prime ∧ ∀ e : ℕ,
        let q := p ^ e
        let D_q := q * 2 + 2 * (q - 1)
        let v : threeCoordPoints → ℕ := fun _ ↦ q * 2 + (q - 1)
        LinearMap.ker (constraintOp 2 D_q ψ v) = ⊥ ∧
          LinearMap.ker (constraintDensityOp 2 D_q ψ v) = ⊥ ∧
          q * 3 + (q - 1) ≤ initialDegree (fatPointIdeal (fun P : threeCoordPoints ↦ P.1) v) := by
  intro I₃ ψ
  have : Nonempty threeCoordPoints := threeCoordPoints_nonempty.coe_sort
  have hdem := cor_3_2_demailly_inequality (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    threeCoordPoints_nonempty
  dsimp only at hdem
  have hdem_lhs :
      ((initialDegree (I₃.minimalSymbolicPow 2) : ℝ) + 2 - 1) / (2 + 2 - 1) = 4 / 3 := by
    rw [initialDegree_threeCoordPoints_sq]; norm_num
  have hdem_bound : (4 : ℝ) / 3 ≤ waldschmidtConstant I₃ := by
    rw [← hdem_lhs]
    simpa only [Nat.cast_ofNat] using hdem
  have hchud := chudnovsky_inequality (by decide : 1 ≤ 2) threeCoordPoints_nonempty
  dsimp only at hchud
  have hchud_le : ((initialDegree I₃ : ℝ) + 2 - 1) / 2 ≤ waldschmidtConstant I₃ := by
    simpa only [Nat.cast_ofNat] using hchud
  have h_upper : waldschmidtConstant I₃ ≤ ((initialDegree I₃ : ℝ) + 2 - 1) / 2 := by
    have h2 := waldschmidtConstant_le_div I₃ (by decide : 1 ≤ 2)
    rw [initialDegree_threeCoordPoints_sq] at h2
    rw [initialDegree_threeCoordPoints]
    linarith
  have hchud_eq : ((initialDegree I₃ : ℝ) + 2 - 1) / 2 = waldschmidtConstant I₃ :=
    le_antisymm hchud_le h_upper
  have ha3 : initialDegree (fatPointIdeal (fun P : threeCoordPoints ↦ P.1) (fun _ ↦ 2)) = 3 := by
    rw [← minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal 2 2 threeCoordPoints]
    exact initialDegree_threeCoordPoints_sq
  have hamp := thm_3_1_quantum_amplification (by decide : 1 ≤ 2)
    (fun P : threeCoordPoints ↦ P.1) (u := fun _ ↦ 2) (fun _ ↦ by decide)
  dsimp only at hamp
  rw [ha3] at hamp
  obtain ⟨hsrc_op, hsrc_dens, p, hp, hstep⟩ := hamp
  refine ⟨card_threeCoordPoints, hdem_lhs, hdem_bound, hchud_eq,
    waldschmidtConstant_threeCoordPoints, hsrc_op, hsrc_dens, p, hp, fun e ↦ ?_⟩
  let q := p ^ e
  let v : threeCoordPoints → ℕ := fun _ ↦ q * 2 + (q - 1)
  have hv_pos : ∀ i : threeCoordPoints, 1 ≤ v i := fun _ ↦ by
    have hq1 : 1 ≤ q := Nat.one_le_pow e p hp.pos
    dsimp only [v]
    omega
  have hv_bound : ∀ i : threeCoordPoints, q * 2 + (2 - 1) * (q - 1) ≤ v i := fun _ ↦ by
    dsimp only [v]; omega
  obtain ⟨hk_op, hk_dens, hinit⟩ := hstep e v hv_pos hv_bound
  rw [show 2 - 1 = 1 from rfl, one_mul] at hinit
  exact ⟨hk_op, hk_dens, hinit⟩

end Papers.arxiv_2609_05866
