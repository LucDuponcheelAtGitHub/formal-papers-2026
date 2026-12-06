module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "On the Natural
   Density of Monic Integer Polynomials with Roots in a Fixed Number Field", arXiv:2605.21513,
   https://arxiv.org/abs/2605.21513. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21513.IrreducibleBounds

/-!
# Main Theorem, Convergence Rates, Witnesses, and Errata Counterexample

This module completes the formalization of Amirali Fatehizadeh, *"On the Natural Density of Monic
Integer Polynomials with Roots in a Fixed Number Field"* (`arXiv:2605.21513`):

* **Corollary 4.1 (Asymptotic Convergence Rate, Section 4, p. 6, ll. 253–255)**:
  * `isLittleO_ncard_irrPolys_of_two_lt`: for $n > 2$, $\#\mathrm{irr}_n(H) = o(H^{n-1})$.
  * `isBigO_densityRatio_two`: for $n = 2$, $\#M_K(H) / \#\mathcal{B}_2(H) = O(H^{-1} \log H)$.
  * `isBigO_densityRatio_of_two_lt`: for $n > 2$, $\#M_K(H) / \#\mathcal{B}_n(H) = O(H^{-1})$.
* **Theorem 3.1 (`thm:main`, Section 3, pp. 5–6, ll. 181–246)**:
  * `tendsto_densityRatio_polysWithRootIn_zero`: $\#M_K(H) / \#\mathcal{B}_n(H) \to 0$ as
    $H \to \infty$ for any number field $K$ and degree $n \ge 2$.
  * `upperNaturalDensity_polysWithRootIn_eq_zero`:
    $\overline{d}(\mathrm{polysWithRootIn}\, K\, n) = 0$.
  * `hasNaturalDensity_polysWithRootIn_zero`: `HasNaturalDensity n (polysWithRootIn K n) 0`.
* **Joint Non-Vacuity Witnesses**:
  * `main_theorems_rat_witness`: joint instantiation of Theorem 3.1 and Corollaries 4.1–4.2 on
    $K = \mathbb{Q}$.
  * `main_theorems_quadratic_witness`: joint instantiation of Theorem 3.1 and Corollaries
    4.1–4.3 on $K = \mathbb{Q}(i)$ (`ℚ⟮Complex.I⟯`), where $\mathrm{Sub}_2(K) \ne \emptyset$ and
    both `redPolys K 2 1` and `irrPolys K 2 1` are non-empty.
* **Remark 3.2 Counterexample (`README.md#formalization-notes`)**:
  * `remark_three_two_counterexample`: for $K = \mathbb{Q}(i)$ ($D = 2$) and $n = 4$ (so
    $D < n - 1$), neither `#(redPolys K 4 H)` nor `redExplicitBound 4 2 H` is $O(H^{n - D})$,
    refuting the unqualified $O(H^{n-D})$ remark at Section 3, Remark 3.2, p. 6, l. 250 (repaired
    for the single degree-$D$ summand under $2D < n$ in `isBigO_redDegreeSum_of_two_mul_lt`).
-/

public section

namespace Papers.arxiv_2605_21513

open Asymptotics Filter IntermediateField NumberField Polynomial Set
open scoped BigOperators Real Topology

/-! ### Corollary 4.1: Negligibility of Irreducibles for $n \ge 3$ and Convergence Rates -/

/-- **Corollary 4.1 (Part 1: Negligibility of Irreducible Polynomials for $n \ge 3$)**
(Section 4, p. 6, ll. 253–254):
For $n > 2$, the irreducible component satisfies $\#\mathrm{irr}_n(H) = o(H^{n-1})$ as
$H \to \infty$, and is therefore asymptotically negligible compared to the reducible component
bound $O(H^{n-1})$. -/
theorem isLittleO_ncard_irrPolys_of_two_lt (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 < n) :
    (fun H : ℕ => ((irrPolys K n H).ncard : ℝ)) =o[atTop]
      fun H : ℕ => (H : ℝ) ^ (n - 1) := by
  have hn2 : 2 ≤ n := by omega
  have hbig := isBigO_ncard_irrPolys K hn2
  have hs_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    have : 1 ≤ n - 2 := by omega
    positivity
  have hlog_little_real :=
    isLittleO_log_rpow_rpow_atTop ((n - 1 : ℕ) : ℝ) hs_pos
  have hlog_little_nat :
      (fun H : ℕ => (Real.log (H : ℝ)) ^ (n - 1)) =o[atTop]
        fun H : ℕ => (H : ℝ) ^ (n - 2) := by
    have hcomp := hlog_little_real.comp_tendsto tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with H hH
      dsimp
      have hlog_nonneg : 0 ≤ Real.log (H : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hH)
      exact Real.rpow_natCast (Real.log (H : ℝ)) (n - 1)
    · filter_upwards [eventually_ge_atTop 1] with H _
      dsimp
      exact Real.rpow_natCast (H : ℝ) (n - 2)
  have hmul_little :
      (fun H : ℕ => (H : ℝ) * (Real.log (H : ℝ)) ^ (n - 1)) =o[atTop]
        fun H : ℕ => (H : ℝ) ^ (n - 1) := by
    have h1 := (isBigO_refl (fun H : ℕ => (H : ℝ)) atTop).mul_isLittleO hlog_little_nat
    refine h1.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with H _
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  exact hbig.trans_isLittleO hmul_little

/-- **Corollary 4.1 (Part 2: Vanishing Rate $O(H^{-1} \log H)$ for $n = 2$)**
(Section 4, p. 6, ll. 254–255):
For degree $n = 2$, the finite-box density ratio $\#M_K(H) / \#\mathcal{B}_2(H)$ satisfies
$$\frac{\#M_K(H)}{\#\mathcal{B}_2(H)} = O\bigl(H^{-1} \log H\bigr) \quad \text{as } H \to \infty.$$
-/
theorem isBigO_densityRatio_two (K : Type*) [Field K] [NumberField K] :
    (fun H : ℕ => densityRatio 2 (polysWithRootIn K 2) H) =O[atTop]
      fun H : ℕ => (H : ℝ)⁻¹ * Real.log (H : ℝ) := by
  have hred := isBigO_ncard_redPolys_two K
  have hirr : (fun H : ℕ => ((irrPolys K 2 H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) * Real.log (H : ℝ) := by
    simpa using isBigO_ncard_irrPolys K (by decide : 2 ≤ 2)
  have hsum : (fun H : ℕ => ((targetPolys K 2 H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) * Real.log (H : ℝ) := by
    refine (hred.add hirr).congr' ?_ EventuallyEq.rfl
    filter_upwards with H
    rw [ncard_targetPolys_eq_add, Nat.cast_add]
  obtain ⟨c, hc_pos, hc⟩ := hsum.exists_pos
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_ge_atTop 2, hc.bound] with H hH hbound
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_nonneg : 0 ≤ Real.log (H : ℝ) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      exact this)
  rw [Real.norm_of_nonneg (densityRatio_nonneg 2 (polysWithRootIn K 2) H),
    Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hbound
  rw [densityRatio_def, ← targetPolys_def, ncard_paramBox]
  have hden : (H : ℝ) ^ 2 ≤ (((2 * H + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hH_pos.le (by linarith) 2
  calc ((targetPolys K 2 H).ncard : ℝ) / (((2 * H + 1) ^ 2 : ℕ) : ℝ)
      ≤ (c * ((H : ℝ) * Real.log (H : ℝ))) / (H : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) hbound (by positivity) hden
    _ = c * ((H : ℝ)⁻¹ * Real.log (H : ℝ)) := by
        rw [sq]
        field_simp [hH_pos.ne']

/-- **Corollary 4.1 (Part 3: Vanishing Rate $O(H^{-1})$ for $n \ge 3$)**
(Section 4, p. 6, ll. 254–255):
For degree $n > 2$, the finite-box density ratio $\#M_K(H) / \#\mathcal{B}_n(H)$ satisfies
$$\frac{\#M_K(H)}{\#\mathcal{B}_n(H)} = O\bigl(H^{-1}\bigr) \quad \text{as } H \to \infty.$$ -/
theorem isBigO_densityRatio_of_two_lt (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 < n) :
    (fun H : ℕ => densityRatio n (polysWithRootIn K n) H) =O[atTop]
      fun H : ℕ => (H : ℝ)⁻¹ := by
  have hred := isBigO_ncard_redPolys_of_two_lt K hn
  have hirr := (isLittleO_ncard_irrPolys_of_two_lt K hn).isBigO
  have hsum : (fun H : ℕ => ((targetPolys K n H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) ^ (n - 1) := by
    refine (hred.add hirr).congr' ?_ EventuallyEq.rfl
    filter_upwards with H
    rw [ncard_targetPolys_eq_add, Nat.cast_add]
  obtain ⟨c, hc_pos, hc⟩ := hsum.exists_pos
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_ge_atTop 1, hc.bound] with H hH hbound
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  rw [Real.norm_of_nonneg (densityRatio_nonneg n (polysWithRootIn K n) H),
    Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hbound
  rw [densityRatio_def, ← targetPolys_def, ncard_paramBox]
  have hden : (H : ℝ) ^ n ≤ (((2 * H + 1) ^ n : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hH_pos.le (by linarith) n
  have hpow_split : (H : ℝ) ^ n = (H : ℝ) ^ (n - 1) * (H : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc ((targetPolys K n H).ncard : ℝ) / (((2 * H + 1) ^ n : ℕ) : ℝ)
      ≤ (c * (H : ℝ) ^ (n - 1)) / (H : ℝ) ^ n :=
        div_le_div₀ (by positivity) hbound (by positivity) hden
    _ = c * (H : ℝ)⁻¹ := by
        rw [hpow_split]
        have hpow_ne : (H : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hH_pos.ne'
        field_simp [hH_pos.ne', hpow_ne]

/-! ### Theorem 3.1 (`thm:main`): Zero Natural Density of Polynomials with Roots in $K$ -/

/-- For any fixed number field $K$ and degree $n \ge 2$, the finite-box density ratio
$\#M_K(H) / \#\mathcal{B}_n(H)$ converges to $0$ as $H \to \infty$
(Section 3, Theorem 3.1, p. 6, ll. 241–246). -/
theorem tendsto_densityRatio_polysWithRootIn_zero (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun H : ℕ => densityRatio n (polysWithRootIn K n) H) atTop (𝓝 0) := by
  have hinv_tendsto : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hlog_tendsto : Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * Real.log (H : ℝ)) atTop (𝓝 0) := by
      have h1 :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      refine h1.congr fun H => ?_
      dsimp
      rw [div_eq_inv_mul]
    exact (isBigO_densityRatio_two K).trans_tendsto hlog_tendsto
  · exact (isBigO_densityRatio_of_two_lt K hgt).trans_tendsto hinv_tendsto

/-- **Theorem 3.1 (`thm:main`, Upper Natural Density Formulation)** (Section 3, pp. 5–6,
ll. 181–246):
Let $K$ be a fixed number field and $n \ge 2$ be an integer. The upper natural density
$\overline{d}(M_K) = \limsup_{H \to \infty} \#M_K(H) / \#\mathcal{B}_n(H)$ of the set of monic
integer polynomials of degree $n$ having at least one root in $K$ is equal to zero. -/
theorem upperNaturalDensity_polysWithRootIn_eq_zero (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    upperNaturalDensity n (polysWithRootIn K n) = 0 :=
  upperNaturalDensity_eq_zero_of_tendsto_zero
    (tendsto_densityRatio_polysWithRootIn_zero K hn)

/-- **Theorem 3.1 (`thm:main`, Natural Density Formulation)** (Section 3, pp. 5–6,
ll. 181–246):
Let $K$ be a fixed number field and $n \ge 2$ be an integer. The natural density of the set of
monic integer polynomials of degree $n$ that have at least one root in $K$ exists and is equal
to zero. -/
theorem hasNaturalDensity_polysWithRootIn_zero (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    HasNaturalDensity n (polysWithRootIn K n) 0 :=
  hasNaturalDensity_zero_of_upperNaturalDensity_eq_zero
    (upperNaturalDensity_polysWithRootIn_eq_zero K hn)

/-! ### Joint Non-Vacuity Witnesses and Remark 3.2 Counterexample -/

private theorem irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hpoly : (X ^ 2 + 1 : ℚ[X]) = X ^ 2 - C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hdeg2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [hpoly]
    exact natDegree_X_pow_sub_C (n := 2) (a := (-1 : ℚ))
  have hne0 : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (0 : ℚ)) h0
    simp at h1
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have hdeg0 := natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := fun h => hne0 (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h => hne0 (by simp [hpq, h])
    have hdeg_add : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg2]
    have hpos_of_not_unit : ∀ {f : ℚ[X]}, f ≠ 0 → ¬ IsUnit f → 0 < f.natDegree := by
      intro f hf0 hfu
      refine Nat.pos_of_ne_zero fun h0 => hfu ?_
      rw [eq_C_of_natDegree_eq_zero h0]
      have hfc0 : f.coeff 0 ≠ 0 := fun hc =>
        hf0 (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
      exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hfc0)
    by_cases hpu : IsUnit p
    · exact Or.inl hpu
    · by_cases hqu : IsUnit q
      · exact Or.inr hqu
      · have hp_pos := hpos_of_not_unit hp0 hpu
        have hq_pos := hpos_of_not_unit hq0 hqu
        have hp1 : p.natDegree = 1 := by omega
        have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
          eq_X_add_C_of_natDegree_le_one hp1.le
        have hc1_ne : p.coeff 1 ≠ 0 := by
          rw [← hp1, ← leadingCoeff]
          exact leadingCoeff_ne_zero.mpr hp0
        let r : ℚ := -p.coeff 0 / p.coeff 1
        have hpr : p.eval r = 0 := by
          rw [hp_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]
          dsimp [r]
          rw [mul_div_cancel₀ _ hc1_ne]
          ring
        have hroot : (X ^ 2 + 1 : ℚ[X]).eval r = 0 := by
          rw [hpq, eval_mul, hpr, zero_mul]
        simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
        nlinarith [sq_nonneg r]

private theorem finrank_adjoin_I :
    Module.finrank ℚ (ℚ⟮Complex.I⟯) = 2 := by
  have hpoly : (X ^ 2 + 1 : ℚ[X]) = X ^ 2 - C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by
    rw [hpoly]
    exact monic_X_pow_sub_C (-1 : ℚ) (by decide)
  have hdeg2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [hpoly]
    exact natDegree_X_pow_sub_C (n := 2) (a := (-1 : ℚ))
  have haeval : aeval Complex.I (X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp [Complex.I_sq]
  have hint : IsIntegral ℚ Complex.I := ⟨X ^ 2 + 1, hmon, haeval⟩
  have hmin : minpoly ℚ Complex.I = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_rat haeval hmon).symm
  rw [IntermediateField.adjoin.finrank hint, hmin, hdeg2]

local instance instFiniteDimensionalAdjoinI : FiniteDimensional ℚ ℚ⟮Complex.I⟯ :=
  Module.finite_of_finrank_pos (by rw [finrank_adjoin_I]; decide)

local instance instNumberFieldAdjoinI : NumberField ℚ⟮Complex.I⟯ :=
  NumberField.mk

local instance instNumberFieldSubfieldMain {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) : NumberField F :=
  NumberField.mk

/-- Concrete joint non-vacuity witness instantiating the main theorem and corollaries on the
number field $K = \mathbb{Q}$ for degrees $n = 2$ and $n = 3$:
1. $(X^2 - 1 : \mathbb{Z}[X]) \in \mathrm{redPolys}\,\mathbb{Q}\,2\,1 \subseteq
   \mathrm{targetPolys}\,\mathbb{Q}\,2\,1$, so the target and reducible sets are genuinely
   non-empty (`0 < (targetPolys ℚ 2 1).ncard`);
2. $\mathrm{irrPolys}\,\mathbb{Q}\,2\,H = \emptyset$ for all $H$, while Corollary 4.2 bounds
   $(\mathrm{redPolys}\,\mathbb{Q}\,2\,1).\mathrm{ncard} \le \mathrm{redExplicitBound}\,2\,1\,1$;
3. Both `HasNaturalDensity 2 (polysWithRootIn ℚ 2) 0` and
   `HasNaturalDensity 3 (polysWithRootIn ℚ 3) 0` hold, with respective convergence rates
   $O(H^{-1} \log H)$ and $O(H^{-1})$. -/
theorem main_theorems_rat_witness :
    (X ^ 2 - 1 : ℤ[X]) ∈ redPolys ℚ 2 1 ∧
      0 < (targetPolys ℚ 2 1).ncard ∧
      irrPolys ℚ 2 1 = ∅ ∧
      (redPolys ℚ 2 1).ncard ≤ redExplicitBound 2 (Module.finrank ℚ ℚ) 1 ∧
      HasNaturalDensity 2 (polysWithRootIn ℚ 2) 0 ∧
      HasNaturalDensity 3 (polysWithRootIn ℚ 3) 0 ∧
      ((fun H : ℕ => densityRatio 2 (polysWithRootIn ℚ 2) H) =O[atTop]
        fun H : ℕ => (H : ℝ)⁻¹ * Real.log (H : ℝ)) ∧
      ((fun H : ℕ => densityRatio 3 (polysWithRootIn ℚ 3) H) =O[atTop]
        fun H : ℕ => (H : ℝ)⁻¹) := by
  have hXC1 : (X ^ 2 - 1 : ℤ[X]) = X ^ 2 - C 1 := by simp
  have hP_mon : (X ^ 2 - 1 : ℤ[X]).Monic := by
    rw [hXC1]
    exact Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hP_deg : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
    rw [hXC1]
    exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℤ))
  have hP_in_mon : (X ^ 2 - 1 : ℤ[X]) ∈ monicIntPolys 2 :=
    mem_monicIntPolys.mpr ⟨hP_mon, hP_deg⟩
  have hP_norm : coeffVecSupNorm 2 (X ^ 2 - 1 : ℤ[X]) ≤ 1 := by
    rw [coeffVecSupNorm_le_iff]
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [hXC1, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h => False.elim (by omega), Polynomial.coeff_C_zero]
      decide
    · rw [hXC1, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h => False.elim (by omega),
        Polynomial.coeff_C_of_ne_zero (by decide)]
      decide
  have hP_box : (X ^ 2 - 1 : ℤ[X]) ∈ paramBox 2 1 :=
    mem_paramBox.mpr ⟨hP_in_mon, hP_norm⟩
  have hP_root : (X ^ 2 - 1 : ℤ[X]) ∈ polysWithRootIn ℚ 2 := by
    rw [mem_polysWithRootIn]
    refine ⟨hP_in_mon, 1, ?_⟩
    simp
  have hP_target : (X ^ 2 - 1 : ℤ[X]) ∈ targetPolys ℚ 2 1 :=
    mem_targetPolys.mpr ⟨hP_root, hP_box⟩
  have hhirr_empty : irrPolys ℚ 2 1 = ∅ :=
    irrPolys_eq_empty_of_finrank_lt (by rw [Module.finrank_self]; decide) 1
  have hP_red : (X ^ 2 - 1 : ℤ[X]) ∈ redPolys ℚ 2 1 := by
    have hu := targetPolys_eq_redPolys_union_irrPolys ℚ 2 1
    rw [hhirr_empty, Set.union_empty] at hu
    rwa [← hu]
  have htarget_pos : 0 < (targetPolys ℚ 2 1).ncard :=
    Set.ncard_pos (finite_targetPolys ℚ 2 1) |>.mpr ⟨X ^ 2 - 1, hP_target⟩
  exact ⟨hP_red, htarget_pos, hhirr_empty,
    ncard_redPolys_le_explicit ℚ (by decide) (by decide),
    hasNaturalDensity_polysWithRootIn_zero ℚ (by decide),
    hasNaturalDensity_polysWithRootIn_zero ℚ (by decide),
    isBigO_densityRatio_two ℚ,
    isBigO_densityRatio_of_two_lt ℚ (by decide)⟩

/-- Concrete joint non-vacuity witness on the quadratic number field $K = \mathbb{Q}(i)$
(`ℚ⟮Complex.I⟯`), verifying that $\mathrm{Sub}_2(K) \neq \emptyset$, both
$(X^2 + 1) \in \mathrm{irrPolys}\, K\, 2\, 1$ and $(X^2 - 1) \in \mathrm{redPolys}\, K\, 2\, 1$
are inhabited, and Theorem 3.1 together with Corollaries 4.1, 4.2, and 4.3 hold jointly. -/
theorem main_theorems_quadratic_witness :
    let K := ℚ⟮Complex.I⟯
    Module.finrank ℚ K = 2 ∧
      (subfieldsOfDeg K 2).Nonempty ∧
      (X ^ 2 + 1 : ℤ[X]) ∈ irrPolys K 2 1 ∧
      0 < (irrPolys K 2 1).ncard ∧
      (X ^ 2 - 1 : ℤ[X]) ∈ redPolys K 2 1 ∧
      0 < (redPolys K 2 1).ncard ∧
      (redPolys K 2 1).ncard ≤ redExplicitBound 2 (Module.finrank ℚ K) 1 ∧
      (∃ (C₁ C₂ : IntermediateField ℚ K → ℝ),
        (∀ F, 0 ≤ C₁ F) ∧ (∀ F, 0 ≤ C₂ F) ∧
        ∀ {H : ℕ}, 1 ≤ H →
          ((irrPolys K 2 H).ncard : ℝ) ≤
            ∑ F ∈ (finite_subfieldsOfDeg K 2).toFinset,
              (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (2 : ℝ))) *
                ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                  cauchyLogBoxVol F 2 H + C₂ F)) ∧
      HasNaturalDensity 2 (polysWithRootIn K 2) 0 ∧
      HasNaturalDensity 3 (polysWithRootIn K 3) 0 ∧
      ((fun H : ℕ => densityRatio 2 (polysWithRootIn K 2) H) =O[atTop]
        fun H : ℕ => (H : ℝ)⁻¹ * Real.log (H : ℝ)) ∧
      ((fun H : ℕ => densityRatio 3 (polysWithRootIn K 3) H) =O[atTop]
        fun H : ℕ => (H : ℝ)⁻¹) := by
  intro K
  have hfin : Module.finrank ℚ K = 2 := finrank_adjoin_I
  have hsub : (⊤ : IntermediateField ℚ K) ∈ subfieldsOfDeg K 2 := by
    rw [mem_subfieldsOfDeg, IntermediateField.finrank_top']
    exact hfin
  have hX2p_mon : (X ^ 2 + 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 - C (-1) by rw [map_neg, map_one, sub_neg_eq_add]]
    exact Polynomial.monic_X_pow_sub_C (-1 : ℤ) (by decide)
  have hX2p_deg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    rw [show (X ^ 2 + 1 : ℤ[X]) = X ^ 2 - C (-1) by rw [map_neg, map_one, sub_neg_eq_add]]
    exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (-1 : ℤ))
  have hX2p_in_mon : (X ^ 2 + 1 : ℤ[X]) ∈ monicIntPolys 2 :=
    mem_monicIntPolys.mpr ⟨hX2p_mon, hX2p_deg⟩
  have hX2p_norm : coeffVecSupNorm 2 (X ^ 2 + 1 : ℤ[X]) ≤ 1 := by
    rw [coeffVecSupNorm_le_iff]
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hX2p_root : aeval (IntermediateField.AdjoinSimple.gen ℚ Complex.I)
      (X ^ 2 + 1 : ℤ[X]) = 0 := by
    apply (algebraMap K ℂ).injective
    simp only [map_zero, map_add, map_pow, aeval_X, map_one, IntermediateField.algebraMap_apply,
      IntermediateField.AdjoinSimple.coe_gen]
    simp [Complex.I_sq]
  have hX2p_irr : Irreducible ((X ^ 2 + 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact irreducible_X_sq_add_one_rat
  have hX2p_mem : (X ^ 2 + 1 : ℤ[X]) ∈ irrPolys K 2 1 :=
    mem_irrPolys.mpr ⟨mem_targetPolys.mpr ⟨mem_polysWithRootIn.mpr ⟨hX2p_in_mon, _, hX2p_root⟩,
      mem_paramBox.mpr ⟨hX2p_in_mon, hX2p_norm⟩⟩, hX2p_irr⟩
  have hX2m_eq : (X ^ 2 - 1 : ℤ[X]) = X ^ 2 - C 1 := by simp
  have hX2m_mon : (X ^ 2 - 1 : ℤ[X]).Monic := by
    rw [hX2m_eq]
    exact Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hX2m_deg : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
    rw [hX2m_eq]
    exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℤ))
  have hX2m_in_mon : (X ^ 2 - 1 : ℤ[X]) ∈ monicIntPolys 2 :=
    mem_monicIntPolys.mpr ⟨hX2m_mon, hX2m_deg⟩
  have hX2m_norm : coeffVecSupNorm 2 (X ^ 2 - 1 : ℤ[X]) ≤ 1 := by
    rw [coeffVecSupNorm_le_iff]
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hX2m_red : ¬ Irreducible ((X ^ 2 - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    intro hirr
    have hfac : ((X ^ 2 - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) = (X - 1) * (X + 1) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h1 : (X - 1 : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [show (X - 1 : ℚ[X]) = X - C 1 by simp, Polynomial.natDegree_X_sub_C] at h1
      omega
    · have h1 : (X + 1 : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [show (X + 1 : ℚ[X]) = X - C (-1) by simp [sub_eq_add_neg],
        Polynomial.natDegree_X_sub_C] at h1
      omega
  have hX2m_mem : (X ^ 2 - 1 : ℤ[X]) ∈ redPolys K 2 1 :=
    mem_redPolys.mpr ⟨mem_targetPolys.mpr ⟨mem_polysWithRootIn.mpr ⟨hX2m_in_mon, 1, by simp⟩,
      mem_paramBox.mpr ⟨hX2m_in_mon, hX2m_norm⟩⟩, hX2m_red⟩
  exact ⟨hfin, ⟨⊤, hsub⟩, hX2p_mem,
    (Set.ncard_pos (finite_irrPolys K 2 1)).mpr ⟨_, hX2p_mem⟩,
    hX2m_mem, (Set.ncard_pos (finite_redPolys K 2 1)).mpr ⟨_, hX2m_mem⟩,
    ncard_redPolys_le_explicit K (by decide) (by decide),
    exists_ncard_irrPolys_le_explicit K (by decide),
    hasNaturalDensity_polysWithRootIn_zero K (by decide),
    hasNaturalDensity_polysWithRootIn_zero K (by decide),
    isBigO_densityRatio_two K,
    isBigO_densityRatio_of_two_lt K (by decide)⟩

private theorem card_cube_le_ncard_redPolys_four {K : Type*} [Field K]
    {H : ℕ} (hH : 1 ≤ H) :
    (2 * ((H - 1) / 2) + 1) ^ 3 ≤ (redPolys K 4 H).ncard := by
  let M : ℕ := (H - 1) / 2
  let f : (Fin 3 → ℤ) → ℤ[X] := fun b => (X - 1) * ofCoeffVec 3 b
  have hX1_mon : (X - 1 : ℤ[X]).Monic := by
    rw [show (X - 1 : ℤ[X]) = X - C 1 by simp]
    exact Polynomial.monic_X_sub_C 1
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [show (X - 1 : ℤ[X]) = X - C 1 by simp]
    exact Polynomial.natDegree_X_sub_C 1
  have hmaps : Set.MapsTo f (coeffBoxFinset 3 M : Set (Fin 3 → ℤ)) (redPolys K 4 H) := by
    intro b hb
    rw [Finset.mem_coe, mem_coeffBoxFinset] at hb
    have hb_of := ofCoeffVec_mem_monicIntPolys 3 b
    have hb_mon := (mem_monicIntPolys.mp hb_of).1
    have hb_deg := (mem_monicIntPolys.mp hb_of).2
    have hf_mon : (f b).Monic := hX1_mon.mul hb_mon
    have hf_deg : (f b).natDegree = 4 := by
      dsimp [f]
      rw [hX1_mon.natDegree_mul hb_mon, hX1_deg, hb_deg]
    have hf_in_mon : f b ∈ monicIntPolys 4 := mem_monicIntPolys.mpr ⟨hf_mon, hf_deg⟩
    have hf_norm : coeffVecSupNorm 4 (f b) ≤ H := by
      rw [coeffVecSupNorm_le_iff]
      intro i hi
      have hsplit : f b = X * ofCoeffVec 3 b - ofCoeffVec 3 b := by
        dsimp [f]
        ring
      rw [hsplit, Polynomial.coeff_sub]
      have hb0 : (b ⟨0, by decide⟩).natAbs ≤ M := hb ⟨0, by decide⟩
      have hb1 : (b ⟨1, by decide⟩).natAbs ≤ M := hb ⟨1, by decide⟩
      have hb2 : (b ⟨2, by decide⟩).natAbs ≤ M := hb ⟨2, by decide⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · rw [Polynomial.coeff_X_mul_zero, zero_sub, coeff_ofCoeffVec_lt 3 b (by decide)]
        omega
      · rw [Polynomial.coeff_X_mul, coeff_ofCoeffVec_lt 3 b (by decide),
          coeff_ofCoeffVec_lt 3 b (by decide)]
        omega
      · rw [Polynomial.coeff_X_mul, coeff_ofCoeffVec_lt 3 b (by decide),
          coeff_ofCoeffVec_lt 3 b (by decide)]
        omega
      · rw [Polynomial.coeff_X_mul, coeff_ofCoeffVec_lt 3 b (by decide),
          coeff_ofCoeffVec_self 3 b]
        omega
    have hf_root : aeval (1 : K) (f b) = 0 := by
      dsimp [f]
      simp
    have hf_red : ¬ Irreducible ((f b).map (algebraMap ℤ ℚ)) := by
      intro hirr
      have hfac : (f b).map (algebraMap ℤ ℚ) =
          ((X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) * ((ofCoeffVec 3 b).map (algebraMap ℤ ℚ)) := by
        dsimp [f]
        rw [Polynomial.map_mul]
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hX1_mon.natDegree_map, hX1_deg] at h0
        omega
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hb_mon.natDegree_map, hb_deg] at h0
        omega
    exact mem_redPolys.mpr ⟨mem_targetPolys.mpr ⟨mem_polysWithRootIn.mpr ⟨hf_in_mon, 1, hf_root⟩,
      mem_paramBox.mpr ⟨hf_in_mon, hf_norm⟩⟩, hf_red⟩
  have hinj : Set.InjOn f (coeffBoxFinset 3 M : Set (Fin 3 → ℤ)) := by
    intro b₁ _ b₂ _ heq
    have hX1_ne : (X - 1 : ℤ[X]) ≠ 0 := hX1_mon.ne_zero
    exact ofCoeffVec_injective 3 (mul_left_cancel₀ hX1_ne heq)
  calc (2 * M + 1) ^ 3
      = (coeffBoxFinset 3 M : Set (Fin 3 → ℤ)).ncard := by
        rw [Set.ncard_coe_finset, card_coeffBoxFinset]
    _ ≤ (redPolys K 4 H).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (finite_redPolys K 4 H)

/-- **Counterexample to the final sentence of Section 3, Remark 3.2 (p. 6, l. 250)**:
For $K = \mathbb{Q}(i)$ (`ℚ⟮Complex.I⟯`) of degree $D = [K : \mathbb{Q}] = 2$ and polynomial
degree $n = 4$ (so $D < n - 1$), neither $\#\mathrm{red}_4(H)$ nor the explicit reducible bound
`redExplicitBound 4 2 H` is $O(H^{n - D}) = O(H^2)$; both grow at least at rate $\Omega(H^3)$.
(Compare `isBigO_redDegreeSum_of_two_mul_lt` for the sharp repair holding for the single
degree-$D$ summand under $2D < n$.) -/
theorem remark_three_two_counterexample :
    let K := ℚ⟮Complex.I⟯
    let D := Module.finrank ℚ K
    D = 2 ∧ D < 4 - 1 ∧
      ¬ ((fun H : ℕ => ((redPolys K 4 H).ncard : ℝ)) =O[atTop]
          fun H : ℕ => (H : ℝ) ^ (4 - D)) ∧
      ¬ ((fun H : ℕ => (redExplicitBound 4 D H : ℝ)) =O[atTop]
          fun H : ℕ => (H : ℝ) ^ (4 - D)) := by
  intro K D
  have hD : D = 2 := finrank_adjoin_I
  have hnot_red :
      ¬ ((fun H : ℕ => ((redPolys K 4 H).ncard : ℝ)) =O[atTop]
          fun H : ℕ => (H : ℝ) ^ (4 - D)) := by
    intro hO
    rw [Asymptotics.isBigO_iff] at hO
    rcases hO with ⟨c, hc⟩
    rw [Filter.eventually_atTop] at hc
    rcases hc with ⟨H₀, hH₀⟩
    let H : ℕ := max H₀ (max 2 (Nat.ceil (8 * max 0 c) + 9))
    have hH_ge_H₀ : H₀ ≤ H := le_max_left _ _
    have hH_ge_2 : 2 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
    have hH_gt_8c : 8 * max 0 c < (H : ℝ) := by
      have hceil : 8 * max 0 c ≤ (Nat.ceil (8 * max 0 c) : ℝ) := Nat.le_ceil _
      have hH_ge_ceil : (Nat.ceil (8 * max 0 c) + 9 : ℕ) ≤ H :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hH_ge_real : (Nat.ceil (8 * max 0 c) : ℝ) + 9 ≤ (H : ℝ) := by
        exact_mod_cast hH_ge_ceil
      linarith
    have hbound := hH₀ H hH_ge_H₀
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), hD] at hbound
    have h42 : (4 - 2 : ℕ) = 2 := rfl
    rw [h42] at hbound
    have hcube : (H - 1 : ℕ) ^ 3 ≤ (redPolys K 4 H).ncard := by
      have h1 : H - 1 ≤ 2 * ((H - 1) / 2) + 1 := by omega
      exact le_trans (Nat.pow_le_pow_left h1 3)
        (card_cube_le_ncard_redPolys_four (K := K) (by omega))
    have hhalf : (H : ℝ) / 2 ≤ ((H - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
      have h2r : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge_2
      linarith
    have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
    have hpow3 : ((H : ℝ) / 2) ^ 3 ≤ c * (H : ℝ) ^ 2 := by
      calc ((H : ℝ) / 2) ^ 3
          ≤ ((H - 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hhalf 3
        _ ≤ ((redPolys K 4 H).ncard : ℝ) := by exact_mod_cast hcube
        _ ≤ c * (H : ℝ) ^ 2 := hbound
    have hdiv : (H : ℝ) ^ 3 / 8 ≤ max 0 c * (H : ℝ) ^ 2 := by
      have h1 : ((H : ℝ) / 2) ^ 3 = (H : ℝ) ^ 3 / 8 := by ring
      have h2 : c * (H : ℝ) ^ 2 ≤ max 0 c * (H : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right 0 c) (by positivity)
      linarith
    have hfinal : (H : ℝ) ≤ 8 * max 0 c := by
      have hH2 : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
      have hrew : (H : ℝ) ^ 3 / 8 = ((H : ℝ) / 8) * (H : ℝ) ^ 2 := by ring
      rw [hrew] at hdiv
      have hle := le_of_mul_le_mul_right hdiv hH2
      linarith
    linarith
  have hnot_exp :
      ¬ ((fun H : ℕ => (redExplicitBound 4 D H : ℝ)) =O[atTop]
          fun H : ℕ => (H : ℝ) ^ (4 - D)) := by
    intro hO
    apply hnot_red
    refine Asymptotics.IsBigO.trans ?_ hO
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    rw [Real.norm_natCast, Real.norm_natCast, one_mul, hD]
    have hle := ncard_redPolys_le_explicit K (by decide : 2 ≤ 4) hH
    rw [show Module.finrank ℚ ↥K = 2 from hD] at hle
    exact_mod_cast hle
  exact ⟨hD, by omega, hnot_red, hnot_exp⟩

end Papers.arxiv_2605_21513
