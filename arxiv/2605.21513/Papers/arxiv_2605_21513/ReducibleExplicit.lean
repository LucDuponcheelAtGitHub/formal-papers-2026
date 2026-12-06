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

public import Papers.arxiv_2605_21513.Preliminaries

/-!
# Explicit Combinatorial Bound for Reducible Polynomials (Corollary 4.2)

This module formalizes the explicit finite-height counting bound for the reducible component
$\mathrm{red}_n(H)$ in Section 3 (p. 5, ll. 194–206) and Section 4, Corollary 4.2 (p. 6,
ll. 257–264) of Amirali Fatehizadeh, *"On the Natural Density of Monic Integer Polynomials with
Roots in a Fixed Number Field"* (`arXiv:2605.21513`):

* `redExplicitTerm`, `redDegreeSum`, `redExplicitBound`: the explicit combinatorial summands and
  sums over factor degrees $1 \le d \le \min(n-1, [K:\mathbb{Q}])$ and factor heights
  $1 \le k \le \lfloor C_n H \rfloor$.
* `ncard_redPolys_le_explicit` (**Corollary 4.2**): for any $n \ge 2$, number field $K$ of degree
  $D = [K:\mathbb{Q}]$, and integer $H \ge 1$,
  $$\#\mathrm{red}_n(H) \le \sum_{d=1}^{\min(n-1, D)} \sum_{k=1}^{\lfloor C_n H \rfloor}
    \Big[ (2k+1)^d - (2k-1)^d \Big]
    \left( 2 \left\lfloor \frac{C_n H}{k} \right\rfloor + 1 \right)^{n-d}.$$
-/

public section

namespace Papers.arxiv_2605_21513

open Asymptotics Filter NumberField Polynomial Set
open scoped BigOperators Topology

/-- The single-$(d, k)$ combinatorial summand
$\big[(2k+1)^d - (2k-1)^d\big] \big(2 \lfloor C_n H / k \rfloor + 1\big)^{n-d}$
in the explicit upper bound of Corollary 4.2 (Section 4, p. 6, l. 260). -/
noncomputable def redExplicitTerm (n H d k : ℕ) : ℕ :=
  ((2 * k + 1) ^ d - (2 * k - 1) ^ d) *
    (2 * ⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ + 1) ^ (n - d)

theorem redExplicitTerm_def (n H d k : ℕ) :
    redExplicitTerm n H d k =
      ((2 * k + 1) ^ d - (2 * k - 1) ^ d) *
        (2 * ⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ + 1) ^ (n - d) := by
  rfl

/-- The inner sum over $1 \le k \le \lfloor C_n H \rfloor$ for a fixed factor degree $d$. -/
noncomputable def redDegreeSum (n H d : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊, redExplicitTerm n H d k

theorem redDegreeSum_def (n H d : ℕ) :
    redDegreeSum n H d =
      ∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊, redExplicitTerm n H d k := by
  rfl

/-- The explicit combinatorial upper bound for $\#\mathrm{red}_n(H)$ from Corollary 4.2
(Section 4, p. 6, l. 260). -/
noncomputable def redExplicitBound (n D H : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
    ∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊,
      redExplicitTerm n H d k

theorem redExplicitBound_def (n D H : ℕ) :
    redExplicitBound n D H =
      ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
        ∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊,
          redExplicitTerm n H d k := by
  rfl

theorem redExplicitBound_eq_sum_redDegreeSum (n D H : ℕ) :
    redExplicitBound n D H = ∑ d ∈ Finset.Icc 1 (min (n - 1) D), redDegreeSum n H d := by
  rfl

/-- For a fixed integer $r \in \mathbb{Z}$, a monic degree-$n$ polynomial $P \in \mathcal{B}_n(H)$
($n \ge 1$) satisfying $P(r) = 0$ is uniquely determined by its $n - 1$ coefficients
$a_1, \dots, a_{n-1} \in [-H, H]$, so there are at most $(2H + 1)^{n-1}$ such polynomials. -/
private theorem ncard_paramBox_eval_eq_zero_le {n H : ℕ} (hn : 1 ≤ n) (r : ℤ) :
    {P ∈ paramBox n H | P.eval r = 0}.ncard ≤ (2 * H + 1) ^ (n - 1) := by
  let proj : ℤ[X] → (Fin (n - 1) → ℤ) := fun P i => P.coeff (i.val + 1)
  have hinj : Set.InjOn proj {P ∈ paramBox n H | P.eval r = 0} := by
    intro P₁ hP₁ P₂ hP₂ hproj
    rcases hP₁ with ⟨hP₁b, hP₁r⟩
    rcases hP₂ with ⟨hP₂b, hP₂r⟩
    have hP₁m := (mem_paramBox.mp hP₁b).1
    have hP₂m := (mem_paramBox.mp hP₂b).1
    have hcoeff_ge1 : ∀ k : ℕ, 1 ≤ k → P₁.coeff k = P₂.coeff k := by
      intro k hk
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · have hidx : k - 1 < n - 1 := by omega
        have h1 := congrFun hproj ⟨k - 1, hidx⟩
        dsimp [proj] at h1
        rwa [Nat.sub_add_cancel hk] at h1
      · rw [coeff_self_of_mem_monicIntPolys hP₁m, coeff_self_of_mem_monicIntPolys hP₂m]
      · rw [coeff_eq_zero_of_mem_monicIntPolys_of_lt hP₁m hgt,
          coeff_eq_zero_of_mem_monicIntPolys_of_lt hP₂m hgt]
    have hdiff_eval : (P₁ - P₂).eval r = 0 := by
      rw [eval_sub, hP₁r, hP₂r, sub_self]
    have hdiff_eq : P₁ - P₂ = C (P₁.coeff 0 - P₂.coeff 0) := by
      ext k
      rcases k with _ | k
      · simp
      · rw [coeff_sub, coeff_C_of_ne_zero (Nat.succ_ne_zero k),
          hcoeff_ge1 (k + 1) (Nat.le_add_left 1 k), sub_self]
    rw [hdiff_eq, eval_C] at hdiff_eval
    ext k
    rcases k with _ | k
    · linarith
    · exact hcoeff_ge1 (k + 1) (Nat.le_add_left 1 k)
  have hmaps : Set.MapsTo proj {P ∈ paramBox n H | P.eval r = 0}
      (coeffBoxFinset (n - 1) H : Set (Fin (n - 1) → ℤ)) := by
    intro P hP
    rw [Finset.mem_coe, mem_coeffBoxFinset]
    intro i
    have hPb := mem_paramBox.mp hP.1
    exact (coeffVecSupNorm_le_iff.mp hPb.2) (i.val + 1) (by omega)
  have hfin : (coeffBoxFinset (n - 1) H : Set (Fin (n - 1) → ℤ)).Finite :=
    Finset.finite_toSet _
  calc {P ∈ paramBox n H | P.eval r = 0}.ncard
      ≤ (coeffBoxFinset (n - 1) H : Set (Fin (n - 1) → ℤ)).ncard :=
        Set.ncard_le_ncard_of_injOn proj hmaps hinj hfin
    _ = (2 * H + 1) ^ (n - 1) := by
        rw [Set.ncard_coe_finset, card_coeffBoxFinset]

/-- The subset of polynomials $P \in \mathcal{B}_n(H)$ ($n \ge 2$, $H \ge 1$) that have a linear
factor $m \in \{X, X - 1, X + 1\}$ has cardinality at most `redExplicitTerm n H 1 1`. -/
private theorem ncard_linear_small_height_le_redExplicitTerm {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) :
    ({P ∈ paramBox n H | P.eval 0 = 0} ∪
      {P ∈ paramBox n H | P.eval 1 = 0} ∪
      {P ∈ paramBox n H | P.eval (-1) = 0}).ncard ≤ redExplicitTerm n H 1 1 := by
  have hn1 : 1 ≤ n := by omega
  have hC_pos : (0 : ℝ) < landauMignotteConst n :=
    lt_of_lt_of_le one_pos (one_le_landauMignotteConst n)
  have hcard_union :
      ({P ∈ paramBox n H | P.eval 0 = 0} ∪
        {P ∈ paramBox n H | P.eval 1 = 0} ∪
        {P ∈ paramBox n H | P.eval (-1) = 0}).ncard ≤
      3 * (2 * H + 1) ^ (n - 1) := by
    calc ({P ∈ paramBox n H | P.eval 0 = 0} ∪
          {P ∈ paramBox n H | P.eval 1 = 0} ∪
          {P ∈ paramBox n H | P.eval (-1) = 0}).ncard
        ≤ ({P ∈ paramBox n H | P.eval 0 = 0} ∪
            {P ∈ paramBox n H | P.eval 1 = 0}).ncard +
          {P ∈ paramBox n H | P.eval (-1) = 0}.ncard := Set.ncard_union_le _ _
      _ ≤ {P ∈ paramBox n H | P.eval 0 = 0}.ncard +
          {P ∈ paramBox n H | P.eval 1 = 0}.ncard +
          {P ∈ paramBox n H | P.eval (-1) = 0}.ncard := by
          gcongr
          exact Set.ncard_union_le _ _
      _ ≤ (2 * H + 1) ^ (n - 1) + (2 * H + 1) ^ (n - 1) + (2 * H + 1) ^ (n - 1) := by
          gcongr
          · exact ncard_paramBox_eval_eq_zero_le hn1 0
          · exact ncard_paramBox_eval_eq_zero_le hn1 1
          · exact ncard_paramBox_eval_eq_zero_le hn1 (-1)
      _ = 3 * (2 * H + 1) ^ (n - 1) := by ring
  refine le_trans hcard_union ?_
  rw [redExplicitTerm]
  have h21 : (2 * 1 + 1) ^ 1 - (2 * 1 - 1) ^ 1 = 2 := by decide
  rw [h21, Nat.cast_one, div_one]
  have hC4 : (4 * H : ℕ) ≤ ⌊landauMignotteConst n * (H : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    exact mul_le_mul_of_nonneg_right (four_le_landauMignotteConst hn) (Nat.cast_nonneg H)
  have hbase : 2 * (2 * H + 1) ≤ 2 * ⌊landauMignotteConst n * (H : ℝ)⌋₊ + 1 := by omega
  calc 3 * (2 * H + 1) ^ (n - 1)
      ≤ 2 * (2 * (2 * H + 1) ^ (n - 1)) := by omega
    _ ≤ 2 * (2 ^ (n - 1) * (2 * H + 1) ^ (n - 1)) := by
        gcongr
        exact Nat.le_self_pow (by omega) 2
    _ = 2 * (2 * (2 * H + 1)) ^ (n - 1) := by rw [mul_pow]
    _ ≤ 2 * (2 * ⌊landauMignotteConst n * (H : ℝ)⌋₊ + 1) ^ (n - 1) := by
        gcongr

/-- For any degree $d \ge 1$ and height $k \ge 1$, the number of polynomials $P \in
\mathcal{B}_n(H)$ admitting a factorization $P = m \cdot Q$ with $m \in \mathcal{P}_d$,
$\mathrm{coeffVecSupNorm}\, d\, m = k$, and $Q \in \mathcal{P}_{n-d}$ is at most
`redExplicitTerm n H d k`. -/
private theorem ncard_factor_bucket_le_redExplicitTerm {n H : ℕ} (hH : 1 ≤ H)
    (d k : ℕ) (hk : 1 ≤ k) :
    {P ∈ paramBox n H | ∃ m Q : ℤ[X],
      m ∈ monicIntPolys d ∧ coeffVecSupNorm d m = k ∧
      Q ∈ monicIntPolys (n - d) ∧ P = m * Q}.ncard ≤ redExplicitTerm n H d k := by
  classical
  let M_set : Set ℤ[X] := {m ∈ monicIntPolys d | coeffVecSupNorm d m = k}
  let B_Q : ℕ := ⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊
  let Q_set : Set ℤ[X] := paramBox (n - d) B_Q
  let mulPair : ℤ[X] × ℤ[X] → ℤ[X] := fun p => p.1 * p.2
  have hsub : {P ∈ paramBox n H | ∃ m Q : ℤ[X],
      m ∈ monicIntPolys d ∧ coeffVecSupNorm d m = k ∧
      Q ∈ monicIntPolys (n - d) ∧ P = m * Q} ⊆ mulPair '' (M_set ×ˢ Q_set) := by
    rintro P ⟨hPb, m, Q, hm_mon, hm_k, hQ_mon, rfl⟩
    refine ⟨(m, Q), ⟨⟨hm_mon, hm_k⟩, ?_⟩, rfl⟩
    rw [mem_paramBox]
    refine ⟨hQ_mon, ?_⟩
    have hP_deg : (m * Q).natDegree = n := (mem_monicIntPolys.mp (mem_paramBox.mp hPb).1).2
    have hm0 : m ≠ 0 := ne_zero_of_mem_monicIntPolys hm_mon
    have hQ0 : Q ≠ 0 := ne_zero_of_mem_monicIntPolys hQ_mon
    have hlm := landau_mignotte_bound hP_deg rfl hm0 hQ0
    have hm_ne_X : m ≠ X ^ d := by
      intro hX
      rw [hX, coeffVecSupNorm_X_pow] at hm_k
      omega
    have hm_sup : m.supNorm = (k : ℝ) := by
      rw [supNorm_eq_coeffVecSupNorm_of_ne_X_pow hm_mon hm_ne_X, hm_k]
    have hP_sup : (m * Q).supNorm ≤ (H : ℝ) :=
      ((mem_paramBox_iff_supNorm_le hH).mp hPb).2
    have hQ_coeff : (coeffVecSupNorm (n - d) Q : ℝ) ≤ Q.supNorm := by
      rw [supNorm_eq_max_coeffVecSupNorm hQ_mon]
      exact le_max_right _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hQ_bound : (coeffVecSupNorm (n - d) Q : ℝ) ≤
        landauMignotteConst n * (H : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]
      calc (k : ℝ) * (coeffVecSupNorm (n - d) Q : ℝ)
          ≤ m.supNorm * Q.supNorm := by
            rw [hm_sup]
            exact mul_le_mul_of_nonneg_left hQ_coeff (by positivity)
        _ ≤ landauMignotteConst n * (m * Q).supNorm := hlm
        _ ≤ landauMignotteConst n * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hP_sup (le_trans zero_le_one (one_le_landauMignotteConst n))
    exact Nat.le_floor hQ_bound
  have hM_fin : M_set.Finite :=
    (finite_paramBox d k).subset (fun m hm => mem_paramBox.mpr ⟨hm.1, le_of_eq hm.2⟩)
  have hQ_fin : Q_set.Finite := finite_paramBox (n - d) B_Q
  have hprod_fin : (M_set ×ˢ Q_set).Finite := hM_fin.prod hQ_fin
  have himg_fin : (mulPair '' (M_set ×ˢ Q_set)).Finite := hprod_fin.image mulPair
  calc {P ∈ paramBox n H | ∃ m Q : ℤ[X],
        m ∈ monicIntPolys d ∧ coeffVecSupNorm d m = k ∧
        Q ∈ monicIntPolys (n - d) ∧ P = m * Q}.ncard
      ≤ (mulPair '' (M_set ×ˢ Q_set)).ncard := Set.ncard_le_ncard hsub himg_fin
    _ ≤ (M_set ×ˢ Q_set).ncard := Set.ncard_image_le hprod_fin
    _ = M_set.ncard * Q_set.ncard := Set.ncard_prod
    _ = redExplicitTerm n H d k := by
        rw [redExplicitTerm, ncard_monicIntPolys_coeffVecSupNorm_eq d k hk, ncard_paramBox]

private theorem ncard_biUnion_finset_le {α ι : Type*}
    (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

/-- **Corollary 4.2 (Explicit Computational Bound)** (Section 4, p. 6, ll. 257–263):
Let $n \ge 2$ be an integer and $K$ be a fixed number field of degree $D = [K : \mathbb{Q}]$.
Then for any integer $H \ge 1$:
$$\#\mathrm{red}_n(H) \le \sum_{d=1}^{\min(n-1, D)} \sum_{k=1}^{\lfloor C_n H \rfloor}
  \Big[ (2k+1)^d - (2k-1)^d \Big]
  \left( 2 \left\lfloor \frac{C_n H}{k} \right\rfloor + 1 \right)^{n-d}.$$ -/
theorem ncard_redPolys_le_explicit (K : Type*) [Field K] [NumberField K]
    {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) :
    (redPolys K n H).ncard ≤ redExplicitBound n (Module.finrank ℚ K) H := by
  classical
  let D := Module.finrank ℚ K
  let K_max := ⌊landauMignotteConst n * (H : ℝ)⌋₊
  have hC_pos : (0 : ℝ) < landauMignotteConst n :=
    lt_of_lt_of_le one_pos (one_le_landauMignotteConst n)
  let bucket : ℕ → ℕ → Set ℤ[X] := fun d k =>
    if d = 1 ∧ k = 1 then
      {P ∈ paramBox n H | P.eval 0 = 0} ∪
      {P ∈ paramBox n H | P.eval 1 = 0} ∪
      {P ∈ paramBox n H | P.eval (-1) = 0}
    else
      {P ∈ paramBox n H | ∃ m Q : ℤ[X],
        m ∈ monicIntPolys d ∧ coeffVecSupNorm d m = k ∧
        Q ∈ monicIntPolys (n - d) ∧ P = m * Q}
  have hcov : redPolys K n H ⊆
      ⋃ d ∈ Finset.Icc 1 (min (n - 1) D),
        ⋃ k ∈ Finset.Icc 1 K_max, bucket d k := by
    intro P hP
    have hPb : P ∈ paramBox n H := (mem_targetPolys.mp (mem_redPolys.mp hP).1).2
    obtain ⟨α, Q, _, hm_mon, hm_irr, hm_pos, hm_le, hQ_mon, hPQ⟩ :=
      exists_minpoly_factorization_of_mem_redPolys hP
    let m := minpoly ℤ (α : K)
    let d := m.natDegree
    have hd_pos : 1 ≤ d := hm_pos
    have hm_in : m ∈ monicIntPolys d := mem_monicIntPolys.mpr ⟨hm_mon, rfl⟩
    have hd_mem : d ∈ Finset.Icc 1 (min (n - 1) D) := Finset.mem_Icc.mpr ⟨hd_pos, hm_le⟩
    let k0 := coeffVecSupNorm d m
    have hk0_le : k0 ≤ K_max := by
      have hP_deg : P.natDegree = n := (mem_monicIntPolys.mp (mem_paramBox.mp hPb).1).2
      have hm0 : m ≠ 0 := hm_mon.ne_zero
      have hQ0 : Q ≠ 0 := ne_zero_of_mem_monicIntPolys hQ_mon
      have hlm := landau_mignotte_bound hP_deg hPQ hm0 hQ0
      have hQ_ge1 : (1 : ℝ) ≤ Q.supNorm := by
        rw [supNorm_eq_max_coeffVecSupNorm hQ_mon]
        exact le_max_left _ _
      have hm_ge : (k0 : ℝ) ≤ m.supNorm := by
        rw [supNorm_eq_max_coeffVecSupNorm hm_in]
        exact le_max_right _ _
      have hP_sup : P.supNorm ≤ (H : ℝ) := ((mem_paramBox_iff_supNorm_le hH).mp hPb).2
      refine Nat.le_floor ?_
      calc (k0 : ℝ) = (k0 : ℝ) * 1 := (mul_one _).symm
        _ ≤ m.supNorm * Q.supNorm :=
            mul_le_mul hm_ge hQ_ge1 zero_le_one (Polynomial.supNorm_nonneg _)
        _ ≤ landauMignotteConst n * P.supNorm := hlm
        _ ≤ landauMignotteConst n * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hP_sup hC_pos.le
    rw [Set.mem_iUnion₂]
    refine ⟨d, hd_mem, ?_⟩
    rw [Set.mem_iUnion₂]
    by_cases hcase : d = 1 ∧ k0 ≤ 1
    · have hk1_mem : 1 ∈ Finset.Icc 1 K_max := by
        rw [Finset.mem_Icc]
        refine ⟨le_rfl, ?_⟩
        rw [Nat.le_floor_iff (by positivity), Nat.cast_one]
        calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
          _ ≤ landauMignotteConst n * (H : ℝ) :=
              mul_le_mul (one_le_landauMignotteConst n) (by exact_mod_cast hH)
                zero_le_one hC_pos.le
      refine ⟨1, hk1_mem, ?_⟩
      have hcond : d = 1 ∧ (1 : ℕ) = 1 := ⟨hcase.1, rfl⟩
      dsimp only [bucket]
      rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond)]
      have hm_deg1 : m.natDegree = 1 := hcase.1
      let c0 : ℤ := m.coeff 0
      have hc0_le : c0.natAbs ≤ 1 := by
        have h0 : c0.natAbs ≤ k0 :=
          natAbs_coeff_le_coeffVecSupNorm m (by omega : 0 < d)
        omega
      have hm_eq : m = X + C c0 := by
        ext j
        rcases lt_trichotomy j 1 with hj0 | rfl | hj2
        · have hj : j = 0 := by omega
          subst hj
          simp [c0]
        · have h1 : m.coeff 1 = 1 := by
            rw [← hm_deg1]
            exact hm_mon.leadingCoeff
          rw [coeff_add, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, add_zero, h1]
        · have h0 : m.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [coeff_add, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega),
            add_zero, h0]
      have hroot_m : P.eval (-c0) = 0 := by
        change P = m * Q at hPQ
        rw [hPQ, hm_eq, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
      have hcases_c0 : c0 = 0 ∨ c0 = -1 ∨ c0 = 1 := by omega
      rcases hcases_c0 with hc0 | hc0 | hc0
      · left; left
        rw [hc0, neg_zero] at hroot_m
        exact ⟨hPb, hroot_m⟩
      · left; right
        rw [hc0, neg_neg] at hroot_m
        exact ⟨hPb, hroot_m⟩
      · right
        rw [hc0] at hroot_m
        exact ⟨hPb, hroot_m⟩
    · have hk0_pos : 1 ≤ k0 := by
        by_contra hnot
        have hk0_zero : k0 = 0 := by omega
        have hm_X : m = X ^ d := (coeffVecSupNorm_eq_zero_iff hm_in).mp hk0_zero
        have hd_ge2 : 2 ≤ d := by omega
        have hred : ¬ Irreducible (m.map (algebraMap ℤ ℚ)) := by
          rw [hm_X, Polynomial.map_pow, Polynomial.map_X]
          intro hirr
          have hsplit : (X : ℚ[X]) ^ d = X * X ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rcases hirr.isUnit_or_isUnit hsplit with hu | hu
          · exact Polynomial.not_isUnit_X hu
          · have hdeg0 : (X ^ (d - 1) : ℚ[X]).natDegree = 0 :=
              Polynomial.natDegree_eq_zero_of_isUnit hu
            rw [Polynomial.natDegree_X_pow] at hdeg0
            omega
        exact hred hm_irr
      have hk0_mem : k0 ∈ Finset.Icc 1 K_max := Finset.mem_Icc.mpr ⟨hk0_pos, hk0_le⟩
      refine ⟨k0, hk0_mem, ?_⟩
      have hne11 : ¬ (d = 1 ∧ k0 = 1) := fun h11 => hcase ⟨h11.1, le_of_eq h11.2⟩
      dsimp only [bucket]
      rw [ite_eq_right_iff.mpr fun h => False.elim (hne11 h)]
      exact ⟨hPb, m, Q, hm_in, rfl, hQ_mon, hPQ⟩
  have hbucket_sub : ∀ d k, bucket d k ⊆ paramBox n H := by
    intro d k P hP
    dsimp [bucket] at hP
    split_ifs at hP
    · rcases hP with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    · exact hP.1
  have hbucket_fin : ∀ d k, (bucket d k).Finite :=
    fun d k => (finite_paramBox n H).subset (hbucket_sub d k)
  have hbucket_le : ∀ d ∈ Finset.Icc 1 (min (n - 1) D),
      ∀ k ∈ Finset.Icc 1 K_max, (bucket d k).ncard ≤ redExplicitTerm n H d k := by
    intro d hd k hk
    rw [Finset.mem_Icc] at hd hk
    dsimp [bucket]
    split_ifs with h11
    · rcases h11 with ⟨rfl, rfl⟩
      exact ncard_linear_small_height_le_redExplicitTerm hn hH
    · exact ncard_factor_bucket_le_redExplicitTerm hH d k hk.1
  have hbi_fin : (⋃ d ∈ Finset.Icc 1 (min (n - 1) D),
      ⋃ k ∈ Finset.Icc 1 K_max, bucket d k).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun d _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => hbucket_fin d k
  calc (redPolys K n H).ncard
      ≤ (⋃ d ∈ Finset.Icc 1 (min (n - 1) D),
          ⋃ k ∈ Finset.Icc 1 K_max, bucket d k).ncard :=
        Set.ncard_le_ncard hcov hbi_fin
    _ ≤ ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
          (⋃ k ∈ Finset.Icc 1 K_max, bucket d k).ncard :=
        ncard_biUnion_finset_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
          ∑ k ∈ Finset.Icc 1 K_max, (bucket d k).ncard := by
        gcongr with d _
        exact ncard_biUnion_finset_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
          ∑ k ∈ Finset.Icc 1 K_max, redExplicitTerm n H d k := by
        gcongr with d hd k hk
        exact hbucket_le d hd k hk
    _ = redExplicitBound n D H := rfl

end Papers.arxiv_2605_21513
