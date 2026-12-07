module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09222.HeavyElimination
public import Papers.arxiv_2607_09222.DerivationDAGExistence

/-!
# Row Sampling Distribution from Reduced Chvátal–Gomory Derivation DAGs

This module constructs a simplex probability distribution `p : m → ℝ` over constraint rows from a
rank-`t` Chvátal–Gomory derivation DAG whose root satisfies `D.δ D.root < 1 / ε` and uses it to
prove the row-coverage lower bound under standard Lean axioms:

- `exists_row_prob_of_nonHeavy_derivationDAG`: eliminates heavy intermediate nodes via
  `DerivationDAG.reducedDAG`, normalizes outgoing arc weights on every surviving internal node
  into transition probabilities `pArc u w`, defines `p i` as the total path probability from root
  to `sink i`, and lower bounds the threshold-`τ` row-neighborhood coverage probability for every
  support coordinate `D.c D.root j ≠ 0`.
- `exists_row_prob_of_elementary_cg_cut`: specializes to an elementary rank-`t` Chvátal–Gomory
  cut `(c, δ)` with `1 ≤ δ < 1 / ε` by invoking `exists_derivationDAG_of_elementary_cg_cut`.

## Main declarations

- `Papers.«arxiv-2607.09222».exists_row_prob_of_nonHeavy_derivationDAG`
- `Papers.«arxiv-2607.09222».exists_row_prob_of_elementary_cg_cut`

## Source correspondence

Formalizes Lemma 8 from `main/`:

- Statement (`main/averaging_lemma.tex`, lines 89–94, Lemma 8).
- Random-walk row-sampling proof from the reduced derivation DAG
  (`main/sampling_distributions.tex`, lines 244–286).
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Row sampling distribution on reduced derivation DAGs -/

section SamplingDistribution

private lemma distribution_factor_le {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1) {t : ℕ} (ht : 1 ≤ t) :
    ε ^ t * (1 - ε) ^ (2 * t - 1) ≤ (ε / (1 + ε)) ^ t * (1 - ε) ^ (t - 1) := by
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have h1pe_pos : 0 < 1 + ε := by linarith
  have h1_sub_le : 1 - ε ≤ 1 / (1 + ε) := by
    rw [le_div_iff₀ h1pe_pos]
    nlinarith [sq_nonneg ε]
  have hmul_le : ε * (1 - ε) ≤ ε / (1 + ε) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1_sub_le hε.le
  have hpow_le : (ε * (1 - ε)) ^ t ≤ (ε / (1 + ε)) ^ t :=
    pow_le_pow_left₀ (mul_nonneg hε.le h1e_pos.le) hmul_le t
  rw [mul_pow] at hpow_le
  have hexp : t + (t - 1) = 2 * t - 1 := by omega
  calc
    ε ^ t * (1 - ε) ^ (2 * t - 1)
      = (ε ^ t * (1 - ε) ^ t) * (1 - ε) ^ (t - 1) := by
          rw [← hexp, pow_add, mul_assoc]
    _ ≤ (ε / (1 + ε)) ^ t * (1 - ε) ^ (t - 1) :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg h1e_pos.le (t - 1))

private lemma sum_pathsTo_pArc_eq_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {t : ℕ} (D' : DerivationDAG A t)
    (pArc : D'.V → D'.V → ℝ)
    (hpArc_zero : ∀ u w, D'.wt u w = 0 → pArc u w = 0)
    (hpArc_sum : ∀ {u}, 0 < D'.rank u → ∑ w : D'.V, pArc u w = 1)
    (u : D'.V) :
    ∑ i : m, ∑ π ∈ D'.pathsTo u (D'.sink i), pathWeight pArc π = 1 := by
  suffices h : ∀ r : ℕ, ∀ v : D'.V, D'.rank v = r →
      ∑ i : m, ∑ π ∈ D'.pathsTo v (D'.sink i), pathWeight pArc π = 1 from
    h (D'.rank u) u rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hv
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i₀, rfl⟩ := (D'.rank_eq_zero_iff v).mp hv
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [D'.pathsTo_sink_of_ne hi.symm]
      · intro hi₀
        exact False.elim (hi₀ (Finset.mem_univ i₀))
    · have hv_pos : 0 < D'.rank v := hv ▸ hr_pos
      simp_rw [D'.sum_pathWeight_of_pathsTo_sink_of_rank_pos pArc hpArc_zero hv_pos]
      rw [Finset.sum_comm]
      have hterm (w : D'.V) :
          (∑ i : m, pArc v w * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight pArc π') =
            pArc v w := by
        rw [← Finset.mul_sum]
        by_cases hwt : 0 < D'.wt v w
        · rw [ih (D'.rank w) (hv ▸ D'.rank_lt_of_wt_pos hwt) w rfl, mul_one]
        · have hwt0 : D'.wt v w = 0 := le_antisymm (not_lt.mp hwt) (D'.wt_nonneg v w)
          rw [hpArc_zero v w hwt0, zero_mul]
      simp_rw [hterm]
      exact hpArc_sum hv_pos

private lemma pow_mul_sum_pathsTo_le_pArc {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {t : ℕ} (D' : DerivationDAG A t)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (pArc : D'.V → D'.V → ℝ)
    (hpArc_nonneg : ∀ u w, 0 ≤ pArc u w)
    (hpArc_zero : ∀ u w, D'.wt u w = 0 → pArc u w = 0)
    (hpArc_ge : ∀ {u}, 0 < D'.rank u → ∀ w, q * D'.wt u w ≤ pArc u w)
    (u : D'.V) (i : m) :
    q ^ D'.rank u * ∑ π ∈ D'.pathsTo u (D'.sink i), pathWeight D'.wt π ≤
      ∑ π ∈ D'.pathsTo u (D'.sink i), pathWeight pArc π := by
  suffices h : ∀ r : ℕ, ∀ v : D'.V, D'.rank v = r →
      q ^ D'.rank v * ∑ π ∈ D'.pathsTo v (D'.sink i), pathWeight D'.wt π ≤
        ∑ π ∈ D'.pathsTo v (D'.sink i), pathWeight pArc π from
    h (D'.rank u) u rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hv
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i₀, rfl⟩ := (D'.rank_eq_zero_iff v).mp hv
      have hr0 : D'.rank (D'.sink i₀) = 0 :=
        (D'.rank_eq_zero_iff (D'.sink i₀)).mpr ⟨i₀, rfl⟩
      rw [hr0, pow_zero, one_mul]
      by_cases hii : i₀ = i
      · subst hii
        simp
      · simp [D'.pathsTo_sink_of_ne hii]
    · have hv_pos : 0 < D'.rank v := hv ▸ hr_pos
      rw [D'.sum_pathWeight_pathsTo_sink_of_rank_pos hv_pos i,
        D'.sum_pathWeight_of_pathsTo_sink_of_rank_pos pArc hpArc_zero hv_pos i,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hwt : 0 < D'.wt v w
      · have hrank_lt : D'.rank w < D'.rank v := D'.rank_lt_of_wt_pos hwt
        have hpow_decr : q ^ (D'.rank v - 1) ≤ q ^ D'.rank w :=
          pow_le_pow_of_le_one hq0 hq1 (by omega)
        have hexp_v : D'.rank v = (D'.rank v - 1) + 1 := by omega
        have hS_wt_nonneg : 0 ≤ ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight D'.wt π' :=
          Finset.sum_nonneg fun π' _ ↦ pathWeight_nonneg D'.wt_nonneg π'
        have hih := ih (D'.rank w) (hv ▸ hrank_lt) w rfl
        calc
          q ^ D'.rank v * (D'.wt v w * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight D'.wt π')
            = (q * D'.wt v w) *
                (q ^ (D'.rank v - 1) * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight D'.wt π') := by
                conv_lhs => rw [hexp_v, pow_succ']
                ring
          _ ≤ (q * D'.wt v w) *
                (q ^ D'.rank w * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight D'.wt π') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_decr hS_wt_nonneg)
                (mul_nonneg hq0 (D'.wt_nonneg v w))
          _ ≤ pArc v w *
                (q ^ D'.rank w * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight D'.wt π') :=
              mul_le_mul_of_nonneg_right (hpArc_ge hv_pos w)
                (mul_nonneg (pow_nonneg hq0 _) hS_wt_nonneg)
          _ ≤ pArc v w * ∑ π' ∈ D'.pathsTo w (D'.sink i), pathWeight pArc π' :=
              mul_le_mul_of_nonneg_left hih (hpArc_nonneg v w)
      · have hwt0 : D'.wt v w = 0 := le_antisymm (not_lt.mp hwt) (D'.wt_nonneg v w)
        simp [hwt0, hpArc_zero v w hwt0]

/-- Given a rank-`t` (`1 ≤ t`) derivation DAG `D` for `A` (`0 ≤ A i j ≤ 1`) whose root satisfies
`(D.δ D.root : ℝ) < 1 / ε` (`0 < ε`), eliminating heavy nodes and walking the reduced DAG with
arc probabilities proportional to `D'.wt u w` produces a simplex distribution `p : m → ℝ` covering
every coordinate `D.c D.root j ≠ 0` in `rowNeighborhood A τ` (`0 ≤ τ`) with probability at least
`ε ^ t * (1 - ε) ^ (2 * t - 1) - τ`. -/
theorem exists_row_prob_of_nonHeavy_derivationDAG
    {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) (D : DerivationDAG A t)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    {τ : ℝ} (hτ : 0 ≤ τ) (hc : 0 ≤ D.c D.root) :
    ∃ p : Convexity.StdSimplex ℝ m,
      ∀ j : n, D.c D.root j ≠ 0 →
        ε ^ t * (1 - ε) ^ (2 * t - 1) - τ ≤
          ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i := by
  let D' : DerivationDAG A t := D.reducedDAG hA_nonneg hε hroot
  let q : ℝ := ε / (1 + ε)
  have h1pe_pos : 0 < 1 + ε := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) h1pe_pos.le
  let pArc : D'.V → D'.V → ℝ := fun u w ↦
    if 0 < D'.rank u then D'.wt u w / ∑ z : D'.V, D'.wt u z else 0
  have hsum_bounds {u : D'.V} (hu : 0 < D'.rank u) :
      0 < (∑ z : D'.V, D'.wt u z) ∧ (∑ z : D'.V, D'.wt u z) < (1 + ε) / ε := by
    have hnot : (D'.δ u : ℝ) < 1 / ε := by
      rw [← not_le, ← DerivationDAG.isHeavy_iff]
      exact D.not_isHeavy_reducedDAG hA_nonneg hε hroot u
    exact D'.sum_wt_lt_of_not_heavy hε hu hnot
  have hpArc_nonneg : ∀ u w, 0 ≤ pArc u w := fun u w ↦ by
    dsimp only [pArc]
    split_ifs with hu
    · exact div_nonneg (D'.wt_nonneg u w) (hsum_bounds hu).1.le
    · exact le_rfl
  have hpArc_zero : ∀ u w, D'.wt u w = 0 → pArc u w = 0 := fun u w h0 ↦ by
    dsimp only [pArc]
    split_ifs
    · simp [h0]
    · rfl
  have hpArc_sum : ∀ {u : D'.V}, 0 < D'.rank u → ∑ w : D'.V, pArc u w = 1 := by
    intro u hu
    have hpos : 0 < ∑ z : D'.V, D'.wt u z := (hsum_bounds hu).1
    have hcongr : ∑ w : D'.V, pArc u w =
        ∑ w : D'.V, D'.wt u w / ∑ z : D'.V, D'.wt u z :=
      Finset.sum_congr rfl fun w _ ↦ ite_eq_left hu
    rw [hcongr, ← Finset.sum_div, div_self hpos.ne']
  have hpArc_ge : ∀ {u : D'.V}, 0 < D'.rank u → ∀ w, q * D'.wt u w ≤ pArc u w := by
    intro u hu w
    obtain ⟨hpos, hlt⟩ := hsum_bounds hu
    have hinv_le : q ≤ (∑ z : D'.V, D'.wt u z)⁻¹ := by
      have hq_eq : q = ((1 + ε) / ε)⁻¹ := by
        dsimp only [q]
        field_simp [hε.ne', h1pe_pos.ne']
      rw [hq_eq]
      exact inv_anti₀ hpos hlt.le
    have hle : q * D'.wt u w ≤ (∑ z : D'.V, D'.wt u z)⁻¹ * D'.wt u w :=
      mul_le_mul_of_nonneg_right hinv_le (D'.wt_nonneg u w)
    simpa [pArc, hu, div_eq_mul_inv, mul_comm] using hle
  let p : m → ℝ := fun i ↦ ∑ π ∈ D'.pathsTo D'.root (D'.sink i), pathWeight pArc π
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦
    Finset.sum_nonneg fun π _ ↦ pathWeight_nonneg hpArc_nonneg π
  have hp_sum : ∑ i : m, p i = 1 :=
    sum_pathsTo_pArc_eq_one D' pArc hpArc_zero hpArc_sum D'.root
  let ps : Convexity.StdSimplex ℝ m := stdSimplexMk p hp_nonneg hp_sum
  have hδ_ge1 : (1 : ℝ) ≤ (D.δ D.root : ℝ) := by exact_mod_cast D.δ_pos D.root
  have h1_lt : (1 : ℝ) < 1 / ε := hδ_ge1.trans_lt hroot
  have hε_lt : ε < 1 := by
    have hmul := mul_lt_mul_of_pos_left h1_lt hε
    rwa [mul_one, mul_one_div_cancel hε.ne'] at hmul
  have hfac_le : ε ^ t * (1 - ε) ^ (2 * t - 1) ≤ q ^ t * (1 - ε) ^ (t - 1) :=
    distribution_factor_le hε hε_lt ht
  refine ⟨ps, fun j hcj ↦ ?_⟩
  have hcj_ge1 : (1 : ℝ) ≤ (D.c D.root j : ℝ) := by
    have h0 : 0 ≤ D.c D.root j := hc j
    have h1 : (1 : ℤ) ≤ D.c D.root j := by omega
    exact_mod_cast h1
  have hpath_le (i : m) :
      q ^ t * ∑ π ∈ D'.pathsTo D'.root (D'.sink i), pathWeight D'.wt π ≤ p i := by
    simpa [p, D'.rank_root] using
      pow_mul_sum_pathsTo_le_pArc D' hq0 hq1 pArc hpArc_nonneg hpArc_zero hpArc_ge D'.root i
  have hfrac_root :
      D'.fracC D'.root j =
        ∑ i : m, (∑ π ∈ D'.pathsTo D'.root (D'.sink i), pathWeight D'.wt π) * A i j := by
    have heq := congrFun (D'.fracC_eq_sum_pathsTo D'.root) j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq
  have hroot_loss :
      (1 - ε) ^ (t - 1) * (D.c D.root j : ℝ) ≤ D'.fracC D'.root j := by
    simpa [D', Pi.smul_apply, smul_eq_mul] using
      D.pow_smul_c_root_le_fracC_reducedDAG_root hA_nonneg hε hroot ht j
  have hsum_Aij : q ^ t * (1 - ε) ^ (t - 1) * (D.c D.root j : ℝ) ≤ ∑ i : m, A i j * p i := by
    calc
      q ^ t * (1 - ε) ^ (t - 1) * (D.c D.root j : ℝ)
        = q ^ t * ((1 - ε) ^ (t - 1) * (D.c D.root j : ℝ)) := by ring
      _ ≤ q ^ t * D'.fracC D'.root j :=
          mul_le_mul_of_nonneg_left hroot_loss (pow_nonneg hq0 t)
      _ = ∑ i : m,
            A i j * (q ^ t * ∑ π ∈ D'.pathsTo D'.root (D'.sink i), pathWeight D'.wt π) := by
          rw [hfrac_root, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : m, A i j * p i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hpath_le i) (hA_nonneg i j)
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hlow : ε ^ t * (1 - ε) ^ (2 * t - 1) ≤ ∑ i : m, A i j * p i := by
    have hcoeff_nonneg : 0 ≤ q ^ t * (1 - ε) ^ (t - 1) :=
      mul_nonneg (pow_nonneg hq0 t) (pow_nonneg h1e_pos.le (t - 1))
    calc
      ε ^ t * (1 - ε) ^ (2 * t - 1)
        ≤ q ^ t * (1 - ε) ^ (t - 1) := hfac_le
      _ ≤ q ^ t * (1 - ε) ^ (t - 1) * (D.c D.root j : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hcj_ge1 hcoeff_nonneg
      _ ≤ ∑ i : m, A i j * p i := hsum_Aij
  let S : Set m := {i : m | j ∈ rowNeighborhood A τ i}
  have hpointwise (i : m) : A i j * p i ≤ Set.indicator S p i + τ * p i := by
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi]
      have h1 : A i j * p i ≤ p i := by
        simpa using mul_le_mul_of_nonneg_right (hA_le_one i j) (hp_nonneg i)
      have h2 : 0 ≤ τ * p i := mul_nonneg hτ (hp_nonneg i)
      linarith
    · rw [Set.indicator_of_notMem hi, zero_add]
      have hlt : A i j < τ := by
        have hnot : ¬ (τ ≤ A i j) := by simpa [S, mem_rowNeighborhood_iff] using hi
        exact lt_of_not_ge hnot
      exact mul_le_mul_of_nonneg_right hlt.le (hp_nonneg i)
  have hsplit : ∑ i : m, A i j * p i ≤ (∑ i : m, Set.indicator S p i) + τ := by
    calc
      ∑ i : m, A i j * p i
        ≤ ∑ i : m, (Set.indicator S p i + τ * p i) :=
          Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ i : m, Set.indicator S p i) + τ * ∑ i : m, p i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : m, Set.indicator S p i) + τ := by rw [hp_sum, mul_one]
  have hcoe : (ps.weights : m → ℝ) = p :=
    funext fun i ↦ stdSimplexMk_weights p hp_nonneg hp_sum i
  rw [hcoe]
  change ε ^ t * (1 - ε) ^ (2 * t - 1) - τ ≤ ∑ i : m, Set.indicator S p i
  linarith

universe u v in
/-- **Row sampling distribution lemma.** Given an elementary rank-`t` (`1 ≤ t`) Chvátal–Gomory
cut `c_ℝ ⬝ᵥ y ≤ δ` (`0 ≤ c`, `1 ≤ δ < 1 / ε`, witnessed by `β < δ + 1` on
`iteratedCGClosure (t - 1) (packingPolytope A)`) for a matrix `A` (`[Nonempty m]`) with
`0 ≤ A i j ≤ 1` and threshold `0 ≤ τ`, there exists a simplex probability distribution
`p : Convexity.StdSimplex ℝ m` covering every support column `c j ≠ 0` in `rowNeighborhood A τ`
with probability at least `ε ^ t * (1 - ε) ^ (2 * t - 1) - τ`. -/
theorem exists_row_prob_of_elementary_cg_cut
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] [Nonempty m] {A : Matrix m n ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_le_one : ∀ i j, A i j ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) {c : n → ℤ} (hc : 0 ≤ c) {δ : ℤ} (hδ : 1 ≤ δ)
    {β ε : ℝ} (hε : 0 < ε) (hδ_lt : (δ : ℝ) < 1 / ε) (hβ_lt : β < (δ : ℝ) + 1)
    (hvalid : ∀ y ∈ iteratedCGClosure (t - 1) (packingPolytope A),
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ p : Convexity.StdSimplex ℝ m,
      ∀ j : n, c j ≠ 0 →
        ε ^ t * (1 - ε) ^ (2 * t - 1) - τ ≤
          ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A τ i} p.weights i := by
  obtain ⟨D, hDc, hDδ⟩ :=
    exists_derivationDAG_of_elementary_cg_cut.{u, v, u}
      hA_nonneg hA_le_one ht hc hδ hβ_lt hvalid
  have hroot : (D.δ D.root : ℝ) < 1 / ε := hDδ ▸ hδ_lt
  have hc_root : 0 ≤ D.c D.root := hDc ▸ hc
  obtain ⟨p, hcov⟩ :=
    exists_row_prob_of_nonHeavy_derivationDAG hA_nonneg hA_le_one ht D hε hroot hτ hc_root
  exact ⟨p, fun j hcj ↦ hcov j (hDc ▸ hcj)⟩

end SamplingDistribution

end Papers.arxiv_2607_09222
