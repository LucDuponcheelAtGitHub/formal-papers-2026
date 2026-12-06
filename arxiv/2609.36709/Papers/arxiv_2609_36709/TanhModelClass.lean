module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.PolynomialLeastSquares
public import Papers.arxiv_2609_36709.TanhPolyEmulation

/-!
# Handcrafted Tanh Neural Network Model Classes (`arXiv:2609.36709v2`)

Constructs the fixed-architecture `tanh` deep neural network model class $\mathcal{N}$ emulating
the sparse tensor-Legendre union $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$, proves its width
and depth bounds on out-of-distribution hyperrectangles $D_{\bm{\omega}}$, and establishes the
set-level bijection between decoded network realizations and the emulated space
$\mathcal{Q}_{\mathcal{S}; \hat{\mathcal{Y}}}$ under standard Lean axioms.

## Main declarations

- `polyCalSUnion` and `maxL1Degree`: multi-index union $\Gamma = \bigcup_{S \in \mathcal{S}} S$
  and maximum $\ell^1$-degree $m(\Gamma)$, with `maxL1Degree_polyCalSUnion_le` proving
  $m(\Gamma) \le \frac{\log k}{2 \log \omega_{\min}}$ for $\omega_{\min} > 1$.
- `baseTanhArch`, `baseZeroANN`, `baseBasisANN`, `basisScalarEval`, `annRealizeVec`,
  `dnoCoreANN`, `dnoClassArch`, `tanhDNOClass`, and `emulatedCalSSubspace`: fixed-architecture
  `tanh` model class $\mathcal{N} \subseteq \mathrm{ANN}$ of input dimension $d_{\mathcal{X}}$ and
  output dimension $d_{\mathcal{Y}}$, width/depth estimates, zero-network membership, and exact
  correspondence of decoded realizations with $\mathcal{Q}_{\mathcal{S}; \hat{\mathcal{Y}}}$.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§4.2`
`eq:Phi_NN_layers`, `thm:deep-learning-extrap`; `§5.2` `eq:DNN-training-prob-operators`,
`thm:operator-learning-extrap`) and `arXiv_supplement_renamed.tex` (`§A.5.1–A.5.2`,
`eq:poly-DNN-training`, `eq:N-width-bd`, `eq:N-depth-bd`, and Step 1 of `thm:opl-ood-app`) in
`arXiv:2609.36709v2`.
-/

public section

namespace Papers.arxiv_2609_36709

open scoped BigOperators
open Set NeuralNetwork

/-! ### 1. Multi-Index Union $\Gamma$ and Maximum $\ell^1$-Degree Bound $m(\Gamma)$ -/

section DegreeBound

/-- Multi-index union $\Gamma = \bigcup_{S \in \mathcal{S}} S$ across the finite model family
`polyCalSFinset w k`. -/
noncomputable def polyCalSUnion (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) : Finset (ℕ →₀ ℕ) :=
  (polyCalSFinset w k).biUnion id

theorem polyCalSUnion_def (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) :
    polyCalSUnion w k = (polyCalSFinset w k).biUnion id := by rfl

@[simp]
theorem mem_polyCalSUnion_iff {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {n : ℕ →₀ ℕ} :
    n ∈ polyCalSUnion w k ↔ ∃ S ∈ polyCalS w k, n ∈ S := by
  simp [polyCalSUnion_def]

/-- Every index set $S \in \mathcal{S}$ is contained in `polyCalSUnion w k`. -/
theorem subset_polyCalSUnion_of_mem_polyCalS {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ}
    {S : Finset (ℕ →₀ ℕ)} (hS : S ∈ polyCalS w k) :
    S ⊆ polyCalSUnion w k := fun _ hn ↦ mem_polyCalSUnion_iff.mpr ⟨S, hS, hn⟩

/-- Every multi-index in `polyCalSUnion w k` belongs to the anchored universe `polyLambda k`. -/
theorem mem_polyLambda_of_mem_polyCalSUnion {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {n : ℕ →₀ ℕ}
    (hn : n ∈ polyCalSUnion w k) : n ∈ polyLambda k := by
  obtain ⟨S, hS, hnS⟩ := mem_polyCalSUnion_iff.mp hn
  exact hS.1 n hnS

/-- Every multi-index in `polyCalSUnion w k` is supported in the first $\lceil k \rceil$
coordinates `Finset.range (Nat.ceil k)`. -/
theorem support_subset_range_of_mem_polyCalSUnion {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {n : ℕ →₀ ℕ}
    (hn : n ∈ polyCalSUnion w k) : n.support ⊆ Finset.range (Nat.ceil k) :=
  support_subset_range_of_mem_polyLambda (mem_polyLambda_of_mem_polyCalSUnion hn)

/-- Every multi-index $n \in \Gamma$ satisfies $w_n^2 \le k$. -/
theorem sq_weight_le_of_mem_polyCalSUnion {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {n : ℕ →₀ ℕ}
    (hn : n ∈ polyCalSUnion w k) : w n ^ 2 ≤ k := by
  obtain ⟨S, hS, hnS⟩ := mem_polyCalSUnion_iff.mp hn
  have hsingle : w n ^ 2 ≤ weightedCard w S := by
    rw [weightedCard_def]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (w m)) hnS
  exact hsingle.trans hS.2

/-- When $\bm{\omega} \ge \bm{1}$, every $S \in \mathcal{S}$ has cardinality at most
$\lceil k \rceil$. -/
theorem card_le_ceil_of_mem_polyCalS {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k : ℝ}
    {S : Finset (ℕ →₀ ℕ)} (hS : S ∈ polyCalS (oodWeight ω) k) :
    S.card ≤ Nat.ceil k := by
  have hle : (S.card : ℝ) ≤ (Nat.ceil k : ℝ) :=
    (card_le_weightedCard (one_le_oodWeight hω) S).trans (hS.2.trans (Nat.le_ceil k))
  exact_mod_cast hle

/-- Maximum $\ell^1$-degree $m(\Gamma) = \max_{\bm{n} \in \Gamma} \|\bm{n}\|_1$ of a finite
multi-index set $\Gamma \subset \mathcal{F}$. -/
def maxL1Degree (Γ : Finset (ℕ →₀ ℕ)) : ℕ :=
  Γ.sup fun n ↦ ∑ j ∈ n.support, n j

theorem maxL1Degree_def (Γ : Finset (ℕ →₀ ℕ)) :
    maxL1Degree Γ = Γ.sup fun n ↦ ∑ j ∈ n.support, n j := by rfl

@[simp]
theorem maxL1Degree_empty : maxL1Degree ∅ = 0 := by rfl

/-- Pointwise $\ell^1$-degree bound by `maxL1Degree Γ` for $n \in \Gamma$. -/
theorem le_maxL1Degree_of_mem {Γ : Finset (ℕ →₀ ℕ)} {n : ℕ →₀ ℕ} (hn : n ∈ Γ) :
    ∑ j ∈ n.support, n j ≤ maxL1Degree Γ :=
  Finset.le_sup (f := fun m : ℕ →₀ ℕ ↦ ∑ j ∈ m.support, m j) hn

/-- Product expansion of the squared out-of-distribution weight:
$w_{\bm{n}}^2 = \prod_{j \in \mathrm{supp}(\bm{n})} (2 n_j + 1) \zeta(\omega_j)^{2 n_j}$. -/
theorem oodWeight_sq_eq (ω : ℕ → ℝ) (n : ℕ →₀ ℕ) :
    oodWeight ω n ^ 2 =
      ∏ j ∈ n.support, (2 * (n j : ℝ) + 1) * (zeta (ω j)) ^ (2 * n j) := by
  rw [oodWeight_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (n j) 2]

private lemma one_add_two_sum_le_prod_two_mul_add_one (s : Finset ℕ) (a : ℕ → ℕ) :
    1 + 2 * ∑ j ∈ s, a j ≤ ∏ j ∈ s, (2 * a j + 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    calc 1 + 2 * (a x + ∑ j ∈ t, a j)
        = 2 * a x + (1 + 2 * ∑ j ∈ t, a j) := by ring
      _ ≤ 2 * a x * (1 + 2 * ∑ j ∈ t, a j) + 1 * (1 + 2 * ∑ j ∈ t, a j) := by
          have hpos : 1 ≤ 1 + 2 * ∑ j ∈ t, a j := by omega
          rw [one_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right (2 * a x) hpos) _
      _ = (2 * a x + 1) * (1 + 2 * ∑ j ∈ t, a j) := by ring
      _ ≤ (2 * a x + 1) * ∏ j ∈ t, (2 * a j + 1) := Nat.mul_le_mul_left _ ih

/-- Lower bound $\omega_{\min}^{2 \|\bm{n}\|_1} \le w_{\bm{n}}^2$ whenever $0 \le \omega_{\min}
\le \omega_j$ for all $j$. -/
theorem pow_two_l1Degree_le_oodWeight_sq {ω : ℕ → ℝ} {ω_min : ℝ} (hω_nn : 0 ≤ ω_min)
    (hω_min : ∀ j, ω_min ≤ ω j) (n : ℕ →₀ ℕ) :
    ω_min ^ (2 * ∑ j ∈ n.support, n j) ≤ oodWeight ω n ^ 2 := by
  rw [oodWeight_sq_eq, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hω_nn _) fun j _ ↦ ?_
  have h1 : ω_min ≤ zeta (ω j) := (hω_min j).trans (self_le_zeta (ω j))
  have hpow : ω_min ^ (2 * n j) ≤ (zeta (ω j)) ^ (2 * n j) := pow_le_pow_left₀ hω_nn h1 _
  have hfac : (1 : ℝ) ≤ 2 * (n j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n j)]
  calc ω_min ^ (2 * n j)
      = 1 * ω_min ^ (2 * n j) := (one_mul _).symm
    _ ≤ (2 * (n j : ℝ) + 1) * (zeta (ω j)) ^ (2 * n j) :=
        mul_le_mul hfac hpow (pow_nonneg hω_nn _) (by positivity)

/-- Combined algebraic-exponential lower bound
$\|\bm{n}\|_1 \exp(2 \|\bm{n}\|_1 \log \omega_{\min}) \le w_{\bm{n}}^2$ for $\omega_{\min} > 0$
and $\omega_j \ge \omega_{\min}$. -/
theorem l1Degree_mul_exp_le_oodWeight_sq {ω : ℕ → ℝ} {ω_min : ℝ} (hω_pos : 0 < ω_min)
    (hω_min : ∀ j, ω_min ≤ ω j) (n : ℕ →₀ ℕ) :
    ((∑ j ∈ n.support, n j : ℕ) : ℝ) *
        Real.exp (2 * ((∑ j ∈ n.support, n j : ℕ) : ℝ) * Real.log ω_min) ≤
      oodWeight ω n ^ 2 := by
  have hexp : Real.exp (2 * ((∑ j ∈ n.support, n j : ℕ) : ℝ) * Real.log ω_min) =
      ω_min ^ (2 * ∑ j ∈ n.support, n j) := by
    rw [show 2 * ((∑ j ∈ n.support, n j : ℕ) : ℝ) * Real.log ω_min =
        ((2 * ∑ j ∈ n.support, n j : ℕ) : ℝ) * Real.log ω_min by push_cast; ring,
      mul_comm, Real.exp_mul, Real.exp_log hω_pos, Real.rpow_natCast]
  rw [hexp, oodWeight_sq_eq, Finset.prod_mul_distrib]
  have hdeg_nat : ∑ j ∈ n.support, n j ≤ ∏ j ∈ n.support, (2 * n j + 1) := by
    have h := one_add_two_sum_le_prod_two_mul_add_one n.support n
    omega
  have hdeg : ((∑ j ∈ n.support, n j : ℕ) : ℝ) ≤ ∏ j ∈ n.support, (2 * (n j : ℝ) + 1) := by
    exact_mod_cast hdeg_nat
  have hpow : ω_min ^ (2 * ∑ j ∈ n.support, n j) ≤
      ∏ j ∈ n.support, (zeta (ω j)) ^ (2 * n j) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hω_pos.le _) fun j _ ↦
      pow_le_pow_left₀ hω_pos.le ((hω_min j).trans (self_le_zeta (ω j))) _
  exact mul_le_mul hdeg hpow (pow_nonneg hω_pos.le _)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma l1Degree_le_of_oodWeight_sq_le {ω : ℕ → ℝ} {ω_min k : ℝ} (hω_gt1 : 1 < ω_min)
    (hω_min : ∀ j, ω_min ≤ ω j) {n : ℕ →₀ ℕ} (hwk : oodWeight ω n ^ 2 ≤ k) :
    ((∑ j ∈ n.support, n j : ℕ) : ℝ) ≤ Real.log k / (2 * Real.log ω_min) := by
  have hω_pos : 0 < ω_min := zero_lt_one.trans hω_gt1
  have hpow_le : ω_min ^ (2 * ∑ j ∈ n.support, n j) ≤ k :=
    (pow_two_l1Degree_le_oodWeight_sq hω_pos.le hω_min n).trans hwk
  have hpow_pos : 0 < ω_min ^ (2 * ∑ j ∈ n.support, n j) := pow_pos hω_pos _
  have hlog_le : Real.log (ω_min ^ (2 * ∑ j ∈ n.support, n j)) ≤ Real.log k :=
    Real.log_le_log hpow_pos hpow_le
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog_le
  have hlog_pos : 0 < 2 * Real.log ω_min := mul_pos two_pos (Real.log_pos hω_gt1)
  rw [le_div_iff₀ hlog_pos]
  linarith

/-- Uniform $\ell^1$-degree bound $m(\Gamma) \le \frac{\log k}{2 \log \omega_{\min}}$ for
$\Gamma = \bigcup_{S \in \mathcal{S}} S$ under $\omega_{\min} > 1$, $\omega_j \ge \omega_{\min}$,
and $k \ge 1$. -/
theorem maxL1Degree_polyCalSUnion_le {ω : ℕ → ℝ} {ω_min k : ℝ} (hk : 1 ≤ k)
    (hω_gt1 : 1 < ω_min) (hω_min : ∀ j, ω_min ≤ ω j) :
    (maxL1Degree (polyCalSUnion (oodWeight ω) k) : ℝ) ≤
      Real.log k / (2 * Real.log ω_min) := by
  let Γ := polyCalSUnion (oodWeight ω) k
  by_cases hne : Γ.Nonempty
  · obtain ⟨n, hn, hsup⟩ :=
      Finset.exists_mem_eq_sup Γ hne (fun m : ℕ →₀ ℕ ↦ ∑ j ∈ m.support, m j)
    have hdeg : maxL1Degree Γ = ∑ j ∈ n.support, n j := by
      rw [maxL1Degree_def, hsup]
    rw [hdeg]
    exact l1Degree_le_of_oodWeight_sq_le hω_gt1 hω_min (sq_weight_le_of_mem_polyCalSUnion hn)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdeg : maxL1Degree Γ = 0 := by
      rw [hne, maxL1Degree_empty]
    rw [hdeg, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg hk) (mul_nonneg zero_le_two (Real.log_pos hω_gt1).le)

end DegreeBound

/-! ### 2. Handcrafted Tanh DNN Model Class $\mathcal{N}$ and Emulated Space $\mathcal{Q}$ -/

section TanhModelClass

private lemma base_emulation_exists (ω : ℕ → ℝ) (k : ℝ) :
    let mΓ := (polyCalSUnion (oodWeight ω) k).sup (fun n ↦ ∑ j ∈ n.support, n j)
    ∃ arch : List ℕ,
      (∀ Φ : NeuralNetwork.ANN, Φ.dims = arch →
        Φ.inDim = Nat.ceil k ∧ Φ.outDim = 1 ∧ (0 < Nat.ceil k → Φ.HasPosDims) ∧
        annWidth Φ ≤ 4 * mΓ ∧
        (annDepth Φ : ℝ) ≤ (2 / Real.log 2) * max 0 (Real.log (mΓ : ℝ)) ∧
        (mΓ ≤ 1 → annDepth Φ = 0)) ∧
      (∃ Z : NeuralNetwork.ANN, ∃ (hin : Z.inDim = Nat.ceil k) (hout : Z.outDim = 1),
        Z.dims = arch ∧ ∀ x : ℕ → ℝ, annRealizeScalar Z hin hout x = 0) ∧
      (∀ (δ : ℝ), 0 < δ → ∀ (ω' : ℕ → ℝ), (∀ j, 1 ≤ ω' j) →
        ∀ n ∈ polyCalSUnion (oodWeight ω) k,
          ∃ N : NeuralNetwork.ANN, ∃ (hin : N.inDim = Nat.ceil k) (hout : N.outDim = 1),
            N.dims = arch ∧
            ∀ x ∈ hyperrectBox ω',
              |annRealizeScalar N hin hout x - tensorLegPoly n x| ≤ δ) :=
  exists_tanh_ann_family_approx_tensorLegPoly (Nat.ceil k)
    (polyCalSUnion (oodWeight ω) k)
    (fun _ hn ↦ support_subset_range_of_mem_polyCalSUnion hn)

/-- Fixed architecture dimension list of the scalar basis `tanh` emulation family $\mathcal{N}_o$
on $\mathbb{R}^{\lceil k \rceil} \to \mathbb{R}$. -/
noncomputable def baseTanhArch (ω : ℕ → ℝ) (k : ℝ) : List ℕ :=
  Classical.choose (base_emulation_exists ω k)

private lemma baseTanhArch_def (ω : ℕ → ℝ) (k : ℝ) :
    baseTanhArch ω k = Classical.choose (base_emulation_exists ω k) := rfl

private lemma baseTanhArch_spec (ω : ℕ → ℝ) (k : ℝ) :
    let mΓ := (polyCalSUnion (oodWeight ω) k).sup (fun n ↦ ∑ j ∈ n.support, n j)
    (∀ Φ : NeuralNetwork.ANN, Φ.dims = baseTanhArch ω k →
      Φ.inDim = Nat.ceil k ∧ Φ.outDim = 1 ∧ (0 < Nat.ceil k → Φ.HasPosDims) ∧
      annWidth Φ ≤ 4 * mΓ ∧
      (annDepth Φ : ℝ) ≤ (2 / Real.log 2) * max 0 (Real.log (mΓ : ℝ)) ∧
      (mΓ ≤ 1 → annDepth Φ = 0)) ∧
    (∃ Z : NeuralNetwork.ANN, ∃ (hin : Z.inDim = Nat.ceil k) (hout : Z.outDim = 1),
      Z.dims = baseTanhArch ω k ∧ ∀ x : ℕ → ℝ, annRealizeScalar Z hin hout x = 0) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (ω' : ℕ → ℝ), (∀ j, 1 ≤ ω' j) →
      ∀ n ∈ polyCalSUnion (oodWeight ω) k,
        ∃ N : NeuralNetwork.ANN, ∃ (hin : N.inDim = Nat.ceil k) (hout : N.outDim = 1),
          N.dims = baseTanhArch ω k ∧
          ∀ x ∈ hyperrectBox ω',
            |annRealizeScalar N hin hout x - tensorLegPoly n x| ≤ δ) :=
  Classical.choose_spec (base_emulation_exists ω k)

/-- Canonical zero neural network $0 \in \mathcal{N}_o$ sharing architecture `baseTanhArch ω k`. -/
noncomputable def baseZeroANN (ω : ℕ → ℝ) (k : ℝ) : NeuralNetwork.ANN :=
  Classical.choose (baseTanhArch_spec ω k).2.1

private lemma baseZeroANN_def (ω : ℕ → ℝ) (k : ℝ) :
    baseZeroANN ω k = Classical.choose (baseTanhArch_spec ω k).2.1 := rfl

private lemma baseZeroANN_spec (ω : ℕ → ℝ) (k : ℝ) :
    ∃ (hin : (baseZeroANN ω k).inDim = Nat.ceil k) (hout : (baseZeroANN ω k).outDim = 1),
      (baseZeroANN ω k).dims = baseTanhArch ω k ∧
      ∀ x : ℕ → ℝ, annRealizeScalar (baseZeroANN ω k) hin hout x = 0 :=
  Classical.choose_spec (baseTanhArch_spec ω k).2.1

/-- `baseZeroANN ω k` has architecture `baseTanhArch ω k`. -/
theorem dims_baseZeroANN (ω : ℕ → ℝ) (k : ℝ) :
    (baseZeroANN ω k).dims = baseTanhArch ω k := by
  obtain ⟨_, _, hdims, _⟩ := baseZeroANN_spec ω k
  exact hdims

/-- Input dimension of `baseZeroANN ω k` is `Nat.ceil k`. -/
@[simp]
theorem inDim_baseZeroANN (ω : ℕ → ℝ) (k : ℝ) :
    (baseZeroANN ω k).inDim = Nat.ceil k :=
  ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).1

/-- Output dimension of `baseZeroANN ω k` is `1`. -/
@[simp]
theorem outDim_baseZeroANN (ω : ℕ → ℝ) (k : ℝ) :
    (baseZeroANN ω k).outDim = 1 :=
  ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).2.1

/-- `baseZeroANN ω k` realizes the identically zero scalar function on $\mathbb{R}^{\mathbb{N}}$. -/
@[simp]
theorem annRealizeScalar_baseZeroANN (ω : ℕ → ℝ) (k : ℝ) (x : ℕ → ℝ) :
    annRealizeScalar (baseZeroANN ω k) (inDim_baseZeroANN ω k) (outDim_baseZeroANN ω k) x = 0 := by
  obtain ⟨_, _, _, hzero⟩ := baseZeroANN_spec ω k
  exact hzero x

/-- Width of `baseZeroANN ω k` is bounded by $4 m(\Gamma)$. -/
theorem annWidth_baseZeroANN_le (ω : ℕ → ℝ) (k : ℝ) :
    annWidth (baseZeroANN ω k) ≤ 4 * maxL1Degree (polyCalSUnion (oodWeight ω) k) := by
  rw [maxL1Degree_def]
  exact ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).2.2.2.1

/-- Depth of `baseZeroANN ω k` is bounded by $(2 / \log 2) \max(0, \log m(\Gamma))$. -/
theorem annDepth_baseZeroANN_le (ω : ℕ → ℝ) (k : ℝ) :
    (annDepth (baseZeroANN ω k) : ℝ) ≤
      (2 / Real.log 2) *
        max 0 (Real.log (maxL1Degree (polyCalSUnion (oodWeight ω) k) : ℝ)) := by
  rw [maxL1Degree_def]
  exact ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).2.2.2.2.1

/-- Depth of `baseZeroANN ω k` vanishes whenever $m(\Gamma) \le 1$. -/
theorem annDepth_baseZeroANN_eq_zero_of_le_one {ω : ℕ → ℝ} {k : ℝ}
    (hm : maxL1Degree (polyCalSUnion (oodWeight ω) k) ≤ 1) :
    annDepth (baseZeroANN ω k) = 0 := by
  rw [maxL1Degree_def] at hm
  exact ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).2.2.2.2.2 hm

/-- Basis `tanh` neural network $N_{\bm{n}} \in \mathcal{N}_o$ approximating $\Psi_{\bm{n}}$ to
uniform tolerance $\delta > 0$ on $D_{\bm{\omega}}$ for $\bm{n} \in \Gamma$ (falling back to
`baseZeroANN ω k` outside the active regime so the architecture is unconditionally uniform). -/
noncomputable def baseBasisANN (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) : NeuralNetwork.ANN := by
  classical
  exact if h : 0 < δ ∧ (∀ j, 1 ≤ ω j) ∧ n ∈ polyCalSUnion (oodWeight ω) k then
    Classical.choose ((baseTanhArch_spec ω k).2.2 δ h.1 ω h.2.1 n h.2.2)
  else
    baseZeroANN ω k

private lemma baseBasisANN_def (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    baseBasisANN ω k δ n = by
      classical
      exact if h : 0 < δ ∧ (∀ j, 1 ≤ ω j) ∧ n ∈ polyCalSUnion (oodWeight ω) k then
        Classical.choose ((baseTanhArch_spec ω k).2.2 δ h.1 ω h.2.1 n h.2.2)
      else
        baseZeroANN ω k := rfl

/-- Every `baseBasisANN ω k δ n` shares the exact dimension list `baseTanhArch ω k`. -/
theorem dims_baseBasisANN (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    (baseBasisANN ω k δ n).dims = baseTanhArch ω k := by
  classical
  rw [baseBasisANN_def]
  split_ifs with h
  · obtain ⟨_, _, hdims, _⟩ :=
      Classical.choose_spec ((baseTanhArch_spec ω k).2.2 δ h.1 ω h.2.1 n h.2.2)
    exact hdims
  · exact dims_baseZeroANN ω k

/-- Input dimension of `baseBasisANN ω k δ n` is `Nat.ceil k`. -/
@[simp]
theorem inDim_baseBasisANN (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    (baseBasisANN ω k δ n).inDim = Nat.ceil k :=
  ((baseTanhArch_spec ω k).1 (baseBasisANN ω k δ n) (dims_baseBasisANN ω k δ n)).1

/-- Output dimension of `baseBasisANN ω k δ n` is `1`. -/
@[simp]
theorem outDim_baseBasisANN (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    (baseBasisANN ω k δ n).outDim = 1 :=
  ((baseTanhArch_spec ω k).1 (baseBasisANN ω k δ n) (dims_baseBasisANN ω k δ n)).2.1

/-- Scalar evaluation $x \mapsto N_{\bm{n}}(x_{[\lceil k \rceil]})$ of `baseBasisANN ω k δ n` on
$\mathbb{R}^{\mathbb{N}}$. -/
noncomputable def basisScalarEval (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) (x : ℕ → ℝ) : ℝ :=
  annRealizeScalar (baseBasisANN ω k δ n) (inDim_baseBasisANN ω k δ n)
    (outDim_baseBasisANN ω k δ n) x

theorem basisScalarEval_def (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    basisScalarEval ω k δ n = fun x ↦
      annRealizeScalar (baseBasisANN ω k δ n) (inDim_baseBasisANN ω k δ n)
        (outDim_baseBasisANN ω k δ n) x := by rfl

@[simp]
theorem basisScalarEval_apply (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) (x : ℕ → ℝ) :
    basisScalarEval ω k δ n x =
      annRealizeScalar (baseBasisANN ω k δ n) (inDim_baseBasisANN ω k δ n)
        (outDim_baseBasisANN ω k δ n) x := by rfl

/-- Continuity of `basisScalarEval ω k δ n` in the product topology on $\mathbb{R}^{\mathbb{N}}$. -/
theorem continuous_basisScalarEval (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ) :
    Continuous (basisScalarEval ω k δ n) := by
  have htrunc : Continuous (truncCoords (Nat.ceil k)) :=
    continuous_pi fun i ↦ continuous_apply (i : ℕ)
  have hreal := ANN.continuous_realizeAt (baseBasisANN ω k δ n) Real.continuous_tanh
    (inDim_baseBasisANN ω k δ n) (outDim_baseBasisANN ω k δ n)
  rw [basisScalarEval_def]
  exact (continuous_apply (0 : Fin 1)).comp (hreal.comp htrunc)

/-- `basisScalarEval ω k δ n` depends only on the first $\lceil k \rceil$ coordinates of $x$. -/
theorem basisScalarEval_eq_of_truncCoords_eq (ω : ℕ → ℝ) (k δ : ℝ) (n : ℕ →₀ ℕ)
    {x y : ℕ → ℝ} (hxy : truncCoords (Nat.ceil k) x = truncCoords (Nat.ceil k) y) :
    basisScalarEval ω k δ n x = basisScalarEval ω k δ n y := by
  simp only [basisScalarEval_apply, annRealizeScalar_def, hxy]

/-- Uniform approximation $|N_{\bm{n}}(\bm{x}) - \Psi_{\bm{n}}(\bm{x})| \le \delta$ on
$D_{\bm{\omega}}$ for $\bm{n} \in \Gamma$. -/
theorem abs_basisScalarEval_sub_tensorLegPoly_le {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j)
    {k δ : ℝ} (hδ : 0 < δ) {n : ℕ →₀ ℕ} (hn : n ∈ polyCalSUnion (oodWeight ω) k)
    {x : ℕ → ℝ} (hx : x ∈ hyperrectBox ω) :
    |basisScalarEval ω k δ n x - tensorLegPoly n x| ≤ δ := by
  classical
  have hcond : 0 < δ ∧ (∀ j, 1 ≤ ω j) ∧ n ∈ polyCalSUnion (oodWeight ω) k := ⟨hδ, hω, hn⟩
  have heq : baseBasisANN ω k δ n =
      Classical.choose ((baseTanhArch_spec ω k).2.2 δ hδ ω hω n hn) := by
    rw [baseBasisANN_def]
    split_ifs
    rfl
  obtain ⟨hin, hout, _, happrox⟩ :=
    Classical.choose_spec ((baseTanhArch_spec ω k).2.2 δ hδ ω hω n hn)
  have hval : basisScalarEval ω k δ n x =
      annRealizeScalar (Classical.choose ((baseTanhArch_spec ω k).2.2 δ hδ ω hω n hn))
        hin hout x := by
    clear happrox
    rw [basisScalarEval_apply, annRealizeScalar_def, annRealizeScalar_def]
    revert hin hout
    rw [← heq]
    intro hin hout
    rfl
  rw [hval]
  exact happrox x hx

/-- Totalized vector evaluation of a neural network $\Phi$ at input dimension $d_{\mathcal{X}}$ and
output dimension $d_{\mathcal{Y}}$ under `Real.tanh` activation (`0` if dimensions mismatch),
allowing optimization objectives $J : \mathrm{ANN} \to \mathbb{R}$ over fixed-architecture
subsets. -/
noncomputable def annRealizeVec (d_X d_Y : ℕ) (Φ : NeuralNetwork.ANN)
    (z : Fin d_X → ℝ) : Fin d_Y → ℝ :=
  if h : Φ.inDim = d_X ∧ Φ.outDim = d_Y then
    Φ.realizeAt Real.tanh h.1 h.2 z
  else 0

theorem annRealizeVec_def (d_X d_Y : ℕ) (Φ : NeuralNetwork.ANN) :
    annRealizeVec d_X d_Y Φ = fun z ↦
      if h : Φ.inDim = d_X ∧ Φ.outDim = d_Y then
        Φ.realizeAt Real.tanh h.1 h.2 z
      else 0 := by rfl

theorem annRealizeVec_eq_realizeAt {d_X d_Y : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d_X) (hout : Φ.outDim = d_Y) (z : Fin d_X → ℝ) :
    annRealizeVec d_X d_Y Φ z = Φ.realizeAt Real.tanh hin hout z := by
  rw [annRealizeVec_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hin, hout⟩ h

/-- Continuity of `annRealizeVec d_X d_Y Φ` on `Fin d_X → ℝ`. -/
theorem continuous_annRealizeVec (d_X d_Y : ℕ) (Φ : NeuralNetwork.ANN) :
    Continuous (annRealizeVec d_X d_Y Φ) := by
  rw [annRealizeVec_def]
  by_cases h : Φ.inDim = d_X ∧ Φ.outDim = d_Y
  · simp only [h, and_self, ↓reduceDIte]
    exact ANN.continuous_realizeAt Φ Real.continuous_tanh h.1 h.2
  · simp only [h, ↓reduceDIte]
    exact continuous_const

private def broadcastTruncMatrix (K d_X : ℕ) : Matrix (Fin (K * K)) (Fin d_X) ℝ :=
  Matrix.of fun r j ↦ if (finProdFinEquiv.symm r).2.val = j.val then 1 else 0

private lemma mulVec_broadcastTruncMatrix {K d_X : ℕ} (hk : K ≤ d_X) (z : Fin d_X → ℝ) :
    (broadcastTruncMatrix K d_X).mulVec z =
      concatVec (fun _ : Fin K ↦ fun l : Fin K ↦ z ⟨l.val, l.isLt.trans_le hk⟩) := by
  ext r
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [concatVec_apply]
  simp only [broadcastTruncMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Equiv.symm_apply_apply]
  let j₀ : Fin d_X := ⟨l.val, l.isLt.trans_le hk⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    have hval : l.val ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
    simp [hval]
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

private def reshapeOutMatrix {d_Y K : ℕ} (C : Matrix (Fin d_Y) (Fin K) ℝ) :
    Matrix (Fin d_Y) (Fin (K * 1)) ℝ :=
  Matrix.of fun r c ↦ C r (finProdFinEquiv.symm c).1

private lemma mulVec_reshapeOutMatrix {d_Y K : ℕ} (C : Matrix (Fin d_Y) (Fin K) ℝ)
    (v : Fin K → Fin 1 → ℝ) :
    (reshapeOutMatrix C).mulVec (concatVec v) =
      ∑ i : Fin K, (v i 0) • fun r : Fin d_Y ↦ C r i := by
  ext r
  simp only [reshapeOutMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_one, Equiv.symm_apply_apply, concatVec_apply, mul_comm]

private noncomputable def dnoStackFamily (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (i : Fin (Nat.ceil k)) : NeuralNetwork.ANN := by
  classical
  exact if hi : i.val < S.card then
    baseBasisANN ω k δ (S.equivFin.symm ⟨i.val, hi⟩).1
  else
    baseZeroANN ω k

private lemma dims_dnoStackFamily (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (i : Fin (Nat.ceil k)) :
    (dnoStackFamily ω k δ S i).dims = baseTanhArch ω k := by
  classical
  dsimp only [dnoStackFamily]
  split_ifs with hi
  · exact dims_baseBasisANN ω k δ _
  · exact dims_baseZeroANN ω k

private lemma length_dnoStackFamily (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (i : Fin (Nat.ceil k)) :
    (dnoStackFamily ω k δ S i).length = (baseZeroANN ω k).length :=
  ANN.length_eq_of_dims_eq ((dims_dnoStackFamily ω k δ S i).trans (dims_baseZeroANN ω k).symm)

private lemma inDim_dnoStackFamily (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (i : Fin (Nat.ceil k)) :
    (dnoStackFamily ω k δ S i).inDim = Nat.ceil k :=
  (ANN.inDim_eq_of_dims_eq
    ((dims_dnoStackFamily ω k δ S i).trans (dims_baseZeroANN ω k).symm)).trans
    (inDim_baseZeroANN ω k)

private lemma outDim_dnoStackFamily (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (i : Fin (Nat.ceil k)) :
    (dnoStackFamily ω k δ S i).outDim = 1 :=
  (ANN.outDim_eq_of_dims_eq
    ((dims_dnoStackFamily ω k δ S i).trans (dims_baseZeroANN ω k).symm)).trans
    (outDim_baseZeroANN ω k)

private noncomputable def dnoParallelStack (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ)) :
    NeuralNetwork.ANN :=
  ANN.parallelizeConstInOut (baseZeroANN ω k).length (Nat.ceil k) 1
    (dnoStackFamily ω k δ S)
    (length_dnoStackFamily ω k δ S)
    (inDim_dnoStackFamily ω k δ S)
    (outDim_dnoStackFamily ω k δ S)

private lemma dims_dnoParallelStack (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ)) :
    (dnoParallelStack ω k δ S).dims =
      List.ofFn (fun j : Fin ((baseZeroANN ω k).length + 1) ↦
        Nat.ceil k * (baseZeroANN ω k).dimAt j) := by
  let L := (baseZeroANN ω k).length
  have hLpos : 1 ≤ L := ANN.one_le_length _
  let P := dnoParallelStack ω k δ S
  have hPL : P.length = L :=
    ANN.length_parallelizeConstInOut hLpos (Nat.ceil k) 1 _ _ _ _
  rw [ANN.dims_eq_ofFn_dimAt P]
  refine List.ext_getElem (by simp [hPL, L]) fun j hj₁ hj₂ ↦ ?_
  simp only [List.getElem_ofFn]
  have hj_le : j ≤ L := by simp [hPL, L] at hj₁; omega
  exact ANN.dimAt_parallelizeConstInOut_of_eq hLpos (Nat.ceil k) 1
    ((baseZeroANN ω k).dimAt j) _ _ _ _ hj_le fun i ↦
      ANN.dimAt_eq_of_dims_eq
        ((dims_dnoStackFamily ω k δ S i).trans (dims_baseZeroANN ω k).symm) j

private lemma dnoCore_in_eq (ω : ℕ → ℝ) (k : ℝ) (d_X : ℕ) (δ : ℝ) (S : Finset (ℕ →₀ ℕ)) :
    (dnoParallelStack ω k δ S).inDim =
      (ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X)).outDim := by
  rw [dnoParallelStack, ANN.inDim_parallelizeConstInOut, ANN.outDim_matrixANN]

private lemma dnoCore_out_eq (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    (ANN.matrixANN (reshapeOutMatrix C)).inDim =
      ((dnoParallelStack ω k δ S).comp
        (ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
        (dnoCore_in_eq ω k d_X δ S)).outDim := by
  rw [ANN.inDim_matrixANN, ANN.outDim_comp, dnoParallelStack, ANN.outDim_parallelizeConstInOut]

/-- Core feedforward `tanh` network $N = \bm{C} [N_{\bm{n}_1}, \dots, N_{\bm{n}_{|S|}}, 0, \dots,
0]^\top : \mathbb{R}^{d_{\mathcal{X}}} \to \mathbb{R}^{d_{\mathcal{Y}}}$ constructed by
precomposing the parallelized basis stack with coordinate broadcast-truncation and postcomposing
with output matrix $\bm{C} \in \mathbb{R}^{d_{\mathcal{Y}} \times \lceil k \rceil}$. -/
noncomputable def dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) : NeuralNetwork.ANN :=
  (ANN.matrixANN (reshapeOutMatrix C)).comp
    ((dnoParallelStack ω k δ S).comp
      (ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
      (dnoCore_in_eq ω k d_X δ S))
    (dnoCore_out_eq ω k d_X d_Y δ S C)

private lemma dnoCoreANN_def (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    dnoCoreANN ω k d_X d_Y δ S C =
      (ANN.matrixANN (reshapeOutMatrix C)).comp
        ((dnoParallelStack ω k δ S).comp
          (ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
          (dnoCore_in_eq ω k d_X δ S))
        (dnoCore_out_eq ω k d_X d_Y δ S C) := rfl

/-- Input dimension of `dnoCoreANN` is $d_{\mathcal{X}}$. -/
@[simp]
theorem inDim_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    (dnoCoreANN ω k d_X d_Y δ S C).inDim = d_X := by
  rw [dnoCoreANN_def, ANN.inDim_comp, ANN.inDim_comp, ANN.inDim_matrixANN]

/-- Output dimension of `dnoCoreANN` is $d_{\mathcal{Y}}$. -/
@[simp]
theorem outDim_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    (dnoCoreANN ω k d_X d_Y δ S C).outDim = d_Y := by
  rw [dnoCoreANN_def, ANN.outDim_comp, ANN.outDim_matrixANN]

/-- Fixed layer-dimension list shared by every network in `tanhDNOClass ω k d_X d_Y δ`,
independent of the active index set $S$, output matrix $\bm{C}$, and tolerance $\delta$. -/
noncomputable def dnoClassArch (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) : List ℕ :=
  (d_X :: (List.ofFn (fun j : Fin ((baseZeroANN ω k).length + 1) ↦
    Nat.ceil k * (baseZeroANN ω k).dimAt j)).tail).dropLast ++ [d_Y]

theorem dnoClassArch_def (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) :
    dnoClassArch ω k d_X d_Y =
      (d_X :: (List.ofFn (fun j : Fin ((baseZeroANN ω k).length + 1) ↦
        Nat.ceil k * (baseZeroANN ω k).dimAt j)).tail).dropLast ++ [d_Y] := by rfl

/-- Every `dnoCoreANN ω k d_X d_Y δ S C` has the exact architecture `dnoClassArch ω k d_X d_Y`. -/
theorem dims_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    (dnoCoreANN ω k d_X d_Y δ S C).dims = dnoClassArch ω k d_X d_Y := by
  rw [dnoCoreANN_def, ANN.dims_matrixANN_comp, ANN.dims_comp_matrixANN,
    dims_dnoParallelStack, dnoClassArch_def]

/-- Hidden-layer width of `dnoCoreANN` equals $\lceil k \rceil \cdot \mathrm{width}(Z_o)$. -/
theorem annWidth_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    annWidth (dnoCoreANN ω k d_X d_Y δ S C) =
      Nat.ceil k * annWidth (baseZeroANN ω k) := by
  rw [dnoCoreANN_def, annWidth_matrixANN_comp, annWidth_comp_matrixANN]
  exact annWidth_parallelizeConstInOut (ANN.one_le_length _) _ _ _ _
    (baseZeroANN ω k) rfl fun i j _ _ ↦
      ANN.dimAt_eq_of_dims_eq
        ((dims_dnoStackFamily ω k δ S i).trans (dims_baseZeroANN ω k).symm) j

/-- Hidden-layer depth of `dnoCoreANN` equals $\mathrm{depth}(Z_o)$. -/
theorem annDepth_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) :
    annDepth (dnoCoreANN ω k d_X d_Y δ S C) = annDepth (baseZeroANN ω k) := by
  rw [dnoCoreANN_def, annDepth_matrixANN_comp, annDepth_comp_matrixANN, dnoParallelStack,
    annDepth_parallelizeConstInOut (ANN.one_le_length _), annDepth_def, ANN.hiddenLength_def]

/-- Handcrafted `tanh` neural-network model class $\mathcal{N}$ parameterized by active index sets
$S \in \mathcal{S}$ and output matrices $\bm{C} \in \mathbb{R}^{d_{\mathcal{Y}} \times \lceil k
\rceil}$, all sharing the fixed architecture `dnoClassArch ω k d_X d_Y`. -/
noncomputable def tanhDNOClass (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ) :
    Set NeuralNetwork.ANN :=
  {Φ | ∃ S ∈ polyCalS (oodWeight ω) k, ∃ C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ,
    Φ = dnoCoreANN ω k d_X d_Y δ S C}

theorem tanhDNOClass_def (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ) :
    tanhDNOClass ω k d_X d_Y δ =
      {Φ | ∃ S ∈ polyCalS (oodWeight ω) k, ∃ C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ,
        Φ = dnoCoreANN ω k d_X d_Y δ S C} := by rfl

@[simp]
theorem mem_tanhDNOClass_iff {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} :
    Φ ∈ tanhDNOClass ω k d_X d_Y δ ↔
      ∃ S ∈ polyCalS (oodWeight ω) k, ∃ C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ,
        Φ = dnoCoreANN ω k d_X d_Y δ S C := by rfl

/-- Every $\Phi \in \mathcal{N}$ has fixed architecture `dnoClassArch ω k d_X d_Y`. -/
theorem dims_of_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    Φ.dims = dnoClassArch ω k d_X d_Y := by
  obtain ⟨S, _, C, rfl⟩ := hΦ
  exact dims_dnoCoreANN ω k d_X d_Y δ S C

/-- Every $\Phi \in \mathcal{N}$ has input dimension $d_{\mathcal{X}}$. -/
theorem inDim_of_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    Φ.inDim = d_X := by
  obtain ⟨_, _, _, rfl⟩ := hΦ
  exact inDim_dnoCoreANN _ _ _ _ _ _ _

/-- Every $\Phi \in \mathcal{N}$ has output dimension $d_{\mathcal{Y}}$. -/
theorem outDim_of_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    Φ.outDim = d_Y := by
  obtain ⟨_, _, _, rfl⟩ := hΦ
  exact outDim_dnoCoreANN _ _ _ _ _ _ _

/-- When $k > 0$, $d_{\mathcal{X}} > 0$, and $d_{\mathcal{Y}} > 0$, every network in
`tanhDNOClass ω k d_X d_Y δ` has strictly positive layer dimensions `HasPosDims`. -/
theorem hasPosDims_of_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    {d_X d_Y : ℕ} (hd_X : 0 < d_X) (hd_Y : 0 < d_Y) {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    Φ.HasPosDims := by
  obtain ⟨S, _, C, rfl⟩ := hΦ
  have hK : 0 < Nat.ceil k := Nat.ceil_pos.mpr hk
  have hZpos : (baseZeroANN ω k).HasPosDims :=
    ((baseTanhArch_spec ω k).1 (baseZeroANN ω k) (dims_baseZeroANN ω k)).2.2.1 hK
  have hstack_pos : (dnoParallelStack ω k δ S).HasPosDims := by
    rw [ANN.hasPosDims_def, dims_dnoParallelStack]
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    have hj_mem : (baseZeroANN ω k).dimAt j ∈ (baseZeroANN ω k).dims := by
      rw [ANN.dims_eq_ofFn_dimAt]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    exact Nat.mul_pos hK ((ANN.hasPosDims_def _).mp hZpos _ hj_mem)
  have hpre_pos : ((dnoParallelStack ω k δ S).comp
      (ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
      (dnoCore_in_eq ω k d_X δ S)).HasPosDims :=
    ANN.hasPosDims_comp _ hstack_pos
      ((ANN.hasPosDims_matrixANN _).mpr ⟨hd_X, Nat.mul_pos hK hK⟩)
  rw [dnoCoreANN_def]
  exact ANN.hasPosDims_comp _
    ((ANN.hasPosDims_matrixANN _).mpr ⟨Nat.mul_pos hK Nat.zero_lt_one, hd_Y⟩) hpre_pos

/-- Combinatorial width bound $\mathrm{width}(\Phi) \le 4 \lceil k \rceil m(\Gamma)$ for every
$\Phi \in \mathcal{N}$. -/
theorem annWidth_of_mem_tanhDNOClass_le_maxL1Degree {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    annWidth Φ ≤ 4 * Nat.ceil k * maxL1Degree (polyCalSUnion (oodWeight ω) k) := by
  obtain ⟨S, _, C, rfl⟩ := hΦ
  rw [annWidth_dnoCoreANN]
  calc Nat.ceil k * annWidth (baseZeroANN ω k)
      ≤ Nat.ceil k * (4 * maxL1Degree (polyCalSUnion (oodWeight ω) k)) :=
        Nat.mul_le_mul_left _ (annWidth_baseZeroANN_le ω k)
    _ = 4 * Nat.ceil k * maxL1Degree (polyCalSUnion (oodWeight ω) k) := by ring

/-- Combinatorial depth bound $\mathrm{depth}(\Phi) \le (2 / \log 2) \max(0, \log m(\Gamma))$ for
every $\Phi \in \mathcal{N}$. -/
theorem annDepth_of_mem_tanhDNOClass_le_maxL1Degree {ω : ℕ → ℝ} {k : ℝ} {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    (annDepth Φ : ℝ) ≤
      (2 / Real.log 2) *
        max 0 (Real.log (maxL1Degree (polyCalSUnion (oodWeight ω) k) : ℝ)) := by
  obtain ⟨S, _, C, rfl⟩ := hΦ
  rw [annDepth_dnoCoreANN]
  exact annDepth_baseZeroANN_le ω k

/-- Explicit width bound $\mathrm{width}(\Phi) \le \frac{4 k \log k}{\log \omega_{\min}}$ for every
$\Phi \in \mathcal{N}$ when $k \ge 1$, $\omega_{\min} > 1$, and $\omega_j \ge \omega_{\min}$. -/
theorem annWidth_of_mem_tanhDNOClass_le {ω : ℕ → ℝ} {ω_min k : ℝ} (hk : 1 ≤ k)
    (hω_gt1 : 1 < ω_min) (hω_min : ∀ j, ω_min ≤ ω j) {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    (annWidth Φ : ℝ) ≤ 4 * k * Real.log k / Real.log ω_min := by
  have h1 : (annWidth Φ : ℝ) ≤
      4 * (Nat.ceil k : ℝ) * (maxL1Degree (polyCalSUnion (oodWeight ω) k) : ℝ) := by
    exact_mod_cast annWidth_of_mem_tanhDNOClass_le_maxL1Degree hΦ
  have hceil : (Nat.ceil k : ℝ) ≤ 2 * k := by
    have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hk)
    linarith
  have hm := maxL1Degree_polyCalSUnion_le hk hω_gt1 hω_min
  have hlog_pos : 0 < Real.log ω_min := Real.log_pos hω_gt1
  calc (annWidth Φ : ℝ)
      ≤ 4 * (Nat.ceil k : ℝ) * (maxL1Degree (polyCalSUnion (oodWeight ω) k) : ℝ) := h1
    _ ≤ 4 * (2 * k) * (Real.log k / (2 * Real.log ω_min)) := by
        refine mul_le_mul (by linarith) hm (Nat.cast_nonneg _) (by positivity)
    _ = 4 * k * Real.log k / Real.log ω_min := by
        field_simp [hlog_pos.ne']

/-- Sample-regime width bound $\mathrm{width}(\Phi) \le \frac{4 m}{(\log 2)^3 \log \omega_{\min}}$
when $m \ge 2$, $0 < \epsilon < 1$, $1 \le k \le m$, and $k \le m / L(m, \epsilon)$. -/
theorem annWidth_of_mem_tanhDNOClass_le_sample {ω : ℕ → ℝ} {ω_min k ε_prob : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hε_pos : 0 < ε_prob) (hε_lt1 : ε_prob < 1)
    (hk : 1 ≤ k) (hk_m : k ≤ m) (hk_L : k ≤ m / polyLogFactor m ε_prob)
    (hω_gt1 : 1 < ω_min) (hω_min : ∀ j, ω_min ≤ ω j) {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    (annWidth Φ : ℝ) ≤ (4 / (Real.log 2) ^ 3) * m / Real.log ω_min := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogm_ge : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos hm_real
  have hlogm_pos : 0 < Real.log m := hlog2_pos.trans_le hlogm_ge
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) :=
    Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hL_ge : (Real.log m) ^ 4 ≤ polyLogFactor m ε_prob := by
    rw [polyLogFactor_apply]; linarith
  have hk_pow4 : k ≤ m / (Real.log m) ^ 4 :=
    hk_L.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hL_ge)
  have hlogk_le : Real.log k ≤ Real.log m := Real.log_le_log (zero_lt_one.trans_le hk) hk_m
  have hklogk_le : k * Real.log k ≤ (1 / (Real.log 2) ^ 3) * m := by
    calc k * Real.log k
        ≤ (m / (Real.log m) ^ 4) * Real.log m :=
          mul_le_mul hk_pow4 hlogk_le (Real.log_nonneg hk) (by positivity)
      _ = m / (Real.log m) ^ 3 := by field_simp [hlogm_pos.ne']
      _ ≤ m / (Real.log 2) ^ 3 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
            (pow_le_pow_left₀ hlog2_pos.le hlogm_ge 3)
      _ = (1 / (Real.log 2) ^ 3) * m := by ring
  have hw := annWidth_of_mem_tanhDNOClass_le hk hω_gt1 hω_min hΦ
  have hlog_ω_pos : 0 < Real.log ω_min := Real.log_pos hω_gt1
  calc (annWidth Φ : ℝ)
      ≤ 4 * k * Real.log k / Real.log ω_min := hw
    _ = 4 * (k * Real.log k) / Real.log ω_min := by ring
    _ ≤ 4 * ((1 / (Real.log 2) ^ 3) * m) / Real.log ω_min := by
        gcongr
    _ = (4 / (Real.log 2) ^ 3) * m / Real.log ω_min := by ring

/-- Explicit depth bound $\mathrm{depth}(\Phi) \le \frac{2}{\log 2} \max\!\left(0,
\log \frac{\log k}{\log \omega_{\min}}\right)$ for every $\Phi \in \mathcal{N}$ when $k \ge 1$,
$\omega_{\min} > 1$, and $\omega_j \ge \omega_{\min}$. -/
theorem annDepth_of_mem_tanhDNOClass_le {ω : ℕ → ℝ} {ω_min k : ℝ} (hk : 1 ≤ k)
    (hω_gt1 : 1 < ω_min) (hω_min : ∀ j, ω_min ≤ ω j) {d_X d_Y : ℕ} {δ : ℝ}
    {Φ : NeuralNetwork.ANN} (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    (annDepth Φ : ℝ) ≤
      (2 / Real.log 2) * max 0 (Real.log (Real.log k / Real.log ω_min)) := by
  let mΓ := maxL1Degree (polyCalSUnion (oodWeight ω) k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hm1 : mΓ ≤ 1
  · obtain ⟨S, _, C, rfl⟩ := hΦ
    rw [annDepth_dnoCoreANN, annDepth_baseZeroANN_eq_zero_of_le_one hm1, Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_max_left 0 _)
  · have hm2 : 2 ≤ mΓ := by omega
    have hm_real : (2 : ℝ) ≤ mΓ := by exact_mod_cast hm2
    have hm_le := maxL1Degree_polyCalSUnion_le hk hω_gt1 hω_min
    have hlog_ω_pos : 0 < Real.log ω_min := Real.log_pos hω_gt1
    have hlog_k_nn : 0 ≤ Real.log k := Real.log_nonneg hk
    have hratio_le : Real.log k / (2 * Real.log ω_min) ≤ Real.log k / Real.log ω_min :=
      div_le_div_of_nonneg_left hlog_k_nn hlog_ω_pos (by linarith)
    have hlog_m_le : Real.log (mΓ : ℝ) ≤ Real.log (Real.log k / Real.log ω_min) :=
      Real.log_le_log (by positivity) (hm_le.trans hratio_le)
    have hmax_le : max 0 (Real.log (mΓ : ℝ)) ≤ max 0 (Real.log (Real.log k / Real.log ω_min)) :=
      max_le_max_left 0 hlog_m_le
    exact (annDepth_of_mem_tanhDNOClass_le_maxL1Degree hΦ).trans
      (mul_le_mul_of_nonneg_left hmax_le (by positivity))

/-- Zero-matrix network $0 \in \mathcal{N}$ corresponding to $S = \emptyset$ and $\bm{C} = 0$. -/
theorem zero_dnoCoreANN_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (d_X d_Y : ℕ) (δ : ℝ) :
    dnoCoreANN ω k d_X d_Y δ ∅ 0 ∈ tanhDNOClass ω k d_X d_Y δ :=
  ⟨∅, empty_mem_polyCalS hk, 0, rfl⟩

private lemma realizeAt_matrixANN_local {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (a : ℝ → ℝ)
    (x : Fin n → ℝ) :
    (ANN.matrixANN W).realizeAt a (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) x =
      W.mulVec x := by
  have heq : (ANN.matrixANN W).realizeAt a (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) x =
      (ANN.matrixANN W).realize a x := rfl
  rw [heq]
  exact ANN.realize_matrixANN W a x

private lemma inDim_dnoParallelStack (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ)) :
    (dnoParallelStack ω k δ S).inDim = Nat.ceil k * Nat.ceil k :=
  ANN.inDim_parallelizeConstInOut _ _ _ _ _ _ _

private lemma outDim_dnoParallelStack (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ)) :
    (dnoParallelStack ω k δ S).outDim = Nat.ceil k * 1 :=
  ANN.outDim_parallelizeConstInOut _ _ _ _ _ _ _

private lemma realizeAt_dnoParallelStack (ω : ℕ → ℝ) (k δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (v : Fin (Nat.ceil k) → Fin (Nat.ceil k) → ℝ) :
    (dnoParallelStack ω k δ S).realizeAt Real.tanh
        (inDim_dnoParallelStack ω k δ S) (outDim_dnoParallelStack ω k δ S) (concatVec v) =
      concatVec (fun i ↦ (dnoStackFamily ω k δ S i).realizeAt Real.tanh
        (inDim_dnoStackFamily ω k δ S i) (outDim_dnoStackFamily ω k δ S i) (v i)) := by
  have heq : (dnoParallelStack ω k δ S).realizeAt Real.tanh
        (inDim_dnoParallelStack ω k δ S) (outDim_dnoParallelStack ω k δ S) (concatVec v) =
      (dnoParallelStack ω k δ S).realize Real.tanh (concatVec v) := rfl
  rw [heq]
  exact ANN.realize_parallelizeConstInOut _ _ _ _ _ _ _ Real.tanh v

private lemma realizeAt_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (S : Finset (ℕ →₀ ℕ)) (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) (z : Fin d_X → ℝ) :
    annRealizeVec d_X d_Y (dnoCoreANN ω k d_X d_Y δ S C) z =
      (reshapeOutMatrix C).mulVec
        ((dnoParallelStack ω k δ S).realizeAt Real.tanh
          (inDim_dnoParallelStack ω k δ S) (outDim_dnoParallelStack ω k δ S)
          ((broadcastTruncMatrix (Nat.ceil k) d_X).mulVec z)) := by
  rw [annRealizeVec_eq_realizeAt _ (inDim_dnoCoreANN _ _ _ _ _ _ _)
    (outDim_dnoCoreANN _ _ _ _ _ _ _)]
  let M_in := ANN.matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X)
  let P := dnoParallelStack ω k δ S
  let M_mid := P.comp M_in (dnoCore_in_eq ω k d_X δ S)
  let M_out := ANN.matrixANN (reshapeOutMatrix C)
  have hmid_in : M_mid.inDim = d_X := by rw [ANN.inDim_comp, ANN.inDim_matrixANN]
  have hmid_out : M_mid.outDim = Nat.ceil k * 1 := by
    rw [ANN.outDim_comp]
    exact outDim_dnoParallelStack ω k δ S
  have hcore : (dnoCoreANN ω k d_X d_Y δ S C).realizeAt Real.tanh
        (inDim_dnoCoreANN _ _ _ _ _ _ _) (outDim_dnoCoreANN _ _ _ _ _ _ _) z =
      (M_out.comp M_mid (dnoCore_out_eq ω k d_X d_Y δ S C)).realizeAt Real.tanh
        hmid_in (ANN.outDim_matrixANN (reshapeOutMatrix C)) z := rfl
  rw [hcore,
    ANN.realizeAt_comp M_out M_mid (dnoCore_out_eq ω k d_X d_Y δ S C) Real.tanh
      hmid_in hmid_out (ANN.inDim_matrixANN (reshapeOutMatrix C))
      (ANN.outDim_matrixANN (reshapeOutMatrix C)) z,
    realizeAt_matrixANN_local,
    ANN.realizeAt_comp P M_in (dnoCore_in_eq ω k d_X δ S) Real.tanh
      (ANN.inDim_matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
      (ANN.outDim_matrixANN (broadcastTruncMatrix (Nat.ceil k) d_X))
      (inDim_dnoParallelStack ω k δ S) (outDim_dnoParallelStack ω k δ S) z,
    realizeAt_matrixANN_local]

/-- `dnoCoreANN ω k d_X d_Y δ ∅ 0` evaluates identically to $0$ on
$\mathbb{R}^{d_{\mathcal{X}}}$. -/
@[simp]
theorem annRealizeVec_zero_dnoCoreANN (ω : ℕ → ℝ) (k : ℝ) (d_X d_Y : ℕ) (δ : ℝ)
    (z : Fin d_X → ℝ) :
    annRealizeVec d_X d_Y (dnoCoreANN ω k d_X d_Y δ ∅ 0) z = 0 := by
  rw [realizeAt_dnoCoreANN]
  have hzero : reshapeOutMatrix (0 : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) = 0 := by
    ext r c; simp [reshapeOutMatrix]
  rw [hzero, Matrix.zero_mulVec]

/-- Existence of a zero-realizing network inside `tanhDNOClass ω k d_X d_Y δ` for $k \ge 0$. -/
theorem exists_zero_mem_tanhDNOClass {ω : ℕ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (d_X d_Y : ℕ) (δ : ℝ) :
    ∃ Z ∈ tanhDNOClass ω k d_X d_Y δ, ∀ z : Fin d_X → ℝ, annRealizeVec d_X d_Y Z z = 0 :=
  ⟨dnoCoreANN ω k d_X d_Y δ ∅ 0, zero_dnoCoreANN_mem_tanhDNOClass hk d_X d_Y δ,
    annRealizeVec_zero_dnoCoreANN ω k d_X d_Y δ⟩

private lemma realizeAt_congr_ann {Φ₁ Φ₂ : NeuralNetwork.ANN} (h : Φ₁ = Φ₂) (a : ℝ → ℝ)
    {d₁ d₂ : ℕ} (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂)
    (hin₂ : Φ₂.inDim = d₁) (hout₂ : Φ₂.outDim = d₂) (z : Fin d₁ → ℝ) :
    Φ₁.realizeAt a hin₁ hout₁ z = Φ₂.realizeAt a hin₂ hout₂ z := by
  subst h
  rfl

/-- Column-expansion formula for `dnoCoreANN` evaluated on `truncCoords d_X x` when
$\lceil k \rceil \le d_{\mathcal{X}}$. -/
theorem annRealizeVec_dnoCoreANN_truncCoords (ω : ℕ → ℝ) (k : ℝ) {d_X : ℕ} (d_Y : ℕ)
    (hd_X : Nat.ceil k ≤ d_X) (δ : ℝ) (S : Finset (ℕ →₀ ℕ))
    (C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ) (x : ℕ → ℝ) :
    annRealizeVec d_X d_Y (dnoCoreANN ω k d_X d_Y δ S C) (truncCoords d_X x) =
      ∑ i : Fin (Nat.ceil k),
        (if hi : i.val < S.card then
          basisScalarEval ω k δ (S.equivFin.symm ⟨i.val, hi⟩).1 x
        else 0) • fun r : Fin d_Y ↦ C r i := by
  classical
  rw [realizeAt_dnoCoreANN, mulVec_broadcastTruncMatrix hd_X]
  have htrunc_eq :
      (fun l : Fin (Nat.ceil k) ↦ (truncCoords d_X x) ⟨l.val, l.isLt.trans_le hd_X⟩) =
        truncCoords (Nat.ceil k) x := by
    ext l; rfl
  rw [htrunc_eq, realizeAt_dnoParallelStack, mulVec_reshapeOutMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  split_ifs with hi
  · let m := (S.equivFin.symm ⟨i.val, hi⟩).1
    have h_eq : dnoStackFamily ω k δ S i = baseBasisANN ω k δ m := by
      dsimp only [dnoStackFamily, m]
      split_ifs
      rfl
    have hval := congrFun (realizeAt_congr_ann h_eq Real.tanh
      (inDim_dnoStackFamily ω k δ S i) (outDim_dnoStackFamily ω k δ S i)
      (inDim_baseBasisANN ω k δ m) (outDim_baseBasisANN ω k δ m)
      (truncCoords (Nat.ceil k) x)) 0
    rw [basisScalarEval_apply, annRealizeScalar_def]
    exact hval
  · have h_eq : dnoStackFamily ω k δ S i = baseZeroANN ω k := by
      dsimp only [dnoStackFamily]
      split_ifs
      rfl
    have hval := congrFun (realizeAt_congr_ann h_eq Real.tanh
      (inDim_dnoStackFamily ω k δ S i) (outDim_dnoStackFamily ω k δ S i)
      (inDim_baseZeroANN ω k) (outDim_baseZeroANN ω k)
      (truncCoords (Nat.ceil k) x)) 0
    rw [hval, ← annRealizeScalar_def, annRealizeScalar_baseZeroANN]

/-- Emulated basis-expansion space $\mathcal{Q}_{\mathcal{S}; \hat{\mathcal{Y}}} =
\{ \bm{x} \mapsto \sum_{\bm{n} \in S} N_{\bm{n}}(\bm{x}) c_{\bm{n}} : S \in \mathcal{S},\
c_{\bm{n}} \in \hat{\mathcal{Y}} \}$. -/
noncomputable def emulatedCalSSubspace {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (ω : ℕ → ℝ) (k δ : ℝ) (Yhat : Set Y) : Set ((ℕ → ℝ) → Y) :=
  {Q | ∃ S ∈ polyCalS (oodWeight ω) k, ∃ c : (ℕ →₀ ℕ) → Y,
    (∀ n ∈ S, c n ∈ Yhat) ∧ Q = fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n}

theorem emulatedCalSSubspace_def {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (ω : ℕ → ℝ) (k δ : ℝ) (Yhat : Set Y) :
    emulatedCalSSubspace ω k δ Yhat =
      {Q | ∃ S ∈ polyCalS (oodWeight ω) k, ∃ c : (ℕ →₀ ℕ) → Y,
        (∀ n ∈ S, c n ∈ Yhat) ∧ Q = fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n} := by
  rfl

@[simp]
theorem mem_emulatedCalSSubspace_iff {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {ω : ℕ → ℝ} {k δ : ℝ} {Yhat : Set Y} {Q : (ℕ → ℝ) → Y} :
    Q ∈ emulatedCalSSubspace ω k δ Yhat ↔
      ∃ S ∈ polyCalS (oodWeight ω) k, ∃ c : (ℕ →₀ ℕ) → Y,
        (∀ n ∈ S, c n ∈ Yhat) ∧ Q = fun x ↦ ∑ n ∈ S, basisScalarEval ω k δ n x • c n := by
  rfl

/-- Every network $\Phi \in \mathcal{N}$ composed with a linear decoder $D_{\mathcal{Y}}$
expands as $\sum_{\bm{n} \in S} N_{\bm{n}}(\bm{x}) c_{\bm{n}}$ with $S \in \mathcal{S}$ and
$c_{\bm{n}} \in \mathrm{range}(D_{\mathcal{Y}})$. -/
theorem exists_coeffs_of_mem_tanhDNOClass {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k : ℝ} {d_X d_Y : ℕ} (hd_X : Nat.ceil k ≤ d_X)
    {δ : ℝ} (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y) {Φ : NeuralNetwork.ANN}
    (hΦ : Φ ∈ tanhDNOClass ω k d_X d_Y δ) :
    ∃ S ∈ polyCalS (oodWeight ω) k, ∃ c : (ℕ →₀ ℕ) → Y,
      (∀ n ∈ S, c n ∈ (LinearMap.range D_Y.toLinearMap : Set Y)) ∧
      ∀ x : ℕ → ℝ,
        D_Y (annRealizeVec d_X d_Y Φ (truncCoords d_X x)) =
          ∑ n ∈ S, basisScalarEval ω k δ n x • c n := by
  classical
  obtain ⟨S, hS, C, rfl⟩ := hΦ
  have hScard : S.card ≤ Nat.ceil k := card_le_ceil_of_mem_polyCalS hω hS
  let e := S.equivFin
  let c : (ℕ →₀ ℕ) → Y := fun n ↦
    if hn : n ∈ S then
      D_Y (fun r ↦ C r ⟨(e ⟨n, hn⟩).val, (e ⟨n, hn⟩).isLt.trans_le hScard⟩)
    else 0
  refine ⟨S, hS, c, fun n hn ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [c]
    split_ifs
    exact ⟨_, rfl⟩
  · rw [annRealizeVec_dnoCoreANN_truncCoords ω k d_Y hd_X δ S C x, map_sum]
    simp_rw [map_smul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Nat.ceil k) ↦ i.val < S.card)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.ceil k) ↦ ¬ i.val < S.card),
        (if hi : i.val < S.card then
          basisScalarEval ω k δ (e.symm ⟨i.val, hi⟩).1 x
        else 0) • D_Y (fun r ↦ C r i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot := (Finset.mem_filter.mp hi).2
        simp [hnot]
    rw [hrest, add_zero]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.ceil k) ↦ i.val < S.card),
        (if hi : i.val < S.card then
          basisScalarEval ω k δ (e.symm ⟨i.val, hi⟩).1 x
        else 0) • D_Y (fun r ↦ C r i) =
        ∑ j : Fin S.card,
          basisScalarEval ω k δ (e.symm j).1 x •
            D_Y (fun r ↦ C r ⟨j.val, j.isLt.trans_le hScard⟩) := by
      refine (Finset.sum_bij
        (fun (j : Fin S.card) _ ↦ (⟨j.val, j.isLt.trans_le hScard⟩ : Fin (Nat.ceil k)))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ ↦ ?_).symm
      simp [j.isLt]
    rw [hbij, ← Equiv.sum_comp e, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Equiv.symm_apply_apply]
    congr 1
    dsimp only [c]
    split_ifs with h
    · rfl
    · exact absurd m.2 h

/-- Conversely, every coefficient family $c_{\bm{n}} \in \mathrm{range}(D_{\mathcal{Y}})$ over
$S \in \mathcal{S}$ is realized by a network $\Phi \in \mathcal{N}$. -/
theorem exists_mem_tanhDNOClass_of_coeffs {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k : ℝ} {d_X d_Y : ℕ} (hd_X : Nat.ceil k ≤ d_X)
    {δ : ℝ} (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y) {S : Finset (ℕ →₀ ℕ)}
    (hS : S ∈ polyCalS (oodWeight ω) k) {c : (ℕ →₀ ℕ) → Y}
    (hc : ∀ n ∈ S, c n ∈ (LinearMap.range D_Y.toLinearMap : Set Y)) :
    ∃ Φ ∈ tanhDNOClass ω k d_X d_Y δ,
      ∀ x : ℕ → ℝ,
        D_Y (annRealizeVec d_X d_Y Φ (truncCoords d_X x)) =
          ∑ n ∈ S, basisScalarEval ω k δ n x • c n := by
  classical
  have hScard : S.card ≤ Nat.ceil k := card_le_ceil_of_mem_polyCalS hω hS
  let e := S.equivFin
  let C : Matrix (Fin d_Y) (Fin (Nat.ceil k)) ℝ :=
    Matrix.of fun r i ↦
      if hi : i.val < S.card then
        let m := e.symm ⟨i.val, hi⟩
        (Classical.choose (hc m.1 m.2)) r
      else 0
  refine ⟨dnoCoreANN ω k d_X d_Y δ S C, ⟨S, hS, C, rfl⟩, fun x ↦ ?_⟩
  rw [annRealizeVec_dnoCoreANN_truncCoords ω k d_Y hd_X δ S C x, map_sum]
  simp_rw [map_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Nat.ceil k) ↦ i.val < S.card)]
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.ceil k) ↦ ¬ i.val < S.card),
      (if hi : i.val < S.card then
        basisScalarEval ω k δ (e.symm ⟨i.val, hi⟩).1 x
      else 0) • D_Y (fun r ↦ C r i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot := (Finset.mem_filter.mp hi).2
      simp [hnot]
  rw [hrest, add_zero]
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.ceil k) ↦ i.val < S.card),
      (if hi : i.val < S.card then
        basisScalarEval ω k δ (e.symm ⟨i.val, hi⟩).1 x
      else 0) • D_Y (fun r ↦ C r i) =
      ∑ j : Fin S.card,
        basisScalarEval ω k δ (e.symm j).1 x •
          D_Y (Classical.choose (hc (e.symm j).1 (e.symm j).2)) := by
    refine (Finset.sum_bij
      (fun (j : Fin S.card) _ ↦ (⟨j.val, j.isLt.trans_le hScard⟩ : Fin (Nat.ceil k)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ ?_).symm
    have hcol : (fun r : Fin d_Y ↦ C r ⟨j.val, j.isLt.trans_le hScard⟩) =
        Classical.choose (hc (e.symm j).1 (e.symm j).2) := by
      ext r
      simp [C, j.isLt]
    simp [j.isLt, hcol]
  rw [hbij, ← Equiv.sum_comp e, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  have hcol_eq : D_Y (Classical.choose (hc m.1 m.2)) = c m.1 :=
    Classical.choose_spec (hc m.1 m.2)
  rw [hcol_eq]

/-- Set-level identity between the decoded realizations of `tanhDNOClass ω k d_X d_Y δ` and the
emulated function space $\mathcal{Q}_{\mathcal{S}; \hat{\mathcal{Y}}}$. -/
theorem decoder_tanhDNOClass_eq_emulatedCalSSubspace {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k : ℝ} {d_X d_Y : ℕ}
    (hd_X : Nat.ceil k ≤ d_X) {δ : ℝ} (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y) :
    {Q : (ℕ → ℝ) → Y | ∃ Φ ∈ tanhDNOClass ω k d_X d_Y δ,
      Q = fun x ↦ D_Y (annRealizeVec d_X d_Y Φ (truncCoords d_X x))} =
      emulatedCalSSubspace ω k δ (LinearMap.range D_Y.toLinearMap : Set Y) := by
  ext Q
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    obtain ⟨S, hS, c, hc, heq⟩ := exists_coeffs_of_mem_tanhDNOClass hω hd_X D_Y hΦ
    exact ⟨S, hS, c, hc, funext heq⟩
  · rintro ⟨S, hS, c, hc, rfl⟩
    obtain ⟨Φ, hΦ, heq⟩ := exists_mem_tanhDNOClass_of_coeffs hω hd_X D_Y hS hc
    exact ⟨Φ, hΦ, (funext heq).symm⟩

end TanhModelClass

end Papers.arxiv_2609_36709
