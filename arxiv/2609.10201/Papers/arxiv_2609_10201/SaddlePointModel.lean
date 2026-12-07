module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_10201.NumericalModels

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Experiment C: Non-Potential Saddle-Point Outer Map on Unequal Blocks

Formalizes Section VI.D (`subsec:exp_saddle`) and Appendix H.5 (`app:experiment_c_details`) of
`arXiv:2609.10201v2` under standard Lean axioms, verifying the unequal block partition
$(6, 3, 4, 3)$, minimum-hop-distance bus ownership, global Lipschitz continuity of the primal-dual
saddle-point map, the two-time-scale small-gain condition ($q_{15} < 1$), and the non-existence of
a scalar potential.

## Main declarations

- `Papers.arxiv_2609_10201.expCPartition`, `Papers.arxiv_2609_10201.expCPartition_def`,
  `Papers.arxiv_2609_10201.expCCoordEquiv`,
  `Papers.arxiv_2609_10201.expCCoordEquiv_bus_owner_min_dist`,
  `Papers.arxiv_2609_10201.expCSaddleGrouped`, `Papers.arxiv_2609_10201.expCSaddleMap`,
  `Papers.arxiv_2609_10201.expCSaddleBlockMap`, `Papers.arxiv_2609_10201.expCUBlock`,
  `Papers.arxiv_2609_10201.expCU`, `Papers.arxiv_2609_10201.expCSaddleMap_lipschitz`,
  `Papers.arxiv_2609_10201.expCSaddleBlockMap_lipschitz`,
  `Papers.arxiv_2609_10201.expCUBlock_properties`,
  `Papers.arxiv_2609_10201.expC_theorem2_small_gain`,
  `Papers.arxiv_2609_10201.not_exists_potential_expCSaddleMap`,
  `Papers.arxiv_2609_10201.expC_small_gain_trajectory`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  Section VI.D (`subsec:exp_saddle`) and Appendix H.5 (`app:experiment_c_details`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_10201

/-! ### Section VI.D & Appendix H.5: Experiment C (Non-potential saddle map & unequal blocks) -/

/-- Unequal block dimensions $(d_1, d_2, d_3, d_4) = (6, 3, 4, 3)$ and global dimension $d = 16$
in Experiment C (`subsec:exp_saddle`, Appendix H.5). -/
def expCPartition : SelectorPartition 4 16 :=
  SelectorPartition.ofBlockDim (![6, 3, 4, 3] : Fin 4 → ℕ)

/-- Defining equation for `expCPartition`. -/
theorem expCPartition_def :
    expCPartition = SelectorPartition.ofBlockDim (![6, 3, 4, 3] : Fin 4 → ℕ) := rfl

/-- Explicit coordinate permutation identifying agent-ordered coordinates `Fin 16` with grouped
primal-dual coordinates `Fin 4 ⊕ Fin 12` (`u` in `Sum.inl`, `μ` in `Sum.inr`), assigning each
bus dual $\mu_j$ to the minimum-hop-distance actuator $b_i$ with ties broken by smaller $i$. -/
def expCCoordEquiv : Fin 16 ≃ Fin 4 ⊕ Fin 12 where
  toFun :=
    ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7,
      Sum.inl 1, Sum.inr 5, Sum.inr 6,
      Sum.inl 2, Sum.inr 4, Sum.inr 8, Sum.inr 9,
      Sum.inl 3, Sum.inr 10, Sum.inr 11]
  invFun
    | Sum.inl i => (![0, 6, 9, 13] : Fin 4 → Fin 16) i
    | Sum.inr j => (![1, 2, 3, 4, 10, 7, 8, 5, 11, 12, 14, 15] : Fin 12 → Fin 16) j
  left_inv := by decide
  right_inv := by
    rintro (i | j)
    · fin_cases i <;> decide
    · fin_cases j <;> decide

private lemma expCPartition_owner_bus (j : Fin 12) :
    expCPartition.owner (expCCoordEquiv.symm (Sum.inr j)) =
      (![0, 0, 0, 0, 2, 1, 1, 0, 2, 2, 3, 3] : Fin 12 → Fin 4) j := by
  fin_cases j
  · exact (show expCCoordEquiv.symm (Sum.inr 0) = expCPartition.idx 0 ⟨1, by decide⟩ by decide) ▸
      expCPartition.owner_idx 0 ⟨1, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 1) = expCPartition.idx 0 ⟨2, by decide⟩ by decide) ▸
      expCPartition.owner_idx 0 ⟨2, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 2) = expCPartition.idx 0 ⟨3, by decide⟩ by decide) ▸
      expCPartition.owner_idx 0 ⟨3, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 3) = expCPartition.idx 0 ⟨4, by decide⟩ by decide) ▸
      expCPartition.owner_idx 0 ⟨4, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 4) = expCPartition.idx 2 ⟨1, by decide⟩ by decide) ▸
      expCPartition.owner_idx 2 ⟨1, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 5) = expCPartition.idx 1 ⟨1, by decide⟩ by decide) ▸
      expCPartition.owner_idx 1 ⟨1, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 6) = expCPartition.idx 1 ⟨2, by decide⟩ by decide) ▸
      expCPartition.owner_idx 1 ⟨2, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 7) = expCPartition.idx 0 ⟨5, by decide⟩ by decide) ▸
      expCPartition.owner_idx 0 ⟨5, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 8) = expCPartition.idx 2 ⟨2, by decide⟩ by decide) ▸
      expCPartition.owner_idx 2 ⟨2, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 9) = expCPartition.idx 2 ⟨3, by decide⟩ by decide) ▸
      expCPartition.owner_idx 2 ⟨3, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 10) = expCPartition.idx 3 ⟨1, by decide⟩ by decide) ▸
      expCPartition.owner_idx 3 ⟨1, by decide⟩
  · exact (show expCCoordEquiv.symm (Sum.inr 11) = expCPartition.idx 3 ⟨2, by decide⟩ by decide) ▸
      expCPartition.owner_idx 3 ⟨2, by decide⟩

/-- Every bus $j \in \{0,\dots,11\}$ is owned under `expCPartition` by an actuator minimizing
`feederHopDist j (controllableBuses i)`, with ties broken by smaller agent index (Appendix H.5). -/
theorem expCCoordEquiv_bus_owner_min_dist (j : Fin 12) (i : Fin 4) :
    let owner := expCPartition.owner (expCCoordEquiv.symm (Sum.inr j))
    feederHopDist j (controllableBuses owner) ≤ feederHopDist j (controllableBuses i) ∧
      (feederHopDist j (controllableBuses owner) = feederHopDist j (controllableBuses i) →
        owner ≤ i) := by
  dsimp only
  rw [expCPartition_owner_bus j]
  fin_cases j <;> fin_cases i <;> decide

/-- Grouped primal-dual saddle-point map
$g_{\mathrm{grp}}(u, \mu) = (D_\gamma u + X^\top \mu, -(V_0 + X u - V_{\max}\mathbf 1))$
(`subsec:exp_saddle`). -/
noncomputable def expCSaddleGrouped (u : Fin 4 → ℝ) (μ : Fin 12 → ℝ) :
    (Fin 4 → ℝ) × (Fin 12 → ℝ) :=
  (fun i ↦ expBGamma i * u i + (expBXᵀ *ᵥ μ) i,
   fun j ↦ -(expBV0 j + (expBX *ᵥ u) j - 1.05))

/-- Non-potential saddle-point outer map $g : \mathbb R^{16} \to \mathbb R^{16}$ in agent-ordered
coordinates (`subsec:exp_saddle`, Appendix H.5). -/
noncomputable def expCSaddleMap (z : EuclideanSpace ℝ (Fin 16)) : EuclideanSpace ℝ (Fin 16) :=
  let u : Fin 4 → ℝ := fun i ↦ z.ofLp (expCCoordEquiv.symm (Sum.inl i))
  let μ : Fin 12 → ℝ := fun j ↦ z.ofLp (expCCoordEquiv.symm (Sum.inr j))
  let res := expCSaddleGrouped u μ
  toEucl fun l ↦ match expCCoordEquiv l with
    | Sum.inl i => res.1 i
    | Sum.inr j => res.2 j

/-- Agent $i$'s owned block map $g_i(z) = \mathbf E_i^\top g(z)$ in Experiment C. -/
noncomputable def expCSaddleBlockMap (i : Fin 4) (z : EuclideanSpace ℝ (Fin 16)) :
    EuclideanSpace ℝ (Fin (expCPartition.blockDim i)) :=
  toEucl fun r ↦ (expCSaddleMap z).ofLp (expCPartition.idx i r)

/-- Local box constraint $\mathcal U_i$ in Experiment C: $u_i \in [-1, 1]$ and
$\mu_j \in [0, 50]$ (`subsec:exp_saddle`). -/
def expCUBlock (i : Fin 4) : Set (EuclideanSpace ℝ (Fin (expCPartition.blockDim i))) :=
  {x | ∀ r, match expCCoordEquiv (expCPartition.idx i r) with
    | Sum.inl _ => -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1
    | Sum.inr _ => 0 ≤ x.ofLp r ∧ x.ofLp r ≤ 50}

/-- Joint feasible set $\mathcal U \cong [-1, 1]^4 \times [0, 50]^{12}$ in Experiment C. -/
def expCU : Set (EuclideanSpace ℝ (Fin 16)) :=
  jointFeasibleSet expCPartition expCUBlock

/-- Global Lipschitz bound $\|g(z_1) - g(z_2)\|_2 \le 2.3 \|z_1 - z_2\|_2$ for the saddle-point
map in Experiment C (`subsec:exp_saddle`, Appendix H.5). -/
theorem expCSaddleMap_lipschitz (z₁ z₂ : EuclideanSpace ℝ (Fin 16)) :
    ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ ≤ 2.3 * ‖z₁ - z₂‖ := by
  let du : Fin 4 → ℝ := fun i ↦
    z₁.ofLp (expCCoordEquiv.symm (Sum.inl i)) - z₂.ofLp (expCCoordEquiv.symm (Sum.inl i))
  let dμ : Fin 12 → ℝ := fun j ↦
    z₁.ofLp (expCCoordEquiv.symm (Sum.inr j)) - z₂.ofLp (expCCoordEquiv.symm (Sum.inr j))
  have hnorm_in : ‖z₁ - z₂‖ ^ 2 = ‖toEucl du‖ ^ 2 + ‖toEucl dμ‖ ^ 2 := by
    have hz : ‖z₁ - z₂‖ ^ 2 = ∑ l, ((z₁ - z₂).ofLp l) ^ 2 := norm_toEucl_sq (z₁ - z₂).ofLp
    rw [hz, norm_toEucl_sq, norm_toEucl_sq,
      ← Equiv.sum_comp expCCoordEquiv.symm (fun l ↦ ((z₁ - z₂).ofLp l) ^ 2),
      Fintype.sum_sum_type]
    rfl
  have hnorm_out :
      ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ ^ 2 =
        ‖toEucl (fun i ↦ expBGamma i * du i) + toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 +
          ‖expBXCLM (toEucl du)‖ ^ 2 := by
    have hg : ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ ^ 2 =
        ∑ l, ((expCSaddleMap z₁ - expCSaddleMap z₂).ofLp l) ^ 2 :=
      norm_toEucl_sq (expCSaddleMap z₁ - expCSaddleMap z₂).ofLp
    have hclm : ‖expBXCLM (toEucl du)‖ ^ 2 = ∑ j, ((expBX *ᵥ du) j) ^ 2 :=
      norm_toEucl_sq (expBX *ᵥ du)
    rw [hg, ← toEucl_add, norm_toEucl_sq, hclm,
      ← Equiv.sum_comp expCCoordEquiv.symm
        (fun l ↦ ((expCSaddleMap z₁ - expCSaddleMap z₂).ofLp l) ^ 2),
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      simp only [expCSaddleMap, expCSaddleGrouped, du, dμ, PiLp.sub_apply, Pi.add_apply,
        toEucl_apply, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        mul_sub, Finset.sum_sub_distrib]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_sq ((expBX *ᵥ du) j)]
      refine congrArg (· ^ 2) ?_
      simp only [expCSaddleMap, expCSaddleGrouped, du, PiLp.sub_apply, toEucl_apply,
        Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      ring
  have hd1_sq : ‖toEucl (fun i ↦ expBGamma i * du i)‖ ^ 2 ≤ 2.25 * ‖toEucl du‖ ^ 2 := by
    rw [norm_toEucl_sq, norm_toEucl_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hg : (expBGamma i) ^ 2 ≤ 2.25 := by fin_cases i <;> simp [expBGamma_def] <;> norm_num
    have hm : (expBGamma i * du i) ^ 2 = (expBGamma i) ^ 2 * (du i) ^ 2 := by ring
    rw [hm]; exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
  have hd2_sq : ‖toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 ≤ 0.79 * ‖toEucl dμ‖ ^ 2 := by
    have h2 : ‖toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 ≤ (‖expBXCLM‖ * ‖toEucl dμ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_expBX_transpose_mulVec_le dμ) 2
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right expBX_opNorm_sq_le (sq_nonneg _))
  have hd3_sq : ‖expBXCLM (toEucl du)‖ ^ 2 ≤ 0.79 * ‖toEucl du‖ ^ 2 := by
    have h1 : ‖expBXCLM (toEucl du)‖ ^ 2 ≤ (‖expBXCLM‖ * ‖toEucl du‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (expBXCLM.le_opNorm _) 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right expBX_opNorm_sq_le (sq_nonneg _))
  have hsum_sq :
      ‖toEucl (fun i ↦ expBGamma i * du i) + toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 ≤
        2 * ‖toEucl (fun i ↦ expBGamma i * du i)‖ ^ 2 + 2 * ‖toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 := by
    have hsq1 :
        ‖toEucl (fun i ↦ expBGamma i * du i) + toEucl (expBXᵀ *ᵥ dμ)‖ ^ 2 ≤
          (‖toEucl (fun i ↦ expBGamma i * du i)‖ + ‖toEucl (expBXᵀ *ᵥ dμ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    nlinarith [sq_nonneg (‖toEucl (fun i ↦ expBGamma i * du i)‖ - ‖toEucl (expBXᵀ *ᵥ dμ)‖)]
  have hsq_all : ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ ^ 2 ≤ (2.3 * ‖z₁ - z₂‖) ^ 2 := by
    rw [hnorm_out, mul_pow, hnorm_in]
    nlinarith [sq_nonneg ‖toEucl du‖, sq_nonneg ‖toEucl dμ‖]
  nlinarith [norm_nonneg (expCSaddleMap z₁ - expCSaddleMap z₂),
    mul_nonneg (show (0 : ℝ) ≤ 2.3 by norm_num) (norm_nonneg (z₁ - z₂))]

/-- Blockwise Lipschitz continuity of $g_i(z) = \mathbf E_i^\top g(z)$ with constant $2.3$ in
Experiment C (`subsec:exp_saddle`, Appendix H.5). -/
theorem expCSaddleBlockMap_lipschitz (i : Fin 4) (z₁ z₂ : EuclideanSpace ℝ (Fin 16)) :
    ‖expCSaddleBlockMap i z₁ - expCSaddleBlockMap i z₂‖ ≤ 2.3 * ‖z₁ - z₂‖ := by
  have hblk : ∀ z, expCSaddleBlockMap i z = toBlockEucl expCPartition i (expCSaddleMap z) := by
    intro z; ext r; rw [toBlockEucl_apply]; rfl
  have hnorm :
      ‖expCSaddleBlockMap i z₁ - expCSaddleBlockMap i z₂‖ ≤
        ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ := by
    have hsq :
        ‖expCSaddleBlockMap i z₁ - expCSaddleBlockMap i z₂‖ ^ 2 ≤
          ‖expCSaddleMap z₁ - expCSaddleMap z₂‖ ^ 2 := by
      rw [hblk z₁, hblk z₂, ← toBlockEucl_sub, norm_sq_eq_sum_toBlockEucl expCPartition]
      exact Finset.single_le_sum
        (fun j _ ↦ sq_nonneg ‖toBlockEucl expCPartition j (expCSaddleMap z₁ - expCSaddleMap z₂)‖)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (expCSaddleBlockMap i z₁ - expCSaddleBlockMap i z₂),
      norm_nonneg (expCSaddleMap z₁ - expCSaddleMap z₂)]
  exact hnorm.trans (expCSaddleMap_lipschitz z₁ z₂)

/-- `expCUBlock i` is nonempty, compact, and convex for every agent $i \in \{0, 1, 2, 3\}$. -/
theorem expCUBlock_properties (i : Fin 4) :
    (expCUBlock i).Nonempty ∧ IsCompact (expCUBlock i) ∧ Convex ℝ (expCUBlock i) := by
  let lo : Fin (expCPartition.blockDim i) → ℝ := fun r ↦
    match expCCoordEquiv (expCPartition.idx i r) with
    | Sum.inl _ => -1
    | Sum.inr _ => 0
  let hi : Fin (expCPartition.blockDim i) → ℝ := fun r ↦
    match expCCoordEquiv (expCPartition.idx i r) with
    | Sum.inl _ => 1
    | Sum.inr _ => 50
  let box : Set (Fin (expCPartition.blockDim i) → ℝ) := Set.univ.pi fun r ↦ Set.Icc (lo r) (hi r)
  let e : EuclideanSpace ℝ (Fin (expCPartition.blockDim i)) ≃L[ℝ]
      (Fin (expCPartition.blockDim i) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv (WithLp.linearEquiv 2 ℝ _)
  have hpre : expCUBlock i = e ⁻¹' box := by
    ext x
    simp only [expCUBlock, box, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, Set.mem_ofPred_eq]
    refine forall_congr' fun r ↦ ?_
    dsimp only [lo, hi, e]
    cases expCCoordEquiv (expCPartition.idx i r) <;> rfl
  rw [hpre]
  have h0 : (0 : Fin (expCPartition.blockDim i) → ℝ) ∈ box := by
    intro r _
    dsimp only [lo, hi]
    cases expCCoordEquiv (expCPartition.idx i r) <;> constructor <;> norm_num
  refine ⟨⟨e.symm 0, by simpa using h0⟩, ?_,
    (convex_pi fun r _ ↦ convex_Icc (lo r) (hi r)).linear_preimage e.toLinearMap⟩
  rw [← e.image_symm_eq_preimage]
  exact (isCompact_univ_pi fun r ↦ isCompact_Icc).image e.symm.continuous

/-- **Experiment C Theorem 2 instantiation (`subsec:exp_saddle`, Appendix H.5)**: On unequal
block dimensions $(6, 3, 4, 3)$ with $T = 15$, $\eta = 0.2$, and $L_i = 2.3$, the self-consistent
small-gain factor satisfies $q_{15} < 1$, so `small_gain_2ts` guarantees finite-$T$ tracking. -/
theorem expC_theorem2_small_gain :
    let L_blk : Fin 4 → ℝ := fun _ ↦ 2.3
    let σ := dliContractionFactor commGraph4 expCPartition 0.249
    smallGainFactor 4 15 σ 0.2 (maxBlockLip L_blk) < 1 := by
  intro L_blk σ
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg _ _ _
  have hmaxL : maxBlockLip L_blk = 2.3 :=
    le_antisymm ((maxBlockLip_le_iff (by norm_num)).mpr fun _ ↦ le_rfl)
      (le_maxBlockLip (L := L_blk) (fun _ ↦ by norm_num) 0)
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [smallGainFactor_def, hmaxL, hsqrt4]
  have hpow : σ ^ 15 ≤ (0.902 : ℝ) ^ 15 :=
    pow_le_pow_left₀ hσ_nonneg (commGraph4_dliContractionFactor_le expCPartition) 15
  nlinarith [pow_nonneg hσ_nonneg 15]

/-- **Experiment C non-potential obstruction (`subsec:exp_saddle`, Appendix H.5)**: There is no
scalar potential $F : \mathbb R^{16} \to \mathbb R$ with $\nabla F(z) = g(z)$ on
$\mathcal U = [-1, 1]^4 \times [0, 50]^{12}$ (`expCU`), since $X_{1,1} = 0.4 e^{-2/1.5} > 0$
gives nonzero curl in the $(u_1, \mu_1)$ plane (so Assumption 3 `ass:kl` fails). -/
theorem not_exists_potential_expCSaddleMap :
    ¬ ∃ F : EuclideanSpace ℝ (Fin 16) → ℝ, ∀ z ∈ expCU, HasGradientAt F (expCSaddleMap z) z := by
  rintro ⟨F, hF⟩
  let ku : Fin 16 := expCCoordEquiv.symm (Sum.inl 0)
  let kμ : Fin 16 := expCCoordEquiv.symm (Sum.inr 0)
  let eu : EuclideanSpace ℝ (Fin 16) := toEucl (Pi.single ku 1)
  let eμ : EuclideanSpace ℝ (Fin 16) := toEucl (Pi.single kμ 1)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      t • eu + s • eμ ∈ expCU := by
    intro t ⟨ht0, ht1⟩ s ⟨hs0, hs1⟩
    rw [expCU, jointFeasibleSet_def]
    intro i r
    set l : Fin 16 := expCPartition.idx i r
    have hval : (toBlockEucl expCPartition i (t • eu + s • eμ)).ofLp r =
        t * (if l = ku then (1 : ℝ) else 0) + s * (if l = kμ then (1 : ℝ) else 0) := by
      simp [toBlockEucl_apply, eu, eμ, toEucl_apply, Pi.single_apply, l]
    change match expCCoordEquiv l with
      | Sum.inl _ => -1 ≤ (toBlockEucl expCPartition i (t • eu + s • eμ)).ofLp r ∧
          (toBlockEucl expCPartition i (t • eu + s • eμ)).ofLp r ≤ 1
      | Sum.inr _ => 0 ≤ (toBlockEucl expCPartition i (t • eu + s • eμ)).ofLp r ∧
          (toBlockEucl expCPartition i (t • eu + s • eμ)).ofLp r ≤ 50
    rw [hval]
    have hku_ne : ku ≠ kμ :=
      fun h ↦ Sum.inl_ne_inr (expCCoordEquiv.symm.injective h)
    cases hcoord : expCCoordEquiv l with
    | inl a =>
      have hl_ne_μ : l ≠ kμ := by
        intro hl; rw [hl] at hcoord; simp [kμ] at hcoord
      by_cases hl_eq_u : l = ku
      · have hzero : (if l = kμ then (1 : ℝ) else 0) = 0 := by simp [hl_eq_u, hku_ne]
        have hone : (if l = ku then (1 : ℝ) else 0) = 1 := by simp [hl_eq_u]
        rw [hzero, hone]; exact ⟨by linarith, by linarith⟩
      · simp [hl_ne_μ, hl_eq_u]
    | inr b =>
      have hl_ne_u : l ≠ ku := by
        intro hl; rw [hl] at hcoord; simp [ku] at hcoord
      by_cases hl_eq_μ : l = kμ
      · have hzero : (if l = ku then (1 : ℝ) else 0) = 0 := by simp [hl_eq_μ, hku_ne.symm]
        have hone : (if l = kμ then (1 : ℝ) else 0) = 1 := by simp [hl_eq_μ]
        rw [hzero, hone]; exact ⟨by linarith, by linarith⟩
      · simp [hl_ne_u, hl_eq_μ]
  have hinner_single : ∀ (k : Fin 16) (v : EuclideanSpace ℝ (Fin 16)),
      ⟪v, toEucl (Pi.single k 1)⟫_ℝ = v.ofLp k := by
    intro k v
    have h : ⟪v, toEucl (Pi.single k 1)⟫_ℝ = v.ofLp ⬝ᵥ Pi.single k (1 : ℝ) :=
      inner_toEucl v.ofLp (Pi.single k (1 : ℝ))
    rw [h, dotProduct, Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hne : ∀ (a : Fin 4) (b : Fin 12),
      expCCoordEquiv.symm (Sum.inl a) ≠ expCCoordEquiv.symm (Sum.inr b) :=
    fun a b h ↦ Sum.inl_ne_inr (expCCoordEquiv.symm.injective h)
  have hinj_l : ∀ a : Fin 4, a ≠ 0 →
      expCCoordEquiv.symm (Sum.inl a) ≠ expCCoordEquiv.symm (Sum.inl 0) :=
    fun a ha h ↦ ha (Sum.inl.inj (expCCoordEquiv.symm.injective h))
  have hinj_r : ∀ b : Fin 12, b ≠ 0 →
      expCCoordEquiv.symm (Sum.inr b) ≠ expCCoordEquiv.symm (Sum.inr 0) :=
    fun b hb h ↦ hb (Sum.inr.inj (expCCoordEquiv.symm.injective h))
  have hgu : ∀ t s : ℝ,
      ⟪expCSaddleMap (t • eu + s • eμ), eu⟫_ℝ = expBGamma 0 * t + expBX 0 0 * s := by
    intro t s
    rw [hinner_single ku]
    simp only [expCSaddleMap, expCSaddleGrouped, ku, kμ, eu, eμ, toEucl_apply,
      Equiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hne _ _),
      Pi.single_eq_of_ne (Ne.symm (hne _ _)), mul_one, mul_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (0 : Fin 12)]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne (hinj_r b hb)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hgμ : ∀ t s : ℝ,
      ⟪expCSaddleMap (t • eu + s • eμ), eμ⟫_ℝ = -(expBV0 0 + expBX 0 0 * t - 1.05) := by
    intro t s
    rw [hinner_single kμ]
    simp only [expCSaddleMap, expCSaddleGrouped, ku, kμ, eu, eμ, toEucl_apply,
      Equiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Pi.single_eq_of_ne (hne _ _), mul_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne (hinj_l a ha)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let φ : ℝ → ℝ := fun t ↦ F (t • eu + eμ) - F (t • eu) - expBX 0 0 * t
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
    intro t ht
    have hm1 : t • eu + eμ ∈ expCU := by
      simpa [one_smul] using hmem t ht 1 ⟨zero_le_one, le_rfl⟩
    have hm0 : t • eu ∈ expCU := by
      simpa [zero_smul, add_zero] using hmem t ht 0 ⟨le_rfl, zero_le_one⟩
    have hl1 : HasDerivAt (fun r : ℝ ↦ r • eu + eμ) eu t := by
      simpa using ((hasDerivAt_id t).smul_const eu).add_const eμ
    have hl2 : HasDerivAt (fun r : ℝ ↦ r • eu) eu t := by
      simpa using (hasDerivAt_id t).smul_const eu
    have hd1 := (hF _ hm1).hasFDerivAt.comp_hasDerivAt t hl1
    have hd2 := (hF _ hm0).hasFDerivAt.comp_hasDerivAt t hl2
    have hd3 : HasDerivAt (fun r : ℝ ↦ expBX 0 0 * r) (expBX 0 0) t := by
      simpa using (hasDerivAt_id t).const_mul (expBX 0 0)
    have hval :
        ⟪expCSaddleMap (t • eu + eμ), eu⟫_ℝ - ⟪expCSaddleMap (t • eu), eu⟫_ℝ - expBX 0 0 = 0 := by
      have h1 := hgu t 1; have h0 := hgu t 0
      simp only [one_smul, zero_smul, add_zero] at h1 h0; linarith
    have hsub := (hd1.sub hd2).sub hd3
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, hval] at hsub
    exact hsub
  let ψ : ℝ → ℝ := fun s ↦ F (eu + s • eμ) - F (s • eμ) + expBX 0 0 * s
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 s := by
    intro s hs
    have hm1 : eu + s • eμ ∈ expCU := by
      simpa [one_smul] using hmem 1 ⟨zero_le_one, le_rfl⟩ s hs
    have hm0 : s • eμ ∈ expCU := by
      simpa [zero_smul, zero_add] using hmem 0 ⟨le_rfl, zero_le_one⟩ s hs
    have hl1 : HasDerivAt (fun r : ℝ ↦ eu + r • eμ) eμ s := by
      simpa using ((hasDerivAt_id s).smul_const eμ).const_add eu
    have hl2 : HasDerivAt (fun r : ℝ ↦ r • eμ) eμ s := by
      simpa using (hasDerivAt_id s).smul_const eμ
    have hd1 := (hF _ hm1).hasFDerivAt.comp_hasDerivAt s hl1
    have hd2 := (hF _ hm0).hasFDerivAt.comp_hasDerivAt s hl2
    have hd3 : HasDerivAt (fun r : ℝ ↦ expBX 0 0 * r) (expBX 0 0) s := by
      simpa using (hasDerivAt_id s).const_mul (expBX 0 0)
    have hval :
        ⟪expCSaddleMap (eu + s • eμ), eμ⟫_ℝ - ⟪expCSaddleMap (s • eμ), eμ⟫_ℝ + expBX 0 0 = 0 := by
      have h1 := hgμ 1 s; have h0 := hgμ 0 s
      simp only [one_smul, zero_smul, zero_add] at h1 h0; linarith
    have hsub := (hd1.sub hd2).add hd3
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, hval] at hsub
    exact hsub
  have hφ_norm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := (0 : ℝ))
    (fun t ht ↦ (hφ t ht).hasFDerivAt.hasFDerivWithinAt)
    (fun _ _ ↦ by simp) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hψ_norm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := (0 : ℝ))
    (fun s hs ↦ (hψ s hs).hasFDerivAt.hasFDerivWithinAt)
    (fun _ _ ↦ by simp) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ_eq : φ 1 = φ 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hφ_norm))
  have hψ_eq : ψ 1 = ψ 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hψ_norm))
  simp only [φ, ψ, one_smul, zero_smul, zero_add, mul_one, mul_zero, sub_zero, add_zero]
    at hφ_eq hψ_eq
  have hpos : 0 < expBX 0 0 := expBX_pos 0 0
  linarith

/-- **Experiment C Theorem 2 trajectory (`subsec:exp_saddle`, Appendix H.5)**: Under exact local
block substitution with unequal block dimensions $(6, 3, 4, 3)$, $T = 15$, $\eta = 0.2$,
$\alpha = 0.249$, and zero initialization $z^0 = \mathbf 0$, $\mathbf s^{0,0} = \mathbf 0$, the
saddle-point trajectory (`exactLocalCoupledIterate`) satisfies the finite-$T$ contraction,
contractive recursion, finite-step error bounds, and asymptotic `limsup` tracking bounds of
Theorem 2 (`small_gain_2ts_exactLocalSub`). -/
theorem expC_small_gain_trajectory :
    let σ := dliContractionFactor commGraph4 expCPartition 0.249
    let L_blk := maxBlockLip (fun _ : Fin 4 ↦ (2.3 : ℝ))
    let G_max := maxCoordMapNorm expCU expCSaddleMap
    let q_T := smallGainFactor 4 15 σ 0.2 L_blk
    let traj := exactLocalCoupledIterate commGraph4 expCPartition expCUBlock
      expCSaddleBlockMap 0.249 0.2 15 0 0
    let e₀ : ℕ → ℝ := fun k ↦ ‖toEucl ((traj k).2 - consensusStack 4 (traj k).1.ofLp)‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun commGraph4 expCPartition 0.249 15
          (fun i ↦ (toBlockEucl expCPartition i (traj k).1).ofLp) (traj k).2 -
        consensusStack 4 (traj k).1.ofLp)‖
    σ < 1 ∧ σ ^ 15 < 1 ∧
      (∀ k : ℕ, e₀ (k + 1) ≤ q_T * e₀ k + Real.sqrt (4 : ℝ) * 0.2 * G_max) ∧
      (∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 +
        Real.sqrt (4 : ℝ) * 0.2 * G_max * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (4 : ℝ) * 0.2 * G_max / (1 - q_T) ∧
      (∀ k : ℕ, eT k ≤ σ ^ 15 * q_T ^ k * e₀ 0 +
        Real.sqrt (4 : ℝ) * 0.2 * G_max * σ ^ 15 * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (4 : ℝ) * 0.2 * G_max * σ ^ 15 / (1 - q_T) := by
  intro σ L_blk G_max q_T traj e₀ eT
  have hgrad_eq : globalCoordMap expCPartition expCSaddleBlockMap = expCSaddleMap := by
    ext z l
    rw [globalCoordMap_def]
    have hblk : ∀ i : Fin 4,
        expCSaddleBlockMap i z = toBlockEucl expCPartition i (expCSaddleMap z) := by
      intro i; ext r; rw [toBlockEucl_apply]; rfl
    simp_rw [hblk]
    rw [assembleEucl_toBlockEucl]
  have hz0 : (0 : EuclideanSpace ℝ (Fin 16)) ∈ expCU := by
    rw [expCU, jointFeasibleSet_def]
    intro i r
    simp only [toBlockEucl_def, WithLp.ofLp_zero, Matrix.mulVec_zero, toEucl_apply]
    cases expCCoordEquiv (expCPartition.idx i r) <;> norm_num
  have hsg := small_gain_2ts_exactLocalSub (by omega : 2 ≤ 4) commGraph4_connected
    expCPartition (by norm_num : (0 : ℝ) < 0.249)
    (fun i ↦ by have := commGraph4_lapMatrix_eigenvalues_le_four i; linarith)
    (by omega : 1 ≤ 15) (by norm_num : (0 : ℝ) < 0.2)
    (fun i ↦ (expCUBlock_properties i).1) (fun i ↦ (expCUBlock_properties i).2.1)
    (fun i ↦ (expCUBlock_properties i).2.2) expCSaddleBlockMap (fun _ ↦ (2.3 : ℝ))
    (fun _ ↦ by norm_num) (fun i x _ y _ ↦ expCSaddleBlockMap_lipschitz i x y)
    hz0 0 expC_theorem2_small_gain
  dsimp only at hsg
  rw [hgrad_eq] at hsg
  exact hsg

end Papers.arxiv_2609_10201
