module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Sufficient

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Banach Structure of $\mathcal{B}(D, \ell_2)$ and Closed-Graph Finiteness of $\|A\|_K$

This module formalizes the complex Banach space structure on the matricial Bloch space
$(\mathcal{B}(D, \ell_2), \|\cdot\|_{\mathcal{B}(D, \ell_2)})$ and defines the Köthe-dual
operator norm $\|A\|_K$, proving via the closed graph theorem that $\|A\|_K < \infty$ for every
$A \in \mathcal{B}(D, \ell_2)^K$.

## Main declarations

* `Papers.«arxiv-2607.17846».MatricialBlochSpace`: the normed and complete complex Banach space
  $\mathcal{B}(D, \ell_2)$.
* `Papers.«arxiv-2607.17846».kotheDualENorm`, `Papers.«arxiv-2607.17846».kotheDualNorm`:
  extended and real-valued Köthe-dual operator norms $\|A\|_K$.
* `Papers.«arxiv-2607.17846».kotheDualENorm_lt_top_of_mem_kotheDual`: closed-graph finiteness of
  $\|A\|_K$ on $\mathcal{B}(D, \ell_2)^K$.
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real lp

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- Extended Köthe-dual operator norm
$\|A\|_K = \sup\bigl\{\sum_{j, m} |a_{j,m} b_{j,m}| : B \in \mathcal{B}(D, \ell_2),\
\|B\|_{\mathcal{B}(D, \ell_2)} \le 1\bigr\}$. -/
@[expose] noncomputable def kotheDualENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ⨆ (B : UpperTriMatrix) (_ : B ∈ MatricialBloch ∧ blochENorm B ≤ 1), mOneENorm (schurMul A B)

/-- Real-valued Köthe-dual operator norm $\|A\|_K$. -/
noncomputable def kotheDualNorm (A : UpperTriMatrix) : ℝ := (kotheDualENorm A).toReal

lemma kotheDualENorm_def (A : UpperTriMatrix) :
    kotheDualENorm A =
      ⨆ (B : UpperTriMatrix) (_ : B ∈ MatricialBloch ∧ blochENorm B ≤ 1),
        mOneENorm (schurMul A B) := rfl

/-- The matricial Bloch Banach space $(\mathcal{B}(D, \ell_2), \|\cdot\|_{\mathcal{B}(D, \ell_2)})$.
-/
@[ext]
structure MatricialBlochSpace where
  /-- Underlying upper-triangular infinite matrix. -/
  toMatrix : UpperTriMatrix
  /-- Membership in `MatricialBloch`. -/
  mem' : toMatrix ∈ MatricialBloch

namespace MatricialBlochSpace

instance : CoeOut MatricialBlochSpace UpperTriMatrix := ⟨toMatrix⟩

instance : Zero MatricialBlochSpace where zero := ⟨0, MatricialBloch.zero_mem⟩
instance : Add MatricialBlochSpace where
  add x y := ⟨x.1 + y.1, MatricialBloch.add_mem x.2 y.2⟩
instance : Neg MatricialBlochSpace where
  neg x := ⟨-x.1, MatricialBloch.neg_mem x.2⟩
instance : Sub MatricialBlochSpace where
  sub x y := ⟨x.1 - y.1, MatricialBloch.sub_mem x.2 y.2⟩
instance : SMul ℂ MatricialBlochSpace where
  smul c x := ⟨c • x.1, MatricialBloch.smul_mem c x.2⟩
instance : SMul ℝ MatricialBlochSpace where
  smul r x := (r : ℂ) • x

@[simp] lemma zero_toMatrix : (0 : MatricialBlochSpace).toMatrix = 0 := rfl
@[simp] lemma add_toMatrix (x y : MatricialBlochSpace) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl
@[simp] lemma neg_toMatrix (x : MatricialBlochSpace) : (-x).toMatrix = -x.toMatrix := rfl
@[simp] lemma sub_toMatrix (x y : MatricialBlochSpace) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl
@[simp] lemma smul_toMatrix (c : ℂ) (x : MatricialBlochSpace) :
    (c • x).toMatrix = c • x.toMatrix := rfl
@[simp] lemma real_smul_toMatrix (r : ℝ) (x : MatricialBlochSpace) :
    (r • x).toMatrix = (r : ℂ) • x.toMatrix := rfl

instance : AddCommGroup MatricialBlochSpace where
  add_assoc _ _ _ := by ext j m; exact add_assoc _ _ _
  zero_add _ := by ext j m; exact zero_add _
  add_zero _ := by ext j m; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext j m; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext j m; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext j m; exact add_comm _ _

lemma blochNorm_eq_toReal {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) :
    blochNorm A = (blochENorm A).toReal := by
  rw [← blochENorm_ofReal_blochNorm hA, ENNReal.toReal_ofReal (blochNorm_nonneg A)]

lemma blochNorm_zero : blochNorm 0 = 0 := by
  rw [blochNorm_eq_toReal MatricialBloch.zero_mem, blochENorm_zero, ENNReal.toReal_zero]

lemma blochNorm_eq_zero_iff {B : UpperTriMatrix} (hB : B ∈ MatricialBloch) :
    blochNorm B = 0 ↔ B = 0 := by
  constructor
  · intro h0
    ext j m
    change B j m = (0 : UpperTriMatrix) j m
    by_cases hjm : (j : ℕ) ≤ (m : ℕ)
    · rw [apply_eq_diagEntry_of_le B hjm]
      have hle := norm_diagEntry_le_exp_mul_blochNorm hB ((m : ℕ) - (j : ℕ)) j
      rw [h0, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    · exact B.upper_tri (not_le.mp hjm)
  · rintro rfl; exact blochNorm_zero

lemma blochNorm_add_le {A B : UpperTriMatrix} (hA : A ∈ MatricialBloch)
    (hB : B ∈ MatricialBloch) : blochNorm (A + B) ≤ blochNorm A + blochNorm B := by
  have hlt : A + B ∈ MatricialBloch := MatricialBloch.add_mem hA hB
  have he := blochENorm_add_le A B
  rw [← blochENorm_ofReal_blochNorm hA, ← blochENorm_ofReal_blochNorm hB,
    ← blochENorm_ofReal_blochNorm hlt,
    ← ENNReal.ofReal_add (blochNorm_nonneg A) (blochNorm_nonneg B)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (blochNorm_nonneg A) (blochNorm_nonneg B))).mp he

lemma blochNorm_neg {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) :
    blochNorm (-A) = blochNorm A := by
  rw [blochNorm_eq_toReal (MatricialBloch.neg_mem hA), blochENorm_neg, ← blochNorm_eq_toReal hA]

lemma blochNorm_smul {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) (c : ℂ) :
    blochNorm (c • A) = ‖c‖ * blochNorm A := by
  rw [blochNorm_eq_toReal (MatricialBloch.smul_mem c hA), blochENorm_smul, ENNReal.toReal_mul,
    toReal_eNorm, ← blochNorm_eq_toReal hA]

noncomputable instance : NormedAddCommGroup MatricialBlochSpace :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := blochNorm x.toMatrix
      map_zero' := blochNorm_zero
      add_le' x y := blochNorm_add_le x.2 y.2
      neg' x := blochNorm_neg x.2
      eq_zero_of_map_eq_zero' x hx := by
        have h0 := (blochNorm_eq_zero_iff x.2).mp hx
        ext j m; exact congrFun (congrFun (congrArg DFunLike.coe h0) j) m }

lemma norm_eq_blochNorm (x : MatricialBlochSpace) : ‖x‖ = blochNorm x.toMatrix := rfl

lemma dist_eq_blochNorm (x y : MatricialBlochSpace) :
    dist x y = blochNorm (x.toMatrix - y.toMatrix) := by
  rw [dist_eq_norm, norm_eq_blochNorm, sub_toMatrix]

noncomputable instance : NormedSpace ℂ MatricialBlochSpace where
  one_smul _ := by ext j m; exact one_mul _
  mul_smul _ _ _ := by ext j m; exact mul_assoc _ _ _
  smul_zero _ := by ext j m; exact mul_zero _
  smul_add _ _ _ := by ext j m; exact mul_add _ _ _
  add_smul _ _ _ := by ext j m; exact add_mul _ _ _
  zero_smul _ := by ext j m; exact zero_mul _
  norm_smul_le c x := by
    rw [norm_eq_blochNorm, norm_eq_blochNorm, smul_toMatrix, blochNorm_smul x.2]

noncomputable instance : NormedSpace ℝ MatricialBlochSpace where
  one_smul _ := by ext j m; simp
  mul_smul _ _ _ := by ext j m; simp [mul_assoc]
  smul_zero _ := by ext j m; simp
  smul_add _ _ _ := by ext j m; simp
  add_smul _ _ _ := by ext j m; simp [add_mul]
  zero_smul _ := by ext j m; simp
  norm_smul_le r x := by
    change ‖(r : ℂ) • x‖ ≤ ‖r‖ * ‖x‖
    simpa [Complex.norm_real] using norm_smul_le (r : ℂ) x

/-- Completeness of `MatricialBlochSpace`: $(\mathcal{B}(D, \ell_2),
\|\cdot\|_{\mathcal{B}(D,\ell_2)})$ is a complex Banach space. -/
noncomputable instance : CompleteSpace MatricialBlochSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hentry_cauchy (j m : ℕ+) : CauchySeq (fun n ↦ (u n).toMatrix j m) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / Real.exp 1)
      (div_pos hε (Real.exp_pos 1))
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm]
    by_cases hjm : (j : ℕ) ≤ (m : ℕ)
    · have heq : (u a).toMatrix j m - (u b).toMatrix j m =
          diagEntry ((u a).toMatrix - (u b).toMatrix) ((m : ℕ) - (j : ℕ)) j := by
        rw [← apply_eq_diagEntry_of_le _ hjm]; rfl
      rw [heq]
      have hdist := hN a ha b hb
      rw [dist_eq_blochNorm] at hdist
      calc ‖diagEntry ((u a).toMatrix - (u b).toMatrix) ((m : ℕ) - (j : ℕ)) j‖
          ≤ Real.exp 1 * blochNorm ((u a).toMatrix - (u b).toMatrix) :=
            norm_diagEntry_le_exp_mul_blochNorm (MatricialBloch.sub_mem (u a).2 (u b).2) _ _
        _ < Real.exp 1 * (ε / Real.exp 1) :=
            mul_lt_mul_of_pos_left hdist (Real.exp_pos 1)
        _ = ε := mul_div_cancel₀ ε (Real.exp_pos 1).ne'
    · rw [(u a).toMatrix.upper_tri (not_le.mp hjm), (u b).toMatrix.upper_tri (not_le.mp hjm),
        sub_self, norm_zero]
      exact hε
  choose a ha using fun j m ↦ cauchySeq_tendsto_of_complete (hentry_cauchy j m)
  let B_lim : UpperTriMatrix :=
    { toFun := a
      upper_tri' := fun j m hmj ↦ by
        have hlim := ha j m
        have hz : (fun n ↦ (u n).toMatrix j m) = fun _ ↦ (0 : ℂ) := funext fun n ↦
          (u n).toMatrix.upper_tri hmj
        rw [hz] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds }
  have hdiff_tail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, blochENorm (B_lim - (u n).toMatrix) ≤
      ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpt (l : ℕ+) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (s t : Finset ℕ+) (x y : ℕ+ → ℂ) :
        ‖diagEntry (B_lim - (u n).toMatrix) 0 l‖ *
            (Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2)) +
          (1 - r ^ 2) *
            ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k *
              y k‖ ≤
        (ε / 2) * (Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2)) := by
      let Sx := Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2)
      let Sy := Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2)
      have hSx_nn : 0 ≤ Sx := Real.sqrt_nonneg _
      have hSy_nn : 0 ≤ Sy := Real.sqrt_nonneg _
      have hm_le : ∀ m ≥ N,
          ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
            (1 - r ^ 2) *
              ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                matDeriv ((u m).toMatrix - (u n).toMatrix) r j k * y k‖ ≤
          (ε / 2) * (Sx * Sy) := fun m hm ↦ by
        have hdiff_mem := MatricialBloch.sub_mem (u m).2 (u n).2
        have hlt : opENorm (matDeriv ((u m).toMatrix - (u n).toMatrix) r) < ⊤ :=
          opENorm_matDeriv_lt_top hdiff_mem hr0 hr1
        obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hlt
        have hd0 : ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ₑ ≤
            diagOpENorm ((u m).toMatrix - (u n).toMatrix) 0 := by
          rw [diagOpENorm_eq_iSup_enorm]
          exact le_iSup (fun l' : ℕ+ ↦ ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l'‖ₑ) l
        have hbl_e : ENNReal.ofReal (1 - r ^ 2) * ‖M‖ₑ +
            ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ₑ ≤
            blochENorm ((u m).toMatrix - (u n).toMatrix) := by
          rw [← opENorm_eq_enorm_of_representsOp hM, blochENorm_def]
          exact add_le_add (le_iSup (fun s' : Set.Ico (0 : ℝ) 1 ↦
            ENNReal.ofReal (1 - (s' : ℝ) ^ 2) * opENorm (matDeriv _ s')) ⟨r, hr0, hr1⟩) hd0
        have h1r : 0 < 1 - r ^ 2 := by nlinarith
        have hbl_r : (1 - r ^ 2) * ‖M‖ + ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ ≤
            ε / 2 := by
          have hdist := hN m hm n hn
          rw [dist_eq_blochNorm] at hdist
          have he : ENNReal.ofReal ((1 - r ^ 2) * ‖M‖ +
              ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖) ≤ ENNReal.ofReal (ε / 2) := by
            rw [ENNReal.ofReal_add (mul_nonneg h1r.le (norm_nonneg _)) (norm_nonneg _),
              ENNReal.ofReal_mul h1r.le, ofReal_norm, ofReal_norm]
            refine hbl_e.trans ?_
            rw [← blochENorm_ofReal_blochNorm hdiff_mem]
            exact ENNReal.ofReal_le_ofReal hdist.le
          exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp he
        let u_vec : ell2 := ∑ j ∈ s, x j • ell2Basis j
        let v_vec : ell2 := ∑ k ∈ t, y k • ell2Basis k
        have hu_norm : ‖u_vec‖ = Sx := by
          have hsq : ‖u_vec‖ ^ 2 = ∑ j ∈ s, ‖x j‖ ^ 2 := by
            have hor := orthonormal_iff_ite.mp orthonormal_ell2Basis
            rw [norm_sq_eq_re_inner (𝕜 := ℂ) u_vec]
            simp only [u_vec, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
            simp_rw [show ∀ j₁ j₂ : ℕ+, ⟪ell2Basis j₁, ell2Basis j₂⟫_ℂ = if j₁ = j₂ then 1 else 0
              from hor]
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', map_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [ite_eq_left hj, mul_comm (x j), Complex.conj_mul', ← Complex.ofReal_pow]; rfl
          rw [← Real.sqrt_sq (norm_nonneg u_vec), hsq]
        have hv_norm : ‖v_vec‖ = Sy := by
          have hsq : ‖v_vec‖ ^ 2 = ∑ k ∈ t, ‖y k‖ ^ 2 := by
            have hor := orthonormal_iff_ite.mp orthonormal_ell2Basis
            rw [norm_sq_eq_re_inner (𝕜 := ℂ) v_vec]
            simp only [v_vec, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
            simp_rw [show ∀ k₁ k₂ : ℕ+, ⟪ell2Basis k₁, ell2Basis k₂⟫_ℂ = if k₁ = k₂ then 1 else 0
              from hor]
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', map_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [ite_eq_left hk, mul_comm (y k), Complex.conj_mul', ← Complex.ofReal_pow]; rfl
          rw [← Real.sqrt_sq (norm_nonneg v_vec), hsq]
        have hinner : ⟪u_vec, M v_vec⟫_ℂ = ∑ j ∈ s, ∑ k ∈ t,
            starRingEnd ℂ (x j) * matDeriv ((u m).toMatrix - (u n).toMatrix) r j k * y k := by
          dsimp [u_vec, v_vec]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, inner_smul_left, inner_smul_right, ← opEntry_def, hM j k]
          ring
        have hM_sum : ‖∑ j ∈ s, ∑ k ∈ t,
            starRingEnd ℂ (x j) * matDeriv ((u m).toMatrix - (u n).toMatrix) r j k * y k‖ ≤
            ‖M‖ * (Sx * Sy) := by
          rw [← hinner]
          calc ‖⟪u_vec, M v_vec⟫_ℂ‖
              ≤ ‖u_vec‖ * ‖M v_vec‖ := norm_inner_le_norm _ _
            _ ≤ ‖u_vec‖ * (‖M‖ * ‖v_vec‖) :=
                mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
            _ = ‖M‖ * (Sx * Sy) := by rw [hu_norm, hv_norm]; ring
        calc ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
              (1 - r ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                matDeriv ((u m).toMatrix - (u n).toMatrix) r j k * y k‖
            ≤ ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
                (1 - r ^ 2) * (‖M‖ * (Sx * Sy)) := by gcongr
          _ = ((1 - r ^ 2) * ‖M‖ + ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖) *
                (Sx * Sy) := by ring
          _ ≤ (ε / 2) * (Sx * Sy) :=
              mul_le_mul_of_nonneg_right hbl_r (mul_nonneg hSx_nn hSy_nn)
      have htend : Tendsto (fun m : ℕ ↦
            ‖diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
              (1 - r ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                matDeriv ((u m).toMatrix - (u n).toMatrix) r j k * y k‖) atTop
          (𝓝 (‖diagEntry (B_lim - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
            (1 - r ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
              matDeriv (B_lim - (u n).toMatrix) r j k * y k‖)) := by
        have hdiag_t : Tendsto (fun m ↦ diagEntry ((u m).toMatrix - (u n).toMatrix) 0 l) atTop
            (𝓝 (diagEntry (B_lim - (u n).toMatrix) 0 l)) := by
          simp only [diagEntry_def, UpperTriMatrix.sub_apply]
          exact (ha l (shiftIndex l 0)).sub tendsto_const_nhds
        have hmd_t (j k : ℕ+) :
            Tendsto (fun m ↦ matDeriv ((u m).toMatrix - (u n).toMatrix) r j k) atTop
              (𝓝 (matDeriv (B_lim - (u n).toMatrix) r j k)) := by
          simp only [matDeriv_def, UpperTriMatrix.sub_apply]
          split_ifs
          · exact (tendsto_const_nhds.mul ((ha j k).sub tendsto_const_nhds)).mul tendsto_const_nhds
          · exact tendsto_const_nhds
        refine ((hdiag_t.norm).mul tendsto_const_nhds).add (tendsto_const_nhds.mul ?_)
        refine (tendsto_finsetSum s fun j _ ↦ tendsto_finsetSum t fun k _ ↦ ?_).norm
        exact (tendsto_const_nhds.mul (hmd_t j k)).mul tendsto_const_nhds
      exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hm_le⟩)
    have hdiag0 : diagOpENorm (B_lim - (u n).toMatrix) 0 ≤ ENNReal.ofReal (ε / 2) := by
      rw [diagOpENorm_eq_iSup_enorm]
      refine iSup_le fun l ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hpt l 0 le_rfl zero_lt_one {1} {1} (fun _ ↦ 1) (fun _ ↦ 1)
      have hnorm1 : Real.sqrt (∑ j ∈ ({1} : Finset ℕ+), ‖(1 : ℂ)‖ ^ 2) = 1 := by simp
      simp only [hnorm1, mul_one] at h
      have hnn : 0 ≤ (1 - (0 : ℝ) ^ 2) * ‖∑ x ∈ ({1} : Finset ℕ+),
          ∑ x₁ ∈ ({1} : Finset ℕ+), starRingEnd ℂ (1 : ℂ) *
            matDeriv (B_lim - (u n).toMatrix) 0 x x₁‖ := mul_nonneg (by norm_num) (norm_nonneg _)
      linarith
    let d₀ : ℝ := (diagOpENorm (B_lim - (u n).toMatrix) 0).toReal
    have hd₀_le : d₀ ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hdiag0
    have hd₀_eq : ENNReal.ofReal d₀ = diagOpENorm (B_lim - (u n).toMatrix) 0 :=
      ENNReal.ofReal_toReal (hdiag0.trans_lt ENNReal.ofReal_lt_top).ne
    have hmat_r (r : Set.Ico (0 : ℝ) 1) :
        ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (B_lim - (u n).toMatrix) r) ≤
          ENNReal.ofReal (ε / 2 - d₀) := by
      have h1r : 0 < 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
      have hCr : 0 ≤ (ε / 2 - d₀) / (1 - (r : ℝ) ^ 2) :=
        div_nonneg (by linarith) h1r.le
      have hfin : ∀ (s t : Finset ℕ+) (x y : ℕ+ → ℂ),
          ‖∑ j ∈ s, ∑ k ∈ t,
              starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ ≤
            ((ε / 2 - d₀) / (1 - (r : ℝ) ^ 2)) *
              Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2) := by
        intro s t x y
        set Sx := Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2)
        set Sy := Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2)
        have hSx_nn : 0 ≤ Sx := Real.sqrt_nonneg _
        have hSy_nn : 0 ≤ Sy := Real.sqrt_nonneg _
        have hd_sup : d₀ * (Sx * Sy) + (1 - (r : ℝ) ^ 2) *
            ‖∑ j ∈ s, ∑ k ∈ t,
              starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ ≤
            (ε / 2) * (Sx * Sy) := by
          by_cases hprod0 : Sx * Sy = 0
          · rcases mul_eq_zero.mp hprod0 with hSx0 | hSy0
            · have hx0 : ∀ j ∈ s, x j = 0 := fun j hj ↦ by
                have hsq0 : ∑ i ∈ s, ‖x i‖ ^ 2 = 0 :=
                  (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hSx0
                have hle0 : ‖x j‖ ^ 2 ≤ 0 := hsq0 ▸ Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) hj
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
              have hsum0 : ∑ j ∈ s, ∑ k ∈ t,
                  starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by simp [hx0 j hj]
              simp [hprod0, hsum0]
            · have hy0 : ∀ k ∈ t, y k = 0 := fun k hk ↦ by
                have hsq0 : ∑ i ∈ t, ‖y i‖ ^ 2 = 0 :=
                  (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hSy0
                have hle0 : ‖y k‖ ^ 2 ≤ 0 := hsq0 ▸ Finset.single_le_sum (f := fun i ↦ ‖y i‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) hk
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
              have hsum0 : ∑ j ∈ s, ∑ k ∈ t,
                  starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k = 0 :=
                Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by simp [hy0 k hk]
              simp [hprod0, hsum0]
          · have hprod_pos : 0 < Sx * Sy := lt_of_le_of_ne (mul_nonneg hSx_nn hSy_nn)
              (Ne.symm hprod0)
            have hd_l : ∀ l : ℕ+, ‖diagEntry (B_lim - (u n).toMatrix) 0 l‖ ≤
                (ε / 2) - (1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                  matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ / (Sx * Sy) := fun l ↦ by
              have h := hpt l r r.2.1 r.2.2 s t x y
              rw [le_sub_iff_add_le]
              calc ‖diagEntry (B_lim - (u n).toMatrix) 0 l‖ +
                    (1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                      matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ / (Sx * Sy)
                  = (‖diagEntry (B_lim - (u n).toMatrix) 0 l‖ * (Sx * Sy) +
                      (1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                        matDeriv (B_lim - (u n).toMatrix) r j k * y k‖) / (Sx * Sy) := by
                    rw [add_div, mul_div_cancel_right₀ _ hprod_pos.ne']
                _ ≤ ((ε / 2) * (Sx * Sy)) / (Sx * Sy) :=
                    div_le_div_of_nonneg_right h hprod_pos.le
                _ = ε / 2 := mul_div_cancel_right₀ _ hprod_pos.ne'
            have hd_e : diagOpENorm (B_lim - (u n).toMatrix) 0 ≤ ENNReal.ofReal
                ((ε / 2) - (1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t, starRingEnd ℂ (x j) *
                  matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ / (Sx * Sy)) := by
              rw [diagOpENorm_eq_iSup_enorm]
              refine iSup_le fun l ↦ ?_
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_l l)
            have hd_le' : d₀ ≤ (ε / 2) - (1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t,
                starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k‖ /
                  (Sx * Sy) :=
              ENNReal.toReal_le_of_le_ofReal (by
                have := hd_l 1; exact (norm_nonneg _).trans this) hd_e
            rw [le_sub_iff_add_le] at hd_le'
            have hmul := mul_le_mul_of_nonneg_right hd_le' hprod_pos.le
            rw [add_mul, div_mul_cancel₀ _ hprod_pos.ne'] at hmul
            exact hmul
        calc ‖∑ j ∈ s, ∑ k ∈ t,
              starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k‖
            = ((1 - (r : ℝ) ^ 2) * ‖∑ j ∈ s, ∑ k ∈ t,
                starRingEnd ℂ (x j) * matDeriv (B_lim - (u n).toMatrix) r j k * y k‖) /
                (1 - (r : ℝ) ^ 2) := (mul_div_cancel_left₀ _ h1r.ne').symm
          _ ≤ ((ε / 2 - d₀) * (Sx * Sy)) / (1 - (r : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (by linarith [hd_sup]) h1r.le
          _ = ((ε / 2 - d₀) / (1 - (r : ℝ) ^ 2)) * Sx * Sy := by ring
      obtain ⟨M, hM, hM_norm⟩ := exists_representsOp_of_finset_bound hCr hfin
      rw [opENorm_eq_enorm_of_representsOp hM, ← ofReal_norm, ← ENNReal.ofReal_mul h1r.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 - (r : ℝ) ^ 2) * ‖M‖
          ≤ (1 - (r : ℝ) ^ 2) * ((ε / 2 - d₀) / (1 - (r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hM_norm h1r.le
        _ = ε / 2 - d₀ := mul_div_cancel₀ _ h1r.ne'
    rw [blochENorm_def]
    have hsum_d0 : (ε / 2 - d₀) + d₀ = ε / 2 := by ring
    calc (⨆ r : Set.Ico (0 : ℝ) 1,
            ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (B_lim - (u n).toMatrix) r)) +
          diagOpENorm (B_lim - (u n).toMatrix) 0
        ≤ ENNReal.ofReal (ε / 2 - d₀) + ENNReal.ofReal d₀ :=
          add_le_add (iSup_le hmat_r) hd₀_eq.ge
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg, hsum_d0]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨N₁, hN₁⟩ := hdiff_tail 1 one_pos
  have hB_mem : B_lim ∈ MatricialBloch := by
    rw [show B_lim = (B_lim - (u N₁).toMatrix) + (u N₁).toMatrix by abel]
    exact MatricialBloch.add_mem
      (mem_matricialBloch_iff.mpr ((hN₁ N₁ le_rfl).trans_lt ENNReal.ofReal_lt_top)) (u N₁).2
  refine ⟨⟨B_lim, hB_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hdiff_tail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_blochNorm,
    blochNorm_eq_toReal (MatricialBloch.sub_mem hB_mem (u n).2)]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)).trans_lt (half_lt_self hε)

end MatricialBlochSpace

/-- **Closed-graph finiteness of $\|A\|_K$**: for every $A \in \mathcal{B}(D, \ell_2)^K$,
$\|A\|_K < \infty$. -/
theorem kotheDualENorm_lt_top_of_mem_kotheDual {A : UpperTriMatrix}
    (hA : A ∈ kotheDual (MatricialBloch : Set UpperTriMatrix)) :
    kotheDualENorm A < ⊤ := by
  have hmem (x : MatricialBlochSpace) :
      Memℓp (fun p : ℕ+ × ℕ+ ↦ A p.1 p.2 * x.toMatrix p.1 p.2) 1 := by
    have hm1 := mem_MOne_iff_summable.mp ((mem_kotheDual_iff.mp hA) x.toMatrix x.2)
    simp_rw [schurMul_apply] at hm1
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hm1
  let Λ_lin : MatricialBlochSpace →ₗ[ℂ] ℓ¹(ℕ+ × ℕ+, ℂ) :=
    { toFun x := ⟨fun p ↦ A p.1 p.2 * x.toMatrix p.1 p.2, hmem x⟩
      map_add' x y := by
        ext p; simp only [lp.coeFn_add, Pi.add_apply, MatricialBlochSpace.add_toMatrix,
          UpperTriMatrix.add_apply]; ring
      map_smul' c x := by
        ext p; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          MatricialBlochSpace.smul_toMatrix, UpperTriMatrix.smul_apply]; ring }
  let Λ : MatricialBlochSpace →L[ℂ] ℓ¹(ℕ+ × ℕ+, ℂ) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := Λ_lin) fun u x y hu hLu ↦ by
      ext p
      have hcoord : Tendsto (fun n ↦ (Λ_lin (u n)) p) atTop (𝓝 (y p)) :=
        ((lp.evalCLM ℂ (fun _ : ℕ+ × ℕ+ ↦ ℂ) 1 p).continuous.tendsto y).comp hLu
      have hentry : Tendsto (fun n ↦ (u n).toMatrix p.1 p.2) atTop
          (𝓝 (x.toMatrix p.1 p.2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / Real.exp 1)
          (div_pos hε (Real.exp_pos 1))
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        by_cases hjm : (p.1 : ℕ) ≤ (p.2 : ℕ)
        · have heq : (u n).toMatrix p.1 p.2 - x.toMatrix p.1 p.2 =
              diagEntry ((u n).toMatrix - x.toMatrix) ((p.2 : ℕ) - (p.1 : ℕ)) p.1 := by
            rw [← apply_eq_diagEntry_of_le _ hjm]; rfl
          rw [heq]
          have hdist := hN n hn
          rw [MatricialBlochSpace.dist_eq_blochNorm] at hdist
          calc ‖diagEntry ((u n).toMatrix - x.toMatrix) ((p.2 : ℕ) - (p.1 : ℕ)) p.1‖
              ≤ Real.exp 1 * blochNorm ((u n).toMatrix - x.toMatrix) :=
                norm_diagEntry_le_exp_mul_blochNorm
                  (MatricialBloch.sub_mem (u n).2 x.2) _ _
            _ < Real.exp 1 * (ε / Real.exp 1) :=
                mul_lt_mul_of_pos_left hdist (Real.exp_pos 1)
            _ = ε := mul_div_cancel₀ ε (Real.exp_pos 1).ne'
        · rw [(u n).toMatrix.upper_tri (not_le.mp hjm), x.toMatrix.upper_tri (not_le.mp hjm),
            sub_self, norm_zero]
          exact hε
      have hval : Tendsto (fun n ↦ (Λ_lin (u n)) p) atTop (𝓝 ((Λ_lin x) p)) := by
        change Tendsto (fun n ↦ A p.1 p.2 * (u n).toMatrix p.1 p.2) atTop
          (𝓝 (A p.1 p.2 * x.toMatrix p.1 p.2))
        exact tendsto_const_nhds.mul hentry
      exact tendsto_nhds_unique hcoord hval
  have hbd : kotheDualENorm A ≤ ENNReal.ofReal ‖Λ‖ := by
    refine iSup₂_le fun B hB ↦ ?_
    let x : MatricialBlochSpace := ⟨B, hB.1⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [MatricialBlochSpace.norm_eq_blochNorm,
        ← ENNReal.ofReal_le_ofReal_iff zero_le_one, blochENorm_ofReal_blochNorm hB.1,
        ENNReal.ofReal_one]
      exact hB.2
    have hL_norm : ‖Λ x‖ ≤ ‖Λ‖ :=
      (Λ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx_norm)
    have hm1 : mOneENorm (schurMul A B) = ENNReal.ofReal ‖Λ x‖ := by
      rw [mOneENorm_def, lp.norm_eq_tsum_rpow (p := 1) (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      have hs := (lp.memℓp (Λ x)).summable (p := 1) (by norm_num)
      simp only [ENNReal.toReal_one, Real.rpow_one] at hs
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
      refine tsum_congr fun p ↦ ?_
      rw [← ofReal_norm]; rfl
    rw [hm1]
    exact ENNReal.ofReal_le_ofReal hL_norm
  exact hbd.trans_lt ENNReal.ofReal_lt_top

end Papers.arxiv_2607_17846
