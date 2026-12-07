module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Stiemke
public import Papers.arxiv_2601_08801.MassActionDynamics

import Mathlib.Data.List.TFAE

/-!
# Stiemke's Theorem and Linear Lyapunov Functions for Inconsistent Networks

Formalization of Section 3.2 (Theorem 3.11, Theorem 3.12, and
Remark 3.13) of Agarwal, Craciun, Deshpande, and Jin (`arXiv:2601.08801`, 2026):

- **Stiemke's theorem** (Theorem 3.11):
  `stiemke_xor`, proved directly from `Matrix.xor_exists_pos_mulVec_eq_zero`.
- **Four-way equivalence for inconsistent networks** (Theorem 3.12):
  `ReactionNetwork.tfae_not_isConsistent`, proving the
  equivalence of:
  (a) `¬ G.IsConsistent`;
  (b) `∃ w : σ → ℝ, (∀ e : G.E, dotProduct w (reactionVec e.1) ≤ 0) ∧
      ∃ e₀ : G.E, dotProduct w (reactionVec e₀.1) < 0`;
  (c) for all positive rate constants `k`, `(G, k)` admits a linear Lyapunov function
      `V(x) = ∑ i, w i * x i` on `ℝ_{>0}^σ` with `V̇(x) < 0` on `ℝ_{>0}^σ`;
  (d) for all positive rate constants `k`, `(G, k)` admits no positive equilibrium.
- **Equivalence of linear and general strict-dissipation Lyapunov functions** (Remark 3.13):
  `ReactionNetwork.exists_linear_lyapunov_iff_exists_lyapunov`.
- **Example 2.4 witness**: `ReactionNetwork.example2_4Network_consistent_lyapunov_witness`.

## Main declarations

- `Papers.arxiv_2601_08801.stiemke_xor`.
- `ReactionNetwork.not_isConsistent_iff_exists_dotProduct_nonpos_lt`,
  `ReactionNetwork.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt`,
  `ReactionNetwork.tfae_not_isConsistent`,
  `ReactionNetwork.exists_linear_lyapunov_iff_exists_lyapunov`,
  `ReactionNetwork.example2_4Network_consistent_lyapunov_witness`.

## Source correspondence

- `final.tex` (`arXiv:2601.08801`):
  - Theorem 3.11: `stiemke_xor`.
  - Theorem 3.12:
    `ReactionNetwork.not_isConsistent_iff_exists_dotProduct_nonpos_lt`,
    `ReactionNetwork.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt`,
    `ReactionNetwork.tfae_not_isConsistent`.
  - Remark 3.13:
    `ReactionNetwork.exists_linear_lyapunov_iff_exists_lyapunov`.
  - Example 2.4:
    `ReactionNetwork.example2_4Network_consistent_lyapunov_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter Finset Set Topology
open scoped Matrix

/-! ### 1. Stiemke's Theorem (Theorem 3.11) -/

section Stiemke

/-- **Stiemke's Theorem**: for any finite family of vectors `u₁, ..., u_k ∈ ℝ^σ`, strictly one of
the following holds:
(a) there exist positive constants `c_i > 0` such that `∑ i, c_i • u_i = 0`; or
(b) there exists `w ∈ ℝ^σ` such that `w · u_i ≤ 0` for all `i`, with strict inequality for at
least one `i`. -/
theorem stiemke_xor {ι σ : Type*} [Fintype ι] [Fintype σ] (u : ι → σ → ℝ) :
    Xor
      (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i : ι, c i • u i = 0)
      (∃ w : σ → ℝ, (∀ i, dotProduct w (u i) ≤ 0) ∧ ∃ i, dotProduct w (u i) < 0) := by
  let A : Matrix ι σ ℝ := Matrix.of fun i j ↦ u i j
  have hL : (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ Aᵀ *ᵥ c = 0) ↔
      (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i : ι, c i • u i = 0) := by
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    simp only [funext_iff, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hR : (∃ z : σ → ℝ, 0 ≤ A *ᵥ z ∧ A *ᵥ z ≠ 0) ↔
      (∃ w : σ → ℝ, (∀ i, dotProduct w (u i) ≤ 0) ∧ ∃ i, dotProduct w (u i) < 0) := by
    have hAz (z : σ → ℝ) (i : ι) : (A *ᵥ z) i = dotProduct z (u i) := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
    constructor
    · rintro ⟨z, hz_nn, hz_ne⟩
      have hex_ne : ∃ i : ι, (A *ᵥ z) i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_ne
      refine ⟨-z, fun i ↦ ?_, i₀, ?_⟩
      · rw [neg_dotProduct, neg_nonpos, ← hAz z i]; exact hz_nn i
      · rw [neg_dotProduct, neg_lt_zero, ← hAz z i₀]; exact lt_of_le_of_ne (hz_nn i₀) hi₀.symm
    · rintro ⟨w, hw_le, i₀, hw_lt⟩
      refine ⟨-w, fun i ↦ ?_, fun hzero ↦ ?_⟩
      · rw [Pi.zero_apply, hAz (-w) i, neg_dotProduct, neg_nonneg]; exact hw_le i
      · have h0 := congrFun hzero i₀
        rw [hAz (-w) i₀, neg_dotProduct, Pi.zero_apply, neg_eq_zero] at h0; linarith
  rw [← hL, ← hR]
  exact A.xor_exists_pos_mulVec_eq_zero

end Stiemke

/-! ### 2. Equivalent Characterizations of Inconsistent Networks (Theorem 3.12 & Remark 3.13) -/

section ConsistentLyapunov

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- `G` is not consistent iff there exists `w ∈ ℝ^σ` with `w · (y' - y) ≤ 0` for all
`y → y' ∈ E` and `w · (y' - y) < 0` for at least one reaction. -/
theorem ReactionNetwork.not_isConsistent_iff_exists_dotProduct_nonpos_lt :
    ¬ G.IsConsistent ↔
      ∃ w : σ → ℝ, (∀ e : G.E, dotProduct w (reactionVec e.1) ≤ 0) ∧
        ∃ e₀ : G.E, dotProduct w (reactionVec e₀.1) < 0 := by
  have hxor := stiemke_xor (fun e : G.E ↦ reactionVec e.1)
  change Xor G.IsConsistent _ at hxor
  refine ⟨fun hncons ↦ ?_, fun hex hcons ↦ ?_⟩
  · rcases hxor with ⟨hcons, _⟩ | ⟨hex, _⟩
    · exact absurd hcons hncons
    · exact hex
  · rcases hxor with ⟨_, hnot⟩ | ⟨_, hncons⟩
    · exact hnot hex
    · exact hncons hcons

/-- Explicit linear Lyapunov function `V(x) = ∑ i, w i * x i` constructed from a separating normal
`w` satisfying `w · (y' - y) ≤ 0` on `E` with at least one strict inequality. -/
theorem ReactionNetwork.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt
    {w : σ → ℝ} (hw_le : ∀ e : G.E, dotProduct w (reactionVec e.1) ≤ 0)
    {e₀ : G.E} (hw_lt : dotProduct w (reactionVec e₀.1) < 0)
    {k : G.E → ℝ} (hk : G.HasPosRates k) :
    let V : (σ → ℝ) → ℝ := fun x ↦ ∑ i : σ, w i * x i
    IsLyapunovFunctionOn (G.massActionDrift k) posOrthant V ∧
      IsLyapunovFunctionOn (G.massActionDrift k) nonnegOrthant V ∧
      ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0 := by
  classical
  intro V
  have hw_ne_zero : w ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hw_lt; exact lt_irrefl 0 hw_lt
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne_zero
  simp only [Pi.zero_apply] at hi₀
  have hnonconst_pos : ¬ ∃ c : ℝ, ∀ x ∈ posOrthant, V x = c := by
    rintro ⟨c, hc⟩
    let x₁ : σ → ℝ := fun _ ↦ 1
    let x₂ : σ → ℝ := Function.update x₁ i₀ 2
    have hx₁ : x₁ ∈ posOrthant := fun _ ↦ zero_lt_one
    have hx₂ : x₂ ∈ posOrthant := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [x₂]
      · simp [x₂, x₁, hj]
    have hdiff : V x₂ - V x₁ = w i₀ := by
      simp only [V, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp [x₂, x₁]; ring
      · intro j _ hj; simp [x₂, x₁, hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    exact hi₀ (by linarith [hc x₁ hx₁, hc x₂ hx₂])
  have hnonconst_nn : ¬ ∃ c : ℝ, ∀ x ∈ nonnegOrthant, V x = c := fun ⟨c, hc⟩ ↦
    hnonconst_pos ⟨c, fun x hx ↦ hc x (posOrthant_subset_nonnegOrthant hx)⟩
  have hV_contDiff : ContDiff ℝ 1 V := by
    let L : (σ → ℝ) →L[ℝ] ℝ :=
      ∑ i : σ, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i
    have hVL : V = L := by ext z; simp [V, L, sum_apply, smul_eq_mul]
    rw [hVL]; exact L.contDiff
  have hlie_formula : ∀ x : σ → ℝ, lieDeriv (G.massActionDrift k) V x =
      ∑ e : G.E, k e * complexPower x e.1.1 * dotProduct w (reactionVec e.1) := by
    intro x
    rw [lieDeriv_linear]
    simp only [ReactionNetwork.massActionDrift_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [dotProduct, reactionVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlie_neg : ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0 := by
    intro x hx
    rw [hlie_formula]
    calc ∑ e : G.E, k e * complexPower x e.1.1 * dotProduct w (reactionVec e.1)
      _ < ∑ _ : G.E, (0 : ℝ) := Finset.sum_lt_sum
          (fun e _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hk e).le (complexPower_pos hx e.1.1).le) (hw_le e))
          ⟨e₀, Finset.mem_univ e₀,
            mul_neg_of_pos_of_neg (mul_pos (hk e₀) (complexPower_pos hx e₀.1.1)) hw_lt⟩
      _ = 0 := Finset.sum_const_zero
  have hlie_nonpos_nn : ∀ x ∈ nonnegOrthant, lieDeriv (G.massActionDrift k) V x ≤ 0 := by
    intro x hx; rw [hlie_formula]
    refine Finset.sum_nonpos fun e _ ↦ mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk e).le ?_)
      (hw_le e)
    rw [complexPower_def]; exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
  exact ⟨IsLyapunovFunctionOn.of_contDiff hV_contDiff hnonconst_pos fun x hx ↦ (hlie_neg x hx).le,
    IsLyapunovFunctionOn.of_contDiff hV_contDiff hnonconst_nn hlie_nonpos_nn, hlie_neg⟩

/-- For any reaction network `G = (V, E)`, the following four statements are equivalent:
(a) `G` is not consistent;
(b) there exists `w ∈ ℝ^σ` with `w · (y' - y) ≤ 0` for all `y → y' ∈ E` and `< 0` for at least one
    reaction;
(c) for every positive rate vector `k`, `(G, k)` admits a linear Lyapunov function
    `V(x) = ∑ i, w i * x i` on `ℝ_{>0}^σ` with `V̇(x) < 0` for all `x ∈ ℝ_{>0}^σ`;
(d) for every positive rate vector `k`, `(G, k)` admits no positive equilibrium. -/
theorem ReactionNetwork.tfae_not_isConsistent :
    List.TFAE [
      ¬ G.IsConsistent,
      ∃ w : σ → ℝ, (∀ e : G.E, dotProduct w (reactionVec e.1) ≤ 0) ∧
        ∃ e₀ : G.E, dotProduct w (reactionVec e₀.1) < 0,
      ∀ k : G.E → ℝ, G.HasPosRates k →
        ∃ w : σ → ℝ,
          let V : (σ → ℝ) → ℝ := fun x ↦ ∑ i : σ, w i * x i
          IsLyapunovFunctionOn (G.massActionDrift k) posOrthant V ∧
            ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0,
      ∀ k : G.E → ℝ, G.HasPosRates k → ¬ ∃ x : σ → ℝ, G.IsPosEquilibrium k x
    ] := by
  tfae_have 1 ↔ 2 := G.not_isConsistent_iff_exists_dotProduct_nonpos_lt
  tfae_have 2 → 3 := by
    rintro ⟨w, hw_le, e₀, hw_lt⟩ k hk
    obtain ⟨hlyap_pos, _, hlt⟩ :=
      G.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt hw_le hw_lt hk
    exact ⟨w, hlyap_pos, hlt⟩
  tfae_have 3 → 4 := by
    intro h3 k hk ⟨x, hx_pos, hdrift0⟩
    obtain ⟨w, _, hlt⟩ := h3 k hk
    have hneg := hlt x hx_pos
    have hdrift0' : G.massActionDrift k x = 0 := hdrift0
    rw [lieDeriv_def, hdrift0', map_zero] at hneg
    exact lt_irrefl 0 hneg
  tfae_have 4 → 1 := by
    intro h4 hcons
    obtain ⟨lam, hlam_pos, hlam_sum⟩ := hcons
    refine h4 lam hlam_pos ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    change G.massActionDrift lam (fun _ ↦ 1) = 0
    rw [ReactionNetwork.massActionDrift_def]
    simp only [complexPower_one, mul_one]
    exact hlam_sum
  tfae_finish

/-- Existence of a linear Lyapunov function with strict dissipation `V̇(x) < 0` on `ℝ_{>0}^σ` for
all rate constants `k` is equivalent to existence of an arbitrary Lyapunov function (`C¹` on an open
neighborhood of `ℝ_{>0}^σ`, such as `ℝ_{>0}^σ` itself) with `V̇(x) < 0` on `ℝ_{>0}^σ` for all
rate constants `k`. -/
theorem ReactionNetwork.exists_linear_lyapunov_iff_exists_lyapunov :
    (∀ k : G.E → ℝ, G.HasPosRates k →
      ∃ w : σ → ℝ,
        let V : (σ → ℝ) → ℝ := fun x ↦ ∑ i : σ, w i * x i
        IsLyapunovFunctionOn (G.massActionDrift k) posOrthant V ∧
          ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0) ↔
    (∀ k : G.E → ℝ, G.HasPosRates k →
      ∃ V : (σ → ℝ) → ℝ,
        IsLyapunovFunctionOn (G.massActionDrift k) posOrthant V ∧
          ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw_lyap, hw_lt⟩ := h k hk
    exact ⟨fun x ↦ ∑ i : σ, w i * x i, hw_lyap, hw_lt⟩
  · have h4 : ∀ k : G.E → ℝ, G.HasPosRates k → ¬ ∃ x : σ → ℝ, G.IsPosEquilibrium k x := by
      intro k hk ⟨x, hx_pos, hdrift0⟩
      obtain ⟨V, _, hlt⟩ := h k hk
      have hneg := hlt x hx_pos
      have hdrift0' : G.massActionDrift k x = 0 := hdrift0
      rw [lieDeriv_def, hdrift0', map_zero] at hneg
      exact lt_irrefl 0 hneg
    exact (G.tfae_not_isConsistent.out 4 3).mp h4

end ConsistentLyapunov

/-! ### 3. Concrete Non-Degenerate Witness (Example 2.4) -/

section Witness

/-- Non-degenerate consistency and linear Lyapunov witness on `example24Network`:
the network is not consistent, `V(x) = -x₀ + (1/2)(x₁ + x₂)` is a Lyapunov function on both
`ℝ_{>0}³` and `ℝ_{≥0}³` with `V̇(x) < 0` on `ℝ_{>0}³` for unit rates, and `(example24Network, k')`
admits no positive equilibrium for any positive rate vector `k'`. -/
theorem ReactionNetwork.example2_4Network_consistent_lyapunov_witness :
    let k : ReactionNetwork.example24Network.E → ℝ := fun _ ↦ 1
    let V : (Fin 3 → ℝ) → ℝ := fun x ↦ -x 0 + (1 / 2 : ℝ) * (x 1 + x 2)
    ¬ ReactionNetwork.example24Network.IsConsistent ∧
      IsLyapunovFunctionOn (ReactionNetwork.example24Network.massActionDrift k) posOrthant V ∧
      IsLyapunovFunctionOn (ReactionNetwork.example24Network.massActionDrift k) nonnegOrthant V ∧
      (∀ x ∈ posOrthant,
        lieDeriv (ReactionNetwork.example24Network.massActionDrift k) V x < 0) ∧
      (∀ k' : ReactionNetwork.example24Network.E → ℝ,
        ReactionNetwork.example24Network.HasPosRates k' →
          ¬ ∃ x : Fin 3 → ℝ, ReactionNetwork.example24Network.IsPosEquilibrium k' x) := by
  let w : Fin 3 → ℝ := ![-1, 1 / 2, 1 / 2]
  let e₀ : ReactionNetwork.example24Network.E :=
    ⟨(![1, 1, 0], ![2, 0, 0]), by simp [ReactionNetwork.example2_4Network_E]⟩
  have hw_le : ∀ e : ReactionNetwork.example24Network.E,
      dotProduct w (ReactionNetwork.reactionVec e.1) ≤ 0 := by
    rintro ⟨e, he⟩
    rw [ReactionNetwork.example2_4Network_E, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      norm_num [dotProduct, Fin.sum_univ_three, w, ReactionNetwork.reactionVec_apply]
  have hw_lt : dotProduct w (ReactionNetwork.reactionVec e₀.1) < 0 := by
    norm_num [dotProduct, Fin.sum_univ_three, w, e₀, ReactionNetwork.reactionVec_apply]
  have hncons : ¬ ReactionNetwork.example24Network.IsConsistent :=
    ReactionNetwork.example24Network.not_isConsistent_iff_exists_dotProduct_nonpos_lt.mpr
      ⟨w, hw_le, e₀, hw_lt⟩
  have hno_eq := (ReactionNetwork.example24Network.tfae_not_isConsistent.out 1 4).mp hncons
  let k : ReactionNetwork.example24Network.E → ℝ := fun _ ↦ 1
  have hlin :=
    ReactionNetwork.example24Network.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt
      hw_le hw_lt (fun _ ↦ zero_lt_one : ReactionNetwork.example24Network.HasPosRates k)
  have hV_eq : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, w i * x i) =
      fun x : Fin 3 → ℝ ↦ -x 0 + (1 / 2 : ℝ) * (x 1 + x 2) := by
    ext x; norm_num [Fin.sum_univ_three, w]; ring
  rw [hV_eq] at hlin; exact ⟨hncons, hlin.1, hlin.2.1, hlin.2.2, hno_eq⟩

end Witness

end Papers.arxiv_2601_08801
