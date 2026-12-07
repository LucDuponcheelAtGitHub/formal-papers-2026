module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Mahmudul Hasan, "Costs of
   Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting", arXiv:2607.28703 (v2),
   https://arxiv.org/abs/2607.28703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28703.Prelims

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Aggregate Column Width Bounds for the Prefix Matrix

This module establishes matching two-sided bounds on the aggregate column width
$D_k(T_n)$ of the $n \times n$ lower-triangular prefix-sum matrix $T_n$, formalized under standard
Lean axioms.

## Main declarations

- `prefixCol`, `prefixCol_def`, `prefixCol_apply`: the $j$-th column vector $t_j = T_n e_j$
  in $\ell_2^n$.
- `aggregateColumnWidth_prefixMatrix_ge`: lower bound
  $D_k(T_n) \ge \frac{1}{16\sqrt{2}} \frac{n^{3/2}}{\sqrt{k}}$ for $n \ge 16$ and
  $1 \le k \le n / 16$.
- `aggregateColumnWidth_prefixMatrix_le`: upper bound
  $D_k(T_n) \le \sqrt{2} \frac{n^{3/2}}{\sqrt{k}}$ for $1 \le k \le n$.
- `aggregateColumnWidth_prefixMatrix_two_sided`: uniform two-sided order
  $D_k(T_n) = \Theta(n^{3/2} / \sqrt{k})$ for $n \ge 16$ and $1 \le k \le n / 16$.

## Source correspondence

- `Paper.tex`:
  - Appendix `A`, Lemma `A.1` (`\label{lem:width-lower}`):
    `aggregateColumnWidth_prefixMatrix_ge`.
  - Appendix `A`, Lemma `A.2` (`\label{lem:width-upper}`):
    `aggregateColumnWidth_prefixMatrix_le`, `aggregateColumnWidth_prefixMatrix_two_sided`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset
open scoped RealInnerProductSpace

noncomputable section

/-- The $j$-th column $t_j = T_n e_j$ of the $n \times n$ prefix matrix $T_n$, equal to the
indicator vector of $\{i \in \mathrm{Fin}\,n : j \le i\}$ in $\ell_2^n$. -/
def prefixCol (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ prefixMatrix n i j)

/-- Definitional expansion of `prefixCol`. -/
theorem prefixCol_def (n : ℕ) (j : Fin n) :
    prefixCol n j = WithLp.toLp 2 (fun i : Fin n ↦ prefixMatrix n i j) := rfl

/-- Coordinatewise evaluation of `prefixCol`. -/
@[simp, grind =] theorem prefixCol_apply (n : ℕ) (j i : Fin n) :
    (prefixCol n j).ofLp i = if j ≤ i then 1 else 0 :=
  prefixMatrix_apply n i j

private lemma ofLp_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ b ∈ s, f b).ofLp i = ∑ b ∈ s, (f b).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma strictMono_add_le {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f)
    (a : Fin N) : ∀ k : ℕ, (hk : a.val + k < N) → k ≤ f ⟨a.val + k, hk⟩ - f a
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have hk' : a.val + k < N := Nat.lt_of_succ_lt hk
    have ih := strictMono_add_le hf a k hk'
    have hlt : f ⟨a.val + k, hk'⟩ < f ⟨a.val + (k + 1), hk⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hle : f a ≤ f ⟨a.val + k, hk'⟩ :=
      hf.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right a.val k))
    omega

private lemma strictMono_nat_sub_le {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f)
    {a b : Fin N} (hab : a ≤ b) : b.val - a.val ≤ f b - f a := by
  have hb : b.val < N := b.isLt
  have hk : a.val + (b.val - a.val) < N := by omega
  have h := strictMono_add_le hf a (b.val - a.val) hk
  have heq : (⟨a.val + (b.val - a.val), hk⟩ : Fin N) = b := Fin.ext (by dsimp only; omega)
  rwa [heq] at h

private lemma card_filter_Ico_fin {n : ℕ} (u v : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ u ≤ i ∧ i < v).card = v.val - u.val := by
  rw [← Nat.card_Ico u.val v.val]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.val_injective h)
    (fun k hk ↦ ?_)
  obtain ⟨huk, hkv⟩ := Finset.mem_Ico.mp hk
  exact ⟨⟨k, lt_trans hkv v.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hkv⟩, rfl⟩

private lemma prefixCol_sub_apply {n : ℕ} {u v : Fin n} (huv : u ≤ v) (i : Fin n) :
    (prefixCol n u - prefixCol n v).ofLp i = if u ≤ i ∧ i < v then 1 else 0 := by
  rw [PiLp.sub_apply, prefixCol_apply, prefixCol_apply]
  by_cases hui : u ≤ i <;> by_cases hvi : v ≤ i
  · have hlt : ¬ (i < v) := not_lt_of_ge hvi
    simp [hui, hvi, hlt]
  · have hlt : i < v := lt_of_not_ge hvi
    simp [hui, hvi, hlt]
  · exact absurd (huv.trans hvi) hui
  · simp [hui, hvi]

private lemma norm_sq_prefixCol_sub {n : ℕ} {u v : Fin n} (huv : u ≤ v) :
    ‖prefixCol n u - prefixCol n v‖ ^ 2 = ((v.val - u.val : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [prefixCol_sub_apply huv, Real.norm_eq_abs, sq_abs, ite_pow, one_pow,
    zero_pow two_ne_zero, Finset.sum_boole, card_filter_Ico_fin u v]

private lemma inner_prefixCol_sub_eq_zero {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (huv₁ : u₁ ≤ v₁) (huv₂ : u₂ ≤ v₂) (hdisj : v₁ ≤ u₂) :
    inner ℝ (prefixCol n u₁ - prefixCol n v₁) (prefixCol n u₂ - prefixCol n v₂) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [star_trivial, prefixCol_sub_apply huv₁, prefixCol_sub_apply huv₂]
  by_cases h1 : u₁ ≤ i ∧ i < v₁
  · by_cases h2 : u₂ ≤ i ∧ i < v₂
    · exact absurd (lt_of_lt_of_le h1.2 (hdisj.trans h2.1)) (lt_irrefl i)
    · simp [h1, h2]
  · simp [h1]

private lemma infDist_sub_le {n : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist (u - v) (E : Set _) ≤
      Metric.infDist u (E : Set _) + Metric.infDist v (E : Set _) := by
  rw [← E.dist_starProjection_eq_infDist, ← E.dist_starProjection_eq_infDist,
    ← E.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm, dist_eq_norm, map_sub]
  rw [show u - v - (E.starProjection u - E.starProjection v) =
    (u - E.starProjection u) - (v - E.starProjection v) by abel]
  exact norm_sub_le _ _

private lemma infDist_smul_of_nonneg {n : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist (c • u) (E : Set _) = c * Metric.infDist u (E : Set _) := by
  rw [← E.dist_starProjection_eq_infDist, ← E.dist_starProjection_eq_infDist,
    dist_eq_norm, dist_eq_norm, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]

private lemma infDist_sq_add_norm_starProjection_sq {n : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist u (E : Set _) ^ 2 + ‖E.starProjection u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hpy := E.norm_sq_eq_add_norm_sq_starProjection u
  have horth : Eᗮ.starProjection u = u - E.starProjection u :=
    eq_sub_of_add_eq' (E.starProjection_add_starProjection_orthogonal u)
  rw [← E.dist_starProjection_eq_infDist, dist_eq_norm, ← horth]
  linarith

private lemma sum_norm_starProjection_sq_le {n M : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {y : Fin M → EuclideanSpace ℝ (Fin n)} (hy : Orthonormal ℝ y) :
    ∑ l : Fin M, ‖E.starProjection (y l)‖ ^ 2 ≤ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hproj : ∀ l : Fin M, ‖E.starProjection (y l)‖ ^ 2 =
      ∑ m : Fin (Module.finrank ℝ E),
        ‖inner ℝ (y l) (b m : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    intro l
    rw [Submodule.starProjection_apply, Submodule.norm_coe,
      ← b.sum_sq_norm_inner_right (E.orthogonalProjectionOnto (y l))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
      ← E.inner_starProjection_left_eq_right,
      E.starProjection_eq_self_iff.mpr (b m).2, real_inner_comm]
  simp_rw [hproj]
  rw [Finset.sum_comm]
  calc ∑ m : Fin (Module.finrank ℝ E),
        ∑ l : Fin M, ‖inner ℝ (y l) (b m : EuclideanSpace ℝ (Fin n))‖ ^ 2
      ≤ ∑ m : Fin (Module.finrank ℝ E),
          ‖(b m : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hy.sum_inner_products_le (b m : EuclideanSpace ℝ (Fin n))
    _ = ∑ _m : Fin (Module.finrank ℝ E), (1 : ℝ) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Submodule.norm_coe, b.orthonormal.1 m, one_pow]
    _ = Module.finrank ℝ E := by simp

private lemma sub_finrank_le_sum_infDist_sq_of_orthonormal {n M k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hE : Module.finrank ℝ E ≤ k)
    {y : Fin M → EuclideanSpace ℝ (Fin n)} (hy : Orthonormal ℝ y) :
    (M : ℝ) - k ≤ ∑ l : Fin M, Metric.infDist (y l) (E : Set _) ^ 2 := by
  have hterm : ∀ l : Fin M,
      Metric.infDist (y l) (E : Set _) ^ 2 = 1 - ‖E.starProjection (y l)‖ ^ 2 := by
    intro l
    have h1 := infDist_sq_add_norm_starProjection_sq E (y l)
    rw [hy.1 l, one_pow] at h1
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  have hproj : ∑ l : Fin M, ‖E.starProjection (y l)‖ ^ 2 ≤ k :=
    (sum_norm_starProjection_sq_le E hy).trans (Nat.cast_le.mpr hE)
  linarith

/-- Lower bound on the aggregate column width of the $n \times n$ prefix matrix: for $n \ge 16$
and $1 \le k \le n / 16$,
$\frac{1}{16\sqrt{2}} \frac{n^{3/2}}{\sqrt{k}} \le D_k(T_n)$. -/
theorem aggregateColumnWidth_prefixMatrix_ge {n k : ℕ}
    (hn : 16 ≤ n) (hk : 1 ≤ k) (hkn : 16 * k ≤ n) :
    (1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) ≤
      aggregateColumnWidth (prefixMatrix n) k := by
  rw [le_aggregateColumnWidth_iff]
  intro E hE
  simp_rw [← prefixCol_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let θ : ℝ := Real.sqrt ((n : ℝ) / (128 * k))
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_sq : θ ^ 2 = (n : ℝ) / (128 * k) := Real.sq_sqrt (by positivity)
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ Metric.infDist (prefixCol n j) (E : Set _) < θ
  have hS_lt : 2 * S.card < n := by
    by_contra! hS_ge
    let M : ℕ := 2 * k
    let s : ℕ := S.card / (4 * k)
    have h4k_pos : 0 < 4 * k := by omega
    have hs_ge : 2 ≤ s := (Nat.le_div_iff_mul_le h4k_pos).mpr (by omega)
    have hs_pos : 0 < s := by omega
    have h4ks_le : 4 * k * s ≤ S.card := by
      simpa [s, Nat.mul_comm] using Nat.mul_div_le S.card (4 * k)
    have hn_lt : n < 16 * k * s := by
      have hrem : S.card < 4 * k * s + 4 * k := by
        have hlt := Nat.lt_div_mul_add h4k_pos (a := S.card)
        simpa [s, Nat.mul_comm] using hlt
      have h4k_lt : 4 * k < 4 * k * s := by
        calc 4 * k = 4 * k * 1 := (mul_one _).symm
          _ < 4 * k * s := Nat.mul_lt_mul_of_pos_left (by omega) h4k_pos
      have h16 : 16 * k * s = 2 * (4 * k * s + 4 * k * s) := by ring
      omega
    let g : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    have hσ_lt : ∀ l : Fin M, 2 * l.val * s < S.card := fun l ↦ by
      have hl : l.val < 2 * k := l.isLt
      nlinarith
    have hτ_lt : ∀ l : Fin M, (2 * l.val + 1) * s < S.card := fun l ↦ by
      have hl : l.val < 2 * k := l.isLt
      nlinarith
    let σIdx : Fin M → Fin S.card := fun l ↦ ⟨2 * l.val * s, hσ_lt l⟩
    let τIdx : Fin M → Fin S.card := fun l ↦ ⟨(2 * l.val + 1) * s, hτ_lt l⟩
    let σ : Fin M → Fin n := fun l ↦ g (σIdx l)
    let τ : Fin M → Fin n := fun l ↦ g (τIdx l)
    have hστ_le : ∀ l : Fin M, σ l ≤ τ l := fun l ↦
      g.monotone (Fin.mk_le_mk.mpr (by nlinarith))
    have hτ_σ_le : ∀ {l l' : Fin M}, l < l' → τ l ≤ σ l' := fun {l l'} hll' ↦
      g.monotone (Fin.mk_le_mk.mpr (by
        have h1 : l.val + 1 ≤ l'.val := hll'
        nlinarith))
    let x : Fin M → EuclideanSpace ℝ (Fin n) := fun l ↦ prefixCol n (σ l) - prefixCol n (τ l)
    have hx_norm_sq : ∀ l : Fin M, (s : ℝ) ≤ ‖x l‖ ^ 2 := fun l ↦ by
      rw [norm_sq_prefixCol_sub (hστ_le l)]
      have hsub : (τIdx l).val - (σIdx l).val ≤ (τ l).val - (σ l).val :=
        strictMono_nat_sub_le (Fin.val_strictMono.comp g.strictMono)
          (Fin.mk_le_mk.mpr (show (σIdx l).val ≤ (τIdx l).val by dsimp [σIdx, τIdx]; nlinarith))
      have hdiff : (τIdx l).val - (σIdx l).val = s := by
        dsimp [σIdx, τIdx]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [hdiff] at hsub
      exact Nat.cast_le.mpr hsub
    have hs_real_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    have hx_norm_pos : ∀ l : Fin M, 0 < ‖x l‖ := fun l ↦
      (norm_nonneg (x l)).lt_of_ne' (sq_pos_iff.mp (lt_of_lt_of_le hs_real_pos (hx_norm_sq l)))
    let y : Fin M → EuclideanSpace ℝ (Fin n) := fun l ↦ (‖x l‖)⁻¹ • x l
    have hy_ortho : Orthonormal ℝ y := by
      refine orthonormal_iff_ite.mpr fun l l' ↦ ?_
      split_ifs with hll'
      · subst hll'
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hx_norm_pos l)), inv_mul_cancel₀ (hx_norm_pos l).ne', one_pow]
      · rw [real_inner_smul_left, real_inner_smul_right]
        have hinner : inner ℝ (x l) (x l') = 0 := by
          rcases lt_or_gt_of_ne hll' with hlt | hgt
          · exact inner_prefixCol_sub_eq_zero (hστ_le l) (hστ_le l') (hτ_σ_le hlt)
          · rw [real_inner_comm]
            exact inner_prefixCol_sub_eq_zero (hστ_le l') (hστ_le l) (hτ_σ_le hgt)
        simp [hinner]
    have hbessel : (k : ℝ) ≤ ∑ l : Fin M, Metric.infDist (y l) (E : Set _) ^ 2 := by
      have h := sub_finrank_le_sum_infDist_sq_of_orthonormal E hE hy_ortho
      have hMk : (M : ℝ) - k = k := by
        dsimp [M]; push_cast; ring
      rwa [hMk] at h
    have hy_dist_sq : ∀ l : Fin M, Metric.infDist (y l) (E : Set _) ^ 2 < 4 * θ ^ 2 / s := by
      intro l
      have hσS : σ l ∈ S := Finset.orderEmbOfFin_mem S rfl (σIdx l)
      have hτS : τ l ∈ S := Finset.orderEmbOfFin_mem S rfl (τIdx l)
      have hdσ : Metric.infDist (prefixCol n (σ l)) (E : Set _) < θ :=
        (Finset.mem_filter.mp hσS).2
      have hdτ : Metric.infDist (prefixCol n (τ l)) (E : Set _) < θ :=
        (Finset.mem_filter.mp hτS).2
      have hdx : Metric.infDist (x l) (E : Set _) < 2 * θ :=
        (infDist_sub_le E (prefixCol n (σ l)) (prefixCol n (τ l))).trans_lt (by linarith)
      have hinv_pos : 0 < (‖x l‖)⁻¹ := inv_pos.mpr (hx_norm_pos l)
      have hinv_le : (‖x l‖)⁻¹ ≤ (Real.sqrt s)⁻¹ := by
        refine inv_anti₀ (Real.sqrt_pos.mpr hs_real_pos) ?_
        exact Real.sqrt_le_iff.mpr ⟨(hx_norm_pos l).le, hx_norm_sq l⟩
      have hdy : Metric.infDist (y l) (E : Set _) < 2 * θ / Real.sqrt s := by
        rw [infDist_smul_of_nonneg E hinv_pos.le (x l)]
        calc (‖x l‖)⁻¹ * Metric.infDist (x l) (E : Set _)
            < (‖x l‖)⁻¹ * (2 * θ) := mul_lt_mul_of_pos_left hdx hinv_pos
          _ ≤ (Real.sqrt s)⁻¹ * (2 * θ) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = 2 * θ / Real.sqrt s := by ring
      have hdy_sq : Metric.infDist (y l) (E : Set _) ^ 2 < (2 * θ / Real.sqrt s) ^ 2 :=
        sq_lt_sq' (by linarith [Metric.infDist_nonneg (x := y l) (s := (E : Set _))]) hdy
      have hsq_eq : (2 * θ / Real.sqrt s) ^ 2 = 4 * θ ^ 2 / s := by
        rw [div_pow, mul_pow, Real.sq_sqrt hs_real_pos.le]; norm_num
      rwa [hsq_eq] at hdy_sq
    have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by dsimp [M]; omega⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ l : Fin M, Metric.infDist (y l) (E : Set _) ^ 2 <
        ∑ _l : Fin M, (4 * θ ^ 2 / (s : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hM_ne fun l _ ↦ hy_dist_sq l
    have hrhs_lt : (∑ _l : Fin M, (4 * θ ^ 2 / (s : ℝ))) < (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hθ_sq]
      have hM_cast : (M : ℝ) = 2 * k := by dsimp [M]; push_cast; ring
      have hsimp : (M : ℝ) * (4 * ((n : ℝ) / (128 * k)) / s) = (n : ℝ) / (16 * s) := by
        rw [hM_cast]
        field_simp [hk_pos.ne', hs_real_pos.ne']
        norm_num
      rw [hsimp, div_lt_iff₀ (by positivity)]
      have hn_lt' : n < k * (16 * s) := by nlinarith
      exact_mod_cast hn_lt'
    linarith
  have hcomp_card : (n : ℝ) / 2 ≤ ((Finset.univ \ S : Finset (Fin n)).card : ℝ) := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hle' : S.card ≤ n := by simpa using hle
    have h2S : 2 * (S.card : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * S.card ≤ n)
    rw [Nat.cast_sub hle']
    linarith
  have hcomp_sum : ((Finset.univ \ S : Finset (Fin n)).card : ℝ) * θ ≤
      ∑ j : Fin n, Metric.infDist (prefixCol n j) (E : Set _) := by
    calc ((Finset.univ \ S : Finset (Fin n)).card : ℝ) * θ
        = ∑ _j ∈ Finset.univ \ S, θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ \ S, Metric.infDist (prefixCol n j) (E : Set _) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
          by_contra! hlt
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      _ ≤ ∑ j : Fin n, Metric.infDist (prefixCol n j) (E : Set _) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Metric.infDist_nonneg
  have halg : (1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) =
      ((n : ℝ) / 2) * θ := by
    have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h128 : Real.sqrt (128 * (k : ℝ)) = 8 * Real.sqrt 2 * Real.sqrt k := by
      rw [show (128 : ℝ) * k = (8 ^ 2 * 2) * k by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    dsimp [θ]
    rw [hrpow, Real.sqrt_div hn_pos.le, h128]
    ring
  rw [halg]
  exact (mul_le_mul_of_nonneg_right hcomp_card hθ_pos.le).trans hcomp_sum

/-- Upper bound on the aggregate column width of the $n \times n$ prefix matrix: for
$1 \le k \le n$, $D_k(T_n) \le \sqrt{2} \frac{n^{3/2}}{\sqrt{k}}$. -/
theorem aggregateColumnWidth_prefixMatrix_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    aggregateColumnWidth (prefixMatrix n) k ≤
      Real.sqrt 2 * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let B : ℕ := (n + k - 1) / k
  have hB_pos : 0 < B := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hn_le_kB : n ≤ k * B := by
    have hlt : n + k - 1 < B * k + k := Nat.lt_div_mul_add hk (a := n + k - 1)
    rw [Nat.mul_comm B k] at hlt
    omega
  have hBk_le : (B : ℝ) ≤ 2 * (n : ℝ) / k := by
    have hnat : B * k ≤ 2 * n := by
      have hdiv : B * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
      omega
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hnat
  let blockVec : Fin k → EuclideanSpace ℝ (Fin n) := fun b ↦
    WithLp.toLp 2 (fun i : Fin n ↦
      if b.val * B ≤ i.val ∧ i.val < (b.val + 1) * B then (1 : ℝ) else 0)
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range blockVec)
  have hE : Module.finrank ℝ E ≤ k := by
    have hrange : Set.range blockVec = (Finset.univ.image blockVec : Set _) := by
      ext; simp
    rw [show E = Submodule.span ℝ (Finset.univ.image blockVec : Set _) from by rw [← hrange]]
    exact (finrank_span_le_card _).trans
      (by simpa using Finset.card_image_le (f := blockVec) (s := Finset.univ))
  have hcol_dist : ∀ j : Fin n,
      Metric.infDist (prefixCol n j) (E : Set _) ≤ Real.sqrt (2 * (n : ℝ) / k) := by
    intro j
    let b₀ : ℕ := j.val / B
    let v : EuclideanSpace ℝ (Fin n) :=
      ∑ b : Fin k, if b₀ < b.val then blockVec b else 0
    have hv_mem : v ∈ E := by
      refine E.sum_mem fun b _ ↦ ?_
      split_ifs
      · exact Submodule.subset_span ⟨b, rfl⟩
      · exact E.zero_mem
    have hv_apply : ∀ i : Fin n, v.ofLp i = if b₀ < i.val / B then 1 else 0 := by
      intro i
      dsimp [v]
      rw [ofLp_sum]
      have hbi_lt : i.val / B < k :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (by rw [Nat.mul_comm]; exact hn_le_kB))
      let bi : Fin k := ⟨i.val / B, hbi_lt⟩
      rw [Finset.sum_eq_single bi]
      · have hlo : bi.val * B ≤ i.val := by
          simpa [bi, Nat.mul_comm] using Nat.mul_div_le i.val B
        have hhi : i.val < (bi.val + 1) * B := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add hB_pos (a := i.val)
        split_ifs with hb
        · simp [blockVec, hlo, hhi]
        · rfl
      · intro b _ hne
        split_ifs with hb
        · have hnot : ¬ (b.val * B ≤ i.val ∧ i.val < (b.val + 1) * B) := by
            rintro ⟨h1, h2⟩
            have hdiv : i.val / B = b.val := by
              have hle1 : b.val ≤ i.val / B := (Nat.le_div_iff_mul_le hB_pos).mpr h1
              have hlt1 : i.val / B < b.val + 1 :=
                Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              omega
            exact hne (Fin.ext hdiv.symm)
          simp [blockVec, hnot]
        · rfl
      · intro h; exact absurd (Finset.mem_univ bi) h
    have hdiff_zero : ∀ i : Fin n, i.val / B ≠ b₀ → (prefixCol n j - v).ofLp i = 0 := by
      intro i hne
      rw [PiLp.sub_apply, prefixCol_apply, hv_apply]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hij : ¬ (j.val ≤ i.val) := by
          have h1 : i.val < (i.val / B + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.lt_div_mul_add hB_pos (a := i.val)
          have h2 : (i.val / B + 1) * B ≤ b₀ * B := Nat.mul_le_mul_right B hlt
          have h3 : b₀ * B ≤ j.val := by
            simpa [b₀, Nat.mul_comm] using Nat.mul_div_le j.val B
          omega
        have hnot : ¬ (b₀ < i.val / B) := not_lt_of_gt hlt
        simp [Fin.le_def, hij, hnot]
      · have hji : j.val ≤ i.val := by
          have h1 : j.val < (b₀ + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.lt_div_mul_add hB_pos (a := j.val)
          have h2 : (b₀ + 1) * B ≤ (i.val / B) * B := Nat.mul_le_mul_right B hgt
          have h3 : (i.val / B) * B ≤ i.val := by
            simpa [Nat.mul_comm] using Nat.mul_div_le i.val B
          omega
        simp [Fin.le_def, hji, hgt]
    have hdiff_sq_le : ∀ i : Fin n, ‖(prefixCol n j - v).ofLp i‖ ^ 2 ≤ 1 := by
      intro i
      rw [PiLp.sub_apply, prefixCol_apply, hv_apply, Real.norm_eq_abs, sq_abs]
      split_ifs <;> norm_num
    have hnorm_sq : ‖prefixCol n j - v‖ ^ 2 ≤ B := by
      rw [EuclideanSpace.norm_sq_eq]
      let blockSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val / B = b₀
      have hsub_sum : ∑ i : Fin n, ‖(prefixCol n j - v).ofLp i‖ ^ 2 =
          ∑ i ∈ blockSet, ‖(prefixCol n j - v).ofLp i‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
        have hne : i.val / B ≠ b₀ := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [hdiff_zero i hne, norm_zero, zero_pow two_ne_zero]
      have hcard_le : blockSet.card ≤ B := by
        have hsub_Ico : blockSet.image Fin.val ⊆ Finset.Ico (b₀ * B) ((b₀ + 1) * B) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hdiv : i.val / B = b₀ := (Finset.mem_filter.mp hi).2
          have hlo : b₀ * B ≤ i.val := by
            simpa [hdiv, Nat.mul_comm] using Nat.mul_div_le i.val B
          have hhi : i.val < (b₀ + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul, ← hdiv]
            exact Nat.lt_div_mul_add hB_pos (a := i.val)
          exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
        calc blockSet.card
            = (blockSet.image Fin.val).card :=
              (Finset.card_image_of_injective blockSet Fin.val_injective).symm
          _ ≤ (Finset.Ico (b₀ * B) ((b₀ + 1) * B)).card := Finset.card_le_card hsub_Ico
          _ = (b₀ + 1) * B - b₀ * B := Nat.card_Ico _ _
          _ = B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      calc ∑ i : Fin n, ‖(prefixCol n j - v).ofLp i‖ ^ 2
          = ∑ i ∈ blockSet, ‖(prefixCol n j - v).ofLp i‖ ^ 2 := hsub_sum
        _ ≤ ∑ _i ∈ blockSet, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiff_sq_le i
        _ = (blockSet.card : ℝ) := by simp
        _ ≤ B := Nat.cast_le.mpr hcard_le
    calc Metric.infDist (prefixCol n j) (E : Set _)
        ≤ dist (prefixCol n j) v := Metric.infDist_le_dist_of_mem hv_mem
      _ = ‖prefixCol n j - v‖ := dist_eq_norm _ _
      _ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hnorm_sq
      _ ≤ Real.sqrt (2 * (n : ℝ) / k) := Real.sqrt_le_sqrt hBk_le
  refine (aggregateColumnWidth_le_of_subspace (prefixMatrix n) E hE).trans ?_
  simp_rw [← prefixCol_def]
  have halg : (n : ℝ) * Real.sqrt (2 * (n : ℝ) / k) =
      Real.sqrt 2 * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) := by
    have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    ring
  calc ∑ j : Fin n, Metric.infDist (prefixCol n j) (E : Set _)
      ≤ ∑ _j : Fin n, Real.sqrt (2 * (n : ℝ) / k) :=
        Finset.sum_le_sum fun j _ ↦ hcol_dist j
    _ = (n : ℝ) * Real.sqrt (2 * (n : ℝ) / k) := by simp
    _ = Real.sqrt 2 * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) := halg

/-- Uniform two-sided aggregate column width order $D_k(T_n) = \Theta(n^{3/2} / \sqrt{k})$ for
$n \ge 16$ and $1 \le k \le n / 16$. -/
theorem aggregateColumnWidth_prefixMatrix_two_sided {n k : ℕ}
    (hn : 16 ≤ n) (hk : 1 ≤ k) (hkn : 16 * k ≤ n) :
    (1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) ≤
        aggregateColumnWidth (prefixMatrix n) k ∧
      aggregateColumnWidth (prefixMatrix n) k ≤
        Real.sqrt 2 * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k) :=
  ⟨aggregateColumnWidth_prefixMatrix_ge hn hk hkn,
    aggregateColumnWidth_prefixMatrix_le hk (by omega)⟩

end

end Papers.arxiv_2607_28703
