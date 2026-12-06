module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03460.Defs
import Papers.arxiv_2610_03460.GeneralBounds

/-!
# Section 4: Add-and-Remove Gabidulin Codes

This module formalizes Section 4 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte.

## Main Results

* `Papers.arxiv_2610_03460.kappa_lt_card_of_la_pos`: Section 4 opening remark ($\ell_a > 0
  \implies \kappa < n$, since $\kappa = n$ would imply $\mathcal{C} = \mathbb{F}_q^{m \times n}$).
* `Papers.arxiv_2610_03460.subcodeDist_gabidulin_addRemove_lower`,
  `subcodeDist_gabidulin_addRemove_upper`, `thm_gabidulin_addRemove_bounds` (Eq. (12)),
  and `subcodeDist_gabidulin_addRemove_eq_of_ceil_eq` (Eq. (13)): Theorem 8.
* `Papers.arxiv_2610_03460.cor_blocks_preserved`, `cor_blocks_exceptional`,
  `cor_blocks_ls_zero`, and `cor_blocks_ls_one_not_dvd`: Corollary 9.
* `Papers.arxiv_2610_03460.subcodeDist_matrixGabidulinCode_lt_iff_dvd`,
  `decrease_index_bounds_of_subcodeDist_step`, and
  `subcodeDist_mul_eq_iff_exists_isMRD_subcode`: Section 4.1 decrease localization and MRD
  subcode characterization at $i = a m$.
* `Papers.arxiv_2610_03460.minRankDist_eq_min_Cs_subspaceRankDeltaNat` and
  `coe_minRankDist_eq_min_Cs_subspaceRankDelta` (Eq. (16)),
  `minRankDist_Cs_eq_of_ls_lt`, `prop_min_nat` and `prop_min_withTop` (Eq. (14)),
  `prop_min_isMRD_iff_nat` and `prop_min_isMRD_iff_withTop` (Eq. (15)):
  Proposition 10.
* `Papers.arxiv_2610_03460.prop_fqm_removal_subcodeDist` (Eq. (17)),
  `prop_fqm_removal_minRankDist` (Eq. (18)), and
  `prop_fqm_removal_isMRD_iff`: Proposition 11.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### Ceiling Arithmetic Helpers for Block Decomposition -/

lemma ceil_div_block {m a t : ℕ} (ha : 1 ≤ a) (ht_pos : 1 ≤ t) (ht_le : t ≤ m) :
    ((a - 1) * m + t + m - 1) / m = a := by
  have hm_pos : 0 < m := by omega
  have h1 : (a - 1) * m + m = m * a := by
    calc (a - 1) * m + m = (a - 1 + 1) * m := by ring
    _ = m * a := by rw [Nat.sub_add_cancel ha, mul_comm]
  have h2 : (a - 1) * m + m = a * m := h1.trans (mul_comm m a)
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred hm_pos]
    omega
  · rw [Nat.le_div_iff_mul_le hm_pos]
    omega

lemma ceil_div_block_next {m a t ls : ℕ} (ha : 1 ≤ a) (hls : ls < m)
    (ht_gt : m - ls < t) (ht_le : t ≤ m) :
    ((a - 1) * m + t + ls + m - 1) / m = a + 1 := by
  have h1 : (a - 1) * m + t + ls = (a + 1 - 1) * m + (t + ls - m) := by
    rw [Nat.add_sub_cancel]
    have h2 : (a - 1) * m + m = a * m := by
      calc (a - 1) * m + m = (a - 1 + 1) * m := by ring
      _ = a * m := by rw [Nat.sub_add_cancel ha]
    omega
  rw [h1]
  exact ceil_div_block (by omega) (by omega) (by omega)

/-! ### Section 4 Opening & Section 4.1: Theorem 8 and Corollary 9 -/

section GabidulinSubcodeDistanceBounds

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Section 4 opening remark: if $\mathcal{D} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$ with
$\kappa \le |n|$ and $\ell_a > 0$, then necessarily $\kappa < |n|$, since $\kappa = |n|$ would
imply $\mathcal{C} = \mathbb{F}_q^{m \times n}$. -/
theorem kappa_lt_card_of_la_pos (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D) (hla : 0 < la) :
    κ < Fintype.card n := by
  rcases h with ⟨d⟩
  by_contra hnot
  have hκ_eq : κ = Fintype.card n := by omega
  have htop : matrixGabidulinCode γ g κ = ⊤ := matrixGabidulinCode_eq_top γ hg hκ_eq
  have hdisj : Disjoint d.A ⊤ := htop ▸ d.disjoint_A_C
  have hA_bot : d.A = ⊥ := disjoint_top.mp hdisj
  have hdimA := d.finrank_A
  rw [hA_bot, finrank_bot] at hdimA
  omega

/-- **Theorem 8, Lower Bound in Eq. (12)**: for
$\mathcal{D} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$
and $1 \le i \le m \kappa - \ell_s$,
$$n - \left\lceil \frac{i + \ell_s}{m} \right\rceil + 1 \le \alpha_i(\mathcal{D}).$$ -/
theorem subcodeDist_gabidulin_addRemove_lower (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ - ls) :
    Fintype.card n - (i + ls + Fintype.card m - 1) / Fintype.card m + 1 ≤
      subcodeDist D i := by
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  rcases h with ⟨d⟩
  have hls_le : ls ≤ Fintype.card m * κ := hdimC ▸ d.ls_le_finrank_C
  have hils_le : i + ls ≤ Fintype.card m * κ := by omega
  have hlow := subcodeDist_D_ge_subcodeDist_C d hi (hdimC.symm ▸ hi_le)
  rwa [subcodeDist_matrixGabidulinCode γ hg hκn (by omega) hils_le] at hlow

/-- **Theorem 8, Upper Bound in Eq. (12)**: for
$\mathcal{D} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$
and $1 \le i \le m \kappa - \ell_s$,
$$\alpha_i(\mathcal{D}) \le n - \left\lceil \frac{i}{m} \right\rceil + 1.$$ -/
theorem subcodeDist_gabidulin_addRemove_upper (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ - ls) :
    subcodeDist D i ≤
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hnm : Fintype.card n ≤ Fintype.card m := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  rcases h with ⟨d⟩
  have hiD : i ≤ Module.finrank F D := by
    rw [d.finrank_D, hdimC]
    omega
  have hsing := subcodeDist_le_singleton_bound hi hiD
  rwa [min_eq_right hnm, max_eq_left hnm] at hsing

/-- **Theorem 8, Eq. (12)**: for every
$1 \le i \le m \kappa - \ell_s$,
$$n - \left\lceil \frac{i + \ell_s}{m} \right\rceil + 1 \le \alpha_i(\mathcal{D}) \le
  n - \left\lceil \frac{i}{m} \right\rceil + 1.$$ -/
theorem thm_gabidulin_addRemove_bounds (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ - ls) :
    Fintype.card n - (i + ls + Fintype.card m - 1) / Fintype.card m + 1 ≤
      subcodeDist D i ∧
    subcodeDist D i ≤
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 :=
  ⟨subcodeDist_gabidulin_addRemove_lower γ hg hκn h hi hi_le,
   subcodeDist_gabidulin_addRemove_upper γ hg hκn h hi hi_le⟩

/-- **Theorem 8, Eq. (13)**: if
$\lceil (i + \ell_s) / m \rceil = \lceil i / m \rceil$, then
$\alpha_i(\mathcal{D}) = n - \lceil i / m \rceil + 1 = \alpha_i(\mathcal{C})$. -/
theorem subcodeDist_gabidulin_addRemove_eq_of_ceil_eq (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ - ls)
    (hceil : (i + ls + Fintype.card m - 1) / Fintype.card m =
      (i + Fintype.card m - 1) / Fintype.card m) :
    subcodeDist D i =
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  have hlow := subcodeDist_gabidulin_addRemove_lower γ hg hκn h hi hi_le
  have hhigh := subcodeDist_gabidulin_addRemove_upper γ hg hκn h hi hi_le
  rw [hceil] at hlow
  exact le_antisymm hhigh hlow

/-- **Corollary 9, Case 1**: assume $0 \le \ell_s < m$, and let
$i = (a - 1)m + t \le m \kappa - \ell_s$ with $1 \le a$ and $1 \le t \le m - \ell_s$. Then
$\alpha_i(\mathcal{D}) = n - a + 1$. -/
theorem cor_blocks_preserved (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {a t : ℕ} (ha : 1 ≤ a) (ht_pos : 1 ≤ t) (ht_le : t ≤ Fintype.card m - ls)
    (hi_le : (a - 1) * Fintype.card m + t ≤ Fintype.card m * κ - ls) :
    subcodeDist D ((a - 1) * Fintype.card m + t) = Fintype.card n - a + 1 := by
  have hls_lt : ls < Fintype.card m := by omega
  have ht_m : t ≤ Fintype.card m := by omega
  have htls_m : t + ls ≤ Fintype.card m := by omega
  have hc₁ : ((a - 1) * Fintype.card m + t + Fintype.card m - 1) / Fintype.card m = a :=
    ceil_div_block ha ht_pos ht_m
  have hc₂ : ((a - 1) * Fintype.card m + t + ls + Fintype.card m - 1) / Fintype.card m = a := by
    simpa [add_assoc] using ceil_div_block ha (by omega) htls_m
  rw [subcodeDist_gabidulin_addRemove_eq_of_ceil_eq γ hg hκn h (by omega) hi_le
    (hc₂.trans hc₁.symm), hc₁]

/-- **Corollary 9, Case 2**: assume $0 \le \ell_s < m$, and let
$i = (a - 1)m + t \le m \kappa - \ell_s$ with $1 \le a$ and $m - \ell_s < t \le m$. Then
$\alpha_i(\mathcal{D}) \in \{n - a + 1, n - a\}$. -/
theorem cor_blocks_exceptional (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {a t : ℕ} (ha : 1 ≤ a) (ht_gt : Fintype.card m - ls < t) (ht_le : t ≤ Fintype.card m)
    (hi_le : (a - 1) * Fintype.card m + t ≤ Fintype.card m * κ - ls) :
    subcodeDist D ((a - 1) * Fintype.card m + t) = Fintype.card n - a + 1 ∨
      subcodeDist D ((a - 1) * Fintype.card m + t) = Fintype.card n - a := by
  have ht_pos : 1 ≤ t := by omega
  have hc₁ : ((a - 1) * Fintype.card m + t + Fintype.card m - 1) / Fintype.card m = a :=
    ceil_div_block ha ht_pos ht_le
  have hc₂ :
      ((a - 1) * Fintype.card m + t + ls + Fintype.card m - 1) / Fintype.card m = a + 1 :=
    ceil_div_block_next ha hls ht_gt ht_le
  have hlow := subcodeDist_gabidulin_addRemove_lower γ hg hκn h (by omega) hi_le
  have hhigh := subcodeDist_gabidulin_addRemove_upper γ hg hκn h (by omega) hi_le
  rw [hc₂] at hlow
  rw [hc₁] at hhigh
  rcases h with ⟨d⟩
  have hls_le : ls ≤ Fintype.card m * κ := by
    have hdimC := finrank_matrixGabidulinCode γ hg hκn
    exact hdimC ▸ d.ls_le_finrank_C
  have ha_le_κ : a ≤ κ := by
    have h1 : (a - 1) * Fintype.card m + t + ls ≤ Fintype.card m * κ := by omega
    have h2 : a = ((a - 1) * Fintype.card m + t + Fintype.card m - 1) / Fintype.card m :=
      hc₁.symm
    rw [h2, Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  have han : a ≤ Fintype.card n := ha_le_κ.trans hκn
  omega

/-- **Corollary 9, Special Case $\ell_s = 0$**: if $\ell_s = 0$, then
$\alpha_i(\mathcal{D}) = n - \lceil i / m \rceil + 1$ for all $1 \le i \le m \kappa$. -/
theorem cor_blocks_ls_zero (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la 0 D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ) :
    subcodeDist D i =
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 :=
  subcodeDist_gabidulin_addRemove_eq_of_ceil_eq γ hg hκn h hi (by simpa using hi_le) (by simp)

/-- Section 1 & Section 4.1 ($\ell_s = 1$ non-multiple preservation): if $\ell_s = 1$, then
$\alpha_i(\mathcal{D}) = \alpha_i(\mathcal{C})$ whenever $m \nmid i$
($1 \le i \le m \kappa - 1$). -/
theorem cor_blocks_ls_one_not_dvd (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la 1 D)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * κ - 1)
    (hnot_dvd : ¬ Fintype.card m ∣ i) :
    subcodeDist D i = subcodeDist (matrixGabidulinCode γ g κ) i := by
  rcases h with ⟨d⟩
  have hdimC := finrank_matrixGabidulinCode γ hg hκn
  have hls_le : 1 ≤ Fintype.card m * κ := hdimC ▸ d.ls_le_finrank_C
  have hm_pos : 0 < Fintype.card m :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hls_le
  have hmod_ne : i % Fintype.card m ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnot_dvd
  have hmod_lt : i % Fintype.card m < Fintype.card m := Nat.mod_lt i hm_pos
  have hi_eq :
      i = (i / Fintype.card m + 1 - 1) * Fintype.card m + i % Fintype.card m := by
    rw [Nat.add_sub_cancel, mul_comm, Nat.div_add_mod]
  have hc₁ : (i + Fintype.card m - 1) / Fintype.card m = i / Fintype.card m + 1 := by
    conv_lhs => rw [hi_eq]
    exact ceil_div_block (Nat.succ_pos _) (by omega) (by omega)
  have hc₂ : (i + 1 + Fintype.card m - 1) / Fintype.card m = i / Fintype.card m + 1 := by
    conv_lhs => rw [hi_eq]
    simpa [add_assoc] using ceil_div_block (a := i / Fintype.card m + 1)
      (t := i % Fintype.card m + 1) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
  rw [subcodeDist_gabidulin_addRemove_eq_of_ceil_eq γ hg hκn ⟨d⟩ hi hi_le (hc₂.trans hc₁.symm),
    subcodeDist_matrixGabidulinCode γ hg hκn hi (by omega)]

/-! ### Section 4.1: Decrease Localization and MRD Subcode Characterization -/

/-- Section 4.1: for a matrix Gabidulin code
$\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa))$, a decrease
$\alpha_{j+1}(\mathcal{C}) < \alpha_j(\mathcal{C})$ ($1 \le j$, $j + 1 \le m \kappa$)
occurs if and only if $j$ is a multiple of $m$. -/
theorem subcodeDist_matrixGabidulinCode_lt_iff_dvd (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card n)
    {j : ℕ} (hj : 1 ≤ j) (hj1 : j + 1 ≤ Fintype.card m * κ) :
    subcodeDist (matrixGabidulinCode γ g κ) (j + 1) <
      subcodeDist (matrixGabidulinCode γ g κ) j ↔ Fintype.card m ∣ j := by
  have hm_pos : 0 < Fintype.card m :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hj1
  rw [subcodeDist_matrixGabidulinCode γ hg hκn (by omega) hj1,
    subcodeDist_matrixGabidulinCode γ hg hκn hj (by omega)]
  constructor
  · intro hlt
    by_contra hnot_dvd
    have hmod_ne : j % Fintype.card m ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnot_dvd
    have hmod_lt : j % Fintype.card m < Fintype.card m := Nat.mod_lt j hm_pos
    have hj_eq :
        j = (j / Fintype.card m + 1 - 1) * Fintype.card m + j % Fintype.card m := by
      rw [Nat.add_sub_cancel, mul_comm, Nat.div_add_mod]
    have hc₁ : (j + Fintype.card m - 1) / Fintype.card m = j / Fintype.card m + 1 := by
      conv_lhs => rw [hj_eq]
      exact ceil_div_block (Nat.succ_pos _) (by omega) (by omega)
    have hc₂ : (j + 1 + Fintype.card m - 1) / Fintype.card m = j / Fintype.card m + 1 := by
      conv_lhs => rw [hj_eq]
      simpa [add_assoc] using ceil_div_block (a := j / Fintype.card m + 1)
        (t := j % Fintype.card m + 1) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
    omega
  · rintro ⟨a, rfl⟩
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      subst this
      simp at hj
    have ha_lt_κ : a < κ := by
      by_contra hge
      have : Fintype.card m * κ ≤ Fintype.card m * a :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have han : a + 1 ≤ Fintype.card n := (by omega : a + 1 ≤ κ).trans hκn
    have hj_eq : Fintype.card m * a = (a - 1) * Fintype.card m + Fintype.card m := by
      calc Fintype.card m * a = (a - 1 + 1) * Fintype.card m := by
            rw [Nat.sub_add_cancel ha_pos, mul_comm]
      _ = (a - 1) * Fintype.card m + Fintype.card m := by ring
    have hc₁ : (Fintype.card m * a + Fintype.card m - 1) / Fintype.card m = a := by
      rw [hj_eq]; exact ceil_div_block ha_pos hm_pos le_rfl
    have hj1_eq : Fintype.card m * a + 1 = ((a + 1) - 1) * Fintype.card m + 1 := by
      simp [mul_comm]
    have hc₂ : (Fintype.card m * a + 1 + Fintype.card m - 1) / Fintype.card m = a + 1 := by
      rw [hj1_eq]; exact ceil_div_block (by omega) le_rfl hm_pos
    omega

/-- Section 4.1: for $\mathcal{D} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$, if
$\alpha_j(\mathcal{D}) = n - a + 1$ and $\alpha_{j+1}(\mathcal{D}) = n - a$ with
$j + 1 \le m \kappa - \ell_s$, then $a m - \ell_s \le j \le a m$. -/
theorem decrease_index_bounds_of_subcodeDist_step (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {j a : ℕ} (hj : 1 ≤ j) (hj1_le : j + 1 ≤ Fintype.card m * κ - ls)
    (han : a ≤ Fintype.card n)
    (h_at_j : subcodeDist D j = Fintype.card n - a + 1)
    (h_at_j1 : subcodeDist D (j + 1) = Fintype.card n - a) :
    a * Fintype.card m - ls ≤ j ∧ j ≤ a * Fintype.card m := by
  rcases h with ⟨d⟩
  have hdimC := finrank_matrixGabidulinCode γ hg hκn
  have hls_le : ls ≤ Fintype.card m * κ := hdimC ▸ d.ls_le_finrank_C
  have hm_pos : 0 < Fintype.card m :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hls_le hj1_le
  have hceil_le_κ : (j + Fintype.card m - 1) / Fintype.card m ≤ κ := by
    rw [Nat.div_le_iff_le_mul_add_pred hm_pos]
    omega
  have hceil_le_n : (j + Fintype.card m - 1) / Fintype.card m ≤ Fintype.card n :=
    hceil_le_κ.trans hκn
  have hup_j := subcodeDist_gabidulin_addRemove_upper γ hg hκn ⟨d⟩ hj (by omega)
  rw [h_at_j] at hup_j
  have hceil_j : (j + Fintype.card m - 1) / Fintype.card m ≤ a := by omega
  have hj_le : j ≤ a * Fintype.card m := by
    rw [Nat.div_le_iff_le_mul_add_pred hm_pos] at hceil_j
    have : Fintype.card m * a = a * Fintype.card m := mul_comm _ _
    omega
  have hlow_j1 := subcodeDist_gabidulin_addRemove_lower γ hg hκn ⟨d⟩ (by omega) hj1_le
  rw [h_at_j1] at hlow_j1
  have hceil_j1 : a + 1 ≤ (j + 1 + ls + Fintype.card m - 1) / Fintype.card m := by omega
  have hj_ge : a * Fintype.card m - ls ≤ j := by
    rw [Nat.le_div_iff_mul_le hm_pos] at hceil_j1
    have : (a + 1) * Fintype.card m = a * Fintype.card m + Fintype.card m := by ring
    omega
  exact ⟨hj_ge, hj_le⟩

omit [Fintype F] in
/-- Section 4.1: for $i = a m \le \dim_{\mathbb{F}_q}(\mathcal{D})$ with $1 \le a \le n \le m$, we
have $\alpha_{a m}(\mathcal{D}) = n - a + 1$ if and only if $\mathcal{D}$ contains an MRD subcode
of dimension $a m$. -/
theorem subcodeDist_mul_eq_iff_exists_isMRD_subcode
    (hnm : Fintype.card n ≤ Fintype.card m) (hm_pos : 0 < Fintype.card m)
    {D : Submodule F (Matrix m n F)} {a : ℕ} (ha : 1 ≤ a) (han : a ≤ Fintype.card n)
    (ham : a * Fintype.card m ≤ Module.finrank F D) :
    subcodeDist D (a * Fintype.card m) = Fintype.card n - a + 1 ↔
      ∃ E ≤ D, Module.finrank F E = a * Fintype.card m ∧ IsMRD E := by
  have ham_pos : 1 ≤ a * Fintype.card m := Nat.mul_pos ha hm_pos
  have hceil : (a * Fintype.card m + Fintype.card m - 1) / Fintype.card m = a := by
    have heq : a * Fintype.card m = (a - 1) * Fintype.card m + Fintype.card m := by
      calc a * Fintype.card m = (a - 1 + 1) * Fintype.card m := by
            rw [Nat.sub_add_cancel ha]
      _ = (a - 1) * Fintype.card m + Fintype.card m := by ring
    rw [heq]
    exact ceil_div_block ha hm_pos le_rfl
  constructor
  · intro hα
    obtain ⟨E, hED, hdimE, hdE⟩ :=
      exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist ham
    have hE_ne : E ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdimE
      omega
    refine ⟨E, hED, hdimE, hE_ne, ?_⟩
    rw [hdimE, hdE, hα, max_eq_left hnm, min_eq_right hnm]
    have : Fintype.card n - (Fintype.card n - a + 1) + 1 = a := by omega
    rw [this, mul_comm]
  · rintro ⟨E, hED, hdimE, hE_ne, hMRD⟩
    rw [hdimE, max_eq_left hnm, min_eq_right hnm] at hMRD
    have hd_le : minRankDist (E : Set (Matrix m n F)) ≤ Fintype.card n := by
      simpa [min_eq_right hnm] using minRankDist_le_min_card hE_ne
    have hmul : Fintype.card m * a =
        Fintype.card m * (Fintype.card n - minRankDist (E : Set (Matrix m n F)) + 1) := by
      rw [mul_comm (Fintype.card m) a]
      exact hMRD
    have hcancel := Nat.eq_of_mul_eq_mul_left hm_pos hmul
    have hdE : minRankDist (E : Set (Matrix m n F)) = Fintype.card n - a + 1 := by omega
    apply le_antisymm
    · have hsing := subcodeDist_le_singleton_bound ham_pos ham
      rwa [min_eq_right hnm, max_eq_left hnm, hceil] at hsing
    · rw [← hdE]
      exact minRankDist_le_subcodeDist_of_finrank_eq hED hdimE

end GabidulinSubcodeDistanceBounds

/-! ### Section 4.2: Minimum Distance and MRD Characterization (Proposition 10) -/

section MinimumDistanceAndMRD

variable {m n F : Type*} [Fintype n] [Field F]

/-- **Proposition 10, Eq. (16) (`ℕ` formulation for
$\mathcal{A} \ne \{0\}$)**: for $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$ with
$\mathcal{C}_s \ne \{0\}$ and $\mathcal{A} \ne \{0\}$,
$$d(\mathcal{D}) = \min\{d(\mathcal{C}_s), \Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_s)\}.$$ -/
theorem minRankDist_eq_min_Cs_subspaceRankDeltaNat
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) (hCs : d.Cs ≠ ⊥) (hA : d.A ≠ ⊥) :
    minRankDist (D : Set (Matrix m n F)) =
      min (minRankDist (d.Cs : Set (Matrix m n F))) (subspaceRankDeltaNat d.A d.Cs) := by
  have hD_ne : D ≠ ⊥ := fun hbot ↦ hCs (le_bot_iff.mp (d.Cs_le_D.trans_eq hbot))
  apply le_antisymm
  · apply le_min
    · exact minRankDist_anti hCs d.Cs_le_D
    · obtain ⟨X, hXA, hXne, hdist⟩ := exists_mem_ne_zero_rankDistSubspace_eq hA d.Cs
      obtain ⟨Y, hYCs, hrk⟩ := exists_mem_rank_sub_eq_rankDistSubspace X d.Cs
      have hXY_D : X - Y ∈ D := D.sub_mem (d.A_le_D hXA) (d.Cs_le_D hYCs)
      have hXY_ne : X - Y ≠ 0 := by
        intro h0
        have hXCs : X ∈ d.Cs := (sub_eq_zero.mp h0).symm ▸ hYCs
        exact hXne ((Submodule.mem_bot F).mp (d.disjoint_Cs_A.symm.le_bot ⟨hXA, hXCs⟩))
      calc minRankDist (D : Set (Matrix m n F))
        _ ≤ (X - Y).rank := minRankDist_le_rank_of_mem hXY_D hXY_ne
        _ = rankDistSubspace X d.Cs := hrk
        _ = subspaceRankDeltaNat d.A d.Cs := hdist
  · rw [le_minRankDist_iff_forall_ne_zero hD_ne]
    intro Z hZD hZne
    rw [← d.sup_eq_D] at hZD
    rcases Submodule.mem_sup.mp hZD with ⟨Y, hYCs, X, hXA, rfl⟩
    by_cases hX0 : X = 0
    · subst hX0
      rw [add_zero] at hZne ⊢
      exact (min_le_left _ _).trans (minRankDist_le_rank_of_mem hYCs hZne)
    · have hsub : Y + X = X - (-Y) := by abel
      calc min (minRankDist (d.Cs : Set (Matrix m n F))) (subspaceRankDeltaNat d.A d.Cs)
        _ ≤ subspaceRankDeltaNat d.A d.Cs := min_le_right _ _
        _ ≤ rankDistSubspace X d.Cs := subspaceRankDeltaNat_le hXA hX0
        _ ≤ (X - (-Y)).rank := rankDistSubspace_le_rank_sub X (d.Cs.neg_mem hYCs)
        _ = (Y + X).rank := by rw [← hsub]

/-- **Proposition 10, Eq. (16) (`WithTop ℕ` formulation for all
$\ell_a \ge 0$, using $\Delta(\{0\}, \mathcal{C}_s) = +\infty$)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$ with $\mathcal{C}_s \ne \{0\}$,
$$d(\mathcal{D}) = \min\{d(\mathcal{C}_s), \Delta(\mathcal{A}, \mathcal{C}_s)\}.$$ -/
theorem coe_minRankDist_eq_min_Cs_subspaceRankDelta
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) (hCs : d.Cs ≠ ⊥) :
    (minRankDist (D : Set (Matrix m n F)) : WithTop ℕ) =
      min (minRankDist (d.Cs : Set (Matrix m n F)) : WithTop ℕ)
        (subspaceRankDelta d.A d.Cs) := by
  by_cases hA : d.A = ⊥
  · have hCs_D : d.Cs = D := by simpa [hA] using d.sup_eq_D
    simp [hA, ← hCs_D]
  · rw [subspaceRankDelta_eq_coe hA, minRankDist_eq_min_Cs_subspaceRankDeltaNat d hCs hA]
    rfl

variable [Fintype m] [Fintype F] {E : Type*} [Field E] [Algebra F E]

/-- In Proposition 10, when $1 \le \kappa \le n$ and $0 \le \ell_s < m$, the
kept subcode $\mathcal{C}_s$ of codimension $\ell_s$ in
$\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa))$ satisfies
$d(\mathcal{C}_s) = n - \kappa + 1$. -/
theorem minRankDist_Cs_eq_of_ls_lt (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D la ls) :
    minRankDist (d.Cs : Set (Matrix m n F)) = Fintype.card n - κ + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hnm : Fintype.card n ≤ Fintype.card m := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hdimCs : Module.finrank F d.Cs = Fintype.card m * κ - ls := by
    rw [d.finrank_Cs, hdimC]
  have hCs_pos : 0 < Module.finrank F d.Cs := by
    have : Fintype.card m * 1 ≤ Fintype.card m * κ := Nat.mul_le_mul_left _ hκ
    omega
  have hCs_ne : d.Cs ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hCs_pos
    omega
  apply le_antisymm
  · have hsing := minRankDist_le_singleton_bound hCs_ne
    rw [hdimCs, min_eq_right hnm, max_eq_left hnm] at hsing
    have hceil : (Fintype.card m * κ - ls + Fintype.card m - 1) / Fintype.card m = κ := by
      have heq : Fintype.card m * κ - ls =
          (κ - 1) * Fintype.card m + (Fintype.card m - ls) := by
        have h1 : Fintype.card m * κ = (κ - 1) * Fintype.card m + Fintype.card m := by
          calc Fintype.card m * κ = (κ - 1 + 1) * Fintype.card m := by
                rw [Nat.sub_add_cancel hκ, mul_comm]
          _ = (κ - 1) * Fintype.card m + Fintype.card m := by ring
        omega
      rw [heq]
      exact ceil_div_block hκ (by omega) (by omega)
    rwa [hceil] at hsing
  · calc Fintype.card n - κ + 1
      _ = minRankDist (matrixGabidulinCode γ g κ : Set (Matrix m n F)) :=
        (minRankDist_matrixGabidulinCode γ hg hκ hκn).symm
      _ ≤ minRankDist (d.Cs : Set (Matrix m n F)) :=
        minRankDist_anti hCs_ne d.Cs_le_C

/-- **Proposition 10, Eq. (14) (`WithTop ℕ` formulation for all
$\ell_a \ge 0$)**: assume $0 \le \ell_s < m$. Then
$$d(\mathcal{D}) = \min\{n - \kappa + 1, \Delta(\mathcal{A}, \mathcal{C}_s)\}.$$ -/
theorem prop_min_withTop (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D la ls) :
    (minRankDist (D : Set (Matrix m n F)) : WithTop ℕ) =
      min ((Fintype.card n - κ + 1 : ℕ) : WithTop ℕ) (subspaceRankDelta d.A d.Cs) := by
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hCs_ne : d.Cs ≠ ⊥ := by
    intro hbot
    have hdim := d.finrank_Cs
    rw [hbot, finrank_bot, hdimC] at hdim
    have : Fintype.card m * 1 ≤ Fintype.card m * κ := Nat.mul_le_mul_left _ hκ
    omega
  rw [coe_minRankDist_eq_min_Cs_subspaceRankDelta d hCs_ne,
    minRankDist_Cs_eq_of_ls_lt γ hg hκ hκn hls d]

/-- **Proposition 10, Eq. (14) (`ℕ` formulation for
$\mathcal{A} \ne \{0\}$)**: assume $0 \le \ell_s < m$ and $\mathcal{A} \ne \{0\}$. Then
$$d(\mathcal{D}) = \min\{n - \kappa + 1, \Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_s)\}.$$ -/
theorem prop_min_nat (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D la ls) (hA : d.A ≠ ⊥) :
    minRankDist (D : Set (Matrix m n F)) =
      min (Fintype.card n - κ + 1) (subspaceRankDeltaNat d.A d.Cs) := by
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hCs_ne : d.Cs ≠ ⊥ := by
    intro hbot
    have hdim := d.finrank_Cs
    rw [hbot, finrank_bot, hdimC] at hdim
    have : Fintype.card m * 1 ≤ Fintype.card m * κ := Nat.mul_le_mul_left _ hκ
    omega
  rw [minRankDist_eq_min_Cs_subspaceRankDeltaNat d hCs_ne hA,
    minRankDist_Cs_eq_of_ls_lt γ hg hκ hκn hls d]

omit [Fintype F] in
private lemma card_le_and_pos_of_basis (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n) :
    Fintype.card n ≤ Fintype.card m ∧ 0 < Fintype.card m := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have h1 := hg.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis γ] at h1
  exact ⟨h1, by omega⟩

/-- **Proposition 10, Eq. (15) (`WithTop ℕ` formulation)**: if
$\ell_a = \ell_s < m$, then $\mathcal{D}$ has dimension $m \kappa$ and is MRD if and only if
$\Delta(\mathcal{A}, \mathcal{C}_s) \ge n - \kappa + 1$. -/
theorem prop_min_isMRD_iff_withTop (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ ls : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D ls ls) :
    Module.finrank F D = Fintype.card m * κ ∧
      (IsMRD D ↔
        ((Fintype.card n - κ + 1 : ℕ) : WithTop ℕ) ≤ subspaceRankDelta d.A d.Cs) := by
  obtain ⟨hnm, hm_pos⟩ := card_le_and_pos_of_basis γ hg hκ hκn
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hls_le : ls ≤ Fintype.card m * κ := hdimC ▸ d.ls_le_finrank_C
  have hdimD : Module.finrank F D = Fintype.card m * κ := by
    rw [d.finrank_D, hdimC, Nat.sub_add_cancel hls_le]
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimD
    have : 0 < Fintype.card m * κ := Nat.mul_pos hm_pos hκ
    omega
  refine ⟨hdimD, ?_⟩
  have hMRD_iff : IsMRD D ↔ minRankDist (D : Set (Matrix m n F)) = Fintype.card n - κ + 1 := by
    constructor
    · rintro ⟨_, heq⟩
      rw [hdimD, max_eq_left hnm, min_eq_right hnm] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left hm_pos heq
      have hd_le : minRankDist (D : Set (Matrix m n F)) ≤ Fintype.card n := by
        simpa [min_eq_right hnm] using minRankDist_le_min_card hD_ne
      omega
    · intro hd
      refine ⟨hD_ne, ?_⟩
      rw [hdimD, hd, max_eq_left hnm, min_eq_right hnm]
      congr 1
      omega
  have h1 := prop_min_withTop γ hg hκ hκn hls d
  rw [hMRD_iff, ← Nat.cast_inj (R := WithTop ℕ), h1, min_eq_left_iff]

/-- **Proposition 10, Eq. (15) (`ℕ` formulation for
$\mathcal{A} \ne \{0\}$)**: if $0 < \ell_a = \ell_s < m$, then $\mathcal{D}$ is MRD if and only if
$\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_s) \ge n - \kappa + 1$. -/
theorem prop_min_isMRD_iff_nat (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ ls : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D ls ls) (hA : d.A ≠ ⊥) :
    IsMRD D ↔ Fintype.card n - κ + 1 ≤ subspaceRankDeltaNat d.A d.Cs := by
  rw [(prop_min_isMRD_iff_withTop γ hg hκ hκn hls d).2, subspaceRankDelta_eq_coe hA]
  exact Nat.cast_le

end MinimumDistanceAndMRD

/-! ### Section 4.3: Removing One $\mathbb{F}_{q^m}$-Dimension (Proposition 11) -/

section RemovingOneFqmDimension

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Canonical `AddRemoveDecomposition` for Proposition 11, where
$\mathcal{C}_0 = \Psi_\gamma(\mathrm{Gab}(g, \kappa - 1)) \le
\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa))$ has codimension $m$ and
$\mathcal{A}$ has dimension $m$ with $\mathcal{A} \cap \mathcal{C} = \{0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def fqmRemovalDecomposition (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 2 ≤ κ) (hκn : κ ≤ Fintype.card n)
    {A : Submodule F (Matrix m n F)} (hdimA : Module.finrank F A = Fintype.card m)
    (hdisj : Disjoint A (matrixGabidulinCode γ g κ)) :
    AddRemoveDecomposition (matrixGabidulinCode γ g κ)
      (matrixGabidulinCode γ g (κ - 1) ⊔ A) (Fintype.card m) (Fintype.card m) where
  Cs := matrixGabidulinCode γ g (κ - 1)
  A := A
  Cs_le_C := matrixGabidulinCode_mono γ g (by omega)
  finrank_Cs_add_ls := by
    rw [finrank_matrixGabidulinCode γ hg (by omega), finrank_matrixGabidulinCode γ hg hκn]
    calc Fintype.card m * (κ - 1) + Fintype.card m
      _ = Fintype.card m * (κ - 1 + 1) := by ring
      _ = Fintype.card m * κ := by rw [Nat.sub_add_cancel (by omega)]
  finrank_A := hdimA
  disjoint_A_C := hdisj
  sup_eq_D := rfl

/-- **Proposition 11, Eq. (17)**: assume
$2 \le \kappa < n$, let $\mathcal{C}_0 = \Psi_\gamma(\mathrm{Gab}(g, \kappa - 1)) \le
\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa))$, and let
$\mathcal{A} \le \mathbb{F}_q^{m \times n}$ have dimension $m$ with
$\mathcal{A} \cap \mathcal{C} = \{0\}$. Set $\mathcal{D} = \mathcal{C}_0 \oplus \mathcal{A}$. Then
for every $1 \le i \le m(\kappa - 1)$,
$$\alpha_i(\mathcal{D}) = n - \left\lceil \frac{i}{m} \right\rceil + 1.$$ -/
theorem prop_fqm_removal_subcodeDist (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 2 ≤ κ) (hκn : κ < Fintype.card n)
    {A : Submodule F (Matrix m n F)}
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * (κ - 1)) :
    subcodeDist (matrixGabidulinCode γ g (κ - 1) ⊔ A) i =
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  obtain ⟨hnm, _⟩ := card_le_and_pos_of_basis γ hg (by omega) hκn.le
  let C₀ := matrixGabidulinCode γ g (κ - 1)
  have hdimC₀ : Module.finrank F C₀ = Fintype.card m * (κ - 1) :=
    finrank_matrixGabidulinCode γ hg (by omega)
  have hiD : i ≤ Module.finrank F (C₀ ⊔ A : Submodule F (Matrix m n F)) :=
    (hdimC₀ ▸ hi_le).trans (Submodule.finrank_mono le_sup_left)
  apply le_antisymm
  · have hsing := subcodeDist_le_singleton_bound hi hiD
    rwa [min_eq_right hnm, max_eq_left hnm] at hsing
  · calc Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1
      _ = subcodeDist C₀ i :=
        (subcodeDist_matrixGabidulinCode γ hg (by omega) hi hi_le).symm
      _ ≤ subcodeDist (C₀ ⊔ A) i :=
        subcodeDist_mono_subcode le_sup_left i

/-- **Proposition 11, Eq. (18)**: under the hypotheses of
Proposition 11,
$$d(\mathcal{D}) = \Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_0) \le n - \kappa + 1.$$ -/
theorem prop_fqm_removal_minRankDist (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 2 ≤ κ) (hκn : κ < Fintype.card n)
    {A : Submodule F (Matrix m n F)} (hdimA : Module.finrank F A = Fintype.card m)
    (hdisj : Disjoint A (matrixGabidulinCode γ g κ)) :
    minRankDist ((matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) :
        Set (Matrix m n F)) =
      subspaceRankDeltaNat A (matrixGabidulinCode γ g (κ - 1)) ∧
    subspaceRankDeltaNat A (matrixGabidulinCode γ g (κ - 1)) ≤ Fintype.card n - κ + 1 := by
  obtain ⟨hnm, hm_pos⟩ := card_le_and_pos_of_basis γ hg (by omega) hκn.le
  have : Nonempty m := Fintype.card_pos_iff.mp hm_pos
  let d := fqmRemovalDecomposition γ hg hκ hκn.le hdimA hdisj
  have hC₀_ne : d.Cs ≠ ⊥ :=
    matrixGabidulinCode_ne_bot γ hg (by omega) (by omega)
  have hA_ne : d.A ≠ ⊥ := by
    intro hbot
    change A = ⊥ at hbot
    rw [hbot, finrank_bot] at hdimA
    omega
  have hdecomp := minRankDist_eq_min_Cs_subspaceRankDeltaNat d hC₀_ne hA_ne
  have hdC₀ : minRankDist (d.Cs : Set (Matrix m n F)) = Fintype.card n - κ + 2 := by
    change minRankDist (matrixGabidulinCode γ g (κ - 1) : Set (Matrix m n F)) =
      Fintype.card n - κ + 2
    rw [minRankDist_matrixGabidulinCode γ hg (by omega) (by omega)]
    omega
  rw [hdC₀] at hdecomp
  have hD_ne : (matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) ≠ ⊥ :=
    fun hbot ↦ hC₀_ne (le_bot_iff.mp (le_sup_left.trans_eq hbot))
  have hdimD :
      Module.finrank F (matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) =
        Fintype.card m * κ := by
    have h1 := d.finrank_D
    rw [finrank_matrixGabidulinCode γ hg hκn.le] at h1
    have : Fintype.card m ≤ Fintype.card m * κ := by
      simpa using Nat.mul_le_mul_left (Fintype.card m) (by omega : 1 ≤ κ)
    omega
  have hsing := finrank_le_singleton_bound hD_ne
  rw [hdimD, max_eq_left hnm, min_eq_right hnm] at hsing
  have hle_sing := Nat.le_of_mul_le_mul_left hsing hm_pos
  have hd_le_n :
      minRankDist ((matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) :
        Set (Matrix m n F)) ≤ Fintype.card n := by
    simpa [min_eq_right hnm] using minRankDist_le_min_card hD_ne
  have hd_le :
      minRankDist ((matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) :
        Set (Matrix m n F)) ≤ Fintype.card n - κ + 1 := by omega
  change minRankDist ((matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) :
      Set (Matrix m n F)) =
    min (Fintype.card n - κ + 2) (subspaceRankDeltaNat A (matrixGabidulinCode γ g (κ - 1)))
    at hdecomp
  omega

/-- **Proposition 11 (MRD characterization)**: under the hypotheses of
Proposition 11, $\mathcal{D} = \mathcal{C}_0 \oplus \mathcal{A}$ is MRD if and only if
$\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_0) = n - \kappa + 1$. -/
theorem prop_fqm_removal_isMRD_iff (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 2 ≤ κ) (hκn : κ < Fintype.card n)
    {A : Submodule F (Matrix m n F)} (hdimA : Module.finrank F A = Fintype.card m)
    (hdisj : Disjoint A (matrixGabidulinCode γ g κ)) :
    IsMRD (matrixGabidulinCode γ g (κ - 1) ⊔ A) ↔
      subspaceRankDeltaNat A (matrixGabidulinCode γ g (κ - 1)) = Fintype.card n - κ + 1 := by
  obtain ⟨hnm, hm_pos⟩ := card_le_and_pos_of_basis γ hg (by omega) hκn.le
  let d := fqmRemovalDecomposition γ hg hκ hκn.le hdimA hdisj
  have hdimD :
      Module.finrank F (matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) =
        Fintype.card m * κ := by
    have h1 := d.finrank_D
    rw [finrank_matrixGabidulinCode γ hg hκn.le] at h1
    have : Fintype.card m ≤ Fintype.card m * κ := by
      simpa using Nat.mul_le_mul_left (Fintype.card m) (by omega : 1 ≤ κ)
    omega
  have hD_ne : (matrixGabidulinCode γ g (κ - 1) ⊔ A : Submodule F (Matrix m n F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimD
    have : 0 < Fintype.card m * κ := Nat.mul_pos hm_pos (by omega)
    omega
  obtain ⟨hdist_eq, hdist_le⟩ := prop_fqm_removal_minRankDist γ hg hκ hκn hdimA hdisj
  constructor
  · rintro ⟨_, heq⟩
    rw [hdimD, hdist_eq, max_eq_left hnm, min_eq_right hnm] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left hm_pos heq
    omega
  · intro hΔ
    refine ⟨hD_ne, ?_⟩
    rw [hdimD, hdist_eq, hΔ, max_eq_left hnm, min_eq_right hnm]
    congr 1
    omega

end RemovingOneFqmDimension

end Papers.arxiv_2610_03460
