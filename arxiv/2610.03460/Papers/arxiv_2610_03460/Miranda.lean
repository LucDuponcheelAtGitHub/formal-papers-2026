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
import Papers.arxiv_2610_03460.GabidulinAddRemove
import Papers.arxiv_2610_03460.GabidulinDual
import Papers.arxiv_2610_03460.RandomCodeBound
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 5: Application to MIRANDA and Proposition 12

This module formalizes the cryptographic application to the MIRANDA signature scheme and
Proposition 12 from Section 5 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte. The Delsarte
duality of matrix Gabidulin codes and finite-field extension basis existence are formalized in
`GabidulinDual.lean`, and the Grassmannian second-moment variance bound and Chebyshev inequality
(Eq. (21)) with the NIST Level I bounds are formalized in `RandomCodeBound.lean`.

## Main Results

* `Papers.arxiv_2610_03460.mirandaLevelI_dim_Cs`, `mirandaLevelI_dim_D`,
  `mirandaLevelI_codim_D`, `mirandaLevelI_dim_E`, `exists_mirandaLevelI_addRemove`,
  `mirandaLevelI_subcodeDist_eq`, and `miranda_gabidulinSubcode_inf_Cs`: MIRANDA primal subcode
  distances, NIST security level I parameters $(m, n, \kappa, \ell_a, \ell_s) =
  (113, 113, 107, 220, 3)$ with an explicit non-vacuity witness, and the intersection subcodes
  $\mathcal{C}_a \cap \mathcal{C}_s \le \mathcal{D}_{\mathrm{mat}}$ attaining the Singleton bound
  $n - a + 1$.
* `Papers.arxiv_2610_03460.miranda_dual_subcodeDist_profile` (Eq. (19)),
  `miranda_dual_subcodeDist_gap` (Eq. (20)),
  `miranda_dual_E_minRankDist_ge`, `miranda_dual_ls_zero_no_low_rank`, and
  `miranda_dual_profile_bounds_ne_of_m_le_la`: unconditional MIRANDA dual public code
  $\mathcal{D}_{\mathrm{mat}}^\perp$ subcode distance profile and minimum distance gap on
  $\mathcal{E} = \mathcal{C}^\perp \cap \mathcal{D}_{\mathrm{mat}}^\perp$ (using
  `GabidulinDual.lean`).
* `Papers.arxiv_2610_03460.prop_any_code`, `prop_any_code_from_basis`,
  `miranda_same_dim_codim`, and `miranda_same_dim_inf_gabidulinSubcode`: Proposition 12
  and the Section 5 same-dimension comparison bounds for arbitrary
  codes $\mathcal{U} \le \mathbb{F}_q^{m \times n}$ of codimension $c$.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### MIRANDA Primal Code, NIST Level I Parameters, and $\mathcal{C}_a \cap \mathcal{C}_s$ -/

section MirandaPrimal

/-- NIST security level I parameter set $(m, n, \kappa, \ell_a, \ell_s) = (113, 113, 107, 220, 3)$:
$\dim_{\mathbb{F}_q}(\mathcal{C}_s) = 113 \cdot 107 - 3 = 12088$. -/
theorem mirandaLevelI_dim_Cs : 113 * 107 - 3 = 12088 := by decide

/-- NIST security level I parameter set:
$\dim_{\mathbb{F}_q}(\mathcal{D}_{\mathrm{mat}}) = 113 \cdot 107 - 3 + 220 = 12308$. -/
theorem mirandaLevelI_dim_D : 113 * 107 - 3 + 220 = 12308 := by decide

/-- NIST security level I parameter set: codimension of $\mathcal{D}_{\mathrm{mat}}$ (and dimension
of $\mathcal{D}_{\mathrm{mat}}^\perp$) is $c = 113(113 - 107) - 220 + 3 = 461$. -/
theorem mirandaLevelI_codim_D : 113 * (113 - 107) - 220 + 3 = 461 := by decide

/-- NIST security level I parameter set: dimension of $\mathcal{E} = \mathcal{C}^\perp \cap
\mathcal{D}_{\mathrm{mat}}^\perp$ is $c - \ell_s = 113(113 - 107) - 220 = 458$. -/
theorem mirandaLevelI_dim_E : 113 * (113 - 107) - 220 = 458 := by decide

/-- Non-vacuity witness for the MIRANDA NIST security level I parameter set
$(m, n, \kappa, \ell_a, \ell_s) = (113, 113, 107, 220, 3)$ over $\mathbb{F}_2$: there exists a
finite field extension $E / \mathbb{F}_2$ with an $\mathbb{F}_2$-basis $\gamma$ indexed by
`Fin 113`, an $\mathbb{F}_2$-linearly independent evaluation vector $g : \mathrm{Fin}\, 113 \to
E$, and a code $\mathcal{D}_{\mathrm{mat}} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, 107)), 220, 3)$. -/
theorem exists_mirandaLevelI_addRemove :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (γ : Module.Basis (Fin 113) (ZMod 2) E) (g : Fin 113 → E)
      (D : Submodule (ZMod 2) (Matrix (Fin 113) (Fin 113) (ZMod 2))),
      LinearIndependent (ZMod 2) g ∧
        InAddRemove (matrixGabidulinCode γ g 107) 220 3 D := by
  obtain ⟨E, _, _, _, ⟨γ⟩⟩ := exists_finiteField_extension_basis (Fin 113) (ZMod 2)
  let C : Submodule (ZMod 2) (Matrix (Fin 113) (Fin 113) (ZMod 2)) :=
    matrixGabidulinCode γ ⇑γ 107
  have hκn : 107 ≤ Fintype.card (Fin 113) := by decide
  have hdimC : Module.finrank (ZMod 2) C = 113 * 107 := by
    dsimp [C]
    rw [finrank_matrixGabidulinCode γ γ.linearIndependent hκn, Fintype.card_fin]
  have hCs_dim : 113 * 107 - 3 ≤ Module.finrank (ZMod 2) C := by omega
  obtain ⟨Cs, hCs_le, hdimCs⟩ := Submodule.exists_le_and_finrank_eq C hCs_dim
  obtain ⟨B, hB_compl⟩ := Submodule.exists_isCompl C
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq C B
  have htop :
      Module.finrank (ZMod 2)
          (C ⊔ B : Submodule (ZMod 2) (Matrix (Fin 113) (Fin 113) (ZMod 2))) =
        113 * 113 := by
    rw [hB_compl.sup_eq_top, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one,
      Fintype.card_fin]
  have hinf :
      Module.finrank (ZMod 2)
          (C ⊓ B : Submodule (ZMod 2) (Matrix (Fin 113) (Fin 113) (ZMod 2))) =
        0 := by
    rw [hB_compl.disjoint.eq_bot, finrank_bot]
  have hA_dim : 220 ≤ Module.finrank (ZMod 2) B := by omega
  obtain ⟨A, hA_le, hdimA⟩ := Submodule.exists_le_and_finrank_eq B hA_dim
  let d : AddRemoveDecomposition C (Cs ⊔ A) 220 3 :=
    { Cs := Cs
      A := A
      Cs_le_C := hCs_le
      finrank_Cs_add_ls := by omega
      finrank_A := hdimA
      disjoint_A_C := Disjoint.mono_left hA_le hB_compl.disjoint.symm
      sup_eq_D := rfl }
  exact ⟨E, inferInstance, inferInstance, inferInstance, γ, ⇑γ, Cs ⊔ A,
    γ.linearIndependent, ⟨d⟩⟩

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Section 5: for the NIST Level I parameter set $(m, n, \kappa, \ell_a, \ell_s) =
(113, 113, 107, 220, 3)$, $\alpha_i(\mathcal{D}_{\mathrm{mat}}) = 114 - \lceil i / 113 \rceil =
114 - a$ for all $i = (a - 1) \cdot 113 + t \le 12088$ with $1 \le a$ and $1 \le t \le 110$. -/
theorem mirandaLevelI_subcodeDist_eq (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) (hm : Fintype.card m = 113) (hn : Fintype.card n = 113)
    {D : Submodule F (Matrix m n F)}
    (h : InAddRemove (matrixGabidulinCode γ g 107) 220 3 D)
    {a t : ℕ} (ha : 1 ≤ a) (ht_pos : 1 ≤ t) (ht_le : t ≤ 110)
    (hi_le : (a - 1) * 113 + t ≤ 12088) :
    subcodeDist D ((a - 1) * 113 + t) = 114 - a := by
  have hκn : 107 ≤ Fintype.card n := by omega
  have ht_le' : t ≤ Fintype.card m - 3 := by omega
  have hi_le' : (a - 1) * Fintype.card m + t ≤ Fintype.card m * 107 - 3 := by
    rw [hm]; exact hi_le
  have hcor := cor_blocks_preserved γ hg hκn h ha ht_pos ht_le' hi_le'
  rw [hm, hn] at hcor
  have ha_le : a ≤ 107 := by omega
  omega

/-- Section 5 (intersection subcodes $\mathcal{C}_a \cap \mathcal{C}_s$): for every
$1 \le a \le \kappa$ and $0 \le \ell_s < m$, the code $\mathcal{C}_a \cap \mathcal{C}_s$ is a
subcode of $\mathcal{D}_{\mathrm{mat}}$ of dimension between $a m - \ell_s$ and $a m$ and minimum
rank distance equal to $n - a + 1$ (attaining the Singleton bound for its dimension). -/
theorem miranda_gabidulinSubcode_inf_Cs (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    (hls : ls < Fintype.card m) {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D la ls)
    {a : ℕ} (ha_pos : 1 ≤ a) (ha_le : a ≤ κ) :
    let Ca := matrixGabidulinCode γ g a
    (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ≤ D ∧
    Fintype.card m * a - ls ≤
      Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ∧
    Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ≤ Fintype.card m * a ∧
    minRankDist ((Ca ⊓ d.Cs : Submodule F (Matrix m n F)) : Set (Matrix m n F)) =
      Fintype.card n - a + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hnm : Fintype.card n ≤ Fintype.card m := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  let Ca := matrixGabidulinCode γ g a
  have han : a ≤ Fintype.card n := ha_le.trans hκn
  have hCa_le_C : Ca ≤ matrixGabidulinCode γ g κ := matrixGabidulinCode_mono γ g ha_le
  have hdimCa : Module.finrank F Ca = Fintype.card m * a :=
    finrank_matrixGabidulinCode γ hg han
  have hinf_le_D : (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ≤ D :=
    inf_le_right.trans d.Cs_le_D
  have hdim_upper :
      Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ≤ Fintype.card m * a :=
    hdimCa ▸ Submodule.finrank_mono inf_le_left
  have hdim_lower :
      Fintype.card m * a - ls ≤ Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Ca d.Cs
    have hsup : Module.finrank F (Ca ⊔ d.Cs : Submodule F (Matrix m n F)) ≤
        Module.finrank F (matrixGabidulinCode γ g κ) :=
      Submodule.finrank_mono (sup_le hCa_le_C d.Cs_le_C)
    have hcod := d.finrank_Cs_add_ls
    omega
  have h1 : Fintype.card m * a = (a - 1) * Fintype.card m + Fintype.card m := by
    calc Fintype.card m * a = (a - 1 + 1) * Fintype.card m := by
          rw [Nat.sub_add_cancel ha_pos, mul_comm]
    _ = (a - 1) * Fintype.card m + Fintype.card m := by ring
  have hinf_pos : 0 < Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) := by omega
  have hinf_ne : (Ca ⊓ d.Cs : Submodule F (Matrix m n F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  refine ⟨hinf_le_D, hdim_lower, hdim_upper, le_antisymm ?_ ?_⟩
  · have hsing := minRankDist_le_singleton_bound hinf_ne
    rw [min_eq_right hnm, max_eq_left hnm] at hsing
    set r := Module.finrank F (Ca ⊓ d.Cs : Submodule F (Matrix m n F))
    have hr_eq : r = (a - 1) * Fintype.card m + (r - (a - 1) * Fintype.card m) := by omega
    have hceil : (r + Fintype.card m - 1) / Fintype.card m = a := by
      conv_lhs => rw [hr_eq]
      exact ceil_div_block ha_pos (by omega) (by omega)
    rwa [hceil] at hsing
  · calc Fintype.card n - a + 1
      _ = minRankDist (Ca : Set (Matrix m n F)) :=
        (minRankDist_matrixGabidulinCode γ hg ha_pos han).symm
      _ ≤ minRankDist ((Ca ⊓ d.Cs : Submodule F (Matrix m n F)) : Set (Matrix m n F)) :=
        minRankDist_anti hinf_ne inf_le_left

end MirandaPrimal

/-! ### MIRANDA Dual Public Code Profile (Eq. (19)) and Gap -/

section MirandaDual

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Section 5, Eq. (19)**: for any
$\mathcal{D}_{\mathrm{mat}} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$, since
$\mathcal{C}^\perp = \Psi_{\gamma^*}(\mathrm{Gab}(h, n - \kappa))$ for a trace-dual basis
$\gamma^*$ and $\mathbb{F}_q$-linearly independent $h : n \to E$
(`exists_delsarteDual_matrixGabidulinCode_eq`), Remark 6 and Theorem 8 give, for every
$1 \le j \le m(n - \kappa) - \ell_a$,
$$n - \left\lceil \frac{j + \ell_a}{m} \right\rceil + 1 \le
  \alpha_j(\mathcal{D}_{\mathrm{mat}}^\perp) \le
  n - \left\lceil \frac{j}{m} \right\rceil + 1.$$ -/
theorem miranda_dual_subcodeDist_profile
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n) {D : Submodule F (Matrix m n F)}
    (hD : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    {j : ℕ} (hj : 1 ≤ j) (hj_le : j ≤ Fintype.card m * (Fintype.card n - κ) - la) :
    Fintype.card n - (j + la + Fintype.card m - 1) / Fintype.card m + 1 ≤
      subcodeDist (delsarteDual D) j ∧
    subcodeDist (delsarteDual D) j ≤
      Fintype.card n - (j + Fintype.card m - 1) / Fintype.card m + 1 := by
  obtain ⟨γStar, h, hh, hCperp⟩ := exists_delsarteDual_matrixGabidulinCode_eq γ hg hκn
  have hdual : InAddRemove (matrixGabidulinCode γStar h (Fintype.card n - κ))
      ls la (delsarteDual D) :=
    hCperp ▸ inAddRemove_delsarteDual hD
  exact thm_gabidulin_addRemove_bounds γStar hh (Nat.sub_le _ _) hdual hj hj_le

/-- **Section 5, Eq. (20) (from Eq. (19))**:
for any $\mathcal{D}_{\mathrm{mat}} \in
\mathrm{AddRemove}(\Psi_\gamma(\mathrm{Gab}(g, \kappa)), \ell_a, \ell_s)$, at the largest index
$j = \dim_{\mathbb{F}_q}(\mathcal{E}) = m(n - \kappa) - \ell_a \ge 1$, the lower bound in
Eq. (19) gives
$$\alpha_{m(n - \kappa) - \ell_a}(\mathcal{D}_{\mathrm{mat}}^\perp) \ge \kappa + 1.$$ -/
theorem miranda_dual_subcodeDist_gap
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n) {D : Submodule F (Matrix m n F)}
    (hD : InAddRemove (matrixGabidulinCode γ g κ) la ls D)
    (hE_pos : 1 ≤ Fintype.card m * (Fintype.card n - κ) - la) :
    κ + 1 ≤
      subcodeDist (delsarteDual D) (Fintype.card m * (Fintype.card n - κ) - la) := by
  have hm_pos : 0 < Fintype.card m :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, Nat.zero_sub] at hE_pos; omega
  have hnk_pos : 1 ≤ Fintype.card n - κ := by
    by_contra h0
    have hnk0 : Fintype.card n - κ = 0 := by omega
    rw [hnk0, mul_zero, Nat.zero_sub] at hE_pos
    omega
  have hlow := (miranda_dual_subcodeDist_profile γ hg hκn hD hE_pos le_rfl).1
  have hj_add : Fintype.card m * (Fintype.card n - κ) - la + la =
      Fintype.card m * (Fintype.card n - κ) :=
    Nat.sub_add_cancel (by omega)
  have hceil :
      (Fintype.card m * (Fintype.card n - κ) - la + la + Fintype.card m - 1) /
        Fintype.card m = Fintype.card n - κ := by
    rw [hj_add]
    have heq : Fintype.card m * (Fintype.card n - κ) =
        (Fintype.card n - κ - 1) * Fintype.card m + Fintype.card m := by
      calc Fintype.card m * (Fintype.card n - κ)
        _ = (Fintype.card n - κ - 1 + 1) * Fintype.card m := by
          rw [Nat.sub_add_cancel hnk_pos, mul_comm]
        _ = (Fintype.card n - κ - 1) * Fintype.card m + Fintype.card m := by ring
    rw [heq]
    exact ceil_div_block hnk_pos hm_pos le_rfl
  rw [hceil] at hlow
  omega

omit [Fintype F] in
/-- **Section 5, Direct Dual Subcode Bound (Eq. (20))**: for any
`d : AddRemoveDecomposition C D la ls`, the subcode
$\mathcal{E} := \mathcal{C}^\perp \cap \mathcal{D}^\perp \le \mathcal{D}^\perp$ of codimension
$\ell_s$ in $\mathcal{D}^\perp$ and dimension $\dim(\mathcal{C}^\perp) - \ell_a$ satisfies
$d(\mathcal{E}) \ge d(\mathcal{C}^\perp)$, and consequently
$\alpha_{\dim(\mathcal{C}^\perp) - \ell_a}(\mathcal{D}^\perp) \ge d(\mathcal{C}^\perp)$. -/
theorem miranda_dual_E_minRankDist_ge
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls)
    (hE_pos : 1 ≤ Module.finrank F (delsarteDual C) - la) :
    let E_sub : Submodule F (Matrix m n F) := delsarteDual C ⊓ delsarteDual D
    Module.finrank F E_sub = Module.finrank F (delsarteDual C) - la ∧
    Module.finrank F E_sub + ls = Module.finrank F (delsarteDual D) ∧
    minRankDist (delsarteDual C : Set (Matrix m n F)) ≤
      minRankDist (E_sub : Set (Matrix m n F)) ∧
    minRankDist (delsarteDual C : Set (Matrix m n F)) ≤
      subcodeDist (delsarteDual D) (Module.finrank F (delsarteDual C) - la) := by
  let E_sub : Submodule F (Matrix m n F) := delsarteDual C ⊓ delsarteDual D
  have hcod_C := finrank_delsarteDual_inf_add_la d
  have hcod_D := finrank_delsarteDual_inf_add_ls d
  have hdimE : Module.finrank F E_sub = Module.finrank F (delsarteDual C) - la := by
    dsimp [E_sub]; omega
  have hE_ne : E_sub ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimE
    omega
  have hd_le : minRankDist (delsarteDual C : Set (Matrix m n F)) ≤
      minRankDist (E_sub : Set (Matrix m n F)) :=
    minRankDist_anti hE_ne inf_le_left
  have hα_le : minRankDist (E_sub : Set (Matrix m n F)) ≤
      subcodeDist (delsarteDual D) (Module.finrank F (delsarteDual C) - la) :=
    minRankDist_le_subcodeDist_of_finrank_eq inf_le_right hdimE
  exact ⟨hdimE, hcod_D, hd_le, hd_le.trans hα_le⟩

omit [Fintype F] in
/-- Section 5 ($\ell_s = 0$ distinguisher regime): when $\ell_s = 0$,
$\mathcal{D}_{\mathrm{mat}}^\perp = \mathcal{E} = \mathcal{C}^\perp \cap
\mathcal{D}_{\mathrm{mat}}^\perp \le \mathcal{C}^\perp$, so if $d(\mathcal{C}^\perp) \ge \kappa + 1$
and $\mathcal{D}_{\mathrm{mat}}^\perp \ne \{0\}$, then
$d(\mathcal{D}_{\mathrm{mat}}^\perp) \ge \kappa + 1$ and $\mathcal{D}_{\mathrm{mat}}^\perp$
contains no nonzero matrix of rank at most $\kappa$. -/
theorem miranda_dual_ls_zero_no_low_rank
    {C D : Submodule F (Matrix m n F)} {la κ : ℕ}
    (d : AddRemoveDecomposition C D la 0)
    (hDperp_ne : delsarteDual D ≠ ⊥)
    (hCperp_dist : κ + 1 ≤ minRankDist (delsarteDual C : Set (Matrix m n F))) :
    delsarteDual D = delsarteDual C ⊓ delsarteDual D ∧
    κ + 1 ≤ minRankDist (delsarteDual D : Set (Matrix m n F)) ∧
    ∀ Y ∈ delsarteDual D, Y ≠ 0 → κ < Y.rank := by
  have hcod_D := finrank_delsarteDual_inf_add_ls d
  rw [add_zero] at hcod_D
  have hEq : (delsarteDual C ⊓ delsarteDual D : Submodule F (Matrix m n F)) = delsarteDual D :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right hcod_D
  have hle : delsarteDual D ≤ delsarteDual C := hEq ▸ inf_le_left
  have hdist : κ + 1 ≤ minRankDist (delsarteDual D : Set (Matrix m n F)) :=
    hCperp_dist.trans (minRankDist_anti hDperp_ne hle)
  refine ⟨hEq.symm, hdist, fun Y hY hne ↦ ?_⟩
  have hYrk := hdist.trans (minRankDist_le_rank_of_mem hY hne)
  omega

/-- Section 5: when $\ell_a \ge m > 0$, the lower and upper bounds in
Eq. (19) always differ, so Eq. (19) alone
determines no value $\alpha_j(\mathcal{D}_{\mathrm{mat}}^\perp)$. -/
theorem miranda_dual_profile_bounds_ne_of_m_le_la {m_card n_card la j : ℕ}
    (hm : 0 < m_card) (hla : m_card ≤ la)
    (h_le_n : (j + la + m_card - 1) / m_card ≤ n_card) :
    n_card - (j + la + m_card - 1) / m_card + 1 <
      n_card - (j + m_card - 1) / m_card + 1 := by
  have hlt : (j + m_card - 1) / m_card < (j + la + m_card - 1) / m_card := by
    have h1 : (j + m_card - 1) / m_card + 1 = (j + m_card - 1 + m_card) / m_card :=
      (Nat.add_div_right (j + m_card - 1) hm).symm
    have h2 : (j + m_card - 1 + m_card) / m_card ≤ (j + la + m_card - 1) / m_card :=
      Nat.div_le_div_right (by omega)
    omega
  omega

end MirandaDual

/-! ### Proposition 12: Universal Codimension Bounds -/

section AnyCodeBounds

variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [Finite F]

/-- Helper form of Proposition 12 given an $\mathbb{F}_q$-basis $\gamma$
of an extension field $E / \mathbb{F}_q$ when $|n| \le |m|$: constructing $g : n \to E$ by
restricting $\gamma$ along an injection $n \hookrightarrow m$ yields
$\Psi_\gamma(\mathrm{Gab}(g, n)) = \mathbb{F}_q^{m \times n}$ and
$\mathcal{U} \in \mathrm{AddRemove}(\mathbb{F}_q^{m \times n}, 0, c)$, so Theorem 8 applies with
$\kappa = n$, $\ell_s = c$, and $\ell_a = 0$. -/
theorem prop_any_code_from_basis {E : Type*} [Field E] [Algebra F E] (γ : Module.Basis m F E)
    (hnm : Fintype.card n ≤ Fintype.card m) {U : Submodule F (Matrix m n F)} {c : ℕ}
    (hcodim : Module.finrank F U + c = Fintype.card m * Fintype.card n)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * Fintype.card n - c) :
    Fintype.card n - (i + c + Fintype.card m - 1) / Fintype.card m + 1 ≤
      subcodeDist U i ∧
    subcodeDist U i ≤
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  cases nonempty_fintype F
  obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le hnm
  have hg : LinearIndependent F (γ ∘ f) := γ.linearIndependent.comp f hf
  have htop : matrixGabidulinCode γ (γ ∘ f) (Fintype.card n) = ⊤ :=
    matrixGabidulinCode_eq_top γ hg rfl
  have hdim_top : Module.finrank F (⊤ : Submodule F (Matrix m n F)) =
      Fintype.card m * Fintype.card n := by
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one]
  let d : AddRemoveDecomposition (matrixGabidulinCode γ (γ ∘ f) (Fintype.card n)) U 0 c :=
    { Cs := U
      A := ⊥
      Cs_le_C := htop.symm ▸ le_top
      finrank_Cs_add_ls := by rw [htop, hdim_top, hcodim]
      finrank_A := finrank_bot F (Matrix m n F)
      disjoint_A_C := disjoint_bot_left
      sup_eq_D := sup_bot_eq U }
  exact thm_gabidulin_addRemove_bounds γ hg le_rfl ⟨d⟩ hi hi_le

/-- **Proposition 12**: let $m \ge n$ and let
$\mathcal{U} \le \mathbb{F}_q^{m \times n}$ be any code of codimension $c$
($\dim_{\mathbb{F}_q}(\mathcal{U}) + c = m n$). Then for $1 \le i \le m n - c$,
$$n - \left\lceil \frac{i + c}{m} \right\rceil + 1 \le \alpha_i(\mathcal{U}) \le
  n - \left\lceil \frac{i}{m} \right\rceil + 1.$$
Proved via the paper's exact argument: constructing an extension field $E / \mathbb{F}_q$ with
$\mathbb{F}_q$-basis $\gamma$ indexed by $m$ (`exists_finiteField_extension_basis`) and $g : n \to
E$ via an injection $n \hookrightarrow m$, we have $\Psi_\gamma(\mathrm{Gab}(g, n)) =
\mathbb{F}_q^{m \times n}$ and $\mathcal{U} \in \mathrm{AddRemove}(\mathbb{F}_q^{m \times n},
0, c)$, so Theorem 8 applies with $\kappa = n$, $\ell_s = c$, and $\ell_a = 0$. -/
theorem prop_any_code
    (hnm : Fintype.card n ≤ Fintype.card m) {U : Submodule F (Matrix m n F)} {c : ℕ}
    (hcodim : Module.finrank F U + c = Fintype.card m * Fintype.card n)
    {i : ℕ} (hi : 1 ≤ i) (hi_le : i ≤ Fintype.card m * Fintype.card n - c) :
    Fintype.card n - (i + c + Fintype.card m - 1) / Fintype.card m + 1 ≤
      subcodeDist U i ∧
    subcodeDist U i ≤
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  have hm_pos : 0 < Fintype.card m := by
    by_contra h0
    have hm0 : Fintype.card m = 0 := by omega
    rw [hm0, zero_mul, Nat.zero_sub] at hi_le
    omega
  have : Nonempty m := Fintype.card_pos_iff.mp hm_pos
  obtain ⟨E, _, _, _, ⟨γ⟩⟩ := exists_finiteField_extension_basis m F
  exact prop_any_code_from_basis γ hnm hcodim hi hi_le

end AnyCodeBounds

/-! ### Section 5 Same-Dimension Comparison Bounds (line 379) -/

section SameDimComparison

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Section 5 (same-dimension comparison, line 379)**: any code
$\mathcal{U} \le \mathbb{F}_q^{m \times n}$ of the same $\mathbb{F}_q$-dimension as
$\mathcal{D}_{\mathrm{mat}} = \mathcal{C}_s \oplus \mathcal{A}$ (for
$\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa))$) has codimension $c$ satisfying
$$c + \ell_a = m(n - \kappa) + \ell_s, \qquad
  c - \ell_s = \dim_{\mathbb{F}_q}(\mathcal{C}^\perp \cap \mathcal{D}_{\mathrm{mat}}^\perp).$$ -/
theorem miranda_same_dim_codim (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ la ls : ℕ} (hκn : κ ≤ Fintype.card n)
    {D : Submodule F (Matrix m n F)}
    (d : AddRemoveDecomposition (matrixGabidulinCode γ g κ) D la ls)
    {U : Submodule F (Matrix m n F)} {c : ℕ}
    (hdimU : Module.finrank F U = Module.finrank F D)
    (hcodim : Module.finrank F U + c = Fintype.card m * Fintype.card n) :
    c + la = Fintype.card m * (Fintype.card n - κ) + ls ∧
    c - ls =
      Module.finrank F
        (delsarteDual (matrixGabidulinCode γ g κ) ⊓ delsarteDual D :
          Submodule F (Matrix m n F)) := by
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hls_le : ls ≤ Fintype.card m * κ := hdimC ▸ d.ls_le_finrank_C
  have hdimD : Module.finrank F D = Fintype.card m * κ - ls + la := hdimC ▸ d.finrank_D
  have hmn_split :
      Fintype.card m * Fintype.card n =
        Fintype.card m * (Fintype.card n - κ) + Fintype.card m * κ := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hκn]
  have hc_eq : c + la = Fintype.card m * (Fintype.card n - κ) + ls := by omega
  have hdual_inf := finrank_delsarteDual_inf_add_la d
  have hdual_C :
      Module.finrank F (delsarteDual (matrixGabidulinCode γ g κ)) =
        Fintype.card m * Fintype.card n - Fintype.card m * κ := by
    rw [finrank_delsarteDual_eq, hdimC]
  exact ⟨hc_eq, by omega⟩

/-- **Section 5 (same-dimension comparison, line 379)**: every code
$\mathcal{U} \le \mathbb{F}_q^{m \times n}$ of codimension $c$ intersects the $a$-th Gabidulin
subcode $\mathcal{C}_a = \Psi_\gamma(\mathrm{Gab}(g, a))$ ($1 \le a \le n$) in a subcode of
dimension at least $a m - c$; whenever $c < a m$, this intersection is nonzero and has minimum rank
distance at least $n - a + 1$. -/
theorem miranda_same_dim_inf_gabidulinSubcode (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {U : Submodule F (Matrix m n F)} {c : ℕ}
    (hcodim : Module.finrank F U + c = Fintype.card m * Fintype.card n)
    {a : ℕ} (ha : 1 ≤ a) (han : a ≤ Fintype.card n) :
    Fintype.card m * a - c ≤
      Module.finrank F (U ⊓ matrixGabidulinCode γ g a : Submodule F (Matrix m n F)) ∧
    (c < Fintype.card m * a →
      Fintype.card n - a + 1 ≤
        minRankDist ((U ⊓ matrixGabidulinCode γ g a : Submodule F (Matrix m n F)) :
          Set (Matrix m n F))) := by
  let Ca := matrixGabidulinCode γ g a
  have hdimCa : Module.finrank F Ca = Fintype.card m * a :=
    finrank_matrixGabidulinCode γ hg han
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U Ca
  have hsup_le :
      Module.finrank F (U ⊔ Ca : Submodule F (Matrix m n F)) ≤
        Fintype.card m * Fintype.card n := by
    have htop := Submodule.finrank_mono (le_top : (U ⊔ Ca : Submodule F (Matrix m n F)) ≤ ⊤)
    rwa [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one] at htop
  have hdim_lower :
      Fintype.card m * a - c ≤
        Module.finrank F (U ⊓ Ca : Submodule F (Matrix m n F)) := by
    omega
  refine ⟨hdim_lower, fun hc ↦ ?_⟩
  have hinf_pos : 0 < Module.finrank F (U ⊓ Ca : Submodule F (Matrix m n F)) := by omega
  have hinf_ne : (U ⊓ Ca : Submodule F (Matrix m n F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  calc Fintype.card n - a + 1
    _ = minRankDist (Ca : Set (Matrix m n F)) :=
      (minRankDist_matrixGabidulinCode γ hg ha han).symm
    _ ≤ minRankDist ((U ⊓ Ca : Submodule F (Matrix m n F)) : Set (Matrix m n F)) :=
      minRankDist_anti hinf_ne inf_le_right

end SameDimComparison

end Papers.arxiv_2610_03460
