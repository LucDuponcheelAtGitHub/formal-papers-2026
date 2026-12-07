module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Proximal Three-Point Inequality, Block Separability, and Ergodic Gap Bounds

Regularity of block-separable extended-real composite objectives, the variable-metric proximal
three-point inequality, block-separable decomposition of the linearized proximal update,
continuity of locally block-wise Lipschitz operators, Minty-to-Stampacchia gap nonnegativity,
and the ergodic merit-to-gap inequality for `arXiv:2603.29128v1`.

## Main declarations

- `Papers.arxiv_2603_29128.blockSumEReal_ne_bot`,
  `Papers.arxiv_2603_29128.blockSumEReal_ne_top_iff`,
  `Papers.arxiv_2603_29128.toReal_blockSumEReal`,
  `Papers.arxiv_2603_29128.isProper_blockSumEReal`,
  `Papers.arxiv_2603_29128.convex_epigraph_blockSumEReal`,
  `Papers.arxiv_2603_29128.lsc_blockSumEReal`,
  `Papers.arxiv_2603_29128.subgrad_strongConvex_blockSumEReal`: properness, convexity,
  lower semicontinuity, and weighted strong convexity of $g(\mathbf{u}) = \sum_{i=1}^m
  g^i(\mathbf{u}^i)$.
- `Papers.arxiv_2603_29128.proxLinearStep_ne_top`,
  `Papers.arxiv_2603_29128.proxLinearStep_three_point_ereal`,
  `Papers.arxiv_2603_29128.proxLinearStep_three_point_real`,
  `Papers.arxiv_2603_29128.proxLinearStep_concatDiag_three_point`,
  `Papers.arxiv_2603_29128.proxLinearStep_concatDiag_eq_blockReassemble`,
  `Papers.arxiv_2603_29128.blockExtract_proxLinearStep_concatDiag`: three-point optimality
  inequality and block-separability of `proxLinearStep`.
- `Papers.arxiv_2603_29128.continuous_of_localBlockLipschitzOp`,
  `Papers.arxiv_2603_29128.gmviGap_nonneg_of_isGMVISolution`: operator continuity from local
  block-wise Lipschitzness and nonnegativity of `gmviGap` at GMVI solutions.
- `Papers.arxiv_2603_29128.ergodicAvg_ne_top`,
  `Papers.arxiv_2603_29128.gmviGap_ergodicAvg_le_merit`,
  `Papers.arxiv_2603_29128.gmviGap_ergodicAvg_le_of_merit_le`: domain preservation and
  ergodic merit-to-gap inequality.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- Assumption 2.2 (`main.tex:677-688`): `blockSumEReal_ne_bot`,
  `blockSumEReal_ne_top_iff`, `toReal_blockSumEReal`, `isProper_blockSumEReal`,
  `convex_epigraph_blockSumEReal`, `lsc_blockSumEReal`, `subgrad_strongConvex_blockSumEReal`,
  `proxLinearStep_concatDiag_eq_blockReassemble`, `blockExtract_proxLinearStep_concatDiag`.
- Fact 2.6 (`main.tex:725-740`): `proxLinearStep_ne_top`,
  `proxLinearStep_three_point_ereal`, `proxLinearStep_three_point_real`,
  `proxLinearStep_concatDiag_three_point`.
- `Eq. (P)` and `Eq. (P_approx)` (`main.tex:586-601`, `main.tex:695-701`):
  `continuous_of_localBlockLipschitzOp`, `gmviGap_nonneg_of_isGMVISolution`.
- Fact 2.7 (`main.tex:753-768`): `ergodicAvg_ne_top`,
  `gmviGap_ergodicAvg_le_merit`, `gmviGap_ergodicAvg_le_of_merit_le`.

## Formalization Notes

None in this module. See `README.md#formalization-notes` for downstream theorem notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open Filter Set Topology BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Block-Sum Extended-Real Regularity -/

private lemma ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  intro h
  rcases EReal.add_eq_bot_iff.mp h with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_sum_ne_top_iff {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_bot : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hs_bot : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_bot : (∑ i ∈ s, f i) ≠ ⊥ := ereal_sum_ne_bot s hs_bot
    rw [Finset.sum_insert ha]
    constructor
    · intro htop i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hfa
        exact htop (by rw [hfa, EReal.top_add_of_ne_bot hsum_bot])
      · refine (ih hs_bot).mp ?_ i his
        intro hst
        exact htop (by rw [hst, EReal.add_top_of_ne_bot ha_bot])
    · intro hall
      exact EReal.add_ne_top (hall a (Finset.mem_insert_self a s))
        ((ih hs_bot).mpr fun i hi ↦ hall i (Finset.mem_insert_of_mem hi))

private lemma ereal_toReal_sum {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_bot := hbot a (Finset.mem_insert_self a s)
    have ha_top := htop a (Finset.mem_insert_self a s)
    have hs_bot : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hs_top : ∀ i ∈ s, f i ≠ ⊤ := fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have hsum_bot := ereal_sum_ne_bot s hs_bot
    have hsum_top := (ereal_sum_ne_top_iff s hs_bot).mpr hs_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      EReal.toReal_add ha_top ha_bot hsum_top hsum_bot, ih hs_bot hs_top]

private lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma continuous_blockExtract {m : ℕ} {d : Fin m → ℕ} (i : Fin m) :
    Continuous (fun u : TotalVec d ↦ blockExtract u i) := by
  let L : TotalVec d →ₗ[ℝ] BlockVec d i :=
    { toFun := fun u ↦ blockExtract u i
      map_add' := fun u v ↦ blockExtract_add u v i
      map_smul' := fun c u ↦ blockExtract_smul c u i }
  exact L.continuous_of_finiteDimensional

private lemma lsc_ereal_add {α : Type*} [TopologicalSpace α] {f g : α → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  obtain ⟨r, hyr, hrfg⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  dsimp only at hrfg
  have hopen_case : ∃ a b : ℝ, (a : EReal) < f x ∧ (b : EReal) < g x ∧ r ≤ a + b := by
    rcases eq_or_ne (f x) ⊤ with hft | hft
    · rcases eq_or_ne (g x) ⊤ with hgt | hgt
      · exact ⟨r, 0, hft ▸ EReal.coe_lt_top r, hgt ▸ EReal.coe_lt_top 0, by linarith⟩
      · set b := (g x).toReal - 1
        refine ⟨r - b, b, hft ▸ EReal.coe_lt_top _, ?_, by linarith⟩
        rw [← EReal.coe_toReal hgt (hg_bot x), EReal.coe_lt_coe_iff]; simp only [b]; linarith
    · rcases eq_or_ne (g x) ⊤ with hgt | hgt
      · set a := (f x).toReal - 1
        refine ⟨a, r - a, ?_, hgt ▸ EReal.coe_lt_top _, by linarith⟩
        rw [← EReal.coe_toReal hft (hf_bot x), EReal.coe_lt_coe_iff]; simp only [a]; linarith
      · set fx := (f x).toReal
        set gx := (g x).toReal
        have hfx : f x = (fx : EReal) := (EReal.coe_toReal hft (hf_bot x)).symm
        have hgx : g x = (gx : EReal) := (EReal.coe_toReal hgt (hg_bot x)).symm
        rw [hfx, hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hrfg
        set ε := (fx + gx - r) / 2
        have hε : 0 < ε := by simp only [ε]; linarith
        refine ⟨fx - ε, gx - ε, ?_, ?_, by simp only [ε]; linarith⟩
        · rw [hfx, EReal.coe_lt_coe_iff]; linarith
        · rw [hgx, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨a, b, ha, hb, hrab⟩ := hopen_case
  filter_upwards [hf x (a : EReal) ha, hg x (b : EReal) hb] with z hza hzb
  have hsum : ((a + b : ℝ) : EReal) ≤ f z + g z := by
    rw [EReal.coe_add]; exact add_le_add hza.le hzb.le
  exact lt_of_lt_of_le (lt_of_lt_of_le hyr (EReal.coe_le_coe_iff.mpr hrab)) hsum

private lemma lsc_ereal_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → EReal} (hlsc : ∀ i ∈ s, LowerSemicontinuous (f i))
    (hbot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : α ↦ (0 : EReal))).lowerSemicontinuous
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact lsc_ereal_add (hlsc a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hlsc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)))
      (hbot a (Finset.mem_insert_self a s))
      (fun x ↦ ereal_sum_ne_bot s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x)

/-- The block-separable regularizer `blockSumEReal gBlock` never takes the value `⊥`. -/
theorem blockSumEReal_ne_bot {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) :
    ∀ u : TotalVec d, blockSumEReal gBlock u ≠ ⊥ := fun u ↦ by
  rw [blockSumEReal_def]
  exact ereal_sum_ne_bot Finset.univ fun i _ ↦ (hg.proper i).ne_bot _

/-- Effective-domain characterization for `blockSumEReal gBlock`: a full vector lies in
$\mathrm{dom}(g)$ if and only if each coordinate block lies in $\mathrm{dom}(g^i)$. -/
theorem blockSumEReal_ne_top_iff {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (u : TotalVec d) :
    blockSumEReal gBlock u ≠ ⊤ ↔ ∀ i : Fin m, gBlock i (blockExtract u i) ≠ ⊤ := by
  rw [blockSumEReal_def]
  simpa only [Finset.mem_univ, forall_true_left] using
    ereal_sum_ne_top_iff Finset.univ fun i _ ↦ (hg.proper i).ne_bot (blockExtract u i)

/-- On $\mathrm{dom}(g)$, `(blockSumEReal gBlock u).toReal` splits as the sum of block values. -/
theorem toReal_blockSumEReal {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) {u : TotalVec d}
    (hu : blockSumEReal gBlock u ≠ ⊤) :
    (blockSumEReal gBlock u).toReal = ∑ i : Fin m, (gBlock i (blockExtract u i)).toReal := by
  rw [blockSumEReal_def]
  have htop := (blockSumEReal_ne_top_iff hg u).mp hu
  exact ereal_toReal_sum Finset.univ (fun i _ ↦ (hg.proper i).ne_bot _) (fun i _ ↦ htop i)

/-- Under `BlockStronglyConvexReg`, the composite block sum `blockSumEReal gBlock` is proper. -/
theorem isProper_blockSumEReal {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) :
    TauCeti.IsProper (blockSumEReal gBlock) := by
  rw [TauCeti.isProper_iff]
  refine ⟨blockSumEReal_ne_bot hg, ?_⟩
  have hex : ∀ i : Fin m, ∃ x : BlockVec d i, gBlock i x ≠ ⊤ :=
    fun i ↦ (hg.proper i).exists_ne_top
  choose x₀ hx₀ using hex
  refine ⟨blockReassemble x₀, (blockSumEReal_ne_top_iff hg _).mpr fun i ↦ ?_⟩
  simpa only [blockExtract_blockReassemble] using hx₀ i

/-- Under `BlockStronglyConvexReg`, the real epigraph of `blockSumEReal gBlock` is convex. -/
theorem convex_epigraph_blockSumEReal {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) :
    Convex ℝ {p : TotalVec d × ℝ | blockSumEReal gBlock p.1 ≤ p.2} := by
  rintro ⟨u, r⟩ hr ⟨v, s⟩ hs a b ha hb hab
  change blockSumEReal gBlock (a • u + b • v) ≤ ((a * r + b * s : ℝ) : EReal)
  have hu_top : blockSumEReal gBlock u ≠ ⊤ := fun htop ↦ by
    rw [Set.mem_ofPred_eq, htop] at hr
    exact not_le_of_gt (EReal.coe_lt_top r) hr
  have hv_top : blockSumEReal gBlock v ≠ ⊤ := fun htop ↦ by
    rw [Set.mem_ofPred_eq, htop] at hs
    exact not_le_of_gt (EReal.coe_lt_top s) hs
  have hui := (blockSumEReal_ne_top_iff hg u).mp hu_top
  have hvi := (blockSumEReal_ne_top_iff hg v).mp hv_top
  have hle_i (i : Fin m) :
      gBlock i (blockExtract (a • u + b • v) i) ≤
        ((a * (gBlock i (blockExtract u i)).toReal +
          b * (gBlock i (blockExtract v i)).toReal : ℝ) : EReal) := by
    rw [blockExtract_add, blockExtract_smul, blockExtract_smul]
    exact TauCeti.le_coe_of_convex_epigraph (hg.convex_epigraph i) (hui i) (hvi i) ha hb hab
  have hsum_le :
      blockSumEReal gBlock (a • u + b • v) ≤
        ((a * (blockSumEReal gBlock u).toReal +
          b * (blockSumEReal gBlock v).toReal : ℝ) : EReal) := by
    rw [blockSumEReal_def, toReal_blockSumEReal hg hu_top, toReal_blockSumEReal hg hv_top,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← ereal_sum_coe]
    exact Finset.sum_le_sum fun i _ ↦ hle_i i
  have hr_real : (blockSumEReal gBlock u).toReal ≤ r := by
    rw [Set.mem_ofPred_eq, ← EReal.coe_toReal hu_top (blockSumEReal_ne_bot hg u),
      EReal.coe_le_coe_iff] at hr
    exact hr
  have hs_real : (blockSumEReal gBlock v).toReal ≤ s := by
    rw [Set.mem_ofPred_eq, ← EReal.coe_toReal hv_top (blockSumEReal_ne_bot hg v),
      EReal.coe_le_coe_iff] at hs
    exact hs
  refine hsum_le.trans (EReal.coe_le_coe_iff.mpr ?_)
  nlinarith

/-- Under `BlockStronglyConvexReg`, `blockSumEReal gBlock` is lower semicontinuous. -/
theorem lsc_blockSumEReal {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) :
    LowerSemicontinuous (blockSumEReal gBlock) := by
  have hfun : blockSumEReal gBlock = fun u ↦ ∑ i ∈ Finset.univ, gBlock i (blockExtract u i) := by
    ext u; rw [blockSumEReal_def]
  rw [hfun]
  refine lsc_ereal_sum Finset.univ (fun i _ ↦ ?_) (fun i _ u ↦ (hg.proper i).ne_bot _)
  exact fun u ↦ (hg.lsc i (blockExtract u i)).comp (continuous_blockExtract i).continuousAt

private def blockUpdate {m : ℕ} {d : Fin m → ℕ} (v : TotalVec d) (i : Fin m)
    (x : BlockVec d i) : TotalVec d :=
  blockReassemble fun j ↦ if h : j = i then h ▸ x else blockExtract v j

private lemma blockExtract_blockUpdate_self {m : ℕ} {d : Fin m → ℕ} (v : TotalVec d) (i : Fin m)
    (x : BlockVec d i) : blockExtract (blockUpdate v i x) i = x := by
  simp [blockUpdate]

private lemma blockExtract_blockUpdate_ne {m : ℕ} {d : Fin m → ℕ} (v : TotalVec d) {i j : Fin m}
    (hji : j ≠ i) (x : BlockVec d i) :
    blockExtract (blockUpdate v i x) j = blockExtract v j := by
  simp [blockUpdate, hji]

private lemma blockExtract_mem_subdifferential_of_blockSumEReal {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) {v ζ : TotalVec d}
    (hζ : ζ ∈ TauCeti.subdifferential (innerₗ (TotalVec d)) (blockSumEReal gBlock) v) (i : Fin m) :
    blockExtract ζ i ∈
      TauCeti.subdifferential (innerₗ (BlockVec d i)) (gBlock i) (blockExtract v i) := by
  have hv_top : blockSumEReal gBlock v ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (TotalVec d)) hζ
  have hvi_top : ∀ j, gBlock j (blockExtract v j) ≠ ⊤ := (blockSumEReal_ne_top_iff hg v).mp hv_top
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (BlockVec d i))
    (fun x ↦ (hg.proper i).ne_bot x) (hvi_top i)]
  intro x hx
  set w := blockUpdate v i x
  have hw_top : blockSumEReal gBlock w ≠ ⊤ := by
    rw [blockSumEReal_ne_top_iff hg w]
    intro j
    by_cases hji : j = i
    · subst hji; rwa [blockExtract_blockUpdate_self]
    · rw [blockExtract_blockUpdate_ne v hji]; exact hvi_top j
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (TotalVec d)) hζ hw_top
  rw [innerₗ_apply_apply, inner_eq_sum_blockExtract, toReal_blockSumEReal hg hv_top,
    toReal_blockSumEReal hg hw_top] at hsub
  have hinner_eq :
      ∑ j : Fin m, ⟪blockExtract (w - v) j, blockExtract ζ j⟫_ℝ =
        ⟪x - blockExtract v i, blockExtract ζ i⟫_ℝ := by
    rw [Finset.sum_eq_single i]
    · rw [blockExtract_sub, blockExtract_blockUpdate_self]
    · intro j _ hji
      rw [blockExtract_sub, blockExtract_blockUpdate_ne v hji, sub_self, inner_zero_left]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiff_eq :
      (∑ j : Fin m, (gBlock j (blockExtract w j)).toReal) -
        (∑ j : Fin m, (gBlock j (blockExtract v j)).toReal) =
        (gBlock i x).toReal - (gBlock i (blockExtract v i)).toReal := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [blockExtract_blockUpdate_self]
    · intro j _ hji
      rw [blockExtract_blockUpdate_ne v hji, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_eq] at hsub
  rw [innerₗ_apply_apply]
  linarith

/-- Full-space weighted $\mu$-strong convexity subgradient inequality for `blockSumEReal gBlock`
with respect to $\|\cdot\|_{\boldsymbol{\Lambda}}$. -/
theorem subgrad_strongConvex_blockSumEReal {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) {u v ζ : TotalVec d}
    (hζ : ζ ∈ TauCeti.subdifferential (innerₗ (TotalVec d)) (blockSumEReal gBlock) v)
    (hu : blockSumEReal gBlock u ≠ ⊤) :
    (blockSumEReal gBlock v).toReal + ⟪ζ, u - v⟫_ℝ +
      (μ / 2) * Matrix.weightedNorm (concatDiag lam) (u - v) ^ 2 ≤
        (blockSumEReal gBlock u).toReal := by
  have hv : blockSumEReal gBlock v ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (TotalVec d)) hζ
  have hui := (blockSumEReal_ne_top_iff hg u).mp hu
  rw [toReal_blockSumEReal hg hv, toReal_blockSumEReal hg hu, inner_eq_sum_blockExtract,
    weightedNorm_concatDiag_sq hg.posDiag, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hζi := blockExtract_mem_subdifferential_of_blockSumEReal hg hζ i
  simpa only [blockExtract_sub] using
    hg.subgrad_strongConvex i (blockExtract u i) (blockExtract v i) (blockExtract ζ i) hζi (hui i)

/-! ### Variable-Metric Proximal Three-Point Inequality and Block Separability -/

private lemma isProper_proxLinearObj {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper g) :
    TauCeti.IsProper (proxLinearObj a fBar g) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [proxLinearObj_def]
    have hmul_ne_bot : (a : EReal) * g v ≠ ⊥ := by
      rcases eq_or_ne (g v) ⊤ with hgt | hgt
      · rw [hgt, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]; exact top_ne_bot
      · rw [← EReal.coe_toReal hgt (hprop.ne_bot v), ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    exact ereal_add_ne_bot (EReal.coe_ne_bot _) hmul_ne_bot
  · obtain ⟨v₀, hv₀⟩ := hprop.exists_ne_top
    refine ⟨v₀, ?_⟩
    rw [proxLinearObj_def, ← EReal.coe_toReal hv₀ (hprop.ne_bot v₀), ← EReal.coe_mul,
      ← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma convex_epigraph_proxLinearObj {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | proxLinearObj a fBar g p.1 ≤ p.2} := by
  have hmul : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (a : EReal) * g p.1 ≤ p.2} :=
    (TauCeti.convex_epigraph_coe_mul_iff ha g).mpr hconv
  have haff := (TauCeti.convex_epigraph_add_affine_iff (innerₗ (EuclideanSpace ℝ ι))
    (f := fun v ↦ (a : EReal) * g v) (a • fBar) 0).mpr hmul
  convert haff using 1
  ext ⟨v, r⟩
  simp only [Set.mem_ofPred_eq, proxLinearObj_def, innerₗ_apply_apply, real_inner_smul_right,
    add_zero, real_inner_comm v fBar]
  rw [add_comm]

private lemma lsc_proxLinearObj {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) :
    LowerSemicontinuous (proxLinearObj a fBar g) := by
  have hfun : proxLinearObj a fBar g =
      fun v ↦ ((a * ⟪fBar, v⟫_ℝ : ℝ) : EReal) + (a : EReal) * g v := by
    ext v; rw [proxLinearObj_def]
  rw [hfun]
  have hlin_cont : Continuous (fun v : EuclideanSpace ℝ ι ↦ ((a * ⟪fBar, v⟫_ℝ : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hmul_lsc : LowerSemicontinuous (fun v ↦ (a : EReal) * g v) := by
    intro v y hy
    dsimp only at hy
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · exact Filter.Eventually.of_forall fun w ↦ by
        dsimp only
        rcases eq_or_ne (g w) ⊤ with hgt | hgt
        · rw [hgt, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]; exact bot_lt_top
        · rw [← EReal.coe_toReal hgt (hprop.ne_bot w), ← EReal.coe_mul]; exact EReal.bot_lt_coe _
    · rcases eq_or_ne y ⊤ with rfl | hy_top
      · exact absurd hy not_top_lt
      · set r := y.toReal
        have hy_eq : y = (r : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
        rw [hy_eq] at hy ⊢
        have hlt : ((r / a : ℝ) : EReal) < g v := by
          rcases eq_or_ne (g v) ⊤ with hgt | hgt
          · rw [hgt]; exact EReal.coe_lt_top _
          · have hgv : g v = ((g v).toReal : EReal) :=
              (EReal.coe_toReal hgt (hprop.ne_bot v)).symm
            have hy' : (r : EReal) < ((a * (g v).toReal : ℝ) : EReal) := by
              rw [EReal.coe_mul, ← hgv]; exact hy
            rw [EReal.coe_lt_coe_iff] at hy'
            rw [hgv, EReal.coe_lt_coe_iff, div_lt_iff₀ ha]; linarith
        filter_upwards [hlsc v ((r / a : ℝ) : EReal) hlt] with w hw
        rcases eq_or_ne (g w) ⊤ with hgt | hgt
        · rw [hgt, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]; exact EReal.coe_lt_top _
        · have hw' : ((r / a : ℝ) : EReal) < ((g w).toReal : EReal) := by
            rwa [EReal.coe_toReal hgt (hprop.ne_bot w)]
          rw [EReal.coe_lt_coe_iff, div_lt_iff₀ ha] at hw'
          change (r : EReal) < (a : EReal) * g w
          rw [← EReal.coe_toReal hgt (hprop.ne_bot w), ← EReal.coe_mul, EReal.coe_lt_coe_iff]
          linarith
  refine lsc_ereal_add hlin_cont.lowerSemicontinuous hmul_lsc
    (fun _ ↦ EReal.coe_ne_bot _) fun w ↦ ?_
  rcases eq_or_ne (g w) ⊤ with hgt | hgt
  · rw [hgt, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]; exact top_ne_bot
  · rw [← EReal.coe_toReal hgt (hprop.ne_bot w), ← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma weightedNorm_three_point_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u uPlus v : EuclideanSpace ℝ ι) :
    2 * ⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ =
      Matrix.weightedNorm M (uPlus - u) ^ 2 + Matrix.weightedNorm M (v - uPlus) ^ 2 -
        Matrix.weightedNorm M (v - u) ^ 2 := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hinner :
      ⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ =
        ⟪A.toEuclideanLin (u - uPlus), A.toEuclideanLin (v - uPlus)⟫_ℝ := by
    rw [← hAT, Matrix.mul_toEuclideanLin_apply, real_inner_comm,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose, real_inner_comm]
  rw [hinner, Matrix.weightedNorm_eq_norm_toEuclideanLin hAT,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hAT,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hAT]
  have hdecomp : A.toEuclideanLin (v - u) =
      A.toEuclideanLin (v - uPlus) - A.toEuclideanLin (u - uPlus) := by
    rw [← map_sub]; congr 1; abel
  have hneg : A.toEuclideanLin (uPlus - u) = -A.toEuclideanLin (u - uPlus) := by
    rw [← map_neg]; congr 1; abel
  rw [hdecomp, hneg, norm_neg, norm_sub_sq_real, real_inner_comm]
  ring

private lemma mem_subdifferential_of_mem_subdifferential_proxLinearObj {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) {fBar : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper g) {z ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (proxLinearObj a fBar g) z) :
    a⁻¹ • ξ - fBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z := by
  have hprox_top : proxLinearObj a fBar g z ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hξ
  have hz_top : g z ≠ ⊤ := by
    intro htop
    rw [proxLinearObj_def, htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hprox_top
    exact hprox_top rfl
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (EuclideanSpace ℝ ι))
    hprop.ne_bot hz_top]
  intro w hw
  have hw_prox_top : proxLinearObj a fBar g w ≠ ⊤ := by
    rw [proxLinearObj_def, ← EReal.coe_toReal hw (hprop.ne_bot w), ← EReal.coe_mul,
      ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hξ hw_prox_top
  have htoReal (x : EuclideanSpace ℝ ι) (hx : g x ≠ ⊤) :
      (proxLinearObj a fBar g x).toReal = a * ⟪fBar, x⟫_ℝ + a * (g x).toReal := by
    set gx := (g x).toReal
    have hgx : g x = (gx : EReal) := (EReal.coe_toReal hx (hprop.ne_bot x)).symm
    rw [proxLinearObj_def, hgx, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
  rw [htoReal z hz_top, htoReal w hw, innerₗ_apply_apply] at hsub
  rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right]
  have hinner_diff : ⟪w - z, fBar⟫_ℝ = ⟪fBar, w⟫_ℝ - ⟪fBar, z⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right]
  have hmul : a * ((g z).toReal + (a⁻¹ * ⟪w - z, ξ⟫_ℝ - ⟪w - z, fBar⟫_ℝ)) ≤
      a * (g w).toReal := by
    rw [hinner_diff]
    have ha_ne : a ≠ 0 := ha.ne'
    have hinv : a * (a⁻¹ * ⟪w - z, ξ⟫_ℝ) = ⟪w - z, ξ⟫_ℝ := by field_simp [ha_ne]
    linarith
  exact le_of_mul_le_mul_left hmul ha

/-- The linearized variable-metric proximal step always lands in $\mathrm{dom}(g)$. -/
theorem proxLinearStep_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (u : EuclideanSpace ℝ ι) :
    g (proxLinearStep M a fBar g u) ≠ ⊤ := by
  have hprox_top := TauCeti.apply_variableMetricProx_ne_top hM
    (isProper_proxLinearObj ha fBar hprop)
    (convex_epigraph_proxLinearObj ha fBar hconv)
    (lsc_proxLinearObj ha fBar hprop hlsc) u
  rw [← proxLinearStep_def] at hprox_top
  intro htop
  rw [proxLinearObj_def, htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hprox_top
  exact hprox_top rfl

/-- Variable-metric proximal three-point inequality (Fact 2.6, `main.tex:725-740`)
for extended-real proper convex l.s.c. functionals satisfying the weighted subgradient
$\mu$-strong convexity inequality. -/
theorem proxLinearStep_three_point_ereal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {a μ : ℝ} (ha : 0 < a)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g)
    (hsc : ∀ w z ξ,
      ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z →
      g w ≠ ⊤ →
      (g z).toReal + ⟪ξ, w - z⟫_ℝ + (μ / 2) * Matrix.weightedNorm M (w - z) ^ 2 ≤ (g w).toReal)
    (u v : EuclideanSpace ℝ ι) (hv : g v ≠ ⊤) :
    let uPlus := proxLinearStep M a fBar g u
    a * (⟪fBar, uPlus - v⟫_ℝ + (g uPlus).toReal - (g v).toReal) ≤
      (1 / 2) * Matrix.weightedNorm M (v - u) ^ 2 -
        (1 / 2) * Matrix.weightedNorm M (uPlus - u) ^ 2 -
        ((a * μ + 1) / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 := by
  dsimp only
  set uPlus := proxLinearStep M a fBar g u
  have hsub_prox : M.toEuclideanLin (u - uPlus) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (proxLinearObj a fBar g) uPlus := by
    simpa only [uPlus, proxLinearStep_def] using
      TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hM
        (isProper_proxLinearObj ha fBar hprop)
        (convex_epigraph_proxLinearObj ha fBar hconv)
        (lsc_proxLinearObj ha fBar hprop hlsc) u
  have hsub_g := mem_subdifferential_of_mem_subdifferential_proxLinearObj ha hprop hsub_prox
  have hsc_step := hsc v uPlus (a⁻¹ • M.toEuclideanLin (u - uPlus) - fBar) hsub_g hv
  rw [inner_sub_left, real_inner_smul_left] at hsc_step
  have hmul_sc := mul_le_mul_of_nonneg_left hsc_step ha.le
  have hflip : ⟪fBar, uPlus - v⟫_ℝ = -⟪fBar, v - uPlus⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have h3pt := weightedNorm_three_point_identity hM.posSemidef u uPlus v
  have hlin : a * (g uPlus).toReal + ⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ -
      a * ⟪fBar, v - uPlus⟫_ℝ + (a * μ / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 ≤
      a * (g v).toReal := by
    have hrew : a * ((g uPlus).toReal +
        (a⁻¹ * ⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ - ⟪fBar, v - uPlus⟫_ℝ) +
        (μ / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2) =
        a * (g uPlus).toReal + ⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ -
        a * ⟪fBar, v - uPlus⟫_ℝ + (a * μ / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      ring
    linarith
  have hgoal_lhs : a * (⟪fBar, uPlus - v⟫_ℝ + (g uPlus).toReal - (g v).toReal) =
      a * (g uPlus).toReal - a * (g v).toReal - a * ⟪fBar, v - uPlus⟫_ℝ := by
    rw [hflip]; ring
  have hgoal_rhs :
      (1 / 2) * Matrix.weightedNorm M (v - u) ^ 2 -
        (1 / 2) * Matrix.weightedNorm M (uPlus - u) ^ 2 -
        ((a * μ + 1) / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 =
      -⟪M.toEuclideanLin (u - uPlus), v - uPlus⟫_ℝ -
        (a * μ / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 := by
    linarith
  rw [hgoal_lhs, hgoal_rhs]
  linarith

/-- Real-valued specialization of the proximal three-point inequality
(Fact 2.6, `main.tex:725-740`) for $g : \mathbb{R}^d \to \mathbb{R}$ that is
$\mu$-strongly convex ($\mu \ge 0$) with respect to $\|\cdot\|_{\mathbf{M}}$. -/
theorem proxLinearStep_three_point_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ)
    (fBar : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ConvexOn ℝ Set.univ fun x ↦ g x - (μ / 2) * Matrix.weightedNorm M x ^ 2)
    (u v : EuclideanSpace ℝ ι) :
    let gE : EuclideanSpace ℝ ι → EReal := fun x ↦ (g x : EReal)
    let uPlus := proxLinearStep M a fBar gE u
    a * (⟪fBar, uPlus - v⟫_ℝ + g uPlus - g v) ≤
      (1 / 2) * Matrix.weightedNorm M (v - u) ^ 2 -
        (1 / 2) * Matrix.weightedNorm M (uPlus - u) ^ 2 -
        ((a * μ + 1) / 2) * Matrix.weightedNorm M (v - uPlus) ^ 2 := by
  dsimp only
  let gE : EuclideanSpace ℝ ι → EReal := fun x ↦ (g x : EReal)
  have hprop : TauCeti.IsProper gE := TauCeti.isProper_coe g
  have hq_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ ι ↦
      (μ / 2) * Matrix.weightedNorm M x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb := weightedNorm_sq_affine_comb hM.posSemidef x y t
    have hs_eq : s = 1 - t := by linarith
    subst hs_eq
    have hnn : 0 ≤ t * (1 - t) * Matrix.weightedNorm M (x - y) ^ 2 := by positivity
    nlinarith
  have hg_conv : ConvexOn ℝ Set.univ g := by
    have hsum := hg.add hq_conv
    convert hsum using 1
    ext x; simp
  have hconv_epi : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | gE p.1 ≤ p.2} := by
    have h1 := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := g)).mp hg_conv
    simpa only [Set.mem_univ, ↓reduceIte] using h1
  have hlsc : LowerSemicontinuous gE := by
    have hcont : Continuous g := by
      rw [← continuousOn_univ]
      exact hg_conv.continuousOn isOpen_univ
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hsc : ∀ w z ξ,
      ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) gE z →
      gE w ≠ ⊤ →
      (gE z).toReal + ⟪ξ, w - z⟫_ℝ + (μ / 2) * Matrix.weightedNorm M (w - z) ^ 2 ≤
        (gE w).toReal := by
    intro w z ξ hξ _
    simp only [gE, EReal.toReal_coe]
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι)) g).mp hξ
    have hle_t (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        ⟪ξ, w - z⟫_ℝ + (1 - t) * ((μ / 2) * Matrix.weightedNorm M (w - z) ^ 2) ≤ g w - g z := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      set x := (1 - t) • z + t • w
      have hsub_x := hsub x
      rw [innerₗ_apply_apply] at hsub_x
      have hxz : x - z = t • (w - z) := by simp only [x]; module
      rw [hxz, real_inner_smul_left, real_inner_comm] at hsub_x
      have hcvx := hg.2 (Set.mem_univ z) (Set.mem_univ w) h1t ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcvx
      have hcomb := weightedNorm_sq_affine_comb hM.posSemidef w z t
      have hx_eq : t • w + (1 - t) • z = x := by simp only [x]; abel
      rw [hx_eq] at hcomb
      have hmul : t * (⟪ξ, w - z⟫_ℝ + (1 - t) * ((μ / 2) * Matrix.weightedNorm M (w - z) ^ 2)) ≤
          t * (g w - g z) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto
        (fun t : ℝ ↦ ⟪ξ, w - z⟫_ℝ + (1 - t) * ((μ / 2) * Matrix.weightedNorm M (w - z) ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (⟪ξ, w - z⟫_ℝ + (1 - 0) * ((μ / 2) * Matrix.weightedNorm M (w - z) ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hbound := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hle_t)
    linarith
  simpa only [gE, EReal.toReal_coe] using
    proxLinearStep_three_point_ereal hM ha fBar hprop hconv_epi hlsc hsc u v
      (EReal.coe_ne_top (g v))

/-- Specialization of the proximal three-point inequality to the
block-separable regularizer `blockSumEReal gBlock` and scaling matrix `concatDiag lam`. -/
theorem proxLinearStep_concatDiag_three_point {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ a : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha : 0 < a)
    (fBar u v : TotalVec d) (hv : blockSumEReal gBlock v ≠ ⊤) :
    let uPlus := proxLinearStep (concatDiag lam) a fBar (blockSumEReal gBlock) u
    a * (⟪fBar, uPlus - v⟫_ℝ + (blockSumEReal gBlock uPlus).toReal -
        (blockSumEReal gBlock v).toReal) ≤
      (1 / 2) * Matrix.weightedNorm (concatDiag lam) (v - u) ^ 2 -
        (1 / 2) * Matrix.weightedNorm (concatDiag lam) (uPlus - u) ^ 2 -
        ((a * μ + 1) / 2) * Matrix.weightedNorm (concatDiag lam) (v - uPlus) ^ 2 :=
  proxLinearStep_three_point_ereal (posDef_concatDiag hg.posDiag) ha fBar
    (isProper_blockSumEReal hg) (convex_epigraph_blockSumEReal hg) (lsc_blockSumEReal hg)
    (fun _ _ _ hζ hw ↦ subgrad_strongConvex_blockSumEReal hg hζ hw) u v hv

/-- Block-separability of the linearized proximal step: the full-space proximal update with
diagonal metric `concatDiag lam` and regularizer `blockSumEReal gBlock` coincides with the
reassembly of the independent blockwise updates. -/
theorem proxLinearStep_concatDiag_eq_blockReassemble {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ a : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha : 0 < a) (fBar u : TotalVec d) :
    proxLinearStep (concatDiag lam) a fBar (blockSumEReal gBlock) u =
      blockReassemble fun i ↦
        proxLinearStep (blockDiag lam i) a (blockExtract fBar i) (gBlock i) (blockExtract u i) := by
  let xStar : TotalVec d :=
    blockReassemble fun i ↦
      proxLinearStep (blockDiag lam i) a (blockExtract fBar i) (gBlock i) (blockExtract u i)
  symm
  rw [proxLinearStep_def]
  refine TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet
    (posDef_concatDiag hg.posDiag)
    (isProper_proxLinearObj ha fBar (isProper_blockSumEReal hg))
    (convex_epigraph_proxLinearObj ha fBar (convex_epigraph_blockSumEReal hg))
    (lsc_proxLinearObj ha fBar (isProper_blockSumEReal hg) (lsc_blockSumEReal hg)) ?_
  rw [TauCeti.mem_variableMetricProxSet_iff]
  intro z
  have hobj_split (w : TotalVec d) :
      TauCeti.variableMetricProxObj (concatDiag lam)
          (proxLinearObj a fBar (blockSumEReal gBlock)) u w =
        ∑ i : Fin m,
          TauCeti.variableMetricProxObj (blockDiag lam i)
            (proxLinearObj a (blockExtract fBar i) (gBlock i)) (blockExtract u i)
            (blockExtract w i) := by
    rw [TauCeti.variableMetricProxObj_def, proxLinearObj_def, blockSumEReal_def,
      inner_eq_sum_blockExtract, weightedNorm_concatDiag_sq hg.posDiag, Finset.mul_sum,
      Finset.mul_sum, ← ereal_sum_coe, ← ereal_sum_coe]
    have hmul_sum :
        (a : EReal) * ∑ i : Fin m, gBlock i (blockExtract w i) =
          ∑ i : Fin m, (a : EReal) * gBlock i (blockExtract w i) := by
      have hgen (s : Finset (Fin m)) :
          (a : EReal) * ∑ i ∈ s, gBlock i (blockExtract w i) =
            ∑ i ∈ s, (a : EReal) * gBlock i (blockExtract w i) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
          rcases eq_or_ne (gBlock j (blockExtract w j)) ⊤ with hgt | hgt
          · have hs_bot := ereal_sum_ne_bot s fun k _ ↦ (hg.proper k).ne_bot (blockExtract w k)
            have hms_bot : (a : EReal) * ∑ k ∈ s, gBlock k (blockExtract w k) ≠ ⊥ := by
              rcases eq_or_ne (∑ k ∈ s, gBlock k (blockExtract w k)) ⊤ with hst | hst
              · rw [hst, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]; exact top_ne_bot
              · rw [← EReal.coe_toReal hst hs_bot, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
            rw [hgt, EReal.top_add_of_ne_bot hs_bot, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
              EReal.top_add_of_ne_bot hms_bot]
          · rcases eq_or_ne (∑ k ∈ s, gBlock k (blockExtract w k)) ⊤ with hst | hst
            · have hj_bot := (hg.proper j).ne_bot (blockExtract w j)
              rw [hst, EReal.add_top_of_ne_bot hj_bot, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
                ← EReal.coe_toReal hgt hj_bot, ← EReal.coe_mul,
                EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
            · have hj_bot := (hg.proper j).ne_bot (blockExtract w j)
              have hs_bot := ereal_sum_ne_bot s fun k _ ↦ (hg.proper k).ne_bot (blockExtract w k)
              rw [← EReal.coe_toReal hgt hj_bot, ← EReal.coe_toReal hst hs_bot,
                ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
                ← EReal.coe_add]
              congr 1; ring
      exact hgen Finset.univ
    rw [hmul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.variableMetricProxObj_def, proxLinearObj_def, blockExtract_sub]
  rw [hobj_split xStar, hobj_split z]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_mem := TauCeti.variableMetricProx_mem_variableMetricProxSet
    (posDef_blockDiag hg.posDiag i)
    (isProper_proxLinearObj ha (blockExtract fBar i) (hg.proper i))
    (convex_epigraph_proxLinearObj ha (blockExtract fBar i) (hg.convex_epigraph i))
    (lsc_proxLinearObj ha (blockExtract fBar i) (hg.proper i) (hg.lsc i))
    (blockExtract u i)
  have hxi : blockExtract xStar i =
      TauCeti.variableMetricProx (blockDiag lam i)
        (proxLinearObj a (blockExtract fBar i) (gBlock i)) (blockExtract u i) := by
    simp only [xStar, blockExtract_blockReassemble, proxLinearStep_def]
  rw [hxi]
  exact (TauCeti.mem_variableMetricProxSet_iff.mp hi_mem) (blockExtract z i)

/-- Coordinate-block extraction of `proxLinearStep (concatDiag lam)` recovers the $i$-th block
proximal update. -/
theorem blockExtract_proxLinearStep_concatDiag {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {μ a : ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha : 0 < a) (fBar u : TotalVec d) (i : Fin m) :
    blockExtract (proxLinearStep (concatDiag lam) a fBar (blockSumEReal gBlock) u) i =
      proxLinearStep (blockDiag lam i) a (blockExtract fBar i) (gBlock i) (blockExtract u i) := by
  rw [proxLinearStep_concatDiag_eq_blockReassemble hg ha fBar u, blockExtract_blockReassemble]

/-! ### Continuity of Locally Block-Lipschitz Operators and Minty-to-Stampacchia Gap Bound -/

/-- Local block-wise Lipschitz continuity with respect to positive
block-diagonal scaling implies global continuity of the operator $\mathbf{F}$. -/
theorem continuous_of_localBlockLipschitzOp {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    (hlam : IsPosBlockDiag lam) (hF : LocalBlockLipschitzOp lam F) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcomp : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  rw [localBlockLipschitzOp_def] at hF
  obtain ⟨Q, hQ_psd, hQ_lip⟩ := hF (Metric.closedBall x 1) hcomp
  have hQ_bound : ∀ i : Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : TotalVec d, Matrix.weightedNorm (Q i) w ^ 2 ≤ C * ‖w‖ ^ 2 := by
    intro i
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hQ_psd i)
    have hAT : Aᵀ * A = Q i := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
    refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2, sq_nonneg _, fun w ↦ ?_⟩
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT]
    have hle : ‖A.toEuclideanLin w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖w‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm w
    have hnn_rhs : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖w‖ :=
      mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (norm_nonneg w)
    nlinarith [norm_nonneg (A.toEuclideanLin w)]
  choose CQ hCQ_nn hCQ_bound using hQ_bound
  have hlow_pos : ∃ c : ℝ, 0 < c ∧
      ∀ w : TotalVec d, c * ‖w‖ ^ 2 ≤ Matrix.weightedNorm (concatDiagInv lam) w ^ 2 := by
    by_cases hne : (Finset.univ : Finset (BlockIdx d)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ :=
        Finset.exists_min_image Finset.univ (fun p : BlockIdx d ↦ (lam p.1 p.2)⁻¹) hne
      refine ⟨(lam p₀.1 p₀.2)⁻¹, inv_pos.mpr (isPosBlockDiag_iff.mp hlam p₀.1 p₀.2), fun w ↦ ?_⟩
      rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiagInv hlam).posSemidef]
      have hdot : ⟪w, (concatDiagInv lam).toEuclideanLin w⟫_ℝ =
          ∑ p : BlockIdx d, (lam p.1 p.2)⁻¹ * w.ofLp p ^ 2 := by
        simpa only [Matrix.toEuclideanCLM_apply] using
          (show ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (concatDiagInv lam) w⟫_ℝ =
              ∑ p : BlockIdx d, (lam p.1 p.2)⁻¹ * w.ofLp p ^ 2 by
            rw [Matrix.inner_toEuclideanCLM]
            simp only [dotProduct, concatDiagInv_def, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; ring)
      rw [hdot, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hp₀ p (Finset.mem_univ p)) (sq_nonneg _)
    · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
      have hemp : IsEmpty (BlockIdx d) := by
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨fun p ↦ by
          have := Finset.mem_univ p; rw [hne] at this; exact Finset.notMem_empty p this⟩
      have hw0 : w = 0 := by
        apply WithLp.ofLp_injective 2
        ext p
        exact hemp.elim p
      simp [hw0]
  obtain ⟨c, hc_pos, hc_bound⟩ := hlow_pos
  set Lsq := (∑ i : Fin m, CQ i) / c
  have hLsq_nn : 0 ≤ Lsq := div_nonneg (Finset.sum_nonneg fun i _ ↦ hCQ_nn i) hc_pos.le
  set L := Real.sqrt Lsq
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  have hy_ball : y ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall]
    exact le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have hx_ball : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have hinv_sq :
      Matrix.weightedNorm (concatDiagInv lam) (F y - F x) ^ 2 ≤
        (∑ i : Fin m, CQ i) * ‖y - x‖ ^ 2 := by
    rw [weightedNorm_concatDiagInv_sq hlam, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hli : Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i y - blockOp F i x) ≤
        Matrix.weightedNorm (Q i) (y - x) := hQ_lip i y hy_ball x hx_ball
    have hbl : blockExtract (F y - F x) i = blockOp F i y - blockOp F i x := by
      rw [blockExtract_sub, blockOp_def, blockOp_def]
    rw [hbl]
    have hsq1 : Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i y - blockOp F i x) ^ 2 ≤
        Matrix.weightedNorm (Q i) (y - x) ^ 2 :=
      pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hli 2
    exact hsq1.trans (hCQ_bound i (y - x))
  have hnorm_sq : ‖F y - F x‖ ^ 2 ≤ Lsq * ‖y - x‖ ^ 2 := by
    have h1 := (hc_bound (F y - F x)).trans hinv_sq
    rw [show Lsq * ‖y - x‖ ^ 2 = ((∑ i : Fin m, CQ i) * ‖y - x‖ ^ 2) / c by
      simp only [Lsq]; ring]
    exact (le_div_iff₀ hc_pos).mpr (by linarith)
  have hnorm : ‖F y - F x‖ ≤ L * ‖y - x‖ := by
    have hrhs_nn : 0 ≤ L * ‖y - x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hrhs_sq : (L * ‖y - x‖) ^ 2 = Lsq * ‖y - x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLsq_nn]
    nlinarith [norm_nonneg (F y - F x)]
  rw [dist_eq_norm] at hy ⊢
  have hy_lt : ‖y - x‖ < ε / (L + 1) := lt_of_lt_of_le hy (min_le_right _ _)
  have hL1 : 0 < L + 1 := by positivity
  have hmul : L * ‖y - x‖ ≤ (L + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
  have hfin : (L + 1) * ‖y - x‖ < ε := by
    have := (lt_div_iff₀ hL1).mp hy_lt
    linarith
  linarith

/-- Minty-to-Stampacchia nonnegativity of the restricted gap at any GMVI solution
(`main.tex:600`): if $\mathbf{u}^*$ solves `(P)` for a continuous operator
$\mathbf{F}$ and a proper convex functional $g$, then $\mathrm{Gap}(\mathbf{w}; \mathbf{u}^*)
\ge 0$ for every $\mathbf{w} \in \mathrm{dom}(g)$. -/
theorem gmviGap_nonneg_of_isGMVISolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {g : E → EReal} {uStar w : E}
    (hsol : IsGMVISolution F g uStar) (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hF : Continuous F) (hw : g w ≠ ⊤) :
    0 ≤ gmviGap F g w uStar := by
  obtain ⟨huStar, hdom⟩ := (isGMVISolution_iff_dom hprop).mp hsol
  have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ⟪F ((1 - t) • uStar + t • w), w - uStar⟫_ℝ + (g w).toReal - (g uStar).toReal := by
    intro t ht
    set u_t := (1 - t) • uStar + t • w
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hgu_le : g u_t ≤
        (((1 - t) * (g uStar).toReal + t * (g w).toReal : ℝ) : EReal) :=
      TauCeti.le_coe_of_convex_epigraph hconv huStar hw h1t ht.1.le (sub_add_cancel 1 t)
    have hu_t_top : g u_t ≠ ⊤ := fun htop ↦ by
      rw [htop] at hgu_le; exact not_le_of_gt (EReal.coe_lt_top _) hgu_le
    have hgu_real : (g u_t).toReal ≤ (1 - t) * (g uStar).toReal + t * (g w).toReal := by
      rw [← EReal.coe_toReal hu_t_top (hprop.ne_bot u_t), EReal.coe_le_coe_iff] at hgu_le
      exact hgu_le
    have hminty := hdom u_t hu_t_top
    have hdiff : u_t - uStar = t • (w - uStar) := by simp only [u_t]; module
    rw [hdiff, real_inner_smul_right] at hminty
    have hmul : 0 ≤ t * (⟪F u_t, w - uStar⟫_ℝ + (g w).toReal - (g uStar).toReal) := by linarith
    exact nonneg_of_mul_nonneg_right hmul ht.1
  have hlim_u : Tendsto (fun t : ℝ ↦ (1 - t) • uStar + t • w) (𝓝[>] (0 : ℝ)) (𝓝 uStar) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • uStar + t • w) := by fun_prop
    have h1 : Tendsto (fun t : ℝ ↦ (1 - t) • uStar + t • w) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 - (0 : ℝ)) • uStar + (0 : ℝ) • w)) := hcont.continuousWithinAt
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1
  have hlim : Tendsto
      (fun t : ℝ ↦ ⟪F ((1 - t) • uStar + t • w), w - uStar⟫_ℝ + (g w).toReal - (g uStar).toReal)
      (𝓝[>] (0 : ℝ))
      (𝓝 (⟪F uStar, w - uStar⟫_ℝ + (g w).toReal - (g uStar).toReal)) :=
    ((hF.continuousAt.tendsto.comp hlim_u).inner tendsto_const_nhds).add_const _ |>.sub_const _
  rw [gmviGap_def]
  exact ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hle_t)

/-! ### Ergodic Average Domain Preservation and Merit-to-Gap Bound -/

/-- Domain preservation and Jensen's inequality for the weighted ergodic average iterate
$\hat{\mathbf{u}}_K$ (Fact 2.7, `main.tex:753-768`). -/
theorem ergodicAvg_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → EReal} {K : ℕ} {θ a : ℕ → ℝ} {uSeq : ℕ → E}
    (hK : 1 ≤ K)
    (ha : ∀ k ∈ Finset.Icc 1 K, 0 < a k)
    (hθ : ∀ k ∈ Finset.Icc 1 K, 0 < θ k)
    (huSeq : ∀ k ∈ Finset.Icc 1 K, g (uSeq k) ≠ ⊤)
    (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) :
    g (ergodicAvg K θ a uSeq) ≠ ⊤ ∧
      (g (ergodicAvg K θ a uSeq)).toReal ≤
        (∑ k ∈ Finset.Icc 1 K, (θ k * a k) * (g (uSeq k)).toReal) /
          (∑ k ∈ Finset.Icc 1 K, θ k * a k) := by
  set S := ∑ k ∈ Finset.Icc 1 K, θ k * a k
  have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k hk ↦ mul_pos (hθ k hk) (ha k hk)) ⟨1, h1_mem⟩
  let w : ℕ → ℝ := fun k ↦ (θ k * a k) / S
  have hw_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k := fun k hk ↦
    div_nonneg (mul_pos (hθ k hk) (ha k hk)).le hS_pos.le
  have hw_sum : ∑ k ∈ Finset.Icc 1 K, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have havg_eq : ergodicAvg K θ a uSeq = ∑ k ∈ Finset.Icc 1 K, w k • uSeq k := by
    rw [ergodicAvg_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [w, S, div_eq_inv_mul]
  have hdom_conv : Convex ℝ {x : E | g x ≠ ⊤} := TauCeti.convex_setOf_ne_top hconv
  have havg_dom : g (ergodicAvg K θ a uSeq) ≠ ⊤ := by
    rw [havg_eq]
    exact hdom_conv.sum_mem hw_nn hw_sum huSeq
  refine ⟨havg_dom, ?_⟩
  have hconv_toReal : ConvexOn ℝ {x : E | g x ≠ ⊤} (fun x ↦ (g x).toReal) :=
    TauCeti.convexOn_toReal hconv hprop.ne_bot
  have hjensen := hconv_toReal.map_sum_le hw_nn hw_sum huSeq
  rw [← havg_eq] at hjensen
  simpa only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using hjensen

/-- Merit-to-gap bound for the weighted ergodic average iterate: for any monotone operator
$\mathbf{F}$ and proper convex regularizer $g$,
$\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}) \le
\frac{\sum_{k=1}^K \theta_k h_k(\mathbf{u})}{\sum_{k=1}^K \theta_k a_k}$. -/
theorem gmviGap_ergodicAvg_le_merit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {g : E → EReal} {K : ℕ} {θ a : ℕ → ℝ} {uSeq : ℕ → E} {u : E}
    (hK : 1 ≤ K)
    (ha : ∀ k ∈ Finset.Icc 1 K, 0 < a k)
    (hθ : ∀ k ∈ Finset.Icc 1 K, 0 < θ k)
    (huSeq : ∀ k ∈ Finset.Icc 1 K, g (uSeq k) ≠ ⊤)
    (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) :
    gmviGap F g (ergodicAvg K θ a uSeq) u ≤
      (∑ k ∈ Finset.Icc 1 K, θ k * meritFunc F g (a k) (uSeq k) u) /
        (∑ k ∈ Finset.Icc 1 K, θ k * a k) := by
  set S := ∑ k ∈ Finset.Icc 1 K, θ k * a k
  have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k hk ↦ mul_pos (hθ k hk) (ha k hk)) ⟨1, h1_mem⟩
  have hjen := (ergodicAvg_ne_top hK ha hθ huSeq hprop hconv).2
  have hlin :
      ⟪F u, ergodicAvg K θ a uSeq - u⟫_ℝ =
        (∑ k ∈ Finset.Icc 1 K, (θ k * a k) * ⟪F u, uSeq k - u⟫_ℝ) / S := by
    have hu_eq : u = S⁻¹ • ∑ k ∈ Finset.Icc 1 K, (θ k * a k) • u := by
      rw [← Finset.sum_smul, inv_smul_smul₀ hS_pos.ne']
    have hdiff : ergodicAvg K θ a uSeq - u =
        S⁻¹ • ∑ k ∈ Finset.Icc 1 K, (θ k * a k) • (uSeq k - u) := by
      rw [ergodicAvg_def]
      conv_lhs => rhs; rw [hu_eq]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hdiff, real_inner_smul_right, inner_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
  have hgu_eq : (g u).toReal = (∑ k ∈ Finset.Icc 1 K, (θ k * a k) * (g u).toReal) / S := by
    rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hS_pos.ne']
  have hstep1 :
      gmviGap F g (ergodicAvg K θ a uSeq) u ≤
        (∑ k ∈ Finset.Icc 1 K,
          (θ k * a k) * (⟪F u, uSeq k - u⟫_ℝ + (g (uSeq k)).toReal - (g u).toReal)) / S := by
    rw [gmviGap_def, hlin]
    have hcombine :
        (∑ k ∈ Finset.Icc 1 K, (θ k * a k) * ⟪F u, uSeq k - u⟫_ℝ) / S +
          (∑ k ∈ Finset.Icc 1 K, (θ k * a k) * (g (uSeq k)).toReal) / S - (g u).toReal =
          (∑ k ∈ Finset.Icc 1 K,
            (θ k * a k) * (⟪F u, uSeq k - u⟫_ℝ + (g (uSeq k)).toReal - (g u).toReal)) / S := by
      conv_lhs => rhs; rw [hgu_eq]
      rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  refine hstep1.trans (div_le_div_of_nonneg_right ?_ hS_pos.le)
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hmk := hmono (uSeq k) (Set.mem_univ _) u (Set.mem_univ _)
  rw [inner_sub_left] at hmk
  have hwa : 0 ≤ θ k * a k := (mul_pos (hθ k hk) (ha k hk)).le
  rw [meritFunc_def]
  have hlin_k :
      (θ k * a k) * (⟪F u, uSeq k - u⟫_ℝ + (g (uSeq k)).toReal - (g u).toReal) ≤
        (θ k * a k) * (⟪F (uSeq k), uSeq k - u⟫_ℝ + (g (uSeq k)).toReal - (g u).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) hwa
  linarith

/-- Ergodic restricted-gap bound from an upper bound $\varepsilon$ on the normalized weighted
average of individual merit values: if $\frac{\sum_{k=1}^K \theta_k h_k(\mathbf{u})}{\sum_{k=1}^K
\theta_k a_k} \le \varepsilon$, then $\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u})$ is bounded by
that average and hence by $\varepsilon$. -/
theorem gmviGap_ergodicAvg_le_of_merit_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {g : E → EReal} {K : ℕ} {θ a : ℕ → ℝ} {uSeq : ℕ → E}
    {u : E} {ε : ℝ}
    (hK : 1 ≤ K)
    (ha : ∀ k ∈ Finset.Icc 1 K, 0 < a k)
    (hθ : ∀ k ∈ Finset.Icc 1 K, 0 < θ k)
    (huSeq : ∀ k ∈ Finset.Icc 1 K, g (uSeq k) ≠ ⊤)
    (hprop : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hε : (∑ k ∈ Finset.Icc 1 K, θ k * meritFunc F g (a k) (uSeq k) u) /
      (∑ k ∈ Finset.Icc 1 K, θ k * a k) ≤ ε) :
    gmviGap F g (ergodicAvg K θ a uSeq) u ≤
        (∑ k ∈ Finset.Icc 1 K, θ k * meritFunc F g (a k) (uSeq k) u) /
          (∑ k ∈ Finset.Icc 1 K, θ k * a k) ∧
      (∑ k ∈ Finset.Icc 1 K, θ k * meritFunc F g (a k) (uSeq k) u) /
        (∑ k ∈ Finset.Icc 1 K, θ k * a k) ≤ ε :=
  ⟨gmviGap_ergodicAvg_le_merit hK ha hθ huSeq hprop hconv hmono, hε⟩

end Papers.arxiv_2603_29128
