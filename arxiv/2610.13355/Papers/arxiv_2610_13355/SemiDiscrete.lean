module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.ContinuousModel
public import Papers.arxiv_2610_13355.DiscreteGrid
public import Papers.arxiv_2610_13355.KernelBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Auxiliary Bounds and Discrete Kernel $L^1$ Error Estimates

Formalizes the auxiliary bond-stretch, direction, damage, and constitutive scalar estimates
(Lemma 3.10) and discrete kernel $L^1$ approximation bounds (Lemma 3.12 and Appendix Lemma A.2)
from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free
Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage Criterion*
(`arXiv:2610.13355`), verified under standard Lean axioms. Proposition 3.13, Lemma 3.14, and
Theorem 3.15 are formalized in `SemiDiscreteConv.lean`.

## Main declarations

- `Papers.arxiv_2610_13355.embedOpC0Hist`, `Papers.arxiv_2610_13355.embedOpC0Hist_apply`,
  `Papers.arxiv_2610_13355.norm_embedOpC0Hist`: continuous lift of $\mathcal{K}_\kappa$ to
  $C^0([-T, 0], \cdot)$.
- `Papers.arxiv_2610_13355.abs_discrStretch_sub_bondStretch_le`,
  `Papers.arxiv_2610_13355.norm_bondDir_sub_discrDir_le`,
  `Papers.arxiv_2610_13355.abs_damageFunc_jointHistStretch_sub_le_of_bounds`,
  `Papers.arxiv_2610_13355.abs_min_jointHistStretch_sub_discr_le`,
  `Papers.arxiv_2610_13355.abs_damageFunc_jointHistStretch_sub_discr_le`,
  `Papers.arxiv_2610_13355.abs_forceScalar_bondStretch_sub_discr_le`: two-bond semi-discrete
  auxiliary estimates (Lemma 3.10).
- `Papers.arxiv_2610_13355.discrWeightErrConst`, `Papers.arxiv_2610_13355.discrWeightErr`,
  `Papers.arxiv_2610_13355.sum_setIntegral_abs_kernel_sub_le`,
  `Papers.arxiv_2610_13355.weightedDiscrWeightErrConst`,
  `Papers.arxiv_2610_13355.weightedDiscrWeightErr`,
  `Papers.arxiv_2610_13355.sum_setIntegral_abs_weightedKernel_sub_le`: discrete kernel $L^1$
  error estimates (Lemma 3.12 and Lemma A.2).

## Source correspondence

- Auxiliary bounds and discrete kernel $L^1$ error (`\label{lemm:auxbnd}`,
  `\label{lemm:discrweighterrbnd}`): Section 3.2 (`cnt/semidiscr.tex`, lines 233–383).
- Discrete kernel $L^1$ error with partial area weights (`\label{lemm:alt39weights}`):
  Appendix A (`cnt/append_proofSect3.tex`, lines 22–35).
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Auxiliary Bounds (Lemma 3.10) -/

section AuxBounds

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ_meas : MeasurableSet Ω}
  {hΩ_bdd : Bornology.IsBounded Ω} {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}

private theorem gridElem_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) : gridElem Ω κ o i ⊆ Ω :=
  gridElem_def Ω κ o i ▸ Set.inter_subset_left

private theorem gridElem_subset_gridCube (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) : gridElem Ω κ o i ⊆ gridCube κ o i :=
  gridElem_def Ω κ o i ▸ Set.inter_subset_right

private theorem ae_mem_gridElem (hΩ_meas : MeasurableSet Ω) (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), x ∈ gridElem Ω κ o i.1 :=
  ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1)

private theorem ae_embedOp_eq_and_mem (hΩ_meas : MeasurableSet Ω)
    (u : SpatialLp d Ω) (u_vec : DiscrSpace hΩ_bdd hκ o) (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      x ∈ gridElem Ω κ o i.1 ∧
        ‖(embedOp hΩ_meas hΩ_bdd hκ o u_vec :
            EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x - u x‖ ≤
          ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ ∧
        (embedOp hΩ_meas hΩ_bdd hκ o u_vec :
            EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x = u_vec i := by
  have hr : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o i.1) le_rfl
  filter_upwards [ae_mem_gridElem hΩ_meas i,
    MeasureTheory.ae_mono hr (Lp.coeFn_sub (embedOp hΩ_meas hΩ_bdd hκ o u_vec) u),
    MeasureTheory.ae_mono hr (Lp.ae_norm_le_norm_top (embedOp hΩ_meas hΩ_bdd hκ o u_vec - u)),
    embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o u_vec i] with x hmem hx hn heq
  exact ⟨hmem, (by simpa [Pi.sub_apply] using hx :
    ((embedOp hΩ_meas hΩ_bdd hκ o u_vec - u : SpatialLp d Ω) : _ → _) x = _) ▸ hn, heq⟩

private theorem norm_ptw_sub_le_embed
    {u : SpatialLp d Ω} {u_vec : DiscrSpace hΩ_bdd hκ o} {i : ActiveIndex hΩ_bdd hκ o}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx_norm : ‖(embedOp hΩ_meas hΩ_bdd hκ o u_vec :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x - u x‖ ≤
      ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖)
    (hx_eq : (embedOp hΩ_meas hΩ_bdd hκ o u_vec :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x = u_vec i) :
    ‖u_vec i - (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x‖ ≤
      ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ := by
  simpa [hx_eq] using hx_norm

private theorem gridCenter_sub_ne_zero {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j) :
    gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hne (Subtype.ext <| by
    by_contra hij
    have hge := norm_gridCenter_ge_of_ne hκ o (Ne.symm hij)
    have h0 : ‖gridCenter κ o i.1 - gridCenter κ o j.1‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith)

private theorem ne_of_mem_gridElem {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1)
    (hx' : x' ∈ gridElem Ω κ o j.1) : x' ≠ x := fun h ↦
  Set.disjoint_left.mp
    (pairwise_disjoint_gridElem Ω hκ o fun hij ↦ hne (Subtype.ext hij)) hx (h ▸ hx')

/-- Continuous lift of $\mathcal{K}_\kappa$ to memory trajectories
$C^0([-T, 0], (\mathbb{R}^d)^{I^\kappa}) \to C^0([-T, 0], L^\infty(\Omega)^d)$. -/
noncomputable def embedOpC0Hist (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o) →L[ℝ]
      C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (⟨embedOp hΩ_meas hΩ_bdd hκ o, (embedOp hΩ_meas hΩ_bdd hκ o).continuous⟩ :
          C(DiscrSpace hΩ_bdd hκ o, SpatialLp d Ω)).comp u
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      exact fun t ↦ by simpa [norm_embedOp] using ContinuousMap.norm_coe_le_norm u t

/-- Pointwise evaluation of `embedOpC0Hist`. -/
@[simp]
theorem embedOpC0Hist_apply (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (-T) (0 : ℝ)) :
    embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u t = embedOp hΩ_meas hΩ_bdd hκ o (u t) := by rfl

/-- The memory-history lift `embedOpC0Hist` preserves the $C^0$ norm identically. -/
@[simp]
theorem norm_embedOpC0Hist (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u‖ = ‖u‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t ↦ by
      simpa [norm_embedOp] using ContinuousMap.norm_coe_le_norm u t)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
      simpa [norm_embedOp] using
        ContinuousMap.norm_coe_le_norm (embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u) t)

private theorem norm_discr_sub_cont_du_le {u : SpatialLp d Ω} {u_vec : DiscrSpace hΩ_bdd hκ o}
    {i j : ActiveIndex hΩ_bdd hκ o} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : ‖(embedOp hΩ_meas hΩ_bdd hκ o u_vec : _ → _) x - u x‖ ≤
      ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖)
    (hx_eq : (embedOp hΩ_meas hΩ_bdd hκ o u_vec : _ → _) x = u_vec i)
    (hx' : ‖(embedOp hΩ_meas hΩ_bdd hκ o u_vec : _ → _) x' - u x'‖ ≤
      ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖)
    (hx'_eq : (embedOp hΩ_meas hΩ_bdd hκ o u_vec : _ → _) x' = u_vec j) :
    ‖(u_vec j - u_vec i) - (u x' - u x)‖ ≤ 2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ := by
  rw [show (u_vec j - u_vec i) - (u x' - u x) = (u_vec j - u x') - (u_vec i - u x) by abel]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_ptw_sub_le_embed hx' hx'_eq, norm_ptw_sub_le_embed hx hx_eq])

/-- Simultaneous two-sided bounds on the difference between discrete and continuous bond stretches
$|\mathcal{S}^{ij}(\vec{u}) - \mathcal{S}(u, x', x)|$. -/
theorem abs_discrStretch_sub_bondStretch_le (hΩ_meas : MeasurableSet Ω)
    (u : SpatialLp d Ω) (u_vec : DiscrSpace hΩ_bdd hκ o) {i j : ActiveIndex hΩ_bdd hκ o}
    (hne : i ≠ j) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |discrStretch u_vec i j - bondStretch u x' x| ≤
          Real.sqrt d / ‖x' - x‖ *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              (discrStretch u_vec i j + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) ∧
        |discrStretch u_vec i j - bondStretch u x' x| ≤
          Real.sqrt d / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              (bondStretch u x' x + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  have hdx_d := gridCenter_sub_ne_zero hne
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec i] with x ⟨hx, hxn, hxe⟩
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec j] with x' ⟨hx', hx'n, hx'e⟩
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr (ne_of_mem_gridElem hne hx hx')
  have hdu := norm_discr_sub_cont_du_le hxn hxe hx'n hx'e
  have h1 := abs_vecStretch_sub_le (du₁ := u_vec j - u_vec i) (du₂ := u x' - u x) hdx_d hdx_c
  rw [← discrStretch_def, ← bondStretch_def,
    show (gridCenter κ o j.1 - gridCenter κ o i.1) - (x' - x) =
      gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x by abel] at h1
  have h2 := abs_vecStretch_sub_le (du₁ := u x' - u x) (du₂ := u_vec j - u_vec i) hdx_c hdx_d
  have hgeom2 : WithLp.ofLp ((x' - x) - (gridCenter κ o j.1 - gridCenter κ o i.1)) =
      -WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x) := by ext m; simp; ring
  rw [abs_sub_comm, ← bondStretch_def, ← discrStretch_def, norm_sub_rev (u x' - u x), hgeom2,
    norm_neg] at h2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl) (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl) (by positivity))⟩

/-- Deformed bond unit-direction error bound $\|e(u, x', x) - e^{ij}(\vec{u})\|_\infty$ for
non-degenerate bonds. -/
theorem norm_bondDir_sub_discrDir_le [NeZero d] (hΩ_meas : MeasurableSet Ω)
    (u : SpatialLp d Ω) (u_vec : DiscrSpace hΩ_bdd hκ o) {i j : ActiveIndex hΩ_bdd hκ o}
    (hne : i ≠ j)
    (hnd_disc : WithLp.toLp 2 (u_vec j - u_vec i) +
      (gridCenter κ o j.1 - gridCenter κ o i.1) ≠ 0) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      WithLp.toLp 2 (u x' - u x) + (x' - x) ≠ 0 →
        ‖bondDir u x' x - discrDir u_vec i j‖ ≤
          2 * Real.sqrt d / ((bondStretch u x' x + 1) * ‖x' - x‖) *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              ‖WithLp.ofLp (x - gridCenter κ o i.1 - x' + gridCenter κ o j.1)‖) := by
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec i] with x ⟨hx, hxn, hxe⟩
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec j] with x' ⟨hx', hx'n, hx'e⟩ hnd_cont
  have hne_pt := ne_of_mem_gridElem hne hx hx'
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr hne_pt
  have hdu := norm_sub_rev (u_vec j - u_vec i) (u x' - u x) ▸
    norm_discr_sub_cont_du_le hxn hxe hx'n hx'e
  have hbst : 0 ≤ bondStretch u x' x + 1 := by linarith [neg_one_le_bondStretch u hne_pt]
  have hdir := norm_vecDir_sub_le hdx_c hnd_cont hnd_disc
  rw [← bondDir_def, ← discrDir_def, ← bondStretch_def,
    show (x' - x) - (gridCenter κ o j.1 - gridCenter κ o i.1) =
      -(x - gridCenter κ o i.1 - x' + gridCenter κ o j.1) by abel,
    WithLp.ofLp_neg, norm_neg] at hdir
  exact hdir.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl) (by positivity))

private theorem ae_jointRepPtw_slice_discr_le {T : ℝ} (hΩ_meas : MeasurableSet Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (v : DiscrSpace hΩ_bdd hκ o)
    {i : ActiveIndex hΩ_bdd hκ o} {J : Set ℝ} (hJ_meas : MeasurableSet J) (E : ℝ)
    (hJ_bound : ∀ s ∈ J, ∃ hs : s ∈ Set.Icc (-T) (0 : ℝ),
      ‖embedOp hΩ_meas hΩ_bdd hκ o v - u ⟨s, hs⟩‖ ≤ E) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      ∀ᵐ s ∂(μTime T).restrict J, ‖jointRepPtw T u (s, x) - v i‖ ≤ E := by
  have hr_i : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o i.1) le_rfl
  have hB_meas :
      MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖jointRepPtw T u p - v i‖ ≤ E} :=
    measurableSet_le
      ((jointRepPtw T u).stronglyMeasurable.sub stronglyMeasurable_const).norm.measurable
      measurable_const
  have hall : ∀ᵐ p ∂(((μTime T).restrict J).prod (volume.restrict (gridElem Ω κ o i.1))),
      ‖jointRepPtw T u p - v i‖ ≤ E := by
    rw [Measure.ae_prod_iff_ae_ae hB_meas]
    filter_upwards [ae_restrict_mem hJ_meas] with s hsJ
    obtain ⟨hs, hsnorm⟩ := hJ_bound s hsJ
    filter_upwards [MeasureTheory.ae_mono hr_i (jointRepPtw_slice_ae T u ⟨s, hs⟩),
      ae_embedOp_eq_and_mem hΩ_meas (u ⟨s, hs⟩) v i] with x hptw ⟨_, hxn, hxe⟩
    change ‖jointRepPtw T u (s, x) - v i‖ ≤ E
    rw [hptw, norm_sub_rev]
    exact (norm_ptw_sub_le_embed hxn hxe).trans hsnorm
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)

private theorem ae_ae_jointRepCLM_eq_jointRepPtw_local (T : ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ y ∂volume.restrict Ω, ∀ᵐ s ∂μTime T,
      (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y) =
        jointRepPtw T u (s, y) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (jointRepCLM_ae_eq_jointRepPtw T u))

private theorem min_essSup_le_of_ae_min_le {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {C M : ℝ}
    (hlo : ∀ᵐ s ∂μTime T, -1 ≤ g s) (hmin : ∀ᵐ s ∂μTime T, min (g s) M ≤ C) :
    min (essSup g (μTime T)) M ≤ C := by
  have := neZero_μTime hT
  have : (ae (μTime T)).NeBot := ae_neBot.mpr (NeZero.ne _)
  by_cases hMC : M ≤ C
  · exact (min_le_right _ _).trans hMC
  · refine (min_le_left _ _).trans (essSup_le_of_ae_le _ (hmin.mono fun s hs ↦ ?_)
      (isCoboundedUnder_le_of_eventually_le (ae (μTime T)) hlo))
    by_cases hgs : g s ≤ M
    · rwa [min_eq_left hgs] at hs
    · exact absurd (min_eq_right (le_of_not_ge hgs) ▸ hs) hMC

private theorem jointHistStretch_ptw_bounds {T : ℝ}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x)
    (hx : ∀ᵐ s ∂μTime T, (jointRepCLM T d Ω u : _ → _) (s, x) = jointRepPtw T u (s, x))
    (hx' : ∀ᵐ s ∂μTime T, (jointRepCLM T d Ω u : _ → _) (s, x') = jointRepPtw T u (s, x')) :
    jointHistStretch u x' x =
        essSup (fun s : ℝ ↦ bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) (μTime T) ∧
      (∀ᵐ s ∂μTime T, -1 ≤ bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) ∧
      (∀ᵐ s ∂μTime T, bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x ≤
        2 * Real.sqrt d / ‖x' - x‖ * ‖u‖) := by
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr hne
  have hjoint : jointHistStretch u x' x =
      essSup (fun s : ℝ ↦ bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) (μTime T) := by
    rw [jointHistStretch_def]
    exact essSup_congr_ae ((hx'.and hx).mono fun s hs ↦ by
      dsimp only; rw [bondStretch_def, bondStretch_def, hs.1, hs.2])
  refine ⟨hjoint, Eventually.of_forall fun _ ↦ neg_one_le_bondStretch _ hne,
    Eventually.of_forall fun s ↦ ?_⟩
  have h := abs_vecStretch_sub_le (du₁ := 0)
    (du₂ := jointRepPtw T u (s, x') - jointRepPtw T u (s, x)) hdx_c hdx_c
  rw [vecStretch_zero_left hdx_c, zero_sub, abs_neg, sub_self, WithLp.ofLp_zero, norm_zero,
    mul_zero, add_zero, zero_sub, norm_neg] at h
  rw [bondStretch_def]
  refine (le_abs_self _).trans (h.trans ?_)
  calc Real.sqrt d / ‖x' - x‖ * ‖jointRepPtw T u (s, x') - jointRepPtw T u (s, x)‖
      ≤ Real.sqrt d / ‖x' - x‖ * (2 * ‖u‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by
          linarith [norm_jointRepPtw_apply_le T u (s, x'), norm_jointRepPtw_apply_le T u (s, x)]))
        (by positivity)
    _ = 2 * Real.sqrt d / ‖x' - x‖ * ‖u‖ := by ring

private theorem min_discrStretch_step {x x' : EuclideanSpace ℝ (Fin d)}
    {i j : ActiveIndex hΩ_bdd hκ o} (hdx_d : gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0)
    (hdx_c : x' - x ≠ 0) (M : ℝ) (hM : -1 ≤ M) (v₀ : DiscrSpace hΩ_bdd hκ o) (E : ℝ)
    {u_x u_x' : Fin d → ℝ} (hxi : ‖v₀ i - u_x‖ ≤ E) (hxj : ‖v₀ j - u_x'‖ ≤ E) :
    |min (vecStretch (u_x' - u_x) (x' - x)) M - min (discrStretch v₀ i j) M| ≤
      (Real.sqrt d / ‖x' - x‖) * (2 * E + (M + 2) *
        ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  have hdu : ‖(v₀ j - v₀ i) - (u_x' - u_x)‖ ≤ 2 * E := by
    rw [show (v₀ j - v₀ i) - (u_x' - u_x) = (v₀ j - u_x') - (v₀ i - u_x) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 := abs_min_vecStretch_sub_le (du₁ := v₀ j - v₀ i) (du₂ := u_x' - u_x) hdx_d hdx_c hM
  rw [← discrStretch_def, show (gridCenter κ o j.1 - gridCenter κ o i.1) - (x' - x) =
    gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x by abel, abs_sub_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl) (by positivity))

/-- General damage-function error bound between `jointHistStretch u x' x` and a finite
supremum $S_{\mathrm{disc}} = \sup_{k \in K} \mathcal{S}^{ij}(v_k)$ whenever the embedded discrete
states $v_k$ approximate $u$ within error $E$ on positive-measure slices covering $[-T, 0]$. -/
theorem abs_damageFunc_jointHistStretch_sub_le_of_bounds {T : ℝ} (hT : 0 < T)
    (hΩ_meas : MeasurableSet Ω) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j)
    {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (v : ι → DiscrSpace hΩ_bdd hκ o) (E : ℝ)
    (hcover : ∀ s : Set.Icc (-T) (0 : ℝ), ∃ k ∈ K,
      ‖embedOp hΩ_meas hΩ_bdd hκ o (v k) - u s‖ ≤ E)
    (hpos : ∀ k ∈ K, ∃ J : Set ℝ, J ⊆ Set.Icc (-T) (0 : ℝ) ∧ MeasurableSet J ∧
      μTime T J ≠ 0 ∧ ∀ s ∈ J, ∃ hs : s ∈ Set.Icc (-T) (0 : ℝ),
        ‖embedOp hΩ_meas hΩ_bdd hκ o (v k) - u ⟨s, hs⟩‖ ≤ E) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |damageFunc th (jointHistStretch u x' x) -
          damageFunc th (sSup ((fun k ↦ discrStretch (v k) i j) '' (K : Set ι)))| ≤
        (Real.sqrt d * constitutiveLipConst th / ‖x' - x‖) *
          (2 * E + (th.sPos1 + 2) *
            ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  let S_disc := sSup ((fun k ↦ discrStretch (v k) i j) '' (K : Set ι))
  have hdx_d := gridCenter_sub_ne_zero hne
  obtain ⟨k_max, hk_max_mem, hk_max⟩ :=
    Finset.exists_max_image K (fun k ↦ discrStretch (v k) i j) hK
  have hS_eq : S_disc = discrStretch (v k_max) i j :=
    le_antisymm
      (csSup_le ⟨_, ⟨k_max, Finset.mem_coe.mpr hk_max_mem, rfl⟩⟩
        (by rintro _ ⟨k, hk, rfl⟩; exact hk_max k hk))
      (le_csSup (K.finite_toSet.image _).bddAbove ⟨k_max, Finset.mem_coe.mpr hk_max_mem, rfl⟩)
  obtain ⟨J₀, _, hJ₀_meas, hJ₀_ne, hJ₀_bd⟩ := hpos k_max hk_max_mem
  have hr_i : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o i.1) le_rfl
  have hr_j : volume.restrict (gridElem Ω κ o j.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o j.1) le_rfl
  have hjoint_all := ae_ae_jointRepCLM_eq_jointRepPtw_local T u
  let Ak (k : ι) : Set ℝ :=
    Subtype.val '' {s : Set.Icc (-T) (0 : ℝ) | ‖embedOp hΩ_meas hΩ_bdd hκ o (v k) - u s‖ ≤ E}
  have hAk_meas (k : ι) : MeasurableSet (Ak k) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      (isClosed_le (continuous_const.sub u.continuous).norm continuous_const).measurableSet
  have hAk_bd (k : ι) : ∀ s ∈ Ak k, ∃ hs : s ∈ Set.Icc (-T) (0 : ℝ),
      ‖embedOp hΩ_meas hΩ_bdd hκ o (v k) - u ⟨s, hs⟩‖ ≤ E := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
  have hae_i_all : ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      ∀ k ∈ (K : Set ι), ∀ᵐ s ∂(μTime T).restrict (Ak k),
        ‖jointRepPtw T u (s, x) - v k i‖ ≤ E :=
    (ae_ball_iff K.countable_toSet).mpr fun k _ ↦
      ae_jointRepPtw_slice_discr_le hΩ_meas u (v k) (hAk_meas k) E (hAk_bd k)
  have hae_j_all : ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      ∀ k ∈ (K : Set ι), ∀ᵐ s ∂(μTime T).restrict (Ak k),
        ‖jointRepPtw T u (s, x') - v k j‖ ≤ E :=
    (ae_ball_iff K.countable_toSet).mpr fun k _ ↦
      ae_jointRepPtw_slice_discr_le hΩ_meas u (v k) (hAk_meas k) E (hAk_bd k)
  filter_upwards [ae_mem_gridElem hΩ_meas i, MeasureTheory.ae_mono hr_i hjoint_all, hae_i_all,
    ae_jointRepPtw_slice_discr_le (i := i) hΩ_meas u (v k_max) hJ₀_meas E hJ₀_bd]
    with x hx hptw_x hi_K hi_J₀
  filter_upwards [ae_mem_gridElem hΩ_meas j, MeasureTheory.ae_mono hr_j hjoint_all, hae_j_all,
    ae_jointRepPtw_slice_discr_le (i := j) hΩ_meas u (v k_max) hJ₀_meas E hJ₀_bd]
    with x' hx' hptw_x' hj_K hj_J₀
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr (ne_of_mem_gridElem hne hx hx')
  obtain ⟨hjoint_eq, hlo, hhi⟩ :=
    jointHistStretch_ptw_bounds u (ne_of_mem_gridElem hne hx hx') hptw_x hptw_x'
  let err := (Real.sqrt d / ‖x' - x‖) *
    (2 * E + (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖)
  have hmem_Icc : ∀ᵐ s ∂μTime T, s ∈ Set.Icc (-T) (0 : ℝ) :=
    μTime_def T ▸ ae_restrict_mem measurableSet_Icc
  have h_ae_upper : ∀ᵐ s ∂μTime T,
      min (bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) th.sPos1 ≤
        min S_disc th.sPos1 + err := by
    have h_ae_k : ∀ k ∈ (K : Set ι), ∀ᵐ s ∂μTime T, s ∈ Ak k →
        ‖jointRepPtw T u (s, x) - v k i‖ ≤ E ∧ ‖jointRepPtw T u (s, x') - v k j‖ ≤ E :=
      fun k hk ↦
        have hm1 : MeasurableSet {s : ℝ | ‖jointRepPtw T u (s, x) - v k i‖ ≤ E} :=
          measurableSet_le (((jointRepPtw T u).stronglyMeasurable.comp_measurable
            (measurable_id.prodMk measurable_const)).sub
            stronglyMeasurable_const).norm.measurable measurable_const
        have hm2 : MeasurableSet {s : ℝ | ‖jointRepPtw T u (s, x') - v k j‖ ≤ E} :=
          measurableSet_le (((jointRepPtw T u).stronglyMeasurable.comp_measurable
            (measurable_id.prodMk measurable_const)).sub
            stronglyMeasurable_const).norm.measurable measurable_const
        ((ae_restrict_iff hm1).mp (hi_K k hk)).and ((ae_restrict_iff hm2).mp (hj_K k hk))
          |>.mono fun s ⟨h1, h2⟩ hs ↦ ⟨h1 hs, h2 hs⟩
    filter_upwards [hmem_Icc, (ae_ball_iff K.countable_toSet).mpr h_ae_k] with s hsIcc hsall
    obtain ⟨k, hkK, hk_err⟩ := hcover ⟨s, hsIcc⟩
    obtain ⟨hxi, hxj⟩ := hsall k (Finset.mem_coe.mpr hkK) ⟨⟨s, hsIcc⟩, hk_err, rfl⟩
    have hdiff := min_discrStretch_step hdx_d hdx_c th.sPos1 th.neg_one_lt_sPos1.le (v k) E
      (norm_sub_rev (v k i) _ ▸ hxi) (norm_sub_rev (v k j) _ ▸ hxj)
    have hk_le_S : discrStretch (v k) i j ≤ S_disc :=
      le_csSup (K.finite_toSet.image _).bddAbove ⟨k, Finset.mem_coe.mpr hkK, rfl⟩
    rw [← bondStretch_def (fun y ↦ jointRepPtw T u (s, y)) x' x] at hdiff
    linarith [(abs_sub_le_iff.mp hdiff).1, min_le_min_right th.sPos1 hk_le_S]
  have h_upper : min (jointHistStretch u x' x) th.sPos1 ≤ min S_disc th.sPos1 + err := by
    rw [hjoint_eq]; exact min_essSup_le_of_ae_min_le hT hlo h_ae_upper
  have h_lower : min S_disc th.sPos1 ≤ min (jointHistStretch u x' x) th.sPos1 + err := by
    have hae_J₀ := hi_J₀.and (hj_J₀.and (MeasureTheory.ae_mono
      (Measure.restrict_le_self (μ := μTime T) (s := J₀))
      (ae_le_essSup ⟨_, eventually_map.mpr hhi⟩)))
    have hne_J₀ : ((μTime T).restrict J₀) Set.univ ≠ 0 := by
      simpa [Measure.restrict_apply_univ] using hJ₀_ne
    obtain ⟨s, hxi, hxj, hs_le⟩ : ∃ s, ‖jointRepPtw T u (s, x) - v k_max i‖ ≤ E ∧
        ‖jointRepPtw T u (s, x') - v k_max j‖ ≤ E ∧
        bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x ≤
          essSup (fun s' : ℝ ↦ bondStretch (fun y ↦ jointRepPtw T u (s', y)) x' x) (μTime T) := by
      by_contra hnone; push Not at hnone
      exact hne_J₀ (measure_mono_null (fun s _ ↦ by simpa [not_and] using hnone s)
        (ae_iff.mp hae_J₀))
    have hdiff := min_discrStretch_step hdx_d hdx_c th.sPos1 th.neg_one_lt_sPos1.le (v k_max) E
      (norm_sub_rev (v k_max i) _ ▸ hxi) (norm_sub_rev (v k_max j) _ ▸ hxj)
    rw [← bondStretch_def (fun y ↦ jointRepPtw T u (s, y)) x' x] at hdiff
    rw [hS_eq, hjoint_eq]
    linarith [(abs_sub_le_iff.mp hdiff).2, min_le_min_right th.sPos1 hs_le]
  rw [← damageFunc_min_sPos1 th (jointHistStretch u x' x), ← damageFunc_min_sPos1 th S_disc]
  have h_min_diff : |min (jointHistStretch u x' x) th.sPos1 - min S_disc th.sPos1| ≤ err :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact (abs_damageFunc_sub_le th _ _).trans
    ((mul_le_mul_of_nonneg_left h_min_diff (constitutiveLipConst_pos th).le).trans_eq (by
      dsimp [err]; ring))

private noncomputable def discrPiecewiseRestrCLM (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    DiscrSpace hΩ_bdd hκ o →L[ℝ] LinftyPtw Ω (Fin d → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨fun x : Ω ↦ discrPiecewise w x.1,
          by
            rw [show (fun x : Ω ↦ discrPiecewise w x.1) = ∑ i : ActiveIndex hΩ_bdd hκ o,
                ((Subtype.val : Ω → EuclideanSpace ℝ (Fin d)) ⁻¹'
                  gridElem Ω κ o i.1).indicator (fun _ ↦ w i) by
              funext x; rw [discrPiecewise_def, Finset.sum_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hx : x.1 ∈ gridElem Ω κ o i.1 <;> simp [hx]]
            exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
              stronglyMeasurable_const.indicator
                ((measurableSet_gridElem hΩ_meas κ o i.1).preimage measurable_subtype_coe),
          ⟨‖w‖₊, by
            rintro _ ⟨x, rfl⟩
            dsimp only
            by_cases hex : ∃ i : ActiveIndex hΩ_bdd hκ o, x.1 ∈ gridElem Ω κ o i.1
            · obtain ⟨i, hi⟩ := hex; rw [discrPiecewise_of_mem w hi]
              exact NNReal.coe_le_coe.mp (norm_le_pi_norm w i)
            · push Not at hex
              rw [discrPiecewise_of_notMem w hex, nnNorm_zero]
              exact zero_le⟩⟩
      map_add' := fun u v ↦ LinftyPtw.ext fun x ↦ by
        change discrPiecewise (u + v) x.1 = discrPiecewise u x.1 + discrPiecewise v x.1
        rw [discrPiecewise_def, discrPiecewise_def, discrPiecewise_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.add_apply]
          exact congrFun
            (Set.indicator_add' (gridElem Ω κ o i.1) (fun _ ↦ u i) (fun _ ↦ v i)) x.1
      map_smul' := fun c u ↦ LinftyPtw.ext fun x ↦ by
        change discrPiecewise (c • u) x.1 = (RingHom.id ℝ) c • discrPiecewise u x.1
        rw [RingHom.id_apply, discrPiecewise_def, discrPiecewise_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.smul_apply]
          exact Set.indicator_const_smul_apply (gridElem Ω κ o i.1) c (fun _ ↦ u i) x.1 }
    1 fun u ↦ by
      rw [one_mul]; refine LinftyPtw.norm_le (norm_nonneg u) fun x ↦ ?_
      change ‖discrPiecewise u x.1‖ ≤ ‖u‖
      by_cases hex : ∃ i : ActiveIndex hΩ_bdd hκ o, x.1 ∈ gridElem Ω κ o i.1
      · obtain ⟨i, hi⟩ := hex
        exact (congrArg norm (discrPiecewise_of_mem u hi)).trans_le (norm_le_pi_norm u i)
      · push Not at hex
        rw [discrPiecewise_of_notMem u hex, norm_zero]
        exact norm_nonneg u

/-- Truncated historical stretch difference bound
$|\min(\mathrm{jointHistStretch}\,\mathbf{u}\,x'\,x, S^+_1) -
\min(\mathrm{discrSupStretch}\,\vec{\mathbf{u}}\,i\,j, S^+_1)|$ for continuous trajectories. -/
theorem abs_min_jointHistStretch_sub_discr_le {T : ℝ} (hT : 0 < T)
    (hΩ_meas : MeasurableSet Ω) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o))
    {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |min (jointHistStretch u x' x) th.sPos1 -
          min (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1| ≤
        (Real.sqrt d / ‖x' - x‖) *
          (2 * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
            (th.sPos1 + 2) *
              ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  let v := embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec
  let K0 := discrPiecewiseRestrCLM hΩ_meas hΩ_bdd hκ o
  let u_ptw : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)) :=
    (⟨K0, K0.continuous⟩ : C(_, _)).comp u_vec
  have hv_eq : v = (⟨LinftyPtw.iotaRestrictCLM hΩ_meas volume,
      (LinftyPtw.iotaRestrictCLM hΩ_meas volume).continuous⟩ :
        C(LinftyPtw Ω (Fin d → ℝ), SpatialLp d Ω)).comp u_ptw := by
    ext s; dsimp [v, u_ptw, K0]
    refine (embedOp_ae_eq hΩ_meas hΩ_bdd hκ o (u_vec s)).trans ?_
    filter_upwards [LinftyPtw.iotaRestrictCLM_ae_mem_eq hΩ_meas volume (K0 (u_vec s)),
      ae_restrict_mem hΩ_meas] with x hx hmem
    exact (discrPiecewise_def (u_vec s) x).symm.trans (hx hmem).symm
  have hr_i : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o i.1) le_rfl
  have hr_j : volume.restrict (gridElem Ω κ o j.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_subset Ω κ o j.1) le_rfl
  have huv_ptw : ∀ᵐ y ∂volume.restrict Ω, ∀ᵐ s ∂μTime T,
      ‖jointRepPtw T u (s, y) - jointRepPtw T v (s, y)‖ ≤ ‖v - u‖ := by
    have h1 := ((jointRepCLM_ae_eq_jointRepPtw T u).sub
      (jointRepCLM_ae_eq_jointRepPtw T v)).symm.trans
      ((Lp.coeFn_sub (jointRepCLM T d Ω u) (jointRepCLM T d Ω v)).symm.trans
        ((map_sub (jointRepCLM T d Ω) u v) ▸ jointRepCLM_ae_eq_jointRepPtw T (u - v)))
    refine (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h1)).mono fun y hy ↦
      hy.mono fun s hs ↦ ?_
    change jointRepPtw T u (s, y) - jointRepPtw T v (s, y) = jointRepPtw T (u - v) (s, y) at hs
    exact hs ▸ (norm_jointRepPtw_apply_le T (u - v) (s, y)).trans_eq (norm_sub_rev u v)
  have h1_all := abs_min_jointHistStretch_sub_le hT u v th.neg_one_lt_sPos1.le
  have h2_all := jointHistStretch_of_continuous_ptw hT hΩ_meas u_ptw hv_eq
  filter_upwards [ae_mem_gridElem hΩ_meas i, MeasureTheory.ae_mono hr_i h1_all,
    MeasureTheory.ae_mono hr_i h2_all, MeasureTheory.ae_mono hr_i huv_ptw]
    with x hx h1x h2x hux
  filter_upwards [ae_mem_gridElem hΩ_meas j, MeasureTheory.ae_mono hr_j h1x,
    MeasureTheory.ae_mono hr_j h2x, MeasureTheory.ae_mono hr_j huv_ptw]
    with x' hx' h1x' h2x' hux'
  have hne_pt : x' ≠ x := ne_of_mem_gridElem hne hx hx'
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr hne_pt
  have hdx_d := gridCenter_sub_ne_zero hne
  have hpart1 : |min (jointHistStretch u x' x) th.sPos1 -
      min (jointHistStretch v x' x) th.sPos1| ≤ (Real.sqrt d / ‖x' - x‖) * (2 * ‖v - u‖) := by
    have := neZero_μTime hT
    have : (ae (μTime T)).NeBot := ae_neBot.mpr (NeZero.ne _)
    refine (h1x' hne_pt).1.trans (essSup_le_of_ae_le _ ?_
      (isCoboundedUnder_le_of_eventually_le (ae (μTime T)) (Eventually.of_forall fun _ ↦
        abs_nonneg _)))
    filter_upwards [hux, hux'] with s hs hs'
    have hdu : ‖(jointRepPtw T u (s, x') - jointRepPtw T u (s, x)) -
        (jointRepPtw T v (s, x') - jointRepPtw T v (s, x))‖ ≤ 2 * ‖v - u‖ := by
      rw [show (jointRepPtw T u (s, x') - jointRepPtw T u (s, x)) -
          (jointRepPtw T v (s, x') - jointRepPtw T v (s, x)) =
          (jointRepPtw T u (s, x') - jointRepPtw T v (s, x')) -
            (jointRepPtw T u (s, x) - jointRepPtw T v (s, x)) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hm := abs_min_vecStretch_sub_le
      (du₁ := jointRepPtw T u (s, x') - jointRepPtw T u (s, x))
      (du₂ := jointRepPtw T v (s, x') - jointRepPtw T v (s, x))
      hdx_c hdx_c th.neg_one_lt_sPos1.le
    rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero,
      ← bondStretch_def (fun y ↦ jointRepPtw T u (s, y)) x' x,
      ← bondStretch_def (fun y ↦ jointRepPtw T v (s, y)) x' x] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hdu (by positivity))
  have hpart2 : |min (jointHistStretch v x' x) th.sPos1 -
      min (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1| ≤
      (Real.sqrt d / ‖x' - x‖) * ((th.sPos1 + 2) *
        ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
    rw [h2x' hne_pt, discrSupStretch_def]
    simp_rw [LinftyPtw.ofContinuousMapCLM_apply]
    let f : Set.Icc (-T) (0 : ℝ) → ℝ := fun s ↦
      bondStretch (LinftyPtw.extZeroCLM hΩ_meas (u_ptw s)) x' x
    let g : Set.Icc (-T) (0 : ℝ) → ℝ := fun s ↦ discrStretch (u_vec s) i j
    let B := (Real.sqrt d / ‖x' - x‖) * ((th.sPos1 + 2) *
      ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖)
    have hf_pt : ∀ s, |min (f s) th.sPos1 - min (g s) th.sPos1| ≤ B := fun s ↦ by
      have hfx : LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x = u_vec s i := by
        rw [LinftyPtw.extZeroCLM_apply_of_mem hΩ_meas _ (gridElem_subset _ _ _ _ hx)]
        exact discrPiecewise_of_mem (u_vec s) hx
      have hfx' : LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x' = u_vec s j := by
        rw [LinftyPtw.extZeroCLM_apply_of_mem hΩ_meas _ (gridElem_subset _ _ _ _ hx')]
        exact discrPiecewise_of_mem (u_vec s) hx'
      have hf_eq : f s = vecStretch (u_vec s j - u_vec s i) (x' - x) := by
        dsimp [f]; rw [bondStretch_def, hfx, hfx']
      have hm := abs_min_vecStretch_sub_le (du₁ := u_vec s j - u_vec s i)
        (du₂ := u_vec s j - u_vec s i) hdx_d hdx_c th.neg_one_lt_sPos1.le
      rw [sub_self, norm_zero, zero_add, show (gridCenter κ o j.1 - gridCenter κ o i.1) -
        (x' - x) = gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x by abel] at hm
      rw [hf_eq, show g s = discrStretch (u_vec s) i j from rfl, discrStretch_def, abs_sub_comm]
      exact hm
    let s₀ : Set.Icc (-T) (0 : ℝ) := ⟨0, neg_nonpos.mpr hT.le, le_rfl⟩
    have hf_bdd : BddAbove (Set.range f) := ⟨Real.sqrt d / ‖x' - x‖ * (2 * ‖u_ptw‖), by
      rintro _ ⟨s, rfl⟩; dsimp [f]
      have h := abs_vecStretch_sub_le (du₁ := 0)
        (du₂ := LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x' -
          LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x) hdx_c hdx_c
      rw [vecStretch_zero_left hdx_c, zero_sub, abs_neg, sub_self, WithLp.ofLp_zero, norm_zero,
        mul_zero, add_zero, zero_sub, norm_neg, ← bondStretch_def] at h
      have h1 : ‖LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x'‖ ≤ ‖u_ptw‖ :=
        (LinftyPtw.norm_apply_le _ x').trans <|
          (LinftyPtw.norm_extZeroCLM hΩ_meas (u_ptw s)).le.trans (u_ptw.norm_coe_le_norm s)
      have h2 : ‖LinftyPtw.extZeroCLM hΩ_meas (u_ptw s) x‖ ≤ ‖u_ptw‖ :=
        (LinftyPtw.norm_apply_le _ x).trans <|
          (LinftyPtw.norm_extZeroCLM hΩ_meas (u_ptw s)).le.trans (u_ptw.norm_coe_le_norm s)
      exact ((le_abs_self _).trans h).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity))⟩
    have hg_bdd : BddAbove (Set.range g) := by
      simpa only [g, LinftyPtw.ofContinuousMapCLM_apply] using
        bddAbove_range_discrStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j
    have hone : ∀ (p q : Set.Icc (-T) (0 : ℝ) → ℝ), BddAbove (Set.range p) →
        BddAbove (Set.range q) →
        (∀ s, min (p s) th.sPos1 ≤ min (q s) th.sPos1 + B) →
        min (sSup (Set.range p)) th.sPos1 ≤ min (sSup (Set.range q)) th.sPos1 + B :=
      fun p q hp hq hpq ↦ by
        by_contra hlt; push Not at hlt
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_csSup_iff hp ⟨_, ⟨s₀, rfl⟩⟩).mp
          (hlt.trans_le (min_le_left _ _))
        have hqs : min (q s) th.sPos1 ≤ min (sSup (Set.range q)) th.sPos1 :=
          min_le_min_right _ (le_csSup hq ⟨s, rfl⟩)
        have hps : min (sSup (Set.range q)) th.sPos1 + B < min (p s) th.sPos1 :=
          lt_min hs (hlt.trans_le (min_le_right _ _))
        linarith [hpq s]
    change |min (sSup (Set.range f)) th.sPos1 - min (sSup (Set.range g)) th.sPos1| ≤ B
    exact abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (hone f g hf_bdd hg_bdd fun s ↦ by
          linarith [(abs_sub_le_iff.mp (hf_pt s)).1]),
       sub_le_iff_le_add'.mpr (hone g f hg_bdd hf_bdd fun s ↦ by
          linarith [(abs_sub_le_iff.mp (hf_pt s)).2])⟩
  calc |min (jointHistStretch u x' x) th.sPos1 -
          min (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1|
      ≤ |min (jointHistStretch u x' x) th.sPos1 - min (jointHistStretch v x' x) th.sPos1| +
          |min (jointHistStretch v x' x) th.sPos1 -
            min (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1| :=
        abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hpart1 hpart2).trans_eq (by ring)

/-- Historical damage-function error bound
$|\mu(\mathrm{jointHistStretch}\,\mathbf{u}\,x'\,x) -
\mu(\sup_{-T \le s \le 0} \mathcal{S}^{ij}(\vec{\mathbf{u}}(s)))|$ for continuous trajectories. -/
theorem abs_damageFunc_jointHistStretch_sub_discr_le {T : ℝ} (hT : 0 < T)
    (hΩ_meas : MeasurableSet Ω) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o))
    {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |damageFunc th (jointHistStretch u x' x) -
          damageFunc th (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)| ≤
        ((Real.sqrt d + 1) * (Real.sqrt d * constitutiveLipConst th / ‖x' - x‖)) *
          (2 * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
            (th.sPos1 + 2) *
              ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  filter_upwards [abs_min_jointHistStretch_sub_discr_le hT hΩ_meas th u u_vec hne] with x hmx
  filter_upwards [hmx] with x' hm
  rw [← damageFunc_min_sPos1 th (jointHistStretch u x' x),
    ← damageFunc_min_sPos1 th (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)]
  have h1 := (abs_damageFunc_sub_le th _ _).trans
    (mul_le_mul_of_nonneg_left hm (constitutiveLipConst_pos th).le)
  have hnn : 0 ≤ constitutiveLipConst th * ((Real.sqrt d / ‖x' - x‖) *
      (2 * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
        (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖)) := by
    have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos; positivity
  exact h1.trans ((le_mul_of_one_le_left hnn
    (show (1 : ℝ) ≤ Real.sqrt d + 1 by linarith [Real.sqrt_nonneg d])).trans_eq (by ring))

/-- Relaxed force-scalar difference bound
$|g(\mathcal{S}(u, x', x)) - g(\mathcal{S}^{ij}(\vec{u}))|$ with both the $\|x' - x\|_2^{-1}$
and $\|x_j - x_i\|_2^{-1}$ branches and the unified $(\sqrt{d} + 1)/\|x' - x\|_2$ bound. -/
theorem abs_forceScalar_bondStretch_sub_discr_le (hΩ_meas : MeasurableSet Ω)
    (th : StretchThresholds) (u : SpatialLp d Ω) (u_vec : DiscrSpace hΩ_bdd hκ o)
    {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |forceScalar th (bondStretch u x' x) - forceScalar th (discrStretch u_vec i j)| ≤
          constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              (th.sPos1 + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) ∧
        |forceScalar th (bondStretch u x' x) - forceScalar th (discrStretch u_vec i j)| ≤
          constitutiveLipConst th * (Real.sqrt d / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              (th.sPos1 + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) ∧
        |forceScalar th (bondStretch u x' x) - forceScalar th (discrStretch u_vec i j)| ≤
          constitutiveLipConst th * Real.sqrt d * (Real.sqrt d + 1) / ‖x' - x‖ *
            (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
              (th.sPos1 + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  have hdx_d := gridCenter_sub_ne_zero hne
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec i] with x ⟨hx, hxn, hxe⟩
  filter_upwards [ae_embedOp_eq_and_mem hΩ_meas u u_vec j] with x' ⟨hx', hx'n, hx'e⟩
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr (ne_of_mem_gridElem hne hx hx')
  have hdu := norm_sub_rev (u_vec j - u_vec i) (u x' - u x) ▸
    norm_discr_sub_cont_du_le hxn hxe hx'n hx'e
  have hgeom : (x' - x) - (gridCenter κ o j.1 - gridCenter κ o i.1) =
      -(gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x) := by abel
  have hb1 : |forceScalar th (bondStretch u x' x) - forceScalar th (discrStretch u_vec i j)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
        (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
          (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
    have h1 := abs_forceScalar_vecStretch_sub_le_left th
      (du₁ := u x' - u x) (du₂ := u_vec j - u_vec i) hdx_c hdx_d
    rw [← bondStretch_def, ← discrStretch_def, hgeom, WithLp.ofLp_neg, norm_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl)
      (mul_nonneg (constitutiveLipConst_pos th).le (by positivity)))
  have hb2 : |forceScalar th (bondStretch u x' x) - forceScalar th (discrStretch u_vec i j)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) *
        (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
          (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
    have h2 := abs_forceScalar_vecStretch_sub_le th
      (du₁ := u x' - u x) (du₂ := u_vec j - u_vec i) hdx_c hdx_d
    rw [← bondStretch_def, ← discrStretch_def, hgeom, WithLp.ofLp_neg, norm_neg] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (add_le_add hdu le_rfl)
      (mul_nonneg (constitutiveLipConst_pos th).le (by positivity)))
  have hle_nn : 0 ≤ constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
      (2 * ‖embedOp hΩ_meas hΩ_bdd hκ o u_vec - u‖ +
        (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
    have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos; positivity
  exact ⟨hb1, hb2, hb1.trans ((le_mul_of_one_le_left hle_nn
    (show (1 : ℝ) ≤ Real.sqrt d + 1 by linarith [Real.sqrt_nonneg d])).trans_eq (by ring))⟩

end AuxBounds

/-! ### 2. Discrete Kernel $L^1$ Error Bounds (Lemma 3.12 and Lemma A.2) -/

section WeightErrBounds

/-- Constant $C_{\mathrm{wt}}$ in the discrete kernel $L^1$ error bound
$D_\kappa = C_{\mathrm{wt}} \kappa$. -/
noncomputable def discrWeightErrConst (d : ℕ) (ω : ℝ → ℝ) : ℝ :=
  ((3 * (2 : ℝ) ^ (d - 1) + 2) * kernelConstL d ω + 3 * discrKernelBound d ω) * Real.sqrt d

/-- Explicit formula for `discrWeightErrConst`. -/
theorem discrWeightErrConst_def (d : ℕ) (ω : ℝ → ℝ) : discrWeightErrConst d ω =
    ((3 * (2 : ℝ) ^ (d - 1) + 2) * kernelConstL d ω + 3 * discrKernelBound d ω) *
      Real.sqrt d := by rfl

/-- Discrete kernel $L^1$ approximation error bound $D_\kappa = C_{\mathrm{wt}} \kappa$. -/
noncomputable def discrWeightErr (d : ℕ) (ω : ℝ → ℝ) (κ : ℝ) : ℝ :=
  discrWeightErrConst d ω * κ

/-- Explicit formula for `discrWeightErr`. -/
theorem discrWeightErr_def (d : ℕ) (ω : ℝ → ℝ) (κ : ℝ) :
    discrWeightErr d ω κ = discrWeightErrConst d ω * κ := by rfl

/-- Non-negativity of `discrWeightErrConst d ω` for any integrable kernel $\omega$. -/
theorem discrWeightErrConst_nonneg (d : ℕ) {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω) :
    0 ≤ discrWeightErrConst d ω := by
  have := kernelConstL_nonneg hω; have := discrKernelBound_nonneg d hω
  rw [discrWeightErrConst_def]; positivity

/-- Non-negativity of `discrWeightErr d ω κ` when $\kappa \ge 0$. -/
theorem discrWeightErr_nonneg (d : ℕ) {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω) {κ : ℝ}
    (hκ : 0 ≤ κ) : 0 ≤ discrWeightErr d ω κ :=
  mul_nonneg (discrWeightErrConst_nonneg d hω) hκ

/-- Convergence $D_\kappa \to 0$ as $\kappa \to 0^+$ (and along any sequence $\kappa_n \to 0$). -/
theorem tendsto_discrWeightErr (d : ℕ) (ω : ℝ → ℝ) :
    Tendsto (discrWeightErr d ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [show discrWeightErr d ω = fun κ ↦ discrWeightErrConst d ω * κ from
    funext (discrWeightErr_def d ω)]
  have ht : Tendsto (fun κ : ℝ ↦ discrWeightErrConst d ω * κ) (nhds 0)
      (nhds (discrWeightErrConst d ω * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Linear asymptotic rate $D_\kappa = O(\kappa)$ as $\kappa \to 0^+$. -/
theorem isBigO_discrWeightErr (d : ℕ) (ω : ℝ → ℝ) :
    discrWeightErr d ω =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [show discrWeightErr d ω = fun κ ↦ discrWeightErrConst d ω * id κ from
    funext (discrWeightErr_def d ω)]
  exact (isBigO_refl id _).const_mul_left (discrWeightErrConst d ω)

private theorem abs_dist_gridCenter_sub_dist_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ : ℝ} (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i j : Fin d → ℤ}
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i)
    (hx' : x' ∈ gridElem Ω κ o j) :
    |‖gridCenter κ o j - gridCenter κ o i‖ - ‖x' - x‖| ≤ Real.sqrt d * κ := by
  calc |‖gridCenter κ o j - gridCenter κ o i‖ - ‖x' - x‖|
      ≤ ‖(gridCenter κ o j - gridCenter κ o i) - (x' - x)‖ := abs_norm_sub_norm_le _ _
    _ = ‖WithLp.toLp 2 (WithLp.ofLp (gridCenter κ o j - gridCenter κ o i - x' + x))‖ := by
        congr 1; ext m; simp; ring
    _ ≤ Real.sqrt d * ‖WithLp.ofLp (gridCenter κ o j - gridCenter κ o i - x' + x)‖ :=
        norm_toLp_le _
    _ ≤ Real.sqrt d * κ :=
        mul_le_mul_of_nonneg_left (norm_ofLp_gridCenter_sub_le hκ
          (gridElem_subset_gridCube Ω κ o i hx) (gridElem_subset_gridCube Ω κ o j hx'))
          (Real.sqrt_nonneg d)

private theorem integrableOn_preimage_sub_right' {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hf : IntegrableOn f S)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun x' ↦ f (x' - x)) ((fun x' ↦ x' - x) ⁻¹' S) := by
  rw [← integrable_indicator_iff (hS.preimage (measurable_sub_const x)),
    show ((fun x' ↦ x' - x) ⁻¹' S).indicator (fun x' ↦ f (x' - x)) =
      fun x' ↦ (S.indicator f) (x' - x) by ext x'; by_cases hx' : x' - x ∈ S <;> simp [hx']]
  simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-x)).integrable_comp_emb
      (MeasurableEquiv.addRight (-x)).measurableEmbedding
      (g := S.indicator f)).mpr ((integrable_indicator_iff hS).mpr hf)

private theorem setIntegral_preimage_sub_right' {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ x' in (fun x' ↦ x' - x) ⁻¹' S, f (x' - x)) = ∫ ζ in S, f ζ := by
  rw [← integral_indicator (hS.preimage (measurable_sub_const x)), ← integral_indicator hS,
    show ((fun x' ↦ x' - x) ⁻¹' S).indicator (fun x' ↦ f (x' - x)) =
      fun x' ↦ (S.indicator f) (x' - x) by ext x'; by_cases hx' : x' - x ∈ S <;> simp [hx']]
  simpa only [MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
    (measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (-x)).integral_comp'
      (f := MeasurableEquiv.addRight (-x)) (S.indicator f)

/-- $L^1$ approximation bound for the radial kernel evaluated at discrete cell centers,
holding for every $d \ge 2$, monotone kernel $\omega$, mesh $\kappa > 0$, cell $i$, and
$x \in \Omega_i$. -/
theorem sum_setIntegral_abs_kernel_sub_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
        |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖| ≤
      discrWeightErr d ω κ := by
  have : NeZero d := ⟨by omega⟩
  set s := Real.sqrt d * κ
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr (by positivity)) hκ
  set Ext : Set (EuclideanSpace ℝ (Fin d)) := {x' | 2 * s ≤ ‖x' - x‖}
  set Int : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x (2 * s)
  have hExt_meas : MeasurableSet Ext :=
    measurableSet_Ici.preimage
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hshell_int : IntegrableOn (fun x' ↦ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) Ext :=
    integrableOn_preimage_sub_right' (measurableSet_Ici.preimage continuous_norm.measurable)
      (integrableOn_shell_kernel_sub hd hω hs_pos) x
  have hball_int := integrableOn_ball_center_kernel hω.toIsKernelIntegrable x (2 * s)
  have hInt_compl : Intᶜ = Ext := by ext x'; simp [Int, Ext, Metric.mem_ball, dist_eq_norm]
  have h_split : ∀ j ∈ Finset.univ.erase i,
      (∫ x' in gridElem Ω κ o j.1,
        |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|) ≤
      (∫ x' in gridElem Ω κ o j.1 ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) +
        ((∫ x' in gridElem Ω κ o j.1 ∩ Int, ω ‖x' - x‖) +
          (2 * s) * ∫ x' in gridElem Ω κ o j.1,
            ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) := fun j hj ↦ by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hOj_meas := measurableSet_gridElem hΩ_meas κ o j.1
    set l := ‖gridCenter κ o j.1 - gridCenter κ o i.1‖
    have hl_pos : 0 < l :=
      hκ.trans_le (norm_gridCenter_ge_of_ne hκ o (fun h ↦ hne (Subtype.ext h.symm)))
    have hωl_nn := hω.nonneg l hl_pos
    have hfg_meas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ |ω l - ω ‖x' - x‖|) :=
      continuous_abs.measurable.comp (measurable_const.sub
        (hω.measurable.comp
          (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))
    have hExt_pt : ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1 ∩ Ext),
        |ω l - ω ‖x' - x‖| ≤ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s) := by
      filter_upwards [ae_restrict_mem (hOj_meas.inter hExt_meas)] with x' ⟨hx', hxExt⟩
      exact hω.abs_sub_le_shell hs_pos hxExt (abs_dist_gridCenter_sub_dist_le hκ hx hx')
    have hfg_Ext : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω κ o j.1 ∩ Ext) :=
      (hshell_int.mono_set Set.inter_subset_right).mono' hfg_meas.aestronglyMeasurable.restrict
        (hExt_pt.mono fun _ h ↦ by rwa [Real.norm_eq_abs, abs_abs])
    have hdiv_int : IntegrableOn (fun x' ↦ (2 * s) * (ω l / ‖x' - x‖))
        (gridElem Ω κ o j.1 ∩ Int) :=
      IntegrableOn.congr_fun
        (((integrableOn_ball_inv_norm hd x (2 * s)).mono_set
          Set.inter_subset_right).const_mul (ω l) |>.const_mul (2 * s))
        (fun x' _ ↦ by simp only [div_eq_mul_inv, mul_assoc]) (hOj_meas.inter measurableSet_ball)
    have hinv_full : IntegrableOn (fun x' ↦ (2 * s) * (ω l / ‖x' - x‖))
        (gridElem Ω κ o j.1) := by
      have hsub : gridElem Ω κ o j.1 ⊆ Metric.ball x (Real.sqrt d * κ + l + 1) := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_subset_gridCube _ _ _ _ hx)
          (gridElem_subset_gridCube _ _ _ _ hy)]
      exact IntegrableOn.congr_fun
        (((integrableOn_ball_inv_norm hd x (Real.sqrt d * κ + l + 1)).mono_set hsub).const_mul
          (ω l) |>.const_mul (2 * s))
        (fun x' _ ↦ by simp only [div_eq_mul_inv, mul_assoc]) hOj_meas
    have hInt_pt : ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1 ∩ Int),
        |ω l - ω ‖x' - x‖| ≤ ω ‖x' - x‖ + (2 * s) * (ω l / ‖x' - x‖) := by
      filter_upwards [ae_restrict_mem (hOj_meas.inter measurableSet_ball)] with x' ⟨hx', hxInt⟩
      have hx_ne : x' ≠ x := ne_of_mem_gridElem hne.symm hx hx'
      have hdist_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
      have hdist_lt : ‖x' - x‖ < 2 * s := by
        simpa [Int, Metric.mem_ball, dist_eq_norm] using hxInt
      have hωr_nn := hω.nonneg _ hdist_pos
      have hωl_le : ω l ≤ (2 * s) * (ω l / ‖x' - x‖) :=
        calc ω l = (‖x' - x‖ / ‖x' - x‖) * ω l := by rw [div_self hdist_pos.ne', one_mul]
          _ ≤ (2 * s / ‖x' - x‖) * ω l :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist_lt.le hdist_pos.le)
                hωl_nn
          _ = (2 * s) * (ω l / ‖x' - x‖) := by ring
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hωl_nn, abs_of_nonneg hωr_nn]; linarith)
    have hfg_Int : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω κ o j.1 ∩ Int) :=
      ((hball_int.mono_set Set.inter_subset_right).add hdiv_int).mono'
        hfg_meas.aestronglyMeasurable.restrict
        (hInt_pt.mono fun x' h ↦ by simpa [Real.norm_eq_abs, abs_abs] using h)
    have hInt_sdiff : gridElem Ω κ o j.1 \ Int = gridElem Ω κ o j.1 ∩ Ext := by
      rw [Set.sdiff_eq, hInt_compl]
    have hfg_full : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω κ o j.1) := by
      rw [← Set.inter_union_sdiff (gridElem Ω κ o j.1) Int, hInt_sdiff]
      exact hfg_Int.union hfg_Ext
    have hsplit_j :=
      (integral_inter_add_sdiff (s := gridElem Ω κ o j.1) (t := Int)
        measurableSet_ball hfg_full).symm
    rw [hInt_sdiff] at hsplit_j
    have hExt_le := integral_mono_ae hfg_Ext (hshell_int.mono_set Set.inter_subset_right) hExt_pt
    have h1 :=
      (integral_mono_ae hfg_Int ((hball_int.mono_set Set.inter_subset_right).add hdiv_int)
        hInt_pt).trans_eq
        (integral_add (hball_int.mono_set Set.inter_subset_right) hdiv_int)
    have h2 : (∫ x' in gridElem Ω κ o j.1 ∩ Int, (2 * s) * (ω l / ‖x' - x‖)) ≤
        (2 * s) * ∫ x' in gridElem Ω κ o j.1, ω l / ‖x' - x‖ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_set hinv_full
        (Eventually.of_forall fun _ ↦
          mul_nonneg (by positivity) (div_nonneg hωl_nn (norm_nonneg _)))
        Set.inter_subset_left.eventuallySubset
    linarith
  have hsum_Ext : (∑ j ∈ Finset.univ.erase i,
      ∫ x' in gridElem Ω κ o j.1 ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) ≤
      3 * (2 : ℝ) ^ (d - 1) * s * kernelConstL d ω := by
    rw [sum_erase_activeIndex hΩ_bdd hκ o i (fun j ↦
        ∫ x' in gridElem Ω κ o j ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)),
      ← integral_biUnion_finset _
        (fun j _ ↦ (measurableSet_gridElem hΩ_meas κ o j).inter hExt_meas)
        (fun j _ k _ hjk ↦ (pairwise_disjoint_gridElem Ω hκ o hjk).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun _ _ ↦ hshell_int.mono_set Set.inter_subset_right)]
    refine (setIntegral_mono_set hshell_int (by
      filter_upwards [ae_restrict_mem hExt_meas] with x' hxExt
      have hxExt' : 2 * s ≤ ‖x' - x‖ := hxExt
      exact sub_nonneg.mpr (hω.antitoneOn (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith)) (by linarith)))
      (Eventually.of_forall (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))).trans ?_
    have hpre_Ext : (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' {ζ | 2 * s ≤ ‖ζ‖} = Ext :=
      rfl
    have hset_eq : (∫ x' in Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) =
        ∫ ζ in {ζ : EuclideanSpace ℝ (Fin d) | 2 * s ≤ ‖ζ‖}, ω (‖ζ‖ - s) - ω (‖ζ‖ + s) := by
      rw [← hpre_Ext]
      exact setIntegral_preimage_sub_right' (fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))
        (measurableSet_Ici.preimage continuous_norm.measurable) x
    rw [hset_eq]
    exact setIntegral_shell_kernel_sub_le hd hω hs_pos
  have hsum_Int : (∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1 ∩ Int, ω ‖x' - x‖) ≤
      2 * s * kernelConstL d ω := by
    rw [sum_erase_activeIndex hΩ_bdd hκ o i (fun j ↦ ∫ x' in gridElem Ω κ o j ∩ Int, ω ‖x' - x‖),
      ← integral_biUnion_finset _
        (fun j _ ↦ (measurableSet_gridElem hΩ_meas κ o j).inter measurableSet_ball)
        (fun j _ k _ hjk ↦ (pairwise_disjoint_gridElem Ω hκ o hjk).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun _ _ ↦ hball_int.mono_set Set.inter_subset_right)]
    exact (setIntegral_mono_set hball_int (by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ x' ∂volume, x' ≠ x)] with
        x' hx'
      exact hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx')))
      (Eventually.of_forall (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))).trans
      (setIntegral_ball_center_kernel_le hω.toIsKernelIntegrable x (by positivity))
  have hsum_div := (sum_setIntegral_kernel_div_norm_le hω hΩ_meas hΩ_bdd hκ o i hx).2
  calc ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|
      ≤ (∑ j ∈ Finset.univ.erase i,
          ∫ x' in gridElem Ω κ o j.1 ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) +
        ((∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1 ∩ Int, ω ‖x' - x‖) +
          (2 * s) * ∑ j ∈ Finset.univ.erase i,
            ∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) :=
        (Finset.sum_le_sum h_split).trans_eq
          (by simp only [Finset.sum_add_distrib, Finset.mul_sum])
    _ ≤ 3 * (2 : ℝ) ^ (d - 1) * s * kernelConstL d ω +
        (2 * s * kernelConstL d ω + (2 * s) * discrKernelBound d ω) :=
        add_le_add hsum_Ext
          (add_le_add hsum_Int (mul_le_mul_of_nonneg_left hsum_div (by positivity)))
    _ ≤ discrWeightErr d ω κ := by
        have hdb := discrKernelBound_nonneg d hω.toIsKernelIntegrable
        rw [discrWeightErr_def, discrWeightErrConst_def]; dsimp [s]
        nlinarith [mul_nonneg (Real.sqrt_nonneg d) hκ.le, hdb]

/-- Constant $C_{\mathrm{wt}}^{\mathrm{quad}}$ in the partial-area-weighted discrete kernel $L^1$
error bound. -/
noncomputable def weightedDiscrWeightErrConst (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : ℝ :=
  discrWeightErrConst d ω +
    ω (δ / 2) * (2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
      Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.sqrt d)

/-- Explicit formula for `weightedDiscrWeightErrConst`. -/
theorem weightedDiscrWeightErrConst_def (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) :
    weightedDiscrWeightErrConst d δ ω =
      discrWeightErrConst d ω +
        ω (δ / 2) * (2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
          Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.sqrt d) := by
  rfl

/-- Partial-area-weighted discrete kernel $L^1$ error bound $D_\kappa^{\mathrm{quad}}$. -/
noncomputable def weightedDiscrWeightErr (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) (κ : ℝ) : ℝ :=
  weightedDiscrWeightErrConst d δ ω * κ

/-- Explicit formula for `weightedDiscrWeightErr`. -/
theorem weightedDiscrWeightErr_def (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) (κ : ℝ) :
    weightedDiscrWeightErr d δ ω κ = weightedDiscrWeightErrConst d δ ω * κ := by rfl

/-- Non-negativity of `weightedDiscrWeightErrConst` for any convergent kernel. -/
theorem weightedDiscrWeightErrConst_nonneg (d : ℕ) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) : 0 ≤ weightedDiscrWeightErrConst d δ ω := by
  rw [weightedDiscrWeightErrConst_def]
  have := discrWeightErrConst_nonneg d hω.toIsKernelIntegrable
  have := hω.nonneg _ (half_pos hω.delta_pos); have := hω.delta_pos
  have : 0 ≤ Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_nonneg
  positivity

/-- Non-negativity of `weightedDiscrWeightErr` when $\kappa \ge 0$. -/
theorem weightedDiscrWeightErr_nonneg (d : ℕ) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ weightedDiscrWeightErr d δ ω κ :=
  mul_nonneg (weightedDiscrWeightErrConst_nonneg d hω) hκ

/-- Convergence $D_\kappa^{\mathrm{quad}} \to 0$ as $\kappa \to 0^+$. -/
theorem tendsto_weightedDiscrWeightErr (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) :
    Tendsto (weightedDiscrWeightErr d δ ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [show weightedDiscrWeightErr d δ ω = fun κ ↦ weightedDiscrWeightErrConst d δ ω * κ from
    funext (weightedDiscrWeightErr_def d δ ω)]
  have ht : Tendsto (fun κ : ℝ ↦ weightedDiscrWeightErrConst d δ ω * κ) (nhds 0)
      (nhds (weightedDiscrWeightErrConst d δ ω * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Linear asymptotic rate $D_\kappa^{\mathrm{quad}} = O(\kappa)$ as $\kappa \to 0^+$. -/
theorem isBigO_weightedDiscrWeightErr (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) :
    weightedDiscrWeightErr d δ ω =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [show weightedDiscrWeightErr d δ ω =
      fun κ ↦ weightedDiscrWeightErrConst d δ ω * id κ from
    funext (weightedDiscrWeightErr_def d δ ω)]
  exact (isBigO_refl id _).const_mul_left (weightedDiscrWeightErrConst d δ ω)

/-- $L^1$ approximation error bound for partial-area quadrature weights
$w_{ij}\bar{\omega}(\|x_j - x_i\|_2)$ whenever $0 < \kappa < \delta / \sqrt{d}$ and $d \ge 2$. -/
theorem sum_setIntegral_abs_weightedKernel_sub_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω ωBar : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r)
    (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0))
    (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (hκ_lt : κ < δ / Real.sqrt d)
    (o : EuclideanSpace ℝ (Fin d)) (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hw : IsPartialAreaWeights δ κ o w) (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
        |w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖| ≤
      weightedDiscrWeightErr d δ ω κ := by
  have : NeZero d := ⟨by omega⟩
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_κ : Real.sqrt d * κ < δ := by rwa [lt_div_iff₀' hsqrt_pos] at hκ_lt
  set x_i := gridCenter κ o i.1
  set Ann := Metric.ball x_i (δ + Real.sqrt d * κ) \ Metric.ball x_i (δ - Real.sqrt d * κ)
  let P : (Fin d → ℤ) → Prop := fun j ↦
    δ - Real.sqrt d * (κ / 2) < ‖gridCenter κ o j - x_i‖ ∧
      ‖gridCenter κ o j - x_i‖ < δ + Real.sqrt d * (κ / 2)
  have hdiff_pt : ∀ j : ActiveIndex hΩ_bdd hκ o, j ≠ i →
      |w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - x_i‖ - ω ‖gridCenter κ o j.1 - x_i‖| ≤
        if P j.1 then ω (δ / 2) else 0 := fun j hne ↦ by
    set l := ‖gridCenter κ o j.1 - x_i‖
    have hl_pos := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o (fun h ↦ hne (Subtype.ext h.symm)))
    have hrev : ‖x_i - gridCenter κ o j.1‖ = l := norm_sub_rev _ _
    by_cases hlow : l ≤ δ - Real.sqrt d * (κ / 2)
    · rw [hw.one_of_le i.1 j.1 (hrev ▸ hlow), one_mul,
        hωBar_eq l ⟨hl_pos, by linarith [mul_nonneg hsqrt_pos.le (half_pos hκ).le]⟩,
        sub_self, abs_zero]
      split_ifs <;> linarith [hω.nonneg _ (half_pos hω.delta_pos)]
    · push Not at hlow
      by_cases hhigh : δ + Real.sqrt d * (κ / 2) ≤ l
      · rw [hw.zero_of_ge i.1 j.1 (hrev ▸ hhigh), zero_mul,
          hω.support_le l (by linarith [mul_pos hsqrt_pos (half_pos hκ)]), sub_self, abs_zero]
        split_ifs <;> linarith [hω.nonneg _ (half_pos hω.delta_pos)]
      · push Not at hhigh; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlow, hhigh⟩)]
        have h1 := mul_nonneg (hw.nonneg i.1 j.1) (hωBar_nn l hl_pos)
        have h2 := hω.nonneg l hl_pos
        have hωl_le : ω l ≤ ω (δ / 2) :=
          hω.antitoneOn (half_pos hω.delta_pos) hl_pos (by linarith)
        have hωBar_le : w i.1 j.1 * ωBar l ≤ ω (δ / 2) :=
          (mul_le_of_le_one_left (hωBar_nn l hl_pos) (hw.le_one _ _)).trans
            ((hωBar_anti (half_pos hω.delta_pos) hl_pos (by linarith)).trans_eq
              (hωBar_eq (δ / 2) ⟨half_pos hω.delta_pos, by linarith [hω.delta_pos]⟩))
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_Ann : ∀ j : Fin d → ℤ, P j → gridElem Ω κ o j ⊆ Ann := fun j ⟨hlo, hhi⟩ y hy ↦ by
    have hdy := norm_sub_gridCenter_le hκ (gridElem_subset_gridCube _ _ _ _ hy)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y - x_i‖ ≤ ‖y - gridCenter κ o j‖ + ‖gridCenter κ o j - x_i‖ := by
        rw [show y - x_i = (y - gridCenter κ o j) + (gridCenter κ o j - x_i) by abel]
        exact norm_add_le _ _
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have htri : ‖gridCenter κ o j - x_i‖ ≤ ‖y - gridCenter κ o j‖ + ‖y - x_i‖ := by
        rw [show gridCenter κ o j - x_i = -(y - gridCenter κ o j) + (y - x_i) by abel]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      linarith
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (∫ x' in gridElem Ω κ o j.1,
        |w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - x_i‖ - ω ‖x' - x‖|) ≤
      (if P j.1 then ω (δ / 2) * elemVol Ω κ o j.1 else 0) +
        ∫ x' in gridElem Ω κ o j.1, |ω ‖gridCenter κ o j.1 - x_i‖ - ω ‖x' - x‖| := fun j hj ↦ by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hOj_meas := measurableSet_gridElem hΩ_meas κ o j.1
    set l := ‖gridCenter κ o j.1 - x_i‖
    have hl_pos : 0 < l :=
      hκ.trans_le (norm_gridCenter_ge_of_ne hκ o (fun h ↦ hne (Subtype.ext h.symm)))
    have hωl_nn := hω.nonneg l hl_pos
    set c := |w i.1 j.1 * ωBar l - ω l|
    have hω_meas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖) :=
      hω.measurable.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    have hint_f2 : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω κ o j.1) := by
      have hsub : gridElem Ω κ o j.1 ⊆ Metric.ball x (Real.sqrt d * κ + l + 1) := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ
          (gridElem_subset_gridCube _ _ _ _ hx) (gridElem_subset_gridCube _ _ _ _ hy)]
      have hball := (integrableOn_ball_center_kernel hω.toIsKernelIntegrable x
        (Real.sqrt d * κ + l + 1)).mono_set hsub
      exact ((integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j.1)
        (hC := ENNReal.coe_ne_top (r := ‖ω l‖₊))).add hball).mono'
        (continuous_abs.measurable.comp
          (measurable_const.sub hω_meas)).aestronglyMeasurable.restrict
        (by
          filter_upwards [ae_restrict_mem hOj_meas] with x' hx'
          have hωr_nn := hω.nonneg _
            (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_gridElem hne.symm hx hx')))
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans_eq (by
            simp only [Pi.add_apply, abs_of_nonneg hωl_nn, abs_of_nonneg hωr_nn]))
    have hint_c : IntegrableOn (fun _ ↦ c) (gridElem Ω κ o j.1) :=
      integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j.1) (hC := ENNReal.coe_ne_top)
    have hint_lhs : IntegrableOn (fun x' ↦ |w i.1 j.1 * ωBar l - ω ‖x' - x‖|)
        (gridElem Ω κ o j.1) :=
      (hint_c.add hint_f2).mono'
        (continuous_abs.measurable.comp
          (measurable_const.sub hω_meas)).aestronglyMeasurable.restrict
        (Eventually.of_forall fun x' ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact abs_sub_le _ _ _)
    have htri := (setIntegral_mono_on hint_lhs (hint_c.add hint_f2) hOj_meas
      fun x' _ ↦ abs_sub_le _ _ _).trans_eq (integral_add hint_c hint_f2)
    change (∫ x' in gridElem Ω κ o j.1, |w i.1 j.1 * ωBar l - ω ‖x' - x‖|) ≤
      (∫ _ in gridElem Ω κ o j.1, c) + ∫ x' in gridElem Ω κ o j.1, |ω l - ω ‖x' - x‖| at htri
    rw [setIntegral_const, smul_eq_mul, ← elemVol_def, mul_comm (elemVol Ω κ o j.1) c] at htri
    have hite : c * elemVol Ω κ o j.1 ≤ if P j.1 then ω (δ / 2) * elemVol Ω κ o j.1 else 0 := by
      by_cases hPj : P j.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hPj)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [P, ite_eq_left_of_eq_true _ _ (eq_true hPj)] using hdiff_pt j hne)
          (elemVol_nonneg Ω κ o j.1)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hPj)]
        have hc0 : c ≤ 0 := by
          have := hdiff_pt j hne
          rwa [ite_eq_right_of_eq_false _ _ (eq_false hPj)] at this
        rw [le_antisymm hc0 (abs_nonneg _), zero_mul]
    linarith
  classical
  let S := ((activeFinset hΩ_bdd hκ o).erase i.1).filter P
  have hsum_Ann : (∑ j ∈ Finset.univ.erase i,
      if P j.1 then ω (δ / 2) * elemVol Ω κ o j.1 else 0) ≤
      ω (δ / 2) * (2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
        Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (Real.sqrt d * κ)) := by
    rw [sum_erase_activeIndex hΩ_bdd hκ o i
        (fun j ↦ if P j then ω (δ / 2) * elemVol Ω κ o j else 0),
      ← Finset.sum_filter, ← Finset.mul_sum]
    have hvol_le : (∑ j ∈ S, elemVol Ω κ o j) ≤ Measure.real volume Ann := by
      have hunion_eq : Measure.real volume (⋃ j ∈ S, gridElem Ω κ o j) =
          ∑ j ∈ S, elemVol Ω κ o j := by
        rw [Measure.real, measure_biUnion_finset
            (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk)
            (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j),
          ENNReal.toReal_sum (fun j _ ↦ volume_gridElem_ne_top Ω κ o j)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [elemVol_def, Measure.real]
      rw [← hunion_eq]
      exact measureReal_mono
        (Set.iUnion₂_subset fun j hj ↦ hsub_Ann j (Finset.mem_filter.mp hj).2)
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    exact mul_le_mul_of_nonneg_left
      (hvol_le.trans (volume_real_ball_diff_ball_le x_i hω.delta_pos (by positivity) hsqrt_κ.le))
      (hω.nonneg _ (half_pos hω.delta_pos))
  calc ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          |w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - x_i‖ - ω ‖x' - x‖|
      ≤ (∑ j ∈ Finset.univ.erase i, if P j.1 then ω (δ / 2) * elemVol Ω κ o j.1 else 0) +
          ∑ j ∈ Finset.univ.erase i,
            ∫ x' in gridElem Ω κ o j.1, |ω ‖gridCenter κ o j.1 - x_i‖ - ω ‖x' - x‖| :=
        (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
    _ ≤ ω (δ / 2) * (2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
            Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            (Real.sqrt d * κ)) + discrWeightErr d ω κ :=
        add_le_add hsum_Ann
          (sum_setIntegral_abs_kernel_sub_le hd hω.toIsMonotoneKernel hΩ_meas hΩ_bdd hκ o i hx)
    _ = weightedDiscrWeightErr d δ ω κ := by
        rw [weightedDiscrWeightErr_def, weightedDiscrWeightErrConst_def, discrWeightErr_def]; ring

end WeightErrBounds

end Papers.arxiv_2610_13355
