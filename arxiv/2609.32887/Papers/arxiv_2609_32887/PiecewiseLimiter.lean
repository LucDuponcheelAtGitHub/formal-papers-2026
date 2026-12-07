module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Ferenc Izsák, Vendel P.
   Kupás, "Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar
   Conservation Laws", arXiv:2609.32887v1, https://arxiv.org/abs/2609.32887v1, DOI:
   https://doi.org/10.1007/s10444-026-10357-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Piecewise-Linear Slope Limiters, Quadrant Cones, and ReLU Realizations

Formalization of piecewise-linear slope limiters, quadrant cone partitions, ReLU subnetwork
decompositions (disproving the sign discrepancy in the stated subtraction formula and proving the
repaired addition formula), `NeuralNetwork.ANN` realizations, the balanced-slope parameter space,
and Minmod, MC, and Superbee limiters from Sections 1.1.1, 2.2.2, and 2.4.5 of
`main.tex`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

- **Piecewise-linear limiter**: `limiterNodeVal`, `limiterNodeVal_zero`, `limiterNodeVal_succ`,
  `piecewiseLinearLimiter`, `piecewiseLinearLimiter_of_mem_Icc`,
  `piecewiseLinearLimiter_of_notMem_Icc`, `piecewiseLinearLimiter_node`, `iUnion_Icc_breakpoints`,
  `continuous_piecewiseLinearLimiter_iff`.
- **Reconstructed slope and quadrant cones**: `reconstructedSlope`, `reconstructedSlope_zero_zero`,
  `reconstructedSlope_neg`, `reconstructedSlope_mul_of_nonneg`,
  `reconstructedSlope_eq_zero_of_mul_nonpos`, `posLimiterCone`, `negLimiterCone`,
  `mem_negLimiterCone_iff`, `ratio_mem_Icc_iff_mem_posLimiterCone`,
  `ratio_mem_Icc_iff_mem_negLimiterCone`, `iUnion_posLimiterCone`, `iUnion_negLimiterCone`,
  `reconstructedSlope_piecewiseLinearLimiter_of_mem_cone`.
- **ReLU subnetworks, Erratum 1 disproof, repaired decomposition, and `ANN` realization**:
  `limiterSubNetPos`, `limiterSubNetNeg`, `limiterSubNetNeg_eq`, `minmodNodes2`, `minmodSlopes2`,
  `limiterSubNet_sub_counterexample`, `limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope`,
  `limiterSlopeLayer₁`, `limiterSlopeLayer₂`, `limiterSlopeLayer₃`, `limiterSlopeANN`,
  `inDim_limiterSlopeANN`, `outDim_limiterSlopeANN`, `length_limiterSlopeANN`,
  `hasPosDims_limiterSlopeANN`, `realize_limiterSlopeANN`,
  `realize_limiterSlopeANN_eq_reconstructedSlope`.
- **Balanced-slope space and classical limiters**: `terminalNodeValLinearMap`, `extendInteriorVals`,
  `interiorNodeValsEquivBalancedSlopes`, `finrank_ker_terminalNodeValLinearMap`,
  `piecewiseLinearLimiter_one_sub_of_rev`, `paperLimiterNodes`, `strictMono_paperLimiterNodes`,
  `finrank_ker_terminalNodeValLinearMap_paperLimiterNodes`, `paperMinmodSlopes`,
  `continuous_piecewiseLinearLimiter_paperMinmod`, `piecewiseLinearLimiter_paperMinmod_symm`,
  `reconstructedSlope_paperMinmod`, `paperMCSlopes`, `continuous_piecewiseLinearLimiter_paperMC`,
  `piecewiseLinearLimiter_paperMC_symm`, `reconstructedSlope_paperMC`, `paperSuperbeeSlopes`,
  `continuous_piecewiseLinearLimiter_paperSuperbee`, `piecewiseLinearLimiter_paperSuperbee_symm`,
  `reconstructedSlope_paperSuperbee`.

## Source correspondence

- `main.tex`, `\eqref{slope_basic}`, `\eqref{phi_def}`,
  `\label{pw_lin}` (lines 204–281, 703–710); `\eqref{def_T_k}`, `\label{fig_T_k}`, `\eqref{r1}`,
  `\eqref{r2}`, `\eqref{s_final}` (lines 711–788); ReLU decomposition and `\label{fig:slope_block}`
  (lines 796–1010); `\label{table_gr}`, `\label{learning_R_sect}`, `\label{tab:cfl_limiters}`
  (lines 1254–1406).
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

/-! ### 1. Piecewise-Linear Limiter $\Phi$ -/

section PiecewiseLinearLimiter
/-- Cumulative nodal value $\Phi(x_k) = \sum_{j < k} m_j (x_{j+1} - x_j)$ at breakpoint $x_k$. -/
def limiterNodeVal {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (k : Fin (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1) with j.castSucc < k, m j * (x j.succ - x j.castSucc)
theorem limiterNodeVal_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (k : Fin (n + 2)) :
    limiterNodeVal x m k =
      ∑ j : Fin (n + 1) with j.castSucc < k, m j * (x j.succ - x j.castSucc) := rfl
@[simp, grind =] theorem limiterNodeVal_zero {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    limiterNodeVal x m 0 = 0 := by simp [limiterNodeVal]
/-- Step recurrence $\Phi(x_{j+1}) = \Phi(x_j) + m_j (x_{j+1} - x_j)$ across subinterval $j$. -/
theorem limiterNodeVal_succ {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : limiterNodeVal x m j.succ =
      limiterNodeVal x m j.castSucc + m j * (x j.succ - x j.castSucc) := by
  rw [limiterNodeVal_def, limiterNodeVal_def]
  have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < j.succ) =
      insert j (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < j.castSucc)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]
/-- Piecewise-linear slope limiter $\Phi : \mathbb{R} \to \mathbb{R}$ equal to
$m_k (r - x_k) + \Phi(x_k)$ on each $[x_k, x_{k+1}]$ and $0$ outside $\bigcup_k [x_k, x_{k+1}]$. -/
noncomputable def piecewiseLinearLimiter {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (r : ℝ) : ℝ :=
  if h : ∃ k : Fin (n + 1), r ∈ Set.Icc (x k.castSucc) (x k.succ) then
    let k := Classical.choose h; m k * (r - x k.castSucc) + limiterNodeVal x m k.castSucc else 0
theorem piecewiseLinearLimiter_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (r : ℝ) :
    piecewiseLinearLimiter x m r =
      if h : ∃ k : Fin (n + 1), r ∈ Set.Icc (x k.castSucc) (x k.succ) then
        let k := Classical.choose h; m k * (r - x k.castSucc) + limiterNodeVal x m k.castSucc
      else 0 := rfl

/-- Affine formula for `piecewiseLinearLimiter` on $[x_k, x_{k+1}]$ under `StrictMono`. -/
theorem piecewiseLinearLimiter_of_mem_Icc {n : ℕ} {x : Fin (n + 2) → ℝ} (hmono : StrictMono x)
    (m : Fin (n + 1) → ℝ) {k : Fin (n + 1)} {r : ℝ} (hr : r ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    piecewiseLinearLimiter x m r = m k * (r - x k.castSucc) + limiterNodeVal x m k.castSucc := by
  have hex : ∃ j : Fin (n + 1), r ∈ Set.Icc (x j.castSucc) (x j.succ) := ⟨k, hr⟩
  rw [piecewiseLinearLimiter_def]; simp only [hex, ↓reduceDIte]
  set j := Classical.choose hex
  have hj : r ∈ Set.Icc (x j.castSucc) (x j.succ) := Classical.choose_spec hex
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    have hxj : x j.succ = r := by linarith [hj.2, hr.1]
    have hxk : x k.castSucc = r := by linarith [hj.2, hr.1]
    have hstep := limiterNodeVal_succ x m j; rw [hxj, hmono.injective (hxj.trans hxk.symm)] at hstep
    linarith [show m k * (r - x k.castSucc) = 0 by rw [hxk]; ring]
  · rfl
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    have hxk : x k.succ = r := by linarith [hr.2, hj.1]
    have hxj : x j.castSucc = r := by linarith [hr.2, hj.1]
    have hstep := limiterNodeVal_succ x m k; rw [hxk, hmono.injective (hxk.trans hxj.symm)] at hstep
    linarith [show m j * (r - x j.castSucc) = 0 by rw [hxj]; ring]
/-- Outside $[0, 1]$, `piecewiseLinearLimiter` vanishes whenever $0 = x_0 < \dots < x_{n+1} = 1$. -/
theorem piecewiseLinearLimiter_of_notMem_Icc {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x) (m : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : r ∉ Set.Icc (0 : ℝ) 1) : piecewiseLinearLimiter x m r = 0 := by
  have hno : ¬ ∃ k : Fin (n + 1), r ∈ Set.Icc (x k.castSucc) (x k.succ) := fun ⟨k, hk⟩ ↦
    hr ⟨hx0 ▸ (hmono.monotone (Fin.zero_le _)).trans hk.1,
      hk.2.trans (hxn ▸ hmono.monotone (Fin.le_last _))⟩
  rw [piecewiseLinearLimiter_def]; simp only [hno, ↓reduceDIte]
/-- At every breakpoint $x_k$, `piecewiseLinearLimiter` evaluates to `limiterNodeVal x m k`. -/
theorem piecewiseLinearLimiter_node {n : ℕ} {x : Fin (n + 2) → ℝ} (hmono : StrictMono x)
    (m : Fin (n + 1) → ℝ) (k : Fin (n + 2)) :
    piecewiseLinearLimiter x m (x k) = limiterNodeVal x m k := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hmem : x 0 ∈ Set.Icc (x (0 : Fin (n + 1)).castSucc) (x (0 : Fin (n + 1)).succ) :=
      ⟨le_rfl, (hmono (Fin.castSucc_lt_succ (i := (0 : Fin (n + 1))))).le⟩
    rw [piecewiseLinearLimiter_of_mem_Icc hmono m hmem]; simp
  · rw [piecewiseLinearLimiter_of_mem_Icc hmono m ⟨(hmono Fin.castSucc_lt_succ).le, le_rfl⟩,
      limiterNodeVal_succ, add_comm]
private lemma exists_mem_Icc_breakpoints :
    ∀ {n : ℕ} (x : Fin (n + 2) → ℝ) {r : ℝ}, r ∈ Set.Icc (x 0) (x (Fin.last (n + 1))) →
      ∃ k : Fin (n + 1), r ∈ Set.Icc (x k.castSucc) (x k.succ)
  | 0, _, _, hr => ⟨0, hr⟩
  | n + 1, x, r, hr => by
    rcases le_total r (x (Fin.last (n + 1)).castSucc) with hle | hge
    · obtain ⟨k, hk⟩ := exists_mem_Icc_breakpoints (fun i : Fin (n + 2) ↦ x i.castSucc) ⟨hr.1, hle⟩
      exact ⟨k.castSucc, hk.1, hk.2⟩
    · exact ⟨Fin.last (n + 1), hge, hr.2⟩
/-- The subintervals $[x_k, x_{k+1}]$ cover $[0, 1]$ when $0 = x_0 < \dots < x_{n+1} = 1$. -/
theorem iUnion_Icc_breakpoints {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x) :
    (⋃ k : Fin (n + 1), Set.Icc (x k.castSucc) (x k.succ)) = Set.Icc 0 1 := by
  ext r; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨hx0 ▸ (hmono.monotone (Fin.zero_le k.castSucc)).trans hk.1,
      hk.2.trans (hxn ▸ hmono.monotone (Fin.le_last k.succ))⟩,
    fun hr ↦ exists_mem_Icc_breakpoints x (by rwa [hx0, hxn])⟩
private lemma continuousOn_union_of_isClosed {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsClosed s) (ht : IsClosed t) (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := fun r _ ↦ by
  rw [continuousWithinAt_union]; refine ⟨?_, ?_⟩
  · by_cases hrs : r ∈ s; · exact hfs r hrs
    exact continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq])
  · by_cases hrt : r ∈ t; · exact hft r hrt
    exact continuousWithinAt_of_notMem_closure (by rwa [ht.closure_eq])

/-- For strictly increasing breakpoints with $x_0 = 0$ and $x_{n+1} = 1$, `piecewiseLinearLimiter`
is globally continuous on $\mathbb{R}$ iff the terminal nodal value $\Phi(x_{n+1})$ vanishes. -/
theorem continuous_piecewiseLinearLimiter_iff {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x) (m : Fin (n + 1) → ℝ) :
    Continuous (piecewiseLinearLimiter x m) ↔ limiterNodeVal x m (Fin.last (n + 1)) = 0 := by
  constructor
  · intro hcont
    have hseq : Filter.Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / ((j : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : (piecewiseLinearLimiter x m ∘ fun j : ℕ ↦ (1 : ℝ) + 1 / ((j : ℝ) + 1)) =
        fun _ ↦ (0 : ℝ) := by
      ext j; refine piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m fun hj ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith [hj.2]
    have htend := (hcont.tendsto 1).comp hseq; rw [hev] at htend
    rw [← piecewiseLinearLimiter_node hmono m (Fin.last (n + 1)), hxn,
      tendsto_nhds_unique htend tendsto_const_nhds]
  · intro hlast
    have hIic : ∀ k : Fin (n + 2), ContinuousOn (piecewiseLinearLimiter x m) (Set.Iic (x k)) := by
      intro k; induction k using Fin.induction with
      | zero =>
        refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
        rw [Set.mem_Iic, hx0] at hr; rcases lt_or_eq_of_le hr with hlt | rfl
        · exact piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m fun h ↦ by linarith [h.1]
        · simpa [hx0] using piecewiseLinearLimiter_node hmono m 0
      | succ j ih =>
        have hle : x j.castSucc ≤ x j.succ := (hmono Fin.castSucc_lt_succ).le
        rw [show Set.Iic (x j.succ) = Set.Iic (x j.castSucc) ∪ Set.Icc (x j.castSucc) (x j.succ) by
          ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
          exact ⟨fun h ↦ (le_total r (x j.castSucc)).imp id fun h1 ↦ ⟨h1, h⟩,
            fun h ↦ h.elim (fun h1 ↦ h1.trans hle) And.right⟩]
        refine continuousOn_union_of_isClosed isClosed_Iic isClosed_Icc ih
          ((?haff : ContinuousOn (fun r ↦ m j * (r - x j.castSucc) + limiterNodeVal x m j.castSucc)
            (Set.Icc (x j.castSucc) (x j.succ))).congr fun r hr ↦
            piecewiseLinearLimiter_of_mem_Icc hmono m hr); fun_prop
    have hIci1 : ContinuousOn (piecewiseLinearLimiter x m) (Set.Ici 1) := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr with rfl | hgt
      · rw [← hxn, piecewiseLinearLimiter_node hmono, hlast]
      · exact piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m fun h ↦ by linarith [h.2]
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ici 1 by
      ext r; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff];
      exact le_total r 1]
    exact continuousOn_union_of_isClosed isClosed_Iic isClosed_Ici
      (by simpa [hxn] using hIic (Fin.last (n + 1))) hIci1

end PiecewiseLinearLimiter

/-! ### 2. Reconstructed Slope $s(a, b)$ and Quadrant Cones $T_k, T_{-k}$ -/

section ReconstructedSlopeAndCones
/-- Cell-slope reconstruction $s(a, b) = (a + b)\,\Phi(a / (a + b))$, zero along $a + b = 0$. -/
noncomputable def reconstructedSlope (Φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a + b = 0 then 0 else (a + b) * Φ (a / (a + b))
theorem reconstructedSlope_def (Φ : ℝ → ℝ) (a b : ℝ) :
    reconstructedSlope Φ a b = if a + b = 0 then 0 else (a + b) * Φ (a / (a + b)) := rfl
@[simp, grind =] theorem reconstructedSlope_zero_zero (Φ : ℝ → ℝ) :
    reconstructedSlope Φ 0 0 = 0 := by simp [reconstructedSlope]
/-- Odd homogeneity of `reconstructedSlope`: $s(-a, -b) = -s(a, b)$ for every $\Phi$. -/
theorem reconstructedSlope_neg (Φ : ℝ → ℝ) (a b : ℝ) :
    reconstructedSlope Φ (-a) (-b) = -reconstructedSlope Φ a b := by
  rw [reconstructedSlope_def, reconstructedSlope_def]; have hsum : -a + -b = -(a + b) := by ring
  by_cases hab : a + b = 0; · simp [hsum, hab]
  rw [hsum]; simp only [neg_eq_zero, hab, ↓reduceIte, neg_div_neg_eq, neg_mul]
/-- Nonnegative scaling of `reconstructedSlope`: $s(c a, c b) = c\,s(a, b)$ for $c \ge 0$. -/
theorem reconstructedSlope_mul_of_nonneg (Φ : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    reconstructedSlope Φ (c * a) (c * b) = c * reconstructedSlope Φ a b := by
  rcases eq_or_lt_of_le hc with rfl | hc'; · simp
  rw [reconstructedSlope_def, reconstructedSlope_def, ← mul_add]
  by_cases hab : a + b = 0; · simp [hab]
  simp [mul_ne_zero hc'.ne' hab, hab, mul_div_mul_left _ _ hc'.ne', mul_assoc]

/-- Opposite-sign and boundary vanishing (TVD clipping): if $\Phi(0) = \Phi(1) = 0$ and $\Phi$
vanishes outside $[0, 1]$, then `reconstructedSlope Φ a b = 0` whenever $a b \le 0$. -/
theorem reconstructedSlope_eq_zero_of_mul_nonpos {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) (hΦ1 : Φ 1 = 0)
    (hΦout : ∀ r, r ∉ Set.Icc (0 : ℝ) 1 → Φ r = 0) {a b : ℝ} (hab : a * b ≤ 0) :
    reconstructedSlope Φ a b = 0 := by
  rw [reconstructedSlope_def]; split_ifs with hsum; · rfl
  suffices Φ (a / (a + b)) = 0 by rw [this, mul_zero]
  by_cases ha : a = 0; · subst ha; simpa using hΦ0
  by_cases hb : b = 0; · subst hb; rw [add_zero, div_self ha]; exact hΦ1
  refine hΦout _ fun ⟨hr0, hr1⟩ ↦ ?_
  have hlt : a * b < 0 := lt_of_le_of_ne hab (mul_ne_zero ha hb)
  have hprod : 0 ≤ (a / (a + b)) * (1 - a / (a + b)) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  have hid : (a / (a + b)) * (1 - a / (a + b)) = (a * b) / (a + b) ^ 2 := by field_simp [hsum]; ring
  linarith [div_neg_of_neg_of_pos hlt (sq_pos_of_ne_zero hsum)]
private lemma reconstructedSlope_piecewiseLinearLimiter_eq_zero_of_mul_nonpos {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hlast : limiterNodeVal x m (Fin.last (n + 1)) = 0) {a b : ℝ}
    (hab : a * b ≤ 0) : reconstructedSlope (piecewiseLinearLimiter x m) a b = 0 :=
  reconstructedSlope_eq_zero_of_mul_nonpos
    (by simpa [hx0] using piecewiseLinearLimiter_node hmono m 0)
    (by rw [← hxn, piecewiseLinearLimiter_node hmono, hlast])
    (fun _ hr ↦ piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m hr) hab
/-- First-quadrant cone $T_k \subseteq [0, \infty)^2$ for subinterval $[x_k, x_{k+1}]$. -/
def posLimiterCone {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (1 - x k.succ) - p.2 * x k.succ ≤ 0 ∧
    0 ≤ p.1 * (1 - x k.castSucc) - p.2 * x k.castSucc}
theorem posLimiterCone_def {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    posLimiterCone x k = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (1 - x k.succ) - p.2 * x k.succ ≤ 0 ∧
      0 ≤ p.1 * (1 - x k.castSucc) - p.2 * x k.castSucc} := rfl
@[simp, grind =] theorem mem_posLimiterCone_iff {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    (p : ℝ × ℝ) : p ∈ posLimiterCone x k ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      p.1 * (1 - x k.succ) - p.2 * x k.succ ≤ 0 ∧
      0 ≤ p.1 * (1 - x k.castSucc) - p.2 * x k.castSucc := Iff.rfl
/-- Third-quadrant cone $T_{-k} \subseteq (-\infty, 0]^2$ for subinterval $[x_k, x_{k+1}]$. -/
def negLimiterCone {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.2 * x k.succ - p.1 * (1 - x k.succ) ≤ 0 ∧
    0 ≤ p.2 * x k.castSucc - p.1 * (1 - x k.castSucc)}
theorem negLimiterCone_def {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    negLimiterCone x k = {p | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.2 * x k.succ - p.1 * (1 - x k.succ) ≤ 0 ∧
      0 ≤ p.2 * x k.castSucc - p.1 * (1 - x k.castSucc)} := rfl
/-- Point reflection identifies $T_{-k}$ with $-T_k$: $(a, b) \in T_{-k} \iff (-a, -b) \in T_k$. -/
theorem mem_negLimiterCone_iff {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (a b : ℝ) :
    (a, b) ∈ negLimiterCone x k ↔ (-a, -b) ∈ posLimiterCone x k := by
  simp only [negLimiterCone_def, posLimiterCone_def, Set.mem_ofPred]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
/-- First-quadrant ratio-cone equivalence: for $a, b \ge 0$ with $a + b \ne 0$,
$a / (a + b) \in [x_k, x_{k+1}] \iff (a, b) \in T_k$. -/
theorem ratio_mem_Icc_iff_mem_posLimiterCone {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≠ 0) :
    a / (a + b) ∈ Set.Icc (x k.castSucc) (x k.succ) ↔ (a, b) ∈ posLimiterCone x k := by
  have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  rw [Set.mem_Icc, mem_posLimiterCone_iff, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨ha, hb, by linarith, by linarith⟩,
    fun ⟨_, _, hhi, hlo⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Third-quadrant ratio-cone equivalence: for $a, b \le 0$ with $a + b \ne 0$,
$a / (a + b) \in [x_k, x_{k+1}] \iff (a, b) \in T_{-k}$. -/
theorem ratio_mem_Icc_iff_mem_negLimiterCone {n : ℕ} (x : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hab : a + b ≠ 0) :
    a / (a + b) ∈ Set.Icc (x k.castSucc) (x k.succ) ↔ (a, b) ∈ negLimiterCone x k := by
  have hsum : -a + -b ≠ 0 := fun h ↦ hab (by linarith)
  rw [← show (-a) / (-a + -b) = a / (a + b) by rw [show -a + -b = -(a + b) by ring, neg_div_neg_eq],
    ratio_mem_Icc_iff_mem_posLimiterCone x k (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) hsum,
    ← mem_negLimiterCone_iff]
/-- The cones $T_0, \dots, T_n$ cover the closed first quadrant $[0, \infty)^2$. -/
theorem iUnion_posLimiterCone {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x) :
    (⋃ k : Fin (n + 1), posLimiterCone x k) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  ext ⟨a, b⟩; simp only [Set.mem_iUnion, mem_posLimiterCone_iff]
  refine ⟨fun ⟨_, ha, hb, _, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  by_cases hab : a + b = 0
  · exact ⟨0, ha, hb, by simp [show a = 0 by linarith, show b = 0 by linarith],
      by simp [show a = 0 by linarith, show b = 0 by linarith]⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hr : a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    rw [← iUnion_Icc_breakpoints hx0 hxn hmono, Set.mem_iUnion] at hr; obtain ⟨k, hk⟩ := hr
    exact ⟨k, (mem_posLimiterCone_iff x k (a, b)).mp
      ((ratio_mem_Icc_iff_mem_posLimiterCone x k ha hb hab).mp hk)⟩
/-- The cones $T_{-0}, \dots, T_{-n}$ cover the closed third quadrant $(-\infty, 0]^2$. -/
theorem iUnion_negLimiterCone {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x) :
    (⋃ k : Fin (n + 1), negLimiterCone x k) = {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} := by
  ext ⟨a, b⟩; simp only [Set.mem_iUnion, mem_negLimiterCone_iff]
  have hcov := Set.ext_iff.mp (iUnion_posLimiterCone hx0 hxn hmono) (-a, -b)
  simp only [Set.mem_iUnion] at hcov
  exact hcov.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Conewise linear formula for the reconstructed slope on $T_k \cup T_{-k}$. -/
theorem reconstructedSlope_piecewiseLinearLimiter_of_mem_cone {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hmono : StrictMono x) (m : Fin (n + 1) → ℝ) {k : Fin (n + 1)} {a b : ℝ}
    (hmem : (a, b) ∈ posLimiterCone x k ∪ negLimiterCone x k) :
    reconstructedSlope (piecewiseLinearLimiter x m) a b =
      a * (limiterNodeVal x m k.castSucc + m k - m k * x k.castSucc) +
        b * (limiterNodeVal x m k.castSucc - m k * x k.castSucc) := by
  by_cases hab : a + b = 0
  · rcases hmem with hp | hn
    · rw [mem_posLimiterCone_iff] at hp
      simp [show a = 0 by linarith [hp.1, hp.2.1], show b = 0 by linarith [hp.1, hp.2.1]]
    · rw [mem_negLimiterCone_iff, mem_posLimiterCone_iff] at hn
      simp [show a = 0 by linarith [hn.1, hn.2.1], show b = 0 by linarith [hn.1, hn.2.1]]
  · have hr : a / (a + b) ∈ Set.Icc (x k.castSucc) (x k.succ) := by
      rcases hmem with hp | hn
      · exact (ratio_mem_Icc_iff_mem_posLimiterCone x k hp.1 hp.2.1 hab).mpr hp
      · have hn' := (mem_negLimiterCone_iff x k a b).mp hn
        exact (ratio_mem_Icc_iff_mem_negLimiterCone x k
          (by linarith [hn'.1]) (by linarith [hn'.2.1]) hab).mpr hn
    rw [reconstructedSlope_def]; simp only [hab, ↓reduceIte]
    rw [piecewiseLinearLimiter_of_mem_Icc hmono m hr]; field_simp [hab]; ring
end ReconstructedSlopeAndCones

/-! ### 3. ReLU Subnetworks $s_1, s_3$, Erratum Disproof, Repaired Decomposition, & ANN -/

section ReluSubnetworksAndANN
/-- Positive-quadrant ReLU subnetwork $s_1(a, b)$ realizing $s(a, b)$ on $[0, \infty)^2$. -/
def limiterSubNetPos {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (a b : ℝ) : ℝ :=
  m 0 * NeuralNetwork.relu a + ∑ k : Fin n, (m k.succ - m k.castSucc) *
    NeuralNetwork.relu ((1 - x k.succ.castSucc) * NeuralNetwork.relu a -
      x k.succ.castSucc * NeuralNetwork.relu b)
theorem limiterSubNetPos_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (a b : ℝ) :
    limiterSubNetPos x m a b = m 0 * NeuralNetwork.relu a +
      ∑ k : Fin n, (m k.succ - m k.castSucc) *
        NeuralNetwork.relu ((1 - x k.succ.castSucc) * NeuralNetwork.relu a -
          x k.succ.castSucc * NeuralNetwork.relu b) := rfl
@[simp, grind =] theorem limiterSubNetPos_zero_zero {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : limiterSubNetPos x m 0 0 = 0 := by simp [limiterSubNetPos]
/-- Negative-quadrant ReLU subnetwork $s_3(a, b) := -s_1(-a, -b)$ on $(-\infty, 0]^2$. -/
def limiterSubNetNeg {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (a b : ℝ) : ℝ :=
  -limiterSubNetPos x m (-a) (-b)
theorem limiterSubNetNeg_def {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (a b : ℝ) :
    limiterSubNetNeg x m a b = -limiterSubNetPos x m (-a) (-b) := rfl
@[simp, grind =] theorem limiterSubNetNeg_zero_zero {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : limiterSubNetNeg x m 0 0 = 0 := by simp [limiterSubNetNeg]
/-- Expanded ReLU sum formula for `limiterSubNetNeg` ($s_3(a, b) = -s_1(-a, -b)$). -/
theorem limiterSubNetNeg_eq {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) (a b : ℝ) :
    limiterSubNetNeg x m a b = -m 0 * NeuralNetwork.relu (-a) -
      ∑ k : Fin n, (m k.succ - m k.castSucc) *
        NeuralNetwork.relu ((1 - x k.succ.castSucc) * NeuralNetwork.relu (-a) -
          x k.succ.castSucc * NeuralNetwork.relu (-b)) := by
  rw [limiterSubNetNeg_def, limiterSubNetPos_def]; ring
/-- Three-node breakpoint grid $(0, 1/2, 1)$ for the two-interval minmod limiter. -/
noncomputable def minmodNodes2 : Fin 3 → ℝ := ![0, 1 / 2, 1]
/-- Two-interval minmod slope vector $(1, -1)$ on `minmodNodes2`. -/
def minmodSlopes2 : Fin 2 → ℝ := ![1, -1]

/-- Counterexample refuting the unedited subtraction formula $s_1(a, b) - s_3(a, b) = s(a, b)$ on
the continuous two-interval minmod limiter at $(-1, -1) \in T_{-0}$. -/
theorem limiterSubNet_sub_counterexample :
    minmodNodes2 0 = 0 ∧ minmodNodes2 (Fin.last 2) = 1 ∧ StrictMono minmodNodes2 ∧
      Continuous (piecewiseLinearLimiter minmodNodes2 minmodSlopes2) ∧
      ((-1 : ℝ), (-1 : ℝ)) ∈ negLimiterCone minmodNodes2 0 ∧
      reconstructedSlope (piecewiseLinearLimiter minmodNodes2 minmodSlopes2) (-1) (-1) = -1 ∧
      limiterSubNetPos minmodNodes2 minmodSlopes2 (-1) (-1) -
        limiterSubNetNeg minmodNodes2 minmodSlopes2 (-1) (-1) = 1 ∧
      limiterSubNetPos minmodNodes2 minmodSlopes2 (-1) (-1) -
        limiterSubNetNeg minmodNodes2 minmodSlopes2 (-1) (-1) ≠
        reconstructedSlope (piecewiseLinearLimiter minmodNodes2 minmodSlopes2) (-1) (-1) := by
  have hmono : StrictMono minmodNodes2 := by
    intro i j hij; (fin_cases i <;> fin_cases j <;> simp [minmodNodes2] at hij ⊢); norm_num
  have hbal : limiterNodeVal minmodNodes2 minmodSlopes2 (Fin.last 2) = 0 := by
    rw [limiterNodeVal_def, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [minmodNodes2, minmodSlopes2]
  have hcone : ((-1 : ℝ), (-1 : ℝ)) ∈ negLimiterCone minmodNodes2 0 := by
    rw [negLimiterCone_def]; norm_num [minmodNodes2]
  have hs : reconstructedSlope (piecewiseLinearLimiter minmodNodes2 minmodSlopes2) (-1) (-1) =
      -1 := by
    rw [reconstructedSlope_piecewiseLinearLimiter_of_mem_cone hmono minmodSlopes2 (Or.inr hcone)]
    norm_num [minmodNodes2, minmodSlopes2]
  have hsub : limiterSubNetPos minmodNodes2 minmodSlopes2 (-1) (-1) -
      limiterSubNetNeg minmodNodes2 minmodSlopes2 (-1) (-1) = 1 := by
    rw [limiterSubNetNeg_def, sub_neg_eq_add, limiterSubNetPos_def, limiterSubNetPos_def,
      Fin.sum_univ_one]
    simp only [minmodNodes2, minmodSlopes2, NeuralNetwork.relu_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.castSucc_zero]; norm_num
  exact ⟨rfl, rfl, hmono, (continuous_piecewiseLinearLimiter_iff rfl rfl hmono minmodSlopes2).mpr
    hbal, hcone, hs, hsub, by rw [hsub, hs]; norm_num⟩
private def coneLinPiece {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (a b : ℝ) (j : Fin (n + 1)) : ℝ :=
  a * (limiterNodeVal x m j.castSucc + m j * (1 - x j.castSucc)) +
    b * (limiterNodeVal x m j.castSucc - m j * x j.castSucc)
private lemma sum_Iio_limiterSubNetPos_eq_coneLinPiece {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (m : Fin (n + 1) → ℝ) (a b : ℝ) (j : Fin (n + 1)) :
    m 0 * a + (∑ k : Fin n with k.val < j.val,
        (m k.succ - m k.castSucc) * ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * b)) =
      coneLinPiece x m a b j := by
  have h0 : coneLinPiece x m a b 0 = m 0 * a := by simp [coneLinPiece, hx0]; ring
  have hstep : ∀ k : Fin n, coneLinPiece x m a b k.succ - coneLinPiece x m a b k.castSucc =
      (m k.succ - m k.castSucc) * ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * b) := by
    intro k; dsimp only [coneLinPiece]
    rw [show k.succ.castSucc = k.castSucc.succ by ext; rfl, limiterNodeVal_succ]; ring
  have htel := NumericalAnalysis.FiniteVolume.sum_Iio_fin_succ_sub_castSucc (coneLinPiece x m a b) j
  simp_rw [hstep] at htel; linarith
private lemma limiterSubNetPos_eq_zero_of_nonpos {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0)
    (hmono : StrictMono x) (m : Fin (n + 1) → ℝ) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    limiterSubNetPos x m a b = 0 := by
  rw [limiterSubNetPos_def, NeuralNetwork.relu_eq_zero_of_nonpos ha, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hxk : 0 ≤ x k.succ.castSucc := hx0 ▸ hmono.monotone (Fin.zero_le _)
  rw [NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith [NeuralNetwork.relu_nonneg b]), mul_zero]
private lemma limiterSubNetPos_eq_zero_of_nonneg_of_nonpos {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) : limiterSubNetPos x m a b = 0 := by
  have hlast := (continuous_piecewiseLinearLimiter_iff hx0 hxn hmono m).mp hcont
  rw [limiterSubNetPos_def, NeuralNetwork.relu_eq_self_of_nonneg ha,
    NeuralNetwork.relu_eq_zero_of_nonpos hb]
  have hsum : (∑ k : Fin n, (m k.succ - m k.castSucc) *
      NeuralNetwork.relu ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * 0)) =
      ∑ k : Fin n with k.val < (Fin.last n).val,
        (m k.succ - m k.castSucc) * ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * 0) := by
    rw [show Finset.univ.filter (fun k : Fin n ↦ k.val < (Fin.last n).val) = Finset.univ by
      ext k; simp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : x k.succ.castSucc ≤ 1 := hxn ▸ hmono.monotone (Fin.le_last _)
    rw [NeuralNetwork.relu_eq_self_of_nonneg (by nlinarith)]
  rw [hsum, sum_Iio_limiterSubNetPos_eq_coneLinPiece hx0 m a 0 (Fin.last n)]
  dsimp only [coneLinPiece]; have hstep := limiterNodeVal_succ x m (Fin.last n)
  rw [Fin.succ_last, hxn, hlast] at hstep; rw [← hstep]; ring
private lemma limiterSubNetPos_eq_reconstructedSlope_of_nonneg {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    (m : Fin (n + 1) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    limiterSubNetPos x m a b = reconstructedSlope (piecewiseLinearLimiter x m) a b := by
  have hmem : (a, b) ∈ ⋃ j : Fin (n + 1), posLimiterCone x j := by
    rw [iUnion_posLimiterCone hx0 hxn hmono]; exact ⟨ha, hb⟩
  rw [Set.mem_iUnion] at hmem; obtain ⟨j, hj⟩ := hmem
  rw [reconstructedSlope_piecewiseLinearLimiter_of_mem_cone hmono m (Or.inl hj),
    limiterSubNetPos_def, NeuralNetwork.relu_eq_self_of_nonneg ha,
    NeuralNetwork.relu_eq_self_of_nonneg hb]; rw [mem_posLimiterCone_iff] at hj
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < j.val)]
  have hlo : (∑ k : Fin n with k.val < j.val, (m k.succ - m k.castSucc) *
      NeuralNetwork.relu ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * b)) =
      ∑ k : Fin n with k.val < j.val,
        (m k.succ - m k.castSucc) * ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * b) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hxle : x k.succ.castSucc ≤ x j.castSucc :=
      hmono.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hk).2)
    rw [NeuralNetwork.relu_eq_self_of_nonneg (by nlinarith [hj.2.2.2])]
  have hhi : (∑ k : Fin n with ¬ k.val < j.val, (m k.succ - m k.castSucc) *
      NeuralNetwork.relu ((1 - x k.succ.castSucc) * a - x k.succ.castSucc * b)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_; have hk' := (Finset.mem_filter.mp hk).2
    have hxge : x j.succ ≤ x k.succ.castSucc :=
      hmono.monotone (by rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    rw [NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith [hj.2.2.1]), mul_zero]
  rw [hlo, hhi, add_zero, sum_Iio_limiterSubNetPos_eq_coneLinPiece hx0 m a b j]
  dsimp only [coneLinPiece]; ring
/-- Repaired ReLU slope decomposition: for $0 = x_0 < \dots < x_{n+1} = 1$ and continuous
`piecewiseLinearLimiter x m`, $s_1(a, b) + s_3(a, b) = s(a, b)$ on all of $\mathbb{R}^2$. -/
theorem limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) (a b : ℝ) :
    limiterSubNetPos x m a b + limiterSubNetNeg x m a b =
      reconstructedSlope (piecewiseLinearLimiter x m) a b := by
  have hlast := (continuous_piecewiseLinearLimiter_iff hx0 hxn hmono m).mp hcont
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [limiterSubNetPos_eq_reconstructedSlope_of_nonneg hx0 hxn hmono m ha hb,
      limiterSubNetNeg_def, limiterSubNetPos_eq_zero_of_nonpos hx0 hmono m (neg_nonpos.mpr ha),
      neg_zero, add_zero]
  · rw [limiterSubNetPos_eq_zero_of_nonneg_of_nonpos hx0 hxn hmono hcont ha hb,
      limiterSubNetNeg_def, limiterSubNetPos_eq_zero_of_nonpos hx0 hmono m (neg_nonpos.mpr ha),
      reconstructedSlope_piecewiseLinearLimiter_eq_zero_of_mul_nonpos hx0 hxn hmono hlast
        (mul_nonpos_of_nonneg_of_nonpos ha hb), neg_zero, add_zero]
  · rw [limiterSubNetPos_eq_zero_of_nonpos hx0 hmono m ha, limiterSubNetNeg_def,
      limiterSubNetPos_eq_zero_of_nonneg_of_nonpos hx0 hxn hmono hcont
        (neg_nonneg.mpr ha) (neg_nonpos.mpr hb),
      reconstructedSlope_piecewiseLinearLimiter_eq_zero_of_mul_nonpos hx0 hxn hmono hlast
        (mul_nonpos_of_nonpos_of_nonneg ha hb), neg_zero, add_zero]
  · rw [limiterSubNetPos_eq_zero_of_nonpos hx0 hmono m ha, limiterSubNetNeg_def,
      limiterSubNetPos_eq_reconstructedSlope_of_nonneg hx0 hxn hmono m
        (neg_nonneg.mpr ha) (neg_nonneg.mpr hb), reconstructedSlope_neg, neg_neg, zero_add]
/-- First affine layer of the slope-limiter block, mapping $(u_L, u_C, u_R)$ to $(a, b, -a, -b)$. -/
def limiterSlopeLayer₁ : NeuralNetwork.AffineLayer 3 4 where
  weight := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then -1 else if j.val = 2 then 1 else 0)
    else if i.val = 2 then (if j.val = 0 then 1 else if j.val = 1 then -1 else 0)
    else (if j.val = 1 then 1 else if j.val = 2 then -1 else 0)
  bias := 0
/-- Second affine layer of the slope-limiter block, forming the cone-boundary combinations. -/
def limiterSlopeLayer₂ {n : ℕ} (x : Fin (n + 2) → ℝ) :
    NeuralNetwork.AffineLayer 4 ((n + 1) + (n + 1)) where
  weight := Matrix.of <| Fin.addCases
    (Fin.cases (fun col ↦ if col.val = 0 then 1 else 0) fun k col ↦
      if col.val = 0 then 1 - x k.succ.castSucc else if col.val = 1 then -x k.succ.castSucc else 0)
    (Fin.cases (fun col ↦ if col.val = 2 then 1 else 0) fun k col ↦
      if col.val = 2 then 1 - x k.succ.castSucc else if col.val = 3 then -x k.succ.castSucc else 0)
  bias := 0
/-- Output affine layer of the slope-limiter block with slope-jump weights producing $s_1 + s_3$. -/
def limiterSlopeLayer₃ {n : ℕ} (m : Fin (n + 1) → ℝ) :
    NeuralNetwork.AffineLayer ((n + 1) + (n + 1)) 1 where
  weight := Matrix.of fun _ ↦ Fin.addCases
    (Fin.cases (m 0) (fun k ↦ m k.succ - m k.castSucc))
    (Fin.cases (-m 0) (fun k ↦ -(m k.succ - m k.castSucc)))
  bias := 0
/-- Explicit depth-3 ReLU `NeuralNetwork.ANN` (`ℝ³ → ℝ⁴ → ℝ^{2(n+1)} → ℝ¹`) realizing
$(u_L, u_C, u_R) \mapsto s_1(u_C - u_L, u_R - u_C) + s_3(u_C - u_L, u_R - u_C)$. -/
def limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 3 1 (NeuralNetwork.ANNChain.cons limiterSlopeLayer₁
    (NeuralNetwork.ANNChain.cons (limiterSlopeLayer₂ x) (.single (limiterSlopeLayer₃ m))))
/-- Output dimension `1` of `limiterSlopeANN` is nonzero, enabling `0` indexing on its output. -/
instance instNeZeroOutDimLimiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    NeZero (limiterSlopeANN x m).outDim := ⟨Nat.one_ne_zero⟩
@[simp, grind =] theorem inDim_limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (limiterSlopeANN x m).inDim = 3 := rfl
@[simp, grind =] theorem outDim_limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (limiterSlopeANN x m).outDim = 1 := rfl
@[simp, grind =] theorem length_limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) : (limiterSlopeANN x m).length = 3 := rfl
/-- Every layer of `limiterSlopeANN x m` has strictly positive width (`[3, 4, 2(n + 1), 1]`). -/
theorem hasPosDims_limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ) :
    (limiterSlopeANN x m).HasPosDims := by simp [limiterSlopeANN]
private lemma eval_limiterSlopeLayer₁ (uL uC uR : ℝ) :
    limiterSlopeLayer₁.eval ![uL, uC, uR] = ![uC - uL, uR - uC, -(uC - uL), -(uR - uC)] := by
  ext i; fin_cases i <;> simp [limiterSlopeLayer₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    <;> ring
private lemma eval_limiterSlopeLayer₂ {n : ℕ} (x : Fin (n + 2) → ℝ) (v : Fin 4 → ℝ) :
    (limiterSlopeLayer₂ x).eval v (Fin.castAdd (n + 1) 0) = v 0 ∧
      (limiterSlopeLayer₂ x).eval v (Fin.natAdd (n + 1) 0) = v 2 ∧
      (∀ k : Fin n, (limiterSlopeLayer₂ x).eval v (Fin.castAdd (n + 1) k.succ) =
        (1 - x k.succ.castSucc) * v 0 - x k.succ.castSucc * v 1) ∧
      (∀ k : Fin n, (limiterSlopeLayer₂ x).eval v (Fin.natAdd (n + 1) k.succ) =
        (1 - x k.succ.castSucc) * v 2 - x k.succ.castSucc * v 3) := by
  refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    simp only [NeuralNetwork.AffineLayer.eval_apply, limiterSlopeLayer₂, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Pi.zero_apply, add_zero, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceEqDiff, ↓reduceIte] <;> ring
/-- Under `NeuralNetwork.relu`, `limiterSlopeANN x m` maps any 3-cell stencil `![uL, uC, uR]` to
`limiterSubNetPos x m (uC - uL) (uR - uC) + limiterSubNetNeg x m (uC - uL) (uR - uC)`. -/
theorem realize_limiterSlopeANN {n : ℕ} (x : Fin (n + 2) → ℝ) (m : Fin (n + 1) → ℝ)
    (uL uC uR : ℝ) : ((limiterSlopeANN x m).realize NeuralNetwork.relu ![uL, uC, uR]) 0 =
      limiterSubNetPos x m (uC - uL) (uR - uC) + limiterSubNetNeg x m (uC - uL) (uR - uC) := by
  change (limiterSlopeLayer₃ m).eval (NeuralNetwork.multidimAct NeuralNetwork.relu
    ((limiterSlopeLayer₂ x).eval (NeuralNetwork.multidimAct NeuralNetwork.relu
      (limiterSlopeLayer₁.eval ![uL, uC, uR])))) 0 = _
  rw [eval_limiterSlopeLayer₁, NeuralNetwork.AffineLayer.eval_apply]
  set h₁ := NeuralNetwork.multidimAct NeuralNetwork.relu
    ![uC - uL, uR - uC, -(uC - uL), -(uR - uC)]
  obtain ⟨he0, he2, hek0, hek2⟩ := eval_limiterSlopeLayer₂ x h₁
  simp only [limiterSlopeLayer₃, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, Fin.sum_univ_succ, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    Fin.cases_zero, Fin.cases_succ, NeuralNetwork.multidimAct_apply, he0, he2, hek0, hek2]
  have hh : h₁ 0 = NeuralNetwork.relu (uC - uL) ∧ h₁ 1 = NeuralNetwork.relu (uR - uC) ∧
      h₁ 2 = NeuralNetwork.relu (-(uC - uL)) ∧ h₁ 3 = NeuralNetwork.relu (-(uR - uC)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2,
    NeuralNetwork.relu_eq_self_of_nonneg (NeuralNetwork.relu_nonneg (uC - uL)),
    NeuralNetwork.relu_eq_self_of_nonneg (NeuralNetwork.relu_nonneg (-(uC - uL))),
    limiterSubNetPos_def, limiterSubNetNeg_eq]; simp_rw [neg_mul, Finset.sum_neg_distrib]; ring
/-- For continuous `piecewiseLinearLimiter x m` on $0 = x_0 < \dots < x_{n+1} = 1$,
`limiterSlopeANN x m` exactly realizes `reconstructedSlope (piecewiseLinearLimiter x m)`. -/
theorem realize_limiterSlopeANN_eq_reconstructedSlope {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) (uL uC uR : ℝ) :
    ((limiterSlopeANN x m).realize NeuralNetwork.relu ![uL, uC, uR]) 0 =
      reconstructedSlope (piecewiseLinearLimiter x m) (uC - uL) (uR - uC) := by
  rw [realize_limiterSlopeANN,
    limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope hx0 hxn hmono hcont]
end ReluSubnetworksAndANN
/-! ### 4. Balanced-Slope Parameter Space & Classical Minmod / MC / Superbee Realizations -/
section ParameterSpaceAndClassicalLimiters
/-- Linear functional sending a slope vector $m \in \mathbb{R}^{n+1}$ to $\Phi(x_{n+1})$. -/
def terminalNodeValLinearMap {n : ℕ} (x : Fin (n + 2) → ℝ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun m := limiterNodeVal x m (Fin.last (n + 1))
  map_add' _ _ := by simp only [limiterNodeVal_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [limiterNodeVal_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum, RingHom.id_apply]
@[simp, grind =] theorem terminalNodeValLinearMap_apply {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) :
    terminalNodeValLinearMap x m = limiterNodeVal x m (Fin.last (n + 1)) := rfl
@[grind =] theorem mem_ker_terminalNodeValLinearMap_iff {n : ℕ} (x : Fin (n + 2) → ℝ)
    (m : Fin (n + 1) → ℝ) :
    m ∈ LinearMap.ker (terminalNodeValLinearMap x) ↔ limiterNodeVal x m (Fin.last (n + 1)) = 0 :=
  LinearMap.mem_ker
/-- Zero-boundary extension of interior nodal values $v \in \mathbb{R}^n$ to $\mathbb{R}^{n+2}$. -/
def extendInteriorVals {n : ℕ} (v : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases 0 (Fin.lastCases 0 v)
theorem extendInteriorVals_def {n : ℕ} (v : Fin n → ℝ) (k : Fin (n + 2)) :
    extendInteriorVals v k = Fin.cases 0 (Fin.lastCases 0 v) k := rfl
@[simp, grind =] theorem extendInteriorVals_zero {n : ℕ} (v : Fin n → ℝ) :
    extendInteriorVals v 0 = 0 := rfl
/-- Right-endpoint evaluation `extendInteriorVals v (Fin.last (n + 1)) = 0`. -/
theorem extendInteriorVals_last {n : ℕ} (v : Fin n → ℝ) :
    extendInteriorVals v (Fin.last (n + 1)) = 0 := by
  rw [← Fin.succ_last n, extendInteriorVals_def, Fin.cases_succ, Fin.lastCases_last]
@[simp, grind =] theorem extendInteriorVals_castSucc_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    extendInteriorVals v i.castSucc.succ = v i := by
  rw [extendInteriorVals_def, Fin.cases_succ, Fin.lastCases_castSucc]
private lemma fin_boundary_cases {n : ℕ} {P : Fin (n + 2) → Prop} (h0 : P 0)
    (hl : P (Fin.last (n + 1))) (hi : ∀ i : Fin n, P i.castSucc.succ) : ∀ k, P k :=
  Fin.cases h0 (Fin.lastCases (by rw [Fin.succ_last]; exact hl) hi)
private lemma limiterNodeVal_of_extendInteriorVals {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hmono : StrictMono x) (v : Fin n → ℝ) (k : Fin (n + 2)) :
    limiterNodeVal x (fun j ↦ (extendInteriorVals v j.succ - extendInteriorVals v j.castSucc) /
        (x j.succ - x j.castSucc)) k = extendInteriorVals v k := by
  have hne : ∀ j : Fin (n + 1), x j.succ - x j.castSucc ≠ 0 :=
    fun j ↦ sub_ne_zero.mpr (hmono Fin.castSucc_lt_succ).ne'
  rw [limiterNodeVal_def]
  have hcongr : (∑ j : Fin (n + 1) with j.castSucc < k,
      (extendInteriorVals v j.succ - extendInteriorVals v j.castSucc) /
        (x j.succ - x j.castSucc) * (x j.succ - x j.castSucc)) =
      ∑ j : Fin (n + 1) with j.val < k.val,
        (extendInteriorVals v j.succ - extendInteriorVals v j.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ _ (hne j)
  rw [hcongr, NumericalAnalysis.FiniteVolume.sum_Iio_fin_succ_sub_castSucc]; simp
/-- Linear isomorphism between the `n` interior nodal values $(\Phi(x_1), \dots, \Phi(x_n)) \in
\mathbb{R}^n$ and the subspace `LinearMap.ker (terminalNodeValLinearMap x)` of balanced slopes. -/
noncomputable def interiorNodeValsEquivBalancedSlopes {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hmono : StrictMono x) :
    (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.ker (terminalNodeValLinearMap x) where
  toFun v := ⟨fun j ↦ (extendInteriorVals v j.succ - extendInteriorVals v j.castSucc) /
      (x j.succ - x j.castSucc), by
    rw [mem_ker_terminalNodeValLinearMap_iff, limiterNodeVal_of_extendInteriorVals hmono,
      extendInteriorVals_last]⟩
  map_add' u v := by
    ext j; have hex := fin_boundary_cases (P := fun k ↦ extendInteriorVals (u + v) k =
      extendInteriorVals u k + extendInteriorVals v k) (by simp)
      (by simp [extendInteriorVals_last]) (fun i ↦ by simp)
    simp only [Submodule.coe_add, Pi.add_apply, hex]; ring
  map_smul' c v := by
    ext j; have hex := fin_boundary_cases (P := fun k ↦ extendInteriorVals (c • v) k =
      c * extendInteriorVals v k) (by simp) (by simp [extendInteriorVals_last]) (fun i ↦ by simp)
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hex]; ring
  invFun m := fun i ↦ limiterNodeVal x m.1 i.succ.castSucc
  left_inv v := by ext i; dsimp only; simp [limiterNodeVal_of_extendInteriorVals hmono]
  right_inv := by
    rintro ⟨m, hm⟩; rw [mem_ker_terminalNodeValLinearMap_iff] at hm; ext j
    have hne : x j.succ - x j.castSucc ≠ 0 := sub_ne_zero.mpr (hmono Fin.castSucc_lt_succ).ne'
    have hext := fin_boundary_cases (P := fun k ↦
      extendInteriorVals (fun i : Fin n ↦ limiterNodeVal x m i.succ.castSucc) k =
        limiterNodeVal x m k) (by simp) (by rw [extendInteriorVals_last, hm]) (fun i ↦ by simp)
    simp only [hext, limiterNodeVal_succ, add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
@[simp, grind =] theorem coe_interiorNodeValsEquivBalancedSlopes_apply {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hmono : StrictMono x) (v : Fin n → ℝ) (j : Fin (n + 1)) :
    (interiorNodeValsEquivBalancedSlopes hmono v : Fin (n + 1) → ℝ) j =
      (extendInteriorVals v j.succ - extendInteriorVals v j.castSucc) /
        (x j.succ - x j.castSucc) := rfl
@[simp, grind =] theorem interiorNodeValsEquivBalancedSlopes_symm_apply {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hmono : StrictMono x)
    (m : LinearMap.ker (terminalNodeValLinearMap x)) (i : Fin n) :
    (interiorNodeValsEquivBalancedSlopes hmono).symm m i =
      limiterNodeVal x m.1 i.succ.castSucc := rfl
/-- For strictly increasing breakpoints $x_0 < \dots < x_{n+1}$, the subspace of continuous
piecewise-linear limiters vanishing outside $[0, 1]$ has dimension $n$. -/
theorem finrank_ker_terminalNodeValLinearMap {n : ℕ} {x : Fin (n + 2) → ℝ} (hmono : StrictMono x) :
    Module.finrank ℝ (LinearMap.ker (terminalNodeValLinearMap x)) = n := by
  rw [(interiorNodeValsEquivBalancedSlopes hmono).symm.finrank_eq, Module.finrank_fin_fun]
private lemma fin_rev_succ {n : ℕ} (j : Fin (n + 1)) : j.rev.succ = j.castSucc.rev := by
  ext; simp [Fin.rev]; omega
private lemma fin_rev_castSucc {n : ℕ} (j : Fin (n + 1)) : j.rev.castSucc = j.succ.rev := by
  ext; simp [Fin.rev]
private lemma limiterNodeVal_last_eq_zero_of_rev {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hxsym : ∀ k : Fin (n + 2), x k.rev = 1 - x k)
    {m : Fin (n + 1) → ℝ} (hmsym : ∀ j : Fin (n + 1), m j.rev = -m j) :
    limiterNodeVal x m (Fin.last (n + 1)) = 0 := by
  have hfilt : limiterNodeVal x m (Fin.last (n + 1)) =
      ∑ j : Fin (n + 1), m j * (x j.succ - x j.castSucc) := by
    rw [limiterNodeVal_def]; congr 1; ext j; simp
  rw [hfilt]
  have hrev := Equiv.sum_comp Fin.revPerm (fun j : Fin (n + 1) ↦ m j * (x j.succ - x j.castSucc))
  simp only [Fin.revPerm_apply] at hrev
  have hterm : ∀ j : Fin (n + 1),
      m j.rev * (x j.rev.succ - x j.rev.castSucc) = -(m j * (x j.succ - x j.castSucc)) := by
    intro j; rw [hmsym, fin_rev_succ, fin_rev_castSucc, hxsym, hxsym]; ring
  simp_rw [hterm, Finset.sum_neg_distrib] at hrev; linarith
/-- Reflection symmetry $\Phi(1 - r) = \Phi(r)$ for any piecewise-linear limiter with symmetric
breakpoints $x_{n+1-k} = 1 - x_k$ and antisymmetric slopes $m_{n-j} = -m_j$. -/
theorem piecewiseLinearLimiter_one_sub_of_rev {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
    (hxsym : ∀ k : Fin (n + 2), x k.rev = 1 - x k)
    {m : Fin (n + 1) → ℝ} (hmsym : ∀ j : Fin (n + 1), m j.rev = -m j) (r : ℝ) :
    piecewiseLinearLimiter x m (1 - r) = piecewiseLinearLimiter x m r := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
  · rw [← iUnion_Icc_breakpoints hx0 hxn hmono, Set.mem_iUnion] at hr; obtain ⟨j, hj⟩ := hr
    have hj' : 1 - r ∈ Set.Icc (x j.rev.castSucc) (x j.rev.succ) := by
      rw [fin_rev_castSucc, fin_rev_succ, hxsym, hxsym]
      exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    rw [piecewiseLinearLimiter_of_mem_Icc hmono m hj,
      piecewiseLinearLimiter_of_mem_Icc hmono m hj', hmsym, fin_rev_castSucc, hxsym]
    have hnode : limiterNodeVal x m j.succ.rev = limiterNodeVal x m j.succ := by
      have htot := limiterNodeVal_last_eq_zero_of_rev hxsym hmsym
      rw [limiterNodeVal_def, show Finset.univ.filter
        (fun i : Fin (n + 1) ↦ i.castSucc < Fin.last (n + 1)) = Finset.univ by ext i; simp] at htot
      have hrev := (Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) ↦
        if i.castSucc < j.succ.rev then m i * (x i.succ - x i.castSucc) else 0).symm
      simp only [Fin.revPerm_apply] at hrev; rw [limiterNodeVal_def, Finset.sum_filter, hrev]
      have hite : ∀ i : Fin (n + 1),
          (if i.rev.castSucc < j.succ.rev then m i.rev * (x i.rev.succ - x i.rev.castSucc) else 0) =
            if ¬ (i.castSucc < j.succ) then -(m i * (x i.succ - x i.castSucc)) else 0 := by
        intro i; by_cases hi : i.castSucc < j.succ
        · have hrev_lt : ¬ (i.rev.castSucc < j.succ.rev) := by
            simp only [fin_rev_castSucc, Fin.lt_def, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
              at hi ⊢; omega
          simp [hi, hrev_lt]
        · have hrev_lt : i.rev.castSucc < j.succ.rev := by
            simp only [fin_rev_castSucc, Fin.lt_def, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
              at hi ⊢; omega
          simp only [hi, hrev_lt, ↓reduceIte, not_false_eq_true]
          rw [hmsym, fin_rev_succ, fin_rev_castSucc, hxsym, hxsym]; ring
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_neg_distrib]
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (n + 1) ↦ i.castSucc < j.succ) (fun i ↦ m i * (x i.succ - x i.castSucc))
      rw [← limiterNodeVal_def] at hpart; linarith
    rw [hnode, limiterNodeVal_succ]; ring
  · have hr' : 1 - r ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m hr,
      piecewiseLinearLimiter_of_notMem_Icc hx0 hxn hmono m hr']

/-- Seven-node breakpoint grid $(0, 1/4, 1/3, 1/2, 2/3, 3/4, 1)$ for classical limiters. -/
noncomputable def paperLimiterNodes : Fin 7 → ℝ := ![0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1]
theorem paperLimiterNodes_def :
    paperLimiterNodes = ![0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1] := rfl
@[simp, grind =] theorem paperLimiterNodes_zero : paperLimiterNodes 0 = 0 := rfl
@[simp, grind =] theorem paperLimiterNodes_last : paperLimiterNodes (Fin.last 6) = 1 := rfl
/-- The 7-node limiter grid `paperLimiterNodes` is strictly increasing. -/
theorem strictMono_paperLimiterNodes : StrictMono paperLimiterNodes := by
  intro i j hij; (fin_cases i <;> fin_cases j <;> simp [paperLimiterNodes] at hij ⊢) <;> norm_num
private lemma paperLimiterNodes_rev (k : Fin 7) :
    paperLimiterNodes k.rev = 1 - paperLimiterNodes k := by
  fin_cases k <;> norm_num [paperLimiterNodes, Fin.rev]
/-- The space of continuous piecewise-linear limiters on `paperLimiterNodes` has dimension $5$. -/
theorem finrank_ker_terminalNodeValLinearMap_paperLimiterNodes :
    Module.finrank ℝ (LinearMap.ker (terminalNodeValLinearMap paperLimiterNodes)) = 5 :=
  finrank_ker_terminalNodeValLinearMap strictMono_paperLimiterNodes
private lemma continuous_paperLimiter_of_rev {m : Fin 6 → ℝ} (hm : ∀ j : Fin 6, m j.rev = -m j) :
    Continuous (piecewiseLinearLimiter paperLimiterNodes m) :=
  (continuous_piecewiseLinearLimiter_iff paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes m).mpr
    (limiterNodeVal_last_eq_zero_of_rev paperLimiterNodes_rev hm)
private lemma paperLimiter_symm_of_rev {m : Fin 6 → ℝ} (hm : ∀ j : Fin 6, m j.rev = -m j) (r : ℝ) :
    piecewiseLinearLimiter paperLimiterNodes m (1 - r) =
      piecewiseLinearLimiter paperLimiterNodes m r :=
  piecewiseLinearLimiter_one_sub_of_rev paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes paperLimiterNodes_rev hm r
private lemma reconstructedSlope_paper_of_nonneg {m : Fin 6 → ℝ} {Ψ : ℝ → ℝ} {a b G : ℝ}
    (hΨ : ∀ {r}, r ∈ Set.Icc (0 : ℝ) 1 → piecewiseLinearLimiter paperLimiterNodes m r = Ψ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG0 : a = 0 → b = 0 → G = 0)
    (hG : 0 < a + b → a + b ≠ 0 → (a + b) * Ψ (a / (a + b)) = G) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes m) a b = G := by
  by_cases hab : a + b = 0
  · rw [hG0 (by linarith) (by linarith), show a = 0 by linarith, show b = 0 by linarith,
      reconstructedSlope_zero_zero]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    rw [reconstructedSlope_def]; simp only [hab, ↓reduceIte]
    rw [hΨ ⟨div_nonneg ha hpos.le, (div_le_one hpos).mpr (by linarith)⟩, hG hpos hab]
/-- Slope vector $(1, 1, 1, -1, -1, -1)$ representing the Minmod limiter on `paperLimiterNodes`. -/
def paperMinmodSlopes : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
theorem paperMinmodSlopes_def : paperMinmodSlopes = ![1, 1, 1, -1, -1, -1] := rfl
private lemma paperMinmodSlopes_rev (j : Fin 6) : paperMinmodSlopes j.rev = -paperMinmodSlopes j :=
  by fin_cases j <;> simp [paperMinmodSlopes, Fin.rev]
/-- The Minmod piecewise-linear limiter on `paperLimiterNodes` is globally continuous. -/
theorem continuous_piecewiseLinearLimiter_paperMinmod :
    Continuous (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) :=
  continuous_paperLimiter_of_rev paperMinmodSlopes_rev
/-- Symmetry $\Phi(1 - r) = \Phi(r)$ of the Minmod limiter on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperMinmod_symm (r : ℝ) :
    piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes (1 - r) =
      piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes r :=
  paperLimiter_symm_of_rev paperMinmodSlopes_rev r
private lemma piecewiseLinearLimiter_paperMinmod_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes r = min r (1 - r) := by
  rw [← iUnion_Icc_breakpoints paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes, Set.mem_iUnion] at hr; obtain ⟨k, hk⟩ := hr
  rw [piecewiseLinearLimiter_of_mem_Icc strictMono_paperLimiterNodes paperMinmodSlopes hk,
    limiterNodeVal_def, Finset.sum_filter, Fin.sum_univ_six]
  rcases le_total r (1 - r) with h | h
  · rw [min_eq_left h]
    fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperMinmodSlopes] at hk ⊢ <;>
      linarith
  · rw [min_eq_right h]
    fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperMinmodSlopes] at hk ⊢ <;>
      linarith
/-- On `paperLimiterNodes`, `paperMinmodSlopes` reproduces `NumericalAnalysis.FiniteVolume.minmod`
across all four quadrants of $\mathbb{R}^2$. -/
theorem reconstructedSlope_paperMinmod (a b : ℝ) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) a b =
      NumericalAnalysis.FiniteVolume.minmod a b := by
  have hp : ∀ {x y : ℝ}, 0 < x → 0 < y →
      reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) x y =
        min x y := fun hx hy ↦
    reconstructedSlope_paper_of_nonneg piecewiseLinearLimiter_paperMinmod_of_mem_Icc hx.le hy.le
      (by rintro rfl rfl; simp) fun hpos hab ↦ by
        rw [mul_min_of_nonneg _ _ hpos.le]; (congr 1 <;> field_simp [hab]); ring
  by_cases hpos_ab : 0 < a ∧ 0 < b
  · rw [hp hpos_ab.1 hpos_ab.2, NumericalAnalysis.FiniteVolume.minmod_def]; simp [hpos_ab]
  · by_cases hneg_ab : a < 0 ∧ b < 0
    · have h1 := reconstructedSlope_neg
        (piecewiseLinearLimiter paperLimiterNodes paperMinmodSlopes) a b
      have h2 := NumericalAnalysis.FiniteVolume.minmod_neg a b
      have h3 := hp (neg_pos.mpr hneg_ab.1) (neg_pos.mpr hneg_ab.2)
      rw [NumericalAnalysis.FiniteVolume.minmod_def] at h2
      simp only [neg_pos.mpr hneg_ab.1, neg_pos.mpr hneg_ab.2, and_self, ↓reduceIte] at h2; linarith
    · have hmul : a * b ≤ 0 := by
        rcases lt_trichotomy a 0 with ha | rfl | ha
        · exact mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt fun hb ↦ hneg_ab ⟨ha, hb⟩)
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt fun hb ↦ hpos_ab ⟨ha, hb⟩)
      rw [reconstructedSlope_piecewiseLinearLimiter_eq_zero_of_mul_nonpos paperLimiterNodes_zero
        paperLimiterNodes_last strictMono_paperLimiterNodes
        (limiterNodeVal_last_eq_zero_of_rev paperLimiterNodes_rev paperMinmodSlopes_rev) hmul,
        NumericalAnalysis.FiniteVolume.minmod_eq_zero_of_mul_nonpos hmul]
/-- Slope vector $(2, 0, 0, 0, 0, -2)$ representing the MC limiter on `paperLimiterNodes`. -/
def paperMCSlopes : Fin 6 → ℝ := ![2, 0, 0, 0, 0, -2]
theorem paperMCSlopes_def : paperMCSlopes = ![2, 0, 0, 0, 0, -2] := rfl
private lemma paperMCSlopes_rev (j : Fin 6) : paperMCSlopes j.rev = -paperMCSlopes j := by
  fin_cases j <;> simp [paperMCSlopes, Fin.rev]
/-- The MC piecewise-linear limiter on `paperLimiterNodes` is globally continuous. -/
theorem continuous_piecewiseLinearLimiter_paperMC :
    Continuous (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) :=
  continuous_paperLimiter_of_rev paperMCSlopes_rev
/-- Symmetry $\Phi(1 - r) = \Phi(r)$ of the MC limiter on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperMC_symm (r : ℝ) :
    piecewiseLinearLimiter paperLimiterNodes paperMCSlopes (1 - r) =
      piecewiseLinearLimiter paperLimiterNodes paperMCSlopes r :=
  paperLimiter_symm_of_rev paperMCSlopes_rev r
private lemma piecewiseLinearLimiter_paperMC_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperMCSlopes r =
      min (2 * r) (min (1 / 2) (2 * (1 - r))) := by
  rw [← iUnion_Icc_breakpoints paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes, Set.mem_iUnion] at hr; obtain ⟨k, hk⟩ := hr
  rw [piecewiseLinearLimiter_of_mem_Icc strictMono_paperLimiterNodes paperMCSlopes hk,
    limiterNodeVal_def, Finset.sum_filter, Fin.sum_univ_six]
  rcases le_total r (1 / 4) with h1 | h1
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
    fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperMCSlopes] at hk ⊢ <;> linarith
  · rcases le_total r (3 / 4) with h2 | h2
    · rw [show min (1 / 2) (2 * (1 - r)) = 1 / 2 from min_eq_left (by linarith),
        min_eq_right (by linarith)]
      fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperMCSlopes] at hk ⊢ <;> linarith
    · rw [show min (1 / 2) (2 * (1 - r)) = 2 * (1 - r) from min_eq_right (by linarith),
        min_eq_right (by linarith)]
      fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperMCSlopes] at hk ⊢ <;> linarith
/-- On $a, b \ge 0$, `paperMCSlopes` reproduces the MC slope $\min(2a, (a + b)/2, 2b)$. -/
theorem reconstructedSlope_paperMC {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperMCSlopes) a b =
      min (2 * a) (min ((a + b) / 2) (2 * b)) :=
  reconstructedSlope_paper_of_nonneg piecewiseLinearLimiter_paperMC_of_mem_Icc ha hb
    (by rintro rfl rfl; norm_num) fun hpos hab ↦ by
      rw [mul_min_of_nonneg _ _ hpos.le, mul_min_of_nonneg _ _ hpos.le]
      congr 1; · field_simp [hab]
      congr 1; · ring
      field_simp [hab]; ring
/-- Slope vector $(2, 2, -1, 1, -2, -2)$ representing Superbee on `paperLimiterNodes`. -/
def paperSuperbeeSlopes : Fin 6 → ℝ := ![2, 2, -1, 1, -2, -2]
theorem paperSuperbeeSlopes_def : paperSuperbeeSlopes = ![2, 2, -1, 1, -2, -2] := rfl
private lemma paperSuperbeeSlopes_rev (j : Fin 6) :
    paperSuperbeeSlopes j.rev = -paperSuperbeeSlopes j := by
  fin_cases j <;> simp [paperSuperbeeSlopes, Fin.rev]
/-- The Superbee piecewise-linear limiter on `paperLimiterNodes` is globally continuous. -/
theorem continuous_piecewiseLinearLimiter_paperSuperbee :
    Continuous (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) :=
  continuous_paperLimiter_of_rev paperSuperbeeSlopes_rev
/-- Symmetry $\Phi(1 - r) = \Phi(r)$ of the Superbee limiter on `paperLimiterNodes`. -/
theorem piecewiseLinearLimiter_paperSuperbee_symm (r : ℝ) :
    piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes (1 - r) =
      piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes r :=
  paperLimiter_symm_of_rev paperSuperbeeSlopes_rev r
private lemma piecewiseLinearLimiter_paperSuperbee_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes r =
      max (min (2 * r) (1 - r)) (min r (2 * (1 - r))) := by
  rw [← iUnion_Icc_breakpoints paperLimiterNodes_zero paperLimiterNodes_last
    strictMono_paperLimiterNodes, Set.mem_iUnion] at hr; obtain ⟨k, hk⟩ := hr
  rw [piecewiseLinearLimiter_of_mem_Icc strictMono_paperLimiterNodes paperSuperbeeSlopes hk,
    limiterNodeVal_def, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases k <;> norm_num [Set.mem_Icc, paperLimiterNodes, paperSuperbeeSlopes] at hk ⊢
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- On $a, b \ge 0$, `paperSuperbeeSlopes` reproduces Superbee $\max(\min(2a, b), \min(a, 2b))$. -/
theorem reconstructedSlope_paperSuperbee {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    reconstructedSlope (piecewiseLinearLimiter paperLimiterNodes paperSuperbeeSlopes) a b =
      max (min (2 * a) b) (min a (2 * b)) :=
  reconstructedSlope_paper_of_nonneg piecewiseLinearLimiter_paperSuperbee_of_mem_Icc ha hb
    (by rintro rfl rfl; norm_num) fun hpos hab ↦ by
      rw [mul_max_of_nonneg _ _ hpos.le, mul_min_of_nonneg _ _ hpos.le,
        mul_min_of_nonneg _ _ hpos.le]
      (congr 1 <;> congr 1 <;> field_simp [hab]) <;> ring
end ParameterSpaceAndClassicalLimiters
end Papers.arxiv_2609_32887
