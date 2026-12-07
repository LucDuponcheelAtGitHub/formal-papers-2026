module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05839.DifferentialLayer
public import Papers.arxiv_2608_05839.JumpBVMeasure

/-!
# Feature Extraction Perspective: Differential Layer vs. Unscaled Convolution at Jumps

Formalization of the finite-difference and unscaled-convolution jump analysis in Subsection 4.1
("Feature extraction perspective", `main.tex:581-596`) and Example `aa_ex:jumpexample` of Auras,
Burger, Kabri, Moeller, and Schopf-Kuester, *A neural operator view on U-Nets for inverse imaging
problems* (`arXiv:2608.05839v1`). The $BV(\Omega)$ characterization, distributional derivative
Radon measure $Du$, and exact Borel-set Gauss--Green formulas (`main.tex:549-580`) are formalized
in `Papers.arxiv_2608_05839.JumpBVMeasure` and re-exported publicly here.

1. **Differential layer vs. unscaled convolution at jumps** (`main.tex:581-596`):
   `jumpDiffKernelHoriz` ($\kappa = (0, 1, -1)^T$, $+\partial_1 u$) and `jumpDiffKernelVert`
   (negated second-axis kernel `(0, 1) ↦ 1`, `(0, 0) ↦ -1`, $-\partial_2 u$), interior constancy
   away from $\partial B_{1/4}(0)$, coordinate-sign boundary limits on $\|i/n\| = 1/4$, boundary
   jump divergence of $\|\mathrm{Diff}^n(\kappa, u^n)\|_\infty$ as $n \to \infty$ for both kernels,
   unscaled convolution jump height $\pm c$ for both kernels, vanishing interior limit of unscaled
   convolution for `smoothRadialFun` for both kernels, and concrete $n = 4$ and $n = 5, c = 2$
   numerical witnesses.

## Formalization Notes

* In Example `aa_ex:jumpexample` (`main.tex` lines 581–595), the manuscript states that
  `lim_{l → ∞} Diff^{l·n}(κ, u^{l·n})_{l·i} = ∂₁u(i/n)` holds for `κ = (0, 1, -1)^T` "as long as
  `i > 0` or `‖i/n‖ ≠ 1/4`. However, if `i ≤ 0` and `‖i/n‖ = 4`, the differential layer
  approximates the jump and the above limit is infinity," and then evaluates the jump at
  `‖i/n‖ ≥ 1/4` and `‖(i₁, i₂ - 1)/n‖ < 1/4` with output `n * c` (line 589) and `c` (line 595).
  Several domain, kernel-orientation, and sign details are formalized sharply:
  1. **`1/4` vs. `4`**: Every `i ∈ [n]^2` satisfies `‖i/n‖ < 1 < 4`
     (`norm_gridPoint_lt_four_of_mem`), so `‖i/n‖ = 4` is vacuous on `[n]^2`; the actual jump
     circle is `‖i/n‖ = 1/4`.
  2. **Kernel orientation and sign (`main.tex:581` vs. `main.tex:589, 595`)**: Under the
     $3 \times 3$ matrix convention of `DifferentialLayer.lean` (`dirDerivKernel`, matching Example
     `aa_ex:dirderivative`, `main.tex:536-546`, where `(0, 0)` is the center entry, `j.1` is the
     row index, and `j.2` is the column index), the literal column kernel `κ = (0, 1, -1)^T` from
     `main.tex:581` is `jumpDiffKernelHoriz` (`dirDerivKernel 0 1 0`: `(0, 0) ↦ 1`, `(1, 0) ↦ -1`,
     `kernelMoment = (1, 0)`, approximating `+∂₁u`), which evaluates to
     `n * (u^n_i - u^n_{(i₁ - 1, i₂)})`. No axis rotation, transpose, or reflection of
     `(0, 1, -1)^T` changes the center entry `(0, 0)` from `+1` to `-1`. By contrast, the jump
     formula in `main.tex:589, 595` (`‖i/n‖ ≥ 1/4`, `‖(i₁, i₂ - 1)/n‖ < 1/4` giving `+n * c` and
     `+c`) shifts the second coordinate and flips the sign to `u^n_{(i₁, i₂ - 1)} - u^n_i`,
     corresponding to the negated second-axis kernel `jumpDiffKernelVert` (`(0, 1) ↦ 1`,
     `(0, 0) ↦ -1`, i.e., `dirDerivKernel (-1) 0 0` or the negated horizontal row `(0, -1, 1)`
     approximating `-∂₂u`). Moreover, because `u = c · 1_{closedBall 0 (1/4)}` takes value `c` on
     `‖x‖ ≤ 1/4` and `0` on `‖x‖ > 1/4`, the exact positive jump occurs at `1/4 < ‖i/n‖` and
     `‖(i₁, i₂ - 1)/n‖ ≤ 1/4` for `jumpDiffKernelVert`, and at `‖i/n‖ ≤ 1/4` and
     `1/4 < ‖(i₁ - 1, i₂)/n‖` for `jumpDiffKernelHoriz`.
  3. **Coordinate-sign vs. componentwise-sign and `-∞` vs. `+∞`**: On `‖i/n‖ = 1/4`, the limit
     for `jumpDiffKernelHoriz` (`κ = (0, 1, -1)^T`, `+∂₁u`) depends solely on `i.1`: it converges
     to `0` whenever `0 < i.1` (including `i = (1, 0)` on `n = 4`, where `i > 0` fails
     componentwise) and diverges to `+∞` (`Filter.atTop`, as `(l * n) * c` for `c > 0`) whenever
     `i.1 ≤ 0` (including points with `i.1 ≤ 0, i.2 > 0`). Analogously, `jumpDiffKernelVert`
     (`-∂₂u`) depends solely on `i.2`: it vanishes for `0 < i.2`, and for `i.2 ≤ 0` and `c > 0`
     equals `-((l * n) * c)` which diverges to `-∞` (`Filter.atBot`) while its magnitude diverges
     to `+∞` (`Filter.atTop`).
-/

public section

open scoped BigOperators InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2608_05839


/-! ### 3. Differential Layer vs. Unscaled Convolution at Jumps -/

section JumpConvolutionAnalysis

/-- Negated second-axis finite-difference kernel realizing the shifted difference
$u_{(i_1, i_2 - 1)} - u_{(i_1, i_2)}$ from Example `aa_ex:jumpexample` (`main.tex:589, 595`):
`(0, 1) ↦ 1`, `(0, 0) ↦ -1`, and `0` elsewhere (`dirDerivKernel (-1) 0 0`, approximating
$-\partial_2 u$; distinct from the literal column kernel `(0, 1, -1)^T`, which is
`jumpDiffKernelHoriz`). -/
def jumpDiffKernelVert (j : ℤ × ℤ) : ℝ :=
  if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0

theorem jumpDiffKernelVert_def :
    jumpDiffKernelVert = fun j ↦ if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0 := by
  rfl

@[simp, grind =] theorem jumpDiffKernelVert_apply (j : ℤ × ℤ) :
    jumpDiffKernelVert j = if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0 := by
  rfl

theorem jumpDiffKernelVert_eq_dirDerivKernel :
    jumpDiffKernelVert = dirDerivKernel (-1) 0 0 := by
  ext j
  by_cases h0 : j = (0, 0)
  · simp [h0]
  · by_cases h1 : j = (0, 1)
    · simp [h1]
    · by_cases h2 : j = (1, 0) <;> simp [h0, h1, h2]

theorem kernelSum_jumpDiffKernelVert : kernelSum 3 jumpDiffKernelVert = 0 := by
  rw [jumpDiffKernelVert_eq_dirDerivKernel, kernelSum_dirDerivKernel]

theorem kernelMoment_jumpDiffKernelVert :
    kernelMoment 3 jumpDiffKernelVert = WithLp.toLp 2 ![(0 : ℝ), -1] := by
  rw [jumpDiffKernelVert_eq_dirDerivKernel, kernelMoment_dirDerivKernel]

/-- Literal column finite-difference kernel $\kappa = (0, 1, -1)^T$ (`dirDerivKernel 0 1 0`,
`(0, 0) ↦ 1`, `(1, 0) ↦ -1`, `0` elsewhere) approximating $+\partial_1 u$ in Example
`aa_ex:jumpexample` (`main.tex:581`). -/
def jumpDiffKernelHoriz (j : ℤ × ℤ) : ℝ :=
  dirDerivKernel 0 1 0 j

theorem jumpDiffKernelHoriz_def :
    jumpDiffKernelHoriz = dirDerivKernel 0 1 0 := by
  rfl

@[simp, grind =] theorem jumpDiffKernelHoriz_apply (j : ℤ × ℤ) :
    jumpDiffKernelHoriz j = dirDerivKernel 0 1 0 j := by
  rfl

theorem kernelSum_jumpDiffKernelHoriz : kernelSum 3 jumpDiffKernelHoriz = 0 :=
  kernelSum_dirDerivKernel 0 1 0

theorem kernelMoment_jumpDiffKernelHoriz :
    kernelMoment 3 jumpDiffKernelHoriz = WithLp.toLp 2 ![(1 : ℝ), 0] :=
  kernelMoment_dirDerivKernel 0 1 0

private lemma sum_three_int (f : ℤ → ℝ) :
    ∑ a ∈ ({-1, 0, 1} : Finset ℤ), f a = f (-1) + f 0 + f 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Closed-form evaluation of `discConvZero 3 n jumpDiffKernelVert u i` for `i ∈ [n]^2`:
`zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i`. -/
theorem discConvZero_jumpDiffKernelVert_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero 3 n jumpDiffKernelVert u i =
      zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i := by
  rw [discConvZero_of_mem _ _ _ _ hi, centeredBoxFinset_def, centeredIndexFinset_three,
    Finset.sum_product]
  simp only [sum_three_int, jumpDiffKernelVert_apply, Prod.mk.injEq]
  norm_num [show i - (0, 1) = (i.1, i.2 - 1) from Prod.ext (sub_zero _) rfl,
    show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _)]
  split_ifs <;> ring

/-- Closed-form evaluation of `diffConvLayer n 3 jumpDiffKernelVert u i` for `i ∈ [n]^2`. -/
theorem diffConvLayer_jumpDiffKernelVert_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    diffConvLayer n 3 jumpDiffKernelVert u i =
      (n : ℝ) * (zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i) := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelVert,
    discConvZero_jumpDiffKernelVert_of_mem u hi]

/-- Closed-form evaluation of `discConvZero 3 n jumpDiffKernelHoriz u i` for `i ∈ [n]^2`:
`zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2)`. -/
theorem discConvZero_jumpDiffKernelHoriz_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero 3 n jumpDiffKernelHoriz u i =
      zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2) := by
  rw [discConvZero_of_mem _ _ _ _ hi, centeredBoxFinset_def, centeredIndexFinset_three,
    Finset.sum_product]
  simp only [sum_three_int, jumpDiffKernelHoriz_apply, dirDerivKernel_apply, Prod.mk.injEq,
    sub_eq_add_neg]
  norm_num [show i + (-1, 0) = (-1 + i.1, i.2) from Prod.ext (add_comm _ _) (add_zero _),
    show i + (0, 0) = i from Prod.ext (add_zero _) (add_zero _)]
  split_ifs with h1 h2
  · rw [add_comm (-1 : ℤ) i.1]
  · exfalso; omega
  · exfalso; omega
  · ring

/-- Closed-form evaluation of `diffConvLayer n 3 jumpDiffKernelHoriz u i` for `i ∈ [n]^2`. -/
theorem diffConvLayer_jumpDiffKernelHoriz_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    diffConvLayer n 3 jumpDiffKernelHoriz u i =
      (n : ℝ) * (zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2)) := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelHoriz,
    discConvZero_jumpDiffKernelHoriz_of_mem u hi]

private lemma mul_mem_centeredBoxFinset_jump {l n : ℕ} (hl : 0 < l) (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
  have h := (mem_centeredBoxFinset n i).mp hi
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  refine (mem_centeredBoxFinset (l * n) _).mpr ⟨?_, ?_⟩
  · have h1 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp h.1
    have hdiv : (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.1 : ℝ) / n := by
      push_cast; field_simp
    exact (mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl hn)).mpr (by rwa [hdiv])
  · have h2 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp h.2
    have hdiv : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
      push_cast; field_simp
    exact (mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl hn)).mpr (by rwa [hdiv])

private lemma norm_gridPoint_sub_unit_le {l n : ℕ} (hl : 0 < l) (hn : 0 < n)
    (i d : ℤ × ℤ) (hd : ‖WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)]‖ ≤ 1) :
    ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i‖ ≤
      1 / ((l * n : ℕ) : ℝ) := by
  have hln_pos : (0 : ℝ) < ((l * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hl hn)
  have hdiff :
      gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i =
        (-(((l * n : ℕ) : ℝ)⁻¹)) • WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)] := by
    rw [gridPoint_sub, gridPoint_mul_left hl.ne' i, sub_sub_cancel_left]
    ext k; fin_cases k <;> simp [div_eq_inv_mul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hln_pos), one_div]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hln_pos.le) hd

private lemma eventually_sampleGrid_jumpIndicatorFun_eq_const {c : ℝ} {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hnorm : ‖gridPoint n i‖ ≠ 1 / 4)
    (d : ℤ × ℤ) (hd : ‖WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)]‖ ≤ 1) :
    ∀ᶠ l : ℕ in Filter.atTop,
      sampleGrid (jumpIndicatorFun c) (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) =
        jumpIndicatorFun c (gridPoint n i) := by
  have hpos : 0 < |‖gridPoint n i‖ - 1 / 4| := abs_pos.mpr (sub_ne_zero.mpr hnorm)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|))
  refine Filter.eventually_atTop.mpr ⟨max 1 L, fun l hl ↦ ?_⟩
  have hl1 : 0 < l := lt_of_lt_of_le Nat.zero_lt_one ((max_le_iff.mp hl).1)
  have hlL : (L : ℝ) ≤ l := Nat.cast_le.mpr ((max_le_iff.mp hl).2)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hstep_lt : 1 / ((l * n : ℕ) : ℝ) < |‖gridPoint n i‖ - 1 / 4| := by
    rw [Nat.cast_mul, div_lt_iff₀ (mul_pos hlR hnR)]
    have h1 : 1 < (L : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) :=
      (div_lt_iff₀ (mul_pos hnR hpos)).mp hL
    have h2 : (L : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) ≤
        (l : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) :=
      mul_le_mul_of_nonneg_right hlL (mul_nonneg hnR.le hpos.le)
    linarith
  have hdist := (norm_gridPoint_sub_unit_le hl1 hn i d hd).trans_lt hstep_lt
  simp only [sampleGrid_apply]
  rcases lt_or_gt_of_ne hnorm with hlt | hgt
  · have hmem0 : gridPoint n i ∈ jumpDiskSet := mem_jumpDiskSet.mpr hlt.le
    have hmem1 : gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) ∈ jumpDiskSet := by
      rw [mem_jumpDiskSet]
      have htri : ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ ≤
          ‖gridPoint n i‖ +
            ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i‖ :=
        norm_le_insert' _ _
      have habs : |‖gridPoint n i‖ - 1 / 4| = 1 / 4 - ‖gridPoint n i‖ := by
        linarith [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    rw [jumpIndicatorFun_of_mem c hmem1, jumpIndicatorFun_of_mem c hmem0]
  · have hnmem0 : gridPoint n i ∉ jumpDiskSet := by
      rw [mem_jumpDiskSet, not_le]
      exact hgt
    have hnmem1 : gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) ∉ jumpDiskSet := by
      rw [mem_jumpDiskSet, not_le]
      have htri : ‖gridPoint n i‖ ≤
          ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ +
            ‖gridPoint n i - gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ :=
        norm_le_insert' _ _
      rw [norm_sub_rev] at htri
      have habs : |‖gridPoint n i‖ - 1 / 4| = ‖gridPoint n i‖ - 1 / 4 :=
        abs_of_pos (sub_pos.mpr hgt)
      linarith
    rw [jumpIndicatorFun_of_notMem c hnmem1, jumpIndicatorFun_of_notMem c hnmem0]

private lemma norm_zero_pair_le_one :
    ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]‖ ≤ 1 := by
  have h0 : WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext k; fin_cases k <;> simp
  rw [h0, norm_zero]
  exact zero_le_one

/-- **Interior constancy of `diffConvLayer` with `jumpDiffKernelVert`** (lines 581–585):
for any $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$,
$\mathrm{Diff}^{l \cdot n}(\kappa_{\mathrm{vert}}, u^{l \cdot n})_{l \cdot i} = 0$ for all
sufficiently large $l$, and hence converges to $0$ as $l \to \infty$. -/
theorem eventually_diffConvLayer_jumpDiffKernelVert_eq_zero (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    ∀ᶠ l : ℕ in Filter.atTop,
      diffConvLayer (l * n) 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) (l * n))
        ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 := by
  have hd1 : ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hev0 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 0)
    norm_zero_pair_le_one
  have hev1 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 1) hd1
  filter_upwards [Filter.eventually_ge_atTop 4, hev0, hev1] with l hl h0 h1
  have hl1 : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  rw [diffConvLayer_jumpDiffKernelVert_of_mem _ hli]
  have hsub0 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 0)) = ((l : ℤ) * i.1, (l : ℤ) * i.2) :=
    Prod.ext (sub_zero _) (sub_zero _)
  have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 1)) =
      ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) :=
    Prod.ext (sub_zero _) rfl
  rw [hsub0] at h0
  rw [hsub1] at h1
  rw [zeroPadGrid_of_mem _ _ hli, h0]
  by_cases hmem1 : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n)
  · rw [zeroPadGrid_of_mem _ _ hmem1, h1, sub_self, mul_zero]
  · have hnmem_disk : gridPoint n i ∉ jumpDiskSet := by
      intro hmem
      have h0le := mem_jumpDiskSet.mp hmem
      have hgrid_eq : gridPoint n i ∈ omegaSet :=
        jumpDiskSet_subset_omegaSet (jumpDiskSet_def ▸ hmem)
      have h1_ioo := (mem_omegaSet.mp hgrid_eq).2
      simp only [gridPoint_apply_one, Set.mem_Ioo] at h1_ioo
      have hmem_box : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n) := by
        rw [mem_centeredBoxFinset,
          mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        dsimp only
        rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        have hdiv0 : (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.1 : ℝ) / n := by
          push_cast; field_simp
        have hdiv1 : (((l : ℤ) * i.2 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
            (i.2 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
          push_cast; field_simp
        have hbase := (mem_centeredBoxFinset n i).mp hi
        have hbase0 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp hbase.1
        refine ⟨by rwa [hdiv0], ?_⟩
        rw [hdiv1]
        have h1_ge : -(1 / 4 : ℝ) ≤ (i.2 : ℝ) / n := by
          have hcoord : |(i.2 : ℝ) / n| ≤ ‖gridPoint n i‖ := by
            simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_one] using
              PiLp.norm_apply_le (gridPoint n i) (1 : Fin 2)
          exact (abs_le.mp (hcoord.trans h0le)).1
        have hln4R : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul hl hn)
        have hstep4 : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hln4R
        have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith [h1_ioo.2]⟩
      exact hmem1 hmem_box
    rw [zeroPadGrid_of_notMem _ _ hmem1, jumpIndicatorFun_of_notMem c hnmem_disk, sub_self,
      mul_zero]

/-- Every grid point $i/n$ with $i \in [n]^2$ satisfies $\|i/n\| < 1 < 4$ (so the threshold
$\|i/n\| = 4$ written at `main.tex` line 585 is vacuous on $[n]^2$, whereas the true circle is
$\|i/n\| = 1/4$). -/
theorem norm_gridPoint_lt_four_of_mem {n : ℕ} {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    ‖gridPoint n i‖ < 1 ∧ ‖gridPoint n i‖ ≠ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hi
  · have hmem := (mem_centeredBoxFinset n i).mp hi
    have h0 := abs_div_le_half_of_mem_centeredIndexFinset (n := n) hmem.1
    have h1 := abs_div_le_half_of_mem_centeredIndexFinset (n := n) hmem.2
    have hsq : ‖gridPoint n i‖ ^ 2 ≤ 1 / 2 := by
      rw [norm_sq_gridPoint]
      have ha : ((i.1 : ℝ) / n) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs ((i.1 : ℝ) / n)]
        nlinarith [abs_nonneg ((i.1 : ℝ) / n)]
      have hb : ((i.2 : ℝ) / n) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs ((i.2 : ℝ) / n)]
        nlinarith [abs_nonneg ((i.2 : ℝ) / n)]
      linarith
    have hlt1 : ‖gridPoint n i‖ < 1 := by
      nlinarith [norm_nonneg (gridPoint n i)]
    exact ⟨hlt1, ne_of_lt (by linarith)⟩

theorem tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((eventually_diffConvLayer_jumpDiffKernelVert_eq_zero c hn hi hnorm).mono fun _ h ↦ h.symm)

theorem tendsto_discConvZero_jumpDiffKernelVert_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_diffConvLayer_jumpDiffKernelVert_eq_zero c hn hi hnorm] with l hl hdiff
  rw [diffConvLayer_eq_of_kernelSum_zero (l * n) 3 kernelSum_jumpDiffKernelVert] at hdiff
  have hln_ne : ((l * n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_le_iff.mp hl) hn).ne'
  exact ((mul_eq_zero.mp hdiff).resolve_left hln_ne).symm

/-- **Interior constancy with `jumpDiffKernelHoriz`** (lines 581–585):
for any $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$,
$\mathrm{Diff}^{l \cdot n}(\kappa_{\mathrm{horiz}}, u^{l \cdot n})_{l \cdot i} \to 0$ as
$l \to \infty$. -/
theorem tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelHoriz
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hd1 : ‖WithLp.toLp 2 ![((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hev0 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 0)
    norm_zero_pair_le_one
  have hev1 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (1, 0) hd1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4, hev0, hev1] with l hl h0 h1
  have hl1 : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  rw [diffConvLayer_jumpDiffKernelHoriz_of_mem _ hli]
  have hsub0 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 0)) = ((l : ℤ) * i.1, (l : ℤ) * i.2) :=
    Prod.ext (sub_zero _) (sub_zero _)
  have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (1, 0)) =
      ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) :=
    Prod.ext rfl (sub_zero _)
  rw [hsub0] at h0
  rw [hsub1] at h1
  rw [zeroPadGrid_of_mem _ _ hli, h0]
  by_cases hmem1 : ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n)
  · rw [zeroPadGrid_of_mem _ _ hmem1, h1, sub_self, mul_zero]
  · have hnmem_disk : gridPoint n i ∉ jumpDiskSet := by
      intro hmem
      have h0le := mem_jumpDiskSet.mp hmem
      have hgrid_eq : gridPoint n i ∈ omegaSet :=
        jumpDiskSet_subset_omegaSet (jumpDiskSet_def ▸ hmem)
      have h0_ioo := (mem_omegaSet.mp hgrid_eq).1
      simp only [gridPoint_apply_zero, Set.mem_Ioo] at h0_ioo
      have hmem_box : ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
        rw [mem_centeredBoxFinset,
          mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        dsimp only
        rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        have hdiv0 : (((l : ℤ) * i.1 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
            (i.1 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
          push_cast; field_simp
        have hdiv1 : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
          push_cast; field_simp
        have hbase := (mem_centeredBoxFinset n i).mp hi
        have hbase1 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp hbase.2
        refine ⟨?_, by rwa [hdiv1]⟩
        rw [hdiv0]
        have h0_ge : -(1 / 4 : ℝ) ≤ (i.1 : ℝ) / n := by
          have hcoord : |(i.1 : ℝ) / n| ≤ ‖gridPoint n i‖ := by
            simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_zero] using
              PiLp.norm_apply_le (gridPoint n i) (0 : Fin 2)
          exact (abs_le.mp (hcoord.trans h0le)).1
        have hln4R : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul hl hn)
        have hstep4 : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hln4R
        have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith [h0_ioo.2]⟩
      exact hmem1 hmem_box
    rw [zeroPadGrid_of_notMem _ _ hmem1, jumpIndicatorFun_of_notMem c hnmem_disk, sub_self,
      mul_zero]

/-- **Unscaled interior vanishing for `jumpDiffKernelHoriz`** (`main.tex` lines 591–595):
for any $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$,
$(\kappa_{\mathrm{horiz}} * u^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$. -/
theorem tendsto_discConvZero_jumpDiffKernelHoriz_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelHoriz
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hinv : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_mul] using
        Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hmul
  have hprod := hinv.mul (tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_ne c hn hi hnorm)
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  rw [diffConvLayer_eq_of_kernelSum_zero (l * n) 3 kernelSum_jumpDiffKernelHoriz]
  have hln_ne : ((l * n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_le_iff.mp hl) hn).ne'
  rw [inv_mul_cancel_left₀ hln_ne]

private lemma four_le_of_norm_gridPoint_eq_quarter {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ}
    (hnorm : ‖gridPoint n i‖ = 1 / 4) : 4 ≤ n := by
  by_contra hlt
  have hsq := norm_sq_gridPoint n i
  rw [hnorm] at hsq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnat : (n : ℝ) ^ 2 = 16 * ((i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2) := by
    field_simp at hsq
    linarith
  have hint : (n : ℤ) ^ 2 = 16 * (i.1 ^ 2 + i.2 ^ 2) := by exact_mod_cast hnat
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

private lemma shift_horiz_mem_centeredBoxFinset_of_norm_eq_quarter {l n : ℕ} (hl : 1 ≤ l)
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) :
    ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
  have hlpos : 0 < l := by omega
  have hln_pos : 0 < l * n := Nat.mul_pos hlpos hn
  have h4n : 4 ≤ n := four_le_of_norm_gridPoint_eq_quarter hn hnorm
  have h4ln : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ l * n)
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hli_mem := (mem_centeredBoxFinset (l * n) _).mp hli
  refine (mem_centeredBoxFinset (l * n) _).mpr ⟨?_, hli_mem.2⟩
  rw [mem_centeredIndexFinset_iff_div_mem_Ico hln_pos]
  have hdiv : (((l : ℤ) * i.1 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
      (i.1 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlpos.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp
  have hcoord : |(i.1 : ℝ) / n| ≤ 1 / 4 := by
    have := PiLp.norm_apply_le (gridPoint n i) (0 : Fin 2)
    simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_zero, hnorm] using this
  have hbd := abs_le.mp hcoord
  have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
  have hstep_le : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4ln
  rw [hdiv]
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

private lemma shift_vert_mem_centeredBoxFinset_of_norm_eq_quarter {l n : ℕ} (hl : 1 ≤ l)
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) :
    ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n) := by
  have hlpos : 0 < l := by omega
  have hln_pos : 0 < l * n := Nat.mul_pos hlpos hn
  have h4n : 4 ≤ n := four_le_of_norm_gridPoint_eq_quarter hn hnorm
  have h4ln : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ l * n)
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hli_mem := (mem_centeredBoxFinset (l * n) _).mp hli
  refine (mem_centeredBoxFinset (l * n) _).mpr ⟨hli_mem.1, ?_⟩
  rw [mem_centeredIndexFinset_iff_div_mem_Ico hln_pos]
  have hdiv : (((l : ℤ) * i.2 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
      (i.2 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlpos.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp
  have hcoord : |(i.2 : ℝ) / n| ≤ 1 / 4 := by
    have := PiLp.norm_apply_le (gridPoint n i) (1 : Fin 2)
    simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_one, hnorm] using this
  have hbd := abs_le.mp hcoord
  have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
  have hstep_le : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4ln
  rw [hdiv]
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

private lemma norm_sq_gridPoint_shift_horiz {l n : ℕ} (hl : 1 ≤ l) (hn : 0 < n) {i : ℤ × ℤ}
    (hnorm : ‖gridPoint n i‖ = 1 / 4) :
    ‖gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2)‖ ^ 2 =
      (1 / 4 : ℝ) ^ 2 + (-2 * ((l : ℤ) * i.1 : ℝ) + 1) / (((l * n : ℕ) : ℝ) ^ 2) := by
  have hlpos : 0 < l := by omega
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlpos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq := norm_sq_gridPoint n i
  rw [hnorm] at hsq
  have h16 : (i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2 = (n : ℝ) ^ 2 / 16 := by
    field_simp at hsq
    linarith
  rw [norm_sq_gridPoint]
  push_cast
  have hnum :
      (((l : ℝ) * (i.1 : ℝ) - 1) / ((l : ℝ) * (n : ℝ))) ^ 2 +
        ((l : ℝ) * (i.2 : ℝ) / ((l : ℝ) * (n : ℝ))) ^ 2 =
      ((i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2) / (n : ℝ) ^ 2 +
        (-2 * ((l : ℝ) * (i.1 : ℝ)) + 1) / ((l : ℝ) * (n : ℝ)) ^ 2 := by
    field_simp
    ring
  rw [hnum, h16]
  field_simp
  ring

private lemma norm_sq_gridPoint_shift_vert {l n : ℕ} (hl : 1 ≤ l) (hn : 0 < n) {i : ℤ × ℤ}
    (hnorm : ‖gridPoint n i‖ = 1 / 4) :
    ‖gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1)‖ ^ 2 =
      (1 / 4 : ℝ) ^ 2 + (-2 * ((l : ℤ) * i.2 : ℝ) + 1) / (((l * n : ℕ) : ℝ) ^ 2) := by
  have hlpos : 0 < l := by omega
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlpos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq := norm_sq_gridPoint n i
  rw [hnorm] at hsq
  have h16 : (i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2 = (n : ℝ) ^ 2 / 16 := by
    field_simp at hsq
    linarith
  rw [norm_sq_gridPoint]
  push_cast
  have hnum :
      ((l : ℝ) * (i.1 : ℝ) / ((l : ℝ) * (n : ℝ))) ^ 2 +
        (((l : ℝ) * (i.2 : ℝ) - 1) / ((l : ℝ) * (n : ℝ))) ^ 2 =
      ((i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2) / (n : ℝ) ^ 2 +
        (-2 * ((l : ℝ) * (i.2 : ℝ)) + 1) / ((l : ℝ) * (n : ℝ)) ^ 2 := by
    field_simp
    ring
  rw [hnum, h16]
  field_simp
  ring

/-- **Boundary-circle vanishing for `jumpDiffKernelHoriz` (`+∂₁u`)** (`main.tex` line 585):
for `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `0 < i.1`,
`Diff^{l·n}(κ_horiz, u^{l·n})_{l·i} = 0` for every `l ≥ 1`. -/
theorem diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi1 : 0 < i.1) {l : ℕ} (hl : 1 ≤ l) :
    diffConvLayer (l * n) 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) (l * n))
      ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 := by
  have hlpos : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hshift := shift_horiz_mem_centeredBoxFinset_of_norm_eq_quarter hl hn hi hnorm
  rw [diffConvLayer_jumpDiffKernelHoriz_of_mem _ hli, zeroPadGrid_of_mem _ _ hli,
    zeroPadGrid_of_mem _ _ hshift, sampleGrid_apply, sampleGrid_apply]
  have hmem0 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet, gridPoint_mul_left hlpos.ne' i, hnorm]
  have hmem1 : gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet]
    have hsq := norm_sq_gridPoint_shift_horiz hl hn hnorm
    have hneg : (-2 * ((l : ℤ) * i.1 : ℝ) + 1) < 0 := by
      have : (1 : ℝ) ≤ ((l : ℤ) * i.1 : ℝ) := by exact_mod_cast (by nlinarith : (1 : ℤ) ≤ l * i.1)
      linarith
    have hden : (0 : ℝ) < (((l * n : ℕ) : ℝ) ^ 2) := by positivity
    have hlt : ‖gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hsq]
      linarith [div_neg_of_neg_of_pos hneg hden]
    nlinarith [norm_nonneg (gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2))]
  rw [jumpIndicatorFun_of_mem c hmem0, jumpIndicatorFun_of_mem c hmem1, sub_self, mul_zero]

theorem eventually_diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos (c : ℝ)
    {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi1 : 0 < i.1) :
    ∀ᶠ l : ℕ in Filter.atTop,
      diffConvLayer (l * n) 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) (l * n))
        ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 :=
  Filter.eventually_atTop.mpr
    ⟨1, fun _ hl ↦ diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos
      c hn hi hnorm hi1 hl⟩

theorem tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi1 : 0 < i.1) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelHoriz
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((eventually_diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos
      c hn hi hnorm hi1).mono fun _ h ↦ h.symm)

/-- **Boundary-circle jump evaluation for `jumpDiffKernelHoriz` (`+∂₁u`)** (`main.tex` line 585):
for `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `i.1 ≤ 0`,
`Diff^{l·n}(κ_horiz, u^{l·n})_{l·i} = (l * n) * c` for every `l ≥ 1`. -/
theorem diffConvLayer_jumpDiffKernelHoriz_eq_of_norm_eq_quarter_of_nonpos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi1 : i.1 ≤ 0) {l : ℕ} (hl : 1 ≤ l) :
    diffConvLayer (l * n) 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) (l * n))
      ((l : ℤ) * i.1, (l : ℤ) * i.2) = (l * n : ℝ) * c := by
  have hlpos : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hshift := shift_horiz_mem_centeredBoxFinset_of_norm_eq_quarter hl hn hi hnorm
  rw [diffConvLayer_jumpDiffKernelHoriz_of_mem _ hli, zeroPadGrid_of_mem _ _ hli,
    zeroPadGrid_of_mem _ _ hshift, sampleGrid_apply, sampleGrid_apply]
  have hmem0 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet, gridPoint_mul_left hlpos.ne' i, hnorm]
  have hnmem1 : gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    have hsq := norm_sq_gridPoint_shift_horiz hl hn hnorm
    have hpos_num : (0 : ℝ) < (-2 * ((l : ℤ) * i.1 : ℝ) + 1) := by
      have : ((l : ℤ) * i.1 : ℝ) ≤ 0 := by
        exact_mod_cast Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hi1
      linarith
    have hden : (0 : ℝ) < (((l * n : ℕ) : ℝ) ^ 2) := by positivity
    have hgt : (1 / 4 : ℝ) ^ 2 < ‖gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2)‖ ^ 2 := by
      rw [hsq]
      linarith [div_pos hpos_num hden]
    nlinarith [norm_nonneg (gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2))]
  rw [jumpIndicatorFun_of_mem c hmem0, jumpIndicatorFun_of_notMem c hnmem1, sub_zero, Nat.cast_mul]

/-- **Boundary-circle divergence for `jumpDiffKernelHoriz` (`+∂₁u`)** (`main.tex` line 585):
for `0 < c`, `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `i.1 ≤ 0`,
`Diff^{l·n}(κ_horiz, u^{l·n})_{l·i} → +∞` as `l → ∞`. -/
theorem tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_eq_quarter_of_nonpos {c : ℝ}
    (hc : 0 < c) {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi1 : i.1 ≤ 0) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelHoriz
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop Filter.atTop := by
  have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn) hc
  have hlim : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) * ((n : ℝ) * c)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hnc
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  rw [diffConvLayer_jumpDiffKernelHoriz_eq_of_norm_eq_quarter_of_nonpos c hn hi hnorm hi1 hl,
    mul_assoc]

/-- **Boundary-circle vanishing for `jumpDiffKernelVert` (`dirDerivKernel (-1) 0 0`, `-∂₂u`)**:
for `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `0 < i.2`,
`Diff^{l·n}(κ_vert, u^{l·n})_{l·i} = 0` for every `l ≥ 1`. -/
theorem diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : 0 < i.2) {l : ℕ} (hl : 1 ≤ l) :
    diffConvLayer (l * n) 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) (l * n))
      ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 := by
  have hlpos : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hshift := shift_vert_mem_centeredBoxFinset_of_norm_eq_quarter hl hn hi hnorm
  rw [diffConvLayer_jumpDiffKernelVert_of_mem _ hli, zeroPadGrid_of_mem _ _ hshift,
    zeroPadGrid_of_mem _ _ hli, sampleGrid_apply, sampleGrid_apply]
  have hmem0 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet, gridPoint_mul_left hlpos.ne' i, hnorm]
  have hmem1 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet]
    have hsq := norm_sq_gridPoint_shift_vert hl hn hnorm
    have hneg : (-2 * ((l : ℤ) * i.2 : ℝ) + 1) < 0 := by
      have : (1 : ℝ) ≤ ((l : ℤ) * i.2 : ℝ) := by exact_mod_cast (by nlinarith : (1 : ℤ) ≤ l * i.2)
      linarith
    have hden : (0 : ℝ) < (((l * n : ℕ) : ℝ) ^ 2) := by positivity
    have hlt : ‖gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hsq]
      linarith [div_neg_of_neg_of_pos hneg hden]
    nlinarith [norm_nonneg (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1))]
  rw [jumpIndicatorFun_of_mem c hmem1, jumpIndicatorFun_of_mem c hmem0, sub_self, mul_zero]

theorem eventually_diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos (c : ℝ)
    {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : 0 < i.2) :
    ∀ᶠ l : ℕ in Filter.atTop,
      diffConvLayer (l * n) 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) (l * n))
        ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 :=
  Filter.eventually_atTop.mpr
    ⟨1, fun _ hl ↦ diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos
      c hn hi hnorm hi2 hl⟩

theorem tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : 0 < i.2) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((eventually_diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos
      c hn hi hnorm hi2).mono fun _ h ↦ h.symm)

/-- **Boundary-circle jump evaluation for `jumpDiffKernelVert` (`dirDerivKernel (-1) 0 0`,
`-∂₂u`)**: for `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `i.2 ≤ 0`,
`Diff^{l·n}(κ_vert, u^{l·n})_{l·i} = -((l * n) * c)` for every `l ≥ 1`. -/
theorem diffConvLayer_jumpDiffKernelVert_eq_of_norm_eq_quarter_of_nonpos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : i.2 ≤ 0) {l : ℕ} (hl : 1 ≤ l) :
    diffConvLayer (l * n) 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) (l * n))
      ((l : ℤ) * i.1, (l : ℤ) * i.2) = -((l * n : ℝ) * c) := by
  have hlpos : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hlpos hn hi
  have hshift := shift_vert_mem_centeredBoxFinset_of_norm_eq_quarter hl hn hi hnorm
  rw [diffConvLayer_jumpDiffKernelVert_of_mem _ hli, zeroPadGrid_of_mem _ _ hshift,
    zeroPadGrid_of_mem _ _ hli, sampleGrid_apply, sampleGrid_apply]
  have hmem0 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ jumpDiskSet := by
    rw [mem_jumpDiskSet, gridPoint_mul_left hlpos.ne' i, hnorm]
  have hnmem1 : gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    have hsq := norm_sq_gridPoint_shift_vert hl hn hnorm
    have hpos_num : (0 : ℝ) < (-2 * ((l : ℤ) * i.2 : ℝ) + 1) := by
      have : ((l : ℤ) * i.2 : ℝ) ≤ 0 := by
        exact_mod_cast Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hi2
      linarith
    have hden : (0 : ℝ) < (((l * n : ℕ) : ℝ) ^ 2) := by positivity
    have hgt : (1 / 4 : ℝ) ^ 2 < ‖gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1)‖ ^ 2 := by
      rw [hsq]
      linarith [div_pos hpos_num hden]
    nlinarith [norm_nonneg (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1))]
  rw [jumpIndicatorFun_of_notMem c hnmem1, jumpIndicatorFun_of_mem c hmem0, zero_sub, Nat.cast_mul]
  ring

/-- **Boundary-circle divergence for `jumpDiffKernelVert` (`dirDerivKernel (-1) 0 0`, `-∂₂u`)**:
for `0 < c`, `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `i.2 ≤ 0`,
`Diff^{l·n}(κ_vert, u^{l·n})_{l·i} → -∞`. -/
theorem tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos {c : ℝ}
    (hc : 0 < c) {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : i.2 ≤ 0) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop Filter.atBot := by
  have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn) hc
  have hlim : Filter.Tendsto (fun l : ℕ ↦ -((l : ℝ) * ((n : ℝ) * c)))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hnc)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  rw [diffConvLayer_jumpDiffKernelVert_eq_of_norm_eq_quarter_of_nonpos c hn hi hnorm hi2 hl,
    mul_assoc]

/-- **Boundary-circle magnitude divergence for `jumpDiffKernelVert`**:
for `0 < c`, `0 < n`, `i ∈ [n]^2` with `‖i/n‖ = 1/4` and `i.2 ≤ 0`,
`|Diff^{l·n}(κ_vert, u^{l·n})_{l·i}| → +∞`. -/
theorem tendsto_abs_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos {c : ℝ}
    (hc : 0 < c) {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hnorm : ‖gridPoint n i‖ = 1 / 4) (hi2 : i.2 ≤ 0) :
    Filter.Tendsto
      (fun l : ℕ ↦ |diffConvLayer (l * n) 3 jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2)|)
      Filter.atTop Filter.atTop := by
  have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn) hc
  have hlim : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) * ((n : ℝ) * c)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hnc
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  rw [diffConvLayer_jumpDiffKernelVert_eq_of_norm_eq_quarter_of_nonpos c hn hi hnorm hi2 hl,
    abs_neg, abs_of_pos (by have : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega); positivity),
    mul_assoc]

private lemma discConvZero_eq_of_diffConvLayer_eq {n m : ℕ} {κ u : (ℤ × ℤ) → ℝ}
    (hsum : kernelSum m κ = 0) (hn : 0 < n) {i : ℤ × ℤ} {v : ℝ}
    (h : diffConvLayer n m κ u i = (n : ℝ) * v) : discConvZero m n κ u i = v := by
  rw [diffConvLayer_eq_of_kernelSum_zero n m hsum] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

theorem tendsto_discConvZero_jumpDiffKernelHoriz_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ = 1 / 4)
    (hi1 : 0 < i.1) : Filter.Tendsto (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelHoriz
      (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have h := diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos c hn hi hnorm hi1
      hl
    exact (discConvZero_eq_of_diffConvLayer_eq kernelSum_jumpDiffKernelHoriz (Nat.mul_pos (by omega)
      hn) (by simpa only [mul_zero] using h)).symm)

theorem tendsto_discConvZero_jumpDiffKernelHoriz_of_norm_eq_quarter_of_nonpos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ = 1 / 4)
    (hi1 : i.1 ≤ 0) : Filter.Tendsto (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelHoriz
      (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 c) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have h := diffConvLayer_jumpDiffKernelHoriz_eq_of_norm_eq_quarter_of_nonpos c hn hi hnorm hi1 hl
    exact (discConvZero_eq_of_diffConvLayer_eq kernelSum_jumpDiffKernelHoriz (Nat.mul_pos (by omega)
      hn) (by simpa only [Nat.cast_mul] using h)).symm)

theorem tendsto_discConvZero_jumpDiffKernelVert_of_norm_eq_quarter_of_pos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ = 1 / 4)
    (hi2 : 0 < i.2) : Filter.Tendsto (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
      (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have h := diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos c hn hi hnorm
      hi2 hl
    exact (discConvZero_eq_of_diffConvLayer_eq kernelSum_jumpDiffKernelVert (Nat.mul_pos (by omega)
      hn) (by simpa only [mul_zero] using h)).symm)

theorem tendsto_discConvZero_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos (c : ℝ) {n : ℕ}
    (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ = 1 / 4)
    (hi2 : i.2 ≤ 0) : Filter.Tendsto (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
      (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 (-c)) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have h := diffConvLayer_jumpDiffKernelVert_eq_of_norm_eq_quarter_of_nonpos c hn hi hnorm hi2 hl
    exact (discConvZero_eq_of_diffConvLayer_eq kernelSum_jumpDiffKernelVert (Nat.mul_pos (by omega)
      hn) (by simpa only [Nat.cast_mul, mul_neg] using h)).symm)

/-- **Positive-jump evaluation for unscaled convolution** (line 595):
at any $i \in [n]^2$ with $(i_1, i_2 - 1) \in [n]^2$, $\|i/n\| > 1/4$, and
$\|(i_1, i_2 - 1)/n\| \le 1/4$, $(\kappa_{\mathrm{vert}} * u^n)_i = c$. -/
theorem discConvZero_jumpDiffKernelVert_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hgt : 1 / 4 < ‖gridPoint n i‖)
    (hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4) :
    discConvZero 3 n jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = c := by
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hi, zeroPadGrid_of_mem _ _ hi_prev,
    zeroPadGrid_of_mem _ _ hi, sampleGrid_apply, sampleGrid_apply]
  have hmem_prev : gridPoint n (i.1, i.2 - 1) ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle_prev
  have hnmem : gridPoint n i ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt
  rw [jumpIndicatorFun_of_mem c hmem_prev, jumpIndicatorFun_of_notMem c hnmem, sub_zero]

/-- **Positive-jump evaluation for `diffConvLayer`** (line 589):
at any positive jump $i \in [n]^2$, $\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)_i = n\,c$. -/
theorem diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hgt : 1 / 4 < ‖gridPoint n i‖)
    (hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4) :
    diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = (n : ℝ) * c := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelVert,
    discConvZero_jumpDiffKernelVert_eq_of_pos_jump c hi hi_prev hgt hle_prev]

/-- **Negative-jump evaluation for unscaled convolution** (line 595):
at any $i \in [n]^2$ with $(i_1, i_2 - 1) \in [n]^2$, $\|i/n\| \le 1/4$, and
$\|(i_1, i_2 - 1)/n\| > 1/4$, $(\kappa_{\mathrm{vert}} * u^n)_i = -c$. -/
theorem discConvZero_jumpDiffKernelVert_eq_of_neg_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hle : ‖gridPoint n i‖ ≤ 1 / 4)
    (hgt : 1 / 4 < ‖gridPoint n (i.1, i.2 - 1)‖) :
    discConvZero 3 n jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = -c := by
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hi, zeroPadGrid_of_mem _ _ hi_prev,
    zeroPadGrid_of_mem _ _ hi, sampleGrid_apply, sampleGrid_apply]
  have hnmem_prev : gridPoint n (i.1, i.2 - 1) ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt
  have hmem : gridPoint n i ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle
  rw [jumpIndicatorFun_of_notMem c hnmem_prev, jumpIndicatorFun_of_mem c hmem, zero_sub]

/-- **Existence of a boundary jump grid index for every $n \ge 5$** (line 589):
for every $n \ge 5$, $i_n = (0, \lfloor n/4 \rfloor + 1) \in [n]^2$ satisfies
$(i_{n,1}, i_{n,2} - 1) \in [n]^2$, $\|i_n / n\| > 1/4$, and $\|(i_{n,1}, i_{n,2} - 1)/n\| \le 1/4$,
so $\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)_{i_n} = n\,c$. -/
theorem exists_pos_jump_gridPoint (c : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    ∃ i ∈ centeredBoxFinset n,
      (i.1, i.2 - 1) ∈ centeredBoxFinset n ∧
      1 / 4 < ‖gridPoint n i‖ ∧
      ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4 ∧
      diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = (n : ℝ) * c := by
  let k : ℕ := n / 4
  let i : ℤ × ℤ := ((0 : ℤ), ((k + 1 : ℕ) : ℤ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : i ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hgt : 1 / 4 < ‖gridPoint n i‖ := by
    have hnorm : ‖gridPoint n i‖ = ((k + 1 : ℕ) : ℝ) / n := by
      rw [EuclideanSpace.norm_eq]
      simp only [i, gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
        Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two,
        Fin.isValue, zero_add]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hn_pos]
    have hnat : 1 * n < (k + 1) * 4 := by dsimp only [k]; omega
    exact_mod_cast hnat
  have hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4 := by
    have hnorm : ‖gridPoint n (i.1, i.2 - 1)‖ = (k : ℝ) / n := by
      have heq : (i.1, i.2 - 1) = ((0 : ℤ), (k : ℤ)) := by
        dsimp only [i]; push_cast; ext <;> simp
      rw [heq, EuclideanSpace.norm_eq]
      simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
        Int.cast_natCast, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
        Fin.sum_univ_two, Fin.isValue, zero_add]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    have hnat : k * 4 ≤ 1 * n := by dsimp only [k]; omega
    exact_mod_cast hnat
  exact ⟨i, hi, hi_prev, hgt, hle_prev,
    diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump c hi hi_prev hgt hle_prev⟩

/-- **Boundary sup-norm divergence for `jumpDiffKernelVert`** (`main.tex:587`): for every $c > 0$,
$\|\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)\|_\infty \to \infty$ as $n \to \infty$. -/
theorem tendsto_supNorm_diffConvLayer_jumpIndicatorFun {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        supNorm n (diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n)))
      Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * c) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  refine Filter.eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩
  obtain ⟨i, hi, _, _, _, hval⟩ := exists_pos_jump_gridPoint c hn
  have habs := abs_le_supNorm
    (diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n)) hi
  rw [hval, abs_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hc)] at habs
  exact habs

/-- **Positive-jump evaluation for unscaled convolution with `jumpDiffKernelHoriz`**
($\kappa = (0, 1, -1)^T$ from `main.tex:581`): at any $i \in [n]^2$ with $(i_1 - 1, i_2) \in [n]^2$,
$\|i/n\| \le 1/4$, and $\|(i_1 - 1, i_2)/n\| > 1/4$, $(\kappa_{\mathrm{horiz}} * u^n)_i = c$. -/
theorem discConvZero_jumpDiffKernelHoriz_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1 - 1, i.2) ∈ centeredBoxFinset n)
    (hle : ‖gridPoint n i‖ ≤ 1 / 4)
    (hgt_prev : 1 / 4 < ‖gridPoint n (i.1 - 1, i.2)‖) :
    discConvZero 3 n jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n) i = c := by
  rw [discConvZero_jumpDiffKernelHoriz_of_mem _ hi, zeroPadGrid_of_mem _ _ hi,
    zeroPadGrid_of_mem _ _ hi_prev, sampleGrid_apply, sampleGrid_apply]
  have hmem : gridPoint n i ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle
  have hnmem_prev : gridPoint n (i.1 - 1, i.2) ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt_prev
  rw [jumpIndicatorFun_of_mem c hmem, jumpIndicatorFun_of_notMem c hnmem_prev, sub_zero]

/-- **Positive-jump evaluation for `diffConvLayer` with `jumpDiffKernelHoriz`**
($\kappa = (0, 1, -1)^T$ from `main.tex:581`): at any positive jump $i \in [n]^2$,
$\mathrm{Diff}^n(\kappa_{\mathrm{horiz}}, u^n)_i = n\,c$. -/
theorem diffConvLayer_jumpDiffKernelHoriz_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1 - 1, i.2) ∈ centeredBoxFinset n)
    (hle : ‖gridPoint n i‖ ≤ 1 / 4)
    (hgt_prev : 1 / 4 < ‖gridPoint n (i.1 - 1, i.2)‖) :
    diffConvLayer n 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n) i = (n : ℝ) * c := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelHoriz,
    discConvZero_jumpDiffKernelHoriz_eq_of_pos_jump c hi hi_prev hle hgt_prev]

/-- **Negative-jump evaluation for unscaled convolution with `jumpDiffKernelHoriz`**
($\kappa = (0, 1, -1)^T$ from `main.tex:581`): at any $i \in [n]^2$ with $(i_1 - 1, i_2) \in [n]^2$,
$\|i/n\| > 1/4$, and $\|(i_1 - 1, i_2)/n\| \le 1/4$, $(\kappa_{\mathrm{horiz}} * u^n)_i = -c$. -/
theorem discConvZero_jumpDiffKernelHoriz_eq_of_neg_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1 - 1, i.2) ∈ centeredBoxFinset n)
    (hgt : 1 / 4 < ‖gridPoint n i‖)
    (hle_prev : ‖gridPoint n (i.1 - 1, i.2)‖ ≤ 1 / 4) :
    discConvZero 3 n jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n) i = -c := by
  rw [discConvZero_jumpDiffKernelHoriz_of_mem _ hi, zeroPadGrid_of_mem _ _ hi,
    zeroPadGrid_of_mem _ _ hi_prev, sampleGrid_apply, sampleGrid_apply]
  have hnmem : gridPoint n i ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt
  have hmem_prev : gridPoint n (i.1 - 1, i.2) ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle_prev
  rw [jumpIndicatorFun_of_notMem c hnmem, jumpIndicatorFun_of_mem c hmem_prev, zero_sub]

/-- **Existence of a boundary jump grid index for `jumpDiffKernelHoriz` for every $n \ge 4$**:
for every $n \ge 4$, $i_n = (-\lfloor n/4 \rfloor, 0) \in [n]^2$ satisfies
$(i_{n,1} - 1, i_{n,2}) \in [n]^2$, $\|i_n / n\| \le 1/4$, and $\|(i_{n,1} - 1, i_{n,2})/n\| > 1/4$,
so $\mathrm{Diff}^n(\kappa_{\mathrm{horiz}}, u^n)_{i_n} = n\,c$. -/
theorem exists_pos_jump_gridPoint_horiz (c : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ i ∈ centeredBoxFinset n,
      (i.1 - 1, i.2) ∈ centeredBoxFinset n ∧
      ‖gridPoint n i‖ ≤ 1 / 4 ∧
      1 / 4 < ‖gridPoint n (i.1 - 1, i.2)‖ ∧
      diffConvLayer n 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n) i =
        (n : ℝ) * c := by
  let k : ℕ := n / 4
  let i : ℤ × ℤ := (-((k : ℤ)), (0 : ℤ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : i ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hi_prev : (i.1 - 1, i.2) ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hle : ‖gridPoint n i‖ ≤ 1 / 4 := by
    have hnorm : ‖gridPoint n i‖ = (k : ℝ) / n := by
      rw [EuclideanSpace.norm_eq]
      simp only [i, gridPoint_apply_zero, gridPoint_apply_one, Int.cast_neg,
        Int.cast_natCast, Int.cast_zero, zero_div, Real.norm_eq_abs, sq_abs,
        zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two, Fin.isValue, add_zero,
        neg_div, neg_sq]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    have hnat : k * 4 ≤ 1 * n := by dsimp only [k]; omega
    exact_mod_cast hnat
  have hgt_prev : 1 / 4 < ‖gridPoint n (i.1 - 1, i.2)‖ := by
    have hnorm : ‖gridPoint n (i.1 - 1, i.2)‖ = ((k + 1 : ℕ) : ℝ) / n := by
      have heq : (i.1 - 1, i.2) = (-((k + 1 : ℕ) : ℤ), (0 : ℤ)) := by
        ext
        · dsimp only [i]; push_cast; ring
        · rfl
      rw [heq, EuclideanSpace.norm_eq]
      simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_neg,
        Int.cast_natCast, Int.cast_zero, zero_div, Real.norm_eq_abs, sq_abs,
        zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two, Fin.isValue, add_zero,
        neg_div, neg_sq]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hn_pos]
    have hnat : 1 * n < (k + 1) * 4 := by dsimp only [k]; omega
    exact_mod_cast hnat
  exact ⟨i, hi, hi_prev, hle, hgt_prev,
    diffConvLayer_jumpDiffKernelHoriz_eq_of_pos_jump c hi hi_prev hle hgt_prev⟩

/-- **Boundary sup-norm divergence for `jumpDiffKernelHoriz`** ($\kappa = (0, 1, -1)^T$ from
`main.tex:581, 587`): for every $c > 0$,
$\|\mathrm{Diff}^n(\kappa_{\mathrm{horiz}}, u^n)\|_\infty \to \infty$ as $n \to \infty$. -/
theorem tendsto_supNorm_diffConvLayer_jumpDiffKernelHoriz {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        supNorm n (diffConvLayer n 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n)))
      Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * c) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  refine Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩
  obtain ⟨i, hi, _, _, _, hval⟩ := exists_pos_jump_gridPoint_horiz c hn
  have habs := abs_le_supNorm
    (diffConvLayer n 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) n)) hi
  rw [hval, abs_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hc)] at habs
  exact habs

/-- Smooth radial function $f(x) = 1 - \|x\|^2$ on $\mathbb{R}^2$, which is non-constant with
non-vanishing gradient on $\overline{B_{1/4}(0)} \setminus \{0\}$, yet whose unscaled discrete
convolutions $(\kappa_{\mathrm{horiz}} * f^{l \cdot n})_{l \cdot i} \to 0$ and
$(\kappa_{\mathrm{vert}} * f^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$ (lines 593–595). -/
noncomputable def smoothRadialFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2

theorem smoothRadialFun_def :
    smoothRadialFun = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2 := by
  rfl

@[simp, grind =] theorem smoothRadialFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    smoothRadialFun x = 1 - ‖x‖ ^ 2 := by
  rfl

theorem contDiff_smoothRadialFun : ContDiff ℝ (⊤ : WithTop ℕ∞) smoothRadialFun := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hfun : smoothRadialFun =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p0 y * p0 y + p1 y * p1 y) := by
    ext y
    rw [smoothRadialFun_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p0, p1, Real.norm_eq_abs, sq]
  rw [hfun]
  exact contDiff_const.sub ((p0.contDiff.mul p0.contDiff).add (p1.contDiff.mul p1.contDiff))

theorem gradient_smoothRadialFun (x : EuclideanSpace ℝ (Fin 2)) :
    gradient smoothRadialFun x = (-2 : ℝ) • x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p0 y)
      (p0 x • p0 + p0 x • p0) x :=
    p0.hasFDerivAt.mul p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p1 y * p1 y)
      (p1 x • p1 + p1 x • p1) x :=
    p1.hasFDerivAt.mul p1.hasFDerivAt
  have hfun : smoothRadialFun =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p0 y * p0 y + p1 y * p1 y) := by
    ext y
    rw [smoothRadialFun_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p0, p1, Real.norm_eq_abs, sq]
  have hsub : HasGradientAt smoothRadialFun ((-2 : ℝ) • x) x := by
    rw [HasGradientAt, hfun]
    refine ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).congr_fderiv ?_
    ext v
    simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact hsub.gradient

theorem gradient_smoothRadialFun_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient smoothRadialFun x ≠ 0 := by
  rw [gradient_smoothRadialFun]
  exact smul_ne_zero (by norm_num) hx

/-- Unscaled convolution vanishes in the interior limit even for `smoothRadialFun` (line 594):
for any $n > 0$ and $i \in [n]^2$ with $i/n \in \Omega = (-0.5, 0.5)^2$,
$(\kappa_{\mathrm{vert}} * f^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$. -/
theorem tendsto_discConvZero_jumpDiffKernelVert_smoothRadialFun {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hi_omega : gridPoint n i ∈ omegaSet) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
        (sampleGrid smoothRadialFun (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hd1 : ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have h1_mem : (i.2 : ℝ) / n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have h := (mem_omegaSet.mp hi_omega).2
    simpa [gridPoint_apply_one] using h
  let gap : ℝ := min ((i.2 : ℝ) / n - (-1 / 2)) (1 / 2 - (i.2 : ℝ) / n)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr h1_mem.1) (sub_pos.mpr h1_mem.2)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ((n : ℝ) * gap))
  have hcont : Continuous smoothRadialFun :=
    continuous_const.sub (continuous_norm.pow 2)
  have hlim_sub : Filter.Tendsto
      (fun l : ℕ ↦ smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1)) -
        smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2)))
      Filter.atTop (𝓝 0) := by
    have hpt1 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' (a := fun l : ℕ ↦ 1 / ((l * n : ℕ) : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 1)) =
            ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) := Prod.ext (sub_zero _) rfl
        simpa [hsub1] using norm_gridPoint_sub_unit_le (Nat.succ_le_iff.mp hl) hn i (0, 1) hd1
      · have hmul : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          simpa [Nat.cast_mul] using
            Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp hmul).congr fun l ↦ by simp [one_div]
    have hpt0 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with l hl
      exact (gridPoint_mul_left (Nat.succ_le_iff.mp hl).ne' i).symm
    have hsub := ((hcont.tendsto (gridPoint n i)).comp hpt1).sub
      ((hcont.tendsto (gridPoint n i)).comp hpt0)
    simpa [sub_self] using hsub
  refine hlim_sub.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨max 1 L, fun l hl ↦ ?_⟩
  have hl1 : 0 < l := lt_of_lt_of_le Nat.zero_lt_one ((max_le_iff.mp hl).1)
  have hlL : (L : ℝ) ≤ l := Nat.cast_le.mpr ((max_le_iff.mp hl).2)
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  have hli_prev : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n) := by
    have h := (mem_centeredBoxFinset (l * n) _).mp hli
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    refine (mem_centeredBoxFinset (l * n) _).mpr ⟨h.1, ?_⟩
    rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
    have hdiv : (((l : ℤ) * i.2 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
        (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) - 1 / ((l * n : ℕ) : ℝ) := by
      push_cast; ring
    have hdiv_base : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
      push_cast; field_simp
    have hstep_lt : 1 / ((l * n : ℕ) : ℝ) < gap := by
      rw [Nat.cast_mul, div_lt_iff₀ (mul_pos hlR hnR)]
      have h1 : 1 < (L : ℝ) * ((n : ℝ) * gap) :=
        (div_lt_iff₀ (mul_pos hnR hgap_pos)).mp hL
      have h2' : (L : ℝ) * ((n : ℝ) * gap) ≤ (l : ℝ) * ((n : ℝ) * gap) :=
        mul_le_mul_of_nonneg_right hlL (mul_nonneg hnR.le hgap_pos.le)
      linarith
    have hgap_lo : gap ≤ (i.2 : ℝ) / n - (-1 / 2) := min_le_left _ _
    have hgap_hi : gap ≤ 1 / 2 - (i.2 : ℝ) / n := min_le_right _ _
    have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
    rw [hdiv, hdiv_base]
    exact ⟨by linarith, by linarith⟩
  dsimp only
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hli, zeroPadGrid_of_mem _ _ hli_prev,
    zeroPadGrid_of_mem _ _ hli, sampleGrid_apply, sampleGrid_apply]

/-- Unscaled convolution with `jumpDiffKernelHoriz` ($\kappa = (0, 1, -1)^T$) vanishes in the
interior limit even for `smoothRadialFun` (`main.tex:594`):
for any $n > 0$ and $i \in [n]^2$ with $i/n \in \Omega = (-0.5, 0.5)^2$,
$(\kappa_{\mathrm{horiz}} * f^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$. -/
theorem tendsto_discConvZero_jumpDiffKernelHoriz_smoothRadialFun {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hi_omega : gridPoint n i ∈ omegaSet) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelHoriz
        (sampleGrid smoothRadialFun (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hd1 : ‖WithLp.toLp 2 ![((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have h0_mem : (i.1 : ℝ) / n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have h := (mem_omegaSet.mp hi_omega).1
    simpa [gridPoint_apply_zero] using h
  let gap : ℝ := min ((i.1 : ℝ) / n - (-1 / 2)) (1 / 2 - (i.1 : ℝ) / n)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr h0_mem.1) (sub_pos.mpr h0_mem.2)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ((n : ℝ) * gap))
  have hcont : Continuous smoothRadialFun :=
    continuous_const.sub (continuous_norm.pow 2)
  have hlim_sub : Filter.Tendsto
      (fun l : ℕ ↦ smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2)) -
        smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2)))
      Filter.atTop (𝓝 0) := by
    have hpt1 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' (a := fun l : ℕ ↦ 1 / ((l * n : ℕ) : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (1, 0)) =
            ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) := Prod.ext rfl (sub_zero _)
        simpa [hsub1] using norm_gridPoint_sub_unit_le (Nat.succ_le_iff.mp hl) hn i (1, 0) hd1
      · have hmul : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          simpa [Nat.cast_mul] using
            Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp hmul).congr fun l ↦ by simp [one_div]
    have hpt0 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with l hl
      exact (gridPoint_mul_left (Nat.succ_le_iff.mp hl).ne' i).symm
    have hsub := ((hcont.tendsto (gridPoint n i)).comp hpt0).sub
      ((hcont.tendsto (gridPoint n i)).comp hpt1)
    simpa [sub_self] using hsub
  refine hlim_sub.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨max 1 L, fun l hl ↦ ?_⟩
  have hl1 : 0 < l := lt_of_lt_of_le Nat.zero_lt_one ((max_le_iff.mp hl).1)
  have hlL : (L : ℝ) ≤ l := Nat.cast_le.mpr ((max_le_iff.mp hl).2)
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  have hli_prev : ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
    have h := (mem_centeredBoxFinset (l * n) _).mp hli
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    refine (mem_centeredBoxFinset (l * n) _).mpr ⟨?_, h.2⟩
    rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
    have hdiv : (((l : ℤ) * i.1 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
        (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) - 1 / ((l * n : ℕ) : ℝ) := by
      push_cast; ring
    have hdiv_base : (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.1 : ℝ) / n := by
      push_cast; field_simp
    have hstep_lt : 1 / ((l * n : ℕ) : ℝ) < gap := by
      rw [Nat.cast_mul, div_lt_iff₀ (mul_pos hlR hnR)]
      have h1 : 1 < (L : ℝ) * ((n : ℝ) * gap) :=
        (div_lt_iff₀ (mul_pos hnR hgap_pos)).mp hL
      have h2' : (L : ℝ) * ((n : ℝ) * gap) ≤ (l : ℝ) * ((n : ℝ) * gap) :=
        mul_le_mul_of_nonneg_right hlL (mul_nonneg hnR.le hgap_pos.le)
      linarith
    have hgap_lo : gap ≤ (i.1 : ℝ) / n - (-1 / 2) := min_le_left _ _
    have hgap_hi : gap ≤ 1 / 2 - (i.1 : ℝ) / n := min_le_right _ _
    have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
    rw [hdiv, hdiv_base]
    exact ⟨by linarith, by linarith⟩
  dsimp only
  rw [discConvZero_jumpDiffKernelHoriz_of_mem _ hli, zeroPadGrid_of_mem _ _ hli,
    zeroPadGrid_of_mem _ _ hli_prev, sampleGrid_apply, sampleGrid_apply]

end JumpConvolutionAnalysis

/-! ### 4. Concrete Numerical Witnesses (`n = 5`, `c = 2`) -/

section ConcreteWitnesses

private lemma norm_gridPoint_five_of_sq_sum {a b k : ℤ} (hk : 0 ≤ k)
    (hab : a ^ 2 + b ^ 2 = k ^ 2) : ‖gridPoint 5 (a, b)‖ = (k : ℝ) / 5 := by
  have hsq : ‖gridPoint 5 (a, b)‖ ^ 2 = ((k : ℝ) / 5) ^ 2 := by
    rw [norm_sq_gridPoint]
    have hR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (k : ℝ) ^ 2 := by exact_mod_cast hab
    dsimp only; rw [div_pow, div_pow, ← add_div, hR]; ring
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) / 5 := by positivity
  nlinarith [norm_nonneg (gridPoint 5 (a, b))]

/-- Concrete $n = 5, c = 2$ differential layer witness at the positive jump index $i = (0, 2)$:
$\mathrm{Diff}^5(\kappa_{\mathrm{vert}}, u^5)_{(0, 2)} = 5 \cdot 2 = 10$. -/
theorem diffConvLayer_five_two_witness :
    diffConvLayer 5 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, 2) = 10 := by
  have hi : ((0 : ℤ), (2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hgt : 1 / 4 < ‖gridPoint 5 (0, 2)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := 2) (k := 2) (by decide) (by decide)]
  have hle_prev : ‖gridPoint 5 (0, 1)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := 1) (k := 1) (by decide) (by decide)]
  rw [diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump 2 hi hi_prev hgt hle_prev]
  norm_num

/-- Concrete $n = 5, c = 2$ unscaled convolution witness at the positive jump index $i = (0, 2)$:
$(\kappa_{\mathrm{vert}} * u^5)_{(0, 2)} = 2$. -/
theorem discConvZero_five_two_witness :
    discConvZero 3 5 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, 2) = 2 := by
  have hi : ((0 : ℤ), (2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hgt : 1 / 4 < ‖gridPoint 5 (0, 2)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := 2) (k := 2) (by decide) (by decide)]
  have hle_prev : ‖gridPoint 5 (0, 1)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := 1) (k := 1) (by decide) (by decide)]
  exact discConvZero_jumpDiffKernelVert_eq_of_pos_jump 2 hi hi_prev hgt hle_prev

/-- Concrete $n = 5, c = 2$ unscaled convolution witness at the negative jump index $i = (0, -1)$:
$(\kappa_{\mathrm{vert}} * u^5)_{(0, -1)} = -2$. -/
theorem discConvZero_five_neg_two_witness :
    discConvZero 3 5 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, -1) = -2 := by
  have hi : ((0 : ℤ), (-1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (-2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hle : ‖gridPoint 5 (0, -1)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := -1) (k := 1) (by decide) (by decide)]
  have hgt : 1 / 4 < ‖gridPoint 5 (0, -2)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 0) (b := -2) (k := 2) (by decide) (by decide)]
  exact discConvZero_jumpDiffKernelVert_eq_of_neg_jump 2 hi hi_prev hle hgt

/-- Concrete $n = 5, c = 2$ differential layer witness for `jumpDiffKernelHoriz`
($\kappa = (0, 1, -1)^T$) at the positive jump index $i = (-1, 0)$:
$\mathrm{Diff}^5(\kappa_{\mathrm{horiz}}, u^5)_{(-1, 0)} = 5 \cdot 2 = 10$. -/
theorem diffConvLayer_five_two_horiz_witness :
    diffConvLayer 5 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun 2) 5) (-1, 0) = 10 := by
  have hi : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((-2 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hle : ‖gridPoint 5 (-1, 0)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := -1) (b := 0) (k := 1) (by decide) (by decide)]
  have hgt_prev : 1 / 4 < ‖gridPoint 5 (-2, 0)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := -2) (b := 0) (k := 2) (by decide) (by decide)]
  rw [diffConvLayer_jumpDiffKernelHoriz_eq_of_pos_jump 2 hi hi_prev hle hgt_prev]
  norm_num

/-- Concrete $n = 5, c = 2$ unscaled convolution witness for `jumpDiffKernelHoriz`
($\kappa = (0, 1, -1)^T$) at the positive jump index $i = (-1, 0)$:
$(\kappa_{\mathrm{horiz}} * u^5)_{(-1, 0)} = 2$. -/
theorem discConvZero_five_two_horiz_witness :
    discConvZero 3 5 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun 2) 5) (-1, 0) = 2 := by
  have hi : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((-2 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hle : ‖gridPoint 5 (-1, 0)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := -1) (b := 0) (k := 1) (by decide) (by decide)]
  have hgt_prev : 1 / 4 < ‖gridPoint 5 (-2, 0)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := -2) (b := 0) (k := 2) (by decide) (by decide)]
  exact discConvZero_jumpDiffKernelHoriz_eq_of_pos_jump 2 hi hi_prev hle hgt_prev

/-- Concrete $n = 5, c = 2$ unscaled convolution witness for `jumpDiffKernelHoriz`
($\kappa = (0, 1, -1)^T$) at the negative jump index $i = (2, 0)$:
$(\kappa_{\mathrm{horiz}} * u^5)_{(2, 0)} = -2$. -/
theorem discConvZero_five_neg_two_horiz_witness :
    discConvZero 3 5 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun 2) 5) (2, 0) = -2 := by
  have hi : ((2 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hgt : 1 / 4 < ‖gridPoint 5 (2, 0)‖ := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 2) (b := 0) (k := 2) (by decide) (by decide)]
  have hle_prev : ‖gridPoint 5 (1, 0)‖ ≤ 1 / 4 := by
    linarith [norm_gridPoint_five_of_sq_sum (a := 1) (b := 0) (k := 1) (by decide) (by decide)]
  exact discConvZero_jumpDiffKernelHoriz_eq_of_neg_jump 2 hi hi_prev hgt hle_prev

private lemma norm_gridPoint_four_unit (a b : ℤ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖gridPoint 4 (a, b)‖ = 1 / 4 := by
  have hsq : ‖gridPoint 4 (a, b)‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [norm_sq_gridPoint]
    have hR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by exact_mod_cast hab
    calc ((a : ℝ) / (4 : ℕ)) ^ 2 + ((b : ℝ) / (4 : ℕ)) ^ 2
        = ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / 16 := by norm_num; ring
      _ = (1 / 4 : ℝ) ^ 2 := by rw [hR]; norm_num
  nlinarith [norm_nonneg (gridPoint 4 (a, b))]

private lemma mem_centeredBoxFinset_four_of_abs {a b : ℤ} (ha : -2 ≤ a ∧ a < 2)
    (hb : -2 ≤ b ∧ b < 2) : (a, b) ∈ centeredBoxFinset 4 := by
  rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
  omega

/-- Concrete $n = 4$ boundary-circle witness for `jumpDiffKernelHoriz` at $(1, 0)$
($\|(1, 0)/4\| = 1/4$, $i_1 > 0$): exact value $0$ and limit $0$. -/
theorem diffConvLayer_four_horiz_one_zero_witness (c : ℝ) :
    diffConvLayer 4 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) 4) (1, 0) = 0 ∧
      Filter.Tendsto
        (fun l : ℕ ↦ diffConvLayer (l * 4) 3 jumpDiffKernelHoriz
          (sampleGrid (jumpIndicatorFun c) (l * 4)) ((l : ℤ) * 1, (l : ℤ) * 0))
        Filter.atTop (𝓝 0) := by
  have hi := mem_centeredBoxFinset_four_of_abs (a := 1) (b := 0) (by omega) (by omega)
  have hn := norm_gridPoint_four_unit 1 0 (by decide)
  refine ⟨?_, tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_eq_quarter_of_pos
    c (by omega) hi hn (by omega)⟩
  have h := diffConvLayer_jumpDiffKernelHoriz_eq_zero_of_norm_eq_quarter_of_pos
    c (by omega) hi hn (by omega) (l := 1) le_rfl
  simpa using h

/-- Concrete $n = 4$ boundary-circle witness for `jumpDiffKernelHoriz` at $(-1, 0)$
($\|(-1, 0)/4\| = 1/4$, $i_1 \le 0$): exact value $4c$ and divergence to $+\infty$ for $c > 0$. -/
theorem diffConvLayer_four_horiz_neg_one_zero_witness {c : ℝ} (hc : 0 < c) :
    diffConvLayer 4 3 jumpDiffKernelHoriz (sampleGrid (jumpIndicatorFun c) 4) (-1, 0) =
        4 * c ∧
      Filter.Tendsto
        (fun l : ℕ ↦ diffConvLayer (l * 4) 3 jumpDiffKernelHoriz
          (sampleGrid (jumpIndicatorFun c) (l * 4)) ((l : ℤ) * (-1), (l : ℤ) * 0))
        Filter.atTop Filter.atTop := by
  have hi := mem_centeredBoxFinset_four_of_abs (a := -1) (b := 0) (by omega) (by omega)
  have hn := norm_gridPoint_four_unit (-1) 0 (by decide)
  refine ⟨?_, tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_eq_quarter_of_nonpos
    hc (by omega) hi hn (by omega)⟩
  have h := diffConvLayer_jumpDiffKernelHoriz_eq_of_norm_eq_quarter_of_nonpos
    c (by omega) hi hn (by omega) (l := 1) le_rfl
  simpa using h

/-- Concrete $n = 4$ boundary-circle witness for `jumpDiffKernelVert` at $(0, 1)$
($\|(0, 1)/4\| = 1/4$, $i_2 > 0$): exact value $0$ and limit $0$. -/
theorem diffConvLayer_four_vert_zero_one_witness (c : ℝ) :
    diffConvLayer 4 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) 4) (0, 1) = 0 ∧
      Filter.Tendsto
        (fun l : ℕ ↦ diffConvLayer (l * 4) 3 jumpDiffKernelVert
          (sampleGrid (jumpIndicatorFun c) (l * 4)) ((l : ℤ) * 0, (l : ℤ) * 1))
        Filter.atTop (𝓝 0) := by
  have hi := mem_centeredBoxFinset_four_of_abs (a := 0) (b := 1) (by omega) (by omega)
  have hn := norm_gridPoint_four_unit 0 1 (by decide)
  refine ⟨?_, tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_pos
    c (by omega) hi hn (by omega)⟩
  have h := diffConvLayer_jumpDiffKernelVert_eq_zero_of_norm_eq_quarter_of_pos
    c (by omega) hi hn (by omega) (l := 1) le_rfl
  simpa using h

/-- Concrete $n = 4$ boundary-circle witness for `jumpDiffKernelVert` at $(0, -1)$
($\|(0, -1)/4\| = 1/4$, $i_2 \le 0$): exact value $-4c$, signed divergence to $-\infty$, and
magnitude divergence to $+\infty$ for $c > 0$. -/
theorem diffConvLayer_four_vert_zero_neg_one_witness {c : ℝ} (hc : 0 < c) :
    diffConvLayer 4 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) 4) (0, -1) =
        -(4 * c) ∧
      Filter.Tendsto
        (fun l : ℕ ↦ diffConvLayer (l * 4) 3 jumpDiffKernelVert
          (sampleGrid (jumpIndicatorFun c) (l * 4)) ((l : ℤ) * 0, (l : ℤ) * (-1)))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto
        (fun l : ℕ ↦ |diffConvLayer (l * 4) 3 jumpDiffKernelVert
          (sampleGrid (jumpIndicatorFun c) (l * 4)) ((l : ℤ) * 0, (l : ℤ) * (-1))|)
        Filter.atTop Filter.atTop := by
  have hi := mem_centeredBoxFinset_four_of_abs (a := 0) (b := -1) (by omega) (by omega)
  have hn := norm_gridPoint_four_unit 0 (-1) (by decide)
  refine ⟨?_,
    tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos
      hc (by omega) hi hn (by omega),
    tendsto_abs_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos
      hc (by omega) hi hn (by omega)⟩
  have h := diffConvLayer_jumpDiffKernelVert_eq_of_norm_eq_quarter_of_nonpos
    c (by omega) hi hn (by omega) (l := 1) le_rfl
  simpa using h

end ConcreteWitnesses

end Papers.arxiv_2608_05839
