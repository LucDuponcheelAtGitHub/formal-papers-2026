module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_00284.SpectralProcess

/-!
# Lag-Window Kernels, Network Estimators, Loss Discrepancy, and $O(G)$ Algorithm

Formalizes the Truncated, Bartlett, and Parzen lag-window kernels and Section 4 of Mohammadi,
Sarkar, and Kokoszka (`arXiv:2601.00284v1`, lines 640–668,
708–892):
- Lag-window kernels (`truncKernel`, `bartlettKernel`, `parzenKernel`, `lagWindowKernel`);
- Zero-padded samples (`paddedSample`), network fields (`empNetField`, `empNetSamples`), and
  empirical autocovariances (`empAutocovKernel`, `empAutocovOp`);
- Lag-window estimators Eqs. (4.2)–(4.3) (`tildeWeight`, `empSpectralOp`);
- Loss Eq. (4.1) (`spectralNNLoss`), $(2\pi)^{-1}$ omission discrepancy, and exact repair;
- $O(G)$ identity Eq. (4.4) (`realSpectralCrossWeight`,
  `norm_sq_empSpectralKernel_sub_eq`);
- Algorithm 1 Step 6 cospectrum/quadspectrum (`empCospectrumKernel`, `empQuadspectrumKernel`).

## Formalization Notes

* **Eq. (4.1) (`spectral_NN.tex`, lines 719–727)**: Eqs. (4.2)–(4.3)
  carry $(2\pi)^{-1}$, whereas the written RHS of Eq. (4.1) omits $(2\pi)^{-1}$ (and
  writes $\widehat{C}_h^{\mathfrak{X}}$ for $\widehat{C}_h^{\widetilde{\mathfrak{X}}}$), so it
  equals $2\pi \cdot \ell$ and differs strictly from $\ell$ whenever $\ell > 0$.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Lag-Window Weight Kernels -/

section LagWindowKernels

/-- **Truncated** lag-window kernel (`spectral_NN.tex`, lines 640–648):
$\omega(s) = 1$ for $|s| \le 1$, and $0$ otherwise. -/
noncomputable def truncKernel (s : ℝ) : ℝ := if |s| ≤ 1 then 1 else 0
theorem truncKernel_def : truncKernel = fun s : ℝ ↦ if |s| ≤ 1 then 1 else 0 := by rfl
@[simp] theorem truncKernel_apply (s : ℝ) : truncKernel s = if |s| ≤ 1 then 1 else 0 := by rfl
theorem truncKernel_neg (s : ℝ) : truncKernel (-s) = truncKernel s := by
  simp only [truncKernel_apply, abs_neg]
theorem truncKernel_zero : truncKernel 0 = 1 := by simp [truncKernel_apply]
theorem truncKernel_nonneg (s : ℝ) : 0 ≤ truncKernel s := by
  rw [truncKernel_apply]; split_ifs <;> norm_num
theorem truncKernel_le_one (s : ℝ) : truncKernel s ≤ 1 := by
  rw [truncKernel_apply]; split_ifs <;> norm_num
theorem norm_truncKernel_le_one (s : ℝ) : ‖truncKernel s‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [truncKernel_nonneg s], truncKernel_le_one s⟩
theorem truncKernel_eq_zero_of_one_lt_abs {s : ℝ} (hs : 1 < |s|) : truncKernel s = 0 := by
  rw [truncKernel_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hs)

/-- **Bartlett** lag-window kernel (`spectral_NN.tex`, lines 649–657):
$\omega(s) = 1 - |s|$ for $|s| \le 1$, and $0$ otherwise. -/
noncomputable def bartlettKernel (s : ℝ) : ℝ := if |s| ≤ 1 then 1 - |s| else 0
theorem bartlettKernel_def : bartlettKernel = fun s : ℝ ↦ if |s| ≤ 1 then 1 - |s| else 0 := by rfl
@[simp] theorem bartlettKernel_apply (s : ℝ) :
    bartlettKernel s = if |s| ≤ 1 then 1 - |s| else 0 := by rfl
theorem bartlettKernel_neg (s : ℝ) : bartlettKernel (-s) = bartlettKernel s := by
  simp only [bartlettKernel_apply, abs_neg]
theorem bartlettKernel_zero : bartlettKernel 0 = 1 := by simp [bartlettKernel_apply]
theorem bartlettKernel_nonneg (s : ℝ) : 0 ≤ bartlettKernel s := by
  rw [bartlettKernel_apply]; split_ifs with h <;> linarith
theorem bartlettKernel_le_one (s : ℝ) : bartlettKernel s ≤ 1 := by
  rw [bartlettKernel_apply]; split_ifs <;> linarith [abs_nonneg s]
theorem norm_bartlettKernel_le_one (s : ℝ) : ‖bartlettKernel s‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [bartlettKernel_nonneg s], bartlettKernel_le_one s⟩
theorem bartlettKernel_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : bartlettKernel s = 0 := by
  rw [bartlettKernel_apply]; split_ifs with h <;> [linarith; rfl]
theorem continuous_bartlettKernel : Continuous bartlettKernel := by
  rw [bartlettKernel_def]; exact Continuous.if_le (continuous_const.sub continuous_abs)
    continuous_const continuous_abs continuous_const fun _ h ↦ by linarith

/-- **Parzen** lag-window kernel (`spectral_NN.tex`, lines 658–667):
$1 - 6|s|^2 + 6|s|^3$ for $|s| < 1/2$, $2(1 - |s|)^3$ for $1/2 \le |s| \le 1$, and $0$ for
$|s| > 1$. -/
noncomputable def parzenKernel (s : ℝ) : ℝ := if |s| < 2⁻¹ then 1 - 6 * |s| ^ 2 + 6 * |s| ^ 3
  else if |s| ≤ 1 then 2 * (1 - |s|) ^ 3 else 0
theorem parzenKernel_def :
    parzenKernel = fun s : ℝ ↦ if |s| < 2⁻¹ then 1 - 6 * |s| ^ 2 + 6 * |s| ^ 3
      else if |s| ≤ 1 then 2 * (1 - |s|) ^ 3 else 0 := by rfl
@[simp] theorem parzenKernel_apply (s : ℝ) :
    parzenKernel s = if |s| < 2⁻¹ then 1 - 6 * |s| ^ 2 + 6 * |s| ^ 3
      else if |s| ≤ 1 then 2 * (1 - |s|) ^ 3 else 0 := by rfl
theorem parzenKernel_neg (s : ℝ) : parzenKernel (-s) = parzenKernel s := by
  simp only [parzenKernel_apply, abs_neg]
theorem parzenKernel_zero : parzenKernel 0 = 1 := by norm_num [parzenKernel_apply]
theorem parzenKernel_nonneg (s : ℝ) : 0 ≤ parzenKernel s := by
  rw [parzenKernel_apply]; split_ifs with h1 h2
  · have ha : 0 ≤ |s| := abs_nonneg s; nlinarith [sq_nonneg |s|]
  · exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
  · exact le_rfl
theorem parzenKernel_le_one (s : ℝ) : parzenKernel s ≤ 1 := by
  rw [parzenKernel_apply]; split_ifs with h1 h2
  · have ha : 0 ≤ |s| := abs_nonneg s; nlinarith [sq_nonneg |s|]
  · have : (1 - |s|) ^ 3 ≤ (1 - 2⁻¹ : ℝ) ^ 3 := by gcongr; linarith [not_lt.mp h1]
    nlinarith
  · exact zero_le_one
theorem norm_parzenKernel_le_one (s : ℝ) : ‖parzenKernel s‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [parzenKernel_nonneg s], parzenKernel_le_one s⟩
theorem parzenKernel_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : parzenKernel s = 0 := by
  rw [parzenKernel_apply]; split_ifs with h1 h2 <;>
    [linarith; (rw [le_antisymm h2 hs]; norm_num); rfl]
private theorem parzenKernel_eq_if_le (s : ℝ) :
    parzenKernel s = if |s| ≤ 2⁻¹ then 1 - 6 * |s| ^ 2 + 6 * |s| ^ 3
      else if |s| ≤ 1 then 2 * (1 - |s|) ^ 3 else 0 := by
  rw [parzenKernel_apply]; rcases lt_trichotomy |s| 2⁻¹ with hlt | heq | hgt
  · simp [hlt, hlt.le]
  · simp [heq]; norm_num
  · simp [hgt.not_gt, hgt.not_ge]
theorem continuous_parzenKernel : Continuous parzenKernel := by
  have houter : Continuous fun r : ℝ ↦ if r ≤ 1 then 2 * (1 - r) ^ 3 else 0 :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun _ hx ↦ by
      rw [hx]; norm_num
  have hpos : Continuous fun r : ℝ ↦ if r ≤ 2⁻¹ then 1 - 6 * r ^ 2 + 6 * r ^ 3
      else if r ≤ 1 then 2 * (1 - r) ^ 3 else 0 := Continuous.if_le (by fun_prop) houter
    continuous_id continuous_const fun _ hx ↦ by rw [hx]; simp; norm_num
  rw [show parzenKernel = fun s : ℝ ↦ (if |s| ≤ 2⁻¹ then 1 - 6 * |s| ^ 2 + 6 * |s| ^ 3
      else if |s| ≤ 1 then 2 * (1 - |s|) ^ 3 else 0) from funext parzenKernel_eq_if_le]
  exact hpos.comp continuous_abs

/-- Selector tag for the three lag-window kernels (`trunc`, `bartlett`, `parzen`). -/
inductive LagWindowKind : Type | trunc | bartlett | parzen deriving DecidableEq

/-- Unified lag-window kernel $\omega : \mathbb{R} \to \mathbb{R}$ indexed by `LagWindowKind`. -/
noncomputable def lagWindowKernel : LagWindowKind → ℝ → ℝ
  | .trunc => truncKernel | .bartlett => bartlettKernel | .parzen => parzenKernel
theorem lagWindowKernel_def : lagWindowKernel = fun k ↦ match k with
    | .trunc => truncKernel | .bartlett => bartlettKernel | .parzen => parzenKernel := by
  funext k; cases k <;> rfl
@[simp] theorem lagWindowKernel_trunc (s : ℝ) : lagWindowKernel .trunc s = truncKernel s := by rfl
@[simp] theorem lagWindowKernel_bartlett (s : ℝ) :
    lagWindowKernel .bartlett s = bartlettKernel s := by rfl
@[simp] theorem lagWindowKernel_parzen (s : ℝ) :
    lagWindowKernel .parzen s = parzenKernel s := by rfl
@[simp] theorem lagWindowKernel_neg (k : LagWindowKind) (s : ℝ) :
    lagWindowKernel k (-s) = lagWindowKernel k s := by cases k <;> simp
@[simp] theorem lagWindowKernel_zero (k : LagWindowKind) : lagWindowKernel k 0 = 1 := by
  cases k <;> simp
theorem lagWindowKernel_nonneg (k : LagWindowKind) (s : ℝ) : 0 ≤ lagWindowKernel k s := by
  cases k <;> [exact truncKernel_nonneg s; exact bartlettKernel_nonneg s;
    exact parzenKernel_nonneg s]
theorem lagWindowKernel_le_one (k : LagWindowKind) (s : ℝ) : lagWindowKernel k s ≤ 1 := by
  cases k <;> [exact truncKernel_le_one s; exact bartlettKernel_le_one s;
    exact parzenKernel_le_one s]
theorem norm_lagWindowKernel_le_one (k : LagWindowKind) (s : ℝ) : ‖lagWindowKernel k s‖ ≤ 1 := by
  cases k <;> [exact norm_truncKernel_le_one s; exact norm_bartlettKernel_le_one s;
    exact norm_parzenKernel_le_one s]
theorem lagWindowKernel_eq_zero_of_one_lt_abs (k : LagWindowKind) {s : ℝ} (hs : 1 < |s|) :
    lagWindowKernel k s = 0 := by
  cases k <;> [exact truncKernel_eq_zero_of_one_lt_abs hs;
    exact bartlettKernel_eq_zero_of_one_le_abs hs.le;
    exact parzenKernel_eq_zero_of_one_le_abs hs.le]

end LagWindowKernels

/-! ### Section 2: Deterministic Network Fields and Empirical Autocovariances -/

section EmpiricalAutocovariances

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

private theorem star_nat_inv_c (N : ℕ) : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
private theorem hsInner_sum_left {ι : Type*} (s : Finset ι) (K : ι → L2QQ Q) (L : L2QQ Q) :
    hsInner (∑ i ∈ s, K i) L = ∑ i ∈ s, hsInner (K i) L := by
  rw [hsInner_def, inner_sum]; simp_rw [hsInner_def]
private theorem hsInner_sum_right {ι : Type*} (s : Finset ι) (K : L2QQ Q) (L : ι → L2QQ Q) :
    hsInner K (∑ i ∈ s, L i) = ∑ i ∈ s, hsInner K (L i) := by
  rw [hsInner_def, sum_inner]; simp_rw [hsInner_def]
private theorem tensorKernel_sum_left' {ι : Type*} (s : Finset ι) (f : ι → L2Q Q)
    (g : L2Q Q) : tensorKernel (∑ i ∈ s, f i) g = ∑ i ∈ s, tensorKernel (f i) g := by
  simpa only [tensorRightCLM_apply] using map_sum (tensorRightCLM g) f s
private theorem tensorKernel_sum_right' {ι : Type*} (s : Finset ι) (f : L2Q Q)
    (g : ι → L2Q Q) : tensorKernel f (∑ i ∈ s, g i) = ∑ i ∈ s, tensorKernel f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Zero-padded sample sequence (`spectral_NN.tex`, lines 746, 765): maps 1-based integer index
$t \in \{1, \dots, N\}$ to `X (t - 1)` and returns `0` outside $\{1, \dots, N\}$. -/
noncomputable def paddedSample (N : ℕ) (X : Fin N → L2Q Q) (t : ℤ) : L2Q Q :=
  if h : 1 ≤ t ∧ t ≤ (N : ℤ) then X ⟨t.toNat - 1, by omega⟩ else 0
theorem paddedSample_def (N : ℕ) (X : Fin N → L2Q Q) (t : ℤ) : paddedSample N X t =
    if h : 1 ≤ t ∧ t ≤ (N : ℤ) then X ⟨t.toNat - 1, by omega⟩ else 0 := by rfl
theorem paddedSample_of_mem {N : ℕ} (X : Fin N → L2Q Q) {t : ℤ} (h1 : 1 ≤ t) (h2 : t ≤ N) :
    paddedSample N X t = X ⟨t.toNat - 1, by omega⟩ := by
  rw [paddedSample_def]; split_ifs with h <;> [rfl; exact absurd ⟨h1, h2⟩ h]
@[simp] theorem paddedSample_fin {N : ℕ} (X : Fin N → L2Q Q) (k : Fin N) :
    paddedSample N X ((k.1 : ℤ) + 1) = X k := by
  rw [paddedSample_of_mem X (by omega) (by omega)]; simp
theorem paddedSample_eq_zero_of_not_mem {N : ℕ} (X : Fin N → L2Q Q) {t : ℤ}
    (ht : ¬ (1 ≤ t ∧ t ≤ (N : ℤ))) : paddedSample N X t = 0 := by
  rw [paddedSample_def]; split_ifs; rfl
theorem star_paddedSample_of_star {N : ℕ} {X : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (t : ℤ) :
    star (paddedSample N X t) = paddedSample N X t := by
  rw [paddedSample_def]; split_ifs; exacts [hX _, star_zero _]

/-- Deterministic parameterized neural network field at integer time $t$ (Eq. (3.6),
lines 711–715): $\widetilde{\mathfrak{X}}_t = \sum_{m=1}^M \sum_{j=-L}^L \xi_{m, t+j}
\mathfrak{g}_{m, j}$. -/
noncomputable def empNetField (M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q)
    (t : ℤ) : L2Q Q := ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ξ m (t + j) • g m j
theorem empNetField_def (M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q) :
    empNetField M L ξ g = fun t : ℤ ↦
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ξ m (t + j) • g m j := by rfl
@[simp] theorem empNetField_apply (M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q) (t : ℤ) :
    empNetField M L ξ g t =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ξ m (t + j) • g m j := by rfl
theorem star_empNetField_of_real (M L : ℕ) (ξ : ℕ → ℤ → ℝ) {g : ℕ → ℤ → L2Q Q}
    (hg : ∀ m ∈ Finset.range M, ∀ j ∈ Finset.Icc (-(L : ℤ)) L, star (g m j) = g m j)
    (t : ℤ) : star (empNetField M L (fun m s ↦ (ξ m s : ℂ)) g t) =
      empNetField M L (fun m s ↦ (ξ m s : ℂ)) g t := by
  rw [empNetField_apply, star_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [star_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal, hg m hm j hj]

/-- Finite sample $\{ \widetilde{\mathfrak{X}}_1, \dots, \widetilde{\mathfrak{X}}_N \}$ generated
by deterministic parameters $\xi_{m, t}$ and network filters $\mathfrak{g}_{m, j}$. -/
noncomputable def empNetSamples (N M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q) :
    Fin N → L2Q Q := fun k ↦ empNetField M L ξ g ((k.1 : ℤ) + 1)
theorem empNetSamples_def (N M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q) :
    empNetSamples N M L ξ g = fun k ↦ empNetField M L ξ g ((k.1 : ℤ) + 1) := by rfl
@[simp] theorem empNetSamples_apply (N M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q)
    (k : Fin N) : empNetSamples N M L ξ g k = empNetField M L ξ g ((k.1 : ℤ) + 1) := by rfl
theorem star_empNetSamples_of_real (N M L : ℕ) (ξ : ℕ → ℤ → ℝ) {g : ℕ → ℤ → L2Q Q}
    (hg : ∀ m ∈ Finset.range M, ∀ j ∈ Finset.Icc (-(L : ℤ)) L, star (g m j) = g m j)
    (k : Fin N) : star (empNetSamples N M L (fun m s ↦ (ξ m s : ℂ)) g k) =
      empNetSamples N M L (fun m s ↦ (ξ m s : ℂ)) g k :=
  star_empNetField_of_real M L ξ hg ((k.1 : ℤ) + 1)

/-- Empirical lag-$h$ autocovariance kernel (`spectral_NN.tex`, lines 732–737, 744):
$\widehat{c}_h^X = \frac{1}{N} \sum_{k=1}^N X_{h+k} \otimes X_k$ with out-of-range indices
set to zero. -/
noncomputable def empAutocovKernel (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) : L2QQ Q :=
  (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N,
    tensorKernel (paddedSample N X (h + k)) (paddedSample N X k)
theorem empAutocovKernel_def (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) :
    empAutocovKernel N X h = (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N,
      tensorKernel (paddedSample N X (h + k)) (paddedSample N X k) := by rfl

/-- Empirical lag-$h$ autocovariance operator
$\widehat{C}_h^X = \mathcal{K}_{\widehat{c}_h^X}$. -/
noncomputable def empAutocovOp (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (empAutocovKernel N X h)
theorem empAutocovOp_def (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) :
    empAutocovOp N X h = kernelCLM (empAutocovKernel N X h) := by rfl
@[simp] theorem hilbertSchmidtNorm_empAutocovOp (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) :
    (empAutocovOp N X h).hilbertSchmidtNorm = ‖empAutocovKernel N X h‖ :=
  hilbertSchmidtNorm_kernelCLM (empAutocovKernel N X h)

/-- Piecewise empirical autocovariance identity for $h \ge 0$ (`spectral_NN.tex`, line 734):
$\widehat{c}_h^X = \frac{1}{N} \sum_{k=1}^{N-h} X_{h+k} \otimes X_k$. -/
theorem empAutocovKernel_eq_nonneg (N : ℕ) (X : Fin N → L2Q Q) {h : ℤ} (hh : 0 ≤ h) :
    empAutocovKernel N X h = (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - h),
      tensorKernel (paddedSample N X (h + k)) (paddedSample N X k) := by
  rw [empAutocovKernel_def]; congr 1; symm
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
    rw [paddedSample_eq_zero_of_not_mem X (fun hmem ↦ by omega), tensorKernel_zero_left]

/-- Piecewise empirical autocovariance identity for $h < 0$ (`spectral_NN.tex`, lines 735–736):
$\widehat{c}_h^X = \frac{1}{N} \sum_{k=1}^{N-|h|} X_k \otimes X_{|h|+k}$. -/
theorem empAutocovKernel_eq_neg (N : ℕ) (X : Fin N → L2Q Q) {h : ℤ} (hh : h < 0) :
    empAutocovKernel N X h = (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - |h|),
      tensorKernel (paddedSample N X k) (paddedSample N X (|h| + k)) := by
  rw [empAutocovKernel_def]; congr 1; have hneg : |h| = -h := abs_of_neg hh
  rw [show ∑ k ∈ Finset.Icc (1 : ℤ) N,
      tensorKernel (paddedSample N X (h + k)) (paddedSample N X k) =
      ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (fun k ↦ 1 ≤ h + k),
        tensorKernel (paddedSample N X (h + k)) (paddedSample N X k) by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk <;> [rfl;
        rw [paddedSample_eq_zero_of_not_mem X (fun hm ↦ hk hm.1), tensorKernel_zero_left]]]
  refine Finset.sum_bij (fun k _ ↦ k - |h|) (fun k hk ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
    (fun j hj ↦ ⟨j + |h|, ?_, by omega⟩) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
  · rw [show h + k = k - |h| by omega, show |h| + (k - |h|) = k by omega]

/-- Adjoint symmetry of empirical autocovariance operators:
$\langle \widehat{C}_{-h}^X g, f \rangle = \langle g, \widehat{C}_h^X f \rangle$. -/
theorem l2Inner_empAutocovOp_neg (N : ℕ) (X : Fin N → L2Q Q) (h : ℤ) (f g : L2Q Q) :
    l2Inner (empAutocovOp N X (-h) g) f = l2Inner g (empAutocovOp N X h f) := by
  rw [empAutocovOp_def, empAutocovOp_def, l2Inner_kernelCLM, ← star_l2Inner,
    l2Inner_kernelCLM, empAutocovKernel_def, empAutocovKernel_def, hsInner_smul_left,
    hsInner_smul_left, star_mul', star_nat_inv_c]
  congr 1; simp only [hsInner_sum_left, hsInner_tensorKernel, star_l2Inner, star_sum, star_mul']
  rw [show ∑ k ∈ Finset.Icc (1 : ℤ) N, l2Inner (paddedSample N X (-h + k)) f *
      l2Inner g (paddedSample N X k) = ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter
        (fun k ↦ 1 ≤ -h + k ∧ -h + k ≤ (N : ℤ)),
      l2Inner (paddedSample N X (-h + k)) f * l2Inner g (paddedSample N X k) by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk <;> [rfl;
        rw [paddedSample_eq_zero_of_not_mem X hk, l2Inner_zero_left, zero_mul]],
    show ∑ j ∈ Finset.Icc (1 : ℤ) N, l2Inner g (paddedSample N X (h + j)) *
      l2Inner (paddedSample N X j) f = ∑ j ∈ (Finset.Icc (1 : ℤ) N).filter
        (fun j ↦ 1 ≤ h + j ∧ h + j ≤ (N : ℤ)),
      l2Inner g (paddedSample N X (h + j)) * l2Inner (paddedSample N X j) f by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hj <;> [rfl;
        rw [paddedSample_eq_zero_of_not_mem X hj, l2Inner_zero_right, zero_mul]]]
  refine Finset.sum_bij (fun k _ ↦ -h + k) (fun k hk ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
    (fun j hj ↦ ⟨h + j, ?_, by omega⟩) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
  · rw [show h + (-h + k) = k by omega, mul_comm]

theorem star_empAutocovKernel_of_star {N : ℕ} {X : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (h : ℤ) :
    star (empAutocovKernel N X h) = empAutocovKernel N X h := by
  rw [empAutocovKernel_def, star_smul, star_nat_inv_c, star_sum]
  exact congrArg ((N : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ by
    rw [star_tensorKernel, star_paddedSample_of_star hX, star_paddedSample_of_star hX])

/-- Factorized expansion of $\widehat{c}_h^{\widetilde{\mathfrak{X}}}$ (`spectral_NN.tex`,
lines 759–765), setting out-of-range sample indices $h + k \notin \{1, \dots, N\}$ to zero. -/
theorem empAutocovKernel_empNetSamples (N M L : ℕ) (ξ : ℕ → ℤ → ℂ)
    (g : ℕ → ℤ → L2Q Q) (h : ℤ) : empAutocovKernel N (empNetSamples N M L ξ g) h =
      (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N, if 1 ≤ h + k ∧ h + k ≤ (N : ℤ) then
        ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ∑ j' ∈ Finset.Icc (-(L : ℤ)) L,
          ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
            (ξ m (h + k + j) * star (ξ m' (k + j'))) • tensorKernel (g m j) (g m' j') else 0 := by
  rw [empAutocovKernel_def]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [paddedSample_of_mem _ hk.1 hk.2]
  split_ifs with hmem
  · rw [paddedSample_of_mem _ hmem.1 hmem.2, empNetSamples_apply, empNetSamples_apply,
      show ((((h + k).toNat - 1 : ℕ) : ℤ) + 1) = h + k by omega,
      show (((k.toNat - 1 : ℕ) : ℤ) + 1) = k by omega, empNetField_apply, empNetField_apply]
    simp_rw [tensorKernel_sum_left', tensorKernel_sum_right', tensorKernel_smul_left,
      tensorKernel_smul_right, smul_smul]
    rw [Finset.sum_comm (s := Finset.range M)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_comm (s := Finset.range M) (t := Finset.Icc (-(L : ℤ)) L)]
  · rw [paddedSample_eq_zero_of_not_mem _ hmem, tensorKernel_zero_left]

/-- Real-coefficient specialization of `empAutocovKernel_empNetSamples` matching lines 762–764 of
`spectral_NN.tex`. -/
theorem empAutocovKernel_empNetSamples_real (N M L : ℕ) (ξ : ℕ → ℤ → ℝ)
    (g : ℕ → ℤ → L2Q Q) (h : ℤ) :
    empAutocovKernel N (empNetSamples N M L (fun m s ↦ (ξ m s : ℂ)) g) h =
      (N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N, if 1 ≤ h + k ∧ h + k ≤ (N : ℤ) then
        ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ∑ j' ∈ Finset.Icc (-(L : ℤ)) L,
          ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
            ((ξ m (h + k + j) * ξ m' (k + j') : ℝ) : ℂ) • tensorKernel (g m j) (g m' j')
      else 0 := by
  rw [empAutocovKernel_empNetSamples]
  refine congrArg ((N : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_); split_ifs
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ by
        rw [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  · rfl

end EmpiricalAutocovariances

/-! ### Section 3: Lag-Window Estimators Eqs. (4.2)–(4.3) and Loss -/

section LagWindowEstimatorsAndLoss

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

/-- Lag-window Fourier weight (`spectral_NN.tex`, line 748):
$\tilde{\omega}(h, \theta) = \frac{1}{2\pi} \omega(h/q) e^{-\mi h \theta}$. -/
noncomputable def tildeWeight (ω : ℝ → ℝ) (q : ℕ) (h : ℤ) (θ : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) : ℝ) : ℂ) *
    Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))
theorem tildeWeight_def (ω : ℝ → ℝ) (q : ℕ) (h : ℤ) (θ : ℝ) : tildeWeight ω q h θ =
    (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) : ℝ) : ℂ) *
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) := by rfl
theorem tildeWeight_eq_mul_spectralWeight (ω : ℝ → ℝ) (q : ℕ) (h : ℤ) (θ : ℝ) :
    tildeWeight ω q h θ = (ω ((h : ℝ) / q) : ℂ) * spectralWeight h θ := by
  rw [tildeWeight_def, spectralWeight_def, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
theorem star_tildeWeight (ω : ℝ → ℝ) (q : ℕ) (h : ℤ) (θ : ℝ) : star (tildeWeight ω q h θ) =
    (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) : ℝ) : ℂ) *
      Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [tildeWeight_def, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast,
    Complex.conj_ofReal, Complex.ofReal_intCast]; congr 2; ring
theorem norm_tildeWeight (ω : ℝ → ℝ) (q : ℕ) (h : ℤ) (θ : ℝ) :
    ‖tildeWeight ω q h θ‖ = (2 * Real.pi)⁻¹ * |ω ((h : ℝ) / q)| := by
  rw [tildeWeight_eq_mul_spectralWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_spectralWeight, mul_comm]

/-- Lag-window spectral density kernel estimator $\hat{f}^X(\theta)$ (Eqs. (4.2)–(4.3),
lines 740–756). -/
noncomputable def empSpectralKernel (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) : L2QQ Q :=
  ∑ h ∈ Finset.Icc (-(q : ℤ)) q, tildeWeight ω q h θ • empAutocovKernel N X h
theorem empSpectralKernel_def (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empSpectralKernel ω q N X θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q, tildeWeight ω q h θ • empAutocovKernel N X h := by rfl

/-- Lag-window spectral density operator estimator $\widehat{F}^X(\theta) =
\mathcal{K}_{\hat{f}^X(\theta)}$. -/
noncomputable def empSpectralOp (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q)
    (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q := kernelCLM (empSpectralKernel ω q N X θ)
theorem empSpectralOp_def (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empSpectralOp ω q N X θ = kernelCLM (empSpectralKernel ω q N X θ) := by rfl
@[simp] theorem hilbertSchmidtNorm_empSpectralOp (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q)
    (θ : ℝ) : (empSpectralOp ω q N X θ).hilbertSchmidtNorm = ‖empSpectralKernel ω q N X θ‖ :=
  hilbertSchmidtNorm_kernelCLM (empSpectralKernel ω q N X θ)

/-- Expanded double-sum representation of `empSpectralKernel` matching Eq. (4.2)
(lines 743–745). -/
theorem empSpectralKernel_eq_double_sum (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empSpectralKernel ω q N X θ = ∑ h ∈ Finset.Icc (-(q : ℤ)) q, tildeWeight ω q h θ •
      ((N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N,
        tensorKernel (paddedSample N X (h + k)) (paddedSample N X k)) := by
  simp_rw [empSpectralKernel_def, empAutocovKernel_def]

theorem continuous_empSpectralKernel (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) :
    Continuous (empSpectralKernel ω q N X) := by
  rw [show empSpectralKernel ω q N X = fun θ : ℝ ↦ ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
    tildeWeight ω q h θ • empAutocovKernel N X h from funext (empSpectralKernel_def ω q N X)]
  have hw : ∀ h : ℤ, Continuous fun θ : ℝ ↦ tildeWeight ω q h θ := fun h ↦ by
    rw [show tildeWeight ω q h = fun θ : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) : ℝ) : ℂ) *
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) from funext (tildeWeight_def ω q h)]
    fun_prop
  fun_prop

theorem continuous_empSpectralOp (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) :
    Continuous (empSpectralOp ω q N X) :=
  kernelCLMMap.continuous.comp (continuous_empSpectralKernel ω q N X)

/-- Self-adjointness of `empSpectralKernel` for any even lag-window kernel
$\omega(-s) = \omega(s)$. -/
theorem isSelfAdjointKernel_empSpectralKernel {ω : ℝ → ℝ} (hω : ∀ s : ℝ, ω (-s) = ω s)
    (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    IsSelfAdjointKernel (empSpectralKernel ω q N X θ) := by
  rw [isSelfAdjointKernel_iff]; intro f g
  rw [show l2Inner (kernelCLM (empSpectralKernel ω q N X θ) f) g = ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      tildeWeight ω q h θ * l2Inner (empAutocovOp N X h f) g by
    rw [empSpectralKernel_def, l2Inner_kernelCLM, hsInner_sum_left]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [hsInner_smul_left, ← l2Inner_kernelCLM, empAutocovOp_def],
    show l2Inner f (kernelCLM (empSpectralKernel ω q N X θ) g) = ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      star (tildeWeight ω q h θ) * l2Inner f (empAutocovOp N X h g) by
    rw [← star_l2Inner, empSpectralKernel_def, l2Inner_kernelCLM, hsInner_sum_left, star_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [hsInner_smul_left, star_mul', ← l2Inner_kernelCLM, empAutocovOp_def, star_l2Inner]]
  refine Finset.sum_bij (fun h _ ↦ -h) (fun h hh ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
    (fun h hh ↦ ⟨-h, ?_, neg_neg h⟩) (fun h _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hh ⊢; omega
  · simp only [Finset.mem_Icc] at hh ⊢; omega
  · have hw : star (tildeWeight ω q (-h) θ) = tildeWeight ω q h θ := by
      rw [star_tildeWeight, tildeWeight_def]
      simp only [Int.cast_neg, neg_div, hω ((h : ℝ) / q), neg_mul]
    rw [hw, ← l2Inner_empAutocovOp_neg, neg_neg]

/-- Loss function (Eq. (4.1), lines 719–721):
$\ell = \int_{-\pi}^{\pi} \|\hat{f}^X(\theta) - \hat{f}^Y(\theta)\|_{\mathcal{S}} \, d\theta$. -/
noncomputable def spectralNNLoss (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ‖
theorem spectralNNLoss_def (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) :
    spectralNNLoss ω q N X Y = ∫ θ in (-Real.pi)..Real.pi,
      ‖empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ‖ := by rfl
theorem spectralNNLoss_eq_hsNorm (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) :
    spectralNNLoss ω q N X Y = ∫ θ in (-Real.pi)..Real.pi,
      (empSpectralOp ω q N X θ - empSpectralOp ω q N Y θ).hilbertSchmidtNorm := by
  rw [spectralNNLoss_def]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [empSpectralOp_def, empSpectralOp_def, ← kernelCLM_sub, hilbertSchmidtNorm_kernelCLM]
theorem spectralNNLoss_nonneg (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) :
    0 ≤ spectralNNLoss ω q N X Y :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ norm_nonneg _

/-- Literal unnormalized right-hand side written in Eq. (4.1) (lines 722–726), omitting
the $(2\pi)^{-1}$ normalization from Eqs. (4.2)–(4.3). -/
noncomputable def literalUnnormalizedRHS (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖∑ h ∈ Finset.Icc (-(q : ℤ)) q, (ω ((h : ℝ) / q) : ℂ) •
    (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
      (empAutocovKernel N X h - empAutocovKernel N Y h))‖
theorem literalUnnormalizedRHS_def (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) :
    literalUnnormalizedRHS ω q N X Y =
      ∫ θ in (-Real.pi)..Real.pi, ‖∑ h ∈ Finset.Icc (-(q : ℤ)) q, (ω ((h : ℝ) / q) : ℂ) •
        (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          (empAutocovKernel N X h - empAutocovKernel N Y h))‖ := by rfl

/-- Exact $(2\pi)$ scaling discrepancy between the written RHS of Eq. (4.1) and the loss
$\ell$: `literalUnnormalizedRHS = (2 * π) * spectralNNLoss`. -/
theorem literalUnnormalizedRHS_eq_two_pi_mul_spectralNNLoss (ω : ℝ → ℝ) (q N : ℕ)
    (X Y : Fin N → L2Q Q) :
    literalUnnormalizedRHS ω q N X Y = 2 * Real.pi * spectralNNLoss ω q N X Y := by
  have hpt : ∀ θ : ℝ, ‖∑ h ∈ Finset.Icc (-(q : ℤ)) q, (ω ((h : ℝ) / q) : ℂ) •
        (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
          (empAutocovKernel N X h - empAutocovKernel N Y h))‖ =
      (2 * Real.pi) * ‖empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ‖ := by
    intro θ
    have hdiff : empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ • ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
          (ω ((h : ℝ) / q) : ℂ) • (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) •
            (empAutocovKernel N X h - empAutocovKernel N Y h)) := by
      rw [empSpectralKernel_def, empSpectralKernel_def, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [← smul_sub, smul_smul, smul_smul, tildeWeight_def]; congr 1; push_cast; ring
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le,
      ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  rw [literalUnnormalizedRHS_def, spectralNNLoss_def]; simp_rw [hpt]
  exact intervalIntegral.integral_const_mul (2 * Real.pi) _

/-- Repaired Eq. (4.1) identity: restoring $(2\pi)^{-1}$ yields equality. -/
theorem spectralNNLoss_eq_inv_two_pi_mul_literalUnnormalizedRHS (ω : ℝ → ℝ) (q N : ℕ)
    (X Y : Fin N → L2Q Q) :
    spectralNNLoss ω q N X Y = (2 * Real.pi)⁻¹ * literalUnnormalizedRHS ω q N X Y := by
  rw [literalUnnormalizedRHS_eq_two_pi_mul_spectralNNLoss, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]

/-- **Formal counterexample (Eq. (4.1), lines 719–727)**: the unnormalized right-hand side of
Eq. (4.1) differs strictly from $\ell$ on $[0, 1]$ with $N = 1$, $q = 1$, Truncated
kernel, $X_1 = \mathbf{1}_{[0, 1]}$, and $Y_1 = 0$, where $\ell = 1$ and the RHS equals $2\pi$.
-/
theorem exists_literalUnnormalizedRHS_ne_spectralNNLoss :
    ∃ (d : ℕ) (Q : Set (EuclideanDomain d)) (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q),
      0 < spectralNNLoss ω q N X Y ∧
      literalUnnormalizedRHS ω q N X Y ≠ spectralNNLoss ω q N X Y ∧
      literalUnnormalizedRHS ω q N X Y = 2 * Real.pi * spectralNNLoss ω q N X Y := by
  let Q₁ : Set (EuclideanDomain 1) := WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hvol : volume Q₁ = 1 := by
    have hp : (volume : Measure (EuclideanDomain 1)) Q₁ =
        (volume : Measure (Fin 1 → ℝ)) (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) :=
      (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
    rw [hp, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]; simp
  have hqfin : qMeasure Q₁ Set.univ ≠ ∞ := by
    rw [qMeasure_def, Measure.restrict_apply_univ, hvol]; exact ENNReal.one_ne_top
  let φ : L2Q Q₁ := indicatorConstLp 2 MeasurableSet.univ hqfin (1 : ℂ)
  have hφ_norm : ‖φ‖ = 1 := by
    rw [MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, qMeasure_def, hvol]
  let X : Fin 1 → L2Q Q₁ := fun _ ↦ φ; let Y : Fin 1 → L2Q Q₁ := fun _ ↦ 0
  have hX_cov : ∀ h : ℤ, empAutocovKernel 1 X h = if h = 0 then tensorKernel φ φ else 0 := by
    intro h; rw [empAutocovKernel_def, show Finset.Icc (1 : ℤ) (1 : ℕ) = {1} from rfl,
      Finset.sum_singleton]
    by_cases hh : h = 0
    · subst hh; simp [show paddedSample 1 X (1 : ℤ) = φ by simpa using paddedSample_fin X 0]
    · simp [hh, paddedSample_eq_zero_of_not_mem X (t := h + 1) (fun hm ↦ hh (by omega))]
  have hY_cov : ∀ h : ℤ, empAutocovKernel 1 Y h = 0 := fun h ↦ by
    rw [empAutocovKernel_def, show Finset.Icc (1 : ℤ) (1 : ℕ) = {1} from rfl,
      Finset.sum_singleton, show paddedSample 1 Y (1 : ℤ) = 0 by
        simpa using paddedSample_fin Y (0 : Fin 1)]
    simp
  have hloss : spectralNNLoss truncKernel 1 1 X Y = 1 := by
    have hconst : ∀ θ : ℝ, ‖empSpectralKernel truncKernel 1 1 X θ -
        empSpectralKernel truncKernel 1 1 Y θ‖ = (2 * Real.pi)⁻¹ := fun θ ↦ by
      have hsumY : ∑ h ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ),
          tildeWeight truncKernel 1 h θ • empAutocovKernel 1 Y h = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by rw [hY_cov h, smul_zero]
      have hdiff : empSpectralKernel truncKernel 1 1 X θ - empSpectralKernel truncKernel 1 1 Y θ =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ • tensorKernel φ φ := by
        rw [empSpectralKernel_def, empSpectralKernel_def, hsumY, sub_zero,
          Finset.sum_eq_single (0 : ℤ)]
        · simp [tildeWeight_def, hX_cov 0]
        · intro h _ hh; rw [hX_cov h, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hh), smul_zero]
        · intro h0; exact absurd (by simp : (0 : ℤ) ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)) h0
      rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_tensorKernel, hφ_norm, mul_one, mul_one]
    rw [spectralNNLoss_def]; simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  refine ⟨1, Q₁, truncKernel, 1, 1, X, Y, by linarith, ?_,
    literalUnnormalizedRHS_eq_two_pi_mul_spectralNNLoss truncKernel 1 1 X Y⟩
  rw [literalUnnormalizedRHS_eq_two_pi_mul_spectralNNLoss, hloss, mul_one]
  linarith [Real.two_le_pi]

end LagWindowEstimatorsAndLoss

/-! ### Section 4: $O(G)$ Identity Eq. (4.4) and Real Weights $r(h, h'; \theta)$ -/

section LinearInGExpansion

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

/-- Real-valued spectral cross-weight $r(h, h'; \theta)$ (`spectral_NN.tex`, lines 824–828):
$r(h, h'; \theta) = \frac{1}{4\pi^2} \omega(h/q)\omega(h'/q)\cos([h - h']\theta)$. -/
noncomputable def realSpectralCrossWeight (ω : ℝ → ℝ) (q : ℕ) (h h' : ℤ) (θ : ℝ) : ℝ :=
  (4 * Real.pi ^ 2)⁻¹ * ω ((h : ℝ) / q) * ω ((h' : ℝ) / q) * Real.cos (((h - h' : ℤ) : ℝ) * θ)
theorem realSpectralCrossWeight_def (ω : ℝ → ℝ) (q : ℕ) (h h' : ℤ) (θ : ℝ) :
    realSpectralCrossWeight ω q h h' θ = (4 * Real.pi ^ 2)⁻¹ * ω ((h : ℝ) / q) *
      ω ((h' : ℝ) / q) * Real.cos (((h - h' : ℤ) : ℝ) * θ) := by rfl

private theorem exp_neg_mul_I (r : ℝ) :
    Complex.exp (-((r : ℂ) * Complex.I)) = (Real.cos r : ℂ) - Complex.I * (Real.sin r : ℂ) := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]; ring

/-- Exact complex decomposition (`spectral_NN.tex`, lines 814–818):
$\tilde{\omega}(h, \theta) \overline{\tilde{\omega}(h', \theta)} = r(h, h'; \theta) - \mi
\frac{1}{4\pi^2} \omega(h/q)\omega(h'/q)\sin([h - h']\theta)$. -/
theorem tildeWeight_mul_star_tildeWeight (ω : ℝ → ℝ) (q : ℕ) (h h' : ℤ) (θ : ℝ) :
    tildeWeight ω q h θ * star (tildeWeight ω q h' θ) =
      (realSpectralCrossWeight ω q h h' θ : ℂ) - Complex.I * (((4 * Real.pi ^ 2)⁻¹ *
        ω ((h : ℝ) / q) * ω ((h' : ℝ) / q) * Real.sin (((h - h' : ℤ) : ℝ) * θ) : ℝ) : ℂ) := by
  rw [tildeWeight_def, star_tildeWeight, realSpectralCrossWeight_def]
  have hexp : Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((h' : ℂ) * (θ : ℂ) * Complex.I) =
      (Real.cos (((h - h' : ℤ) : ℝ) * θ) : ℂ) -
        Complex.I * (Real.sin (((h - h' : ℤ) : ℝ) * θ) : ℂ) := by
    rw [← Complex.exp_add, show -((h : ℂ) * (θ : ℂ) * Complex.I) +
      (h' : ℂ) * (θ : ℂ) * Complex.I = -((((((h - h' : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, exp_neg_mul_I]
  calc _ = (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) *
          ((2 * Real.pi : ℝ)⁻¹ * ω ((h' : ℝ) / q)) : ℝ) : ℂ) *
          (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp ((h' : ℂ) * (θ : ℂ) * Complex.I)) := by push_cast; ring
    _ = _ := by rw [hexp]; push_cast; ring

theorem re_tildeWeight_mul_star_tildeWeight (ω : ℝ → ℝ) (q : ℕ) (h h' : ℤ) (θ : ℝ) :
    (tildeWeight ω q h θ * star (tildeWeight ω q h' θ)).re =
      realSpectralCrossWeight ω q h h' θ := by
  rw [tildeWeight_mul_star_tildeWeight, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private theorem hsInner_empSpectralKernel_diff_aux (ω : ℝ → ℝ) (q N : ℕ)
    (X Y : Fin N → L2Q Q) (θ : ℝ) :
    hsInner (empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ)
        (empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ) =
      (N : ℂ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N X (h + k)) (paddedSample N X (h' + k')) *
              l2Inner (paddedSample N X k') (paddedSample N X k) -
             l2Inner (paddedSample N X (h + k)) (paddedSample N Y (h' + k')) *
              l2Inner (paddedSample N Y k') (paddedSample N X k) -
             l2Inner (paddedSample N Y (h + k)) (paddedSample N X (h' + k')) *
              l2Inner (paddedSample N X k') (paddedSample N Y k) +
             l2Inner (paddedSample N Y (h + k)) (paddedSample N Y (h' + k')) *
              l2Inner (paddedSample N Y k') (paddedSample N Y k))) := by
  have hlin : empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ =
      (N : ℂ)⁻¹ • ∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        tildeWeight ω q h θ • (tensorKernel (paddedSample N X (h + k)) (paddedSample N X k) -
          tensorKernel (paddedSample N Y (h + k)) (paddedSample N Y k)) := by
    rw [empSpectralKernel_def, empSpectralKernel_def, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [← smul_sub, empAutocovKernel_def, empAutocovKernel_def, ← smul_sub, smul_comm,
        ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]
  rw [hlin, hsInner_smul_left, hsInner_smul_right, star_nat_inv_c, ← mul_assoc,
    show (N : ℂ)⁻¹ * (N : ℂ)⁻¹ = (N : ℂ)⁻¹ ^ 2 by ring]; congr 1
  rw [hsInner_sum_left]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hsInner_sum_left]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsInner_sum_right]; refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [hsInner_sum_right]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [hsInner_smul_left, hsInner_smul_right]
  simp only [hsInner_sub_left, hsInner_sub_right, hsInner_tensorKernel, star_l2Inner]; ring

/-- Exact four-term squared Hilbert-Schmidt expansion (Eq. (4.4), lines 794–810) for
arbitrary complex-valued sample sequences $X, Y : \mathrm{Fin}\, N \to L^2(\mathcal{Q})$ (using
$\overline{\langle a, b \rangle} = \langle b, a \rangle$ on the second factor of each pair). -/
theorem norm_sq_empSpectralKernel_sub_eq (ω : ℝ → ℝ) (q N : ℕ) (X Y : Fin N → L2Q Q) (θ : ℝ) :
    ((‖empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N X (h + k)) (paddedSample N X (h' + k')) *
              l2Inner (paddedSample N X k') (paddedSample N X k))) -
      (N : ℂ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N X (h + k)) (paddedSample N Y (h' + k')) *
              l2Inner (paddedSample N Y k') (paddedSample N X k))) -
      (N : ℂ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N Y (h + k)) (paddedSample N X (h' + k')) *
              l2Inner (paddedSample N X k') (paddedSample N Y k))) +
      (N : ℂ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N Y (h + k)) (paddedSample N Y (h' + k')) *
              l2Inner (paddedSample N Y k') (paddedSample N Y k))) := by
  rw [Complex.ofReal_pow, ← hsInner_self, hsInner_empSpectralKernel_diff_aux]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem l2Inner_eq_ofReal_re_of_star {f g : L2Q Q} (hf : star f = f)
    (hg : star g = g) : l2Inner f g = ((l2Inner f g).re : ℂ) ∧ l2Inner g f = l2Inner f g := by
  have hsym : l2Inner g f = l2Inner f g := by rw [← l2Inner_star_star, hf, hg]
  have him : (l2Inner f g).im = 0 := Complex.conj_eq_iff_im.1 (by rw [conj_l2Inner, hsym])
  exact ⟨by conv_lhs => rw [← Complex.re_add_im (l2Inner f g), him]; simp, hsym⟩

private theorem real_cross_sum4_re (ω : ℝ → ℝ) (q N : ℕ) {A B : Fin N → L2Q Q}
    (hA : ∀ k : Fin N, star (A k) = A k) (hB : ∀ k : Fin N, star (B k) = B k) (θ : ℝ) :
    ((N : ℂ)⁻¹ ^ 2 * ∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          tildeWeight ω q h θ * star (tildeWeight ω q h' θ) *
            (l2Inner (paddedSample N A (h + k)) (paddedSample N B (h' + k')) *
              l2Inner (paddedSample N B k') (paddedSample N A k))).re =
      (N : ℝ)⁻¹ ^ 2 * ∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          realSpectralCrossWeight ω q h h' θ *
            ((l2Inner (paddedSample N A (h + k)) (paddedSample N B (h' + k'))).re *
              (l2Inner (paddedSample N A k) (paddedSample N B k')).re) := by
  rw [show (N : ℂ)⁻¹ ^ 2 = (((N : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_)
  obtain ⟨h1, _⟩ := l2Inner_eq_ofReal_re_of_star (star_paddedSample_of_star hA (h + k))
    (star_paddedSample_of_star hB (h' + k'))
  obtain ⟨h2, hsym⟩ := l2Inner_eq_ofReal_re_of_star (star_paddedSample_of_star hA k)
    (star_paddedSample_of_star hB k')
  rw [hsym, h1, h2, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re, Complex.ofReal_re, re_tildeWeight_mul_star_tildeWeight]

/-- Real-valued four-term expansion (Eq. (4.4) with weights $r(h, h'; \theta)$,
`spectral_NN.tex`, lines 819–828): when $X_k$ and $Y_k$ are real-valued, the imaginary sine parts
of $\tilde{\omega}(h, \theta)\overline{\tilde{\omega}(h', \theta)}$ cancel identically and
$\langle b, a \rangle = \langle a, b \rangle$. -/
theorem norm_sq_empSpectralKernel_sub_eq_real (ω : ℝ → ℝ) (q N : ℕ) {X Y : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (hY : ∀ k : Fin N, star (Y k) = Y k) (θ : ℝ) :
    ‖empSpectralKernel ω q N X θ - empSpectralKernel ω q N Y θ‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          realSpectralCrossWeight ω q h h' θ *
            ((l2Inner (paddedSample N X (h + k)) (paddedSample N X (h' + k'))).re *
              (l2Inner (paddedSample N X k) (paddedSample N X k')).re)) -
      (N : ℝ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          realSpectralCrossWeight ω q h h' θ *
            ((l2Inner (paddedSample N X (h + k)) (paddedSample N Y (h' + k'))).re *
              (l2Inner (paddedSample N X k) (paddedSample N Y k')).re)) -
      (N : ℝ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          realSpectralCrossWeight ω q h h' θ *
            ((l2Inner (paddedSample N Y (h + k)) (paddedSample N X (h' + k'))).re *
              (l2Inner (paddedSample N Y k) (paddedSample N X k')).re)) +
      (N : ℝ)⁻¹ ^ 2 * (∑ h ∈ Finset.Icc (-(q : ℤ)) q, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        ∑ h' ∈ Finset.Icc (-(q : ℤ)) q, ∑ k' ∈ Finset.Icc (1 : ℤ) N,
          realSpectralCrossWeight ω q h h' θ *
            ((l2Inner (paddedSample N Y (h + k)) (paddedSample N Y (h' + k'))).re *
              (l2Inner (paddedSample N Y k) (paddedSample N Y k')).re)) := by
  have hc := congrArg Complex.re (norm_sq_empSpectralKernel_sub_eq ω q N X Y θ)
  rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.sub_re,
    real_cross_sum4_re ω q N hX hX θ, real_cross_sum4_re ω q N hX hY θ,
    real_cross_sum4_re ω q N hY hX θ, real_cross_sum4_re ω q N hY hY θ] at hc; exact hc

/-- Bilinear $L^2(\mathcal{Q})$ inner-product factorization for deterministic network fields,
showing cross-inner products depend only on $O(G)$ grid evaluations of $\mathfrak{g}_{m, j}$. -/
theorem l2Inner_empNetField_right (M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q)
    (f : L2Q Q) (t : ℤ) : l2Inner f (empNetField M L ξ g t) =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        star (ξ m (t + j)) * l2Inner f (g m j) := by
  rw [empNetField_apply, l2Inner_def, sum_inner]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, ← l2Inner_def, RCLike.star_def]

theorem l2Inner_empNetField_both (M L : ℕ) (ξ : ℕ → ℤ → ℂ) (g : ℕ → ℤ → L2Q Q)
    (t t' : ℤ) : l2Inner (empNetField M L ξ g t) (empNetField M L ξ g t') =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        ∑ m' ∈ Finset.range M, ∑ j' ∈ Finset.Icc (-(L : ℤ)) L,
          ξ m (t + j) * star (ξ m' (t' + j')) * l2Inner (g m j) (g m' j') := by
  rw [empNetField_apply, l2Inner_def, inner_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, ← l2Inner_def, l2Inner_empNetField_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring

end LinearInGExpansion

/-! ### Section 5: Algorithm 1 Cospectrum and Quadspectrum -/

section AlgorithmOneCospectrumQuadspectrum

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

/-- Estimated cospectrum kernel (`spectral_NN.tex`, Algorithm 1 Step 6, lines 870–875):
$\hat{p}^X(\theta) = \frac{1}{2\pi} \sum_{|h| \le q} \omega(h/q) \widehat{c}_h^X \cos(h\theta)$.
-/
noncomputable def empCospectrumKernel (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q)
    (θ : ℝ) : L2QQ Q := ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
  (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) •
    empAutocovKernel N X h
theorem empCospectrumKernel_def (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empCospectrumKernel ω q N X θ = ∑ h ∈ Finset.Icc (-(q : ℤ)) q, (((2 * Real.pi : ℝ)⁻¹ *
      ω ((h : ℝ) / q) * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • empAutocovKernel N X h := by rfl

/-- Estimated quadspectrum kernel (`spectral_NN.tex`, Algorithm 1 Step 6, lines 876–881):
$\hat{q}^X(\theta) = \frac{1}{2\pi} \sum_{|h| \le q} \omega(h/q) \widehat{c}_h^X \sin(h\theta)$.
-/
noncomputable def empQuadspectrumKernel (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q)
    (θ : ℝ) : L2QQ Q := ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
  (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
    empAutocovKernel N X h
theorem empQuadspectrumKernel_def (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empQuadspectrumKernel ω q N X θ = ∑ h ∈ Finset.Icc (-(q : ℤ)) q, (((2 * Real.pi : ℝ)⁻¹ *
      ω ((h : ℝ) / q) * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) • empAutocovKernel N X h := by rfl

/-- Decomposition $\hat{f}^X(\theta) = \hat{p}^X(\theta) - \mi \hat{q}^X(\theta)$ into estimated
cospectrum and quadspectrum. -/
theorem empSpectralKernel_eq_cospectrum_sub_I_quadspectrum (ω : ℝ → ℝ) (q N : ℕ)
    (X : Fin N → L2Q Q) (θ : ℝ) : empSpectralKernel ω q N X θ =
      empCospectrumKernel ω q N X θ - Complex.I • empQuadspectrumKernel ω q N X θ := by
  rw [empSpectralKernel_def, empCospectrumKernel_def, empQuadspectrumKernel_def,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [smul_smul, ← sub_smul]; congr 1
  rw [tildeWeight_def, show -((h : ℂ) * (θ : ℂ) * Complex.I) =
      -((((h : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring, exp_neg_mul_I]; push_cast; ring

theorem star_empCospectrumKernel_of_star (ω : ℝ → ℝ) (q N : ℕ) {X : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (θ : ℝ) :
    star (empCospectrumKernel ω q N X θ) = empCospectrumKernel ω q N X θ := by
  rw [empCospectrumKernel_def, star_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal, star_empAutocovKernel_of_star hX h]

theorem star_empQuadspectrumKernel_of_star (ω : ℝ → ℝ) (q N : ℕ) {X : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (θ : ℝ) :
    star (empQuadspectrumKernel ω q N X θ) = empQuadspectrumKernel ω q N X θ := by
  rw [empQuadspectrumKernel_def, star_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal, star_empAutocovKernel_of_star hX h]

theorem empCospectrumKernel_neg (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empCospectrumKernel ω q N X (-θ) = empCospectrumKernel ω q N X θ := by
  simp only [empCospectrumKernel_def, mul_neg, Real.cos_neg]

theorem empQuadspectrumKernel_neg (ω : ℝ → ℝ) (q N : ℕ) (X : Fin N → L2Q Q) (θ : ℝ) :
    empQuadspectrumKernel ω q N X (-θ) = -empQuadspectrumKernel ω q N X θ := by
  rw [empQuadspectrumKernel_def, empQuadspectrumKernel_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [mul_neg, Real.sin_neg, mul_neg, Complex.ofReal_neg, neg_smul]

theorem empSpectralKernel_neg_of_star (ω : ℝ → ℝ) (q N : ℕ) {X : Fin N → L2Q Q}
    (hX : ∀ k : Fin N, star (X k) = X k) (θ : ℝ) :
    empSpectralKernel ω q N X (-θ) = star (empSpectralKernel ω q N X θ) := by
  rw [empSpectralKernel_eq_cospectrum_sub_I_quadspectrum,
    empSpectralKernel_eq_cospectrum_sub_I_quadspectrum, empCospectrumKernel_neg,
    empQuadspectrumKernel_neg, star_sub, star_smul, Complex.star_def, Complex.conj_I,
    star_empCospectrumKernel_of_star ω q N hX θ, star_empQuadspectrumKernel_of_star ω q N hX θ]
  simp [sub_eq_add_neg]

private theorem norm_sq_sub_I_smul_of_star {P Qs : L2QQ Q} (hP : star P = P)
    (hQ : star Qs = Qs) : ‖P - Complex.I • Qs‖ ^ 2 = ‖P‖ ^ 2 + ‖Qs‖ ^ 2 := by
  have him : (⟪P, Qs⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1 <| by
    calc (starRingEnd ℂ) ⟪P, Qs⟫_ℂ = ⟪Qs, P⟫_ℂ := inner_conj_symm Qs P
      _ = ⟪star P, star Qs⟫_ℂ := (inner_star_star P Qs).symm
      _ = ⟪P, Qs⟫_ℂ := by rw [hP, hQ]
  have hre : RCLike.re ⟪P, Complex.I • Qs⟫_ℂ = 0 := by
    rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, him]
    ring
  rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, Complex.norm_I, one_mul]; ring

/-- Orthogonal Pythagoras identity for real-valued samples:
$\|\hat{f}^X(\theta)\|_{\mathcal{S}}^2 = \|\hat{p}^X(\theta)\|_{\mathcal{S}}^2 +
\|\hat{q}^X(\theta)\|_{\mathcal{S}}^2$. -/
theorem norm_sq_empSpectralKernel_eq_cospectrum_add_quadspectrum (ω : ℝ → ℝ) (q N : ℕ)
    {X : Fin N → L2Q Q} (hX : ∀ k : Fin N, star (X k) = X k) (θ : ℝ) :
    ‖empSpectralKernel ω q N X θ‖ ^ 2 =
      ‖empCospectrumKernel ω q N X θ‖ ^ 2 + ‖empQuadspectrumKernel ω q N X θ‖ ^ 2 := by
  rw [empSpectralKernel_eq_cospectrum_sub_I_quadspectrum]
  exact norm_sq_sub_I_smul_of_star (star_empCospectrumKernel_of_star ω q N hX θ)
    (star_empQuadspectrumKernel_of_star ω q N hX θ)

/-- Algorithm 1 Step 6 cospectrum expansion in terms of real-valued neural parameters $\xi_{m, t}$
and spatial basis networks $\mathfrak{g}_{m, j}$ (`spectral_NN.tex`, lines 870–883). -/
theorem empCospectrumKernel_empNetSamples_real (ω : ℝ → ℝ) (q N M L : ℕ) (ξ : ℕ → ℤ → ℝ)
    (g : ℕ → ℤ → L2Q Q) (θ : ℝ) :
    empCospectrumKernel ω q N (empNetSamples N M L (fun m s ↦ (ξ m s : ℂ)) g) θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) •
          ((N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N, if 1 ≤ h + k ∧ h + k ≤ (N : ℤ) then
            ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ∑ j' ∈ Finset.Icc (-(L : ℤ)) L,
              ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
                ((ξ m (h + k + j) * ξ m' (k + j') : ℝ) : ℂ) • tensorKernel (g m j) (g m' j')
          else 0) := by
  rw [empCospectrumKernel_def]; simp_rw [empAutocovKernel_empNetSamples_real]

/-- Algorithm 1 Step 6 quadspectrum expansion in terms of real-valued neural parameters
$\xi_{m, t}$ and spatial basis networks $\mathfrak{g}_{m, j}$ (`spectral_NN.tex`, lines 876–883).
-/
theorem empQuadspectrumKernel_empNetSamples_real (ω : ℝ → ℝ) (q N M L : ℕ) (ξ : ℕ → ℤ → ℝ)
    (g : ℕ → ℤ → L2Q Q) (θ : ℝ) :
    empQuadspectrumKernel ω q N (empNetSamples N M L (fun m s ↦ (ξ m s : ℂ)) g) θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
        (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
          ((N : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N, if 1 ≤ h + k ∧ h + k ≤ (N : ℤ) then
            ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ∑ j' ∈ Finset.Icc (-(L : ℤ)) L,
              ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
                ((ξ m (h + k + j) * ξ m' (k + j') : ℝ) : ℂ) • tensorKernel (g m j) (g m' j')
          else 0) := by
  rw [empQuadspectrumKernel_def]; simp_rw [empAutocovKernel_empNetSamples_real]

end AlgorithmOneCospectrumQuadspectrum

end Papers.arxiv_2601_00284
