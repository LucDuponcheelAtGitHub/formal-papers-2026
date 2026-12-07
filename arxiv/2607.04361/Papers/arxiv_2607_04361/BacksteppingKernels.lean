module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.Simplex
import Papers.arxiv_2607_04361.Constants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Backstepping Controller Kernels and Joint Measurability

This module formalizes Assumption 1 (`ass:fnbound`) and the recursive Appendix A construction
(`app:kndef`) of the Volterra backstepping controller kernels $\{k_n\}_{n \ge 2}$ via corrected
$(p - 1 - j, m)$-shuffle coupling operators $B_n^m$, together with joint measurability, uniform
boundedness on compact simplices, and $L^2(T_n(x))$ membership of each kernel slice.

## Main declarations

* `Papers.arxiv-2607.04361.PlantAssump`: growth and joint measurability assumption on plant
  Volterra kernels $\{f_n\}_{n \ge 2}$.
* `Papers.arxiv-2607.04361.shuffles`, `Papers.arxiv-2607.04361.shuffleLeft`,
  `Papers.arxiv-2607.04361.shuffleRight`, `Papers.arxiv-2607.04361.shuffleEquiv`:
  $(p - 1 - j, m)$-shuffles and coordinate bijection `Fin n ⊕ Unit ≃ Fin p ⊕ Fin m`.
* `Papers.arxiv-2607.04361.couplingOp`, `Papers.arxiv-2607.04361.rawKernelOp`,
  `Papers.arxiv-2607.04361.controllerKernel`: corrected Appendix A coupling operator $B_n^m$,
  characteristic source integrand $G_n$, and recursive controller kernels $k_n$.
* `Papers.arxiv-2607.04361.measurable_controllerKernel`,
  `Papers.arxiv-2607.04361.controllerKernel_memLp_two`,
  `Papers.arxiv-2607.04361.rawKernelOp_memLp_two`: joint measurability and $L^2(T_n(x))$ slice
  membership under `PlantAssump`.

## Source correspondence

Formalizes plant assumptions and Appendix A kernel recursion of `arXiv:2607.04361v1`:
* Section 2.2 (`sec:assumption`), `ass:fnbound` (`eq:fnbound`): `PlantAssump`.
* Appendix A (`app:kndef`), `eq:Ddef`–`eq:kndef`: `couplingOp`, `rawKernelOp`,
  `controllerKernel`, `controllerKernel_two_eq`, `controllerKernel_succ_eq`.

## Formalization Notes

* Appendix A (`app:kndef`, `eq:Ddef`–`eq:kndef`) in `arXiv:2607.04361v1`: `eq:Bdef` applies
  `D_j^{n-m+1,m} k_{n-m+1}` to `n - m + 1` spatial arguments while keeping
  `f_m(s, \xi_{n-m+1}, \dots, \xi_n)` outside the shuffle sum, and `eq:kndef` writes the upper
  summation limit `m = n` (which would reference an undefined order-1 kernel `k_1`) rather than
  `m = n - 1`. Here `couplingOp` shuffles `{i | j ≤ i}` across both `k_{n-m+1}` and `f_m` via
  `(p - 1 - j, m)`-shuffles and `controllerKernel` sums over `2 ≤ m ≤ n - 1`; see
  `README.md` (`## Formalization Notes`) and the explicit counterexample on the constant
  quadratic plant in `AppendixAErratum.lean`.
-/

public section

open MeasureTheory Set Finset

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Plant Assumption and Elementary $L^2$ Simplex Helpers -/

/-- Standing plant-kernel growth and joint measurability assumption: positive constants
$D_f, \rho_f > 0$ such that $|f_n(x, \xi)| \le n!\, D_f / \rho_f^{n-1}$ on $T_n(x)$ for all
$n \ge 2$ and $x \in [0, 1]$. -/
def PlantAssump (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (D_f rho_f : ℝ) : Prop :=
  0 < D_f ∧ 0 < rho_f ∧ (∀ n, Measurable (Function.uncurry (f n))) ∧
    ∀ n ≥ 2, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n x,
      |f n x ξ| ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1)

/-- Characterization of `PlantAssump`. -/
@[simp, grind =]
theorem plantAssump_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (D_f rho_f : ℝ) :
    PlantAssump f D_f rho_f ↔
      0 < D_f ∧ 0 < rho_f ∧ (∀ n, Measurable (Function.uncurry (f n))) ∧
        ∀ n ≥ 2, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n x,
          |f n x ξ| ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1) :=
  Iff.rfl

/-- Positivity of the plant amplitude constant $D_f$ under `PlantAssump`. -/
theorem PlantAssump.D_f_pos {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) : 0 < D_f :=
  hf.1

/-- Positivity of the plant analyticity radius $\rho_f$ under `PlantAssump`. -/
theorem PlantAssump.rho_f_pos {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) : 0 < rho_f :=
  hf.2.1

/-- Joint measurability of `(x, ξ) ↦ f n x ξ` under `PlantAssump`. -/
theorem PlantAssump.measurable_uncurry {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) : Measurable (Function.uncurry (f n)) :=
  hf.2.2.1 n

/-- Slice measurability of `ξ ↦ f n x ξ` under `PlantAssump`. -/
theorem PlantAssump.measurable_slice {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) (x : ℝ) : Measurable (f n x) :=
  (hf.measurable_uncurry n).comp (measurable_const.prodMk measurable_id)

/-- Pointwise bound on `|f n x ξ|` on the ordered simplex $T_n(x)$ for $x \in [0, 1]$ and
$n \ge 2$. -/
theorem PlantAssump.bound {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ simplex n x) :
    |f n x ξ| ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1) :=
  hf.2.2.2 n hn x hx ξ hξ

private lemma memLp_two_of_measurable_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (hfin : IsFiniteMeasure (μ.restrict s)) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ s, |g x| ≤ M) :
    MemLp g 2 (μ.restrict s) := by
  have := hfin
  refine (memLp_top_of_bound hg.aestronglyMeasurable M ?_).mono_exponent le_top
  rw [ae_restrict_iff' hs]
  exact Filter.Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx

private lemma integrableOn_of_measurable_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (hfin : IsFiniteMeasure (μ.restrict s)) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ s, |g x| ≤ M) :
    IntegrableOn g s μ :=
  memLp_one_iff_integrable.mp
    ((memLp_two_of_measurable_bound hs hfin hg hM).mono_exponent one_le_two)

private lemma simplexL2Norm_sq_le_of_bound {n : ℕ} {x M : ℝ} (hx : 0 ≤ x)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (hb : ∀ ξ ∈ simplex n x, |g ξ| ≤ M) :
    simplexL2Norm n x g ^ 2 ≤ M ^ 2 * (x ^ n / (n.factorial : ℝ)) := by
  have hfin : IsFiniteMeasure (volume.restrict (simplex n x)) := by
    rw [← simplexMeasure_def]; infer_instance
  have hmem : MemLp g 2 (simplexMeasure n x) :=
    memLp_two_of_measurable_bound (measurableSet_simplex n x) hfin hg hb
  rw [simplexL2Norm_sq_eq_integral hmem]
  have hle : (∫ ξ in simplex n x, |g ξ| ^ 2) ≤ ∫ _ in simplex n x, M ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ (measurableSet_simplex n x) fun ξ hξ ↦ ?_
    · simpa [IntegrableOn, simplexMeasure_def, sq_abs] using hmem.integrable_sq
    · exact integrableOn_const (hs := (isCompact_simplex n x).measure_lt_top.ne)
    · exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ hξ) 2
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
    volume_simplex hx, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))]

/-- Each slice `f n x` under `PlantAssump` is square-integrable on $T_n(x)$. -/
theorem PlantAssump.memLp_two_slice {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (f n x) 2 (simplexMeasure n x) := by
  have hfin : IsFiniteMeasure (volume.restrict (simplex n x)) := by
    rw [← simplexMeasure_def]; infer_instance
  exact memLp_two_of_measurable_bound (measurableSet_simplex n x) hfin (hf.measurable_slice n x)
    fun _ hξ ↦ hf.bound hn hx hξ

/-- $L^2(T_n(x))$ slice bound for the plant kernels $f_n$ under `PlantAssump`. -/
theorem PlantAssump.simplexL2Norm_sq_le {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL2Norm n x (f n x) ^ 2 ≤
      (n.factorial : ℝ) * (D_f / rho_f ^ (n - 1)) ^ 2 * x ^ n := by
  have hle := simplexL2Norm_sq_le_of_bound hx.1 (hf.measurable_slice n x)
    fun _ hξ ↦ hf.bound hn hx hξ
  refine hle.trans_eq ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have heq : (∫ x, (t * f x - g x) ^ 2 ∂μ) = t ^ 2 * A - 2 * t * B + C := by
      have hsub : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
        (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
      calc
        (∫ x, (t * f x - g x) ^ 2 ∂μ)
            = ∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring
        _ = (∫ x, t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) ∂μ) + C := integral_add hsub hg2
        _ = ((∫ x, t ^ 2 * f x ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ) + C := by
              rw [integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))]
        _ = t ^ 2 * A - 2 * t * B + C := by rw [integral_const_mul, integral_const_mul]
    linarith
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · by_cases hB : B = 0
    · simp [hB, ← hA0]
    · exfalso
      have hbad := hquad ((C + 1) / (2 * B))
      rw [← hA0] at hbad
      have hval : ((C + 1) / (2 * B)) ^ 2 * 0 - 2 * ((C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hB]; ring
      linarith
  · have hgood := hquad (B / A)
    have hval : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hval, div_nonneg_iff] at hgood
    rcases hgood with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Cauchy--Schwarz inequality on $[a, b]$:
$(\int_a^b F(s)\,ds)^2 \le (b - a) \int_a^b |F(s)|^2\,ds$. -/
theorem sq_integral_le_len_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : Measurable F) {M : ℝ} (hb : ∀ s ∈ Set.Icc a b, |F s| ≤ M) :
    (∫ s in Set.Icc a b, F s) ^ 2 ≤ (b - a) * ∫ s in Set.Icc a b, |F s| ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := by
    have : Fact (volume (Set.Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    infer_instance
  have hmem : MemLp F 2 (volume.restrict (Set.Icc a b)) :=
    memLp_two_of_measurable_bound measurableSet_Icc hfin hF hb
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (volume.restrict (Set.Icc a b)) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hF2 : Integrable (fun s ↦ F s ^ 2) (volume.restrict (Set.Icc a b)) := by
    simpa [sq_abs] using hmem.integrable_sq
  have h1F : Integrable (fun s ↦ (1 : ℝ) * F s) (volume.restrict (Set.Icc a b)) := by
    simpa using (memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two))
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq h1 hF2 h1F
  have hint1 : (∫ _ in Set.Icc a b, (1 : ℝ) ^ 2) = b - a := by
    rw [setIntegral_const, one_pow, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hint2 : (∫ s in Set.Icc a b, F s ^ 2) = ∫ s in Set.Icc a b, |F s| ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ (sq_abs _).symm)
  have hintL : (∫ s in Set.Icc a b, (1 : ℝ) * F s) = ∫ s in Set.Icc a b, F s := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ one_mul _)
  rw [hint1, hint2, hintL] at hcs
  exact hcs

/-- Cauchy--Schwarz inequality on the ordered $n$-simplex $T_n(x)$ for $L^2(T_n(x))$ functions. -/
theorem integral_mul_le_simplexL2Norm_mul_simplexL2Norm {n : ℕ} {x : ℝ}
    {f g : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (simplexMeasure n x))
    (hg : MemLp g 2 (simplexMeasure n x)) :
    (∫ ξ in simplex n x, f ξ * g ξ) ≤ simplexL2Norm n x f * simplexL2Norm n x g := by
  have hf2 : Integrable (fun ξ ↦ f ξ ^ 2) (simplexMeasure n x) := by
    simpa [sq_abs] using hf.integrable_sq
  have hg2 : Integrable (fun ξ ↦ g ξ ^ 2) (simplexMeasure n x) := by
    simpa [sq_abs] using hg.integrable_sq
  have hfg : Integrable (fun ξ ↦ f ξ * g ξ) (simplexMeasure n x) :=
    hf.integrable_mul hg
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf2 hg2 hfg
  have h1 : (∫ ξ in simplex n x, f ξ ^ 2) = simplexL2Norm n x f ^ 2 := by
    rw [simplexL2Norm_sq_eq_integral hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (sq_abs _).symm)
  have h2 : (∫ ξ in simplex n x, g ξ ^ 2) = simplexL2Norm n x g ^ 2 := by
    rw [simplexL2Norm_sq_eq_integral hg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (sq_abs _).symm)
  change (∫ ξ in simplex n x, f ξ * g ξ) ^ 2 ≤
      (∫ ξ in simplex n x, f ξ ^ 2) * (∫ ξ in simplex n x, g ξ ^ 2) at hcs
  rw [h1, h2, ← mul_pow] at hcs
  have hle := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (mul_nonneg (simplexL2Norm_nonneg n x f) (simplexL2Norm_nonneg n x g))] at hle
  exact (le_abs_self _).trans (Real.sqrt_sq_eq_abs _ ▸ hle)

/-! ## Section 2: Shuffles and Corrected Appendix A Operators -/

/-- The tail index set `{i : Fin n | j ≤ i.1}` of coordinates at or above index `j`. -/
def tailFin (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ j ≤ i.1)

theorem tailFin_def (n j : ℕ) :
    tailFin n j = Finset.univ.filter (fun i : Fin n ↦ j ≤ i.1) := by rfl

@[simp]
theorem mem_tailFin_iff {n j : ℕ} {i : Fin n} : i ∈ tailFin n j ↔ j ≤ i.1 := by
  simp [tailFin]

theorem card_tailFin (n j : ℕ) : (tailFin n j).card = n - j := by
  have himg : tailFin n j =
      Finset.univ.image (fun k : Fin (n - j) ↦ (⟨j + k.1, by have := k.isLt; omega⟩ : Fin n)) := by
    ext i
    simp only [mem_tailFin_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ⟨⟨i.1 - j, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
    rintro ⟨k, rfl⟩
    dsimp
    omega
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- The finite set of `(p - 1 - j, m)`-shuffles `S` chosen from `tailFin n j`. -/
def shuffles (n p j : ℕ) : Finset (Finset (Fin n)) :=
  (tailFin n j).powersetCard (p - 1 - j)

theorem shuffles_def (n p j : ℕ) :
    shuffles n p j = (tailFin n j).powersetCard (p - 1 - j) := by rfl

@[simp]
theorem mem_shuffles_iff {n p j : ℕ} {S : Finset (Fin n)} :
    S ∈ shuffles n p j ↔ S ⊆ tailFin n j ∧ S.card = p - 1 - j :=
  Finset.mem_powersetCard

theorem card_tailFin_sdiff {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1) (hj : j < p)
    {S : Finset (Fin n)} (hS : S ∈ shuffles n p j) :
    (tailFin n j \ S).card = m := by
  rw [mem_shuffles_iff] at hS
  rw [Finset.card_sdiff_of_subset hS.1, card_tailFin, hS.2]
  omega

theorem card_shuffles_le {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1) (hj : j < p) :
    (shuffles n p j).card ≤ Nat.choose n m := by
  rw [shuffles_def, Finset.card_powersetCard, card_tailFin]
  have heq : Nat.choose (n - j) (p - 1 - j) = Nat.choose (n - j) m := by
    have h1 : p - 1 - j ≤ n - j := by omega
    rw [← Nat.choose_symm h1]
    congr 1
    omega
  rw [heq]
  exact Nat.choose_le_choose m (by omega)

/-- Preceding simplex boundary coordinate $\xi_{j-1}$ with convention $\xi_{-1} := y$. -/
def prevCoord {n : ℕ} (y : ℝ) (ξ : Fin n → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then y else if hj1 : j - 1 < n then ξ ⟨j - 1, hj1⟩ else y

@[simp]
theorem prevCoord_zero {n : ℕ} (y : ℝ) (ξ : Fin n → ℝ) : prevCoord y ξ 0 = y := by
  simp [prevCoord]

theorem prevCoord_succ {n : ℕ} (y : ℝ) (ξ : Fin n → ℝ) {j : ℕ} (hj : j < n) :
    prevCoord y ξ (j + 1) = ξ ⟨j, hj⟩ := by
  simp [prevCoord, hj]

theorem coord_le_prevCoord {n : ℕ} {y : ℝ} {ξ : Fin n → ℝ} (hξ : ξ ∈ simplex n y)
    {j : ℕ} (hj : j < n) :
    ξ ⟨j, hj⟩ ≤ prevCoord y ξ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp [(hξ.1 _).2]
  · have hj1 : j - 1 < n := by omega
    simp only [prevCoord, hpos.ne', ↓reduceIte, hj1, ↓reduceDIte]
    exact hξ.2 (Fin.mk_le_mk.mpr (by omega))

theorem prevCoord_le {n : ℕ} {y : ℝ} {ξ : Fin n → ℝ} (hξ : ξ ∈ simplex n y) (j : ℕ) :
    prevCoord y ξ j ≤ y := by
  by_cases hj : j = 0
  · subst hj; simp
  · by_cases hj1 : j - 1 < n
    · simp only [prevCoord, hj, ↓reduceIte, hj1, ↓reduceDIte]
      exact (hξ.1 _).2
    · simp [prevCoord, hj, hj1]

theorem sum_prevCoord_sub {n p : ℕ} (hp : p ≤ n) (y : ℝ) (ξ : Fin n → ℝ) :
    ∑ j : Fin p, (prevCoord y ξ j.1 - ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 hp⟩) =
      if hp0 : p = 0 then 0 else y - ξ ⟨p - 1, by omega⟩ := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hkt : k ≤ n := Nat.le_of_succ_le hp
    have ih' := ih hkt
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases k with _ | k'
    · simp [prevCoord_zero]
    · simp only [Nat.succ_ne_zero, ↓reduceDIte] at ih' ⊢
      rw [ih', prevCoord_succ y ξ (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

/-- First spatial argument tuple $\eta \in \mathbb{R}^p$ produced from `(s, ξ)` by inserting
`s` at slot `j` and placing the `S`-coordinates after `j` in increasing order. -/
def shuffleLeft {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n)) (hS : S.card = p - 1 - j)
    (s : ℝ) (ξ : Fin n → ℝ) (i : Fin p) : ℝ :=
  if hi : i.1 < j then ξ ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩
  else if hieq : i.1 = j then s
  else ξ (S.orderEmbOfFin hS ⟨i.1 - j - 1, by omega⟩)

theorem shuffleLeft_of_lt {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n))
    (hS : S.card = p - 1 - j) (s : ℝ) (ξ : Fin n → ℝ) {i : Fin p} (hi : i.1 < j) :
    shuffleLeft hjn S hS s ξ i = ξ ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ := by
  simp [shuffleLeft, hi]

theorem shuffleLeft_of_eq {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n))
    (hS : S.card = p - 1 - j) (s : ℝ) (ξ : Fin n → ℝ) {i : Fin p} (hi : i.1 = j) :
    shuffleLeft hjn S hS s ξ i = s := by
  simp [shuffleLeft, hi]

theorem shuffleLeft_of_gt {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n))
    (hS : S.card = p - 1 - j) (s : ℝ) (ξ : Fin n → ℝ) {i : Fin p} (hi : j < i.1) :
    shuffleLeft hjn S hS s ξ i = ξ (S.orderEmbOfFin hS ⟨i.1 - j - 1, by omega⟩) := by
  have hnot : ¬ i.1 < j := by omega
  have hne : i.1 ≠ j := by omega
  simp [shuffleLeft, hnot, hne]

/-- Second spatial argument tuple $\zeta \in \mathbb{R}^m$ produced from `ξ` by selecting the
complement `T`-coordinates in increasing order. -/
@[expose] def shuffleRight {n m : ℕ} (T : Finset (Fin n)) (hT : T.card = m)
    (ξ : Fin n → ℝ) (r : Fin m) : ℝ :=
  ξ (T.orderEmbOfFin hT r)

/-- Index equivalence `Fin n ⊕ Unit ≃ Fin p ⊕ Fin m` corresponding to inserting `s` at slot `j`
and splitting the tail `{i : Fin n | j ≤ i.1}` into `(S, tailFin n j \ S)`. -/
@[expose] def shuffleEquiv {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1) (hj : j < p)
    (S : Finset (Fin n)) (hS : S ∈ shuffles n p j) :
    Fin n ⊕ Unit ≃ Fin p ⊕ Fin m :=
  let hSc : S.card = p - 1 - j := (mem_shuffles_iff.mp hS).2
  let hSs : S ⊆ tailFin n j := (mem_shuffles_iff.mp hS).1
  let T : Finset (Fin n) := tailFin n j \ S
  let hTc : T.card = m := card_tailFin_sdiff hm hn hj hS
  { toFun := fun x ↦ match x with
      | Sum.inr () => Sum.inl ⟨j, hj⟩
      | Sum.inl a =>
        if ha : a.1 < j then Sum.inl ⟨a.1, by omega⟩
        else if haS : a ∈ S then
          let idx := (S.orderIsoOfFin hSc).symm ⟨a, haS⟩
          Sum.inl ⟨j + 1 + idx.1, by omega⟩
        else
          have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨mem_tailFin_iff.mpr (by omega), haS⟩
          Sum.inr ((T.orderIsoOfFin hTc).symm ⟨a, haT⟩)
    invFun := fun y ↦ match y with
      | Sum.inl i =>
        if hi : i.1 < j then Sum.inl ⟨i.1, by omega⟩
        else if hieq : i.1 = j then Sum.inr ()
        else Sum.inl (S.orderEmbOfFin hSc ⟨i.1 - j - 1, by omega⟩)
      | Sum.inr r => Sum.inl (T.orderEmbOfFin hTc r)
    left_inv := fun x ↦ by
      rcases x with a | ⟨⟩
      · dsimp only
        by_cases ha : a.1 < j
        · simp only [ha, ↓reduceDIte]
        · simp only [ha, ↓reduceDIte]
          by_cases haS : a ∈ S
          · simp only [haS, ↓reduceDIte]
            set idx := (S.orderIsoOfFin hSc).symm ⟨a, haS⟩
            split_ifs
            · omega
            · omega
            · congr 1
              have hsub : (⟨j + 1 + idx.1 - j - 1, by omega⟩ : Fin (p - 1 - j)) = idx :=
                Fin.ext (by dsimp; omega)
              rw [hsub, ← Finset.coe_orderIsoOfFin_apply]
              exact congrArg Subtype.val ((S.orderIsoOfFin hSc).apply_symm_apply ⟨a, haS⟩)
          · simp only [haS, ↓reduceDIte]
            rw [← Finset.coe_orderIsoOfFin_apply]
            exact congrArg (fun z : T ↦ Sum.inl z.1)
              ((T.orderIsoOfFin hTc).apply_symm_apply
                ⟨a, Finset.mem_sdiff.mpr ⟨mem_tailFin_iff.mpr (by omega), haS⟩⟩)
      · simp
    right_inv := fun y ↦ by
      rcases y with i | r
      · dsimp only
        by_cases hi : i.1 < j
        · simp only [hi, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte]
          by_cases hieq : i.1 = j
          · simp only [hieq, ↓reduceDIte]
            exact congrArg Sum.inl (Fin.ext hieq.symm)
          · simp only [hieq, ↓reduceDIte]
            set a := S.orderEmbOfFin hSc ⟨i.1 - j - 1, by omega⟩
            have haS : a ∈ S := Finset.orderEmbOfFin_mem S hSc _
            have ha_not_lt : ¬ a.1 < j := by
              have := mem_tailFin_iff.mp (hSs haS)
              omega
            simp only [ha_not_lt, ↓reduceDIte, haS]
            have hidx : ∀ haS' : a ∈ S,
                (S.orderIsoOfFin hSc).symm ⟨a, haS'⟩ = ⟨i.1 - j - 1, by omega⟩ :=
              fun haS' ↦ (S.orderIsoOfFin hSc).symm_apply_eq.mpr
                (Subtype.ext (Finset.coe_orderIsoOfFin_apply S hSc _).symm)
            apply congrArg Sum.inl
            apply Fin.ext
            have heq := congrArg Fin.val (hidx haS)
            dsimp at heq ⊢
            omega
      · dsimp only
        set a := T.orderEmbOfFin hTc r
        have haT : a ∈ T := Finset.orderEmbOfFin_mem T hTc r
        have ha_mem := Finset.mem_sdiff.mp haT
        have ha_not_lt : ¬ a.1 < j := by
          have := mem_tailFin_iff.mp ha_mem.1
          omega
        simp only [ha_not_lt, ↓reduceDIte, ha_mem.2]
        have hreq : ∀ haT' : a ∈ T, (T.orderIsoOfFin hTc).symm ⟨a, haT'⟩ = r :=
          fun haT' ↦ (T.orderIsoOfFin hTc).symm_apply_eq.mpr
            (Subtype.ext (Finset.coe_orderIsoOfFin_apply T hTc _).symm)
        rw [hreq] }

/-- Corrected Appendix A coupling operator $B_n^m[k, f](y, \xi)$ using $(p - 1 - j, m)$-shuffles
$(S, T)$ of `{i : Fin n | j ≤ i.1}` for $2 \le m \le n - 1$ and $p = n - m + 1$. -/
noncomputable def couplingOp (n m : ℕ) (k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ)
    (f : ℝ → (Fin m → ℝ) → ℝ) (y : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  if _ : 2 ≤ m ∧ m ≤ n - 1 then
    let p := n - m + 1
    ∑ j : Fin p, ∑ S ∈ shuffles n p j.1,
      if hSm : S ∈ shuffles n p j.1 then
        let T := tailFin n j.1 \ S
        have hSc : S.card = p - 1 - j.1 := (Finset.mem_powersetCard.mp hSm).2
        have hTc : T.card = m := card_tailFin_sdiff (by omega) (by omega) j.2 hSm
        ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          k y (shuffleLeft (by omega) S hSc s ξ) * f s (shuffleRight T hTc ξ)
      else 0
  else 0

theorem couplingOp_def (n m : ℕ) (k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ)
    (f : ℝ → (Fin m → ℝ) → ℝ) (y : ℝ) (ξ : Fin n → ℝ) :
    couplingOp n m k f y ξ =
      if _ : 2 ≤ m ∧ m ≤ n - 1 then
        let p := n - m + 1
        ∑ j : Fin p, ∑ S ∈ shuffles n p j.1,
          if hSm : S ∈ shuffles n p j.1 then
            let T := tailFin n j.1 \ S
            ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
              k y (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) s ξ) *
                f s (shuffleRight T (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) ξ)
          else 0
      else 0 := by rfl

/-- Recursive Appendix A controller kernels $\{k_n\}_{n \ge 2}$ defined along characteristics
using the corrected coupling operators $B_n^m$ ($2 \le m \le n - 1$). -/
noncomputable def controllerKernel (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) :
    (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => fun _ _ ↦ 0
  | n + 2 => fun x ξ ↦
    -∫ s in Set.Icc (0 : ℝ) (ξ ⟨n + 1, Nat.lt_succ_self _⟩),
      (f (n + 2) (x - ξ ⟨n + 1, Nat.lt_succ_self _⟩ + s)
          (fun i ↦ ξ i - ξ ⟨n + 1, Nat.lt_succ_self _⟩ + s) -
        ∑ m ∈ Finset.Icc 2 (n + 1),
          couplingOp (n + 2) m
            (fun y η ↦ if _ : 2 ≤ m ∧ m ≤ n + 1 then
              controllerKernel f (n + 2 - m + 1) y η else 0)
            (f m)
            (x - ξ ⟨n + 1, Nat.lt_succ_self _⟩ + s)
            (fun i ↦ ξ i - ξ ⟨n + 1, Nat.lt_succ_self _⟩ + s))

/-- The characteristic source integrand $G_n = f_n - \sum_{m=2}^{n-1} B_n^m[k_{n-m+1}, f_m]$
appearing in the recursive integral formula for $k_n$. -/
noncomputable def rawKernelOp (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (x : ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  if 2 ≤ n then
    f n x ξ - ∑ m ∈ Finset.Icc 2 (n - 1),
      couplingOp n m (controllerKernel f (n - m + 1)) (f m) x ξ
  else 0

theorem rawKernelOp_two_eq (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (ξ : Fin 2 → ℝ) :
    rawKernelOp f 2 x ξ = f 2 x ξ := by
  simp [rawKernelOp]

theorem rawKernelOp_succ_eq (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {k : ℕ} (hk : 3 ≤ k)
    (x : ℝ) (ξ : Fin k → ℝ) :
    rawKernelOp f k x ξ =
      f k x ξ - ∑ m ∈ Finset.Icc 2 (k - 1),
        couplingOp k m (controllerKernel f (k - m + 1)) (f m) x ξ := by
  simp [rawKernelOp, show 2 ≤ k by omega]

theorem controllerKernel_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (ξ : Fin 0 → ℝ) :
    controllerKernel f 0 x ξ = 0 := by simp [controllerKernel]

theorem controllerKernel_one (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (ξ : Fin 1 → ℝ) :
    controllerKernel f 1 x ξ = 0 := by simp [controllerKernel]

private lemma couplingOp_congr_left {n m : ℕ}
    {k₁ k₂ : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} (f : ℝ → (Fin m → ℝ) → ℝ)
    (hk : 2 ≤ m ∧ m ≤ n - 1 → ∀ y η, k₁ y η = k₂ y η) (y : ℝ) (ξ : Fin n → ℝ) :
    couplingOp n m k₁ f y ξ = couplingOp n m k₂ f y ξ := by
  unfold couplingOp
  split_ifs with hm
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [hS, ↓reduceDIte]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [hk hm]
  · rfl

theorem controllerKernel_eq_integral_rawKernelOp (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ)
    {k : ℕ} (hk : 2 ≤ k) (x : ℝ) (ξ : Fin k → ℝ) :
    controllerKernel f k x ξ =
      -∫ s in Set.Icc (0 : ℝ) (ξ ⟨k - 1, by omega⟩),
        rawKernelOp f k (x - ξ ⟨k - 1, by omega⟩ + s)
          (fun i ↦ ξ i - ξ ⟨k - 1, by omega⟩ + s) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp only [controllerKernel, rawKernelOp, show 2 ≤ m + 2 by omega, ↓reduceIte]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  refine couplingOp_congr_left (f r) (fun _ y η ↦ ?_) _ _
  simp [hr.1, show r ≤ m + 1 by omega]

/-- Base case `eq:k2def` of the Appendix A recursion for $k_2$. -/
theorem controllerKernel_two_eq (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (x : ℝ)
    (ξ : Fin 2 → ℝ) :
    controllerKernel f 2 x ξ =
      -∫ s in Set.Icc (0 : ℝ) (ξ ⟨1, by decide⟩),
        f 2 (x - ξ ⟨1, by decide⟩ + s) ![ξ ⟨0, by decide⟩ - ξ ⟨1, by decide⟩ + s, s] := by
  rw [controllerKernel_eq_integral_rawKernelOp f (le_refl 2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [rawKernelOp_two_eq]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Inductive step matching corrected `eq:kndef` ($2 \le m \le n - 1$) of Appendix A. -/
theorem controllerKernel_succ_eq (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {k : ℕ} (hk : 3 ≤ k)
    (x : ℝ) (ξ : Fin k → ℝ) :
    controllerKernel f k x ξ =
      -∫ s in Set.Icc (0 : ℝ) (ξ ⟨k - 1, by omega⟩),
        (f k (x - ξ ⟨k - 1, by omega⟩ + s) (fun i ↦ ξ i - ξ ⟨k - 1, by omega⟩ + s) -
          ∑ m ∈ Finset.Icc 2 (k - 1),
            couplingOp k m (controllerKernel f (k - m + 1)) (f m)
              (x - ξ ⟨k - 1, by omega⟩ + s) (fun i ↦ ξ i - ξ ⟨k - 1, by omega⟩ + s)) := by
  rw [controllerKernel_eq_integral_rawKernelOp f (by omega)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  exact rawKernelOp_succ_eq f hk _ _

/-! ## Section 3: Measurability and Pointwise Boundedness of Controller Kernels -/

private lemma measurable_setIntegral_Icc {α : Type*} [MeasurableSpace α]
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun a ↦ ∫ s in Set.Icc (lo a) (hi a), F a s := by
  have hEq : (fun a ↦ ∫ s in Set.Icc (lo a) (hi a), F a s) =
      fun a ↦ ∫ s, (if lo a ≤ s ∧ s ≤ hi a then F a s else 0) := by
    ext a
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [Set.indicator, Set.mem_Icc]
  rw [hEq]
  have hmeas : Measurable (Function.uncurry fun a s ↦ if lo a ≤ s ∧ s ≤ hi a then F a s else 0) :=
    Measurable.ite
      ((measurableSet_le (hlo.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hhi.comp measurable_fst)))
      hF measurable_const
  exact (hmeas.stronglyMeasurable.integral_prod_right).measurable

private lemma measurable_shuffleLeft {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n))
    (hS : S.card = p - 1 - j) :
    Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ shuffleLeft hjn S hS q.2 q.1.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [shuffleLeft]
  split_ifs
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  · exact measurable_snd
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

private lemma measurable_shuffleRight {n m : ℕ} (T : Finset (Fin n)) (hT : T.card = m) :
    Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ shuffleRight T hT q.1.2) := by
  refine Measurable.of_eval fun r ↦ ?_
  exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

/-- Joint measurability of the coupling operator `couplingOp n m k g`. -/
theorem measurable_couplingOp {n m : ℕ}
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hk : Measurable (Function.uncurry k)) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (couplingOp n m k g)) := by
  unfold couplingOp
  split_ifs with hm
  · refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun S _ ↦ ?_
    by_cases hSm : S ∈ shuffles n (n - m + 1) j.1
    · simp only [hSm, ↓reduceDIte]
      have hlo : Measurable (fun q : ℝ × (Fin n → ℝ) ↦ q.2 ⟨j.1, by omega⟩) :=
        (measurable_pi_apply _).comp measurable_snd
      have hhi : Measurable (fun q : ℝ × (Fin n → ℝ) ↦ prevCoord q.1 q.2 j.1) := by
        dsimp only [prevCoord]
        split_ifs
        · exact measurable_fst
        · exact (measurable_pi_apply _).comp measurable_snd
        · exact measurable_fst
      have hF : Measurable (Function.uncurry fun (q : ℝ × (Fin n → ℝ)) (s : ℝ) ↦
          k q.1 (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) s q.2) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) q.2)) := by
        have h1 : Measurable (fun p : (ℝ × (Fin n → ℝ)) × ℝ ↦
            k p.1.1 (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) p.2 p.1.2)) :=
          hk.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_shuffleLeft (by omega) S _))
        have h2 : Measurable (fun p : (ℝ × (Fin n → ℝ)) × ℝ ↦
            g p.2 (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) p.1.2)) :=
          hg.comp (measurable_snd.prodMk (measurable_shuffleRight _ _))
        exact h1.mul h2
      exact measurable_setIntegral_Icc hlo hhi hF
    · simp only [hSm, ↓reduceDIte]
      exact measurable_const
  · exact measurable_const

/-- `shuffleLeft` maps `(s, ξ)` with `ξ ∈ simplex n y` and `s ∈ [ξ_j, prevCoord y ξ j]` into
`simplex p y`. -/
theorem shuffleLeft_mem_simplex {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) {S : Finset (Fin n)} (hS : S ∈ shuffles n p j) {y s : ℝ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ simplex n y) (hs : s ∈ Set.Icc (ξ ⟨j, by omega⟩) (prevCoord y ξ j)) :
    shuffleLeft (by omega) S ((mem_shuffles_iff.mp hS).2) s ξ ∈ simplex p y := by
  have hSs : S ⊆ tailFin n j := (mem_shuffles_iff.mp hS).1
  have hSc : S.card = p - 1 - j := (mem_shuffles_iff.mp hS).2
  have hprev : prevCoord y ξ j ≤ y := prevCoord_le hξ j
  have hs0 : 0 ≤ s := le_trans (hξ.1 _).1 hs.1
  have hsy : s ≤ y := le_trans hs.2 hprev
  refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · unfold shuffleLeft
    split_ifs
    · exact hξ.1 _
    · exact ⟨hs0, hsy⟩
    · exact hξ.1 _
  · have hab' : a.1 ≤ b.1 := hab
    by_cases hb : b.1 < j
    · have ha : a.1 < j := by omega
      rw [shuffleLeft_of_lt _ _ _ _ _ hb, shuffleLeft_of_lt _ _ _ _ _ ha]
      exact hξ.2 (Fin.mk_le_mk.mpr hab')
    · by_cases hbeq : b.1 = j
      · by_cases ha : a.1 < j
        · rw [shuffleLeft_of_eq _ _ _ _ _ hbeq, shuffleLeft_of_lt _ _ _ _ _ ha]
          have hjpos : j ≠ 0 := by omega
          have hjprev : prevCoord y ξ j = ξ ⟨j - 1, by omega⟩ := by
            simp only [prevCoord, hjpos, ↓reduceIte, show j - 1 < n by omega, ↓reduceDIte]
          have ha_le : ξ ⟨j - 1, by omega⟩ ≤ ξ ⟨a.1, by omega⟩ :=
            hξ.2 (Fin.mk_le_mk.mpr (by omega))
          exact le_trans hs.2 (hjprev.trans_le ha_le)
        · have haeq : a.1 = j := by omega
          rw [shuffleLeft_of_eq _ _ _ _ _ hbeq, shuffleLeft_of_eq _ _ _ _ _ haeq]
      · have hbgt : j < b.1 := by omega
        rw [shuffleLeft_of_gt _ _ _ _ _ hbgt]
        have hbS := mem_tailFin_iff.mp
          (hSs (Finset.orderEmbOfFin_mem S hSc ⟨b.1 - j - 1, by omega⟩))
        by_cases ha : a.1 < j
        · rw [shuffleLeft_of_lt _ _ _ _ _ ha]
          exact hξ.2 (Fin.le_iff_val_le_val.mpr (le_trans ha.le hbS))
        · by_cases haeq : a.1 = j
          · rw [shuffleLeft_of_eq _ _ _ _ _ haeq]
            exact le_trans (hξ.2 (Fin.le_iff_val_le_val.mpr hbS)) hs.1
          · have hagt : j < a.1 := by omega
            rw [shuffleLeft_of_gt _ _ _ _ _ hagt]
            exact hξ.2 ((S.orderEmbOfFin hSc).monotone (Fin.mk_le_mk.mpr (by omega)))

/-- `shuffleRight` maps `ξ ∈ simplex n y` with `s ∈ [ξ_j, prevCoord y ξ j]` into `simplex m s`. -/
theorem shuffleRight_mem_simplex {n p m j : ℕ} (hm : 1 ≤ m) (hn : n = p + m - 1)
    (hj : j < p) {S : Finset (Fin n)} (hS : S ∈ shuffles n p j) {y s : ℝ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ simplex n y) (hs : s ∈ Set.Icc (ξ ⟨j, by omega⟩) (prevCoord y ξ j)) :
    shuffleRight (tailFin n j \ S) (card_tailFin_sdiff hm hn hj hS) ξ ∈ simplex m s := by
  set T := tailFin n j \ S
  have hTc : T.card = m := card_tailFin_sdiff hm hn hj hS
  refine ⟨fun r ↦ ⟨(hξ.1 _).1, ?_⟩, fun a b hab ↦ ?_⟩
  · have hrT := Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem T hTc r)
    have hjr : j ≤ (T.orderEmbOfFin hTc r).1 := mem_tailFin_iff.mp hrT.1
    exact le_trans (hξ.2 (Fin.mk_le_mk.mpr hjr)) hs.1
  · exact hξ.2 ((T.orderEmbOfFin hTc).monotone hab)

/-- Characteristic shift `ξ - ξ_{n-1} + s` maps `simplex n x` into `simplex n (x - ξ_{n-1} + s)`
for `s ∈ [0, ξ_{n-1}]`. -/
theorem shifted_mem_simplex {n : ℕ} (hn : 1 ≤ n) {x s : ℝ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ simplex n x) (hs : s ∈ Set.Icc (0 : ℝ) (ξ ⟨n - 1, by omega⟩)) :
    (fun i : Fin n ↦ ξ i - ξ ⟨n - 1, by omega⟩ + s) ∈
      simplex n (x - ξ ⟨n - 1, by omega⟩ + s) := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun a b hab ↦ ?_⟩
  · have hlast : ξ ⟨n - 1, by omega⟩ ≤ ξ i :=
      hξ.2 (Fin.mk_le_mk.mpr (by omega))
    linarith [hs.1]
  · linarith [(hξ.1 i).2]
  · have := hξ.2 hab
    linarith

/-- Characteristic base coordinate `x - ξ_{n-1} + s` stays in `[0, 1]` for `x ∈ [0, 1]`,
`ξ ∈ simplex n x`, and `s ∈ [0, ξ_{n-1}]`. -/
theorem shifted_base_mem_Icc {n : ℕ} (hn : 1 ≤ n) {x s : ℝ} {ξ : Fin n → ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hξ : ξ ∈ simplex n x)
    (hs : s ∈ Set.Icc (0 : ℝ) (ξ ⟨n - 1, by omega⟩)) :
    x - ξ ⟨n - 1, by omega⟩ + s ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ξ ⟨n - 1, by omega⟩ ≤ x := (hξ.1 _).2
  exact ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩

/-- Uniform bound on `couplingOp n m k g` over simplices from bounds on `k` and `g`. -/
theorem bounded_couplingOp {n m : ℕ}
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkMeas : Measurable (Function.uncurry k)) (hgMeas : Measurable (Function.uncurry g))
    {Mk Mg : ℝ} (hMk : 0 ≤ Mk) (hMg : 0 ≤ Mg)
    (hk : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) y, |k y η| ≤ Mk)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg) :
    ∃ M ≥ 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n y, |couplingOp n m k g y ξ| ≤ M := by
  unfold couplingOp
  split_ifs with hm
  · let p := n - m + 1
    refine ⟨(p : ℝ) * ((Nat.choose n m : ℝ) * (Mk * Mg)), by positivity, fun y hy ξ hξ ↦ ?_⟩
    have hsum1 : |∑ j : Fin p, ∑ S ∈ shuffles n p j.1,
        if hSm : S ∈ shuffles n p j.1 then
          ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
            k y (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) s ξ) *
              g s (shuffleRight (tailFin n j.1 \ S)
                (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) ξ)
        else 0| ≤ ∑ j : Fin p, ∑ _S ∈ shuffles n p j.1, (Mk * Mg) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS ↦ ?_)
      simp only [hS, ↓reduceDIte]
      have hab : ξ ⟨j.1, by omega⟩ ≤ prevCoord y ξ j.1 := coord_le_prevCoord hξ (by omega)
      have hlen : prevCoord y ξ j.1 - ξ ⟨j.1, by omega⟩ ≤ 1 := by
        linarith [prevCoord_le hξ j.1, (hξ.1 ⟨j.1, by omega⟩).1, hy.2]
      have hfin : IsFiniteMeasure
          (volume.restrict (Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1))) := by
        have : Fact (volume (Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1)) < ⊤) :=
          ⟨isCompact_Icc.measure_lt_top⟩
        infer_instance
      have hmeasF : Measurable (fun s ↦
          k y (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hS).2) s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hS) ξ)) := by
        have h1 : Measurable (fun s ↦ k y (shuffleLeft (by omega) S
            ((mem_shuffles_iff.mp hS).2) s ξ)) :=
          hkMeas.comp (measurable_const.prodMk
            ((measurable_shuffleLeft (by omega) S ((mem_shuffles_iff.mp hS).2)).comp
              ((measurable_const : Measurable fun _ : ℝ ↦ (y, ξ)).prodMk measurable_id)))
        have h2 : Measurable (fun s ↦ g s (shuffleRight (tailFin n j.1 \ S)
            (card_tailFin_sdiff (by omega) (by omega) j.2 hS) ξ)) :=
          hgMeas.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ ↦
            shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hS) ξ))
        exact h1.mul h2
      have hbdF : ∀ s ∈ Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          |k y (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hS).2) s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hS) ξ)| ≤ Mk * Mg := by
        intro s hs
        rw [abs_mul]
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hξ.1 _).1 hs.1, le_trans (le_trans hs.2 (prevCoord_le hξ j.1)) hy.2⟩
        refine mul_le_mul
          (hk y hy _ (shuffleLeft_mem_simplex (p := p) (m := m) (by omega) (by omega)
            j.2 hS hξ hs))
          (hg s hs01 _ (shuffleRight_mem_simplex (p := p) (m := m) (by omega) (by omega)
            j.2 hS hξ hs))
          (abs_nonneg _) hMk
      refine (abs_integral_le_integral_abs).trans ?_
      have hint : (∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          |k y (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hS).2) s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hS) ξ)|) ≤
          ∫ _ in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1), Mk * Mg := by
        refine setIntegral_mono_on
          (integrableOn_of_measurable_bound measurableSet_Icc hfin
            (continuous_abs.measurable.comp hmeasF)
            fun s hs ↦ by simpa only [Function.comp_apply, abs_abs] using hbdF s hs)
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hbdF
      refine hint.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      exact mul_le_of_le_one_left (mul_nonneg hMk hMg) hlen
    refine hsum1.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ j : Fin p, ((shuffles n p j.1).card : ℝ) * (Mk * Mg) ≤
        (Nat.choose n m : ℝ) * (Mk * Mg) := fun j ↦
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_shuffles_le (by omega) (by omega) j.2)) (mul_nonneg hMk hMg)
    refine (Finset.sum_le_sum fun j _ ↦ hcard j).trans_eq ?_
    simp [Finset.card_univ, p]
  · exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

private lemma controllerKernel_measurable_and_bdd
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f) :
    ∀ n : ℕ, Measurable (Function.uncurry (controllerKernel f n)) ∧
      ∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n x,
        |controllerKernel f n x ξ| ≤ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · refine ⟨?_, 0, le_rfl, fun _ _ _ _ ↦ by simp [controllerKernel_zero]⟩
      have h0 : Function.uncurry (controllerKernel f 0) = fun _ ↦ 0 := by
        ext ⟨x, ξ⟩; exact controllerKernel_zero f x ξ
      rw [h0]; exact measurable_const
    · refine ⟨?_, 0, le_rfl, fun _ _ _ _ ↦ by simp [controllerKernel_one]⟩
      have h1 : Function.uncurry (controllerKernel f 1) = fun _ ↦ 0 := by
        ext ⟨x, ξ⟩; exact controllerKernel_one f x ξ
      rw [h1]; exact measurable_const
    · have hm_lt : ∀ m ∈ Finset.Icc 2 (k + 1),
          Measurable (Function.uncurry (controllerKernel f (k + 2 - m + 1))) ∧
            ∃ M ≥ 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (k + 2 - m + 1) y,
              |controllerKernel f (k + 2 - m + 1) y η| ≤ M := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact ih (k + 2 - m + 1) (by omega)
      have hGmeas : Measurable (Function.uncurry (rawKernelOp f (k + 2))) := by
        have hEq : Function.uncurry (rawKernelOp f (k + 2)) = fun p : ℝ × (Fin (k + 2) → ℝ) ↦
            f (k + 2) p.1 p.2 - ∑ m ∈ Finset.Icc 2 (k + 1),
              couplingOp (k + 2) m (controllerKernel f (k + 2 - m + 1)) (f m) p.1 p.2 := by
          ext ⟨x, ξ⟩
          simp [rawKernelOp]
        rw [hEq]
        refine (hf.measurable_uncurry (k + 2)).sub (Finset.measurable_sum _ fun m hm ↦ ?_)
        exact measurable_couplingOp (hm_lt m hm).1 (hf.measurable_uncurry m)
      have hkmeas : Measurable (Function.uncurry (controllerKernel f (k + 2))) := by
        have hEq : Function.uncurry (controllerKernel f (k + 2)) =
            fun q : ℝ × (Fin (k + 2) → ℝ) ↦
              -∫ s in Set.Icc (0 : ℝ) (q.2 ⟨k + 1, Nat.lt_succ_self _⟩),
                rawKernelOp f (k + 2) (q.1 - q.2 ⟨k + 1, Nat.lt_succ_self _⟩ + s)
                  (fun i ↦ q.2 i - q.2 ⟨k + 1, Nat.lt_succ_self _⟩ + s) := by
          ext ⟨x, ξ⟩
          exact controllerKernel_eq_integral_rawKernelOp f (by omega) x ξ
        rw [hEq]
        refine Measurable.neg (measurable_setIntegral_Icc measurable_const
          ((measurable_pi_apply _).comp measurable_snd) ?_)
        have h1 : Measurable (fun p : (ℝ × (Fin (k + 2) → ℝ)) × ℝ ↦
            p.1.1 - p.1.2 ⟨k + 1, Nat.lt_succ_self _⟩ + p.2) :=
          Measurable.add
            (Measurable.sub (measurable_fst.comp measurable_fst)
              ((measurable_pi_apply (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2))).comp
                (measurable_snd.comp measurable_fst)))
            measurable_snd
        have h2 : Measurable (fun p : (ℝ × (Fin (k + 2) → ℝ)) × ℝ ↦
            fun i : Fin (k + 2) ↦
              p.1.2 i - p.1.2 ⟨k + 1, Nat.lt_succ_self _⟩ + p.2) :=
          Measurable.of_eval fun i ↦
            Measurable.add
              (Measurable.sub
                ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
                ((measurable_pi_apply (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2))).comp
                  (measurable_snd.comp measurable_fst)))
              measurable_snd
        exact hGmeas.comp (h1.prodMk h2)
      have hGbdd_terms : ∀ m ∈ Finset.Icc 2 (k + 1), ∃ M ≥ 0,
          ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (k + 2) y,
            |couplingOp (k + 2) m (controllerKernel f (k + 2 - m + 1)) (f m) y η| ≤ M := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        obtain ⟨Mk, hMk, hkbd⟩ := (hm_lt m (Finset.mem_Icc.mpr hm)).2
        have hMg : 0 ≤ (m.factorial : ℝ) * D_f / rho_f ^ (m - 1) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le)
            (pow_nonneg hf.rho_f_pos.le _)
        exact bounded_couplingOp (hm_lt m (Finset.mem_Icc.mpr hm)).1 (hf.measurable_uncurry m)
          hMk hMg hkbd (fun s hs ζ hζ ↦ hf.bound hm.1 hs hζ)
      choose Mterm hMterm0 hMtermbd using hGbdd_terms
      set Mf : ℝ := ((k + 2).factorial : ℝ) * D_f / rho_f ^ (k + 1)
      have hMf : 0 ≤ Mf :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le) (pow_nonneg hf.rho_f_pos.le _)
      set MG : ℝ := Mf + ∑ m ∈ (Finset.Icc 2 (k + 1)).attach, Mterm m.1 m.2
      have hMG : 0 ≤ MG :=
        add_nonneg hMf (Finset.sum_nonneg fun m _ ↦ hMterm0 m.1 m.2)
      have hGbd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (k + 2) y,
          |rawKernelOp f (k + 2) y η| ≤ MG := by
        intro y hy η hη
        rcases k with _ | k'
        · rw [rawKernelOp_two_eq]
          have hsum_nn : 0 ≤ ∑ m ∈ (Finset.Icc 2 1).attach, Mterm m.1 m.2 :=
            Finset.sum_nonneg fun m _ ↦ hMterm0 m.1 m.2
          exact (hf.bound (by omega) hy hη).trans (le_add_of_nonneg_right hsum_nn)
        · rw [rawKernelOp_succ_eq f (by omega)]
          change |f (k' + 3) y η - ∑ m ∈ Finset.Icc 2 (k' + 2),
              couplingOp (k' + 3) m (controllerKernel f (k' + 3 - m + 1)) (f m) y η| ≤ MG
          refine (abs_sub _ _).trans (add_le_add (hf.bound (by omega) hy hη) ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Finset.sum_attach (s := Finset.Icc 2 (k' + 2))]
          exact Finset.sum_le_sum fun m _ ↦ hMtermbd m.1 m.2 y hy η hη
      refine ⟨hkmeas, MG, hMG, fun x hx ξ hξ ↦ ?_⟩
      rw [controllerKernel_eq_integral_rawKernelOp f (by omega), abs_neg]
      have hlast0 : 0 ≤ ξ ⟨k + 1, Nat.lt_succ_self _⟩ := (hξ.1 _).1
      have hlast1 : ξ ⟨k + 1, Nat.lt_succ_self _⟩ ≤ 1 := le_trans (hξ.1 _).2 hx.2
      have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ)
          (ξ ⟨k + 1, Nat.lt_succ_self _⟩))) := by
        have : Fact (volume (Set.Icc (0 : ℝ) (ξ ⟨k + 1, Nat.lt_succ_self _⟩)) < ⊤) :=
          ⟨isCompact_Icc.measure_lt_top⟩
        infer_instance
      have hmeasS : Measurable (fun s ↦
          rawKernelOp f (k + 2) (x - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)
            (fun i ↦ ξ i - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)) := by
        refine hGmeas.comp ((measurable_const.add measurable_id).prodMk
          (Measurable.of_eval fun _ ↦ measurable_const.add measurable_id))
      have hbdS : ∀ s ∈ Set.Icc (0 : ℝ) (ξ ⟨k + 1, Nat.lt_succ_self _⟩),
          |rawKernelOp f (k + 2) (x - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)
            (fun i ↦ ξ i - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)| ≤ MG := fun s hs ↦
        hGbd _ (shifted_base_mem_Icc (by omega) hx hξ hs) _
          (shifted_mem_simplex (by omega) hξ hs)
      refine (abs_integral_le_integral_abs).trans ?_
      have hint : (∫ s in Set.Icc (0 : ℝ) (ξ ⟨k + 1, Nat.lt_succ_self _⟩),
          |rawKernelOp f (k + 2) (x - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)
            (fun i ↦ ξ i - ξ ⟨k + 1, Nat.lt_succ_self _⟩ + s)|) ≤
          ∫ _ in Set.Icc (0 : ℝ) (ξ ⟨k + 1, Nat.lt_succ_self _⟩), MG :=
        setIntegral_mono_on
          (integrableOn_of_measurable_bound measurableSet_Icc hfin
            (continuous_abs.measurable.comp hmeasS)
            fun s hs ↦ by simpa only [Function.comp_apply, abs_abs] using hbdS s hs)
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hbdS
      refine hint.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hlast0]
      exact mul_le_of_le_one_left hMG hlast1

/-- Joint measurability of `(x, ξ) ↦ controllerKernel f n x ξ` under `PlantAssump`. -/
theorem measurable_controllerKernel {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) :
    Measurable (Function.uncurry (controllerKernel f n)) :=
  (controllerKernel_measurable_and_bdd hf n).1

/-- Pointwise boundedness of `controllerKernel f n` on $T_n(x)$ uniformly over $x \in [0, 1]$. -/
theorem controllerKernel_bounded {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n x,
      |controllerKernel f n x ξ| ≤ M :=
  (controllerKernel_measurable_and_bdd hf n).2

/-- Joint measurability of `(x, ξ) ↦ rawKernelOp f n x ξ` under `PlantAssump`. -/
theorem rawKernelOp_measurable {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) :
    Measurable (Function.uncurry (rawKernelOp f n)) := by
  by_cases hn : 2 ≤ n
  · have hEq : Function.uncurry (rawKernelOp f n) = fun p : ℝ × (Fin n → ℝ) ↦
        f n p.1 p.2 - ∑ m ∈ Finset.Icc 2 (n - 1),
          couplingOp n m (controllerKernel f (n - m + 1)) (f m) p.1 p.2 := by
      ext ⟨x, ξ⟩
      simp [rawKernelOp, hn]
    rw [hEq]
    refine (hf.measurable_uncurry n).sub (Finset.measurable_sum _ fun m _ ↦ ?_)
    exact measurable_couplingOp (measurable_controllerKernel hf _) (hf.measurable_uncurry m)
  · have hEq : Function.uncurry (rawKernelOp f n) = fun _ ↦ 0 := by
      ext ⟨x, ξ⟩
      simp [rawKernelOp, hn]
    rw [hEq]
    exact measurable_const

/-- Pointwise boundedness of `rawKernelOp f n` on $T_n(x)$ uniformly over $x \in [0, 1]$. -/
theorem rawKernelOp_bounded {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ simplex n x,
      |rawKernelOp f n x ξ| ≤ M := by
  by_cases hn : 2 ≤ n
  · have hterms : ∀ m ∈ Finset.Icc 2 (n - 1), ∃ M ≥ 0,
        ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex n y,
          |couplingOp n m (controllerKernel f (n - m + 1)) (f m) y η| ≤ M := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      obtain ⟨Mk, hMk, hkbd⟩ := controllerKernel_bounded hf (n - m + 1)
      have hMg : 0 ≤ (m.factorial : ℝ) * D_f / rho_f ^ (m - 1) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le)
          (pow_nonneg hf.rho_f_pos.le _)
      exact bounded_couplingOp (measurable_controllerKernel hf _) (hf.measurable_uncurry m)
        hMk hMg hkbd (fun s hs ζ hζ ↦ hf.bound hm.1 hs hζ)
    choose Mterm hMterm0 hMtermbd using hterms
    have hMf : 0 ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le) (pow_nonneg hf.rho_f_pos.le _)
    refine ⟨(n.factorial : ℝ) * D_f / rho_f ^ (n - 1) +
        ∑ m ∈ (Finset.Icc 2 (n - 1)).attach, Mterm m.1 m.2,
      add_nonneg hMf (Finset.sum_nonneg fun m _ ↦ hMterm0 m.1 m.2), fun x hx ξ hξ ↦ ?_⟩
    simp only [rawKernelOp, hn, ↓reduceIte]
    refine (abs_sub _ _).trans (add_le_add (hf.bound hn hx hξ) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_attach (s := Finset.Icc 2 (n - 1))]
    exact Finset.sum_le_sum fun m _ ↦ hMtermbd m.1 m.2 x hx ξ hξ
  · exact ⟨0, le_rfl, fun x _ ξ _ ↦ by simp [rawKernelOp, hn]⟩

/-- Membership of each controller kernel slice `controllerKernel f n x` in $L^2(T_n(x))$. -/
theorem controllerKernel_memLp_two {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (controllerKernel f n x) 2 (simplexMeasure n x) := by
  obtain ⟨M, _, hM⟩ := controllerKernel_bounded hf n
  have hfin : IsFiniteMeasure (volume.restrict (simplex n x)) := by
    rw [← simplexMeasure_def]; infer_instance
  exact memLp_two_of_measurable_bound (measurableSet_simplex n x) hfin
    ((measurable_controllerKernel hf n).comp (measurable_const.prodMk measurable_id))
    fun ξ hξ ↦ hM x hx ξ hξ

/-- Membership of each source-integrand slice `rawKernelOp f n x` in $L^2(T_n(x))$. -/
theorem rawKernelOp_memLp_two {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (rawKernelOp f n x) 2 (simplexMeasure n x) := by
  obtain ⟨M, _, hM⟩ := rawKernelOp_bounded hf n
  have hfin : IsFiniteMeasure (volume.restrict (simplex n x)) := by
    rw [← simplexMeasure_def]; infer_instance
  exact memLp_two_of_measurable_bound (measurableSet_simplex n x) hfin
    ((rawKernelOp_measurable hf n).comp (measurable_const.prodMk measurable_id))
    fun ξ hξ ↦ hM x hx ξ hξ

end Papers.arxiv_2607_04361
