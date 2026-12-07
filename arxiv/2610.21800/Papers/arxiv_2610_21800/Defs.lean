module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.SpecialFunctions.SteenFunction
public import PaperLib.NumberTheory.BhargavaFactorial.EulerKronecker
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.DedekindStripGrowth
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

/-!
# Definitions for the Number Field Extension of Ramanujan's Identity

This module defines the analytic and number-theoretic objects studied in Bansal
(`arXiv:2610.21800`) directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
the ideal norm counts $\mathtt{a}_{\mathbb{F}}(n)$ (via `TauCeti.normFiber`) and $k$-fold divisor
counts $\mathtt{a}_{\mathbb{F}, k}(n)$, the completed Dedekind zeta function
$\Omega_{\mathbb{F}}(s)$, the entire function $\xi_{\mathbb{F}}(s)$ and generalized Riemann
$\Xi$-function $\Xi_{\mathbb{F}}(t)$, the vertical contour integral (via
`_root_.verticalLineIntegral`), the Steen function $V(x \mid a_1, \dots, a_n)$ (bridged to
`Complex.steenV`), Koshliakov's Mellin–Barnes integral $\tilde{Z}_{r_1, r_2}(x)$, the
Euler–Kronecker constant $\gamma_{\mathbb{F}}$ (via `NumberField.eulerKroneckerConstant`), the
digamma combination $\lambda(x)$ and its number-field analogue $\lambda_{\mathbb{F}}(x)$, the
residue terms, and the transformation sums $G(x)$, $G_{\mathbb{F}}(x)$,
$\mathcal{H}_{\mathbb{F}, k}(x)$, $\mathcal{H}_1(x)$, and $\mathcal{H}_2(x)$.

## Main declarations

* `Papers.arxiv_2610_21800.idealNormCount`, `Papers.arxiv_2610_21800.idealDivisorCount`
* `Papers.arxiv_2610_21800.completedDedekindZetaOmega`, `Papers.arxiv_2610_21800.entireXi`,
  `Papers.arxiv_2610_21800.generalizedRiemannXi`, `Papers.arxiv_2610_21800.eulerKroneckerConst`
* `Papers.arxiv_2610_21800.verticalLineIntegral`, `Papers.arxiv_2610_21800.steenFunction`,
  `Papers.arxiv_2610_21800.koshliakovZ`
* `Papers.arxiv_2610_21800.ramanujanLambda`, `Papers.arxiv_2610_21800.numberFieldLambda`
* `Papers.arxiv_2610_21800.numberFieldG`, `Papers.arxiv_2610_21800.numberFieldH`,
  `Papers.arxiv_2610_21800.numberFieldHInt`, `Papers.arxiv_2610_21800.ramanujanG`,
  `Papers.arxiv_2610_21800.jacobiThetaH1`, `Papers.arxiv_2610_21800.ramanujanKoshliakovH2`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eq. (1.1) (`...:111`): `ramanujanLambda`
  - Eq. (1.2) (`...:115`): `ramanujanG`
  - Eq. (1.3) (`...:139–144`): `jacobiThetaH1`
  - Eq. (1.4) (`...:150–157`): `ramanujanKoshliakovH2`
  - Eqs. (1.5)–(1.10) (`...:169–195`): `idealNormCount`, `completedDedekindZetaOmega`,
    `dedekindZetaResidueH`, `entireXi`, `generalizedRiemannXi`
  - Eqs. (1.11)–(1.15) (`...:203–230`) and Eq. (4.12) (`...:667`): `idealDivisorCount`,
    `residueTermH`, `seriesTermH`, `numberFieldH`, `numberFieldHInt`
  - Eq. (1.19) (`...:252`): `steenFunction`, `koshliakovZ` (and `Complex.steenV` for $V$)
  - Eq. (1.21) (`...:269`): `numberFieldLambda`
  - Eq. (2.1) (`...:303`): `residueTermG`, `numberFieldG`
  - Eqs. (3.8), (3.12) (`...:489–509`): `eulerKroneckerConst` (`NumberField.eulerKroneckerConstant`)

## Formalization notes

See `Papers/arxiv_2610_21800/README.md` (`## Formalization Notes`) for the two repairable
display/hypothesis notes in `arXiv:2610.21800v2` (including the missing $H_{\mathbb{F}}$ factor
in Eq. (3.8) at `Number_field_extension_of_Ramanujan_id._Bansal.tex:489–493` relative to Ihara's
Euler–Kronecker constant used in Eq. (3.12) at `...:504–509`).
-/

public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour TauCeti.LFunctions
open scoped BigOperators NumberField Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Number Field Invariants and Dedekind Zeta Completions -/

/-- The absolute value $D = \lvert \Delta_K \rvert$ of the discriminant of a number field $K$. -/
def absDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  ((NumberField.discr K).natAbs : ℝ)

theorem absDiscr_def (K : Type*) [Field K] [NumberField K] :
    absDiscr K = ((NumberField.discr K).natAbs : ℝ) := by
  rfl

theorem absDiscr_pos (K : Type*) [Field K] [NumberField K] : 0 < absDiscr K := by
  rw [absDiscr_def]
  exact Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))

/-- The number $\mathtt{a}_K(n)$ of nonzero integral ideals of $\mathcal{O}_K$ of absolute norm
$n$, realized directly via `TauCeti.normFiber K n`. -/
abbrev idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  (TauCeti.normFiber K n).card

theorem idealNormCount_zero (K : Type*) [Field K] [NumberField K] : idealNormCount K 0 = 0 := by
  simp [idealNormCount]

theorem idealNormCount_of_ne_zero (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n = TauCeti.dedekindZetaCoeff K n :=
  TauCeti.card_normFiber_eq_dedekindZetaCoeff K hn

/-- The Dirichlet convolution coefficients $\mathtt{a}_{K, k}(n)$ of $\zeta_K^k(s)$ for $k \ge 1$,
defined recursively by $k$-fold Dirichlet convolution of `idealNormCount K`. -/
def idealDivisorCount (K : Type*) [Field K] [NumberField K] : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, idealDivisorCount K k d * idealNormCount K (n / d)

@[simp]
theorem idealDivisorCount_zero (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealDivisorCount K 0 n = if n = 1 then 1 else 0 := by
  rfl

theorem idealDivisorCount_succ (K : Type*) [Field K] [NumberField K] (k n : ℕ) :
    idealDivisorCount K (k + 1) n =
      ∑ d ∈ n.divisors, idealDivisorCount K k d * idealNormCount K (n / d) := by
  rfl

@[simp]
theorem idealDivisorCount_one (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealDivisorCount K 1 n = idealNormCount K n := by
  rw [idealDivisorCount_succ]
  by_cases hn : n = 0
  · subst hn; simp [idealNormCount_zero]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd
      simp [hd]
    · intro h1
      exact absurd (Nat.one_mem_divisors.mpr hn) h1

/-! ### 2. Completed Dedekind Zeta Function $\Omega_K(s)$, $\xi_K(s)$, and $\Xi_K(t)$ -/

/-- The completed Dedekind zeta function
$\Omega_K(s) = \left(\frac{D}{4^{r_2}\pi^d}\right)^{s/2} \Gamma^{r_1}(s/2) \Gamma^{r_2}(s)
\zeta_K(s)$, using the meromorphic continuation `NumberField.Hecke.dedekindZetaCont K`. -/
def completedDedekindZetaOmega (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
      (s / 2) *
    Complex.Gamma (s / 2) ^ nrRealPlaces K *
    Complex.Gamma s ^ nrComplexPlaces K *
    dedekindZetaCont K s

theorem completedDedekindZetaOmega_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    completedDedekindZetaOmega K s =
      ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
          (s / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces K *
        Complex.Gamma s ^ nrComplexPlaces K *
        dedekindZetaCont K s := by
  rfl

/-- The residue $H_K = \lim_{s \to 1} (s - 1)\zeta_K(s)$ given by the class number formula. -/
def dedekindZetaResidueH (K : Type*) [Field K] [NumberField K] : ℝ :=
  NumberField.dedekindZeta_residue K

theorem dedekindZetaResidueH_def (K : Type*) [Field K] [NumberField K] :
    dedekindZetaResidueH K = NumberField.dedekindZeta_residue K := by
  rfl

/-- The Euler–Kronecker constant $\gamma_K = c_0(K) / H_K$, realized via
`NumberField.eulerKroneckerConstant K` (`PaperLib.NumberTheory.BhargavaFactorial.EulerKronecker`)
and matching Eq. (3.12) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:504–509`) and Ihara's
standard normalization. -/
abbrev eulerKroneckerConst (K : Type*) [Field K] [NumberField K] : ℂ :=
  (NumberField.eulerKroneckerConstant K : ℂ)

theorem eulerKroneckerConst_def (K : Type*) [Field K] [NumberField K] :
    eulerKroneckerConst K =
      deriv (dedekindZetaMulSubOne K) 1 / (dedekindZetaResidueH K : ℂ) := by
  set F : ℂ → ℂ := NumberField.Hecke.dedekindZetaMulSubOne K
  have hU : IsOpen {s : ℂ | (0 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hF_ana : AnalyticOnNhd ℂ F {s : ℂ | (0 : ℝ) < s.re} := fun s hs ↦
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) s hs
  have h1_mem : (1 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re} := by simp
  have hF1 : F 1 = (dedekindZetaResidueH K : ℂ) := by
    rw [show F = NumberField.Hecke.dedekindZetaMulSubOne K from rfl,
      NumberField.Hecke.dedekindZetaMulSubOne_one, dedekindZetaResidueH_def]
  have hH : (dedekindZetaResidueH K : ℂ) ≠ 0 := by
    rw [dedekindZetaResidueH_def]
    exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  have hderiv_cont : ContinuousAt (deriv F) 1 :=
    ((hF_ana.differentiableOn.deriv hU).continuousOn.continuousAt (hU.mem_nhds h1_mem))
  have hF_cont : ContinuousAt F 1 := (hF_ana 1 h1_mem).continuousAt
  have htend_lhs : Filter.Tendsto (fun s : ℂ ↦ deriv F s / F s)
      (nhdsWithin 1 {s : ℂ | 1 < s.re})
      (nhds (deriv F 1 / (dedekindZetaResidueH K : ℂ))) := by
    rw [← hF1]
    exact (hderiv_cont.div hF_cont (hF1 ▸ hH)).continuousWithinAt
  have htend_rhs : Filter.Tendsto
      (fun s : ℂ ↦ -(-deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1)))
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) (nhds (NumberField.eulerKroneckerConstant K : ℂ)) := by
    simpa only [neg_neg] using (NumberField.tendsto_neg_logDeriv_dedekindZeta_sub K).neg
  have heq : (fun s : ℂ ↦ deriv F s / F s) =ᶠ[nhdsWithin 1 {s : ℂ | 1 < s.re}]
      fun s : ℂ ↦ -(-deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1)) := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds h1_mem), self_mem_nhdsWithin] with
      s hs_pos (hs_re : 1 < s.re)
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ_ne : dedekindZeta K s ≠ 0 :=
      TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs_re
    have hFs_eq : F s = (s - 1) * dedekindZeta K s := by
      dsimp only [F]
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1,
        NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs_re]
    have hF_ne : F s ≠ 0 := by
      rw [hFs_eq]
      exact mul_ne_zero hsub hζ_ne
    have hnhds_ζ : (fun z : ℂ ↦ F z / (z - 1)) =ᶠ[nhds s] dedekindZeta K := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_re] with z hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
      have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
      have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hFz : F z = (z - 1) * dedekindZeta K z := by
        dsimp only [F]
        rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
          NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
      rw [hFz, mul_div_cancel_left₀ _ hz_sub]
    have hF_deriv_s : HasDerivAt F (deriv F s) s :=
      (hF_ana s hs_pos).differentiableAt.hasDerivAt
    have hζ_deriv : HasDerivAt (dedekindZeta K)
        ((deriv F s * (s - 1) - F s * 1) / (s - 1) ^ 2) s :=
      (hF_deriv_s.div ((hasDerivAt_id s).sub_const 1) hsub).congr_of_eventuallyEq hnhds_ζ.symm
    rw [hζ_deriv.deriv, hFs_eq]
    field_simp [hsub, hζ_ne, hF_ne]
    ring
  have hreal_maps : Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    simpa using hσ
  exact (tendsto_nhds_unique ((htend_lhs.congr' heq).comp hreal_maps)
    (htend_rhs.comp hreal_maps)).symm

/-- The entire completed Dedekind zeta function
$\xi_K(s) = 2^{-r_2} \cdot \mathrm{dedekindXi}\ K\ s$, satisfying
$\xi_K(s) = \frac{1}{2} s(s - 1)\Omega_K(s)$ off $\{0, 1\}$ and $\xi_K(1 - s) = \xi_K(s)$. -/
def entireXi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * NumberField.dedekindXi K s

theorem entireXi_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    entireXi K s = ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * NumberField.dedekindXi K s := by
  rfl

/-- The generalized Riemann $\Xi$-function $\Xi_K(t) = \xi_K(\frac{1}{2} + i t)$. -/
def generalizedRiemannXi (K : Type*) [Field K] [NumberField K] (t : ℂ) : ℂ :=
  entireXi K ((1 / 2 : ℂ) + t * I)

theorem generalizedRiemannXi_def (K : Type*) [Field K] [NumberField K] (t : ℂ) :
    generalizedRiemannXi K t = entireXi K ((1 / 2 : ℂ) + t * I) := by
  rfl

/-! ### 3. Steen Function, Koshliakov's $\tilde{Z}_{r_1, r_2}$, and $\lambda_K$ -/

/-- The vertical-line contour integral $\frac{1}{2\pi i} \int_{(c)} f(s)\,ds :=
\frac{1}{2\pi} \int_{-\infty}^{\infty} f(c + it)\,dt$,
realized via `_root_.verticalLineIntegral`. -/
abbrev verticalLineIntegral (c : ℝ) (f : ℂ → ℂ) : ℂ :=
  _root_.verticalLineIntegral c f

theorem verticalLineIntegral_def (c : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegral c f =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) := by
  rw [verticalLineIntegral, _root_.verticalLineIntegral_def]
  push_cast
  rfl

/-- The Steen function
$V(x \mid a_1, \dots, a_n) = \frac{1}{2\pi i} \int_{(c)} \prod_{j=1}^n \Gamma(s + a_j) x^{-s}\,ds$.
-/
def steenFunction (x : ℂ) (a : List ℂ) (c : ℝ) : ℂ :=
  verticalLineIntegral c fun s ↦ (a.map fun α ↦ Complex.Gamma (s + α)).prod * x ^ (-s)

theorem steenFunction_def (x : ℂ) (a : List ℂ) (c : ℝ) :
    steenFunction x a c =
      verticalLineIntegral c fun s ↦ (a.map fun α ↦ Complex.Gamma (s + α)).prod * x ^ (-s) := by
  rfl

/-- Koshliakov's Mellin–Barnes function
$\tilde{Z}_{r_1, r_2}(x) = \frac{1}{2\pi i} \int_{(c)} \Gamma^{r_1}(s/2)\Gamma^{r_2}(s)
x^{-s}\,ds$. -/
def koshliakovZ (r₁ r₂ : ℕ) (x : ℂ) (c : ℝ) : ℂ :=
  verticalLineIntegral c fun s ↦
    Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * x ^ (-s)

theorem koshliakovZ_def (r₁ r₂ : ℕ) (x : ℂ) (c : ℝ) :
    koshliakovZ r₁ r₂ x c =
      verticalLineIntegral c fun s ↦
        Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * x ^ (-s) := by
  rfl

/-- Ramanujan's digamma combination $\lambda(x) = \psi(x) + \frac{1}{2x} - \log x$. -/
def ramanujanLambda (x : ℂ) : ℂ :=
  Complex.digamma x + (2 * x)⁻¹ - Complex.log x

theorem ramanujanLambda_def (x : ℂ) :
    ramanujanLambda x = Complex.digamma x + (2 * x)⁻¹ - Complex.log x := by
  rfl

/-- The number-field analogue
$\lambda_K(x) = \frac{1}{2\pi i} \int_{(1+\delta)} \frac{\zeta_K(1 - s)}{\sin^d(\pi s)}
x^{-s}\,ds$. -/
def numberFieldLambda (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) : ℂ :=
  verticalLineIntegral (1 + δ) fun s ↦
    dedekindZetaCont K (1 - s) / Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ (-s)

theorem numberFieldLambda_def (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) :
    numberFieldLambda K x δ =
      verticalLineIntegral (1 + δ) fun s ↦
        dedekindZetaCont K (1 - s) / Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K *
          x ^ (-s) := by
  rfl

/-! ### 4. Residue Terms and Transformation Functions $G_K$ and $\mathcal{H}_{K, k}$ -/

/-- The residue term
$\mathcal{R}_1^{(r_2 + 2)}(x) = \mathrm{Res}_{s = 1}\left(
\frac{\zeta_K(s)\zeta_K(1 - s)}{\sin^d(\pi s)} x^s\right)$. -/
def residueTermG (K : Type*) [Field K] [NumberField K] (x : ℂ) : ℂ :=
  residue (fun s ↦ dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
    Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s) 1

theorem residueTermG_def (K : Type*) [Field K] [NumberField K] (x : ℂ) :
    residueTermG K x =
      residue (fun s ↦ dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s) 1 := by
  rfl

/-- The classical function $G(x)$ in Ramanujan's Lost Notebook identity (p. 220). -/
def ramanujanG (x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) *
    (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * x)) / (2 * x) : ℝ) +
      ∑' m : ℕ, ramanujanLambda ((m + 1 : ℕ) * x))

theorem ramanujanG_def (x : ℝ) :
    ramanujanG x =
      (Real.sqrt x : ℂ) *
        (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * x)) / (2 * x) : ℝ) +
          ∑' m : ℕ, ramanujanLambda ((m + 1 : ℕ) * x)) := by
  rfl

/-- The number-field analogue
$G_K(x) = \sqrt{x}\left\{\sum_{m=1}^\infty \mathtt{a}_K(m)\lambda_K(mx) -
\mathcal{R}_1^{(r_2+2)}(1/x)\right\}$. -/
def numberFieldG (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) : ℂ :=
  x ^ (1 / 2 : ℂ) *
    ((∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) * numberFieldLambda K ((m + 1 : ℕ) * x) δ) -
      residueTermG K x⁻¹)

theorem numberFieldG_def (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) :
    numberFieldG K x δ =
      x ^ (1 / 2 : ℂ) *
        ((∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) * numberFieldLambda K ((m + 1 : ℕ) * x) δ) -
          residueTermG K x⁻¹) := by
  rfl

/-- The residue term $R_1^{(k)}(x) = \mathrm{Res}_{s = 1}(\Omega_K^k(s) x^s)$. -/
def residueTermH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  residue (fun s ↦ completedDedekindZetaOmega K s ^ k * x ^ s) 1

theorem residueTermH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    residueTermH K k x = residue (fun s ↦ completedDedekindZetaOmega K s ^ k * x ^ s) 1 := by
  rfl

/-- The infinite series
$S_{K, k}(x) = \sum_{n=1}^\infty \mathtt{a}_{K, k}(n)
\tilde{Z}_{k r_1, k r_2}\left(\frac{2^{k r_2}\pi^{k d / 2} n \sqrt{x}}{\sqrt{D^k}}\right)$
evaluated at vertical contour abscissa `c = 1`. -/
def seriesTermH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) *
    koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
      (((2 : ℂ) ^ (k * nrComplexPlaces K) *
        ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
        ((n + 1 : ℕ) : ℂ) * x ^ (1 / 2 : ℂ)) /
        ((absDiscr K : ℂ) ^ ((k : ℂ) / 2))) 1

theorem seriesTermH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    seriesTermH K k x =
      ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) *
        koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
          (((2 : ℂ) ^ (k * nrComplexPlaces K) *
            ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
            ((n + 1 : ℕ) : ℂ) * x ^ (1 / 2 : ℂ)) /
            ((absDiscr K : ℂ) ^ ((k : ℂ) / 2))) 1 := by
  rfl

/-- The auxiliary positive-sign modular partner
$\sqrt{x}\, S_{K, k}(x^2) + \frac{R_1^{(k)}(x)}{\sqrt{x}}$. Note that Eq. (1.15)
(`Number_field_extension_of_Ramanujan_id._Bansal.tex:228`) defines the transformation function
$\mathcal{H}_{K, k}(x) = \mathrm{numberFieldHInt}\ K\ k\ x$. -/
def numberFieldH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) * seriesTermH K k (x ^ 2) + residueTermH K k x / x ^ (1 / 2 : ℂ)

theorem numberFieldH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    numberFieldH K k x =
      x ^ (1 / 2 : ℂ) * seriesTermH K k (x ^ 2) + residueTermH K k x / x ^ (1 / 2 : ℂ) := by
  rfl

/-- The transformation function
$\mathcal{H}_{K, k}(x) = \sqrt{x}\left(R_1^{(k)}(1/x) - S_{K, k}(x^2)\right)$ from Eq. (1.15)
(`Number_field_extension_of_Ramanujan_id._Bansal.tex:228`, `arXiv:2610.21800v2`). -/
def numberFieldHInt (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) * (residueTermH K k x⁻¹ - seriesTermH K k (x ^ 2))

theorem numberFieldHInt_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    numberFieldHInt K k x =
      x ^ (1 / 2 : ℂ) * (residueTermH K k x⁻¹ - seriesTermH K k (x ^ 2)) := by
  rfl

/-- Hardy's Jacobi theta function
$\mathcal{H}_1(x) = \sqrt{x}\left(\frac{1}{x} - 2\sum_{n=1}^\infty e^{-\pi n^2 x^2}\right)$
from `Number_field_extension_of_Ramanujan_id._Bansal.tex:139` (Eq. (1.3), `arXiv:2610.21800v2`). -/
def jacobiThetaH1 (x : ℝ) : ℝ :=
  Real.sqrt x * (x⁻¹ - 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2))

theorem jacobiThetaH1_def (x : ℝ) :
    jacobiThetaH1 x =
      Real.sqrt x * (x⁻¹ - 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) := by
  rfl

/-- The Ramanujan–Koshliakov function
$\mathcal{H}_2(x) = \sqrt{x}\left(\frac{\gamma - \log(4\pi x)}{x} -
4\sum_{n=1}^\infty d(n) K_0(2 n \pi x)\right)$ from
`Number_field_extension_of_Ramanujan_id._Bansal.tex:150` (Eq. (1.4), `arXiv:2610.21800v2`). -/
def ramanujanKoshliakovH2 (x : ℝ) : ℝ :=
  Real.sqrt x *
    ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi * x)) / x -
      4 * (∑' n : ℕ, (Nat.divisors (n + 1)).card *
        Real.besselK 0 (2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x)))

theorem ramanujanKoshliakovH2_def (x : ℝ) :
    ramanujanKoshliakovH2 x =
      Real.sqrt x *
        ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi * x)) / x -
          4 * (∑' n : ℕ, (Nat.divisors (n + 1)).card *
            Real.besselK 0 (2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x))) := by
  rfl

end Papers.arxiv_2610_21800
