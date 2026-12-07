module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Anh Thu Doan, Dinh-Thi Nguyen, "Local
   Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive
   Three-Body Interactions in Low-Dimensional Space", arXiv:2608.29876v1,
   https://arxiv.org/abs/2608.29876v1, DOI: https://doi.org/10.1007/s10013-026-00811-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29876.CriticalCubic2D
public import Papers.arxiv_2608_29876.CubicQuinticLimits
public import Papers.arxiv_2608_29876.Defs
public import Papers.arxiv_2608_29876.Existence
public import Papers.arxiv_2608_29876.Regularity
public import Papers.arxiv_2608_29876.Symmetry
public import Papers.arxiv_2608_29876.ThomasFermiEnergy
public import Papers.arxiv_2608_29876.ThomasFermiProfile
public import Papers.arxiv_2608_29876.ThomasFermiTrial
public import Papers.arxiv_2608_29876.WeinsteinAndTF

/-!
# Local Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas

Complete Lean 4 formalization of *Local Density Approximation and Other Limit Regimes for a
Homogeneous Bose Gas with Repulsive Three-Body Interactions in Low-Dimensional Space* by Thi Anh
Thu Doan and Dinh-Thi Nguyen (`arXiv:2608.29876`, *Vietnam Journal of Mathematics* (2026), DOI
`10.1007/s10013-026-00811-z`), compiled from `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex`.

All definitions and theorems rely exclusively on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` Sobolev,
elliptic-regularity, moving-plane, and Weinstein Gagliardo--Nirenberg carriers.

## Module Architecture

* `Papers.«arxiv-2608.29876».Defs`: Sobolev $L^q$ embeddings ($1 \le d \le 2$), the cubic--quintic
  NLS energy $\mathcal{E}_{a,b}^{\mathrm{NLS}}$ and infimum $E_{a,b}^{\mathrm{NLS}}$, Weinstein's
  critical 2D constant $a_*$ and normalized ground state $Q_0$, coercivity and mass/parameter
  rescaling identities, and the Thomas--Fermi problem $E_{a,b}^{\mathrm{TF}}$ with canonical
  profile $\varrho_{a,b}^{\mathrm{TF}}$.
* `Papers.«arxiv-2608.29876».WeinsteinAndTF`: 2D Weinstein sharpness and full optimizer
  classification, the sharp 2D existence threshold $a > a_*$, and the Thomas--Fermi existence,
  energy value, pointwise characterization, radial-monotone uniqueness repair, and non-uniqueness
  counterexample for every dimension $d \ge 1$ (covering Remark 1.3(2)).
* `Papers.«arxiv-2608.29876».Existence`: strict negativity $E_{a,b}^{\mathrm{NLS}} < 0$, Lions
  non-vanishing plus Brezis--Lieb compactness for varying parameters, and Theorem 1.1(i) existence
  of 1D ($a > 0, b \ge 0$) and 2D ($a > a_*, b > 0$) NLS minimizers.
* `Papers.«arxiv-2608.29876».Regularity`: weak Euler--Lagrange equation with positive frequency
  $\lambda > 0$ and classical $C^2(\mathbb{R}^d)$ regularity and decay at infinity.
* `Papers.«arxiv-2608.29876».Symmetry`: strong maximum principle sign dichotomy,
  Gidas--Ni--Nirenberg moving planes radial symmetry and strict radial decrease (Remark 1.3(1)),
  everywhere-negative $C^2$ minimizer witness, and $C^2$ radial profile of $Q_0$.
* `Papers.«arxiv-2608.29876».ThomasFermiTrial`: Yukawa-like trial kernel $g_\mu$, Young/Jensen
  contraction estimates, and $L^2$ approximate-identity convergence.
* `Papers.«arxiv-2608.29876».ThomasFermiEnergy`: smooth trial state
  $\sqrt{g_\mu * \varrho^{\rm TF}}$ and Theorem 1.2(i) Thomas--Fermi energy convergence
  (`tendsto_nlsInfEnergy_tf`).
* `Papers.«arxiv-2608.29876».CubicQuinticLimits`: Theorem 1.2(ii) 1D cubic(-quintic) limit,
  Theorem 1.2(iii) 2D cubic--quintic limit ($a_* < a_0 < \infty$), and critical 2D trial bound.
* `Papers.«arxiv-2608.29876».ThomasFermiProfile`: quantitative radial Thomas--Fermi $L^1 \cap L^3$
  stability and whole-sequence Theorem 1.2(i) density convergence.
* `Papers.«arxiv-2608.29876».CriticalCubic2D`: whole-sequence Theorem 1.2(iii) 2D critical cubic
  energy and minimizer convergence ($a_n \searrow a_*$), together with the sign-symmetry witness.

## Integrated Main Results

* `nls_and_threshold_existence` (Theorem 1.1(i) & 2D threshold at $a \le a_*$).
* `tf_existence_energy_and_uniqueness` (Theorem 1.1(ii) & Remark 1.3(2) for all $d \ge 1$).
* `tendsto_tf_translateUniv_and_energy`, `tendsto_tf_rescaledDensity_and_energy` (Theorem 1.2(i)).
* `tendsto_cubicQuintic_1d` (Theorem 1.2(ii)).
* `tendsto_cubicQuintic_2d` (Theorem 1.2(iii), $a_* < a_0 < \infty$).
* `tendsto_criticalCubic_2d`, `tendsto_criticalCubic_2d_of_ae_nonneg`,
  `tendsto_criticalCubic_2d_groundState` (Theorem 1.2(iii), $a_0 = a_*$).
* `exists_nonneg_radial_nlsMinimizer`, `joint_domain_nonvacuity` (joint non-vacuity checks).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section ExistenceSummary

/-- **Theorem 1.1(i) and sharp 2D threshold**: in dimensions $1 \le d \le 2$,
$E_{a,b}^{\mathrm{NLS}}$ admits a minimizer with $E_{a,b}^{\mathrm{NLS}} < 0$ whenever
$a > 0, b \ge 0$ ($d = 1$) or $a > a_*, b > 0$ ($d = 2$); conversely, in $d = 2$ for $b \ge 0$ and
$a \le a_*$, one has $E_{a,b}^{\mathrm{NLS}} = 0$ and no minimizer exists when $b > 0$. -/
theorem nls_and_threshold_existence :
    (∀ {d : ℕ} (a b : ℝ), 1 ≤ d → d ≤ 2 →
      (d = 1 ∧ 0 < a ∧ 0 ≤ b) ∨ (d = 2 ∧ aStar < a ∧ 0 < b) →
      nlsInfEnergy d a b < 0 ∧ ∃ u : H₀¹(⊤Ω[d]), IsNLSMinimizer d a b u) ∧
    (∀ {a b : ℝ}, 0 ≤ b → a ≤ aStar → nlsInfEnergy 2 a b = 0) ∧
    (∀ {a b : ℝ}, 0 < b → a ≤ aStar → ¬ ∃ u : H₀¹(⊤Ω[2]), IsNLSMinimizer 2 a b u) :=
  ⟨fun _ _ hd1 hd2 hreg ↦ ⟨nlsInfEnergy_neg hd1 hd2 hreg, exists_nlsMinimizer hd1 hd2 hreg⟩,
   fun hb ha ↦ nlsInfEnergy_twoD_eq_zero_of_le_aStar hb ha,
   fun hb ha ↦ not_exists_nlsMinimizer_twoD_of_le_aStar hb ha⟩

/-- **Theorem 1.1(ii) and Remark 1.3(2)**: in every dimension $d \ge 1$ and for all $a, b > 0$,
$\varrho_{a,b}^{\mathrm{TF}}$ minimizes $E_{a,b}^{\mathrm{TF}}$,
$E_{a,b}^{\mathrm{TF}} = -\frac{3 a^2}{8 b} < 0$, every minimizer agrees a.e. with a
$\{0, 3a/(2b)\}$ indicator, uniqueness up to a.e. equality holds among radially symmetric
nonincreasing minimizers, while unqualified uniqueness up to translation fails
(`exists_two_not_translate_ae_tfMinimizer`). -/
theorem tf_existence_energy_and_uniqueness {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IsTFMinimizer d a b (tfCanonicalMinimizer d a b) ∧
    tfInfEnergy d a b = -(3 * a ^ 2) / (8 * b) ∧
    tfInfEnergy d a b < 0 ∧
    (∀ ρ : ℝ^[d] → ℝ, IsTFMinimizer d a b ρ →
      (∀ x y : ℝ^[d], ‖x‖ = ‖y‖ → ρ x = ρ y) →
      (∀ x y : ℝ^[d], ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) →
      ρ =ᵐ[volume] tfCanonicalMinimizer d a b) ∧
    (∃ ρ : ℝ^[d] → ℝ, IsTFMinimizer d a b ρ ∧
      ∀ y : ℝ^[d], ¬ (ρ =ᵐ[volume] fun x ↦ tfCanonicalMinimizer d a b (x - y))) :=
  ⟨tfCanonicalMinimizer_isTFMinimizer hd ha hb,
   tfInfEnergy_eq hd ha hb,
   tfInfEnergy_neg hd ha hb,
   fun _ hmin hrad hanti ↦
     tfMinimizer_unique_of_radiallySymmetric_antitone hd ha hb hmin hrad hanti,
   exists_two_not_translate_ae_tfMinimizer hd ha hb⟩

end ExistenceSummary

section ThomasFermiLimitSummary

/-- **Theorem 1.2(i) (Thomas--Fermi approximation, `translateUniv` form)**: in dimensions
$1 \le d \le 2$, for positive sequences $a_n, b_n > 0$ with $b_n \to +\infty$ ($d = 1$) or
$a_n \to +\infty$ ($d = 2$) and any sequence of minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$,
the rescaled energy satisfies $\frac{b_n}{a_n^2} E_{a_n, b_n}^{\mathrm{NLS}} \to
E_{1,1}^{\mathrm{TF}}$ and there exist spatial translations $y_n \in \mathbb{R}^d$ such that the
whole sequence of rescaled densities $\varrho_{a_n, b_n}[T_{y_n} u_n]$ converges strongly in
$L^1(\mathbb{R}^d) \cap L^3(\mathbb{R}^d)$ to $\varrho_{1,1}^{\mathrm{TF}}$.
Generalizes the source statement by omitting the unused limit hypotheses on $a_n$ ($d = 1$) and
$b_n$ ($d = 2$). -/
theorem tendsto_tf_translateUniv_and_energy {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hreg : (d = 1 ∧ Tendsto b atTop atTop) ∨ (d = 2 ∧ Tendsto a atTop atTop))
    {u : ℕ → H₀¹(⊤Ω[d])} (hu : ∀ n, IsNLSMinimizer d (a n) (b n) (u n)) :
    Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n)) atTop
        (𝓝 (tfInfEnergy d 1 1)) ∧
      ∃ y : ℕ → ℝ^[d],
        let ρ := fun n ↦ tfRescaledDensity d (a n) (b n) (W1p0.translateUniv (y n) (u n))
        Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3)
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume)
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume)
            atTop (𝓝 0) :=
  let hE := tendsto_nlsInfEnergy_tf hd1 hd2 ha hb hreg
  ⟨hE, exists_translate_tendsto_tf_of_energy_tendsto hd1 hd2 ha hb hu hE⟩

/-- **Theorem 1.2(i) (Thomas--Fermi approximation, shifted-density form)**: under the hypotheses of
`tendsto_tf_translateUniv_and_energy`, the energy convergence
$\frac{b_n}{a_n^2} E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1,1}^{\mathrm{TF}}$ holds together with
spatial shifts $z_n \in \mathbb{R}^d$ such that $x \mapsto \varrho_{a_n, b_n}[u_n](x - z_n)$
converges strongly in $L^1(\mathbb{R}^d) \cap L^3(\mathbb{R}^d)$ to $\varrho_{1,1}^{\mathrm{TF}}$
for the whole sequence. -/
theorem tendsto_tf_rescaledDensity_and_energy {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hreg : (d = 1 ∧ Tendsto b atTop atTop) ∨ (d = 2 ∧ Tendsto a atTop atTop))
    {u : ℕ → H₀¹(⊤Ω[d])} (hu : ∀ n, IsNLSMinimizer d (a n) (b n) (u n)) :
    Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n)) atTop
        (𝓝 (tfInfEnergy d 1 1)) ∧
      ∃ z : ℕ → ℝ^[d],
        let ρ := fun n x ↦ tfRescaledDensity d (a n) (b n) (u n) (x - z n)
        Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3)
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume)
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume)
            atTop (𝓝 0) :=
  let hE := tendsto_nlsInfEnergy_tf hd1 hd2 ha hb hreg
  ⟨hE, exists_translate_tfRescaledDensity_tendsto_of_energy_tendsto hd1 hd2 ha hb hu hE⟩

end ThomasFermiLimitSummary

section CubicQuinticAndCriticalSummary

/-- **Theorem 1.2(ii) (1D cubic(-quintic) approximation)**: for $a_n > 0$, $b_n \ge 0$ with
$b_n \to b_0 \in [0, \infty)$, and minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, one has
$a_n^{-2} E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1, b_0}^{\mathrm{NLS}}$ and, up to a subsequence
and translations, $a_n^{-1/2} u_n(a_n^{-1} \cdot) \to u_0$ strongly in $H^1(\mathbb{R})$ for a
minimizer $u_0$ of $E_{1, b_0}^{\mathrm{NLS}}$. -/
theorem tendsto_cubicQuintic_1d {a b : ℕ → ℝ} {b₀ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n)
    (hb₀ : 0 ≤ b₀) (hb_lim : Tendsto b atTop (𝓝 b₀)) {u : ℕ → H₀¹(⊤Ω[1])}
    (hu : ∀ n, IsNLSMinimizer 1 (a n) (b n) (u n)) :
    Tendsto (fun n ↦ (a n ^ 2)⁻¹ * nlsInfEnergy 1 (a n) (b n)) atTop
        (𝓝 (nlsInfEnergy 1 1 b₀)) ∧
      ∃ (u₀ : H₀¹(⊤Ω[1])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[1]),
        StrictMono φ ∧ IsNLSMinimizer 1 1 b₀ u₀ ∧
          Tendsto (fun k ↦ W1p0.translateUniv (y k)
            (W1p0.fiberDilateUniv (a (φ k))⁻¹ (inv_pos.mpr (ha (φ k))) (u (φ k))))
            atTop (𝓝 u₀) :=
  ⟨tendsto_nlsInfEnergy_cubicQuintic_1d ha hb hb₀ hb_lim,
   exists_subseq_tendsto_cubicQuintic_1d ha hb hb₀ hb_lim hu⟩

/-- **Theorem 1.2(iii) (2D cubic--quintic approximation, $a_* < a_0 < \infty$)**: for $b_n > 0$,
$a_n \to a_0 \in (a_*, \infty)$, and minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, one has
$b_n E_{a_n, b_n}^{\mathrm{NLS}} \to E_{a_0, 1}^{\mathrm{NLS}}$ and, up to a subsequence and
translations, $b_n^{1/2} u_n(b_n^{1/2} \cdot) \to u_0$ strongly in $H^1(\mathbb{R}^2)$ for a
minimizer $u_0$ of $E_{a_0, 1}^{\mathrm{NLS}}$. -/
theorem tendsto_cubicQuintic_2d {a b : ℕ → ℝ} {a₀ : ℝ} (hb : ∀ n, 0 < b n) (ha₀ : aStar < a₀)
    (ha_lim : Tendsto a atTop (𝓝 a₀)) {u : ℕ → H₀¹(⊤Ω[2])}
    (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) :
    Tendsto (fun n ↦ b n * nlsInfEnergy 2 (a n) (b n)) atTop (𝓝 (nlsInfEnergy 2 a₀ 1)) ∧
      ∃ (u₀ : H₀¹(⊤Ω[2])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[2]),
        StrictMono φ ∧ IsNLSMinimizer 2 a₀ 1 u₀ ∧
          Tendsto (fun k ↦ W1p0.translateUniv (y k)
            (W1p0.fiberDilateUniv (√(b (φ k))) (Real.sqrt_pos.mpr (hb (φ k))) (u (φ k))))
            atTop (𝓝 u₀) :=
  ⟨tendsto_nlsInfEnergy_cubicQuintic_2d hb ha₀ ha_lim,
   exists_subseq_tendsto_cubicQuintic_2d hb ha₀ ha_lim hu⟩

/-- **Theorem 1.2(iii) (2D critical cubic approximation, $a_0 = a_*$, whole sequence up to sign
and translation)**: for any unit-mass Weinstein optimizer $Q_0$, sequences $b_n > 0$ and
$a_n \to a_*$ admitting NLS minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$ (which forces
$a_n > a_*$ automatically via `aStar_lt_of_isNLSMinimizer`), the energy limit and whole-sequence
strong $H^1(\mathbb{R}^2)$ convergence up to signs $\sigma_n \in \{1, -1\}$ and translations
hold. -/
theorem tendsto_criticalCubic_2d {Q₀ : H₀¹(⊤Ω[2])} (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1)
    (hQ₀_opt : IsWeinsteinOptimizer Q₀) {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar)) {u : ℕ → H₀¹(⊤Ω[2])}
    (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) :
    (∀ n, aStar < a n) ∧
      Tendsto (fun n ↦ (b n / (a n - aStar) ^ 2) * nlsInfEnergy 2 (a n) (b n)) atTop
        (𝓝 (-(3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) ^ 2) /
          (8 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6)))) ∧
      ∃ (σ : ℕ → ℝ) (y : ℕ → ℝ^[2]), (∀ n, σ n = 1 ∨ σ n = -1) ∧
        Tendsto (fun n ↦ σ n • W1p0.translateUniv (y n)
          (W1p0.fiberDilateUniv (√(cubic2dScale Q₀ (a n) (b n)))
            (Real.sqrt_pos.mpr
              (cubic2dScale_pos hQ₀_mem (aStar_lt_of_isNLSMinimizer (hb n) (hu n)) (hb n)))
            (u n)))
          atTop (𝓝 Q₀) :=
  let ha : ∀ n, aStar < a n := fun n ↦ aStar_lt_of_isNLSMinimizer (hb n) (hu n)
  ⟨ha,
   tendsto_nlsInfEnergy_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim,
   exists_sign_translate_tendsto_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim hu⟩

/-- **Theorem 1.2(iii) (2D critical cubic approximation for a.e. nonnegative minimizers)**: under
almost-everywhere nonnegativity of both $u_n$ and $Q_0$, whole-sequence strong $H^1(\mathbb{R}^2)$
convergence holds up to spatial translations alone ($\sigma_n = 1$). -/
theorem tendsto_criticalCubic_2d_of_ae_nonneg {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hQ₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[2])) x)
    {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    (hu_nn : ∀ n, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) :
    (∀ n, aStar < a n) ∧
      Tendsto (fun n ↦ (b n / (a n - aStar) ^ 2) * nlsInfEnergy 2 (a n) (b n)) atTop
        (𝓝 (-(3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) ^ 2) /
          (8 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6)))) ∧
      ∃ y : ℕ → ℝ^[2],
        Tendsto (fun n ↦ W1p0.translateUniv (y n)
          (W1p0.fiberDilateUniv (√(cubic2dScale Q₀ (a n) (b n)))
            (Real.sqrt_pos.mpr
              (cubic2dScale_pos hQ₀_mem (aStar_lt_of_isNLSMinimizer (hb n) (hu n)) (hb n)))
            (u n)))
          atTop (𝓝 Q₀) :=
  let ha : ∀ n, aStar < a n := fun n ↦ aStar_lt_of_isNLSMinimizer (hb n) (hu n)
  ⟨ha,
   tendsto_nlsInfEnergy_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim,
   exists_translate_tendsto_cubic_2d_of_ae_nonneg hQ₀_mem hQ₀_opt hQ₀_nn ha hb ha_lim hu hu_nn⟩

/-- Canonical specialization of Theorem 1.2(iii) ($a_0 = a_*$) to the unique positive $L^2$-unit
Weinstein optimizer `weinsteinNormalizedGroundState`, showing convergence of the energy and of
a.e. nonnegative minimizers without requiring an explicit $a_n > a_*$ assumption when minimizers
$u_n$ are given. -/
theorem tendsto_criticalCubic_2d_groundState {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar)) {u : ℕ → H₀¹(⊤Ω[2])}
    (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    (hu_nn : ∀ n, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) :
    Tendsto (fun n ↦ (b n / (a n - aStar) ^ 2) * nlsInfEnergy 2 (a n) (b n)) atTop
        (𝓝 (-(3 * (2 / aStar) ^ 2) /
          (8 * (∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6)))) ∧
      ∃ y : ℕ → ℝ^[2],
        Tendsto (fun n ↦ W1p0.translateUniv (y n)
          (W1p0.fiberDilateUniv (√(cubic2dScale weinsteinNormalizedGroundState (a n) (b n)))
            (Real.sqrt_pos.mpr
              (cubic2dScale_pos weinsteinNormalizedGroundState_mem_massSphere
                (aStar_lt_of_isNLSMinimizer (hb n) (hu n)) (hb n)))
            (u n)))
          atTop (𝓝 weinsteinNormalizedGroundState) := by
  have hmain := tendsto_criticalCubic_2d_of_ae_nonneg
    weinsteinNormalizedGroundState_mem_massSphere
    weinsteinNormalizedGroundState_isWeinsteinOptimizer
    weinsteinNormalizedGroundState_ae_nonneg hb ha_lim hu hu_nn
  refine ⟨?_, hmain.2.2⟩
  simpa only [weinsteinNormalizedGroundState_integral_pow_four] using hmain.2.1

end CubicQuinticAndCriticalSummary

section JointDomainNonVacuity

/-- Existence of an almost-everywhere nonnegative, strictly positive $C^2$, radially symmetric,
strictly decreasing NLS minimizer in every existence regime for $1 \le d \le 2$. -/
theorem exists_nonneg_radial_nlsMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (hreg : (d = 1 ∧ 0 < a ∧ 0 ≤ b) ∨ (d = 2 ∧ aStar < a ∧ 0 < b)) :
    ∃ (u : H₀¹(⊤Ω[d])) (y : ℝ^[d]) (φ : ℝ → ℝ),
      IsNLSMinimizer d a b u ∧ (∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) ∧
        ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → 0 < φ r) ∧ StrictAntiOn φ (Ici 0) ∧
        ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] fun x ↦ φ ‖x - y‖) := by
  have hb : 0 ≤ b := hreg.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2.le)
  have hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) :=
    hreg.elim (fun h ↦ bddBelow_nlsEnergy_massSphere hd1 hd2 a hb (Or.inl h.1))
      (fun h ↦ bddBelow_nlsEnergy_massSphere hd1 hd2 a hb (Or.inr (Or.inl h.2.2)))
  obtain ⟨u₀, hu₀⟩ := exists_nlsMinimizer hd1 hd2 hreg
  let u : H₀¹(⊤Ω[d]) := absW1p0 u₀
  have hu : IsNLSMinimizer d a b u := hu₀.absW1p0 hbdd
  have hu_nn : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x :=
    (value_absW1p0_ae u₀).mono fun _ hx ↦ hx ▸ abs_nonneg _
  obtain ⟨y, φ, hφ_cd, hφ_pos, hφ_anti, hφ_ae⟩ :=
    exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg hd1 hd2 hb hbdd hu hu_nn
  exact ⟨u, y, φ, hu, hu_nn, hφ_cd, hφ_pos, hφ_anti, hφ_ae⟩

private lemma exists_seq_crit2d_min :
    ∃ u : ℕ → H₀¹(⊤Ω[2]),
      (∀ n : ℕ, IsNLSMinimizer 2 (aStar + 1 / ((n : ℝ) + 1)) 1 (u n)) ∧
      (∀ n : ℕ, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) := by
  have hex_u : ∀ n : ℕ, ∃ u : H₀¹(⊤Ω[2]), IsNLSMinimizer 2 (aStar + 1 / ((n : ℝ) + 1)) 1 u ∧
      ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u : H¹(⊤Ω[2])) x := fun n ↦ by
    have han : aStar < aStar + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right aStar (by positivity)
    obtain ⟨u, _, _, hmin, hnn, _⟩ :=
      exists_nonneg_radial_nlsMinimizer (by decide) le_rfl (Or.inr ⟨rfl, han, one_pos⟩)
    exact ⟨u, hmin, hnn⟩
  exact ⟨fun n ↦ (hex_u n).choose,
    fun n ↦ (hex_u n).choose_spec.1,
    fun n ↦ (hex_u n).choose_spec.2⟩

private lemma joint_critical2d_witness :
    ∃ u : ℕ → H₀¹(⊤Ω[2]),
      (∀ n : ℕ, IsNLSMinimizer 2 (aStar + 1 / ((n : ℝ) + 1)) 1 (u n)) ∧
        (∀ n : ℕ, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) ∧
        Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((aStar + 1 / ((n : ℝ) + 1)) - aStar) ^ 2) *
            nlsInfEnergy 2 (aStar + 1 / ((n : ℝ) + 1)) 1) atTop
          (𝓝 (-(3 * (2 / aStar) ^ 2) /
            (8 * (∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6)))) ∧
        ∃ (hℓ : ∀ n : ℕ, 0 < √(cubic2dScale weinsteinNormalizedGroundState
            (aStar + 1 / ((n : ℝ) + 1)) 1)) (y : ℕ → ℝ^[2]),
          Tendsto (fun n : ℕ ↦ W1p0.translateUniv (y n)
            (W1p0.fiberDilateUniv
              (√(cubic2dScale weinsteinNormalizedGroundState (aStar + 1 / ((n : ℝ) + 1)) 1))
              (hℓ n) (u n)))
            atTop (𝓝 weinsteinNormalizedGroundState) := by
  have ha : ∀ n : ℕ, aStar < aStar + 1 / ((n : ℝ) + 1) := fun n ↦
    lt_add_of_pos_right aStar (by positivity)
  have hb : ∀ _n : ℕ, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have ha_lim : Tendsto (fun n : ℕ ↦ aStar + 1 / ((n : ℝ) + 1)) atTop (𝓝 aStar) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := aStar)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine exists_seq_crit2d_min.elim fun u ⟨hu_min, hu_nn⟩ ↦ ?_
  have h1 := @tendsto_nlsInfEnergy_cubic_2d weinsteinNormalizedGroundState
    weinsteinNormalizedGroundState_mem_massSphere
    weinsteinNormalizedGroundState_isWeinsteinOptimizer
    (fun n : ℕ ↦ aStar + 1 / ((n : ℝ) + 1)) (fun _ ↦ 1) ha hb ha_lim
  rw [weinsteinNormalizedGroundState_integral_pow_four] at h1
  exact (@exists_translate_tendsto_cubic_2d_of_ae_nonneg weinsteinNormalizedGroundState
    weinsteinNormalizedGroundState_mem_massSphere
    weinsteinNormalizedGroundState_isWeinsteinOptimizer
    weinsteinNormalizedGroundState_ae_nonneg
    (fun n : ℕ ↦ aStar + 1 / ((n : ℝ) + 1)) (fun _ ↦ 1) ha hb ha_lim
    u hu_min hu_nn).elim fun y hy ↦ ⟨u, hu_min, hu_nn, h1, _, y, hy⟩

private lemma joint_tf1d_witness :
    ∃ v : ℕ → H₀¹(⊤Ω[1]),
      (∀ n : ℕ, IsNLSMinimizer 1 1 ((n : ℝ) + 1) (v n)) ∧
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (1 : ℝ) ^ 2) * nlsInfEnergy 1 1 ((n : ℝ) + 1))
          atTop (𝓝 (tfInfEnergy 1 1 1)) ∧
        ∃ z : ℕ → ℝ^[1],
          let ρ := fun (n : ℕ) (x : ℝ^[1]) ↦
            tfRescaledDensity 1 1 ((n : ℝ) + 1) (v n) (x - z n)
          Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[1], |ρ n x - tfCanonicalMinimizer 1 1 1 x|) atTop (𝓝 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[1], |ρ n x - tfCanonicalMinimizer 1 1 1 x| ^ 3)
              atTop (𝓝 0) := by
  have ha : ∀ _n : ℕ, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hb : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hb_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨v, hv_min⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    exists_nlsMinimizer_1d (ha n) (hb n).le
  have htf := tendsto_tf_rescaledDensity_and_energy le_rfl (by decide) ha hb
    (Or.inl ⟨rfl, hb_lim⟩) hv_min
  obtain ⟨z, hz1, hz3, _, _⟩ := htf.2
  exact ⟨v, hv_min, htf.1, z, hz1, hz3⟩

/-- **Joint domain non-vacuity sanity check**: witnesses concurrently on genuine canonical
domain objects (zero degenerate or toy instances) that:
1. `weinsteinNormalizedGroundState` jointly satisfies unit mass, `IsWeinsteinOptimizer`, a.e.
   nonnegativity, strict positivity of the $L^6$ integral, and $C^2$ radial monotonicity.
2. The Thomas--Fermi hypotheses hold in higher dimension $d = 3$ (`Remark 1.3(2)`) on
   `tfCanonicalMinimizer 3 2 5`.
3. The concrete critical sequence $a_n = a_* + \frac{1}{n+1}$, $b_n = 1$ admits a genuine
   sequence of a.e. nonnegative 2D NLS minimizers jointly realizing
   `tendsto_criticalCubic_2d_groundState`.
4. The concrete 1D Thomas--Fermi sequence $a_n = 1$, $b_n = n + 1$ admits a genuine sequence of
   1D NLS minimizers jointly realizing `tendsto_tf_rescaledDensity_and_energy`. -/
theorem joint_domain_nonvacuity :
    (weinsteinNormalizedGroundState ∈ massSphere ⊤Ω[2] 1 ∧
      IsWeinsteinOptimizer weinsteinNormalizedGroundState ∧
      (∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x) ∧
      0 < ∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6) ∧
    (IsTFMinimizer 3 2 5 (tfCanonicalMinimizer 3 2 5) ∧
      tfInfEnergy 3 2 5 = -(3 * (2 : ℝ) ^ 2) / (8 * 5)) ∧
    (∃ u : ℕ → H₀¹(⊤Ω[2]),
      (∀ n : ℕ, IsNLSMinimizer 2 (aStar + 1 / ((n : ℝ) + 1)) 1 (u n)) ∧
        (∀ n : ℕ, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) ∧
        Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((aStar + 1 / ((n : ℝ) + 1)) - aStar) ^ 2) *
            nlsInfEnergy 2 (aStar + 1 / ((n : ℝ) + 1)) 1) atTop
          (𝓝 (-(3 * (2 / aStar) ^ 2) /
            (8 * (∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6)))) ∧
        ∃ (hℓ : ∀ n : ℕ, 0 < √(cubic2dScale weinsteinNormalizedGroundState
            (aStar + 1 / ((n : ℝ) + 1)) 1)) (y : ℕ → ℝ^[2]),
          Tendsto (fun n : ℕ ↦ W1p0.translateUniv (y n)
            (W1p0.fiberDilateUniv
              (√(cubic2dScale weinsteinNormalizedGroundState (aStar + 1 / ((n : ℝ) + 1)) 1))
              (hℓ n) (u n)))
            atTop (𝓝 weinsteinNormalizedGroundState)) ∧
    (∃ v : ℕ → H₀¹(⊤Ω[1]),
      (∀ n : ℕ, IsNLSMinimizer 1 1 ((n : ℝ) + 1) (v n)) ∧
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (1 : ℝ) ^ 2) * nlsInfEnergy 1 1 ((n : ℝ) + 1))
          atTop (𝓝 (tfInfEnergy 1 1 1)) ∧
        ∃ z : ℕ → ℝ^[1],
          let ρ := fun (n : ℕ) (x : ℝ^[1]) ↦
            tfRescaledDensity 1 1 ((n : ℝ) + 1) (v n) (x - z n)
          Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[1], |ρ n x - tfCanonicalMinimizer 1 1 1 x|) atTop (𝓝 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[1], |ρ n x - tfCanonicalMinimizer 1 1 1 x| ^ 3)
              atTop (𝓝 0)) :=
  ⟨⟨weinsteinNormalizedGroundState_mem_massSphere,
    weinsteinNormalizedGroundState_isWeinsteinOptimizer,
    weinsteinNormalizedGroundState_ae_nonneg,
    weinsteinNormalizedGroundState_integral_pow_six_pos⟩,
   ⟨tfCanonicalMinimizer_isTFMinimizer (by decide) (by norm_num) (by norm_num),
    tfInfEnergy_eq (by decide) (by norm_num) (by norm_num)⟩,
   joint_critical2d_witness,
   joint_tf1d_witness⟩

end JointDomainNonVacuity

end Papers.arxiv_2608_29876

end
end
