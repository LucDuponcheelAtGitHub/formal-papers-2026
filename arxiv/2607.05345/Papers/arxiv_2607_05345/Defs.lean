module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

/-!
# Definitions and Generator-Algebra Foundations (`arXiv:2607.05345v2`)

Core operators, generator-algebra regularity, generalized and local Poincaré constants,
total-variation mixing times and windows, cutoff and product conditions, semigroup
sub-commutation profiles, and Bakry–Émery curvature for Francesco Pedrotti and Justin Salez, *The
local product condition implies cutoff* (`arXiv:2607.05345v2`).

## Main declarations

* `Papers.arxiv_2607_05345.carreDuChamp`, `Papers.arxiv_2607_05345.iterCarreDuChamp`:
  diagonal carré du champ $\Gamma f = \frac{1}{2} L(f^2) - f\,Lf$ and iterated carré du champ
  $\Gamma_2 f = \frac{1}{2} L(\Gamma f) - \Gamma(f, Lf)$.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra`: standing continuous-time Markov semigroup,
  invariant probability measure $\pi$, and dense $L^\infty(\pi)$ generator subalgebra $\mathcal{A}$,
  together with its $L^1(\pi)$, $L^2(\pi)$, and $L^\infty(\pi)$ contractions, semigroup composition
  and strong continuity in $L^2(\pi)$, generator-semigroup commutation, stationary vanishing,
  Dirichlet identity, and $\pi$-almost-everywhere nonnegativity of $\Gamma f$.
* `Papers.arxiv_2607_05345.poincareConst`, `Papers.arxiv_2607_05345.localPoincareConst`,
  `Papers.arxiv_2607_05345.restrictedPoincareConst`: generalized Poincaré constant $\gamma(\mu)$,
  local Poincaré constant $\gamma_\star = \inf_{t > 0} \gamma(\mu_t)$, and window-restricted
  Poincaré constant $\gamma_\varepsilon$.
* `Papers.arxiv_2607_05345.mixingTime`, `Papers.arxiv_2607_05345.mixingWindow`,
  `Papers.arxiv_2607_05345.worstCaseMixingTime`,
  `Papers.arxiv_2607_05345.worstCaseMixingWindow`,
  `Papers.arxiv_2607_05345.HasMixingTimeCutoff`, `Papers.arxiv_2607_05345.HasProductCondition`,
  `Papers.arxiv_2607_05345.HasLocalProductCondition`: total-variation mixing times, mixing
  windows, worst-case finite-state variants, cutoff, Peres' product condition, and the local
  product condition.
* `Papers.arxiv_2607_05345.subCommConst`, `Papers.arxiv_2607_05345.HasCurvatureBound`,
  `Papers.arxiv_2607_05345.bakryEmeryCurvature`: semigroup-gradient sub-commutation constant
  $\psi(t)$ and Bakry–Émery curvature $\kappa$.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 1 standing assumptions (lines 90–95): `IsGeneratorAlgebra` and its semigroup,
  contraction, continuity, commutation, Dirichlet, and carré-du-champ positivity API.
* Section 1 mixing time and cutoff definition (Eq. (1), lines 96, 102): `mixingTime`,
  `HasMixingTimeCutoff`.
* Conjecture 1 (Eq. (2)), Poincaré inequality (Eq. (3)), and carré du champ definition
  (lines 172, 179, 184): `HasProductCondition`, `poincareConst`, `carreDuChamp`.
* Generalized Poincaré constant (Eq. (4)), mixing window, and local product condition (Eq. (7),
  lines 199, 208, 213, 217, 228, 273): `poincareConst`, `poincareConst_dirac`,
  `localPoincareConst`, `localPoincareConst_eq_sSup`, `mixingWindow`, `HasLocalProductCondition`.
* Sub-commutation profile (Eq. (8)), submultiplicativity, iterated carré du champ
  (lines 253, 275, 283–285): `subCommConst`, `subCommConst_zero_eq_one`,
  `subCommConst_add_le_mul`, `iterCarreDuChamp`, `HasCurvatureBound`, `bakryEmeryCurvature`.
* Remark 2 and Remark 3 (lines 314, 323–330): `restrictedPoincareConst`,
  `worstCaseMixingTime`, `worstCaseMixingWindow`.

## Formalization Notes

* Section 1 (`arXiv:2607.05345v2`, `main.tex` lines 93–94, 181): `IsGeneratorAlgebra` encodes the
  exact standing hypotheses ($\mathcal{A} \subset L^\infty(\pi)$ containing constants, in
  $\mathrm{Dom}(L)$ with $L : \mathcal{A} \to L^2(\pi)$, stable under $(P_t)_{t \ge 0}$, and
  dense in $L^2(\pi)$), from which $\Gamma : \mathcal{A} \to L^2(\pi)$ follows automatically
  without any $\Gamma f \in L^\infty(\pi)$ assumption
  (`localPoincareConst_le_poincareConst_invariant` and all window/cutoff theorems in
  `MainTheorem.lean` hold directly under `IsGeneratorAlgebra`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2607_05345

/-! ### 1. Diagonal and Iterated Carré du Champ Operators -/

section CarreDuChamp
variable {X : Type*}

/-- Diagonal carré du champ operator $\Gamma f(x) = \frac{1}{2} L(f^2)(x) - f(x)\,L f(x)$
associated with an operator $L : (X \to \mathbb{R}) \to X \to \mathbb{R}$. -/
noncomputable def carreDuChamp (L : (X → ℝ) → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * L (f ^ 2) x - f x * L f x
lemma carreDuChamp_def (L : (X → ℝ) → X → ℝ) (f : X → ℝ) :
    carreDuChamp L f = fun x ↦ (1 / 2 : ℝ) * L (f ^ 2) x - f x * L f x := by rfl
@[simp, grind =] lemma carreDuChamp_apply (L : (X → ℝ) → X → ℝ) (f : X → ℝ) (x : X) :
    carreDuChamp L f x = (1 / 2 : ℝ) * L (f ^ 2) x - f x * L f x := by rfl

/-- `carreDuChamp` agrees with the diagonal of `bilinearCarreDuChamp`. -/
lemma carreDuChamp_eq_bilinearCarreDuChamp (L : (X → ℝ) → X → ℝ) (f : X → ℝ) :
    carreDuChamp L f = bilinearCarreDuChamp L f f := by
  ext x; rw [carreDuChamp_apply, bilinearCarreDuChamp_self_eq]; ring

/-- Iterated carré du champ operator $\Gamma_2 f(x) = \frac{1}{2} L(\Gamma f)(x) - \Gamma(f, L
f)(x)$ associated with $L : (X \to \mathbb{R}) \to X \to \mathbb{R}$. -/
noncomputable def iterCarreDuChamp (L : (X → ℝ) → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * L (carreDuChamp L f) x - bilinearCarreDuChamp L f (L f) x
lemma iterCarreDuChamp_def (L : (X → ℝ) → X → ℝ) (f : X → ℝ) :
    iterCarreDuChamp L f =
      fun x ↦ (1 / 2 : ℝ) * L (carreDuChamp L f) x - bilinearCarreDuChamp L f (L f) x := by rfl
@[simp, grind =] lemma iterCarreDuChamp_apply (L : (X → ℝ) → X → ℝ) (f : X → ℝ) (x : X) :
    iterCarreDuChamp L f x =
      (1 / 2 : ℝ) * L (carreDuChamp L f) x - bilinearCarreDuChamp L f (L f) x := by rfl

end CarreDuChamp

/-! ### 2. Standing Markov Generator Algebra and Semigroup Calculus -/

section GeneratorAlgebra
variable {X : Type*} [MeasurableSpace X]

/-- Pointwise Jensen inequality $(P_\kappa f(x))^2 \le P_\kappa(f^2)(x)$ for a Markov transition
kernel $\kappa$ whenever $f$ and $f^2$ are $\kappa(x, \cdot)$-integrable. -/
lemma sq_markovStepOp_le (κ : Kernel X X) [IsMarkovKernel κ] {f : X → ℝ} {x : X}
    (hf : Integrable f (κ x)) (hf2 : Integrable (f ^ 2) (κ x)) :
    (markovStepOp κ f x) ^ 2 ≤ markovStepOp κ (f ^ 2) x := by
  let c : ℝ := markovStepOp κ f x
  have hnn : 0 ≤ ∫ y, (f y - c) ^ 2 ∂(κ x) := integral_nonneg fun _ ↦ sq_nonneg _
  have hrew : (fun y ↦ (f y - c) ^ 2) = fun y ↦ ((f ^ 2) y - 2 * c * f y) + c ^ 2 := by
    ext y; rw [Pi.pow_apply]; ring
  have h1 : Integrable (fun y ↦ (f ^ 2) y - 2 * c * f y) (κ x) :=
    hf2.sub (hf.const_mul (2 * c))
  rw [hrew, integral_add h1 (integrable_const (c ^ 2)), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← markovStepOp_apply,
    ← markovStepOp_apply] at hnn
  dsimp only [c] at hnn; linarith

/-- Disintegration of Bochner expectation against a kernel pushforward $\kappa \circ_{\mathrm{m}}
\mu$ whenever $g$ is $(\kappa \circ_{\mathrm{m}} \mu)$-integrable. -/
lemma integral_comp_eq_integral_markovStepOp (κ : Kernel X X) (μ : Measure X) {g : X → ℝ}
    (hg : Integrable g (κ ∘ₘ μ)) :
    ∫ x, g x ∂(κ ∘ₘ μ) = ∫ x, markovStepOp κ g x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hg ⊢
  simpa only [Kernel.const_apply, markovStepOp_apply] using Kernel.integral_comp hg

/-- Standing regularity assumptions for a continuous-time Markov semigroup $(P_t)_{t \ge 0}$,
generator $L$, invariant probability measure $\pi$, and dense $L^\infty(\pi)$ observable algebra
$\mathcal{A}$. -/
def IsGeneratorAlgebra (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) : Prop :=
  IsMarkovSemigroup P ∧ IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
    (∀ f ∈ A, Measurable f ∧ MemLp f ⊤ π) ∧
    (∀ f ∈ A, Measurable (L f) ∧ MemLp (L f) 2 π ∧
      Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) f x - f x) - L f x) 2 π)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ t ≥ 0, ∀ f ∈ A, markovStepOp (P t) f ∈ A) ∧
    (∀ g : X → ℝ, MemLp g 2 π → ∀ ε > 0, ∃ f ∈ A, eLpNorm (g - f) 2 π < ENNReal.ofReal ε)

lemma isGeneratorAlgebra_def (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) :
    IsGeneratorAlgebra P L π A =
      (IsMarkovSemigroup P ∧ IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
        (∀ f ∈ A, Measurable f ∧ MemLp f ⊤ π) ∧
        (∀ f ∈ A, Measurable (L f) ∧ MemLp (L f) 2 π ∧
          Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) f x - f x) - L f x) 2 π)
            (𝓝[>] 0) (𝓝 0)) ∧
        (∀ t ≥ 0, ∀ f ∈ A, markovStepOp (P t) f ∈ A) ∧
        (∀ g : X → ℝ, MemLp g 2 π → ∀ ε > 0,
          ∃ f ∈ A, eLpNorm (g - f) 2 π < ENNReal.ofReal ε)) := by rfl

@[grind =] lemma isGeneratorAlgebra_iff {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} :
    IsGeneratorAlgebra P L π A ↔
      IsMarkovSemigroup P ∧ IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
        (∀ f ∈ A, Measurable f ∧ MemLp f ⊤ π) ∧
        (∀ f ∈ A, Measurable (L f) ∧ MemLp (L f) 2 π ∧
          Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) f x - f x) - L f x) 2 π)
            (𝓝[>] 0) (𝓝 0)) ∧
        (∀ t ≥ 0, ∀ f ∈ A, markovStepOp (P t) f ∈ A) ∧
        (∀ g : X → ℝ, MemLp g 2 π → ∀ ε > 0,
          ∃ f ∈ A, eLpNorm (g - f) 2 π < ENNReal.ofReal ε) := by exact Iff.rfl

/-- $L^2(\pi)$-generator domain predicate for a $(P_t)_{t \ge 0}$-invariant linear subspace
$D \subset L^2(\pi)$ on which $L : D \to L^2(\pi)$ is the $L^2(\pi)$-derivative of $(P_t)$,
without requiring $L^\infty(\pi)$-boundedness or algebra multiplication closure. -/
def IsGeneratorDomain (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (D : Submodule ℝ (X → ℝ)) : Prop :=
  (∀ w ∈ D, Measurable w ∧ MemLp w 2 π) ∧
    (∀ w ∈ D, Measurable (L w) ∧ MemLp (L w) 2 π ∧
      Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) w x - w x) - L w x) 2 π)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ t ≥ 0, ∀ w ∈ D, markovStepOp (P t) w ∈ D)

lemma isGeneratorDomain_def (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (D : Submodule ℝ (X → ℝ)) :
    IsGeneratorDomain P L π D =
      ((∀ w ∈ D, Measurable w ∧ MemLp w 2 π) ∧
        (∀ w ∈ D, Measurable (L w) ∧ MemLp (L w) 2 π ∧
          Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) w x - w x) - L w x) 2 π)
            (𝓝[>] 0) (𝓝 0)) ∧
        (∀ t ≥ 0, ∀ w ∈ D, markovStepOp (P t) w ∈ D)) := by rfl

@[grind =] lemma isGeneratorDomain_iff {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {D : Submodule ℝ (X → ℝ)} :
    IsGeneratorDomain P L π D ↔
      (∀ w ∈ D, Measurable w ∧ MemLp w 2 π) ∧
        (∀ w ∈ D, Measurable (L w) ∧ MemLp (L w) 2 π ∧
          Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) w x - w x) - L w x) 2 π)
            (𝓝[>] 0) (𝓝 0)) ∧
        (∀ t ≥ 0, ∀ w ∈ D, markovStepOp (P t) w ∈ D) := by exact Iff.rfl

section ProjectionsAndConsequences
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

lemma IsGeneratorDomain.measurable_of_mem {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : Measurable w := (hD.1 w hw).1
lemma IsGeneratorDomain.memLp_two {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : MemLp w 2 π := (hD.1 w hw).2
lemma IsGeneratorDomain.measurable_gen {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : Measurable (L w) := (hD.2.1 w hw).1
lemma IsGeneratorDomain.memLp_gen {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : MemLp (L w) 2 π := (hD.2.1 w hw).2.1
lemma IsGeneratorDomain.tendsto_gen {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) w x - w x) - L w x) 2 π)
      (𝓝[>] 0) (𝓝 0) := (hD.2.1 w hw).2.2
lemma IsGeneratorDomain.step_mem {D : Submodule ℝ (X → ℝ)}
    (hD : IsGeneratorDomain P L π D) {t : ℝ} (ht : 0 ≤ t) {w : X → ℝ} (hw : w ∈ D) :
    markovStepOp (P t) w ∈ D := hD.2.2 t ht w hw

lemma IsGeneratorAlgebra.isMarkovSemigroup (h : IsGeneratorAlgebra P L π A) :
    IsMarkovSemigroup P := h.1
lemma IsGeneratorAlgebra.isProbabilityMeasure (h : IsGeneratorAlgebra P L π A) :
    IsProbabilityMeasure π := h.2.1
lemma IsGeneratorAlgebra.invariant (h : IsGeneratorAlgebra P L π A) {t : ℝ} (ht : 0 ≤ t) :
    (P t).Invariant π := h.2.2.1 t ht
lemma IsGeneratorAlgebra.measurable_of_mem (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : Measurable f := (h.2.2.2.1 f hf).1
lemma IsGeneratorAlgebra.memLp_top (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) :
    MemLp f ⊤ π := (h.2.2.2.1 f hf).2
lemma IsGeneratorAlgebra.memLp_two (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) :
    MemLp f 2 π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (h.memLp_top hf).mono_exponent le_top
lemma IsGeneratorAlgebra.integrable (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) :
    Integrable f π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (h.memLp_top hf).integrable le_top
lemma IsGeneratorAlgebra.measurable_gen (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : Measurable (L f) := (h.2.2.2.2.1 f hf).1
lemma IsGeneratorAlgebra.memLp_gen (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) :
    MemLp (L f) 2 π := (h.2.2.2.2.1 f hf).2.1
lemma IsGeneratorAlgebra.integrable_gen (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : Integrable (L f) π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (h.memLp_gen hf).integrable one_le_two
lemma IsGeneratorAlgebra.tendsto_gen (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ t⁻¹ * (markovStepOp (P t) f x - f x) - L f x) 2 π)
      (𝓝[>] 0) (𝓝 0) := (h.2.2.2.2.1 f hf).2.2
lemma IsGeneratorAlgebra.step_mem (h : IsGeneratorAlgebra P L π A) {t : ℝ} (ht : 0 ≤ t)
    {f : X → ℝ} (hf : f ∈ A) : markovStepOp (P t) f ∈ A := h.2.2.2.2.2.1 t ht f hf
lemma IsGeneratorAlgebra.dense_memLp_two (h : IsGeneratorAlgebra P L π A) {g : X → ℝ}
    (hg : MemLp g 2 π) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ A, eLpNorm (g - f) 2 π < ENNReal.ofReal ε := h.2.2.2.2.2.2 g hg ε hε

/-- Every `IsGeneratorAlgebra` induces an `IsGeneratorDomain` on `A.toSubmodule`. -/
lemma IsGeneratorAlgebra.isGeneratorDomain (h : IsGeneratorAlgebra P L π A) :
    IsGeneratorDomain P L π A.toSubmodule :=
  ⟨fun _ hf ↦ ⟨h.measurable_of_mem hf, h.memLp_two hf⟩,
    fun _ hf ↦ ⟨h.measurable_gen hf, h.memLp_gen hf, h.tendsto_gen hf⟩,
    fun _ ht _ hf ↦ h.step_mem ht hf⟩
/-- Measurability of `carreDuChamp L f` for $f \in \mathcal{A}$. -/
lemma IsGeneratorAlgebra.measurable_carreDuChamp (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : Measurable (carreDuChamp L f) := by
  rw [carreDuChamp_def]
  exact (measurable_const.mul (h.measurable_gen (A.pow_mem hf 2))).sub
    ((h.measurable_of_mem hf).mul (h.measurable_gen hf))
/-- $L^2(\pi)$ membership of `carreDuChamp L f` for $f \in \mathcal{A}$. -/
lemma IsGeneratorAlgebra.memLp_two_carreDuChamp (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : MemLp (carreDuChamp L f) 2 π :=
  ((h.memLp_gen (A.pow_mem hf 2)).const_mul (1 / 2 : ℝ)).sub
    ((h.memLp_top hf).fun_mul (h.memLp_gen hf))
/-- $\pi$-integrability of `carreDuChamp L f` for $f \in \mathcal{A}$. -/
lemma IsGeneratorAlgebra.integrable_carreDuChamp (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : Integrable (carreDuChamp L f) π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (h.memLp_two_carreDuChamp hf).integrable one_le_two
private lemma IsGeneratorAlgebra.ae_kernel_null_of_null (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 ≤ t) {N : Set X} (hN : π N = 0) : ∀ᵐ x ∂π, (P t x) N = 0 := by
  let M : Set X := toMeasurable π N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable π N
  have hM_zero : ((P t) ∘ₘ π) M = 0 := by rw [(h.invariant ht).def, measure_toMeasurable]; exact hN
  rw [Measure.bind_apply hM_meas (P t).aemeasurable] at hM_zero
  filter_upwards [(lintegral_eq_zero_iff ((P t).measurable_coe hM_meas)).mp hM_zero] with x hx
  exact le_antisymm ((measure_mono (subset_toMeasurable π N)).trans hx.le) zero_le
/-- Any $\pi$-a.e. property lifts to $(P_t x)$-a.e. for $\pi$-a.e. $x$ ($t \ge 0$). -/
lemma IsGeneratorAlgebra.ae_kernel_of_ae (h : IsGeneratorAlgebra P L π A) {t : ℝ} (ht : 0 ≤ t)
    {p : X → Prop} (hp : ∀ᵐ y ∂π, p y) : ∀ᵐ x ∂π, ∀ᵐ y ∂(P t x), p y := by
  simp_rw [ae_iff] at hp ⊢; exact h.ae_kernel_null_of_null ht hp
/-- Stationarity makes `markovStepOp (P t)` well-defined up to $\pi$-null sets for $t \ge 0$. -/
lemma IsGeneratorAlgebra.markovStepOp_congr_ae (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {f g : X → ℝ} (hfg : f =ᵐ[π] g) :
    markovStepOp (P t) f =ᵐ[π] markovStepOp (P t) g := by
  filter_upwards [h.ae_kernel_of_ae ht hfg] with x hx using markovStepOp_congr (P t) hx
/-- Absolute continuity $\mu \ll \pi$ is preserved along $(P_t) \circ_{\mathrm{m}} \mu$ ($t \ge
0$). -/
lemma IsGeneratorAlgebra.absolutelyContinuous_comp (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {μ : Measure X} (hμ : μ ≪ π) : (P t) ∘ₘ μ ≪ π :=
  Measure.AbsolutelyContinuous.mk fun E hE hπE ↦ by
    rw [Measure.bind_apply hE (P t).aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (hμ (h.ae_kernel_null_of_null ht hπE))

/-- $L^1(\pi)$ contractivity of `markovStepOp (P t)` for $t \ge 0$ on measurable observables. -/
theorem IsGeneratorAlgebra.eLpNorm_markovStepOp_one_le (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {g : X → ℝ} (hg : Measurable g) :
    eLpNorm (markovStepOp (P t) g) 1 π ≤ eLpNorm g 1 π := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hPt_m : Measurable (markovStepOp (P t) g) :=
    hg.stronglyMeasurable.integral_kernel.measurable
  rw [eLpNorm_one_eq_lintegral_eNorm hPt_m.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  calc ∫⁻ x, ‖markovStepOp (P t) g x‖ₑ ∂π
      ≤ ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ∂(P t x) ∂π := lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm g
    _ = ∫⁻ y, ‖g y‖ₑ ∂((P t) ∘ₘ π) :=
        (Measure.lintegral_bind (P t).aemeasurable hg.eNorm.aemeasurable).symm
    _ = ∫⁻ y, ‖g y‖ₑ ∂π := by rw [(h.invariant ht).def]
/-- $L^2(\pi)$ contractivity of `markovStepOp (P t)` for $t \ge 0$ on measurable observables. -/
theorem IsGeneratorAlgebra.eLpNorm_markovStepOp_two_le (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {g : X → ℝ} (hg : Measurable g) :
    eLpNorm (markovStepOp (P t) g) 2 π ≤ eLpNorm g 2 π := by
  have hmk : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hPt_m : Measurable (markovStepOp (P t) g) :=
    hg.stronglyMeasurable.integral_kernel.measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hPt_m.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hpt : ∀ x : X, ‖markovStepOp (P t) g x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂(P t x) := fun x ↦ by
    have : IsProbabilityMeasure (P t x) := hmk.isProbabilityMeasure x
    have h1 : ‖markovStepOp (P t) g x‖ₑ ≤ eLpNorm g 2 (P t x) :=
      (le_of_le_of_eq (eNorm_integral_le_lintegral_eNorm g)
        (eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable).symm).trans
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    have h3 : (eLpNorm g 2 (P t x)) ^ (2 : ℝ) = ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂(P t x) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hg.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    exact (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq h3
  have hm_rpow : Measurable (fun y : X ↦ ‖g y‖ₑ ^ (2 : ℝ)) := hg.eNorm.pow_const (2 : ℝ)
  calc ∫⁻ x, ‖markovStepOp (P t) g x‖ₑ ^ (2 : ℝ) ∂π
      ≤ ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂(P t x) ∂π := lintegral_mono hpt
    _ = ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂((P t) ∘ₘ π) :=
        (Measure.lintegral_bind (P t).aemeasurable hm_rpow.aemeasurable).symm
    _ = ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂π := by rw [(h.invariant ht).def]
/-- `markovStepOp (P t)` preserves $L^2(\pi)$ membership for $t \ge 0$ and measurable $g$. -/
lemma IsGeneratorAlgebra.memLp_two_markovStepOp (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {g : X → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 π) :
    MemLp (markovStepOp (P t) g) 2 π :=
  (h.eLpNorm_markovStepOp_two_le ht hg_meas).trans_lt hg.eLpNorm_lt_top
/-- $L^\infty(\pi)$ contractivity of `markovStepOp (P t)` for $t \ge 0$ and $f \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.eLpNorm_markovStepOp_top_le (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A) :
    eLpNorm (markovStepOp (P t) f) ⊤ π ≤ eLpNorm f ⊤ π := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hf_m : Measurable f := h.measurable_of_mem hf
  have hPf_m : Measurable (markovStepOp (P t) f) :=
    hf_m.stronglyMeasurable.integral_kernel.measurable
  rw [eLpNorm_exponent_top hPf_m.aestronglyMeasurable,
    eLpNorm_exponent_top hf_m.aestronglyMeasurable]
  have htop : eLpNormEssSup f π ≠ ⊤ := by
    have hlt := (h.memLp_top hf).eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hf_m.aestronglyMeasurable, lt_top_iff_ne_top] at hlt
  let M : ℝ := (eLpNormEssSup f π).toReal
  have hae_f : ∀ᵐ y ∂π, ‖f y‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := π)] with y hy
    simpa only [toReal_eNorm] using ENNReal.toReal_mono htop hy
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [h.ae_kernel_of_ae ht hae_f] with x hx
  have hnorm : ‖markovStepOp (P t) f x‖ ≤ M := by
    simpa [markovStepOp_apply, probReal_univ] using norm_integral_le_of_norm_le_const hx
  calc ‖markovStepOp (P t) f x‖ₑ
      = ENNReal.ofReal |markovStepOp (P t) f x| := Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (Real.norm_eq_abs _ ▸ hnorm)
    _ = eLpNormEssSup f π := ENNReal.ofReal_toReal htop
/-- At time $0$, `markovStepOp (P 0)` acts as the identity on measurable observables. -/
lemma IsGeneratorAlgebra.markovStepOp_zero_time (h : IsGeneratorAlgebra P L π A) {g : X → ℝ}
    (hg : Measurable g) : markovStepOp (P 0) g = g := by
  ext x; rw [h.isMarkovSemigroup.zero_eq_id, markovStepOp_id g x hg]
/-- Semigroup composition action on $\pi$-integrable measurable observables: for $s, t \ge 0$,
$P_{s+t} g =^{\mathrm{ae}}_\pi P_s(P_t g)$. -/
theorem IsGeneratorAlgebra.markovStepOp_add_ae (h : IsGeneratorAlgebra P L π A) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) {g : X → ℝ} (hg_meas : Measurable g) (hg : Integrable g π) :
    markovStepOp (P (s + t)) g =ᵐ[π] markovStepOp (P s) (markovStepOp (P t) g) := by
  have hg_comp : Integrable g ((P (s + t)) ∘ₘ π) := by rwa [(h.invariant (add_nonneg hs ht)).def]
  filter_upwards [((Measure.integrable_comp_iff hg_meas.aestronglyMeasurable).mp hg_comp).1]
    with x hx
  have hst : P (s + t) x = (P t) ∘ₘ (P s x) := h.isMarkovSemigroup.comp_apply hs ht x
  rw [markovStepOp_apply, hst, integral_comp_eq_integral_markovStepOp (P t) (P s x) (hst ▸ hx),
    markovStepOp_apply]
/-- Expectation against $(P_t) \circ_{\mathrm{m}} \mu$ equals $\mu$-expectation of $P_t g$ whenever
$\mu \ll \pi$ is finite and $g \in L^\infty(\pi)$ is measurable ($t \ge 0$). -/
theorem IsGeneratorAlgebra.integral_comp_eq_markovStepOp (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≪ π) {g : X → ℝ}
    (hg_meas : Measurable g) (hg : MemLp g ⊤ π) :
    ∫ x, g x ∂((P t) ∘ₘ μ) = ∫ x, markovStepOp (P t) g x ∂μ := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hac : (P t) ∘ₘ μ ≪ π := h.absolutelyContinuous_comp ht hμ
  have htop : eLpNormEssSup g π ≠ ⊤ := by
    have hlt := hg.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hg_meas.aestronglyMeasurable, lt_top_iff_ne_top] at hlt
  have hae_π : ∀ᵐ x ∂π, ‖g x‖ ≤ (eLpNormEssSup g π).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := π)] with x hx
    simpa only [toReal_eNorm] using ENNReal.toReal_mono htop hx
  exact integral_comp_eq_integral_markovStepOp (P t) μ
    (Integrable.of_bound hg_meas.aestronglyMeasurable (eLpNormEssSup g π).toReal (hac hae_π))
private noncomputable def genDiffRem (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (f : X → ℝ)
    (t : ℝ) (x : X) : ℝ := t⁻¹ * (markovStepOp (P t) f x - f x) - L f x
private lemma IsGeneratorAlgebra.measurable_genDiffRem (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A) : Measurable (genDiffRem P L f t) := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  exact (measurable_const.mul
    (((h.measurable_of_mem hf).stronglyMeasurable.integral_kernel.measurable).sub
      (h.measurable_of_mem hf))).sub (h.measurable_gen hf)
private lemma IsGeneratorAlgebra.tendsto_markovStepOp_zero_of_mem (h : IsGeneratorAlgebra P L π A)
    {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun t ↦ eLpNorm (markovStepOp (P t) f - f) 2 π) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (markovStepOp (P t) f - f) 2 π ≤
        ENNReal.ofReal |t| * eLpNorm (genDiffRem P L f t) 2 π +
          ENNReal.ofReal |t| * eLpNorm (L f) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hrew : markovStepOp (P t) f - f = t • genDiffRem P L f t + t • L f := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, genDiffRem]
      field_simp [ht.ne']; ring
    rw [hrew]; refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have ht0 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal |t|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ ENNReal.ofReal |t|) :=
      ENNReal.continuous_ofReal.comp continuous_abs
    have h0 : ENNReal.ofReal |(0 : ℝ)| = 0 := by simp
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun t : ℝ ↦ ENNReal.ofReal |t| * eLpNorm (genDiffRem P L f t) 2 π +
      ENNReal.ofReal |t| * eLpNorm (L f) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have hgen : Tendsto (fun t ↦ eLpNorm (genDiffRem P L f t) 2 π) (𝓝[>] 0) (𝓝 0) :=
      h.tendsto_gen hf
    have h1 := ENNReal.Tendsto.mul ht0 (Or.inr ENNReal.zero_ne_top) hgen
      (Or.inr ENNReal.zero_ne_top)
    have h2 := ENNReal.Tendsto.mul_const ht0 (Or.inr (h.memLp_gen hf).eLpNorm_lt_top.ne)
    simpa only [zero_mul, add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ zero_le) hbound

/-- Automatic right-continuity at $0$ in $L^2(\pi)$ for all measurable $g \in L^2(\pi)$. -/
theorem IsGeneratorAlgebra.tendsto_markovStepOp_zero (h : IsGeneratorAlgebra P L π A) {g : X → ℝ}
    (hg_meas : Measurable g) (hg : MemLp g 2 π) :
    Tendsto (fun t ↦ eLpNorm (markovStepOp (P t) g - g) 2 π) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  have hε : 0 < (min δ 1).toReal / 3 := by
    have hpos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hne : min δ 1 ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
    exact div_pos (ENNReal.toReal_pos hpos.ne' hne) (by norm_num)
  obtain ⟨f, hfA, hgf⟩ := h.dense_memLp_two hg hε
  have hf_meas : Measurable f := h.measurable_of_mem hfA
  have hf_tend := (h.tendsto_markovStepOp_zero_of_mem hfA).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  filter_upwards [self_mem_nhdsWithin, hf_tend] with t (ht : 0 < t) htf
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  have hg_int : Integrable g ((P t) ∘ₘ π) := by
    rw [(h.invariant ht.le).def]; exact hg.integrable one_le_two
  have hf_int : Integrable f ((P t) ∘ₘ π) := by
    rw [(h.invariant ht.le).def]; exact h.integrable hfA
  have hae_g := ((Measure.integrable_comp_iff hg_meas.aestronglyMeasurable).mp hg_int).1
  have hae_f := ((Measure.integrable_comp_iff hf_meas.aestronglyMeasurable).mp hf_int).1
  have hae_eq : markovStepOp (P t) g - g =ᵐ[π]
      (markovStepOp (P t) (g - f) + (markovStepOp (P t) f - f)) - (g - f) := by
    filter_upwards [hae_g, hae_f] with x hxg hxf
    simp only [Pi.sub_apply, Pi.add_apply]; rw [markovStepOp_sub (P t) hxg hxf]; ring
  have htri : eLpNorm (markovStepOp (P t) g - g) 2 π ≤
      (eLpNorm (markovStepOp (P t) (g - f)) 2 π + eLpNorm (markovStepOp (P t) f - f) 2 π) +
        eLpNorm (g - f) 2 π := by
    rw [eLpNorm_congr_ae hae_eq]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
  have hcontr := h.eLpNorm_markovStepOp_two_le ht.le (hg_meas.sub hf_meas)
  have hsum_eq : ENNReal.ofReal ((min δ 1).toReal / 3) + ENNReal.ofReal ((min δ 1).toReal / 3) +
      ENNReal.ofReal ((min δ 1).toReal / 3) = min δ 1 := by
    rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le]
    have h3 : (min δ 1).toReal / 3 + (min δ 1).toReal / 3 + (min δ 1).toReal / 3 =
        (min δ 1).toReal := by ring
    rw [h3, ENNReal.ofReal_toReal ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne]
  exact htri.trans ((add_le_add (add_le_add (hcontr.trans hgf.le) htf.le) hgf.le).trans
    (hsum_eq.le.trans (min_le_left δ 1)))

/-- Uniform $L^2(\pi)$ increment bound $\|P_t g - P_{t_0} g\|_{L^2(\pi)} \le
\|P_{|t - t_0|} g - g\|_{L^2(\pi)}$ for $t, t_0 \ge 0$ and measurable $g \in L^2(\pi)$. -/
lemma IsGeneratorAlgebra.eLpNorm_markovStepOp_sub_le (h : IsGeneratorAlgebra P L π A)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) {g : X → ℝ} (hg_meas : Measurable g)
    (hg : MemLp g 2 π) :
    eLpNorm (markovStepOp (P t) g - markovStepOp (P t₀) g) 2 π ≤
      eLpNorm (markovStepOp (P |t - t₀|) g - g) 2 π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hg_int : Integrable g π := hg.integrable one_le_two
  have hstep : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      eLpNorm (markovStepOp (P (r + s)) g - markovStepOp (P r) g) 2 π ≤
        eLpNorm (markovStepOp (P s) g - g) 2 π := fun {r s} hr hs ↦ by
    have : IsMarkovKernel (P r) := h.isMarkovSemigroup.isMarkovKernel hr
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
    have hPs_m : Measurable (markovStepOp (P s) g) :=
      hg_meas.stronglyMeasurable.integral_kernel.measurable
    have hPs_int : Integrable (markovStepOp (P s) g) ((P r) ∘ₘ π) := by
      rw [(h.invariant hr).def]
      exact (h.memLp_two_markovStepOp hs hg_meas hg).integrable one_le_two
    have hg_int_r : Integrable g ((P r) ∘ₘ π) := by rw [(h.invariant hr).def]; exact hg_int
    have hae1 := h.markovStepOp_add_ae hr hs hg_meas hg_int
    have hae2 := ((Measure.integrable_comp_iff hPs_m.aestronglyMeasurable).mp hPs_int).1
    have hae3 := ((Measure.integrable_comp_iff hg_meas.aestronglyMeasurable).mp hg_int_r).1
    have hae_sub : markovStepOp (P (r + s)) g - markovStepOp (P r) g =ᵐ[π]
        markovStepOp (P r) (markovStepOp (P s) g - g) := by
      filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
      rw [Pi.sub_apply, hx1, ← markovStepOp_sub (P r) hx2 hx3]
    rw [eLpNorm_congr_ae hae_sub]
    exact h.eLpNorm_markovStepOp_two_le hr (hPs_m.sub hg_meas)
  rcases le_total t₀ t with hle | hle
  · have hts : 0 ≤ t - t₀ := sub_nonneg.mpr hle
    have h1 := hstep ht₀ hts; rwa [add_sub_cancel, ← abs_of_nonneg hts] at h1
  · have hts : 0 ≤ t₀ - t := sub_nonneg.mpr hle
    have h1 := hstep ht hts
    have hsymm : eLpNorm (markovStepOp (P t) g - markovStepOp (P t₀) g) 2 π =
        eLpNorm (markovStepOp (P t₀) g - markovStepOp (P t) g) 2 π := by rw [← neg_sub, eLpNorm_neg]
    rw [add_sub_cancel] at h1; rwa [hsymm, abs_sub_comm, abs_of_nonneg hts]

/-- Two-sided continuity of $t \mapsto P_t g$ on $[0, \infty)$ in $L^2(\pi)$ for all measurable
$g \in L^2(\pi)$. -/
theorem IsGeneratorAlgebra.tendsto_markovStepOp_nhdsWithin_Ici (h : IsGeneratorAlgebra P L π A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {g : X → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 π) :
    Tendsto (fun t ↦ eLpNorm (markovStepOp (P t) g - markovStepOp (P t₀) g) 2 π)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  have h0_at_zero : eLpNorm (markovStepOp (P 0) g - g) 2 π = 0 := by
    rw [h.markovStepOp_zero_time hg_meas, sub_self, eLpNorm_zero]
  have ht_Ici0 : Tendsto (fun s ↦ eLpNorm (markovStepOp (P s) g - g) 2 π) (𝓝[Ici 0] 0) (𝓝 0) := by
    rw [show (Ici (0 : ℝ)) = insert 0 (Ioi 0) from insert_Ioi.symm, nhdsWithin_insert, tendsto_sup]
    exact ⟨h0_at_zero ▸ tendsto_pure_nhds (fun s ↦ eLpNorm (markovStepOp (P s) g - g) 2 π) 0,
      h.tendsto_markovStepOp_zero hg_meas hg⟩
  have habs_nhds : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝[Ici 0] t₀) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t - t₀|) := (continuous_id.sub continuous_const).abs
    have h0 : |t₀ - t₀| = 0 := by simp
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have habs : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝[Ici 0] t₀) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ habs_nhds
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht_Ici0.comp habs)
    (Eventually.of_forall fun _ ↦ zero_le)
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ h.eLpNorm_markovStepOp_sub_le ht ht₀ hg_meas hg)

/-- Generator $L$ respects $\pi$-almost-everywhere equality on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.gen_congr_ae (h : IsGeneratorAlgebra P L π A) {f g : X → ℝ}
    (hf : f ∈ A) (hg : g ∈ A) (hfg : f =ᵐ[π] g) : L f =ᵐ[π] L g := by
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (L f - L g) 2 π ≤
        eLpNorm (genDiffRem P L f t) 2 π + eLpNorm (genDiffRem P L g t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hae_diff : L f - L g =ᵐ[π] genDiffRem P L g t - genDiffRem P L f t := by
      filter_upwards [h.markovStepOp_congr_ae ht.le hfg, hfg] with x hx1 hx2
      dsimp only [genDiffRem, Pi.sub_apply]; rw [hx1, hx2]; ring
    rw [eLpNorm_congr_ae hae_diff]
    exact (eLpNorm_sub_le one_le_two).trans_eq (add_comm _ _)
  have htend : Tendsto
      (fun t ↦ eLpNorm (genDiffRem P L f t) 2 π + eLpNorm (genDiffRem P L g t) 2 π)
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := (h.tendsto_gen hf).add (h.tendsto_gen hg); rwa [add_zero] at hadd
  have hzero : eLpNorm (L f - L g) 2 π = 0 := le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

/-- `carreDuChamp L` respects $\pi$-almost-everywhere equality on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.carreDuChamp_congr_ae (h : IsGeneratorAlgebra P L π A) {f g : X → ℝ}
    (hf : f ∈ A) (hg : g ∈ A) (hfg : f =ᵐ[π] g) : carreDuChamp L f =ᵐ[π] carreDuChamp L g := by
  have hfg2 : f ^ 2 =ᵐ[π] g ^ 2 := by filter_upwards [hfg] with x hx; simp [hx]
  filter_upwards [h.gen_congr_ae (A.pow_mem hf 2) (A.pow_mem hg 2) hfg2,
    h.gen_congr_ae hf hg hfg, hfg] with x hx2 hx1 hx0
  rw [carreDuChamp_apply, carreDuChamp_apply, hx2, hx1, hx0]

/-- Commutation $L(P_t f) =^{\mathrm{ae}}_\pi P_t(L f)$ for $t \ge 0$ and $f \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.gen_markovStepOp_ae (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A) :
    L (markovStepOp (P t) f) =ᵐ[π] markovStepOp (P t) (L f) := by
  let g : X → ℝ := markovStepOp (P t) f
  have hgA : g ∈ A := h.step_mem ht hf
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      eLpNorm (L g - markovStepOp (P t) (L f)) 2 π ≤
        eLpNorm (genDiffRem P L g s) 2 π + eLpNorm (genDiffRem P L f s) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hcomm_step : markovStepOp (P s) g =ᵐ[π] markovStepOp (P t) (markovStepOp (P s) f) := by
      have h1 := (h.markovStepOp_add_ae hs.le ht (h.measurable_of_mem hf) (h.integrable hf)).symm
      have h2 := h.markovStepOp_add_ae ht hs.le (h.measurable_of_mem hf) (h.integrable hf)
      have hst : markovStepOp (P (s + t)) f = markovStepOp (P (t + s)) f := by rw [add_comm]
      exact h1.trans (hst ▸ h2)
    have hPsf_int : Integrable (markovStepOp (P s) f) ((P t) ∘ₘ π) := by
      rw [(h.invariant ht).def]; exact h.integrable (h.step_mem hs.le hf)
    have hf_int : Integrable f ((P t) ∘ₘ π) := by
      rw [(h.invariant ht).def]; exact h.integrable hf
    have hLf_int : Integrable (L f) ((P t) ∘ₘ π) := by
      rw [(h.invariant ht).def]; exact h.integrable_gen hf
    have hae1 := ((Measure.integrable_comp_iff
      (h.measurable_of_mem (h.step_mem hs.le hf)).aestronglyMeasurable).mp hPsf_int).1
    have hae2 := ((Measure.integrable_comp_iff
      (h.measurable_of_mem hf).aestronglyMeasurable).mp hf_int).1
    have hae3 := ((Measure.integrable_comp_iff
      (h.measurable_gen hf).aestronglyMeasurable).mp hLf_int).1
    have hΔ_comm : (fun x ↦ s⁻¹ * (markovStepOp (P s) g x - g x) -
        markovStepOp (P t) (L f) x) =ᵐ[π] markovStepOp (P t) (genDiffRem P L f s) := by
      filter_upwards [hcomm_step, hae1, hae2, hae3] with x hc hx1 hx2 hx3
      have hΔx : Integrable (fun y ↦ s⁻¹ * (markovStepOp (P s) f y - f y)) (P t x) :=
        (hx1.sub hx2).const_mul s⁻¹
      have hsub_eq : (fun y ↦ markovStepOp (P s) f y - f y) = markovStepOp (P s) f - f := rfl
      have hΔ_eq : genDiffRem P L f s = (fun y ↦ s⁻¹ * (markovStepOp (P s) f y - f y)) - L f := rfl
      rw [hc, hΔ_eq, markovStepOp_sub (P t) hΔx hx3, markovStepOp_const_mul, hsub_eq,
        markovStepOp_sub (P t) hx1 hx2]
    have hae_split : L g - markovStepOp (P t) (L f) =ᵐ[π]
        (fun x ↦ s⁻¹ * (markovStepOp (P s) g x - g x) - markovStepOp (P t) (L f) x) -
          genDiffRem P L g s := by
      filter_upwards with x; simp only [Pi.sub_apply, genDiffRem]; ring
    rw [eLpNorm_congr_ae hae_split]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [eLpNorm_congr_ae hΔ_comm, add_comm]
    exact add_le_add le_rfl (h.eLpNorm_markovStepOp_two_le ht (h.measurable_genDiffRem hs.le hf))
  have htend : Tendsto
      (fun s ↦ eLpNorm (genDiffRem P L g s) 2 π + eLpNorm (genDiffRem P L f s) 2 π)
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := (h.tendsto_gen hgA).add (h.tendsto_gen hf); rwa [add_zero] at hadd
  have hzero : eLpNorm (L g - markovStepOp (P t) (L f)) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

/-- Stationary vanishing $\int_X L f\,\mathrm{d}\pi = 0$ for $f \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.integral_gen_eq_zero (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : ∫ x, L f x ∂π = 0 := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |∫ x, L f x ∂π| ≤ (eLpNorm (genDiffRem P L f t) 2 π).toReal := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hstep_int : ∫ x, markovStepOp (P t) f x ∂π = ∫ x, f x ∂π := by
      have hf_comp : Integrable f ((P t) ∘ₘ π) := by
        rw [(h.invariant ht.le).def]; exact h.integrable hf
      rw [← integral_comp_eq_integral_markovStepOp (P t) π hf_comp, (h.invariant ht.le).def]
    have hPf_int : Integrable (markovStepOp (P t) f) π := h.integrable (h.step_mem ht.le hf)
    have hdiff_int : Integrable (fun x ↦ t⁻¹ * (markovStepOp (P t) f x - f x)) π :=
      (hPf_int.sub (h.integrable hf)).const_mul t⁻¹
    have hzero_inc : ∫ x, t⁻¹ * (markovStepOp (P t) f x - f x) ∂π = 0 := by
      rw [integral_const_mul, integral_sub hPf_int (h.integrable hf), hstep_int, sub_self, mul_zero]
    have heq : -∫ x, L f x ∂π = ∫ x, genDiffRem P L f t x ∂π := by
      dsimp only [genDiffRem]; rw [integral_sub hdiff_int (h.integrable_gen hf), hzero_inc,
        zero_sub]
    have hΔ2 : MemLp (genDiffRem P L f t) 2 π :=
      (((h.memLp_two (h.step_mem ht.le hf)).sub (h.memLp_two hf)).const_mul t⁻¹).sub
        (h.memLp_gen hf)
    have hΔ1 : Integrable (genDiffRem P L f t) π := hΔ2.integrable one_le_two
    have h1 : |∫ x, L f x ∂π| ≤ (eLpNorm (genDiffRem P L f t) 1 π).toReal := by
      rw [← abs_neg, heq, ← Real.norm_eq_abs]
      refine (norm_integral_le_lintegral_norm (genDiffRem P L f t)).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm (h.measurable_genDiffRem ht.le hf).aestronglyMeasurable]
      exact ENNReal.toReal_mono hΔ1.2.ne (lintegral_mono fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs])
    exact h1.trans (ENNReal.toReal_mono hΔ2.eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  have htend : Tendsto (fun t ↦ (eLpNorm (genDiffRem P L f t) 2 π).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto_gen hf)
    rwa [ENNReal.toReal_zero] at hc
  exact abs_nonpos_iff.mp (ge_of_tendsto htend hbound)

/-- Stationary Dirichlet identity $\int_X \Gamma f\,\mathrm{d}\pi = -\int_X f\,L f\,\mathrm{d}\pi$
for $f \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.integral_carreDuChamp_eq_neg (h : IsGeneratorAlgebra P L π A)
    {f : X → ℝ} (hf : f ∈ A) : ∫ x, carreDuChamp L f x ∂π = -∫ x, f x * L f x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have h1 : Integrable (fun x ↦ (1 / 2 : ℝ) * L (f ^ 2) x) π :=
    (h.integrable_gen (A.pow_mem hf 2)).const_mul (1 / 2 : ℝ)
  have h2 : Integrable (fun x ↦ f x * L f x) π :=
    ((h.memLp_top hf).fun_mul (h.memLp_gen hf)).integrable one_le_two
  simp_rw [carreDuChamp_apply]
  rw [integral_sub h1 h2, integral_const_mul, h.integral_gen_eq_zero (A.pow_mem hf 2),
    mul_zero, zero_sub]

/-- Convergence $(2t)^{-1}(P_t(f^2) - (P_t f)^2) \to \Gamma f$ in $L^1(\pi)$ as $t \to 0^+$ for
$f \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.tendsto_carreDuChamp_approx_one (h : IsGeneratorAlgebra P L π A)
    {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun t ↦ eLpNorm
      (fun x ↦ (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) -
        carreDuChamp L f x) 1 π) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let Q : ℝ → X → ℝ := fun t x ↦
    (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) - carreDuChamp L f x
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  have hc_ne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let B : ℝ → ℝ≥0∞ := fun t ↦ c * eLpNorm (genDiffRem P L (f ^ 2) t) 2 π +
    c * (eLpNorm (genDiffRem P L f t) 2 π * (2 * eLpNorm f ⊤ π)) +
    c * (eLpNorm (markovStepOp (P t) f - f) 2 π * eLpNorm (L f) 2 π)
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (Q t) 1 π ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let u1 : X → ℝ := (1 / 2 : ℝ) • genDiffRem P L (f ^ 2) t
    let u2 : X → ℝ := (-(1 / 2 : ℝ)) • (genDiffRem P L f t • (markovStepOp (P t) f + f))
    let u3 : X → ℝ := (-(1 / 2 : ℝ)) • ((markovStepOp (P t) f - f) • L f)
    have hrew : Q t = (u1 + u2) + u3 := by
      ext x
      change (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) -
          ((1 / 2 : ℝ) * L (f ^ 2) x - f x * L f x) =
        ((1 / 2 : ℝ) * (t⁻¹ * (markovStepOp (P t) (f ^ 2) x - (f x) ^ 2) - L (f ^ 2) x) +
          (-(1 / 2 : ℝ)) * ((t⁻¹ * (markovStepOp (P t) f x - f x) - L f x) *
            (markovStepOp (P t) f x + f x))) +
        (-(1 / 2 : ℝ)) * ((markovStepOp (P t) f x - f x) * L f x)
      field_simp [ht.ne']; ring
    have hb1 : eLpNorm u1 1 π ≤ c * eLpNorm (genDiffRem P L (f ^ 2) t) 2 π := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
      exact mul_le_mul_of_nonneg_left (eLpNorm_le_eLpNorm_of_exponent_le one_le_two) zero_le
    have hb2 : eLpNorm u2 1 π ≤ c * (eLpNorm (genDiffRem P L f t) 2 π * (2 * eLpNorm f ⊤ π)) := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_left ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans
        ((eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 two_pos).trans
          (mul_le_mul_of_nonneg_left ?_ zero_le))) zero_le
      exact (eLpNorm_add_le le_top).trans ((add_le_add (h.eLpNorm_markovStepOp_top_le ht.le hf)
        le_rfl).trans_eq (two_mul _).symm)
    have hb3 : eLpNorm u3 1 π ≤
        c * (eLpNorm (markovStepOp (P t) f - f) 2 π * eLpNorm (L f) 2 π) := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one) zero_le
    rw [hrew]
    exact ((eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_add_le le_rfl) le_rfl)).trans
      (add_le_add (add_le_add hb1 hb2) hb3)
  have ht1 : Tendsto (fun t ↦ c * eLpNorm (genDiffRem P L (f ^ 2) t) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have hm := ENNReal.Tendsto.const_mul (h.tendsto_gen (A.pow_mem hf 2)) (Or.inr hc_ne)
    rwa [mul_zero] at hm
  have ht2 : Tendsto (fun t ↦ c * (eLpNorm (genDiffRem P L f t) 2 π * (2 * eLpNorm f ⊤ π)))
      (𝓝[>] 0) (𝓝 0) := by
    have htop_ne : 2 * eLpNorm f ⊤ π ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (h.memLp_top hf).eLpNorm_lt_top.ne
    have hm := ENNReal.Tendsto.mul_const (h.tendsto_gen hf) (Or.inr htop_ne); rw [zero_mul] at hm
    have hm2 := ENNReal.Tendsto.const_mul hm (Or.inr hc_ne); rwa [mul_zero] at hm2
  have ht3 : Tendsto (fun t ↦ c *
      (eLpNorm (markovStepOp (P t) f - f) 2 π * eLpNorm (L f) 2 π)) (𝓝[>] 0) (𝓝 0) := by
    have hm := ENNReal.Tendsto.mul_const
      (h.tendsto_markovStepOp_zero (h.measurable_of_mem hf) (h.memLp_two hf))
      (Or.inr (h.memLp_gen hf).eLpNorm_lt_top.ne)
    rw [zero_mul] at hm
    have hm2 := ENNReal.Tendsto.const_mul hm (Or.inr hc_ne); rwa [mul_zero] at hm2
  have hrhs : Tendsto B (𝓝[>] 0) (𝓝 0) := by simpa only [add_zero] using (ht1.add ht2).add ht3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ zero_le) hbound

/-- $\pi$-almost-everywhere nonnegativity $0 \le^{\mathrm{ae}}_\pi \Gamma f$ for $f \in
\mathcal{A}$. -/
theorem IsGeneratorAlgebra.carreDuChamp_ae_nonneg (h : IsGeneratorAlgebra P L π A) {f : X → ℝ}
    (hf : f ∈ A) : 0 ≤ᵐ[π] carreDuChamp L f := by
  let E : Set X := {x | carreDuChamp L f x < 0}
  have hE_meas : MeasurableSet E := measurableSet_lt (h.measurable_carreDuChamp hf) measurable_const
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫⁻ x in E, ENNReal.ofReal (-carreDuChamp L f x) ∂π ≤
        eLpNorm (fun x ↦ (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) -
          carreDuChamp L f x) 1 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    have hf_int : Integrable f ((P t) ∘ₘ π) := by
      rw [(h.invariant ht.le).def]; exact h.integrable hf
    have hf2_int : Integrable (f ^ 2) ((P t) ∘ₘ π) := by
      rw [(h.invariant ht.le).def]; exact h.integrable (A.pow_mem hf 2)
    have hae1 := ((Measure.integrable_comp_iff
      (h.measurable_of_mem hf).aestronglyMeasurable).mp hf_int).1
    have hae2 := ((Measure.integrable_comp_iff
      (h.measurable_of_mem (A.pow_mem hf 2)).aestronglyMeasurable).mp hf2_int).1
    have hae_jensen : ∀ᵐ x ∂π, 0 ≤
        (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) := by
      filter_upwards [hae1, hae2] with x hx1 hx2
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (sub_nonneg.mpr (sq_markovStepOp_le (P t) hx1 hx2))
    have hm_Q : Measurable (fun x ↦
        (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) -
          carreDuChamp L f x) :=
      (measurable_const.mul
        (((h.measurable_of_mem (A.pow_mem hf 2)).stronglyMeasurable.integral_kernel.measurable).sub
          (((h.measurable_of_mem hf).stronglyMeasurable.integral_kernel.measurable).pow_const
            2))).sub (h.measurable_carreDuChamp hf)
    rw [eLpNorm_one_eq_lintegral_eNorm hm_Q.aestronglyMeasurable]
    refine (setLIntegral_mono_ae' hE_meas ?_).trans (setLIntegral_le_lintegral E _)
    filter_upwards [hae_jensen] with x hx _
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((by linarith : -carreDuChamp L f x ≤
      (2 * t)⁻¹ * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) -
        carreDuChamp L f x).trans (le_abs_self _))
  have hzero : ∫⁻ x in E, ENNReal.ofReal (-carreDuChamp L f x) ∂π = 0 :=
    le_antisymm (ge_of_tendsto (h.tendsto_carreDuChamp_approx_one hf) hle) zero_le
  have haeE : ∀ᵐ x ∂(π.restrict E), ENNReal.ofReal (-carreDuChamp L f x) = 0 :=
    (lintegral_eq_zero_iff (h.measurable_carreDuChamp hf).neg.ennreal_ofReal).mp hzero
  rw [ae_restrict_iff' hE_meas] at haeE
  filter_upwards [haeE] with x hx
  change 0 ≤ carreDuChamp L f x
  by_contra hlt
  have hxE : x ∈ E := not_le.mp hlt
  have h0 : -carreDuChamp L f x ≤ 0 := ENNReal.ofReal_eq_zero.mp (hx hxE)
  dsimp only [E, mem_ofPred_eq] at hxE
  linarith

/-- Generator $L$ is $\pi$-almost-everywhere additive on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.gen_add_ae (h : IsGeneratorAlgebra P L π A) {f g : X → ℝ}
    (hf : f ∈ A) (hg : g ∈ A) : L (f + g) =ᵐ[π] L f + L g := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (L (f + g) - (L f + L g)) 2 π ≤
        (eLpNorm (genDiffRem P L f t) 2 π + eLpNorm (genDiffRem P L g t) 2 π) +
          eLpNorm (genDiffRem P L (f + g) t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hf_int : Integrable f ((P t) ∘ₘ π) := by
      rw [(h.invariant ht.le).def]; exact h.integrable hf
    have hg_int : Integrable g ((P t) ∘ₘ π) := by
      rw [(h.invariant ht.le).def]; exact h.integrable hg
    have hae_f := ((Measure.integrable_comp_iff
      (h.measurable_of_mem hf).aestronglyMeasurable).mp hf_int).1
    have hae_g := ((Measure.integrable_comp_iff
      (h.measurable_of_mem hg).aestronglyMeasurable).mp hg_int).1
    have hae_diff : L (f + g) - (L f + L g) =ᵐ[π]
        (genDiffRem P L f t + genDiffRem P L g t) - genDiffRem P L (f + g) t := by
      filter_upwards [hae_f, hae_g] with x hxf hxg
      simp only [Pi.sub_apply, Pi.add_apply, genDiffRem]
      rw [markovStepOp_add (P t) hxf hxg]
      ring
    rw [eLpNorm_congr_ae hae_diff]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
  have htend : Tendsto (fun t ↦ (eLpNorm (genDiffRem P L f t) 2 π +
      eLpNorm (genDiffRem P L g t) 2 π) + eLpNorm (genDiffRem P L (f + g) t) 2 π)
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := ((h.tendsto_gen hf).add (h.tendsto_gen hg)).add (h.tendsto_gen (A.add_mem hf hg))
    rwa [add_zero, add_zero] at hadd
  have hzero : eLpNorm (L (f + g) - (L f + L g)) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

/-- Generator $L$ is $\pi$-almost-everywhere homogeneous on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.gen_smul_ae (h : IsGeneratorAlgebra P L π A) (c : ℝ) {f : X → ℝ}
    (hf : f ∈ A) : L (c • f) =ᵐ[π] c • L f := by
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (L (c • f) - c • L f) 2 π ≤
        ENNReal.ofReal |c| * eLpNorm (genDiffRem P L f t) 2 π +
          eLpNorm (genDiffRem P L (c • f) t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    have hae_diff : L (c • f) - c • L f =
        c • genDiffRem P L f t - genDiffRem P L (c • f) t := by
      ext x
      have hmul : markovStepOp (P t) (c • f) x = c * markovStepOp (P t) f x :=
        markovStepOp_const_mul (P t) c f x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, genDiffRem, hmul]
      ring
    rw [hae_diff]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have htend : Tendsto (fun t ↦ ENNReal.ofReal |c| * eLpNorm (genDiffRem P L f t) 2 π +
      eLpNorm (genDiffRem P L (c • f) t) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (h.tendsto_gen hf)
      (Or.inr (ENNReal.ofReal_ne_top (r := |c|)))
    rw [mul_zero] at h1
    have hadd := h1.add (h.tendsto_gen (A.smul_mem hf c))
    rwa [add_zero] at hadd
  have hzero : eLpNorm (L (c • f) - c • L f) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

/-- Generator $L$ is $\pi$-almost-everywhere subtractive on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.gen_sub_ae (h : IsGeneratorAlgebra P L π A) {f g : X → ℝ}
    (hf : f ∈ A) (hg : g ∈ A) : L (f - g) =ᵐ[π] L f - L g := by
  have h1 := h.gen_add_ae hf (A.neg_mem hg)
  have h2 := h.gen_smul_ae (-1 : ℝ) hg
  rw [show (-1 : ℝ) • g = -g from neg_one_smul ℝ g,
    show (-1 : ℝ) • L g = -L g from neg_one_smul ℝ (L g)] at h2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [show f - g = f + (-g) from sub_eq_add_neg f g]
  change L (f + -g) x = L f x - L g x
  rw [hx1]; simp only [Pi.add_apply, hx2, Pi.neg_apply, sub_eq_add_neg]

/-- Measurability of `bilinearCarreDuChamp L f g` for $f, g \in \mathcal{A}$. -/
lemma IsGeneratorAlgebra.measurable_bilinearCarreDuChamp (h : IsGeneratorAlgebra P L π A)
    {f g : X → ℝ} (hf : f ∈ A) (hg : g ∈ A) : Measurable (bilinearCarreDuChamp L f g) := by
  rw [bilinearCarreDuChamp_def]
  exact measurable_const.mul
    (((h.measurable_gen (A.mul_mem hf hg)).sub ((h.measurable_of_mem hf).mul
      (h.measurable_gen hg))).sub ((h.measurable_of_mem hg).mul (h.measurable_gen hf)))

/-- $L^2(\pi)$ membership of `bilinearCarreDuChamp L f g` for $f, g \in \mathcal{A}$. -/
lemma IsGeneratorAlgebra.memLp_two_bilinearCarreDuChamp (h : IsGeneratorAlgebra P L π A)
    {f g : X → ℝ} (hf : f ∈ A) (hg : g ∈ A) : MemLp (bilinearCarreDuChamp L f g) 2 π :=
  (((h.memLp_gen (A.mul_mem hf hg)).sub ((h.memLp_top hf).fun_mul (h.memLp_gen hg))).sub
    ((h.memLp_top hg).fun_mul (h.memLp_gen hf))).const_mul (1 / 2 : ℝ)

/-- Polarization $\Gamma(a) - \Gamma(b) =^{\mathrm{ae}}_\pi \Gamma(a - b, a + b)$ on
$\mathcal{A}$. -/
lemma IsGeneratorAlgebra.bilinearCarreDuChamp_sub_add_ae (h : IsGeneratorAlgebra P L π A)
    {a b : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) :
    carreDuChamp L a - carreDuChamp L b =ᵐ[π] bilinearCarreDuChamp L (a - b) (a + b) := by
  have hmul : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  have hLm := h.gen_sub_ae (A.pow_mem ha 2) (A.pow_mem hb 2)
  rw [← hmul] at hLm
  filter_upwards [hLm, h.gen_sub_ae ha hb, h.gen_add_ae ha hb] with x hx1 hx2 hx3
  change carreDuChamp L a x - carreDuChamp L b x = bilinearCarreDuChamp L (a - b) (a + b) x
  rw [carreDuChamp_apply, carreDuChamp_apply, bilinearCarreDuChamp_apply, hx1, hx2, hx3]
  simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Right additivity of `bilinearCarreDuChamp L` up to $\pi$-null sets on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.bilinearCarreDuChamp_add_right_ae (h : IsGeneratorAlgebra P L π A)
    {a b c : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    bilinearCarreDuChamp L a (b + c) =ᵐ[π]
      bilinearCarreDuChamp L a b + bilinearCarreDuChamp L a c := by
  have hmul : a * (b + c) = a * b + a * c := mul_add a b c
  have hLm := h.gen_add_ae (A.mul_mem ha hb) (A.mul_mem ha hc)
  rw [← hmul] at hLm
  filter_upwards [hLm, h.gen_add_ae hb hc] with x hx1 hx2
  simp only [Pi.add_apply, bilinearCarreDuChamp_apply] at hx1 hx2 ⊢
  rw [hx1, hx2]; ring

/-- Right homogeneity of `bilinearCarreDuChamp L` up to $\pi$-null sets on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.bilinearCarreDuChamp_smul_right_ae (h : IsGeneratorAlgebra P L π A)
    (r : ℝ) {a b : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) :
    bilinearCarreDuChamp L a (r • b) =ᵐ[π] r • bilinearCarreDuChamp L a b := by
  have hmul : a * (r • b) = r • (a * b) := mul_smul_comm r a b
  have hLm := h.gen_smul_ae r (A.mul_mem ha hb)
  rw [← hmul] at hLm
  filter_upwards [hLm, h.gen_smul_ae r hb] with x hx1 hx2
  simp only [Pi.smul_apply, smul_eq_mul, bilinearCarreDuChamp_apply] at hx1 hx2 ⊢
  rw [hx1, hx2]; ring

/-- Right subtractivity of `bilinearCarreDuChamp L` up to $\pi$-null sets on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.bilinearCarreDuChamp_sub_right_ae (h : IsGeneratorAlgebra P L π A)
    {a b c : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    bilinearCarreDuChamp L a (b - c) =ᵐ[π]
      bilinearCarreDuChamp L a b - bilinearCarreDuChamp L a c := by
  have h1 := h.bilinearCarreDuChamp_add_right_ae ha hb (A.neg_mem hc)
  have h2 := h.bilinearCarreDuChamp_smul_right_ae (-1 : ℝ) ha hc
  rw [show (-1 : ℝ) • c = -c from neg_one_smul ℝ c] at h2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [show b - c = b + (-c) from sub_eq_add_neg b c]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
  linarith

/-- Left subtractivity of `bilinearCarreDuChamp L` up to $\pi$-null sets on $\mathcal{A}$. -/
lemma IsGeneratorAlgebra.bilinearCarreDuChamp_sub_left_ae (h : IsGeneratorAlgebra P L π A)
    {a b c : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    bilinearCarreDuChamp L (a - b) c =ᵐ[π]
      bilinearCarreDuChamp L a c - bilinearCarreDuChamp L b c := by
  filter_upwards [h.bilinearCarreDuChamp_sub_right_ae hc ha hb] with x hx
  simp only [Pi.sub_apply, bilinearCarreDuChamp_symm L c] at hx ⊢
  exact hx

/-- Pointwise Cauchy–Schwarz inequality $\Gamma(a, b)^2 \le \Gamma(a)\,\Gamma(b)$
$\pi$-almost everywhere for $a, b \in \mathcal{A}$. -/
theorem IsGeneratorAlgebra.sq_bilinearCarreDuChamp_le_mul_ae (h : IsGeneratorAlgebra P L π A)
    {a b : X → ℝ} (ha : a ∈ A) (hb : b ∈ A) :
    ∀ᵐ x ∂π, (bilinearCarreDuChamp L a b x) ^ 2 ≤ carreDuChamp L a x * carreDuChamp L b x := by
  have hq : ∀ q : ℚ, ∀ᵐ x ∂π,
      0 ≤ carreDuChamp L a x + 2 * (q : ℝ) * bilinearCarreDuChamp L a b x +
        (q : ℝ) ^ 2 * carreDuChamp L b x := fun q ↦ by
    have hsq : (a + (q : ℝ) • b) ^ 2 =
        a ^ 2 + (2 * (q : ℝ)) • (a * b) + ((q : ℝ) ^ 2) • (b ^ 2) := by
      ext x; simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    have hL2 := (h.gen_add_ae (A.add_mem (A.pow_mem ha 2)
        (A.smul_mem (A.mul_mem ha hb) (2 * (q : ℝ))))
        (A.smul_mem (A.pow_mem hb 2) ((q : ℝ) ^ 2))).trans
      (Filter.EventuallyEq.add
        ((h.gen_add_ae (A.pow_mem ha 2)
          (A.smul_mem (A.mul_mem ha hb) (2 * (q : ℝ)))).trans
          (Filter.EventuallyEq.add (EventuallyEq.rfl)
            (h.gen_smul_ae (2 * (q : ℝ)) (A.mul_mem ha hb))))
        (h.gen_smul_ae ((q : ℝ) ^ 2) (A.pow_mem hb 2)))
    rw [← hsq] at hL2
    have hL1 := (h.gen_add_ae ha (A.smul_mem hb (q : ℝ))).trans
      (Filter.EventuallyEq.add EventuallyEq.rfl (h.gen_smul_ae (q : ℝ) hb))
    filter_upwards [h.carreDuChamp_ae_nonneg (A.add_mem ha (A.smul_mem hb (q : ℝ))),
      hL2, hL1] with x hx0 hx2 hx1
    change 0 ≤ carreDuChamp L (a + (q : ℝ) • b) x at hx0
    rw [carreDuChamp_apply, hx2, hx1] at hx0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx0
    rw [carreDuChamp_apply, carreDuChamp_apply, bilinearCarreDuChamp_apply]
    linarith
  filter_upwards [h.carreDuChamp_ae_nonneg ha, h.carreDuChamp_ae_nonneg hb,
    ae_all_iff.mpr hq] with x hA hC hquad
  change 0 ≤ carreDuChamp L a x at hA
  change 0 ≤ carreDuChamp L b x at hC
  set A₀ : ℝ := carreDuChamp L a x
  set B₀ : ℝ := bilinearCarreDuChamp L a b x
  set C₀ : ℝ := carreDuChamp L b x
  have hr : ∀ r : ℝ, 0 ≤ A₀ + 2 * r * B₀ + r ^ 2 * C₀ := fun r ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have hopen : IsOpen {t : ℝ | A₀ + 2 * t * B₀ + t ^ 2 * C₀ < 0} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨q₀, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨r, hlt⟩
    exact (not_le_of_gt hq_mem) (hquad q₀)
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B₀ = 0 := by
      by_contra hne
      have h1 := hr (-(A₀ + 1) / (2 * B₀))
      have hne2 : 2 * B₀ ≠ 0 := mul_ne_zero two_ne_zero hne
      rw [← hC0, mul_zero, add_zero] at h1
      have hsimp : A₀ + 2 * (-(A₀ + 1) / (2 * B₀)) * B₀ = -1 := by
        field_simp [hne2]; ring
      linarith
    rw [hB0, ← hC0]; norm_num
  · have h1 := hr (-B₀ / C₀)
    have hsimp : A₀ + 2 * (-B₀ / C₀) * B₀ + (-B₀ / C₀) ^ 2 * C₀ = A₀ - B₀ ^ 2 / C₀ := by
      field_simp [hCpos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hCpos] at h1
    linarith

end ProjectionsAndConsequences
end GeneratorAlgebra

/-! ### 3. Poincaré and Local Poincaré Constants -/

section PoincareConstants
variable {X : Type*} [MeasurableSpace X]

/-- Generalized Poincaré constant $\gamma(\mu) \in [0, \infty]$ of a measure $\mu$ on $X$ relative
to generator $L$ and observable algebra $\mathcal{A}$. -/
noncomputable def poincareConst (L : (X → ℝ) → X → ℝ) (A : Subalgebra ℝ (X → ℝ))
    (μ : Measure X) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∀ f ∈ A, c * evariance f μ ≤ ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂μ}
lemma poincareConst_def (L : (X → ℝ) → X → ℝ) (A : Subalgebra ℝ (X → ℝ)) (μ : Measure X) :
    poincareConst L A μ =
      sSup {c : ℝ≥0∞ | ∀ f ∈ A,
        c * evariance f μ ≤ ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂μ} := by rfl

/-- Attainment of the generalized Poincaré inequality in `ℝ≥0∞`. -/
theorem poincareConst_mul_evariance_le (L : (X → ℝ) → X → ℝ) (A : Subalgebra ℝ (X → ℝ))
    (μ : Measure X) {f : X → ℝ} (hf : f ∈ A) :
    poincareConst L A μ * evariance f μ ≤ ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂μ := by
  rw [poincareConst_def, ENNReal.sSup_mul]; exact iSup_le fun _ ↦ iSup_le fun hc ↦ hc f hf

/-- Universal lower-bound characterization of `ProbabilityTheory.poincareConst`. -/
theorem le_poincareConst_iff {L : (X → ℝ) → X → ℝ} {A : Subalgebra ℝ (X → ℝ)}
    {μ : Measure X} {c : ℝ≥0∞} :
    c ≤ poincareConst L A μ ↔
      ∀ f ∈ A, c * evariance f μ ≤ ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂μ :=
  ⟨fun hc _ hf ↦ (mul_le_mul_of_nonneg_right hc zero_le).trans
    (poincareConst_mul_evariance_le L A μ hf), fun hc ↦ le_sSup hc⟩

/-- Real-valued Poincaré inequality bridge when $\gamma(\mu) < \infty$, $f \in L^2(\mu)$ on a
finite measure space, and $\Gamma f \ge 0$ is $\mu$-almost-everywhere nonnegative and
$\mu$-integrable. -/
theorem toReal_poincareConst_mul_variance_le_integral (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : f ∈ A)
    (hγ : poincareConst L A μ ≠ ⊤) (hf2 : MemLp f 2 μ)
    (hΓ_int : Integrable (carreDuChamp L f) μ) (hΓ_nn : 0 ≤ᵐ[μ] carreDuChamp L f) :
    (poincareConst L A μ).toReal * variance f μ ≤ ∫ x, carreDuChamp L f x ∂μ := by
  have hmul_ne : poincareConst L A μ * evariance f μ ≠ ⊤ :=
    ENNReal.mul_ne_top hγ (evariance_ne_top hf2)
  have hle : poincareConst L A μ * evariance f μ ≤ ENNReal.ofReal (∫ x, carreDuChamp L f x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hΓ_int hΓ_nn]
    exact poincareConst_mul_evariance_le L A μ hf
  have hreal := (ENNReal.le_ofReal_iff_toReal_le hmul_ne (integral_nonneg_of_ae hΓ_nn)).mp hle
  rwa [ENNReal.toReal_mul, ← variance] at hreal

/-- Every Dirac point mass has infinite Poincaré constant whenever all $f \in \mathcal{A}$ are
measurable. -/
theorem poincareConst_dirac (L : (X → ℝ) → X → ℝ) (A : Subalgebra ℝ (X → ℝ)) (x : X)
    (hmeas : ∀ f ∈ A, Measurable f) : poincareConst L A (Measure.dirac x) = ⊤ := by
  refine top_unique (le_poincareConst_iff.mpr fun f hf ↦ ?_)
  have hfm : Measurable f := hmeas f hf
  have hmean : (Measure.dirac x)[f] = f x := integral_dirac' f x hfm.stronglyMeasurable
  have hm_sq : Measurable (fun ω ↦ ‖f ω - f x‖ₑ ^ 2) :=
    ((hfm.sub measurable_const).eNorm).pow_const (2 : ℕ)
  have hev : evariance f (Measure.dirac x) = 0 := by
    rw [evariance, hmean, lintegral_dirac' x hm_sq]; simp
  rw [hev, mul_zero]; exact zero_le

/-- Local Poincaré constant $\gamma_\star = \inf_{t > 0} \gamma((P_t) \circ_{\mathrm{m}} \mu_0)$ of
a Markov semigroup started from initial distribution $\mu_0$. -/
noncomputable def localPoincareConst (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) : ℝ≥0∞ :=
  sInf ((fun t : ℝ ↦ poincareConst L A ((P t) ∘ₘ μ₀)) '' Ioi 0)
lemma localPoincareConst_def (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) :
    localPoincareConst P L A μ₀ =
      sInf ((fun t : ℝ ↦ poincareConst L A ((P t) ∘ₘ μ₀)) '' Ioi 0) := by rfl

/-- At every strictly positive time $t > 0$, $\gamma_\star \le \gamma(\mu_t)$. -/
theorem localPoincareConst_le_poincareConst (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) {t : ℝ} (ht : 0 < t) :
    localPoincareConst P L A μ₀ ≤ poincareConst L A ((P t) ∘ₘ μ₀) := sInf_le ⟨t, ht, rfl⟩

/-- Greatest-lower-bound characterization of `ProbabilityTheory.localPoincareConst`. -/
theorem le_localPoincareConst_iff {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {A : Subalgebra ℝ (X → ℝ)} {μ₀ : Measure X} {c : ℝ≥0∞} :
    c ≤ localPoincareConst P L A μ₀ ↔
      ∀ t > 0, c ≤ poincareConst L A ((P t) ∘ₘ μ₀) := by
  rw [localPoincareConst_def, le_sInf_iff]; simp
/-- Attainment of the local Poincaré inequality for all $f \in \mathcal{A}$ and $t > 0$. -/
theorem localPoincareConst_mul_evariance_le (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 < t) :
    localPoincareConst P L A μ₀ * evariance f ((P t) ∘ₘ μ₀) ≤
      ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) :=
  (mul_le_mul_of_nonneg_right (localPoincareConst_le_poincareConst P L A μ₀ ht) zero_le).trans
    (poincareConst_mul_evariance_le L A ((P t) ∘ₘ μ₀) hf)
/-- Optimal-constant characterization of `ProbabilityTheory.localPoincareConst`. -/
theorem localPoincareConst_eq_sSup (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) :
    localPoincareConst P L A μ₀ =
      sSup {c : ℝ≥0∞ | ∀ f ∈ A, ∀ t > 0,
        c * evariance f ((P t) ∘ₘ μ₀) ≤
          ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀)} :=
  le_antisymm
    (le_sSup fun _ hf _ ht ↦ localPoincareConst_mul_evariance_le P L A μ₀ hf ht)
    (sSup_le fun _ hc ↦ le_localPoincareConst_iff.mpr fun t ht ↦
      le_poincareConst_iff.mpr fun f hf ↦ hc f hf t ht)
end PoincareConstants

/-! ### 4. Mixing Times, Mixing Windows, Cutoff, and Product Conditions -/

section MixingAndProductConditions
section SingleProcess
variable {X : Type*} [MeasurableSpace X]
/-- Continuous-time total-variation mixing time $\mathrm{t}_{\mathrm{mix}}(\varepsilon)$. -/
noncomputable def mixingTime (P : ℝ → Kernel X X) (π μ₀ : Measure X) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ probTvDist ((P t) ∘ₘ μ₀) π ≤ ε}
lemma mixingTime_def (P : ℝ → Kernel X X) (π μ₀ : Measure X) (ε : ℝ) :
    mixingTime P π μ₀ ε = sInf {t : ℝ | 0 ≤ t ∧ probTvDist ((P t) ∘ₘ μ₀) π ≤ ε} := by rfl
/-- `ProbabilityTheory.mixingTime` is always nonnegative. -/
theorem mixingTime_nonneg (P : ℝ → Kernel X X) (π μ₀ : Measure X) (ε : ℝ) :
    0 ≤ mixingTime P π μ₀ ε := Real.sInf_nonneg fun _ ht ↦ ht.1
/-- Any time $t \ge 0$ meeting the $\varepsilon$-threshold upper-bounds `mixingTime`. -/
theorem mixingTime_le_of_probTvDist_le {P : ℝ → Kernel X X} {π μ₀ : Measure X} {ε t : ℝ}
    (ht : 0 ≤ t) (h : probTvDist ((P t) ∘ₘ μ₀) π ≤ ε) :
    mixingTime P π μ₀ ε ≤ t := csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, h⟩
/-- Monotonicity of `mixingTime` whenever the smaller threshold is attained at some $t \ge 0$. -/
theorem mixingTime_le_mixingTime {P : ℝ → Kernel X X} {π μ₀ : Measure X} {ε₁ ε₂ : ℝ}
    (hne : {t : ℝ | 0 ≤ t ∧ probTvDist ((P t) ∘ₘ μ₀) π ≤ ε₁}.Nonempty) (hε : ε₁ ≤ ε₂) :
    mixingTime P π μ₀ ε₂ ≤ mixingTime P π μ₀ ε₁ :=
  csInf_le_csInf ⟨0, fun _ hs ↦ hs.1⟩ hne fun _ ht ↦ ⟨ht.1, ht.2.trans hε⟩
/-- Under total-variation ergodicity, `mixingTime` is antitone on $(0, \infty)$. -/
theorem mixingTime_antitone_on {P : ℝ → Kernel X X} {π μ₀ : Measure X}
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0)) :
    AntitoneOn (mixingTime P π μ₀) (Ioi 0) := fun ε₁ hε₁ _ _ hle ↦ by
  obtain ⟨t, ht0, hlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (Iio_mem_nhds hε₁))).exists
  exact mixingTime_le_mixingTime ⟨t, ht0, hlt.le⟩ hle
/-- Mixing window width $\mathrm{w}_{\mathrm{mix}}(\varepsilon) =
\mathrm{t}_{\mathrm{mix}}(\varepsilon) - \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$. -/
noncomputable def mixingWindow (P : ℝ → Kernel X X) (π μ₀ : Measure X) (ε : ℝ) : ℝ :=
  mixingTime P π μ₀ ε - mixingTime P π μ₀ (1 - ε)
lemma mixingWindow_def (P : ℝ → Kernel X X) (π μ₀ : Measure X) (ε : ℝ) :
    mixingWindow P π μ₀ ε = mixingTime P π μ₀ ε - mixingTime P π μ₀ (1 - ε) := by rfl
@[simp, grind =] lemma mixingWindow_half (P : ℝ → Kernel X X) (π μ₀ : Measure X) :
    mixingWindow P π μ₀ 2⁻¹ = 0 := by rw [mixingWindow_def]; norm_num
/-- Window-restricted local Poincaré constant $\gamma_\varepsilon$. -/
noncomputable def restrictedPoincareConst (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (π : Measure X) (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) (ε : ℝ) : ℝ≥0∞ :=
  min (poincareConst L A π)
    (sInf ((fun t : ℝ ↦ poincareConst L A ((P t) ∘ₘ μ₀)) ''
      Icc (mixingTime P π μ₀ (1 - ε)) (mixingTime P π μ₀ ε)))
lemma restrictedPoincareConst_def (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (π : Measure X) (A : Subalgebra ℝ (X → ℝ)) (μ₀ : Measure X) (ε : ℝ) :
    restrictedPoincareConst P L π A μ₀ ε =
      min (poincareConst L A π)
        (sInf ((fun t : ℝ ↦ poincareConst L A ((P t) ∘ₘ μ₀)) ''
          Icc (mixingTime P π μ₀ (1 - ε)) (mixingTime P π μ₀ ε))) := by rfl
/-- Worst-case mixing time $\mathrm{t}_{\mathrm{mix}}^{(\star)}(\varepsilon)$ on finite $X$. -/
noncomputable def worstCaseMixingTime [Fintype X] [Nonempty X] (P : ℝ → Kernel X X)
    (π : Measure X) (ε : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ mixingTime P π (Measure.dirac x) ε)
lemma worstCaseMixingTime_def [Fintype X] [Nonempty X] (P : ℝ → Kernel X X) (π : Measure X)
    (ε : ℝ) :
    worstCaseMixingTime P π ε =
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ mixingTime P π (Measure.dirac x) ε) := by rfl
lemma mixingTime_dirac_le_worstCaseMixingTime [Fintype X] [Nonempty X] (P : ℝ → Kernel X X)
    (π : Measure X) (ε : ℝ) (x : X) :
    mixingTime P π (Measure.dirac x) ε ≤ worstCaseMixingTime P π ε :=
  Finset.le_sup' (fun y ↦ mixingTime P π (Measure.dirac y) ε) (Finset.mem_univ x)
lemma worstCaseMixingTime_le_iff [Fintype X] [Nonempty X] {P : ℝ → Kernel X X} {π : Measure X}
    {ε c : ℝ} :
    worstCaseMixingTime P π ε ≤ c ↔ ∀ x : X, mixingTime P π (Measure.dirac x) ε ≤ c := by
  rw [worstCaseMixingTime_def, Finset.sup'_le_iff]; simp
lemma worstCaseMixingTime_nonneg [Fintype X] [Nonempty X] (P : ℝ → Kernel X X) (π : Measure X)
    (ε : ℝ) : 0 ≤ worstCaseMixingTime P π ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (mixingTime_nonneg P π (Measure.dirac x₀) ε).trans
    (mixingTime_dirac_le_worstCaseMixingTime P π ε x₀)
/-- Worst-case mixing window width $\mathrm{w}_{\mathrm{mix}}^{(\star)}(\varepsilon)$. -/
noncomputable def worstCaseMixingWindow [Fintype X] [Nonempty X] (P : ℝ → Kernel X X)
    (π : Measure X) (ε : ℝ) : ℝ :=
  worstCaseMixingTime P π ε - worstCaseMixingTime P π (1 - ε)
lemma worstCaseMixingWindow_def [Fintype X] [Nonempty X] (P : ℝ → Kernel X X) (π : Measure X)
    (ε : ℝ) :
    worstCaseMixingWindow P π ε =
      worstCaseMixingTime P π ε - worstCaseMixingTime P π (1 - ε) := by
  rfl
@[simp, grind =] lemma worstCaseMixingWindow_half [Fintype X] [Nonempty X] (P : ℝ → Kernel X X)
    (π : Measure X) : worstCaseMixingWindow P π 2⁻¹ = 0 := by
  rw [worstCaseMixingWindow_def]; norm_num
/-- Any uniform bound on deterministic-start mixing windows bounds `worstCaseMixingWindow`. -/
theorem worstCaseMixingWindow_le_of_forall_mixingWindow_le [Fintype X] [Nonempty X]
    {P : ℝ → Kernel X X} {π : Measure X} {ε B : ℝ}
    (hB : ∀ x : X, mixingWindow P π (Measure.dirac x) ε ≤ B) :
    worstCaseMixingWindow P π ε ≤ B := by
  rw [worstCaseMixingWindow_def, sub_le_iff_le_add]
  refine worstCaseMixingTime_le_iff.mpr fun x ↦ ?_
  have hx := hB x; rw [mixingWindow_def] at hx
  linarith [mixingTime_dirac_le_worstCaseMixingTime P π (1 - ε) x]
end SingleProcess

section SequenceConditions
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
/-- Mixing-time ratio formulation of the cutoff phenomenon along a sequence of Markov processes. -/
def HasMixingTimeCutoff (P : ∀ n, ℝ → Kernel (X n) (X n)) (π μ₀ : ∀ n, Measure (X n)) : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n ↦ mixingTime (P n) (π n) (μ₀ n) (1 - ε) /
      mixingTime (P n) (π n) (μ₀ n) ε) atTop (𝓝 1)
lemma hasMixingTimeCutoff_def (P : ∀ n, ℝ → Kernel (X n) (X n)) (π μ₀ : ∀ n, Measure (X n)) :
    HasMixingTimeCutoff P π μ₀ =
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ mixingTime (P n) (π n) (μ₀ n) (1 - ε) /
          mixingTime (P n) (π n) (μ₀ n) ε) atTop (𝓝 1)) := by rfl
@[grind =] lemma hasMixingTimeCutoff_iff {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {π μ₀ : ∀ n, Measure (X n)} :
    HasMixingTimeCutoff P π μ₀ ↔
      ∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ mixingTime (P n) (π n) (μ₀ n) (1 - ε) /
          mixingTime (P n) (π n) (μ₀ n) ε) atTop (𝓝 1) := by exact Iff.rfl
/-- Peres' product condition: $\gamma_n \times \mathrm{t}_{\mathrm{mix}, n}(\varepsilon) \to
+\infty$ for some $\varepsilon \in (0, 1)$. -/
def HasProductCondition (P : ∀ n, ℝ → Kernel (X n) (X n))
    (L : ∀ n, (X n → ℝ) → X n → ℝ) (π : ∀ n, Measure (X n))
    (A : ∀ n, Subalgebra ℝ (X n → ℝ)) (μ₀ : ∀ n, Measure (X n)) : Prop :=
  ∃ ε ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n ↦ poincareConst (L n) (A n) (π n) *
      ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤)
lemma hasProductCondition_def (P : ∀ n, ℝ → Kernel (X n) (X n))
    (L : ∀ n, (X n → ℝ) → X n → ℝ) (π : ∀ n, Measure (X n))
    (A : ∀ n, Subalgebra ℝ (X n → ℝ)) (μ₀ : ∀ n, Measure (X n)) :
    HasProductCondition P L π A μ₀ =
      (∃ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ poincareConst (L n) (A n) (π n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤)) := by rfl
@[grind =] lemma hasProductCondition_iff {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {L : ∀ n, (X n → ℝ) → X n → ℝ} {π : ∀ n, Measure (X n)}
    {A : ∀ n, Subalgebra ℝ (X n → ℝ)} {μ₀ : ∀ n, Measure (X n)} :
    HasProductCondition P L π A μ₀ ↔
      ∃ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ poincareConst (L n) (A n) (π n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤) := by exact Iff.rfl
/-- The local product condition: $\gamma_{\star, n} \times \mathrm{t}_{\mathrm{mix}, n}(\varepsilon)
\to +\infty$ for some $\varepsilon \in (0, 1)$. -/
def HasLocalProductCondition (P : ∀ n, ℝ → Kernel (X n) (X n))
    (L : ∀ n, (X n → ℝ) → X n → ℝ) (π : ∀ n, Measure (X n))
    (A : ∀ n, Subalgebra ℝ (X n → ℝ)) (μ₀ : ∀ n, Measure (X n)) : Prop :=
  ∃ ε ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n ↦ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
      ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤)
lemma hasLocalProductCondition_def (P : ∀ n, ℝ → Kernel (X n) (X n))
    (L : ∀ n, (X n → ℝ) → X n → ℝ) (π : ∀ n, Measure (X n))
    (A : ∀ n, Subalgebra ℝ (X n → ℝ)) (μ₀ : ∀ n, Measure (X n)) :
    HasLocalProductCondition P L π A μ₀ =
      (∃ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤)) := by rfl
@[grind =] lemma hasLocalProductCondition_iff {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {L : ∀ n, (X n → ℝ) → X n → ℝ} {π : ∀ n, Measure (X n)}
    {A : ∀ n, Subalgebra ℝ (X n → ℝ)} {μ₀ : ∀ n, Measure (X n)} :
    HasLocalProductCondition P L π A μ₀ ↔
      ∃ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤) := by exact Iff.rfl
end SequenceConditions
end MixingAndProductConditions

/-! ### 5. Sub-Commutation Profile $\psi(t)$ and Bakry–Émery Curvature $\kappa$ -/

section SubCommutationAndCurvature
variable {X : Type*} [MeasurableSpace X]
/-- Semigroup-gradient sub-commutation constant $\psi(t) \in [0, \infty]$. -/
noncomputable def subCommConst (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) (t : ℝ) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∀ f ∈ A, ∀ᵐ x ∂π,
    ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
      c * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)}
lemma subCommConst_def (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) (t : ℝ) :
    subCommConst P L π A t =
      sInf {c : ℝ≥0∞ | ∀ f ∈ A, ∀ᵐ x ∂π,
        ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
          c * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)} := by rfl
/-- Greatest-lower-bound characterization of `ProbabilityTheory.subCommConst`. -/
theorem le_subCommConst_iff {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} {t : ℝ} {c : ℝ≥0∞} :
    c ≤ subCommConst P L π A t ↔
      ∀ b : ℝ≥0∞, (∀ f ∈ A, ∀ᵐ x ∂π,
        ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
          b * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)) → c ≤ b := by
  rw [subCommConst_def, le_sInf_iff]; rfl
lemma subCommConst_le_of_forall {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} {t : ℝ} {c : ℝ≥0∞}
    (hc : ∀ f ∈ A, ∀ᵐ x ∂π,
      ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
        c * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)) :
    subCommConst P L π A t ≤ c := sInf_le hc

/-- Attainment of the sub-commutation inequality $\Gamma(P_t f) \le \psi(t)\,P_t(\Gamma f)$
$\pi$-almost everywhere whenever $\psi(t) < \infty$ ($t \ge 0$). -/
theorem carreDuChamp_markovStepOp_le_subCommConst {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A) {t : ℝ}
    (ht : 0 ≤ t) (hψ : subCommConst P L π A t ≠ ⊤) {f : X → ℝ} (hf : f ∈ A) :
    ∀ᵐ x ∂π, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
      subCommConst P L π A t * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  let S : Set ℝ≥0∞ := {c : ℝ≥0∞ | ∀ g ∈ A, ∀ᵐ x ∂π,
    ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) g) x) ≤
      c * ∫⁻ y, ENNReal.ofReal (carreDuChamp L g y) ∂(P t x)}
  have hex : ∀ n : ℕ, ∃ c ∈ S, c < subCommConst P L π A t + ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦
    sInf_lt_iff.mp (ENNReal.lt_add_right hψ (ENNReal.inv_ne_zero.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)))
  choose c hcS hc_lt using hex
  have hiInf_eq : (⨅ n : ℕ, c n) = subCommConst P L π A t := by
    refine le_antisymm ?_ (le_iInf fun n ↦ sInf_le (hcS n))
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
    have htend : Tendsto (fun n : ℕ ↦ subCommConst P L π A t + ((n : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (subCommConst P L π A t + 0)) := tendsto_const_nhds.add hinv
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (iInf_le c n).trans (hc_lt n).le)
  have hae_all : ∀ᵐ x ∂π, ∀ n : ℕ,
      ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ≤
        c n * ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x) :=
    ae_all_iff.mpr fun n ↦ hcS n f hf
  have hΓ_meas : Measurable (fun y ↦ ENNReal.ofReal (carreDuChamp L f y)) :=
    (h.measurable_carreDuChamp hf).ennreal_ofReal
  have hlint_m : Measurable (fun x ↦ ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)) :=
    (show Measurable fun p : X × X ↦ ENNReal.ofReal (carreDuChamp L f p.2) from
      hΓ_meas.comp measurable_snd).lintegral_kernel_prod_right
  have hlint_lt : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x)) ∂π < ⊤ := by
    rw [← Measure.lintegral_bind (P t).aemeasurable hΓ_meas.aemeasurable, (h.invariant ht).def,
      ← ofReal_integral_eq_lintegral_ofReal (h.integrable_carreDuChamp hf)
        (h.carreDuChamp_ae_nonneg hf)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [hae_all, (ae_lt_top hlint_m hlint_lt.ne).mono fun _ hx ↦ hx.ne] with x hx hfin
  rw [← hiInf_eq, ENNReal.iInf_mul fun htop ↦ (hfin htop).elim]
  exact le_iInf hx

/-- At time $0$, `subCommConst` is at most $1$. -/
theorem subCommConst_zero_le_one {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A) :
    subCommConst P L π A 0 ≤ 1 := by
  refine subCommConst_le_of_forall fun f hf ↦ Eventually.of_forall fun x ↦ ?_
  rw [h.markovStepOp_zero_time (h.measurable_of_mem hf), h.isMarkovSemigroup.zero_eq_id,
    Kernel.id_apply, lintegral_dirac' _ (h.measurable_carreDuChamp hf).ennreal_ofReal, one_mul]

/-- At time $0$, $\psi(0) = 1$ whenever some $f \in \mathcal{A}$ has non-trivial carré du champ. -/
theorem subCommConst_zero_eq_one {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    (hne : ∃ f ∈ A, ¬ (carreDuChamp L f =ᵐ[π] 0)) :
    subCommConst P L π A 0 = 1 := by
  refine le_antisymm (subCommConst_zero_le_one h) (le_subCommConst_iff.mpr fun c hc ↦ ?_)
  by_contra hc_lt; push Not at hc_lt
  obtain ⟨f, hf, hΓ_ne⟩ := hne
  have hae := hc f hf
  rw [h.markovStepOp_zero_time (h.measurable_of_mem hf), h.isMarkovSemigroup.zero_eq_id] at hae
  refine hΓ_ne ?_
  filter_upwards [hae, h.carreDuChamp_ae_nonneg hf] with x hx hnn
  rw [Kernel.id_apply, lintegral_dirac' _ (h.measurable_carreDuChamp hf).ennreal_ofReal] at hx
  change carreDuChamp L f x = 0
  by_contra hne0
  have hpos : 0 < ENNReal.ofReal (carreDuChamp L f x) :=
    ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hne0))
  have hstrict : ENNReal.ofReal (carreDuChamp L f x) * c <
      ENNReal.ofReal (carreDuChamp L f x) * 1 :=
    ENNReal.mul_lt_mul_right hpos.ne' ENNReal.ofReal_ne_top hc_lt
  rw [mul_comm _ c, mul_one] at hstrict
  exact (hx.trans_lt hstrict).false

private lemma subCommConst_add_eq_zero_of_left {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A) {r u : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hr0 : subCommConst P L π A r = 0) :
    subCommConst P L π A (r + u) ≤ 0 := by
  refine subCommConst_le_of_forall fun f hf ↦ ?_
  have hg : markovStepOp (P u) f ∈ A := h.step_mem hu hf
  have hae_eq := h.carreDuChamp_congr_ae (h.step_mem (add_nonneg hr hu) hf) (h.step_mem hr hg)
    (h.markovStepOp_add_ae hr hu (h.measurable_of_mem hf) (h.integrable hf))
  filter_upwards [hae_eq, carreDuChamp_markovStepOp_le_subCommConst h hr (by simp [hr0]) hg]
    with x hx1 hx2
  rw [hr0, zero_mul] at hx2; rw [hx1, zero_mul]; exact hx2
/-- Semigroup submultiplicativity $\psi(t + s) \le \psi(t)\,\psi(s)$ for $t, s \ge 0$. -/
theorem subCommConst_add_le_mul {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    subCommConst P L π A (t + s) ≤ subCommConst P L π A t * subCommConst P L π A s := by
  by_cases ht0 : subCommConst P L π A t = 0
  · rw [ht0, zero_mul]; exact subCommConst_add_eq_zero_of_left h ht hs ht0
  · by_cases hs0 : subCommConst P L π A s = 0
    · rw [hs0, mul_zero, add_comm t s]; exact subCommConst_add_eq_zero_of_left h hs ht hs0
    · by_cases httop : subCommConst P L π A t = ⊤
      · rw [httop, ENNReal.top_mul hs0]; exact le_top
      · by_cases hstop : subCommConst P L π A s = ⊤
        · rw [hstop, ENNReal.mul_top ht0]; exact le_top
        · have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
          refine subCommConst_le_of_forall fun f hf ↦ ?_
          let g : X → ℝ := markovStepOp (P s) f
          have hg : g ∈ A := h.step_mem hs hf
          have hae_eq := h.carreDuChamp_congr_ae (h.step_mem (add_nonneg ht hs) hf)
            (h.step_mem ht hg)
            (h.markovStepOp_add_ae ht hs (h.measurable_of_mem hf) (h.integrable hf))
          have hae_t := carreDuChamp_markovStepOp_le_subCommConst h ht httop hg
          have hae_s := h.ae_kernel_of_ae ht
            (carreDuChamp_markovStepOp_le_subCommConst h hs hstop hf)
          have hΓ_meas : Measurable (fun z ↦ ENNReal.ofReal (carreDuChamp L f z)) :=
            (h.measurable_carreDuChamp hf).ennreal_ofReal
          have hlint_m : Measurable (fun y ↦ ∫⁻ z, ENNReal.ofReal (carreDuChamp L f z) ∂(P s y)) :=
            (show Measurable fun p : X × X ↦ ENNReal.ofReal (carreDuChamp L f p.2) from
              hΓ_meas.comp measurable_snd).lintegral_kernel_prod_right
          filter_upwards [hae_eq, hae_t, hae_s] with x hx_eq hxt hxs
          rw [hx_eq]
          calc ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) g) x)
              ≤ subCommConst P L π A t *
                  ∫⁻ y, ENNReal.ofReal (carreDuChamp L g y) ∂(P t x) := hxt
            _ ≤ subCommConst P L π A t *
                  ∫⁻ y, subCommConst P L π A s *
                    (∫⁻ z, ENNReal.ofReal (carreDuChamp L f z) ∂(P s y)) ∂(P t x) :=
                mul_le_mul_of_nonneg_left (lintegral_mono_ae hxs) zero_le
            _ = (subCommConst P L π A t * subCommConst P L π A s) *
                  ∫⁻ z, ENNReal.ofReal (carreDuChamp L f z) ∂(P (t + s) x) := by
                rw [lintegral_const_mul _ hlint_m, ← mul_assoc,
                  h.isMarkovSemigroup.comp_apply ht hs x,
                  Measure.lintegral_bind (P s).aemeasurable hΓ_meas.aemeasurable]
/-- Bakry–Émery curvature-dimension condition $\mathrm{CD}(\kappa, \infty)$. -/
def HasCurvatureBound (L : (X → ℝ) → X → ℝ) (π : Measure X) (A : Subalgebra ℝ (X → ℝ))
    (κ : ℝ) : Prop :=
  ∀ f ∈ A, ∀ᵐ x ∂π, κ * carreDuChamp L f x ≤ iterCarreDuChamp L f x
lemma hasCurvatureBound_def (L : (X → ℝ) → X → ℝ) (π : Measure X) (A : Subalgebra ℝ (X → ℝ))
    (κ : ℝ) :
    HasCurvatureBound L π A κ =
      (∀ f ∈ A, ∀ᵐ x ∂π, κ * carreDuChamp L f x ≤ iterCarreDuChamp L f x) := by rfl
@[grind =] lemma hasCurvatureBound_iff {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} {κ : ℝ} :
    HasCurvatureBound L π A κ ↔
      ∀ f ∈ A, ∀ᵐ x ∂π, κ * carreDuChamp L f x ≤ iterCarreDuChamp L f x := by exact Iff.rfl
/-- Downward monotonicity of `HasCurvatureBound` under `IsGeneratorAlgebra`. -/
lemma HasCurvatureBound.mono {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A) {κ₁ κ₂ : ℝ} (hle : κ₁ ≤ κ₂)
    (hκ₂ : HasCurvatureBound L π A κ₂) : HasCurvatureBound L π A κ₁ := fun f hf ↦ by
  filter_upwards [hκ₂ f hf, h.carreDuChamp_ae_nonneg hf] with x hx hnn
  exact (mul_le_mul_of_nonneg_right hle hnn).trans hx
/-- Bakry–Émery curvature $\kappa \in [-\infty, +\infty]$ of $(L, \pi, \mathcal{A})$. -/
noncomputable def bakryEmeryCurvature (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) : EReal :=
  sSup ((fun κ : ℝ ↦ (κ : EReal)) '' {κ : ℝ | HasCurvatureBound L π A κ})
lemma bakryEmeryCurvature_def (L : (X → ℝ) → X → ℝ) (π : Measure X)
    (A : Subalgebra ℝ (X → ℝ)) :
    bakryEmeryCurvature L π A =
      sSup ((fun κ : ℝ ↦ (κ : EReal)) '' {κ : ℝ | HasCurvatureBound L π A κ}) := by rfl
lemma coe_le_bakryEmeryCurvature {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} {κ : ℝ} (hκ : HasCurvatureBound L π A κ) :
    (κ : EReal) ≤ bakryEmeryCurvature L π A := le_sSup ⟨κ, hκ, rfl⟩
/-- Least-upper-bound characterization of `ProbabilityTheory.bakryEmeryCurvature`. -/
theorem bakryEmeryCurvature_le_iff {L : (X → ℝ) → X → ℝ} {π : Measure X}
    {A : Subalgebra ℝ (X → ℝ)} {b : EReal} :
    bakryEmeryCurvature L π A ≤ b ↔
      ∀ κ : ℝ, HasCurvatureBound L π A κ → (κ : EReal) ≤ b := by
  rw [bakryEmeryCurvature_def, sSup_le_iff]; simp
/-- Under `IsGeneratorAlgebra`, $\kappa \in \mathbb{R}$ satisfies $\mathrm{CD}(\kappa, \infty)$ if
and only if $(\kappa : \mathrm{EReal}) \le \mathrm{bakryEmeryCurvature}$. -/
theorem hasCurvatureBound_iff_coe_le_bakryEmeryCurvature {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {κ : ℝ} :
    HasCurvatureBound L π A κ ↔ (κ : EReal) ≤ bakryEmeryCurvature L π A := by
  refine ⟨coe_le_bakryEmeryCurvature, fun hle ↦ ?_⟩
  have hn : ∀ n : ℕ, HasCurvatureBound L π A (κ - ((n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hlt_real : κ - ((n : ℝ) + 1)⁻¹ < κ := sub_lt_self κ (by positivity)
    have hlt : ((κ - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) < bakryEmeryCurvature L π A :=
      (EReal.coe_lt_coe_iff.mpr hlt_real).trans_le hle
    rw [bakryEmeryCurvature_def, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨κ', hκ', rfl⟩, hlt'⟩ := hlt
    exact hκ'.mono h (EReal.coe_lt_coe_iff.mp hlt').le
  intro f hf
  filter_upwards [ae_all_iff.mpr fun n ↦ hn n f hf] with x hx
  have htend : Tendsto (fun n : ℕ ↦ (κ - ((n : ℝ) + 1)⁻¹) * carreDuChamp L f x)
      atTop (𝓝 (κ * carreDuChamp L f x)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.sub hinv).mul tendsto_const_nhds
  exact le_of_tendsto htend (Eventually.of_forall hx)
end SubCommutationAndCurvature

end Papers.arxiv_2607_05345

end
