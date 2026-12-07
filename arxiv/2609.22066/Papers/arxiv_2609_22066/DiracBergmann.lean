module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Papers.arxiv_2609_22066.JetSpaces
public import Papers.arxiv_2609_22066.FunctionalDerivative
public import Papers.arxiv_2609_22066.HamiltonianFormalism

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dirac–Bergmann Constraints and Complex Wirtinger Functional Derivatives

Formalizes smeared Dirac–Bergmann primary constraints, constraint consistency brackets, weak
equality on constraint surfaces, and the complex conjugate-Wirtinger generalized functional
derivative (via `TauCeti.conjWirtingerDeriv`) linking real 2-component Hamiltonian equations to
the complex form `i q_t = δ H / δ q^*(-x)` (Eq. (50)) in Sections 2–5
of Pazarci, Ghazanfari, and Gahramanov (`arXiv:2609.22066v1`).

## Main declarations

* `Papers.arxiv_2609_22066.smearConstraintDensity`,
  `Papers.arxiv_2609_22066.linearMomentumConstraint`,
  `Papers.arxiv_2609_22066.genFuncDerivPiNonAut_smear_linearMomentumConstraint`,
  `Papers.arxiv_2609_22066.genFuncDerivPhiNonAut_smear_linearMomentumConstraint`,
  `Papers.arxiv_2609_22066.genPoissonBracketNonAut_smear_linearMomentumConstraint`: smeared
  Dirac–Bergmann constraint derivatives and consistency Poisson brackets.
* `Papers.arxiv_2609_22066.OnConstraintSurface`, `Papers.arxiv_2609_22066.WeakEq`: primary
  constraint surface and Dirac weak equality `≈`.
* `Papers.arxiv_2609_22066.ComplexSpatialJet`, `Papers.arxiv_2609_22066.complexSpatialJetPair`,
  `Papers.arxiv_2609_22066.complexConjPartialLoc`,
  `Papers.arxiv_2609_22066.complexConjPartialRefl`,
  `Papers.arxiv_2609_22066.conjWirtingerGenFuncDeriv`,
  `Papers.arxiv_2609_22066.conjWirtingerGenFuncDeriv_eq_ofReal_genFuncDeriv`: complex
  conjugate-Wirtinger generalized functional derivative and real-pair equivalence.

## Source correspondence

Section 2 (Eq. (15)), Section 3 (line 292), Section 4 (line 448), and Section 5 (line
524) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2609_22066

/-! ### Smeared Dirac–Bergmann Constraints and Consistency Brackets -/

/-- Smeared constraint density `w(x) c(x, p)` for Lagrange multipliers or test functions. -/
def smearConstraintDensity {N n : ℕ} (w : ℝ → ℝ)
    (c : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) : ℝ :=
  w x * c x p

theorem smearConstraintDensity_def {N n : ℕ} (w : ℝ → ℝ)
    (c : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearConstraintDensity w c x p = w x * c x p := (rfl)

@[simp] theorem smearConstraintDensity_zero_weight {N n : ℕ}
    (c : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearConstraintDensity 0 c x p = 0 := by simp [smearConstraintDensity_def]

/-- Primary momentum constraint `c(x, p) = π_α(x) - g(x, φ(x), φ(-x))` linear in `π`. -/
def linearMomentumConstraint {N n : ℕ} (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) : ℝ :=
  p.1 (Fin.natAdd N α) 0 -
    g x (fun β : Fin N ↦ p.1 (Fin.castAdd N β) 0) (fun β : Fin N ↦ p.2 (Fin.castAdd N β) 0)

theorem linearMomentumConstraint_def {N n : ℕ} (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    linearMomentumConstraint α g x p =
      p.1 (Fin.natAdd N α) 0 -
        g x (fun β : Fin N ↦ p.1 (Fin.castAdd N β) 0)
          (fun β : Fin N ↦ p.2 (Fin.castAdd N β) 0) := (rfl)

private def evalPhiPairCLM (N n : ℕ) :
    (SpatialJet (N + N) n × SpatialJet (N + N) n) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) where
  toFun p := (fun β ↦ p.1 (Fin.castAdd N β) 0, fun β ↦ p.2 (Fin.castAdd N β) 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private lemma smear_linearMomentumConstraint_fderiv {N n : ℕ} (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g x)) (φ x, φ (-x))) (y : ℝ) :
    DifferentiableAt ℝ (smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y)
      (spatialJetPair (N + N) n (packPhase φ π) y) ∧
    (∀ v₁ v₂ : SpatialJet (N + N) n,
      fderiv ℝ (smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y)
        (spatialJetPair (N + N) n (packPhase φ π) y) (v₁, v₂) =
        w y * (v₁ (Fin.natAdd N α) 0 -
          fderiv ℝ (Function.uncurry (g y)) (φ y, φ (-y))
            (fun β ↦ v₁ (Fin.castAdd N β) 0, fun β ↦ v₂ (Fin.castAdd N β) 0))) := by
  have hjet : evalPhiPairCLM N n (spatialJetPair (N + N) n (packPhase φ π) y) = (φ y, φ (-y)) := by
    ext γ <;> simp [evalPhiPairCLM]
  have hg1 : HasFDerivAt
      (Function.uncurry (g y) ∘ ⇑(evalPhiPairCLM N n))
      ((fderiv ℝ (Function.uncurry (g y)) (φ y, φ (-y))).comp (evalPhiPairCLM N n))
      (spatialJetPair (N + N) n (packPhase φ π) y) := by
    have h0 := (hg y).hasFDerivAt
    rw [← hjet] at h0
    have h1 := h0.comp (spatialJetPair (N + N) n (packPhase φ π) y) (evalPhiPairCLM N n).hasFDerivAt
    rwa [hjet] at h1
  have hsub : HasFDerivAt
      (⇑(evalJetCoordCLM (N + N) n (Fin.natAdd N α)) -
        (Function.uncurry (g y) ∘ ⇑(evalPhiPairCLM N n)))
      (evalJetCoordCLM (N + N) n (Fin.natAdd N α) -
        (fderiv ℝ (Function.uncurry (g y)) (φ y, φ (-y))).comp (evalPhiPairCLM N n))
      (spatialJetPair (N + N) n (packPhase φ π) y) :=
    (evalJetCoordCLM (N + N) n (Fin.natAdd N α)).hasFDerivAt.sub hg1
  have hfn :
      w y • (⇑(evalJetCoordCLM (N + N) n (Fin.natAdd N α)) -
        (Function.uncurry (g y) ∘ ⇑(evalPhiPairCLM N n))) =
        smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y := by
    ext p; simp [smearConstraintDensity_def, linearMomentumConstraint_def, evalPhiPairCLM]
  have hfd : HasFDerivAt (smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y)
      (w y • (evalJetCoordCLM (N + N) n (Fin.natAdd N α) -
        (fderiv ℝ (Function.uncurry (g y)) (φ y, φ (-y))).comp (evalPhiPairCLM N n)))
      (spatialJetPair (N + N) n (packPhase φ π) y) :=
    hfn ▸ hsub.const_smul (w y)
  refine ⟨hfd.differentiableAt, fun v₁ v₂ ↦ ?_⟩
  rw [hfd.fderiv]
  simp [evalPhiPairCLM]

private lemma smear_linearMomentumConstraint_partials {N n : ℕ} (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g x)) (φ x, φ (-x)))
    (y : ℝ) (γ : Fin (N + N)) (k : Fin (n + 1)) (hk : k ≠ 0) :
    spatialPartialLoc (smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y)
      (spatialJetPair (N + N) n (packPhase φ π) y) γ k = 0 ∧
    spatialPartialRefl (smearConstraintDensity w (linearMomentumConstraint (n := n) α g) y)
      (spatialJetPair (N + N) n (packPhase φ π) y) γ k = 0 := by
  have h := (smear_linearMomentumConstraint_fderiv (n := n) α g w φ π hg y).2
  have hv_all : ∀ δ₁ δ₂ : Fin (N + N),
      (Pi.single δ₁ (Pi.single k (1 : ℝ)) : SpatialJet (N + N) n) δ₂ 0 = 0 := fun δ₁ δ₂ ↦ by
    by_cases hδ : δ₂ = δ₁
    · subst hδ; simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · rw [Pi.single_eq_of_ne hδ]; rfl
  have h0pair : (fun β : Fin N ↦ (Pi.single γ (Pi.single k (1 : ℝ)) : SpatialJet (N + N) n)
      (Fin.castAdd N β) 0) = 0 := funext fun β ↦ hv_all γ (Fin.castAdd N β)
  have h00 : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) = (0 : (Fin N → ℝ) × (Fin N → ℝ)) := rfl
  refine ⟨?_, ?_⟩
  · rw [spatialPartialLoc_def, h, hv_all γ (Fin.natAdd N α), h0pair]
    simp only [Pi.zero_apply, ← Pi.zero_def, h00, map_zero, sub_self, mul_zero]
  · rw [spatialPartialRefl_def, h, h0pair]
    simp only [Pi.zero_apply, ← Pi.zero_def, h00, map_zero, sub_self, mul_zero]

/-- Momentum functional derivative of `w(x) (π_α(x) - g(x, φ(x), φ(-x)))`. -/
theorem genFuncDerivPiNonAut_smear_linearMomentumConstraint {N : ℕ} (n : ℕ) (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g x)) (φ x, φ (-x)))
    (x : ℝ) (β : Fin N) :
    genFuncDerivPiNonAut (n := n)
        (smearConstraintDensity w (linearMomentumConstraint α g)) φ π x β =
      if β = α then w x else 0 := by
  rw [genFuncDerivPiNonAut_def,
    genFuncDerivNonAut_orderZero _ (packPhase φ π) x (Fin.natAdd N β)
      (fun y k hk ↦ smear_linearMomentumConstraint_partials α g w φ π hg y _ k hk),
    spatialPartialLoc_def, spatialPartialRefl_def,
    (smear_linearMomentumConstraint_fderiv (n := n) α g w φ π hg x).2,
    (smear_linearMomentumConstraint_fderiv (n := n) α g w φ π hg (-x)).2]
  have hp0 : (fun δ : Fin N ↦ (Pi.single (Fin.natAdd N β)
      (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) : SpatialJet (N + N) n) (Fin.castAdd N δ) 0) = 0 :=
    funext fun δ ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]; rfl
  have h00 : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) = (0 : (Fin N → ℝ) × (Fin N → ℝ)) := rfl
  rw [hp0]
  simp only [Pi.zero_apply, ← Pi.zero_def, h00, map_zero, sub_zero, sub_self, mul_zero, add_zero]
  by_cases hβα : β = α
  · subst hβα; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβα,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]; simp

/-- Field functional derivative of `w(x) (π_α(x) - g(x, φ(x), φ(-x)))`. -/
theorem genFuncDerivPhiNonAut_smear_linearMomentumConstraint {N : ℕ} (n : ℕ) (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g x)) (φ x, φ (-x)))
    (x : ℝ) (β : Fin N) :
    genFuncDerivPhiNonAut (n := n)
        (smearConstraintDensity w (linearMomentumConstraint α g)) φ π x β =
      -(w x * fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (Pi.single β 1, 0) +
        w (-x) * fderiv ℝ (Function.uncurry (g (-x))) (φ (-x), φ x) (0, Pi.single β 1)) := by
  classical
  rw [genFuncDerivPhiNonAut_def,
    genFuncDerivNonAut_orderZero _ (packPhase φ π) x (Fin.castAdd N β)
      (fun y k hk ↦ smear_linearMomentumConstraint_partials α g w φ π hg y _ k hk),
    spatialPartialLoc_def, spatialPartialRefl_def,
    (smear_linearMomentumConstraint_fderiv (n := n) α g w φ π hg x).2,
    (smear_linearMomentumConstraint_fderiv (n := n) α g w φ π hg (-x)).2]
  have hπ0 : (Pi.single (Fin.castAdd N β) (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) :
      SpatialJet (N + N) n) (Fin.natAdd N α) 0 = 0 := by
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]; rfl
  have hφ1 : (fun δ : Fin N ↦ (Pi.single (Fin.castAdd N β)
      (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) : SpatialJet (N + N) n) (Fin.castAdd N δ) 0) =
      Pi.single β 1 := by
    ext δ; simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]; split_ifs <;> simp
  have hneg : (φ (-x), φ (-(-x))) = (φ (-x), φ x) := by rw [neg_neg]
  rw [hπ0, hφ1, hneg]; simp only [Pi.zero_apply, ← Pi.zero_def, zero_sub]; ring

private lemma genFuncDerivNonAut_orderZero_add {M n : ℕ}
    {F₁ F₂ : ℝ → SpatialJet M n × SpatialJet M n → ℝ} {ψ : ℝ → Fin M → ℝ}
    (hd₁ : ∀ y : ℝ, DifferentiableAt ℝ (F₁ y) (spatialJetPair M n ψ y))
    (hd₂ : ∀ y : ℝ, DifferentiableAt ℝ (F₂ y) (spatialJetPair M n ψ y))
    (hz₁ : ∀ (y : ℝ) (γ : Fin M) (k : Fin (n + 1)), k ≠ 0 →
      spatialPartialLoc (F₁ y) (spatialJetPair M n ψ y) γ k = 0 ∧
      spatialPartialRefl (F₁ y) (spatialJetPair M n ψ y) γ k = 0)
    (hz₂ : ∀ (y : ℝ) (γ : Fin M) (k : Fin (n + 1)), k ≠ 0 →
      spatialPartialLoc (F₂ y) (spatialJetPair M n ψ y) γ k = 0 ∧
      spatialPartialRefl (F₂ y) (spatialJetPair M n ψ y) γ k = 0)
    (x : ℝ) (γ : Fin M) :
    genFuncDerivNonAut (fun y p ↦ F₁ y p + F₂ y p) ψ x γ =
      genFuncDerivNonAut F₁ ψ x γ + genFuncDerivNonAut F₂ ψ x γ := by
  have hpt : ∀ (y : ℝ) (v : SpatialJet M n × SpatialJet M n),
      fderiv ℝ (fun p ↦ F₁ y p + F₂ y p) (spatialJetPair M n ψ y) v =
        fderiv ℝ (F₁ y) (spatialJetPair M n ψ y) v +
          fderiv ℝ (F₂ y) (spatialJetPair M n ψ y) v := fun y v ↦ by
    change fderiv ℝ (F₁ y + F₂ y) _ v = _
    rw [fderiv_add (hd₁ y) (hd₂ y)]; rfl
  rw [genFuncDerivNonAut_orderZero _ ψ x γ (fun y k hk ↦ ⟨by
        rw [spatialPartialLoc_def, hpt, ← spatialPartialLoc_def, ← spatialPartialLoc_def,
          (hz₁ y γ k hk).1, (hz₂ y γ k hk).1, add_zero],
      by
        rw [spatialPartialRefl_def, hpt, ← spatialPartialRefl_def, ← spatialPartialRefl_def,
          (hz₁ y γ k hk).2, (hz₂ y γ k hk).2, add_zero]⟩),
    genFuncDerivNonAut_orderZero F₁ ψ x γ (fun y k hk ↦ hz₁ y γ k hk),
    genFuncDerivNonAut_orderZero F₂ ψ x γ (fun y k hk ↦ hz₂ y γ k hk)]
  simp only [spatialPartialLoc_def, spatialPartialRefl_def, hpt]; ring

theorem genFuncDerivPiNonAut_two_linearMomentumConstraints {N : ℕ} (n : ℕ) (α₁ α₂ : Fin N)
    (g₁ g₂ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w₁ w₂ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg₁ : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g₁ x)) (φ x, φ (-x)))
    (hg₂ : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g₂ x)) (φ x, φ (-x)))
    (x : ℝ) (β : Fin N) :
    genFuncDerivPiNonAut (n := n)
        (fun y p ↦ smearConstraintDensity w₁ (linearMomentumConstraint α₁ g₁) y p +
          smearConstraintDensity w₂ (linearMomentumConstraint α₂ g₂) y p) φ π x β =
      (if β = α₁ then w₁ x else 0) + (if β = α₂ then w₂ x else 0) := by
  rw [genFuncDerivPiNonAut_def,
    genFuncDerivNonAut_orderZero_add
      (fun y ↦ (smear_linearMomentumConstraint_fderiv α₁ g₁ w₁ φ π hg₁ y).1)
      (fun y ↦ (smear_linearMomentumConstraint_fderiv α₂ g₂ w₂ φ π hg₂ y).1)
      (fun y γ k hk ↦ smear_linearMomentumConstraint_partials α₁ g₁ w₁ φ π hg₁ y γ k hk)
      (fun y γ k hk ↦ smear_linearMomentumConstraint_partials α₂ g₂ w₂ φ π hg₂ y γ k hk),
    ← genFuncDerivPiNonAut_def, ← genFuncDerivPiNonAut_def,
    genFuncDerivPiNonAut_smear_linearMomentumConstraint n α₁ g₁ w₁ φ π hg₁ x β,
    genFuncDerivPiNonAut_smear_linearMomentumConstraint n α₂ g₂ w₂ φ π hg₂ x β]

theorem genFuncDerivPhiNonAut_two_linearMomentumConstraints {N : ℕ} (n : ℕ) (α₁ α₂ : Fin N)
    (g₁ g₂ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (w₁ w₂ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hg₁ : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g₁ x)) (φ x, φ (-x)))
    (hg₂ : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g₂ x)) (φ x, φ (-x)))
    (x : ℝ) (β : Fin N) :
    genFuncDerivPhiNonAut (n := n)
        (fun y p ↦ smearConstraintDensity w₁ (linearMomentumConstraint α₁ g₁) y p +
          smearConstraintDensity w₂ (linearMomentumConstraint α₂ g₂) y p) φ π x β =
      genFuncDerivPhiNonAut (n := n)
        (smearConstraintDensity w₁ (linearMomentumConstraint α₁ g₁)) φ π x β +
      genFuncDerivPhiNonAut (n := n)
        (smearConstraintDensity w₂ (linearMomentumConstraint α₂ g₂)) φ π x β := by
  rw [genFuncDerivPhiNonAut_def,
    genFuncDerivNonAut_orderZero_add
      (fun y ↦ (smear_linearMomentumConstraint_fderiv α₁ g₁ w₁ φ π hg₁ y).1)
      (fun y ↦ (smear_linearMomentumConstraint_fderiv α₂ g₂ w₂ φ π hg₂ y).1)
      (fun y γ k hk ↦ smear_linearMomentumConstraint_partials α₁ g₁ w₁ φ π hg₁ y γ k hk)
      (fun y γ k hk ↦ smear_linearMomentumConstraint_partials α₂ g₂ w₂ φ π hg₂ y γ k hk),
    ← genFuncDerivPhiNonAut_def, ← genFuncDerivPhiNonAut_def]

/-- Smeared Poisson bracket `{∫ η c, H}` for a linear-in-`π` primary constraint
`c(x, p) = π_α(x) - g(x, φ(x), φ(-x))` against any Hamiltonian density `H`. -/
theorem genPoissonBracketNonAut_smear_linearMomentumConstraint {N : ℕ} (n : ℕ) (α : Fin N)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (η : ℝ → ℝ)
    (H : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hg_diff : ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry (g x)) (φ x, φ (-x)))
    (hg_cont : ∀ β : Fin N,
      Continuous (fun x : ℝ ↦ fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (Pi.single β 1, 0)) ∧
      Continuous (fun x : ℝ ↦ fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (0, Pi.single β 1)))
    (hH_cont : ∀ β : Fin N,
      Continuous (fun x : ℝ ↦ genFuncDerivPhiNonAut H φ π x β) ∧
      Continuous (fun x : ℝ ↦ genFuncDerivPiNonAut H φ π x β)) :
    genPoissonBracketNonAut (n := n)
        (smearConstraintDensity η (linearMomentumConstraint α g)) H φ π =
      ∫ x : ℝ, η x * (-(genFuncDerivPhiNonAut H φ π x α) -
        ∑ β : Fin N,
          (fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (Pi.single β 1, 0) *
            genFuncDerivPiNonAut H φ π x β +
           fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (0, Pi.single β 1) *
            genFuncDerivPiNonAut H φ π (-x) β)) := by
  classical
  let D₁ : Fin N → ℝ → ℝ := fun β x ↦
    fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (Pi.single β 1, 0)
  let D₂ : Fin N → ℝ → ℝ := fun β x ↦
    fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) (0, Pi.single β 1)
  have h1_int : ∀ β : Fin N, Integrable (fun x : ℝ ↦
      η x * (D₁ β x * genFuncDerivPiNonAut H φ π x β)) := fun β ↦
    (hη_cont.mul ((hg_cont β).1.mul (hH_cont β).2)).integrable_of_hasCompactSupport
      hη_supp.mul_right
  have h2_refl_int : ∀ β : Fin N, Integrable (fun x : ℝ ↦
      η (-x) * (D₂ β (-x) * genFuncDerivPiNonAut H φ π x β)) := fun β ↦
    ((hη_cont.comp continuous_neg).mul
      (((hg_cont β).2.comp continuous_neg).mul (hH_cont β).2)).integrable_of_hasCompactSupport
      (hη_supp.comp_homeomorph (Homeomorph.neg ℝ)).mul_right
  have h2_int : ∀ β : Fin N, Integrable (fun x : ℝ ↦
      η x * (D₂ β x * genFuncDerivPiNonAut H φ π (-x) β)) := fun β ↦
    (hη_cont.mul ((hg_cont β).2.mul ((hH_cont β).2.comp continuous_neg)))
      |>.integrable_of_hasCompactSupport hη_supp.mul_right
  have h3_int : Integrable (fun x : ℝ ↦ η x * genFuncDerivPhiNonAut H φ π x α) :=
    (hη_cont.mul (hH_cont α).1).integrable_of_hasCompactSupport hη_supp.mul_right
  have hrefl_swap : ∀ β : Fin N,
      (∫ x : ℝ, η (-x) * (D₂ β (-x) * genFuncDerivPiNonAut H φ π x β)) =
        ∫ x : ℝ, η x * (D₂ β x * genFuncDerivPiNonAut H φ π (-x) β) := fun β ↦ by
    simpa [mul_assoc] using (integral_mul_comp_neg_eq (fun x : ℝ ↦ η x * D₂ β x)
      (fun x : ℝ ↦ genFuncDerivPiNonAut H φ π x β)).symm
  have hsum_int : ∀ β : Fin N, Integrable (fun x : ℝ ↦
      η x * (D₁ β x * genFuncDerivPiNonAut H φ π x β) +
        η x * (D₂ β x * genFuncDerivPiNonAut H φ π (-x) β)) := fun β ↦ (h1_int β).add (h2_int β)
  have hneg_int : Integrable (fun x : ℝ ↦ -∑ β : Fin N,
      (η x * (D₁ β x * genFuncDerivPiNonAut H φ π x β) +
        η x * (D₂ β x * genFuncDerivPiNonAut H φ π (-x) β))) :=
    (integrable_finsetSum Finset.univ (fun β _ ↦ hsum_int β)).neg
  rw [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]
  have hterm : ∀ β : Fin N, (∫ x : ℝ,
      (genFuncDerivPhiNonAut (n := n)
        (smearConstraintDensity η (linearMomentumConstraint α g)) φ π x β *
          genFuncDerivPiNonAut H φ π x β -
       genFuncDerivPiNonAut (n := n)
        (smearConstraintDensity η (linearMomentumConstraint α g)) φ π x β *
          genFuncDerivPhiNonAut H φ π x β)) =
      -(∫ x : ℝ, η x * (D₁ β x * genFuncDerivPiNonAut H φ π x β) +
        η x * (D₂ β x * genFuncDerivPiNonAut H φ π (-x) β)) -
      if β = α then ∫ x : ℝ, η x * genFuncDerivPhiNonAut H φ π x α else 0 := fun β ↦ by
    have heq : (fun x : ℝ ↦ genFuncDerivPhiNonAut (n := n)
        (smearConstraintDensity η (linearMomentumConstraint α g)) φ π x β *
          genFuncDerivPiNonAut H φ π x β) =
        fun x ↦ -(η x * (D₁ β x * genFuncDerivPiNonAut H φ π x β) +
          η (-x) * (D₂ β (-x) * genFuncDerivPiNonAut H φ π x β)) := funext fun x ↦ by
      rw [genFuncDerivPhiNonAut_smear_linearMomentumConstraint n α g η φ π hg_diff x β]
      dsimp only [D₁, D₂]; simp only [neg_neg]; ring
    have hπ_i : Integrable (fun x : ℝ ↦
        genFuncDerivPiNonAut (n := n)
          (smearConstraintDensity η (linearMomentumConstraint α g)) φ π x β *
            genFuncDerivPhiNonAut H φ π x β) := by
      simp_rw [genFuncDerivPiNonAut_smear_linearMomentumConstraint n α g η φ π hg_diff]
      rcases eq_or_ne β α with rfl | hβα
      · simpa using h3_int
      · simp [hβα]
    rw [integral_sub (by rw [heq]; exact ((h1_int β).add (h2_refl_int β)).neg) hπ_i,
      heq, integral_neg, integral_add (h1_int β) (h2_refl_int β), hrefl_swap β,
      ← integral_add (h1_int β) (h2_int β)]
    congr 1
    simp_rw [genFuncDerivPiNonAut_smear_linearMomentumConstraint n α g η φ π hg_diff]
    rcases eq_or_ne β α with rfl | hβα
    · simp
    · simp [hβα]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ α) h),
    Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun β _ ↦ hsum_int β),
    ← integral_neg, ← integral_sub hneg_int h3_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [D₁, D₂]; simp only [mul_sub, mul_add, Finset.mul_sum]; ring

/-- Predicate asserting that `(φ, π)` lies on the primary constraint surface `c_i(x) = 0`. -/
def OnConstraintSurface {N n M : ℕ}
    (c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) : Prop :=
  ∀ (i : Fin M) (x : ℝ), c i x (spatialJetPair (N + N) n (packPhase φ π) x) = 0

/-- Dirac weak equality `F ≈ G` on the primary constraint surface `OnConstraintSurface c`. -/
def WeakEq {N n M : ℕ}
    (c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (F G : (ℝ → Fin N → ℝ) → (ℝ → Fin N → ℝ) → ℝ) : Prop :=
  ∀ φ π : ℝ → Fin N → ℝ, OnConstraintSurface c φ π → F φ π = G φ π

theorem onConstraintSurface_def {N n M : ℕ}
    (c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) :
    OnConstraintSurface c φ π ↔
      ∀ (i : Fin M) (x : ℝ), c i x (spatialJetPair (N + N) n (packPhase φ π) x) = 0 := Iff.rfl
theorem weakEq_def {N n M : ℕ}
    (c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (F G : (ℝ → Fin N → ℝ) → (ℝ → Fin N → ℝ) → ℝ) :
    WeakEq c F G ↔ ∀ φ π : ℝ → Fin N → ℝ, OnConstraintSurface c φ π → F φ π = G φ π := Iff.rfl

@[simp] theorem onConstraintSurface_zero {N n M : ℕ} (φ π : ℝ → Fin N → ℝ) :
    OnConstraintSurface (0 : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
      φ π := fun _ _ ↦ rfl

theorem WeakEq.refl {N n M : ℕ}
    (c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (F : (ℝ → Fin N → ℝ) → (ℝ → Fin N → ℝ) → ℝ) : WeakEq c F F := fun _ _ _ ↦ rfl
theorem WeakEq.symm {N n M : ℕ}
    {c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ}
    {F G : (ℝ → Fin N → ℝ) → (ℝ → Fin N → ℝ) → ℝ} (h : WeakEq c F G) : WeakEq c G F :=
  fun φ π hc ↦ (h φ π hc).symm
theorem WeakEq.trans {N n M : ℕ}
    {c : Fin M → ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ}
    {F G H : (ℝ → Fin N → ℝ) → (ℝ → Fin N → ℝ) → ℝ}
    (h₁ : WeakEq c F G) (h₂ : WeakEq c G H) : WeakEq c F H :=
  fun φ π hc ↦ (h₁ φ π hc).trans (h₂ φ π hc)

/-! ### Complex Wirtinger Generalized Functional Derivatives -/

/-- `n`-th order spatial jet fiber `Fin (n + 1) → ℂ` for a single complex field `q : ℝ → ℂ`. -/
abbrev ComplexSpatialJet (n : ℕ) := Fin (n + 1) → ℂ

/-- Local spatial `n`-jet `(q_{kx}(x))_{k=0}^n` of `q : ℝ → ℂ`. -/
def complexSpatialJet (n : ℕ) (q : ℝ → ℂ) (x : ℝ) : ComplexSpatialJet n :=
  fun k : Fin (n + 1) ↦ iteratedDeriv k q x

/-- Combined local and reflected complex spatial `n`-jet pair `(j^n q(x), j^n q(-x))`. -/
def complexSpatialJetPair (n : ℕ) (q : ℝ → ℂ) (x : ℝ) :
    ComplexSpatialJet n × ComplexSpatialJet n :=
  (complexSpatialJet n q x, complexSpatialJet n q (-x))

/-- Continuous `ℝ`-linear map flattening a complex spatial jet `j^n q` to a real 2-component jet
`(j^n (Re q), j^n (Im q)) : SpatialJet 2 n`. -/
def complexJetToRealCLM (n : ℕ) : ComplexSpatialJet n →L[ℝ] SpatialJet 2 n where
  toFun z α k := if α = 0 then (z k).re else (z k).im
  map_add' z w := by ext α k; fin_cases α <;> simp
  map_smul' c z := by ext α k; fin_cases α <;> simp
  cont := by
    refine continuous_pi fun α ↦ continuous_pi fun k ↦ ?_
    fin_cases α
    · exact Complex.continuous_re.comp (continuous_apply k)
    · exact Complex.continuous_im.comp (continuous_apply k)

/-- Conjugate Wirtinger local partial derivative `∂F / ∂q^*_{kx}(x)` via
`TauCeti.conjWirtingerDeriv`. -/
def complexConjPartialLoc {n : ℕ} (F : ComplexSpatialJet n × ComplexSpatialJet n → ℂ)
    (p : ComplexSpatialJet n × ComplexSpatialJet n) (k : Fin (n + 1)) : ℂ :=
  TauCeti.conjWirtingerDeriv F p (Pi.single k 1, 0)

/-- Conjugate Wirtinger reflected partial derivative `∂F / ∂q^*_{kx}(-x)` via
`TauCeti.conjWirtingerDeriv`. -/
def complexConjPartialRefl {n : ℕ} (F : ComplexSpatialJet n × ComplexSpatialJet n → ℂ)
    (p : ComplexSpatialJet n × ComplexSpatialJet n) (k : Fin (n + 1)) : ℂ :=
  TauCeti.conjWirtingerDeriv F p (0, Pi.single k 1)

/-- Complex conjugate-Wirtinger generalized functional derivative `δF[q]/δq^*(x)`. -/
def conjWirtingerGenFuncDeriv {n : ℕ} (F : ComplexSpatialJet n × ComplexSpatialJet n → ℂ)
    (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∑ k : Fin (n + 1), (-1 : ℂ) ^ (k : ℕ) *
    iteratedDeriv k (fun y ↦ complexConjPartialLoc F (complexSpatialJetPair n q y) k) x) +
  (∑ k : Fin (n + 1),
    iteratedDeriv k (fun y ↦ complexConjPartialRefl F (complexSpatialJetPair n q y) k) (-x))

/-- Real two-component field `(Re q, Im q) : ℝ → Fin 2 → ℝ` of `q : ℝ → ℂ`. -/
def complexFieldToRealPair (q : ℝ → ℂ) (x : ℝ) : Fin 2 → ℝ := ![(q x).re, (q x).im]

@[simp] theorem complexFieldToRealPair_zero (q : ℝ → ℂ) (x : ℝ) :
    complexFieldToRealPair q x 0 = (q x).re := by simp [complexFieldToRealPair]
@[simp] theorem complexFieldToRealPair_one (q : ℝ → ℂ) (x : ℝ) :
    complexFieldToRealPair q x 1 = (q x).im := by simp [complexFieldToRealPair]

/-- Combined real 2-component jet-pair flattening map
`ComplexSpatialJet n × ComplexSpatialJet n →L[ℝ] SpatialJet 2 n × SpatialJet 2 n`. -/
def complexJetPairToRealCLM (n : ℕ) :
    (ComplexSpatialJet n × ComplexSpatialJet n) →L[ℝ] (SpatialJet 2 n × SpatialJet 2 n) :=
  (complexJetToRealCLM n).prodMap (complexJetToRealCLM n)

private lemma complexJetToRealCLM_single (n : ℕ) (k : Fin (n + 1)) :
    complexJetToRealCLM n (Pi.single k (1 : ℂ)) = Pi.single 0 (Pi.single k (1 : ℝ)) := by
  classical
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext α j
  fin_cases α
  · by_cases hjk : j = k <;> simp [complexJetToRealCLM, hjk]
  · by_cases hjk : j = k <;> simp [complexJetToRealCLM, hjk, h10]

private lemma complexJetToRealCLM_I_smul_single (n : ℕ) (k : Fin (n + 1)) :
    complexJetToRealCLM n (Complex.I • Pi.single k (1 : ℂ)) =
      Pi.single 1 (Pi.single k (1 : ℝ)) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext α j
  fin_cases α
  · by_cases hjk : j = k <;> simp [complexJetToRealCLM, hjk, h01]
  · by_cases hjk : j = k <;> simp [complexJetToRealCLM, hjk, h10]

private lemma iteratedDeriv_complex_re_im {m : ℕ} {q : ℝ → ℂ} (hq : ContDiff ℝ m q)
    {k : ℕ} (hk : k ≤ m) (x : ℝ) :
    (iteratedDeriv k q x).re = iteratedDeriv k (fun y ↦ (q y).re) x ∧
    (iteratedDeriv k q x).im = iteratedDeriv k (fun y ↦ (q y).im) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    have hq_k1 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) q :=
      hq.of_le (Nat.cast_le.mpr hk)
    have hd : ∀ z : ℝ, DifferentiableAt ℝ (iteratedDeriv k q) z := fun z ↦
      (hq_k1.differentiable_iteratedDeriv k (by norm_cast; omega)).differentiableAt
    have hre : (fun y ↦ (iteratedDeriv k q y).re) = iteratedDeriv k (fun y ↦ (q y).re) :=
      funext fun y ↦ (ih hk_le y).1
    have him : (fun y ↦ (iteratedDeriv k q y).im) = iteratedDeriv k (fun y ↦ (q y).im) :=
      funext fun y ↦ (ih hk_le y).2
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ← hre, ← him]
    have h1 : HasDerivAt (fun y ↦ (iteratedDeriv k q y).re) (deriv (iteratedDeriv k q) x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ (iteratedDeriv k q y).im) (deriv (iteratedDeriv k q) x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
    exact ⟨h1.deriv.symm, h2.deriv.symm⟩

/-- For a `C^n` complex field `q`, flattening `complexSpatialJetPair n q x` produces
`spatialJetPair 2 n (complexFieldToRealPair q) x`. -/
theorem complexJetPairToRealCLM_complexSpatialJetPair {n : ℕ} {q : ℝ → ℂ}
    (hq : ContDiff ℝ n q) (x : ℝ) :
    complexJetPairToRealCLM n (complexSpatialJetPair n q x) =
      spatialJetPair 2 n (complexFieldToRealPair q) x := by
  ext α k
  · fin_cases α
    · simpa [complexJetPairToRealCLM, complexJetToRealCLM, complexSpatialJetPair,
        complexSpatialJet, spatialIterDeriv_def, complexFieldToRealPair] using
        (iteratedDeriv_complex_re_im hq (Nat.lt_succ_iff.mp k.2) x).1
    · simpa [complexJetPairToRealCLM, complexJetToRealCLM, complexSpatialJetPair,
        complexSpatialJet, spatialIterDeriv_def, complexFieldToRealPair] using
        (iteratedDeriv_complex_re_im hq (Nat.lt_succ_iff.mp k.2) x).2
  · fin_cases α
    · simpa [complexJetPairToRealCLM, complexJetToRealCLM, complexSpatialJetPair,
        complexSpatialJet, spatialIterDeriv_def, complexFieldToRealPair] using
        (iteratedDeriv_complex_re_im hq (Nat.lt_succ_iff.mp k.2) (-x)).1
    · simpa [complexJetPairToRealCLM, complexJetToRealCLM, complexSpatialJetPair,
        complexSpatialJet, spatialIterDeriv_def, complexFieldToRealPair] using
        (iteratedDeriv_complex_re_im hq (Nat.lt_succ_iff.mp k.2) (-x)).2

/-- `complexConjPartialLoc` of a real-valued complex-jet functional equals
`1/2 * (∂F_R/∂φ_{kx}(x) + i ∂F_R/∂ψ_{kx}(x))`. -/
theorem complexConjPartialLoc_eq_ofReal {n : ℕ}
    {FC : ComplexSpatialJet n × ComplexSpatialJet n → ℂ}
    {FR : SpatialJet 2 n × SpatialJet 2 n → ℝ}
    (hEq : ∀ p, FC p = (FR (complexJetPairToRealCLM n p) : ℂ))
    {p : ComplexSpatialJet n × ComplexSpatialJet n}
    (hFR : DifferentiableAt ℝ FR (complexJetPairToRealCLM n p)) (k : Fin (n + 1)) :
    complexConjPartialLoc FC p k =
      (1 / 2 : ℂ) * ((spatialPartialLoc FR (complexJetPairToRealCLM n p) 0 k : ℂ) +
        Complex.I * (spatialPartialLoc FR (complexJetPairToRealCLM n p) 1 k : ℂ)) := by
  have hFC_fun : FC = Complex.ofRealCLM ∘ (FR ∘ complexJetPairToRealCLM n) := funext hEq
  have hfd : HasFDerivAt FC
      (Complex.ofRealCLM.comp ((fderiv ℝ FR (complexJetPairToRealCLM n p)).comp
        (complexJetPairToRealCLM n))) p := by
    rw [hFC_fun]
    exact Complex.ofRealCLM.hasFDerivAt.comp p
      (hFR.hasFDerivAt.comp p (complexJetPairToRealCLM n).hasFDerivAt)
  rw [complexConjPartialLoc, TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  have h1 : complexJetPairToRealCLM n (Pi.single k (1 : ℂ), 0) =
      (Pi.single 0 (Pi.single k (1 : ℝ)), 0) := by
    ext α j
    · simp [complexJetPairToRealCLM, complexJetToRealCLM_single]
    · simp [complexJetPairToRealCLM]
  have h2 : complexJetPairToRealCLM n (Complex.I • (Pi.single k (1 : ℂ), 0)) =
      (Pi.single 1 (Pi.single k (1 : ℝ)), 0) := by
    ext α j
    · simp [complexJetPairToRealCLM, complexJetToRealCLM_I_smul_single]
    · simp [complexJetPairToRealCLM]
  rw [h1, h2, ← spatialPartialLoc_def, ← spatialPartialLoc_def]
  ring

/-- `complexConjPartialRefl` of a real-valued complex-jet functional equals
`1/2 * (∂F_R/∂φ_{kx}(-x) + i ∂F_R/∂ψ_{kx}(-x))`. -/
theorem complexConjPartialRefl_eq_ofReal {n : ℕ}
    {FC : ComplexSpatialJet n × ComplexSpatialJet n → ℂ}
    {FR : SpatialJet 2 n × SpatialJet 2 n → ℝ}
    (hEq : ∀ p, FC p = (FR (complexJetPairToRealCLM n p) : ℂ))
    {p : ComplexSpatialJet n × ComplexSpatialJet n}
    (hFR : DifferentiableAt ℝ FR (complexJetPairToRealCLM n p)) (k : Fin (n + 1)) :
    complexConjPartialRefl FC p k =
      (1 / 2 : ℂ) * ((spatialPartialRefl FR (complexJetPairToRealCLM n p) 0 k : ℂ) +
        Complex.I * (spatialPartialRefl FR (complexJetPairToRealCLM n p) 1 k : ℂ)) := by
  have hFC_fun : FC = Complex.ofRealCLM ∘ (FR ∘ complexJetPairToRealCLM n) := funext hEq
  have hfd : HasFDerivAt FC
      (Complex.ofRealCLM.comp ((fderiv ℝ FR (complexJetPairToRealCLM n p)).comp
        (complexJetPairToRealCLM n))) p := by
    rw [hFC_fun]
    exact Complex.ofRealCLM.hasFDerivAt.comp p
      (hFR.hasFDerivAt.comp p (complexJetPairToRealCLM n).hasFDerivAt)
  rw [complexConjPartialRefl, TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  have h1 : complexJetPairToRealCLM n (0, Pi.single k (1 : ℂ)) =
      (0, Pi.single 0 (Pi.single k (1 : ℝ))) := by
    ext α j
    · simp [complexJetPairToRealCLM]
    · simp [complexJetPairToRealCLM, complexJetToRealCLM_single]
  have h2 : complexJetPairToRealCLM n (Complex.I • (0, Pi.single k (1 : ℂ))) =
      (0, Pi.single 1 (Pi.single k (1 : ℝ))) := by
    ext α j
    · simp [complexJetPairToRealCLM]
    · simp [complexJetPairToRealCLM, complexJetToRealCLM_I_smul_single]
  rw [h1, h2, ← spatialPartialRefl_def, ← spatialPartialRefl_def]
  ring

private lemma iteratedDeriv_ofReal {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (w : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ (f y : ℂ)) w = Complex.ofReal (iteratedDeriv k f w) := by
  induction k generalizing f w with
  | zero => simp
  | succ k' ih =>
    have hk' : ContDiff ℝ k' f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k'))
    have hd : DifferentiableAt ℝ (iteratedDeriv k' f) w :=
      (hf.differentiable_iteratedDeriv k' (by norm_cast; omega)).differentiableAt
    have hfun : iteratedDeriv k' (fun y : ℝ ↦ (f y : ℂ)) =
        fun y : ℝ ↦ Complex.ofReal (iteratedDeriv k' f y) := funext (ih hk')
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w hd.hasDerivAt).deriv

private lemma iteratedDeriv_ofReal_add_I_mul {k : ℕ} {a b : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (z : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ (1 / 2 : ℂ) * ((a y : ℂ) + Complex.I * (b y : ℂ))) z =
      (1 / 2 : ℂ) * (Complex.ofReal (iteratedDeriv k a z) +
        Complex.I * Complex.ofReal (iteratedDeriv k b z)) := by
  have haC : ContDiff ℝ k (fun y : ℝ ↦ (a y : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hbC : ContDiff ℝ k (fun y : ℝ ↦ Complex.I * (b y : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hb)
  have hsm : (fun y : ℝ ↦ (1 / 2 : ℂ) * ((a y : ℂ) + Complex.I * (b y : ℂ))) =
      fun y : ℝ ↦ (1 / 2 : ℂ) • ((fun u ↦ (a u : ℂ)) y + (fun u ↦ Complex.I * (b u : ℂ)) y) := rfl
  have hsmI : (fun y : ℝ ↦ Complex.I * (b y : ℂ)) = fun y : ℝ ↦ Complex.I • (b y : ℂ) := rfl
  rw [hsm, iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_fun_add haC.contDiffAt hbC.contDiffAt, hsmI,
    iteratedDeriv_fun_const_smul_field, iteratedDeriv_ofReal ha z, iteratedDeriv_ofReal hb z]
  simp [smul_eq_mul]

/-- Real-imaginary bridge for complex generalized functional derivatives:
`δF_C/δq^*(x) = (1 / 2) (δF_R/δφ(x) + i δF_R/δψ(x))`. -/
theorem conjWirtingerGenFuncDeriv_eq_ofReal_genFuncDeriv {n : ℕ}
    {FC : ComplexSpatialJet n × ComplexSpatialJet n → ℂ}
    {FR : SpatialJet 2 n × SpatialJet 2 n → ℝ}
    (hEq : ∀ p, FC p = (FR (complexJetPairToRealCLM n p) : ℂ))
    (hFR : ContDiff ℝ (max 1 (n + 1)) FR)
    {q : ℝ → ℂ} (hq : ContDiff ℝ (max 1 (2 * n)) q) (x : ℝ) :
    conjWirtingerGenFuncDeriv FC q x =
      (1 / 2 : ℂ) * ((genFuncDeriv FR (complexFieldToRealPair q) x 0 : ℂ) +
        Complex.I * (genFuncDeriv FR (complexFieldToRealPair q) x 1 : ℂ)) := by
  have hFR1 : ContDiff ℝ 1 FR := hFR.of_le (le_max_left _ _)
  have hq_n : ContDiff ℝ n q := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hq.of_le (by simp)
    · exact hq.of_le (le_max_of_le_right (by exact_mod_cast (by omega : n ≤ 2 * n)))
  have hq_pair : ContDiff ℝ (max 1 (2 * n)) (complexFieldToRealPair q) := by
    refine contDiff_pi' fun α ↦ ?_
    fin_cases α
    · exact Complex.reCLM.contDiff.comp hq
    · exact Complex.imCLM.contDiff.comp hq
  have hq_2n : ContDiff ℝ (n + n) (complexFieldToRealPair q) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hq_pair.of_le zero_le_one
    · exact hq_pair.of_le (le_max_of_le_right (by exact_mod_cast (by omega : n + n ≤ 2 * n)))
  have hFR_n1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) FR := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hFR1
    · exact hFR.of_le (le_max_of_le_right le_rfl)
  have hcd_loc : ∀ (α : Fin 2) (k : Fin (n + 1)), ContDiff ℝ k
      (fun y : ℝ ↦ spatialPartialLoc FR (spatialJetPair 2 n (complexFieldToRealPair q) y) α k) :=
    fun α k ↦ by
      simp only [spatialPartialLoc_def]
      exact (((hFR_n1.fderiv_right le_rfl).comp (contDiff_spatialJetPair hq_2n)).clm_apply
        contDiff_const).of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  have hcd_refl : ∀ (α : Fin 2) (k : Fin (n + 1)), ContDiff ℝ k
      (fun y : ℝ ↦
        spatialPartialRefl FR (spatialJetPair 2 n (complexFieldToRealPair q) y) α k) :=
    fun α k ↦ by
      simp only [spatialPartialRefl_def]
      exact (((hFR_n1.fderiv_right le_rfl).comp (contDiff_spatialJetPair hq_2n)).clm_apply
        contDiff_const).of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  have hloc_fun : ∀ k : Fin (n + 1),
      (fun y : ℝ ↦ complexConjPartialLoc FC (complexSpatialJetPair n q y) k) =
        fun y : ℝ ↦ (1 / 2 : ℂ) *
          ((spatialPartialLoc FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k : ℂ) +
            Complex.I *
              (spatialPartialLoc FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k : ℂ)) :=
    fun k ↦ funext fun y ↦ by
      rw [complexConjPartialLoc_eq_ofReal hEq (hFR1.differentiable one_ne_zero _) k,
        complexJetPairToRealCLM_complexSpatialJetPair hq_n y]
  have hrefl_fun : ∀ k : Fin (n + 1),
      (fun y : ℝ ↦ complexConjPartialRefl FC (complexSpatialJetPair n q y) k) =
        fun y : ℝ ↦ (1 / 2 : ℂ) *
          ((spatialPartialRefl FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k : ℂ) +
            Complex.I *
              (spatialPartialRefl FR
                (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k : ℂ)) :=
    fun k ↦ funext fun y ↦ by
      rw [complexConjPartialRefl_eq_ofReal hEq (hFR1.differentiable one_ne_zero _) k,
        complexJetPairToRealCLM_complexSpatialJetPair hq_n y]
  simp only [conjWirtingerGenFuncDeriv, genFuncDeriv_def, genFuncDerivLocal_def,
    genFuncDerivReflected_def]
  simp_rw [hloc_fun, hrefl_fun]
  have h1 : ∀ k : Fin (n + 1),
      iteratedDeriv k (fun y : ℝ ↦ (1 / 2 : ℂ) *
        ((spatialPartialLoc FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k : ℂ) +
          Complex.I *
            (spatialPartialLoc FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k : ℂ))) x =
        (1 / 2 : ℂ) *
          (Complex.ofReal (iteratedDeriv k (fun y ↦ spatialPartialLoc FR
            (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k) x) +
          Complex.I * Complex.ofReal (iteratedDeriv k (fun y ↦ spatialPartialLoc FR
            (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k) x)) := fun k ↦
    iteratedDeriv_ofReal_add_I_mul (hcd_loc 0 k) (hcd_loc 1 k) x
  have h2 : ∀ k : Fin (n + 1),
      iteratedDeriv k (fun y : ℝ ↦ (1 / 2 : ℂ) *
        ((spatialPartialRefl FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k : ℂ) +
          Complex.I *
            (spatialPartialRefl FR (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k : ℂ)))
          (-x) =
        (1 / 2 : ℂ) *
          (Complex.ofReal (iteratedDeriv k (fun y ↦ spatialPartialRefl FR
            (spatialJetPair 2 n (complexFieldToRealPair q) y) 0 k) (-x)) +
          Complex.I * Complex.ofReal (iteratedDeriv k (fun y ↦ spatialPartialRefl FR
            (spatialJetPair 2 n (complexFieldToRealPair q) y) 1 k) (-x))) := fun k ↦
    iteratedDeriv_ofReal_add_I_mul (hcd_refl 0 k) (hcd_refl 1 k) (-x)
  simp_rw [h1, h2]
  push_cast
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] theorem complexJetToRealCLM_apply (n : ℕ) (z : ComplexSpatialJet n) (α : Fin 2)
    (k : Fin (n + 1)) :
    complexJetToRealCLM n z α k = if α = 0 then (z k).re else (z k).im := (rfl)

@[simp] theorem complexJetPairToRealCLM_fst (n : ℕ)
    (p : ComplexSpatialJet n × ComplexSpatialJet n) :
    (complexJetPairToRealCLM n p).1 = complexJetToRealCLM n p.1 := (rfl)

@[simp] theorem complexJetPairToRealCLM_snd (n : ℕ)
    (p : ComplexSpatialJet n × ComplexSpatialJet n) :
    (complexJetPairToRealCLM n p).2 = complexJetToRealCLM n p.2 := (rfl)

/-- `C^m` smoothness of `(Re q, Im q)` when `q : ℝ → ℂ` is `C^m`. -/
theorem contDiff_complexFieldToRealPair {m : WithTop ℕ∞} {q : ℝ → ℂ} (hq : ContDiff ℝ m q) :
    ContDiff ℝ m (complexFieldToRealPair q) := by
  refine contDiff_pi' fun α ↦ ?_
  fin_cases α
  · simpa only [Fin.zero_eta, complexFieldToRealPair_zero] using
      show ContDiff ℝ m (fun x ↦ (q x).re) from Complex.reCLM.contDiff.comp hq
  · simpa only [Fin.mk_one, complexFieldToRealPair_one] using
      show ContDiff ℝ m (fun x ↦ (q x).im) from Complex.imCLM.contDiff.comp hq

@[simp] theorem complexSpatialJet_apply (n : ℕ) (q : ℝ → ℂ) (x : ℝ) (k : Fin (n + 1)) :
    complexSpatialJet n q x k = iteratedDeriv k q x := (rfl)

@[simp] theorem complexSpatialJetPair_fst (n : ℕ) (q : ℝ → ℂ) (x : ℝ) :
    (complexSpatialJetPair n q x).1 = complexSpatialJet n q x := (rfl)

@[simp] theorem complexSpatialJetPair_snd (n : ℕ) (q : ℝ → ℂ) (x : ℝ) :
    (complexSpatialJetPair n q x).2 = complexSpatialJet n q (-x) := (rfl)

theorem complexSpatialJetPair_def (n : ℕ) (q : ℝ → ℂ) (x : ℝ) :
    complexSpatialJetPair n q x = (complexSpatialJet n q x, complexSpatialJet n q (-x)) := (rfl)

end Papers.arxiv_2609_22066
