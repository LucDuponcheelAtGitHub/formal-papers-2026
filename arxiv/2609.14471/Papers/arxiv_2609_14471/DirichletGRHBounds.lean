module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14471.CharacterSum
public import Papers.arxiv_2609_14471.Defs
public import Papers.arxiv_2609_14471.FourierCloseness
public import Papers.arxiv_2609_14471.MainTheorem
public import Papers.arxiv_2609_14471.MajorArcKernel
public import Papers.arxiv_2609_14471.MajorArcs

import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# Dirichlet-GRH Headline Bounds for `arXiv:2609.14471v4`

This leaf module specializes the standard-Lean-axiom conditional theorems (`*_of_grh`) proved in
`CharacterSum`, `MajorArcKernel`, `FourierCloseness`, `MajorArcs`, and `MainTheorem` via the
registered Dirichlet GRH megatheorem `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`
(`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`), keeping all `*_of_grh` modules
strictly free of megatheorem imports.

## Main declarations

- `Papers.arxiv_2609_14471.exists_psiCharTwist_bound`,
  `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_nonneg`:
  Dirichlet-GRH character-twisted prime sum bounds.
- `Papers.arxiv_2609_14471.norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le`:
  Dirichlet-GRH comparison $\|\widehat{\Lambda \ast b_R} - \widehat{\Lambda_R}\|_\infty$.
- `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le`:
  Dirichlet-GRH comparison $\|\widehat{\Lambda'} - \widehat{\Lambda_R}\|_\infty$.
- `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le`,
  `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le`:
  Dirichlet-GRH Fourier-closeness bounds $\|\widehat{f} - \widehat{gw}\|_\infty$.
- `Papers.arxiv_2609_14471.re_fourierHat_proofF_ge_near_zero`:
  Dirichlet-GRH origin-neighborhood lower bound on $\mathrm{Re}(\widehat{f})$.
- `Papers.arxiv_2609_14471.sarkozy_shifted_primes_of_exponents`,
  `Papers.arxiv_2609_14471.shifted_primes_sarkozy_bound`:
  Dirichlet-GRH general exponent bound and Theorem 1.1 (`\label{shifted primes}`,
  $|A| \le C N^{89/90 + \varepsilon}$).
-/

public section

namespace Papers.arxiv_2609_14471

open scoped Pointwise

/-- Character-twisted prime sum asymptotic, unconditionalized via
the registered Dirichlet GRH pillar `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem exists_psiCharTwist_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (X : ℝ) (n : ℤ), 2 ≤ X →
      ‖psiCharTwist X r n -
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
        C * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_psiCharTwist_bound_of_grh
  exact ⟨C, hC, fun r _ X n hX ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis r X n hX⟩

/-- All-$X \ge 0$ variant of `exists_psiCharTwist_bound`, unconditionalized via the registered
Dirichlet GRH pillar `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem exists_psiCharTwist_bound_nonneg :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (X : ℝ) (n : ℤ), 0 ≤ X →
      ‖psiCharTwist X r n -
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
        C * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_psiCharTwist_bound_nonneg_of_grh
  exact ⟨C, hC, fun r _ X n hX ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis r X n hX⟩

/-- Lemma 3.1 via `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (R : ℝ) (_ : 1 ≤ R) (α : ℝ),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      ‖CircleMethod.fourierSum (Finset.addConvFn (fun n ↦ (vonMangoldtInt n : ℂ))
          (fun n ↦ (majorArcKernel N R n : ℂ)) S₁ S₂) (S₁ + S₂) α -
          CircleMethod.trigPoly (fun n ↦ (heathBrownLambda R n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh
  exact ⟨C, hC, fun N hN R hR α ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis N hN R hR α⟩

/-- Corollary 3.1, unconditionalized via the
registered Dirichlet GRH pillar `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 2 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (vonMangoldtPrimeInt n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (heathBrownLambda R n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
  obtain ⟨C, hC, h⟩ := norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le_of_grh
  exact ⟨C, hC, fun N hN R hR hR5N α ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis N hN R hR hR5N α⟩

/-- Proposition 2.1, unconditionalized via the registered
Dirichlet GRH pillar `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem norm_trigPoly_proofF_sub_proofG_fejerWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 2 ≤ N)
      (R Q T : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (_ : 1 ≤ Q) (_ : 1 ≤ T) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by
  obtain ⟨C, hC, h⟩ := norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh
  exact ⟨C, hC, fun N hN R Q T hR hR5N hQ hT α ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis N hN R Q T hR hR5N hQ hT α⟩

/-- Single-log specialization of Proposition 2.1,
unconditionalized via the registered Dirichlet GRH pillar
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 2 ≤ N)
      (R Q T : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (_ : 1 ≤ Q) (_ : Q ≤ N) (_ : 1 ≤ T) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * N)) ^ 10 := by
  obtain ⟨C, hC, h⟩ := norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh
  exact ⟨C, hC, fun N hN R Q T hR hR5N hQ hQN hT α ↦
    h PaperLib.DirichletCharacter.generalizedRiemannHypothesis N hN R Q T hR hR5N hQ hQN hT α⟩

/-- Origin-neighborhood lower bound on $\mathrm{Re}(\widehat{f})$ (`\label{prop: f hat at 0}`,
part 2), unconditionalized via the registered Dirichlet GRH pillar
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem re_fourierHat_proofF_ge_near_zero {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) (R Q T : ℕ → ℝ)
    (hQ : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ Q N ∧ Q N ^ 2 ≤ (N : ℝ) ∧ Q N ≤ C₀ * R N)
    (hR : ∀ᶠ (N : ℕ) in Filter.atTop, 2 ≤ R N ∧ R N ^ 5 ≤ (N : ℝ))
    (hT : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ T N)
    (hTR : ∀ᶠ (N : ℕ) in Filter.atTop, 1 < T N ∨ R N * Q N ^ 2 ≤ (N : ℝ))
    (hsmall : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ ε *
        (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ)))
      Filter.atTop (nhds 0))
    (hclose : Filter.Tendsto
      (fun N : ℕ ↦ (R N ^ (-(1 / 2 : ℝ)) + R N ^ 4 / Real.sqrt N) *
        Q N * T N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10)
      Filter.atTop (nhds 0)) :
    ∃ (η c : ℝ), 0 < η ∧ η < 1 / 4 ∧ 0 < c ∧
      ∀ᶠ (N : ℕ) in Filter.atTop, ∀ α : ℝ, |α| ≤ η / (N : ℝ) →
        c * (N : ℝ) ≤
          (CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α).re :=
  re_fourierHat_proofF_ge_near_zero_of_grh
    PaperLib.DirichletCharacter.generalizedRiemannHypothesis
    hθ0 hθ1 hε hC₀ R Q T hQ hR hT hTR hsmall hclose

/-- General power-saving theorem for Sárközy's theorem on shifted primes (Section 2, lines
262–314), unconditionalized via the registered Dirichlet GRH pillar
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem sarkozy_shifted_primes_of_exponents
    {w x y θ ε : ℝ} (hw : 0 < w) (hx : 0 < x) (hxy : x ≤ y) (hy5 : y ≤ 1 / 5)
    (hsum1 : 4 * x + y + 3 * w < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hδ_pos : 0 < min (θ * x) (min (θ * w) (min (y / 2 - x - 3 * w)
      (min (1 / 2 - x - 3 * w - 4 * y) (1 - (4 * x + y + 3 * w)))))) :
    let δ : ℝ := min (θ * x) (min (θ * w) (min (y / 2 - x - 3 * w)
      (min (1 / 2 - x - 3 * w - 4 * y) (1 - (4 * x + y + 3 * w)))))
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ + ε) :=
  sarkozy_shifted_primes_of_exponents_of_grh
    PaperLib.DirichletCharacter.generalizedRiemannHypothesis
    hw hx hxy hy5 hsum1 hθ0 hθ1 hε hδ_pos

/-- Theorem 1.1 (`\label{shifted primes}`, `\ref{sec1}`, lines 121–123 and 315–317),
unconditionalized via the registered Dirichlet GRH pillar
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`: for every $\varepsilon > 0$ there exists
$C > 0$ such that for every $N \ge 1$ and $A \subseteq \{1, \dots, N\}$ with
$(A - A) \cap \{p + 1 : p \text{ prime}\} = \emptyset$, $|A| \le C N^{89/90 + \varepsilon}$. -/
theorem shifted_primes_sarkozy_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ ((89 / 90 : ℝ) + ε) :=
  shifted_primes_sarkozy_bound_of_grh PaperLib.DirichletCharacter.generalizedRiemannHypothesis hε

end Papers.arxiv_2609_14471

end
