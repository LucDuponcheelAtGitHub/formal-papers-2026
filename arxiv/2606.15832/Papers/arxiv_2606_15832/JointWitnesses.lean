module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15832.BatchSizeOpt
public import Papers.arxiv_2606_15832.HessianSimilarity
public import Papers.arxiv_2606_15832.RegimeMgeN

/-!
# Additional Hierarchy Lemmas, Boundary Matches, and Joint Witness Applications

Completes the remaining auxiliary connections in `arXiv:2606.15832v2` under standard Lean
axioms:
* Global-vs-averaged smoothness bound `L^2 ≤ L_+^2` in Section 2 (`arXiv_SILAGE.tex:340`).
* Boundary algebraic equivalence at `n = m` between the `m ≥ n` regime (`p = n / m = 1`) and
  the `n > m` regime (`b_grp = m = n`) (`arXiv_SILAGE.tex:474, 557`).
* Direct non-vacuous application of the headline theorems (`silage_mge_n_convergence`,
  `silage_ngt_m_convergence`, `silage_ngt_m_convergence_alg3`, `silage_mge_n_pl`, `silage_ngt_m_pl`)
  and exact-initialization PL Lyapunov collapse on the concrete `d = 2` nonconvex witnesses
  `logregWitness_{mge_n, ngt_m}` and `plWitness_{mge_n, ngt_m}`.

## Main declarations

* Smoothness hierarchy completion: `L_le_Lplus_of_avgGroupSmooth`.
* Boundary equivalence at `n = m`: `stepsizeNgtMMax_at_eq_eliminates_delta1`,
  `stepsizeMgeNMax_at_eq`.
* PL exact initialization collapse: `lyapunovPLMgeNVal_exact_init`, `lyapunovPLNgtMVal_exact_init`.
* End-to-end joint witness applications: `logregWitness_silage_mge_n_convergence`,
  `logregWitness_silage_ngt_m_convergence`, `plWitness_silage_mge_n_pl`,
  `plWitness_silage_ngt_m_pl`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* Line 340 (`L^2 ≤ L_+^2`): `L_le_Lplus_of_avgGroupSmooth`.
* Lines 474, 557 (boundary coincidence at `n = m`): `stepsizeNgtMMax_at_eq_eliminates_delta1`,
  `stepsizeMgeNMax_at_eq`.
* Theorems 1–4 (`theo1`, `theo2`, `theo:silage_pl`, `theo:silage_pl_ngtm`):
  `logregWitness_silage_mge_n_convergence`, `logregWitness_silage_ngt_m_convergence`,
  `plWitness_silage_mge_n_pl`, `plWitness_silage_ngt_m_pl` (plus exact-initialization PL
  collapse `lyapunovPLMgeNVal_exact_init`, `lyapunovPLNgtMVal_exact_init`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set

/-! ### Smoothness hierarchy completion (`L^2 ≤ L_+^2`) -/

/-- The averaged group smoothness constant `L_+ ≥ 0` bounds the global smoothness constant:
if `(1 / n) ∑ i, ‖∇f_i(x) - ∇f_i(y)‖^2 ≤ L_+^2 ‖x - y‖^2` and `0 < n`, then
`IsAvgSmooth fij L_+` and `‖∇f(x) - ∇f(y)‖^2 ≤ L_+^2 ‖x - y‖^2`. -/
theorem L_le_Lplus_of_avgGroupSmooth {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {Lplus : ℝ} (hLp : 0 ≤ Lplus)
    (havg : ∀ x y : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (groupObj fij i) x - gradient (groupObj fij i) y‖ ^ 2 ≤
        Lplus ^ 2 * ‖x - y‖ ^ 2) :
    IsAvgSmooth fij Lplus ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient (avgObj fij) x - gradient (avgObj fij) y‖ ^ 2 ≤ Lplus ^ 2 * ‖x - y‖ ^ 2 := by
  have hs := isAvgSmooth_of_avgGroupSmooth hn hdiff hLp havg
  refine ⟨hs, fun x y ↦ ?_⟩
  have hlip := (isAvgSmooth_iff_lipschitz.mp hs).2.2 x y
  calc ‖gradient (avgObj fij) x - gradient (avgObj fij) y‖ ^ 2
      ≤ (Lplus * ‖x - y‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (gradient (avgObj fij) x - gradient (avgObj fij) y)])
          hlip
    _ = Lplus ^ 2 * ‖x - y‖ ^ 2 := by ring

/-! ### Boundary coincidence at `n = m` and exact PL Lyapunov collapse -/

/-- At the boundary `n = m` (`2 ≤ n`), the `n > m` stepsize at `b_grp = m = n` matches the `m ≥ n`
stepsize at `p = n / m = 1` up to the explicit `a2Batch_self` constant factor `5 / 2 * (1 - 1 / n)`
versus `(n - 1) / n = 1 - 1 / n` (both equal `(L + c(n) δ₂)⁻¹` with `δ₁` eliminated). -/
theorem stepsizeNgtMMax_at_eq_eliminates_delta1 (L δ₁ δ₂ : ℝ) {n : ℕ} (hn : 0 < n) :
    stepsizeNgtMMax L δ₁ δ₂ n n =
      (L + Real.sqrt (δ₂ ^ 2 * ((5 / 2 : ℝ) * (1 - 1 / (n : ℝ)))))⁻¹ := by
  rw [stepsizeNgtMMax_apply, a1Batch_self, a2Batch_self hn, mul_zero, zero_add]

/-- At the boundary `n = m` (`0 < n`), `stepsizeMgeNMax L δ₂ n (n / n)` simplifies to
`(L + δ₂ * √(1 - 1 / n))⁻¹`. -/
theorem stepsizeMgeNMax_at_eq (L δ₂ : ℝ) {n : ℕ} (hn : 0 < n) :
    stepsizeMgeNMax L δ₂ n ((n : ℝ) / (n : ℝ)) =
      (L + δ₂ * Real.sqrt (1 - 1 / (n : ℝ)))⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [stepsizeMgeNMax_ratio_eq L δ₂ hn le_rfl]
  congr 2; field_simp [hn0]

/-- Under exact group-gradient initialization `g₀ = fun i ↦ ∇f_i(x₀)`, both Polyak–Łojasiewicz
Lyapunov potentials collapse to `avgObj fij x₀ - ⨅ y, avgObj fij y`. -/
theorem lyapunovPLMgeNVal_exact_init {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (γ p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {g₀ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg₀ : g₀ = fun i ↦ gradient (groupObj fij i) x₀) :
    lyapunovPLMgeNVal fij γ p x₀ g₀ = avgObj fij x₀ - ⨅ y, avgObj fij y := by
  rw [lyapunovPLMgeNVal_apply, hg₀, tableAvg_apply, ← gradient_avgObj hdiff x₀]
  simp

/-- Under exact group-gradient initialization `g₀ = fun i ↦ ∇f_i(x₀)`, `lyapunovPLNgtMVal`
collapses to `avgObj fij x₀ - ⨅ y, avgObj fij y`. -/
theorem lyapunovPLNgtMVal_exact_init {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {g₀ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg₀ : g₀ = fun i ↦ gradient (groupObj fij i) x₀) :
    lyapunovPLNgtMVal fij γ x₀ g₀ = avgObj fij x₀ - ⨅ y, avgObj fij y := by
  rw [lyapunovPLNgtMVal_apply, hg₀, tableAvg_apply, ← gradient_avgObj hdiff x₀]
  simp

/-! ### Joint witness instantiations of Theorems 1–4 on concrete `d = 2` objectives -/

/-- Joint intended-domain instantiation of Theorem 1 (`silage_mge_n_convergence`) on the
concrete `d = 2` nonconvex logistic-regression objective `logregWitnessComp 2 3` (`m = 3 ≥ n = 2`)
with `p = 2 / 3`, zero initialization `g₀ = 0`, and largest admissible stepsize. -/
theorem logregWitness_silage_mge_n_convergence (T : ℕ) :
    let fij := logregWitnessComp 2 3
    let a : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ)
    let L : ℝ := ‖designGramScaled a‖ + 2 * 200
    let δ₂ : ℝ := (1 / 4) * Real.sqrt (((2 : ℝ) * (3 : ℝ))⁻¹ * ∑ i : Fin 2, ∑ j : Fin 3,
      ‖a i j‖ ^ 4)
    let p : ℝ := (2 : ℝ) / 3
    let γ : ℝ := stepsizeMgeNMax L δ₂ 2 p
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij γ 0 (fun _ ↦ 0) T ω)‖ ^ 2
        ∂(alg1OutMeasure (by decide : 0 < 2) (by decide : 0 < 3)
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1) T) ≤
      2 * lyapunovMgeNVal fij 0 γ p 0 (fun _ ↦ 0) / (γ * ((T : ℝ) + 1)) := by
  dsimp only
  set fij := logregWitnessComp 2 3
  set a : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ)
  set y : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hy : ∀ i j, y i j = 1 ∨ y i j = -1 := fun _ _ ↦ Or.inl rfl
  set L : ℝ := ‖designGramScaled a‖ + 2 * 200
  set δ₂ : ℝ := (1 / 4) * Real.sqrt (((2 : ℝ) * (3 : ℝ))⁻¹ * ∑ i : Fin 2, ∑ j : Fin 3,
    ‖a i j‖ ^ 4)
  set p : ℝ := (2 : ℝ) / 3
  set γ : ℝ := stepsizeMgeNMax L δ₂ 2 p
  have hL : 0 < L := by dsimp [L]; linarith [norm_nonneg (designGramScaled a)]
  have hδ₂ : IsWithinGroupSimilar fij δ₂ := by
    simpa [fij, logregWitnessComp_def, a, y, δ₂] using
      isWithinGroupSimilar_logregNonconvexComp (by decide : 0 < 3) a 200 hy
  have hlow : IsLowerBounded fij 0 := by
    simpa [fij, logregWitnessComp_def, a, y] using
      isLowerBounded_logregNonconvexComp a y (by norm_num)
  have hsmooth : IsAvgSmooth fij L := by
    simpa [fij, logregWitnessComp_def, a, y, L] using
      isAvgSmooth_logregNonconvexComp (by decide : 0 < 2) (by decide : 0 < 3) a (by norm_num) hy
  have hdiff : ∀ i j, Differentiable ℝ (fij i j) := fun i j ↦ by
    simpa [fij, logregWitnessComp_def, a, y] using
      (contDiff_logregNonconvexComp a y 200 i j).differentiable (by simp)
  have hγ0 : 0 < γ := stepsizeMgeNMax_pos hL (isWithinGroupSimilar_iff.mp hδ₂).1 2 p
  exact silage_mge_n_convergence (by decide : 0 < 2) (by decide : 2 ≤ 3)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1) hL hlow
    hsmooth hδ₂ hdiff hγ0 (le_of_eq (stepsizeMgeNMax_apply L δ₂ 2 p)) 0 (fun _ ↦ 0) T

/-- Joint intended-domain instantiation of Theorem 2 (`silage_ngt_m_convergence` and
`silage_ngt_m_convergence_alg3`) on the concrete `d = 2` nonconvex logistic-regression objective
`logregWitnessComp 3 2` (`n = 3 > m = 2`, `b_grp = 2`), with zero initialization `g₀ = 0`. -/
theorem logregWitness_silage_ngt_m_convergence (T : ℕ) :
    let fij := logregWitnessComp 3 2
    let a : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ)
    let L : ℝ := ‖designGramScaled a‖ + 2 * 200
    let δ₁ : ℝ := (1 / 4) * Real.sqrt ((3 : ℝ)⁻¹ * ∑ i : Fin 3,
      ((2 : ℝ)⁻¹ * ∑ j : Fin 2, ‖a i j‖ ^ 2) ^ 2)
    let δ₂ : ℝ := (1 / 4) * Real.sqrt (((3 : ℝ) * (2 : ℝ))⁻¹ * ∑ i : Fin 3, ∑ j : Fin 2,
      ‖a i j‖ ^ 4)
    let γ : ℝ := stepsizeNgtMMax L δ₁ δ₂ 3 2
    (∫ ω, ‖gradient (avgObj fij) (alg2OutX fij γ 0 (fun _ ↦ 0) T ω)‖ ^ 2
        ∂(alg2OutMeasure (by decide : 0 < 3) (by decide : 0 < 2)
          (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) T) ≤
      2 * lyapunovNgtMVal fij 0 γ 0 (fun _ ↦ 0) / (γ * ((T : ℝ) + 1))) ∧
    (∫ ω, ‖gradient (avgObj fij) (alg3Run fij γ 0 (fun _ ↦ 0) ω.1 ω.2.1).1‖ ^ 2
        ∂(alg2OutMeasure (by decide : 0 < 3) (by decide : 0 < 2)
          (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) T) ≤
      2 * lyapunovNgtMVal fij 0 γ 0 (fun _ ↦ 0) / (γ * ((T : ℝ) + 1))) := by
  dsimp only
  set fij := logregWitnessComp 3 2
  set a : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ)
  set y : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hy : ∀ i j, y i j = 1 ∨ y i j = -1 := fun _ _ ↦ Or.inl rfl
  set L : ℝ := ‖designGramScaled a‖ + 2 * 200
  set δ₁ : ℝ := (1 / 4) * Real.sqrt ((3 : ℝ)⁻¹ * ∑ i : Fin 3,
    ((2 : ℝ)⁻¹ * ∑ j : Fin 2, ‖a i j‖ ^ 2) ^ 2)
  set δ₂ : ℝ := (1 / 4) * Real.sqrt (((3 : ℝ) * (2 : ℝ))⁻¹ * ∑ i : Fin 3, ∑ j : Fin 2,
    ‖a i j‖ ^ 4)
  set γ : ℝ := stepsizeNgtMMax L δ₁ δ₂ 3 2
  have hL : 0 < L := by dsimp [L]; linarith [norm_nonneg (designGramScaled a)]
  have hlow : IsLowerBounded fij 0 := by
    simpa [fij, logregWitnessComp_def, a, y] using
      isLowerBounded_logregNonconvexComp a y (by norm_num)
  have hsmooth : IsAvgSmooth fij L := by
    simpa [fij, logregWitnessComp_def, a, y, L] using
      isAvgSmooth_logregNonconvexComp (by decide : 0 < 3) (by decide : 0 < 2) a (by norm_num) hy
  have hδ₁ : IsAcrossGroupSimilar fij δ₁ := by
    simpa [fij, logregWitnessComp_def, a, y, δ₁] using
      isAcrossGroupSimilar_logregNonconvexComp (by decide : 0 < 3) (by decide : 0 < 2) a 200 hy
  have hδ₂ : IsWithinGroupSimilar fij δ₂ := by
    simpa [fij, logregWitnessComp_def, a, y, δ₂] using
      isWithinGroupSimilar_logregNonconvexComp (by decide : 0 < 2) a 200 hy
  have hdiff : ∀ i j, Differentiable ℝ (fij i j) := fun i j ↦ by
    simpa [fij, logregWitnessComp_def, a, y] using
      (contDiff_logregNonconvexComp a y 200 i j).differentiable (by simp)
  have hγ0 : 0 < γ := stepsizeNgtMMax_pos hL δ₁ δ₂ 3 2
  exact ⟨silage_ngt_m_convergence (by decide : 0 < 2) (by decide : 2 < 3)
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hL hlow hsmooth
      hδ₁ hδ₂ hdiff hγ0 (le_of_eq (stepsizeNgtMMax_apply L δ₁ δ₂ 3 2)) 0 (fun _ ↦ 0) T,
    silage_ngt_m_convergence_alg3 (by decide : 0 < 2) (by decide : 2 < 3)
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hL hlow hsmooth
      hδ₁ hδ₂ hdiff hγ0 (le_of_eq (stepsizeNgtMMax_apply L δ₁ δ₂ 3 2)) 0 (fun _ ↦ 0) T⟩

/-- Joint intended-domain instantiation of Theorem 3 (`silage_mge_n_pl`) on the concrete `d = 2`
nonconvex Polyak–Łojasiewicz witness `plWitnessComp 2 3`. -/
theorem plWitness_silage_mge_n_pl (x₀ : EuclideanSpace ℝ (Fin 2))
    (g₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    let γ : ℝ := min ((8 + 1 * Real.sqrt (2 * ((2 : ℝ) - 2 / 3) / ((2 : ℝ) * (2 / 3))))⁻¹)
      ((2 / 3) / (2 * (1 / 32) * (2 : ℝ)))
    ∫ ξ, (avgObj (plWitnessComp 2 3) (alg1IterX (plWitnessComp 2 3) γ x₀ g₀ ξ T) -
        ⨅ y, avgObj (plWitnessComp 2 3) y)
        ∂(alg1TrajMeasure (by decide : 0 < 2) (by decide : 0 < 3)
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)) ≤
      (1 - γ * (1 / 32)) ^ T * lyapunovPLMgeNVal (plWitnessComp 2 3) γ (2 / 3) x₀ g₀ := by
  dsimp only
  obtain ⟨_, _, hsmooth, _, hδ₂, hPL, hdiff, _, _⟩ := plWitness_mge_n
  have hγ0 : 0 < min ((8 + 1 * Real.sqrt (2 * ((2 : ℝ) - 2 / 3) / ((2 : ℝ) * (2 / 3))))⁻¹)
      ((2 / 3) / (2 * (1 / 32) * (2 : ℝ))) :=
    lt_min (inv_pos.mpr (by positivity)) (by norm_num)
  exact silage_mge_n_pl (by decide : 0 < 2) (by decide : 0 < 3)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1) (by norm_num)
    hsmooth hδ₂ hPL hdiff hγ0 le_rfl x₀ g₀ T

/-- Joint intended-domain instantiation of Theorem 4 (`silage_ngt_m_pl`) on the concrete `d = 2`
nonconvex Polyak–Łojasiewicz witness `plWitnessComp 3 2` with `b_grp = 2`. -/
theorem plWitness_silage_ngt_m_pl (x₀ : EuclideanSpace ℝ (Fin 2))
    (g₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    let γ : ℝ := min ((8 + Real.sqrt (2 * xiNgtM 3 2 0 1))⁻¹) (1 / (3 * (1 / 32) * (3 : ℝ)))
    ∫ ξ, (avgObj (plWitnessComp 3 2) (alg2IterX (plWitnessComp 3 2) γ x₀ g₀ ξ T) -
        ⨅ y, avgObj (plWitnessComp 3 2) y)
        ∂(alg2TrajMeasure (by decide : 0 < 3) (by decide : 0 < 2)
          (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) ≤
      (1 - γ * (1 / 32)) ^ T * lyapunovPLNgtMVal (plWitnessComp 3 2) γ x₀ g₀ := by
  dsimp only
  obtain ⟨_, _, hsmooth, hδ₁, hδ₂, hPL, hdiff, _, _⟩ := plWitness_ngt_m
  have hγ0 : 0 < min ((8 + Real.sqrt (2 * xiNgtM 3 2 0 1))⁻¹) (1 / (3 * (1 / 32) * (3 : ℝ))) :=
    lt_min (inv_pos.mpr (by positivity)) (by norm_num)
  exact silage_ngt_m_pl (by decide : 0 < 2) (by decide : 2 < 3)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by norm_num)
    hsmooth hδ₁ hδ₂ hPL hdiff hγ0 le_rfl x₀ g₀ T

end Papers.arxiv_2606_15832
