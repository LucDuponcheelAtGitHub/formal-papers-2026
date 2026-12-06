module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.Defs

/-!
# Bond Kinematics, Sub-Critical Direction Replacement, and Two-Bond Estimates

This module formalizes the bond stretch, deformed bond unit-direction vectors, sub-critical
direction replacement, general two-bond difference bounds, and two-basepoint spatial regularity
estimates for the non-linear bond-based peridynamic model from Lukas Pflug, Michael Stingl, and
Max Zetzmann, *On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based
Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».vecStretch`, `Papers.«arxiv-2610.13355».vecDir`,
  `Papers.«arxiv-2610.13355».bondStretch`, `Papers.«arxiv-2610.13355».IsSubcriticalBond`,
  `Papers.«arxiv-2610.13355».bondDir`: relative and pointwise bond stretches, sub-critical bond
  predicate, and deformed bond direction vectors.
- `Papers.«arxiv-2610.13355».vecDirRepl`, `Papers.«arxiv-2610.13355».bondDirRepl`: sub-critical
  bond direction replacement eliminating singularities at degenerate bonds.
- `Papers.«arxiv-2610.13355».abs_vecStretch_sub_le`,
  `Papers.«arxiv-2610.13355».abs_min_vecStretch_sub_le`,
  `Papers.«arxiv-2610.13355».abs_forceScalar_vecStretch_sub_le`,
  `Papers.«arxiv-2610.13355».norm_vecDir_sub_le`,
  `Papers.«arxiv-2610.13355».norm_bondForceTerm_sub_le`: general two-bond kinematic and
  three-factor force-term difference estimates.
- `Papers.«arxiv-2610.13355».abs_bondStretch_sub_basepoint_le`,
  `Papers.«arxiv-2610.13355».abs_forceScalar_bondStretch_sub_basepoint_le`,
  `Papers.«arxiv-2610.13355».norm_bondDir_sub_basepoint_le`,
  `Papers.«arxiv-2610.13355».norm_bondForceTerm_sub_basepoint_le`: two-basepoint difference
  bounds comparing bonds $x' - x$ and $x' - \hat{x}$ sharing a common interaction point $x'$.

## Source correspondence

- Bond stretch, deformed bond direction, and sub-critical bonds: Section 2 (`cnt/contmod.tex`).
- Two-bond difference bounds and sub-critical direction replacement: Section 3
  (`cnt/semidiscr.tex`).
- Two-basepoint stretch, force, direction, and force-term difference bounds: Section 5
  (`cnt/propcontsol.tex`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_13355

/-! ### Bond kinematics and elementary bounds -/

/-- Relative bond stretch $\|du + dx\|_2 / \|dx\|_2 - 1$ associated with relative displacement
$du \in \mathbb{R}^d$ and reference bond vector $dx \in \mathbb{R}^d$. -/
noncomputable def vecStretch {d : ℕ} (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp 2 du + dx‖ / ‖dx‖ - 1

/-- Explicit formula for `vecStretch`. -/
theorem vecStretch_def {d : ℕ} (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) :
    vecStretch du dx = ‖WithLp.toLp 2 du + dx‖ / ‖dx‖ - 1 := by rfl

/-- Deformed bond unit-direction vector $(du + dx) / \|du + dx\|_2$, evaluating to $0$ when the
deformed bond $du + dx$ vanishes. -/
noncomputable def vecDir {d : ℕ} (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (‖WithLp.toLp 2 du + dx‖)⁻¹ • (du + WithLp.ofLp dx)

/-- Explicit formula for `vecDir`. -/
theorem vecDir_def {d : ℕ} (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) :
    vecDir du dx = (‖WithLp.toLp 2 du + dx‖)⁻¹ • (du + WithLp.ofLp dx) := by rfl

/-- Continuous bond stretch $\mathcal{S}(u, x', x) = \|u(x') - u(x) + x' - x\|_2 / \|x' - x\|_2 - 1$
for a displacement field $u$. -/
noncomputable def bondStretch {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vecStretch (u x' - u x) (x' - x)

/-- Explicit unfolding formula for `bondStretch`. -/
theorem bondStretch_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    bondStretch u x' x = vecStretch (u x' - u x) (x' - x) := by rfl

/-- Predicate expressing that the bond $x' - x$ at $x$ is sub-critical under displacement $u$,
meaning $\mathcal{S}(u, x', x) < S^-_1$. -/
def IsSubcriticalBond {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) (x' x : EuclideanSpace ℝ (Fin d)) : Prop :=
  bondStretch u x' x < th.sNeg1

/-- Characterization of `IsSubcriticalBond` via the critical threshold $S^-_1$. -/
@[simp]
theorem isSubcriticalBond_iff {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) (x' x : EuclideanSpace ℝ (Fin d)) :
    IsSubcriticalBond th u x' x ↔ bondStretch u x' x < th.sNeg1 := by rfl

/-- Deformed bond direction $e(u, x', x)$ for a displacement field $u$, vanishing on degenerate
bonds where $u(x') - u(x) + x' - x = 0$. -/
noncomputable def bondDir {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  vecDir (u x' - u x) (x' - x)

/-- Explicit unfolding formula for `bondDir`. -/
theorem bondDir_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    bondDir u x' x = vecDir (u x' - u x) (x' - x) := by rfl

/-- On a degenerate bond with $u(x') - u(x) + x' - x = 0$, the direction vector `bondDir` is $0$. -/
theorem bondDir_of_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    {x' x : EuclideanSpace ℝ (Fin d)} (h : WithLp.toLp 2 (u x' - u x) + (x' - x) = 0) :
    bondDir u x' x = 0 := by
  rw [bondDir, vecDir, h]
  simp

/-- On a non-degenerate bond with $u(x') - u(x) + x' - x \ne 0$, the direction vector `bondDir`
has unit Euclidean norm. -/
theorem bondDir_of_ne_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    {x' x : EuclideanSpace ℝ (Fin d)} (h : WithLp.toLp 2 (u x' - u x) + (x' - x) ≠ 0) :
    ‖WithLp.toLp 2 (bondDir u x' x)‖ = 1 := by
  have heqw : WithLp.toLp 2 (u x' - u x + WithLp.ofLp (x' - x)) =
      WithLp.toLp 2 (u x' - u x) + (x' - x) := by simp
  rw [bondDir, vecDir, WithLp.toLp_smul, heqw, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Zero relative displacement produces zero stretch on any non-zero reference bond. -/
theorem vecStretch_zero_left {d : ℕ} {dx : EuclideanSpace ℝ (Fin d)} (hdx : dx ≠ 0) :
    vecStretch 0 dx = 0 := by
  simp [vecStretch, div_self (norm_ne_zero_iff.mpr hdx)]

/-- The zero displacement field has zero bond stretch for all distinct points $x' \ne x$. -/
theorem bondStretch_zero {d : ℕ} {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) :
    bondStretch 0 x' x = 0 := by
  simpa [bondStretch] using vecStretch_zero_left (sub_ne_zero.mpr hne)

/-- Every non-zero reference bond satisfies $\mathrm{vecStretch}(du, dx) \ge -1$. -/
theorem neg_one_le_vecStretch {d : ℕ} (du : Fin d → ℝ) {dx : EuclideanSpace ℝ (Fin d)}
    (hdx : dx ≠ 0) : -1 ≤ vecStretch du dx := by
  have h : 0 ≤ ‖WithLp.toLp 2 du + dx‖ / ‖dx‖ :=
    div_nonneg (norm_nonneg _) (norm_pos_iff.mpr hdx).le
  linarith [vecStretch_def du dx]

/-- Every bond between distinct points $x' \ne x$ satisfies $\mathcal{S}(u, x', x) \ge -1$. -/
theorem neg_one_le_bondStretch {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) :
    -1 ≤ bondStretch u x' x :=
  neg_one_le_vecStretch (u x' - u x) (sub_ne_zero.mpr hne)

/-- The $\ell^\infty$ norm of the deformed direction vector is at most $1$. -/
theorem norm_vecDir_le_one {d : ℕ} (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) :
    ‖vecDir du dx‖ ≤ 1 := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du + dx
  have hw_of : du + WithLp.ofLp dx = WithLp.ofLp w := rfl
  by_cases hw : w = 0
  · have hw0 : WithLp.toLp 2 du + dx = 0 := hw
    simp [vecDir, hw0]
  · calc ‖vecDir du dx‖
        = ‖w‖⁻¹ * ‖WithLp.ofLp w‖ := by
          have hw_eq : WithLp.toLp 2 du + dx = w := rfl
          rw [vecDir, hw_eq, hw_of, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      _ ≤ ‖w‖⁻¹ * ‖w‖ :=
          mul_le_mul_of_nonneg_left (norm_ofLp_le w) (inv_nonneg.mpr (norm_nonneg w))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

/-- The $\ell^\infty$ norm of `bondDir u x' x` is at most $1$. -/
theorem norm_bondDir_le_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ‖bondDir u x' x‖ ≤ 1 :=
  norm_vecDir_le_one (u x' - u x) (x' - x)

/-! ### General two-bond difference estimates -/

/-- Two-bond stretch difference bound in terms of relative displacement difference and reference
bond perturbation. -/
theorem abs_vecStretch_sub_le {d : ℕ} {du₁ du₂ : Fin d → ℝ}
    {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)} (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) :
    |vecStretch du₁ dx₁ - vecStretch du₂ dx₂| ≤
      Real.sqrt d / ‖dx₂‖ *
        (‖du₁ - du₂‖ + (vecStretch du₁ dx₁ + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  let w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₁ + dx₁
  let w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₂ + dx₂
  have hn₁ : 0 < ‖dx₁‖ := norm_pos_iff.mpr hdx₁
  have hn₂ : 0 < ‖dx₂‖ := norm_pos_iff.mpr hdx₂
  have hrew : vecStretch du₁ dx₁ - vecStretch du₂ dx₂ =
      ((‖w₁‖ - ‖w₂‖) + (‖w₁‖ / ‖dx₁‖) * (‖dx₂‖ - ‖dx₁‖)) / ‖dx₂‖ := by
    simp only [vecStretch, w₁, w₂]
    field_simp
    ring
  have hw_diff : |‖w₁‖ - ‖w₂‖| ≤ ‖WithLp.toLp 2 (du₁ - du₂)‖ + ‖dx₁ - dx₂‖ := by
    have hsub : w₁ - w₂ = WithLp.toLp 2 (du₁ - du₂) + (dx₁ - dx₂) := by
      simp [w₁, w₂]
      abel
    exact (abs_norm_sub_norm_le w₁ w₂).trans (hsub ▸ norm_add_le _ _)
  have hdx_diff : |‖dx₂‖ - ‖dx₁‖| ≤ ‖dx₁ - dx₂‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le dx₁ dx₂
  have hs₁ : ‖w₁‖ / ‖dx₁‖ = vecStretch du₁ dx₁ + 1 := by simp [vecStretch, w₁]
  have hs₁_nn : 0 ≤ vecStretch du₁ dx₁ + 1 := by linarith [neg_one_le_vecStretch du₁ hdx₁]
  have hnum : |(‖w₁‖ - ‖w₂‖) + (‖w₁‖ / ‖dx₁‖) * (‖dx₂‖ - ‖dx₁‖)| ≤
      Real.sqrt d * (‖du₁ - du₂‖ + (vecStretch du₁ dx₁ + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
    calc |(‖w₁‖ - ‖w₂‖) + (‖w₁‖ / ‖dx₁‖) * (‖dx₂‖ - ‖dx₁‖)|
        ≤ |‖w₁‖ - ‖w₂‖| + |‖w₁‖ / ‖dx₁‖| * |‖dx₂‖ - ‖dx₁‖| := by
          simpa [abs_mul] using abs_add_le (‖w₁‖ - ‖w₂‖) ((‖w₁‖ / ‖dx₁‖) * (‖dx₂‖ - ‖dx₁‖))
      _ ≤ (‖WithLp.toLp 2 (du₁ - du₂)‖ + ‖dx₁ - dx₂‖) +
            (vecStretch du₁ dx₁ + 1) * ‖dx₁ - dx₂‖ := by
          rw [hs₁, abs_of_nonneg hs₁_nn]
          exact add_le_add hw_diff (mul_le_mul_of_nonneg_left hdx_diff hs₁_nn)
      _ = ‖WithLp.toLp 2 (du₁ - du₂)‖ + (vecStretch du₁ dx₁ + 2) * ‖dx₁ - dx₂‖ := by ring
      _ ≤ Real.sqrt d * ‖du₁ - du₂‖ +
            (vecStretch du₁ dx₁ + 2) * (Real.sqrt d * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
          refine add_le_add (norm_toLp_le _) (mul_le_mul_of_nonneg_left ?_ (by linarith))
          simpa using norm_toLp_le (WithLp.ofLp (dx₁ - dx₂))
      _ = Real.sqrt d *
            (‖du₁ - du₂‖ + (vecStretch du₁ dx₁ + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by ring
  rw [hrew, abs_div, abs_of_pos hn₂]
  exact (div_le_div_of_nonneg_right hnum hn₂.le).trans_eq (by ring)

/-- Truncated two-bond stretch difference bound replacing the state-dependent stretch prefactor
with a uniform cap $M + 2$ for any $M \ge -1$. -/
theorem abs_min_vecStretch_sub_le {d : ℕ} {du₁ du₂ : Fin d → ℝ}
    {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)} (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0)
    {M : ℝ} (hM : -1 ≤ M) :
    |min (vecStretch du₁ dx₁) M - min (vecStretch du₂ dx₂) M| ≤
      Real.sqrt d / ‖dx₂‖ *
        (‖du₁ - du₂‖ + (M + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  set s₁ := vecStretch du₁ dx₁
  set s₂ := vecStretch du₂ dx₂
  set R := Real.sqrt d / ‖dx₂‖ * (‖du₁ - du₂‖ + (M + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖)
  have hn₁ : 0 < ‖dx₁‖ := norm_pos_iff.mpr hdx₁
  have hn₂ : 0 < ‖dx₂‖ := norm_pos_iff.mpr hdx₂
  have hR_nn : 0 ≤ R :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg d) hn₂.le)
      (add_nonneg (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _)))
  have h_of_s₁_le : s₁ ≤ M → |s₁ - s₂| ≤ R := fun hs₁M ↦
    (abs_vecStretch_sub_le hdx₁ hdx₂).trans <|
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) _)
        (div_nonneg (Real.sqrt_nonneg d) hn₂.le)
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · by_cases hs₂ : M ≤ s₂
    · rw [min_eq_right hs₂]
      linarith [min_le_right s₁ M]
    · push Not at hs₂
      rw [min_eq_left hs₂.le]
      by_cases hs₁ : s₁ ≤ M
      · rw [min_eq_left hs₁]
        exact (le_abs_self _).trans (h_of_s₁_le hs₁)
      · push Not at hs₁
        rw [min_eq_right hs₁.le]
        let w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₁ + dx₁
        let w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₂ + dx₂
        have hw₁_gt : (M + 1) * ‖dx₁‖ ≤ ‖w₁‖ := by
          have : M ≤ ‖w₁‖ / ‖dx₁‖ - 1 := hs₁.le
          rwa [le_sub_iff_add_le, le_div_iff₀ hn₁] at this
        have hdx_tri : ‖dx₂‖ - ‖dx₁ - dx₂‖ ≤ ‖dx₁‖ := by
          linarith [norm_sub_norm_le dx₂ dx₁, norm_sub_rev dx₂ dx₁]
        have hw_tri : ‖w₁‖ ≤ ‖w₂‖ + ‖WithLp.toLp 2 (du₁ - du₂)‖ + ‖dx₁ - dx₂‖ := by
          have hsub : w₁ = w₂ + WithLp.toLp 2 (du₁ - du₂) + (dx₁ - dx₂) := by
            simp [w₁, w₂]
            abel
          rw [hsub]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hprod : (M - s₂) * ‖dx₂‖ ≤
            Real.sqrt d * (‖du₁ - du₂‖ + (M + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
          have hs₂_eq : (M - s₂) * ‖dx₂‖ = (M + 1) * ‖dx₂‖ - ‖w₂‖ := by
            have : s₂ = ‖w₂‖ / ‖dx₂‖ - 1 := rfl
            rw [this]
            field_simp
            ring
          have hM1 : 0 ≤ M + 1 := by linarith
          have hstep1 : (M + 1) * (‖dx₂‖ - ‖dx₁ - dx₂‖) ≤ (M + 1) * ‖dx₁‖ :=
            mul_le_mul_of_nonneg_left hdx_tri hM1
          have hdu_lp : ‖WithLp.toLp 2 (du₁ - du₂)‖ ≤ Real.sqrt d * ‖du₁ - du₂‖ := norm_toLp_le _
          have hdx_lp : ‖dx₁ - dx₂‖ ≤ Real.sqrt d * ‖WithLp.ofLp (dx₁ - dx₂)‖ := by
            simpa using norm_toLp_le (WithLp.ofLp (dx₁ - dx₂))
          have hM2 : (M + 2) * ‖dx₁ - dx₂‖ ≤
              (M + 2) * (Real.sqrt d * ‖WithLp.ofLp (dx₁ - dx₂)‖) :=
            mul_le_mul_of_nonneg_left hdx_lp (by linarith)
          linarith
        have hR_eq : R =
            Real.sqrt d * (‖du₁ - du₂‖ + (M + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) / ‖dx₂‖ := by ring
        rw [hR_eq]
        exact (le_div_iff₀ hn₂).mpr hprod
  · by_cases hs₁ : M ≤ s₁
    · rw [min_eq_right hs₁]
      linarith [min_le_right s₂ M]
    · push Not at hs₁
      rw [min_eq_left hs₁.le]
      have hle : min s₂ M - s₁ ≤ |s₁ - s₂| := by
        linarith [min_le_left s₂ M, neg_abs_le (s₁ - s₂)]
      exact hle.trans (h_of_s₁_le hs₁.le)

/-- Difference bound for the relaxed force scalar evaluated on two bonds, with $\|dx_2\|_2^{-1}$
weight and uniform stretch factor $S^+_1 + 2$. -/
theorem abs_forceScalar_vecStretch_sub_le {d : ℕ} (th : StretchThresholds)
    {du₁ du₂ : Fin d → ℝ} {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) :
    |forceScalar th (vecStretch du₁ dx₁) - forceScalar th (vecStretch du₂ dx₂)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖dx₂‖) *
        (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  rw [← forceScalar_min_sPos1 th (vecStretch du₁ dx₁),
    ← forceScalar_min_sPos1 th (vecStretch du₂ dx₂)]
  calc |forceScalar th (min (vecStretch du₁ dx₁) th.sPos1) -
          forceScalar th (min (vecStretch du₂ dx₂) th.sPos1)|
      ≤ constitutiveLipConst th *
          |min (vecStretch du₁ dx₁) th.sPos1 - min (vecStretch du₂ dx₂) th.sPos1| :=
        abs_forceScalar_sub_le th _ _
    _ ≤ constitutiveLipConst th *
          (Real.sqrt d / ‖dx₂‖ *
            (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖)) :=
        mul_le_mul_of_nonneg_left
          (abs_min_vecStretch_sub_le hdx₁ hdx₂ th.neg_one_lt_sPos1.le)
          (constitutiveLipConst_pos th).le
    _ = constitutiveLipConst th * (Real.sqrt d / ‖dx₂‖) *
          (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by ring

/-- Symmetric difference bound for the relaxed force scalar evaluated on two bonds, with
$\|dx_1\|_2^{-1}$ weight and uniform stretch factor $S^+_1 + 2$. -/
theorem abs_forceScalar_vecStretch_sub_le_left {d : ℕ} (th : StretchThresholds)
    {du₁ du₂ : Fin d → ℝ} {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) :
    |forceScalar th (vecStretch du₁ dx₁) - forceScalar th (vecStretch du₂ dx₂)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖dx₁‖) *
        (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  have hdx_neg : WithLp.ofLp (dx₁ - dx₂) = -WithLp.ofLp (dx₂ - dx₁) := by simp [sub_eq_add_neg]
  rw [abs_sub_comm, norm_sub_rev du₁ du₂, hdx_neg, norm_neg]
  exact abs_forceScalar_vecStretch_sub_le th hdx₂ hdx₁

/-- Two-bond difference bound for deformed unit-direction vectors when both deformed bonds are
non-degenerate. -/
theorem norm_vecDir_sub_le {d : ℕ} [NeZero d] {du₁ du₂ : Fin d → ℝ}
    {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)} (hdx₁ : dx₁ ≠ 0)
    (hnd₁ : WithLp.toLp 2 du₁ + dx₁ ≠ 0) (hnd₂ : WithLp.toLp 2 du₂ + dx₂ ≠ 0) :
    ‖vecDir du₁ dx₁ - vecDir du₂ dx₂‖ ≤
      2 * Real.sqrt d / ((vecStretch du₁ dx₁ + 1) * ‖dx₁‖) *
        (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  let w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₁ + dx₁
  let w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 du₂ + dx₂
  let v₁ : Fin d → ℝ := du₁ + WithLp.ofLp dx₁
  let v₂ : Fin d → ℝ := du₂ + WithLp.ofLp dx₂
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hnd₁
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hnd₂
  have hden : (vecStretch du₁ dx₁ + 1) * ‖dx₁‖ = ‖w₁‖ := by
    simp [vecStretch, w₁, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdx₁)]
  have hdecomp : vecDir du₁ dx₁ - vecDir du₂ dx₂ =
      ‖w₁‖⁻¹ • (v₁ - v₂) + ((‖w₂‖ - ‖w₁‖) / (‖w₁‖ * ‖w₂‖)) • v₂ := by
    ext m
    simp only [vecDir, w₁, w₂, v₁, v₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ‖WithLp.toLp 2 du₁ + dx₁‖ ≠ 0 := hw₁_pos.ne'
    have h2 : ‖WithLp.toLp 2 du₂ + dx₂‖ ≠ 0 := hw₂_pos.ne'
    field_simp
    ring
  have hv_diff : ‖v₁ - v₂‖ ≤ ‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖ := by
    have hv_eq : v₁ - v₂ = (du₁ - du₂) + WithLp.ofLp (dx₁ - dx₂) := by
      simp [v₁, v₂]
      abel
    exact hv_eq ▸ norm_add_le _ _
  have hw_diff : |‖w₂‖ - ‖w₁‖| ≤ Real.sqrt d * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
    have hsub : w₁ - w₂ = WithLp.toLp 2 (du₁ - du₂) + (dx₁ - dx₂) := by
      simp [w₁, w₂]
      abel
    calc |‖w₂‖ - ‖w₁‖|
        = |‖w₁‖ - ‖w₂‖| := abs_sub_comm _ _
      _ ≤ ‖w₁ - w₂‖ := abs_norm_sub_norm_le w₁ w₂
      _ ≤ ‖WithLp.toLp 2 (du₁ - du₂)‖ + ‖dx₁ - dx₂‖ := hsub ▸ norm_add_le _ _
      _ ≤ Real.sqrt d * ‖du₁ - du₂‖ + Real.sqrt d * ‖WithLp.ofLp (dx₁ - dx₂)‖ :=
          add_le_add (norm_toLp_le _) (by simpa using norm_toLp_le (WithLp.ofLp (dx₁ - dx₂)))
      _ = Real.sqrt d * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by ring
  have hv₂_le : ‖v₂‖ ≤ ‖w₂‖ := norm_ofLp_le w₂
  have hd1 : 1 ≤ Real.sqrt d := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
    simpa using Real.sqrt_le_sqrt hd
  rw [hden, hdecomp]
  calc ‖‖w₁‖⁻¹ • (v₁ - v₂) + ((‖w₂‖ - ‖w₁‖) / (‖w₁‖ * ‖w₂‖)) • v₂‖
      ≤ ‖‖w₁‖⁻¹ • (v₁ - v₂)‖ + ‖((‖w₂‖ - ‖w₁‖) / (‖w₁‖ * ‖w₂‖)) • v₂‖ := norm_add_le _ _
    _ = ‖w₁‖⁻¹ * ‖v₁ - v₂‖ + (|‖w₂‖ - ‖w₁‖| / (‖w₁‖ * ‖w₂‖)) * ‖v₂‖ := by
        simp [norm_smul]
    _ ≤ ‖w₁‖⁻¹ * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) +
          ‖w₁‖⁻¹ * |‖w₂‖ - ‖w₁‖| := by
        refine add_le_add (mul_le_mul_of_nonneg_left hv_diff (inv_nonneg.mpr hw₁_pos.le)) ?_
        calc (|‖w₂‖ - ‖w₁‖| / (‖w₁‖ * ‖w₂‖)) * ‖v₂‖
            ≤ (|‖w₂‖ - ‖w₁‖| / (‖w₁‖ * ‖w₂‖)) * ‖w₂‖ :=
              mul_le_mul_of_nonneg_left hv₂_le (by positivity)
          _ = ‖w₁‖⁻¹ * |‖w₂‖ - ‖w₁‖| := by
              field_simp [hw₁_pos.ne', hw₂_pos.ne']
    _ ≤ ‖w₁‖⁻¹ * (Real.sqrt d * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖)) +
          ‖w₁‖⁻¹ * (Real.sqrt d * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hw_diff (inv_nonneg.mpr hw₁_pos.le))
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw₁_pos.le)
        exact (one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right hd1 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = 2 * Real.sqrt d / ‖w₁‖ * (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by ring

/-! ### Sub-critical direction replacement and three-factor bond-force bounds -/

/-- Sub-critical bond direction replacement $e_b(a)$, returning `vecDir du dx` when the evaluated
bond has stretch $\ge S^-_1$ and falling back to `vecDir du_ref dx_ref` on sub-critical bonds. -/
noncomputable def vecDirRepl {d : ℕ} (th : StretchThresholds)
    (du_ref : Fin d → ℝ) (dx_ref : EuclideanSpace ℝ (Fin d))
    (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  if th.sNeg1 ≤ vecStretch du dx then vecDir du dx else vecDir du_ref dx_ref

/-- Explicit formula for `vecDirRepl`. -/
theorem vecDirRepl_def {d : ℕ} (th : StretchThresholds)
    (du_ref : Fin d → ℝ) (dx_ref : EuclideanSpace ℝ (Fin d))
    (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) :
    vecDirRepl th du_ref dx_ref du dx =
      if th.sNeg1 ≤ vecStretch du dx then vecDir du dx else vecDir du_ref dx_ref := by rfl

/-- Multiplying by $g(\mathrm{vecStretch}(du, dx))$ makes `vecDirRepl` agree identically with
`vecDir`, since $g$ vanishes on sub-critical bonds. -/
theorem forceScalar_smul_vecDirRepl_eq {d : ℕ} (th : StretchThresholds)
    (du_ref : Fin d → ℝ) (dx_ref : EuclideanSpace ℝ (Fin d))
    (du : Fin d → ℝ) (dx : EuclideanSpace ℝ (Fin d)) :
    forceScalar th (vecStretch du dx) • vecDirRepl th du_ref dx_ref du dx =
      forceScalar th (vecStretch du dx) • vecDir du dx := by
  by_cases hs : th.sNeg1 ≤ vecStretch du dx
  · simp [vecDirRepl, hs]
  · rw [forceScalar_of_le_sNeg1 (le_of_not_ge hs), zero_smul, zero_smul]

/-- Global force-weighted direction-difference bound eliminating degenerate and sub-critical
bonds via `vecDirRepl`. -/
theorem abs_forceScalar_mul_norm_vecDir_sub_vecDirRepl_le {d : ℕ} (th : StretchThresholds)
    {du₁ du₂ : Fin d → ℝ} {dx₁ : EuclideanSpace ℝ (Fin d)} (dx₂ : EuclideanSpace ℝ (Fin d))
    (hdx₁ : dx₁ ≠ 0) :
    |forceScalar th (vecStretch du₁ dx₁)| *
        ‖vecDir du₁ dx₁ - vecDirRepl th du₁ dx₁ du₂ dx₂‖ ≤
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
        (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  have h_rhs_nn : 0 ≤ forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
      (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) :=
    mul_nonneg (mul_nonneg (forceScalarMax_pos th).le
      (div_nonneg (by positivity)
        (mul_nonneg th.sNeg1_add_one_pos.le (norm_nonneg dx₁))))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hs₁ : th.sNeg1 ≤ vecStretch du₁ dx₁
  · by_cases hs₂ : th.sNeg1 ≤ vecStretch du₂ dx₂
    · have : NeZero d := ⟨by rintro rfl; exact hdx₁ (Subsingleton.elim _ _)⟩
      have hnd₁ : WithLp.toLp 2 du₁ + dx₁ ≠ 0 := by
        intro h0
        have : vecStretch du₁ dx₁ = -1 := by simp [vecStretch, h0]
        linarith [th.gt_neg_one]
      have hnd₂ : WithLp.toLp 2 du₂ + dx₂ ≠ 0 := by
        intro h0
        have : vecStretch du₂ dx₂ = -1 := by simp [vecStretch, h0]
        linarith [th.gt_neg_one]
      rw [vecDirRepl, ite_eq_left_iff.mpr fun h ↦ absurd hs₂ h]
      have hdir := norm_vecDir_sub_le hdx₁ hnd₁ hnd₂
      have hden_le : (th.sNeg1 + 1) * ‖dx₁‖ ≤ (vecStretch du₁ dx₁ + 1) * ‖dx₁‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg dx₁)
      have hdir' : ‖vecDir du₁ dx₁ - vecDir du₂ dx₂‖ ≤
          (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
            (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) :=
        hdir.trans <| mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos th.sNeg1_add_one_pos (norm_pos_iff.mpr hdx₁)) hden_le)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      calc |forceScalar th (vecStretch du₁ dx₁)| * ‖vecDir du₁ dx₁ - vecDir du₂ dx₂‖
          ≤ forceScalarMax th *
              ((2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
                (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖)) :=
            mul_le_mul (abs_forceScalar_le th _) hdir' (norm_nonneg _) (forceScalarMax_pos th).le
        _ = forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
              (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by ring
    · rw [vecDirRepl, ite_eq_right_iff.mpr fun h ↦ absurd h hs₂, sub_self, norm_zero, mul_zero]
      exact h_rhs_nn
  · rw [forceScalar_of_le_sNeg1 (le_of_not_ge hs₁), abs_zero, zero_mul]
    exact h_rhs_nn

/-- Three-factor bond-force difference estimate bounding
$\|g(\mathcal{S}_1)\mu(\mathrm{sup}_1)e_1 - g(\mathcal{S}_2)\mu(\mathrm{sup}_2)e_2\|_\infty$
uniformly across degenerate and non-degenerate bonds. -/
theorem norm_bondForceTerm_sub_le {d : ℕ} (th : StretchThresholds)
    {du₁ du₂ : Fin d → ℝ} {dx₁ dx₂ : EuclideanSpace ℝ (Fin d)}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (sup₁ sup₂ : ℝ) :
    ‖(forceScalar th (vecStretch du₁ dx₁) * damageFunc th sup₁) • vecDir du₁ dx₁ -
      (forceScalar th (vecStretch du₂ dx₂) * damageFunc th sup₂) • vecDir du₂ dx₂‖ ≤
      constitutiveLipConst th * (Real.sqrt d / ‖dx₁‖) *
        (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) +
      forceScalarMax th * constitutiveLipConst th *
        |min sup₁ th.sPos1 - min sup₂ th.sPos1| +
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
        (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
  set g₁ := forceScalar th (vecStretch du₁ dx₁)
  set g₂ := forceScalar th (vecStretch du₂ dx₂)
  set m₁ := damageFunc th sup₁
  set m₂ := damageFunc th sup₂
  set e₁ := vecDir du₁ dx₁
  set er₂ := vecDirRepl th du₁ dx₁ du₂ dx₂
  have hrepl : (g₂ * m₂) • vecDir du₂ dx₂ = (g₂ * m₂) • er₂ := by
    rw [mul_comm g₂ m₂, mul_smul, mul_smul]
    exact congrArg (m₂ • ·) (forceScalar_smul_vecDirRepl_eq th du₁ dx₁ du₂ dx₂).symm
  have hsplit : (g₁ * m₁) • e₁ - (g₂ * m₂) • er₂ =
      ((g₁ - g₂) * m₂) • er₂ + (g₁ * (m₁ - m₂)) • er₂ + (g₁ * m₁) • (e₁ - er₂) := by
    ext k
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have her₂_le : ‖er₂‖ ≤ 1 := by
    dsimp [er₂, vecDirRepl]
    split_ifs <;> exact norm_vecDir_le_one _ _
  have hm₁_abs : |m₁| ≤ 1 := abs_damageFunc_le_one th sup₁
  have hm₂_abs : |m₂| ≤ 1 := abs_damageFunc_le_one th sup₂
  have ht₁ : ‖((g₁ - g₂) * m₂) • er₂‖ ≤
      constitutiveLipConst th * (Real.sqrt d / ‖dx₁‖) *
        (‖du₁ - du₂‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
    calc ‖((g₁ - g₂) * m₂) • er₂‖
        = |g₁ - g₂| * (|m₂| * ‖er₂‖) := by rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      _ ≤ |g₁ - g₂| * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg m₂, norm_nonneg er₂]) (abs_nonneg _)
      _ = |g₁ - g₂| := mul_one _
      _ ≤ _ := abs_forceScalar_vecStretch_sub_le_left th hdx₁ hdx₂
  have ht₂ : ‖(g₁ * (m₁ - m₂)) • er₂‖ ≤
      forceScalarMax th * constitutiveLipConst th * |min sup₁ th.sPos1 - min sup₂ th.sPos1| := by
    have hm_diff :
        |m₁ - m₂| ≤ constitutiveLipConst th * |min sup₁ th.sPos1 - min sup₂ th.sPos1| := by
      simpa [m₁, m₂, damageFunc_min_sPos1] using
        abs_damageFunc_sub_le th (min sup₁ th.sPos1) (min sup₂ th.sPos1)
    calc ‖(g₁ * (m₁ - m₂)) • er₂‖
        = |g₁| * |m₁ - m₂| * ‖er₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ |g₁| * |m₁ - m₂| * 1 :=
          mul_le_mul_of_nonneg_left her₂_le (by positivity)
      _ = |g₁| * |m₁ - m₂| := mul_one _
      _ ≤ forceScalarMax th *
            (constitutiveLipConst th * |min sup₁ th.sPos1 - min sup₂ th.sPos1|) :=
          mul_le_mul (abs_forceScalar_le th _) hm_diff (abs_nonneg _) (forceScalarMax_pos th).le
      _ = forceScalarMax th * constitutiveLipConst th *
            |min sup₁ th.sPos1 - min sup₂ th.sPos1| := by ring
  have ht₃ : ‖(g₁ * m₁) • (e₁ - er₂)‖ ≤
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖dx₁‖)) *
        (‖du₁ - du₂‖ + ‖WithLp.ofLp (dx₁ - dx₂)‖) := by
    calc ‖(g₁ * m₁) • (e₁ - er₂)‖
        = |m₁| * (|g₁| * ‖e₁ - er₂‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          ring
      _ ≤ 1 * (|g₁| * ‖e₁ - er₂‖) :=
          mul_le_mul_of_nonneg_right hm₁_abs (by positivity)
      _ = |g₁| * ‖e₁ - er₂‖ := one_mul _
      _ ≤ _ := abs_forceScalar_mul_norm_vecDir_sub_vecDirRepl_le th dx₂ hdx₁
  rw [hrepl, hsplit]
  calc ‖((g₁ - g₂) * m₂) • er₂ + (g₁ * (m₁ - m₂)) • er₂ + (g₁ * m₁) • (e₁ - er₂)‖
      ≤ ‖((g₁ - g₂) * m₂) • er₂ + (g₁ * (m₁ - m₂)) • er₂‖ + ‖(g₁ * m₁) • (e₁ - er₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖((g₁ - g₂) * m₂) • er₂‖ + ‖(g₁ * (m₁ - m₂)) • er₂‖ + ‖(g₁ * m₁) • (e₁ - er₂)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add ht₁ ht₂) ht₃

/-! ### Two-basepoint difference estimates for spatial regularity -/

/-- Two-basepoint sub-critical bond direction replacement $e_x(u, x', \hat{x})$, returning
`bondDir u x' xHat` when $\mathcal{S}(u, x', \hat{x}) \ge S^-_1$ and falling back to
`bondDir u x' x` on sub-critical bonds. -/
noncomputable def bondDirRepl {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x x' xHat : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  vecDirRepl th (u x' - u x) (x' - x) (u x' - u xHat) (x' - xHat)

/-- Explicit formula for `bondDirRepl`. -/
theorem bondDirRepl_def {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x x' xHat : EuclideanSpace ℝ (Fin d)) :
    bondDirRepl th u x x' xHat =
      if th.sNeg1 ≤ bondStretch u x' xHat then bondDir u x' xHat else bondDir u x' x := by rfl

/-- Multiplying by $g(\mathcal{S}(u, x', \hat{x}))$ makes `bondDirRepl` agree identically with
`bondDir u x' xHat`. -/
theorem forceScalar_smul_bondDirRepl_eq {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x x' xHat : EuclideanSpace ℝ (Fin d)) :
    forceScalar th (bondStretch u x' xHat) • bondDirRepl th u x x' xHat =
      forceScalar th (bondStretch u x' xHat) • bondDir u x' xHat :=
  forceScalar_smul_vecDirRepl_eq th (u x' - u x) (x' - x) (u x' - u xHat) (x' - xHat)

private theorem norm_rel_disp_sub {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x xHat : EuclideanSpace ℝ (Fin d)) :
    ‖(u x' - u x) - (u x' - u xHat)‖ = ‖u x - u xHat‖ := by
  have h : (u x' - u x) - (u x' - u xHat) = -(u x - u xHat) := by abel
  rw [h, norm_neg]

private theorem norm_rel_bond_sub {d : ℕ} (x' x xHat : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp ((x' - x) - (x' - xHat))‖ = ‖WithLp.ofLp (x - xHat)‖ := by
  have h : WithLp.ofLp ((x' - x) - (x' - xHat)) = -WithLp.ofLp (x - xHat) := by
    simp [sub_eq_add_neg]
    abel
  rw [h, norm_neg]

/-- Two-basepoint bond-stretch difference bound with $\|x' - x\|_2^{-1}$ weight and
$\mathcal{S}(u, x', \hat{x}) + 2$ prefactor. -/
theorem abs_bondStretch_sub_basepoint_le {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |bondStretch u x' x - bondStretch u x' xHat| ≤
      Real.sqrt d / ‖x' - x‖ *
        (‖u x - u xHat‖ + (bondStretch u x' xHat + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_vecStretch_sub_le (du₁ := u x' - u xHat) (du₂ := u x' - u x)
    (sub_ne_zero.mpr hxHat) (sub_ne_zero.mpr hx)
  rw [abs_sub_comm, norm_sub_rev (u x' - u xHat), norm_rel_disp_sub u x' x xHat] at h
  have hbx : ‖WithLp.ofLp ((x' - xHat) - (x' - x))‖ = ‖WithLp.ofLp (x - xHat)‖ := by
    have heq : (x' - xHat) - (x' - x) = x - xHat := by abel
    rw [heq]
  rwa [hbx] at h

/-- Two-basepoint bond-stretch difference bound with $\|x' - \hat{x}\|_2^{-1}$ weight and
$\mathcal{S}(u, x', x) + 2$ prefactor. -/
theorem abs_bondStretch_sub_basepoint_le_right {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |bondStretch u x' x - bondStretch u x' xHat| ≤
      Real.sqrt d / ‖x' - xHat‖ *
        (‖u x - u xHat‖ + (bondStretch u x' x + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_vecStretch_sub_le (du₁ := u x' - u x) (du₂ := u x' - u xHat)
    (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hxHat)
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Truncated two-basepoint bond-stretch difference bound with $\|x' - x\|_2^{-1}$ weight for any
cap $M \ge -1$. -/
theorem abs_min_bondStretch_sub_basepoint_le {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    {M : ℝ} (hM : -1 ≤ M) :
    |min (bondStretch u x' x) M - min (bondStretch u x' xHat) M| ≤
      Real.sqrt d / ‖x' - x‖ *
        (‖u x - u xHat‖ + (M + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_min_vecStretch_sub_le (du₁ := u x' - u xHat) (du₂ := u x' - u x)
    (sub_ne_zero.mpr hxHat) (sub_ne_zero.mpr hx) hM
  have hbx : (x' - xHat) - (x' - x) = x - xHat := by abel
  have hdu : (u x' - u xHat) - (u x' - u x) = u x - u xHat := by abel
  rwa [abs_sub_comm, hdu, hbx] at h

/-- Truncated two-basepoint bond-stretch difference bound with $\|x' - \hat{x}\|_2^{-1}$ weight
for any cap $M \ge -1$. -/
theorem abs_min_bondStretch_sub_basepoint_le_right {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    {M : ℝ} (hM : -1 ≤ M) :
    |min (bondStretch u x' x) M - min (bondStretch u x' xHat) M| ≤
      Real.sqrt d / ‖x' - xHat‖ *
        (‖u x - u xHat‖ + (M + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_min_vecStretch_sub_le (du₁ := u x' - u x) (du₂ := u x' - u xHat)
    (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hxHat) hM
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint difference bound for the relaxed force scalar $g(\mathcal{S})$ with
$\|x' - x\|_2^{-1}$ weight. -/
theorem abs_forceScalar_bondStretch_sub_basepoint_le {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |forceScalar th (bondStretch u x' x) - forceScalar th (bondStretch u x' xHat)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
        (‖u x - u xHat‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_forceScalar_vecStretch_sub_le_left th (du₁ := u x' - u x) (du₂ := u x' - u xHat)
    (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hxHat)
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint difference bound for the relaxed force scalar $g(\mathcal{S})$ with
$\|x' - \hat{x}\|_2^{-1}$ weight. -/
theorem abs_forceScalar_bondStretch_sub_basepoint_le_right {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |forceScalar th (bondStretch u x' x) - forceScalar th (bondStretch u x' xHat)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - xHat‖) *
        (‖u x - u xHat‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_forceScalar_vecStretch_sub_le th (du₁ := u x' - u x) (du₂ := u x' - u xHat)
    (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hxHat)
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint deformed bond-direction difference bound with
$((\mathcal{S}(u, x', x) + 1)\|x' - x\|_2)^{-1}$ weight on non-degenerate bonds. -/
theorem norm_bondDir_sub_basepoint_le {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x)
    (hnd : WithLp.toLp 2 (u x' - u x) + (x' - x) ≠ 0)
    (hndHat : WithLp.toLp 2 (u x' - u xHat) + (x' - xHat) ≠ 0) :
    ‖bondDir u x' x - bondDir u x' xHat‖ ≤
      2 * Real.sqrt d / ((bondStretch u x' x + 1) * ‖x' - x‖) *
        (‖u x - u xHat‖ + ‖WithLp.ofLp (x - xHat)‖) := by
  have h := norm_vecDir_sub_le (sub_ne_zero.mpr hx) hnd hndHat
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint deformed bond-direction difference bound with
$((\mathcal{S}(u, x', \hat{x}) + 1)\|x' - \hat{x}\|_2)^{-1}$ weight on non-degenerate bonds. -/
theorem norm_bondDir_sub_basepoint_le_right {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hxHat : x' ≠ xHat)
    (hnd : WithLp.toLp 2 (u x' - u x) + (x' - x) ≠ 0)
    (hndHat : WithLp.toLp 2 (u x' - u xHat) + (x' - xHat) ≠ 0) :
    ‖bondDir u x' x - bondDir u x' xHat‖ ≤
      2 * Real.sqrt d / ((bondStretch u x' xHat + 1) * ‖x' - xHat‖) *
        (‖u x - u xHat‖ + ‖WithLp.ofLp (x - xHat)‖) := by
  have hbx : WithLp.ofLp (x - xHat) = -WithLp.ofLp (xHat - x) := by simp [sub_eq_add_neg]
  rw [norm_sub_rev, norm_sub_rev (u x) (u xHat), hbx, norm_neg]
  exact norm_bondDir_sub_basepoint_le u hxHat hndHat hnd

/-- Two-basepoint force-weighted direction-difference bound using `bondDirRepl`. -/
theorem abs_forceScalar_mul_norm_bondDir_sub_bondDirRepl_le {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x : EuclideanSpace ℝ (Fin d)} (xHat : EuclideanSpace ℝ (Fin d)) (hx : x' ≠ x) :
    |forceScalar th (bondStretch u x' x)| *
        ‖bondDir u x' x - bondDirRepl th u x x' xHat‖ ≤
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖x' - x‖)) *
        (‖u x - u xHat‖ + ‖WithLp.ofLp (x - xHat)‖) := by
  have h := abs_forceScalar_mul_norm_vecDir_sub_vecDirRepl_le th
    (du₁ := u x' - u x) (du₂ := u x' - u xHat) (x' - xHat) (sub_ne_zero.mpr hx)
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint three-factor bond-force difference bound with $\|x' - x\|_2^{-1}$ weight. -/
theorem norm_bondForceTerm_sub_basepoint_le {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    (sup₁ sup₂ : ℝ) :
    ‖(forceScalar th (bondStretch u x' x) * damageFunc th sup₁) • bondDir u x' x -
      (forceScalar th (bondStretch u x' xHat) * damageFunc th sup₂) • bondDir u x' xHat‖ ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
        (‖u x - u xHat‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) +
      forceScalarMax th * constitutiveLipConst th *
        |min sup₁ th.sPos1 - min sup₂ th.sPos1| +
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖x' - x‖)) *
        (‖u x - u xHat‖ + ‖WithLp.ofLp (x - xHat)‖) := by
  have h := norm_bondForceTerm_sub_le th (du₁ := u x' - u x) (du₂ := u x' - u xHat)
    (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hxHat) sup₁ sup₂
  rwa [norm_rel_disp_sub u x' x xHat, norm_rel_bond_sub x' x xHat] at h

/-- Two-basepoint three-factor bond-force difference bound with $\|x' - \hat{x}\|_2^{-1}$
weight. -/
theorem norm_bondForceTerm_sub_basepoint_le_right {d : ℕ} (th : StretchThresholds)
    (u : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    (sup₁ sup₂ : ℝ) :
    ‖(forceScalar th (bondStretch u x' x) * damageFunc th sup₁) • bondDir u x' x -
      (forceScalar th (bondStretch u x' xHat) * damageFunc th sup₂) • bondDir u x' xHat‖ ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - xHat‖) *
        (‖u x - u xHat‖ + (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) +
      forceScalarMax th * constitutiveLipConst th *
        |min sup₁ th.sPos1 - min sup₂ th.sPos1| +
      forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖x' - xHat‖)) *
        (‖u x - u xHat‖ + ‖WithLp.ofLp (x - xHat)‖) := by
  have hbx : WithLp.ofLp (x - xHat) = -WithLp.ofLp (xHat - x) := by simp [sub_eq_add_neg]
  rw [norm_sub_rev, abs_sub_comm (min sup₁ th.sPos1), norm_sub_rev (u x) (u xHat), hbx, norm_neg]
  exact norm_bondForceTerm_sub_basepoint_le th u hxHat hx sup₂ sup₁

end Papers.arxiv_2610_13355
