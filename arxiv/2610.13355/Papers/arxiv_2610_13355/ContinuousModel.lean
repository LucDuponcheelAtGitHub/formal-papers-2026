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

public import Papers.arxiv_2610_13355.JointRep
public import Papers.arxiv_2610_13355.MemoryODE
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous Peridynamic Operator, Global Lipschitz Continuity, and Well-Posedness

This module formalizes the pairwise continuous bond-force density $\mathbf{f}$, the non-local
peridynamic operator $F : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty(\Omega)^d$, its global
Lipschitz continuity on $C^0([-T, 0], L^\infty(\Omega)^d)$, and existence and uniqueness of
solutions in $C^2([0, T], L^\infty(\Omega)^d)$ to the second-order peridynamic evolution equations
from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free
Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage Criterion*
(`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13355.bondForceDensity`, `Papers.arxiv_2610_13355.contEvalZero`,
  `Papers.arxiv_2610_13355.contForceDensity`: pointwise and trajectory-level continuous
  peridynamic bond-force densities, sub-critical bond vanishing, direction-replacement invariance,
  and almost-everywhere spatial integrability.
- `Papers.arxiv_2610_13355.contOperatorRaw`, `Papers.arxiv_2610_13355.contOperator`,
  `Papers.arxiv_2610_13355.contOperator_ae_eq`,
  `Papers.arxiv_2610_13355.contOperator_ae_eq_ptw`,
  `Papers.arxiv_2610_13355.contOperator_zero`: the non-local peridynamic operator
  $F : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty(\Omega)^d$ and its pointwise representative
  identities.
- `Papers.arxiv_2610_13355.contLipConst`,
  `Papers.arxiv_2610_13355.norm_contOperator_sub_le`,
  `Papers.arxiv_2610_13355.lipschitzWith_contOperator`: global Lipschitz continuity of $F$.
- `Papers.arxiv_2610_13355.existsUnique_contReducedSol`,
  `Papers.arxiv_2610_13355.existsUnique_contSecondOrderSol`: existence and uniqueness of reduced
  $C^1$ and second-order $C^2$ solutions to the continuous peridynamic initial-value problem.

## Source correspondence

- Continuous pairwise force density $\mathbf{f}$ (`\label{def:constcont}`,
  `\label{eqn:defcontfinteg}`): Section 2 (`cnt/contmod.tex`, lines 41–45).
- Non-local peridynamic operator $F$ and sub-critical/degenerate bond invariance
  (`\label{eqn:defcontF}`): Section 2 (`cnt/contmod.tex`, lines 46–50).
- Continuous peridynamic evolution problem (`\label{eqn:conteq}`), global Lipschitz estimate, and
  well-posedness on $C^2([0, T], L^\infty(\Omega)^d)$: Section 2 (`cnt/contmod.tex`, lines 65–75
  and 92–96) and Section 3 (`cnt/semidiscr.tex`, lines 105–153).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Pairwise bond-force density and spatial integrability -/

/-- Pointwise pairwise bond-force density
$\omega(\|x' - x\|_2) g(\mathcal{S}(u_0, x', x)) \mu(\mathrm{histSup}(x', x)) e(u_0, x', x)$
evaluated on explicit current-displacement and history-stretch profiles. -/
noncomputable def bondForceDensity {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (ω ‖x' - x‖ * (forceScalar th (bondStretch u0 x' x) * damageFunc th (histSup x' x))) •
    bondDir u0 x' x

/-- Explicit unfolding formula for `bondForceDensity`. -/
theorem bondForceDensity_def {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    bondForceDensity th ω u0 histSup x' x =
      (ω ‖x' - x‖ * (forceScalar th (bondStretch u0 x' x) * damageFunc th (histSup x' x))) •
        bondDir u0 x' x := by rfl

/-- At coinciding points $x' = x$, the pairwise bond-force density vanishes. -/
@[simp]
theorem bondForceDensity_self {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bondForceDensity th ω u0 histSup x x = 0 := by
  rw [bondForceDensity_def, bondDir_of_eq_zero (by simp), smul_zero]

/-- At zero current displacement, the pairwise bond-force density vanishes everywhere. -/
@[simp]
theorem bondForceDensity_zero_disp {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    bondForceDensity th ω 0 histSup x' x = 0 := by
  by_cases hne : x' = x
  · subst hne; exact bondForceDensity_self th ω 0 histSup x'
  · rw [bondForceDensity_def, bondStretch_zero hne, forceScalar_zero, zero_mul, mul_zero, zero_smul]

/-- On any sub-critical bond where $\mathcal{S}(u_0, x', x) < S^-_1$, `bondForceDensity` is $0$. -/
theorem bondForceDensity_eq_zero_of_isSubcriticalBond {d : ℕ} {th : StretchThresholds} (ω : ℝ → ℝ)
    {u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x' x : EuclideanSpace ℝ (Fin d)} (hsub : IsSubcriticalBond th u0 x' x) :
    bondForceDensity th ω u0 histSup x' x = 0 := by
  have hs : bondStretch u0 x' x ≤ th.sNeg1 := ((isSubcriticalBond_iff th u0 x' x).mp hsub).le
  rw [bondForceDensity_def, forceScalar_of_le_sNeg1 hs, zero_mul, mul_zero, zero_smul]

/-- Replacing `bondDir` on sub-critical and degenerate bonds via `vecDirRepl` leaves
`bondForceDensity` unchanged. -/
theorem bondForceDensity_vecDirRepl_eq {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (du_ref : Fin d → ℝ) (dx_ref : EuclideanSpace ℝ (Fin d))
    (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    (ω ‖x' - x‖ * (forceScalar th (bondStretch u0 x' x) * damageFunc th (histSup x' x))) •
        vecDirRepl th du_ref dx_ref (u0 x' - u0 x) (x' - x) =
      bondForceDensity th ω u0 histSup x' x := by
  rw [bondForceDensity_def, bondStretch_def, bondDir_def,
    mul_comm (forceScalar th _) (damageFunc th _), ← mul_assoc, mul_smul,
    forceScalar_smul_vecDirRepl_eq, ← mul_smul]

/-- Pointwise $\ell^\infty$ bound $\|\mathbf{f}\|_\infty \le |\omega(\|x' - x\|_2)|\,g^+$. -/
theorem norm_bondForceDensity_le {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ‖bondForceDensity th ω u0 histSup x' x‖ ≤ |ω ‖x' - x‖| * forceScalarMax th := by
  rw [bondForceDensity_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_assoc]
  have h1 : |damageFunc th (histSup x' x)| * ‖bondDir u0 x' x‖ ≤ 1 := by
    nlinarith [abs_damageFunc_le_one th (histSup x' x), norm_bondDir_le_one u0 x' x,
      abs_nonneg (damageFunc th (histSup x' x)), norm_nonneg (bondDir u0 x' x)]
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
    (by simpa using abs_forceScalar_le th (bondStretch u0 x' x))

/-- For an integrable non-negative kernel $\omega$ and distinct points $x' \ne x$,
$\|\mathbf{f}\|_\infty \le \omega(\|x' - x\|_2)\,g^+$. -/
theorem norm_bondForceDensity_le_of_ne {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) :
    ‖bondForceDensity th ω u0 histSup x' x‖ ≤ ω ‖x' - x‖ * forceScalarMax th := by
  have hnn : 0 ≤ ω ‖x' - x‖ := hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  simpa [abs_of_nonneg hnn] using norm_bondForceDensity_le th ω u0 histSup x' x

private theorem stronglyMeasurable_bondForceDensity_comp {α : Type*} [MeasurableSpace α] {d : ℕ}
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : Measurable ω)
    {u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)} (hu0 : StronglyMeasurable u0)
    {histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π₁ π₂ : α → EuclideanSpace ℝ (Fin d)} (h₁ : Measurable π₁) (h₂ : Measurable π₂)
    (hsup : Measurable (fun a : α ↦ histSup (π₁ a) (π₂ a))) :
    StronglyMeasurable (fun a : α ↦ bondForceDensity th ω u0 histSup (π₁ a) (π₂ a)) := by
  have hdu : Measurable (fun a : α ↦ u0 (π₁ a) - u0 (π₂ a)) :=
    (hu0.measurable.comp h₁).sub (hu0.measurable.comp h₂)
  have hdx : Measurable (fun a : α ↦ π₁ a - π₂ a) := h₁.sub h₂
  have hw : Measurable (fun a : α ↦ WithLp.toLp 2 (u0 (π₁ a) - u0 (π₂ a)) + (π₁ a - π₂ a)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hdu).add hdx
  have hbs : Measurable (fun a : α ↦ bondStretch u0 (π₁ a) (π₂ a)) := by
    rw [funext fun a ↦ (bondStretch_def u0 (π₁ a) (π₂ a)).trans (vecStretch_def _ _)]
    exact (hw.norm.div hdx.norm).sub_const 1
  have hdir : Measurable (fun a : α ↦ bondDir u0 (π₁ a) (π₂ a)) := by
    rw [funext fun a ↦ (bondDir_def u0 (π₁ a) (π₂ a)).trans (vecDir_def _ _)]
    exact hw.norm.inv.smul (hdu.add ((PiLp.continuous_ofLp 2 _).measurable.comp hdx))
  rw [funext fun a ↦ bondForceDensity_def th ω u0 histSup (π₁ a) (π₂ a)]
  exact (((hω.comp hdx.norm).mul (((measurable_forceScalar th).comp hbs).mul
    ((measurable_damageFunc th).comp hsup))).smul hdir).stronglyMeasurable

/-- Joint strong measurability of $(x', x) \mapsto `bondForceDensity`\, th\, \omega\, u_0\,
\mathrm{histSup}\, x'\, x$ when $\omega$, $u_0$, and $\mathrm{histSup}$ are measurable. -/
theorem stronglyMeasurable_bondForceDensity {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : Measurable ω) {u0 : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)} (hu0 : StronglyMeasurable u0)
    {histSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsup : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      histSup p.1 p.2)) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      bondForceDensity th ω u0 histSup p.1 p.2) :=
  stronglyMeasurable_bondForceDensity_comp th hω hu0 measurable_fst measurable_snd hsup

/-- Time-zero evaluation $\mathbf{u}(0) \in L^\infty(\Omega)^d$ of a memory trajectory
$\mathbf{u} \in C^0([-T, 0], L^\infty(\Omega)^d)$, returning $0$ when $T < 0$. -/
noncomputable def contEvalZero {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : SpatialLp d Ω :=
  if hT : 0 ≤ T then u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ else 0

/-- Explicit unfolding formula for `contEvalZero`. -/
theorem contEvalZero_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contEvalZero u = if hT : 0 ≤ T then u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ else 0 := by rfl

/-- When $0 \le T$, `contEvalZero u` evaluates `u` at $0 \in [-T, 0]$. -/
@[simp]
theorem contEvalZero_of_nonneg {T : ℝ} (hT : 0 ≤ T) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contEvalZero u = u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ := by
  rw [contEvalZero_def, dite_eq_left_of_eq_true (eq_true hT)]

/-- Time-zero evaluation of the zero trajectory is zero. -/
@[simp]
theorem contEvalZero_zero {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    contEvalZero (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) = 0 := by
  rw [contEvalZero_def]; split_ifs <;> rfl

/-- Linearity of `contEvalZero` with respect to subtraction. -/
theorem contEvalZero_sub {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u v : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contEvalZero (u - v) = contEvalZero u - contEvalZero v := by
  rw [contEvalZero_def, contEvalZero_def, contEvalZero_def]; split_ifs <;> simp

/-- Norm bound $\|\mathbf{u}(0)\|_{L^\infty(\Omega)^d} \le \|\mathbf{u}\|_{C^0}$. -/
theorem norm_contEvalZero_le {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : ‖contEvalZero u‖ ≤ ‖u‖ := by
  rw [contEvalZero_def]; split_ifs; exacts [u.norm_coe_le_norm _, by simp [norm_nonneg u]]

/-- Time-zero evaluation of a shifted history $\mathbf{a}_t$ recovers $\mathbf{a}(t)$. -/
@[simp]
theorem contEvalZero_historyShift {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (a : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (t : Set.Icc (0 : ℝ) T) :
    contEvalZero (historyShift a t) = a t := by
  rw [contEvalZero_of_nonneg (t.2.1.trans t.2.2), historyShift_apply_zero]

/-- Continuous pairwise peridynamic force density $\mathbf{f}(x', x, \mathbf{u})$ combining the
current displacement $\mathbf{u}(0)$ with the historical maximum stretch `jointHistStretch u`. -/
noncomputable def contForceDensity {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x' x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  bondForceDensity th ω (contEvalZero u) (jointHistStretch u) x' x

/-- Explicit unfolding formula for `contForceDensity`. -/
theorem contForceDensity_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    contForceDensity th ω u x' x =
      bondForceDensity th ω (contEvalZero u) (jointHistStretch u) x' x := by rfl

/-- At coinciding points $x' = x$, `contForceDensity` vanishes. -/
@[simp]
theorem contForceDensity_self {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) : contForceDensity th ω u x x = 0 :=
  bondForceDensity_self th ω _ _ x

/-- On any sub-critical bond for $\mathbf{u}(0)$, `contForceDensity` vanishes. -/
theorem contForceDensity_eq_zero_of_isSubcriticalBond {T : ℝ} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {th : StretchThresholds} (ω : ℝ → ℝ)
    {u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)} {x' x : EuclideanSpace ℝ (Fin d)}
    (hsub : IsSubcriticalBond th (contEvalZero u) x' x) :
    contForceDensity th ω u x' x = 0 :=
  bondForceDensity_eq_zero_of_isSubcriticalBond ω (jointHistStretch u) hsub

/-- Replacing `bondDir` on sub-critical and degenerate bonds via `vecDirRepl` leaves
`contForceDensity` unchanged. -/
theorem contForceDensity_vecDirRepl_eq {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (du_ref : Fin d → ℝ) (dx_ref : EuclideanSpace ℝ (Fin d))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (x' x : EuclideanSpace ℝ (Fin d)) :
    (ω ‖x' - x‖ *
        (forceScalar th (bondStretch (contEvalZero u) x' x) *
          damageFunc th (jointHistStretch u x' x))) •
        vecDirRepl th du_ref dx_ref
          ((contEvalZero u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x' -
            (contEvalZero u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x) (x' - x) =
      contForceDensity th ω u x' x :=
  bondForceDensity_vecDirRepl_eq th ω du_ref dx_ref (contEvalZero u) (jointHistStretch u) x' x

/-- Pointwise $\ell^\infty$ bound
$\|\mathbf{f}(x', x, \mathbf{u})\|_\infty \le |\omega(\|x' - x\|_2)|\,g^+$. -/
theorem norm_contForceDensity_le {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ‖contForceDensity th ω u x' x‖ ≤ |ω ‖x' - x‖| * forceScalarMax th :=
  norm_bondForceDensity_le th ω _ _ x' x

/-- Pointwise $\ell^\infty$ bound
$\|\mathbf{f}(x', x, \mathbf{u})\|_\infty \le \omega(\|x' - x\|_2)\,g^+$ for $x' \ne x$ under
`IsKernelIntegrable`. -/
theorem norm_contForceDensity_le_of_ne {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) :
    ‖contForceDensity th ω u x' x‖ ≤ ω ‖x' - x‖ * forceScalarMax th :=
  norm_bondForceDensity_le_of_ne th hω _ _ hne

private theorem measurePreserving_sub_right_eucl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) volume volume := by
  simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x)

private theorem integrable_kernel_sub_right {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖) :=
  (measurePreserving_sub_right_eucl x).integrable_comp_of_integrable
    (integrable_admissibleKernel hω)

private theorem integrable_kernelDiv_sub_right {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - x‖) :=
  (measurePreserving_sub_right_eucl x).integrable_comp_of_integrable hω.integrable

private theorem integral_kernel_sub_right {d : ℕ} (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖) = ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ :=
  (measurePreserving_sub_right_eucl x).integral_comp
    (Homeomorph.subRight x).measurableEmbedding (fun ζ ↦ ω ‖ζ‖)

private theorem integral_kernelDiv_sub_right {d : ℕ} (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖ / ‖x' - x‖) = kernelConstL d ω := by
  rw [kernelConstL_def]
  exact (measurePreserving_sub_right_eucl x).integral_comp
    (Homeomorph.subRight x).measurableEmbedding (fun ζ ↦ ω ‖ζ‖ / ‖ζ‖)

private theorem stronglyMeasurable_coe_lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {m : Measure α} (w : MeasureTheory.Lp E p m) : StronglyMeasurable (w : α → E) :=
  AEEqFun.stronglyMeasurable (w : α →ₘ[m] E)

/-- Almost everywhere in $x \in \Omega$, the interaction-point map
$x' \mapsto \mathbf{f}(x', x, \mathbf{u})$ is Bochner integrable over $\Omega$. -/
theorem integrableOn_contForceDensity {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω,
      MeasureTheory.IntegrableOn (fun x' ↦ contForceDensity th ω u x' x) Ω := by
  have hu0 := stronglyMeasurable_coe_lp (contEvalZero u)
  filter_upwards [aemeasurable_jointHistStretch_left u] with x hx
  have hsm : StronglyMeasurable (fun x' ↦
      bondForceDensity th ω (contEvalZero u) (fun x' _ ↦ hx.mk _ x') x' x) :=
    stronglyMeasurable_bondForceDensity_comp th hω.measurable hu0
      measurable_id measurable_const hx.measurable_mk
  have haesm : AEStronglyMeasurable (fun x' ↦ contForceDensity th ω u x' x)
      (MeasureTheory.volume.restrict Ω) :=
    hsm.aestronglyMeasurable.congr (hx.ae_eq_mk.mono fun x' hx' ↦ by
      dsimp only at hx' ⊢
      rw [contForceDensity_def, bondForceDensity_def, bondForceDensity_def, ← hx'])
  exact (((integrable_kernel_sub_right hω x).norm).mul_const
    (forceScalarMax th)).integrableOn.mono' haesm
    (Eventually.of_forall fun x' ↦ norm_contForceDensity_le th ω u x' x)

/-! ### 2. Non-local peridynamic operator $F$ -/

/-- Raw spatial profile $x \mapsto \int_\Omega \mathbf{f}(x', x, \mathbf{u})\,\mathrm{d}x'$ of the
continuous peridynamic operator prior to $L^\infty(\Omega)^d$ projection. -/
noncomputable def contOperatorRaw {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  ∫ x' in Ω, contForceDensity th ω u x' x

/-- Explicit integral formula for `contOperatorRaw`. -/
theorem contOperatorRaw_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    contOperatorRaw th ω u x = ∫ x' in Ω, contForceDensity th ω u x' x := by rfl

private theorem contOperatorRaw_ae_eq_ptw {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contOperatorRaw th ω u =ᵐ[MeasureTheory.volume.restrict Ω]
      fun x ↦ ∫ x' in Ω, bondForceDensity th ω (contEvalZero u)
        (fun x' x ↦ (eLpNorm (fun s : ℝ ↦
            ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x + 1))
          ⊤ (μTime T)).toReal - 1) x' x := by
  filter_upwards [jointHistStretch_eq_toReal_eLpNorm hT u] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with x' hx'
  by_cases hne : x' = x
  · subst hne; simp
  · rw [contForceDensity_def, bondForceDensity_def, bondForceDensity_def, (hx' hne).1]

/-- Almost-everywhere strong measurability of `contOperatorRaw th ω u` on $\Omega$ for $0 < T$ and
measurable $\omega$. -/
theorem aestronglyMeasurable_contOperatorRaw {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : Measurable ω) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    AEStronglyMeasurable (contOperatorRaw th ω u) (MeasureTheory.volume.restrict Ω) :=
  (StronglyMeasurable.integral_prod_right' (ν := MeasureTheory.volume.restrict Ω)
    (stronglyMeasurable_bondForceDensity_comp th hω (stronglyMeasurable_coe_lp (contEvalZero u))
      measurable_snd measurable_fst
      ((measurable_essSup_bondStretch_ptw (jointRepPtw T u).stronglyMeasurable).comp
        measurable_swap))).aestronglyMeasurable.congr
    (contOperatorRaw_ae_eq_ptw hT th ω u).symm

/-- Pointwise bound $\|`contOperatorRaw`\,(\mathbf{u})(x)\|_\infty \le g^+ \int_{\mathbb{R}^d}
\omega(\|\zeta\|_2)\,\mathrm{d}\zeta$ in positive spatial dimension $d \ge 1$. -/
theorem norm_contOperatorRaw_le {T : ℝ} {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖contOperatorRaw th ω u x‖ ≤ forceScalarMax th * ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ := by
  have hint := integrable_kernel_sub_right hω x
  have hne_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, x' ≠ x :=
    ae_iff.mpr (by simp)
  calc ‖contOperatorRaw th ω u x‖
      ≤ ∫ x' in Ω, ‖contForceDensity th ω u x' x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x' in Ω, ω ‖x' - x‖ * forceScalarMax th := by
        by_cases hf : MeasureTheory.IntegrableOn (fun x' ↦ ‖contForceDensity th ω u x' x‖) Ω
        · exact integral_mono_ae hf (hint.mul_const (forceScalarMax th)).integrableOn
            ((ae_restrict_of_ae hne_ae).mono fun x' hne ↦
              norm_contForceDensity_le_of_ne th hω.toIsKernelIntegrable u hne)
        · rw [integral_undef hf]
          exact integral_nonneg_of_ae ((ae_restrict_of_ae hne_ae).mono fun x' hne ↦
            mul_nonneg (hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
              (forceScalarMax_pos th).le)
    _ = (∫ x' in Ω, ω ‖x' - x‖) * forceScalarMax th := integral_mul_const _ _
    _ ≤ (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖) * forceScalarMax th :=
        mul_le_mul_of_nonneg_right (setIntegral_le_integral hint (hne_ae.mono fun x' hne ↦
          hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) (forceScalarMax_pos th).le
    _ = forceScalarMax th * ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ := by
        rw [integral_kernel_sub_right, mul_comm]

/-- Uniform pointwise bound $\|`contOperatorRaw`\,(\mathbf{u})(x)\|_\infty \le g^+ \delta
\mathcal{L}$ valid in every spatial dimension $d \ge 0$. -/
theorem norm_contOperatorRaw_le_mul_kernelConstL {T : ℝ} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖contOperatorRaw th ω u x‖ ≤ forceScalarMax th * (δ * kernelConstL d ω) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [contOperatorRaw_def]
    simp only [Subsingleton.elim _ x, contForceDensity_self, integral_zero, norm_zero]
    exact mul_nonneg (forceScalarMax_pos th).le
      (mul_nonneg hω.delta_pos.le (kernelConstL_nonneg hω.toIsKernelIntegrable))
  · have : NeZero d := ⟨hd⟩
    exact (norm_contOperatorRaw_le th hω u x).trans
      (mul_le_mul_of_nonneg_left (integral_admissibleKernel_le hω) (forceScalarMax_pos th).le)

/-- Membership of `contOperatorRaw th ω u` in $L^\infty(\Omega)^d$ for $0 < T$ and admissible
kernel $\omega$. -/
theorem memLp_contOperatorRaw {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds)
    {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    MemLp (contOperatorRaw th ω u) ⊤ (MeasureTheory.volume.restrict Ω) :=
  memLp_top_of_bound (aestronglyMeasurable_contOperatorRaw hT th hω.measurable u)
    (forceScalarMax th * (δ * kernelConstL d ω))
    (Eventually.of_forall (norm_contOperatorRaw_le_mul_kernelConstL th hω u))

/-- Non-local continuous peridynamic operator
$F : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty(\Omega)^d$ mapping $\mathbf{u}$ to the spatial
$L^\infty(\Omega)^d$ class of $x \mapsto \int_\Omega \mathbf{f}(x', x, \mathbf{u})\,
\mathrm{d}x'$. -/
noncomputable def contOperator {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : SpatialLp d Ω :=
  (memLp_contOperatorRaw th hω hT u).toLp (contOperatorRaw th ω u)

/-- Explicit `MemLp.toLp` representation of `contOperator`. -/
theorem contOperator_def {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contOperator th hω hT Ω u = (memLp_contOperatorRaw th hω hT u).toLp (contOperatorRaw th ω u) :=
  by rfl

/-- Almost-everywhere integral representation of `contOperator` on $\Omega$. -/
theorem contOperator_ae_eq {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    (contOperator th hω hT Ω u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      MeasureTheory.volume.restrict Ω] fun x ↦ ∫ x' in Ω, contForceDensity th ω u x' x :=
  (memLp_contOperatorRaw th hω hT u).coeFn_toLp

/-- Almost-everywhere integral representation of `contOperator` on $\Omega$ with the historical
stretch evaluated directly via `jointRepPtw T u`. -/
theorem contOperator_ae_eq_ptw {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    (contOperator th hω hT Ω u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      MeasureTheory.volume.restrict Ω]
      fun x ↦ ∫ x' in Ω, bondForceDensity th ω (contEvalZero u)
        (fun x' x ↦ (eLpNorm (fun s : ℝ ↦
            ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x + 1))
          ⊤ (μTime T)).toReal - 1) x' x :=
  (contOperator_ae_eq th hω hT Ω u).trans (contOperatorRaw_ae_eq_ptw hT th ω u)

/-- At the zero trajectory, the continuous peridynamic operator vanishes identically. -/
@[simp]
theorem contOperator_zero {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    contOperator th hω hT Ω 0 = 0 := by
  refine Lp.ext ((contOperator_ae_eq th hω hT Ω 0).trans ?_)
  have hz : (contEvalZero (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω] 0 := by
    rw [contEvalZero_zero]; exact Lp.coeFn_zero _ _ _
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [hz] with x hx
  have h0_ae : (fun x' ↦
      contForceDensity th ω (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) x' x) =ᵐ[
        MeasureTheory.volume.restrict Ω] (0 : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) := by
    filter_upwards [hz] with x' hx'
    by_cases hne : x' = x
    · subst hne; simp
    · have hbs :
          bondStretch (contEvalZero (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))) x' x = 0 := by
        rw [bondStretch_def, hx', hx, Pi.zero_apply, Pi.zero_apply, sub_zero]
        exact vecStretch_zero_left (sub_ne_zero.mpr hne)
      rw [contForceDensity_def, bondForceDensity_def, hbs, forceScalar_zero, zero_mul, mul_zero,
        zero_smul, Pi.zero_apply]
  rw [integral_congr_ae h0_ae, Pi.zero_def, integral_zero]

/-- Spatial $L^\infty(\Omega)^d$ bound $\|F(\mathbf{u})\|_{L^\infty(\Omega)^d} \le g^+
\int_{\mathbb{R}^d} \omega(\|\zeta\|_2)\,\mathrm{d}\zeta$ in dimension $d \ge 1$. -/
theorem norm_contOperator_le {d : ℕ} [NeZero d] (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖contOperator th hω hT Ω u‖ ≤ forceScalarMax th * ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ := by
  have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, ζ ≠ 0 := ae_iff.mpr (by simp)
  have hint_nn : 0 ≤ ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ :=
    integral_nonneg_of_ae (h0.mono fun ζ hζ ↦ hω.nonneg ‖ζ‖ (norm_pos_iff.mpr hζ))
  refine Lp.norm_top_le_of_ae_bound (mul_nonneg (forceScalarMax_pos th).le hint_nn) ?_
  filter_upwards [contOperator_ae_eq th hω hT Ω u] with x hx
  exact hx ▸ norm_contOperatorRaw_le th hω u x

/-- Spatial $L^\infty(\Omega)^d$ bound $\|F(\mathbf{u})\|_{L^\infty(\Omega)^d} \le g^+ \delta
\mathcal{L}$ valid in every spatial dimension $d \ge 0$. -/
theorem norm_contOperator_le_mul_kernelConstL {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖contOperator th hω hT Ω u‖ ≤ forceScalarMax th * (δ * kernelConstL d ω) := by
  refine Lp.norm_top_le_of_ae_bound (mul_nonneg (forceScalarMax_pos th).le
    (mul_nonneg hω.delta_pos.le (kernelConstL_nonneg hω.toIsKernelIntegrable))) ?_
  filter_upwards [contOperator_ae_eq th hω hT Ω u] with x hx
  exact hx ▸ norm_contOperatorRaw_le_mul_kernelConstL th hω u x

/-! ### 3. Global Lipschitz continuity of $F$ -/

/-- Global Lipschitz constant
$L_F = 2\sqrt{d}(\ell + g^+\ell + 2g^+ / (S^-_1 + 1))\mathcal{L}$ of the continuous peridynamic
operator on $C^0([-T, 0], L^\infty(\Omega)^d)$. -/
noncomputable def contLipConst (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt d *
    (constitutiveLipConst th + forceScalarMax th * constitutiveLipConst th +
      2 * forceScalarMax th / (th.sNeg1 + 1)) * kernelConstL d ω

/-- Explicit formula for `contLipConst`. -/
theorem contLipConst_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    contLipConst d th ω =
      2 * Real.sqrt d *
        (constitutiveLipConst th + forceScalarMax th * constitutiveLipConst th +
          2 * forceScalarMax th / (th.sNeg1 + 1)) * kernelConstL d ω := by rfl

/-- Non-negativity of `contLipConst d th ω` for any integrable non-negative kernel $\omega$. -/
theorem contLipConst_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ contLipConst d th ω := by
  rw [contLipConst_def]
  have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
  have := th.sNeg1_add_one_pos; have := kernelConstL_nonneg hω
  positivity

/-- Global Lipschitz difference estimate
$\|F(\mathbf{u}) - F(\mathbf{v})\|_{L^\infty(\Omega)^d} \le L_F
\|\mathbf{u} - \mathbf{v}\|_{C^0([-T, 0], L^\infty(\Omega)^d)}$ for the continuous peridynamic
operator. -/
theorem norm_contOperator_sub_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (u v : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖contOperator th hω hT Ω u - contOperator th hω hT Ω v‖ ≤ contLipConst d th ω * ‖u - v‖ := by
  have hRHS_nn : 0 ≤ contLipConst d th ω * ‖u - v‖ :=
    mul_nonneg (contLipConst_nonneg th hω.toIsKernelIntegrable) (norm_nonneg _)
  rcases eq_or_ne d 0 with rfl | hd
  · refine Lp.norm_top_le_of_ae_bound hRHS_nn (Eventually.of_forall fun x ↦ ?_)
    rw [Subsingleton.elim ((contOperator th hω hT Ω u - contOperator th hω hT Ω v) x) 0, norm_zero]
    exact hRHS_nn
  · have : NeZero d := ⟨hd⟩
    let Cfac : ℝ := 2 * Real.sqrt d *
      (constitutiveLipConst th + forceScalarMax th * constitutiveLipConst th +
        2 * forceScalarMax th / (th.sNeg1 + 1)) * ‖u - v‖
    have hCfac_nn : 0 ≤ Cfac := by
      have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
      have := th.sNeg1_add_one_pos; positivity
    have huv0_ae : ∀ᵐ y ∂MeasureTheory.volume.restrict Ω,
        ‖(contEvalZero u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y -
          (contEvalZero v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y‖ ≤ ‖u - v‖ := by
      have hnorm : ‖contEvalZero u - contEvalZero v‖ ≤ ‖u - v‖ := by
        rw [← contEvalZero_sub]; exact norm_contEvalZero_le (u - v)
      filter_upwards [Lp.coeFn_sub (contEvalZero u) (contEvalZero v),
        Lp.ae_norm_le_norm_top (contEvalZero u - contEvalZero v)] with y hsub hle
      rw [← Pi.sub_apply, ← hsub]; exact hle.trans hnorm
    refine Lp.norm_top_le_of_ae_bound hRHS_nn ?_
    filter_upwards [Lp.coeFn_sub (contOperator th hω hT Ω u) (contOperator th hω hT Ω v),
      contOperator_ae_eq th hω hT Ω u, contOperator_ae_eq th hω hT Ω v,
      integrableOn_contForceDensity th hω u, integrableOn_contForceDensity th hω v,
      huv0_ae, abs_min_jointHistStretch_sub_le hT u v th.neg_one_lt_sPos1.le] with
      x hsub hu_eq hv_eq hu_int hv_int hxu0 hhist
    rw [hsub, Pi.sub_apply, hu_eq, hv_eq, ← integral_sub hu_int hv_int]
    have hne_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, x' ≠ x :=
      ae_iff.mpr (by simp)
    have hdom_int : MeasureTheory.Integrable
        (fun x' : EuclideanSpace ℝ (Fin d) ↦ Cfac * (ω ‖x' - x‖ / ‖x' - x‖)) :=
      (integrable_kernelDiv_sub_right hω.toIsKernelIntegrable x).const_mul Cfac
    have hptw : ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω,
        ‖contForceDensity th ω u x' x - contForceDensity th ω v x' x‖ ≤
          Cfac * (ω ‖x' - x‖ / ‖x' - x‖) := by
      filter_upwards [ae_restrict_of_ae hne_ae, huv0_ae, hhist] with x' hne hx'u0 hhist_x'
      have hdx : x' - x ≠ 0 := sub_ne_zero.mpr hne
      have hω_nn : 0 ≤ ω ‖x' - x‖ := hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr hdx)
      have hdu_le :
          ‖((contEvalZero u : _ → _) x' - (contEvalZero u : _ → _) x) -
            ((contEvalZero v : _ → _) x' - (contEvalZero v : _ → _) x)‖ ≤ 2 * ‖u - v‖ := by
        rw [show ((contEvalZero u : _ → _) x' - (contEvalZero u : _ → _) x) -
            ((contEvalZero v : _ → _) x' - (contEvalZero v : _ → _) x) =
            ((contEvalZero u : _ → _) x' - (contEvalZero v : _ → _) x') -
              ((contEvalZero u : _ → _) x - (contEvalZero v : _ → _) x) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hmin_le :
          |min (jointHistStretch u x' x) th.sPos1 - min (jointHistStretch v x' x) th.sPos1| ≤
            2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
        have h1lip :
            |min (jointHistStretch u x' x) th.sPos1 - min (jointHistStretch v x' x) th.sPos1| ≤
              |jointHistStretch u x' x - jointHistStretch v x' x| := by
          simpa [Real.dist_eq] using
            (LipschitzWith.id.min (LipschitzWith.const th.sPos1)).dist_le_mul
              (jointHistStretch u x' x) (jointHistStretch v x' x)
        exact h1lip.trans (hhist_x' hne).2
      have hterm := norm_bondForceTerm_sub_le th
        (du₁ := (contEvalZero u : _ → _) x' - (contEvalZero u : _ → _) x)
        (du₂ := (contEvalZero v : _ → _) x' - (contEvalZero v : _ → _) x)
        hdx hdx (jointHistStretch u x' x) (jointHistStretch v x' x)
      rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hterm
      have hterm' :
          ‖(forceScalar th (bondStretch (contEvalZero u) x' x) *
              damageFunc th (jointHistStretch u x' x)) • bondDir (contEvalZero u) x' x -
            (forceScalar th (bondStretch (contEvalZero v) x' x) *
              damageFunc th (jointHistStretch v x' x)) • bondDir (contEvalZero v) x' x‖ ≤
            Cfac / ‖x' - x‖ := by
        have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
        have h3 := th.sNeg1_add_one_pos
        rw [bondStretch_def, bondStretch_def, bondDir_def, bondDir_def]
        refine (hterm.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hdu_le (by positivity))
          (mul_le_mul_of_nonneg_left hmin_le (by positivity)))
          (mul_le_mul_of_nonneg_left hdu_le (by positivity)))).trans_eq ?_
        have hne_n : ‖x' - x‖ ≠ 0 := norm_ne_zero_iff.mpr hdx
        dsimp [Cfac]; field_simp [h3.ne', hne_n]
      have hfactor : contForceDensity th ω u x' x - contForceDensity th ω v x' x =
          ω ‖x' - x‖ •
            ((forceScalar th (bondStretch (contEvalZero u) x' x) *
                damageFunc th (jointHistStretch u x' x)) • bondDir (contEvalZero u) x' x -
              (forceScalar th (bondStretch (contEvalZero v) x' x) *
                damageFunc th (jointHistStretch v x' x)) • bondDir (contEvalZero v) x' x) := by
        simp only [contForceDensity_def, bondForceDensity_def, smul_sub, ← mul_smul]
      rw [hfactor, norm_smul, Real.norm_of_nonneg hω_nn]
      exact (mul_le_mul_of_nonneg_left hterm' hω_nn).trans_eq (by ring)
    calc ‖∫ x' in Ω, (contForceDensity th ω u x' x - contForceDensity th ω v x' x)‖
        ≤ ∫ x' in Ω, ‖contForceDensity th ω u x' x - contForceDensity th ω v x' x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x' in Ω, Cfac * (ω ‖x' - x‖ / ‖x' - x‖) :=
          integral_mono_ae (hu_int.sub hv_int).norm hdom_int.integrableOn hptw
      _ ≤ ∫ x' : EuclideanSpace ℝ (Fin d), Cfac * (ω ‖x' - x‖ / ‖x' - x‖) :=
          setIntegral_le_integral hdom_int (hne_ae.mono fun x' hne ↦ mul_nonneg hCfac_nn
            (div_nonneg (hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
              (norm_nonneg _)))
      _ = Cfac * kernelConstL d ω := by rw [integral_const_mul, integral_kernelDiv_sub_right]
      _ = contLipConst d th ω * ‖u - v‖ := by rw [contLipConst_def]; dsimp [Cfac]; ring

/-- Global Lipschitz continuity of the continuous peridynamic operator $F$ on
$C^0([-T, 0], L^\infty(\Omega)^d)$ with Lipschitz constant `contLipConst d th ω`. -/
theorem lipschitzWith_contOperator {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith (contLipConst d th ω).toNNReal (contOperator th hω hT Ω) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simpa [dist_eq_norm, Real.coe_toNNReal _ (contLipConst_nonneg th hω.toIsKernelIntegrable)] using
    norm_contOperator_sub_le th hω hT u v

/-- Continuity of the non-local peridynamic operator $F$ on $C^0([-T, 0], L^\infty(\Omega)^d)$. -/
theorem continuous_contOperator {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Continuous (contOperator th hω hT Ω) :=
  (lipschitzWith_contOperator th hω hT Ω).continuous

/-! ### 4. Well-posedness of the continuous peridynamic equations -/

/-- Existence and uniqueness of the order-reduced solution
$U \in C^1([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$ to the continuous peridynamic
initial-value problem for $\rho > 0$ and $T > 0$. -/
theorem existsUnique_contReducedSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u₀ v₀ : SpatialLp d Ω) :
    ∃! U : C1Space T (SpatialLp d Ω × SpatialLp d Ω),
      IsReducedMemorySol hT.le ρ (contOperator th hω hT Ω) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ (lipschitzWith_contOperator th hω hT Ω) b u₀ v₀

/-- Well-posedness of the continuous peridynamic equations: for any initial displacement
$u_0 \in L^\infty(\Omega)^d$, initial velocity $v_0 \in L^\infty(\Omega)^d$, constant mass density
$\rho > 0$, continuous external body force $\mathbf{b} \in C^0([0, T], L^\infty(\Omega)^d)$, and
admissible horizon-supported kernel $\omega$, there exists a unique solution
$\mathbf{u} \in C^2([0, T], L^\infty(\Omega)^d)$. -/
theorem existsUnique_contSecondOrderSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u₀ v₀ : SpatialLp d Ω) :
    ∃! u : C2Space T (SpatialLp d Ω),
      IsSecondOrderMemorySol hT.le ρ (contOperator th hω hT Ω) b u₀ v₀ u :=
  existsUnique_secondOrderMemorySol hT hρ (lipschitzWith_contOperator th hω hT Ω) b u₀ v₀

/-- Unit-density ($\rho = 1$) existence and uniqueness of the order-reduced continuous peridynamic
solution in $C^1([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$. -/
theorem existsUnique_contReducedSol_unit {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (u₀ v₀ : SpatialLp d Ω) :
    ∃! U : C1Space T (SpatialLp d Ω × SpatialLp d Ω),
      IsReducedMemorySol hT.le 1 (contOperator th hω hT Ω) b u₀ v₀ U :=
  existsUnique_contReducedSol Ω th hω hT zero_lt_one b u₀ v₀

/-- Unit-density ($\rho = 1$) existence and uniqueness of the second-order continuous peridynamic
solution in $C^2([0, T], L^\infty(\Omega)^d)$. -/
theorem existsUnique_contSecondOrderSol_unit {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (u₀ v₀ : SpatialLp d Ω) :
    ∃! u : C2Space T (SpatialLp d Ω),
      IsSecondOrderMemorySol hT.le 1 (contOperator th hω hT Ω) b u₀ v₀ u :=
  existsUnique_contSecondOrderSol Ω th hω hT zero_lt_one b u₀ v₀

end Papers.arxiv_2610_13355
