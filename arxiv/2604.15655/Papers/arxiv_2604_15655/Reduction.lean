module

/- Source paper attribution (adapted work):
   Adapted from Masashi Aiki, Mitsuo Higaki (https://arxiv.org/abs/2604.15655); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Masashi Aiki and Mitsuo Higaki.
Title: "Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament",
arXiv:2604.15655 (v2), https://arxiv.org/abs/2604.15655.
Copyright © 2026 Masashi Aiki and Mitsuo Higaki, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Sobolev.AddCircle.Parity
public import Papers.arxiv_2604_15655.AxialScrewMotion
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Implicit Function Reduction and Linearized Spectral Kernel

Formalizes Section 3.2 and Section 3.3 of Masashi
Aiki and Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament*
(`arXiv:2604.15655v2`):
1. Parity- and mean-constrained Sobolev subspaces $X_{\mathrm{odd}}, Y_{\mathrm{odd}},
   Z_{\mathrm{odd}}, X_{\mathrm{even}}, Y_{\mathrm{even}}, Z_{\mathrm{even}},
   \dot{X}_{\mathrm{even}}, \dot{Y}_{\mathrm{even}}, \dot{Z}_{\mathrm{even}}$ on
   $\mathbb{T} = \mathbb{R}/(2\pi R\mathbb{Z})$;
2. The elimination operator $\mathcal{F} = (\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3)$
   for $(\delta V, u, v_0)$, its smoothness, and Fréchet derivatives along the trivial branch;
3. Proposition 3.1: Banach-space Implicit Function Theorem elimination
   $\varphi(\Omega, v^\perp, w) = (\delta V, u, v_0)$ near $(\Omega_0, 0, 0)$ and
   `\eqref{eq.prop.IFT}`;
4. The reduced operator $\mathcal{G} = (\mathcal{G}_1, \mathcal{G}_2)$, its spatial Fréchet
   derivative $\mathcal{L}_\Omega$ along the trivial branch, the Fourier mode matrix $M_l(\Omega)$,
   and $\ker \mathcal{L}_{\Omega_k} = \mathrm{span}_{\mathbb{R}}\{\Phi_k\}$ for $k \ge 2$.

## Main declarations

- **Spaces**: `VortexFilament.XOdd`, `VortexFilament.YOdd`, `VortexFilament.ZOdd`,
  `VortexFilament.XEven`, `VortexFilament.YEven`, `VortexFilament.ZEven`,
  `VortexFilament.XEvenDot`, `VortexFilament.YEvenDot`, `VortexFilament.ZEvenDot`,
  `VortexFilament.BifurcationState`, `VortexFilament.BifurcationCodom`,
  `VortexFilament.ElimVars`, `VortexFilament.ElimCodom`, `VortexFilament.BifurcationParamSpace`.
- **Elimination operator $\mathcal{F}$**: `VortexFilament.normalReconstructCLM`,
  `VortexFilament.elimMap`, `VortexFilament.elimMap_trivial`, `VortexFilament.contDiff_elimMap`,
  `VortexFilament.elimFDerivElim`, `VortexFilament.elimFDerivParam`,
  `VortexFilament.hasFDerivAt_elimMap_trivial`.
- **Implicit Function Theorem reduction (Proposition 3.1)**:
  `VortexFilament.elimImplicitFn`, `VortexFilament.elimImplicitDomain`,
  `VortexFilament.isOpen_elimImplicitDomain`, `VortexFilament.mem_elimImplicitDomain_trivial`,
  `VortexFilament.contDiffOn_elimImplicitFn`, `VortexFilament.elimImplicitFn_trivial`,
  `VortexFilament.elimMap_elimImplicitFn`, `VortexFilament.hasFDerivAt_elimImplicitFn_base`,
  `VortexFilament.exists_elimImplicit`.
- **Reduced operator $\mathcal{G}$ and linearized spectral kernel**:
  `VortexFilament.reducedOp`, `VortexFilament.contDiffOn_reducedOp`,
  `VortexFilament.reducedOp_trivial`, `VortexFilament.linearizedOp`,
  `VortexFilament.linearizedOpDeriv`, `VortexFilament.hasDerivAt_linearizedOp`,
  `VortexFilament.spatialFDeriv_reducedOp_eq_linearizedOp`, `VortexFilament.modeMatrix`,
  `VortexFilament.det_modeMatrix`, `VortexFilament.det_modeMatrix_criticalAngVel`,
  `VortexFilament.nullModeGenerator`, `VortexFilament.nullModeGenerator_ne_zero`,
  `VortexFilament.linearizedOp_nullModeGenerator`,
  `VortexFilament.ker_linearizedOp_criticalAngVel`.

## Source correspondence

Read against `arXiv_Manuscript.tex` (`arXiv:2604.15655v2`):
- Parity/zero-mean spaces (`arXiv_Manuscript.tex:912-923`): `XOdd`..`ZEvenDot`.
- Elimination operator `\label{def.F1}`, `\label{def.F}`: `elimMap`,
  `elimMap_fst_eq`, `elimMap_snd_fst_eq`, `elimMap_snd_snd_eq`, `elimMap_trivial`,
  `contDiff_elimMap`.
- Proposition 3.1: `elimFDerivElim`,
  `elimFDerivParam`, `hasFDerivAt_elimMap_trivial`, `elimImplicitFn`, `elimImplicitDomain`,
  `hasFDerivAt_elimImplicitFn_base`, `exists_elimImplicit`.
- Reduced operator `\label{def.G1}`, `\label{def.G2}`: `reducedOp`, `contDiffOn_reducedOp`,
  `reducedOp_trivial`.
- Linearized operator `\label{sec.lin.op}`, `\label{def.Phi}`: `linearizedOp`,
  `linearizedOpDeriv`, `hasDerivAt_linearizedOp`, `spatialFDeriv_reducedOp_eq_linearizedOp`,
  `modeMatrix`, `det_modeMatrix`, `det_modeMatrix_criticalAngVel`, `nullModeGenerator`,
  `nullModeGenerator_ne_zero`, `linearizedOp_nullModeGenerator`,
  `ker_linearizedOp_criticalAngVel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open AddCircle Filter Matrix Real Topology
open scoped ContDiff

namespace Papers.arxiv_2604_15655

namespace VortexFilament
/-! ### 1. Parity and Zero-Mean Function Spaces -/
section FunctionSpaces
variable (R : ℝ) [Fact (0 < R)]

/-- Odd Sobolev space $X_{\mathrm{odd}} = \{f \in H^4(\mathbb{T}) \mid f \text{ is odd}\}$. -/
abbrev XOdd := ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 4)
/-- Odd Sobolev space $Y_{\mathrm{odd}} = \{f \in H^2(\mathbb{T}) \mid f \text{ is odd}\}$. -/
abbrev YOdd := ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 2)
/-- Odd Sobolev space $Z_{\mathrm{odd}} = \{f \in H^3(\mathbb{T}) \mid f \text{ is odd}\}$. -/
abbrev ZOdd := ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 3)
/-- Even Sobolev space $X_{\mathrm{even}} = \{f \in H^4(\mathbb{T}) \mid f \text{ is even}\}$. -/
abbrev XEven := ↥(AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4)
/-- Even Sobolev space $Y_{\mathrm{even}} = \{f \in H^2(\mathbb{T}) \mid f \text{ is even}\}$. -/
abbrev YEven := ↥(AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 2)
/-- Even Sobolev space $Z_{\mathrm{even}} = \{f \in H^3(\mathbb{T}) \mid f \text{ is even}\}$. -/
abbrev ZEven := ↥(AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 3)
/-- Mean-zero even Sobolev space $\dot{X}_{\mathrm{even}}$. -/
abbrev XEvenDot := ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 4)
/-- Mean-zero even Sobolev space $\dot{Y}_{\mathrm{even}}$. -/
abbrev YEvenDot := ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 2)
/-- Mean-zero even Sobolev space $\dot{Z}_{\mathrm{even}}$. -/
abbrev ZEvenDot := ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 3)
/-- Independent profile state space $\dot{X}_{\mathrm{even}} \times X_{\mathrm{odd}}$. -/
abbrev BifurcationState := XEvenDot R × XOdd R
/-- Reduced equation codomain $\dot{Y}_{\mathrm{even}} \times Y_{\mathrm{odd}}$. -/
abbrev BifurcationCodom := YEvenDot R × YOdd R
/-- Eliminated variable space $\mathbb{R} \times X_{\mathrm{odd}} \times \mathbb{R}$. -/
abbrev ElimVars := ℝ × (XOdd R × ℝ)
/-- Elimination equation codomain $\mathbb{R} \times \dot{Z}_{\mathrm{even}} \times \mathbb{R}$. -/
abbrev ElimCodom := ℝ × (ZEvenDot R × ℝ)
/-- Parameter-and-state product space
$\mathbb{R} \times (\dot{X}_{\mathrm{even}} \times X_{\mathrm{odd}})$. -/
abbrev BifurcationParamSpace := ℝ × BifurcationState R
end FunctionSpaces
/-! ### 2. Parity Memberships and the Elimination Operator $\mathcal{F}$ -/
section EliminationOperator
variable (R : ℝ) [Fact (0 < R)]

private lemma mem_even_of_mem_evenZeroMean {T : ℝ} [Fact (0 < T)] {m : ℕ}
    {u : Sobolev T m} (hu : u ∈ AddCircle.Sobolev.evenZeroMeanSubmodule T m) :
    u ∈ AddCircle.Sobolev.evenSubmodule T m :=
  (AddCircle.Sobolev.evenZeroMeanSubmodule_def T m ▸ hu).1

private lemma meanCLM_eq_zero_of_mem_evenZeroMean {T : ℝ} [Fact (0 < T)] {m : ℕ}
    {u : Sobolev T m} (hu : u ∈ AddCircle.Sobolev.evenZeroMeanSubmodule T m) :
    Sobolev.meanCLM T m u = 0 := (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 hu).2

/-- Continuous linear reconstruction $(v_0, v^\perp) \mapsto v_0 + v^\perp$ in
`Sobolev (filamentPeriod R) 4`. -/
def normalReconstructCLM : ℝ × XEvenDot R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
  (Sobolev.constCLM (filamentPeriod R) 4).comp (ContinuousLinearMap.fst ℝ ℝ (XEvenDot R)) +
    (AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 4).subtypeL.comp
      (ContinuousLinearMap.snd ℝ ℝ (XEvenDot R))

/-- Definitional unfolding of `normalReconstructCLM`. -/
theorem normalReconstructCLM_def :
    normalReconstructCLM R =
      (Sobolev.constCLM (filamentPeriod R) 4).comp (ContinuousLinearMap.fst ℝ ℝ (XEvenDot R)) +
        (AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 4).subtypeL.comp
          (ContinuousLinearMap.snd ℝ ℝ (XEvenDot R)) := by rw [normalReconstructCLM]

/-- Pointwise evaluation of `normalReconstructCLM`. -/
@[simp, grind =]
theorem normalReconstructCLM_apply (v₀ : ℝ) (vPerp : XEvenDot R) :
    normalReconstructCLM R (v₀, vPerp) = Sobolev.constCLM (filamentPeriod R) 4 v₀ + vPerp.1 := by
  rw [normalReconstructCLM_def]; rfl

/-- `normalReconstructCLM R (v₀, vPerp)` belongs to `evenSubmodule (filamentPeriod R) 4`. -/
theorem normalReconstructCLM_mem_even (v₀ : ℝ) (vPerp : XEvenDot R) :
    normalReconstructCLM R (v₀, vPerp) ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4 := by
  rw [normalReconstructCLM_apply]
  exact Submodule.add_mem _ (AddCircle.Sobolev.constCLM_mem_evenSubmodule _ 4 v₀)
    (mem_even_of_mem_evenZeroMean vPerp.2)

/-- Quadratic arc-length nonlinearity `pertQuadSobolev R u.1 v w.1` is even. -/
theorem pertQuadSobolev_mem_evenSubmodule (u : XOdd R) {v : Sobolev (filamentPeriod R) 4}
    (hv : v ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4) (w : XOdd R) :
    pertQuadSobolev R u.1 v w.1 ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 3 := by
  let T := filamentPeriod R
  have ha : Sobolev.derivCLM T u.1 - (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v ∈
      AddCircle.Sobolev.evenSubmodule T 3 := Submodule.sub_mem _
    (mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule u.2))
    (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_evenSubmodule _ hv))
  have hb : Sobolev.derivCLM T v + (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) u.1 ∈
      AddCircle.Sobolev.oddSubmodule T 3 := Submodule.add_mem _
    (AddCircle.Sobolev.derivCLM_mem_oddSubmodule hv)
    (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_oddSubmodule _ u.2))
  have hw : Sobolev.derivCLM T w.1 ∈ AddCircle.Sobolev.evenSubmodule T 3 :=
    mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule w.2)
  rw [pertQuadSobolev_def]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
    (AddCircle.Sobolev.mulCLM_mem_evenSubmodule_of_even_of_even (by decide) ha ha)
    (AddCircle.Sobolev.mulCLM_mem_evenSubmodule_of_odd_of_odd (by decide) hb hb))
    (AddCircle.Sobolev.mulCLM_mem_evenSubmodule_of_even_of_even (by decide) hw hw))

/-- Arc-length perturbation defect `pertArcDefectSobolev R u.1 v w.1` is even. -/
theorem pertArcDefectSobolev_mem_evenSubmodule (u : XOdd R) {v : Sobolev (filamentPeriod R) 4}
    (hv : v ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4) (w : XOdd R) :
    pertArcDefectSobolev R u.1 v w.1 ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 3 := by
  rw [pertArcDefectSobolev_def]
  exact Submodule.add_mem _ (Submodule.sub_mem _
      (mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule u.2))
      (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_evenSubmodule _ hv)))
    (pertQuadSobolev_mem_evenSubmodule R u hv w)

/-- Normal residual `pertNormalSobolev R Ω δV u.1 v w.1` is even. -/
theorem pertNormalSobolev_mem_evenSubmodule (Ω δV : ℝ) (u : XOdd R)
    {v : Sobolev (filamentPeriod R) 4}
    (hv : v ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4) (w : XOdd R) :
    pertNormalSobolev R Ω δV u.1 v w.1 ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 2 := by
  let T := filamentPeriod R
  have hv₂ := AddCircle.Sobolev.inclusion_mem_evenSubmodule (by decide : 2 ≤ 4) hv
  have hus := AddCircle.Sobolev.inclusion_mem_evenSubmodule (by decide : 2 ≤ 3)
    (mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule u.2))
  have hws := AddCircle.Sobolev.inclusion_mem_evenSubmodule (by decide : 2 ≤ 3)
    (mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule w.2))
  have hvss :=
    mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.deriv2CLM_mem_evenZeroMeanSubmodule hv)
  rw [pertNormalSobolev_def]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.neg_mem _ hvss) (Submodule.smul_mem _ _ hus)) (Submodule.smul_mem _ _ hws))
    (Submodule.smul_mem _ _
      (AddCircle.Sobolev.mulCLM_mem_evenSubmodule_of_even_of_even (by decide) hv₂ hws)))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.add_mem _ (AddCircle.Sobolev.constCLM_mem_evenSubmodule T 2 1) hus)
      (Submodule.smul_mem _ _ hv₂)))

/-- Binormal residual `pertBinormalSobolev R Ω u.1 v w.1` is odd. -/
theorem pertBinormalSobolev_mem_oddSubmodule (Ω : ℝ) (u : XOdd R)
    {v : Sobolev (filamentPeriod R) 4}
    (hv : v ∈ AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4) (w : XOdd R) :
    pertBinormalSobolev R Ω u.1 v w.1 ∈ AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 2 := by
  let T := filamentPeriod R
  have hu₂ := AddCircle.Sobolev.inclusion_mem_oddSubmodule (by decide : 2 ≤ 4) u.2
  have hv₂ := AddCircle.Sobolev.inclusion_mem_evenSubmodule (by decide : 2 ≤ 4) hv
  have hus := AddCircle.Sobolev.inclusion_mem_evenSubmodule (by decide : 2 ≤ 3)
    (mem_even_of_mem_evenZeroMean (AddCircle.Sobolev.derivCLM_mem_evenZeroMeanSubmodule u.2))
  have hvs := AddCircle.Sobolev.inclusion_mem_oddSubmodule (by decide : 2 ≤ 3)
    (AddCircle.Sobolev.derivCLM_mem_oddSubmodule hv)
  rw [pertBinormalSobolev_def]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.neg_mem _ (AddCircle.Sobolev.deriv2CLM_mem_oddSubmodule w.2))
    (Submodule.smul_mem _ _ hvs))
    (Submodule.smul_mem _ _
      (AddCircle.Sobolev.mulCLM_mem_oddSubmodule_of_odd_of_even (by decide) hu₂ hus)))
    (Submodule.smul_mem _ _
      (AddCircle.Sobolev.mulCLM_mem_oddSubmodule_of_even_of_odd (by decide) hv₂ hvs))

/-- The nonlinear elimination operator `\label{def.F1}`, `\label{def.F2}`:
$\mathcal{F}(\Omega, v^\perp, w, \delta V, u, v_0) =
(\overline{\mathcal{N}},\, \mathcal{C} - \overline{\mathcal{C}},\, \overline{\mathcal{C}})$
with $v = v_0 + v^\perp$. -/
def elimMap (pq : BifurcationParamSpace R × ElimVars R) : ElimCodom R :=
  let v := normalReconstructCLM R (pq.2.2.2, pq.1.2.1)
  let hv := normalReconstructCLM_mem_even R pq.2.2.2 pq.1.2.1
  (Sobolev.meanCLM (filamentPeriod R) 2 (pertNormalSobolev R pq.1.1 pq.2.1 pq.2.2.1.1 v pq.1.2.2.1),
    (AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 3
      ⟨pertArcDefectSobolev R pq.2.2.1.1 v pq.1.2.2.1,
        pertArcDefectSobolev_mem_evenSubmodule R pq.2.2.1 hv pq.1.2.2⟩,
     Sobolev.meanCLM (filamentPeriod R) 3 (pertArcDefectSobolev R pq.2.2.1.1 v pq.1.2.2.1)))

/-- Explicit coordinate unfolding of `elimMap`. -/
theorem elimMap_def (pq : BifurcationParamSpace R × ElimVars R) :
    elimMap R pq =
      let v := normalReconstructCLM R (pq.2.2.2, pq.1.2.1)
      let hv := normalReconstructCLM_mem_even R pq.2.2.2 pq.1.2.1
      (Sobolev.meanCLM (filamentPeriod R) 2
          (pertNormalSobolev R pq.1.1 pq.2.1 pq.2.2.1.1 v pq.1.2.2.1),
        (AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 3
          ⟨pertArcDefectSobolev R pq.2.2.1.1 v pq.1.2.2.1,
            pertArcDefectSobolev_mem_evenSubmodule R pq.2.2.1 hv pq.1.2.2⟩,
         Sobolev.meanCLM (filamentPeriod R) 3
           (pertArcDefectSobolev R pq.2.2.1.1 v pq.1.2.2.1))) := by rw [elimMap]

private lemma mulCLM_constCLM_left {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (c : ℝ) (f : Sobolev T m) : Sobolev.mulCLM T hm (Sobolev.constCLM T m c) f = c • f := by
  apply Sobolev.toContinuousMap_injective T hm; ext x; simp [smul_eq_mul]

/-- Explicit formula `\eqref{def.F}` for $\mathcal{F}_1 = \overline{\mathcal{N}}$. -/
theorem elimMap_fst_eq (pq : BifurcationParamSpace R × ElimVars R) :
    (elimMap R pq).1 =
      pq.1.1 * Sobolev.meanCLM (filamentPeriod R) 2
          (Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
            (Sobolev.inclusion (by decide : 2 ≤ 4) pq.1.2.1.1)
            (Sobolev.inclusion (by decide : 2 ≤ 3)
              (Sobolev.derivCLM (filamentPeriod R) pq.1.2.2.1))) +
        pq.2.1 * (1 - (1 / R) * pq.2.2.2) := by
  rw [elimMap_def]; dsimp only; rw [pertNormalSobolev_def, normalReconstructCLM_apply]; dsimp only
  have hm_d2 : Sobolev.meanCLM (filamentPeriod R) 2
      (Sobolev.deriv2CLM (filamentPeriod R)
        (Sobolev.constCLM (filamentPeriod R) 4 pq.2.2.2 + pq.1.2.1.1)) = 0 := by
    rw [Sobolev.deriv2CLM_apply]; exact Sobolev.meanCLM_derivCLM (filamentPeriod R) 2 _
  have hm_der (g : Sobolev (filamentPeriod R) 4) : Sobolev.meanCLM (filamentPeriod R) 2
      (Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) g)) = 0 := by
    rw [Sobolev.meanCLM_inclusion]; exact Sobolev.meanCLM_derivCLM (filamentPeriod R) 3 _
  have hm_v : Sobolev.meanCLM (filamentPeriod R) 2
      (Sobolev.inclusion (by decide : 2 ≤ 4)
        (Sobolev.constCLM (filamentPeriod R) 4 pq.2.2.2 + pq.1.2.1.1)) = pq.2.2.2 := by
    rw [map_add, Sobolev.inclusion_constCLM, map_add, Sobolev.meanCLM_constCLM,
      Sobolev.meanCLM_inclusion, meanCLM_eq_zero_of_mem_evenZeroMean pq.1.2.1.2, add_zero]
  have hm_mul : Sobolev.meanCLM (filamentPeriod R) 2
      (Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.inclusion (by decide : 2 ≤ 4)
          (Sobolev.constCLM (filamentPeriod R) 4 pq.2.2.2 + pq.1.2.1.1))
        (Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) pq.1.2.2.1))) =
      Sobolev.meanCLM (filamentPeriod R) 2 (Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.inclusion (by decide : 2 ≤ 4) pq.1.2.1.1)
        (Sobolev.inclusion (by decide : 2 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) pq.1.2.2.1))) := by
    rw [map_add, Sobolev.inclusion_constCLM, map_add, add_apply, map_add,
      mulCLM_constCLM_left, map_smul, hm_der, smul_eq_mul, mul_zero, zero_add]
  simp only [map_add (Sobolev.meanCLM (filamentPeriod R) 2),
    map_sub (Sobolev.meanCLM (filamentPeriod R) 2),
    map_neg (Sobolev.meanCLM (filamentPeriod R) 2),
    map_smul (Sobolev.meanCLM (filamentPeriod R) 2), smul_eq_mul]
  rw [hm_d2, hm_der, hm_der, hm_v, hm_mul, Sobolev.meanCLM_constCLM]; ring

/-- Explicit formula `\eqref{def.F}` for $\mathcal{F}_2 = \mathcal{C} - \overline{\mathcal{C}}$. -/
theorem elimMap_snd_fst_eq (pq : BifurcationParamSpace R × ElimVars R) :
    ((elimMap R pq).2.1 : Sobolev (filamentPeriod R) 3) =
      Sobolev.derivCLM (filamentPeriod R) pq.2.2.1.1 -
        (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) pq.1.2.1.1 +
        Sobolev.fluctCLM (filamentPeriod R) 3 (pertQuadSobolev R pq.2.2.1.1
          (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1) := by
  rw [elimMap_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 3]
  dsimp only; rw [pertArcDefectSobolev_def, normalReconstructCLM_apply]
  have hv_zm := AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
    (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 pq.1.2.1.2).2
  simp only [map_add, map_sub, map_smul, Sobolev.inclusion_constCLM, Sobolev.fluctCLM_constCLM,
    zero_add]
  rw [AddCircle.Sobolev.fluctCLM_eq_self_of_mem_zeroMean
      (AddCircle.Sobolev.derivCLM_mem_zeroMeanSubmodule pq.2.2.1.1),
    AddCircle.Sobolev.fluctCLM_eq_self_of_mem_zeroMean
      (AddCircle.Sobolev.inclusion_mem_zeroMeanSubmodule _ hv_zm)]

/-- Explicit formula `\eqref{def.F}` for $\mathcal{F}_3 = \overline{\mathcal{C}}$. -/
theorem elimMap_snd_snd_eq (pq : BifurcationParamSpace R × ElimVars R) :
    (elimMap R pq).2.2 =
      -(1 / R) * pq.2.2.2 +
        Sobolev.meanCLM (filamentPeriod R) 3 (pertQuadSobolev R pq.2.2.1.1
          (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1) := by
  rw [elimMap_def]; dsimp only; rw [pertArcDefectSobolev_def, normalReconstructCLM_apply]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Sobolev.inclusion_constCLM,
    Sobolev.meanCLM_constCLM, Sobolev.meanCLM_derivCLM, Sobolev.meanCLM_inclusion,
    meanCLM_eq_zero_of_mem_evenZeroMean pq.1.2.1.2, add_zero, zero_sub]; ring

/-- Along the trivial circular branch `(Ω, 0, 0, 0, 0, 0)`, `elimMap` vanishes for all `Ω : ℝ`. -/
@[simp]
theorem elimMap_trivial (Ω : ℝ) : elimMap R ((Ω, 0), (0, 0, 0)) = 0 := by
  ext <;> simp [elimMap_fst_eq, elimMap_snd_fst_eq, elimMap_snd_snd_eq, pertQuadSobolev_def]

/-! #### Smoothness and Fréchet Derivatives of $\mathcal{F}$ -/

private abbrev ElimDom := BifurcationParamSpace R × ElimVars R
private abbrev pOf : ElimDom R →L[ℝ] BifurcationParamSpace R := ContinuousLinearMap.fst ℝ _ _
private abbrev qOf : ElimDom R →L[ℝ] ElimVars R := ContinuousLinearMap.snd ℝ _ _
private abbrev omegaOf : ElimDom R →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (pOf R)
private abbrev vPerpSubOf : ElimDom R →L[ℝ] XEvenDot R :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (pOf R))
private abbrev wSubOf : ElimDom R →L[ℝ] XOdd R :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (pOf R))
private abbrev dVOf : ElimDom R →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (qOf R)
private abbrev uSubOf : ElimDom R →L[ℝ] XOdd R :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (qOf R))
private abbrev v0Of : ElimDom R →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (qOf R))
private abbrev vPerpOf : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
  (AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 4).subtypeL.comp (vPerpSubOf R)
private abbrev wOf : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
  (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 4).subtypeL.comp (wSubOf R)
private abbrev uOf : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
  (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 4).subtypeL.comp (uSubOf R)
private abbrev vOf : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
  (normalReconstructCLM R).comp ((v0Of R).prod (vPerpSubOf R))
private abbrev quadACLM : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3 :=
  (Sobolev.derivCLM (filamentPeriod R)).comp (uOf R) -
    (1 / R) • ((Sobolev.inclusion (by decide : 3 ≤ 4)).comp (vOf R))
private abbrev quadBCLM : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3 :=
  (Sobolev.derivCLM (filamentPeriod R)).comp (vOf R) +
    (1 / R) • ((Sobolev.inclusion (by decide : 3 ≤ 4)).comp (uOf R))
private abbrev quadWCLM : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3 :=
  (Sobolev.derivCLM (filamentPeriod R)).comp (wOf R)

private lemma pertQuadSobolev_eq_bilinear (pq : ElimDom R) :
    pertQuadSobolev R pq.2.2.1.1 (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1 =
      (1 / 2 : ℝ) •
        (Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 3) (quadACLM R pq) (quadACLM R pq) +
         Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 3) (quadBCLM R pq) (quadBCLM R pq) +
         Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 3)
           (quadWCLM R pq) (quadWCLM R pq)) := by
  rw [pertQuadSobolev_def]; rfl

private lemma contDiff_pertQuadSobolev_elim :
    ContDiff ℝ ⊤ (fun pq : ElimDom R ↦
      pertQuadSobolev R pq.2.2.1.1 (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1) := by
  rw [funext (pertQuadSobolev_eq_bilinear R)]
  let M := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 3)
  have hsq (L : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3) :=
    (M.isBoundedBilinearMap.contDiff (n := ⊤)).comp (L.contDiff.prodMk L.contDiff)
  exact (((hsq (quadACLM R)).add (hsq (quadBCLM R))).add (hsq (quadWCLM R))).const_smul (1 / 2 : ℝ)

private def projEvenZeroMeanCLM (m : ℕ) :
    Sobolev (filamentPeriod R) m →L[ℝ]
      ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) m) :=
  (AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM (filamentPeriod R) m).comp
    ((AddCircle.Sobolev.evenProjCLM (filamentPeriod R) m).codRestrict
      (AddCircle.Sobolev.evenSubmodule (filamentPeriod R) m)
      (fun u ↦ AddCircle.Sobolev.evenProjCLM_mem_evenSubmodule (filamentPeriod R) m u))

private lemma projEvenZeroMeanCLM_coe {m : ℕ}
    (u : ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) m)) :
    projEvenZeroMeanCLM R m (u : Sobolev (filamentPeriod R) m) = u := by
  apply Subtype.ext
  have hev := mem_even_of_mem_evenZeroMean u.2
  have hzm := AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
    (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 u.2).2
  simp only [projEvenZeroMeanCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_codRestrict_apply, AddCircle.Sobolev.evenProjCLM_eq_self_of_mem hev,
    AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM,
    AddCircle.Sobolev.fluctCLM_eq_self_of_mem_zeroMean hzm]

/-- The elimination operator `elimMap R` is smooth (`ContDiff ℝ ⊤`) on the entire Banach space. -/
theorem contDiff_elimMap : ContDiff ℝ ⊤ (elimMap R) := by
  have hq := contDiff_pertQuadSobolev_elim R
  have hf1 : ContDiff ℝ ⊤ (fun pq : ElimDom R ↦ (elimMap R pq).1) := by
    rw [funext (elimMap_fst_eq R)]
    let M₂ := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
    let hvp := (Sobolev.inclusion (by decide : 2 ≤ 4)).comp (vPerpOf R)
    let hws := (Sobolev.inclusion (by decide : 2 ≤ 3)).comp (quadWCLM R)
    have hmean := ((Sobolev.meanCLM (filamentPeriod R) 2).contDiff (n := ⊤)).comp
      ((M₂.isBoundedBilinearMap.contDiff (n := ⊤)).comp (hvp.contDiff.prodMk hws.contDiff))
    exact ((omegaOf R).contDiff.mul hmean).add ((dVOf R).contDiff.mul
      ((contDiff_const (c := (1 : ℝ))).sub
        ((contDiff_const (c := (1 / R : ℝ))).mul (v0Of R).contDiff)))
  have hf2_val : ContDiff ℝ ⊤
      (fun pq : ElimDom R ↦ ((elimMap R pq).2.1 : Sobolev (filamentPeriod R) 3)) := by
    rw [funext (elimMap_snd_fst_eq R)]
    exact (((Sobolev.derivCLM (filamentPeriod R)).comp (uOf R)).contDiff.sub
      ((1 / R) • ((Sobolev.inclusion (by decide : 3 ≤ 4)).comp (vPerpOf R))).contDiff).add
      (((Sobolev.fluctCLM (filamentPeriod R) 3).contDiff (n := ⊤)).comp hq)
  have hf2 : ContDiff ℝ ⊤ (fun pq : ElimDom R ↦ (elimMap R pq).2.1) := by
    have heq : (fun pq : ElimDom R ↦ (elimMap R pq).2.1) =
        fun pq ↦ projEvenZeroMeanCLM R 3 ((elimMap R pq).2.1 : Sobolev (filamentPeriod R) 3) :=
      funext fun pq ↦ (projEvenZeroMeanCLM_coe R (elimMap R pq).2.1).symm
    rw [heq]; exact ((projEvenZeroMeanCLM R 3).contDiff (n := ⊤)).comp hf2_val
  have hf3 : ContDiff ℝ ⊤ (fun pq : ElimDom R ↦ (elimMap R pq).2.2) := by
    rw [funext (elimMap_snd_snd_eq R)]
    exact ((contDiff_const (c := -(1 / R : ℝ))).mul ((v0Of R).contDiff (n := ⊤))).add
      (((Sobolev.meanCLM (filamentPeriod R) 3).contDiff (n := ⊤)).comp hq)
  exact hf1.prodMk (hf2.prodMk hf3)

private lemma hasFDerivAt_bilinear_zero
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H) (L₁ : E →L[ℝ] F) (L₂ : E →L[ℝ] G)
    {x₀ : E} (h₁ : L₁ x₀ = 0) (h₂ : L₂ x₀ = 0) :
    HasFDerivAt (fun x ↦ B (L₁ x) (L₂ x)) (0 : E →L[ℝ] H) x₀ := by
  have hb := B.hasFDerivAt_of_bilinear (L₁.hasFDerivAt (x := x₀)) (L₂.hasFDerivAt (x := x₀))
  simp only [h₁, h₂, map_zero, add_zero] at hb; exact hb

private lemma hasFDerivAt_pertQuadSobolev_trivial (Ω₀ : ℝ) :
    HasFDerivAt (fun pq : ElimDom R ↦
        pertQuadSobolev R pq.2.2.1.1 (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1)
      (0 : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3) ((Ω₀, 0), (0, 0, 0)) := by
  rw [funext (pertQuadSobolev_eq_bilinear R)]
  let M := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 3)
  have ha0 : quadACLM R ((Ω₀, 0), (0, 0, 0)) = 0 := by
    simp [quadACLM, uOf, vOf, uSubOf, v0Of, vPerpSubOf]
  have hb0 : quadBCLM R ((Ω₀, 0), (0, 0, 0)) = 0 := by
    simp [quadBCLM, uOf, vOf, uSubOf, v0Of, vPerpSubOf]
  have hw0 : quadWCLM R ((Ω₀, 0), (0, 0, 0)) = 0 := by simp [quadWCLM, wOf, wSubOf]
  convert (((hasFDerivAt_bilinear_zero M (quadACLM R) (quadACLM R) ha0 ha0).add
    (hasFDerivAt_bilinear_zero M (quadBCLM R) (quadBCLM R) hb0 hb0)).add
    (hasFDerivAt_bilinear_zero M (quadWCLM R) (quadWCLM R) hw0 hw0)).const_smul (1 / 2 : ℝ) using 1
  simp

/-- Partial Fréchet derivative $D_{(\delta V, u, v_0)} \mathcal{F}(\Omega_0, 0, 0, 0, 0, 0) =
\mathrm{diag}(1, \partial_s, -1/R)$ bundled as a topological linear isomorphism. -/
def elimFDerivElim (_Ω₀ : ℝ) : ElimVars R ≃L[ℝ] ElimCodom R where
  toFun q := (q.1, (AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3 q.2.1, -(1 / R) * q.2.2))
  invFun η :=
    (η.1, (AddCircle.Sobolev.antiderivEvenZeroMeanCLM (filamentPeriod R) 3 η.2.1, -R * η.2.2))
  map_add' q₁ q₂ := Prod.ext rfl (Prod.ext (map_add _ _ _) (by simp [mul_add]))
  map_smul' c q := Prod.ext rfl (Prod.ext (map_smul _ _ _) (by simp; ring))
  left_inv q := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; rw [AddCircle.Sobolev.derivOddEquiv_apply]
      exact AddCircle.Sobolev.antiderivEvenZeroMeanCLM_derivOddToEvenZeroMeanCLM
        (filamentPeriod R) 3 q.2.1
    · have hR : R ≠ 0 := (Fact.out : 0 < R).ne'; dsimp only; field_simp
  right_inv η := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; rw [AddCircle.Sobolev.derivOddEquiv_apply]
      exact AddCircle.Sobolev.derivOddToEvenZeroMeanCLM_antiderivEvenZeroMeanCLM
        (filamentPeriod R) 3 η.2.1
    · have hR : R ≠ 0 := (Fact.out : 0 < R).ne'; dsimp only; field_simp
  continuous_toFun := continuous_fst.prodMk
    (((AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3).continuous.comp
        (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_snd)))
  continuous_invFun := continuous_fst.prodMk
    (((AddCircle.Sobolev.antiderivEvenZeroMeanCLM (filamentPeriod R) 3).continuous.comp
        (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_snd)))

/-- Pointwise evaluation of `elimFDerivElim`. -/
@[simp, grind =]
theorem elimFDerivElim_apply (Ω₀ : ℝ) (q : ElimVars R) :
    elimFDerivElim R Ω₀ q =
      (q.1, (AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3 q.2.1, -(1 / R) * q.2.2)) := by
  rw [elimFDerivElim]; rfl

/-- Pointwise evaluation of `(elimFDerivElim R Ω₀).symm`. -/
@[simp, grind =]
theorem elimFDerivElim_symm_apply (Ω₀ : ℝ) (η : ElimCodom R) :
    (elimFDerivElim R Ω₀).symm η =
      (η.1, (AddCircle.Sobolev.antiderivEvenZeroMeanCLM (filamentPeriod R) 3 η.2.1,
        -R * η.2.2)) := by rw [elimFDerivElim]; rfl

/-- Partial Fréchet derivative $D_{(\Omega, v^\perp, w)} \mathcal{F}(\Omega_0, 0, 0, 0, 0, 0)$
sending $(h_\Omega, (h_{v^\perp}, h_w)) \mapsto (0, -(1/R) h_{v^\perp}, 0)$. -/
def elimFDerivParam (_Ω₀ : ℝ) : BifurcationParamSpace R →L[ℝ] ElimCodom R :=
  (0 : BifurcationParamSpace R →L[ℝ] ℝ).prod
    (((-((1 / R) • AddCircle.Sobolev.inclusionEvenZeroMean (T := filamentPeriod R)
        (by decide : 3 ≤ 4))).comp
      ((ContinuousLinearMap.fst ℝ (XEvenDot R) (XOdd R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (BifurcationState R)))).prod
      (0 : BifurcationParamSpace R →L[ℝ] ℝ))

/-- Pointwise evaluation of `elimFDerivParam`. -/
@[simp, grind =]
theorem elimFDerivParam_apply (Ω₀ : ℝ) (h : BifurcationParamSpace R) :
    elimFDerivParam R Ω₀ h =
      (0, (-((1 / R) • AddCircle.Sobolev.inclusionEvenZeroMean (T := filamentPeriod R)
        (by decide : 3 ≤ 4) h.2.1), 0)) := by rw [elimFDerivParam]; rfl

/-- Total Fréchet derivative of `elimMap R` at $\Lambda_0 = ((\Omega_0, 0), (0, 0, 0))$. -/
def elimTotalFDeriv (Ω₀ : ℝ) : BifurcationParamSpace R × ElimVars R →L[ℝ] ElimCodom R :=
  (elimFDerivParam R Ω₀).comp (pOf R) + (elimFDerivElim R Ω₀).toContinuousLinearMap.comp (qOf R)

/-- Pointwise evaluation of `elimTotalFDeriv`. -/
@[simp, grind =]
theorem elimTotalFDeriv_apply (Ω₀ : ℝ) (h : BifurcationParamSpace R × ElimVars R) :
    elimTotalFDeriv R Ω₀ h = elimFDerivParam R Ω₀ h.1 + elimFDerivElim R Ω₀ h.2 := by
  rw [elimTotalFDeriv]; rfl

/-- Exact Fréchet differentiability of `elimMap R` at $\Lambda_0 = ((\Omega_0, 0), (0, 0, 0))$. -/
theorem hasFDerivAt_elimMap_trivial (Ω₀ : ℝ) :
    HasFDerivAt (elimMap R) (elimTotalFDeriv R Ω₀) ((Ω₀, 0), (0, 0, 0)) := by
  have hq := hasFDerivAt_pertQuadSobolev_trivial R Ω₀
  have hf1 : HasFDerivAt (fun pq : ElimDom R ↦ (elimMap R pq).1) (dVOf R) ((Ω₀, 0), (0, 0, 0)) := by
    rw [funext (elimMap_fst_eq R)]
    let M₂ := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
    let hvp := (Sobolev.inclusion (by decide : 2 ≤ 4)).comp (vPerpOf R)
    let hws := (Sobolev.inclusion (by decide : 2 ≤ 3)).comp (quadWCLM R)
    have hvp0 : hvp ((Ω₀, 0), (0, 0, 0)) = 0 := by simp [hvp, vPerpOf, vPerpSubOf]
    have hws0 : hws ((Ω₀, 0), (0, 0, 0)) = 0 := by simp [hws, quadWCLM, wOf, wSubOf]
    have hm_quad : HasFDerivAt
        (fun pq : ElimDom R ↦ Sobolev.meanCLM (filamentPeriod R) 2 (M₂ (hvp pq) (hws pq)))
        (0 : ElimDom R →L[ℝ] ℝ) ((Ω₀, 0), (0, 0, 0)) := by
      have hb := hasFDerivAt_bilinear_zero M₂ hvp hws hvp0 hws0
      exact (((Sobolev.meanCLM (filamentPeriod R) 2).hasFDerivAt
        (x := M₂ (hvp ((Ω₀, 0), (0, 0, 0))) (hws ((Ω₀, 0), (0, 0, 0))))).comp
        ((Ω₀, 0), (0, 0, 0)) hb).congr_fderiv (ContinuousLinearMap.comp_zero _)
    have hmul1 : HasFDerivAt (fun pq : ElimDom R ↦
        omegaOf R pq * Sobolev.meanCLM (filamentPeriod R) 2 (M₂ (hvp pq) (hws pq)))
        (0 : ElimDom R →L[ℝ] ℝ) ((Ω₀, 0), (0, 0, 0)) :=
      ((omegaOf R).hasFDerivAt.mul hm_quad).congr_fderiv
        (ContinuousLinearMap.ext fun _ : ElimDom R ↦ by simp [hvp0])
    have hlin :=
      (((v0Of R).hasFDerivAt (x := ((Ω₀, 0), (0, 0, 0)))).const_mul (1 / R)).const_sub 1
    exact (hmul1.add ((dVOf R).hasFDerivAt.mul hlin)).congr_fderiv
      (ContinuousLinearMap.ext fun _ : ElimDom R ↦ by simp [dVOf, v0Of])
  let D₂ : ElimDom R →L[ℝ] ZEvenDot R :=
    (AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3).toContinuousLinearMap.comp (uSubOf R) -
      (1 / R) • ((AddCircle.Sobolev.inclusionEvenZeroMean (T := filamentPeriod R)
        (by decide : 3 ≤ 4)).comp (vPerpSubOf R))
  have hf2 : HasFDerivAt (fun pq : ElimDom R ↦ (elimMap R pq).2.1) D₂ ((Ω₀, 0), (0, 0, 0)) := by
    have hval : HasFDerivAt
        (fun pq : ElimDom R ↦ ((elimMap R pq).2.1 : Sobolev (filamentPeriod R) 3))
        ((AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 3).subtypeL.comp D₂)
        ((Ω₀, 0), (0, 0, 0)) := by
      rw [funext (elimMap_snd_fst_eq R)]
      have hfl : HasFDerivAt (fun pq : ElimDom R ↦ Sobolev.fluctCLM (filamentPeriod R) 3
            (pertQuadSobolev R pq.2.2.1.1 (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1))
          (0 : ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3) ((Ω₀, 0), (0, 0, 0)) :=
        (((Sobolev.fluctCLM (filamentPeriod R) 3).hasFDerivAt
          (x := pertQuadSobolev R 0 (normalReconstructCLM R (0, 0)) 0)).comp
          ((Ω₀, 0), (0, 0, 0)) hq).congr_fderiv (ContinuousLinearMap.comp_zero _)
      have hcongr : ((Sobolev.derivCLM (filamentPeriod R)).comp (uOf R) -
            (1 / R) • ((Sobolev.inclusion (by decide : 3 ≤ 4)).comp (vPerpOf R)) + 0 :
          ElimDom R →L[ℝ] Sobolev (filamentPeriod R) 3) =
          (AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 3).subtypeL.comp D₂ := by
        refine ContinuousLinearMap.ext fun pq : ElimDom R ↦ ?_
        simp only [D₂, uOf, vPerpOf, sub_apply, ContinuousLinearMap.comp_apply,
          smul_apply, add_zero, map_sub, map_smul]
        change _ = ((AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3 (uSubOf R pq) :
          ZEvenDot R) : Sobolev (filamentPeriod R) 3) - _
        rw [AddCircle.Sobolev.derivOddEquiv_apply, AddCircle.Sobolev.coe_derivOddToEvenZeroMeanCLM]
        simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]
        rw [AddCircle.Sobolev.coe_inclusionEvenZeroMean]; rfl
      rw [← hcongr]
      exact (((Sobolev.derivCLM (filamentPeriod R)).comp (uOf R)).hasFDerivAt.sub
        ((1 / R) • ((Sobolev.inclusion (by decide : 3 ≤ 4)).comp (vPerpOf R))).hasFDerivAt).add hfl
    have hcomp := (projEvenZeroMeanCLM R 3).hasFDerivAt.comp _ hval
    have heq1 : (⇑(projEvenZeroMeanCLM R 3) ∘
        fun pq : ElimDom R ↦ ((elimMap R pq).2.1 : Sobolev (filamentPeriod R) 3)) =
        fun pq ↦ (elimMap R pq).2.1 := funext fun pq ↦ projEvenZeroMeanCLM_coe R (elimMap R pq).2.1
    have heq2 : (projEvenZeroMeanCLM R 3).comp
        ((AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 3).subtypeL.comp D₂) = D₂ :=
      ContinuousLinearMap.ext fun pq ↦ projEvenZeroMeanCLM_coe R (D₂ pq)
    rw [heq1, heq2] at hcomp; exact hcomp
  have hf3 : HasFDerivAt (fun pq : ElimDom R ↦ (elimMap R pq).2.2)
      (-((1 / R) • v0Of R)) ((Ω₀, 0), (0, 0, 0)) := by
    rw [funext (elimMap_snd_snd_eq R)]
    have hm : HasFDerivAt (fun pq : ElimDom R ↦ Sobolev.meanCLM (filamentPeriod R) 3
          (pertQuadSobolev R pq.2.2.1.1 (normalReconstructCLM R (pq.2.2.2, pq.1.2.1)) pq.1.2.2.1))
        (0 : ElimDom R →L[ℝ] ℝ) ((Ω₀, 0), (0, 0, 0)) :=
      (((Sobolev.meanCLM (filamentPeriod R) 3).hasFDerivAt
        (x := pertQuadSobolev R 0 (normalReconstructCLM R (0, 0)) 0)).comp
        ((Ω₀, 0), (0, 0, 0)) hq).congr_fderiv (ContinuousLinearMap.comp_zero _)
    exact ((((v0Of R).hasFDerivAt (x := ((Ω₀, 0), (0, 0, 0)))).const_mul (-(1 / R))).add
      hm).congr_fderiv (ContinuousLinearMap.ext fun _ : ElimDom R ↦ by simp [neg_smul])
  refine (hf1.prodMk (hf2.prodMk hf3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [elimTotalFDeriv_apply, dVOf, qOf]
  · apply Subtype.ext
    simp only [elimTotalFDeriv_apply, D₂, uSubOf, vPerpSubOf, pOf, qOf,
      ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', elimFDerivParam_apply,
      elimFDerivElim_apply, Prod.mk_add_mk, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
      Submodule.coe_smul_of_tower]
    change ((AddCircle.Sobolev.derivOddEquiv (filamentPeriod R) 3 h.2.2.1 : ZEvenDot R) :
      Sobolev (filamentPeriod R) 3) - _ = _
    rw [AddCircle.Sobolev.derivOddEquiv_apply, AddCircle.Sobolev.coe_derivOddToEvenZeroMeanCLM]
    exact sub_eq_neg_add _ _
  · simp [elimTotalFDeriv_apply, v0Of, qOf]

end EliminationOperator

/-! ### 3. Implicit Function Theorem Reduction (Proposition 3.1) -/

section ImplicitReduction
variable (R : ℝ) [Fact (0 < R)]

private lemma elimTotalFDeriv_comp_inr (Ω₀ : ℝ) :
    (elimTotalFDeriv R Ω₀).comp (ContinuousLinearMap.inr ℝ (BifurcationParamSpace R) (ElimVars R)) =
      (elimFDerivElim R Ω₀).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun q ↦ Prod.ext (by simp [elimTotalFDeriv_apply])
    (Prod.ext (by simp [elimTotalFDeriv_apply]) (by simp [elimTotalFDeriv_apply]))

/-- Right-hand partial derivative $D_{(\delta V, u, v_0)} \mathcal{F}(\Omega_0, 0, 0, 0, 0, 0)$ is
invertible. -/
theorem elimTotalFDeriv_isInvertible_right (Ω₀ : ℝ) :
    ((elimTotalFDeriv R Ω₀).comp
      (ContinuousLinearMap.inr ℝ (BifurcationParamSpace R) (ElimVars R))).IsInvertible :=
  ⟨elimFDerivElim R Ω₀, (elimTotalFDeriv_comp_inr R Ω₀).symm⟩

/-- Strict Fréchet differentiability of `elimMap R` at $\Lambda_0 = ((\Omega_0, 0), (0, 0, 0))$. -/
theorem hasStrictFDerivAt_elimMap_trivial (Ω₀ : ℝ) :
    HasStrictFDerivAt (elimMap R) (elimTotalFDeriv R Ω₀) ((Ω₀, 0), (0, 0, 0)) :=
  ((contDiff_elimMap R).contDiffAt).hasStrictFDerivAt (hasFDerivAt_elimMap_trivial R Ω₀) (by simp)

/-- Total implicit elimination map $\varphi_{\Omega_0}$ produced by the Implicit Function Theorem
at $(\Omega_0, 0, 0)$. -/
def elimImplicitFn (Ω₀ : ℝ) : BifurcationParamSpace R → ElimVars R :=
  HasStrictFDerivAt.implicitFunctionOfProdDomain
    (hasStrictFDerivAt_elimMap_trivial R Ω₀) (elimTotalFDeriv_isInvertible_right R Ω₀)

/-- Definitional unfolding of `elimImplicitFn`. -/
theorem elimImplicitFn_def (Ω₀ : ℝ) :
    elimImplicitFn R Ω₀ = HasStrictFDerivAt.implicitFunctionOfProdDomain
      (hasStrictFDerivAt_elimMap_trivial R Ω₀) (elimTotalFDeriv_isInvertible_right R Ω₀) := by
  rw [elimImplicitFn]

/-- Local uniqueness equivalence near `((Ω₀, 0), 0)`:
`elimMap R v = 0 ↔ elimImplicitFn R Ω₀ v.1 = v.2`. -/
theorem eventually_elimMap_eq_zero_iff (Ω₀ : ℝ) :
    ∀ᶠ v in 𝓝 (((Ω₀, 0), (0 : ElimVars R)) : BifurcationParamSpace R × ElimVars R),
      elimMap R v = 0 ↔ elimImplicitFn R Ω₀ v.1 = v.2 := by
  rw [elimImplicitFn_def]
  have h := HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
    (hasStrictFDerivAt_elimMap_trivial R Ω₀) (elimTotalFDeriv_isInvertible_right R Ω₀)
  rw [elimMap_trivial] at h; exact h

/-- Value of `elimImplicitFn R Ω₀` at `(Ω₀, 0)` is `(0, 0, 0)`. -/
@[simp]
theorem elimImplicitFn_base (Ω₀ : ℝ) : elimImplicitFn R Ω₀ (Ω₀, 0) = 0 :=
  ((eventually_elimMap_eq_zero_iff R Ω₀).self_of_nhds).1 (elimMap_trivial R Ω₀)

/-- `elimImplicitFn R Ω₀` is `ContDiffAt ℝ ⊤` at `(Ω₀, 0)`. -/
theorem contDiffAt_elimImplicitFn_base (Ω₀ : ℝ) : ContDiffAt ℝ ⊤ (elimImplicitFn R Ω₀) (Ω₀, 0) := by
  let hs := hasStrictFDerivAt_elimMap_trivial R Ω₀
  let hinv := elimTotalFDeriv_isInvertible_right R Ω₀
  rw [elimImplicitFn_def,
    HasStrictFDerivAt.implicitFunctionOfProdDomain_eq_jointImplicitFunctionOfProdDomain hs hinv]
  have hjoint := HasStrictFDerivAt.contDiffAt_jointImplicitFunctionOfProdDomain hs hinv
    ((contDiff_elimMap R).contDiffAt (x := ((Ω₀, 0), (0, 0, 0))))
  simp only [elimMap_trivial] at hjoint ⊢
  exact hjoint.comp ((Ω₀, 0) : BifurcationParamSpace R)
    ((contDiffAt_id (x := ((Ω₀, 0) : BifurcationParamSpace R))).prodMk
      (contDiffAt_const (𝕜 := ℝ) (n := ω) (x := ((Ω₀, 0) : BifurcationParamSpace R))
        (c := (0 : ElimCodom R))))

/-- Near `(Ω₀, 0)`, `elimImplicitFn R Ω₀` solves `elimMap R (p, elimImplicitFn R Ω₀ p) = 0`. -/
theorem eventually_elimMap_elimImplicitFn (Ω₀ : ℝ) :
    ∀ᶠ p in 𝓝 (Ω₀, 0), elimMap R (p, elimImplicitFn R Ω₀ p) = 0 := by
  rw [elimImplicitFn_def]
  have h := HasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (hasStrictFDerivAt_elimMap_trivial R Ω₀) (elimTotalFDeriv_isInvertible_right R Ω₀)
  rw [elimMap_trivial] at h; exact h

/-- Along `(Ω, 0)`, `elimImplicitFn R Ω₀ (Ω, 0) = 0` for `Ω` near `Ω₀`. -/
theorem elimImplicitFn_trivial (Ω₀ : ℝ) : ∀ᶠ Ω in 𝓝 Ω₀, elimImplicitFn R Ω₀ (Ω, 0) = 0 := by
  have hcont : ContinuousAt (fun Ω : ℝ ↦ (((Ω, (0 : BifurcationState R)), (0 : ElimVars R)))) Ω₀ :=
    (continuous_id.prodMk continuous_const).continuousAt.prodMk continuousAt_const
  have ht : Tendsto (fun Ω : ℝ ↦ (((Ω, (0 : BifurcationState R)), (0 : ElimVars R))))
      (𝓝 Ω₀) (𝓝 ((Ω₀, 0), (0 : ElimVars R))) := by simpa using hcont.tendsto
  filter_upwards [ht.eventually (eventually_elimMap_eq_zero_iff R Ω₀)] with Ω hΩ
  exact hΩ.1 (elimMap_trivial R Ω)

private lemma exists_elimImplicitDomain (Ω₀ : ℝ) :
    ∃ U : Set (BifurcationParamSpace R), IsOpen U ∧ (Ω₀, 0) ∈ U ∧
      ContDiffOn ℝ ⊤ (elimImplicitFn R Ω₀) U ∧
      (∀ p ∈ U, elimMap R (p, elimImplicitFn R Ω₀ p) = 0) ∧
      (∀ p ∈ U, elimImplicitFn R Ω₀ (p.1, 0) = 0) := by
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := (contDiffAt_elimImplicitFn_base R Ω₀).contDiffOn le_rfl (by simp)
  have htriv_p : ∀ᶠ p : BifurcationParamSpace R in 𝓝 (Ω₀, 0), elimImplicitFn R Ω₀ (p.1, 0) = 0 :=
    (continuous_fst.tendsto (Ω₀, (0 : BifurcationState R))).eventually (elimImplicitFn_trivial R Ω₀)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := eventually_nhds_iff.1
    (Filter.inter_mem hU₁_nhds ((eventually_elimMap_elimImplicitFn R Ω₀).and htriv_p))
  exact ⟨U, hU_open, hU_mem, hU₁_cd.mono fun p hp ↦ (hU_sub p hp).1,
    fun p hp ↦ (hU_sub p hp).2.1, fun p hp ↦ (hU_sub p hp).2.2⟩

/-- Open neighborhood $U_{\Omega_0}$ of $(\Omega_0, 0)$ on which `elimImplicitFn R Ω₀` is smooth
and solves $\mathcal{F}(p, \varphi(p)) = 0$. -/
def elimImplicitDomain (Ω₀ : ℝ) : Set (BifurcationParamSpace R) :=
  Classical.choose (exists_elimImplicitDomain R Ω₀)

/-- `elimImplicitDomain R Ω₀` is open. -/
theorem isOpen_elimImplicitDomain (Ω₀ : ℝ) : IsOpen (elimImplicitDomain R Ω₀) :=
  (Classical.choose_spec (exists_elimImplicitDomain R Ω₀)).1

/-- `(Ω₀, 0)` lies in `elimImplicitDomain R Ω₀`. -/
theorem mem_elimImplicitDomain_trivial (Ω₀ : ℝ) : (Ω₀, 0) ∈ elimImplicitDomain R Ω₀ :=
  (Classical.choose_spec (exists_elimImplicitDomain R Ω₀)).2.1

/-- `elimImplicitFn R Ω₀` is smooth (`ContDiffOn ℝ ⊤`) on `elimImplicitDomain R Ω₀`. -/
theorem contDiffOn_elimImplicitFn (Ω₀ : ℝ) :
    ContDiffOn ℝ ⊤ (elimImplicitFn R Ω₀) (elimImplicitDomain R Ω₀) :=
  (Classical.choose_spec (exists_elimImplicitDomain R Ω₀)).2.2.1

/-- `elimImplicitFn R Ω₀` solves `elimMap R (p, elimImplicitFn R Ω₀ p) = 0` on
`elimImplicitDomain R Ω₀`. -/
theorem elimMap_elimImplicitFn (Ω₀ : ℝ) {p : BifurcationParamSpace R}
    (hp : p ∈ elimImplicitDomain R Ω₀) : elimMap R (p, elimImplicitFn R Ω₀ p) = 0 :=
  (Classical.choose_spec (exists_elimImplicitDomain R Ω₀)).2.2.2.1 p hp

/-- For any `p ∈ elimImplicitDomain R Ω₀`, `elimImplicitFn R Ω₀ (p.1, 0) = 0`. -/
theorem elimImplicitFn_fst_zero_of_mem (Ω₀ : ℝ) {p : BifurcationParamSpace R}
    (hp : p ∈ elimImplicitDomain R Ω₀) : elimImplicitFn R Ω₀ (p.1, 0) = 0 :=
  (Classical.choose_spec (exists_elimImplicitDomain R Ω₀)).2.2.2.2 p hp

/-- First-order derivative formula `\eqref{eq.prop.IFT}` at `(Ω₀, 0)`. -/
theorem hasFDerivAt_elimImplicitFn_base (Ω₀ : ℝ) :
    HasFDerivAt (elimImplicitFn R Ω₀)
      (-((elimFDerivElim R Ω₀).symm.toContinuousLinearMap.comp (elimFDerivParam R Ω₀)))
      (Ω₀, 0) := by
  have hfd : HasFDerivAt (elimImplicitFn R Ω₀) (fderiv ℝ (elimImplicitFn R Ω₀) (Ω₀, 0)) (Ω₀, 0) :=
    ((contDiffAt_elimImplicitFn_base R Ω₀).differentiableAt (by simp)).hasFDerivAt
  have hid := (((contDiff_elimMap R).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
    (Ω₀, 0) ((hasFDerivAt_id (Ω₀, 0)).prodMk hfd)).unique
    ((hasFDerivAt_const (0 : ElimCodom R) (Ω₀, 0)).congr_of_eventuallyEq
      (eventually_elimMap_elimImplicitFn R Ω₀))
  have hfd0 : fderiv ℝ (elimMap R) ((Ω₀, 0), 0) = elimTotalFDeriv R Ω₀ :=
    (hasFDerivAt_elimMap_trivial R Ω₀).fderiv
  simp only [id_eq, elimImplicitFn_base, hfd0] at hid
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have h0 := congrArg (fun L : BifurcationParamSpace R →L[ℝ] ElimCodom R ↦ L h) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, elimTotalFDeriv_apply] at h0
  have h1 := congrArg (elimFDerivElim R Ω₀).symm h0
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply, map_zero] at h1
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact eq_neg_of_add_eq_zero_right h1

/-- Explicit directional derivative `\eqref{eq.prop.IFT}`:
$D_{(v^\perp, w)}\varphi(\Omega_0, 0, 0)(h_{v^\perp}, h_w) =
(0, (1/R)\partial_s^{-1} h_{v^\perp}, 0)$. -/
theorem fderiv_elimImplicitFn_base_apply (Ω₀ : ℝ) (hΩ : ℝ) (hvPerp : XEvenDot R) (hw : XOdd R) :
    fderiv ℝ (elimImplicitFn R Ω₀) (Ω₀, 0) (hΩ, (hvPerp, hw)) =
      (0, ((1 / R) • AddCircle.Sobolev.antiderivEvenZeroMeanCLM (filamentPeriod R) 3
        (AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 3 ≤ 4) hvPerp), 0)) := by
  rw [(hasFDerivAt_elimImplicitFn_base R Ω₀).fderiv]; simp

/-- **Proposition 3.1**: existence, uniqueness, smoothness, and derivative
`\eqref{eq.prop.IFT}` of the implicit map $\varphi : U \to W$. -/
theorem exists_elimImplicit (Ω₀ : ℝ) :
    ∃ (U : Set (BifurcationParamSpace R)) (W : Set (ElimVars R)),
      IsOpen U ∧ IsOpen W ∧ ∃ (hU₀ : (Ω₀, 0) ∈ U) (hW₀ : (0 : ElimVars R) ∈ W) (φ : U → W),
      (∀ p : U, elimMap R (p.1, (φ p).1) = 0) ∧
      (∀ (p : U) (q : W), elimMap R (p.1, q.1) = 0 → φ p = q) ∧
      ContDiffOn ℝ ⊤ (fun p : BifurcationParamSpace R ↦ elimImplicitFn R Ω₀ p) U ∧
      (∀ p : U, (φ p : ElimVars R) = elimImplicitFn R Ω₀ p.1) ∧
      φ ⟨(Ω₀, 0), hU₀⟩ = ⟨0, hW₀⟩ ∧
      (∀ (hΩ : ℝ) (hvPerp : XEvenDot R) (hw : XOdd R),
        fderiv ℝ (fun p : BifurcationParamSpace R ↦ elimImplicitFn R Ω₀ p) (Ω₀, 0)
          (hΩ, (hvPerp, hw)) =
          (0, ((1 / R) • AddCircle.Sobolev.antiderivEvenZeroMeanCLM (filamentPeriod R) 3
            (AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 3 ≤ 4) hvPerp), 0))) := by
  obtain ⟨U₀, hU₀_nhds, W₀, hW₀_nhds, hiff⟩ :=
    mem_nhds_prod_iff.1 (eventually_elimMap_eq_zero_iff R Ω₀)
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.1 hW₀_nhds
  have hpre : elimImplicitFn R Ω₀ ⁻¹' W ∈ 𝓝 (Ω₀, 0) :=
    (contDiffAt_elimImplicitFn_base R Ω₀).continuousAt.preimage_mem_nhds
      (by simpa using hW_open.mem_nhds hW_mem)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hU₀_nhds ((isOpen_elimImplicitDomain R Ω₀).mem_nhds
      (mem_elimImplicitDomain_trivial R Ω₀))) hpre)
  let φ : U → W := fun p ↦ ⟨elimImplicitFn R Ω₀ p.1, (hU_sub p.2).2⟩
  exact ⟨U, W, hU_open, hW_open, hU_mem, hW_mem, φ,
    fun p ↦ elimMap_elimImplicitFn R Ω₀ (hU_sub p.2).1.2,
    fun p q hzero ↦ Subtype.ext ((hiff ⟨(hU_sub p.2).1.1, hW_sub q.2⟩).1 hzero),
    (contDiffOn_elimImplicitFn R Ω₀).mono fun p hp ↦ (hU_sub hp).1.2,
    fun _ ↦ rfl, Subtype.ext (elimImplicitFn_base R Ω₀), fderiv_elimImplicitFn_base_apply R Ω₀⟩

end ImplicitReduction

/-! ### 4. Reduced Operator $\mathcal{G}$ and Linearized Operator $\mathcal{L}_\Omega$ -/

section ReducedAndLinearized
variable (R : ℝ) [Fact (0 < R)]

private def projOddCLM (m : ℕ) :
    Sobolev (filamentPeriod R) m →L[ℝ] ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) m) :=
  (AddCircle.Sobolev.oddProjCLM (filamentPeriod R) m).codRestrict
    (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) m)
    (fun u ↦ AddCircle.Sobolev.oddProjCLM_mem_oddSubmodule (filamentPeriod R) m u)

private lemma projOddCLM_coe {m : ℕ} (u : ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) m)) :
    projOddCLM R m (u : Sobolev (filamentPeriod R) m) = u := by
  apply Subtype.ext; simp [projOddCLM, AddCircle.Sobolev.oddProjCLM_eq_self_of_mem u.2]

/-- Reduced bifurcation operator `\label{def.G1}`, `\label{def.G2}`:
$\mathcal{G}(\Omega, v^\perp, w) =
\bigl((\mathcal{N} - \overline{\mathcal{N}})(\Omega, v^\perp, w, \varphi_{\Omega_0}),
\mathcal{B}(\Omega, v^\perp, w, \varphi_{\Omega_0})\bigr)$. -/
def reducedOp (Ω₀ : ℝ) (p : BifurcationParamSpace R) : BifurcationCodom R :=
  let q := elimImplicitFn R Ω₀ p; let v := normalReconstructCLM R (q.2.2, p.2.1)
  let hv := normalReconstructCLM_mem_even R q.2.2 p.2.1
  (AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 2
      ⟨pertNormalSobolev R p.1 q.1 q.2.1.1 v p.2.2.1,
        pertNormalSobolev_mem_evenSubmodule R p.1 q.1 q.2.1 hv p.2.2⟩,
   ⟨pertBinormalSobolev R p.1 q.2.1.1 v p.2.2.1,
      pertBinormalSobolev_mem_oddSubmodule R p.1 q.2.1 hv p.2.2⟩)

/-- Definitional unfolding of `reducedOp`. -/
theorem reducedOp_def (Ω₀ : ℝ) (p : BifurcationParamSpace R) :
    reducedOp R Ω₀ p =
      let q := elimImplicitFn R Ω₀ p; let v := normalReconstructCLM R (q.2.2, p.2.1)
      let hv := normalReconstructCLM_mem_even R q.2.2 p.2.1
      (AddCircle.Sobolev.fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 2
          ⟨pertNormalSobolev R p.1 q.1 q.2.1.1 v p.2.2.1,
            pertNormalSobolev_mem_evenSubmodule R p.1 q.1 q.2.1 hv p.2.2⟩,
       ⟨pertBinormalSobolev R p.1 q.2.1.1 v p.2.2.1,
          pertBinormalSobolev_mem_oddSubmodule R p.1 q.2.1 hv p.2.2⟩) := by rw [reducedOp]

/-- The reduced operator `reducedOp R Ω₀` is smooth (`ContDiffOn ℝ ⊤`) on
`elimImplicitDomain R Ω₀`. -/
theorem contDiffOn_reducedOp (Ω₀ : ℝ) :
    ContDiffOn ℝ ⊤ (reducedOp R Ω₀) (elimImplicitDomain R Ω₀) := by
  let T := filamentPeriod R; let U := elimImplicitDomain R Ω₀
  have hq := contDiffOn_elimImplicitFn R Ω₀
  have hΩ : ContDiffOn ℝ ⊤ (fun p : BifurcationParamSpace R ↦ p.1) U := contDiff_fst.contDiffOn
  have hdV := contDiff_fst.comp_contDiffOn hq
  have hu := (((AddCircle.Sobolev.oddSubmodule T 4).subtypeL.contDiff (n := ⊤)).comp_contDiffOn
    (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hq)))
  have hv₀ := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hq)
  have hv := ((normalReconstructCLM R).contDiff (n := ⊤)).comp_contDiffOn
    (hv₀.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hw : ContDiffOn ℝ ⊤ (fun p : BifurcationParamSpace R ↦ p.2.2.1) U :=
    (((AddCircle.Sobolev.oddSubmodule T 4).subtypeL.contDiff (n := ⊤)).comp
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  let M₂ := Sobolev.mulCLM T (by decide : 1 ≤ 2)
  have hinc4 (f : BifurcationParamSpace R → Sobolev T 4) (hf : ContDiffOn ℝ ⊤ f U) :=
    ((Sobolev.inclusion (by decide : 2 ≤ 4)).contDiff (n := ⊤)).comp_contDiffOn hf
  have hder3 (f : BifurcationParamSpace R → Sobolev T 4) (hf : ContDiffOn ℝ ⊤ f U) :=
    (((Sobolev.inclusion (by decide : 2 ≤ 3)).comp (Sobolev.derivCLM T)).contDiff
      (n := ⊤)).comp_contDiffOn hf
  have hu₂ := hinc4 _ hu; have hv₂ := hinc4 _ hv
  have hus := hder3 _ hu; have hvs := hder3 _ hv; have hws := hder3 _ hw
  have hg1_val : ContDiffOn ℝ ⊤
      (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).1 : Sobolev T 2)) U := by
    have hfun : (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).1 : Sobolev T 2)) =
        fun p ↦ Sobolev.fluctCLM T 2 (pertNormalSobolev R p.1 (elimImplicitFn R Ω₀ p).1
          (elimImplicitFn R Ω₀ p).2.1.1
          (normalReconstructCLM R ((elimImplicitFn R Ω₀ p).2.2, p.2.1)) p.2.2.1) :=
      funext fun p ↦ by rw [reducedOp_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM T 2]
    rw [hfun]; simp only [pertNormalSobolev_def]
    have hvss := ((Sobolev.deriv2CLM T).contDiff (n := ⊤)).comp_contDiffOn hv
    have hm1 := (M₂.isBoundedBilinearMap.contDiff (n := ⊤)).comp_contDiffOn (hv₂.prodMk hws)
    exact ((Sobolev.fluctCLM T 2).contDiff (n := ⊤)).comp_contDiffOn
      ((((hvss.neg.sub (hus.const_smul (1 / R))).sub ((contDiffOn_const.mul hΩ).smul hws)).add
        (hΩ.smul hm1)).add (hdV.smul ((contDiffOn_const.add hus).sub (hv₂.const_smul (1 / R)))))
  have hg2_val : ContDiffOn ℝ ⊤
      (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).2 : Sobolev T 2)) U := by
    have hfun : (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).2 : Sobolev T 2)) =
        fun p ↦ pertBinormalSobolev R p.1 (elimImplicitFn R Ω₀ p).2.1.1
          (normalReconstructCLM R ((elimImplicitFn R Ω₀ p).2.2, p.2.1)) p.2.2.1 :=
      funext fun p ↦ by rw [reducedOp_def]
    rw [hfun]; simp only [pertBinormalSobolev_def]
    have hwss := ((Sobolev.deriv2CLM T).contDiff (n := ⊤)).comp_contDiffOn hw
    have hm_u := (M₂.isBoundedBilinearMap.contDiff (n := ⊤)).comp_contDiffOn (hu₂.prodMk hus)
    have hm_v := (M₂.isBoundedBilinearMap.contDiff (n := ⊤)).comp_contDiffOn (hv₂.prodMk hvs)
    exact ((hwss.neg.add ((contDiffOn_const.mul hΩ).smul hvs)).sub (hΩ.smul hm_u)).sub
      (hΩ.smul hm_v)
  have hg1 : ContDiffOn ℝ ⊤ (fun p : BifurcationParamSpace R ↦ (reducedOp R Ω₀ p).1) U := by
    rw [funext fun p ↦ (projEvenZeroMeanCLM_coe R (reducedOp R Ω₀ p).1).symm]
    exact ((projEvenZeroMeanCLM R 2).contDiff (n := ⊤)).comp_contDiffOn hg1_val
  have hg2 : ContDiffOn ℝ ⊤ (fun p : BifurcationParamSpace R ↦ (reducedOp R Ω₀ p).2) U := by
    rw [funext fun p ↦ (projOddCLM_coe R (reducedOp R Ω₀ p).2).symm]
    exact ((projOddCLM R 2).contDiff (n := ⊤)).comp_contDiffOn hg2_val
  exact hg1.prodMk hg2

/-- Along `(Ω, 0)`, `reducedOp R Ω₀ (Ω, 0) = 0` for `Ω` near `Ω₀`. -/
theorem reducedOp_trivial (Ω₀ : ℝ) : ∀ᶠ Ω in 𝓝 Ω₀, reducedOp R Ω₀ (Ω, 0) = 0 := by
  filter_upwards [elimImplicitFn_trivial R Ω₀] with Ω hΩ
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [reducedOp_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM (filamentPeriod R) 2]
    dsimp only; rw [hΩ]; simp [pertNormalSobolev_def]
  · rw [reducedOp_def]; dsimp only; rw [hΩ]; simp [pertBinormalSobolev_def]

private def XEvenDotToXEvenCLM : XEvenDot R →L[ℝ] XEven R :=
  ((AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 4).subtypeL).codRestrict
    (AddCircle.Sobolev.evenSubmodule (filamentPeriod R) 4)
    (fun u ↦ mem_even_of_mem_evenZeroMean u.2)

/-- The linearized operator `\label{def.L}` on $\dot{X}_{\mathrm{even}} \times X_{\mathrm{odd}}$:
$\mathcal{L}_\Omega(v^\perp, w) = (-v^\perp_{ss} - \frac{1}{R^2} v^\perp - R\Omega w_s,\;
-w_{ss} + R\Omega v^\perp_s)$. -/
def linearizedOp (Ω : ℝ) : BifurcationState R →L[ℝ] BifurcationCodom R :=
  ((-AddCircle.Sobolev.deriv2EvenZeroMeanCLM (filamentPeriod R) 2 -
        (1 / R ^ 2) • AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 2 ≤ 4)).comp
      (ContinuousLinearMap.fst ℝ (XEvenDot R) (XOdd R)) -
    ((R * Ω) • ((AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 2 ≤ 3)).comp
      (AddCircle.Sobolev.derivOddToEvenZeroMeanCLM (filamentPeriod R) 3))).comp
      (ContinuousLinearMap.snd ℝ (XEvenDot R) (XOdd R))).prod
  ((-AddCircle.Sobolev.deriv2OddCLM (filamentPeriod R) 2).comp
      (ContinuousLinearMap.snd ℝ (XEvenDot R) (XOdd R)) +
    ((R * Ω) • ((AddCircle.Sobolev.inclusionOdd (by decide : 2 ≤ 3)).comp
      ((AddCircle.Sobolev.derivEvenToOddCLM (filamentPeriod R) 3).comp
        (XEvenDotToXEvenCLM R)))).comp
      (ContinuousLinearMap.fst ℝ (XEvenDot R) (XOdd R)))

/-- Explicit Sobolev-coordinate evaluation of `linearizedOp R Ω (vPerp, w)`. -/
theorem linearizedOp_apply_val (Ω : ℝ) (vPerp : XEvenDot R) (w : XOdd R) :
    (((linearizedOp R Ω (vPerp, w)).1 : Sobolev (filamentPeriod R) 2),
     ((linearizedOp R Ω (vPerp, w)).2 : Sobolev (filamentPeriod R) 2)) =
      (-Sobolev.deriv2CLM (filamentPeriod R) vPerp.1 -
          (1 / R ^ 2) • Sobolev.inclusion (by decide : 2 ≤ 4) vPerp.1 -
          (R * Ω) • Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) w.1),
       -Sobolev.deriv2CLM (filamentPeriod R) w.1 +
          (R * Ω) • Sobolev.inclusion (by decide : 2 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) vPerp.1)) := by
  rw [linearizedOp]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    AddCircle.Sobolev.coe_deriv2EvenZeroMeanCLM, AddCircle.Sobolev.coe_inclusionEvenZeroMean,
    AddCircle.Sobolev.coe_derivOddToEvenZeroMeanCLM, AddCircle.Sobolev.coe_deriv2OddCLM,
    AddCircle.Sobolev.coe_inclusionOdd, AddCircle.Sobolev.coe_derivEvenToOddCLM,
    Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower]
  rfl

/-- Parameter derivative
$\partial_\Omega \mathcal{L}_\Omega(v^\perp, w) = (-R w_s,\, R v^\perp_s)$. -/
def linearizedOpDeriv : BifurcationState R →L[ℝ] BifurcationCodom R :=
  (-(R • ((AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 2 ≤ 3)).comp
      (AddCircle.Sobolev.derivOddToEvenZeroMeanCLM (filamentPeriod R) 3))).comp
    (ContinuousLinearMap.snd ℝ (XEvenDot R) (XOdd R))).prod
  ((R • ((AddCircle.Sobolev.inclusionOdd (by decide : 2 ≤ 3)).comp
      ((AddCircle.Sobolev.derivEvenToOddCLM (filamentPeriod R) 3).comp
        (XEvenDotToXEvenCLM R)))).comp
    (ContinuousLinearMap.fst ℝ (XEvenDot R) (XOdd R)))

/-- Explicit Sobolev-coordinate evaluation of `linearizedOpDeriv R (vPerp, w)`. -/
theorem linearizedOpDeriv_apply_val (vPerp : XEvenDot R) (w : XOdd R) :
    (((linearizedOpDeriv R (vPerp, w)).1 : Sobolev (filamentPeriod R) 2),
     ((linearizedOpDeriv R (vPerp, w)).2 : Sobolev (filamentPeriod R) 2)) =
      (-(R • Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) w.1)),
       R • Sobolev.inclusion (by decide : 2 ≤ 3)
         (Sobolev.derivCLM (filamentPeriod R) vPerp.1)) := by
  rw [linearizedOpDeriv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    AddCircle.Sobolev.coe_inclusionEvenZeroMean, AddCircle.Sobolev.coe_derivOddToEvenZeroMeanCLM,
    AddCircle.Sobolev.coe_inclusionOdd, AddCircle.Sobolev.coe_derivEvenToOddCLM,
    Submodule.coe_neg, Submodule.coe_smul_of_tower]
  rfl

/-- Exact $\Omega$-derivative of $\Omega \mapsto \mathcal{L}_\Omega$ in operator norm. -/
theorem hasDerivAt_linearizedOp (Ω : ℝ) : HasDerivAt (linearizedOp R) (linearizedOpDeriv R) Ω := by
  have haff : linearizedOp R = fun s : ℝ ↦ linearizedOp R 0 + s • linearizedOpDeriv R := by
    funext s
    refine ContinuousLinearMap.ext fun ⟨vPerp, w⟩ ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have h1 := congrArg Prod.fst (linearizedOp_apply_val R s vPerp w)
      have h0 := congrArg Prod.fst (linearizedOp_apply_val R 0 vPerp w)
      have hd := congrArg Prod.fst (linearizedOpDeriv_apply_val R vPerp w)
      dsimp only at h1 h0 hd
      simp only [add_apply, smul_apply, Prod.fst_add, Prod.smul_fst, Submodule.coe_add,
        Submodule.coe_smul_of_tower]
      rw [h1, h0, hd]
      simp only [mul_zero, zero_smul, sub_zero, smul_neg, mul_smul, smul_comm R s]; abel
    · have h1 := congrArg Prod.snd (linearizedOp_apply_val R s vPerp w)
      have h0 := congrArg Prod.snd (linearizedOp_apply_val R 0 vPerp w)
      have hd := congrArg Prod.snd (linearizedOpDeriv_apply_val R vPerp w)
      dsimp only at h1 h0 hd
      simp only [add_apply, smul_apply, Prod.snd_add, Prod.smul_snd, Submodule.coe_add,
        Submodule.coe_smul_of_tower]
      rw [h1, h0, hd]; simp only [mul_zero, zero_smul, add_zero, mul_smul, smul_comm R s]
  rw [haff]
  simpa using ((hasDerivAt_id Ω).smul_const (linearizedOpDeriv R)).const_add (linearizedOp R 0)

private lemma hasFDerivAt_smul_bilinear_zero
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {c : E → ℝ} {c' : E →L[ℝ] ℝ} (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {x₀ : E}
    (hc : HasFDerivAt c c' x₀) (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀)
    (hf0 : f x₀ = 0) (hg0 : g x₀ = 0) :
    HasFDerivAt (fun x ↦ c x • B (f x) (g x)) (0 : E →L[ℝ] H) x₀ := by
  have hb := B.hasFDerivAt_of_bilinear hf hg
  simp only [hf0, hg0, map_zero, add_zero] at hb
  convert HasFDerivAt.smul (𝕜 := ℝ) hc hb using 1; ext h; simp [hf0, hg0]

/-- For every $(\Omega, 0) \in \mathrm{elimImplicitDomain}\ R\ \Omega_0$, the spatial Fréchet
derivative $D_{(v^\perp, w)}\mathcal{G}(\Omega, 0)$ equals $\mathcal{L}_\Omega$. -/
theorem spatialFDeriv_reducedOp_eq_linearizedOp {Ω₀ Ω : ℝ}
    (hmem : (Ω, (0 : BifurcationState R)) ∈ elimImplicitDomain R Ω₀) :
    _root_.spatialFDeriv (𝕜 := ℝ) (reducedOp R Ω₀) 0 Ω = linearizedOp R Ω := by
  have hopen := isOpen_elimImplicitDomain R Ω₀
  have hφ_fd := (((contDiffOn_elimImplicitFn R Ω₀).contDiffAt
    (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hφ0 : elimImplicitFn R Ω₀ (Ω, 0) = 0 := elimImplicitFn_fst_zero_of_mem R Ω₀ hmem
  have hG_fd := (((contDiffOn_reducedOp R Ω₀).contDiffAt
    (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hid_eq :
      (fun p : BifurcationParamSpace R ↦ elimMap R (p, elimImplicitFn R Ω₀ p)) =ᶠ[𝓝 (Ω, 0)]
        fun _ ↦ (0 : ElimCodom R) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp; exact elimMap_elimImplicitFn R Ω₀ hp
  have hd_id := (((contDiff_elimMap R).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
    (Ω, 0) ((hasFDerivAt_id (Ω, 0)).prodMk hφ_fd)).unique
    ((hasFDerivAt_const (0 : ElimCodom R) (Ω, 0)).congr_of_eventuallyEq hid_eq)
  have hfd0 : fderiv ℝ (elimMap R) ((Ω, 0), 0) = elimTotalFDeriv R Ω :=
    (hasFDerivAt_elimMap_trivial R Ω).fderiv
  simp only [id_eq, hφ0, hfd0] at hd_id
  refine ContinuousLinearMap.ext fun ⟨hvPerp, hw⟩ ↦ ?_
  set Dφ := fderiv ℝ (elimImplicitFn R Ω₀) (Ω, 0) (0, (hvPerp, hw))
  have hd_dir := congrArg
    (fun L : BifurcationParamSpace R →L[ℝ] ElimCodom R ↦ L (0, (hvPerp, hw))) hd_id
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, elimTotalFDeriv_apply, elimFDerivParam_apply,
    elimFDerivElim_apply, Prod.mk_add_mk, zero_add, Prod.mk_eq_zero] at hd_dir
  have hdu_val : Sobolev.derivCLM (filamentPeriod R) Dφ.2.1.1 =
      (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) hvPerp.1 := by
    have h2 := congrArg Subtype.val hd_dir.2.1
    simp only [AddCircle.Sobolev.derivOddEquiv_apply,
      AddCircle.Sobolev.coe_derivOddToEvenZeroMeanCLM, Submodule.coe_add, Submodule.coe_neg,
      Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_inclusionEvenZeroMean,
      Submodule.coe_zero] at h2
    exact sub_eq_zero.1 (by simpa [sub_eq_add_neg, add_comm] using h2)
  have hdv₀ : Dφ.2.2 = 0 := by
    have hR : (1 / R : ℝ) ≠ 0 := one_div_ne_zero (Fact.out : 0 < R).ne'
    have h3 : -(1 / R) * Dφ.2.2 = 0 := hd_dir.2.2
    exact (mul_eq_zero.1 (by linarith : (1 / R) * Dφ.2.2 = 0)).resolve_left hR
  let pToV : BifurcationParamSpace R → Sobolev (filamentPeriod R) 4 :=
    fun p ↦ normalReconstructCLM R ((elimImplicitFn R Ω₀ p).2.2, p.2.1)
  have hpToV_fd := (normalReconstructCLM R).hasFDerivAt.comp (Ω, 0)
    ((hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _ hφ_fd)).prodMk
      (hasFDerivAt_fst.comp _ hasFDerivAt_snd))
  have hpToV_dir : fderiv ℝ pToV (Ω, 0) (0, (hvPerp, hw)) = hvPerp.1 := by
    have hfd : fderiv ℝ pToV (Ω, 0) = _ := hpToV_fd.fderiv; rw [hfd]; simp [Dφ, hdv₀]
  let pToU : BifurcationParamSpace R → Sobolev (filamentPeriod R) 4 :=
    fun p ↦ (elimImplicitFn R Ω₀ p).2.1.1
  have hpToU_fd := (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 4).subtypeL.hasFDerivAt.comp
    (Ω, 0) (hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ hφ_fd))
  have hpToU_dir : fderiv ℝ pToU (Ω, 0) (0, (hvPerp, hw)) = Dφ.2.1.1 := by
    have hfd : fderiv ℝ pToU (Ω, 0) = _ := hpToU_fd.fderiv; rw [hfd]; rfl
  let pToW : BifurcationParamSpace R →L[ℝ] Sobolev (filamentPeriod R) 4 :=
    (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 4).subtypeL.comp
      ((ContinuousLinearMap.snd ℝ (XEvenDot R) (XOdd R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (BifurcationState R)))
  let pToΩ : BifurcationParamSpace R →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (BifurcationState R)
  let pToDV : BifurcationParamSpace R → ℝ := fun p ↦ (elimImplicitFn R Ω₀ p).1
  have hpToDV_fd := hasFDerivAt_fst.comp _ hφ_fd
  have hpToDV_dir : fderiv ℝ pToDV (Ω, 0) (0, (hvPerp, hw)) = 0 := by
    have hfd : fderiv ℝ pToDV (Ω, 0) = _ := hpToDV_fd.fderiv; rw [hfd]; exact hd_dir.1
  let M₂ := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
  have hu₂_fd := (Sobolev.inclusion (by decide : 2 ≤ 4)).hasFDerivAt.comp (Ω, 0) hpToU_fd
  have hv₂_fd := (Sobolev.inclusion (by decide : 2 ≤ 4)).hasFDerivAt.comp (Ω, 0) hpToV_fd
  have hus_fd := ((Sobolev.inclusion (by decide : 2 ≤ 3)).comp
    (Sobolev.derivCLM (filamentPeriod R))).hasFDerivAt.comp (Ω, 0) hpToU_fd
  have hvs_fd := ((Sobolev.inclusion (by decide : 2 ≤ 3)).comp
    (Sobolev.derivCLM (filamentPeriod R))).hasFDerivAt.comp (Ω, 0) hpToV_fd
  have hws_fd := ((Sobolev.inclusion (by decide : 2 ≤ 3)).comp
    ((Sobolev.derivCLM (filamentPeriod R)).comp pToW)).hasFDerivAt (x := (Ω, 0))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have hg1_val_fd : HasFDerivAt
        (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).1 : Sobolev (filamentPeriod R) 2))
        ((AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 2).subtypeL.comp
          ((ContinuousLinearMap.fst ℝ (YEvenDot R) (YOdd R)).comp
            (fderiv ℝ (reducedOp R Ω₀) (Ω, 0)))) (Ω, 0) :=
      (AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) 2).subtypeL.hasFDerivAt.comp
        (Ω, 0) (hasFDerivAt_fst.comp _ hG_fd)
    have hN_fd :=
      let hvss_fd := (Sobolev.deriv2CLM (filamentPeriod R)).hasFDerivAt.comp (Ω, 0) hpToV_fd
      let hrom_fd := HasFDerivAt.smul (𝕜 := ℝ) (pToΩ.hasFDerivAt.const_mul R) hws_fd
      let hm_vw_fd := hasFDerivAt_smul_bilinear_zero M₂ pToΩ.hasFDerivAt hv₂_fd hws_fd
        (by simp [hφ0]) (by simp [pToW])
      let hdV_term_fd := HasFDerivAt.smul (𝕜 := ℝ) hpToDV_fd
        ((hus_fd.const_add (Sobolev.constCLM (filamentPeriod R) 2 1)).sub
          (hv₂_fd.const_smul (1 / R)))
      let hpert_fd := (((hvss_fd.neg.sub (hus_fd.const_smul (1 / R))).sub hrom_fd).add
        hm_vw_fd).add hdV_term_fd
      ((Sobolev.fluctCLM (filamentPeriod R) 2).hasFDerivAt.comp (Ω, 0)
        hpert_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ congrArg (Sobolev.fluctCLM (filamentPeriod R) 2)
          (pertNormalSobolev_def R _ _ _ _ _))
    have heq_fn :
        (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).1 : Sobolev (filamentPeriod R) 2)) =
        fun p ↦ Sobolev.fluctCLM (filamentPeriod R) 2
          (pertNormalSobolev R (pToΩ p) (pToDV p) (pToU p) (pToV p) (pToW p)) :=
      funext fun p ↦ by
        rw [reducedOp_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM _ 2]; rfl
    rw [heq_fn] at hg1_val_fd
    have huniq := congrArg (fun L : BifurcationParamSpace R →L[ℝ] Sobolev (filamentPeriod R) 2 ↦
      L (0, (hvPerp, hw))) (hg1_val_fd.unique hN_fd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, Submodule.subtypeL_apply,
      add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      normalReconstructCLM_apply, Function.comp_apply, pToW, pToΩ, hφ0, Prod.fst_zero,
      zero_add, smul_zero, zero_smul, add_zero] at huniq
    rw [show ((fderiv ℝ (elimImplicitFn R Ω₀) (Ω, 0)) (0, (hvPerp, hw))).2.2 = 0 from hdv₀,
      show ((fderiv ℝ (elimImplicitFn R Ω₀) (Ω, 0)) (0, (hvPerp, hw))).1 = 0 from hd_dir.1,
      show Sobolev.derivCLM (filamentPeriod R)
          ((fderiv ℝ (elimImplicitFn R Ω₀) (Ω, 0)) (0, (hvPerp, hw))).2.1.1 =
        (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) hvPerp.1 from hdu_val] at huniq
    simp only [map_zero, zero_add, zero_smul, add_zero] at huniq
    rw [_root_.spatialFDeriv_apply, huniq]
    have hmem_zm : -Sobolev.deriv2CLM (filamentPeriod R) hvPerp.1 -
          (1 / R) • Sobolev.inclusion (by decide : 2 ≤ 3)
            ((1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) hvPerp.1) -
          (R * Ω) • Sobolev.inclusion (by decide : 2 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) hw.1) ∈
          AddCircle.Sobolev.zeroMeanSubmodule (filamentPeriod R) 2 :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _
        (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
          (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1
            (AddCircle.Sobolev.deriv2CLM_mem_evenZeroMeanSubmodule
              (mem_even_of_mem_evenZeroMean hvPerp.2))).2))
        (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_zeroMeanSubmodule _
          (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_zeroMeanSubmodule _
            (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
              (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 hvPerp.2).2))))))
        (Submodule.smul_mem _ _ (AddCircle.Sobolev.inclusion_mem_zeroMeanSubmodule _
          (AddCircle.Sobolev.derivCLM_mem_zeroMeanSubmodule hw.1)))
    have hlin1 := congrArg Prod.fst (linearizedOp_apply_val R Ω hvPerp hw)
    dsimp only at hlin1
    rw [AddCircle.Sobolev.fluctCLM_eq_self_of_mem_zeroMean hmem_zm, hlin1]
    simp only [map_smul, Sobolev.inclusion_inclusion, smul_smul, one_div, ← mul_inv, sq]
  · have hg2_val_fd : HasFDerivAt
        (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).2 : Sobolev (filamentPeriod R) 2))
        ((AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 2).subtypeL.comp
          ((ContinuousLinearMap.snd ℝ (YEvenDot R) (YOdd R)).comp
            (fderiv ℝ (reducedOp R Ω₀) (Ω, 0)))) (Ω, 0) :=
      (AddCircle.Sobolev.oddSubmodule (filamentPeriod R) 2).subtypeL.hasFDerivAt.comp
        (Ω, 0) ((hasFDerivAt_snd (𝕜 := ℝ) (p := reducedOp R Ω₀ (Ω, 0))).comp (Ω, 0) hG_fd)
    have hB_fd :=
      let hwss_fd := ((Sobolev.deriv2CLM (filamentPeriod R)).comp pToW).hasFDerivAt
      let hrom_fd := HasFDerivAt.smul (𝕜 := ℝ) (pToΩ.hasFDerivAt.const_mul R) hvs_fd
      let hm_u_fd := hasFDerivAt_smul_bilinear_zero M₂ pToΩ.hasFDerivAt hu₂_fd hus_fd
        (by simp [hφ0]) (by simp [hφ0])
      let hm_v_fd := hasFDerivAt_smul_bilinear_zero M₂ pToΩ.hasFDerivAt hv₂_fd hvs_fd
        (by simp [hφ0]) (by simp [hφ0])
      (((hwss_fd.neg.add hrom_fd).sub hm_u_fd).sub hm_v_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ pertBinormalSobolev_def R _ _ _ _)
    have heq_fn :
        (fun p : BifurcationParamSpace R ↦ ((reducedOp R Ω₀ p).2 : Sobolev (filamentPeriod R) 2)) =
        fun p ↦ pertBinormalSobolev R (pToΩ p) (pToU p) (pToV p) (pToW p) :=
      funext fun p ↦ by rw [reducedOp_def]; rfl
    rw [heq_fn] at hg2_val_fd
    have huniq := congrArg (fun L : BifurcationParamSpace R →L[ℝ] Sobolev (filamentPeriod R) 2 ↦
      L (0, (hvPerp, hw))) (hg2_val_fd.unique hB_fd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, Submodule.subtypeL_apply,
      add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      normalReconstructCLM_apply, pToW, pToΩ, sub_zero, smul_zero, zero_smul, add_zero] at huniq
    rw [show ((fderiv ℝ (elimImplicitFn R Ω₀) (Ω, 0)) (0, (hvPerp, hw))).2.2 = 0 from hdv₀,
      map_zero, zero_add] at huniq
    have hlin2 := congrArg Prod.snd (linearizedOp_apply_val R Ω hvPerp hw); dsimp only at hlin2
    rw [_root_.spatialFDeriv_apply, huniq, ← hlin2]

/-! #### Fourier Mode Matrix $M_l(\Omega)$ and One-Dimensional Kernel
$\ker \mathcal{L}_{\Omega_k}$ -/

/-- Fourier mode matrix $M_l(\Omega) = \begin{pmatrix} (l^2 - 1)/R^2 & -l\Omega \\
-l\Omega & l^2/R^2 \end{pmatrix}$ representing $\mathcal{L}_\Omega$ on mode $l \ge 1$. -/
def modeMatrix (l : ℕ) (Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![((l : ℝ) ^ 2 - 1) / R ^ 2, -(l : ℝ) * Ω], ![-(l : ℝ) * Ω, (l : ℝ) ^ 2 / R ^ 2]]

omit [Fact (0 < R)] in /-- Definitional unfolding of `modeMatrix`. -/
theorem modeMatrix_def (l : ℕ) (Ω : ℝ) :
    modeMatrix R l Ω =
      ![![((l : ℝ) ^ 2 - 1) / R ^ 2, -(l : ℝ) * Ω], ![-(l : ℝ) * Ω, (l : ℝ) ^ 2 / R ^ 2]] := by
  rw [modeMatrix]

omit [Fact (0 < R)] in
/-- Determinant formula $\det M_l(\Omega) = l^2\bigl(\frac{l^2 - 1}{R^4} - \Omega^2\bigr)$. -/
theorem det_modeMatrix (l : ℕ) (Ω : ℝ) :
    (modeMatrix R l Ω).det = (l : ℝ) ^ 2 * (((l : ℝ) ^ 2 - 1) / R ^ 4 - Ω ^ 2) := by
  rw [Matrix.det_fin_two, modeMatrix_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

omit [Fact (0 < R)] in
/-- Determinant of $M_l(\Omega_k)$: $\det M_l(\Omega_k) = \frac{l^2(l^2 - k^2)}{R^4}$. -/
theorem det_modeMatrix_criticalAngVel {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (modeMatrix R l (criticalAngVel R k)).det =
      (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2) / R ^ 4 := by
  rw [det_modeMatrix, criticalAngVel_sq R hk]; ring

private lemma two_pi_mul_div_period (l : ℕ) :
    2 * Real.pi * (l : ℝ) / filamentPeriod R = (l : ℝ) / R := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (by positivity); have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  rw [filamentPeriod_def]; field_simp

private lemma cosCoeff_deriv2CLM_period (m l : ℕ) (u : Sobolev (filamentPeriod R) (m + 2)) :
    AddCircle.Sobolev.cosCoeff (filamentPeriod R) m l (Sobolev.deriv2CLM (filamentPeriod R) u) =
      -((l : ℝ) / R) ^ 2 * AddCircle.Sobolev.cosCoeff (filamentPeriod R) (m + 2) l u := by
  rw [Sobolev.deriv2CLM_apply, AddCircle.Sobolev.cosCoeff_derivCLM,
    AddCircle.Sobolev.sinCoeff_derivCLM, two_pi_mul_div_period]; ring

private lemma sinCoeff_deriv2CLM_period (m l : ℕ) (u : Sobolev (filamentPeriod R) (m + 2)) :
    AddCircle.Sobolev.sinCoeff (filamentPeriod R) m l (Sobolev.deriv2CLM (filamentPeriod R) u) =
      -((l : ℝ) / R) ^ 2 * AddCircle.Sobolev.sinCoeff (filamentPeriod R) (m + 2) l u := by
  rw [Sobolev.deriv2CLM_apply, AddCircle.Sobolev.sinCoeff_derivCLM,
    AddCircle.Sobolev.cosCoeff_derivCLM, two_pi_mul_div_period]; ring

/-- Action of `linearizedOp R Ω` on the $l$-th Fourier mode coefficients via `modeMatrix R l Ω`. -/
theorem modeMatrix_mulVec_coeff (Ω : ℝ) (l : ℕ) (x : BifurcationState R) :
    (modeMatrix R l Ω).mulVec
        ![AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l x.1.1,
          AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l x.2.1] =
      ![AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l (linearizedOp R Ω x).1.1,
        AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l (linearizedOp R Ω x).2.1] := by
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'; rcases x with ⟨vPerp, w⟩
  have hv1 := congrArg Prod.fst (linearizedOp_apply_val R Ω vPerp w)
  have hv2 := congrArg Prod.snd (linearizedOp_apply_val R Ω vPerp w)
  dsimp only at hv1 hv2; ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def, hv1,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_neg,
      map_smul, smul_eq_mul, cosCoeff_deriv2CLM_period, AddCircle.Sobolev.cosCoeff_inclusion,
      AddCircle.Sobolev.cosCoeff_derivCLM, two_pi_mul_div_period]; field_simp; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def, hv2,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_neg,
      map_smul, smul_eq_mul, sinCoeff_deriv2CLM_period, AddCircle.Sobolev.sinCoeff_inclusion,
      AddCircle.Sobolev.sinCoeff_derivCLM, two_pi_mul_div_period]; field_simp; ring

/-- Kernel generator `\label{def.Phi}`:
$\Phi_k(s) = \bigl(k \cos(ks/R),\; \sqrt{k^2 - 1} \sin(ks/R)\bigr)$. -/
def nullModeGenerator (k : ℕ) : BifurcationState R :=
  if hk : 1 ≤ k then
    ((k : ℝ) • AddCircle.Sobolev.cosModeEvenZeroMean (filamentPeriod R) 4 hk,
     Real.sqrt ((k : ℝ) ^ 2 - 1) • AddCircle.Sobolev.sinModeOdd (filamentPeriod R) 4 k)
  else 0

/-- Unfolding of `nullModeGenerator R k` for `1 ≤ k`. -/
theorem nullModeGenerator_def_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    nullModeGenerator R k =
      ((k : ℝ) • AddCircle.Sobolev.cosModeEvenZeroMean (filamentPeriod R) 4 hk,
       Real.sqrt ((k : ℝ) ^ 2 - 1) • AddCircle.Sobolev.sinModeOdd (filamentPeriod R) 4 k) := by
  rw [nullModeGenerator, dite_eq_left hk]

/-- For every wavenumber $k \ge 2$, the kernel generator $\Phi_k$ is nonzero. -/
theorem nullModeGenerator_ne_zero {k : ℕ} (hk : 2 ≤ k) : nullModeGenerator R k ≠ 0 := by
  have hk1 : 1 ≤ k := (by omega); have hk0 : k ≠ 0 := (by omega)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.2 hk
  have hsqrt_ne : Real.sqrt ((k : ℝ) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  intro hzero
  have h2 := congrArg
    (fun x : BifurcationState R ↦ AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 k x.2.1) hzero
  rw [nullModeGenerator_def_of_one_le R hk1] at h2
  simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_sinModeOdd, map_smul, smul_eq_mul,
    AddCircle.Sobolev.sinCoeff_sinMode, ↓reduceIte, hk0, mul_one, Prod.snd_zero,
    Submodule.coe_zero, map_zero] at h2; exact hsqrt_ne h2

private lemma complex_eq_of_cos_sin {m l : ℕ} (u v : Sobolev (filamentPeriod R) m)
    (hc : AddCircle.Sobolev.cosCoeff (filamentPeriod R) m l u =
      AddCircle.Sobolev.cosCoeff (filamentPeriod R) m l v)
    (hs : AddCircle.Sobolev.sinCoeff (filamentPeriod R) m l u =
      AddCircle.Sobolev.sinCoeff (filamentPeriod R) m l v) : u.coeff l = v.coeff l := by
  rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.cosCoeff_apply] at hc
  rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.sinCoeff_apply] at hs
  exact Complex.ext (by linarith) (by linarith)

private lemma ext_evenZeroMean {m : ℕ}
    {u v : ↥(AddCircle.Sobolev.evenZeroMeanSubmodule (filamentPeriod R) m)}
    (h : ∀ l : ℕ, 1 ≤ l →
      AddCircle.Sobolev.cosCoeff (filamentPeriod R) m l u.1 =
        AddCircle.Sobolev.cosCoeff (filamentPeriod R) m l v.1) : u = v := by
  apply Subtype.ext; apply Sobolev.ext_coeff; intro n
  have hu := AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff.1 u.2
  have hv := AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff.1 v.2
  match n with
  | Int.ofNat 0 =>
    change u.1.coeff 0 = v.1.coeff 0
    rw [AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
        (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
          (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 u.2).2),
      AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
        (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2
          (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 v.2).2)]
  | Int.ofNat (j + 1) =>
    exact complex_eq_of_cos_sin R u.1 v.1 (h (j + 1) (Nat.succ_pos j))
      ((hu.2 (j + 1) (Nat.succ_pos j)).trans (hv.2 (j + 1) (Nat.succ_pos j)).symm)
  | Int.negSucc j =>
    rw [(by omega : (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ)),
      AddCircle.Sobolev.mem_evenSubmodule_iff_coeff_neg.1 (mem_even_of_mem_evenZeroMean u.2),
      AddCircle.Sobolev.mem_evenSubmodule_iff_coeff_neg.1 (mem_even_of_mem_evenZeroMean v.2)]
    exact complex_eq_of_cos_sin R u.1 v.1 (h (j + 1) (Nat.succ_pos j))
      ((hu.2 (j + 1) (Nat.succ_pos j)).trans (hv.2 (j + 1) (Nat.succ_pos j)).symm)

private lemma ext_oddSubmodule {m : ℕ}
    {u v : ↥(AddCircle.Sobolev.oddSubmodule (filamentPeriod R) m)}
    (h : ∀ l : ℕ, 1 ≤ l →
      AddCircle.Sobolev.sinCoeff (filamentPeriod R) m l u.1 =
        AddCircle.Sobolev.sinCoeff (filamentPeriod R) m l v.1) : u = v := by
  apply Subtype.ext; apply Sobolev.ext_coeff; intro n
  have hu := AddCircle.Sobolev.mem_oddSubmodule_iff_meanCLM_and_cosCoeff.1 u.2
  have hv := AddCircle.Sobolev.mem_oddSubmodule_iff_meanCLM_and_cosCoeff.1 v.2
  match n with
  | Int.ofNat 0 =>
    change u.1.coeff 0 = v.1.coeff 0
    rw [AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
        (AddCircle.Sobolev.oddSubmodule_le_zeroMeanSubmodule u.2),
      AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
        (AddCircle.Sobolev.oddSubmodule_le_zeroMeanSubmodule v.2)]
  | Int.ofNat (j + 1) =>
    exact complex_eq_of_cos_sin R u.1 v.1
      ((hu.2 (j + 1) (Nat.succ_pos j)).trans (hv.2 (j + 1) (Nat.succ_pos j)).symm)
      (h (j + 1) (Nat.succ_pos j))
  | Int.negSucc j =>
    rw [(by omega : (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ)),
      AddCircle.Sobolev.mem_oddSubmodule_iff_coeff_neg.1 u.2,
      AddCircle.Sobolev.mem_oddSubmodule_iff_coeff_neg.1 v.2]; congr 1
    exact complex_eq_of_cos_sin R u.1 v.1
      ((hu.2 (j + 1) (Nat.succ_pos j)).trans (hv.2 (j + 1) (Nat.succ_pos j)).symm)
      (h (j + 1) (Nat.succ_pos j))

/-- For every $k \ge 1$, $\Phi_k \in \ker \mathcal{L}_{\Omega_k}$. -/
theorem linearizedOp_nullModeGenerator {k : ℕ} (hk : 1 ≤ k) :
    linearizedOp R (criticalAngVel R k) (nullModeGenerator R k) = 0 := by
  have hk0 : k ≠ 0 := (by omega); have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  have hsq : Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2 = (k : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  refine Prod.ext ?_ ?_
  · refine ext_evenZeroMean R fun l hl ↦ ?_; have hl0 : l ≠ 0 := by omega
    have hm := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (nullModeGenerator R k)) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    rw [← hm, nullModeGenerator_def_of_one_le R hk]
    simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_cosModeEvenZeroMean,
      AddCircle.Sobolev.coe_sinModeOdd, map_smul, smul_eq_mul,
      AddCircle.Sobolev.cosCoeff_cosMode, AddCircle.Sobolev.sinCoeff_sinMode, hl0, ite_false,
      Prod.fst_zero, Submodule.coe_zero, map_zero]
    by_cases hlk : l = k
    · subst hlk; simp only [ite_true, mul_one, criticalAngVel_def]
      calc (((l : ℝ) ^ 2 - 1) / R ^ 2) * (l : ℝ) +
            -(l : ℝ) * (Real.sqrt ((l : ℝ) ^ 2 - 1) / R ^ 2) * Real.sqrt ((l : ℝ) ^ 2 - 1)
          = (l : ℝ) * ((l : ℝ) ^ 2 - 1 - Real.sqrt ((l : ℝ) ^ 2 - 1) ^ 2) / R ^ 2 := by ring
        _ = 0 := by rw [hsq]; ring
    · simp [hlk]
  · refine ext_oddSubmodule R fun l hl ↦ ?_; have hl0 : l ≠ 0 := by omega
    have hm := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (nullModeGenerator R k)) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    rw [← hm, nullModeGenerator_def_of_one_le R hk]
    simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_cosModeEvenZeroMean,
      AddCircle.Sobolev.coe_sinModeOdd, map_smul, smul_eq_mul,
      AddCircle.Sobolev.cosCoeff_cosMode, AddCircle.Sobolev.sinCoeff_sinMode, hl0, ite_false,
      Prod.snd_zero, Submodule.coe_zero, map_zero]
    by_cases hlk : l = k
    · subst hlk; simp only [ite_true, mul_one, criticalAngVel_def]; ring
    · simp [hlk]

private lemma modeMatrix_criticalAngVel_det_ne_zero {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hlk : l ≠ k) :
    ((l : ℝ) ^ 2 - 1) / R ^ 2 * ((l : ℝ) ^ 2 / R ^ 2) -
      (-(l : ℝ) * criticalAngVel R k) * (-(l : ℝ) * criticalAngVel R k) ≠ 0 := by
  have hl0 : l ≠ 0 := (by omega); have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl0
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hdet := det_modeMatrix_criticalAngVel R hk l
  rw [Matrix.det_fin_two, modeMatrix_def] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet; rw [hdet]
  have hdiff : (l : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
    intro hsq_eq
    have h1 : ((l : ℝ) - (k : ℝ)) * ((l : ℝ) + (k : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with hsub | hadd
    · exact hlk (Nat.cast_injective (sub_eq_zero.1 hsub))
    · have : (0 : ℝ) < (l : ℝ) + (k : ℝ) := (by positivity); linarith
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hlR) hdiff) (pow_ne_zero 4 hR0)

private lemma eq_zero_of_modeMatrix_system {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hlk : l ≠ k)
    {a b : ℝ} (hr1 : (((l : ℝ) ^ 2 - 1) / R ^ 2) * a - (l : ℝ) * criticalAngVel R k * b = 0)
    (hr2 : -(l : ℝ) * criticalAngVel R k * a + ((l : ℝ) ^ 2 / R ^ 2) * b = 0) : a = 0 ∧ b = 0 := by
  have hdet := modeMatrix_criticalAngVel_det_ne_zero R hk hl hlk
  have ha : ((((l : ℝ) ^ 2 - 1) / R ^ 2) * ((l : ℝ) ^ 2 / R ^ 2) -
      (-(l : ℝ) * criticalAngVel R k) * (-(l : ℝ) * criticalAngVel R k)) * a = 0 := by
    linear_combination ((l : ℝ) ^ 2 / R ^ 2) * hr1 + ((l : ℝ) * criticalAngVel R k) * hr2
  have hb : ((((l : ℝ) ^ 2 - 1) / R ^ 2) * ((l : ℝ) ^ 2 / R ^ 2) -
      (-(l : ℝ) * criticalAngVel R k) * (-(l : ℝ) * criticalAngVel R k)) * b = 0 := by
    linear_combination ((l : ℝ) * criticalAngVel R k) * hr1 + (((l : ℝ) ^ 2 - 1) / R ^ 2) * hr2
  exact ⟨(mul_eq_zero.1 ha).resolve_left hdet, (mul_eq_zero.1 hb).resolve_left hdet⟩

/-- **One-dimensional kernel**: for every wavenumber $k \ge 2$,
$\ker \mathcal{L}_{\Omega_k} = \mathrm{span}_{\mathbb{R}}\{\Phi_k\}$. -/
theorem ker_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    (linearizedOp R (criticalAngVel R k)).ker = Submodule.span ℝ {nullModeGenerator R k} := by
  have hk1 : 1 ≤ k := (by omega); have hk0 : k ≠ 0 := (by omega)
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  apply le_antisymm
  · rintro ⟨vPerp, w⟩ hker
    rw [LinearMap.mem_ker] at hker
    change linearizedOp R (criticalAngVel R k) (vPerp, w) = 0 at hker
    rw [Submodule.mem_span_singleton]
    refine ⟨AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k vPerp.1 / (k : ℝ), ?_⟩
    have hcoeff_sys : ∀ l : ℕ, 1 ≤ l →
        (((l : ℝ) ^ 2 - 1) / R ^ 2) * AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1 -
          (l : ℝ) * criticalAngVel R k * AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l w.1 = 0 ∧
        -(l : ℝ) * criticalAngVel R k * AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1 +
          ((l : ℝ) ^ 2 / R ^ 2) * AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l w.1 = 0 := by
      intro l _
      have hm0 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (vPerp, w)) 0
      have hm1 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (vPerp, w)) 1
      simp only [hker, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero,
        Submodule.coe_zero, map_zero] at hm0 hm1
      exact ⟨by linarith, by linarith⟩
    refine Prod.ext ?_ ?_
    · refine ext_evenZeroMean R fun l hl ↦ ?_; have hl0 : l ≠ 0 := by omega
      change AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l
          (((AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k vPerp.1 / (k : ℝ)) •
            (nullModeGenerator R k).1 : XEvenDot R) : Sobolev (filamentPeriod R) 4) =
        AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1
      rw [nullModeGenerator_def_of_one_le R hk1]
      simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_cosModeEvenZeroMean, map_smul,
        smul_eq_mul, AddCircle.Sobolev.cosCoeff_cosMode, hl0, ite_false]
      by_cases hlk : l = k
      · subst hlk; simp only [ite_true, mul_one]; field_simp
      · simp only [hlk, ite_false, mul_zero]; exact ((eq_zero_of_modeMatrix_system R hk1 hl hlk
          (hcoeff_sys l hl).1 (hcoeff_sys l hl).2).1).symm
    · refine ext_oddSubmodule R fun l hl ↦ ?_; have hl0 : l ≠ 0 := by omega
      change AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l
          (((AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k vPerp.1 / (k : ℝ)) •
            (nullModeGenerator R k).2 : XOdd R) : Sobolev (filamentPeriod R) 4) =
        AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l w.1
      rw [nullModeGenerator_def_of_one_le R hk1]
      simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_sinModeOdd, map_smul,
        smul_eq_mul, AddCircle.Sobolev.sinCoeff_sinMode, hl0, ite_false]
      by_cases hlk : l = k
      · subst hlk; simp only [ite_true, mul_one]; have hr2 := (hcoeff_sys l hl).2
        rw [criticalAngVel_def] at hr2
        have hmul : ((l : ℝ) ^ 2 / R ^ 2) * AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l w.1 =
            ((l : ℝ) ^ 2 / R ^ 2) * (AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1 /
              (l : ℝ) * Real.sqrt ((l : ℝ) ^ 2 - 1)) := by
          calc ((l : ℝ) ^ 2 / R ^ 2) * AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 l w.1
              = (l : ℝ) * (Real.sqrt ((l : ℝ) ^ 2 - 1) / R ^ 2) *
                  AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1 := by linarith
            _ = ((l : ℝ) ^ 2 / R ^ 2) * (AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 l vPerp.1 /
                  (l : ℝ) * Real.sqrt ((l : ℝ) ^ 2 - 1)) := by field_simp
        exact mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hkR) (pow_ne_zero 2 hR0)) hmul.symm
      · simp only [hlk, ite_false, mul_zero]; exact ((eq_zero_of_modeMatrix_system R hk1 hl hlk
          (hcoeff_sys l hl).1 (hcoeff_sys l hl).2).2).symm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact linearizedOp_nullModeGenerator R hk1

end ReducedAndLinearized
end VortexFilament
end Papers.arxiv_2604_15655
end
