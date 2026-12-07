module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PastHistory.Primitive
public import Papers.arxiv_2606_12786.MemorySpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

import PaperLib.Analysis.PDE.PastHistory.Density
import PaperLib.Analysis.PDE.PastHistory.Energy
import PaperLib.Analysis.Semigroups.ApproxPointSpectrum

/-!
# Viscoelastic Suspension Bridge Operator $\mathcal{A}_2$

This module defines the unbounded complex-linear operator
$\mathcal{A}_2 : \mathcal{D}(\mathcal{A}_2) \subset \mathcal{H}_2 \to \mathcal{H}_2$ governing
the viscoelastic ($\delta = 1$) thermoelastic suspension bridge coupled with Cattaneo heat
conduction (`arXiv:2606.12786`, Section 3):

1. **Operator domain (`memoryDomain`) and canonical Sobolev/history extractors**: characterizes
   $\mathcal{D}(\mathcal{A}_2)$ by $v, \Phi \in H_*^1$, $u_x, \varphi_x, \theta, \Psi \in H_0^1$,
   $\tilde{b}\psi + \int_0^\infty g(s)\eta(s)\,\mathrm{d}s \in H^2$, $q \in H^1$, and
   $\eta_s \in L_g^2(\mathbb{R}^+; H_0^1)$ with $\eta(\cdot, 0) = 0$ (encoded via
   `MeasureTheory.pastHistoryPrimitive`), with canonical complex-linear unique-witness extractors
   `memDomVH1`, `memDomΦH1`, `memDomUxH1`, `memDomφxH1`, `memDomθH1`, `memDomΨH1`, `memDomΨSpace`,
   `memDomCombinedW12`, `memDomQW12`, and `memDomEtaDeriv`.
2. **Operator definition (`memoryOp`) and imaginary-axis resolvent equations**: defines
   $\mathcal{A}_2$ componentwise, provides component accessor lemmas, and characterizes the
   imaginary-axis resolvent equation $(i\lambda I - \mathcal{A}_2) U = F$ as the exact 9-equation
   coupled system.
3. **Dissipativity (`re_inner_memoryOp`, `re_inner_memoryOp_eq_integral_deriv`,
   `re_inner_memoryOp_le`, `isDissipative_memoryOp`)**: computes
   $\mathrm{Re}\langle \mathcal{A}_2 U, U\rangle_{\mathcal{H}_2} = -\gamma\|v\|^2 - \sigma\|q\|^2
   + \frac{1}{2}\int_0^\infty g'(s)\|\eta_x(s)\|^2\,\mathrm{d}s
   \le -\gamma\|v\|^2 - \sigma\|q\|^2 - \frac{\kappa_1}{2}\|\eta\|^2 \le 0$.
4. **Domain density (`dense_memoryOp_domain`)**: proves that $\mathcal{D}(\mathcal{A}_2)$ is dense
   in $\mathcal{H}_2$ via `denseRange_pastHistoryPrimitive` and Dirichlet/Neumann $H^2$-density.

## Main declarations

- `memoryDomain`, `mem_memoryDomain_iff`, `memoryOp`, `memoryOp_domain`, `mem_memoryOp_domain_iff`
- `memDomVH1`, `memDomΦH1`, `memDomUxH1`, `memDomφxH1`, `memDomθH1`, `memDomΨH1`, `memDomΨSpace`,
  `memDomCombinedW12`, `memDomQW12`, `memDomEtaDeriv`, `integrableOn_neg_deriv_mul_norm_sq_eta`
- `memoryOp_u`, `memoryOp_v`, `memoryOp_φ`, `memoryOp_Φ`, `memoryOp_ψ`, `memoryOp_Ψ`,
  `memoryOp_θ`, `memoryOp_q`, `memoryOp_η`, `memory_resolvent_imag_eq_iff`
- `re_inner_memoryOp`, `re_inner_memoryOp_eq_integral_deriv`, `re_inner_memoryOp_le`,
  `re_inner_memoryOp_nonpos`, `isDissipative_memoryOp`, `dense_memoryOp_domain`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `eq. (149)` (L1099–1120): `memoryDomain`, `memoryOp`, component accessors.
  - `Lemma 3.4` (L1139–1157): `re_inner_memoryOp`,
    `re_inner_memoryOp_eq_integral_deriv`, `re_inner_memoryOp_le`, `re_inner_memoryOp_nonpos`,
    `isDissipative_memoryOp`.
  - `eq. (187)` (L1415–1428): `memory_resolvent_imag_eq_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace H1ZeroSpace MemoryPhaseSpace

section DomainAndOperator

private lemma memH1ZeroGrad_val_injective {L : ℝ} :
    Function.Injective (H1ZeroGrad.val (L := L)) := fun _ _ h ↦ by
  rw [H1ZeroGrad.val_def, H1ZeroGrad.val_def] at h
  exact H1ZeroGrad.ext (Subtype.ext (W12Complex.ext_value h))

private lemma memH1ZeroMeanGrad_val_injective {L : ℝ} :
    Function.Injective (H1ZeroMeanGrad.val (L := L)) := fun _ _ h ↦ by
  rw [H1ZeroMeanGrad.val_def, H1ZeroMeanGrad.val_def] at h
  exact H1ZeroMeanGrad.ext (Subtype.ext (W12Complex.ext_value h))

private lemma mem_w12_val_zero {L : ℝ} :
    ∃ w : H1Interval L, W12Complex.value w = (0 : L2Interval L) :=
  ⟨0, by rw [← W12Complex.valueL_apply, map_zero]⟩

private lemma mem_w12Zero_val_zero {L : ℝ} :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = (0 : L2Interval L) :=
  ⟨0, (w12ZeroSubmodule volume (intervalOpen 0 L)).zero_mem,
    by rw [← W12Complex.valueL_apply, map_zero]⟩

private lemma mem_w12_val_add {L : ℝ} {f g : L2Interval L}
    (hf : ∃ w : H1Interval L, W12Complex.value w = f)
    (hg : ∃ w : H1Interval L, W12Complex.value w = g) :
    ∃ w : H1Interval L, W12Complex.value w = f + g := by
  rcases hf with ⟨w₁, hw₁⟩; rcases hg with ⟨w₂, hw₂⟩
  exact ⟨w₁ + w₂, by rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply,
    W12Complex.valueL_apply, hw₁, hw₂]⟩

private lemma mem_w12Zero_val_add {L : ℝ} {f g : L2Interval L}
    (hf : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f)
    (hg : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = g) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f + g := by
  rcases hf with ⟨w₁, h₁, hw₁⟩; rcases hg with ⟨w₂, h₂, hw₂⟩
  exact ⟨w₁ + w₂, (w12ZeroSubmodule volume (intervalOpen 0 L)).add_mem h₁ h₂, by
    rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply,
      W12Complex.valueL_apply, hw₁, hw₂]⟩

private lemma mem_w12_val_smul {L : ℝ} (c : ℂ) {f : L2Interval L}
    (hf : ∃ w : H1Interval L, W12Complex.value w = f) :
    ∃ w : H1Interval L, W12Complex.value w = c • f := by
  rcases hf with ⟨w, hw⟩
  exact ⟨c • w, by rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hw]⟩

private lemma mem_w12Zero_val_smul {L : ℝ} (c : ℂ) {f : L2Interval L}
    (hf : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = c • f := by
  rcases hf with ⟨w, h, hw⟩
  exact ⟨c • w, (w12ZeroSubmodule volume (intervalOpen 0 L)).smul_mem c h, by
    rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hw]⟩

private def memoryDomainPred (p : BridgeParameters) (mk : MemoryKernel p)
    (U : MemoryPhaseSpace p mk) : Prop :=
  (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
  (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
  (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
  (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
  (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
  (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
  (∃ zW : H1Interval p.L, W12Complex.value zW =
    (mk.bTilde : ℂ) • U.ψ.deriv +
      (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi U.η).deriv) ∧
  (∃ qW : H1Interval p.L, W12Complex.value qW = U.q) ∧
  (∃ ζ : HistorySpace p mk, pastHistoryPrimitive mk.hg ζ = U.η)

/-- Domain $\mathcal{D}(\mathcal{A}_2) \subset \mathcal{H}_2$ of the viscoelastic suspension bridge
operator (`eq. (149)`). -/
def memoryDomain (p : BridgeParameters) (mk : MemoryKernel p) :
    Submodule ℂ (MemoryPhaseSpace p mk) where
  carrier := {U | memoryDomainPred p mk U}
  zero_mem' := by
    refine ⟨mem_w12_val_zero, mem_w12_val_zero, ?_, ?_, mem_w12Zero_val_zero,
      mem_w12Zero_val_zero, ?_, mem_w12_val_zero, ⟨0, map_zero _⟩⟩
    · simpa only [MemoryPhaseSpace.zero_u, H1ZeroMeanGrad.deriv_zero] using mem_w12Zero_val_zero
    · simpa only [MemoryPhaseSpace.zero_φ, H1ZeroMeanGrad.deriv_zero] using mem_w12Zero_val_zero
    · simpa only [MemoryPhaseSpace.zero_ψ, MemoryPhaseSpace.zero_η, H1ZeroGrad.deriv_zero,
        smul_zero, map_zero, H1ZeroSpace.deriv_zero, add_zero] using mem_w12_val_zero
  add_mem' := fun {X Y} hX hY ↦ by
    rcases hX with ⟨hv1, hΦ1, hux1, hφx1, hθ1, hΨ1, hz1, hq1, ⟨ζ1, hζ1⟩⟩
    rcases hY with ⟨hv2, hΦ2, hux2, hφx2, hθ2, hΨ2, hz2, hq2, ⟨ζ2, hζ2⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ζ1 + ζ2, ?_⟩⟩
    · simpa only [MemoryPhaseSpace.add_v, Submodule.coe_add] using mem_w12_val_add hv1 hv2
    · simpa only [MemoryPhaseSpace.add_Φ, Submodule.coe_add] using mem_w12_val_add hΦ1 hΦ2
    · simpa only [MemoryPhaseSpace.add_u, H1ZeroMeanGrad.deriv_add] using
        mem_w12Zero_val_add hux1 hux2
    · simpa only [MemoryPhaseSpace.add_φ, H1ZeroMeanGrad.deriv_add] using
        mem_w12Zero_val_add hφx1 hφx2
    · simpa only [MemoryPhaseSpace.add_θ] using mem_w12Zero_val_add hθ1 hθ2
    · simpa only [MemoryPhaseSpace.add_Ψ] using mem_w12Zero_val_add hΨ1 hΨ2
    · have hcomb : (mk.bTilde : ℂ) • (X + Y).ψ.deriv +
          (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi (X + Y).η).deriv =
          ((mk.bTilde : ℂ) • X.ψ.deriv +
            (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi X.η).deriv) +
          ((mk.bTilde : ℂ) • Y.ψ.deriv +
            (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi Y.η).deriv) := by
        simp only [MemoryPhaseSpace.add_ψ, MemoryPhaseSpace.add_η, H1ZeroGrad.deriv_add,
          map_add, H1ZeroSpace.deriv_add, smul_add]
        abel
      rw [hcomb]
      exact mem_w12_val_add hz1 hz2
    · simpa only [MemoryPhaseSpace.add_q] using mem_w12_val_add hq1 hq2
    · rw [map_add, hζ1, hζ2]; rfl
  smul_mem' := fun c {X} hX ↦ by
    rcases hX with ⟨hv, hΦ, hux, hφx, hθ, hΨ, hz, hq, ⟨ζ, hζ⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨c • ζ, ?_⟩⟩
    · simpa only [MemoryPhaseSpace.smul_v, SetLike.val_smul] using mem_w12_val_smul c hv
    · simpa only [MemoryPhaseSpace.smul_Φ, SetLike.val_smul] using mem_w12_val_smul c hΦ
    · simpa only [MemoryPhaseSpace.smul_u, H1ZeroMeanGrad.deriv_smul] using
        mem_w12Zero_val_smul c hux
    · simpa only [MemoryPhaseSpace.smul_φ, H1ZeroMeanGrad.deriv_smul] using
        mem_w12Zero_val_smul c hφx
    · simpa only [MemoryPhaseSpace.smul_θ] using mem_w12Zero_val_smul c hθ
    · simpa only [MemoryPhaseSpace.smul_Ψ] using mem_w12Zero_val_smul c hΨ
    · have hcomb : (mk.bTilde : ℂ) • (c • X).ψ.deriv +
          (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi (c • X).η).deriv =
          c • ((mk.bTilde : ℂ) • X.ψ.deriv +
            (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi X.η).deriv) := by
        simp only [MemoryPhaseSpace.smul_ψ, MemoryPhaseSpace.smul_η, H1ZeroGrad.deriv_smul,
          map_smul, H1ZeroSpace.deriv_smul, smul_add, smul_comm c]
      rw [hcomb]
      exact mem_w12_val_smul c hz
    · simpa only [MemoryPhaseSpace.smul_q] using mem_w12_val_smul c hq
    · rw [map_smul, hζ]; rfl

/-- Characterization of membership in `memoryDomain p mk`. -/
theorem mem_memoryDomain_iff (p : BridgeParameters) (mk : MemoryKernel p)
    (U : MemoryPhaseSpace p mk) :
    U ∈ memoryDomain p mk ↔
      (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
      (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
      (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
      (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
      (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
      (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
      (∃ zW : H1Interval p.L, W12Complex.value zW =
        (mk.bTilde : ℂ) • U.ψ.deriv +
          (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi U.η).deriv) ∧
      (∃ qW : H1Interval p.L, W12Complex.value qW = U.q) ∧
      (∃ ζ : HistorySpace p mk, pastHistoryPrimitive mk.hg ζ = U.η) := by rfl

private def memLiftH1ZeroMeanGrad {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L) (hmem : ∀ x, f x ∈ zeroMeanL2Submodule 0 L)
    (hw : ∀ x, ∃ w : H1Interval L, W12Complex.value w = f x) : M →ₗ[ℂ] H1ZeroMeanGrad L where
  toFun x := ⟨⟨(hw x).choose, by
    rw [mem_zeroMeanW12Submodule_iff, (hw x).choose_spec]
    exact (mem_zeroMeanL2Submodule_iff _).mp (hmem x)⟩⟩
  map_add' x y := memH1ZeroMeanGrad_val_injective (by
    rw [H1ZeroMeanGrad.val_add, H1ZeroMeanGrad.val_def, H1ZeroMeanGrad.val_def,
      H1ZeroMeanGrad.val_def, (hw (x + y)).choose_spec, (hw x).choose_spec,
      (hw y).choose_spec, map_add])
  map_smul' c x := memH1ZeroMeanGrad_val_injective (by
    rw [RingHom.id_apply, H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_def,
      H1ZeroMeanGrad.val_def, (hw (c • x)).choose_spec, (hw x).choose_spec, map_smul])

private def memLiftH1ZeroGrad {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L)
    (hw : ∀ x, ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f x) :
    M →ₗ[ℂ] H1ZeroGrad L where
  toFun x := ⟨⟨(hw x).choose, (hw x).choose_spec.1⟩⟩
  map_add' x y := memH1ZeroGrad_val_injective (by
    rw [H1ZeroGrad.val_add, H1ZeroGrad.val_def, H1ZeroGrad.val_def, H1ZeroGrad.val_def,
      (hw (x + y)).choose_spec.2, (hw x).choose_spec.2, (hw y).choose_spec.2, map_add])
  map_smul' c x := memH1ZeroGrad_val_injective (by
    rw [RingHom.id_apply, H1ZeroGrad.val_smul, H1ZeroGrad.val_def, H1ZeroGrad.val_def,
      (hw (c • x)).choose_spec.2, (hw x).choose_spec.2, map_smul])

private def memLiftH1Interval {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L)
    (hw : ∀ x, ∃ w : H1Interval L, W12Complex.value w = f x) : M →ₗ[ℂ] H1Interval L where
  toFun x := (hw x).choose
  map_add' x y := W12Complex.ext_value (by
    rw [(hw (x + y)).choose_spec, map_add, ← W12Complex.valueL_apply,
      map_add W12Complex.valueL, W12Complex.valueL_apply, W12Complex.valueL_apply,
      (hw x).choose_spec, (hw y).choose_spec])
  map_smul' c x := W12Complex.ext_value (by
    rw [RingHom.id_apply, (hw (c • x)).choose_spec, map_smul, ← W12Complex.valueL_apply,
      map_smul W12Complex.valueL, W12Complex.valueL_apply, (hw x).choose_spec])

private def rawMemDomVH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroMeanGrad p.L :=
  memLiftH1ZeroMeanGrad
    { toFun := fun U ↦ ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun U ↦ (U : MemoryPhaseSpace p mk).v.2) (fun U ↦ U.2.1)

private def rawMemDomΦH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroMeanGrad p.L :=
  memLiftH1ZeroMeanGrad
    { toFun := fun U ↦ ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun U ↦ (U : MemoryPhaseSpace p mk).Φ.2) (fun U ↦ U.2.2.1)

private def rawMemDomUxH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroGrad p.L :=
  memLiftH1ZeroGrad
    { toFun := fun U ↦ (U : MemoryPhaseSpace p mk).u.deriv
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _ } (fun U ↦ U.2.2.2.1)

private def rawMemDomφxH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroGrad p.L :=
  memLiftH1ZeroGrad
    { toFun := fun U ↦ (U : MemoryPhaseSpace p mk).φ.deriv
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _ } (fun U ↦ U.2.2.2.2.1)

private def rawMemDomθH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroGrad p.L :=
  memLiftH1ZeroGrad
    { toFun := fun U ↦ (U : MemoryPhaseSpace p mk).θ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } (fun U ↦ U.2.2.2.2.2.1)

private def rawMemDomΨH1 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroGrad p.L :=
  memLiftH1ZeroGrad
    { toFun := fun U ↦ (U : MemoryPhaseSpace p mk).Ψ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } (fun U ↦ U.2.2.2.2.2.2.1)

private def rawMemDomΨSpace (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1ZeroSpace p where
  toFun U := H1ZeroSpace.ofGrad (rawMemDomΨH1 p mk U)
  map_add' X Y := by rw [map_add, H1ZeroSpace.ofGrad_add]
  map_smul' c X := by rw [RingHom.id_apply, map_smul, H1ZeroSpace.ofGrad_smul]

private def rawMemDomCombinedW12 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1Interval p.L :=
  memLiftH1Interval
    { toFun := fun U ↦ (mk.bTilde : ℂ) • (U : MemoryPhaseSpace p mk).ψ.deriv +
        (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U : MemoryPhaseSpace p mk).η).deriv
      map_add' := fun X Y ↦ by
        simp only [Submodule.coe_add, MemoryPhaseSpace.add_ψ, MemoryPhaseSpace.add_η,
          H1ZeroGrad.deriv_add, map_add, H1ZeroSpace.deriv_add, smul_add]
        abel
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, MemoryPhaseSpace.smul_ψ,
          MemoryPhaseSpace.smul_η, H1ZeroGrad.deriv_smul, map_smul, H1ZeroSpace.deriv_smul,
          smul_add, smul_comm c] }
    (fun U ↦ U.2.2.2.2.2.2.2.1)

private def rawMemDomQW12 (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] H1Interval p.L :=
  memLiftH1Interval
    { toFun := fun U ↦ (U : MemoryPhaseSpace p mk).q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } (fun U ↦ U.2.2.2.2.2.2.2.2.1)

private def rawMemDomEtaDeriv (p : BridgeParameters) (mk : MemoryKernel p) :
    memoryDomain p mk →ₗ[ℂ] HistorySpace p mk where
  toFun U := U.2.2.2.2.2.2.2.2.2.choose
  map_add' X Y := pastHistoryPrimitive_injective mk.hg (by
    rw [map_add, X.2.2.2.2.2.2.2.2.2.choose_spec, Y.2.2.2.2.2.2.2.2.2.choose_spec,
      (X + Y).2.2.2.2.2.2.2.2.2.choose_spec]
    rfl)
  map_smul' c X := pastHistoryPrimitive_injective mk.hg (by
    rw [RingHom.id_apply, map_smul, X.2.2.2.2.2.2.2.2.2.choose_spec,
      (c • X).2.2.2.2.2.2.2.2.2.choose_spec]
    rfl)

private lemma memH1ZeroGrad_deriv_mem_zeroMean {L : ℝ} (u : H1ZeroGrad L) :
    u.deriv ∈ zeroMeanL2Submodule 0 L := by
  rw [H1ZeroGrad.deriv_def]
  exact W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule u.toW12.2

private lemma memH1ZeroMeanGrad_val_mem_zeroMean {L : ℝ} (u : H1ZeroMeanGrad L) :
    u.val ∈ zeroMeanL2Submodule 0 L := by
  rw [← H1ZeroMeanGrad.valZeroMean_coe]
  exact u.valZeroMean.2

private lemma memoryOp_v_mem {p : BridgeParameters} {mk : MemoryKernel p}
    (U : memoryDomain p mk) :
    (p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (rawMemDomUxH1 p mk U).deriv +
      (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
      (p.γ : ℂ) • ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)) ∈
      zeroMeanL2Submodule 0 p.L := by
  let S := zeroMeanL2Submodule 0 p.L
  exact S.smul_mem _ (S.sub_mem (S.add_mem (S.smul_mem _ (memH1ZeroGrad_deriv_mem_zeroMean _))
    (S.smul_mem _ (S.sub_mem (memH1ZeroMeanGrad_val_mem_zeroMean _)
      (memH1ZeroMeanGrad_val_mem_zeroMean _))))
    (S.smul_mem _ (U : MemoryPhaseSpace p mk).v.2))

private lemma memoryOp_Φ_mem {p : BridgeParameters} {mk : MemoryKernel p}
    (U : memoryDomain p mk) :
    (p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((rawMemDomφxH1 p mk U).deriv +
        (U : MemoryPhaseSpace p mk).ψ.deriv) -
      (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
      (p.m : ℂ) • (rawMemDomθH1 p mk U).deriv) ∈
      zeroMeanL2Submodule 0 p.L := by
  let S := zeroMeanL2Submodule 0 p.L
  exact S.smul_mem _ (S.sub_mem (S.sub_mem (S.smul_mem _
    (S.add_mem (memH1ZeroGrad_deriv_mem_zeroMean _) (memH1ZeroGrad_deriv_mem_zeroMean _)))
    (S.smul_mem _ (S.sub_mem (memH1ZeroMeanGrad_val_mem_zeroMean _)
      (memH1ZeroMeanGrad_val_mem_zeroMean _))))
    (S.smul_mem _ (memH1ZeroGrad_deriv_mem_zeroMean _)))

/-- The unbounded complex-linear operator $\mathcal{A}_2 : \mathcal{D}(\mathcal{A}_2) \subset
\mathcal{H}_2 \to \mathcal{H}_2$ for the viscoelastic thermoelastic suspension bridge system
(`eq. (149)`). -/
def memoryOp (p : BridgeParameters) (mk : MemoryKernel p) :
    MemoryPhaseSpace p mk →ₗ.[ℂ] MemoryPhaseSpace p mk where
  domain := memoryDomain p mk
  toFun :=
    { toFun := fun U ↦
        { u := rawMemDomVH1 p mk U
          v := ⟨(p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (rawMemDomUxH1 p mk U).deriv +
            (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
            (p.γ : ℂ) • ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)),
            memoryOp_v_mem U⟩
          φ := rawMemDomΦH1 p mk U
          Φ := ⟨(p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((rawMemDomφxH1 p mk U).deriv +
            (U : MemoryPhaseSpace p mk).ψ.deriv) -
            (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
            (p.m : ℂ) • (rawMemDomθH1 p mk U).deriv),
            memoryOp_Φ_mem U⟩
          ψ := rawMemDomΨH1 p mk U
          Ψ := (p.ρ₂⁻¹ : ℂ) • (W12Complex.deriv (rawMemDomCombinedW12 p mk U) -
            (p.κ : ℂ) • ((U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val) +
            (p.m : ℂ) • (U : MemoryPhaseSpace p mk).θ)
          θ := (p.ρ₃⁻¹ : ℂ) • (-W12Complex.deriv (rawMemDomQW12 p mk U) -
            (p.m : ℂ) • ((rawMemDomΦH1 p mk U).deriv + (U : MemoryPhaseSpace p mk).Ψ))
          q := (p.τ⁻¹ : ℂ) • (-(p.σ : ℂ) • (U : MemoryPhaseSpace p mk).q -
            (rawMemDomθH1 p mk U).deriv)
          η := pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk U) -
            rawMemDomEtaDeriv p mk U }
      map_add' := fun X Y ↦ by
        apply MemoryPhaseSpace.ext
        · exact map_add (rawMemDomVH1 p mk) X Y
        · apply Subtype.ext
          change (p.ρ⁻¹ : ℂ) • _ = (p.ρ⁻¹ : ℂ) • _ + (p.ρ⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemoryPhaseSpace.add_φ,
            MemoryPhaseSpace.add_u, MemoryPhaseSpace.add_v, H1ZeroGrad.deriv_add,
            H1ZeroMeanGrad.val_add, smul_add, smul_sub]
          abel
        · exact map_add (rawMemDomΦH1 p mk) X Y
        · apply Subtype.ext
          change (p.ρ₁⁻¹ : ℂ) • _ = (p.ρ₁⁻¹ : ℂ) • _ + (p.ρ₁⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemoryPhaseSpace.add_ψ,
            MemoryPhaseSpace.add_φ, MemoryPhaseSpace.add_u, H1ZeroGrad.deriv_add,
            H1ZeroMeanGrad.val_add, smul_add, smul_sub]
          abel
        · exact map_add (rawMemDomΨH1 p mk) X Y
        · change (p.ρ₂⁻¹ : ℂ) • _ = (p.ρ₂⁻¹ : ℂ) • _ + (p.ρ₂⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemoryPhaseSpace.add_φ,
            MemoryPhaseSpace.add_ψ, MemoryPhaseSpace.add_θ, W12Complex.deriv_add,
            H1ZeroMeanGrad.deriv_add, H1ZeroGrad.val_add, smul_add, smul_sub]
          abel
        · change (p.ρ₃⁻¹ : ℂ) • _ = (p.ρ₃⁻¹ : ℂ) • _ + (p.ρ₃⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemoryPhaseSpace.add_Ψ, W12Complex.deriv_add,
            H1ZeroMeanGrad.deriv_add, neg_add, smul_add, smul_sub]
          abel
        · change (p.τ⁻¹ : ℂ) • _ = (p.τ⁻¹ : ℂ) • _ + (p.τ⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemoryPhaseSpace.add_q, H1ZeroGrad.deriv_add,
            smul_add, smul_sub]
          abel
        · change pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk (X + Y)) -
              rawMemDomEtaDeriv p mk (X + Y) =
            (pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk X) -
              rawMemDomEtaDeriv p mk X) +
            (pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk Y) -
              rawMemDomEtaDeriv p mk Y)
          simp only [map_add]
          abel
      map_smul' := fun c X ↦ by
        apply MemoryPhaseSpace.ext
        · exact map_smul (rawMemDomVH1 p mk) c X
        · apply Subtype.ext
          change (p.ρ⁻¹ : ℂ) • _ = c • ((p.ρ⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemoryPhaseSpace.smul_φ,
            MemoryPhaseSpace.smul_u, MemoryPhaseSpace.smul_v, H1ZeroGrad.deriv_smul,
            H1ZeroMeanGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · exact map_smul (rawMemDomΦH1 p mk) c X
        · apply Subtype.ext
          change (p.ρ₁⁻¹ : ℂ) • _ = c • ((p.ρ₁⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemoryPhaseSpace.smul_ψ,
            MemoryPhaseSpace.smul_φ, MemoryPhaseSpace.smul_u, H1ZeroGrad.deriv_smul,
            H1ZeroMeanGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · exact map_smul (rawMemDomΨH1 p mk) c X
        · change (p.ρ₂⁻¹ : ℂ) • _ = c • ((p.ρ₂⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemoryPhaseSpace.smul_φ,
            MemoryPhaseSpace.smul_ψ, MemoryPhaseSpace.smul_θ, W12Complex.deriv_smul,
            H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · change (p.ρ₃⁻¹ : ℂ) • _ = c • ((p.ρ₃⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemoryPhaseSpace.smul_Ψ, W12Complex.deriv_smul,
            H1ZeroMeanGrad.deriv_smul, smul_add, smul_sub, smul_neg, smul_comm c]
        · change (p.τ⁻¹ : ℂ) • _ = c • ((p.τ⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemoryPhaseSpace.smul_q, H1ZeroGrad.deriv_smul,
            smul_sub, smul_comm c]
        · change pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk (c • X)) -
              rawMemDomEtaDeriv p mk (c • X) =
            c • (pastHistoryConstCLM mk.hg.integrableOn (rawMemDomΨSpace p mk X) -
              rawMemDomEtaDeriv p mk X)
          simp only [map_smul, smul_sub] }

/-- The domain of `memoryOp p mk` equals `memoryDomain p mk`. -/
@[simp]
theorem memoryOp_domain (p : BridgeParameters) (mk : MemoryKernel p) :
    (memoryOp p mk).domain = memoryDomain p mk := by rfl

/-- Membership characterization for `(memoryOp p mk).domain`. -/
theorem mem_memoryOp_domain_iff (p : BridgeParameters) (mk : MemoryKernel p)
    (U : MemoryPhaseSpace p mk) :
    U ∈ (memoryOp p mk).domain ↔
      (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
      (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
      (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
      (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
      (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
      (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
      (∃ zW : H1Interval p.L, W12Complex.value zW =
        (mk.bTilde : ℂ) • U.ψ.deriv +
          (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi U.η).deriv) ∧
      (∃ qW : H1Interval p.L, W12Complex.value qW = U.q) ∧
      (∃ ζ : HistorySpace p mk, pastHistoryPrimitive mk.hg ζ = U.η) := by rfl

/-! ### Canonical Domain Sobolev and Past-History Extractors -/

section Extractors

variable {p : BridgeParameters} {mk : MemoryKernel p}

/-- Canonical $H_*^1$ witness map for the cable velocity $v$ of `U ∈ D(A₂)`. -/
def memDomVH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroMeanGrad p.L := rawMemDomVH1 p mk

/-- Canonical $H_*^1$ witness map for the deck velocity $\Phi$ of `U ∈ D(A₂)`. -/
def memDomΦH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroMeanGrad p.L := rawMemDomΦH1 p mk

/-- Canonical $H_0^1$ witness map for the cable slope $u_x$ of `U ∈ D(A₂)`. -/
def memDomUxH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroGrad p.L := rawMemDomUxH1 p mk

/-- Canonical $H_0^1$ witness map for the deck slope $\varphi_x$ of `U ∈ D(A₂)`. -/
def memDomφxH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroGrad p.L := rawMemDomφxH1 p mk

/-- Canonical $H_0^1$ witness map for the temperature $\theta$ of `U ∈ D(A₂)`. -/
def memDomθH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroGrad p.L := rawMemDomθH1 p mk

/-- Canonical $H_0^1$ witness map for the angular velocity $\Psi$ of `U ∈ D(A₂)`. -/
def memDomΨH1 : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroGrad p.L := rawMemDomΨH1 p mk

/-- Canonical fiber-space witness map for the angular velocity $\Psi$ in `H1ZeroSpace p`. -/
def memDomΨSpace : (memoryOp p mk).domain →ₗ[ℂ] H1ZeroSpace p := rawMemDomΨSpace p mk

/-- Canonical $H^1$ witness map for the combined bending derivative
$\tilde{b}\psi_x + (\int_0^\infty g(s)\eta(s)\,\mathrm{d}s)_x$ of `U ∈ D(A₂)`. -/
def memDomCombinedW12 : (memoryOp p mk).domain →ₗ[ℂ] H1Interval p.L := rawMemDomCombinedW12 p mk

/-- Canonical $H^1$ witness map for the heat flux $q$ of `U ∈ D(A₂)`. -/
def memDomQW12 : (memoryOp p mk).domain →ₗ[ℂ] H1Interval p.L := rawMemDomQW12 p mk

/-- Canonical past-history derivative map $\eta_s \in L_g^2(\mathbb{R}^+; H_0^1)$ for `U ∈ D(A₂)`
satisfying `pastHistoryPrimitive mk.hg (memDomEtaDeriv U) = U.η`. -/
def memDomEtaDeriv : (memoryOp p mk).domain →ₗ[ℂ] HistorySpace p mk := rawMemDomEtaDeriv p mk

@[simp] theorem memDomVH1_val (U : (memoryOp p mk).domain) :
    (memDomVH1 U).val = ((U : MemoryPhaseSpace p mk).v : L2Interval p.L) := by
  rw [H1ZeroMeanGrad.val_def]; exact U.2.1.choose_spec

@[simp] theorem memDomVH1_valZeroMean (U : (memoryOp p mk).domain) :
    (memDomVH1 U).valZeroMean = (U : MemoryPhaseSpace p mk).v :=
  Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, memDomVH1_val])

@[simp] theorem memDomΦH1_val (U : (memoryOp p mk).domain) :
    (memDomΦH1 U).val = ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L) := by
  rw [H1ZeroMeanGrad.val_def]; exact U.2.2.1.choose_spec

@[simp] theorem memDomΦH1_valZeroMean (U : (memoryOp p mk).domain) :
    (memDomΦH1 U).valZeroMean = (U : MemoryPhaseSpace p mk).Φ :=
  Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, memDomΦH1_val])

@[simp] theorem memDomUxH1_val (U : (memoryOp p mk).domain) :
    (memDomUxH1 U).val = (U : MemoryPhaseSpace p mk).u.deriv := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.1.choose_spec.2

@[simp] theorem memDomφxH1_val (U : (memoryOp p mk).domain) :
    (memDomφxH1 U).val = (U : MemoryPhaseSpace p mk).φ.deriv := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.1.choose_spec.2

@[simp] theorem memDomθH1_val (U : (memoryOp p mk).domain) :
    (memDomθH1 U).val = (U : MemoryPhaseSpace p mk).θ := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.2.1.choose_spec.2

@[simp] theorem memDomΨH1_val (U : (memoryOp p mk).domain) :
    (memDomΨH1 U).val = (U : MemoryPhaseSpace p mk).Ψ := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.2.2.1.choose_spec.2

@[simp] theorem memDomΨSpace_toGrad (U : (memoryOp p mk).domain) :
    (memDomΨSpace U).toGrad = memDomΨH1 U :=
  H1ZeroSpace.toGrad_ofGrad (memDomΨH1 U)

@[simp] theorem memDomΨSpace_val (U : (memoryOp p mk).domain) :
    (memDomΨSpace U).val = (U : MemoryPhaseSpace p mk).Ψ := by
  rw [H1ZeroSpace.val_def, memDomΨSpace_toGrad, memDomΨH1_val]

@[simp] theorem memDomΨSpace_deriv (U : (memoryOp p mk).domain) :
    (memDomΨSpace U).deriv = (memDomΨH1 U).deriv :=
  H1ZeroSpace.deriv_ofGrad (memDomΨH1 U)

@[simp] theorem memDomCombinedW12_value (U : (memoryOp p mk).domain) :
    W12Complex.value (memDomCombinedW12 U) =
      (mk.bTilde : ℂ) • (U : MemoryPhaseSpace p mk).ψ.deriv +
        (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U : MemoryPhaseSpace p mk).η).deriv :=
  U.2.2.2.2.2.2.2.1.choose_spec

@[simp] theorem memDomQW12_value (U : (memoryOp p mk).domain) :
    W12Complex.value (memDomQW12 U) = (U : MemoryPhaseSpace p mk).q :=
  U.2.2.2.2.2.2.2.2.1.choose_spec

@[simp] theorem pastHistoryPrimitive_memDomEtaDeriv (U : (memoryOp p mk).domain) :
    pastHistoryPrimitive mk.hg (memDomEtaDeriv U) = (U : MemoryPhaseSpace p mk).η :=
  U.2.2.2.2.2.2.2.2.2.choose_spec

/-- Uniqueness characterization of `memDomVH1`. -/
theorem memDomVH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroMeanGrad p.L}
    (hw : w.val = ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)) : memDomVH1 U = w :=
  memH1ZeroMeanGrad_val_injective ((memDomVH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomΦH1`. -/
theorem memDomΦH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroMeanGrad p.L}
    (hw : w.val = ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L)) : memDomΦH1 U = w :=
  memH1ZeroMeanGrad_val_injective ((memDomΦH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomUxH1`. -/
theorem memDomUxH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemoryPhaseSpace p mk).u.deriv) : memDomUxH1 U = w :=
  memH1ZeroGrad_val_injective ((memDomUxH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomφxH1`. -/
theorem memDomφxH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemoryPhaseSpace p mk).φ.deriv) : memDomφxH1 U = w :=
  memH1ZeroGrad_val_injective ((memDomφxH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomθH1`. -/
theorem memDomθH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemoryPhaseSpace p mk).θ) : memDomθH1 U = w :=
  memH1ZeroGrad_val_injective ((memDomθH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomΨH1`. -/
theorem memDomΨH1_eq_of_val_eq {U : (memoryOp p mk).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemoryPhaseSpace p mk).Ψ) : memDomΨH1 U = w :=
  memH1ZeroGrad_val_injective ((memDomΨH1_val U).trans hw.symm)

/-- Uniqueness characterization of `memDomCombinedW12`. -/
theorem memDomCombinedW12_eq_of_value_eq {U : (memoryOp p mk).domain} {w : H1Interval p.L}
    (hw : W12Complex.value w =
      (mk.bTilde : ℂ) • (U : MemoryPhaseSpace p mk).ψ.deriv +
        (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U : MemoryPhaseSpace p mk).η).deriv) :
    memDomCombinedW12 U = w :=
  W12Complex.ext_value ((memDomCombinedW12_value U).trans hw.symm)

/-- Uniqueness characterization of `memDomQW12`. -/
theorem memDomQW12_eq_of_value_eq {U : (memoryOp p mk).domain} {w : H1Interval p.L}
    (hw : W12Complex.value w = (U : MemoryPhaseSpace p mk).q) : memDomQW12 U = w :=
  W12Complex.ext_value ((memDomQW12_value U).trans hw.symm)

/-- Uniqueness characterization of `memDomEtaDeriv`. -/
theorem memDomEtaDeriv_eq_of_primitive_eq {U : (memoryOp p mk).domain} {ζ : HistorySpace p mk}
    (hζ : pastHistoryPrimitive mk.hg ζ = (U : MemoryPhaseSpace p mk).η) :
    memDomEtaDeriv U = ζ :=
  pastHistoryPrimitive_injective mk.hg ((pastHistoryPrimitive_memDomEtaDeriv U).trans hζ.symm)

/-- Integrability of `(-mk.g' s) * ‖U.η s‖ ^ 2` on `(0, ∞)` for every `U ∈ D(A₂)`. -/
theorem integrableOn_neg_deriv_mul_norm_sq_eta (U : (memoryOp p mk).domain) :
    IntegrableOn (fun s ↦ (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) (Ioi 0) volume := by
  rw [← pastHistoryPrimitive_memDomEtaDeriv U]
  exact integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive mk.hg (memDomEtaDeriv U)

/-! ### Component Formulas and Imaginary-Axis Resolvent System -/

/-- First component of $\mathcal{A}_2 U$: $(\mathcal{A}_2 U)_u = v$. -/
theorem memoryOp_u (U : (memoryOp p mk).domain) : (memoryOp p mk U).u = memDomVH1 U := by rfl

/-- Second component of $\mathcal{A}_2 U$:
$(\mathcal{A}_2 U)_v = \rho^{-1}(\alpha u_{xx} + \beta(\varphi - u) - \gamma v)$. -/
theorem memoryOp_v (U : (memoryOp p mk).domain) :
    ((memoryOp p mk U).v : L2Interval p.L) =
      (p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (memDomUxH1 U).deriv +
        (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
        (p.γ : ℂ) • ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)) := by rfl

/-- Third component of $\mathcal{A}_2 U$: $(\mathcal{A}_2 U)_\varphi = \Phi$. -/
theorem memoryOp_φ (U : (memoryOp p mk).domain) : (memoryOp p mk U).φ = memDomΦH1 U := by rfl

/-- Fourth component of $\mathcal{A}_2 U$:
$(\mathcal{A}_2 U)_\Phi = \rho_1^{-1}(\kappa(\varphi_{xx} + \psi_x) - \beta(\varphi - u)
- m\theta_x)$. -/
theorem memoryOp_Φ (U : (memoryOp p mk).domain) :
    ((memoryOp p mk U).Φ : L2Interval p.L) =
      (p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((memDomφxH1 U).deriv + (U : MemoryPhaseSpace p mk).ψ.deriv) -
        (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) -
        (p.m : ℂ) • (memDomθH1 U).deriv) := by rfl

/-- Fifth component of $\mathcal{A}_2 U$: $(\mathcal{A}_2 U)_\psi = \Psi$. -/
theorem memoryOp_ψ (U : (memoryOp p mk).domain) : (memoryOp p mk U).ψ = memDomΨH1 U := by rfl

/-- Sixth component of $\mathcal{A}_2 U$:
$(\mathcal{A}_2 U)_\Psi = \rho_2^{-1}((\tilde{b}\psi + \int_0^\infty g(s)\eta(s)\,\mathrm{d}s)_{xx}
- \kappa(\varphi_x + \psi) + m\theta)$. -/
theorem memoryOp_Ψ (U : (memoryOp p mk).domain) :
    (memoryOp p mk U).Ψ =
      (p.ρ₂⁻¹ : ℂ) • (W12Complex.deriv (memDomCombinedW12 U) -
        (p.κ : ℂ) • ((U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val) +
        (p.m : ℂ) • (U : MemoryPhaseSpace p mk).θ) := by rfl

/-- Seventh component of $\mathcal{A}_2 U$:
$(\mathcal{A}_2 U)_\theta = \rho_3^{-1}(-q_x - m(\Phi_x + \Psi))$. -/
theorem memoryOp_θ (U : (memoryOp p mk).domain) :
    (memoryOp p mk U).θ =
      (p.ρ₃⁻¹ : ℂ) • (-W12Complex.deriv (memDomQW12 U) -
        (p.m : ℂ) • ((memDomΦH1 U).deriv + (U : MemoryPhaseSpace p mk).Ψ)) := by rfl

/-- Eighth component of $\mathcal{A}_2 U$:
$(\mathcal{A}_2 U)_q = \tau^{-1}(-\sigma q - \theta_x)$. -/
theorem memoryOp_q (U : (memoryOp p mk).domain) :
    (memoryOp p mk U).q =
      (p.τ⁻¹ : ℂ) • (-(p.σ : ℂ) • (U : MemoryPhaseSpace p mk).q - (memDomθH1 U).deriv) := by rfl

/-- Ninth component of $\mathcal{A}_2 U$: $(\mathcal{A}_2 U)_\eta = \Psi - \eta_s$. -/
theorem memoryOp_η (U : (memoryOp p mk).domain) :
    (memoryOp p mk U).η =
      pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U) - memDomEtaDeriv U := by rfl

private lemma mem_inv_smul_sub_eq_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    {r : ℝ} (hr : r ≠ 0) {z : ℂ} {x y f : E} :
    z • x - (r⁻¹ : ℂ) • y = f ↔ (z * (r : ℂ)) • x - y = (r : ℂ) • f := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  constructor
  · intro h
    have h1 := congrArg (fun w : E ↦ (r : ℂ) • w) h
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hrC, one_smul] at h1
    rwa [mul_comm (r : ℂ) z] at h1
  · intro h
    have h1 := congrArg (fun w : E ↦ (r⁻¹ : ℂ) • w) h
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hrC, one_smul] at h1
    rwa [mul_comm (r : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hrC, mul_one] at h1

/-- Exact equivalence between the imaginary-axis resolvent equation
$(i\lambda I - \mathcal{A}_2) U = F$ and the nine coupled component equations
(`eq. (187)`). -/
theorem memory_resolvent_imag_eq_iff (p : BridgeParameters) (mk : MemoryKernel p) (lam : ℝ)
    (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk) :
    ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F ↔
      (((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).u - memDomVH1 U = F.u) ∧
      (((lam : ℂ) * Complex.I * (p.ρ : ℂ)) • ((U : MemoryPhaseSpace p mk).v : L2Interval p.L) -
        (p.α : ℂ) • (memDomUxH1 U).deriv -
        (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) +
        (p.γ : ℂ) • ((U : MemoryPhaseSpace p mk).v : L2Interval p.L) =
          (p.ρ : ℂ) • (F.v : L2Interval p.L)) ∧
      (((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).φ - memDomΦH1 U = F.φ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L) -
        (p.κ : ℂ) • ((memDomφxH1 U).deriv + (U : MemoryPhaseSpace p mk).ψ.deriv) +
        (p.β : ℂ) • ((U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val) +
        (p.m : ℂ) • (memDomθH1 U).deriv = (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L)) ∧
      (((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).ψ - memDomΨH1 U = F.ψ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) • (U : MemoryPhaseSpace p mk).Ψ -
        W12Complex.deriv (memDomCombinedW12 U) +
        (p.κ : ℂ) • ((U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val) -
        (p.m : ℂ) • (U : MemoryPhaseSpace p mk).θ = (p.ρ₂ : ℂ) • F.Ψ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • (U : MemoryPhaseSpace p mk).θ +
        W12Complex.deriv (memDomQW12 U) +
        (p.m : ℂ) • ((memDomΦH1 U).deriv + (U : MemoryPhaseSpace p mk).Ψ) = (p.ρ₃ : ℂ) • F.θ) ∧
      (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • (U : MemoryPhaseSpace p mk).q +
        (p.σ : ℂ) • (U : MemoryPhaseSpace p mk).q + (memDomθH1 U).deriv = (p.τ : ℂ) • F.q) ∧
      (((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).η + memDomEtaDeriv U -
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U) = F.η) := by
  rw [MemoryPhaseSpace.ext_iff]
  simp only [MemoryPhaseSpace.sub_u, MemoryPhaseSpace.sub_v, MemoryPhaseSpace.sub_φ,
    MemoryPhaseSpace.sub_Φ, MemoryPhaseSpace.sub_ψ, MemoryPhaseSpace.sub_Ψ,
    MemoryPhaseSpace.sub_θ, MemoryPhaseSpace.sub_q, MemoryPhaseSpace.sub_η,
    MemoryPhaseSpace.smul_u, MemoryPhaseSpace.smul_v, MemoryPhaseSpace.smul_φ,
    MemoryPhaseSpace.smul_Φ, MemoryPhaseSpace.smul_ψ, MemoryPhaseSpace.smul_Ψ,
    MemoryPhaseSpace.smul_θ, MemoryPhaseSpace.smul_q, MemoryPhaseSpace.smul_η,
    Subtype.ext_iff, Submodule.coe_sub, SetLike.val_smul,
    memoryOp_u, memoryOp_v, memoryOp_φ, memoryOp_Φ, memoryOp_ψ,
    memoryOp_Ψ, memoryOp_θ, memoryOp_q, memoryOp_η,
    mem_inv_smul_sub_eq_iff p.hρ.ne', mem_inv_smul_sub_eq_iff p.hρ₁.ne',
    mem_inv_smul_sub_eq_iff p.hρ₂.ne', mem_inv_smul_sub_eq_iff p.hρ₃.ne',
    mem_inv_smul_sub_eq_iff p.hτ.ne']
  refine and_congr Iff.rfl <| and_congr ?_ <| and_congr Iff.rfl <| and_congr ?_ <|
    and_congr Iff.rfl <| and_congr ?_ <| and_congr ?_ <| and_congr ?_ ?_
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · simp only [neg_smul]
    constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel

end Extractors

end DomainAndOperator

/-! ### Dissipativity -/

section Dissipativity

private lemma mem_real_mul_inv_smul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {r : ℝ} (hr : r ≠ 0) (x y : E) :
    (r : ℂ) * ⟪(r⁻¹ : ℂ) • x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr), one_mul]

private lemma mem_re_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm x y, Complex.conj_re]

private lemma mem_ibp_zeroGrad_zeroMean {L : ℝ} (u : H1ZeroGrad L) (v : H1ZeroMeanGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def, ← H1ZeroMeanGrad.val_def,
    ← H1ZeroMeanGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v.toW12.1

private lemma mem_ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

/-- Exact energy dissipation identity for $\mathcal{A}_2$:
$\mathrm{Re}\langle \mathcal{A}_2 U, U\rangle_{\mathcal{H}_2} = -\gamma\|v\|^2 - \sigma\|q\|^2
- \frac{1}{2}\int_0^\infty (-g'(s))\|\eta(s)\|^2\,\mathrm{d}s$. -/
theorem re_inner_memoryOp (p : BridgeParameters) (mk : MemoryKernel p)
    (U : (memoryOp p mk).domain) :
    (⟪memoryOp p mk U, (U : MemoryPhaseSpace p mk)⟫_ℂ).re =
      -p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 -
        p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 -
        (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
  have h1 : (p.ρ : ℂ) * ⟪((memoryOp p mk U).v : L2Interval p.L),
        ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)⟫_ℂ =
      (p.α : ℂ) * ⟪(memDomUxH1 U).deriv, (memDomVH1 U).val⟫_ℂ +
      (p.β : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val,
        ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)⟫_ℂ -
      (p.γ : ℂ) * ⟪((U : MemoryPhaseSpace p mk).v : L2Interval p.L),
        ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)⟫_ℂ := by
    rw [memoryOp_v, mem_real_mul_inv_smul_inner p.hρ.ne', inner_sub_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, memDomVH1_val]
  have h3 : (p.ρ₁ : ℂ) * ⟪((memoryOp p mk U).Φ : L2Interval p.L),
        ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L)⟫_ℂ =
      (p.κ : ℂ) * ⟪(memDomφxH1 U).deriv, (memDomΦH1 U).val⟫_ℂ +
      (p.κ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (memDomΦH1 U).val⟫_ℂ -
      (p.β : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val,
        ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L)⟫_ℂ -
      (p.m : ℂ) * ⟪(memDomθH1 U).deriv, (memDomΦH1 U).val⟫_ℂ := by
    rw [memoryOp_Φ, mem_real_mul_inv_smul_inner p.hρ₁.ne', inner_sub_left, inner_sub_left,
      inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, memDomΦH1_val]
    ring
  have h4 : (p.ρ₂ : ℂ) * ⟪(memoryOp p mk U).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ =
      ⟪W12Complex.deriv (memDomCombinedW12 U), (memDomΨH1 U).val⟫_ℂ -
      (p.κ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
        (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ +
      (p.m : ℂ) * ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ := by
    rw [memoryOp_Ψ, mem_real_mul_inv_smul_inner p.hρ₂.ne', inner_add_left, inner_sub_left,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, memDomΨH1_val]
  have h8 : (p.ρ₃ : ℂ) * ⟪(memoryOp p mk U).θ, (U : MemoryPhaseSpace p mk).θ⟫_ℂ =
      -⟪W12Complex.deriv (memDomQW12 U), (memDomθH1 U).val⟫_ℂ -
      (p.m : ℂ) * ⟪(memDomΦH1 U).deriv, (U : MemoryPhaseSpace p mk).θ⟫_ℂ -
      (p.m : ℂ) * ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).θ⟫_ℂ := by
    rw [memoryOp_θ, mem_real_mul_inv_smul_inner p.hρ₃.ne', inner_sub_left, inner_neg_left,
      inner_smul_left, inner_add_left, Complex.conj_ofReal, memDomθH1_val]
    ring
  have h9 : (p.τ : ℂ) * ⟪(memoryOp p mk U).q, (U : MemoryPhaseSpace p mk).q⟫_ℂ =
      -(p.σ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).q, (U : MemoryPhaseSpace p mk).q⟫_ℂ -
      ⟪(memDomθH1 U).deriv, (U : MemoryPhaseSpace p mk).q⟫_ℂ := by
    rw [memoryOp_q, mem_real_mul_inv_smul_inner p.hτ.ne', neg_smul, inner_sub_left, inner_neg_left,
      inner_smul_left, Complex.conj_ofReal]
    ring
  have h10 : ⟪(memoryOp p mk U).η, (U : MemoryPhaseSpace p mk).η⟫_ℂ =
      ⟪(memDomΨH1 U).deriv,
        (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U : MemoryPhaseSpace p mk).η).deriv⟫_ℂ -
      ⟪memDomEtaDeriv U, (U : MemoryPhaseSpace p mk).η⟫_ℂ := by
    rw [memoryOp_η, inner_sub_left,
      inner_pastHistoryConstCLM_left mk.hg.integrableOn mk.hg.ae_nonneg_Ioi,
      H1ZeroSpace.inner_eq, memDomΨSpace_deriv]
  have heta_re : (⟪memDomEtaDeriv U, (U : MemoryPhaseSpace p mk).η⟫_ℂ).re =
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
    rw [← pastHistoryPrimitive_memDomEtaDeriv U, ← RCLike.re_eq_complex_re]
    exact re_inner_self_pastHistoryPrimitive mk.hg (memDomEtaDeriv U)
  rw [MemoryPhaseSpace.inner_eq, MemoryPhaseSpace.energyInner_def,
    h1, h3, h4, h8, h9, h10, memoryOp_u, memoryOp_φ, memoryOp_ψ,
    mem_ibp_zeroGrad_zeroMean (memDomUxH1 U), mem_ibp_zeroGrad_zeroMean (memDomφxH1 U),
    mem_ibp_zeroGrad_zeroMean (U : MemoryPhaseSpace p mk).ψ,
    mem_ibp_zeroGrad_zeroMean (memDomθH1 U),
    mem_ibp_w12_zeroGrad (memDomCombinedW12 U), mem_ibp_w12_zeroGrad (memDomQW12 U),
    memDomVH1_val, memDomΦH1_val, memDomΨH1_val, memDomθH1_val, memDomUxH1_val, memDomφxH1_val,
    memDomCombinedW12_value, memDomQW12_value]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  have hnv : (⟪((U : MemoryPhaseSpace p mk).v : L2Interval p.L),
      ((U : MemoryPhaseSpace p mk).v : L2Interval p.L)⟫_ℂ).re =
      ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hnq : (⟪(U : MemoryPhaseSpace p mk).q, (U : MemoryPhaseSpace p mk).q⟫_ℂ).re =
      ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hnv, hnq, heta_re,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).u.deriv (memDomVH1 U).deriv,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).φ.val
      ((U : MemoryPhaseSpace p mk).v : L2Interval p.L),
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).u.val
      ((U : MemoryPhaseSpace p mk).v : L2Interval p.L),
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).φ.val
      ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L),
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).u.val
      ((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L),
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).φ.deriv (memDomΦH1 U).deriv,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).ψ.val (memDomΦH1 U).deriv,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).φ.deriv (U : MemoryPhaseSpace p mk).Ψ,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).ψ.val (U : MemoryPhaseSpace p mk).Ψ,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).ψ.deriv (memDomΨH1 U).deriv,
    mem_re_inner_symm
      (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
        (U : MemoryPhaseSpace p mk).η).deriv
      (memDomΨH1 U).deriv,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).θ (memDomΦH1 U).deriv,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).θ (U : MemoryPhaseSpace p mk).Ψ,
    mem_re_inner_symm (U : MemoryPhaseSpace p mk).q (memDomθH1 U).deriv]
  ring

/-- Energy dissipation identity written directly with `mk.g' s`:
$\mathrm{Re}\langle \mathcal{A}_2 U, U\rangle_{\mathcal{H}_2} = -\gamma\|v\|^2 - \sigma\|q\|^2
+ \frac{1}{2}\int_0^\infty g'(s)\|\eta(s)\|^2\,\mathrm{d}s$. -/
theorem re_inner_memoryOp_eq_integral_deriv (p : BridgeParameters) (mk : MemoryKernel p)
    (U : (memoryOp p mk).domain) :
    (⟪memoryOp p mk U, (U : MemoryPhaseSpace p mk)⟫_ℂ).re =
      -p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 -
        p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), mk.g' s * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
  rw [re_inner_memoryOp]
  have hneg : (∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) =
      -(∫ s in Ioi (0 : ℝ), mk.g' s * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) := by
    rw [← integral_neg]
    congr 1; ext s; ring
  rw [hneg]
  ring

/-- Coercive energy dissipation upper bound:
$\mathrm{Re}\langle \mathcal{A}_2 U, U\rangle_{\mathcal{H}_2} \le -\gamma\|v\|^2 - \sigma\|q\|^2
- \frac{\kappa_1}{2}\|\eta\|^2$. -/
theorem re_inner_memoryOp_le (p : BridgeParameters) (mk : MemoryKernel p)
    (U : (memoryOp p mk).domain) :
    (⟪memoryOp p mk U, (U : MemoryPhaseSpace p mk)⟫_ℂ).re ≤
      -p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 -
        p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 -
        (mk.κ₁ / 2) * ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 := by
  rw [re_inner_memoryOp]
  have hle := le_re_inner_self_pastHistoryPrimitive mk.hg (memDomEtaDeriv U)
  rw [re_inner_self_pastHistoryPrimitive mk.hg (memDomEtaDeriv U),
    pastHistoryPrimitive_memDomEtaDeriv U] at hle
  linarith

/-- Nonpositivity of $\mathrm{Re}\langle \mathcal{A}_2 U, U\rangle_{\mathcal{H}_2}$ on
$\mathcal{D}(\mathcal{A}_2)$. -/
theorem re_inner_memoryOp_nonpos (p : BridgeParameters) (mk : MemoryKernel p)
    (U : (memoryOp p mk).domain) :
    (⟪memoryOp p mk U, (U : MemoryPhaseSpace p mk)⟫_ℂ).re ≤ 0 := by
  have hle := re_inner_memoryOp_le p mk U
  have hγ := p.hγ.le
  have hσ := p.hσ.le
  have hκ₁ := mk.hg.decayRate_pos.le
  nlinarith [sq_nonneg ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖,
    sq_nonneg ‖(U : MemoryPhaseSpace p mk).q‖, sq_nonneg ‖(U : MemoryPhaseSpace p mk).η‖]

/-- The real scalar restriction of $\mathcal{A}_2$ is dissipative on $\mathcal{H}_2$. -/
theorem isDissipative_memoryOp (p : BridgeParameters) (mk : MemoryKernel p) :
    TauCeti.Semigroups.IsDissipative ((memoryOp p mk).restrictScalars ℝ) :=
  LinearPMap.isDissipative_restrictScalars_of_re_inner_nonpos (re_inner_memoryOp_nonpos p mk)

end Dissipativity

/-! ### Density of $\mathcal{D}(\mathcal{A}_2)$ in $\mathcal{H}_2$ -/

section Density

/-- The domain $\mathcal{D}(\mathcal{A}_2)$ is dense in the viscoelastic energy phase space
$\mathcal{H}_2$. -/
theorem dense_memoryOp_domain (p : BridgeParameters) (mk : MemoryKernel p) :
    Dense ((memoryOp p mk).domain : Set (MemoryPhaseSpace p mk)) := by
  rw [Metric.dense_iff]
  intro X ε hε
  let Ctot : ℝ := p.ρ + (p.α + 2 * p.β * p.L ^ 2) + p.ρ₁ + p.ρ₂ +
    (mk.bTilde + 2 * p.κ * p.L ^ 2) + (2 * p.κ + 2 * p.β * p.L ^ 2) + p.ρ₃ + p.τ + 1
  have hαβ : 0 ≤ p.α + 2 * p.β * p.L ^ 2 := by
    have := p.hα; have := p.hβ; positivity
  have hbκ : 0 ≤ mk.bTilde + 2 * p.κ * p.L ^ 2 := by
    have := mk.bTilde_pos; have := p.hκ; positivity
  have hκβ : 0 ≤ 2 * p.κ + 2 * p.β * p.L ^ 2 := by
    have := p.hκ; have := p.hβ; positivity
  have hCtot_pos : 0 < Ctot := by
    have := p.hρ; have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hτ
    positivity
  let δ : ℝ := ε / (Real.sqrt Ctot + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ζ, hζ_dist⟩ := Metric.denseRange_iff.mp
    (denseRange_pastHistoryPrimitive mk.hg (H := H1ZeroSpace p)) X.η δ hδ_pos
  let ηTilde : HistorySpace p mk := pastHistoryPrimitive mk.hg ζ
  let Iη : H1ZeroSpace p :=
    pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi ηTilde
  let z0 : H1ZeroGrad p.L := (mk.bTilde : ℂ) • X.ψ + Iη.toGrad
  have hδw_pos : 0 < mk.bTilde * δ := mul_pos mk.bTilde_pos hδ_pos
  obtain ⟨wW, hwW_mem, ⟨wxW, -, hwxW_eq⟩, hwW_dist⟩ :=
    W12Complex.exists_mem_w12ZeroSubmodule_deriv_near p.hL z0.toW12.2 hδw_pos
  let wGrad : H1ZeroGrad p.L := ⟨⟨wW, hwW_mem⟩⟩
  let ψTilde : H1ZeroGrad p.L := (mk.bTilde⁻¹ : ℂ) • (wGrad - Iη.toGrad)
  obtain ⟨uW, huW_mem, huW_ux, huW_dist⟩ :=
    W12Complex.exists_mem_zeroMeanW12Submodule_deriv_near p.hL X.u.toW12.2 hδ_pos
  obtain ⟨φW, hφW_mem, hφW_φx, hφW_dist⟩ :=
    W12Complex.exists_mem_zeroMeanW12Submodule_deriv_near p.hL X.φ.toW12.2 hδ_pos
  obtain ⟨_, ⟨vW, hvW_mem, rfl⟩, hv_ball⟩ := Metric.mem_closure_iff.mp
    (MeasureTheory.zeroMeanW12Submodule_dense_in_zeroMeanL2 p.hL X.v.2) δ hδ_pos
  obtain ⟨_, ⟨ΦW, hΦW_mem, rfl⟩, hΦ_ball⟩ := Metric.mem_closure_iff.mp
    (MeasureTheory.zeroMeanW12Submodule_dense_in_zeroMeanL2 p.hL X.Φ.2) δ hδ_pos
  obtain ⟨_, hΨ_ball, ⟨ΨW, hΨW_mem, rfl⟩⟩ := Metric.dense_iff.mp
    (TauCeti.w12ZeroSubmodule_dense_in_L2 (mu := volume) (Omega := intervalOpen 0 p.L)) X.Ψ δ hδ_pos
  obtain ⟨_, hθ_ball, ⟨θW, hθW_mem, rfl⟩⟩ := Metric.dense_iff.mp
    (TauCeti.w12ZeroSubmodule_dense_in_L2 (mu := volume) (Omega := intervalOpen 0 p.L)) X.θ δ hδ_pos
  obtain ⟨_, hq_ball, ⟨qW, -, rfl⟩⟩ := Metric.dense_iff.mp
    (TauCeti.w12ZeroSubmodule_dense_in_L2 (mu := volume) (Omega := intervalOpen 0 p.L)) X.q δ hδ_pos
  rw [Metric.mem_ball, W12Complex.valueL_apply] at hΨ_ball hθ_ball hq_ball
  let Y : MemoryPhaseSpace p mk :=
    { u := ⟨⟨uW, huW_mem⟩⟩
      v := ⟨W12Complex.value vW, (mem_zeroMeanW12Submodule_iff vW).mp hvW_mem⟩
      φ := ⟨⟨φW, hφW_mem⟩⟩
      Φ := ⟨W12Complex.value ΦW, (mem_zeroMeanW12Submodule_iff ΦW).mp hΦW_mem⟩
      ψ := ψTilde
      Ψ := W12Complex.value ΨW
      θ := W12Complex.value θW
      q := W12Complex.value qW
      η := ηTilde }
  have hbC : (mk.bTilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr mk.bTilde_pos.ne'
  have hY_comb : (mk.bTilde : ℂ) • Y.ψ.deriv + Iη.deriv = W12Complex.value wxW := by
    change (mk.bTilde : ℂ) • ((mk.bTilde⁻¹ : ℂ) • (wGrad - Iη.toGrad)).deriv + Iη.deriv = _
    rw [H1ZeroGrad.deriv_smul, H1ZeroGrad.deriv_sub, smul_smul, mul_inv_cancel₀ hbC,
      one_smul, H1ZeroSpace.deriv_def, sub_add_cancel, H1ZeroGrad.deriv_def]
    exact hwxW_eq.symm
  have hY_dom : Y ∈ (memoryOp p mk).domain :=
    ⟨⟨vW, rfl⟩, ⟨ΦW, rfl⟩, by rwa [H1ZeroMeanGrad.deriv_def], by rwa [H1ZeroMeanGrad.deriv_def],
      ⟨θW, hθW_mem, rfl⟩, ⟨ΨW, hΨW_mem, rfl⟩, ⟨wxW, hY_comb.symm⟩, ⟨qW, rfl⟩, ⟨ζ, rfl⟩⟩
  have hdu : ‖(Y - X).u.deriv‖ ≤ δ := by
    rw [show (Y - X).u.deriv = W12Complex.deriv (uW - X.u.toW12.1) by
      simp [Y, H1ZeroMeanGrad.deriv_def]]
    exact (W12Complex.norm_deriv_le _).trans huW_dist.le
  have hdφ : ‖(Y - X).φ.deriv‖ ≤ δ := by
    rw [show (Y - X).φ.deriv = W12Complex.deriv (φW - X.φ.toW12.1) by
      simp [Y, H1ZeroMeanGrad.deriv_def]]
    exact (W12Complex.norm_deriv_le _).trans hφW_dist.le
  have hdψ : ‖(Y - X).ψ.deriv‖ ≤ δ := by
    have hdiff : (Y - X).ψ.deriv = (mk.bTilde⁻¹ : ℂ) • W12Complex.deriv (wW - z0.toW12.1) := by
      change (ψTilde - X.ψ).deriv = _
      have hz0_der : W12Complex.deriv z0.toW12.1 =
          (mk.bTilde : ℂ) • X.ψ.deriv + Iη.toGrad.deriv := by
        rw [← H1ZeroGrad.deriv_def, H1ZeroGrad.deriv_add, H1ZeroGrad.deriv_smul]
      have hw_der : wGrad.deriv = W12Complex.deriv wW := H1ZeroGrad.deriv_def wGrad
      rw [H1ZeroGrad.deriv_sub, W12Complex.deriv_sub, hz0_der]
      dsimp only [ψTilde]
      rw [H1ZeroGrad.deriv_smul, H1ZeroGrad.deriv_sub, hw_der, smul_sub, smul_sub, smul_add,
        smul_smul, inv_mul_cancel₀ hbC, one_smul]
      abel
    rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg mk.bTilde_pos.le]
    calc mk.bTilde⁻¹ * ‖W12Complex.deriv (wW - z0.toW12.1)‖
        ≤ mk.bTilde⁻¹ * ‖wW - z0.toW12.1‖ :=
          mul_le_mul_of_nonneg_left (W12Complex.norm_deriv_le _) (inv_nonneg.mpr mk.bTilde_pos.le)
      _ ≤ mk.bTilde⁻¹ * (mk.bTilde * δ) :=
          mul_le_mul_of_nonneg_left hwW_dist.le (inv_nonneg.mpr mk.bTilde_pos.le)
      _ = δ := inv_mul_cancel_left₀ mk.bTilde_pos.ne' δ
  have hdv : ‖((Y - X).v : L2Interval p.L)‖ ≤ δ := by
    rw [MemoryPhaseSpace.sub_v, Submodule.coe_sub, ← dist_eq_norm, dist_comm]; exact hv_ball.le
  have hdΦ : ‖((Y - X).Φ : L2Interval p.L)‖ ≤ δ := by
    rw [MemoryPhaseSpace.sub_Φ, Submodule.coe_sub, ← dist_eq_norm, dist_comm]; exact hΦ_ball.le
  have hdΨ : ‖(Y - X).Ψ‖ ≤ δ := by rw [MemoryPhaseSpace.sub_Ψ, ← dist_eq_norm]; exact hΨ_ball.le
  have hdθ : ‖(Y - X).θ‖ ≤ δ := by rw [MemoryPhaseSpace.sub_θ, ← dist_eq_norm]; exact hθ_ball.le
  have hdq : ‖(Y - X).q‖ ≤ δ := by rw [MemoryPhaseSpace.sub_q, ← dist_eq_norm]; exact hq_ball.le
  have hdη : ‖(Y - X).η‖ ≤ δ := by
    rw [MemoryPhaseSpace.sub_η, ← dist_eq_norm, dist_comm]; exact hζ_dist.le
  have hsq_le : ‖Y - X‖ ^ 2 ≤ Ctot * δ ^ 2 := by
    have hc := MemoryPhaseSpace.norm_sq_le_components (Y - X)
    have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdv 2) p.hρ.le
    have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdu 2) hαβ
    have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdΦ 2) p.hρ₁.le
    have m4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdΨ 2) p.hρ₂.le
    have m5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdψ 2) hbκ
    have m6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdφ 2) hκβ
    have m7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdθ 2) p.hρ₃.le
    have m8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdq 2) p.hτ.le
    have m9 := pow_le_pow_left₀ (norm_nonneg _) hdη 2
    dsimp only [Ctot]
    linarith
  have hC_lt : Ctot * δ ^ 2 < ε ^ 2 := by
    have hden_pos : 0 < Real.sqrt Ctot + 1 := by positivity
    have hC_lt' : Ctot < (Real.sqrt Ctot + 1) ^ 2 := by
      have hsq : Ctot = (Real.sqrt Ctot) ^ 2 := (Real.sq_sqrt hCtot_pos.le).symm
      have hnn : 0 ≤ Real.sqrt Ctot := Real.sqrt_nonneg Ctot
      nlinarith
    dsimp only [δ]
    rw [div_pow, ← mul_div_assoc]
    exact (div_lt_iff₀ (sq_pos_of_pos hden_pos)).mpr (by
      have h := mul_lt_mul_of_pos_right hC_lt' (sq_pos_of_pos hε)
      linarith)
  have hlt : ‖Y - X‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le (hsq_le.trans_lt hC_lt)
  refine ⟨Y, ?_, hY_dom⟩
  rwa [Metric.mem_ball, dist_eq_norm]

end Density

end Papers.arxiv_2606_12786

end
