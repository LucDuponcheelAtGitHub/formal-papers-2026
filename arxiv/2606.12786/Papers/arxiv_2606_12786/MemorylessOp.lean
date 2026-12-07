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

public import Papers.arxiv_2606_12786.PhaseSpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

import PaperLib.Analysis.Semigroups.ApproxPointSpectrum

/-!
# Memoryless Suspension Bridge Operator $\mathcal{A}_1$

This module defines the unbounded complex-linear operator
$\mathcal{A}_1 : \mathcal{D}(\mathcal{A}_1) \subset \mathcal{H}_1 \to \mathcal{H}_1$ governing
the memoryless ($\delta = 0$) thermoelastic suspension bridge coupled with Cattaneo heat
conduction (`arXiv:2606.12786`, Section 2):

1. **Operator domain (`memorylessDomain`) and canonical Sobolev extractors**: characterizes
   $\mathcal{D}(\mathcal{A}_1)$ by $v, \Phi \in H_*^1$, $u_x, \varphi_x, \theta, \Psi \in H_0^1$,
   $\psi \in H^2$, $q \in H^1$, and provides canonical complex-linear unique-witness extractors
   `domVH1`, `domΦH1`, `domΨH1`, `domθH1`, `domUxH1`, `domφxH1`, `domψxW12`, `domQW12`.
2. **Operator definition (`memorylessOp`) and imaginary-axis resolvent equations**: defines
   $\mathcal{A}_1$ componentwise, provides component accessor lemmas, and characterizes the
   imaginary-axis resolvent equation $(i\lambda I - \mathcal{A}_1) U = F$ as the exact 8-equation
   coupled system.
3. **Dissipativity (`re_inner_memorylessOp`, `isDissipative_memorylessOp`)**: computes
   $\mathrm{Re}\langle \mathcal{A}_1 U, U\rangle_{\mathcal{H}_1} = -\gamma\|v\|^2
   - \sigma\|q\|^2 \le 0$ via sesquilinear integration by parts.
4. **Domain density (`dense_memorylessOp_domain`)**: proves that $\mathcal{D}(\mathcal{A}_1)$ is
   dense in $\mathcal{H}_1$ using Neumann/Dirichlet $H^2$-density and $H^1$-density in $L^2$.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `eq. (14)` (L194–212): `memorylessDomain`, `memorylessOp`, component accessors.
  - `Lemma 2.5` (L251–267): `re_inner_memorylessOp`, `re_inner_memorylessOp_nonpos`,
    `isDissipative_memorylessOp`.
  - `eq. (47)` (L478–490): `resolvent_imag_eq_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

section DomainAndOperator

private lemma h1ZeroGrad_val_injective {L : ℝ} :
    Function.Injective (H1ZeroGrad.val (L := L)) := fun _ _ h ↦ by
  rw [H1ZeroGrad.val_def, H1ZeroGrad.val_def] at h
  exact H1ZeroGrad.ext (Subtype.ext (W12Complex.ext_value h))

private lemma h1ZeroMeanGrad_val_injective {L : ℝ} :
    Function.Injective (H1ZeroMeanGrad.val (L := L)) := fun _ _ h ↦ by
  rw [H1ZeroMeanGrad.val_def, H1ZeroMeanGrad.val_def] at h
  exact H1ZeroMeanGrad.ext (Subtype.ext (W12Complex.ext_value h))

private lemma mem_w12_zero {L : ℝ} : ∃ w : H1Interval L, W12Complex.value w = (0 : L2Interval L) :=
  ⟨0, by rw [← W12Complex.valueL_apply, map_zero]⟩

private lemma mem_w12Zero_zero {L : ℝ} :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = (0 : L2Interval L) :=
  ⟨0, (w12ZeroSubmodule volume (intervalOpen 0 L)).zero_mem,
    by rw [← W12Complex.valueL_apply, map_zero]⟩

private lemma mem_w12_add {L : ℝ} {f g : L2Interval L}
    (hf : ∃ w : H1Interval L, W12Complex.value w = f)
    (hg : ∃ w : H1Interval L, W12Complex.value w = g) :
    ∃ w : H1Interval L, W12Complex.value w = f + g := by
  rcases hf with ⟨w₁, hw₁⟩; rcases hg with ⟨w₂, hw₂⟩
  exact ⟨w₁ + w₂, by simp only [← W12Complex.valueL_apply, map_add]; rw [W12Complex.valueL_apply,
    W12Complex.valueL_apply, hw₁, hw₂]⟩

private lemma mem_w12Zero_add {L : ℝ} {f g : L2Interval L}
    (hf : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f)
    (hg : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = g) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f + g := by
  rcases hf with ⟨w₁, h₁, hw₁⟩; rcases hg with ⟨w₂, h₂, hw₂⟩
  exact ⟨w₁ + w₂, (w12ZeroSubmodule volume (intervalOpen 0 L)).add_mem h₁ h₂, by
    simp only [← W12Complex.valueL_apply, map_add]; rw [W12Complex.valueL_apply,
      W12Complex.valueL_apply, hw₁, hw₂]⟩

private lemma mem_w12_smul {L : ℝ} (c : ℂ) {f : L2Interval L}
    (hf : ∃ w : H1Interval L, W12Complex.value w = f) :
    ∃ w : H1Interval L, W12Complex.value w = c • f := by
  rcases hf with ⟨w, hw⟩
  exact ⟨c • w, by rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hw]⟩

private lemma mem_w12Zero_smul {L : ℝ} (c : ℂ) {f : L2Interval L}
    (hf : ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = c • f := by
  rcases hf with ⟨w, h, hw⟩
  exact ⟨c • w, (w12ZeroSubmodule volume (intervalOpen 0 L)).smul_mem c h, by
    rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hw]⟩

private def memorylessDomainPred (p : BridgeParameters) (U : MemorylessPhaseSpace p) : Prop :=
  (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
  (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
  (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
  (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
  (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
  (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
  (∃ ψxW : H1Interval p.L, W12Complex.value ψxW = U.ψ.deriv) ∧
  (∃ qW : H1Interval p.L, W12Complex.value qW = U.q)

/-- Domain $\mathcal{D}(\mathcal{A}_1) \subset \mathcal{H}_1$ of the memoryless suspension bridge
operator (`eq. (14)`). -/
def memorylessDomain (p : BridgeParameters) : Submodule ℂ (MemorylessPhaseSpace p) where
  carrier := {U | memorylessDomainPred p U}
  zero_mem' :=
    ⟨mem_w12_zero, mem_w12_zero,
      by simpa only [MemorylessPhaseSpace.zero_u, H1ZeroMeanGrad.deriv_zero] using mem_w12Zero_zero,
      by simpa only [MemorylessPhaseSpace.zero_φ, H1ZeroMeanGrad.deriv_zero] using mem_w12Zero_zero,
      mem_w12Zero_zero, mem_w12Zero_zero,
      by simpa only [MemorylessPhaseSpace.zero_ψ, H1ZeroGrad.deriv_zero] using mem_w12_zero,
      mem_w12_zero⟩
  add_mem' := fun {X Y} hX hY ↦ by
    rcases hX with ⟨hv1, hΦ1, hux1, hφx1, hθ1, hΨ1, hψx1, hq1⟩
    rcases hY with ⟨hv2, hΦ2, hux2, hφx2, hθ2, hΨ2, hψx2, hq2⟩
    exact
      ⟨by simpa only [MemorylessPhaseSpace.add_v, Submodule.coe_add] using mem_w12_add hv1 hv2,
       by simpa only [MemorylessPhaseSpace.add_Φ, Submodule.coe_add] using mem_w12_add hΦ1 hΦ2,
       by simpa only [MemorylessPhaseSpace.add_u, H1ZeroMeanGrad.deriv_add] using
         mem_w12Zero_add hux1 hux2,
       by simpa only [MemorylessPhaseSpace.add_φ, H1ZeroMeanGrad.deriv_add] using
         mem_w12Zero_add hφx1 hφx2,
       by simpa only [MemorylessPhaseSpace.add_θ] using mem_w12Zero_add hθ1 hθ2,
       by simpa only [MemorylessPhaseSpace.add_Ψ] using mem_w12Zero_add hΨ1 hΨ2,
       by simpa only [MemorylessPhaseSpace.add_ψ, H1ZeroGrad.deriv_add] using
         mem_w12_add hψx1 hψx2,
       by simpa only [MemorylessPhaseSpace.add_q] using mem_w12_add hq1 hq2⟩
  smul_mem' := fun c {X} hX ↦ by
    rcases hX with ⟨hv, hΦ, hux, hφx, hθ, hΨ, hψx, hq⟩
    exact
      ⟨by simpa only [MemorylessPhaseSpace.smul_v, SetLike.val_smul] using mem_w12_smul c hv,
       by simpa only [MemorylessPhaseSpace.smul_Φ, SetLike.val_smul] using mem_w12_smul c hΦ,
       by simpa only [MemorylessPhaseSpace.smul_u, H1ZeroMeanGrad.deriv_smul] using
         mem_w12Zero_smul c hux,
       by simpa only [MemorylessPhaseSpace.smul_φ, H1ZeroMeanGrad.deriv_smul] using
         mem_w12Zero_smul c hφx,
       by simpa only [MemorylessPhaseSpace.smul_θ] using mem_w12Zero_smul c hθ,
       by simpa only [MemorylessPhaseSpace.smul_Ψ] using mem_w12Zero_smul c hΨ,
       by simpa only [MemorylessPhaseSpace.smul_ψ, H1ZeroGrad.deriv_smul] using
         mem_w12_smul c hψx,
       by simpa only [MemorylessPhaseSpace.smul_q] using mem_w12_smul c hq⟩

/-- Characterization of membership in `memorylessDomain p`. -/
theorem mem_memorylessDomain_iff (p : BridgeParameters) (U : MemorylessPhaseSpace p) :
    U ∈ memorylessDomain p ↔
      (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
      (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
      (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
      (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
      (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
      (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
      (∃ ψxW : H1Interval p.L, W12Complex.value ψxW = U.ψ.deriv) ∧
      (∃ qW : H1Interval p.L, W12Complex.value qW = U.q) := by rfl

private def liftH1ZeroMeanGrad {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L) (hmem : ∀ x, f x ∈ zeroMeanL2Submodule 0 L)
    (hw : ∀ x, ∃ w : H1Interval L, W12Complex.value w = f x) : M →ₗ[ℂ] H1ZeroMeanGrad L where
  toFun x := ⟨⟨(hw x).choose, by
    rw [mem_zeroMeanW12Submodule_iff, (hw x).choose_spec]
    exact (mem_zeroMeanL2Submodule_iff _).mp (hmem x)⟩⟩
  map_add' x y := h1ZeroMeanGrad_val_injective (by
    rw [H1ZeroMeanGrad.val_add, H1ZeroMeanGrad.val_def, H1ZeroMeanGrad.val_def,
      H1ZeroMeanGrad.val_def, (hw (x + y)).choose_spec, (hw x).choose_spec,
      (hw y).choose_spec, map_add])
  map_smul' c x := h1ZeroMeanGrad_val_injective (by
    rw [RingHom.id_apply, H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_def,
      H1ZeroMeanGrad.val_def, (hw (c • x)).choose_spec, (hw x).choose_spec, map_smul])

private def liftH1ZeroGrad {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L)
    (hw : ∀ x, ∃ w ∈ w12ZeroSubmodule volume (intervalOpen 0 L), W12Complex.value w = f x) :
    M →ₗ[ℂ] H1ZeroGrad L where
  toFun x := ⟨⟨(hw x).choose, (hw x).choose_spec.1⟩⟩
  map_add' x y := h1ZeroGrad_val_injective (by
    rw [H1ZeroGrad.val_add, H1ZeroGrad.val_def, H1ZeroGrad.val_def, H1ZeroGrad.val_def,
      (hw (x + y)).choose_spec.2, (hw x).choose_spec.2, (hw y).choose_spec.2, map_add])
  map_smul' c x := h1ZeroGrad_val_injective (by
    rw [RingHom.id_apply, H1ZeroGrad.val_smul, H1ZeroGrad.val_def, H1ZeroGrad.val_def,
      (hw (c • x)).choose_spec.2, (hw x).choose_spec.2, map_smul])

private def liftH1Interval {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℝ}
    (f : M →ₗ[ℂ] L2Interval L)
    (hw : ∀ x, ∃ w : H1Interval L, W12Complex.value w = f x) : M →ₗ[ℂ] H1Interval L where
  toFun x := (hw x).choose
  map_add' x y := W12Complex.ext_value (by
    have hR : W12Complex.value ((hw x).choose + (hw y).choose) = f x + f y := by
      rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply,
        (hw x).choose_spec, (hw y).choose_spec]
    exact ((hw (x + y)).choose_spec.trans (map_add f x y)).trans hR.symm)
  map_smul' c x := W12Complex.ext_value (by
    have hR : W12Complex.value (c • (hw x).choose) = c • f x := by
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, (hw x).choose_spec]
    exact ((hw (c • x)).choose_spec.trans (map_smul f c x)).trans hR.symm)

private def rawDomVH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroMeanGrad p.L :=
  liftH1ZeroMeanGrad ⟨⟨fun U ↦ ((U : MemorylessPhaseSpace p).v : L2Interval p.L), fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ (fun U ↦ (U : MemorylessPhaseSpace p).v.2) (fun U ↦ U.2.1)

private def rawDomΦH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroMeanGrad p.L :=
  liftH1ZeroMeanGrad ⟨⟨fun U ↦ ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L), fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ (fun U ↦ (U : MemorylessPhaseSpace p).Φ.2) (fun U ↦ U.2.2.1)

private def rawDomUxH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroGrad p.L :=
  liftH1ZeroGrad ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).u.deriv, fun _ _ ↦
    H1ZeroMeanGrad.deriv_add _ _⟩, fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _⟩ (fun U ↦ U.2.2.2.1)

private def rawDomφxH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroGrad p.L :=
  liftH1ZeroGrad ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).φ.deriv, fun _ _ ↦
    H1ZeroMeanGrad.deriv_add _ _⟩, fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _⟩ (fun U ↦ U.2.2.2.2.1)

private def rawDomθH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroGrad p.L :=
  liftH1ZeroGrad ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).θ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun U ↦ U.2.2.2.2.2.1)

private def rawDomΨH1 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1ZeroGrad p.L :=
  liftH1ZeroGrad ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).Ψ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun U ↦ U.2.2.2.2.2.2.1)

private def rawDomψxW12 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1Interval p.L :=
  liftH1Interval ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).ψ.deriv,
    fun _ _ ↦ H1ZeroGrad.deriv_add _ _⟩, fun _ _ ↦ H1ZeroGrad.deriv_smul _ _⟩
    (fun U ↦ U.2.2.2.2.2.2.2.1)

private def rawDomQW12 (p : BridgeParameters) : memorylessDomain p →ₗ[ℂ] H1Interval p.L :=
  liftH1Interval ⟨⟨fun U ↦ (U : MemorylessPhaseSpace p).q, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun U ↦ U.2.2.2.2.2.2.2.2)

private lemma h1ZeroGrad_deriv_mem_zeroMean {L : ℝ} (u : H1ZeroGrad L) :
    u.deriv ∈ zeroMeanL2Submodule 0 L := by
  rw [H1ZeroGrad.deriv_def]
  exact W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule u.toW12.2

private lemma h1ZeroMeanGrad_val_mem_zeroMean {L : ℝ} (u : H1ZeroMeanGrad L) :
    u.val ∈ zeroMeanL2Submodule 0 L := by
  rw [← H1ZeroMeanGrad.valZeroMean_coe]
  exact u.valZeroMean.2

private lemma memorylessOp_v_mem {p : BridgeParameters} (U : memorylessDomain p) :
    (p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (rawDomUxH1 p U).deriv +
      (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
      (p.γ : ℂ) • ((U : MemorylessPhaseSpace p).v : L2Interval p.L)) ∈
      zeroMeanL2Submodule 0 p.L := by
  let S := zeroMeanL2Submodule 0 p.L
  exact S.smul_mem _ (S.sub_mem (S.add_mem (S.smul_mem _ (h1ZeroGrad_deriv_mem_zeroMean _))
    (S.smul_mem _ (S.sub_mem (h1ZeroMeanGrad_val_mem_zeroMean _)
      (h1ZeroMeanGrad_val_mem_zeroMean _))))
    (S.smul_mem _ (U : MemorylessPhaseSpace p).v.2))

private lemma memorylessOp_Φ_mem {p : BridgeParameters} (U : memorylessDomain p) :
    (p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((rawDomφxH1 p U).deriv + (U : MemorylessPhaseSpace p).ψ.deriv) -
      (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
      (p.m : ℂ) • (rawDomθH1 p U).deriv) ∈
      zeroMeanL2Submodule 0 p.L := by
  let S := zeroMeanL2Submodule 0 p.L
  exact S.smul_mem _ (S.sub_mem (S.sub_mem (S.smul_mem _
    (S.add_mem (h1ZeroGrad_deriv_mem_zeroMean _) (h1ZeroGrad_deriv_mem_zeroMean _)))
    (S.smul_mem _ (S.sub_mem (h1ZeroMeanGrad_val_mem_zeroMean _)
      (h1ZeroMeanGrad_val_mem_zeroMean _))))
    (S.smul_mem _ (h1ZeroGrad_deriv_mem_zeroMean _)))

/-- The unbounded complex-linear operator $\mathcal{A}_1 : \mathcal{D}(\mathcal{A}_1) \subset
\mathcal{H}_1 \to \mathcal{H}_1$ for the memoryless thermoelastic suspension bridge system
(`eq. (14)`). -/
def memorylessOp (p : BridgeParameters) :
    MemorylessPhaseSpace p →ₗ.[ℂ] MemorylessPhaseSpace p where
  domain := memorylessDomain p
  toFun :=
    { toFun := fun U ↦
        { u := rawDomVH1 p U
          v := ⟨(p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (rawDomUxH1 p U).deriv +
            (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
            (p.γ : ℂ) • ((U : MemorylessPhaseSpace p).v : L2Interval p.L)),
            memorylessOp_v_mem U⟩
          φ := rawDomΦH1 p U
          Φ := ⟨(p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((rawDomφxH1 p U).deriv +
            (U : MemorylessPhaseSpace p).ψ.deriv) -
            (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
            (p.m : ℂ) • (rawDomθH1 p U).deriv),
            memorylessOp_Φ_mem U⟩
          ψ := rawDomΨH1 p U
          Ψ := (p.ρ₂⁻¹ : ℂ) • ((p.b : ℂ) • W12Complex.deriv (rawDomψxW12 p U) -
            (p.κ : ℂ) • ((U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val)
            + (p.m : ℂ) • (U : MemorylessPhaseSpace p).θ)
          θ := (p.ρ₃⁻¹ : ℂ) • (-W12Complex.deriv (rawDomQW12 p U) -
            (p.m : ℂ) • ((rawDomΦH1 p U).deriv + (U : MemorylessPhaseSpace p).Ψ))
          q := (p.τ⁻¹ : ℂ) • (-(p.σ : ℂ) • (U : MemorylessPhaseSpace p).q - (rawDomθH1 p U).deriv) }
      map_add' := fun X Y ↦ by
        apply MemorylessPhaseSpace.ext
        · exact map_add (rawDomVH1 p) X Y
        · apply Subtype.ext
          change (p.ρ⁻¹ : ℂ) • _ = (p.ρ⁻¹ : ℂ) • _ + (p.ρ⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemorylessPhaseSpace.add_φ,
            MemorylessPhaseSpace.add_u, MemorylessPhaseSpace.add_v, H1ZeroGrad.deriv_add,
            H1ZeroMeanGrad.val_add, smul_add, smul_sub]
          abel
        · exact map_add (rawDomΦH1 p) X Y
        · apply Subtype.ext
          change (p.ρ₁⁻¹ : ℂ) • _ = (p.ρ₁⁻¹ : ℂ) • _ + (p.ρ₁⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemorylessPhaseSpace.add_ψ,
            MemorylessPhaseSpace.add_φ, MemorylessPhaseSpace.add_u, H1ZeroGrad.deriv_add,
            H1ZeroMeanGrad.val_add, smul_add, smul_sub]
          abel
        · exact map_add (rawDomΨH1 p) X Y
        · change (p.ρ₂⁻¹ : ℂ) • _ = (p.ρ₂⁻¹ : ℂ) • _ + (p.ρ₂⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemorylessPhaseSpace.add_φ,
            MemorylessPhaseSpace.add_ψ, MemorylessPhaseSpace.add_θ, W12Complex.deriv_add,
            H1ZeroMeanGrad.deriv_add, H1ZeroGrad.val_add, smul_add, smul_sub]
          abel
        · change (p.ρ₃⁻¹ : ℂ) • _ = (p.ρ₃⁻¹ : ℂ) • _ + (p.ρ₃⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemorylessPhaseSpace.add_Ψ, W12Complex.deriv_add,
            H1ZeroMeanGrad.deriv_add, neg_add, smul_add, smul_sub]
          abel
        · change (p.τ⁻¹ : ℂ) • _ = (p.τ⁻¹ : ℂ) • _ + (p.τ⁻¹ : ℂ) • _
          simp only [map_add, Submodule.coe_add, MemorylessPhaseSpace.add_q, H1ZeroGrad.deriv_add,
            smul_add, smul_sub]
          abel
      map_smul' := fun c X ↦ by
        apply MemorylessPhaseSpace.ext
        · exact map_smul (rawDomVH1 p) c X
        · apply Subtype.ext
          change (p.ρ⁻¹ : ℂ) • _ = c • ((p.ρ⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemorylessPhaseSpace.smul_φ,
            MemorylessPhaseSpace.smul_u, MemorylessPhaseSpace.smul_v, H1ZeroGrad.deriv_smul,
            H1ZeroMeanGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · exact map_smul (rawDomΦH1 p) c X
        · apply Subtype.ext
          change (p.ρ₁⁻¹ : ℂ) • _ = c • ((p.ρ₁⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemorylessPhaseSpace.smul_ψ,
            MemorylessPhaseSpace.smul_φ, MemorylessPhaseSpace.smul_u, H1ZeroGrad.deriv_smul,
            H1ZeroMeanGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · exact map_smul (rawDomΨH1 p) c X
        · change (p.ρ₂⁻¹ : ℂ) • _ = c • ((p.ρ₂⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemorylessPhaseSpace.smul_φ,
            MemorylessPhaseSpace.smul_ψ, MemorylessPhaseSpace.smul_θ, W12Complex.deriv_smul,
            H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.val_smul, smul_add, smul_sub, smul_comm c]
        · change (p.ρ₃⁻¹ : ℂ) • _ = c • ((p.ρ₃⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemorylessPhaseSpace.smul_Ψ, W12Complex.deriv_smul,
            H1ZeroMeanGrad.deriv_smul, smul_add, smul_sub, smul_neg, smul_comm c]
        · change (p.τ⁻¹ : ℂ) • _ = c • ((p.τ⁻¹ : ℂ) • _)
          simp only [map_smul, SetLike.val_smul, MemorylessPhaseSpace.smul_q, H1ZeroGrad.deriv_smul,
            smul_sub, smul_comm c] }

/-- The domain of `memorylessOp p` equals `memorylessDomain p`. -/
@[simp]
theorem memorylessOp_domain (p : BridgeParameters) :
    (memorylessOp p).domain = memorylessDomain p := by rfl

/-- Membership characterization for `(memorylessOp p).domain`. -/
theorem mem_memorylessOp_domain_iff (p : BridgeParameters) (U : MemorylessPhaseSpace p) :
    U ∈ (memorylessOp p).domain ↔
      (∃ vW : H1Interval p.L, W12Complex.value vW = (U.v : L2Interval p.L)) ∧
      (∃ ΦW : H1Interval p.L, W12Complex.value ΦW = (U.Φ : L2Interval p.L)) ∧
      (∃ uxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value uxW = U.u.deriv) ∧
      (∃ φxW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value φxW = U.φ.deriv) ∧
      (∃ θW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value θW = U.θ) ∧
      (∃ ΨW ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L), W12Complex.value ΨW = U.Ψ) ∧
      (∃ ψxW : H1Interval p.L, W12Complex.value ψxW = U.ψ.deriv) ∧
      (∃ qW : H1Interval p.L, W12Complex.value qW = U.q) := by rfl

/-! ### Canonical Domain Sobolev Extractors -/

section Extractors

variable {p : BridgeParameters}

/-- Canonical $H_*^1$ witness map for the cable velocity component $v$ of `U ∈ D(A₁)`. -/
def domVH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroMeanGrad p.L := rawDomVH1 p

/-- Canonical $H_*^1$ witness map for the deck velocity component $\Phi$ of `U ∈ D(A₁)`. -/
def domΦH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroMeanGrad p.L := rawDomΦH1 p

/-- Canonical $H_0^1$ witness map for the angular velocity component $\Psi$ of `U ∈ D(A₁)`. -/
def domΨH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroGrad p.L := rawDomΨH1 p

/-- Canonical $H_0^1$ witness map for the temperature component $\theta$ of `U ∈ D(A₁)`. -/
def domθH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroGrad p.L := rawDomθH1 p

/-- Canonical $H_0^1$ witness map for the cable slope $u_x$ of `U ∈ D(A₁)`, with weak derivative
$u_{xx}$. -/
def domUxH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroGrad p.L := rawDomUxH1 p

/-- Canonical $H_0^1$ witness map for the deck slope $\varphi_x$ of `U ∈ D(A₁)`, with weak
derivative $\varphi_{xx}$. -/
def domφxH1 : (memorylessOp p).domain →ₗ[ℂ] H1ZeroGrad p.L := rawDomφxH1 p

/-- Canonical $H^1$ witness map for the rotation derivative $\psi_x$ of `U ∈ D(A₁)`, with weak
derivative $\psi_{xx}$. -/
def domψxW12 : (memorylessOp p).domain →ₗ[ℂ] H1Interval p.L := rawDomψxW12 p

/-- Canonical $H^1$ witness map for the heat flux $q$ of `U ∈ D(A₁)`, with weak derivative
$q_x$. -/
def domQW12 : (memorylessOp p).domain →ₗ[ℂ] H1Interval p.L := rawDomQW12 p

@[simp] theorem domVH1_val (U : (memorylessOp p).domain) :
    (domVH1 U).val = ((U : MemorylessPhaseSpace p).v : L2Interval p.L) := by
  rw [H1ZeroMeanGrad.val_def]; exact U.2.1.choose_spec
@[simp] theorem domVH1_valZeroMean (U : (memorylessOp p).domain) :
    (domVH1 U).valZeroMean = (U : MemorylessPhaseSpace p).v :=
  Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, domVH1_val])
@[simp] theorem domΦH1_val (U : (memorylessOp p).domain) :
    (domΦH1 U).val = ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L) := by
  rw [H1ZeroMeanGrad.val_def]; exact U.2.2.1.choose_spec
@[simp] theorem domΦH1_valZeroMean (U : (memorylessOp p).domain) :
    (domΦH1 U).valZeroMean = (U : MemorylessPhaseSpace p).Φ :=
  Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, domΦH1_val])
@[simp] theorem domΨH1_val (U : (memorylessOp p).domain) :
    (domΨH1 U).val = (U : MemorylessPhaseSpace p).Ψ := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.2.2.1.choose_spec.2
@[simp] theorem domθH1_val (U : (memorylessOp p).domain) :
    (domθH1 U).val = (U : MemorylessPhaseSpace p).θ := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.2.1.choose_spec.2
@[simp] theorem domUxH1_val (U : (memorylessOp p).domain) :
    (domUxH1 U).val = (U : MemorylessPhaseSpace p).u.deriv := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.1.choose_spec.2
@[simp] theorem domφxH1_val (U : (memorylessOp p).domain) :
    (domφxH1 U).val = (U : MemorylessPhaseSpace p).φ.deriv := by
  rw [H1ZeroGrad.val_def]; exact U.2.2.2.2.1.choose_spec.2
@[simp] theorem domψxW12_value (U : (memorylessOp p).domain) :
    W12Complex.value (domψxW12 U) = (U : MemorylessPhaseSpace p).ψ.deriv :=
  U.2.2.2.2.2.2.2.1.choose_spec
@[simp] theorem domQW12_value (U : (memorylessOp p).domain) :
    W12Complex.value (domQW12 U) = (U : MemorylessPhaseSpace p).q :=
  U.2.2.2.2.2.2.2.2.choose_spec

theorem domVH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroMeanGrad p.L}
    (hw : w.val = ((U : MemorylessPhaseSpace p).v : L2Interval p.L)) : domVH1 U = w :=
  h1ZeroMeanGrad_val_injective ((domVH1_val U).trans hw.symm)
theorem domΦH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroMeanGrad p.L}
    (hw : w.val = ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)) : domΦH1 U = w :=
  h1ZeroMeanGrad_val_injective ((domΦH1_val U).trans hw.symm)
theorem domΨH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemorylessPhaseSpace p).Ψ) : domΨH1 U = w :=
  h1ZeroGrad_val_injective ((domΨH1_val U).trans hw.symm)
theorem domθH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemorylessPhaseSpace p).θ) : domθH1 U = w :=
  h1ZeroGrad_val_injective ((domθH1_val U).trans hw.symm)
theorem domUxH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemorylessPhaseSpace p).u.deriv) : domUxH1 U = w :=
  h1ZeroGrad_val_injective ((domUxH1_val U).trans hw.symm)
theorem domφxH1_eq_of_val_eq {U : (memorylessOp p).domain} {w : H1ZeroGrad p.L}
    (hw : w.val = (U : MemorylessPhaseSpace p).φ.deriv) : domφxH1 U = w :=
  h1ZeroGrad_val_injective ((domφxH1_val U).trans hw.symm)
theorem domψxW12_eq_of_value_eq {U : (memorylessOp p).domain} {w : H1Interval p.L}
    (hw : W12Complex.value w = (U : MemorylessPhaseSpace p).ψ.deriv) : domψxW12 U = w :=
  W12Complex.ext_value ((domψxW12_value U).trans hw.symm)
theorem domQW12_eq_of_value_eq {U : (memorylessOp p).domain} {w : H1Interval p.L}
    (hw : W12Complex.value w = (U : MemorylessPhaseSpace p).q) : domQW12 U = w :=
  W12Complex.ext_value ((domQW12_value U).trans hw.symm)

/-! ### Component Formulas and Imaginary-Axis Resolvent System -/

/-- First component of $\mathcal{A}_1 U$: $(\mathcal{A}_1 U)_u = v$. -/
theorem memorylessOp_u (U : (memorylessOp p).domain) :
    (memorylessOp p U).u = domVH1 U := by rfl

/-- Second component of $\mathcal{A}_1 U$:
$(\mathcal{A}_1 U)_v = \rho^{-1}(\alpha u_{xx} + \beta(\varphi - u) - \gamma v)$. -/
theorem memorylessOp_v (U : (memorylessOp p).domain) :
    ((memorylessOp p U).v : L2Interval p.L) =
      (p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • (domUxH1 U).deriv +
        (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
        (p.γ : ℂ) • ((U : MemorylessPhaseSpace p).v : L2Interval p.L)) := by rfl

/-- Third component of $\mathcal{A}_1 U$: $(\mathcal{A}_1 U)_\varphi = \Phi$. -/
theorem memorylessOp_φ (U : (memorylessOp p).domain) :
    (memorylessOp p U).φ = domΦH1 U := by rfl

/-- Fourth component of $\mathcal{A}_1 U$:
$(\mathcal{A}_1 U)_\Phi = \rho_1^{-1}(\kappa(\varphi_{xx} + \psi_x) - \beta(\varphi - u)
- m\theta_x)$. -/
theorem memorylessOp_Φ (U : (memorylessOp p).domain) :
    ((memorylessOp p U).Φ : L2Interval p.L) =
      (p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • ((domφxH1 U).deriv + (U : MemorylessPhaseSpace p).ψ.deriv) -
        (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) -
        (p.m : ℂ) • (domθH1 U).deriv) := by rfl

/-- Fifth component of $\mathcal{A}_1 U$: $(\mathcal{A}_1 U)_\psi = \Psi$. -/
theorem memorylessOp_ψ (U : (memorylessOp p).domain) :
    (memorylessOp p U).ψ = domΨH1 U := by rfl

/-- Sixth component of $\mathcal{A}_1 U$:
$(\mathcal{A}_1 U)_\Psi = \rho_2^{-1}(b\psi_{xx} - \kappa(\varphi_x + \psi) + m\theta)$. -/
theorem memorylessOp_Ψ (U : (memorylessOp p).domain) :
    (memorylessOp p U).Ψ =
      (p.ρ₂⁻¹ : ℂ) • ((p.b : ℂ) • W12Complex.deriv (domψxW12 U) -
        (p.κ : ℂ) • ((U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val) +
        (p.m : ℂ) • (U : MemorylessPhaseSpace p).θ) := by rfl

/-- Seventh component of $\mathcal{A}_1 U$:
$(\mathcal{A}_1 U)_\theta = \rho_3^{-1}(-q_x - m(\Phi_x + \Psi))$. -/
theorem memorylessOp_θ (U : (memorylessOp p).domain) :
    (memorylessOp p U).θ =
      (p.ρ₃⁻¹ : ℂ) • (-W12Complex.deriv (domQW12 U) -
        (p.m : ℂ) • ((domΦH1 U).deriv + (U : MemorylessPhaseSpace p).Ψ)) := by rfl

/-- Eighth component of $\mathcal{A}_1 U$:
$(\mathcal{A}_1 U)_q = \tau^{-1}(-\sigma q - \theta_x)$. -/
theorem memorylessOp_q (U : (memorylessOp p).domain) :
    (memorylessOp p U).q =
      (p.τ⁻¹ : ℂ) • (-(p.σ : ℂ) • (U : MemorylessPhaseSpace p).q - (domθH1 U).deriv) := by rfl

private lemma inv_smul_sub_eq_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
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
$(i\lambda I - \mathcal{A}_1) U = F$ and the eight coupled component equations
(`eq. (47)`). -/
theorem resolvent_imag_eq_iff (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p) :
    ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F ↔
      (((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p).u - domVH1 U = F.u) ∧
      (((lam : ℂ) * Complex.I * (p.ρ : ℂ)) • ((U : MemorylessPhaseSpace p).v : L2Interval p.L) -
        (p.α : ℂ) • (domUxH1 U).deriv -
        (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) +
        (p.γ : ℂ) • ((U : MemorylessPhaseSpace p).v : L2Interval p.L) =
          (p.ρ : ℂ) • (F.v : L2Interval p.L)) ∧
      (((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p).φ - domΦH1 U = F.φ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L) -
        (p.κ : ℂ) • ((domφxH1 U).deriv + (U : MemorylessPhaseSpace p).ψ.deriv) +
        (p.β : ℂ) • ((U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val) +
        (p.m : ℂ) • (domθH1 U).deriv = (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L)) ∧
      (((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p).ψ - domΨH1 U = F.ψ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) • (U : MemorylessPhaseSpace p).Ψ -
        (p.b : ℂ) • W12Complex.deriv (domψxW12 U) +
        (p.κ : ℂ) • ((U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val) -
        (p.m : ℂ) • (U : MemorylessPhaseSpace p).θ = (p.ρ₂ : ℂ) • F.Ψ) ∧
      (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • (U : MemorylessPhaseSpace p).θ +
        W12Complex.deriv (domQW12 U) +
        (p.m : ℂ) • ((domΦH1 U).deriv + (U : MemorylessPhaseSpace p).Ψ) = (p.ρ₃ : ℂ) • F.θ) ∧
      (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • (U : MemorylessPhaseSpace p).q +
        (p.σ : ℂ) • (U : MemorylessPhaseSpace p).q + (domθH1 U).deriv = (p.τ : ℂ) • F.q) := by
  rw [MemorylessPhaseSpace.ext_iff]
  simp only [MemorylessPhaseSpace.sub_u, MemorylessPhaseSpace.sub_v, MemorylessPhaseSpace.sub_φ,
    MemorylessPhaseSpace.sub_Φ, MemorylessPhaseSpace.sub_ψ, MemorylessPhaseSpace.sub_Ψ,
    MemorylessPhaseSpace.sub_θ, MemorylessPhaseSpace.sub_q, MemorylessPhaseSpace.smul_u,
    MemorylessPhaseSpace.smul_v, MemorylessPhaseSpace.smul_φ, MemorylessPhaseSpace.smul_Φ,
    MemorylessPhaseSpace.smul_ψ, MemorylessPhaseSpace.smul_Ψ, MemorylessPhaseSpace.smul_θ,
    MemorylessPhaseSpace.smul_q, Subtype.ext_iff, Submodule.coe_sub, SetLike.val_smul,
    memorylessOp_u, memorylessOp_v, memorylessOp_φ, memorylessOp_Φ, memorylessOp_ψ,
    memorylessOp_Ψ, memorylessOp_θ, memorylessOp_q,
    inv_smul_sub_eq_iff p.hρ.ne', inv_smul_sub_eq_iff p.hρ₁.ne', inv_smul_sub_eq_iff p.hρ₂.ne',
    inv_smul_sub_eq_iff p.hρ₃.ne', inv_smul_sub_eq_iff p.hτ.ne']
  refine and_congr Iff.rfl <| and_congr ?_ <| and_congr Iff.rfl <| and_congr ?_ <|
    and_congr Iff.rfl <| and_congr ?_ <| and_congr ?_ ?_
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · constructor <;> intro h <;> rw [← h] <;> abel
  · simp only [neg_smul]
    constructor <;> intro h <;> rw [← h] <;> abel

end Extractors

end DomainAndOperator

/-! ### Dissipativity -/

section Dissipativity

private lemma real_mul_inv_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : r ≠ 0) (x y : E) :
    (r : ℂ) * ⟪(r⁻¹ : ℂ) • x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr), one_mul]

private lemma re_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm x y, Complex.conj_re]

private lemma ibp_zeroGrad_zeroMean {L : ℝ} (u : H1ZeroGrad L) (v : H1ZeroMeanGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def, ← H1ZeroMeanGrad.val_def,
    ← H1ZeroMeanGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v.toW12.1

private lemma ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

/-- Exact energy dissipation identity for $\mathcal{A}_1$:
$\mathrm{Re}\langle \mathcal{A}_1 U, U\rangle_{\mathcal{H}_1} = -\gamma\|v\|^2
- \sigma\|q\|^2$. -/
theorem re_inner_memorylessOp (p : BridgeParameters) (U : (memorylessOp p).domain) :
    (⟪memorylessOp p U, (U : MemorylessPhaseSpace p)⟫_ℂ).re =
      -p.γ * ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ ^ 2 -
        p.σ * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 := by
  have h1 : (p.ρ : ℂ) * ⟪((memorylessOp p U).v : L2Interval p.L),
        ((U : MemorylessPhaseSpace p).v : L2Interval p.L)⟫_ℂ =
      (p.α : ℂ) * ⟪(domUxH1 U).deriv, (domVH1 U).val⟫_ℂ +
      (p.β : ℂ) * ⟪(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val,
        ((U : MemorylessPhaseSpace p).v : L2Interval p.L)⟫_ℂ -
      (p.γ : ℂ) * ⟪((U : MemorylessPhaseSpace p).v : L2Interval p.L),
        ((U : MemorylessPhaseSpace p).v : L2Interval p.L)⟫_ℂ := by
    rw [memorylessOp_v, real_mul_inv_smul_inner p.hρ.ne', inner_sub_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, domVH1_val]
  have h3 : (p.ρ₁ : ℂ) * ⟪((memorylessOp p U).Φ : L2Interval p.L),
        ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)⟫_ℂ =
      (p.κ : ℂ) * ⟪(domφxH1 U).deriv, (domΦH1 U).val⟫_ℂ +
      (p.κ : ℂ) * ⟪(U : MemorylessPhaseSpace p).ψ.deriv, (domΦH1 U).val⟫_ℂ -
      (p.β : ℂ) * ⟪(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val,
        ((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)⟫_ℂ -
      (p.m : ℂ) * ⟪(domθH1 U).deriv, (domΦH1 U).val⟫_ℂ := by
    rw [memorylessOp_Φ, real_mul_inv_smul_inner p.hρ₁.ne', inner_sub_left, inner_sub_left,
      inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, domΦH1_val]
    ring
  have h4 : (p.ρ₂ : ℂ) * ⟪(memorylessOp p U).Ψ, (U : MemorylessPhaseSpace p).Ψ⟫_ℂ =
      (p.b : ℂ) * ⟪W12Complex.deriv (domψxW12 U), (domΨH1 U).val⟫_ℂ -
      (p.κ : ℂ) * ⟪(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val,
        (U : MemorylessPhaseSpace p).Ψ⟫_ℂ +
      (p.m : ℂ) * ⟪(U : MemorylessPhaseSpace p).θ, (U : MemorylessPhaseSpace p).Ψ⟫_ℂ := by
    rw [memorylessOp_Ψ, real_mul_inv_smul_inner p.hρ₂.ne', inner_add_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, domΨH1_val]
  have h8 : (p.ρ₃ : ℂ) * ⟪(memorylessOp p U).θ, (U : MemorylessPhaseSpace p).θ⟫_ℂ =
      -⟪W12Complex.deriv (domQW12 U), (domθH1 U).val⟫_ℂ -
      (p.m : ℂ) * ⟪(domΦH1 U).deriv, (U : MemorylessPhaseSpace p).θ⟫_ℂ -
      (p.m : ℂ) * ⟪(U : MemorylessPhaseSpace p).Ψ, (U : MemorylessPhaseSpace p).θ⟫_ℂ := by
    rw [memorylessOp_θ, real_mul_inv_smul_inner p.hρ₃.ne', inner_sub_left, inner_neg_left,
      inner_smul_left, inner_add_left, Complex.conj_ofReal, domθH1_val]
    ring
  have h9 : (p.τ : ℂ) * ⟪(memorylessOp p U).q, (U : MemorylessPhaseSpace p).q⟫_ℂ =
      -(p.σ : ℂ) * ⟪(U : MemorylessPhaseSpace p).q, (U : MemorylessPhaseSpace p).q⟫_ℂ -
      ⟪(domθH1 U).deriv, (U : MemorylessPhaseSpace p).q⟫_ℂ := by
    rw [memorylessOp_q, real_mul_inv_smul_inner p.hτ.ne', neg_smul, inner_sub_left, inner_neg_left,
      inner_smul_left, Complex.conj_ofReal]
    ring
  rw [MemorylessPhaseSpace.inner_eq, MemorylessPhaseSpace.energyInner_def,
    h1, h3, h4, h8, h9, memorylessOp_u, memorylessOp_φ, memorylessOp_ψ,
    ibp_zeroGrad_zeroMean (domUxH1 U), ibp_zeroGrad_zeroMean (domφxH1 U),
    ibp_zeroGrad_zeroMean (U : MemorylessPhaseSpace p).ψ, ibp_zeroGrad_zeroMean (domθH1 U),
    ibp_w12_zeroGrad (domψxW12 U), ibp_w12_zeroGrad (domQW12 U),
    domVH1_val, domΦH1_val, domΨH1_val, domθH1_val, domUxH1_val, domφxH1_val,
    domψxW12_value, domQW12_value]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, Complex.add_re,
    Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  set Uv : MemorylessPhaseSpace p := (U : MemorylessPhaseSpace p)
  have hnv : (⟪(Uv.v : L2Interval p.L), (Uv.v : L2Interval p.L)⟫_ℂ).re =
      ‖(Uv.v : L2Interval p.L)‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hnq : (⟪Uv.q, Uv.q⟫_ℂ).re = ‖Uv.q‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hnv, hnq, re_inner_symm Uv.u.deriv (domVH1 U).deriv,
    re_inner_symm Uv.φ.val (Uv.v : L2Interval p.L), re_inner_symm Uv.u.val (Uv.v : L2Interval p.L),
    re_inner_symm Uv.φ.val (Uv.Φ : L2Interval p.L), re_inner_symm Uv.u.val (Uv.Φ : L2Interval p.L),
    re_inner_symm Uv.φ.deriv (domΦH1 U).deriv, re_inner_symm Uv.ψ.val (domΦH1 U).deriv,
    re_inner_symm Uv.φ.deriv Uv.Ψ, re_inner_symm Uv.ψ.val Uv.Ψ,
    re_inner_symm Uv.ψ.deriv (domΨH1 U).deriv, re_inner_symm Uv.θ (domΦH1 U).deriv,
    re_inner_symm Uv.θ Uv.Ψ, re_inner_symm Uv.q (domθH1 U).deriv]
  ring

/-- Nonpositivity of $\mathrm{Re}\langle \mathcal{A}_1 U, U\rangle_{\mathcal{H}_1}$ on
$\mathcal{D}(\mathcal{A}_1)$. -/
theorem re_inner_memorylessOp_nonpos (p : BridgeParameters) (U : (memorylessOp p).domain) :
    (⟪memorylessOp p U, (U : MemorylessPhaseSpace p)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_memorylessOp]
  nlinarith [p.hγ.le, p.hσ.le, sq_nonneg ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖,
    sq_nonneg ‖(U : MemorylessPhaseSpace p).q‖]

/-- The real scalar restriction of $\mathcal{A}_1$ is dissipative on $\mathcal{H}_1$. -/
theorem isDissipative_memorylessOp (p : BridgeParameters) :
    TauCeti.Semigroups.IsDissipative ((memorylessOp p).restrictScalars ℝ) :=
  LinearPMap.isDissipative_restrictScalars_of_re_inner_nonpos (re_inner_memorylessOp_nonpos p)

end Dissipativity

/-! ### Density of $\mathcal{D}(\mathcal{A}_1)$ in $\mathcal{H}_1$ -/

section Density

/-- The domain $\mathcal{D}(\mathcal{A}_1)$ is dense in the energy phase space $\mathcal{H}_1$. -/
theorem dense_memorylessOp_domain (p : BridgeParameters) :
    Dense ((memorylessOp p).domain : Set (MemorylessPhaseSpace p)) := by
  rw [Metric.dense_iff]
  intro X ε hε
  let Ctot : ℝ := p.ρ + (p.α + 2 * p.β * p.L ^ 2) + p.ρ₁ + p.ρ₂ +
    (p.b + 2 * p.κ * p.L ^ 2) + (2 * p.κ + 2 * p.β * p.L ^ 2) + p.ρ₃ + p.τ
  have hαβ : 0 ≤ p.α + 2 * p.β * p.L ^ 2 := by have := p.hα; have := p.hβ; positivity
  have hbκ : 0 ≤ p.b + 2 * p.κ * p.L ^ 2 := by have := p.hb; have := p.hκ; positivity
  have hκβ : 0 ≤ 2 * p.κ + 2 * p.β * p.L ^ 2 := by have := p.hκ; have := p.hβ; positivity
  have hCtot_pos : 0 < Ctot := by
    have := p.hρ; have := p.hρ₁; have := p.hρ₂; have := p.hρ₃; have := p.hτ; positivity
  let δ : ℝ := ε / (Real.sqrt Ctot + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨uW, huW_mem, huW_ux, huW_dist⟩ :=
    W12Complex.exists_mem_zeroMeanW12Submodule_deriv_near p.hL X.u.toW12.2 hδ_pos
  obtain ⟨φW, hφW_mem, hφW_φx, hφW_dist⟩ :=
    W12Complex.exists_mem_zeroMeanW12Submodule_deriv_near p.hL X.φ.toW12.2 hδ_pos
  obtain ⟨ψW, hψW_mem, ⟨ψxW, -, hψxW_eq⟩, hψW_dist⟩ :=
    W12Complex.exists_mem_w12ZeroSubmodule_deriv_near p.hL X.ψ.toW12.2 hδ_pos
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
  let Y : MemorylessPhaseSpace p :=
    ⟨⟨⟨uW, huW_mem⟩⟩, ⟨W12Complex.value vW, (mem_zeroMeanW12Submodule_iff vW).mp hvW_mem⟩,
     ⟨⟨φW, hφW_mem⟩⟩, ⟨W12Complex.value ΦW, (mem_zeroMeanW12Submodule_iff ΦW).mp hΦW_mem⟩,
     ⟨⟨ψW, hψW_mem⟩⟩, W12Complex.value ΨW, W12Complex.value θW, W12Complex.value qW⟩
  have hY_dom : Y ∈ (memorylessOp p).domain :=
    ⟨⟨vW, rfl⟩, ⟨ΦW, rfl⟩, by rwa [H1ZeroMeanGrad.deriv_def], by rwa [H1ZeroMeanGrad.deriv_def],
      ⟨θW, hθW_mem, rfl⟩, ⟨ΨW, hΨW_mem, rfl⟩, ⟨ψxW, by rwa [H1ZeroGrad.deriv_def]⟩, ⟨qW, rfl⟩⟩
  have hdu : ‖(Y - X).u.deriv‖ ≤ δ := by
    rw [show (Y - X).u.deriv = W12Complex.deriv (uW - X.u.toW12.1) by
      simp [Y, H1ZeroMeanGrad.deriv_def]]; exact (W12Complex.norm_deriv_le _).trans huW_dist.le
  have hdφ : ‖(Y - X).φ.deriv‖ ≤ δ := by
    rw [show (Y - X).φ.deriv = W12Complex.deriv (φW - X.φ.toW12.1) by
      simp [Y, H1ZeroMeanGrad.deriv_def]]; exact (W12Complex.norm_deriv_le _).trans hφW_dist.le
  have hdψ : ‖(Y - X).ψ.deriv‖ ≤ δ := by
    rw [show (Y - X).ψ.deriv = W12Complex.deriv (ψW - X.ψ.toW12.1) by
      simp [Y, H1ZeroGrad.deriv_def]]; exact (W12Complex.norm_deriv_le _).trans hψW_dist.le
  have hdv : ‖((Y - X).v : L2Interval p.L)‖ ≤ δ := by
    rw [MemorylessPhaseSpace.sub_v, Submodule.coe_sub, ← dist_eq_norm, dist_comm]; exact hv_ball.le
  have hdΦ : ‖((Y - X).Φ : L2Interval p.L)‖ ≤ δ := by
    rw [MemorylessPhaseSpace.sub_Φ, Submodule.coe_sub, ← dist_eq_norm, dist_comm]; exact hΦ_ball.le
  have hdΨ : ‖(Y - X).Ψ‖ ≤ δ := by rw [MemorylessPhaseSpace.sub_Ψ, ← dist_eq_norm]; exact hΨ_ball.le
  have hdθ : ‖(Y - X).θ‖ ≤ δ := by rw [MemorylessPhaseSpace.sub_θ, ← dist_eq_norm]; exact hθ_ball.le
  have hdq : ‖(Y - X).q‖ ≤ δ := by rw [MemorylessPhaseSpace.sub_q, ← dist_eq_norm]; exact hq_ball.le
  have hsq_le : ‖Y - X‖ ^ 2 ≤ Ctot * δ ^ 2 := by
    have hc := MemorylessPhaseSpace.norm_sq_le_components (Y - X)
    have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdv 2) p.hρ.le
    have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdu 2) hαβ
    have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdΦ 2) p.hρ₁.le
    have m4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdΨ 2) p.hρ₂.le
    have m5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdψ 2) hbκ
    have m6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdφ 2) hκβ
    have m7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdθ 2) p.hρ₃.le
    have m8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdq 2) p.hτ.le
    dsimp only [Ctot]; linarith
  have hC_lt : Ctot * δ ^ 2 < ε ^ 2 := by
    have hden_pos : 0 < Real.sqrt Ctot + 1 := by positivity
    have hC_lt' : Ctot < (Real.sqrt Ctot + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hCtot_pos.le, Real.sqrt_nonneg Ctot]
    dsimp only [δ]; rw [div_pow, ← mul_div_assoc]
    exact (div_lt_iff₀ (sq_pos_of_pos hden_pos)).mpr (by
      nlinarith [mul_lt_mul_of_pos_right hC_lt' (sq_pos_of_pos hε)])
  refine ⟨Y, ?_, hY_dom⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq_le.trans_lt hC_lt)

end Density

end Papers.arxiv_2606_12786

end
