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

public import PaperLib.Analysis.PDE.PastHistory.Basic
public import Papers.arxiv_2606_12786.PhaseSpace

/-!
# Memory Kernel and Viscoelastic Phase Space $\mathcal{H}_2$

This module formalizes the viscoelastic memory kernel assumptions and the nine-component complex
energy Hilbert space $\mathcal{H}_2$ for the Boltzmann-memory ($\delta = 1$) thermoelastic
suspension bridge model with Cattaneo heat conduction (`arXiv:2606.12786`, Section 3):

1. **Memory kernels (`MemoryKernel`)**: exponential relaxation kernels $g$ with derivative $g'$ and
   decay rate $\kappa_1 > 0$ satisfying $\tilde{b} := b - b_0 > 0$ ($b_0 = \int_0^\infty g$), the
   equivalence `0 < mk.b₀ ↔ 0 < mk.g 0`, and positive/zero kernel witnesses (`expKernel`,
   `zeroKernel`).
2. **Fiber and history spaces (`H1ZeroSpace`, `HistorySpace`)**: $H_0^1(0, p.L; \mathbb{C})$ with
   gradient norm directly from `p.hL` (no `Fact` plumbing) and $L_g^2(\mathbb{R}^+; H_0^1)$.
3. **Viscoelastic phase space (`MemoryPhaseSpace`)**: $\mathcal{H}_2$ with exact physical energy
   inner product (bending stiffness $\tilde{b}$), component dominance bounds, Hilbert completeness,
   the isometry `zeroKernelEquiv : MemoryPhaseSpace p (zeroKernel p) ≃ₗᵢ[ℂ] MemorylessPhaseSpace p`,
   and nontrivial witnesses.

## Main declarations

- `MemoryKernel`, `MemoryKernel.b₀`, `MemoryKernel.bTilde`, `MemoryKernel.b₀_pos_iff_g_zero_pos`,
  `MemoryKernel.expKernel`, `MemoryKernel.zeroKernel`
- `H1ZeroSpace`, `HistorySpace`, `subsingleton_historySpace_zeroKernel`
- `MemoryPhaseSpace`, `MemoryPhaseSpace.energyInner`, `MemoryPhaseSpace.norm_sq_eq`,
  `MemoryPhaseSpace.instCompleteSpace`, `MemoryPhaseSpace.zeroKernelEquiv`,
  `nonempty_nontrivial_h1ZeroSpace`, `nonempty_nontrivial_memoryPhaseSpace`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`),
  Section 3: `Assumption 3.1` (L1033–1039) and phase space
  $\mathcal{H}_2$ (L1076–1091).

## Formalization notes

`Assumption 3.1` permits $g \equiv 0$ (`b₀ = 0`). `MemoryKernel` matches the literal
assumption so that `zeroKernel` is admissible and `zeroKernelEquiv` witnesses
$\mathcal{H}_2 \cong \mathcal{H}_1$ when $g \equiv 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### 1. Viscoelastic Memory Kernels -/

section MemoryKernelSection

/-- Exponential viscoelastic memory kernel relative to `p : BridgeParameters`: `g` satisfies
`IsExponentialMemoryKernel g g' κ₁` and the effective bending stiffness
`b̃ = p.b - ∫₀^∞ g(s) ds` is strictly positive. The degenerate zero kernel `g ≡ 0` is permitted. -/
@[ext]
structure MemoryKernel (p : BridgeParameters) where
  /-- Memory kernel function `g : ℝ → ℝ`. -/
  g : ℝ → ℝ
  /-- Classical derivative `g' : ℝ → ℝ` of `g` on `(0, ∞)`. -/
  g' : ℝ → ℝ
  /-- Exponential decay rate `κ₁ > 0`. -/
  κ₁ : ℝ
  /-- Exponential memory kernel regularity, nonnegativity, integrability, and decay inequality. -/
  hg : IsExponentialMemoryKernel g g' κ₁
  /-- Strict positivity of the effective bending stiffness `p.b - ∫₀^∞ g(s) ds > 0`. -/
  hbTilde : 0 < p.b - ∫ s in Ioi (0 : ℝ), g s

namespace MemoryKernel

variable {p : BridgeParameters}

/-- Total memory kernel mass `b₀ = ∫₀^∞ g(s) ds`. -/
def b₀ (mk : MemoryKernel p) : ℝ := ∫ s in Ioi (0 : ℝ), mk.g s

/-- Definitional formula for `MemoryKernel.b₀`. -/
theorem b₀_def (mk : MemoryKernel p) : mk.b₀ = ∫ s in Ioi (0 : ℝ), mk.g s := by rfl

/-- Nonnegativity of the total memory kernel mass `b₀ ≥ 0`. -/
theorem b₀_nonneg (mk : MemoryKernel p) : 0 ≤ mk.b₀ :=
  integral_nonneg_of_ae mk.hg.ae_nonneg_Ioi

/-- Effective bending stiffness `b̃ = p.b - b₀`. -/
def bTilde (mk : MemoryKernel p) : ℝ := p.b - mk.b₀

/-- Definitional formula for `MemoryKernel.bTilde`. -/
theorem bTilde_def (mk : MemoryKernel p) : mk.bTilde = p.b - mk.b₀ := by rfl

/-- Strict positivity `0 < mk.bTilde`. -/
theorem bTilde_pos (mk : MemoryKernel p) : 0 < mk.bTilde := mk.hbTilde

/-- Splitting identity `mk.bTilde + mk.b₀ = p.b`. -/
theorem bTilde_add_b₀ (mk : MemoryKernel p) : mk.bTilde + mk.b₀ = p.b :=
  sub_add_cancel p.b mk.b₀

/-- Strict positivity of `b₀ = ∫₀^∞ g(s) ds` is equivalent to `0 < g 0`. -/
theorem b₀_pos_iff_g_zero_pos (mk : MemoryKernel p) : 0 < mk.b₀ ↔ 0 < mk.g 0 := by
  constructor
  · intro hb₀
    by_contra hle
    push Not at hle
    have hg0 : mk.g 0 = 0 := le_antisymm hle (mk.hg.nonneg 0 le_rfl)
    have hzero : ∀ s ∈ Ioi (0 : ℝ), mk.g s = 0 := fun s hs ↦ by
      have h1 := mk.hg.le_mul_exp (mem_Ioi.mp hs).le
      rw [hg0, zero_mul] at h1
      exact le_antisymm h1 (mk.hg.nonneg s (mem_Ioi.mp hs).le)
    have hb0_eq : mk.b₀ = 0 := by rw [b₀_def, setIntegral_eq_zero_of_forall_eq_zero hzero]
    linarith
  · intro hg0
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (mk.hg.continuousOn 0 self_mem_Ici) (mk.g 0 / 2) (half_pos hg0)
    have hhalf_pos : 0 < δ / 2 := half_pos hδ
    have hle_on : ∀ s ∈ Ioc (0 : ℝ) (δ / 2), mk.g 0 / 2 ≤ mk.g s := fun s hs ↦ by
      have hdist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
      have hval := hball (mem_Ici.mpr hs.1.le) hdist
      rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
    have hstep1 : ∫ _ in Ioc (0 : ℝ) (δ / 2), mk.g 0 / 2 ≤ ∫ s in Ioc (0 : ℝ) (δ / 2), mk.g s :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (mk.hg.integrableOn.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hle_on
    have hstep2 : ∫ s in Ioc (0 : ℝ) (δ / 2), mk.g s ≤ mk.b₀ :=
      setIntegral_mono_set mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
        Ioc_subset_Ioi_self.eventuallySubset
    have hconst : ∫ _ in Ioc (0 : ℝ) (δ / 2), mk.g 0 / 2 = (δ / 2) * (mk.g 0 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hhalf_pos.le, sub_zero]
    linarith [mul_pos hhalf_pos (half_pos hg0)]

/-- Positive exponential memory kernel witness `g(s) = (p.b / 2) * exp (-s)` with `κ₁ = 1`,
`b₀ = p.b / 2`, and `b̃ = p.b / 2`. -/
@[expose] def expKernel (p : BridgeParameters) : MemoryKernel p where
  g := fun s ↦ (p.b / 2) * Real.exp (-s)
  g' := fun s ↦ -((p.b / 2) * Real.exp (-s))
  κ₁ := 1
  hg := by
    simpa only [neg_mul, one_mul] using
      expMemoryKernel_isExponentialMemoryKernel (half_pos p.hb) zero_lt_one
  hbTilde := by
    have hint := integral_Ioi_scaledExpMemoryKernel (half_pos p.hb) zero_lt_one
    simp only [neg_mul, one_mul, div_one] at hint
    rw [hint]; linarith [p.hb]

/-- Exact total mass `(expKernel p).b₀ = p.b / 2`. -/
theorem expKernel_b₀ (p : BridgeParameters) : (expKernel p).b₀ = p.b / 2 := by
  have hint := integral_Ioi_scaledExpMemoryKernel (half_pos p.hb) zero_lt_one
  simpa only [b₀_def, expKernel, neg_mul, one_mul, div_one] using hint

/-- Exact effective bending stiffness `(expKernel p).bTilde = p.b / 2`. -/
theorem expKernel_bTilde (p : BridgeParameters) : (expKernel p).bTilde = p.b / 2 := by
  rw [bTilde_def, expKernel_b₀]; ring

/-- Strict positivity `0 < (expKernel p).b₀`. -/
theorem expKernel_b₀_pos (p : BridgeParameters) : 0 < (expKernel p).b₀ := by
  rw [expKernel_b₀]; exact half_pos p.hb

/-- Degenerate zero memory kernel `g ≡ 0, g' ≡ 0, κ₁ = 1` with `b₀ = 0` and `b̃ = p.b`. -/
@[expose] def zeroKernel (p : BridgeParameters) : MemoryKernel p where
  g := 0; g' := 0; κ₁ := 1
  hg := zero_isExponentialMemoryKernel
  hbTilde := by simpa using p.hb

/-- Total mass of the zero memory kernel vanishes: `(zeroKernel p).b₀ = 0`. -/
@[simp] theorem zeroKernel_b₀ (p : BridgeParameters) : (zeroKernel p).b₀ = 0 := by
  simp [b₀_def, zeroKernel]

/-- Effective bending stiffness of the zero memory kernel equals `p.b`. -/
@[simp] theorem zeroKernel_bTilde (p : BridgeParameters) : (zeroKernel p).bTilde = p.b := by
  rw [bTilde_def, zeroKernel_b₀, sub_zero]

end MemoryKernel

end MemoryKernelSection

/-! ### 2. Fiber Space $H_0^1(0, p.L; \mathbb{C})$ and Past-History Space -/

section FiberAndHistory

/-- The Dirichlet Sobolev Hilbert space $H_0^1(0, p.L; \mathbb{C})$ endowed directly with the
gradient inner product $\langle u_x, v_x \rangle_{L^2}$ from `p.hL : 0 < p.L`. -/
@[ext]
structure H1ZeroSpace (p : BridgeParameters) where
  /-- Underlying element of `H1ZeroGrad p.L`. -/
  toGrad : H1ZeroGrad p.L

namespace H1ZeroSpace

section Algebraic

variable {p : BridgeParameters}

/-- Construct an element of `H1ZeroSpace p` from `H1ZeroGrad p.L`. -/
def ofGrad (u : H1ZeroGrad p.L) : H1ZeroSpace p := ⟨u⟩

/-- Definitional formula for `H1ZeroSpace.ofGrad`. -/
theorem ofGrad_def (u : H1ZeroGrad p.L) : ofGrad (p := p) u = ⟨u⟩ := by rfl

/-- Injectivity of `H1ZeroSpace.toGrad`. -/
theorem toGrad_injective : Function.Injective (toGrad (p := p)) := fun x y h ↦ by
  cases x; cases y; congr

end Algebraic
end H1ZeroSpace

/-- Additive commutative group structure on `H1ZeroSpace p` inherited from `H1ZeroGrad p.L`. -/
scoped instance H1ZeroSpace.instAddCommGroup {p : BridgeParameters} :
    AddCommGroup (H1ZeroSpace p) where
  add x y := ⟨x.toGrad + y.toGrad⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toGrad⟩
  sub x y := ⟨x.toGrad - y.toGrad⟩
  nsmul n x := ⟨n • x.toGrad⟩
  zsmul n x := ⟨n • x.toGrad⟩
  add_assoc a b c := H1ZeroSpace.ext (add_assoc a.toGrad b.toGrad c.toGrad)
  zero_add a := H1ZeroSpace.ext (zero_add a.toGrad)
  add_zero a := H1ZeroSpace.ext (add_zero a.toGrad)
  nsmul_zero a := H1ZeroSpace.ext (zero_nsmul a.toGrad)
  nsmul_succ n a := H1ZeroSpace.ext (succ_nsmul a.toGrad n)
  sub_eq_add_neg a b := H1ZeroSpace.ext (sub_eq_add_neg a.toGrad b.toGrad)
  zsmul_zero' a := H1ZeroSpace.ext (zero_zsmul a.toGrad)
  zsmul_succ' n a := H1ZeroSpace.ext (SubNegMonoid.zsmul_succ' n a.toGrad)
  zsmul_neg' n a := H1ZeroSpace.ext (SubNegMonoid.zsmul_neg' n a.toGrad)
  neg_add_cancel a := H1ZeroSpace.ext (neg_add_cancel a.toGrad)
  add_comm a b := H1ZeroSpace.ext (add_comm a.toGrad b.toGrad)

/-- Complex vector space structure on `H1ZeroSpace p` inherited from `H1ZeroGrad p.L`. -/
scoped instance H1ZeroSpace.instModule {p : BridgeParameters} : Module ℂ (H1ZeroSpace p) where
  smul c x := ⟨c • x.toGrad⟩
  one_smul x := H1ZeroSpace.ext (one_smul ℂ x.toGrad)
  mul_smul c d x := H1ZeroSpace.ext (mul_smul c d x.toGrad)
  smul_zero c := H1ZeroSpace.ext (smul_zero c)
  smul_add c x y := H1ZeroSpace.ext (smul_add c x.toGrad y.toGrad)
  add_smul c d x := H1ZeroSpace.ext (add_smul c d x.toGrad)
  zero_smul x := H1ZeroSpace.ext (zero_smul ℂ x.toGrad)

namespace H1ZeroSpace
section Algebraic
variable {p : BridgeParameters}

@[simp] theorem toGrad_zero : (0 : H1ZeroSpace p).toGrad = 0 := by rfl
@[simp] theorem toGrad_add (x y : H1ZeroSpace p) : (x + y).toGrad = x.toGrad + y.toGrad := by rfl
@[simp] theorem toGrad_neg (x : H1ZeroSpace p) : (-x).toGrad = -x.toGrad := by rfl
@[simp] theorem toGrad_sub (x y : H1ZeroSpace p) : (x - y).toGrad = x.toGrad - y.toGrad := by rfl
@[simp] theorem toGrad_smul (c : ℂ) (x : H1ZeroSpace p) : (c • x).toGrad = c • x.toGrad := by rfl
@[simp] theorem toGrad_ofGrad (u : H1ZeroGrad p.L) : (ofGrad (p := p) u).toGrad = u := by rfl
@[simp] theorem ofGrad_toGrad (x : H1ZeroSpace p) : ofGrad x.toGrad = x := by rfl
@[simp] theorem ofGrad_zero : ofGrad (p := p) 0 = 0 := by rfl
@[simp] theorem ofGrad_add (u v : H1ZeroGrad p.L) :
    ofGrad (p := p) (u + v) = ofGrad u + ofGrad v := by rfl
@[simp] theorem ofGrad_neg (u : H1ZeroGrad p.L) : ofGrad (p := p) (-u) = -ofGrad u := by rfl
@[simp] theorem ofGrad_sub (u v : H1ZeroGrad p.L) :
    ofGrad (p := p) (u - v) = ofGrad u - ofGrad v := by rfl
@[simp] theorem ofGrad_smul (c : ℂ) (u : H1ZeroGrad p.L) :
    ofGrad (p := p) (c • u) = c • ofGrad u := by rfl

/-- Value of `u : H1ZeroSpace p` in `L²(0, p.L; ℂ)`. -/
def val (u : H1ZeroSpace p) : L2Interval p.L := u.toGrad.val

/-- Weak derivative of `u : H1ZeroSpace p` in `L²(0, p.L; ℂ)`. -/
def deriv (u : H1ZeroSpace p) : L2Interval p.L := u.toGrad.deriv

theorem val_def (u : H1ZeroSpace p) : val u = u.toGrad.val := by rfl
theorem deriv_def (u : H1ZeroSpace p) : deriv u = u.toGrad.deriv := by rfl
@[simp] theorem val_ofGrad (u : H1ZeroGrad p.L) : val (ofGrad (p := p) u) = u.val := by rfl
@[simp] theorem deriv_ofGrad (u : H1ZeroGrad p.L) : deriv (ofGrad (p := p) u) = u.deriv := by rfl
@[simp] theorem val_zero : val (0 : H1ZeroSpace p) = 0 := H1ZeroGrad.val_zero
@[simp] theorem val_add (u v : H1ZeroSpace p) : (u + v).val = u.val + v.val :=
  H1ZeroGrad.val_add _ _
@[simp] theorem val_sub (u v : H1ZeroSpace p) : (u - v).val = u.val - v.val :=
  H1ZeroGrad.val_sub _ _
@[simp] theorem val_neg (u : H1ZeroSpace p) : (-u).val = -u.val := H1ZeroGrad.val_neg _
@[simp] theorem val_smul (c : ℂ) (u : H1ZeroSpace p) : (c • u).val = c • u.val :=
  H1ZeroGrad.val_smul _ _
@[simp] theorem deriv_zero : deriv (0 : H1ZeroSpace p) = 0 := H1ZeroGrad.deriv_zero
@[simp] theorem deriv_add (u v : H1ZeroSpace p) : (u + v).deriv = u.deriv + v.deriv :=
  H1ZeroGrad.deriv_add _ _
@[simp] theorem deriv_sub (u v : H1ZeroSpace p) : (u - v).deriv = u.deriv - v.deriv :=
  H1ZeroGrad.deriv_sub _ _
@[simp] theorem deriv_neg (u : H1ZeroSpace p) : (-u).deriv = -u.deriv := H1ZeroGrad.deriv_neg _
@[simp] theorem deriv_smul (c : ℂ) (u : H1ZeroSpace p) : (c • u).deriv = c • u.deriv :=
  H1ZeroGrad.deriv_smul _ _

/-- Injectivity of `H1ZeroSpace.deriv`. -/
theorem deriv_injective : Function.Injective (deriv (p := p)) := fun _ _ h ↦
  H1ZeroSpace.ext (H1ZeroGrad.deriv_injective p.hL h)

end Algebraic

section InnerProduct

variable {p : BridgeParameters}

/-- Core inner-product data on `H1ZeroSpace p`. -/
@[expose, instance_reducible]
def core (p : BridgeParameters) : InnerProductSpace.Core ℂ (H1ZeroSpace p) where
  inner u v := ⟪u.deriv, v.deriv⟫_ℂ
  conj_inner_symm u v := inner_conj_symm _ _
  re_inner_nonneg u := inner_self_nonneg
  definite u hu := deriv_injective ((inner_self_eq_zero.mp hu).trans deriv_zero.symm)
  add_left u v w := by rw [deriv_add, inner_add_left]
  smul_left u v c := by rw [deriv_smul, inner_smul_left]

end InnerProduct
end H1ZeroSpace

/-- Normed additive commutative group structure on `H1ZeroSpace p`. -/
scoped instance H1ZeroSpace.toNormedAddCommGroup (p : BridgeParameters) :
    NormedAddCommGroup (H1ZeroSpace p) :=
  (H1ZeroSpace.core p).toNormedAddCommGroup

/-- Complex inner product space structure on `H1ZeroSpace p` with gradient norm `‖u‖ = ‖u_x‖`. -/
scoped instance H1ZeroSpace.toInnerProductSpace (p : BridgeParameters) :
    InnerProductSpace ℂ (H1ZeroSpace p) :=
  InnerProductSpace.ofCore (H1ZeroSpace.core p).toCore

namespace H1ZeroSpace
section InnerProduct
variable {p : BridgeParameters}

theorem inner_eq (u v : H1ZeroSpace p) : ⟪u, v⟫_ℂ = ⟪u.deriv, v.deriv⟫_ℂ := by rfl

@[simp] theorem norm_eq_norm_deriv (u : H1ZeroSpace p) : ‖u‖ = ‖u.deriv‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_eq, norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Poincaré inequality on `H1ZeroSpace p`: `‖u.val‖ ≤ p.L * ‖u‖`. -/
theorem norm_val_le (u : H1ZeroSpace p) : ‖u.val‖ ≤ p.L * ‖u‖ := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  simpa only [val_def, norm_eq_norm_deriv, deriv_def, H1ZeroGrad.norm_eq_norm_deriv] using
    H1ZeroGrad.norm_val_le u.toGrad

/-- Linear isometry equivalence between `H1ZeroSpace p` and `H1ZeroGrad p.L` under
`Fact (0 < p.L)`. -/
def toGradLinearIsometryEquiv (p : BridgeParameters) [Fact (0 < p.L)] :
    H1ZeroSpace p ≃ₗᵢ[ℂ] H1ZeroGrad p.L where
  toFun := toGrad; invFun := ofGrad; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := by
    change ‖u.toGrad‖ = ‖u‖
    rw [H1ZeroGrad.norm_eq_norm_deriv, norm_eq_norm_deriv, deriv_def]

@[simp] theorem toGradLinearIsometryEquiv_apply (p : BridgeParameters) [Fact (0 < p.L)]
    (u : H1ZeroSpace p) :
    toGradLinearIsometryEquiv p u = u.toGrad := by rfl

@[simp] theorem toGradLinearIsometryEquiv_symm_apply (p : BridgeParameters) [Fact (0 < p.L)]
    (u : H1ZeroGrad p.L) :
    (toGradLinearIsometryEquiv p).symm u = ofGrad u := by rfl

end InnerProduct
end H1ZeroSpace

/-- Hilbert completeness of `H1ZeroSpace p` inherited from `H1ZeroGrad p.L`. -/
scoped instance H1ZeroSpace.instCompleteSpace (p : BridgeParameters) :
    CompleteSpace (H1ZeroSpace p) := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hsG : CauchySeq (fun n ↦ (s n).toGrad) :=
    (H1ZeroSpace.toGradLinearIsometryEquiv p).isometry.uniformContinuous.comp_cauchySeq hs
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hsG
  refine ⟨H1ZeroSpace.ofGrad w, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  refine hw.congr fun n ↦ ?_
  rw [H1ZeroSpace.norm_eq_norm_deriv, H1ZeroSpace.deriv_sub, H1ZeroSpace.deriv_def,
    H1ZeroSpace.deriv_ofGrad, ← H1ZeroGrad.deriv_sub, ← H1ZeroGrad.norm_eq_norm_deriv]

namespace H1ZeroSpace
section InnerProduct
variable {p : BridgeParameters}

/-- Continuous linear map `u ↦ u.val` from `H1ZeroSpace p` to `L²(0, p.L; ℂ)`. -/
def valCLM (p : BridgeParameters) : H1ZeroSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := val, map_add' := fun u v ↦ val_add u v, map_smul' := fun c u ↦ by simp }
    p.L norm_val_le

@[simp] theorem valCLM_apply (u : H1ZeroSpace p) : valCLM p u = u.val := by rfl

/-- Continuous linear map `u ↦ u.deriv` from `H1ZeroSpace p` to `L²(0, p.L; ℂ)`. -/
def derivCLM (p : BridgeParameters) : H1ZeroSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := deriv, map_add' := fun u v ↦ deriv_add u v, map_smul' := fun c u ↦ by simp }
    1 (fun u ↦ by change ‖u.deriv‖ ≤ 1 * ‖u‖; rw [one_mul, norm_eq_norm_deriv])

@[simp] theorem derivCLM_apply (u : H1ZeroSpace p) : derivCLM p u = u.deriv := by rfl

/-- Continuous linear embedding `u ↦ u.toGrad.toW12.1` from `H1ZeroSpace p` to `H1Interval p.L`. -/
def toW12CLM (p : BridgeParameters) : H1ZeroSpace p →L[ℂ] H1Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toGrad.toW12.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (p.L + 1) (fun u ↦ by
      have : Fact (0 < p.L) := ⟨p.hL⟩
      change ‖u.toGrad.toW12‖ ≤ (p.L + 1) * ‖u‖
      rw [norm_eq_norm_deriv, deriv_def, ← H1ZeroGrad.norm_eq_norm_deriv]
      exact H1ZeroGrad.norm_w12_le u.toGrad)

@[simp] theorem toW12CLM_apply (u : H1ZeroSpace p) : toW12CLM p u = u.toGrad.toW12.1 := by rfl

end InnerProduct

end H1ZeroSpace

open scoped H1ZeroSpace

/-- Weighted past-history Hilbert space $L_g^2(\mathbb{R}^+; H_0^1(0, p.L; \mathbb{C}))$. -/
abbrev HistorySpace (p : BridgeParameters) (mk : MemoryKernel p) : Type _ :=
  PastHistorySpace mk.g (H1ZeroSpace p)

/-- For the zero memory kernel `MemoryKernel.zeroKernel p`, the past-history space is trivial. -/
theorem subsingleton_historySpace_zeroKernel (p : BridgeParameters) :
    Subsingleton (HistorySpace p (MemoryKernel.zeroKernel p)) :=
  subsingleton_pastHistorySpace_zero

end FiberAndHistory

open scoped H1ZeroSpace

/-! ### 3. Viscoelastic Memory Phase Space $\mathcal{H}_2$ -/

section PhaseSpace2

/-- The viscoelastic thermoelastic suspension bridge phase space
$\mathcal{H}_2 = H_*^1 \times L_*^2 \times H_*^1 \times L_*^2 \times H_0^1 \times L^2 \times
L^2 \times L^2 \times L_g^2(\mathbb{R}^+; H_0^1)$. -/
@[ext]
structure MemoryPhaseSpace (p : BridgeParameters) (mk : MemoryKernel p) where
  /-- Vertical displacement `u ∈ H_*^1(0, L; ℂ)` of the main cable. -/
  u : H1ZeroMeanGrad p.L
  /-- Vertical velocity `v ∈ L_*^2(0, L; ℂ)` of the main cable. -/
  v : zeroMeanL2Submodule 0 p.L
  /-- Transverse displacement `φ ∈ H_*^1(0, L; ℂ)` of the bridge deck beam. -/
  φ : H1ZeroMeanGrad p.L
  /-- Transverse velocity `Φ ∈ L_*^2(0, L; ℂ)` of the bridge deck beam. -/
  Φ : zeroMeanL2Submodule 0 p.L
  /-- Cross-section rotation angle `ψ ∈ H_0^1(0, L; ℂ)` of the bridge deck beam. -/
  ψ : H1ZeroGrad p.L
  /-- Angular velocity `Ψ ∈ L^2(0, L; ℂ)` of the bridge deck cross-section. -/
  Ψ : L2Interval p.L
  /-- Temperature deviation `θ ∈ L^2(0, L; ℂ)` relative to ambient temperature. -/
  θ : L2Interval p.L
  /-- Heat flux `q ∈ L^2(0, L; ℂ)` in the Cattaneo heat conduction law. -/
  q : L2Interval p.L
  /-- Relative past history `η ∈ L_g^2(ℝ⁺; H_0^1(0, L; ℂ))` of the deck rotation angle. -/
  η : HistorySpace p mk

namespace MemoryPhaseSpace

section Algebraic

variable {p : BridgeParameters} {mk : MemoryKernel p}

end Algebraic
end MemoryPhaseSpace

/-- Componentwise additive commutative group structure on `MemoryPhaseSpace p mk`. -/
scoped instance MemoryPhaseSpace.instAddCommGroup {p : BridgeParameters} {mk : MemoryKernel p} :
    AddCommGroup (MemoryPhaseSpace p mk) where
  add x y := ⟨x.u + y.u, x.v + y.v, x.φ + y.φ, x.Φ + y.Φ,
    x.ψ + y.ψ, x.Ψ + y.Ψ, x.θ + y.θ, x.q + y.q, x.η + y.η⟩
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  neg x := ⟨-x.u, -x.v, -x.φ, -x.Φ, -x.ψ, -x.Ψ, -x.θ, -x.q, -x.η⟩
  sub x y := ⟨x.u - y.u, x.v - y.v, x.φ - y.φ, x.Φ - y.Φ,
    x.ψ - y.ψ, x.Ψ - y.Ψ, x.θ - y.θ, x.q - y.q, x.η - y.η⟩
  nsmul n x := ⟨n • x.u, n • x.v, n • x.φ, n • x.Φ, n • x.ψ, n • x.Ψ, n • x.θ, n • x.q, n • x.η⟩
  zsmul n x := ⟨n • x.u, n • x.v, n • x.φ, n • x.Φ, n • x.ψ, n • x.Ψ, n • x.θ, n • x.q, n • x.η⟩
  add_assoc _ _ _ := by apply MemoryPhaseSpace.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply MemoryPhaseSpace.ext <;> exact zero_add _
  add_zero _ := by apply MemoryPhaseSpace.ext <;> exact add_zero _
  nsmul_zero _ := by apply MemoryPhaseSpace.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply MemoryPhaseSpace.ext <;> exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by apply MemoryPhaseSpace.ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' _ := by apply MemoryPhaseSpace.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply MemoryPhaseSpace.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply MemoryPhaseSpace.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by apply MemoryPhaseSpace.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply MemoryPhaseSpace.ext <;> exact add_comm _ _

/-- Componentwise complex vector space structure on `MemoryPhaseSpace p mk`. -/
scoped instance MemoryPhaseSpace.instModule {p : BridgeParameters} {mk : MemoryKernel p} :
    Module ℂ (MemoryPhaseSpace p mk) where
  smul c x := ⟨c • x.u, c • x.v, c • x.φ, c • x.Φ, c • x.ψ, c • x.Ψ, c • x.θ, c • x.q, c • x.η⟩
  one_smul _ := by apply MemoryPhaseSpace.ext <;> exact one_smul ℂ _
  mul_smul _ _ _ := by apply MemoryPhaseSpace.ext <;> exact mul_smul _ _ _
  smul_zero _ := by apply MemoryPhaseSpace.ext <;> exact smul_zero _
  smul_add _ _ _ := by apply MemoryPhaseSpace.ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by apply MemoryPhaseSpace.ext <;> exact add_smul _ _ _
  zero_smul _ := by apply MemoryPhaseSpace.ext <;> exact zero_smul ℂ _

namespace MemoryPhaseSpace
section Algebraic
variable {p : BridgeParameters} {mk : MemoryKernel p}

@[simp] theorem zero_u : (0 : MemoryPhaseSpace p mk).u = 0 := by rfl
@[simp] theorem zero_v : (0 : MemoryPhaseSpace p mk).v = 0 := by rfl
@[simp] theorem zero_φ : (0 : MemoryPhaseSpace p mk).φ = 0 := by rfl
@[simp] theorem zero_Φ : (0 : MemoryPhaseSpace p mk).Φ = 0 := by rfl
@[simp] theorem zero_ψ : (0 : MemoryPhaseSpace p mk).ψ = 0 := by rfl
@[simp] theorem zero_Ψ : (0 : MemoryPhaseSpace p mk).Ψ = 0 := by rfl
@[simp] theorem zero_θ : (0 : MemoryPhaseSpace p mk).θ = 0 := by rfl
@[simp] theorem zero_q : (0 : MemoryPhaseSpace p mk).q = 0 := by rfl
@[simp] theorem zero_η : (0 : MemoryPhaseSpace p mk).η = 0 := by rfl
@[simp] theorem add_u (x y : MemoryPhaseSpace p mk) : (x + y).u = x.u + y.u := by rfl
@[simp] theorem add_v (x y : MemoryPhaseSpace p mk) : (x + y).v = x.v + y.v := by rfl
@[simp] theorem add_φ (x y : MemoryPhaseSpace p mk) : (x + y).φ = x.φ + y.φ := by rfl
@[simp] theorem add_Φ (x y : MemoryPhaseSpace p mk) : (x + y).Φ = x.Φ + y.Φ := by rfl
@[simp] theorem add_ψ (x y : MemoryPhaseSpace p mk) : (x + y).ψ = x.ψ + y.ψ := by rfl
@[simp] theorem add_Ψ (x y : MemoryPhaseSpace p mk) : (x + y).Ψ = x.Ψ + y.Ψ := by rfl
@[simp] theorem add_θ (x y : MemoryPhaseSpace p mk) : (x + y).θ = x.θ + y.θ := by rfl
@[simp] theorem add_q (x y : MemoryPhaseSpace p mk) : (x + y).q = x.q + y.q := by rfl
@[simp] theorem add_η (x y : MemoryPhaseSpace p mk) : (x + y).η = x.η + y.η := by rfl
@[simp] theorem neg_u (x : MemoryPhaseSpace p mk) : (-x).u = -x.u := by rfl
@[simp] theorem neg_v (x : MemoryPhaseSpace p mk) : (-x).v = -x.v := by rfl
@[simp] theorem neg_φ (x : MemoryPhaseSpace p mk) : (-x).φ = -x.φ := by rfl
@[simp] theorem neg_Φ (x : MemoryPhaseSpace p mk) : (-x).Φ = -x.Φ := by rfl
@[simp] theorem neg_ψ (x : MemoryPhaseSpace p mk) : (-x).ψ = -x.ψ := by rfl
@[simp] theorem neg_Ψ (x : MemoryPhaseSpace p mk) : (-x).Ψ = -x.Ψ := by rfl
@[simp] theorem neg_θ (x : MemoryPhaseSpace p mk) : (-x).θ = -x.θ := by rfl
@[simp] theorem neg_q (x : MemoryPhaseSpace p mk) : (-x).q = -x.q := by rfl
@[simp] theorem neg_η (x : MemoryPhaseSpace p mk) : (-x).η = -x.η := by rfl
@[simp] theorem sub_u (x y : MemoryPhaseSpace p mk) : (x - y).u = x.u - y.u := by rfl
@[simp] theorem sub_v (x y : MemoryPhaseSpace p mk) : (x - y).v = x.v - y.v := by rfl
@[simp] theorem sub_φ (x y : MemoryPhaseSpace p mk) : (x - y).φ = x.φ - y.φ := by rfl
@[simp] theorem sub_Φ (x y : MemoryPhaseSpace p mk) : (x - y).Φ = x.Φ - y.Φ := by rfl
@[simp] theorem sub_ψ (x y : MemoryPhaseSpace p mk) : (x - y).ψ = x.ψ - y.ψ := by rfl
@[simp] theorem sub_Ψ (x y : MemoryPhaseSpace p mk) : (x - y).Ψ = x.Ψ - y.Ψ := by rfl
@[simp] theorem sub_θ (x y : MemoryPhaseSpace p mk) : (x - y).θ = x.θ - y.θ := by rfl
@[simp] theorem sub_q (x y : MemoryPhaseSpace p mk) : (x - y).q = x.q - y.q := by rfl
@[simp] theorem sub_η (x y : MemoryPhaseSpace p mk) : (x - y).η = x.η - y.η := by rfl
@[simp] theorem smul_u (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).u = c • x.u := by rfl
@[simp] theorem smul_v (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).v = c • x.v := by rfl
@[simp] theorem smul_φ (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).φ = c • x.φ := by rfl
@[simp] theorem smul_Φ (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).Φ = c • x.Φ := by rfl
@[simp] theorem smul_ψ (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).ψ = c • x.ψ := by rfl
@[simp] theorem smul_Ψ (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).Ψ = c • x.Ψ := by rfl
@[simp] theorem smul_θ (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).θ = c • x.θ := by rfl
@[simp] theorem smul_q (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).q = c • x.q := by rfl
@[simp] theorem smul_η (c : ℂ) (x : MemoryPhaseSpace p mk) : (c • x).η = c • x.η := by rfl

/-- Projection forgetting the viscoelastic past-history coordinate `η`. -/
def toMemoryless (x : MemoryPhaseSpace p mk) : MemorylessPhaseSpace p :=
  ⟨x.u, x.v, x.φ, x.Φ, x.ψ, x.Ψ, x.θ, x.q⟩

theorem toMemoryless_def (x : MemoryPhaseSpace p mk) :
    x.toMemoryless = ⟨x.u, x.v, x.φ, x.Φ, x.ψ, x.Ψ, x.θ, x.q⟩ := by rfl
@[simp] theorem toMemoryless_zero : (0 : MemoryPhaseSpace p mk).toMemoryless = 0 := by rfl
@[simp] theorem toMemoryless_add (x y : MemoryPhaseSpace p mk) :
    (x + y).toMemoryless = x.toMemoryless + y.toMemoryless := by rfl
@[simp] theorem toMemoryless_neg (x : MemoryPhaseSpace p mk) :
    (-x).toMemoryless = -x.toMemoryless := by rfl
@[simp] theorem toMemoryless_sub (x y : MemoryPhaseSpace p mk) :
    (x - y).toMemoryless = x.toMemoryless - y.toMemoryless := by rfl
@[simp] theorem toMemoryless_smul (c : ℂ) (x : MemoryPhaseSpace p mk) :
    (c • x).toMemoryless = c • x.toMemoryless := by rfl

end Algebraic

section InnerProduct

variable {p : BridgeParameters} {mk : MemoryKernel p}

/-- The physical energy inner product on $\mathcal{H}_2$ (`MemoryPhaseSpace p mk`), replacing
$b$ by $\tilde{b}$ on $\psi_x$ and adding $\langle \eta_1, \eta_2\rangle_{L_g^2(\mathbb{R}^+;
H_0^1)}$. -/
def energyInner (p : BridgeParameters) (mk : MemoryKernel p)
    (x y : MemoryPhaseSpace p mk) : ℂ :=
  (p.ρ : ℂ) * ⟪(x.v : L2Interval p.L), (y.v : L2Interval p.L)⟫_ℂ +
  (p.α : ℂ) * ⟪x.u.deriv, y.u.deriv⟫_ℂ +
  (p.ρ₁ : ℂ) * ⟪(x.Φ : L2Interval p.L), (y.Φ : L2Interval p.L)⟫_ℂ + (p.ρ₂ : ℂ) * ⟪x.Ψ, y.Ψ⟫_ℂ +
  (mk.bTilde : ℂ) * ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ +
  (p.β : ℂ) * ⟪x.φ.val - x.u.val, y.φ.val - y.u.val⟫_ℂ +
  (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, y.φ.deriv + y.ψ.val⟫_ℂ +
  (p.ρ₃ : ℂ) * ⟪x.θ, y.θ⟫_ℂ + (p.τ : ℂ) * ⟪x.q, y.q⟫_ℂ + ⟪x.η, y.η⟫_ℂ

theorem energyInner_def (p : BridgeParameters) (mk : MemoryKernel p)
    (x y : MemoryPhaseSpace p mk) :
    energyInner p mk x y =
      (p.ρ : ℂ) * ⟪(x.v : L2Interval p.L), (y.v : L2Interval p.L)⟫_ℂ +
      (p.α : ℂ) * ⟪x.u.deriv, y.u.deriv⟫_ℂ +
      (p.ρ₁ : ℂ) * ⟪(x.Φ : L2Interval p.L), (y.Φ : L2Interval p.L)⟫_ℂ +
      (p.ρ₂ : ℂ) * ⟪x.Ψ, y.Ψ⟫_ℂ + (mk.bTilde : ℂ) * ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ +
      (p.β : ℂ) * ⟪x.φ.val - x.u.val, y.φ.val - y.u.val⟫_ℂ +
      (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, y.φ.deriv + y.ψ.val⟫_ℂ +
      (p.ρ₃ : ℂ) * ⟪x.θ, y.θ⟫_ℂ + (p.τ : ℂ) * ⟪x.q, y.q⟫_ℂ + ⟪x.η, y.η⟫_ℂ := by rfl

theorem energyInner_self_re (p : BridgeParameters) (mk : MemoryKernel p)
    (x : MemoryPhaseSpace p mk) :
    RCLike.re (energyInner p mk x x) =
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 + p.α * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 + p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      mk.bTilde * ‖x.ψ.deriv‖ ^ 2 + p.β * ‖x.φ.val - x.u.val‖ ^ 2 +
      p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + p.ρ₃ * ‖x.θ‖ ^ 2 + p.τ * ‖x.q‖ ^ 2 + ‖x.η‖ ^ 2 := by
  rw [energyInner_def, RCLike.re_to_complex]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  simp only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma energy_terms_nonneg (x : MemoryPhaseSpace p mk) :
    0 ≤ p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 ∧ 0 ≤ p.α * ‖x.u.deriv‖ ^ 2 ∧
    0 ≤ p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 ∧ 0 ≤ p.ρ₂ * ‖x.Ψ‖ ^ 2 ∧
    0 ≤ mk.bTilde * ‖x.ψ.deriv‖ ^ 2 ∧ 0 ≤ p.β * ‖x.φ.val - x.u.val‖ ^ 2 ∧
    0 ≤ p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ∧ 0 ≤ p.ρ₃ * ‖x.θ‖ ^ 2 ∧
    0 ≤ p.τ * ‖x.q‖ ^ 2 ∧ 0 ≤ ‖x.η‖ ^ 2 :=
  ⟨mul_nonneg p.hρ.le (sq_nonneg _), mul_nonneg p.hα.le (sq_nonneg _),
   mul_nonneg p.hρ₁.le (sq_nonneg _), mul_nonneg p.hρ₂.le (sq_nonneg _),
   mul_nonneg mk.bTilde_pos.le (sq_nonneg _), mul_nonneg p.hβ.le (sq_nonneg _),
   mul_nonneg p.hκ.le (sq_nonneg _), mul_nonneg p.hρ₃.le (sq_nonneg _),
   mul_nonneg p.hτ.le (sq_nonneg _), sq_nonneg _⟩

private lemma eq_zero_of_mul_norm_sq_eq_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ} {x : E}
    (hr : 0 < r) (h : r * ‖x‖ ^ 2 = 0) : x = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hr.ne'))

/-- Core inner-product data on `MemoryPhaseSpace p mk`. -/
@[expose, instance_reducible]
def core (p : BridgeParameters) (mk : MemoryKernel p) :
    InnerProductSpace.Core ℂ (MemoryPhaseSpace p mk) where
  inner := energyInner p mk
  conj_inner_symm x y := by
    simp only [energyInner_def, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
  re_inner_nonneg x := by
    have h := energy_terms_nonneg x; rw [energyInner_self_re]; linarith
  definite x hx := by
    have hre : RCLike.re (energyInner p mk x x) = 0 := by rw [hx, map_zero]
    rw [energyInner_self_re] at hre
    have hnn := energy_terms_nonneg x
    have hv0 : (x.v : L2Interval p.L) = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hρ (by linarith)
    have hu0 : x.u.deriv = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hα (by linarith)
    have hΦ0 : (x.Φ : L2Interval p.L) = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hρ₁ (by linarith)
    have hΨ0 : x.Ψ = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hρ₂ (by linarith)
    have hψ0 : x.ψ.deriv = 0 := eq_zero_of_mul_norm_sq_eq_zero mk.bTilde_pos (by linarith)
    have hφψ0 : x.φ.deriv + x.ψ.val = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hκ (by linarith)
    have hθ0 : x.θ = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hρ₃ (by linarith)
    have hq0 : x.q = 0 := eq_zero_of_mul_norm_sq_eq_zero p.hτ (by linarith)
    have hη0 : x.η = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖x.η‖ ^ 2 = 0))
    have hx_u : x.u = 0 :=
      H1ZeroMeanGrad.deriv_injective p.hL (hu0.trans H1ZeroMeanGrad.deriv_zero.symm)
    have hx_ψ : x.ψ = 0 :=
      H1ZeroGrad.deriv_injective p.hL (hψ0.trans H1ZeroGrad.deriv_zero.symm)
    have hx_φ : x.φ = 0 := H1ZeroMeanGrad.deriv_injective p.hL (by
      rw [hx_ψ, H1ZeroGrad.val_zero, add_zero] at hφψ0
      exact hφψ0.trans H1ZeroMeanGrad.deriv_zero.symm)
    exact MemoryPhaseSpace.ext hx_u (Subtype.ext hv0) hx_φ (Subtype.ext hΦ0)
      hx_ψ hΨ0 hθ0 hq0 hη0
  add_left x y z := by
    have h1 : (x + y).φ.val - (x + y).u.val = (x.φ.val - x.u.val) + (y.φ.val - y.u.val) := by
      rw [add_φ, add_u, H1ZeroMeanGrad.val_add, H1ZeroMeanGrad.val_add]; abel
    have h2 : (x + y).φ.deriv + (x + y).ψ.val = (x.φ.deriv + x.ψ.val) + (y.φ.deriv + y.ψ.val) := by
      rw [add_φ, add_ψ, H1ZeroMeanGrad.deriv_add, H1ZeroGrad.val_add]; abel
    change energyInner p mk (x + y) z = energyInner p mk x z + energyInner p mk y z
    rw [energyInner_def, energyInner_def, energyInner_def, h1, h2]
    simp only [add_v, add_u, add_Φ, add_Ψ, add_ψ, add_θ, add_q, add_η,
      Submodule.coe_add, H1ZeroMeanGrad.deriv_add, H1ZeroGrad.deriv_add, inner_add_left]; ring
  smul_left x y c := by
    have h1 : (c • x).φ.val - (c • x).u.val = c • (x.φ.val - x.u.val) := by
      rw [smul_φ, smul_u, H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_smul, smul_sub]
    have h2 : (c • x).φ.deriv + (c • x).ψ.val = c • (x.φ.deriv + x.ψ.val) := by
      rw [smul_φ, smul_ψ, H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.val_smul, smul_add]
    change energyInner p mk (c • x) y = starRingEnd ℂ c * energyInner p mk x y
    rw [energyInner_def, energyInner_def, h1, h2]
    simp only [smul_v, smul_u, smul_Φ, smul_Ψ, smul_ψ, smul_θ, smul_q, smul_η,
      SetLike.val_smul, H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.deriv_smul, inner_smul_left]; ring

end InnerProduct
end MemoryPhaseSpace

/-- Normed additive commutative group structure on `MemoryPhaseSpace p mk`. -/
scoped instance MemoryPhaseSpace.toNormedAddCommGroup (p : BridgeParameters) (mk : MemoryKernel p) :
    NormedAddCommGroup (MemoryPhaseSpace p mk) :=
  (MemoryPhaseSpace.core p mk).toNormedAddCommGroup

/-- Complex inner product space structure on `MemoryPhaseSpace p mk`. -/
scoped instance MemoryPhaseSpace.toInnerProductSpace (p : BridgeParameters) (mk : MemoryKernel p) :
    InnerProductSpace ℂ (MemoryPhaseSpace p mk) :=
  InnerProductSpace.ofCore (MemoryPhaseSpace.core p mk).toCore

namespace MemoryPhaseSpace
section InnerProduct
variable {p : BridgeParameters} {mk : MemoryKernel p}

theorem inner_eq (p : BridgeParameters) (mk : MemoryKernel p) (x y : MemoryPhaseSpace p mk) :
    ⟪x, y⟫_ℂ = energyInner p mk x y := by rfl

theorem norm_sq_eq (p : BridgeParameters) (mk : MemoryKernel p) (x : MemoryPhaseSpace p mk) :
    ‖x‖ ^ 2 =
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 + p.α * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 + p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      mk.bTilde * ‖x.ψ.deriv‖ ^ 2 + p.β * ‖x.φ.val - x.u.val‖ ^ 2 +
      p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + p.ρ₃ * ‖x.θ‖ ^ 2 + p.τ * ‖x.q‖ ^ 2 + ‖x.η‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq, energyInner_self_re]

/-- Energy identity relating `MemoryPhaseSpace p mk` and `MemorylessPhaseSpace p`:
`‖x‖² + b₀ ‖x.ψ.deriv‖² = ‖x.toMemoryless‖² + ‖x.η‖²`. -/
theorem norm_sq_add_b₀_mul_norm_ψ_deriv_sq (x : MemoryPhaseSpace p mk) :
    ‖x‖ ^ 2 + mk.b₀ * ‖x.ψ.deriv‖ ^ 2 = ‖x.toMemoryless‖ ^ 2 + ‖x.η‖ ^ 2 := by
  rw [norm_sq_eq, MemorylessPhaseSpace.norm_sq_eq, toMemoryless_def]
  have hb := mk.bTilde_add_b₀; nlinarith

/-- Energy dominance bound for `v` in `MemoryPhaseSpace p mk`. -/
theorem norm_v_sq_le (x : MemoryPhaseSpace p mk) :
    p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `u_x` in `MemoryPhaseSpace p mk`. -/
theorem norm_u_deriv_sq_le (x : MemoryPhaseSpace p mk) : p.α * ‖x.u.deriv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `Φ` in `MemoryPhaseSpace p mk`. -/
theorem norm_Φ_sq_le (x : MemoryPhaseSpace p mk) :
    p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `Ψ` in `MemoryPhaseSpace p mk`. -/
theorem norm_Ψ_sq_le (x : MemoryPhaseSpace p mk) : p.ρ₂ * ‖x.Ψ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `ψ_x` in `MemoryPhaseSpace p mk`. -/
theorem norm_ψ_deriv_sq_le (x : MemoryPhaseSpace p mk) :
    mk.bTilde * ‖x.ψ.deriv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `φ - u` in `MemoryPhaseSpace p mk`. -/
theorem norm_φ_sub_u_sq_le (x : MemoryPhaseSpace p mk) :
    p.β * ‖x.φ.val - x.u.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `φ_x + ψ` in `MemoryPhaseSpace p mk`. -/
theorem norm_φ_deriv_add_ψ_sq_le (x : MemoryPhaseSpace p mk) :
    p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `θ` in `MemoryPhaseSpace p mk`. -/
theorem norm_θ_sq_le (x : MemoryPhaseSpace p mk) : p.ρ₃ * ‖x.θ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `q` in `MemoryPhaseSpace p mk`. -/
theorem norm_q_sq_le (x : MemoryPhaseSpace p mk) : p.τ * ‖x.q‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith
/-- Energy dominance bound for `η` in `MemoryPhaseSpace p mk`. -/
theorem norm_η_sq_le (x : MemoryPhaseSpace p mk) : ‖x.η‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

private lemma norm_sq_le_sq_mul {r a N : ℝ} (hr : 0 < r) (h : r * a ^ 2 ≤ N ^ 2)
    (hN : 0 ≤ N) : a ≤ (Real.sqrt r)⁻¹ * N := by
  have h1 : a ^ 2 ≤ ((Real.sqrt r)⁻¹ * N) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hr.le]; exact (le_inv_mul_iff₀ hr).mpr h
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- Bounds on `‖φ_x‖²` in terms of `‖x‖²` on `MemoryPhaseSpace p mk`. -/
theorem norm_φ_deriv_sq_le (x : MemoryPhaseSpace p mk) :
    ‖x.φ.deriv‖ ^ 2 ≤ (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) * ‖x‖ ^ 2 := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  have htri : ‖x.φ.deriv‖ ≤ ‖x.φ.deriv + x.ψ.val‖ + ‖x.ψ.val‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x.φ.deriv + x.ψ.val) x.ψ.val
  have hψ : ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
    simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
  have hψ2 : ‖x.ψ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hψ 2
  have hsq : ‖x.φ.deriv‖ ^ 2 ≤ 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖x.φ.deriv + x.ψ.val‖ - ‖x.ψ.val‖)]
  have h1 : 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ (2 / p.κ) * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p.hκ]; linarith [norm_φ_deriv_add_ψ_sq_le x]
  have h2 : 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 ≤ (2 * p.L ^ 2 / mk.bTilde) * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ mk.bTilde_pos]
    have h := norm_ψ_deriv_sq_le x; nlinarith [sq_nonneg p.L]
  linarith

/-- Linear component norm bound for `v` on `MemoryPhaseSpace p mk`. -/
theorem norm_v_le (x : MemoryPhaseSpace p mk) :
    ‖(x.v : L2Interval p.L)‖ ≤ (Real.sqrt p.ρ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ (norm_v_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `u_x` on `MemoryPhaseSpace p mk`. -/
theorem norm_u_deriv_le (x : MemoryPhaseSpace p mk) : ‖x.u.deriv‖ ≤ (Real.sqrt p.α)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hα (norm_u_deriv_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `Φ` on `MemoryPhaseSpace p mk`. -/
theorem norm_Φ_le (x : MemoryPhaseSpace p mk) :
    ‖(x.Φ : L2Interval p.L)‖ ≤ (Real.sqrt p.ρ₁)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₁ (norm_Φ_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `Ψ` on `MemoryPhaseSpace p mk`. -/
theorem norm_Ψ_le (x : MemoryPhaseSpace p mk) : ‖x.Ψ‖ ≤ (Real.sqrt p.ρ₂)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₂ (norm_Ψ_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `ψ_x` on `MemoryPhaseSpace p mk`. -/
theorem norm_ψ_deriv_le (x : MemoryPhaseSpace p mk) :
    ‖x.ψ.deriv‖ ≤ (Real.sqrt mk.bTilde)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul mk.bTilde_pos (norm_ψ_deriv_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `φ - u` on `MemoryPhaseSpace p mk`. -/
theorem norm_φ_sub_u_le (x : MemoryPhaseSpace p mk) :
    ‖x.φ.val - x.u.val‖ ≤ (Real.sqrt p.β)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hβ (norm_φ_sub_u_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `φ_x + ψ` on `MemoryPhaseSpace p mk`. -/
theorem norm_φ_deriv_add_ψ_le (x : MemoryPhaseSpace p mk) :
    ‖x.φ.deriv + x.ψ.val‖ ≤ (Real.sqrt p.κ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hκ (norm_φ_deriv_add_ψ_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `θ` on `MemoryPhaseSpace p mk`. -/
theorem norm_θ_le (x : MemoryPhaseSpace p mk) : ‖x.θ‖ ≤ (Real.sqrt p.ρ₃)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₃ (norm_θ_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `q` on `MemoryPhaseSpace p mk`. -/
theorem norm_q_le (x : MemoryPhaseSpace p mk) : ‖x.q‖ ≤ (Real.sqrt p.τ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hτ (norm_q_sq_le x) (norm_nonneg _)
/-- Linear component norm bound for `η` on `MemoryPhaseSpace p mk`. -/
theorem norm_η_le (x : MemoryPhaseSpace p mk) : ‖x.η‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (norm_η_sq_le x)

/-- Linear component norm bound for `φ_x` on `MemoryPhaseSpace p mk`. -/
theorem norm_φ_deriv_le (x : MemoryPhaseSpace p mk) :
    ‖x.φ.deriv‖ ≤ Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) * ‖x‖ := by
  have hC : 0 < 2 / p.κ + 2 * p.L ^ 2 / mk.bTilde := by positivity [p.hκ, p.hL, mk.bTilde_pos]
  have hsq : ‖x.φ.deriv‖ ^ 2 ≤ (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le]; exact norm_φ_deriv_sq_le x
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Linear component norm bound for `u.val` via Poincaré–Wirtinger. -/
theorem norm_u_val_le (x : MemoryPhaseSpace p mk) :
    ‖x.u.val‖ ≤ p.L * (Real.sqrt p.α)⁻¹ * ‖x‖ := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  have hu : ‖x.u.val‖ ≤ p.L * ‖x.u.deriv‖ := by
    simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.u
  nlinarith [norm_u_deriv_le x, p.hL]

/-- Linear component norm bound for `φ.val` via Poincaré–Wirtinger. -/
theorem norm_φ_val_le (x : MemoryPhaseSpace p mk) :
    ‖x.φ.val‖ ≤ p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) * ‖x‖ := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  have hφ : ‖x.φ.val‖ ≤ p.L * ‖x.φ.deriv‖ := by
    simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.φ
  nlinarith [norm_φ_deriv_le x, p.hL]

/-- Linear component norm bound for `ψ.val` via Poincaré. -/
theorem norm_ψ_val_le (x : MemoryPhaseSpace p mk) :
    ‖x.ψ.val‖ ≤ p.L * (Real.sqrt mk.bTilde)⁻¹ * ‖x‖ := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  have hψ : ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
    simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
  nlinarith [norm_ψ_deriv_le x, p.hL]

/-- Upper bound for `‖x‖ ^ 2` in terms of component `H^1`/`L^2`/`L_g^2` norms. -/
theorem norm_sq_le_components (x : MemoryPhaseSpace p mk) :
    ‖x‖ ^ 2 ≤
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 + (p.α + 2 * p.β * p.L ^ 2) * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 + p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      (mk.bTilde + 2 * p.κ * p.L ^ 2) * ‖x.ψ.deriv‖ ^ 2 +
      (2 * p.κ + 2 * p.β * p.L ^ 2) * ‖x.φ.deriv‖ ^ 2 +
      p.ρ₃ * ‖x.θ‖ ^ 2 + p.τ * ‖x.q‖ ^ 2 + ‖x.η‖ ^ 2 := by
  have hbase : ‖x.toMemoryless‖ ^ 2 ≤
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 + (p.α + 2 * p.β * p.L ^ 2) * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 + p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      (p.b + 2 * p.κ * p.L ^ 2) * ‖x.ψ.deriv‖ ^ 2 +
      (2 * p.κ + 2 * p.β * p.L ^ 2) * ‖x.φ.deriv‖ ^ 2 +
      p.ρ₃ * ‖x.θ‖ ^ 2 + p.τ * ‖x.q‖ ^ 2 :=
    MemorylessPhaseSpace.norm_sq_le_components x.toMemoryless
  have hid := norm_sq_add_b₀_mul_norm_ψ_deriv_sq x
  have hb := mk.bTilde_add_b₀
  nlinarith

private lemma norm_toMemoryless_le (x : MemoryPhaseSpace p mk) :
    ‖x.toMemoryless‖ ≤ Real.sqrt (p.b / mk.bTilde) * ‖x‖ := by
  have hbT : 0 < mk.bTilde := mk.bTilde_pos
  have hsq : ‖x.toMemoryless‖ ^ 2 ≤ (Real.sqrt (p.b / mk.bTilde) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos p.hb hbT).le]
    have hψ : mk.b₀ * ‖x.ψ.deriv‖ ^ 2 ≤ (mk.b₀ / mk.bTilde) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbT]; nlinarith [norm_ψ_deriv_sq_le x, mk.b₀_nonneg]
    have hid := norm_sq_add_b₀_mul_norm_ψ_deriv_sq x
    have hfrac : 1 + mk.b₀ / mk.bTilde = p.b / mk.bTilde := by
      field_simp [hbT.ne']; linarith [mk.bTilde_add_b₀]
    nlinarith [sq_nonneg ‖x.η‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private theorem completeSpace_aux (p : BridgeParameters) (mk : MemoryKernel p) :
    CompleteSpace (MemoryPhaseSpace p mk) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hml_lip : LipschitzWith (Real.toNNReal (Real.sqrt (p.b / mk.bTilde)))
      (toMemoryless (p := p) (mk := mk)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← toMemoryless_sub,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      exact norm_toMemoryless_le (x - y)
  have hη_lip : LipschitzWith 1 (MemoryPhaseSpace.η (p := p) (mk := mk)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, ← sub_η] using norm_η_le (x - y)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hml_lip.uniformContinuous.comp_cauchySeq hs)
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete (hη_lip.uniformContinuous.comp_cauchySeq hs)
  let lim : MemoryPhaseSpace p mk := ⟨y.u, y.v, y.φ, y.Φ, y.ψ, y.Ψ, y.θ, y.q, η⟩
  refine ⟨lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hy hη ⊢
  have hsq_tend : Tendsto (fun n ↦ ‖s n - lim‖ ^ 2) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n ↦ ‖(s n).toMemoryless - y‖ ^ 2 + ‖(s n).η - η‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_pow two_ne_zero, add_zero] using
        (hy.pow 2).add (hη.pow 2)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hbound
    have hid := norm_sq_add_b₀_mul_norm_ψ_deriv_sq (s n - lim)
    have hnn : 0 ≤ mk.b₀ * ‖(s n - lim).ψ.deriv‖ ^ 2 := mul_nonneg mk.b₀_nonneg (sq_nonneg _)
    have hml : (s n - lim).toMemoryless = (s n).toMemoryless - y := by rw [toMemoryless_sub]; rfl
    rw [hml, sub_η] at hid; linarith
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖s n - lim‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end InnerProduct
end MemoryPhaseSpace

/-- Hilbert completeness of `MemoryPhaseSpace p mk` derived from `MemorylessPhaseSpace p` and
`HistorySpace p mk`. -/
scoped instance MemoryPhaseSpace.instCompleteSpace (p : BridgeParameters) (mk : MemoryKernel p) :
    CompleteSpace (MemoryPhaseSpace p mk) :=
  MemoryPhaseSpace.completeSpace_aux p mk

namespace MemoryPhaseSpace
section InnerProduct
variable {p : BridgeParameters} {mk : MemoryKernel p}

/-- Linear isometry equivalence between `MemoryPhaseSpace p (MemoryKernel.zeroKernel p)` and
`MemorylessPhaseSpace p`, obtained by forgetting the trivial past-history coordinate. -/
def zeroKernelEquiv (p : BridgeParameters) :
    MemoryPhaseSpace p (MemoryKernel.zeroKernel p) ≃ₗᵢ[ℂ] MemorylessPhaseSpace p where
  toFun x := x.toMemoryless
  invFun y := ⟨y.u, y.v, y.φ, y.Φ, y.ψ, y.Ψ, y.θ, y.q, 0⟩
  left_inv x := by
    have := subsingleton_historySpace_zeroKernel p
    exact MemoryPhaseSpace.ext rfl rfl rfl rfl rfl rfl rfl rfl (Subsingleton.elim 0 x.η)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have := subsingleton_historySpace_zeroKernel p
    have hη0 : x.η = 0 := Subsingleton.elim x.η 0
    have hid := norm_sq_add_b₀_mul_norm_ψ_deriv_sq x
    rw [MemoryKernel.zeroKernel_b₀, zero_mul, add_zero, hη0, norm_zero,
      zero_pow two_ne_zero, add_zero] at hid
    change ‖x.toMemoryless‖ = ‖x‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm

@[simp] theorem zeroKernelEquiv_apply (p : BridgeParameters)
    (x : MemoryPhaseSpace p (MemoryKernel.zeroKernel p)) :
    zeroKernelEquiv p x = ⟨x.u, x.v, x.φ, x.Φ, x.ψ, x.Ψ, x.θ, x.q⟩ := by rfl

@[simp] theorem zeroKernelEquiv_symm_apply (p : BridgeParameters) (y : MemorylessPhaseSpace p) :
    (zeroKernelEquiv p).symm y = ⟨y.u, y.v, y.φ, y.Φ, y.ψ, y.Ψ, y.θ, y.q, 0⟩ := by rfl

end InnerProduct

end MemoryPhaseSpace

end PhaseSpace2

/-! ### 4. Non-Vacuity Witnesses -/

open scoped MemoryPhaseSpace

section NonVacuity

/-- Explicit nonzero element `x ↦ x * (p.L - x)` in `H1ZeroSpace p` for every parameter tuple `p`,
establishing `Nontrivial (H1ZeroSpace p)`. -/
theorem nonempty_nontrivial_h1ZeroSpace (p : BridgeParameters) : Nontrivial (H1ZeroSpace p) := by
  let f : ℝ → ℂ := fun x ↦ Complex.ofRealCLM (x * (p.L - x))
  have hf_re : ContDiff ℝ 1 fun x ↦ x * (p.L - x) := by fun_prop
  have hf : ContDiffOn ℝ 1 f (Icc 0 p.L) := (Complex.ofRealCLM.contDiff.comp hf_re).contDiffOn
  let w : H1Interval p.L := W12Complex.ofContDiffOn hf
  have hw_mem : w ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L) := by
    rw [W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero p.hL w,
      W12Complex.intervalOpenTraceL_apply]
    have h0 := W12Complex.intervalRepresentativeL_ofContDiffOn p.hL hf ⟨0, left_mem_Icc.2 p.hL.le⟩
    have hL :=
      W12Complex.intervalRepresentativeL_ofContDiffOn p.hL hf ⟨p.L, right_mem_Icc.2 p.hL.le⟩
    exact Prod.ext
      (by change W12Complex.intervalOpenRepresentativeL p.hL (W12Complex.ofContDiffOn hf) _ = 0
          rw [h0]; simp [f])
      (by change W12Complex.intervalOpenRepresentativeL p.hL (W12Complex.ofContDiffOn hf) _ = 0
          rw [hL]; simp [f])
  let u₀ : H1ZeroSpace p := ⟨⟨⟨w, hw_mem⟩⟩⟩
  refine ⟨⟨u₀, 0, fun h ↦ ?_⟩⟩
  have hw0 : w = 0 := congrArg (fun x : H1ZeroSpace p ↦ x.toGrad.toW12.1) h
  have hmid_mem : p.L / 2 ∈ Icc 0 p.L := ⟨(half_pos p.hL).le, half_le_self p.hL.le⟩
  have hmid := W12Complex.intervalRepresentativeL_ofContDiffOn p.hL hf ⟨p.L / 2, hmid_mem⟩
  change W12Complex.intervalOpenRepresentativeL p.hL w ⟨p.L / 2, hmid_mem⟩ = f (p.L / 2) at hmid
  rw [hw0, map_zero, ContinuousMap.zero_apply] at hmid
  have hne : f (p.L / 2) ≠ 0 := by
    dsimp only [f, Complex.ofRealCLM_apply]
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact (show 0 < (p.L / 2) * (p.L - p.L / 2) by nlinarith [p.hL]).ne'
  exact hne hmid.symm

/-- Explicit nonzero vector in the viscoelastic phase space for `unitEqualSpeeds` and `expKernel`,
with a genuinely nonzero past-history component `η`. -/
theorem nonempty_nontrivial_memoryPhaseSpace :
    Nontrivial (MemoryPhaseSpace BridgeParameters.unitEqualSpeeds
      (MemoryKernel.expKernel BridgeParameters.unitEqualSpeeds)) := by
  let p := BridgeParameters.unitEqualSpeeds
  let mk := MemoryKernel.expKernel p
  have : Nontrivial (H1ZeroSpace p) := nonempty_nontrivial_h1ZeroSpace p
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H1ZeroSpace p)
  let η₁ : HistorySpace p mk := pastHistoryConstCLM mk.hg.integrableOn u₀
  let x₁ : MemoryPhaseSpace p mk := ⟨0, 0, 0, 0, 0, 0, 0, 0, η₁⟩
  refine ⟨⟨x₁, 0, fun h ↦ ?_⟩⟩
  have hη : η₁ = 0 := congrArg MemoryPhaseSpace.η h
  have hnorm : ‖η₁‖ = Real.sqrt mk.b₀ * ‖u₀‖ := by
    simpa only [MemoryKernel.b₀_def] using
      norm_pastHistoryConstCLM_apply mk.hg.integrableOn mk.hg.ae_nonneg_Ioi u₀
  rw [hη, norm_zero] at hnorm
  have hpos : 0 < Real.sqrt mk.b₀ * ‖u₀‖ :=
    mul_pos (Real.sqrt_pos.mpr (MemoryKernel.expKernel_b₀_pos p)) (norm_pos_iff.mpr hu₀)
  linarith

end NonVacuity

end Papers.arxiv_2606_12786

end
