module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, Sebastiano Bernuzzi,
   Andrea Nützi, "Semilinear wave equations in homothetic hyperboloidal coordinates and tail
   decay", arXiv:2608.08863 (v1), https://arxiv.org/abs/2608.08863. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.ConformalRescale
public import Papers.arxiv_2608_08863.Defs
public import Papers.arxiv_2608_08863.HomotheticHyperboloidal
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-!
# Homothetic Conformal Energy Balance and Nonlinear Monotonicity

Formalization of Section IV.C ("Energy balance") of `arXiv:2608.08863v1` under standard Lean
axioms:
- Divergence form of the homothetic conformal wave operator, time-dependent energy-balance source
  `s` (vanishing for `p = 3` and nonnegative for odd `p ≥ 3`), and local conservation law.
- Boundary fluxes at `ρ = 0` and `ρ = 1`, global differential and integrated energy balance,
  monotonicity of the cubic (`p = 3`) homothetic energy, and non-monotonicity for odd `p ≥ 5`
  witnessed by an explicit exact quintic (`p = 5`) Talenti-type solution.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle FiberBundle InnerProductSpace Laplacian Manifold MeasureTheory Metric Real Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

private local instance instFactFinrankSpace3_he : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "SphField" => ℝ → ℝ → UnitSphere2 → ℝ
local notation "Sp4" => ℝ × Space3

private lemma hasDerivAt_fderiv_slice_fst {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun s ↦ g (s, ρ)) (fderiv ℝ g (τ, ρ) (1, 0)) τ := by
  have hmk : HasDerivAt (fun s : ℝ ↦ (s, ρ)) (1, 0) τ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_id τ).prodMk (hasFDerivAt_const ρ τ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt τ hmk

private lemma hasDerivAt_fderiv_slice_snd {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun r ↦ g (τ, r)) (fderiv ℝ g (τ, ρ) (0, 1)) ρ := by
  have hmk : HasDerivAt (fun r : ℝ ↦ (τ, r)) (0, 1) ρ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_const τ ρ).prodMk (hasFDerivAt_id ρ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt ρ hmk

private lemma differentiableAt_fderiv_slice {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z v) (τ, ρ) :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma hasDerivAt_deriv_slice_fst_fst {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ u t ρ) s)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_fst hs).deriv)

private lemma hasDerivAt_deriv_slice_fst_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ u s r) τ)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_fst hr).deriv)

private lemma hasDerivAt_deriv_slice_snd_fst {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ u s r) ρ)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (0, 1)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_slice hu (0, 1))).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_snd hs).deriv)

private lemma hasDerivAt_deriv_slice_snd_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ u τ y) r)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (0, 1)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (0, 1))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_snd hr).deriv)


/-! ### 3. Divergence Form, Energy Balance with Source, and Non-Monotonicity -/

private theorem hasDerivAt_half_norm_sq_mgradient {f : ℝ → UnitSphere2 → ℝ} {τ : ℝ}
    {σ : UnitSphere2} (hf : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2 (Function.uncurry f) (τ, σ)) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2)
      (inner ℝ (mgradient (𝓡 2) (f τ) σ)
        (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)) τ := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) σ) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) σ
  have := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 2) σ)
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) σ)
  have hnorm_eq : ∀ s : ℝ, (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, (mvfderiv (𝓡 2) (f s) σ (b i)) ^ 2 := fun s ↦ by
    congr 1; rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_mgradient, inner_mgradient_right, sq]
  have hd_i (i) : HasDerivAt (fun s ↦ (mvfderiv (𝓡 2) (f s) σ (b i)) ^ 2)
      (((2 : ℕ) : ℝ) * mvfderiv (𝓡 2) (f τ) σ (b i) ^ (2 - 1) *
        mvfderiv (𝓡 2) (fun y ↦ deriv (fun r ↦ f r y) τ) σ (b i)) τ :=
    (TauCeti.Manifold.hasDerivAt_mvfderiv_apply (hf.of_le (by simp)) (b i)).fun_pow 2
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_i i).const_mul (1 / 2 : ℝ)
  have hrhs : (1 / 2 : ℝ) * ∑ i, ((2 : ℕ) : ℝ) * mvfderiv (𝓡 2) (f τ) σ (b i) ^ (2 - 1) *
      mvfderiv (𝓡 2) (fun y ↦ deriv (fun r ↦ f r y) τ) σ (b i) =
      inner ℝ (mgradient (𝓡 2) (f τ) σ)
        (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ) := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [← b.sum_inner_mul_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_mgradient, inner_mgradient_right]; ring
  rw [hrhs] at hsum; exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hnorm_eq)

private lemma contDiffAt_slice_tr {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ) :=
  contMDiffAt_iff_contDiffAt.mp (hψ.comp (τ, ρ) (contMDiffAt_id.prodMk contMDiffAt_const))

private lemma contMDiffAt_slice_ts {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ) :=
  hψ.comp (τ, σ) ((((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd) (τ, σ))

private theorem contMDiffOn_slice_deriv {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) (v : ℝ × ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ fderiv ℝ (fun z : ℝ × ℝ ↦ G (z, q.2)) q.1 v)
      (W ×ˢ Set.univ) := by
  have hsw₁ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) n
      (Prod.swap : UnitSphere2 × (ℝ × ℝ) → (ℝ × ℝ) × UnitSphere2) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hsw₂ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) m
      (Prod.swap : (ℝ × ℝ) × UnitSphere2 → UnitSphere2 × (ℝ × ℝ)) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hG_sw := hG.comp (hsw₁.contMDiffOn (s := Set.univ ×ˢ W)) fun _ hp ↦ ⟨hp.2, Set.mem_univ _⟩
  have hA : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent m
      (fun p : UnitSphere2 × (ℝ × ℝ) ↦ (TotalSpace.mk' (ℝ × ℝ) p.2
        (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p.2) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
      (Set.univ ×ˢ W) :=
    (((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ ↦ v)).2 contDiff_const).comp
      contMDiff_snd).contMDiffOn
  exact ((hG_sw.contMDiffOn_mvfderiv_snd_apply (isOpen_univ.prod hW) hA hmn).comp
    (hsw₂.contMDiffOn (s := W ×ˢ Set.univ)) fun _ hq ↦ ⟨Set.mem_univ _, hq.1⟩).congr
    fun _ _ ↦ (TauCeti.mvfderiv_eq_fderiv_apply _ _ _).symm

private lemma contMDiffOn_slice_deriv_fst {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ deriv (fun s ↦ G ((s, q.1.2), q.2)) q.1.1)
      (W ×ˢ Set.univ) :=
  (contMDiffOn_slice_deriv hmn hW hG (1, 0)).congr fun q hq ↦
    hasDerivAt_fderiv_slice_fst ((contMDiffAt_iff_contDiffAt.mp (((hG.contMDiffAt
      ((hW.prod isOpen_univ).mem_nhds hq)).comp q.1 (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
      (le_trans (by simp) hmn))).differentiableAt one_ne_zero) |>.deriv

private lemma contMDiffOn_slice_deriv_snd {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ deriv (fun r ↦ G ((q.1.1, r), q.2)) q.1.2)
      (W ×ˢ Set.univ) :=
  (contMDiffOn_slice_deriv hmn hW hG (0, 1)).congr fun q hq ↦
    hasDerivAt_fderiv_slice_snd ((contMDiffAt_iff_contDiffAt.mp (((hG.contMDiffAt
      ((hW.prod isOpen_univ).mem_nhds hq)).comp q.1 (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
      (le_trans (by simp) hmn))).differentiableAt one_ne_zero) |>.deriv

private theorem continuousOn_prod_inner_mgradient {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G₁ G₂ : (ℝ × ℝ) × UnitSphere2 → ℝ}
    (hG₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G₁ (W ×ˢ Set.univ))
    (hG₂ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G₂ (W ×ˢ Set.univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      inner ℝ (mgradient (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2)
        (mgradient (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2)) (W ×ˢ Set.univ) := by
  let _ : IsManifold (𝓡 2) ((0 : ℕ∞ω) + 1) UnitSphere2 := IsManifold.of_le le_top
  let _ : IsContMDiffRiemannianBundle (𝓡 2) (0 : ℕ∞ω) (EuclideanSpace ℝ (Fin 2))
      (fun x : UnitSphere2 ↦ TangentSpace (𝓡 2) x) := IsContMDiffRiemannianBundle.of_le le_top
  intro ⟨p₀, a⟩ hp₀
  let Ua := (chartAt (EuclideanSpace ℝ (Fin 2)) a).source
  have hW_prod : IsOpen (W ×ˢ Ua) := hW.prod (chartAt (EuclideanSpace ℝ (Fin 2)) a).open_source
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) 0 Prod.snd (W ×ˢ Ua) :=
    contMDiff_snd.contMDiffOn
  have hcomp_eval (G : (ℝ × ℝ) × UnitSphere2 → ℝ)
      (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G (W ×ˢ Set.univ)) j :
      ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ mvfderiv (𝓡 2) (fun σ ↦ G (q.1, σ)) q.2
        (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a j q.2)) (W ×ˢ Ua) := by
    have hf := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓡 2) (n := (0 : ℕ∞ω)) a j
    rw [TangentBundle.trivializationAt_baseSet] at hf
    have hG' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) ((0 : ℕ∞ω) + 1) G (W ×ˢ Ua) := by
      simpa only [zero_add] using hG.mono (Set.prod_mono_right (Set.subset_univ _))
    exact (hG'.contMDiffOn_mvfderiv_snd_apply hW_prod
      (hf.comp hsnd fun _ h ↦ h.2) le_rfl).continuousOn
  have hGinv i j : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) a q.2 i j) (W ×ˢ Ua) := by
    have hg :=
      Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 2) (n := (0 : ℕ∞ω)) a i j
    rw [TangentBundle.trivializationAt_baseSet] at hg
    exact (hg.comp hsnd fun _ h ↦ h.2).continuousOn
  have hcont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      ∑ i, (∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) a q.2 i j *
        mvfderiv (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a j q.2)) *
        mvfderiv (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a i q.2)) (W ×ˢ Ua) :=
    continuousOn_finsetSum _ fun i _ ↦ (continuousOn_finsetSum _ fun j _ ↦
      (hGinv i j).mul (hcomp_eval G₂ hG₂ j)).mul (hcomp_eval G₁ hG₁ i)
  have hcongr : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      inner ℝ (mgradient (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2)
        (mgradient (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2)) (W ×ˢ Ua) :=
    hcont.congr fun q hq ↦ by
      rw [inner_mgradient, mgradient_def,
        Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := 𝓡 2) a hq.2, map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact (hcongr.continuousAt (hW_prod.mem_nhds ⟨hp₀.1, mem_chart_source _ a⟩)).continuousWithinAt

private lemma continuousOn_integral_sphere {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {F : α × UnitSphere2 → ℝ} {s : Set α}
    (hs : IsCompact s) (hF : ContinuousOn F (s ×ˢ Set.univ)) :
    ContinuousOn (fun r ↦ ∫ σ : UnitSphere2, F (r, σ) ∂riemannianVolume (𝓡 2) UnitSphere2)
      s := by
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨C, hC⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn hF
  exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun _ hr ↦ (hF.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hr, Set.mem_univ _⟩).aestronglyMeasurable)
    (fun r hr ↦ Filter.Eventually.of_forall fun σ ↦ hC (r, σ) ⟨hr, Set.mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun _ ↦
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, Set.mem_univ _⟩)

private lemma hasDerivAt_integral_sphere {U K : Set ℝ} (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) {F F' : ℝ × UnitSphere2 → ℝ}
    (hF : ContinuousOn F (K ×ˢ Set.univ)) (hF' : ContinuousOn F' (K ×ˢ Set.univ))
    (hdiff : ∀ r ∈ U, ∀ σ : UnitSphere2, HasDerivAt (fun y ↦ F (y, σ)) (F' (r, σ)) r) :
    ∀ r ∈ U, HasDerivAt (fun y ↦ ∫ σ : UnitSphere2, F (y, σ) ∂riemannianVolume (𝓡 2) UnitSphere2)
      (∫ σ : UnitSphere2, F' (r, σ) ∂riemannianVolume (𝓡 2) UnitSphere2) r := fun r hr ↦ by
  have : CompactSpace UnitSphere2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨C, hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hF'
  have hFc : ∀ y ∈ U, Continuous (fun σ : UnitSphere2 ↦ F (y, σ)) := fun y hy ↦
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hUK hy, Set.mem_univ _⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hr)
    (Filter.eventually_of_mem (hU.mem_nhds hr) fun y hy ↦ (hFc y hy).aestronglyMeasurable)
    ((hFc r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hUK hr, Set.mem_univ _⟩).aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ y hy ↦ hC (y, σ) ⟨hUK hy, Set.mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun σ y hy ↦ hdiff y hy σ)).2

private lemma continuousOn_homotheticEnergySource (p : ℕ) (R : ℝ) {ψ : SphField} {s : Set (ℝ × ℝ)}
    (hψ : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (s ×ˢ Set.univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      homotheticEnergySource p R ψ q.1.1 q.1.2 q.2) (s ×ˢ Set.univ) := by
  have hc_Om : Continuous (fun q : (ℝ × ℝ) × UnitSphere2 ↦ homotheticOmega R q.1.1 q.1.2) := by
    simp_rw [homotheticOmega_def]; fun_prop
  exact ((((continuousOn_const (c := ((p : ℝ) - 3) / ((p : ℝ) + 1))).mul
    ((continuous_snd.comp continuous_fst).continuousOn.pow 2)).mul
    (hc_Om.continuousOn.pow (p - 3))).mul (hψ.pow (p + 1))).congr fun _ _ ↦ by
      simp only [homotheticEnergySource_apply]; rfl

/-- Divergence form of `ρ² · homotheticWaveLHS` in `(τ, ρ)` and on `S²`. -/
theorem homotheticWaveLHS_divergence_form {p : ℕ} (hp : 3 ≤ p) (R : ℝ) (ψ : SphField)
    {τ ρ : ℝ} (hρ : ρ ≠ 0) (σ : UnitSphere2)
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    ρ ^ 2 * homotheticWaveLHS p R ψ τ ρ σ =
      deriv (fun s ↦ -ρ ^ 2 * (deriv (fun u ↦ ψ u ρ σ) s + ρ * deriv (fun r ↦ ψ s r σ) ρ)) τ +
        deriv (fun r ↦ r ^ 2 * (1 - r ^ 2) * deriv (fun y ↦ ψ τ y σ) r -
          r ^ 3 * deriv (fun s ↦ ψ s r σ) τ) ρ +
        laplaceBeltrami (𝓡 2) (ψ τ ρ) σ - 2 * ρ ^ 2 * ψ τ ρ σ +
        ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hdτ := ((hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).fun_add
    ((hasDerivAt_deriv_slice_snd_fst (u := fun s r ↦ ψ s r σ) htr).const_mul ρ)).const_mul
      (-(ρ ^ 2))
  have hc1 := (hasDerivAt_pow 2 ρ).fun_mul
    ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ))
  have hdρ := (hc1.fun_mul (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr)).fun_sub
    ((hasDerivAt_pow 3 ρ).fun_mul (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr))
  rw [hdτ.deriv, hdρ.deriv, homotheticWaveLHS_apply,
    (hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr).deriv,
    TauCeti.fderiv_fderiv_apply_comm htr (by simp) (0, 1) (1, 0)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hρ]; ring

/-- Product-rule identity (`eq:id-time`): `ρ² ψ_τ ψ_{ττ} = ∂_τ((ρ²/2) ψ_τ²)`. -/
theorem homothetic_id_time (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    ρ ^ 2 * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun s ↦ deriv (fun u ↦ ψ u ρ σ) s) τ =
      deriv (fun s ↦ (ρ ^ 2 / 2) * (deriv (fun u ↦ ψ u ρ σ) s) ^ 2) τ := by
  rw [(((hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).fun_pow 2).const_mul
      (ρ ^ 2 / 2)).deriv,
    (hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Product-rule identity (`eq:id-cross`): `2 ρ³ ψ_τ ψ_{τρ} + 3 ρ² ψ_τ² = ∂_ρ(ρ³ ψ_τ²)`. -/
theorem homothetic_id_cross (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    2 * ρ ^ 3 * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
        3 * ρ ^ 2 * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 =
      deriv (fun r ↦ r ^ 3 * (deriv (fun s ↦ ψ s r σ) τ) ^ 2) ρ := by
  rw [((hasDerivAt_pow 3 ρ).fun_mul
      ((hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).fun_pow 2)).deriv,
    (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Product-rule identity (`eq:id-radial`). -/
theorem homothetic_id_radial (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    -(ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun s ↦ ψ s ρ σ) τ *
        deriv (fun r ↦ deriv (fun y ↦ ψ τ y σ) r) ρ) -
        (2 * ρ - 4 * ρ ^ 3) * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ =
      -deriv (fun r ↦ r ^ 2 * (1 - r ^ 2) * deriv (fun s ↦ ψ s r σ) τ *
          deriv (fun y ↦ ψ τ y σ) r) ρ +
        ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ *
          deriv (fun y ↦ ψ τ y σ) ρ := by
  have hc := (hasDerivAt_pow 2 ρ).fun_mul
    ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ))
  rw [((hc.fun_mul (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr)).fun_mul
      (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr)).deriv,
    (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Product-rule identity (`eq:id-radial2`). -/
theorem homothetic_id_radial2 (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun s ↦ deriv (fun r ↦ ψ s r σ) ρ) τ *
        deriv (fun r ↦ ψ τ r σ) ρ =
      deriv (fun s ↦ (ρ ^ 2 * (1 - ρ ^ 2) / 2) * (deriv (fun r ↦ ψ s r σ) ρ) ^ 2) τ := by
  rw [(((hasDerivAt_deriv_slice_snd_fst (u := fun s r ↦ ψ s r σ) htr).fun_pow 2).const_mul
      (ρ ^ 2 * (1 - ρ ^ 2) / 2)).deriv,
    (hasDerivAt_deriv_slice_snd_fst (u := fun s r ↦ ψ s r σ) htr).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Time derivative of `Ω^{p-3}`: `∂_τ (Ω^{p-3}) = -(p - 3) Ω^{p-3}` for `3 ≤ p`. -/
theorem deriv_homotheticOmega_pow {p : ℕ} (hp : 3 ≤ p) (R τ ρ : ℝ) :
    HasDerivAt (fun s ↦ homotheticOmega R s ρ ^ (p - 3))
      (-((p : ℝ) - 3) * homotheticOmega R τ ρ ^ (p - 3)) τ := by
  have hOm : HasDerivAt (fun s ↦ homotheticOmega R s ρ) (-homotheticOmega R τ ρ) τ :=
    (((hasDerivAt_neg τ).exp).const_mul ((1 - ρ ^ 2) / (2 * R))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [homotheticOmega_apply]) |>.congr_deriv
      (by rw [homotheticOmega_apply]; ring)
  rcases hk : p - 3 with _ | k
  · have hp3 : p = 3 := by omega
    subst hp3; simpa using hasDerivAt_const τ (1 : ℝ)
  · have hpk : (p : ℝ) - 3 = (k : ℝ) + 1 := by
      have : p = k + 4 := by omega
      rw [this]; push_cast; ring
    refine (hOm.fun_pow (k + 1)).congr_deriv ?_
    rw [hpk, pow_succ]; push_cast; ring

/-- Nonlinear potential product-rule identity (`eq:homothetic-local-balance`). -/
theorem homothetic_id_potential_nonlin {p : ℕ} (hp : 3 ≤ p) (R : ℝ) (ψ : SphField) {τ ρ : ℝ}
    {σ : UnitSphere2} (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    -(ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p * deriv (fun s ↦ ψ s ρ σ) τ) =
      -deriv (fun s ↦ (ρ ^ 2 / ((p : ℝ) + 1)) * homotheticOmega R s ρ ^ (p - 3) *
          (ψ s ρ σ) ^ (p + 1)) τ +
        (ρ ^ 2 / ((p : ℝ) + 1)) * deriv (fun s ↦ homotheticOmega R s ρ ^ (p - 3)) τ *
          (ψ τ ρ σ) ^ (p + 1) := by
  have hd :=
    (hasDerivAt_fderiv_slice_fst (htr.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hpow : HasDerivAt (fun s ↦ (ψ s ρ σ) ^ (p + 1))
      (((p : ℝ) + 1) * (ψ τ ρ σ) ^ p * deriv (fun s ↦ ψ s ρ σ) τ) τ := by
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hd.fun_pow (p + 1)
  have hprod : HasDerivAt (fun s ↦ (ρ ^ 2 / ((p : ℝ) + 1)) * homotheticOmega R s ρ ^ (p - 3) *
      (ψ s ρ σ) ^ (p + 1)) _ τ :=
    (((deriv_homotheticOmega_pow hp R τ ρ).fun_mul hpow).const_mul
      (ρ ^ 2 / ((p : ℝ) + 1))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hprod.deriv, (deriv_homotheticOmega_pow hp R τ ρ).deriv]
  field_simp [(by positivity : (p : ℝ) + 1 ≠ 0)]; ring

/-- Linear mass-potential product-rule identity: `2 ρ² ψ ψ_τ = ∂_τ(ρ² ψ²)`. -/
theorem homothetic_id_potential_lin (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    2 * ρ ^ 2 * ψ τ ρ σ * deriv (fun s ↦ ψ s ρ σ) τ =
      deriv (fun s ↦ ρ ^ 2 * (ψ s ρ σ) ^ 2) τ := by
  have hd :=
    (hasDerivAt_fderiv_slice_fst (htr.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  rw [((hd.fun_pow 2).const_mul (ρ ^ 2)).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Sphere energy identity on `UnitSphere2` (`eq:id-sphere`):
`-ψ_τ Δ_{S²} ψ = ∂_τ((1/2)|∇_{S²} ψ|²) + div_{S²}(-ψ_τ ∇_{S²} ψ)`. -/
theorem homothetic_id_sphere {f : ℝ → UnitSphere2 → ℝ} {τ : ℝ} {σ : UnitSphere2}
    (hf : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2 (Function.uncurry f) (τ, σ)) :
    -(deriv (fun s ↦ f s σ) τ * laplaceBeltrami (𝓡 2) (f τ) σ) =
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2) τ +
        divergence (𝓡 2) (fun y ↦ (-(deriv (fun s ↦ f s y) τ)) • mgradient (𝓡 2) (f τ) y) σ := by
  let _ : IsManifold (𝓡 2) (1 + 1) UnitSphere2 := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
  have hfτ : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (f τ) σ := hf.comp σ (contMDiffAt_const.prodMk contMDiffAt_id)
  have hgrad := contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hfτ)
  have hdt := TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry hf (m := 1) (by norm_num)
  have hdt_neg : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y ↦ -deriv (fun s ↦ f s y) τ) σ := by
    simpa only [Pi.neg_def] using hdt.neg.mdifferentiableAt one_ne_zero
  have hdiv' := TauCeti.Manifold.divergence_smul_function (𝓡 2) (fun y ↦ -deriv (fun s ↦ f s y) τ)
    (mgradient (𝓡 2) (f τ)) σ hdt_neg (hgrad.mdifferentiableAt one_ne_zero)
  have hmvf : mvfderiv (𝓡 2) (fun y ↦ -deriv (fun s ↦ f s y) τ) σ (mgradient (𝓡 2) (f τ) σ) =
      -(inner ℝ (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)
        (mgradient (𝓡 2) (f τ) σ)) := by
    rw [show (fun y ↦ -deriv (fun s ↦ f s y) τ) = -(fun y ↦ deriv (fun s ↦ f s y) τ) from rfl,
      mvfderiv_neg, neg_apply, inner_mgradient]
  rw [show (fun y ↦ -(deriv (fun s ↦ f s y) τ) • mgradient (𝓡 2) (f τ) y) =
      (fun y ↦ -deriv (fun s ↦ f s y) τ) • mgradient (𝓡 2) (f τ) from rfl,
    (hasDerivAt_half_norm_sq_mgradient hf).deriv, hdiv', hmvf, ← laplaceBeltrami_def,
    real_inner_comm (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)]; ring

private lemma hasDerivAt_homotheticEnergyDensity {p : ℕ} (hp : 3 ≤ p) (R : ℝ)
    {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ))
    (hts : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ)) :
    HasDerivAt (fun s ↦ homotheticEnergyDensity p R ψ s ρ σ)
      (ρ ^ 2 * (deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun u ↦ deriv (fun s ↦ ψ s ρ σ) u) τ +
          (1 - ρ ^ 2) * deriv (fun r ↦ ψ τ r σ) ρ *
            deriv (fun s ↦ deriv (fun r ↦ ψ s r σ) ρ) τ) +
        inner ℝ (mgradient (𝓡 2) (ψ τ ρ) σ)
          (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ ψ s ρ y) τ) σ) +
        2 * ρ ^ 2 * ψ τ ρ σ * deriv (fun s ↦ ψ s ρ σ) τ +
        homotheticEnergySource p R ψ τ ρ σ -
        ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p *
          deriv (fun s ↦ ψ s ρ σ) τ) τ := by
  have hd_τ :=
    (hasDerivAt_fderiv_slice_fst (htr.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hd_ττ :=
    (hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).differentiableAt.hasDerivAt
  have hd_ρτ :=
    (hasDerivAt_deriv_slice_snd_fst (u := fun s r ↦ ψ s r σ) htr).differentiableAt.hasDerivAt
  dsimp only at hd_τ hd_ττ hd_ρτ
  have hkin :=
    ((hd_ττ.fun_pow 2).fun_add ((hd_ρτ.fun_pow 2).const_mul (1 - ρ ^ 2))).const_mul (ρ ^ 2 / 2)
  have hpow : HasDerivAt (fun s ↦ (ψ s ρ σ) ^ (p + 1))
      (((p : ℝ) + 1) * (ψ τ ρ σ) ^ p * deriv (fun s ↦ ψ s ρ σ) τ) τ := by
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hd_τ.fun_pow (p + 1)
  have hnonlin :=
    ((deriv_homotheticOmega_pow hp R τ ρ).fun_mul hpow).const_mul (ρ ^ 2 / ((p : ℝ) + 1))
  have hcomb := ((hkin.fun_add (hasDerivAt_half_norm_sq_mgradient hts)).fun_add
    ((hd_τ.fun_pow 2).const_mul (ρ ^ 2))).fun_sub hnonlin
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp only [homotheticEnergyDensity_apply]; ring)).congr_deriv ?_
  simp only [homotheticEnergySource_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [(by positivity : (p : ℝ) + 1 ≠ 0)]; ring

/-- Local homothetic energy balance with source (`eq:homothetic-local-balance`):
`∂_τ e + ∂_ρ j_ρ + div_{S²} j_{S²} - s = -(ρ² ψ_τ) · homotheticWaveLHS`. -/
theorem homothetic_local_balance_identity {p : ℕ} (hp : 3 ≤ p) {R : ℝ} {ψ : SphField}
    {τ ρ : ℝ} {σ : UnitSphere2} (hρ : ρ ≠ 0)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    deriv (fun s ↦ homotheticEnergyDensity p R ψ s ρ σ) τ +
      deriv (fun r ↦ homotheticRadialFlux ψ τ r σ) ρ +
      divergence (𝓡 2) (homotheticAngularFlux ψ τ ρ) σ -
      homotheticEnergySource p R ψ τ ρ σ =
      -(ρ ^ 2 * deriv (fun s ↦ ψ s ρ σ) τ) * homotheticWaveLHS p R ψ τ ρ σ := by
  have htr := contDiffAt_slice_tr hψ; have hts := contMDiffAt_slice_ts hψ
  have hd_τρ :=
    (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).differentiableAt.hasDerivAt
  have hd_ρρ :=
    (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr).differentiableAt.hasDerivAt
  have hdens := hasDerivAt_homotheticEnergyDensity hp R htr hts
  have hflux1 := (hasDerivAt_pow 3 ρ).fun_mul (hd_τρ.fun_pow 2)
  have hflux2 := ((hasDerivAt_pow 2 ρ).fun_mul
    ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ))).fun_mul (hd_τρ.fun_mul hd_ρρ)
  have hflux : HasDerivAt (fun r ↦ homotheticRadialFlux ψ τ r σ) _ ρ :=
    (hflux1.fun_sub hflux2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp only [homotheticRadialFlux_apply]; ring)
  have hsphere' : divergence (𝓡 2) (homotheticAngularFlux ψ τ ρ) σ =
      -(deriv (fun s ↦ ψ s ρ σ) τ * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ) -
        deriv (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (ψ s ρ) σ‖ ^ 2) τ := by
    rw [homotheticAngularFlux_def]; linarith [homothetic_id_sphere hts]
  rw [hdens.deriv, hflux.deriv, hsphere', (hasDerivAt_half_norm_sq_mgradient hts).deriv,
    homotheticWaveLHS_apply,
    (hasDerivAt_deriv_slice_fst_fst (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_fst_snd (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_snd_fst (u := fun s r ↦ ψ s r σ) htr).deriv,
    (hasDerivAt_deriv_slice_snd_snd (u := fun s r ↦ ψ s r σ) htr).deriv,
    TauCeti.fderiv_fderiv_apply_comm htr (by simp) (0, 1) (1, 0)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hρ]; ring

/-- On solutions of `homotheticWaveLHS p R ψ τ ρ σ = 0`, the local balance law
`∂_τ e + ∂_ρ j_ρ + div_{S²} j_{S²} = s` holds (`eq:homothetic-local-balance`). -/
theorem homothetic_local_balance_of_sol {p : ℕ} (hp : 3 ≤ p) {R : ℝ} {ψ : SphField}
    {τ ρ : ℝ} {σ : UnitSphere2} (hρ : ρ ≠ 0)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ))
    (hsol : homotheticWaveLHS p R ψ τ ρ σ = 0) :
    deriv (fun s ↦ homotheticEnergyDensity p R ψ s ρ σ) τ +
      deriv (fun r ↦ homotheticRadialFlux ψ τ r σ) ρ +
      divergence (𝓡 2) (homotheticAngularFlux ψ τ ρ) σ =
      homotheticEnergySource p R ψ τ ρ σ := by
  have h := homothetic_local_balance_identity hp (R := R) hρ hψ
  rw [hsol, mul_zero] at h; exact sub_eq_zero.mp h

/-- For `p = 3` (conformal cubic case), the energy-balance source `s` vanishes identically. -/
theorem homotheticEnergySource_three (R : ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) :
    homotheticEnergySource 3 R ψ τ ρ σ = 0 := by simp [homotheticEnergySource_apply]

/-- For odd `p ≥ 3`, `R > 0`, and `|ρ| ≤ 1`, the source `s(τ, ρ, σ)` is nonnegative. -/
theorem homotheticEnergySource_nonneg {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) {R : ℝ}
    (hR : 0 < R) (ψ : SphField) (τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ : UnitSphere2) :
    0 ≤ homotheticEnergySource p R ψ τ ρ σ := by
  rw [homotheticEnergySource_apply]
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hOm : 0 ≤ homotheticOmega R τ ρ := by
    rw [homotheticOmega_apply]; obtain ⟨h1, h2⟩ := abs_le.mp hρ
    exact mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (exp_pos _).le
  obtain ⟨k, rfl⟩ := hp_odd
  have hp1 : 0 ≤ (ψ τ ρ σ) ^ (2 * k + 1 + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _))
    (pow_nonneg hOm _)) hp1

/-- The homothetic radial energy flux vanishes at the origin `ρ = 0`. -/
theorem homotheticRadialFlux_zero (ψ : SphField) (τ : ℝ) (σ : UnitSphere2) :
    homotheticRadialFlux ψ τ 0 σ = 0 := by simp [homotheticRadialFlux_apply]

/-- At `ℐ⁺` (`ρ = 1`), the homothetic radial flux equals `(∂_τ ψ(τ, 1, σ))²`. -/
theorem homotheticRadialFlux_one (ψ : SphField) (τ : ℝ) (σ : UnitSphere2) :
    homotheticRadialFlux ψ τ 1 σ = (deriv (fun s ↦ ψ s 1 σ) τ) ^ 2 := by
  simp [homotheticRadialFlux_apply]

private lemma contMDiff_homotheticAngularFlux {ψ : SphField} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    {τ ρ : ℝ} (hmem : (τ, ρ) ∈ W) :
    ContMDiff (𝓡 2) (𝓡 2).tangent 1 (T% (homotheticAngularFlux ψ τ ρ)) := by
  let _ : IsManifold (𝓡 2) (1 + 1) UnitSphere2 := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
  have hts : ∀ σ : UnitSphere2, ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ) := fun σ ↦
    contMDiffAt_slice_ts (hψ.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hmem, Set.mem_univ _⟩))
  have hgrad : ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (fun y ↦ (⟨y, mgradient (𝓡 2) (ψ τ ρ) y⟩ : TangentBundle (𝓡 2) UnitSphere2)) := fun σ ↦
    contMDiffAt_mgradient (n := 1) (by
      simpa only [one_add_one_eq_two, Function.uncurry, Function.comp_def] using
        (hts σ).comp σ (contMDiffAt_const.prodMk contMDiffAt_id))
  have hdt : ContMDiff (𝓡 2) 𝓘(ℝ) 1 (fun y ↦ -deriv (fun s ↦ ψ s ρ y) τ) := fun σ ↦
    (TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry (hts σ) (m := 1) (by norm_num)).neg
  rw [homotheticAngularFlux_def]; exact hdt.smul_section hgrad

/-- Global differential homothetic energy balance law (`eq:homothetic-local-balance` integrated). -/
theorem hasDerivAt_homotheticEnergy {p : ℕ} (hp : 3 ≤ p) (R : ℝ) {ψ : SphField} {τ₀ : ℝ}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_mem : {τ₀} ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ σ : UnitSphere2, homotheticWaveLHS p R ψ τ₀ ρ σ = 0) :
    HasDerivAt (homotheticEnergy p R ψ)
      (-(∫ σ : UnitSphere2, (deriv (fun s ↦ ψ s 1 σ) τ₀) ^ 2
          ∂riemannianVolume (𝓡 2) UnitSphere2) +
        ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ
          ∂riemannianVolume (𝓡 2) UnitSphere2) τ₀ := by
  have : CompactSpace UnitSphere2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  let μ := riemannianVolume (𝓡 2) UnitSphere2
  obtain ⟨u, v, huo, _, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hW_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds (hu (Set.mem_singleton τ₀)))
  set δ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hK : closedBall τ₀ δ ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun _ hz ↦
    huv ⟨hball (closedBall_subset_ball (half_lt_self hε) hz.1), hv hz.2⟩
  let KU : Set ((ℝ × ℝ) × UnitSphere2) := (closedBall τ₀ δ ×ˢ Icc (0 : ℝ) 1) ×ˢ Set.univ
  have hKU_sub : KU ⊆ W ×ˢ Set.univ := fun q hq ↦ ⟨hK hq.1, Set.mem_univ _⟩
  let ψτ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψ s q.1.2 q.2) q.1.1
  let ψρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψ q.1.1 r q.2) q.1.2
  let ψττ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψτ ((s, q.1.2), q.2)) q.1.1
  let ψρτ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψρ ((s, q.1.2), q.2)) q.1.1
  let ψτρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψτ ((q.1.1, r), q.2)) q.1.2
  let ψρρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψρ ((q.1.1, r), q.2)) q.1.2
  have hψ_c0 : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) KU :=
    hψ.continuousOn.mono hKU_sub
  have hψτ_c1 := contMDiffOn_slice_deriv_fst (n := 2) (m := 1) (by norm_num) hW hψ
  have hψρ_c1 := contMDiffOn_slice_deriv_snd (n := 2) (m := 1) (by norm_num) hW hψ
  have hψτ_c0 : ContinuousOn ψτ KU := hψτ_c1.continuousOn.mono hKU_sub
  have hψρ_c0 : ContinuousOn ψρ KU := hψρ_c1.continuousOn.mono hKU_sub
  have hψττ_c0 : ContinuousOn ψττ KU :=
    (contMDiffOn_slice_deriv_fst (n := 1) (m := 0) (by norm_num) hW hψτ_c1).continuousOn.mono
      hKU_sub
  have hψρτ_c0 : ContinuousOn ψρτ KU :=
    (contMDiffOn_slice_deriv_fst (n := 1) (m := 0) (by norm_num) hW hψρ_c1).continuousOn.mono
      hKU_sub
  have hψτρ_c0 :=
    (contMDiffOn_slice_deriv_snd (n := 1) (m := 0) (by norm_num) hW hψτ_c1).continuousOn
  have hψρρ_c0 :=
    (contMDiffOn_slice_deriv_snd (n := 1) (m := 0) (by norm_num) hW hψρ_c1).continuousOn
  have hgrad_sq_c0 : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      ‖mgradient (𝓡 2) (ψ q.1.1 q.1.2) q.2‖ ^ 2) KU :=
    ((continuousOn_prod_inner_mgradient hW (hψ.of_le (by norm_num))
      (hψ.of_le (by norm_num))).congr fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm).mono hKU_sub
  have hgrad_dt_c0 : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      inner ℝ (mgradient (𝓡 2) (ψ q.1.1 q.1.2) q.2)
        (mgradient (𝓡 2) (fun σ' ↦ ψτ ((q.1, σ'))) q.2)) KU :=
    (continuousOn_prod_inner_mgradient hW (hψ.of_le (by norm_num)) hψτ_c1).mono hKU_sub
  let de : ℝ → ℝ → UnitSphere2 → ℝ := fun τ ρ σ ↦
    ρ ^ 2 * (ψτ ((τ, ρ), σ) * ψττ ((τ, ρ), σ) + (1 - ρ ^ 2) * ψρ ((τ, ρ), σ) * ψρτ ((τ, ρ), σ)) +
      inner ℝ (mgradient (𝓡 2) (ψ τ ρ) σ) (mgradient (𝓡 2) (fun σ' ↦ ψτ ((τ, ρ), σ')) σ) +
      2 * ρ ^ 2 * ψ τ ρ σ * ψτ ((τ, ρ), σ) + homotheticEnergySource p R ψ τ ρ σ -
      ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p * ψτ ((τ, ρ), σ)
  have hc_ρ : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ q.1.2) KU :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hc_Om : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ homotheticOmega R q.1.1 q.1.2) KU :=
    (by simp_rw [homotheticOmega_def]; fun_prop :
      Continuous fun q : (ℝ × ℝ) × UnitSphere2 ↦ homotheticOmega R q.1.1 q.1.2).continuousOn
  have hs_cont := continuousOn_homotheticEnergySource p R hψ_c0
  have he_cont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      homotheticEnergyDensity p R ψ q.1.1 q.1.2 q.2) KU :=
    ((((((hc_ρ.pow 2).div_const 2).mul ((hψτ_c0.pow 2).add
        ((continuousOn_const.sub (hc_ρ.pow 2)).mul (hψρ_c0.pow 2)))).add
      ((continuousOn_const.mul hgrad_sq_c0))).add ((hc_ρ.pow 2).mul (hψ_c0.pow 2))).sub
      ((((hc_ρ.pow 2).div_const ((p : ℝ) + 1)).mul (hc_Om.pow (p - 3))).mul
        (hψ_c0.pow (p + 1)))).congr fun _ _ ↦ by simp only [homotheticEnergyDensity_apply]; rfl
  have hde_cont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ de q.1.1 q.1.2 q.2) KU :=
    (((((hc_ρ.pow 2).mul ((hψτ_c0.mul hψττ_c0).add
        (((continuousOn_const.sub (hc_ρ.pow 2)).mul hψρ_c0).mul hψρτ_c0))).add hgrad_dt_c0).add
      (((continuousOn_const.mul (hc_ρ.pow 2)).mul hψ_c0).mul hψτ_c0)).add hs_cont).sub
      ((((hc_ρ.pow 2).mul (hc_Om.pow (p - 3))).mul (hψ_c0.pow p)).mul hψτ_c0)
  obtain ⟨Cde, hCde⟩ :=
    (((isCompact_closedBall τ₀ δ).prod isCompact_Icc).prod
      isCompact_univ).exists_bound_of_continuousOn hde_cont
  have he_diff : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ ball τ₀ δ, ∀ σ : UnitSphere2,
      HasDerivAt (fun s ↦ homotheticEnergyDensity p R ψ s ρ σ) (de τ ρ σ) τ := fun ρ hρ τ hτ σ ↦ by
    have hψ_at := hψ.contMDiffAt (x := ((τ, ρ), σ))
      ((hW.prod isOpen_univ).mem_nhds ⟨hK ⟨ball_subset_closedBall hτ, hρ⟩, Set.mem_univ _⟩)
    exact hasDerivAt_homotheticEnergyDensity hp R (contDiffAt_slice_tr hψ_at)
      (contMDiffAt_slice_ts hψ_at)
  have hinner_diff : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ ball τ₀ δ,
      HasDerivAt (fun s ↦ ∫ σ : UnitSphere2, homotheticEnergyDensity p R ψ s ρ σ ∂μ)
        (∫ σ : UnitSphere2, de τ ρ σ ∂μ) τ := fun ρ hρ ↦
    hasDerivAt_integral_sphere isOpen_ball (isCompact_closedBall τ₀ δ) ball_subset_closedBall
      (he_cont.comp (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦
        ((q.1, ρ), q.2)).continuousOn fun _ hq ↦ ⟨⟨hq.1, hρ⟩, Set.mem_univ _⟩)
      (hde_cont.comp (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦
        ((q.1, ρ), q.2)).continuousOn fun _ hq ↦ ⟨⟨hq.1, hρ⟩, Set.mem_univ _⟩)
      (fun τ hτ σ ↦ he_diff ρ hρ τ hτ σ)
  have he_ρ_cont : ∀ τ ∈ ball τ₀ δ, ContinuousOn
      (fun ρ ↦ ∫ σ : UnitSphere2, homotheticEnergyDensity p R ψ τ ρ σ ∂μ) (Icc 0 1) := fun τ hτ ↦
    continuousOn_integral_sphere isCompact_Icc <| he_cont.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ, q.1), q.2)).continuousOn
      fun _ hq ↦ ⟨⟨ball_subset_closedBall hτ, hq.1⟩, Set.mem_univ _⟩
  have hde_ρ_cont : ContinuousOn (fun ρ ↦ ∫ σ : UnitSphere2, de τ₀ ρ σ ∂μ) (Icc 0 1) :=
    continuousOn_integral_sphere isCompact_Icc <| hde_cont.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ₀, q.1), q.2)).continuousOn
      fun _ hq ↦ ⟨⟨mem_closedBall_self hδ.le, hq.1⟩, Set.mem_univ _⟩
  have houter : HasDerivAt (homotheticEnergy p R ψ)
      (∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, de τ₀ ρ σ ∂μ) τ₀ := by
    have hρIcc : ∀ {ρ}, ρ ∈ Set.uIoc (0 : ℝ) 1 → ρ ∈ Icc (0 : ℝ) 1 := fun hρ ↦ by
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hρ; exact Ioc_subset_Icc_self hρ
    refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds τ₀ hδ) (Filter.eventually_of_mem (ball_mem_nhds τ₀ hδ) fun τ hτ ↦
        ((he_ρ_cont τ hτ).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
          |>.aestronglyMeasurable measurableSet_uIoc)
      ((he_ρ_cont τ₀ (mem_ball_self hδ)).intervalIntegrable_of_Icc zero_le_one)
      ((hde_ρ_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun ρ hρ τ hτ ↦ ?_)
      (intervalIntegrable_const (c := Cde * μ.real Set.univ))
      (Filter.Eventually.of_forall fun ρ hρ τ hτ ↦
        hinner_diff ρ (hρIcc hρ) τ hτ)).2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ homotheticEnergy_apply p R ψ τ)
    have hc : Continuous (fun σ : UnitSphere2 ↦ de τ ρ σ) := hde_cont.comp_continuous
      (by fun_prop : Continuous fun σ : UnitSphere2 ↦ ((τ, ρ), σ))
      fun _ ↦ ⟨⟨ball_subset_closedBall hτ, hρIcc hρ⟩, Set.mem_univ _⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ σ : UnitSphere2, ‖de τ ρ σ‖ ∂μ ≤ ∫ _ : UnitSphere2, Cde ∂μ :=
          integral_mono
            (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const Cde) fun σ ↦
            hCde ((τ, ρ), σ) ⟨⟨ball_subset_closedBall hτ, hρIcc hρ⟩, Set.mem_univ _⟩
      _ = Cde * μ.real Set.univ := by simp [mul_comm]
  let jρ : ℝ × UnitSphere2 → ℝ := fun q ↦ homotheticRadialFlux ψ τ₀ q.1 q.2
  let djρ : ℝ × UnitSphere2 → ℝ := fun q ↦
    3 * q.1 ^ 2 * (ψτ ((τ₀, q.1), q.2)) ^ 2 + q.1 ^ 3 * (2 * ψτ ((τ₀, q.1), q.2) *
      ψτρ ((τ₀, q.1), q.2)) - ((2 * q.1 - 4 * q.1 ^ 3) * (ψτ ((τ₀, q.1), q.2) *
        ψρ ((τ₀, q.1), q.2)) + q.1 ^ 2 * (1 - q.1 ^ 2) * (ψτρ ((τ₀, q.1), q.2) *
          ψρ ((τ₀, q.1), q.2) + ψτ ((τ₀, q.1), q.2) * ψρρ ((τ₀, q.1), q.2)))
  have hj_at : ∀ r ∈ Icc (0 : ℝ) 1, ∀ σ : UnitSphere2,
      HasDerivAt (fun y ↦ jρ (y, σ)) (djρ (r, σ)) r := fun r hr σ ↦ by
    have htr := contDiffAt_slice_tr (hψ.contMDiffAt (x := ((τ₀, r), σ))
      ((hW.prod isOpen_univ).mem_nhds ⟨hW_mem ⟨rfl, hr⟩, Set.mem_univ _⟩))
    have hd_τρ :=
      (hasDerivAt_deriv_slice_fst_snd (u := fun s y ↦ ψ s y σ) htr).differentiableAt.hasDerivAt
    have hd_ρρ :=
      (hasDerivAt_deriv_slice_snd_snd (u := fun s y ↦ ψ s y σ) htr).differentiableAt.hasDerivAt
    have h1 := (hasDerivAt_pow 3 r).fun_mul (hd_τρ.fun_pow 2)
    have hc := (hasDerivAt_pow 2 r).fun_mul
      ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r))
    refine ((h1.fun_sub (hc.fun_mul (hd_τρ.fun_mul hd_ρρ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [jρ, homotheticRadialFlux_apply]; ring)).congr_deriv ?_
    simp only [djρ, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hp2 : ∀ {f : (ℝ × ℝ) × UnitSphere2 → ℝ}, ContinuousOn f (W ×ˢ Set.univ) →
      ContinuousOn (fun q : ℝ × UnitSphere2 ↦ f ((τ₀, q.1), q.2)) (Icc 0 1 ×ˢ Set.univ) :=
    fun hf ↦ hf.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ₀, q.1), q.2)).continuousOn
      fun _ hq ↦ ⟨hW_mem ⟨rfl, hq.1⟩, Set.mem_univ _⟩
  have h1τ := hp2 hψτ_c1.continuousOn; have h1ρ := hp2 hψρ_c1.continuousOn
  have h2τρ := hp2 hψτρ_c0; have h2ρρ := hp2 hψρρ_c0
  have hf_p : ContinuousOn (fun q : ℝ × UnitSphere2 ↦ q.1) (Icc 0 1 ×ˢ Set.univ) :=
    continuous_fst.continuousOn
  have hj_cont : ContinuousOn jρ (Icc 0 1 ×ˢ Set.univ) :=
    ((hf_p.pow 3).mul (h1τ.pow 2) |>.sub (((hf_p.pow 2).mul
      ((continuousOn_const (c := (1 : ℝ))).sub (hf_p.pow 2))).mul (h1τ.mul h1ρ))).congr
      fun _ _ ↦ by
        simp only [jρ, homotheticRadialFlux_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        ring
  have hdj_cont : ContinuousOn djρ (Icc 0 1 ×ˢ Set.univ) :=
    ((((continuousOn_const (c := (3 : ℝ))).mul (hf_p.pow 2)).mul (h1τ.pow 2)).add
      ((hf_p.pow 3).mul (((continuousOn_const (c := (2 : ℝ))).mul h1τ).mul h2τρ))).sub
      (((((continuousOn_const (c := (2 : ℝ))).mul hf_p).sub
        ((continuousOn_const (c := (4 : ℝ))).mul (hf_p.pow 3))).mul (h1τ.mul h1ρ)).add
        (((hf_p.pow 2).mul ((continuousOn_const (c := (1 : ℝ))).sub (hf_p.pow 2))).mul
          ((h2τρ.mul h1ρ).add (h1τ.mul h2ρρ))))
  have hdj_ii : IntervalIntegrable (fun ρ ↦ ∫ σ : UnitSphere2, djρ (ρ, σ) ∂μ) volume 0 1 :=
    (continuousOn_integral_sphere isCompact_Icc hdj_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, djρ (ρ, σ) ∂μ) =
      ∫ σ : UnitSphere2, (deriv (fun s ↦ ψ s 1 σ) τ₀) ^ 2 ∂μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (continuousOn_integral_sphere isCompact_Icc hj_cont)
      (hasDerivAt_integral_sphere isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hj_cont hdj_cont
        fun r hr σ ↦ hj_at r (Ioo_subset_Icc_self hr) σ) hdj_ii,
      show (∫ σ : UnitSphere2, jρ (0, σ) ∂μ) = 0 by simp [jρ],
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ homotheticRadialFlux_one ψ τ₀ σ),
      sub_zero]
  have hde_int_eq : ∀ ρ ∈ Ioo (0 : ℝ) 1, (∫ σ : UnitSphere2, de τ₀ ρ σ ∂μ) =
      (∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ ∂μ) -
        (∫ σ : UnitSphere2, djρ (ρ, σ) ∂μ) := fun ρ hρ ↦ by
    have hpt : ∀ σ : UnitSphere2, de τ₀ ρ σ = homotheticEnergySource p R ψ τ₀ ρ σ -
        (djρ (ρ, σ) + divergence (𝓡 2) (homotheticAngularFlux ψ τ₀ ρ) σ) := fun σ ↦ by
      have hψ_at := hψ.contMDiffAt (x := ((τ₀, ρ), σ))
        ((hW.prod isOpen_univ).mem_nhds ⟨hW_mem ⟨rfl, Ioo_subset_Icc_self hρ⟩, Set.mem_univ _⟩)
      have hloc := homothetic_local_balance_of_sol hp hρ.1.ne' hψ_at (hpde ρ hρ σ)
      have hde_val := (he_diff ρ (Ioo_subset_Icc_self hρ) τ₀ (mem_ball_self hδ) σ).deriv
      rw [← hde_val, ← (hj_at ρ (Ioo_subset_Icc_self hρ) σ).deriv]; linarith [hloc]
    have hsmul := contMDiff_homotheticAngularFlux hW hψ (hW_mem ⟨rfl, Ioo_subset_Icc_self hρ⟩)
    have hj_int : Integrable (fun σ ↦ djρ (ρ, σ)) μ :=
      (hdj_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨Ioo_subset_Icc_self hρ, Set.mem_univ _⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hs_int : Integrable (fun σ ↦ homotheticEnergySource p R ψ τ₀ ρ σ) μ :=
      (hs_cont.comp_continuous (by fun_prop : Continuous fun σ : UnitSphere2 ↦ ((τ₀, ρ), σ))
        fun _ ↦ ⟨⟨mem_closedBall_self hδ.le, Ioo_subset_Icc_self hρ⟩, Set.mem_univ _⟩)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiv_int :=
      TauCeti.Manifold.integrable_divergence hsmul (HasCompactSupport.of_compactSpace _)
    have hsum_int : Integrable (fun σ ↦
        djρ (ρ, σ) + divergence (𝓡 2) (homotheticAngularFlux ψ τ₀ ρ) σ) μ :=
      hj_int.add hdiv_int
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hs_int hsum_int, integral_add hj_int hdiv_int,
      TauCeti.Manifold.integral_divergence_eq_zero hsmul (HasCompactSupport.of_compactSpace _),
      add_zero]
  have hae_good : ∀ᵐ ρ ∂volume, ρ ∈ Set.uIoc (0 : ℝ) 1 → ρ ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with ρ hρ hI
    rw [uIoc_of_le zero_le_one] at hI; exact ⟨hI.1, lt_of_le_of_ne hI.2 hρ⟩
  have hs_ρ_cont : ContinuousOn
      (fun ρ ↦ ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ ∂μ) (Icc 0 1) :=
    continuousOn_integral_sphere isCompact_Icc <| hs_cont.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ₀, q.1), q.2)).continuousOn
      fun _ hq ↦ ⟨⟨mem_closedBall_self hδ.le, hq.1⟩, Set.mem_univ _⟩
  have hRHS_eq : (∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, de τ₀ ρ σ ∂μ) =
      -(∫ σ : UnitSphere2, (deriv (fun s ↦ ψ s 1 σ) τ₀) ^ 2 ∂μ) +
        ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ ∂μ := by
    rw [intervalIntegral.integral_congr_ae (hae_good.mono fun ρ hρ hI ↦ hde_int_eq ρ (hρ hI)),
      intervalIntegral.integral_sub (hs_ρ_cont.intervalIntegrable_of_Icc zero_le_one) hdj_ii, hftc]
    ring
  rwa [hRHS_eq] at houter

/-- Integrated homothetic energy balance (`eq:homothetic-integrated-balance`). -/
theorem homotheticEnergy_sub_eq {p : ℕ} (hp : 3 ≤ p) (R : ℝ) {ψ : SphField} {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_mem : Icc τ₁ τ₂ ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ s ∈ Icc τ₁ τ₂, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ σ : UnitSphere2,
      homotheticWaveLHS p R ψ s ρ σ = 0) :
    homotheticEnergy p R ψ τ₂ - homotheticEnergy p R ψ τ₁ =
      -(∫ s in τ₁..τ₂, ∫ σ : UnitSphere2, (deriv (fun u ↦ ψ u 1 σ) s) ^ 2
          ∂riemannianVolume (𝓡 2) UnitSphere2) +
        ∫ s in τ₁..τ₂, ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, homotheticEnergySource p R ψ s ρ σ
          ∂riemannianVolume (𝓡 2) UnitSphere2 := by
  let μ := riemannianVolume (𝓡 2) UnitSphere2
  have hderiv : ∀ s ∈ uIcc τ₁ τ₂, HasDerivAt (homotheticEnergy p R ψ)
      (-(∫ σ : UnitSphere2, (deriv (fun u ↦ ψ u 1 σ) s) ^ 2 ∂μ) +
        ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2, homotheticEnergySource p R ψ s ρ σ ∂μ) s := by
    intro s hs; rw [uIcc_of_le hτ] at hs
    exact hasDerivAt_homotheticEnergy hp R hW
      (fun _ hq ↦ hW_mem ⟨Set.mem_singleton_iff.mp hq.1 ▸ hs, hq.2⟩) hψ (hpde s hs)
  have hψτ_c0 := (contMDiffOn_slice_deriv_fst (n := 2) (m := 1) (by norm_num) hW hψ).continuousOn
  have hflux_cont : ContinuousOn (fun q : ℝ × UnitSphere2 ↦ (deriv (fun u ↦ ψ u 1 q.2) q.1) ^ 2)
      (Icc τ₁ τ₂ ×ˢ Set.univ) :=
    (hψτ_c0.comp (((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (s := Icc τ₁ τ₂ ×ˢ Set.univ))
      fun _ hq ↦ ⟨hW_mem ⟨hq.1, right_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩).pow 2
  have hflux_ii : IntervalIntegrable (fun s ↦ -(∫ σ : UnitSphere2,
      (deriv (fun u ↦ ψ u 1 σ) s) ^ 2 ∂μ)) volume τ₁ τ₂ :=
    ((continuousOn_integral_sphere isCompact_Icc hflux_cont).neg).intervalIntegrable_of_Icc hτ
  have hψ_sub : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2)
      ((Icc τ₁ τ₂ ×ˢ Icc (0 : ℝ) 1) ×ˢ Set.univ) :=
    hψ.continuousOn.mono fun _ hq ↦ ⟨hW_mem hq.1, Set.mem_univ _⟩
  have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      ∫ σ : UnitSphere2, homotheticEnergySource p R ψ q.1 q.2 σ ∂μ) (Icc τ₁ τ₂ ×ˢ Icc 0 1) :=
    continuousOn_integral_sphere (isCompact_Icc.prod isCompact_Icc)
      (continuousOn_homotheticEnergySource p R hψ_sub)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hs_dom : ContinuousOn (fun s ↦ ∫ ρ in Ioc (0 : ℝ) 1,
      ∫ σ : UnitSphere2, homotheticEnergySource p R ψ s ρ σ ∂μ) (Icc τ₁ τ₂) :=
    MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
      (fun _ hs ↦ (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hρ ↦ ⟨hs, Ioc_subset_Icc_self hρ⟩).aestronglyMeasurable measurableSet_Ioc)
      (fun s hs ↦ (ae_restrict_mem measurableSet_Ioc).mono
        fun ρ hρ ↦ hC (s, ρ) ⟨hs, Ioc_subset_Icc_self hρ⟩) (integrable_const C)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hρ ↦ hg_cont.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, Ioc_subset_Icc_self hρ⟩)
  have hs_ii : IntervalIntegrable (fun s ↦ ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2,
      homotheticEnergySource p R ψ s ρ σ ∂μ) volume τ₁ τ₂ := by
    have heq : (fun s ↦ ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2,
          homotheticEnergySource p R ψ s ρ σ ∂μ) =
        fun s ↦ ∫ ρ in Ioc (0 : ℝ) 1, ∫ σ : UnitSphere2,
          homotheticEnergySource p R ψ s ρ σ ∂μ :=
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one
    rw [heq]; exact hs_dom.intervalIntegrable_of_Icc hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hflux_ii.add hs_ii)
  rw [intervalIntegral.integral_add hflux_ii hs_ii, intervalIntegral.integral_neg] at hftc
  exact hftc.symm

/-- For `p = 3`, the homothetic conformal energy satisfies `deriv (homotheticEnergy 3 R ψ) τ₀ ≤ 0`.
-/
theorem deriv_homotheticEnergy_cubic_nonpos (R : ℝ) {ψ : SphField} {τ₀ : ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hW_mem : {τ₀} ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ σ : UnitSphere2, homotheticWaveLHS 3 R ψ τ₀ ρ σ = 0) :
    deriv (homotheticEnergy 3 R ψ) τ₀ ≤ 0 := by
  have hd := hasDerivAt_homotheticEnergy (p := 3) le_rfl R hW hW_mem hψ hpde
  simp_rw [homotheticEnergySource_three, integral_zero, intervalIntegral.integral_zero, add_zero]
    at hd
  rw [hd.deriv]; exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- For `p = 3`, `homotheticEnergy 3 R ψ` is monotone non-increasing
(`eq:homothetic-integrated-balance`). -/
theorem homotheticEnergy_antitone_cubic (R : ℝ) {ψ : SphField} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_mem : Icc τ₁ τ₂ ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ s ∈ Icc τ₁ τ₂, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ σ : UnitSphere2,
      homotheticWaveLHS 3 R ψ s ρ σ = 0) :
    homotheticEnergy 3 R ψ τ₂ ≤ homotheticEnergy 3 R ψ τ₁ := by
  have h := homotheticEnergy_sub_eq (p := 3) le_rfl R hτ hW hW_mem hψ hpde
  simp_rw [homotheticEnergySource_three, integral_zero, intervalIntegral.integral_zero, add_zero]
    at h
  have hint : 0 ≤ ∫ s in τ₁..τ₂, ∫ σ : UnitSphere2, (deriv (fun u ↦ ψ u 1 σ) s) ^ 2
      ∂riemannianVolume (𝓡 2) UnitSphere2 :=
    intervalIntegral.integral_nonneg hτ fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Non-monotonicity of homothetic energy for odd `p ≥ 5`: when outgoing flux at `ℐ⁺` vanishes
and `ψ(τ₀, ·, ·)` is nontrivial in `(0, 1) × S²`, `0 < deriv (homotheticEnergy p R ψ) τ₀`. -/
theorem homotheticEnergy_deriv_pos_of_odd_ge_five {p : ℕ} (hp_odd : Odd p) (hp5 : 5 ≤ p)
    {R : ℝ} (hR : 0 < R) {ψ : SphField} {τ₀ : ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hW_mem : {τ₀} ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ σ : UnitSphere2, homotheticWaveLHS p R ψ τ₀ ρ σ = 0)
    (hflux0 : ∀ σ : UnitSphere2, deriv (fun s ↦ ψ s 1 σ) τ₀ = 0)
    (hne : ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∃ σ₀ : UnitSphere2, ψ τ₀ ρ₀ σ₀ ≠ 0) :
    0 < deriv (homotheticEnergy p R ψ) τ₀ := by
  let μ := riemannianVolume (𝓡 2) UnitSphere2
  have hd := hasDerivAt_homotheticEnergy (by omega) R hW hW_mem hψ hpde
  rw [hd.deriv, show (∫ σ : UnitSphere2, (deriv (fun s ↦ ψ s 1 σ) τ₀) ^ 2 ∂μ) = 0 by
    simp [hflux0], neg_zero, zero_add]
  have hψ_sub : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2)
      (({τ₀} ×ˢ Icc (0 : ℝ) 1) ×ˢ Set.univ) :=
    hψ.continuousOn.mono fun _ hq ↦ ⟨hW_mem hq.1, Set.mem_univ _⟩
  have hF_cont : ContinuousOn (fun q : ℝ × UnitSphere2 ↦ homotheticEnergySource p R ψ τ₀ q.1 q.2)
      (Icc 0 1 ×ˢ Set.univ) :=
    (continuousOn_homotheticEnergySource p R hψ_sub).comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ₀, q.1), q.2)).continuousOn
      fun _ hq ↦ ⟨⟨rfl, hq.1⟩, Set.mem_univ _⟩
  have hg_cont : ContinuousOn
      (fun ρ ↦ ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ ∂μ) (Icc 0 1) :=
    continuousOn_integral_sphere isCompact_Icc hF_cont
  have hg_nonneg : ∀ ρ ∈ Ioc (0 : ℝ) 1,
      0 ≤ ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ σ ∂μ := fun ρ hρ ↦
    integral_nonneg fun σ ↦
      homotheticEnergySource_nonneg hp_odd (by omega) hR ψ τ₀
        (abs_le.mpr ⟨by linarith [hρ.1], hρ.2⟩) σ
  obtain ⟨ρ₀, hρ₀, σ₀, hσ₀⟩ := hne
  let f : UnitSphere2 → ℝ := fun σ ↦ homotheticEnergySource p R ψ τ₀ ρ₀ σ
  have hf_cont : Continuous f := hF_cont.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨Ioo_subset_Icc_self hρ₀, Set.mem_univ _⟩
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_eq := TauCeti.integral_riemannianVolume_sphere_eq_equatorialStereo (n := 2)
    (by norm_num : 1 ≤ 2) (-σ₀) f
  have hh_int := (TauCeti.integrable_riemannianVolume_sphere_iff_equatorialStereo (n := 2)
    (by norm_num : 1 ≤ 2) (-σ₀)).mp hf_int
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ((2 / (1 + ‖y‖ ^ 2)) ^ 2) • f (TauCeti.equatorialStereoInv 2 (-σ₀) y)
  have hh_cont : Continuous h :=
    (((continuous_const (y := (2 : ℝ))).div ((continuous_const (y := (1 : ℝ))).add
      (continuous_norm.pow 2)) fun x ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)).pow
      2).smul (hf_cont.comp (TauCeti.continuous_equatorialStereoInv 2 (-σ₀)))
  have hh_nonneg : 0 ≤ h := fun y ↦ smul_nonneg (by positivity)
    (homotheticEnergySource_nonneg hp_odd (by omega) hR ψ τ₀
      (abs_le.mpr ⟨by linarith [hρ₀.1], hρ₀.2.le⟩) _)
  have hh0_pos : 0 < h 0 := by
    have hOm_pos : 0 < homotheticOmega R τ₀ ρ₀ := by
      rw [homotheticOmega_apply]; have h1m : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
      positivity
    obtain ⟨k, hpk⟩ := hp_odd
    have hp1_pos : 0 < (ψ τ₀ ρ₀ σ₀) ^ (p + 1) := by
      rw [hpk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      exact pow_pos (sq_pos_iff.mpr hσ₀) _
    have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    simp only [h, f, TauCeti.equatorialStereoInv_zero, neg_neg, smul_eq_mul,
      homotheticEnergySource_apply]
    exact mul_pos (by positivity) (mul_pos (mul_pos (mul_pos (div_pos (by linarith) (by positivity))
      (pow_pos hρ₀.1 2)) (pow_pos hOm_pos _)) hp1_pos)
  have hgρ₀_pos : 0 < ∫ σ : UnitSphere2, homotheticEnergySource p R ψ τ₀ ρ₀ σ ∂μ := by
    change 0 < ∫ σ : UnitSphere2, f σ ∂μ
    rw [hh_eq, MeasureTheory.integral_pos_iff_support_of_nonneg hh_nonneg hh_int]
    exact ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage hh_cont).measure_pos volume
      ⟨0, hh0_pos.ne'⟩
  exact intervalIntegral.integral_pos zero_lt_one hg_cont hg_nonneg
    ⟨ρ₀, Ioo_subset_Icc_self hρ₀, hgρ₀_pos⟩

/-- Non-vacuous quintic (`p = 5`, `R = 1`) global smooth homothetic solution built from the
static Talenti bubble `ϕ(t, x) = 3^{1/4} (1 + ‖x‖²)^{-1/2}`, proving strict homothetic energy
growth `0 < deriv (homotheticEnergy 5 1 ψ) τ₀` for every `τ₀ : ℝ`
(`eq:homothetic-integrated-balance`). -/
theorem exists_exact_quintic_homothetic_energy_growth :
    ∃ (ϕ : Sp4 → ℝ) (ψ : SphField),
      IsFocusingWaveSolution 5 ϕ ∧
      (∀ τ ρ (σ : UnitSphere2), 0 < ρ → ρ < 1 →
        let t := 2 * exp τ / (1 - ρ ^ 2)
        ψ τ ρ σ = t * ϕ (t, (t * ρ) • (σ : Space3))) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
        (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ∧
      (∀ τ ρ (σ : UnitSphere2), 0 < ρ → ρ < 1 → homotheticWaveLHS 5 1 ψ τ ρ σ = 0) ∧
      (∀ τ (σ : UnitSphere2), deriv (fun s ↦ ψ s 1 σ) τ = 0) ∧
      (∀ τ₀ : ℝ, 0 < deriv (homotheticEnergy 5 1 ψ) τ₀) := by
  let ϕ : Sp4 → ℝ := fun p ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖p.2‖ ^ 2) ^ (-(1 / 2 : ℝ))
  let ψ : SphField := fun τ ρ _ ↦
    (3 : ℝ) ^ (1 / 4 : ℝ) * (2 * exp τ) / sqrt ((1 - ρ ^ 2) ^ 2 + (2 * ρ * exp τ) ^ 2)
  have hϕ_cd : ContDiff ℝ 2 ϕ :=
    (((contDiff_const (c := (3 : ℝ) ^ (1 / 4 : ℝ))).mul
      (((contDiff_const (c := (1 : ℝ))).add
        ((contDiff_norm_sq ℝ).comp contDiff_snd)).rpow_const_of_ne
        fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖p.2‖ ^ 2))) :
      ContDiff ℝ ∞ ϕ).of_le (by norm_num)
  have hϕ_sol : ∀ z : Sp4, minkowskiWaveOp ϕ z + ϕ z ^ 5 = 0 := fun ⟨t, x⟩ ↦ by
    let F : ℝ → ℝ := fun u ↦ u ^ (-(1 / 2 : ℝ))
    let q : Space3 → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
    have hu_pos : 0 < q x := by dsimp [q]; positivity
    have hq_cd : ContDiffAt ℝ 2 q x := (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
    have hF_cd : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hu_pos.ne'
    have hgrad_at : HasGradientAt q ((2 : ℝ) • x) x := hasGradientAt_iff_hasFDerivAt.2
      (((hasFDerivAt_const (1 : ℝ) x).fun_add
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp [InnerProductSpace.toDual_apply_apply, two_smul]))
    have hΔq : laplacian q x = 6 := by
      rw [show q = (fun _ ↦ (1 : ℝ)) + (fun y : Space3 ↦ ‖y‖ ^ 2) from rfl,
        ContDiffAt.laplacian_add contDiffAt_const (contDiff_norm_sq ℝ).contDiffAt,
        laplacian_const, TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
      norm_num
    have hF_d1 : ∀ᶠ s in 𝓝 (q x), deriv F s = -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu_pos) fun s hs ↦ by
        have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).deriv
        change deriv F s = -(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1) at h
        rwa [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h
    have hd2 : deriv (deriv F) (q x) = (3 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [Filter.EventuallyEq.deriv_eq hF_d1]
      have h := ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl hu_pos.ne')).const_mul (-(1 / 2 : ℝ))).deriv
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num] at h; rw [h]; ring
    have hlap : laplacian (F ∘ q) x = -3 * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [hF_cd.laplacian_comp hq_cd, hd2, hF_d1.self_of_nhds, hgrad_at.gradient, hΔq, norm_smul,
        Real.norm_of_nonneg zero_le_two]
      have hpow : (q x) ^ (-(3 / 2 : ℝ)) = q x * (q x) ^ (-(5 / 2 : ℝ)) := by
        conv_rhs => lhs; rw [← Real.rpow_one (q x)]
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [hpow]; dsimp [q]; ring
    have hΔϕ : laplacian (fun y ↦ ϕ (t, y)) x =
        -3 * (3 : ℝ) ^ (1 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [show (fun y ↦ ϕ (t, y)) = (3 : ℝ) ^ (1 / 4 : ℝ) • (F ∘ q) from rfl,
        InnerProductSpace.laplacian_smul _ (hF_cd.comp x hq_cd), hlap, smul_eq_mul]; ring
    have hpow5 : ϕ (t, x) ^ 5 = 3 * (3 : ℝ) ^ (1 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      have h1 : (q x ^ (-(1 / 2 : ℝ))) ^ (5 : ℕ) = q x ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have h2 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (5 : ℕ) = 3 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (5 : ℕ) = 1 + (1 / 4 : ℝ) by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [show ϕ (t, x) = (3 : ℝ) ^ (1 / 4 : ℝ) * q x ^ (-(1 / 2 : ℝ)) from rfl,
        mul_pow, h1, h2]
    have hdt : deriv (deriv (fun s ↦ ϕ (s, x))) t = 0 := by
      simp [show (fun s ↦ ϕ (s, x)) = fun _ ↦ ϕ (t, x) from rfl]
    rw [minkowskiWaveOp_apply, hdt, neg_zero, zero_add, hΔϕ, hpow5]; ring
  have hden : ∀ τ ρ : ℝ, 0 < (1 - ρ ^ 2) ^ 2 + (2 * ρ * exp τ) ^ 2 := fun τ ρ ↦ by
    by_cases h1 : ρ ^ 2 = 1
    · have hp2 : 0 < (2 * ρ * exp τ) ^ 2 := by rw [mul_pow, mul_pow, h1]; positivity
      linarith [sq_nonneg (1 - ρ ^ 2)]
    · have hs1 : 0 < (1 - ρ ^ 2) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
      linarith [sq_nonneg (2 * ρ * exp τ)]
  have hpull : ∀ τ ρ (σ : UnitSphere2), 0 < ρ → ρ < 1 →
      let t := 2 * exp τ / (1 - ρ ^ 2)
      ψ τ ρ σ = t * ϕ (t, (t * ρ) • (σ : Space3)) := fun τ ρ σ _ hρ1 ↦ by
    intro t; have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
    have hr : ‖(t * ρ) • (σ : Space3)‖ ^ 2 = (t * ρ) ^ 2 := by
      rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_eq_abs, sq_abs]
    have hpow : (1 + (t * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) = (sqrt (1 + (t * ρ) ^ 2))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hsq : sqrt ((1 - ρ ^ 2) ^ 2 + (2 * ρ * exp τ) ^ 2) =
        (1 - ρ ^ 2) * sqrt (1 + (t * ρ) ^ 2) := by
      have heq : (1 - ρ ^ 2) ^ 2 + (2 * ρ * exp τ) ^ 2 = (1 - ρ ^ 2) ^ 2 * (1 + (t * ρ) ^ 2) := by
        dsimp [t]; field_simp [h1m.ne']
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1m.le]
    simp only [ψ, ϕ, hr, hpow, hsq]; dsimp [t]
    field_simp [h1m.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (t * ρ) ^ 2)).ne']
  have hψ_cd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) := by
    have hf : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
        (3 : ℝ) ^ (1 / 4 : ℝ) * (2 * exp z.1) /
          sqrt ((1 - z.2 ^ 2) ^ 2 + (2 * z.2 * exp z.1) ^ 2)) :=
      (contDiff_const.mul (contDiff_const.mul (contDiff_exp.comp contDiff_fst))).div
        (((contDiff_const.sub (contDiff_snd.pow 2)).pow 2).add
          (((contDiff_const.mul contDiff_snd).mul (contDiff_exp.comp contDiff_fst)).pow 2)
          |>.sqrt fun z ↦ (hden z.1 z.2).ne') fun z ↦ (Real.sqrt_pos.mpr (hden z.1 z.2)).ne'
    exact (hf.contMDiff.comp contMDiff_fst).of_le (by norm_num)
  have hpde : ∀ τ ρ (σ : UnitSphere2), 0 < ρ → ρ < 1 → homotheticWaveLHS 5 1 ψ τ ρ σ = 0 :=
    fun τ ρ σ hρ0 hρ1 ↦ (minkowskiWaveOp_add_pow_eq_zero_iff_homotheticWaveLHS_eq_zero (p := 5)
      (by omega) zero_lt_one hρ0 hρ1 σ (hϕ_cd.contDiffAt)
      (fun s y η hy0 hy1 ↦ by rw [mul_one]; exact hpull s y η hy0 hy1)).mp (hϕ_sol _)
  have hflux0 : ∀ τ (σ : UnitSphere2), deriv (fun s ↦ ψ s 1 σ) τ = 0 := fun τ σ ↦ by
    have hconst : (fun s ↦ ψ s 1 σ) = fun _ ↦ (3 : ℝ) ^ (1 / 4 : ℝ) := funext fun s ↦ by
      dsimp only [ψ]
      have hsq : sqrt ((1 - (1 : ℝ) ^ 2) ^ 2 + (2 * 1 * exp s) ^ 2) = 2 * exp s := by
        rw [one_pow, sub_self, zero_pow two_ne_zero, zero_add, mul_one,
          Real.sqrt_sq (by positivity : 0 ≤ 2 * exp s)]
      rw [hsq]
      field_simp [(exp_pos s).ne']
    rw [hconst, deriv_const']
  have hσ₀ : UnitSphere2 := ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0],
    mem_sphere_zero_iff_norm.mpr <| by
      have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0])]⟩
  refine ⟨ϕ, ψ, (isFocusingWaveSolution_iff 5 ϕ).mpr ⟨⟨2, rfl⟩, by omega, hϕ_cd, hϕ_sol⟩, hpull,
    hψ_cd, hpde, hflux0, fun τ₀ ↦ ?_⟩
  exact homotheticEnergy_deriv_pos_of_odd_ge_five ⟨2, rfl⟩ le_rfl zero_lt_one isOpen_univ
    (Set.subset_univ _) hψ_cd.contMDiffOn (fun ρ hρ σ ↦ hpde τ₀ ρ σ hρ.1 hρ.2) (hflux0 τ₀)
    ⟨1 / 2, by norm_num, hσ₀, by dsimp only [ψ]; positivity⟩

end Papers.arxiv_2608_08863
