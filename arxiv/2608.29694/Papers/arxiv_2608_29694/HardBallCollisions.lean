module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29694.HardBallDynamics

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2608_29694.PolynomialContinuation

/-!
# Global Polynomial Continuation and Boundary Collision Laws for Hard-Ball Gases

Formalizes Section 4 global polynomial continuation and boundary symmetry reduction along
coordinate wall hyperplanes and pair-collision spheres from Gleb Smirnov's *First integrals of
dense hard-ball gases* (`arXiv:2608.29694`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29694».evalConfigJointPoly`: joint evaluation of a multivariate polynomial in
  `(q, p)` variables indexed by `(Fin N × Fin d) ⊕ (Fin N × Fin d)`.
* `Papers.«arxiv-2608.29694».continuous_evalConfigJointPoly`: continuity of `evalConfigJointPoly`.
* `Papers.«arxiv-2608.29694».hardBall_global_poly_extension`: unique extension of any
  polynomial-in-momentum hard-ball first integral on a connected component of `collisionFreeConfig`
  to a joint polynomial satisfying the global free-flight equation.
* `Papers.«arxiv-2608.29694».wall_collision_poly_law`: invariance of the global polynomial
  continuation under wall velocity reflection across an entire wall hyperplane.
* `Papers.«arxiv-2608.29694».pair_collision_poly_law`: invariance of the global polynomial
  continuation under elastic pair collision across an entire pair-collision sphere when `d ≥ 2`.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Section 4 (lines 631--692, 727--760): `hardBall_global_poly_extension`,
    `wall_collision_poly_law`, `pair_collision_poly_law`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### Global Polynomial Continuation and Boundary Collision Laws -/

section ContinuationAndBoundaries

/-- Joint evaluation of a multivariate polynomial in `(q, p)` variables indexed by
`(Fin N × Fin d) ⊕ (Fin N × Fin d)` on `ConfigSpace d N`. -/
@[expose]
def evalConfigJointPoly {d N : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ)
    (q p : ConfigSpace d N) : ℝ :=
  MvPolynomial.eval
    (Sum.elim (fun idx : Fin N × Fin d ↦ q idx.1 idx.2)
      (fun idx : Fin N × Fin d ↦ p idx.1 idx.2)) P

/-- Definitional unfolding of `evalConfigJointPoly`. -/
theorem evalConfigJointPoly_def {d N : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ)
    (q p : ConfigSpace d N) :
    evalConfigJointPoly P q p =
      MvPolynomial.eval
        (Sum.elim (fun idx : Fin N × Fin d ↦ q idx.1 idx.2)
          (fun idx : Fin N × Fin d ↦ p idx.1 idx.2)) P :=
  rfl

@[simp]
theorem evalConfigJointPoly_zero {d N : ℕ} (q p : ConfigSpace d N) :
    evalConfigJointPoly (0 : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ) q p = 0 :=
  map_zero _

@[simp]
theorem evalConfigJointPoly_sub {d N : ℕ}
    (P Q : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ) (q p : ConfigSpace d N) :
    evalConfigJointPoly (P - Q) q p = evalConfigJointPoly P q p - evalConfigJointPoly Q q p :=
  map_sub _ P Q

/-- Joint polynomial evaluation on `ConfigSpace d N × ConfigSpace d N` is continuous. -/
theorem continuous_evalConfigJointPoly {d N : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ) :
    Continuous (fun qp : ConfigSpace d N × ConfigSpace d N ↦ evalConfigJointPoly P qp.1 qp.2) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun s ↦ ?_)
  cases s with
  | inl idx => exact (continuous_configCoord idx.1 idx.2).comp continuous_fst
  | inr idx => exact (continuous_configCoord idx.1 idx.2).comp continuous_snd

private def configSpaceEquivEuclid (d N : ℕ) :
    ConfigSpace d N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d)) where
  toFun q := WithLp.toLp 2 (fun k ↦ q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  invFun x := WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun m ↦ x (finProdFinEquiv (i, m))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv q := by
    ext i m
    change (WithLp.toLp 2 (fun m ↦ (WithLp.toLp 2 (fun k ↦
      q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) (finProdFinEquiv (i, m)))) m =
      q i m
    simp only [finProdFinEquiv.symm_apply_apply]
  right_inv x := by
    ext k
    change (WithLp.toLp 2 (fun k' ↦ (WithLp.toLp 2 (fun m ↦
      x (finProdFinEquiv ((finProdFinEquiv.symm k').1, m))))
      (finProdFinEquiv.symm k').2)) k = x k
    have hpair : ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) =
        finProdFinEquiv.symm k := rfl
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [hpair, finProdFinEquiv.apply_symm_apply]
  norm_map' q := by
    change ‖WithLp.toLp 2 (fun k : Fin (N * d) ↦
      q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ k : Fin (N * d), (q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ^ 2 =
        ∑ p : Fin N × Fin d, (q p.1 p.2) ^ 2 :=
      finProdFinEquiv.symm.sum_comp (fun p : Fin N × Fin d ↦ (q p.1 p.2) ^ 2)
    rw [hsum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]

private lemma eval_aeval_real' {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval x (g s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma configSpaceEquivEuclid_apply {d N : ℕ} (q : ConfigSpace d N) (i : Fin N)
    (m : Fin d) :
    configSpaceEquivEuclid d N q (finProdFinEquiv (i, m)) = q i m := by
  change (WithLp.toLp 2 (fun k ↦
    q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) (finProdFinEquiv (i, m)) = q i m
  simp [finProdFinEquiv.symm_apply_apply]

private lemma evalConfigPoly_eq_evalEuclidPoly {d N : ℕ}
    (Q : MvPolynomial (Fin N × Fin d) ℝ) (p : ConfigSpace d N) :
    evalConfigPoly Q p =
      evalEuclidPoly (MvPolynomial.rename finProdFinEquiv Q) (configSpaceEquivEuclid d N p) := by
  rw [evalEuclidPoly_def, MvPolynomial.eval_rename, evalConfigPoly_def]
  exact congrArg (fun v ↦ MvPolynomial.eval v Q) (funext fun ⟨i, m⟩ ↦
    (configSpaceEquivEuclid_apply p i m).symm)

private lemma evalConfigJointPoly_eq_evalJointEuclidPoly {d N : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ) (q p : ConfigSpace d N) :
    evalConfigJointPoly P q p =
      evalJointEuclidPoly
        (MvPolynomial.rename (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) P)
        (configSpaceEquivEuclid d N q) (configSpaceEquivEuclid d N p) := by
  rw [evalJointEuclidPoly_def, MvPolynomial.eval_rename, evalConfigJointPoly_def]
  refine congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun s ↦ ?_)
  cases s with
  | inl idx => exact (configSpaceEquivEuclid_apply q idx.1 idx.2).symm
  | inr idx => exact (configSpaceEquivEuclid_apply p idx.1 idx.2).symm

private lemma evalConfigPoly_eq_of_eqOn_open {d N : ℕ} {U : Set (ConfigSpace d N)}
    (hU : IsOpen U) (hne : U.Nonempty) {P Q : MvPolynomial (Fin N × Fin d) ℝ}
    (hPQ : ∀ p ∈ U, evalConfigPoly P p = evalConfigPoly Q p) : P = Q := by
  let eS := configSpaceEquivEuclid d N
  have hren : MvPolynomial.rename finProdFinEquiv P = MvPolynomial.rename finProdFinEquiv Q := by
    refine evalEuclidPoly_eq_of_eqOn_open (eS.toHomeomorph.isOpenMap _ hU) (hne.image eS)
      fun x ⟨p, hp, hx⟩ ↦ ?_
    have hpx : eS p = x := hx
    rw [← hpx]
    rw [← evalConfigPoly_eq_evalEuclidPoly P p, ← evalConfigPoly_eq_evalEuclidPoly Q p]
    exact hPQ p hp
  exact MvPolynomial.rename_injective finProdFinEquiv finProdFinEquiv.injective hren

private lemma evalConfigJointPoly_eq_of_eqOn_open {d N : ℕ} {U V : Set (ConfigSpace d N)}
    (hU : IsOpen U) (hV : IsOpen V) (hneU : U.Nonempty) (hneV : V.Nonempty)
    {P Q : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hPQ : ∀ q ∈ U, ∀ p ∈ V, evalConfigJointPoly P q p = evalConfigJointPoly Q q p) :
    P = Q := by
  let eS := configSpaceEquivEuclid d N
  have hren : MvPolynomial.rename (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) P =
      MvPolynomial.rename (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) Q := by
    refine evalJointEuclidPoly_eq_of_eqOn_open (eS.toHomeomorph.isOpenMap _ hU)
      (eS.toHomeomorph.isOpenMap _ hV) (hneU.image eS) (hneV.image eS)
      fun x ⟨q, hq, hx⟩ y ⟨p, hp, hy⟩ ↦ ?_
    have hqx : eS q = x := hx
    have hpy : eS p = y := hy
    rw [← hqx, ← hpy]
    rw [← evalConfigJointPoly_eq_evalJointEuclidPoly P q p,
      ← evalConfigJointPoly_eq_evalJointEuclidPoly Q q p]
    exact hPQ q hq p hp
  exact MvPolynomial.rename_injective _
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).injective hren

private lemma freeFlight_of_isHardBallFirstIntegral {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)} (hΩ_open : IsOpen Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    (q : ConfigSpace d N) (hq : q ∈ Ω_γ) (p : ConfigSpace d N) (t : ℝ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, q + (s * t) • p ∈ Ω_γ) :
    f (q + t • p) p = f q p := by
  have hpos : ∀ (q₀ p₀ : ConfigSpace d N) (T : ℝ), 0 < T → q₀ ∈ Ω_γ →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, q₀ + (s * T) • p₀ ∈ Ω_γ) → f (q₀ + T • p₀) p₀ = f q₀ p₀ := by
    intro q₀ p₀ T hT hq₀ hseg₀
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open q₀ hq₀
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      Metric.isOpen_iff.mp hΩ_open (q₀ + T • p₀) (by simpa using hseg₀ 1 ⟨zero_le_one, le_rfl⟩)
    let δ : ℝ := min r₀ r₁ / (‖p₀‖ + 1)
    have hδ : 0 < δ := div_pos (lt_min hr₀ hr₁) (by positivity)
    let tPart : Fin 2 → ℝ := ![-δ, T + δ]
    let vPart : Fin 1 → ConfigSpace d N := ![p₀]
    let qCurve : ℝ → ConfigSpace d N := fun s ↦ q₀ + s • p₀
    have hpart : IsHardBallTrajectoryPartition N d ρ L Ω_γ (-δ) (T + δ) qCurve (fun _ ↦ p₀) 1
        tPart vPart := by
      refine ⟨le_rfl, fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [tPart]; linarith,
        rfl, rfl, (continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
        fun r ↦ ?_, fun r ↦ Fin.elim0 r⟩
      fin_cases r
      refine ⟨fun s hs ↦ ⟨?_, rfl⟩, fun s _ ↦ by dsimp [qCurve, vPart, tPart]; module⟩
      simp only [tPart, Set.mem_Ioo] at hs
      have hs' : -δ < s ∧ s < T + δ := by simpa using hs
      by_cases hs0 : s < 0
      · refine hball₀ (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, show qCurve s - q₀ = s • p₀ by dsimp [qCurve]; abel, norm_smul,
          Real.norm_of_nonpos hs0.le]
        have hlt : -s * ‖p₀‖ ≤ δ * ‖p₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hs'.1]) (norm_nonneg _)
        have hδ_lt : δ * ‖p₀‖ < min r₀ r₁ := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [lt_min hr₀ hr₁]
        exact lt_of_le_of_lt hlt (lt_of_lt_of_le hδ_lt (min_le_left _ _))
      · push Not at hs0
        by_cases hsT : s ≤ T
        · simpa [qCurve, div_mul_cancel₀ s hT.ne'] using
            hseg₀ (s / T) ⟨div_nonneg hs0 hT.le, (div_le_one hT).mpr hsT⟩
        · push Not at hsT
          refine hball₁ (Metric.mem_ball.mpr ?_)
          rw [dist_eq_norm, show qCurve s - (q₀ + T • p₀) = (s - T) • p₀ by dsimp [qCurve]; module,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsT.le)]
          have hlt : (s - T) * ‖p₀‖ ≤ δ * ‖p₀‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hs'.2]) (norm_nonneg _)
          have hδ_lt : δ * ‖p₀‖ < min r₀ r₁ := by
            dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [lt_min hr₀ hr₁]
          exact lt_of_le_of_lt hlt (lt_of_lt_of_le hδ_lt (min_le_right _ _))
    have hsT_mem : T ∈ ⋃ r : Fin 1, Set.Ioo (tPart r.castSucc) (tPart r.succ) :=
      Set.mem_iUnion.mpr ⟨0, by dsimp [tPart]; constructor <;> linarith⟩
    have hs0_mem : (0 : ℝ) ∈ ⋃ r : Fin 1, Set.Ioo (tPart r.castSucc) (tPart r.succ) :=
      Set.mem_iUnion.mpr ⟨0, by dsimp [tPart]; constructor <;> linarith⟩
    simpa [qCurve] using hf_int (-δ) (T + δ) qCurve (fun _ ↦ p₀) 1 tPart vPart hpart T
      hsT_mem 0 hs0_mem
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hres := hpos (q + t • p) p (-t) (neg_pos.mpr ht_neg)
      (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩) fun s hs ↦ by
        rw [show (q + t • p) + (s * (-t)) • p = q + ((1 - s) * t) • p by module]
        exact hseg (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show (q + t • p) + (-t) • p = q by module] at hres
    exact hres.symm
  · simp
  · exact hpos q p t ht_pos hq hseg

/-- **Global polynomial continuation for Boltzmann--Gibbs first integrals**: on any connected
component `Ω_γ` of `collisionFreeConfig N d ρ L`, every polynomial-in-momentum hard-ball first
integral extends uniquely to a joint polynomial in `(q, p)` satisfying the free-flight equation
everywhere. -/
theorem hardBall_global_poly_extension {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_poly : IsHardBallPolyInMomentum N d Ω_γ f)
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f) :
    ∃! P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ,
      (∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p) ∧
      (∀ q p : ConfigSpace d N, ∀ t : ℝ,
        evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p) := by
  let eS := configSpaceEquivEuclid d N
  let eIdx : Fin N × Fin d ≃ Fin (N * d) := finProdFinEquiv
  let eSum : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ≃ (Fin (N * d) ⊕ Fin (N * d)) :=
    Equiv.sumCongr eIdx eIdx
  let U₀ : Set (EuclideanSpace ℝ (Fin (N * d))) := eS '' Ω_γ
  have hΩ_open : IsOpen Ω_γ := hΩ.isOpen (isOpen_collisionFreeConfig N d ρ L)
  have hU₀_open : IsOpen U₀ := eS.toHomeomorph.isOpenMap _ hΩ_open
  have hU₀_conn : IsConnected U₀ := hΩ.isConnected.image eS eS.continuous.continuousOn
  let fE : EuclideanSpace ℝ (Fin (N * d)) → EuclideanSpace ℝ (Fin (N * d)) → ℝ :=
    fun x v ↦ f (eS.symm x) (eS.symm v)
  have hfE_poly : IsPolyInMomentum U₀ fE := by
    obtain ⟨r, P_mom, hdeg, heval⟩ := hf_poly
    refine ⟨r, fun x ↦ MvPolynomial.rename eIdx (P_mom (eS.symm x)),
      fun x ⟨q, hq, hx⟩ ↦ hx ▸ by simpa using
        (MvPolynomial.totalDegree_rename_le eIdx (P_mom q)).trans (hdeg q hq),
      fun x ⟨q, hq, hx⟩ v ↦ ?_⟩
    rw [← hx]
    simp only [fE, LinearIsometryEquiv.symm_apply_apply]
    rw [heval q hq (eS.symm v), evalConfigPoly_eq_evalEuclidPoly]
    simp only [eS, eIdx, LinearIsometryEquiv.apply_symm_apply]
  have hfE_ff : SatisfiesFreeFlightOn U₀ fE := by
    rintro x ⟨q, hq, rfl⟩ v t hseg
    have hseg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, q + (s * t) • eS.symm v ∈ Ω_γ := by
      intro s hs
      rcases hseg s hs with ⟨q', hq', hqq'⟩
      have hqq'' : q' = q + (s * t) • eS.symm v := by
        have := congrArg eS.symm hqq'
        simpa [eS, map_add, map_smul] using this
      exact hqq'' ▸ hq'
    simpa [fE, eS, map_add, map_smul] using
      freeFlight_of_isHardBallFirstIntegral hΩ_open hf_int q hq (eS.symm v) t hseg'
  obtain ⟨PE, hPE, _⟩ :=
    kozlov_polynomial_continuation_of_isConnected hU₀_open hU₀_conn hfE_poly hfE_ff
  let P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ := MvPolynomial.rename eSum.symm PE
  have hren : MvPolynomial.rename eSum P = PE := by
    simp only [P, MvPolynomial.rename_rename]
    have hid : eSum ∘ eSum.symm = id := funext eSum.apply_symm_apply
    rw [hid, MvPolynomial.rename_id, AlgHom.coe_id, id_eq]
  have hren' : MvPolynomial.rename (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) P = PE := hren
  refine ⟨P, ⟨fun q hq p ↦ ?_, fun q p t ↦ ?_⟩, fun Q hQ ↦ ?_⟩
  · have hev := hPE (eS q) ⟨q, hq, rfl⟩ (eS p)
    simp only [fE, LinearIsometryEquiv.symm_apply_apply] at hev
    rw [hev, evalConfigJointPoly_eq_evalJointEuclidPoly, hren']
  · have hPE_ff := global_free_flight_of_extension hU₀_open hU₀_conn.nonempty Subset.rfl hfE_ff hPE
      (eS q) (eS p) t
    rw [evalConfigJointPoly_eq_evalJointEuclidPoly, evalConfigJointPoly_eq_evalJointEuclidPoly,
      hren', map_add, map_smul, hPE_ff]
  · refine evalConfigJointPoly_eq_of_eqOn_open hΩ_open isOpen_univ hΩ.nonempty ⟨0, trivial⟩
      fun q hq p _ ↦ ?_
    have hev := hPE (eS q) ⟨q, hq, rfl⟩ (eS p)
    simp only [fE, LinearIsometryEquiv.symm_apply_apply] at hev
    rw [← hQ.1 q hq p, hev, evalConfigJointPoly_eq_evalJointEuclidPoly, hren']

private lemma tendsto_evalConfigJointPoly_seq {d N : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ)
    (q₀ p : ConfigSpace d N) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ evalConfigJointPoly P (q₀ + c n • p) p) atTop
      (𝓝 (evalConfigJointPoly P q₀ p)) := by
  have hg : ContinuousAt (fun q : ConfigSpace d N ↦ evalConfigJointPoly P q p) q₀ :=
    ((continuous_evalConfigJointPoly P).comp
      (Continuous.prodMk continuous_id continuous_const)).continuousAt
  have hq : Tendsto (fun n : ℕ ↦ q₀ + c n • p) atTop (𝓝 (q₀ + (0 : ℝ) • p)) :=
    tendsto_const_nhds.add (hc.smul tendsto_const_nhds)
  rw [zero_smul, add_zero] at hq
  exact hg.tendsto.comp hq

private lemma evalConfigJointPoly_eq_of_twoSegment {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)} {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    {q₀ p₀ p₁ : ConfigSpace d N} {ε : ℝ} (hε : 0 < ε)
    (hleft : ∀ s ∈ Set.Ioo (-ε) 0, q₀ + s • p₀ ∈ Ω_γ)
    (hright : ∀ s ∈ Set.Ioo 0 ε, q₀ + s • p₁ ∈ Ω_γ)
    (hnode :
      (∃ (i : Fin N) (m : Fin d) (upper : Bool),
        IsPureWallCollision N d ρ L i m upper q₀ ∧
          p₁ = ballWallLinearReflect N d i m p₀) ∨
      (∃ i j : Fin N,
        IsPurePairCollision N d ρ L i j q₀ ∧
          p₁ = pairCollisionVel N d ρ i j q₀ p₀)) :
    evalConfigJointPoly P q₀ p₁ = evalConfigJointPoly P q₀ p₀ := by
  let qCurve : ℝ → ConfigSpace d N := fun s ↦ if s ≤ 0 then q₀ + s • p₀ else q₀ + s • p₁
  let pCurve : ℝ → ConfigSpace d N := fun s ↦ if s ≤ 0 then p₀ else p₁
  let tPart : Fin 3 → ℝ := ![-ε, 0, ε]
  let vPart : Fin 2 → ConfigSpace d N := ![p₀, p₁]
  have ht0 : tPart 0 = -ε := rfl
  have ht1 : tPart 1 = 0 := rfl
  have ht2 : tPart 2 = ε := rfl
  have hv0 : vPart 0 = p₀ := rfl
  have hv1 : vPart 1 = p₁ := rfl
  have hline₀ : Continuous (fun s : ℝ ↦ q₀ + s • p₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline₁ : Continuous (fun s : ℝ ↦ q₀ + s • p₁) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpart : IsHardBallTrajectoryPartition N d ρ L Ω_γ (-ε) ε qCurve pCurve 2 tPart vPart := by
    refine ⟨by omega, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [tPart],
      rfl, rfl, ?_, fun r ↦ ?_, fun r ↦ ?_⟩
    · have hc₁ : ContinuousOn qCurve (Set.Icc (-ε) 0) :=
        hline₀.continuousOn.congr fun s hs ↦ by
          dsimp [qCurve]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
      have hc₂ : ContinuousOn qCurve (Set.Icc 0 ε) :=
        hline₁.continuousOn.congr fun s hs ↦ by
          by_cases hs0 : s = 0
          · subst hs0; simp [qCurve]
          · dsimp [qCurve]
            exact ite_eq_right_iff.mpr fun h ↦
              absurd (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (not_lt.mpr h)
      rw [show Set.Icc (-ε) ε = Set.Icc (-ε) 0 ∪ Set.Icc 0 ε from
        (Set.Icc_union_Icc_eq_Icc (by linarith) hε.le).symm]
      exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
    · fin_cases r
      · refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hs' : -ε < s ∧ s < 0 := by simpa [tPart] using hs
          have hq_s : qCurve s = q₀ + s • p₀ := ite_eq_left_iff.mpr fun h ↦ absurd hs'.2.le h
          have hp_s : pCurve s = p₀ := ite_eq_left_iff.mpr fun h ↦ absurd hs'.2.le h
          rw [hq_s, hp_s]
          exact ⟨hleft s hs', rfl⟩
        · have hs' : -ε ≤ s ∧ s ≤ 0 := by simpa [tPart] using hs
          have hq_s : qCurve s = q₀ + s • p₀ := ite_eq_left_iff.mpr fun h ↦ absurd hs'.2 h
          have hq_t : qCurve (tPart 0) = q₀ + (-ε) • p₀ := by
            rw [ht0]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
          change qCurve s = qCurve (tPart 0) + (s - tPart 0) • vPart 0
          rw [hq_s, hq_t, ht0, hv0]
          module
      · refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hs' : 0 < s ∧ s < ε := by simpa [tPart] using hs
          have hq_s : qCurve s = q₀ + s • p₁ :=
            ite_eq_right_iff.mpr fun h ↦ absurd hs'.1 (not_lt.mpr h)
          have hp_s : pCurve s = p₁ := ite_eq_right_iff.mpr fun h ↦ absurd hs'.1 (not_lt.mpr h)
          rw [hq_s, hp_s]
          exact ⟨hright s hs', rfl⟩
        · have hs' : 0 ≤ s ∧ s ≤ ε := by simpa [tPart] using hs
          have hq_t : qCurve (tPart 1) = q₀ := by rw [ht1]; simp [qCurve]
          change qCurve s = qCurve (tPart 1) + (s - tPart 1) • vPart 1
          rw [hq_t, ht1, hv1, sub_zero]
          by_cases hs0 : s = 0
          · subst hs0; simp [qCurve]
          · simp [qCurve, not_le.mpr (lt_of_le_of_ne hs'.1 (Ne.symm hs0))]
    · fin_cases r
      simpa [qCurve, tPart, vPart] using hnode
  have hseq : ∀ n : ℕ,
      evalConfigJointPoly P (q₀ + (ε / (n + 2 : ℝ)) • p₁) p₁ =
        evalConfigJointPoly P (q₀ + (-(ε / (n + 2 : ℝ))) • p₀) p₀ := by
    intro n
    set sₙ : ℝ := ε / (n + 2 : ℝ)
    have hsₙ_pos : 0 < sₙ := by positivity
    have hsₙ_lt : sₙ < ε := div_lt_self hε (by linarith)
    have hs1 : sₙ ∈ ⋃ r : Fin 2, Set.Ioo (tPart r.castSucc) (tPart r.succ) :=
      Set.mem_iUnion.mpr ⟨1, by dsimp [tPart]; constructor <;> linarith⟩
    have hs2 : -sₙ ∈ ⋃ r : Fin 2, Set.Ioo (tPart r.castSucc) (tPart r.succ) :=
      Set.mem_iUnion.mpr ⟨0, by dsimp [tPart]; constructor <;> linarith⟩
    have heq := hf_int (-ε) ε qCurve pCurve 2 tPart vPart hpart sₙ hs1 (-sₙ) hs2
    simp only [qCurve, pCurve, show -sₙ ≤ 0 by linarith, not_le.mpr hsₙ_pos, ↓reduceIte] at heq
    rw [← hP_eq _ (hright sₙ ⟨hsₙ_pos, hsₙ_lt⟩) p₁,
      ← hP_eq _ (hleft (-sₙ) ⟨by linarith, by linarith⟩) p₀]
    exact heq
  have htend : Tendsto (fun n : ℕ ↦ ε / (n + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      evalConfigJointPoly P (q₀ + (-(ε / (n + 2 : ℝ))) • p₀) p₀) atTop
      (𝓝 (evalConfigJointPoly P q₀ p₀)) :=
    tendsto_evalConfigJointPoly_seq P q₀ p₀ (by simpa using htend.neg)
  have htend_lhs : Tendsto (fun n : ℕ ↦
      evalConfigJointPoly P (q₀ + (ε / (n + 2 : ℝ)) • p₁) p₁) atTop
      (𝓝 (evalConfigJointPoly P q₀ p₁)) :=
    tendsto_evalConfigJointPoly_seq P q₀ p₁ htend
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun n ↦ (hseq n).symm)

private def updateCoord {N d : ℕ} (q : ConfigSpace d N) (i : Fin N) (k : Fin d) (v : ℝ) :
    ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then WithLp.toLp 2 (fun m ↦ if m = k then v else q i m) else q a)

private lemma updateCoord_eq_self {N d : ℕ} {q : ConfigSpace d N} {i : Fin N} {k : Fin d} {v : ℝ}
    (hq : q i k = v) : updateCoord q i k v = q := by
  ext a m
  by_cases ha : a = i <;> by_cases hm : m = k
  · subst ha hm; simpa [updateCoord] using hq.symm
  · simp [updateCoord, ha, hm]
  · simp [updateCoord, ha]
  · simp [updateCoord, ha]

private lemma continuous_updateCoord {N d : ℕ} (i : Fin N) (k : Fin d) (v : ℝ) :
    Continuous (fun q : ConfigSpace d N ↦ updateCoord q i k v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
  by_cases ha : a = i
  · simp only [ha, ↓reduceIte]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)
    by_cases hm : m = k
    · simp only [hm, ↓reduceIte]; exact continuous_const
    · simp only [hm, ↓reduceIte]; exact continuous_configCoord i m
  · simp only [ha, ↓reduceIte]; exact continuous_configParticle a

private lemma isOpen_SWall {N d : ℕ} (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) :
    IsOpen {x : ConfigSpace d N |
      (∀ m : Fin d, m ≠ k → ρ < x i m ∧ x i m < L m - ρ) ∧
      (∀ a : Fin N, a ≠ i → x a ∈ boxInterior d ρ L) ∧
      (∀ a b : Fin N, a ≠ b → 2 * ρ < ‖x a - x b‖) ∧
      (if upper then ρ < x i k else x i k < L k - ρ)} := by
  have h1 : IsOpen (⋂ m : {m : Fin d // m ≠ k},
      (fun x : ConfigSpace d N ↦ x i m.1) ⁻¹' Set.Ioo ρ (L m.1 - ρ)) :=
    isOpen_iInter_of_finite fun m ↦ isOpen_Ioo.preimage (continuous_configCoord i m.1)
  have h2 : IsOpen (⋂ a : {a : Fin N // a ≠ i},
      (fun x : ConfigSpace d N ↦ x a.1) ⁻¹' boxInterior d ρ L) :=
    isOpen_iInter_of_finite fun a ↦
      (isOpen_boxInterior d ρ L).preimage (continuous_configParticle a.1)
  have h3 : IsOpen (⋂ ab : {ab : Fin N × Fin N // ab.1 ≠ ab.2},
      {x : ConfigSpace d N | 2 * ρ < ‖x ab.1.1 - x ab.1.2‖}) :=
    isOpen_iInter_of_finite fun ab ↦ isOpen_pairDist_gt ab.1.1 ab.1.2 (2 * ρ)
  have h4 : IsOpen (if upper then {x : ConfigSpace d N | ρ < x i k}
      else {x : ConfigSpace d N | x i k < L k - ρ}) := by
    cases upper
    · exact isOpen_lt (continuous_configCoord i k) continuous_const
    · exact isOpen_lt continuous_const (continuous_configCoord i k)
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo,
    Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  cases upper <;> simp [and_assoc]

/-- **Wall collision law**: if ball `i` can collide purely with the `k`-th wall in `closure Ω_γ`,
then the global polynomial continuation `P` is invariant under the wall velocity reflection
`ballWallLinearReflect N d i k` across the entire wall hyperplane `{q | q i k = ...}`. -/
theorem wall_collision_poly_law {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    {i : Fin N} {k : Fin d} {upper : Bool} {qStar : ConfigSpace d N}
    (hwall : IsPureWallCollision N d ρ L i k upper qStar)
    (hclos : qStar ∈ closure Ω_γ)
    (q p : ConfigSpace d N) (hq : q i k = if upper then L k - ρ else ρ) :
    evalConfigJointPoly P q (ballWallLinearReflect N d i k p) = evalConfigJointPoly P q p := by
  let val : ℝ := if upper then L k - ρ else ρ
  have h2ρ : 2 * ρ < L k := by
    obtain ⟨q₀, hq₀⟩ := hΩ.nonempty
    have hbox := (hΩ.subset hq₀).1 i k
    linarith [hbox.1, hbox.2]
  have hqStar_mem : qStar ∈ {x : ConfigSpace d N |
      (∀ m : Fin d, m ≠ k → ρ < x i m ∧ x i m < L m - ρ) ∧
      (∀ a : Fin N, a ≠ i → x a ∈ boxInterior d ρ L) ∧
      (∀ a b : Fin N, a ≠ b → 2 * ρ < ‖x a - x b‖) ∧
      (if upper then ρ < x i k else x i k < L k - ρ)} := by
    refine ⟨hwall.2.1, hwall.2.2.1, hwall.2.2.2, ?_⟩
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : qStar i k = ρ := by simpa using hwall.1
      linarith
    · simp only [↓reduceIte]
      have h1 : qStar i k = L k - ρ := by simpa using hwall.1
      linarith
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_SWall ρ L i k upper) qStar hqStar_mem
  let Hminus : Set (ConfigSpace d N) :=
    Metric.ball qStar r ∩ {x | if upper then x i k < L k - ρ else ρ < x i k}
  have hH_sub : Hminus ⊆ collisionFreeConfig N d ρ L := by
    rintro x ⟨hx_ball, hx_half⟩
    have hxS := hball hx_ball
    refine ⟨fun a m ↦ ?_, hxS.2.2.1⟩
    by_cases hai : a = i
    · subst hai
      by_cases hmk : m = k
      · subst hmk
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxS hx_half
          exact ⟨hx_half, hxS.2.2.2⟩
        · simp only [↓reduceIte, Set.mem_ofPred_eq] at hxS hx_half
          exact ⟨hxS.2.2.2, hx_half⟩
      · exact hxS.1 m hmk
    · exact hxS.2.1 a hai m
  have hH_conv : Convex ℝ Hminus := by
    refine (convex_ball qStar r).inter fun x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx
        · have h1 : ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
          nlinarith
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx
        · have h1 : L k - ρ = a * (L k - ρ) + b * (L k - ρ) := by rw [← add_mul, hab, one_mul]
          nlinarith
  obtain ⟨y, hy_ball, hy_Ω⟩ :=
    mem_closure_iff.mp hclos (Metric.ball qStar r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hy_H : y ∈ Hminus := ⟨hy_ball, by
    have hyk := (hΩ.subset hy_Ω).1 i k
    cases upper <;> simp [hyk.1, hyk.2]⟩
  have hH_Ω : Hminus ⊆ Ω_γ :=
    hΩ.subset_of_isConnected (hH_conv.isConnected ⟨y, hy_H⟩) hH_sub ⟨y, hy_H, hy_Ω⟩
  have hlocal : ∀ x ∈ Metric.ball qStar r, x i k = val → ∀ v : ConfigSpace d N, v i k ≠ 0 →
      evalConfigJointPoly P x (ballWallLinearReflect N d i k v) = evalConfigJointPoly P x v := by
    intro x hx_ball hxk v hvk
    have hin : ∀ v₀ : ConfigSpace d N, (if upper then 0 < v₀ i k else v₀ i k < 0) →
        evalConfigJointPoly P x (ballWallLinearReflect N d i k v₀) =
          evalConfigJointPoly P x v₀ := by
      intro v₀ hv₀
      let δ : ℝ := r - dist x qStar
      have hδ : 0 < δ := sub_pos.mpr (Metric.mem_ball.mp hx_ball)
      let ε : ℝ := δ / (‖v₀‖ + 1)
      have hε : 0 < ε := div_pos hδ (by positivity)
      let v₁ := ballWallLinearReflect N d i k v₀
      have hball_step : ∀ (w : ConfigSpace d N) (s : ℝ), ‖w‖ = ‖v₀‖ → |s| < ε →
          x + s • w ∈ Metric.ball qStar r := by
        intro w s hw hs
        rw [Metric.mem_ball]
        have hsw : |s| * ‖v₀‖ < δ := by
          calc
            |s| * ‖v₀‖ ≤ ε * ‖v₀‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
            _ < δ := by dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        calc
          dist (x + s • w) qStar ≤ dist (x + s • w) x + dist x qStar := dist_triangle _ _ _
          _ = |s| * ‖v₀‖ + dist x qStar := by
              rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, hw]
          _ < r := by dsimp [δ] at hsw; linarith
      have hx_wall : IsPureWallCollision N d ρ L i k upper x :=
        ⟨hxk, (hball hx_ball).1, (hball hx_ball).2.1, (hball hx_ball).2.2.1⟩
      refine evalConfigJointPoly_eq_of_twoSegment hf_int hP_eq hε (fun s hs ↦ hH_Ω ?_)
          (fun s hs ↦ hH_Ω ?_) (Or.inl ⟨i, k, upper, hx_wall, rfl⟩)
      · refine ⟨hball_step v₀ s rfl (abs_lt.mpr ⟨hs.1, by linarith [hs.2]⟩), ?_⟩
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxk]
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv₀ ⊢
        · simp only [val, Bool.false_eq_true, ↓reduceIte]; nlinarith [hs.2]
        · simp only [val, ↓reduceIte]; nlinarith [hs.2]
      · refine ⟨hball_step v₁ s (norm_ballWallLinearReflect N d i k v₀)
            (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩), ?_⟩
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxk,
          ballWallLinearReflect_apply, ↓reduceIte]
        change if upper then val + s * -(v₀ i k) < L k - ρ else ρ < val + s * -(v₀ i k)
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, val] at hv₀ ⊢
        · nlinarith [hs.1]
        · nlinarith [hs.1]
    cases upper
    · rcases lt_or_gt_of_ne hvk with hlt | hgt
      · exact hin v hlt
      · simpa using (hin (ballWallLinearReflect N d i k v) (by simp [hgt])).symm
    · rcases lt_or_gt_of_ne hvk with hlt | hgt
      · simpa using (hin (ballWallLinearReflect N d i k v) (by simp [hlt])).symm
      · exact hin v hgt
  let flipVar : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) →
      MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ :=
    Sum.elim
      (fun idx ↦ if idx = (i, k) then MvPolynomial.C val else MvPolynomial.X (.inl idx))
      (fun idx ↦ if idx = (i, k) then -MvPolynomial.X (.inr idx) else MvPolynomial.X (.inr idx))
  let origVar : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) →
      MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ :=
    Sum.elim
      (fun idx ↦ if idx = (i, k) then MvPolynomial.C val else MvPolynomial.X (.inl idx))
      (MvPolynomial.X ∘ Sum.inr)
  let D : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ :=
    MvPolynomial.aeval flipVar P - MvPolynomial.aeval origVar P
  have hD_eval : ∀ x v : ConfigSpace d N,
      evalConfigJointPoly D x v =
        evalConfigJointPoly P (updateCoord x i k val) (ballWallLinearReflect N d i k v) -
          evalConfigJointPoly P (updateCoord x i k val) v := by
    intro x v
    dsimp only [D]
    rw [evalConfigJointPoly_sub]
    simp only [evalConfigJointPoly_def, eval_aeval_real']
    congr 1 <;> refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
    · cases s with
      | inl idx =>
        rcases idx with ⟨a, m⟩
        by_cases ha : a = i
        · subst ha
          by_cases hm : m = k
          · subst hm; simp [flipVar, updateCoord]
          · simp [flipVar, updateCoord, hm]
        · simp [flipVar, updateCoord, ha]
      | inr idx =>
        rcases idx with ⟨a, m⟩
        by_cases ha : a = i
        · subst ha
          by_cases hm : m = k
          · subst hm; simp [flipVar]
          · simp [flipVar, hm]
        · simp [flipVar, ha]
    · cases s with
      | inl idx =>
        rcases idx with ⟨a, m⟩
        by_cases ha : a = i
        · subst ha
          by_cases hm : m = k
          · subst hm; simp [origVar, updateCoord]
          · simp [origVar, updateCoord, hm]
        · simp [origVar, updateCoord, ha]
      | inr idx => simp [origVar]
  let Vq : Set (ConfigSpace d N) := (fun x ↦ updateCoord x i k val) ⁻¹' Metric.ball qStar r
  let Vp : Set (ConfigSpace d N) := {v : ConfigSpace d N | v i k ≠ 0}
  have hVq_open : IsOpen Vq := Metric.isOpen_ball.preimage (continuous_updateCoord i k val)
  have hVq_ne : Vq.Nonempty := by
    refine ⟨qStar, ?_⟩
    change updateCoord qStar i k val ∈ Metric.ball qStar r
    rw [updateCoord_eq_self hwall.1]
    exact Metric.mem_ball_self hr
  have hVp_open : IsOpen Vp := isOpen_ne.preimage (continuous_configCoord i k)
  have hVp_ne : Vp.Nonempty := by
    let v₀ : ConfigSpace d N :=
      WithLp.toLp 2 (fun a ↦ if a = i then EuclideanSpace.single k (1 : ℝ) else 0)
    refine ⟨v₀, ?_⟩
    change v₀ i k ≠ 0
    have hv₀_eq : v₀ i k = 1 := by
      dsimp only [v₀]
      simp only [↓reduceIte]
      change (PiLp.single (2 : ENNReal) k (1 : ℝ) : PiLp 2 (fun _ : Fin d ↦ ℝ)) k = 1
      rw [PiLp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hv₀_eq]
    exact one_ne_zero
  have hD_zero : D = 0 := by
    refine evalConfigJointPoly_eq_of_eqOn_open hVq_open hVp_open hVq_ne hVp_ne
      fun x hx v hv ↦ ?_
    rw [hD_eval, evalConfigJointPoly_zero, sub_eq_zero]
    exact hlocal (updateCoord x i k val) hx (by simp [updateCoord]) v hv
  have hfinal := hD_eval q p
  rw [hD_zero, evalConfigJointPoly_zero, updateCoord_eq_self hq] at hfinal
  linarith

private def mkPairConfig {N d : ℕ} (i j : Fin N) (u : EuclideanSpace ℝ (Fin d))
    (y : ConfigSpace d N) : ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then (1 / 2 : ℝ) • (y i + u)
    else if a = j then (1 / 2 : ℝ) • (y i - u)
    else y a)

private lemma mkPairConfig_sub {N d : ℕ} {i j : Fin N} (hij : i ≠ j)
    (u : EuclideanSpace ℝ (Fin d)) (y : ConfigSpace d N) :
    mkPairConfig i j u y i - mkPairConfig i j u y j = u := by
  simp [mkPairConfig, hij.symm]; module

private lemma mkPairConfig_add {N d : ℕ} {i j : Fin N} (hij : i ≠ j)
    (u : EuclideanSpace ℝ (Fin d)) (y : ConfigSpace d N) :
    mkPairConfig i j u y i + mkPairConfig i j u y j = y i := by
  simp [mkPairConfig, hij.symm]; module

private lemma mkPairConfig_recover {N d : ℕ} {i j : Fin N} (hij : i ≠ j) (q : ConfigSpace d N) :
    mkPairConfig i j (q i - q j)
      (WithLp.toLp 2 (fun a ↦ if a = i then q i + q j else q a)) = q := by
  ext a m
  by_cases hai : a = i
  · subst hai; simp [mkPairConfig]; ring
  · by_cases haj : a = j
    · subst haj; simp [mkPairConfig, hij.symm]; ring
    · simp [mkPairConfig, hai, haj]

private lemma inner_pairCollisionVel_sub {N d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {i j : Fin N}
    (hij : i ≠ j) {x : ConfigSpace d N} (hx : ‖x i - x j‖ = 2 * ρ) (v : ConfigSpace d N) :
    ⟪pairCollisionVel N d ρ i j x v i - pairCollisionVel N d ρ i j x v j, x i - x j⟫_ℝ =
      -⟪v i - v j, x i - x j⟫_ℝ := by
  set n : EuclideanSpace ℝ (Fin d) := (1 / (2 * ρ)) • (x i - x j)
  have hn : ‖n‖ = 1 := norm_pairUnit hρ hx
  have hi : pairCollisionVel N d ρ i j x v i = v i - ⟪v i - v j, n⟫_ℝ • n := by simp [n]
  have hj : pairCollisionVel N d ρ i j x v j = v j + ⟪v i - v j, n⟫_ℝ • n := by
    simp [n, hij.symm]
  have hdiff : pairCollisionVel N d ρ i j x v i - pairCollisionVel N d ρ i j x v j =
      (v i - v j) - (2 * ⟪v i - v j, n⟫_ℝ) • n := by
    rw [hi, hj]; module
  have hx_eq : x i - x j = (2 * ρ) • n := by
    dsimp [n]
    rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [hdiff, hx_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hnn]
  ring

private lemma joinedIn_ball_exterior {d : ℕ} {uStar : EuclideanSpace ℝ (Fin d)} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδa : δ ≤ a) (huStar : ‖uStar‖ = a)
    {u : EuclideanSpace ℝ (Fin d)} (hu_ball : u ∈ Metric.ball uStar δ) (hu_ext : a < ‖u‖) :
    JoinedIn (Metric.ball uStar δ ∩ {x | a < ‖x‖}) u ((1 + δ / (2 * a)) • uStar) := by
  set R : ℝ := ‖u‖
  have hR_gt : a < R := hu_ext
  have hR_lt : R < a + δ := by
    have hsub : ‖u‖ - ‖uStar‖ ≤ ‖u - uStar‖ := norm_sub_norm_le u uStar
    rw [huStar] at hsub
    linarith [Metric.mem_ball.mp hu_ball, dist_eq_norm u uStar]
  have hu_dot_pos : 0 < ⟪u, uStar⟫_ℝ := by
    have hnorm := norm_sub_sq_real u uStar
    have hdist : ‖u - uStar‖ ^ 2 < δ ^ 2 := by
      have := Metric.mem_ball.mp hu_ball
      rw [dist_eq_norm] at this
      nlinarith [norm_nonneg (u - uStar)]
    rw [huStar] at hnorm
    nlinarith
  let u₁ : EuclideanSpace ℝ (Fin d) := (R / a) • uStar
  have hu₁_norm : ‖u₁‖ = R := by
    rw [show u₁ = (R / a) • uStar from rfl, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by linarith) ha.le), huStar, div_mul_cancel₀ _ ha.ne']
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 - s) • u + s • u₁
  have hz_dot : ∀ s ∈ Set.Icc (0 : ℝ) 1, ⟪u, uStar⟫_ℝ ≤ ⟪z s, uStar⟫_ℝ := by
    intro s hs
    have hu₁_dot : ⟪u₁, uStar⟫_ℝ = R * a := by
      simp only [u₁, real_inner_smul_left, real_inner_self_eq_norm_sq, huStar]
      field_simp [ha.ne']
    have hcs : ⟪u, uStar⟫_ℝ ≤ R * a := by
      simpa [R, huStar] using real_inner_le_norm u uStar
    dsimp [z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu₁_dot]
    nlinarith [hs.1, hs.2]
  have hz_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s ≠ 0 := fun s hs h0 ↦ by
    have h := hz_dot s hs
    rw [h0, inner_zero_left] at h
    linarith
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (R / ‖z s‖) • z s
  have hz_cont : Continuous z :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1) := by
    refine ContinuousOn.smul (continuousOn_const.div hz_cont.norm.continuousOn
      fun s hs ↦ norm_ne_zero_iff.mpr (hz_ne s hs)) hz_cont.continuousOn
  have hJ₁ : JoinedIn (Metric.ball uStar δ ∩ {x | a < ‖x‖}) u u₁ := by
    refine JoinedIn.ofLine (f := γ₁) hγ₁_cont ?_ ?_ ?_
    · have h0 : z 0 = u := by simp [z]
      simp only [γ₁, h0, show ‖u‖ = R from rfl, div_self (by linarith : R ≠ 0), one_smul]
    · have h1 : z 1 = u₁ := by simp [z]
      simp only [γ₁, h1, hu₁_norm, div_self (by linarith : R ≠ 0), one_smul]
    · rintro _ ⟨s, hs, rfl⟩
      have hz_norm_pos : 0 < ‖z s‖ := norm_pos_iff.mpr (hz_ne s hs)
      have hz_norm_le : ‖z s‖ ≤ R := calc
        ‖(1 - s) • u + s • u₁‖ ≤ ‖(1 - s) • u‖ + ‖s • u₁‖ := norm_add_le _ _
        _ = (1 - s) * R + s * R := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
              Real.norm_of_nonneg hs.1, hu₁_norm]
        _ = R := by ring
      have hγ_norm : ‖γ₁ s‖ = R := by
        rw [show γ₁ s = (R / ‖z s‖) • z s from rfl, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by linarith) hz_norm_pos.le),
          div_mul_cancel₀ _ hz_norm_pos.ne']
      have hratio : 1 ≤ R / ‖z s‖ := (one_le_div hz_norm_pos).mpr hz_norm_le
      have hγ_dot : ⟪u, uStar⟫_ℝ ≤ ⟪γ₁ s, uStar⟫_ℝ := by
        have hz_s : 0 < ⟪z s, uStar⟫_ℝ := lt_of_lt_of_le hu_dot_pos (hz_dot s hs)
        simp only [γ₁, real_inner_smul_left]
        nlinarith [hz_dot s hs]
      refine ⟨?_, by simp [hγ_norm, hR_gt]⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖γ₁ s - uStar‖ ^ 2 < δ ^ 2 := by
        have h1 := norm_sub_sq_real (γ₁ s) uStar
        have h2 := norm_sub_sq_real u uStar
        have hu_dist : ‖u - uStar‖ ^ 2 < δ ^ 2 := by
          have := Metric.mem_ball.mp hu_ball
          rw [dist_eq_norm] at this
          nlinarith [norm_nonneg (u - uStar)]
        rw [hγ_norm, huStar] at h1
        rw [huStar] at h2
        nlinarith
      nlinarith [norm_nonneg (γ₁ s - uStar)]
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ ((1 - s) * (R / a) + s * (1 + δ / (2 * a))) • uStar
  have hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 1) := by dsimp [γ₂]; fun_prop
  have hJ₂ : JoinedIn (Metric.ball uStar δ ∩ {x | a < ‖x‖}) u₁ ((1 + δ / (2 * a)) • uStar) := by
    refine JoinedIn.ofLine (f := γ₂) hγ₂_cont (by simp [γ₂, u₁]) (by simp [γ₂]) ?_
    rintro _ ⟨s, hs, rfl⟩
    set c : ℝ := (1 - s) * (R / a) + s * (1 + δ / (2 * a))
    have hc_gt : 1 < c := by
      have h1 : 1 < R / a := (one_lt_div ha).mpr hR_gt
      have h2 : 1 < 1 + δ / (2 * a) := by
        have hpos : 0 < δ / (2 * a) := div_pos hδ (by positivity)
        linarith
      have hdiff1 : 0 < (1 - s) * (R / a - 1) + s * (1 + δ / (2 * a) - 1) := by
        have hp1 : 0 ≤ (1 - s) * (R / a - 1) := mul_nonneg (by linarith [hs.2]) (by linarith)
        have hp2 : 0 ≤ s * (1 + δ / (2 * a) - 1) := mul_nonneg hs.1 (by linarith)
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · linarith
        · linarith [mul_pos hs_pos (by linarith : 0 < 1 + δ / (2 * a) - 1)]
      dsimp [c]; linarith
    have hc_lt : c < 1 + δ / a := by
      have h1 : R / a < 1 + δ / a := by
        rw [div_lt_iff₀ ha]; nlinarith [div_mul_cancel₀ δ ha.ne']
      have h2 : 1 + δ / (2 * a) < 1 + δ / a := by
        have : δ / (2 * a) < δ / a := by rw [div_lt_div_iff₀ (by positivity) ha]; nlinarith
        linarith
      have hdiff2 : (1 - s) * (1 + δ / a - R / a) + s * (1 + δ / a - (1 + δ / (2 * a))) > 0 := by
        have hp1 : 0 ≤ (1 - s) * (1 + δ / a - R / a) :=
          mul_nonneg (by linarith [hs.2]) (by linarith)
        have hp2 : 0 ≤ s * (1 + δ / a - (1 + δ / (2 * a))) := mul_nonneg hs.1 (by linarith)
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · linarith
        · linarith [mul_pos hs_pos (by linarith : 0 < 1 + δ / a - (1 + δ / (2 * a)))]
      dsimp [c]; linarith
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show γ₂ s - uStar = (c - 1) • uStar by dsimp [γ₂, c]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), huStar, show (c - 1) * a = c * a - a by ring]
      have := (lt_div_iff₀ ha).mp (show c < (a + δ) / a by rwa [add_div, div_self ha.ne'])
      linarith
    · simp only [Set.mem_ofPred_eq, γ₂, norm_smul, huStar]
      rw [Real.norm_of_nonneg (by linarith [hc_gt])]
      change a < c * a
      nlinarith
  exact hJ₁.trans hJ₂

private lemma isOpen_SPair {N d : ℕ} (ρ : ℝ) (L : Fin d → ℝ) (i j : Fin N) :
    IsOpen {x : ConfigSpace d N | (∀ a : Fin N, x a ∈ boxInterior d ρ L) ∧
      ∀ a b : Fin N, a ≠ b → s(a, b) ≠ s(i, j) → 2 * ρ < ‖x a - x b‖} := by
  have h1 : IsOpen (⋂ a : Fin N, (fun x : ConfigSpace d N ↦ x a) ⁻¹' boxInterior d ρ L) :=
    isOpen_iInter_of_finite fun a ↦
      (isOpen_boxInterior d ρ L).preimage (continuous_configParticle a)
  have h2 : IsOpen (⋂ ab : {ab : Fin N × Fin N // ab.1 ≠ ab.2 ∧ s(ab.1, ab.2) ≠ s(i, j)},
      {x : ConfigSpace d N | 2 * ρ < ‖x ab.1.1 - x ab.1.2‖}) :=
    isOpen_iInter_of_finite fun ab ↦ isOpen_pairDist_gt ab.1.1 ab.1.2 (2 * ρ)
  convert h1.inter h2 using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
    Subtype.forall, Prod.forall, and_imp]

private lemma isOpen_W_pair {N d : ℕ} (i j : Fin N) (qStar : ConfigSpace d N) (δ : ℝ) :
    IsOpen {x : ConfigSpace d N | ‖(x i - x j) - (qStar i - qStar j)‖ < δ ∧
      ‖(x i + x j) - (qStar i + qStar j)‖ < δ ∧
      ∀ a : Fin N, a ≠ i → a ≠ j → ‖x a - qStar a‖ < δ} := by
  have h1 : IsOpen {x : ConfigSpace d N | ‖(x i - x j) - (qStar i - qStar j)‖ < δ} :=
    isOpen_lt (((continuous_configParticle i).sub
      (continuous_configParticle j)).sub continuous_const).norm continuous_const
  have h2 : IsOpen {x : ConfigSpace d N | ‖(x i + x j) - (qStar i + qStar j)‖ < δ} :=
    isOpen_lt (((continuous_configParticle i).add
      (continuous_configParticle j)).sub continuous_const).norm continuous_const
  have h3 : IsOpen (⋂ a : {a : Fin N // a ≠ i ∧ a ≠ j},
      {x : ConfigSpace d N | ‖x a.1 - qStar a.1‖ < δ}) :=
    isOpen_iInter_of_finite fun a ↦ isOpen_lt
      ((continuous_configParticle a.1).sub continuous_const).norm continuous_const
  convert (h1.inter h2).inter h3 using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, and_imp]
  tauto

/-- **Pair collision law**: when `d ≥ 2`, `ρ > 0`, and `(i, j)` is an edge of `collisionGraph`,
the global polynomial continuation `P` is invariant under the elastic pair collision law
`pairCollisionVel N d ρ i j q` on the entire collision sphere `{q | ‖q i - q j‖ = 2 * ρ}`. -/
theorem pair_collision_poly_law {N d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    {i j : Fin N} (hadj : (collisionGraph N d ρ L Ω_γ).Adj i j)
    (q p : ConfigSpace d N) (hq : ‖q i - q j‖ = 2 * ρ) :
    evalConfigJointPoly P q (pairCollisionVel N d ρ i j q p) = evalConfigJointPoly P q p := by
  rcases hadj with ⟨hij, γ, hγ_cont, hγ_mem, hcoll⟩
  set qStar : ConfigSpace d N := γ 1
  have : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := by
    have hmem1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.mp hmem1
  have hclos : qStar ∈ closure Ω_γ := mem_closure_of_tendsto (b := 𝓝[Set.Ico 0 1] 1)
    ((hγ_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ico_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hγ_mem t ht)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_SPair ρ L i j) qStar ⟨hcoll.2.1, hcoll.2.2.2⟩
  let δ : ℝ := min ρ (r / (N + 1 : ℝ))
  have hδ : 0 < δ := lt_min hρ (div_pos hr (by positivity))
  have hδ_le_ρ : δ ≤ ρ := min_le_left _ _
  let W : Set (ConfigSpace d N) :=
    {x | ‖(x i - x j) - (qStar i - qStar j)‖ < δ ∧
      ‖(x i + x j) - (qStar i + qStar j)‖ < δ ∧
      ∀ a : Fin N, a ≠ i → a ≠ j → ‖x a - qStar a‖ < δ}
  have hW_open : IsOpen W := isOpen_W_pair i j qStar δ
  have hW_ball : W ⊆ Metric.ball qStar r := by
    intro x hx
    have hcoord : ∀ a : Fin N, ‖x a - qStar a‖ < δ := by
      intro a
      by_cases hai : a = i
      · subst hai
        have htri : x a - qStar a = (1 / 2 : ℝ) • (((x a + x j) - (qStar a + qStar j)) +
            ((x a - x j) - (qStar a - qStar j))) := by module
        rw [htri, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le ((x a + x j) - (qStar a + qStar j))
          ((x a - x j) - (qStar a - qStar j)), hx.1, hx.2.1]
      · by_cases haj : a = j
        · subst haj
          have htri : x a - qStar a = (1 / 2 : ℝ) • (((x i + x a) - (qStar i + qStar a)) -
              ((x i - x a) - (qStar i - qStar a))) := by module
          rw [htri, norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith [norm_sub_le ((x i + x a) - (qStar i + qStar a))
            ((x i - x a) - (qStar i - qStar a)), hx.1, hx.2.1]
        · exact hx.2.2 a hai haj
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖x - qStar‖ ^ 2 < r ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hNδ : (N : ℝ) * δ < r := by
        have hle : δ ≤ r / (N + 1 : ℝ) := min_le_right _ _
        calc
          (N : ℝ) * δ ≤ (N : ℝ) * (r / (N + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)
          _ < r := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      have hδ_le_r : δ ≤ r := (min_le_right _ _).trans (div_le_self hr.le (by linarith))
      calc
        ∑ a : Fin N, ‖(x - qStar) a‖ ^ 2 ≤ ∑ _a : Fin N, δ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            have := hcoord a; rw [PiLp.sub_apply]; nlinarith [norm_nonneg (x a - qStar a)]
        _ = (N : ℝ) * δ ^ 2 := by simp
        _ < r ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith [norm_nonneg (x - qStar)]
  let Bext : Set (ConfigSpace d N) := W ∩ {x | 2 * ρ < ‖x i - x j‖}
  have hBext_sub : Bext ⊆ collisionFreeConfig N d ρ L := by
    rintro x ⟨hxW, hxij⟩
    have hxS := hball (hW_ball hxW)
    refine ⟨hxS.1, fun a b hab ↦ ?_⟩
    by_cases hmk : s(a, b) = s(i, j)
    · rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxij
      · simpa [norm_sub_rev] using hxij
    · exact hxS.2 a b hab hmk
  let uStar : EuclideanSpace ℝ (Fin d) := qStar i - qStar j
  let u₀ : EuclideanSpace ℝ (Fin d) := (1 + δ / (4 * ρ)) • uStar
  let yStar : ConfigSpace d N :=
    WithLp.toLp 2 (fun a ↦ if a = i then qStar i + qStar j else qStar a)
  let q₀ : ConfigSpace d N := mkPairConfig i j u₀ yStar
  have hu₀_dist : ‖u₀ - uStar‖ < δ := by
    rw [show u₀ - uStar = (δ / (4 * ρ)) • uStar by dsimp [u₀]; module, norm_smul,
      Real.norm_of_nonneg (by positivity), hcoll.2.2.1]
    have hmul : δ / (4 * ρ) * (2 * ρ) = δ / 2 := by field_simp [hρ.ne']; ring
    linarith
  have hu₀_ext : 2 * ρ < ‖u₀‖ := by
    have hnorm : ‖u₀‖ = (1 + δ / (4 * ρ)) * (2 * ρ) := by
      dsimp [u₀]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hcoll.2.2.1]
    rw [hnorm]
    have hmul : δ / (4 * ρ) * (2 * ρ) = δ / 2 := by field_simp [hρ.ne']; ring
    linarith
  have hBext_conn : IsConnected Bext := by
    have hq₀_mem : q₀ ∈ Bext := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [show q₀ = mkPairConfig i j u₀ yStar from rfl, mkPairConfig_sub hij]
        exact hu₀_dist
      · rw [show q₀ = mkPairConfig i j u₀ yStar from rfl, mkPairConfig_add hij]
        simp [yStar, hδ]
      · intro a hai haj
        simp [q₀, mkPairConfig, yStar, hai, haj, hδ]
      · change 2 * ρ < ‖q₀ i - q₀ j‖
        rw [show q₀ = mkPairConfig i j u₀ yStar from rfl, mkPairConfig_sub hij]
        exact hu₀_ext
    refine IsPathConnected.isConnected ⟨q₀, hq₀_mem, fun x ⟨hxW, hxij⟩ ↦ ?_⟩
    let yx : ConfigSpace d N := WithLp.toLp 2 (fun a ↦ if a = i then x i + x j else x a)
    have hJ₁ : JoinedIn Bext x (mkPairConfig i j u₀ yx) := by
      have hJ_euclid := joinedIn_ball_exterior (mul_pos two_pos hρ) hδ (by linarith)
        hcoll.2.2.1 (Metric.mem_ball.mpr (by simpa [dist_eq_norm, uStar] using hxW.1)) hxij
      have hmap : ContinuousOn (fun u ↦ mkPairConfig i j u yx)
          (Metric.ball uStar δ ∩ {u | 2 * ρ < ‖u‖}) := by
        refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)).continuousOn
        by_cases hai : a = i
        · subst hai
          have hsub : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) • (yx a + u)) :=
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ)).smul
              (continuous_const.add continuous_id)
          simpa [mkPairConfig] using hsub
        · by_cases haj : a = j
          · subst haj
            have hsub : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) • (yx i - u)) :=
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ)).smul
                (continuous_const.sub continuous_id)
            simpa [mkPairConfig, hai] using hsub
          · simpa [mkPairConfig, hai, haj] using continuous_const
      have hJ_lift := hJ_euclid.map hmap
      have hu₀_eq : (1 + δ / (2 * (2 * ρ))) • uStar = u₀ := by dsimp [u₀]; congr 1; ring
      rw [mkPairConfig_recover hij x, hu₀_eq] at hJ_lift
      refine hJ_lift.mono ?_
      rintro _ ⟨u, ⟨hu_ball, hu_ext⟩, rfl⟩
      refine ⟨⟨?_, ?_, fun a hai haj ↦ ?_⟩, ?_⟩
      · change ‖mkPairConfig i j u yx i - mkPairConfig i j u yx j - (qStar i - qStar j)‖ < δ
        rw [mkPairConfig_sub hij]
        simpa [dist_eq_norm, uStar] using Metric.mem_ball.mp hu_ball
      · change ‖mkPairConfig i j u yx i + mkPairConfig i j u yx j - (qStar i + qStar j)‖ < δ
        rw [mkPairConfig_add hij]; simpa [yx] using hxW.2.1
      · simpa [mkPairConfig, yx, hai, haj] using hxW.2.2 a hai haj
      · change 2 * ρ < ‖mkPairConfig i j u yx i - mkPairConfig i j u yx j‖
        rw [mkPairConfig_sub hij]; exact hu_ext
    let γy : ℝ → ConfigSpace d N := fun s ↦ mkPairConfig i j u₀ ((1 - s) • yx + s • yStar)
    have hγy_base : Continuous (fun s : ℝ ↦ (1 - s) • yx + s • yStar) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγy_cont : ContinuousOn γy (Set.Icc 0 1) := by
      refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)).continuousOn
      by_cases hai : a = i
      · subst hai
        have hsub : Continuous (fun s : ℝ ↦
            (1 / 2 : ℝ) • (((1 - s) • yx + s • yStar) a + u₀)) :=
          (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).smul
            (((continuous_configParticle a).comp hγy_base).add continuous_const)
        simpa [γy, mkPairConfig] using hsub
      · by_cases haj : a = j
        · subst haj
          have hsub : Continuous (fun s : ℝ ↦
              (1 / 2 : ℝ) • (((1 - s) • yx + s • yStar) i - u₀)) :=
            (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).smul
              (((continuous_configParticle i).comp hγy_base).sub continuous_const)
          simpa [γy, mkPairConfig, hai] using hsub
        · have hsub : Continuous (fun s : ℝ ↦ ((1 - s) • yx + s • yStar) a) :=
            (continuous_configParticle a).comp hγy_base
          simpa [γy, mkPairConfig, hai, haj] using hsub
    have hJ₂ : JoinedIn Bext (mkPairConfig i j u₀ yx) q₀ := by
      refine JoinedIn.ofLine (f := γy) hγy_cont (by simp [γy]) (by simp [γy, q₀]) ?_
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨⟨?_, ?_, fun a hai haj ↦ ?_⟩, ?_⟩
      · dsimp only [γy]; rw [mkPairConfig_sub hij]; exact hu₀_dist
      · dsimp only [γy]; rw [mkPairConfig_add hij]
        have heq : ((1 - s) • yx + s • yStar) i - (qStar i + qStar j) =
            (1 - s) • ((x i + x j) - (qStar i + qStar j)) := by simp [yx, yStar]; module
        rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
        nlinarith [hs.1, hs.2, norm_nonneg ((x i + x j) - (qStar i + qStar j)), hxW.2.1]
      · have heq : γy s a - qStar a = (1 - s) • (x a - qStar a) := by
          simp [γy, mkPairConfig, yx, yStar, hai, haj]; module
        rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
        nlinarith [hs.1, hs.2, norm_nonneg (x a - qStar a), hxW.2.2 a hai haj]
      · change 2 * ρ < ‖γy s i - γy s j‖
        dsimp only [γy]; rw [mkPairConfig_sub hij]; exact hu₀_ext
    exact (hJ₁.trans hJ₂).symm
  have hBext_Ω : Bext ⊆ Ω_γ := by
    obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp hclos W hW_open (by simp [W, hδ])
    exact hΩ.subset_of_isConnected hBext_conn hBext_sub ⟨y, ⟨hyW, (hΩ.subset hyΩ).2 i j hij⟩, hyΩ⟩
  have hlocal : ∀ x ∈ W, ‖x i - x j‖ = 2 * ρ → ∀ v : ConfigSpace d N,
      ⟪v i - v j, x i - x j⟫_ℝ ≠ 0 →
      evalConfigJointPoly P x (pairCollisionVel N d ρ i j x v) = evalConfigJointPoly P x v := by
    intro x hxW hxnorm v hinner
    have hin : ∀ v₀ : ConfigSpace d N, ⟪v₀ i - v₀ j, x i - x j⟫_ℝ < 0 →
        evalConfigJointPoly P x (pairCollisionVel N d ρ i j x v₀) =
          evalConfigJointPoly P x v₀ := by
      intro v₀ hv₀
      obtain ⟨ε, hε, hxball⟩ := Metric.isOpen_iff.mp hW_open x hxW
      let ε₀ : ℝ := ε / (‖v₀‖ + 1)
      have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
      let v₁ := pairCollisionVel N d ρ i j x v₀
      have hv₁_norm : ‖v₁‖ = ‖v₀‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        exact sum_sq_norm_pairCollisionVel hij hxnorm v₀ Finset.univ
          (Finset.mem_univ i) (Finset.mem_univ j)
      have hball_step : ∀ (w : ConfigSpace d N) (s : ℝ), ‖w‖ = ‖v₀‖ → |s| < ε₀ →
          x + s • w ∈ W := by
        intro w s hw hs
        apply hxball
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, hw]
        calc
          |s| * ‖v₀‖ ≤ ε₀ * ‖v₀‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
          _ < ε := by dsimp [ε₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      have hv₁_inner : 0 < ⟪v₁ i - v₁ j, x i - x j⟫_ℝ := by
        rw [show v₁ = pairCollisionVel N d ρ i j x v₀ from rfl,
          inner_pairCollisionVel_sub hρ hij hxnorm v₀]
        linarith
      have hx_pair : IsPurePairCollision N d ρ L i j x :=
        ⟨hij, (hball (hW_ball hxW)).1, hxnorm, (hball (hW_ball hxW)).2⟩
      refine evalConfigJointPoly_eq_of_twoSegment hf_int hP_eq hε₀ (fun s hs ↦ hBext_Ω ?_)
          (fun s hs ↦ hBext_Ω ?_) (Or.inr ⟨i, j, hx_pair, rfl⟩)
      · refine ⟨hball_step v₀ s rfl (abs_lt.mpr ⟨hs.1, by linarith [hs.2]⟩), ?_⟩
        change 2 * ρ < ‖(x + s • v₀) i - (x + s • v₀) j‖
        rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), ← hxnorm,
          show (x + s • v₀) i - (x + s • v₀) j = (x i - x j) + s • (v₀ i - v₀ j) by
            simp; module,
          norm_add_sq_real, real_inner_smul_right]
        have hpos_cross : 0 < 2 * (s * ⟪x i - x j, v₀ i - v₀ j⟫_ℝ) := by
          rw [real_inner_comm]
          exact mul_pos two_pos (mul_pos_of_neg_of_neg hs.2 hv₀)
        nlinarith [sq_nonneg ‖s • (v₀ i - v₀ j)‖]
      · refine ⟨hball_step v₁ s hv₁_norm (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩), ?_⟩
        change 2 * ρ < ‖(x + s • v₁) i - (x + s • v₁) j‖
        rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), ← hxnorm,
          show (x + s • v₁) i - (x + s • v₁) j = (x i - x j) + s • (v₁ i - v₁ j) by
            simp; module,
          norm_add_sq_real, real_inner_smul_right]
        have hpos_cross : 0 < 2 * (s * ⟪x i - x j, v₁ i - v₁ j⟫_ℝ) := by
          rw [real_inner_comm]
          exact mul_pos two_pos (mul_pos hs.1 hv₁_inner)
        nlinarith [sq_nonneg ‖s • (v₁ i - v₁ j)‖]
    rcases lt_or_gt_of_ne hinner with hlt | hgt
    · exact hin v hlt
    · have hv'_inner : ⟪pairCollisionVel N d ρ i j x v i - pairCollisionVel N d ρ i j x v j,
          x i - x j⟫_ℝ < 0 := by
        rw [inner_pairCollisionVel_sub hρ hij hxnorm v]; linarith
      have hres := hin (pairCollisionVel N d ρ i j x v) hv'_inner
      rw [pairCollisionVel_involutive hρ hij hxnorm v] at hres
      exact hres.symm
  let innerPoly : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ :=
    ∑ m : Fin d, (MvPolynomial.X (.inr (i, m)) - MvPolynomial.X (.inr (j, m))) *
      (MvPolynomial.X (.inl (i, m)) - MvPolynomial.X (.inl (j, m)))
  let pairSubst : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) →
      MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ
    | .inl idx => MvPolynomial.X (.inl idx)
    | .inr (a, m) =>
      if a = i then MvPolynomial.X (.inr (i, m)) -
        MvPolynomial.C (1 / (4 * ρ ^ 2)) * innerPoly *
          (MvPolynomial.X (.inl (i, m)) - MvPolynomial.X (.inl (j, m)))
      else if a = j then MvPolynomial.X (.inr (j, m)) +
        MvPolynomial.C (1 / (4 * ρ ^ 2)) * innerPoly *
          (MvPolynomial.X (.inl (i, m)) - MvPolynomial.X (.inl (j, m)))
      else MvPolynomial.X (.inr (a, m))
  let D : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ :=
    MvPolynomial.aeval pairSubst P - P
  have hD_eval : ∀ x v : ConfigSpace d N,
      evalConfigJointPoly D x v =
        evalConfigJointPoly P x (pairCollisionVel N d ρ i j x v) - evalConfigJointPoly P x v := by
    intro x v
    dsimp only [D]
    rw [evalConfigJointPoly_sub]
    congr 1
    simp only [evalConfigJointPoly_def, eval_aeval_real']
    refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
    have hinner_eval :
        MvPolynomial.eval (Sum.elim (fun idx : Fin N × Fin d ↦ x idx.1 idx.2)
          (fun idx : Fin N × Fin d ↦ v idx.1 idx.2)) innerPoly =
          ⟪v i - v j, x i - x j⟫_ℝ := by
      simp only [innerPoly, map_sum, map_mul, map_sub, MvPolynomial.eval_X, Sum.elim_inl,
        Sum.elim_inr]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_comm]
    cases s with
    | inl idx => simp [pairSubst]
    | inr idx =>
      rcases idx with ⟨a, m⟩
      by_cases hai : a = i
      · subst hai; simp [pairSubst, hinner_eval, inner_smul_right, smul_eq_mul]; ring
      · by_cases haj : a = j
        · subst haj; simp [pairSubst, hinner_eval, inner_smul_right, smul_eq_mul, hij.symm]; ring
        · simp [pairSubst, hai, haj]
  have hW_all_v : ∀ x ∈ W, ‖x i - x j‖ = 2 * ρ → ∀ v : ConfigSpace d N,
      evalConfigJointPoly D x v = 0 := by
    intro x hxW hxnorm v
    let D_v : MvPolynomial (Fin N × Fin d) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun idx ↦ MvPolynomial.C (x idx.1 idx.2)) MvPolynomial.X) D
    have hDv_eval : ∀ w : ConfigSpace d N, evalConfigPoly D_v w = evalConfigJointPoly D x w := by
      intro w
      dsimp [D_v]
      rw [evalConfigPoly_def, evalConfigJointPoly_def]
      induction D using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X p₁ s hp₁ => cases s <;> simp [hp₁]
    let Vp : Set (ConfigSpace d N) := {w : ConfigSpace d N | ⟪w i - w j, x i - x j⟫_ℝ ≠ 0}
    have hVp_open : IsOpen Vp := isOpen_ne.preimage
      (((continuous_configParticle i).sub (continuous_configParticle j)).inner continuous_const)
    have hVp_ne : Vp.Nonempty := by
      refine ⟨WithLp.toLp 2 (fun a ↦ if a = i then x i - x j else 0), ?_⟩
      simp only [Vp, Set.mem_ofPred_eq, ↓reduceIte, hij.symm, sub_zero,
        real_inner_self_eq_norm_sq, hxnorm]
      positivity
    have hDv_zero : D_v = 0 := by
      refine evalConfigPoly_eq_of_eqOn_open hVp_open hVp_ne fun w hw ↦ ?_
      rw [hDv_eval, hD_eval, evalConfigPoly_def, map_zero, sub_eq_zero]
      exact hlocal x hxW hxnorm w hw
    rw [← hDv_eval v, hDv_zero, evalConfigPoly_def, map_zero]
  let YOpen : Set (ConfigSpace d N) :=
    {y | ‖y i - (qStar i + qStar j)‖ < δ ∧ ∀ a : Fin N, a ≠ i → a ≠ j → ‖y a - qStar a‖ < δ}
  have hYOpen_open : IsOpen YOpen := by
    have h1 : IsOpen {y : ConfigSpace d N | ‖y i - (qStar i + qStar j)‖ < δ} :=
      isOpen_lt ((continuous_configParticle i).sub continuous_const).norm continuous_const
    have h2 : IsOpen (⋂ a : {a : Fin N // a ≠ i ∧ a ≠ j},
        {y : ConfigSpace d N | ‖y a.1 - qStar a.1‖ < δ}) :=
      isOpen_iInter_of_finite fun a ↦ isOpen_lt
        ((continuous_configParticle a.1).sub continuous_const).norm continuous_const
    convert h1.inter h2 using 1
    ext y
    simp only [YOpen, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      and_imp]
  have hYOpen_ne : YOpen.Nonempty :=
    ⟨yStar, ⟨by simp [yStar, hδ], fun a hai _ ↦ by simp [yStar, hai, hδ]⟩⟩
  have hball_all_y : ∀ u ∈ Metric.ball uStar δ ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d))
      (2 * ρ), ∀ y : ConfigSpace d N, evalConfigJointPoly D (mkPairConfig i j u y) p = 0 := by
    intro u ⟨hu_ball, hu_sph⟩ y
    let gY : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) → MvPolynomial (Fin N × Fin d) ℝ
      | .inl (a, m) =>
        if a = i then (1 / 2 : ℝ) • (MvPolynomial.X (i, m) + MvPolynomial.C (u m))
        else if a = j then (1 / 2 : ℝ) • (MvPolynomial.X (i, m) - MvPolynomial.C (u m))
        else MvPolynomial.X (a, m)
      | .inr idx => MvPolynomial.C (p idx.1 idx.2)
    let DY : MvPolynomial (Fin N × Fin d) ℝ := MvPolynomial.aeval gY D
    have hDY_eval : ∀ y' : ConfigSpace d N,
        evalConfigPoly DY y' = evalConfigJointPoly D (mkPairConfig i j u y') p := by
      intro y'
      simp only [DY, evalConfigPoly_def, evalConfigJointPoly_def, eval_aeval_real']
      refine congrArg (fun g ↦ MvPolynomial.eval g D) (funext fun s ↦ ?_)
      cases s with
      | inl idx =>
        rcases idx with ⟨a, m⟩
        by_cases hai : a = i
        · subst hai; simp [gY, mkPairConfig]
        · by_cases haj : a = j
          · subst haj; simp [gY, mkPairConfig, hij.symm]
          · simp [gY, mkPairConfig, hai, haj]
      | inr idx => simp [gY]
    have hDY_zero : DY = 0 := by
      refine evalConfigPoly_eq_of_eqOn_open hYOpen_open hYOpen_ne fun y' hy' ↦ ?_
      rw [hDY_eval, evalConfigPoly_def, map_zero]
      refine hW_all_v (mkPairConfig i j u y') ⟨?_, ?_, ?_⟩ ?_ p
      · rw [mkPairConfig_sub hij]; simpa [dist_eq_norm, uStar] using Metric.mem_ball.mp hu_ball
      · rw [mkPairConfig_add hij]; exact hy'.1
      · intro a hai haj; simpa [mkPairConfig, hai, haj] using hy'.2 a hai haj
      · rw [mkPairConfig_sub hij]; exact mem_sphere_zero_iff_norm.mp hu_sph
    rw [← hDY_eval y, hDY_zero, evalConfigPoly_def, map_zero]
  have hsphere_all : ∀ y : ConfigSpace d N, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 2 * ρ →
      evalConfigJointPoly D (mkPairConfig i j u y) p = 0 := by
    intro y u hu
    let gU : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) → MvPolynomial (Fin d) ℝ
      | .inl (a, m) =>
        if a = i then (1 / 2 : ℝ) • (MvPolynomial.C (y i m) + MvPolynomial.X m)
        else if a = j then (1 / 2 : ℝ) • (MvPolynomial.C (y i m) - MvPolynomial.X m)
        else MvPolynomial.C (y a m)
      | .inr idx => MvPolynomial.C (p idx.1 idx.2)
    let DU : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval gU D
    have hDU_eval : ∀ u' : EuclideanSpace ℝ (Fin d),
        evalEuclidPoly DU u' = evalConfigJointPoly D (mkPairConfig i j u' y) p := by
      intro u'
      simp only [DU, evalEuclidPoly_def, evalConfigJointPoly_def, eval_aeval_real']
      refine congrArg (fun g ↦ MvPolynomial.eval g D) (funext fun s ↦ ?_)
      cases s with
      | inl idx =>
        rcases idx with ⟨a, m⟩
        by_cases hai : a = i
        · subst hai; simp [gU, mkPairConfig]
        · by_cases haj : a = j
          · subst haj; simp [gU, mkPairConfig, hij.symm]
          · simp [gU, mkPairConfig, hai, haj]
      | inr idx => simp [gU]
    refine (hDU_eval u).symm.trans ?_
    refine evalEuclidPoly_eq_zero_on_sphere_of_nhds hd (mul_pos two_pos hρ) Metric.isOpen_ball
      ⟨uStar, Metric.mem_ball_self hδ, mem_sphere_zero_iff_norm.mpr hcoll.2.2.1⟩
      (fun u' ⟨hu'_ball, hu'_sph⟩ ↦ ?_) u hu
    rw [hDU_eval u']
    exact hball_all_y u' ⟨hu'_ball, hu'_sph⟩ y
  have hfinal := hsphere_all (WithLp.toLp 2 (fun a ↦ if a = i then q i + q j else q a))
    (q i - q j) hq
  rw [mkPairConfig_recover hij q, hD_eval, sub_eq_zero] at hfinal
  exact hfinal

end ContinuationAndBoundaries

end Papers.arxiv_2608_29694
