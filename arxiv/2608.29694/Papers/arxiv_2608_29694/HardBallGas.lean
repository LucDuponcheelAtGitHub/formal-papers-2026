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

public import Papers.arxiv_2608_29694.HardBallCollisions

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2608_29694.DiscBilliard
import Papers.arxiv_2608_29694.PolynomialContinuation

/-!
# Symmetries and First Integrals of the Boltzmann--Gibbs Hard-Ball Gas

Formalizes Section 4 (Lemma 3, Lemma 4, Lemma 5, Lemma 6), Theorem 2, and the Figure 1
narrow-channel non-vacuity and disconnected-graph sharpness results from Gleb Smirnov's *First
integrals of dense hard-ball gases* (`arXiv:2608.29694`). All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29694».hardBall_wall_reflection_symmetry`: wall-reflection symmetry of the
  global polynomial continuation when a ball can collide with a coordinate wall (Lemma 3).
* `Papers.«arxiv-2608.29694».hardBall_pair_exchange_symmetry`: particle-exchange symmetry along
  edges of the collision graph via the coupled formal disc billiard (Lemma 4).
* `Papers.«arxiv-2608.29694».hardBall_wall_propagation`: propagation of wall-reflection symmetry
  along edges of the collision graph (Lemma 5).
* `Papers.«arxiv-2608.29694».hardBall_global_symmetries`: full permutation symmetry and wall
  reflection symmetry for every ball and every wall when `Γ_γ` is connected (Lemma 6).
* `Papers.«arxiv-2608.29694».hardBallGas_firstIntegral_eq_poly_totalKineticEnergy`: Theorem 2,
  showing every polynomial-in-momentum first integral of a Boltzmann--Gibbs hard-ball gas with
  connected collision graph `Γ_γ` (`N ≥ 2`, `d ≥ 2`) is a polynomial in the total kinetic energy.
* `Papers.«arxiv-2608.29694».narrowChannelConfigSpace`,
  `Papers.«arxiv-2608.29694».narrowChannelOrderedComponent`,
  `Papers.«arxiv-2608.29694».narrowChannel_disconnected_and_connectedComponent`,
  `Papers.«arxiv-2608.29694».narrowChannel_collisionGraph_connected`,
  `Papers.«arxiv-2608.29694».narrowChannel_firstIntegral_eq_poly_totalKineticEnergy`,
  `Papers.«arxiv-2608.29694».exists_firstIntegral_not_poly_totalKineticEnergy_of_not_connected`:
  non-vacuity witness for Figure 1 (disconnected `Ω`, connected `Γ_γ`) and sharpness of
  collision-graph connectedness.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Section 1 (lines 162--215, 271--342): `hardBallGas_firstIntegral_eq_poly_totalKineticEnergy`,
    `narrowChannelConfigSpace`, `narrowChannelOrderedComponent`,
    `narrowChannel_disconnected_and_connectedComponent`, `narrowChannel_collisionGraph_connected`,
    `narrowChannel_firstIntegral_eq_poly_totalKineticEnergy`,
    `exists_firstIntegral_not_poly_totalKineticEnergy_of_not_connected`.
  - Section 4 (lines 640--932): `hardBall_wall_reflection_symmetry`,
    `hardBall_pair_exchange_symmetry`, `hardBall_wall_propagation`, `hardBall_global_symmetries`,
    `hardBallGas_firstIntegral_eq_poly_totalKineticEnergy`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### 1. Wall Symmetry (Lemma 3) -/

section WallSymmetry

private def basisConfig {d N : ℕ} (i : Fin N) (k : Fin d) : ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦ if a = i then EuclideanSpace.single k (1 : ℝ) else 0)

private lemma basisConfig_apply {d N : ℕ} (i : Fin N) (k : Fin d) (a : Fin N) (m : Fin d) :
    basisConfig i k a m = if a = i ∧ m = k then 1 else 0 := by
  by_cases ha : a = i
  · subst ha
    by_cases hm : m = k
    · subst hm
      simp [basisConfig]
    · simp [basisConfig, hm]
  · simp [basisConfig, ha]

private lemma ballWallAffineReflect_eq_sub_smul {N d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (i : Fin N) (k : Fin d) (upper : Bool) (q p : ConfigSpace d N) {t : ℝ}
    (ht : (q + t • p) i k = if upper then L k - ρ else ρ) :
    q + t • p - t • ballWallLinearReflect N d i k p =
      ballWallAffineReflect N d ρ L i k upper q := by
  have htp : t * p i k = (if upper then L k - ρ else ρ) - q i k := by
    have h1 : q i k + t * p i k = if upper then L k - ρ else ρ := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ht
    linarith
  ext a m
  by_cases ha : a = i
  · subst ha
    by_cases hm : m = k
    · subst hm
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ballWallLinearReflect_apply, ballWallAffineReflect_apply, ↓reduceIte]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htp ⊢ <;> linarith
    · simp [hm]
  · simp [ha]

private lemma hardBall_wall_reflection_symmetry_of_ne {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    (hP_ff : ∀ q p : ConfigSpace d N, ∀ t : ℝ,
      evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p)
    {i : Fin N} {k : Fin d} {upper : Bool} {qStar : ConfigSpace d N}
    (hwall : IsPureWallCollision N d ρ L i k upper qStar)
    (hclos : qStar ∈ closure Ω_γ)
    (q p : ConfigSpace d N) (hp : p i k ≠ 0) :
    evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k upper q)
      (ballWallLinearReflect N d i k p) = evalConfigJointPoly P q p := by
  let val : ℝ := if upper then L k - ρ else ρ
  let t : ℝ := (val - q i k) / p i k
  have hhit : (q + t • p) i k = if upper then L k - ρ else ρ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, val]
    rw [div_mul_cancel₀ _ hp]
    ring
  have hrefl_pos := ballWallAffineReflect_eq_sub_smul ρ L i k upper q p hhit
  calc
    evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k upper q)
        (ballWallLinearReflect N d i k p)
      = evalConfigJointPoly P (q + t • p - t • ballWallLinearReflect N d i k p)
          (ballWallLinearReflect N d i k p) := by rw [hrefl_pos]
    _ = evalConfigJointPoly P (q + t • p + (-t) • ballWallLinearReflect N d i k p)
          (ballWallLinearReflect N d i k p) := by
          congr 1; module
    _ = evalConfigJointPoly P (q + t • p) (ballWallLinearReflect N d i k p) :=
          hP_ff (q + t • p) (ballWallLinearReflect N d i k p) (-t)
    _ = evalConfigJointPoly P (q + t • p) p :=
          wall_collision_poly_law hΩ hf_int hP_eq hwall hclos (q + t • p) p hhit
    _ = evalConfigJointPoly P q p :=
          hP_ff q p t

private lemma continuous_evalConfigJointPoly_right {N d : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ) (q₀ : ConfigSpace d N) :
    Continuous (fun p' : ConfigSpace d N ↦ evalConfigJointPoly P q₀ p') :=
  (continuous_evalConfigJointPoly P).comp₂ continuous_const continuous_id

/-- **Wall symmetry** (Lemma 3): if ball `i` can collide purely with the `k`-th
coordinate wall (`upper = true` for `L k - ρ`, `upper = false` for `ρ`) in `closure Ω_γ`, then the
global polynomial continuation `P` of a hard-ball first integral is invariant under the simultaneous
wall reflection `(ballWallAffineReflect N d ρ L i k upper, ballWallLinearReflect N d i k)`. -/
theorem hardBall_wall_reflection_symmetry {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    (hP_ff : ∀ q p : ConfigSpace d N, ∀ t : ℝ,
      evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p)
    {i : Fin N} {k : Fin d} {upper : Bool} {qStar : ConfigSpace d N}
    (hwall : IsPureWallCollision N d ρ L i k upper qStar)
    (hclos : qStar ∈ closure Ω_γ)
    (q p : ConfigSpace d N) :
    evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k upper q)
      (ballWallLinearReflect N d i k p) = evalConfigJointPoly P q p := by
  by_cases hp : p i k ≠ 0
  · exact hardBall_wall_reflection_symmetry_of_ne hΩ hf_int hP_eq hP_ff hwall hclos q p hp
  · push Not at hp
    let e : ConfigSpace d N := basisConfig i k
    let pSeq : ℕ → ConfigSpace d N := fun n ↦ p + (1 / ((n : ℝ) + 1)) • e
    set qRefl : ConfigSpace d N := ballWallAffineReflect N d ρ L i k upper q
    set pRefl : ConfigSpace d N := ballWallLinearReflect N d i k p
    have hpSeq_ne : ∀ n : ℕ, pSeq n i k ≠ 0 := fun n ↦ by
      simp only [pSeq, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisConfig_apply,
        ↓reduceIte, and_self, hp, zero_add]
      positivity
    have hreflSeq : ∀ n : ℕ,
        ballWallLinearReflect N d i k (pSeq n) =
          pRefl + (-(1 / ((n : ℝ) + 1))) • e := fun n ↦ by
      ext a m
      by_cases ha : a = i
      · subst ha
        by_cases hm : m = k
        · subst hm
          simp [pSeq, pRefl, e, basisConfig_apply]
          ring
        · simp [pSeq, pRefl, e, hm, basisConfig_apply]
      · simp [pSeq, pRefl, e, ha, basisConfig_apply]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hpSeq_lim : Tendsto pSeq atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ ↦ p + (1 / ((n : ℝ) + 1)) • e) atTop (𝓝 (p + (0 : ℝ) • e)) :=
        tendsto_const_nhds.add (hinv.smul tendsto_const_nhds)
      rw [zero_smul, add_zero] at h1
      exact h1
    have hrefl_lim : Tendsto (fun n : ℕ ↦ ballWallLinearReflect N d i k (pSeq n)) atTop
        (𝓝 pRefl) := by
      have hneg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using hinv.neg
      have h1 : Tendsto (fun n : ℕ ↦ pRefl + (-(1 / ((n : ℝ) + 1))) • e) atTop
          (𝓝 (pRefl + (0 : ℝ) • e)) :=
        tendsto_const_nhds.add (hneg.smul tendsto_const_nhds)
      rw [zero_smul, add_zero] at h1
      exact Tendsto.congr (fun n ↦ (hreflSeq n).symm) h1
    have hlimL : Tendsto (fun n : ℕ ↦
        evalConfigJointPoly P qRefl (ballWallLinearReflect N d i k (pSeq n))) atTop
        (𝓝 (evalConfigJointPoly P qRefl pRefl)) :=
      (continuous_evalConfigJointPoly_right P qRefl).continuousAt.tendsto.comp hrefl_lim
    have hlimR : Tendsto (fun n : ℕ ↦ evalConfigJointPoly P q (pSeq n)) atTop
        (𝓝 (evalConfigJointPoly P q p)) :=
      (continuous_evalConfigJointPoly_right P q).continuousAt.tendsto.comp hpSeq_lim
    exact tendsto_nhds_unique hlimL (hlimR.congr fun n ↦
      (hardBall_wall_reflection_symmetry_of_ne hΩ hf_int hP_eq hP_ff hwall hclos q
        (pSeq n) (hpSeq_ne n)).symm)

end WallSymmetry

/-! ### 2. Pair Exchange Symmetry via Coupled Disc Billiard (Lemma 4) -/

section PairExchange

private def pairRecon {d N : ℕ} (i j : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (y : ConfigSpace d N) : ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then (1 / √2 : ℝ) • (y i + x)
    else if a = j then (1 / √2 : ℝ) • (y i - x)
    else y a)

private lemma pairRecon_add_smul {d N : ℕ} (i j : Fin N) (x v : EuclideanSpace ℝ (Fin d))
    (y w : ConfigSpace d N) (t : ℝ) :
    pairRecon i j (x + t • v) (y + t • w) = pairRecon i j x y + t • pairRecon i j v w := by
  ext a m
  by_cases hai : a = i
  · subst hai; simp [pairRecon]; ring
  · by_cases haj : a = j
    · subst haj; simp [pairRecon, hai]; ring
    · simp [pairRecon, hai, haj]

private lemma pairRecon_sub {d N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) (y : ConfigSpace d N) :
    pairRecon i j x y i - pairRecon i j x y j = √2 • x := by
  ext m
  simp only [pairRecon, ↓reduceIte, hij.symm, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hne]
  rw [hsq]
  ring

private lemma pairRecon_sphereReflect {d N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {i j : Fin N} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = √2 * ρ) (v : EuclideanSpace ℝ (Fin d))
    (y w : ConfigSpace d N) :
    pairCollisionVel N d ρ i j (pairRecon i j x y) (pairRecon i j v w) =
      pairRecon i j (sphereReflect x v) w := by
  have hdiff_q : pairRecon i j x y i - pairRecon i j x y j = √2 • x := pairRecon_sub hij x y
  have hdiff_p : pairRecon i j v w i - pairRecon i j v w j = √2 • v := pairRecon_sub hij v w
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hnx : ‖x‖ ^ 2 = 2 * ρ ^ 2 := by rw [hx]; nlinarith [hsq2]
  have hcoeff : ⟪pairRecon i j v w i - pairRecon i j v w j,
      (1 / (2 * ρ)) • (pairRecon i j x y i - pairRecon i j x y j)⟫_ℝ •
      ((1 / (2 * ρ)) • (pairRecon i j x y i - pairRecon i j x y j)) =
      (1 / √2 : ℝ) • ((2 * ⟪v, x⟫_ℝ / ‖x‖ ^ 2) • x) := by
    rw [hdiff_q, hdiff_p, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      smul_smul, smul_smul, ← smul_assoc, hnx]
    congr 1
    rw [smul_eq_mul]
    field_simp [hne2, hρ.ne']
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, hsq2]
  ext a m
  by_cases hai : a = i
  · subst hai
    rw [pairCollisionVel_apply]
    simp only [↓reduceIte, hcoeff]
    simp only [pairRecon, ↓reduceIte, sphereReflect_def, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  · by_cases haj : a = j
    · subst haj
      rw [pairCollisionVel_apply]
      simp only [hai, ↓reduceIte, hcoeff]
      simp only [pairRecon, hai, ↓reduceIte, sphereReflect_def, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      ring
    · simp [pairCollisionVel_apply, pairRecon, hai, haj]

private lemma pairRecon_recover {d N : ℕ} {i j : Fin N} (hij : i ≠ j) (q : ConfigSpace d N) :
    pairRecon i j ((1 / √2 : ℝ) • (q i - q j))
      (WithLp.toLp 2 (fun a ↦ if a = i then (1 / √2 : ℝ) • (q i + q j) else q a)) = q := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  ext a m
  by_cases hai : a = i
  · subst hai
    simp only [pairRecon, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hne2]; rw [hsq2]; ring
  · by_cases haj : a = j
    · subst haj
      simp only [pairRecon, hij.symm, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [hne2]; rw [hsq2]; ring
    · simp [pairRecon, hai, haj]

private lemma pairRecon_recover_neg {d N : ℕ} {i j : Fin N} (hij : i ≠ j) (q : ConfigSpace d N) :
    pairRecon i j (-((1 / √2 : ℝ) • (q i - q j)))
      (WithLp.toLp 2 (fun a ↦ if a = i then (1 / √2 : ℝ) • (q i + q j) else q a)) =
      permConfig (Equiv.swap i j) q := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  ext a m
  by_cases hai : a = i
  · subst hai
    simp only [pairRecon, ↓reduceIte, permConfig_apply, Equiv.swap_apply_left, PiLp.smul_apply,
      PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hne2]; rw [hsq2]; ring
  · by_cases haj : a = j
    · subst haj
      simp only [pairRecon, hij.symm, ↓reduceIte, permConfig_apply, Equiv.swap_apply_right,
        PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hne2]; rw [hsq2]; ring
    · simp [pairRecon, hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]

private lemma eval_aeval_real_poly {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval x (g s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_aeval_univ_poly {σ : Type*} (g : σ → Polynomial ℝ)
    (P : MvPolynomial σ ℝ) (s : ℝ) :
    (MvPolynomial.aeval g P).eval s =
      MvPolynomial.eval (fun idx ↦ (g idx).eval s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Pair symmetry** (Lemma 4): when `2 ≤ d`, `0 < ρ`, and `(i, j)` is an edge of
the collision graph `collisionGraph N d ρ L Ω_γ`, the global polynomial continuation `P` of a
hard-ball first integral is invariant under exchanging balls `i` and `j`. -/
theorem hardBall_pair_exchange_symmetry {N d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    (hP_ff : ∀ q p : ConfigSpace d N, ∀ t : ℝ,
      evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p)
    {i j : Fin N} (hadj : (collisionGraph N d ρ L Ω_γ).Adj i j)
    (q p : ConfigSpace d N) :
    evalConfigJointPoly P (permConfig (Equiv.swap i j) q) (permConfig (Equiv.swap i j) p) =
      evalConfigJointPoly P q p := by
  have hij : i ≠ j := hadj.1
  let F : EuclideanSpace ℝ (Fin d) → ConfigSpace d N →
      EuclideanSpace ℝ (Fin d) → ConfigSpace d N → ℝ :=
    fun x y v w ↦ evalConfigJointPoly P (pairRecon i j x y) (pairRecon i j v w)
  have ha : 0 < √2 * ρ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hρ
  have hF_inv : IsDiscBilliardInvariant (√2 * ρ) F := by
    refine ⟨fun x v y w t ↦ ?_, fun x v y w hx ↦ ?_⟩
    · simp only [F, pairRecon_add_smul]
      exact hP_ff (pairRecon i j x y) (pairRecon i j v w) t
    · have hnorm : ‖pairRecon i j x y i - pairRecon i j x y j‖ = 2 * ρ := by
        rw [pairRecon_sub hij, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hx]
        have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
        calc
          √2 * (√2 * ρ) = (√2 * √2) * ρ := by ring
          _ = 2 * ρ := by rw [hsq]
      simp only [F, ← pairRecon_sphereReflect hρ hij hx v y w]
      exact pair_collision_poly_law hd hρ hΩ hf_int hP_eq hadj
        (pairRecon i j x y) (pairRecon i j v w) hnorm
  have hF_xv : ∀ y w : ConfigSpace d N, ∃ Qxv : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ x v : EuclideanSpace ℝ (Fin d),
        F x y v w = MvPolynomial.eval (Sum.elim (fun m ↦ x m) (fun m ↦ v m)) Qxv := by
    intro y w
    let g : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) → MvPolynomial (Fin d ⊕ Fin d) ℝ
      | .inl (a, m) =>
        if a = i then (1 / √2 : ℝ) • (MvPolynomial.C (y i m) + MvPolynomial.X (.inl m))
        else if a = j then (1 / √2 : ℝ) • (MvPolynomial.C (y i m) - MvPolynomial.X (.inl m))
        else MvPolynomial.C (y a m)
      | .inr (a, m) =>
        if a = i then (1 / √2 : ℝ) • (MvPolynomial.C (w i m) + MvPolynomial.X (.inr m))
        else if a = j then (1 / √2 : ℝ) • (MvPolynomial.C (w i m) - MvPolynomial.X (.inr m))
        else MvPolynomial.C (w a m)
    refine ⟨MvPolynomial.aeval g P, fun x v ↦ ?_⟩
    simp only [F, evalConfigJointPoly_def, eval_aeval_real_poly]
    refine congrArg (fun z ↦ MvPolynomial.eval z P) (funext fun s ↦ ?_)
    cases s with
    | inl idx =>
      rcases idx with ⟨a, m⟩
      by_cases hai : a = i
      · subst hai; simp [g, pairRecon]
      · by_cases haj : a = j
        · subst haj; simp [g, pairRecon, hij.symm]
        · simp [g, pairRecon, hai, haj]
    | inr idx =>
      rcases idx with ⟨a, m⟩
      by_cases hai : a = i
      · subst hai; simp [g, pairRecon]
      · by_cases haj : a = j
        · subst haj; simp [g, pairRecon, hij.symm]
        · simp [g, pairRecon, hai, haj]
  have hF_s : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : ConfigSpace d N,
      ∃ Qs : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = Qs.eval s := by
    intro x v y w
    let g : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) → Polynomial ℝ
      | .inl (a, m) =>
        Polynomial.C (pairRecon i j x y a m) + Polynomial.C (pairRecon i j 0 w a m) * Polynomial.X
      | .inr (a, m) =>
        Polynomial.C (pairRecon i j v w a m)
    refine ⟨MvPolynomial.aeval g P, fun s ↦ ?_⟩
    have hsplit : pairRecon i j x (y + s • w) = pairRecon i j x y + s • pairRecon i j 0 w := by
      simpa using pairRecon_add_smul i j x 0 y w s
    simp only [F, hsplit, evalConfigJointPoly_def, eval_aeval_univ_poly]
    refine congrArg (fun z ↦ MvPolynomial.eval z P) (funext fun idx ↦ ?_)
    cases idx with
    | inl am => simp [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    | inr am => simp [g]
  let x₀ : EuclideanSpace ℝ (Fin d) := (1 / √2 : ℝ) • (q i - q j)
  let y₀ : ConfigSpace d N :=
    WithLp.toLp 2 (fun a ↦ if a = i then (1 / √2 : ℝ) • (q i + q j) else q a)
  let v₀ : EuclideanSpace ℝ (Fin d) := (1 / √2 : ℝ) • (p i - p j)
  let w₀ : ConfigSpace d N :=
    WithLp.toLp 2 (fun a ↦ if a = i then (1 / √2 : ℝ) • (p i + p j) else p a)
  have hneg := eval_neg_of_discBilliardInvariant hd ha hF_inv hF_xv hF_s x₀ v₀ y₀ w₀
  simpa only [F, x₀, y₀, v₀, w₀, pairRecon_recover hij q, pairRecon_recover hij p,
    pairRecon_recover_neg hij q, pairRecon_recover_neg hij p] using hneg

end PairExchange

/-! ### 3. Wall Propagation and Global Symmetries (Lemma 6) -/

section GlobalSymmetries

private lemma permConfig_involutive {d N : ℕ} (i j : Fin N) (q : ConfigSpace d N) :
    permConfig (Equiv.swap i j) (permConfig (Equiv.swap i j) q) = q := by
  ext a m
  simp [permConfig_apply]

private lemma permConfig_ballWallAffineReflect {N d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (i j : Fin N) (k : Fin d) (upper : Bool) (q : ConfigSpace d N) :
    permConfig (Equiv.swap i j)
        (ballWallAffineReflect N d ρ L i k upper (permConfig (Equiv.swap i j) q)) =
      ballWallAffineReflect N d ρ L j k upper q := by
  ext a m
  by_cases haj : a = j
  · subst haj
    by_cases hmk : m = k
    · subst hmk; simp [permConfig_apply, ballWallAffineReflect_apply]
    · simp [permConfig_apply, ballWallAffineReflect_apply, hmk]
  · by_cases hai : a = i
    · subst hai
      simp [permConfig_apply, ballWallAffineReflect_apply, haj, Ne.symm haj]
    · simp [permConfig_apply, ballWallAffineReflect_apply, haj, hai,
        Equiv.swap_apply_of_ne_of_ne hai haj]

private lemma permConfig_ballWallLinearReflect {N d : ℕ}
    (i j : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    permConfig (Equiv.swap i j)
        (ballWallLinearReflect N d i k (permConfig (Equiv.swap i j) p)) =
      ballWallLinearReflect N d j k p := by
  ext a m
  by_cases haj : a = j
  · subst haj
    by_cases hmk : m = k
    · subst hmk; simp [permConfig_apply, ballWallLinearReflect_apply]
    · simp [permConfig_apply, ballWallLinearReflect_apply, hmk]
  · by_cases hai : a = i
    · subst hai
      simp [permConfig_apply, ballWallLinearReflect_apply, haj, Ne.symm haj]
    · simp [permConfig_apply, ballWallLinearReflect_apply, haj, hai,
        Equiv.swap_apply_of_ne_of_ne hai haj]

/-- **Wall propagation** (Lemma 5): if `(i, j)` is an edge of the collision
graph and `P` is invariant under wall reflection of ball `i` against the `(k, upper)` wall, then
`P` is also invariant under wall reflection of ball `j` against the same wall. -/
theorem hardBall_wall_propagation {N d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    (hP_ff : ∀ q p : ConfigSpace d N, ∀ t : ℝ,
      evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p)
    {i j : Fin N} (hadj : (collisionGraph N d ρ L Ω_γ).Adj i j)
    (k : Fin d) (upper : Bool)
    (hwall_i : ∀ q p : ConfigSpace d N,
      evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k upper q)
        (ballWallLinearReflect N d i k p) = evalConfigJointPoly P q p)
    (q p : ConfigSpace d N) :
    evalConfigJointPoly P (ballWallAffineReflect N d ρ L j k upper q)
      (ballWallLinearReflect N d j k p) = evalConfigJointPoly P q p := by
  have hswap := hardBall_pair_exchange_symmetry hd hρ hΩ hf_int hP_eq hP_ff hadj
  calc
    evalConfigJointPoly P (ballWallAffineReflect N d ρ L j k upper q)
        (ballWallLinearReflect N d j k p)
      = evalConfigJointPoly P
          (permConfig (Equiv.swap i j)
            (ballWallAffineReflect N d ρ L i k upper (permConfig (Equiv.swap i j) q)))
          (permConfig (Equiv.swap i j)
            (ballWallLinearReflect N d i k (permConfig (Equiv.swap i j) p))) := by
          rw [permConfig_ballWallAffineReflect, permConfig_ballWallLinearReflect]
    _ = evalConfigJointPoly P
          (ballWallAffineReflect N d ρ L i k upper (permConfig (Equiv.swap i j) q))
          (ballWallLinearReflect N d i k (permConfig (Equiv.swap i j) p)) :=
          hswap _ _
    _ = evalConfigJointPoly P (permConfig (Equiv.swap i j) q) (permConfig (Equiv.swap i j) p) :=
          hwall_i _ _
    _ = evalConfigJointPoly P q p :=
          hswap q p

private lemma exists_distinct_coord_in_ball {N d : ℕ} (hN : 1 ≤ N) (q₀ : ConfigSpace d N)
    (k : Fin d) {r : ℝ} (hr : 0 < r) :
    ∃ q₁ ∈ Metric.ball q₀ r, ∀ a b : Fin N, q₁ a k = q₁ b k → a = b := by
  let _ : Nonempty (Fin N × Fin N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let gap : Fin N × Fin N → ℝ := fun ab ↦
    if q₀ ab.1 k = q₀ ab.2 k then r else |q₀ ab.1 k - q₀ ab.2 k|
  have hgap_pos : ∀ ab : Fin N × Fin N, 0 < gap ab := fun ab ↦ by
    dsimp [gap]
    split_ifs with h
    · exact hr
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ab _ ↦ hgap_pos ab
  let denom : ℝ := ((N : ℝ) + 1) ^ 2
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := m / denom
  have hδ_pos : 0 < δ := div_pos hm_pos hdenom_pos
  let q₁ : ConfigSpace d N := WithLp.toLp 2 (fun a ↦
    WithLp.toLp 2 (fun c ↦ if c = k then q₀ a k + (a.val : ℝ) * δ else q₀ a c))
  have hNδ_lt_m : (N : ℝ) * δ < m := by
    dsimp [δ, denom]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [sq_nonneg (N : ℝ)]
  refine ⟨q₁, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖q₁ - q₀‖ ^ 2 < r ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ a : Fin N, ‖(q₁ - q₀) a‖ ^ 2 ≤ ((N : ℝ) * δ) ^ 2 := fun a ↦ by
        rw [PiLp.sub_apply, EuclideanSpace.real_norm_sq_eq]
        simp only [PiLp.sub_apply]
        have hsum : ∑ c : Fin d, (q₁ a c - q₀ a c) ^ 2 = ((a.val : ℝ) * δ) ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp [q₁]
          · intro c _ hck; simp [q₁, hck]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        rw [hsum]
        have ha_le : (a.val : ℝ) * δ ≤ (N : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) hδ_pos.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.val) hδ_pos.le]
      have hm_le_r : m ≤ r := by
        have h00 := Finset.inf'_le gap (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩))
        simpa [gap] using h00
      calc
        ∑ a : Fin N, ‖(q₁ - q₀) a‖ ^ 2 ≤ ∑ _a : Fin N, ((N : ℝ) * δ) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (N : ℝ) * ((N : ℝ) * δ) ^ 2 := by simp
        _ ≤ ((N : ℝ) + 1) * ((N : ℝ) * δ) ^ 2 := by
          nlinarith [sq_nonneg ((N : ℝ) * δ)]
        _ < m ^ 2 := by
          dsimp [δ, denom]
          have h1 : ((N : ℝ) + 1) * ((N : ℝ) * (m / ((N : ℝ) + 1) ^ 2)) ^ 2 =
              m ^ 2 * ((N : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 3) := by
            field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
          rw [h1]
          have hfrac : (N : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 3 < 1 := by
            rw [div_lt_one (by positivity)]
            have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
            nlinarith
          nlinarith [sq_pos_of_pos hm_pos]
        _ ≤ r ^ 2 := by nlinarith
    nlinarith [norm_nonneg (q₁ - q₀), hr]
  · intro a b hab
    have hcoord : q₀ a k + (a.val : ℝ) * δ = q₀ b k + (b.val : ℝ) * δ := by
      simpa [q₁] using hab
    by_cases hq0 : q₀ a k = q₀ b k
    · have hmul : (a.val : ℝ) * δ = (b.val : ℝ) * δ := by linarith
      have hval : a.val = b.val := Nat.cast_injective (mul_right_cancel₀ hδ_pos.ne' hmul)
      exact Fin.ext hval
    · have hm_le : m ≤ |q₀ a k - q₀ b k| := by
        have hle := Finset.inf'_le gap (Finset.mem_univ (a, b))
        simpa [gap, hq0] using hle
      have hdiff_eq : q₀ a k - q₀ b k = ((b.val : ℝ) - (a.val : ℝ)) * δ := by linarith
      have habs_lt : |q₀ a k - q₀ b k| < (N : ℝ) * δ := by
        rw [hdiff_eq, abs_mul, abs_of_pos hδ_pos]
        refine mul_lt_mul_of_pos_right ?_ hδ_pos
        rw [abs_lt]
        have haN : (a.val : ℝ) < N := by exact_mod_cast a.isLt
        have hbN : (b.val : ℝ) < N := by exact_mod_cast b.isLt
        have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
        constructor <;> linarith
      linarith

private lemma exists_pureWallCollision_mem_closure {N d : ℕ} (hN : 1 ≤ N) {ρ : ℝ}
    {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    (k : Fin d) (upper : Bool) :
    ∃ (i₀ : Fin N) (qStar : ConfigSpace d N),
      qStar ∈ closure Ω_γ ∧ IsPureWallCollision N d ρ L i₀ k upper qStar := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hΩ_open : IsOpen Ω_γ := hΩ.isOpen (isOpen_collisionFreeConfig N d ρ L)
  obtain ⟨q₀, hq₀⟩ := hΩ.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open q₀ hq₀
  obtain ⟨q₁, hq₁_ball, hinj⟩ := exists_distinct_coord_in_ball hN q₀ k hr
  have hq₁_Ω : q₁ ∈ Ω_γ := hball hq₁_ball
  have hq₁_cf := hΩ.subset hq₁_Ω
  have hex : ∃ i₀ : Fin N, ∀ a : Fin N, a ≠ i₀ →
      if upper then q₁ a k < q₁ i₀ k else q₁ i₀ k < q₁ a k := by
    cases upper
    · obtain ⟨i₀, _, hmin⟩ :=
        Finset.exists_min_image Finset.univ (fun a : Fin N ↦ q₁ a k) Finset.univ_nonempty
      refine ⟨i₀, fun a hai ↦ ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (hmin a (Finset.mem_univ a)) fun h ↦ hai (hinj i₀ a h).symm
    · obtain ⟨i₀, _, hmax⟩ :=
        Finset.exists_max_image Finset.univ (fun a : Fin N ↦ q₁ a k) Finset.univ_nonempty
      refine ⟨i₀, fun a hai ↦ ?_⟩
      simp only [↓reduceIte]
      exact lt_of_le_of_ne (hmax a (Finset.mem_univ a)) fun h ↦ hai (hinj a i₀ h)
  obtain ⟨i₀, hi₀⟩ := hex
  let shift : ℝ := (if upper then L k - ρ else ρ) - q₁ i₀ k
  let e_k : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  let γ : ℝ → ConfigSpace d N := fun s ↦ WithLp.toLp 2 (fun a ↦ q₁ a + (s * shift) • e_k)
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
    exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hγ_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 1, γ s ∈ collisionFreeConfig N d ρ L := by
    rintro s ⟨hs0, hs1⟩
    refine ⟨fun a m ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases hmk : m = k
      · subst hmk
        have hbox_a := hq₁_cf.1 a m
        have hbox_i₀ := hq₁_cf.1 i₀ m
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_k, PiLp.single_apply,
          ↓reduceIte, mul_one, shift]
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hle : q₁ i₀ m ≤ q₁ a m := by
            by_cases hai : a = i₀
            · subst hai; exact le_rfl
            · exact (by simpa using hi₀ a hai : q₁ i₀ m < q₁ a m).le
          have hsh_neg : ρ - q₁ i₀ m < 0 := by linarith [hbox_i₀.1]
          constructor
          · have h1 : (1 - s) * q₁ i₀ m + s * ρ > ρ := by nlinarith [hbox_i₀.1]
            linarith
          · nlinarith [hbox_a.2]
        · simp only [↓reduceIte]
          have hle : q₁ a m ≤ q₁ i₀ m := by
            by_cases hai : a = i₀
            · subst hai; exact le_rfl
            · exact (by simpa using hi₀ a hai : q₁ a m < q₁ i₀ m).le
          have hsh_pos : 0 < (L m - ρ) - q₁ i₀ m := by linarith [hbox_i₀.2]
          constructor
          · nlinarith [hbox_a.1]
          · have h1 : (1 - s) * q₁ i₀ m + s * (L m - ρ) < L m - ρ := by nlinarith [hbox_i₀.2]
            linarith
      · have hbox := hq₁_cf.1 a m
        simpa [γ, e_k, PiLp.single_apply, hmk] using hbox
    · have hdiff : γ s a - γ s b = q₁ a - q₁ b := by
        simp only [γ]; abel
      rw [hdiff]
      exact hq₁_cf.2 a b hab
  have hγ_Ω : ∀ s ∈ Set.Ico (0 : ℝ) 1, γ s ∈ Ω_γ := by
    have hsub := hΩ.subset_of_isConnected
      ((isConnected_Ico zero_lt_one).image γ hγ_cont.continuousOn)
      (by rintro _ ⟨s, hs, rfl⟩; exact hγ_Ico s hs)
      ⟨q₁, ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [γ]⟩, hq₁_Ω⟩
    exact fun s hs ↦ hsub ⟨s, hs, rfl⟩
  have h1_mem : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hclos : γ 1 ∈ closure Ω_γ :=
    closure_mono (Set.image_subset_iff.mpr hγ_Ω)
      (image_closure_subset_closure_image hγ_cont ⟨1, h1_mem, rfl⟩)
  refine ⟨i₀, γ 1, hclos, ?_, ?_, ?_, ?_⟩
  · simp [γ, e_k, shift]
  · intro m hmk
    simpa [γ, e_k, PiLp.single_apply, hmk] using hq₁_cf.1 i₀ m
  · intro a hai m
    by_cases hmk : m = k
    · subst hmk
      have hbox_a := hq₁_cf.1 a m
      have hbox_i₀ := hq₁_cf.1 i₀ m
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_k, PiLp.single_apply,
        ↓reduceIte, one_mul, mul_one, shift]
      cases upper
      · have hlt : q₁ i₀ m < q₁ a m := by simpa using hi₀ a hai
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor <;> linarith [hbox_a.1, hbox_a.2, hbox_i₀.1]
      · have hlt : q₁ a m < q₁ i₀ m := by simpa using hi₀ a hai
        simp only [↓reduceIte]
        constructor <;> linarith [hbox_a.1, hbox_a.2, hbox_i₀.2]
    · simpa [γ, e_k, PiLp.single_apply, hmk] using hq₁_cf.1 a m
  · intro a b hab
    have hdiff : γ 1 a - γ 1 b = q₁ a - q₁ b := by simp [γ]
    rw [hdiff]
    exact hq₁_cf.2 a b hab

/-- **Global symmetries** (Lemma 6): for `N ≥ 2` and `d ≥ 2`, if the collision graph
`Γ_γ` of a connected component `Ω_γ` is connected, then the global polynomial continuation `P` of
every polynomial-in-momentum hard-ball first integral is invariant under all particle permutations
and under wall reflections for every ball `i` and every wall `(k, upper)`. -/
theorem hardBall_global_symmetries {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    (hΓ : (collisionGraph N d ρ L Ω_γ).Connected)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (_hf_poly : IsHardBallPolyInMomentum N d Ω_γ f)
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f)
    {P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ}
    (hP_eq : ∀ q ∈ Ω_γ, ∀ p, f q p = evalConfigJointPoly P q p)
    (hP_ff : ∀ q p : ConfigSpace d N, ∀ t : ℝ,
      evalConfigJointPoly P (q + t • p) p = evalConfigJointPoly P q p) :
    (∀ (π : Equiv.Perm (Fin N)) (q p : ConfigSpace d N),
      evalConfigJointPoly P (permConfig π q) (permConfig π p) = evalConfigJointPoly P q p) ∧
    (∀ (i : Fin N) (k : Fin d) (upper : Bool) (q p : ConfigSpace d N),
      evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k upper q)
        (ballWallLinearReflect N d i k p) = evalConfigJointPoly P q p) := by
  refine ⟨?_, ?_⟩
  · let H : Subgroup (Equiv.Perm (Fin N)) :=
      { carrier := { π | ∀ q p : ConfigSpace d N,
          evalConfigJointPoly P (permConfig π q) (permConfig π p) = evalConfigJointPoly P q p }
        one_mem' := fun q p ↦ by
          have h1 : permConfig (1 : Equiv.Perm (Fin N)) q = q := by ext a m; simp [permConfig_apply]
          have h2 : permConfig (1 : Equiv.Perm (Fin N)) p = p := by ext a m; simp [permConfig_apply]
          rw [h1, h2]
        mul_mem' := by
          intro π₁ π₂ h1 h2 q p
          have hm1 : permConfig (π₁ * π₂) q = permConfig π₂ (permConfig π₁ q) := by
            ext a m; simp [permConfig_apply]
          have hm2 : permConfig (π₁ * π₂) p = permConfig π₂ (permConfig π₁ p) := by
            ext a m; simp [permConfig_apply]
          rw [hm1, hm2, h2, h1]
        inv_mem' := by
          intro π hπ q p
          have hi1 : permConfig π (permConfig π⁻¹ q) = q := by ext a m; simp [permConfig_apply]
          have hi2 : permConfig π (permConfig π⁻¹ p) = p := by ext a m; simp [permConfig_apply]
          rw [← hπ (permConfig π⁻¹ q) (permConfig π⁻¹ p), hi1, hi2] }
    have hle : Subgroup.closure
        { σ : Equiv.Perm (Fin N) |
          ∃ u v, (collisionGraph N d ρ L Ω_γ).Adj u v ∧ σ = Equiv.swap u v } ≤
        H := by
      rw [Subgroup.closure_le]
      rintro σ ⟨u, v, hadj, rfl⟩
      exact hardBall_pair_exchange_symmetry hd hρ hΩ hf_int hP_eq hP_ff hadj
    rw [closure_swap_adj_eq_top hΓ] at hle
    exact fun π ↦ hle (Subgroup.mem_top π)
  · intro i k upper
    obtain ⟨i₀, qStar, hclos, hwall⟩ :=
      exists_pureWallCollision_mem_closure (by omega : 1 ≤ N) hΩ k upper
    have hwall_i₀ := hardBall_wall_reflection_symmetry hΩ hf_int hP_eq hP_ff hwall hclos
    obtain ⟨w⟩ := hΓ i₀ i
    clear hclos hwall
    induction w with
    | nil => exact hwall_i₀
    | @cons u v _ hadj _ ih =>
      exact ih (hardBall_wall_propagation hd hρ hΩ hf_int hP_eq hP_ff hadj k upper hwall_i₀)

end GlobalSymmetries

/-! ### 4. Main Theorem for the Boltzmann--Gibbs Gas (Theorem 2) -/

section MainTheorem

private lemma evalConfigJointPoly_shift_periodic {N d : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ)
    (i : Fin N) (k : Fin d) {T : ℝ} (hT : 0 < T)
    (hper : ∀ q p : ConfigSpace d N,
      evalConfigJointPoly P (q + T • basisConfig i k) p = evalConfigJointPoly P q p)
    (q p : ConfigSpace d N) (s : ℝ) :
    evalConfigJointPoly P (q + s • basisConfig i k) p = evalConfigJointPoly P q p := by
  let g : ((Fin N × Fin d) ⊕ (Fin N × Fin d)) → Polynomial ℝ
    | .inl idx => Polynomial.C (q idx.1 idx.2) + if idx = (i, k) then Polynomial.X else 0
    | .inr idx => Polynomial.C (p idx.1 idx.2)
  let poly : Polynomial ℝ := MvPolynomial.aeval g P
  have hpoly_eval : ∀ r : ℝ, poly.eval r = evalConfigJointPoly P (q + r • basisConfig i k) p := by
    intro r
    simp only [poly, evalConfigJointPoly_def, eval_aeval_univ_poly]
    refine congrArg (fun z ↦ MvPolynomial.eval z P) (funext fun idx ↦ ?_)
    cases idx with
    | inl am =>
      rcases am with ⟨a, m⟩
      by_cases ha : a = i <;> by_cases hm : m = k <;>
        simp [g, basisConfig_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hm]
    | inr am => simp [g]
  have hper_poly : ∀ r : ℝ, poly.eval (r + T) = poly.eval r := fun r ↦ by
    rw [hpoly_eval (r + T), hpoly_eval r, add_smul, ← add_assoc]
    exact hper (q + r • basisConfig i k) p
  have hconst := univariate_poly_eq_const_of_periodic poly hT hper_poly s
  rw [hpoly_eval s, hpoly_eval 0, zero_smul, add_zero] at hconst
  exact hconst

private def zeroPrefixConfig {d N : ℕ} (q : ConfigSpace d N) : ℕ → ConfigSpace d N
  | 0 => q
  | m + 1 =>
    if h : m < N * d then
      let idx := finProdFinEquiv.symm ⟨m, h⟩
      zeroPrefixConfig q m + (-zeroPrefixConfig q m idx.1 idx.2) • basisConfig idx.1 idx.2
    else
      zeroPrefixConfig q m

private lemma zeroPrefixConfig_eq_zero {d N : ℕ} (q : ConfigSpace d N) (m : ℕ)
    (a : Fin N) (k : Fin d) (hlt : (finProdFinEquiv (a, k)).val < m) :
    zeroPrefixConfig q m a k = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < N * d
    · set idx := finProdFinEquiv.symm ⟨m, hm⟩
      have hstep : zeroPrefixConfig q (m + 1) =
          zeroPrefixConfig q m + (-zeroPrefixConfig q m idx.1 idx.2) • basisConfig idx.1 idx.2 := by
        simp [zeroPrefixConfig, hm, idx]
      by_cases hcur : (a, k) = idx
      · have ha : a = idx.1 := congrArg Prod.fst hcur
        have hk : k = idx.2 := congrArg Prod.snd hcur
        rw [hstep, ha, hk]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisConfig_apply]
      · have hne_idx : finProdFinEquiv (a, k) ≠ ⟨m, hm⟩ := fun h ↦
          hcur (by simpa [idx] using congrArg finProdFinEquiv.symm h)
        have hne : (finProdFinEquiv (a, k)).val ≠ m := fun hv ↦ hne_idx (Fin.ext hv)
        have hlt' : (finProdFinEquiv (a, k)).val < m := by omega
        have hne_pair : ¬ (a = idx.1 ∧ k = idx.2) := fun ⟨ha, hk⟩ ↦ hcur (Prod.ext ha hk)
        rw [hstep]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisConfig_apply, hne_pair,
          ↓reduceIte, mul_zero, add_zero]
        exact ih hlt'
    · simp only [zeroPrefixConfig, hm, ↓reduceDIte]
      exact ih (lt_of_lt_of_le (finProdFinEquiv (a, k)).isLt (not_lt.mp hm))

private lemma evalConfigJointPoly_eq_zero_pos {N d : ℕ}
    (P : MvPolynomial ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ℝ)
    (hshift : ∀ (i : Fin N) (k : Fin d) (q p : ConfigSpace d N) (s : ℝ),
      evalConfigJointPoly P (q + s • basisConfig i k) p = evalConfigJointPoly P q p)
    (q p : ConfigSpace d N) :
    evalConfigJointPoly P q p = evalConfigJointPoly P 0 p := by
  have hprefix : ∀ m : ℕ, evalConfigJointPoly P (zeroPrefixConfig q m) p =
      evalConfigJointPoly P q p := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      by_cases hm : m < N * d
      · have hstep : zeroPrefixConfig q (m + 1) =
            zeroPrefixConfig q m +
              (-zeroPrefixConfig q m (finProdFinEquiv.symm ⟨m, hm⟩).1
                (finProdFinEquiv.symm ⟨m, hm⟩).2) •
                basisConfig (finProdFinEquiv.symm ⟨m, hm⟩).1 (finProdFinEquiv.symm ⟨m, hm⟩).2 := by
          simp [zeroPrefixConfig, hm]
        rw [hstep, hshift, ih]
      · simp [zeroPrefixConfig, hm, ih]
  have hzero : zeroPrefixConfig q (N * d) = 0 := by
    ext a k
    exact zeroPrefixConfig_eq_zero q (N * d) a k (finProdFinEquiv (a, k)).isLt
  rw [← hprefix (N * d), hzero]

private lemma permConfig_pairCollideConfig {d N : ℕ} (π : Equiv.Perm (Fin N))
    (i₀ j₀ : Fin N) (n : EuclideanSpace ℝ (Fin d)) (p : ConfigSpace d N) :
    permConfig π (pairCollideConfig i₀ j₀ n (permConfig π⁻¹ p)) =
      pairCollideConfig (π⁻¹ i₀) (π⁻¹ j₀) n p := by
  ext a m
  by_cases hai : a = π⁻¹ i₀
  · subst hai
    simp [permConfig_apply, pairCollideConfig_apply]
  · by_cases haj : a = π⁻¹ j₀
    · subst haj
      have hne : π⁻¹ j₀ ≠ π⁻¹ i₀ := hai
      have hne' : j₀ ≠ i₀ := fun h ↦ hne (congrArg (⇑π⁻¹) h)
      simp [permConfig_apply, pairCollideConfig_apply, hne']
    · have hai' : a ≠ Equiv.symm π i₀ := hai
      have haj' : a ≠ Equiv.symm π j₀ := haj
      have h1 : π a ≠ i₀ := fun h ↦ hai (π.symm_apply_eq.mpr h.symm).symm
      have h2 : π a ≠ j₀ := fun h ↦ haj (π.symm_apply_eq.mpr h.symm).symm
      simp [permConfig_apply, pairCollideConfig_apply, hai', haj', h1, h2]

/-- **Main theorem for the Boltzmann--Gibbs gas** (Theorem 2): for `N ≥ 2` hard balls in a
`d`-dimensional rectangular box (`d ≥ 2`, `ρ > 0`, `L k > 2 * ρ`), if the collision graph `Γ_γ`
of a connected component `Ω_γ` is connected, then every polynomial-in-momentum first integral on
`Ω_γ` is a univariate polynomial in the total kinetic energy `(1 / 2) * ∑ i, ‖p i‖^2`. -/
theorem hardBallGas_firstIntegral_eq_poly_totalKineticEnergy {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 < ρ) {L : Fin d → ℝ} (hL : ∀ k, 2 * ρ < L k)
    {Ω_γ : Set (ConfigSpace d N)}
    (hΩ : IsConnectedComponentIn (collisionFreeConfig N d ρ L) Ω_γ)
    (hΓ : (collisionGraph N d ρ L Ω_γ).Connected)
    {f : ConfigSpace d N → ConfigSpace d N → ℝ}
    (hf_poly : IsHardBallPolyInMomentum N d Ω_γ f)
    (hf_int : IsHardBallFirstIntegral N d ρ L Ω_γ f) :
    ∃ Φ : Polynomial ℝ, ∀ q ∈ Ω_γ, ∀ p : ConfigSpace d N,
      f q p = Φ.eval (totalKineticEnergy p) := by
  obtain ⟨P, ⟨hP_eq, hP_ff⟩, _⟩ := hardBall_global_poly_extension hΩ hf_poly hf_int
  obtain ⟨hperm_P, hwall_P⟩ :=
    hardBall_global_symmetries hN hd hρ hΩ hΓ hf_poly hf_int hP_eq hP_ff
  have hshift : ∀ (i : Fin N) (k : Fin d) (q p : ConfigSpace d N) (s : ℝ),
      evalConfigJointPoly P (q + s • basisConfig i k) p = evalConfigJointPoly P q p := by
    intro i k
    let T_k : ℝ := 2 * (L k - 2 * ρ)
    have hTk : 0 < T_k := by dsimp [T_k]; linarith [hL k]
    refine evalConfigJointPoly_shift_periodic P i k hTk fun q p ↦ ?_
    have hcomp_q : ballWallAffineReflect N d ρ L i k true
        (ballWallAffineReflect N d ρ L i k false q) = q + T_k • basisConfig i k := by
      ext a m
      by_cases ha : a = i <;> by_cases hm : m = k <;>
        simp [ballWallAffineReflect_apply, basisConfig_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, T_k, ha, hm]
      ring
    have hcomp_p : ballWallLinearReflect N d i k (ballWallLinearReflect N d i k p) = p :=
      ballWallLinearReflect_involutive N d i k p
    calc
      evalConfigJointPoly P (q + T_k • basisConfig i k) p
        = evalConfigJointPoly P
            (ballWallAffineReflect N d ρ L i k true (ballWallAffineReflect N d ρ L i k false q))
            (ballWallLinearReflect N d i k (ballWallLinearReflect N d i k p)) := by
            rw [hcomp_q, hcomp_p]
      _ = evalConfigJointPoly P (ballWallAffineReflect N d ρ L i k false q)
            (ballWallLinearReflect N d i k p) := hwall_P i k true _ _
      _ = evalConfigJointPoly P q p := hwall_P i k false q p
  have hpos_indep : ∀ q p : ConfigSpace d N,
      evalConfigJointPoly P q p = evalConfigJointPoly P 0 p :=
    evalConfigJointPoly_eq_zero_pos P hshift
  let Q : MvPolynomial (Fin N × Fin d) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) P
  have hQ_eval : ∀ p : ConfigSpace d N, evalConfigPoly Q p = evalConfigJointPoly P 0 p := by
    intro p
    rw [evalConfigPoly_def, evalConfigJointPoly_def]
    dsimp only [Q]
    generalize hR : P = R
    clear hR
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X p₁ s hp₁ =>
      cases s <;> simp [hp₁]
  have hperm_Q : ∀ (π : Equiv.Perm (Fin N)) (p : ConfigSpace d N),
      evalConfigPoly Q (permConfig π p) = evalConfigPoly Q p := fun π p ↦ by
    rw [hQ_eval, hQ_eval, ← hpos_indep (permConfig π 0) (permConfig π p), hperm_P π 0 p]
  have hflip_Q : ∀ (i : Fin N) (k : Fin d) (p : ConfigSpace d N),
      evalConfigPoly Q (flipCoordConfig i k p) = evalConfigPoly Q p := fun i k p ↦ by
    change evalConfigPoly Q (ballWallLinearReflect N d i k p) = evalConfigPoly Q p
    rw [hQ_eval, hQ_eval, ← hpos_indep (ballWallAffineReflect N d ρ L i k false 0)
      (ballWallLinearReflect N d i k p)]
    exact hwall_P i k false 0 p
  have hadj_ex : ∃ i₀ j₀ : Fin N, (collisionGraph N d ρ L Ω_γ).Adj i₀ j₀ := by
    let v₀ : Fin N := ⟨0, by omega⟩
    let v₁ : Fin N := ⟨1, by omega⟩
    have hv01 : v₀ ≠ v₁ := fun h ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    obtain ⟨w⟩ := hΓ v₀ v₁
    have hstep : ∀ {x y : Fin N}, (collisionGraph N d ρ L Ω_γ).Walk x y → x ≠ y →
        ∃ z, (collisionGraph N d ρ L Ω_γ).Adj x z := by
      intro x y w' hxy
      cases w' with
      | nil => exact absurd rfl hxy
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨j₀, hadj₀⟩ := hstep w hv01
    exact ⟨v₀, j₀, hadj₀⟩
  obtain ⟨i₀, j₀, hadj₀⟩ := hadj_ex
  have hi₀j₀ : i₀ ≠ j₀ := hadj₀.1
  have hcoll_edge : ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 → ∀ p : ConfigSpace d N,
      evalConfigPoly Q (pairCollideConfig i₀ j₀ n p) = evalConfigPoly Q p := by
    intro n hn p
    let q_n : ConfigSpace d N := WithLp.toLp 2 (fun a ↦ if a = i₀ then (2 * ρ) • n else 0)
    have hdiff_qn : q_n i₀ - q_n j₀ = (2 * ρ) • n := by
      simp [q_n, hi₀j₀.symm]
    have hnorm_qn : ‖q_n i₀ - q_n j₀‖ = 2 * ρ := by
      rw [hdiff_qn, norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_one]
    have hvel_eq : pairCollisionVel N d ρ i₀ j₀ q_n p = pairCollideConfig i₀ j₀ n p := by
      rw [pairCollisionVel_def, hdiff_qn, smul_smul, one_div_mul_cancel (by positivity), one_smul]
    rw [hQ_eval, hQ_eval, ← hpos_indep q_n (pairCollideConfig i₀ j₀ n p),
      ← hpos_indep q_n p, ← hvel_eq]
    exact pair_collision_poly_law hd hρ hΩ hf_int hP_eq hadj₀ q_n p hnorm_qn
  have hcoll_Q : ∀ (i j : Fin N), i ≠ j → ∀ (n : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ p : ConfigSpace d N, evalConfigPoly Q (pairCollideConfig i j n p) = evalConfigPoly Q p := by
    intro i j hij n hn p
    let π₁ : Equiv.Perm (Fin N) := Equiv.swap i i₀
    let π : Equiv.Perm (Fin N) := π₁.trans (Equiv.swap (π₁ j) j₀)
    have hπi : π i = i₀ := by
      have hπ1i : π₁ i = i₀ := Equiv.swap_apply_left i i₀
      have hne1 : i₀ ≠ π₁ j := fun h ↦ hij (π₁.injective (hπ1i.trans h))
      simp [π, hπ1i, Equiv.swap_apply_of_ne_of_ne hne1 hi₀j₀]
    have hπj : π j = j₀ := by simp [π]
    have hinv_i : π⁻¹ i₀ = i := π.injective (by simp [hπi])
    have hinv_j : π⁻¹ j₀ = j := π.injective (by simp [hπj])
    have hconj : permConfig π (pairCollideConfig i₀ j₀ n (permConfig π⁻¹ p)) =
        pairCollideConfig i j n p := by
      rw [permConfig_pairCollideConfig, hinv_i, hinv_j]
    calc
      evalConfigPoly Q (pairCollideConfig i j n p)
        = evalConfigPoly Q (permConfig π (pairCollideConfig i₀ j₀ n (permConfig π⁻¹ p))) := by
            rw [hconj]
      _ = evalConfigPoly Q (pairCollideConfig i₀ j₀ n (permConfig π⁻¹ p)) := hperm_Q π _
      _ = evalConfigPoly Q (permConfig π⁻¹ p) := hcoll_edge n hn (permConfig π⁻¹ p)
      _ = evalConfigPoly Q p := hperm_Q π⁻¹ p
  obtain ⟨Φ, hΦ⟩ := exists_poly_totalKineticEnergy_of_symmetries hd hN Q hperm_Q hflip_Q hcoll_Q
  refine ⟨Φ, fun q hq p ↦ ?_⟩
  rw [hP_eq q hq p, hpos_indep q p, ← hQ_eval p, hΦ p]
  rfl

end MainTheorem

/-! ### 5. Figure 1 Narrow-Channel Non-Vacuity and Sharpness Witnesses -/

section NarrowChannelWitness

/-- Box dimensions `L = (8, 3/2)` of the narrow two-dimensional channel (`2 * ρ < 3/2 < 4 * ρ`
for `ρ = 1/2`), corresponding to Figure 1 of `arXiv:2608.29694`. -/
@[expose]
def narrowChannelBox : Fin 2 → ℝ := ![8, 3 / 2]

/-- Definitional unfolding of `narrowChannelBox`. -/
theorem narrowChannelBox_def : narrowChannelBox = ![8, 3 / 2] :=
  rfl

/-- Collision-free configuration space of two hard balls of radius `1/2` in the narrow
two-dimensional channel `[0, 8] × [0, 3/2]`. -/
@[expose]
def narrowChannelConfigSpace : Set (ConfigSpace 2 2) :=
  collisionFreeConfig 2 2 (1 / 2) narrowChannelBox

/-- Definitional unfolding of `narrowChannelConfigSpace`. -/
theorem narrowChannelConfigSpace_def :
    narrowChannelConfigSpace = collisionFreeConfig 2 2 (1 / 2) narrowChannelBox :=
  rfl

/-- The ordered connected component `{q ∈ narrowChannelConfigSpace | q 0 0 < q 1 0}` in which
ball `0` remains strictly to the left of ball `1`. -/
@[expose]
def narrowChannelOrderedComponent : Set (ConfigSpace 2 2) :=
  {q ∈ narrowChannelConfigSpace | q 0 0 < q 1 0}

/-- Definitional unfolding of `narrowChannelOrderedComponent`. -/
theorem narrowChannelOrderedComponent_def :
    narrowChannelOrderedComponent = {q ∈ narrowChannelConfigSpace | q 0 0 < q 1 0} :=
  rfl

private lemma narrowChannel_horiz_ne {q : ConfigSpace 2 2} (hq : q ∈ narrowChannelConfigSpace) :
    q 0 0 ≠ q 1 0 := by
  intro heq
  have hy0 := hq.1 0 1
  have hy1 := hq.1 1 1
  simp only [narrowChannelBox, Matrix.cons_val_one, Matrix.cons_val_zero] at hy0 hy1
  have hdist := hq.2 0 1 (by decide)
  have hsq : 1 ^ 2 < ‖q 0 - q 1‖ ^ 2 := by
    have : 1 < ‖q 0 - q 1‖ := by linarith
    nlinarith [norm_nonneg (q 0 - q 1)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [PiLp.sub_apply, heq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hsq
  have habs : |q 0 1 - q 1 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy_sq : (q 0 1 - q 1 1) ^ 2 < (1 / 2) ^ 2 := by nlinarith [abs_lt.mp habs]
  linarith

private lemma pairDist_gt_one_of_horiz_gt {q : ConfigSpace 2 2} (h : 1 < |q 0 0 - q 1 0|) :
    ∀ i j : Fin 2, i ≠ j → 2 * (1 / 2 : ℝ) < ‖q i - q j‖ := by
  have hgt : 1 < ‖q 0 - q 1‖ := by
    have hsq : (1 : ℝ) ^ 2 < ‖q 0 - q 1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      have hx : 1 < (q 0 0 - q 1 0) ^ 2 := by
        rcases lt_abs.mp h with hpos | hneg <;> nlinarith
      nlinarith [sq_nonneg (q 0 1 - q 1 1)]
    nlinarith [norm_nonneg (q 0 - q 1)]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false] at hij ⊢
  · linarith
  · rw [norm_sub_rev]; linarith

private def narrowChannelRefConfig : ConfigSpace 2 2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    WithLp.toLp 2 (fun m : Fin 2 ↦
      if m = 0 then (if i = 0 then (1 : ℝ) else 7) else 3 / 4))

private lemma narrowChannelRefConfig_mem :
    narrowChannelRefConfig ∈ narrowChannelOrderedComponent := by
  refine ⟨⟨fun i m ↦ ?_, pairDist_gt_one_of_horiz_gt ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases m <;>
      simp [narrowChannelRefConfig, narrowChannelBox] <;> norm_num
  · simp [narrowChannelRefConfig]; norm_num
  · simp [narrowChannelRefConfig]

private lemma narrowChannelOrderedComponent_isConnected :
    IsConnected narrowChannelOrderedComponent := by
  refine IsPathConnected.isConnected ⟨narrowChannelRefConfig, narrowChannelRefConfig_mem, ?_⟩
  intro q ⟨hq_cf, hq_ord⟩
  let qMid : ConfigSpace 2 2 := WithLp.toLp 2 (fun i : Fin 2 ↦
    WithLp.toLp 2 (fun m : Fin 2 ↦
      if m = 0 then (if i = 0 then (1 : ℝ) else 7) else q i 1))
  let γ₁ : ℝ → ConfigSpace 2 2 := fun s ↦ (1 - s) • q + s • qMid
  let γ₂ : ℝ → ConfigSpace 2 2 := fun s ↦ (1 - s) • qMid + s • narrowChannelRefConfig
  have hJ₁ : JoinedIn narrowChannelOrderedComponent q qMid := by
    refine JoinedIn.ofLine (f := γ₁) (by dsimp [γ₁]; fun_prop) (by simp [γ₁]) (by simp [γ₁]) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h00 := hq_cf.1 0 0
    have h01 := hq_cf.1 0 1
    have h10 := hq_cf.1 1 0
    have h11 := hq_cf.1 1 1
    simp only [narrowChannelBox, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
    have hgap_ge : min (q 1 0 - q 0 0) 6 ≤ γ₁ s 1 0 - γ₁ s 0 0 := by
      have heq : γ₁ s 1 0 - γ₁ s 0 0 = (1 - s) * (q 1 0 - q 0 0) + s * 6 := by
        simp [γ₁, qMid]; ring
      rw [heq]
      rcases le_total (q 1 0 - q 0 0) 6 with hle | hge
      · rw [min_eq_left hle]; nlinarith [hs.1, hs.2]
      · rw [min_eq_right hge]; nlinarith [hs.1, hs.2]
    have hdist_gt : 1 < ‖γ₁ s 0 - γ₁ s 1‖ := by
      have hsq : (1 : ℝ) ^ 2 < ‖γ₁ s 0 - γ₁ s 1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply]
        have hy : γ₁ s 0 1 - γ₁ s 1 1 = q 0 1 - q 1 1 := by simp [γ₁, qMid]; ring
        have hx_sq : min (q 1 0 - q 0 0) 6 ^ 2 ≤ (γ₁ s 0 0 - γ₁ s 1 0) ^ 2 := by
          have hnonneg : 0 ≤ min (q 1 0 - q 0 0) 6 := le_min (by linarith) (by norm_num)
          nlinarith
        rw [hy]
        rcases le_total (q 1 0 - q 0 0) 6 with hle | hge
        · rw [min_eq_left hle] at hx_sq
          have hq_sq : (1 : ℝ) ^ 2 < ‖q 0 - q 1‖ ^ 2 := by
            have : 1 < ‖q 0 - q 1‖ := by linarith [hq_cf.2 0 1 (by decide)]
            nlinarith [norm_nonneg (q 0 - q 1)]
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hq_sq
          simp only [PiLp.sub_apply] at hq_sq
          linarith
        · rw [min_eq_right hge] at hx_sq
          nlinarith [sq_nonneg (q 0 1 - q 1 1)]
      nlinarith [norm_nonneg (γ₁ s 0 - γ₁ s 1)]
    refine ⟨⟨fun i m ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases m <;>
        simp [γ₁, qMid, narrowChannelBox] <;>
        constructor <;>
        nlinarith [hs.1, hs.2, h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false] at hij ⊢
      · linarith
      · rw [norm_sub_rev]; linarith
    · have hpos : 0 < min (q 1 0 - q 0 0) 6 := lt_min (sub_pos.mpr hq_ord) (by norm_num)
      linarith
  have hJ₂ : JoinedIn narrowChannelOrderedComponent qMid narrowChannelRefConfig := by
    refine JoinedIn.ofLine (f := γ₂) (by dsimp [γ₂]; fun_prop) (by simp [γ₂]) (by simp [γ₂]) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h01 := hq_cf.1 0 1
    have h11 := hq_cf.1 1 1
    simp only [narrowChannelBox, Matrix.cons_val_one, Matrix.cons_val_zero] at h01 h11
    refine ⟨⟨fun i m ↦ ?_, pairDist_gt_one_of_horiz_gt ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases m <;>
        simp [γ₂, qMid, narrowChannelRefConfig, narrowChannelBox] <;>
        constructor <;> nlinarith [hs.1, hs.2, h01.1, h01.2, h11.1, h11.2]
    · simp only [γ₂, qMid, narrowChannelRefConfig, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ↓reduceIte, one_ne_zero]
      ring_nf; norm_num
    · simp only [γ₂, qMid, narrowChannelRefConfig, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ↓reduceIte, one_ne_zero]
      linarith
  exact (hJ₁.trans hJ₂).symm

/-- **Figure 1 narrow-channel topology**: the two-ball configuration space in the narrow channel
`[0, 8] × [0, 3/2]` with `ρ = 1/2` (`2 * ρ < 3/2 < 4 * ρ`) is disconnected, and
`narrowChannelOrderedComponent` is a connected component of it. -/
theorem narrowChannel_disconnected_and_connectedComponent :
    ¬ IsPreconnected narrowChannelConfigSpace ∧
      IsConnectedComponentIn narrowChannelConfigSpace narrowChannelOrderedComponent := by
  refine ⟨?_, narrowChannelRefConfig, narrowChannelRefConfig_mem.1, ?_⟩
  · intro hpre
    let qFlip : ConfigSpace 2 2 := permConfig (Equiv.swap 0 1) narrowChannelRefConfig
    have hqFlip_mem : qFlip ∈ narrowChannelConfigSpace := by
      refine ⟨fun i m ↦ ?_, pairDist_gt_one_of_horiz_gt ?_⟩
      · fin_cases i <;> fin_cases m <;>
          simp [qFlip, permConfig_apply, narrowChannelRefConfig, narrowChannelBox] <;> norm_num
      · simp [qFlip, permConfig_apply, narrowChannelRefConfig]; norm_num
    let diffCoord : ConfigSpace 2 2 → ℝ := fun q ↦ q 1 0 - q 0 0
    have hdiff_cont : Continuous diffCoord :=
      (continuous_configCoord 1 0).sub (continuous_configCoord 0 0)
    have hzero_mem : (0 : ℝ) ∈ diffCoord '' narrowChannelConfigSpace :=
      hpre.intermediate_value hqFlip_mem narrowChannelRefConfig_mem.1 hdiff_cont.continuousOn
        ⟨by simp [diffCoord, qFlip, permConfig_apply, narrowChannelRefConfig],
         by simp [diffCoord, narrowChannelRefConfig]⟩
    rcases hzero_mem with ⟨q, hq, hq0⟩
    exact narrowChannel_horiz_ne hq (sub_eq_zero.mp hq0).symm
  · apply Subset.antisymm
    · exact narrowChannelOrderedComponent_isConnected.isPreconnected.subset_connectedComponentIn
        narrowChannelRefConfig_mem fun _ h ↦ h.1
    · intro q hq
      have hsub := connectedComponentIn_subset narrowChannelConfigSpace narrowChannelRefConfig
      by_contra hnot
      have hgt : q 1 0 < q 0 0 := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ⟨hsub hq, hlt⟩)
        (narrowChannel_horiz_ne (hsub hq)).symm
      let U : Set (ConfigSpace 2 2) := {x | x 0 0 < x 1 0}
      let V : Set (ConfigSpace 2 2) := {x | x 1 0 < x 0 0}
      have hcov : connectedComponentIn narrowChannelConfigSpace narrowChannelRefConfig ⊆ U ∪ V := by
        intro x hx
        rcases lt_or_gt_of_ne (narrowChannel_horiz_ne (hsub hx)) with hlt | hgt'
        · exact Or.inl hlt
        · exact Or.inr hgt'
      have hemp := isPreconnected_connectedComponentIn U V
        (isOpen_lt (continuous_configCoord 0 0) (continuous_configCoord 1 0))
        (isOpen_lt (continuous_configCoord 1 0) (continuous_configCoord 0 0)) hcov
        ⟨narrowChannelRefConfig, mem_connectedComponentIn narrowChannelRefConfig_mem.1,
          narrowChannelRefConfig_mem.2⟩ ⟨q, hq, hgt⟩
      rcases hemp with ⟨x, _, hxu, hxv⟩
      exact lt_asymm (show x 0 0 < x 1 0 from hxu) (show x 1 0 < x 0 0 from hxv)

/-- **Figure 1 collision-graph connectedness**: within `narrowChannelOrderedComponent`, the two
balls can collide head-on at `(1, 3/4)` and `(2, 3/4)`, so the collision graph is connected. -/
theorem narrowChannel_collisionGraph_connected :
    (collisionGraph 2 2 (1 / 2) narrowChannelBox narrowChannelOrderedComponent).Connected := by
  let γ : ℝ → ConfigSpace 2 2 := fun t ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
    WithLp.toLp 2 (fun m : Fin 2 ↦
      if m = 0 then (if i = 0 then (1 : ℝ) else 7 - 5 * t) else 3 / 4))
  have hadj01 : (collisionGraph 2 2 (1 / 2) narrowChannelBox narrowChannelOrderedComponent).Adj
      0 1 := by
    refine ⟨by decide, γ, ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
    · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).continuousOn
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)
      fin_cases i <;> fin_cases m <;> dsimp [γ] <;> fun_prop
    · refine ⟨⟨fun i m ↦ ?_, pairDist_gt_one_of_horiz_gt ?_⟩, ?_⟩
      · fin_cases i <;> fin_cases m <;>
          simp [γ, narrowChannelBox] <;> constructor <;> linarith [ht.1, ht.2]
      · simp only [γ, ↓reduceIte, one_ne_zero]
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
      · simp only [γ, ↓reduceIte, one_ne_zero]; linarith [ht.2]
    · decide
    · intro a m
      fin_cases a <;> fin_cases m <;> simp [γ, narrowChannelBox] <;> norm_num
    · have hsq : ‖γ 1 0 - γ 1 1‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [γ]; norm_num
      have h1 : ‖γ 1 0 - γ 1 1‖ = 1 := by nlinarith [norm_nonneg (γ 1 0 - γ 1 1)]
      linarith
    · intro a b hab hne
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact absurd rfl hne
      · exact absurd (Sym2.eq_swap (a := (0 : Fin 2)) (b := 1)).symm hne
      · exact absurd rfl hab
  refine ⟨fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact hadj01.reachable
  · exact hadj01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

/-- **Non-vacuous Figure 1 instantiation of Theorem 2**: every polynomial-in-momentum
first integral on `narrowChannelOrderedComponent` is a polynomial in `totalKineticEnergy`. -/
theorem narrowChannel_firstIntegral_eq_poly_totalKineticEnergy
    {f : ConfigSpace 2 2 → ConfigSpace 2 2 → ℝ}
    (hf_poly : IsHardBallPolyInMomentum 2 2 narrowChannelOrderedComponent f)
    (hf_int : IsHardBallFirstIntegral 2 2 (1 / 2) narrowChannelBox
      narrowChannelOrderedComponent f) :
    ∃ Φ : Polynomial ℝ, ∀ q ∈ narrowChannelOrderedComponent, ∀ p : ConfigSpace 2 2,
      f q p = Φ.eval (totalKineticEnergy p) :=
  hardBallGas_firstIntegral_eq_poly_totalKineticEnergy le_rfl le_rfl (by norm_num)
    (fun k ↦ by fin_cases k <;> simp [narrowChannelBox]; norm_num)
    narrowChannel_disconnected_and_connectedComponent.2
    narrowChannel_collisionGraph_connected hf_poly hf_int

/-- **Necessity of collision-graph connectedness**: when `1 ≤ N`, `1 ≤ d`, `Ω_γ` is nonempty, and
`collisionGraph N d ρ L Ω_γ` is not connected, there exists a polynomial-in-momentum hard-ball
first integral on `Ω_γ` that cannot be written as a polynomial in `totalKineticEnergy` on
`Ω_γ`. -/
theorem exists_firstIntegral_not_poly_totalKineticEnergy_of_not_connected {N d : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) {ρ : ℝ} {L : Fin d → ℝ} {Ω_γ : Set (ConfigSpace d N)}
    (hΩ_ne : Ω_γ.Nonempty)
    (hnot : ¬ (collisionGraph N d ρ L Ω_γ).Connected) :
    ∃ f : ConfigSpace d N → ConfigSpace d N → ℝ,
      IsHardBallPolyInMomentum N d Ω_γ f ∧
      IsHardBallFirstIntegral N d ρ L Ω_γ f ∧
      ¬ ∃ Φ : Polynomial ℝ, ∀ q ∈ Ω_γ, ∀ p : ConfigSpace d N,
        f q p = Φ.eval (totalKineticEnergy p) := by
  let Γ := collisionGraph N d ρ L Ω_γ
  let i₀ : Fin N := ⟨0, by omega⟩
  let C : Set (Fin N) := {j : Fin N | Γ.Reachable i₀ j}
  let _ : DecidablePred (· ∈ C) := Classical.decPred _
  have hC_ne : C.Nonempty := ⟨i₀, SimpleGraph.Reachable.refl i₀⟩
  have hC_univ : C ≠ Set.univ := by
    intro huniv
    apply hnot
    let _ : Nonempty (Fin N) := ⟨i₀⟩
    refine ⟨fun u v ↦ ?_⟩
    have hu : u ∈ C := by rw [huniv]; exact Set.mem_univ u
    have hv : v ∈ C := by rw [huniv]; exact Set.mem_univ v
    exact hu.symm.trans hv
  have hC_comp : ∀ i j : Fin N, Γ.Adj i j → (i ∈ C ↔ j ∈ C) := fun i j hadj ↦
    ⟨fun hi ↦ hi.trans hadj.reachable, fun hj ↦ hj.trans hadj.symm.reachable⟩
  let Q : MvPolynomial (Fin N × Fin d) ℝ :=
    ∑ i ∈ Finset.univ.filter (· ∈ C),
      ∑ m : Fin d, MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (i, m) ^ 2
  have hQ_eval : ∀ p : ConfigSpace d N, evalConfigPoly Q p = componentKineticEnergy C p := by
    intro p
    simp only [Q, componentKineticEnergy_def, evalConfigPoly_def, map_sum, map_mul,
      MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨fun _ p ↦ componentKineticEnergy C p,
    ⟨Q.totalDegree, fun _ ↦ Q, fun _ _ ↦ le_rfl, fun _ _ p ↦ (hQ_eval p).symm⟩,
    isHardBallFirstIntegral_componentKineticEnergy N d ρ L Ω_γ C hC_comp, ?_⟩
  rintro ⟨Φ, hΦ⟩
  obtain ⟨q₀, hq₀⟩ := hΩ_ne
  exact not_exists_poly_totalKineticEnergy_of_componentKineticEnergy hd hC_ne hC_univ
    ⟨Φ, hΦ q₀ hq₀⟩

end NarrowChannelWitness

end Papers.arxiv_2608_29694
