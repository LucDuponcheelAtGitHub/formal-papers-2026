module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_27106.ConcreteFidelities
public import Papers.arxiv_2608_27106.Defs

/-!
# Section 7.2: Hyperspectral Abundance Map Recovery (Spectral Unmixing)

Formalization of Section 7.2 (Hyperspectral abundance map recovery, lines 2295–2405) of
Mirciu–Benning–Resmerita (2026), `arXiv:2608.27106v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Pixelwise probability simplex `pixelSimplex` (Eq. (81)), mixing operator
  `mixingOp` with `‖K‖_{ℓ¹ → ℓ²}^2 ≤ max_c ∑_b E_{b, c}^2`, and step-size admissibility
  `pavia_step_size_lt_one` (Eq. (84));
- 2D Neumann finite-difference gradient `spatialGrad` (`‖∇ u‖₂² ≤ 8 ‖u‖₁²`) and `(2, 8α)`-smooth
  spatial Dirichlet energy `spatialDirichletEnergy`;
- Bregman simplification Eq. (83) on `pixelSimplex`;
- Multiplicative softmax primal mirror update Eq. (82) (`pixelSoftmaxUpdate`) with simplex
  invariance and discrete KL variational optimality, together with Algorithms 6 (L2321) and 7
  (L2340) linked to the Hilbert dual proximal operators.
-/

public section

open Filter Finset Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2608_27106

section SpectralUnmixing

local notation "Grid1(" Nc ", " Nh ", " Nw ")" => PiLp 1 (fun _ : Fin Nc × Fin Nh × Fin Nw ↦ ℝ)
local notation "Grid2(" Nb ", " Nh ", " Nw ")" => EuclideanSpace ℝ (Fin Nb × Fin Nh × Fin Nw)

/-- Pixelwise probability simplex (Eq. (81)) on `ℓ¹(Fin Nc × Fin Nh × Fin Nw)`. -/
@[expose] def pixelSimplex (Nc Nh Nw : ℕ) : Set Grid1(Nc, Nh, Nw) :=
  {u | (∀ c i j, 0 ≤ u (c, i, j)) ∧ ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1}

/-- Set-builder characterization of `pixelSimplex`. -/
theorem pixelSimplex_def (Nc Nh Nw : ℕ) : pixelSimplex Nc Nh Nw =
    {u | (∀ c i j, 0 ≤ u (c, i, j)) ∧ ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1} := rfl

/-- Membership characterization of `pixelSimplex`. -/
@[simp, grind =] theorem mem_pixelSimplex_iff {Nc Nh Nw : ℕ} {u : Grid1(Nc, Nh, Nw)} :
    u ∈ pixelSimplex Nc Nh Nw ↔
      (∀ c i j, 0 ≤ u (c, i, j)) ∧ ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1 := Iff.rfl

/-- Convexity of the pixelwise probability simplex `pixelSimplex`. -/
theorem convex_pixelSimplex (Nc Nh Nw : ℕ) : Convex ℝ (pixelSimplex Nc Nh Nw) := by
  intro u hu v hv a b ha hb hab; rw [mem_pixelSimplex_iff] at hu hv ⊢
  refine ⟨fun c i j ↦ add_nonneg (mul_nonneg ha (hu.1 c i j)) (mul_nonneg hb (hv.1 c i j)),
    fun i j ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2 i j, hv.2 i j, mul_one, hab]⟩

/-- Closedness of the pixelwise probability simplex `pixelSimplex`. -/
theorem isClosed_pixelSimplex (Nc Nh Nw : ℕ) : IsClosed (pixelSimplex Nc Nh Nw) := by
  have h1 : IsClosed {u : Grid1(Nc, Nh, Nw) | ∀ c i j, 0 ≤ u (c, i, j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (PiLp.continuous_apply 1 _ (c, i, j))
  have h2 : IsClosed {u : Grid1(Nc, Nh, Nw) | ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum _ fun c _ ↦ PiLp.continuous_apply 1 _ (c, i, j)) continuous_const
  exact h1.inter h2

/-- Nonemptiness of `pixelSimplex Nc Nh Nw` when `0 < Nc`. -/
theorem pixelSimplex_nonempty {Nc : ℕ} (hNc : 0 < Nc) (Nh Nw : ℕ) :
    (pixelSimplex Nc Nh Nw).Nonempty :=
  ⟨WithLp.toLp 1 (fun _ ↦ (Nc : ℝ)⁻¹), fun _ _ _ ↦ by positivity, fun _ _ ↦ by
    simp [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hNc.ne' : (Nc : ℝ) ≠ 0)]⟩

/-- Maximum squared column Euclidean norm `max_c ∑_b E_{b, c}^2` of the endmember matrix `E`. -/
@[expose] noncomputable def maxColumnNormSq {Nb Nc : ℕ} (E : Fin Nb → Fin Nc → ℝ) : ℝ :=
  ⨆ c : Fin Nc, ∑ b : Fin Nb, (E b c) ^ 2

/-- Explicit supremum formula for `maxColumnNormSq`. -/
theorem maxColumnNormSq_def {Nb Nc : ℕ} (E : Fin Nb → Fin Nc → ℝ) :
    maxColumnNormSq E = ⨆ c : Fin Nc, ∑ b : Fin Nb, (E b c) ^ 2 := rfl

/-- Nonnegativity of `maxColumnNormSq E`. -/
theorem maxColumnNormSq_nonneg {Nb Nc : ℕ} (E : Fin Nb → Fin Nc → ℝ) : 0 ≤ maxColumnNormSq E :=
  Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Column-sum upper bound `∑_b E_{b, c}^2 ≤ maxColumnNormSq E`. -/
theorem sum_sq_le_maxColumnNormSq {Nb Nc : ℕ} (E : Fin Nb → Fin Nc → ℝ) (c : Fin Nc) :
    ∑ b : Fin Nb, (E b c) ^ 2 ≤ maxColumnNormSq E :=
  le_ciSup (Finite.bddAbove_range (fun k : Fin Nc ↦ ∑ b : Fin Nb, (E b k) ^ 2)) c

private def mixingOpLM {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) :
    Grid1(Nc, Nh, Nw) →ₗ[ℝ] Grid2(Nb, Nh, Nw) where
  toFun u := WithLp.toLp 2 fun bij ↦ ∑ c : Fin Nc, E bij.1 c * u (c, bij.2.1, bij.2.2)
  map_add' _ _ := by ext ⟨b, i, j⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext ⟨b, i, j⟩; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_mixingOpLM_le {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ)
    (u : Grid1(Nc, Nh, Nw)) :
    ‖mixingOpLM (Nh := Nh) (Nw := Nw) E u‖ ≤ Real.sqrt (maxColumnNormSq E) * ‖u‖ := by
  let col : Fin Nc × Fin Nh × Fin Nw → Grid2(Nb, Nh, Nw) :=
    fun p ↦ WithLp.toLp 2 fun bij ↦ if bij.2 = p.2 then E bij.1 p.1 else 0
  have hdec : mixingOpLM (Nh := Nh) (Nw := Nw) E u = ∑ p, u p • col p := by
    ext ⟨b, i, j⟩; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [mixingOpLM, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, col,
      PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq, mul_ite, mul_zero, mul_comm (E b _), ite_and]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eq_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun _ _ h ↦ by simp [h.symm]),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun _ _ h ↦ by simp [h.symm])]; simp
  have hcol_le : ∀ p, ‖col p‖ ≤ Real.sqrt (maxColumnNormSq E) := fun p ↦
    Real.le_sqrt_of_sq_le <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      exact (Finset.sum_congr rfl fun b _ ↦ by
        simp [col, Finset.sum_ite_eq', Finset.mem_univ]).trans_le
          (sum_sq_le_maxColumnNormSq E p.1)
  rw [hdec]; refine (norm_sum_le _ _).trans <| ?_
  calc ∑ p, ‖u p • col p‖ ≤ ∑ p, |u p| * Real.sqrt (maxColumnNormSq E) :=
        Finset.sum_le_sum fun p _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hcol_le p) (abs_nonneg _)
    _ = Real.sqrt (maxColumnNormSq E) * ‖u‖ := by
        rw [← Finset.sum_mul, mul_comm, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- Linear spectral mixing operator `[K u]_{b, i, j} = ∑_c E_{b, c} u_{c, i, j}`. -/
noncomputable def mixingOp {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) :
    Grid1(Nc, Nh, Nw) →L[ℝ] Grid2(Nb, Nh, Nw) :=
  (mixingOpLM E).mkContinuous (Real.sqrt (maxColumnNormSq E)) (norm_mixingOpLM_le E)

/-- Explicit coordinate formula for `mixingOp`. -/
theorem mixingOp_def {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (u : Grid1(Nc, Nh, Nw)) :
    mixingOp (Nh := Nh) (Nw := Nw) E u =
      WithLp.toLp 2 fun bij ↦ ∑ c : Fin Nc, E bij.1 c * u (c, bij.2.1, bij.2.2) := by
  simp [mixingOp, mixingOpLM]

/-- Entrywise evaluation of `mixingOp`. -/
@[simp, grind =] theorem mixingOp_apply {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ)
    (u : Grid1(Nc, Nh, Nw)) (b : Fin Nb) (i : Fin Nh) (j : Fin Nw) :
    mixingOp E u (b, i, j) = ∑ c : Fin Nc, E b c * u (c, i, j) := by simp [mixingOp_def]

/-- Operator norm bound `‖mixingOp E‖_{ℓ¹ → ℓ²}^2 ≤ max_c ∑_b E_{b, c}^2`. -/
theorem opNorm_sq_mixingOp_le {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) :
    ‖mixingOp (Nh := Nh) (Nw := Nw) E‖ ^ 2 ≤ maxColumnNormSq E :=
  (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (norm_mixingOpLM_le E)) 2).trans_eq (Real.sq_sqrt (maxColumnNormSq_nonneg E))

/-- Step-size condition (Eq. (84)):
`τ * (σ * max_c ∑_b E_{b, c}^2 + α * L) < 1 → τ * (σ * ‖K‖^2 + α * L) < 1`. -/
theorem pavia_step_size_lt_one {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) {τ σ α L : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hstep : τ * (σ * maxColumnNormSq E + α * L) < 1) :
    τ * (σ * ‖mixingOp (Nh := Nh) (Nw := Nw) E‖ ^ 2 + α * L) < 1 :=
  (by gcongr; exact opNorm_sq_mixingOp_le E :
    τ * (σ * ‖mixingOp (Nh := Nh) (Nw := Nw) E‖ ^ 2 + α * L) ≤
      τ * (σ * maxColumnNormSq E + α * L)).trans_lt hstep

/-- Pavia choice (Eq. (84)): `τ = 0.99 / (σ * max_c ∑_b E_{b,c}^2 + α * L)`
satisfies `0 < τ` and `τ * (σ * ‖K‖^2 + α * L) < 1`. -/
theorem pavia_step_size_099_lt_one {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) {σ α L : ℝ}
    (hσ : 0 ≤ σ) (hden : 0 < σ * maxColumnNormSq E + α * L) :
    let τ : ℝ := (99 / 100 : ℝ) / (σ * maxColumnNormSq E + α * L)
    0 < τ ∧ τ * (σ * ‖mixingOp (Nh := Nh) (Nw := Nw) E‖ ^ 2 + α * L) < 1 :=
  let hτ : 0 < (99 / 100 : ℝ) / (σ * maxColumnNormSq E + α * L) := div_pos (by norm_num) hden
  ⟨hτ, pavia_step_size_lt_one E hτ.le hσ (by rw [div_mul_cancel₀ _ hden.ne']; norm_num)⟩

private def spatialGradLM {Nc Nh Nw : ℕ} :
    Grid1(Nc, Nh, Nw) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin Nc × Fin Nh × Fin Nw) where
  toFun u := WithLp.toLp 2 fun dcij ↦ if dcij.1 = 0 then
    if h : dcij.2.2.1.1 + 1 < Nh then u (dcij.2.1, ⟨dcij.2.2.1.1 + 1, h⟩, dcij.2.2.2) -
      u (dcij.2.1, dcij.2.2.1, dcij.2.2.2) else 0
  else if h : dcij.2.2.2.1 + 1 < Nw then u (dcij.2.1, dcij.2.2.1, ⟨dcij.2.2.2.1 + 1, h⟩) -
    u (dcij.2.1, dcij.2.2.1, dcij.2.2.2) else 0
  map_add' _ _ := by ext ⟨d, c, i, j⟩; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext ⟨d, c, i, j⟩
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma sum_diff_sq_le_four_sum_sq {n : ℕ} (g : Fin n → ℝ) :
    ∑ i : Fin n, (if h : i.1 + 1 < n then g ⟨i.1 + 1, h⟩ - g i else 0) ^ 2 ≤
      4 * ∑ i : Fin n, (g i) ^ 2 := by
  have hshift : ∑ i : Fin n, (if h : i.1 + 1 < n then (g ⟨i.1 + 1, h⟩) ^ 2 else 0) ≤
      ∑ i : Fin n, (g i) ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc,
        Nat.add_lt_add_iff_right, Fin.isLt]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 : ∑ i : Fin n, (if h : i.1 + 1 < n then g ⟨i.1 + 1, h⟩ - g i else 0) ^ 2 ≤
      2 * ∑ i : Fin n, (if h : i.1 + 1 < n then (g ⟨i.1 + 1, h⟩) ^ 2 else 0) +
        2 * ∑ i : Fin n, (g i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with h
    · nlinarith [sq_nonneg (g ⟨i.1 + 1, h⟩ + g i)]
    · linarith [sq_nonneg (g i)]
  linarith

private lemma norm_sq_spatialGradLM_le {Nc Nh Nw : ℕ} (u : Grid1(Nc, Nh, Nw)) :
    ‖spatialGradLM u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2 := by
  have hsq_sum : ∑ p : Fin Nc × Fin Nh × Fin Nw, (u p) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L1]; simp_rw [Real.norm_eq_abs, ← sq_abs (u _), sq]
    exact (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun q : Fin Nc × Fin Nh × Fin Nw ↦ |u q|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)) (abs_nonneg _)).trans_eq
      (Finset.sum_mul ..).symm
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0_sum : ∑ p, (spatialGradLM u (0, p)) ^ 2 ≤ 4 * ∑ p, (u p) ^ 2 := by
    simp only [spatialGradLM, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      show 4 * ∑ c : Fin Nc, ∑ i : Fin Nh, ∑ j : Fin Nw, (u (c, i, j)) ^ 2 =
        ∑ c : Fin Nc, ∑ j : Fin Nw, (4 * ∑ i : Fin Nh, (u (c, i, j)) ^ 2) by
      simp only [← Finset.mul_sum]
      exact congrArg (4 * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
    exact Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun j _ ↦
      sum_diff_sq_le_four_sum_sq (fun i ↦ u (c, i, j))
  have h1_sum : ∑ p, (spatialGradLM u (1, p)) ^ 2 ≤ 4 * ∑ p, (u p) ^ 2 := by
    simp only [spatialGradLM, LinearMap.coe_mk, AddHom.coe_mk, (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun i _ ↦
      sum_diff_sq_le_four_sum_sq (fun j ↦ u (c, i, j))).trans_eq (by simp only [← Finset.mul_sum])
  linarith

/-- 2D forward finite-difference operator `∇ u` with homogeneous Neumann boundary values. -/
noncomputable def spatialGrad {Nc Nh Nw : ℕ} :
    Grid1(Nc, Nh, Nw) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin Nc × Fin Nh × Fin Nw) :=
  spatialGradLM.mkContinuous (Real.sqrt 8) fun u ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact norm_sq_spatialGradLM_le u

/-- Coordinate evaluation of `spatialGrad`. -/
@[simp, grind =] theorem spatialGrad_apply {Nc Nh Nw : ℕ} (u : Grid1(Nc, Nh, Nw))
    (d : Fin 2) (c : Fin Nc) (i : Fin Nh) (j : Fin Nw) :
    spatialGrad u (d, c, i, j) = if d = 0 then
      if h : i.1 + 1 < Nh then u (c, ⟨i.1 + 1, h⟩, j) - u (c, i, j) else 0
    else if h : j.1 + 1 < Nw then u (c, i, ⟨j.1 + 1, h⟩) - u (c, i, j) else 0 := by
  simp [spatialGrad, spatialGradLM]

/-- `ℓ¹ → ℓ²` squared norm bound `‖∇ u‖₂² ≤ 8 ‖u‖₁²`. -/
theorem norm_sq_spatialGrad_le {Nc Nh Nw : ℕ} (u : Grid1(Nc, Nh, Nw)) :
    ‖spatialGrad u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2 := norm_sq_spatialGradLM_le u

/-- Spatial Dirichlet smoothing functional `G_α(u) = (α / 2) * ‖∇ u‖₂²` from Section 7.2. -/
@[expose] noncomputable def spatialDirichletEnergy {Nc Nh Nw : ℕ} (α : ℝ)
    (u : Grid1(Nc, Nh, Nw)) : ℝ := (α / 2) * ‖spatialGrad u‖ ^ 2

/-- Explicit quadratic formula for `spatialDirichletEnergy`. -/
theorem spatialDirichletEnergy_def {Nc Nh Nw : ℕ} (α : ℝ) (u : Grid1(Nc, Nh, Nw)) :
    spatialDirichletEnergy α u = (α / 2) * ‖spatialGrad u‖ ^ 2 := rfl

/-- Smoothness `(2, 8α)` of `G_α(u) = (α / 2) ‖∇ u‖₂²` on `ℓ¹`, giving `L = 8` for `α = 1`. -/
theorem isExpSmooth_spatialDirichletEnergy {Nc Nh Nw : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    IsExpSmooth (spatialDirichletEnergy (Nc := Nc) (Nh := Nh) (Nw := Nw) α) 2 (8 * α) :=
  let hf : ∀ u : Grid1(Nc, Nh, Nw), HasFDerivAt (spatialDirichletEnergy α)
      (α • (innerSL ℝ (spatialGrad u)).comp spatialGrad) u := fun u ↦
    (((hasFDerivAt_half_norm_sq (spatialGrad u)).comp u
      spatialGrad.hasFDerivAt).const_mul α).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp [spatialDirichletEnergy]; ring)
  have hbreg : ∀ u₁ u₂, bregmanDivergence (spatialDirichletEnergy (Nc := Nc) (Nh := Nh)
      (Nw := Nw) α) u₁ u₂ = (α / 2) * ‖spatialGrad (u₁ - u₂)‖ ^ 2 := fun u₁ u₂ ↦ by
    rw [(hf u₂).bregmanDivergence_eq u₁, spatialDirichletEnergy_def, spatialDirichletEnergy_def]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      map_sub, norm_sub_sq_real, real_inner_comm (spatialGrad u₁) (spatialGrad u₂),
      real_inner_self_eq_norm_sq]; ring
  ⟨by positivity, fun u ↦ (hf u).differentiableAt,
    (convexOn_univ_iff_bregmanDivergence_nonneg (fun u ↦ (hf u).differentiableAt)).2
      fun _ _ ↦ by rw [hbreg]; positivity, fun _ _ ↦ by
    rw [hbreg, Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left
      (norm_sq_spatialGrad_le _) (by positivity)).trans_eq (by ring)⟩

/-- Coordinate representation of a continuous linear functional `ℓ ∈ (ℓ¹)*` on the finite
hyperspectral grid `Grid1(Nc, Nh, Nw)`. -/
@[expose] def pixelDualRep {Nc Nh Nw : ℕ} (ℓ : StrongDual ℝ Grid1(Nc, Nh, Nw)) :
    Grid1(Nc, Nh, Nw) :=
  WithLp.toLp 1 fun p ↦ ℓ (WithLp.toLp 1 (Pi.single p 1))

/-- Explicit coordinate formula for `pixelDualRep`. -/
theorem pixelDualRep_def {Nc Nh Nw : ℕ} (ℓ : StrongDual ℝ Grid1(Nc, Nh, Nw)) :
    pixelDualRep ℓ = WithLp.toLp 1 fun p ↦ ℓ (WithLp.toLp 1 (Pi.single p 1)) := rfl

/-- Entrywise evaluation of `pixelDualRep`. -/
@[simp, grind =] theorem pixelDualRep_apply {Nc Nh Nw : ℕ} (ℓ : StrongDual ℝ Grid1(Nc, Nh, Nw))
    (p : Fin Nc × Fin Nh × Fin Nw) :
    pixelDualRep ℓ p = ℓ (WithLp.toLp 1 (Pi.single p 1)) := rfl

/-- Pairing identity `ℓ u = ∑ p, pixelDualRep ℓ p * u p` on `Grid1(Nc, Nh, Nw)`. -/
theorem apply_eq_sum_pixelDualRep {Nc Nh Nw : ℕ} (ℓ : StrongDual ℝ Grid1(Nc, Nh, Nw))
    (u : Grid1(Nc, Nh, Nw)) : ℓ u = ∑ p, pixelDualRep ℓ p * u p := by
  have hu : u = ∑ p : Fin Nc × Fin Nh × Fin Nw, u p • WithLp.toLp 1 (Pi.single p 1) := by
    ext q; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.smul_apply, smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ]
  conv_lhs => rw [hu, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul, pixelDualRep_apply, mul_comm]

/-- Pixelwise multiplicative softmax primal mirror update (Eq. (82)) on
`Grid1(Nc, Nh, Nw)` for step size `τ` and gradient/adjoint vector `g`. -/
@[expose] noncomputable def pixelSoftmaxUpdate {Nc Nh Nw : ℕ} (τ : ℝ) (u g : Grid1(Nc, Nh, Nw)) :
    Grid1(Nc, Nh, Nw) :=
  WithLp.toLp 1 fun cij ↦ u cij * Real.exp (-τ * g cij) /
    ∑ c' : Fin Nc, u (c', cij.2.1, cij.2.2) * Real.exp (-τ * g (c', cij.2.1, cij.2.2))

/-- Explicit coordinate formula for `pixelSoftmaxUpdate`. -/
theorem pixelSoftmaxUpdate_def {Nc Nh Nw : ℕ} (τ : ℝ) (u g : Grid1(Nc, Nh, Nw)) :
    pixelSoftmaxUpdate τ u g = WithLp.toLp 1 fun cij ↦ u cij * Real.exp (-τ * g cij) /
      ∑ c' : Fin Nc, u (c', cij.2.1, cij.2.2) * Real.exp (-τ * g (c', cij.2.1, cij.2.2)) := rfl

/-- Entrywise evaluation of `pixelSoftmaxUpdate`. -/
@[simp, grind =] theorem pixelSoftmaxUpdate_apply {Nc Nh Nw : ℕ} (τ : ℝ)
    (u g : Grid1(Nc, Nh, Nw)) (c : Fin Nc) (i : Fin Nh) (j : Fin Nw) :
    pixelSoftmaxUpdate τ u g (c, i, j) = u (c, i, j) * Real.exp (-τ * g (c, i, j)) /
      ∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j)) := rfl

private lemma pixelSoftmaxUpdate_denom_pos {Nc Nh Nw : ℕ} (τ : ℝ) {u : Grid1(Nc, Nh, Nw)}
    (hu : u ∈ pixelSimplex Nc Nh Nw) (g : Grid1(Nc, Nh, Nw)) (i : Fin Nh) (j : Fin Nw) :
    0 < ∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j)) := by
  have hsum : ∑ c' : Fin Nc, u (c', i, j) = 1 := hu.2 i j
  have hne : ∃ c₀ : Fin Nc, 0 < u (c₀, i, j) := by
    by_contra hnone; push Not at hnone
    have hz : ∑ c' : Fin Nc, u (c', i, j) ≤ 0 := Finset.sum_nonpos fun c' _ ↦ hnone c'
    linarith
  obtain ⟨c₀, hc₀⟩ := hne
  exact lt_of_lt_of_le (mul_pos hc₀ (Real.exp_pos _))
    (Finset.single_le_sum (f := fun c' ↦ u (c', i, j) * Real.exp (-τ * g (c', i, j)))
      (fun c' _ ↦ mul_nonneg (hu.1 c' i j) (Real.exp_nonneg _)) (Finset.mem_univ c₀))

/-- Simplex feasibility of `pixelSoftmaxUpdate` (Eq. (82)). -/
theorem pixelSoftmaxUpdate_mem_pixelSimplex {Nc Nh Nw : ℕ} (τ : ℝ) {u : Grid1(Nc, Nh, Nw)}
    (hu : u ∈ pixelSimplex Nc Nh Nw) (g : Grid1(Nc, Nh, Nw)) :
    pixelSoftmaxUpdate τ u g ∈ pixelSimplex Nc Nh Nw := by
  refine ⟨fun c i j ↦ div_nonneg (mul_nonneg (hu.1 c i j) (Real.exp_nonneg _))
      (pixelSoftmaxUpdate_denom_pos τ hu g i j).le, fun i j ↦ ?_⟩
  simp_rw [pixelSoftmaxUpdate_apply, ← Finset.sum_div]
  exact div_self (pixelSoftmaxUpdate_denom_pos τ hu g i j).ne'

/-- Positivity preservation of `pixelSoftmaxUpdate` on strictly positive iterates. -/
theorem pixelSoftmaxUpdate_pos {Nc Nh Nw : ℕ} (τ : ℝ) {u : Grid1(Nc, Nh, Nw)}
    (hu : ∀ c i j, 0 < u (c, i, j)) (hu_sum : ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1)
    (g : Grid1(Nc, Nh, Nw)) (c : Fin Nc) (i : Fin Nh) (j : Fin Nw) :
    0 < pixelSoftmaxUpdate τ u g (c, i, j) :=
  div_pos (mul_pos (hu c i j) (Real.exp_pos _))
    (pixelSoftmaxUpdate_denom_pos τ ⟨fun c' i' j' ↦ (hu c' i' j').le, hu_sum⟩ g i j)

private lemma mul_log_div_sub_add_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb.le]
  · have hlog :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha_pos)) ha_pos.le
    rw [mul_sub_one, mul_div_cancel₀ _ ha_pos.ne'] at hlog
    rw [show a / b = (b / a)⁻¹ by rw [inv_div], Real.log_inv]; linarith

/-- Variational characterization of Eq. (82): on strictly positive
simplex iterates `u`, `uNext := pixelSoftmaxUpdate τ u g` minimizes the discrete KL-regularized
primal mirror subproblem over `pixelSimplex Nc Nh Nw`. -/
theorem pixelSoftmaxUpdate_isMinOn_kl {Nc Nh Nw : ℕ} {τ : ℝ} (hτ : 0 < τ) {u : Grid1(Nc, Nh, Nw)}
    (hu : ∀ c i j, 0 < u (c, i, j)) (hu_sum : ∀ i j, ∑ c : Fin Nc, u (c, i, j) = 1)
    (g : Grid1(Nc, Nh, Nw)) :
    IsMinOn (fun w : Grid1(Nc, Nh, Nw) ↦
      τ⁻¹ * ∑ p, (w p * Real.log (w p / u p) - w p + u p) + ∑ p, g p * w p)
      (pixelSimplex Nc Nh Nw) (pixelSoftmaxUpdate τ u g) := by
  set uNext := pixelSoftmaxUpdate τ u g
  have huN : ∀ c i j, 0 < uNext (c, i, j) := fun c i j ↦
    pixelSoftmaxUpdate_pos τ hu hu_sum g c i j
  have huN_sum : ∀ i j, ∑ c : Fin Nc, uNext (c, i, j) = 1 :=
    (pixelSoftmaxUpdate_mem_pixelSimplex τ ⟨fun c i j ↦ (hu c i j).le, hu_sum⟩ g).2
  have hu_simp : u ∈ pixelSimplex Nc Nh Nw := ⟨fun c i j ↦ (hu c i j).le, hu_sum⟩
  have hid : ∀ z ∈ pixelSimplex Nc Nh Nw,
      τ⁻¹ * ∑ p, (z p * Real.log (z p / u p) - z p + u p) + ∑ p, g p * z p =
        τ⁻¹ * ∑ p, (z p * Real.log (z p / uNext p) - z p + uNext p) -
          τ⁻¹ * ∑ i : Fin Nh, ∑ j : Fin Nw,
            Real.log (∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))) := fun z hz ↦ by
    have hlog : ∀ c i j, z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j)) =
        z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) - τ * g (c, i, j) * z (c, i, j) -
          z (c, i, j) * Real.log
            (∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))) := fun c i j ↦ by
      rcases eq_or_lt_of_le (hz.1 c i j) with h0 | hz_pos
      · rw [← h0]; simp
      · set Z := ∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))
        have hZ : 0 < Z := pixelSoftmaxUpdate_denom_pos τ hu_simp g i j
        have huN_eq : uNext (c, i, j) = u (c, i, j) * Real.exp (-τ * g (c, i, j)) / Z := rfl
        have hratio : z (c, i, j) / u (c, i, j) =
            (z (c, i, j) / uNext (c, i, j)) * (Real.exp (-τ * g (c, i, j)) / Z) := by
          rw [huN_eq]; field_simp [(hu c i j).ne', hZ.ne']
        rw [hratio, Real.log_mul (div_pos hz_pos (huN c i j)).ne'
            (div_pos (Real.exp_pos _) hZ).ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
          Real.log_exp]; ring
    have hsum_eq : ∑ p : Fin Nc × Fin Nh × Fin Nw,
          (z p * Real.log (z p / u p) - z p + u p) =
        ∑ p, (z p * Real.log (z p / uNext p) - z p + uNext p) -
          τ * ∑ p, g p * z p - ∑ i : Fin Nh, ∑ j : Fin Nw,
            Real.log (∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))) := by
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ i j, ∑ c : Fin Nc, (z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j)) -
            z (c, i, j) + u (c, i, j)) =
          ∑ c : Fin Nc, (z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
            z (c, i, j) + uNext (c, i, j)) - τ * ∑ c : Fin Nc, g (c, i, j) * z (c, i, j) -
            Real.log (∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))) := fun i j ↦ by
        have hA : ∑ c : Fin Nc, z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j)) =
            ∑ c : Fin Nc, z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
              τ * ∑ c : Fin Nc, g (c, i, j) * z (c, i, j) -
              Real.log (∑ c' : Fin Nc, u (c', i, j) * Real.exp (-τ * g (c', i, j))) := by
          calc ∑ c : Fin Nc, z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j))
              = ∑ c : Fin Nc, (z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
                  τ * (g (c, i, j) * z (c, i, j)) -
                  z (c, i, j) * Real.log (∑ c', u (c', i, j) * Real.exp (-τ * g (c', i, j)))) :=
                Finset.sum_congr rfl fun c _ ↦ by rw [hlog c i j]; ring
            _ = ∑ c : Fin Nc, z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
                  τ * ∑ c : Fin Nc, g (c, i, j) * z (c, i, j) -
                  (∑ c : Fin Nc, z (c, i, j)) *
                    Real.log (∑ c', u (c', i, j) * Real.exp (-τ * g (c', i, j))) := by
                simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            _ = _ := by rw [hz.2 i j, one_mul]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hu_sum i j, huN_sum i j]
        ring
      have hswap : (∑ c : Fin Nc, ∑ i : Fin Nh, ∑ j : Fin Nw, g (c, i, j) * z (c, i, j)) =
          ∑ i : Fin Nh, ∑ j : Fin Nw, ∑ c : Fin Nc, g (c, i, j) * z (c, i, j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have houter : ∑ c : Fin Nc, ∑ i : Fin Nh, ∑ j : Fin Nw,
            (z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j)) - z (c, i, j) + u (c, i, j)) =
          ∑ i : Fin Nh, ∑ j : Fin Nw, ∑ c : Fin Nc,
            (z (c, i, j) * Real.log (z (c, i, j) / u (c, i, j)) - z (c, i, j) + u (c, i, j)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have houterN : ∑ c : Fin Nc, ∑ i : Fin Nh, ∑ j : Fin Nw,
            (z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
              z (c, i, j) + uNext (c, i, j)) =
          ∑ i : Fin Nh, ∑ j : Fin Nw, ∑ c : Fin Nc,
            (z (c, i, j) * Real.log (z (c, i, j) / uNext (c, i, j)) -
              z (c, i, j) + uNext (c, i, j)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [houter, houterN, hswap]; simp_rw [h1, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum_eq]; field_simp [hτ.ne']; ring
  intro w hw; change (fun w ↦ _) uNext ≤ (fun w ↦ _) w
  rw [hid uNext (pixelSoftmaxUpdate_mem_pixelSimplex τ hu_simp g), hid w hw]
  have hzero : ∑ p : Fin Nc × Fin Nh × Fin Nw,
      (uNext p * Real.log (uNext p / uNext p) - uNext p + uNext p) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [div_self (huN p.1 p.2.1 p.2.2).ne']; simp
  have hnonneg : 0 ≤ ∑ p : Fin Nc × Fin Nh × Fin Nw,
      (w p * Real.log (w p / uNext p) - w p + uNext p) :=
    Finset.sum_nonneg fun ⟨c, i, j⟩ _ ↦ mul_log_div_sub_add_nonneg (hw.1 c i j) (huN c i j)
  rw [hzero, mul_zero, zero_sub]
  linarith [mul_nonneg (inv_pos.2 hτ).le hnonneg]

/-- One step of Algorithm 6 (L2321, entropic mirror descent for
equality-constrained spectral unmixing with diagonal dual preconditioner `sigmaDiag`). -/
@[expose] noncomputable def unmixingEqualityStep {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ)
    (α : ℝ) (fd : Grid2(Nb, Nh, Nw)) (τ : ℝ) (sigmaDiag : Fin Nb × Fin Nh × Fin Nw → ℝ)
    (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw) :=
  let g := pixelDualRep
    ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
      α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)
  let uNext := pixelSoftmaxUpdate τ w.1 g
  let res := mixingOp E ((2 : ℝ) • uNext - w.1) - fd
  let vNext := WithLp.toLp 2 fun bij ↦ w.2 bij + sigmaDiag bij * res bij
  (uNext, vNext)

/-- Explicit formula for `unmixingEqualityStep`. -/
theorem unmixingEqualityStep_def {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (α : ℝ)
    (fd : Grid2(Nb, Nh, Nw)) (τ : ℝ) (sigmaDiag : Fin Nb × Fin Nh × Fin Nw → ℝ)
    (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    unmixingEqualityStep E α fd τ sigmaDiag w =
      (pixelSoftmaxUpdate τ w.1 (pixelDualRep
          ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
            α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)),
        WithLp.toLp 2 fun bij ↦ w.2 bij + sigmaDiag bij *
          (mixingOp E ((2 : ℝ) • pixelSoftmaxUpdate τ w.1 (pixelDualRep
            ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
              α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)) - w.1) - fd) bij) := rfl

/-- When `Σ = σ I` is scalar (`0 < σ`), the dual update of Algorithm 6 coincides with the dual
proximal step of `exactDataFidelity fd`. -/
theorem unmixingEqualityStep_dual_eq_prox {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (α : ℝ)
    (fd : Grid2(Nb, Nh, Nw)) (τ : ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    let uNext := (unmixingEqualityStep E α fd τ (fun _ ↦ (σ : ℝ)) w).1
    (unmixingEqualityStep E α fd τ (fun _ ↦ (σ : ℝ)) w).2 =
      VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ Grid2(Nb, Nh, Nw)) (exactDataFidelity fd)) σ
        (w.2 + (σ : ℝ) • mixingOp E ((2 : ℝ) • uNext - w.1)) := by
  dsimp only [unmixingEqualityStep]
  rw [proximalOp_fenchelConjugate_exactDataFidelity (Y := Grid2(Nb, Nh, Nw)) hσ]
  ext ⟨b, i, j⟩
  simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- One step of Algorithm 7 (L2340, entropic mirror descent for
Morozov-constrained spectral unmixing with scalar step size `σ` and soft-thresholding). -/
@[expose] noncomputable def unmixingMorozovStep {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ)
    (α : ℝ) (fd : Grid2(Nb, Nh, Nw)) (δ τ σ : ℝ) (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw) :=
  let g := pixelDualRep
    ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
      α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)
  let uNext := pixelSoftmaxUpdate τ w.1 g
  let z := w.2 + σ • (mixingOp E ((2 : ℝ) • uNext - w.1) - fd)
  let vNext := if ‖z‖ ≤ σ * δ then 0 else (1 - σ * δ / ‖z‖) • z
  (uNext, vNext)

/-- Explicit formula for `unmixingMorozovStep`. -/
theorem unmixingMorozovStep_def {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (α : ℝ)
    (fd : Grid2(Nb, Nh, Nw)) (δ τ σ : ℝ) (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    unmixingMorozovStep E α fd δ τ σ w =
      let uNext := pixelSoftmaxUpdate τ w.1 (pixelDualRep
        ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
          α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad))
      let z := w.2 + σ • (mixingOp E ((2 : ℝ) • uNext - w.1) - fd)
      (uNext, if ‖z‖ ≤ σ * δ then 0 else (1 - σ * δ / ‖z‖) • z) := rfl

/-- The dual soft-thresholding step of Algorithm 7 coincides
with the dual proximal operator of `morozovDataFidelity fd δ`. -/
theorem unmixingMorozovStep_dual_eq_prox {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (α : ℝ)
    (fd : Grid2(Nb, Nh, Nw)) {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : Grid1(Nc, Nh, Nw) × Grid2(Nb, Nh, Nw)) :
    let uNext := (unmixingMorozovStep E α fd δ τ σ w).1
    (unmixingMorozovStep E α fd δ τ σ w).2 =
      VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ Grid2(Nb, Nh, Nw)) (morozovDataFidelity fd δ)) σ
        (w.2 + (σ : ℝ) • mixingOp E ((2 : ℝ) • uNext - w.1)) := by
  dsimp only [unmixingMorozovStep]
  rw [proximalOp_fenchelConjugate_morozovDataFidelity (Y := Grid2(Nb, Nh, Nw)) hδ hσ,
    max_sub_smul_eq_ite (mul_nonneg (NNReal.coe_nonneg σ) hδ)]
  have hz : w.2 + (σ : ℝ) • (mixingOp E ((2 : ℝ) •
      pixelSoftmaxUpdate τ w.1 (pixelDualRep
        ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
          α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)) - w.1) - fd) =
      w.2 + (σ : ℝ) • mixingOp E ((2 : ℝ) •
        pixelSoftmaxUpdate τ w.1 (pixelDualRep
          ((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) w.2).comp (mixingOp E) +
            α • (innerSL ℝ (spatialGrad w.1)).comp spatialGrad)) - w.1) - (σ : ℝ) • fd := by
    rw [smul_sub, add_sub_assoc]
  rw [hz]

/-- Eq. (83):
`D_{R+G_α}^{-K^*v†}(ū^n, u†) = G_α(ū^n) - G_α(u†) + ⟨v†, K(ū^n-u†)⟩` on `pixelSimplex`. -/
theorem bregmanDiv_pixelSimplex_add_eq {Nc Nb Nh Nw : ℕ} (E : Fin Nb → Fin Nc → ℝ) (α : ℝ)
    {uBar uDag : Grid1(Nc, Nh, Nw)} (huBar : uBar ∈ pixelSimplex Nc Nh Nw)
    (huDag : uDag ∈ pixelSimplex Nc Nh Nw) (vDag : Grid2(Nb, Nh, Nw)) :
    bregmanDiv (topDualPairing ℝ Grid1(Nc, Nh, Nw)).flip
        (fun z ↦ VariationalAnalysis.charIndicator (pixelSimplex Nc Nh Nw) z +
          (spatialDirichletEnergy α z : EReal))
        (-((InnerProductSpace.toDual ℝ Grid2(Nb, Nh, Nw) vDag).comp (mixingOp E))) uBar uDag =
      spatialDirichletEnergy α uBar - spatialDirichletEnergy α uDag +
        ⟪vDag, mixingOp E (uBar - uDag)⟫_ℝ := by
  rw [bregmanDiv_def, VariationalAnalysis.charIndicator_of_mem huBar,
    VariationalAnalysis.charIndicator_of_mem huDag, zero_add, zero_add, EReal.toReal_coe,
    EReal.toReal_coe]
  simp [LinearMap.flip_apply, topDualPairing_apply, map_sub, inner_sub_right]; ring

end SpectralUnmixing

end Papers.arxiv_2608_27106
