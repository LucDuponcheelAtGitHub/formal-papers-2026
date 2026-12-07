module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25095.LinearizedModel
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Sequential Linearized Feasibility Seeking (SLFS), PDHG, and Monotonic Violation Descent

Formalizes Section III.F.2 (`sec:slfs`), Algorithms 2 and 3 (`alg:slfs`, `alg:pdhg-fs`),
Assumption 2 (`as:linear_model`), and Appendix F (`lem:tech_1`, `lem:tech_2`, `lem:descent_ineq`,
`thm:violation_descent1`) of `arXiv:2608.25095v2` under standard Lean axioms, building on
`Papers.arxiv_2608_25095.LinearizedModel`.

## Main declarations

* `sq_euclid_norm_eq_sum`, `pi_norm_le_euclid_norm`: Canonical `EuclideanSpace ℝ (Fin n)` bridge.
* `nonlinearViolation`, `linearizedViolation`, `proximalObjective`, `IsProximalSolution`,
  `dampedUpdate`: Violation functions, proximal subproblem `(9)`, and damped update `(10)`.
* `convexOn_linearizedViolation`, `strongConvexOn_proximalObjective`,
  `strictConvexOn_proximalObjective`, `existsUnique_isProximalSolution`,
  `existsUnique_isProximalSolution_derFeasibleSet`: Strong convexity and unique solvability.
* `pdhgStep`, `pdhgIterate`, `pdhgIterate_mem_of_clip`, `slfsStep`, `slfsIterate`,
  `slfsIterate_mem`: Algorithms 2–3 recurrences and feasibility invariants.
* `LinearModelAssumption`, `lem_tech_1`, `lem_tech_2`, `lem_descent_ineq`, `slfsDampingFactor`,
  `thm_violation_descent1`, `violation_strict_descent_of_ne`, `thm_violation_descent_iter`,
  `slfs_theorem1_nonvacuous`: Domain-scoped Assumption 2, Lemmas 6–8, Theorem 1, and 2D witness.

## Source correspondence

* `sec:slfs`, `eq:proximal`, `eq:damping`, `as:linear_model`, `thm:violation_descent1`
  (`main.tex:467-515`); `alg:slfs` (`algorithms/slfs.tex:1-28`); `alg:pdhg-fs`
  (`algorithms/pdhg.tex:1-32`); `lem:tech_1`–`lem:descent_ineq` (`appendix.tex:457-543`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix

/-! ### Canonical Euclidean Norm Bridge -/

section EuclidNormBridge

/-- Squared canonical Euclidean norm in `EuclideanSpace ℝ (Fin n)` equals the sum of squares. -/
theorem sq_euclid_norm_eq_sum {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- The $\ell_\infty$ norm on `Fin n → ℝ` is bounded above by the Euclidean $\ell_2$ norm
(`appendix.tex:536`). -/
theorem pi_norm_le_euclid_norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 x) i

end EuclidNormBridge

/-! ### Section III.F.2: Violation Functions, Proximal Subproblem, and Strong Convexity -/

section SlfsProximal

variable {m n : ℕ}

/-- Nonlinear violation $V(\mathbf{x}) = \|[\mathbf{g}(\mathbf{x}) - \mathbf{u}]_+ +
[\mathbf{l} - \mathbf{g}(\mathbf{x})]_+\|_\infty$ (`main.tex:469`). -/
def nonlinearViolation (g : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ‖ineqViolationVec (g x) l u‖

lemma nonlinearViolation_def (g : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (x : Fin n → ℝ) :
    nonlinearViolation g l u x = ‖ineqViolationVec (g x) l u‖ := by rfl

/-- Linearized violation $V^{\mathrm{lin}}(\mathbf{x}; \widehat{\mathbf{x}})$
(`main.tex:470-471`). -/
def linearizedViolation (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (x xHat : Fin n → ℝ) : ℝ :=
  ‖ineqViolationVec ((A xHat).mulVec x + b xHat) l u‖

lemma linearizedViolation_def (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (x xHat : Fin n → ℝ) :
    linearizedViolation A b l u x xHat =
      ‖ineqViolationVec ((A xHat).mulVec x + b xHat) l u‖ := by rfl

/-- Proximal objective $V^{\mathrm{lin}}(\mathbf{x}; \mathbf{x}_k) +
\frac{\eta}{2}\|\mathbf{x} - \mathbf{x}_k\|_2^2$ in Equation `(9)` (`eq:proximal`). -/
noncomputable def proximalObjective (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (η : ℝ) (xk x : Fin n → ℝ) : ℝ :=
  linearizedViolation A b l u x xk + (η / 2) * ‖WithLp.toLp 2 (x - xk)‖ ^ 2

lemma proximalObjective_def (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (η : ℝ) (xk x : Fin n → ℝ) :
    proximalObjective A b l u η xk x =
      linearizedViolation A b l u x xk + (η / 2) * ‖WithLp.toLp 2 (x - xk)‖ ^ 2 := by rfl

/-- Optimality predicate for the proximal subproblem `(9)` (`eq:proximal`). -/
def IsProximalSolution (F : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (η : ℝ) (xk xTilde : Fin n → ℝ) : Prop :=
  xTilde ∈ F ∧
    ∀ x ∈ F, proximalObjective A b l u η xk xTilde ≤ proximalObjective A b l u η xk x

lemma IsProximalSolution_iff (F : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ) (η : ℝ) (xk xTilde : Fin n → ℝ) :
    IsProximalSolution F A b l u η xk xTilde ↔
      xTilde ∈ F ∧
        ∀ x ∈ F, proximalObjective A b l u η xk xTilde ≤ proximalObjective A b l u η xk x :=
  Iff.rfl

/-- Damped update $\mathbf{x}_{k+1} = \mathbf{x}_k + \alpha_k (\tilde{\mathbf{x}}_{k+1} -
\mathbf{x}_k)$ (`eq:damping`, `(10)`). -/
def dampedUpdate (xk xTilde : Fin n → ℝ) (α : ℝ) : Fin n → ℝ := xk + α • (xTilde - xk)

lemma dampedUpdate_def (xk xTilde : Fin n → ℝ) (α : ℝ) :
    dampedUpdate xk xTilde α = xk + α • (xTilde - xk) := by rfl

lemma dampedUpdate_eq_convex_comb (xk xTilde : Fin n → ℝ) (α : ℝ) :
    dampedUpdate xk xTilde α = (1 - α) • xk + α • xTilde := by
  ext i; simp only [dampedUpdate_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

@[simp] lemma dampedUpdate_sub_self (xk xTilde : Fin n → ℝ) (α : ℝ) :
    dampedUpdate xk xTilde α - xk = α • (xTilde - xk) := by
  rw [dampedUpdate_def]; exact add_sub_cancel_left _ _

lemma dampedUpdate_mem_of_convex {F : Set (Fin n → ℝ)} (hF : Convex ℝ F)
    {xk xTilde : Fin n → ℝ} (hxk : xk ∈ F) (hxTilde : xTilde ∈ F)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : dampedUpdate xk xTilde α ∈ F := by
  rw [dampedUpdate_eq_convex_comb]
  exact hF hxk hxTilde (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)

section ProximalConvexity

variable (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
  (b : (Fin n → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ)

/-- Global convexity of $V^{\mathrm{lin}}(\cdot; \mathbf{x}_k)$ (`main.tex:483`). -/
theorem convexOn_linearizedViolation (xk : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ linearizedViolation A b l u x xk) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
  simp only [linearizedViolation_def, smul_eq_mul]
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg ha (norm_nonneg _))
    (mul_nonneg hb (norm_nonneg _)))]
  intro i
  have haff : ((A xk).mulVec (a • x + b' • y) + b xk) i =
      a * ((A xk).mulVec x + b xk) i + b' * ((A xk).mulVec y + b xk) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (A xk).mulVec x i + b' * (A xk).mulVec y i + b xk i
        = a * (A xk).mulVec x i + b' * (A xk).mulVec y i + (a + b') * b xk i := by rw [hab, one_mul]
      _ = _ := by ring
  set y0 := ((A xk).mulVec x + b xk) i; set y1 := ((A xk).mulVec y + b xk) i
  rw [Real.norm_of_nonneg (ineqViolationVec_nonneg _ l u i), ineqViolationVec_apply, haff,
    posPart_def, posPart_def]
  have hpos : ∀ p q : ℝ, max (a * p + b' * q) 0 ≤ a * max p 0 + b' * max q 0 := fun p q ↦
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hc1 : max (a * y0 + b' * y1 - u i) 0 ≤ a * max (y0 - u i) 0 + b' * max (y1 - u i) 0 := by
    rw [show a * y0 + b' * y1 - u i = a * (y0 - u i) + b' * (y1 - u i) by
      calc a * y0 + b' * y1 - u i = a * y0 + b' * y1 - (a + b') * u i := by rw [hab, one_mul]
        _ = _ := by ring]
    exact hpos _ _
  have hc2 : max (l i - (a * y0 + b' * y1)) 0 ≤
      a * max (l i - y0) 0 + b' * max (l i - y1) 0 := by
    rw [show l i - (a * y0 + b' * y1) = a * (l i - y0) + b' * (l i - y1) by
      calc l i - (a * y0 + b' * y1) = (a + b') * l i - (a * y0 + b' * y1) := by rw [hab, one_mul]
        _ = _ := by ring]
    exact hpos _ _
  have hle : ∀ z : Fin n → ℝ,
      max (((A xk).mulVec z + b xk) i - u i) 0 + max (l i - ((A xk).mulVec z + b xk) i) 0 ≤
        ‖ineqViolationVec ((A xk).mulVec z + b xk) l u‖ := fun z ↦ by
    have h := norm_le_pi_norm (ineqViolationVec ((A xk).mulVec z + b xk) l u) i
    rwa [Real.norm_of_nonneg (ineqViolationVec_nonneg _ l u i), ineqViolationVec_apply,
      posPart_def, posPart_def] at h
  linarith [mul_le_mul_of_nonneg_left (hle x) ha, mul_le_mul_of_nonneg_left (hle y) hb]

/-- Convexity of $V^{\mathrm{lin}}(\cdot; \mathbf{x}_k)$ along a damped segment
(`appendix.tex:514-516`). -/
theorem linearizedViolation_dampedUpdate_le (xk xTilde : Fin n → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    linearizedViolation A b l u (dampedUpdate xk xTilde α) xk ≤
      (1 - α) * linearizedViolation A b l u xk xk +
        α * linearizedViolation A b l u xTilde xk := by
  rw [dampedUpdate_eq_convex_comb]
  simpa [smul_eq_mul] using (convexOn_linearizedViolation A b l u xk).2
    (Set.mem_univ xk) (Set.mem_univ xTilde) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)

/-- The proximal objective `(9)` is $\eta$-strongly convex on `EuclideanSpace ℝ (Fin n)`
(`main.tex:483`). -/
theorem strongConvexOn_proximalObjective (η : ℝ) (xk : Fin n → ℝ) :
    StrongConvexOn Set.univ η
      (fun x : EuclideanSpace ℝ (Fin n) ↦ proximalObjective A b l u η xk (WithLp.ofLp x)) := by
  rw [strongConvexOn_iff_convex]
  have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      proximalObjective A b l u η xk (WithLp.ofLp x) - η / 2 * ‖x‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ linearizedViolation A b l u (WithLp.ofLp x) xk) +
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        -η * inner ℝ x (WithLp.toLp 2 xk) + η / 2 * ‖WithLp.toLp 2 xk‖ ^ 2) := by
    funext x; rw [Pi.add_apply, proximalObjective_def]
    have hsub : WithLp.toLp 2 (WithLp.ofLp x - xk) = x - WithLp.toLp 2 xk := by ext i; rfl
    rw [hsub, norm_sub_sq_real]; ring
  rw [hEq]
  refine ConvexOn.add ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
    ⟨convex_univ, fun x _ y _ a b' _ _ hab ↦ ?_⟩
  · dsimp only
    exact (convexOn_linearizedViolation A b l u xk).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    have hc : η / 2 * ‖WithLp.toLp 2 xk‖ ^ 2 = (a + b') * (η / 2 * ‖WithLp.toLp 2 xk‖ ^ 2) := by
      rw [hab, one_mul]
    linarith

/-- For $\eta > 0$, the proximal objective `(9)` is strictly convex (`main.tex:483`). -/
theorem strictConvexOn_proximalObjective {η : ℝ} (hη : 0 < η) (xk : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ proximalObjective A b l u η xk (WithLp.ofLp x)) :=
  (strongConvexOn_proximalObjective A b l u η xk).strictConvexOn hη

private lemma continuous_proximalObjective (η : ℝ) (xk : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ proximalObjective A b l u η xk x) := by
  have h1 : Continuous (fun x : Fin n → ℝ ↦ linearizedViolation A b l u x xk) := by
    have hvec : Continuous (fun x : Fin n → ℝ ↦ ineqViolationVec ((A xk).mulVec x + b xk) l u) :=
      continuous_pi fun i ↦ by
        simp only [ineqViolationVec_apply, posPart_def, Pi.add_apply, Matrix.mulVec, dotProduct]
        fun_prop
    simpa only [linearizedViolation_def] using hvec.norm
  have h2 : Continuous (fun x : Fin n → ℝ ↦ (η / 2) * ‖WithLp.toLp 2 (x - xk)‖ ^ 2) := by
    rw [show (fun x : Fin n → ℝ ↦ (η / 2) * ‖WithLp.toLp 2 (x - xk)‖ ^ 2) =
        fun x ↦ (η / 2) * ∑ i : Fin n, (x i - xk i) ^ 2 from
      funext fun x ↦ by rw [sq_euclid_norm_eq_sum]; rfl]
    fun_prop
  rw [show (fun x : Fin n → ℝ ↦ proximalObjective A b l u η xk x) =
      fun x ↦ linearizedViolation A b l u x xk + (η / 2) * ‖WithLp.toLp 2 (x - xk)‖ ^ 2 from
    funext fun x ↦ proximalObjective_def A b l u η xk x]
  fun_prop

/-- Existence and uniqueness of the proximal minimizer for Problem `(9)` (`main.tex:483`) over any
nonempty compact convex set $\mathcal{F}$ when $\eta > 0$. -/
theorem existsUnique_isProximalSolution {F : Set (Fin n → ℝ)} {η : ℝ} (xk : Fin n → ℝ)
    (hFne : F.Nonempty) (hFcomp : IsCompact F) (hFconv : Convex ℝ F) (hη : 0 < η) :
    ∃! xTilde : Fin n → ℝ, IsProximalSolution F A b l u η xk xTilde := by
  obtain ⟨xTilde, hxTildeF, hMin⟩ :=
    hFcomp.exists_isMinOn hFne (continuous_proximalObjective A b l u η xk).continuousOn
  refine ⟨xTilde, ⟨hxTildeF, fun x hx ↦ hMin hx⟩, fun y hy ↦ ?_⟩
  by_contra hne
  have huNe : WithLp.toLp 2 y ≠ WithLp.toLp 2 xTilde := fun h ↦ hne (congrArg WithLp.ofLp h)
  have hmidF : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xTilde ∈ F :=
    hFconv hy.1 hxTildeF (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_proximalObjective A b l u hη xk).2
    (Set.mem_univ (WithLp.toLp 2 y)) (Set.mem_univ (WithLp.toLp 2 xTilde))
    huNe (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmidEq : WithLp.ofLp ((1 / 2 : ℝ) • WithLp.toLp 2 y + (1 / 2 : ℝ) • WithLp.toLp 2 xTilde) =
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xTilde := rfl
  dsimp only at hlt; rw [hmidEq] at hlt; simp only [smul_eq_mul] at hlt
  have h1 : proximalObjective A b l u η xk y ≤
      proximalObjective A b l u η xk ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xTilde) := hy.2 _ hmidF
  have h2 : proximalObjective A b l u η xk xTilde ≤
      proximalObjective A b l u η xk ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xTilde) := hMin hmidF
  linarith

end ProximalConvexity

/-- Linear stacking map $(\mathbf{p}, \mathbf{q}) \mapsto [\mathbf{p}^\top, \mathbf{q}^\top]^\top$
into `Fin (N_c + N_c) → ℝ`. -/
def derPairToVec {N_c : ℕ} :
    ((Fin N_c → ℝ) × (Fin N_c → ℝ)) →ₗ[ℝ] (Fin (N_c + N_c) → ℝ) where
  toFun pq i := if h : (i : ℕ) < N_c then pq.1 ⟨i, h⟩ else pq.2 ⟨i - N_c, by omega⟩
  map_add' x y := by ext i; dsimp; split_ifs <;> rfl
  map_smul' c x := by ext i; dsimp; split_ifs <;> rfl

lemma derPairToVec_apply {N_c : ℕ} (pq : (Fin N_c → ℝ) × (Fin N_c → ℝ)) (i : Fin (N_c + N_c)) :
    derPairToVec pq i =
      if h : (i : ℕ) < N_c then pq.1 ⟨i, h⟩ else pq.2 ⟨i - N_c, by omega⟩ := by rfl

private lemma continuous_derPairToVec {N_c : ℕ} : Continuous (derPairToVec (N_c := N_c)) :=
  continuous_pi fun i ↦ by
    rw [show (fun pq ↦ derPairToVec (N_c := N_c) pq i) =
        fun pq ↦ if h : (i : ℕ) < N_c then pq.1 ⟨i, h⟩ else pq.2 ⟨i - N_c, by omega⟩ from
      funext fun pq ↦ derPairToVec_apply pq i]
    split_ifs <;> fun_prop

/-- Stacked DER feasible set $\mathcal{F} \subseteq \mathbb{R}^{2 N_c}$ (`main.tex:475`). -/
def stackedDerFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) : Set (Fin (N_c + N_c) → ℝ) :=
  derPairToVec '' derFeasibleSet B

theorem nonempty_stackedDerFeasibleSet {N_d N_c : ℕ} {B : DerBounds N_d N_c} (hB : B.WellPosed) :
    (stackedDerFeasibleSet B).Nonempty := (nonempty_derFeasibleSet hB).image derPairToVec

theorem isCompact_stackedDerFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    IsCompact (stackedDerFeasibleSet B) :=
  (isCompact_derFeasibleSet B).image continuous_derPairToVec

theorem convex_stackedDerFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    Convex ℝ (stackedDerFeasibleSet B) := (convex_derFeasibleSet B).linear_image derPairToVec

/-- Existence and uniqueness of the proximal minimizer on `stackedDerFeasibleSet B`
(`main.tex:483`) under well-posed DER bounds and $\eta > 0$. -/
theorem existsUnique_isProximalSolution_derFeasibleSet {N_d N_c : ℕ}
    {B : DerBounds N_d N_c} (hB : B.WellPosed)
    (A : (Fin (N_c + N_c) → ℝ) → Matrix (Fin m) (Fin (N_c + N_c)) ℝ)
    (b : (Fin (N_c + N_c) → ℝ) → (Fin m → ℝ)) (l u : Fin m → ℝ)
    {η : ℝ} (hη : 0 < η) (xk : Fin (N_c + N_c) → ℝ) :
    ∃! xTilde : Fin (N_c + N_c) → ℝ,
      IsProximalSolution (stackedDerFeasibleSet B) A b l u η xk xTilde :=
  existsUnique_isProximalSolution A b l u xk (nonempty_stackedDerFeasibleSet hB)
    (isCompact_stackedDerFeasibleSet B) (convex_stackedDerFeasibleSet B) hη

end SlfsProximal

/-! ### Algorithms 2 and 3 (`alg:slfs`, `alg:pdhg-fs`) -/

section Algorithms

variable {m n : ℕ}

/-- Optimal damping factor from Theorem 1 (`thm:violation_descent1`, `main.tex:507`):
$\alpha_k = \min\bigl(1, (\frac{c\eta}{2\delta})^{1/\nu}
\|\Delta \mathbf{x}_k\|_2^{(1-\nu)/\nu}\bigr)$. -/
noncomputable def slfsDampingFactor (c η δ ν : ℝ) (Δx : Fin n → ℝ) : ℝ :=
  min 1 (((c * η) / (2 * δ)) ^ (1 / ν) * ‖WithLp.toLp 2 Δx‖ ^ ((1 - ν) / ν))

lemma slfsDampingFactor_def (c η δ ν : ℝ) (Δx : Fin n → ℝ) :
    slfsDampingFactor c η δ ν Δx =
      min 1 (((c * η) / (2 * δ)) ^ (1 / ν) * ‖WithLp.toLp 2 Δx‖ ^ ((1 - ν) / ν)) := by rfl

lemma slfsDampingFactor_mem_Icc {c η δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (ν : ℝ) (Δx : Fin n → ℝ) :
    0 ≤ slfsDampingFactor c η δ ν Δx ∧ slfsDampingFactor c η δ ν Δx ≤ 1 := by
  rw [slfsDampingFactor_def]
  exact ⟨le_min zero_le_one (mul_nonneg
    (Real.rpow_nonneg (div_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hη)) (by linarith)) _)
    (Real.rpow_nonneg (norm_nonneg _) _)), min_le_left 1 _⟩

lemma slfsDampingFactor_pos_of_ne_zero {c η δ : ℝ} {Δx : Fin n → ℝ}
    (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ) (ν : ℝ) (hΔx : Δx ≠ 0) :
    0 < slfsDampingFactor c η δ ν Δx := by
  rw [slfsDampingFactor_def]
  exact lt_min zero_lt_one (mul_pos
    (Real.rpow_pos_of_pos (div_pos (mul_pos hc hη) (by linarith)) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr fun h ↦ hΔx (congrArg WithLp.ofLp h)) _))

section Pdhg

variable (clipMap : (Fin n → ℝ) → (Fin n → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)

/-- Single PDHG step from Algorithm 3 (`alg:pdhg-fs`, `algorithms/pdhg.tex:18-27`). -/
noncomputable def pdhgStep (lShift uShift : Fin m → ℝ) (xk : Fin n → ℝ)
    (τ σ η θ : ℝ) (xt xBar : Fin n → ℝ) (yt : Fin m → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) :=
  let yTilde := yt + σ • A.mulVec xBar
  let yNext := yTilde - σ • vecClip ((σ⁻¹) • yTilde) lShift uShift
  let xNext := clipMap (((1 + τ * η)⁻¹) • (xt - τ • Aᵀ.mulVec yNext + (τ * η) • xk))
  (xNext, xNext + θ • (xNext - xt), yNext)

lemma pdhgStep_def (lShift uShift : Fin m → ℝ) (xk : Fin n → ℝ) (τ σ η θ : ℝ)
    (xt xBar : Fin n → ℝ) (yt : Fin m → ℝ) :
    pdhgStep clipMap A lShift uShift xk τ σ η θ xt xBar yt =
      let yTilde := yt + σ • A.mulVec xBar
      let yNext := yTilde - σ • vecClip ((σ⁻¹) • yTilde) lShift uShift
      let xNext := clipMap (((1 + τ * η)⁻¹) • (xt - τ • Aᵀ.mulVec yNext + (τ * η) • xk))
      (xNext, xNext + θ • (xNext - xt), yNext) := by rfl

/-- `T`-step PDHG iteration of Algorithm 3 (`alg:pdhg-fs`, `algorithms/pdhg.tex:15-28`). -/
noncomputable def pdhgIterate (bk l u : Fin m → ℝ) (xk : Fin n → ℝ) (τ σ η θ : ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (clipMap xk, clipMap xk, 0)
  | T + 1 =>
    let st := pdhgIterate bk l u xk τ σ η θ T
    pdhgStep clipMap A (l - bk) (u - bk) xk τ σ η θ st.1 st.2.1 st.2.2

@[simp] lemma pdhgIterate_zero (bk l u : Fin m → ℝ) (xk : Fin n → ℝ) (τ σ η θ : ℝ) :
    pdhgIterate clipMap A bk l u xk τ σ η θ 0 = (clipMap xk, clipMap xk, 0) := by rfl

@[simp] lemma pdhgIterate_succ (bk l u : Fin m → ℝ) (xk : Fin n → ℝ) (τ σ η θ : ℝ) (T : ℕ) :
    pdhgIterate clipMap A bk l u xk τ σ η θ (T + 1) =
      let st := pdhgIterate clipMap A bk l u xk τ σ η θ T
      pdhgStep clipMap A (l - bk) (u - bk) xk τ σ η θ st.1 st.2.1 st.2.2 := by rfl

/-- Primal PDHG iterates lie in $\mathcal{F}$ whenever `clipMap` maps into $\mathcal{F}$. -/
theorem pdhgIterate_mem_of_clip {F : Set (Fin n → ℝ)} (hClip : ∀ z, clipMap z ∈ F)
    (bk l u : Fin m → ℝ) (xk : Fin n → ℝ) (τ σ η θ : ℝ) (T : ℕ) :
    (pdhgIterate clipMap A bk l u xk τ σ η θ T).1 ∈ F := by
  cases T with
  | zero => exact hClip xk
  | succ T => rw [pdhgIterate_succ, pdhgStep_def]; exact hClip _

end Pdhg

section SlfsIter

variable (proxOf : (Fin n → ℝ) → (Fin n → ℝ)) (c η δ ν : ℝ)

/-- Single outer SLFS update step from Algorithm 2 (`alg:slfs`, `algorithms/slfs.tex:18-19`). -/
noncomputable def slfsStep (xk : Fin n → ℝ) : Fin n → ℝ :=
  dampedUpdate xk (proxOf xk) (slfsDampingFactor c η δ ν (proxOf xk - xk))

lemma slfsStep_def (xk : Fin n → ℝ) :
    slfsStep proxOf c η δ ν xk =
      dampedUpdate xk (proxOf xk) (slfsDampingFactor c η δ ν (proxOf xk - xk)) := by rfl

/-- Multi-step SLFS iterate sequence $\mathbf{x}_k$ from Algorithm 2 (`alg:slfs`). -/
noncomputable def slfsIterate (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => slfsStep proxOf c η δ ν (slfsIterate x0 k)

@[simp] lemma slfsIterate_zero (x0 : Fin n → ℝ) : slfsIterate proxOf c η δ ν x0 0 = x0 := by rfl

@[simp] lemma slfsIterate_succ (x0 : Fin n → ℝ) (k : ℕ) :
    slfsIterate proxOf c η δ ν x0 (k + 1) =
      slfsStep proxOf c η δ ν (slfsIterate proxOf c η δ ν x0 k) := by rfl

end SlfsIter

/-- Under convexity of $\mathcal{F}$, every SLFS iterate remains in $\mathcal{F}$. -/
theorem slfsIterate_mem {F : Set (Fin n → ℝ)} {proxOf : (Fin n → ℝ) → (Fin n → ℝ)}
    {c η δ ν : ℝ} {x0 : Fin n → ℝ} (hF : Convex ℝ F) (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (hx0 : x0 ∈ F) (hProxMem : ∀ x ∈ F, proxOf x ∈ F) (k : ℕ) :
    slfsIterate proxOf c η δ ν x0 k ∈ F := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    set xk := slfsIterate proxOf c η δ ν x0 k
    rw [slfsIterate_succ, slfsStep_def]
    have hα := slfsDampingFactor_mem_Icc hc hη hδ ν (proxOf xk - xk)
    exact dampedUpdate_mem_of_convex hF ih (hProxMem xk ih) hα.1 hα.2

end Algorithms

/-! ### Section III.F.2 & Appendix F: Assumption 2, Lemmas 6–8, and Theorem 1 -/

section ViolationDescentProofs

variable {m n : ℕ}

/-- Domain-scoped Assumption 2 (`as:linear_model`, `main.tex:495-501`) on $\mathcal{D}$. -/
structure LinearModelAssumption (D : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (δ ν : ℝ) : Prop where
  /-- Positive Taylor error constant $\delta > 0$. -/
  delta_pos : 0 < δ
  /-- Hölder exponent $\nu > 0$. -/
  nu_pos : 0 < ν
  /-- Hölder exponent $\nu \le 1$. -/
  nu_le_one : ν ≤ 1
  /-- Linearization approximation bound in the $\ell_\infty$ norm on $\mathcal{D}$. -/
  approx_bound : ∀ xHat ∈ D, ∀ x ∈ D,
    ‖(A xHat).mulVec x + b xHat - g x‖ ≤ δ * ‖x - xHat‖ ^ (1 + ν)
  /-- Exact match at any linearization reference point $\widehat{\mathbf{x}} \in \mathcal{D}$. -/
  exact_at_ref : ∀ xHat ∈ D, (A xHat).mulVec xHat + b xHat = g xHat

private lemma scalar_violation_lipschitz {l u y y' : ℝ} (hlu : l ≤ u) :
    |(posPart (y - u) + posPart (l - y)) - (posPart (y' - u) + posPart (l - y'))| ≤ |y - y'| := by
  simp only [posPart_def, abs_le, max_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (y - y'), neg_le_abs (y - y')]

/-- **Lemma 6** (`lem:tech_1`, `appendix.tex:459-474`): $1$-Lipschitz continuity of $\phi$. -/
theorem lem_tech_1 {l u : Fin m → ℝ} (hlu : ∀ i : Fin m, l i ≤ u i) (y y' : Fin m → ℝ) :
    ‖ineqViolationVec y l u - ineqViolationVec y' l u‖ ≤ ‖y - y'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (y - y'))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ineqViolationVec_apply, ineqViolationVec_apply]
  exact le_trans (scalar_violation_lipschitz (hlu i))
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - y') i)

section DescentTheorems

variable {F D : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)}
  {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
  {l u : Fin m → ℝ} {δ ν : ℝ}

/-- Under Assumption 2, $V^{\mathrm{lin}}(\widehat{\mathbf{x}}; \widehat{\mathbf{x}}) =
V(\widehat{\mathbf{x}})$ (`appendix.tex:507`). -/
lemma LinearModelAssumption.linearizedViolation_self (hAs : LinearModelAssumption D g A b δ ν)
    (l u : Fin m → ℝ) {xHat : Fin n → ℝ} (hxHat : xHat ∈ D) :
    linearizedViolation A b l u xHat xHat = nonlinearViolation g l u xHat := by
  rw [linearizedViolation_def, nonlinearViolation_def, hAs.exact_at_ref xHat hxHat]

/-- **Lemma 7** (`lem:tech_2`, `appendix.tex:476-494`): linearization error bound between
$V(\mathbf{x}_{k+1})$ and $V^{\mathrm{lin}}(\mathbf{x}_{k+1}; \mathbf{x}_k)$. -/
theorem lem_tech_2 {αk : ℝ} (hAs : LinearModelAssumption D g A b δ ν)
    (hlu : ∀ i : Fin m, l i ≤ u i) (hα : 0 ≤ αk) {xk xTilde : Fin n → ℝ}
    (hxkD : xk ∈ D) (hxNextD : dampedUpdate xk xTilde αk ∈ D) :
    let xNext := dampedUpdate xk xTilde αk
    let Δx := xTilde - xk
    |nonlinearViolation g l u xNext - linearizedViolation A b l u xNext xk| ≤
      αk ^ (1 + ν) * δ * ‖Δx‖ ^ (1 + ν) := by
  intro xNext Δx
  have h1 := abs_norm_sub_norm_le (ineqViolationVec (g xNext) l u)
    (ineqViolationVec ((A xk).mulVec xNext + b xk) l u)
  have h2 := lem_tech_1 hlu (g xNext) ((A xk).mulVec xNext + b xk)
  have h3 : ‖g xNext - ((A xk).mulVec xNext + b xk)‖ =
      ‖(A xk).mulVec xNext + b xk - g xNext‖ := norm_sub_rev _ _
  have h4 := hAs.approx_bound xk hxkD xNext hxNextD
  have hnorm : ‖xNext - xk‖ ^ (1 + ν) = αk ^ (1 + ν) * ‖Δx‖ ^ (1 + ν) := by
    rw [dampedUpdate_sub_self xk xTilde αk, norm_smul, Real.norm_of_nonneg hα,
      Real.mul_rpow hα (norm_nonneg Δx)]
  rw [nonlinearViolation_def, linearizedViolation_def]
  calc |‖ineqViolationVec (g xNext) l u‖ - ‖ineqViolationVec ((A xk).mulVec xNext + b xk) l u‖|
      ≤ ‖(A xk).mulVec xNext + b xk - g xNext‖ := by linarith
    _ ≤ δ * ‖xNext - xk‖ ^ (1 + ν) := h4
    _ = αk ^ (1 + ν) * δ * ‖Δx‖ ^ (1 + ν) := by rw [hnorm]; ring

/-- **Lemma 8** (`lem:descent_ineq`, `appendix.tex:496-526`): one-step nonlinear descent bound. -/
theorem lem_descent_ineq {η αk : ℝ} {xk xTilde : Fin n → ℝ}
    (hAs : LinearModelAssumption D g A b δ ν) (hFconv : Convex ℝ F) (hFD : F ⊆ D)
    (hlu : ∀ i : Fin m, l i ≤ u i) (hxk : xk ∈ F)
    (hProx : IsProximalSolution F A b l u η xk xTilde) (hα0 : 0 ≤ αk) (hα1 : αk ≤ 1) :
    let xNext := dampedUpdate xk xTilde αk
    let Δx := xTilde - xk
    nonlinearViolation g l u xNext ≤
      nonlinearViolation g l u xk - αk * (η / 2) * ‖WithLp.toLp 2 Δx‖ ^ 2 +
        αk ^ (1 + ν) * δ * ‖Δx‖ ^ (1 + ν) := by
  intro xNext Δx
  have hxkD := hFD hxk
  have hxNextD := hFD (dampedUpdate_mem_of_convex hFconv hxk hProx.1 hα0 hα1)
  have hOpt := hProx.2 xk hxk
  rw [proximalObjective_def, proximalObjective_def, sub_self,
    hAs.linearizedViolation_self l u hxkD, show ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ = 0 by simp] at hOpt
  have hOpt' : linearizedViolation A b l u xTilde xk ≤
      nonlinearViolation g l u xk - (η / 2) * ‖WithLp.toLp 2 Δx‖ ^ 2 := by linarith
  have hConv := linearizedViolation_dampedUpdate_le A b l u xk xTilde hα0 hα1
  rw [hAs.linearizedViolation_self l u hxkD] at hConv
  have hmul := mul_le_mul_of_nonneg_left hOpt' hα0
  have hTech2 := (abs_le.mp (lem_tech_2 hAs hlu hα0 hxkD hxNextD)).2
  linarith

/-- **Theorem 1** (`thm:violation_descent1`, `main.tex:504-513`, `appendix.tex:530-542`):
monotonic violation descent of SLFS under domain-scoped Assumption 2. -/
theorem thm_violation_descent1 {η c : ℝ} {xk xTilde : Fin n → ℝ}
    (hAs : LinearModelAssumption D g A b δ ν) (hFconv : Convex ℝ F) (hFD : F ⊆ D)
    (hlu : ∀ i : Fin m, l i ≤ u i) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c < 1)
    (hxk : xk ∈ F) (hProx : IsProximalSolution F A b l u η xk xTilde) :
    let Δx := xTilde - xk
    let αk := slfsDampingFactor c η δ ν Δx
    let xNext := dampedUpdate xk xTilde αk
    nonlinearViolation g l u xNext ≤
      nonlinearViolation g l u xk - (1 - c) * αk * (η / 2) * ‖WithLp.toLp 2 Δx‖ ^ 2 := by
  intro Δx αk xNext
  have hα := slfsDampingFactor_mem_Icc hc0 hη hAs.delta_pos ν Δx
  by_cases hΔ : Δx = 0
  · have hxNext : xNext = xk := by
      dsimp only [xNext]; rw [dampedUpdate_def, show xTilde - xk = 0 from hΔ, smul_zero, add_zero]
    rw [hxNext, hΔ]; simp
  · have hL2pos : 0 < ‖WithLp.toLp 2 Δx‖ := norm_pos_iff.mpr fun h ↦ hΔ (congrArg WithLp.ofLp h)
    have hDesc := lem_descent_ineq hAs hFconv hFD hlu hxk hProx hα.1 hα.2
    have hInfLeL2 : ‖Δx‖ ^ (1 + ν) ≤ ‖WithLp.toLp 2 Δx‖ ^ (1 + ν) :=
      Real.rpow_le_rpow (norm_nonneg Δx) (pi_norm_le_euclid_norm Δx) (by linarith [hAs.nu_pos])
    have hα_nu : αk ^ ν ≤ ((c * η) / (2 * δ)) * ‖WithLp.toLp 2 Δx‖ ^ (1 - ν) := by
      have hpow := Real.rpow_le_rpow hα.1 (min_le_right 1 _) (le_of_lt hAs.nu_pos)
      have hratio : 0 ≤ (c * η) / (2 * δ) :=
        div_nonneg (mul_nonneg (le_of_lt hc0) (le_of_lt hη)) (by linarith [hAs.delta_pos])
      rwa [Real.mul_rpow (Real.rpow_nonneg hratio _) (Real.rpow_nonneg (le_of_lt hL2pos) _),
        ← Real.rpow_mul hratio, ← Real.rpow_mul (le_of_lt hL2pos),
        one_div_mul_cancel (ne_of_gt hAs.nu_pos),
        div_mul_cancel₀ _ (ne_of_gt hAs.nu_pos), Real.rpow_one] at hpow
    have hα_split : αk ^ (1 + ν) = αk * αk ^ ν := by
      rw [Real.rpow_add' hα.1 (by linarith [hAs.nu_pos]), Real.rpow_one]
    have hL2_prod : ‖WithLp.toLp 2 Δx‖ ^ (1 - ν) * ‖WithLp.toLp 2 Δx‖ ^ (1 + ν) =
        ‖WithLp.toLp 2 Δx‖ ^ 2 := by
      rw [← Real.rpow_add hL2pos, show (1 - ν) + (1 + ν) = (2 : ℝ) by ring, Real.rpow_two]
    have hRem : αk ^ (1 + ν) * δ * ‖Δx‖ ^ (1 + ν) ≤ c * αk * (η / 2) * ‖WithLp.toLp 2 Δx‖ ^ 2 := by
      calc αk ^ (1 + ν) * δ * ‖Δx‖ ^ (1 + ν)
          ≤ αk ^ (1 + ν) * δ * ‖WithLp.toLp 2 Δx‖ ^ (1 + ν) :=
            mul_le_mul_of_nonneg_left hInfLeL2
              (mul_nonneg (Real.rpow_nonneg hα.1 _) (le_of_lt hAs.delta_pos))
        _ = αk * δ * ‖WithLp.toLp 2 Δx‖ ^ (1 + ν) * αk ^ ν := by rw [hα_split]; ring
        _ ≤ αk * δ * ‖WithLp.toLp 2 Δx‖ ^ (1 + ν) *
              (((c * η) / (2 * δ)) * ‖WithLp.toLp 2 Δx‖ ^ (1 - ν)) :=
            mul_le_mul_of_nonneg_left hα_nu
              (mul_nonneg (mul_nonneg hα.1 (le_of_lt hAs.delta_pos))
                (Real.rpow_nonneg (le_of_lt hL2pos) _))
        _ = αk * (δ * ((c * η) / (2 * δ))) *
              (‖WithLp.toLp 2 Δx‖ ^ (1 - ν) * ‖WithLp.toLp 2 Δx‖ ^ (1 + ν)) := by ring
        _ = c * αk * (η / 2) * ‖WithLp.toLp 2 Δx‖ ^ 2 := by
            rw [show δ * ((c * η) / (2 * δ)) = c * (η / 2) by field_simp [ne_of_gt hAs.delta_pos],
              hL2_prod]; ring
    linarith [hc1]

/-- Strict decrease (`main.tex:514`): $\tilde{\mathbf{x}}_{k+1} \neq \mathbf{x}_k \implies
V(\mathbf{x}_{k+1}) < V(\mathbf{x}_k)$. -/
theorem violation_strict_descent_of_ne {η c : ℝ} {xk xTilde : Fin n → ℝ}
    (hAs : LinearModelAssumption D g A b δ ν) (hFconv : Convex ℝ F) (hFD : F ⊆ D)
    (hlu : ∀ i : Fin m, l i ≤ u i) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c < 1)
    (hxk : xk ∈ F) (hProx : IsProximalSolution F A b l u η xk xTilde) (hne : xTilde ≠ xk) :
    nonlinearViolation g l u (dampedUpdate xk xTilde (slfsDampingFactor c η δ ν (xTilde - xk))) <
      nonlinearViolation g l u xk := by
  have hΔ : xTilde - xk ≠ 0 := sub_ne_zero.mpr hne
  have hThm := thm_violation_descent1 hAs hFconv hFD hlu hη hc0 hc1 hxk hProx
  have hterm : 0 < (1 - c) * slfsDampingFactor c η δ ν (xTilde - xk) * (η / 2) *
      ‖WithLp.toLp 2 (xTilde - xk)‖ ^ 2 :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hc1)
      (slfsDampingFactor_pos_of_ne_zero hc0 hη hAs.delta_pos ν hΔ)) (half_pos hη))
      (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hΔ (congrArg WithLp.ofLp h)))
  linarith

/-- Multi-step monotonic violation descent for `slfsIterate` (Algorithm 2 + Theorem 1). -/
theorem thm_violation_descent_iter {η c : ℝ} {proxOf : (Fin n → ℝ) → (Fin n → ℝ)} {x0 : Fin n → ℝ}
    (hAs : LinearModelAssumption D g A b δ ν) (hFconv : Convex ℝ F) (hFD : F ⊆ D)
    (hlu : ∀ i : Fin m, l i ≤ u i) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c < 1)
    (hx0 : x0 ∈ F) (hProx : ∀ x ∈ F, IsProximalSolution F A b l u η x (proxOf x)) :
    (∀ k, nonlinearViolation g l u (slfsIterate proxOf c η δ ν x0 (k + 1)) ≤
      nonlinearViolation g l u (slfsIterate proxOf c η δ ν x0 k)) ∧
    (∀ k, nonlinearViolation g l u (slfsIterate proxOf c η δ ν x0 k) ≤
      nonlinearViolation g l u x0) := by
  have hmem : ∀ k, slfsIterate proxOf c η δ ν x0 k ∈ F :=
    slfsIterate_mem hFconv hc0 hη hAs.delta_pos hx0 fun x hx ↦ (hProx x hx).1
  have hstep : ∀ k, nonlinearViolation g l u (slfsIterate proxOf c η δ ν x0 (k + 1)) ≤
      nonlinearViolation g l u (slfsIterate proxOf c η δ ν x0 k) := fun k ↦ by
    set xk := slfsIterate proxOf c η δ ν x0 k
    have hDesc := thm_violation_descent1 hAs hFconv hFD hlu hη hc0 hc1 (hmem k) (hProx xk (hmem k))
    have hnn : 0 ≤ (1 - c) * slfsDampingFactor c η δ ν (proxOf xk - xk) * (η / 2) *
        ‖WithLp.toLp 2 (proxOf xk - xk)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hc1))
        (slfsDampingFactor_mem_Icc hc0 hη hAs.delta_pos ν _).1)
        (le_of_lt (half_pos hη))) (sq_nonneg _)
    rw [slfsIterate_succ, slfsStep_def]; linarith
  refine ⟨hstep, fun k ↦ ?_⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (hstep k) ih

end DescentTheorems

end ViolationDescentProofs

/-! ### Strengthened 2D Non-Vacuity Verification on the Genuine DER Disk -/

section NonVacuity

private lemma pi_norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
    rw [Fin.eq_zero i, Real.norm_eq_abs]) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0)

/-- Genuine 2D non-vacuity witness on the stacked DER feasible disk
$\mathcal{F} = \{(p, q) \in \mathbb{R}^2 : p^2 + q^2 \le 1\}$ (`stackedDerFeasibleSet`),
verifying compactness, convexity, domain-scoped Assumption 2 ($\delta = 2, \nu = 1$), uniqueness
of $\tilde{\mathbf{x}} = (1/2, 0) \neq \mathbf{x}_k = (1, 0)$, and strict descent. -/
theorem slfs_theorem1_nonvacuous :
    ∃ (F : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (A : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ) (b : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (l u : Fin 1 → ℝ) (xk xTilde : Fin 2 → ℝ),
      IsCompact F ∧ Convex ℝ F ∧ LinearModelAssumption F g A b 2 1 ∧ (∀ i, l i ≤ u i) ∧
      xk ∈ F ∧ IsProximalSolution F A b l u 4 xk xTilde ∧
      (∀ y, IsProximalSolution F A b l u 4 xk y → y = xTilde) ∧ xTilde ≠ xk ∧
      nonlinearViolation g l u
          (dampedUpdate xk xTilde (slfsDampingFactor (1 / 2) 4 2 1 (xTilde - xk))) <
        nonlinearViolation g l u xk := by
  let B : DerBounds 1 1 := ⟨fun _ ↦ 0, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1⟩
  have hB : B.WellPosed := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let F : Set (Fin 2 → ℝ) := stackedDerFeasibleSet B
  let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (x 0) ^ 2 + (x 1) ^ 2
  let A : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun xHat _ j ↦ 2 * xHat j
  let b := linearizedOffset g A
  let l : Fin 1 → ℝ := fun _ ↦ -1; let u : Fin 1 → ℝ := fun _ ↦ 0
  let xk : Fin 2 → ℝ := ![1, 0]; let xTilde : Fin 2 → ℝ := ![1 / 2, 0]
  have hdiskMem : ∀ x : Fin 2 → ℝ, (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 → x ∈ F := fun x hd ↦ by
    have h0 : |x 0| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (x 1)])
    have h1 : |x 1| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (x 0)])
    refine ⟨(fun _ ↦ x 0, fun _ ↦ x 1), (mem_derFeasibleSet_iff B _).mpr
      ⟨(DerActiveBoxLimit_iff ..).mpr fun _ ↦ abs_le.mp h0,
       (DerReactiveBoxLimit_iff ..).mpr fun _ ↦ abs_le.mp h1,
       (DerAvailLimit_iff ..).mpr fun j ↦ ?_,
       (DerApparentLimit_iff ..).mpr fun _ ↦ by simpa [B] using hd⟩,
      by ext i; fin_cases i <;> rw [derPairToVec_apply] <;> simp⟩
    rw [derUnitActivePower_def, show Finset.univ.filter (fun k : Fin 1 ↦ B.unitOf k = j) = {0} by
      ext k; simp [B, Fin.eq_zero j, Fin.eq_zero k], Finset.sum_singleton]
    exact (abs_le.mp h0).2
  have hxk : xk ∈ F := hdiskMem xk (by simp [xk])
  have hTildeF : xTilde ∈ F := hdiskMem xTilde (by simp [xTilde]; norm_num)
  have hAs : LinearModelAssumption F g A b 2 1 := by
    refine ⟨by norm_num, zero_lt_one, le_rfl, fun xHat _ x _ ↦ ?_,
      fun xHat _ ↦ mulVec_add_linearizedOffset g A xHat⟩
    rw [pi_norm_fin_one]
    have hval : ((A xHat).mulVec x + b xHat - g x) 0 =
        -((x 0 - xHat 0) ^ 2 + (x 1 - xHat 1) ^ 2) := by
      have hb0 := linearizedOffset_apply g A xHat 0
      simp only [Pi.sub_apply, Pi.add_apply, b, hb0, A, g, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; ring
    rw [hval, abs_neg, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    have hsq : ∀ j : Fin 2, (x j - xHat j) ^ 2 ≤ ‖x - xHat‖ ^ 2 := fun j ↦ by
      have h := norm_le_pi_norm (x - xHat) j; rw [Pi.sub_apply, Real.norm_eq_abs] at h
      nlinarith [sq_abs (x j - xHat j), abs_nonneg (x j - xHat j), norm_nonneg (x - xHat)]
    linarith [hsq 0, hsq 1]
  have hlu : ∀ i : Fin 1, l i ≤ u i := fun _ ↦ by norm_num [l, u]
  have hProx : IsProximalSolution F A b l u 4 xk xTilde := by
    refine ⟨hTildeF, fun x _ ↦ ?_⟩
    rw [proximalObjective_def, proximalObjective_def, sq_euclid_norm_eq_sum, sq_euclid_norm_eq_sum]
    have hlin : ∀ z : Fin 2 → ℝ, ((A xk).mulVec z + b xk) 0 = 2 * z 0 - 1 := fun z ↦ by
      have hb0 := linearizedOffset_apply g A xk 0
      simp only [Pi.add_apply, b, hb0, A, g, xk, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hL2 : ∀ z : Fin 2 → ℝ, ∑ i : Fin 2, ((z - xk) i) ^ 2 = (z 0 - 1) ^ 2 + (z 1) ^ 2 :=
      fun z ↦ by simp [Fin.sum_univ_two, xk]
    have hVt : linearizedViolation A b l u xTilde xk = 0 := by
      rw [linearizedViolation_def, pi_norm_fin_one, ineqViolationVec_apply, hlin xTilde,
        posPart_def, posPart_def]; simp [xTilde, l, u]
    have hVx : linearizedViolation A b l u x xk = max (2 * x 0 - 1) 0 + max (-2 * x 0) 0 := by
      rw [linearizedViolation_def, pi_norm_fin_one,
        abs_of_nonneg (ineqViolationVec_nonneg _ l u 0), ineqViolationVec_apply, hlin x,
        posPart_def, posPart_def]; simp only [l, u, sub_zero]; congr 2; ring
    rw [hL2 xTilde, hL2 x, hVt, hVx,
      show (xTilde 0 - 1) ^ 2 + (xTilde 1) ^ 2 = 1 / 4 by simp [xTilde]; norm_num]
    rcases le_total (1 / 2 : ℝ) (x 0) with hx0 | hx0
    · nlinarith [le_max_left (2 * x 0 - 1) 0, le_max_right (-2 * x 0) 0,
        sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1)]
    · nlinarith [le_max_right (2 * x 0 - 1) 0, le_max_right (-2 * x 0) 0, sq_nonneg (x 1)]
  have hUniq : ∀ y, IsProximalSolution F A b l u 4 xk y → y = xTilde := fun y hy ↦
    (existsUnique_isProximalSolution_derFeasibleSet hB A b l u (by norm_num) xk).unique hy hProx
  have hne : xTilde ≠ xk := fun h ↦ by have := congrFun h 0; simp [xTilde, xk] at this
  have hConv := convex_stackedDerFeasibleSet B
  exact ⟨F, g, A, b, l, u, xk, xTilde, isCompact_stackedDerFeasibleSet B, hConv, hAs, hlu, hxk,
    hProx, hUniq, hne, violation_strict_descent_of_ne hAs hConv Set.Subset.rfl hlu
      (by norm_num) (by norm_num) (by norm_num) hxk hProx hne⟩

end NonVacuity

end Papers.arxiv_2608_25095
