module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07076.Preliminaries

/-!
# Quadratic Abstract Proximal Operator and Duality Map

The `\Phi_{lsc}^\mathbb{R}`-duality map `J_\gamma`, quadratic abstract proximal operator
`\mathrm{prox}^{\mathrm{lsc}}_{\gamma f}`, and their variational characterizations on a real inner
product space `X`, formalizing Section 2.2 of Bednarczuk and Tran, *Primal-Dual algorithms for
Abstract convex functions with respect to quadratic functions* (`arXiv:2601.07076v1`, lines
292–421).

## Main declarations

* `Papers.arxiv_2601_07076.quadEnergy`, `Papers.arxiv_2601_07076.quadDualityMap`,
  `Papers.arxiv_2601_07076.quadDualityMapInv`,
  `Papers.arxiv_2601_07076.mem_quadDualityMap_of_eq`,
  `Papers.arxiv_2601_07076.mem_quadDualityMap_iff`,
  `Papers.arxiv_2601_07076.neg_half_inv_mem_quadDualityMap`,
  `Papers.arxiv_2601_07076.quadDualityMap_nonempty`.
* `Papers.arxiv_2601_07076.quadProximal`,
  `Papers.arxiv_2601_07076.mem_quadProximal_iff_inter_nonempty`.
* `Papers.arxiv_2601_07076.quadEval_duality_sub_eq`,
  `Papers.arxiv_2601_07076.isMinOn_mem_quadProximal`,
  `Papers.arxiv_2601_07076.mem_quadProximal_iff_exists_isMinOn`,
  `Papers.arxiv_2601_07076.le_of_mem_quadProximal`.
* `Papers.arxiv_2601_07076.mem_quadProximal_of_isMinOn`,
  `Papers.arxiv_2601_07076.mem_quadProximal_of_exists_isMinOn`,
  `Papers.arxiv_2601_07076.inter_nonempty_of_isQuadConvex`,
  `Papers.arxiv_2601_07076.mem_quadProximal_of_isQuadConvex`.
* `Papers.arxiv_2601_07076.quadProximal_sq_witness`: non-vacuity and sharpness witness on
  `fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)`.

## Source correspondence

Read against `main_v2.tex` (`\label{sec: prox operator}`,
lines 292–421):
* `\label{def: Jgamma duality map}` (297–308): `quadEnergy`, `quadDualityMap`, `quadDualityMapInv`,
  `mem_quadDualityMap_of_eq`, `mem_quadDualityMap_iff`, `neg_half_inv_mem_quadDualityMap`,
  `quadDualityMap_nonempty`.
* `\label{def: lsc prox}` (315–323) & `\label{rmk: prox form and lsc form}` (343–350):
  `quadProximal`, `mem_quadProximal_iff_inter_nonempty`.
* `\label{prop: lsc prox properties}` (330–342): `quadEval_duality_sub_eq`,
  `isMinOn_mem_quadProximal`, `mem_quadProximal_iff_exists_isMinOn`.
* `\label{prop: lsc prox with lsc convex}` (373–377): `mem_quadProximal_of_isMinOn`,
  `mem_quadProximal_of_exists_isMinOn`, `inter_nonempty_of_isQuadConvex`,
  `mem_quadProximal_of_isQuadConvex`.
* Non-vacuity and sharpness witness: `quadProximal_sq_witness`.

## Formalization Notes

None in the formalized statements of Section 2.2 (`arXiv:2601.07076v1`, lines 292–421); in fact,
`\label{prop: lsc prox properties}` and `\label{prop: lsc prox with lsc convex}` hold without
`IsQuadConvex f` or `dom f = dom \partial_{lsc}^\mathbb{R} f`. As a formalization note on the
printed proof of `\label{prop: lsc prox with lsc convex}` (lines 389–418), choosing an unshifted
minorant `\phi_z \le f` with `\phi_z(z) = f(z)` ignores additive constants, the infimal curvature
parameter `A(z)` need not be bounded above on `dom f`, and choosing `a \le a_0 - a_\phi` may
violate `2 * \gamma * a \ge -1`; taking `(-(2 * \gamma)⁻¹, 0) \in quadDualityMap \gamma x` yields
the operator inclusion directly.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2601_07076

/-! ### Quadratic energy and the `\Phi_{lsc}^\mathbb{R}`-duality map -/

section QuadEnergy

variable {X : Type*} [NormedAddCommGroup X]

/-- The scaled quadratic energy `g_\gamma(x) = (2 * \gamma)⁻¹ * ‖x‖ ^ 2` as an `EReal`-valued
functional. -/
def quadEnergy (γ : ℝ) (x : X) : EReal :=
  (((2 * γ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal)

theorem quadEnergy_def (γ : ℝ) :
    (quadEnergy (X := X) γ) = fun x ↦ (((2 * γ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem quadEnergy_apply (γ : ℝ) (x : X) :
    quadEnergy γ x = (((2 * γ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma ne_top_of_isMinOn_quad {f : X → EReal} {c : ℝ} {x₀ x : X} (hx₀ : f x₀ ≠ ⊤)
    (hmin : IsMinOn (fun z : X ↦ f z + ((c * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ x) :
    f x ≠ ⊤ := by
  have hle₀ := isMinOn_univ_iff.1 hmin x₀
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, EReal.coe_zero, add_zero] at hle₀
  exact fun hx ↦ by rw [hx, EReal.top_add_coe, top_le_iff] at hle₀; exact hx₀ hle₀

end QuadEnergy

section DualityMap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `\Phi_{lsc}^\mathbb{R}`-duality map `J_\gamma(x) = \partial_{lsc}^\mathbb{R} g_\gamma(x)`
mapping `x : X` to subsets of `WithLp 2 (ℝ × X)`. -/
def quadDualityMap (γ : ℝ) (x : X) : Set (WithLp 2 (ℝ × X)) :=
  quadSubdifferential (quadEnergy γ) x

theorem quadDualityMap_def (γ : ℝ) (x : X) :
    quadDualityMap γ x = quadSubdifferential (quadEnergy γ) x := rfl

@[simp, grind =]
theorem mem_quadDualityMap_iff_mem_quadSubdifferential {γ : ℝ} {x : X}
    {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadDualityMap γ x ↔ φ ∈ quadSubdifferential (quadEnergy γ) x := Iff.rfl

/-- Inverse of the `\Phi_{lsc}^\mathbb{R}`-duality map:
`J_\gamma⁻¹(\phi) = \{x \mid \phi \in J_\gamma(x)\}`. -/
def quadDualityMapInv (γ : ℝ) (φ : WithLp 2 (ℝ × X)) : Set X :=
  {x | φ ∈ quadDualityMap γ x}

theorem quadDualityMapInv_def (γ : ℝ) (φ : WithLp 2 (ℝ × X)) :
    quadDualityMapInv γ φ = {x | φ ∈ quadDualityMap γ x} := rfl

@[simp, grind =]
theorem mem_quadDualityMapInv_iff {γ : ℝ} {φ : WithLp 2 (ℝ × X)} {x : X} :
    x ∈ quadDualityMapInv γ φ ↔ φ ∈ quadDualityMap γ x := Iff.rfl

/-- Sufficient explicit membership criterion for `quadDualityMap γ x₀` when `0 < γ` (valid without
`[Nontrivial X]`). -/
theorem mem_quadDualityMap_of_eq {γ : ℝ} (hγ : 0 < γ) {x₀ : X} {φ : WithLp 2 (ℝ × X)}
    (hu : (WithLp.ofLp φ).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀)
    (ha : -1 ≤ 2 * γ * (WithLp.ofLp φ).1) :
    φ ∈ quadDualityMap γ x₀ := by
  rw [quadDualityMap_def, quadEnergy_def]
  exact mem_quadSubdifferential_half_inv_mul_norm_sq_of_eq hγ hu ha

/-- Explicit characterization of `quadDualityMap γ x₀` for `γ > 0` on any nontrivial real inner
product space. -/
theorem mem_quadDualityMap_iff [Nontrivial X] {γ : ℝ} (hγ : 0 < γ) (x₀ : X)
    (φ : WithLp 2 (ℝ × X)) :
    φ ∈ quadDualityMap γ x₀ ↔
      (WithLp.ofLp φ).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀ ∧
        -1 ≤ 2 * γ * (WithLp.ofLp φ).1 := by
  rw [quadDualityMap_def, quadEnergy_def]
  exact mem_quadSubdifferential_half_inv_mul_norm_sq_iff hγ x₀ φ

private lemma neg_half_inv_duality_rel {γ : ℝ} (hγ : 0 < γ) (x : X) :
    (WithLp.ofLp (WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X)))).2 =
      (γ⁻¹ + 2 * (WithLp.ofLp (WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X)))).1) • x := by
  dsimp only [WithLp.ofLp_toLp]
  rw [show γ⁻¹ + 2 * -(2 * γ)⁻¹ = 0 by field_simp [hγ.ne']; ring, zero_smul]

/-- The canonical boundary element `(-(2 * γ)⁻¹, 0)` belongs to `quadDualityMap γ x` for every
`γ > 0` and `x : X`. -/
theorem neg_half_inv_mem_quadDualityMap {γ : ℝ} (hγ : 0 < γ) (x : X) :
    WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X)) ∈ quadDualityMap γ x :=
  mem_quadDualityMap_of_eq hγ (neg_half_inv_duality_rel hγ x)
    (by dsimp only [WithLp.ofLp_toLp]; rw [show 2 * γ * -(2 * γ)⁻¹ = -1 by field_simp [hγ.ne']])

/-- For `γ > 0`, `quadDualityMap γ x₀` is always nonempty. -/
theorem quadDualityMap_nonempty {γ : ℝ} (hγ : 0 < γ) (x₀ : X) :
    (quadDualityMap γ x₀).Nonempty :=
  ⟨WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X)), neg_half_inv_mem_quadDualityMap hγ x₀⟩

end DualityMap

/-! ### Quadratic proximal operator and variational characterization -/

section ProximalOperator

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `\Phi_{lsc}^\mathbb{R}`-proximal operator
`\mathrm{prox}^{\mathrm{lsc}}_{\gamma f}(x_0) =`
`(J_\gamma + \partial_{lsc}^\mathbb{R} f)⁻¹ J_\gamma(x_0)`. -/
def quadProximal (f : X → EReal) (γ : ℝ) (x₀ : X) : Set X :=
  {x | ∃ φ₀ ∈ quadDualityMap γ x₀, ∃ φ ∈ quadDualityMap γ x, φ₀ - φ ∈ quadSubdifferential f x}

theorem quadProximal_def (f : X → EReal) (γ : ℝ) (x₀ : X) : quadProximal f γ x₀ =
    {x | ∃ φ₀ ∈ quadDualityMap γ x₀, ∃ φ ∈ quadDualityMap γ x,
      φ₀ - φ ∈ quadSubdifferential f x} := rfl

@[simp, grind =]
theorem mem_quadProximal_iff {f : X → EReal} {γ : ℝ} {x₀ x : X} :
    x ∈ quadProximal f γ x₀ ↔
      ∃ φ₀ ∈ quadDualityMap γ x₀, ∃ φ ∈ quadDualityMap γ x,
        φ₀ - φ ∈ quadSubdifferential f x := Iff.rfl

/-- Operator-intersection form of `quadProximal`: `x ∈ quadProximal f γ x₀` iff
`(quadDualityMap γ x₀ - quadDualityMap γ x) ∩ quadSubdifferential f x` is nonempty. -/
theorem mem_quadProximal_iff_inter_nonempty {f : X → EReal} {γ : ℝ} {x₀ x : X} :
    x ∈ quadProximal f γ x₀ ↔
      ((quadDualityMap γ x₀ - quadDualityMap γ x) ∩ quadSubdifferential f x).Nonempty := by
  simp only [mem_quadProximal_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_sub]
  constructor
  · rintro ⟨φ₀, hφ₀, φ, hφ, hsub⟩
    exact ⟨φ₀ - φ, ⟨φ₀, hφ₀, φ, hφ, rfl⟩, hsub⟩
  · rintro ⟨_, ⟨φ₀, hφ₀, φ, hφ, rfl⟩, hsub⟩
    exact ⟨φ₀, hφ₀, φ, hφ, hsub⟩

/-- Exact algebraic identity expressing `quadEval (φ₀ - φ) z - quadEval (φ₀ - φ) x` in terms of
squared distances to `x₀` and `x` when `φ₀` and `φ` satisfy the duality-map linear relation. -/
theorem quadEval_duality_sub_eq {γ : ℝ} {x₀ x z : X} {φ₀ φ : WithLp 2 (ℝ × X)}
    (hu₀ : (WithLp.ofLp φ₀).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ₀).1) • x₀)
    (hu : (WithLp.ofLp φ).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x) :
    quadEval (φ₀ - φ) z - quadEval (φ₀ - φ) x =
      ((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * (‖x - x₀‖ ^ 2 - ‖z - x₀‖ ^ 2) +
        ((2 * γ)⁻¹ + (WithLp.ofLp φ).1) * ‖z - x‖ ^ 2 := by
  have hinv : γ⁻¹ = 2 * (2 * γ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [quadEval_sub, quadEval_sub, quadEval_apply, quadEval_apply, quadEval_apply, quadEval_apply,
    hu₀, hu, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, norm_sub_sq_real x x₀, norm_sub_sq_real z x₀, norm_sub_sq_real z x,
    real_inner_comm x x₀, real_inner_comm z x₀, real_inner_comm z x,
    real_inner_self_eq_norm_sq x, hinv]
  ring

/-- Every global minimizer of a proper functional `f` is a fixed point of `quadProximal f γ`
for any `γ > 0`. -/
theorem isMinOn_mem_quadProximal {f : X → EReal} (hproper : TauCeti.IsProper f) {γ : ℝ}
    (hγ : 0 < γ) {x₀ : X} (hmin : IsMinOn f Set.univ x₀) :
    x₀ ∈ quadProximal f γ x₀ := by
  have hzero : (0 : WithLp 2 (ℝ × X)) ∈ quadSubdifferential f x₀ :=
    (zero_mem_quadSubdifferential_iff_isMinOn hproper x₀).2 hmin
  obtain ⟨φ₀, hφ₀⟩ := quadDualityMap_nonempty hγ x₀
  exact mem_quadProximal_iff.2 ⟨φ₀, hφ₀, φ₀, hφ₀, by simpa only [sub_self] using hzero⟩

private lemma one_add_two_mul_nonneg_iff_add_inv_nonneg {γ a : ℝ} (hγ : 0 < γ) :
    -1 ≤ 2 * γ * a ↔ 0 ≤ (2 * γ)⁻¹ + a := by
  have h2γ : 0 < 2 * γ := by positivity
  rw [show (2 * γ)⁻¹ + a = (1 + 2 * γ * a) / (2 * γ) by field_simp [hγ.ne']]
  exact ⟨fun ha ↦ div_nonneg (by linarith) h2γ.le, fun h ↦ by
    linarith [(div_nonneg_iff.1 h).elim (·.1) (fun hle ↦ by linarith)]⟩

private lemma quadEval_duality_sub_neg_half_inv {γ a₀ : ℝ} (hγ : 0 < γ) (x₀ x z : X) :
    quadEval (WithLp.toLp 2 (a₀, (γ⁻¹ + 2 * a₀) • x₀) -
        WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X))) z -
      quadEval (WithLp.toLp 2 (a₀, (γ⁻¹ + 2 * a₀) • x₀) -
        WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X))) x =
      ((2 * γ)⁻¹ + a₀) * (‖x - x₀‖ ^ 2 - ‖z - x₀‖ ^ 2) := by
  rw [quadEval_duality_sub_eq (γ := γ) (x₀ := x₀) (x := x) rfl (neg_half_inv_duality_rel hγ x)]
  simp only [add_neg_cancel, zero_mul, add_zero]

/-- Explicit sufficiency criterion for `x ∈ quadProximal f γ x₀`: for proper `f`, `γ > 0`, and
`f x₀ ≠ ⊤`, global minimality of `f z + ((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2` at `x` with
`-1 ≤ 2 * γ * a₀` implies `x ∈ quadProximal f γ x₀`. -/
theorem mem_quadProximal_of_isMinOn {f : X → EReal} (hproper : TauCeti.IsProper f) {γ : ℝ}
    (hγ : 0 < γ) {x₀ x : X} (hx₀ : f x₀ ≠ ⊤) {a₀ : ℝ} (ha₀ : -1 ≤ 2 * γ * a₀)
    (hmin : IsMinOn (fun z : X ↦ f z + ((((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2 : ℝ) : EReal))
      Set.univ x) :
    x ∈ quadProximal f γ x₀ := by
  let φ₀ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (a₀, (γ⁻¹ + 2 * a₀) • x₀)
  let φ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X))
  have hφ₀ : φ₀ ∈ quadDualityMap γ x₀ := mem_quadDualityMap_of_eq hγ rfl ha₀
  have hφ : φ ∈ quadDualityMap γ x := neg_half_inv_mem_quadDualityMap hγ x
  have hx_bot : f x ≠ ⊥ := hproper.ne_bot x
  have hx_top : f x ≠ ⊤ := ne_top_of_isMinOn_quad hx₀ hmin
  refine mem_quadProximal_iff.2 ⟨φ₀, hφ₀, φ, hφ,
    mem_quadSubdifferential_iff.2 ⟨hx_bot, hx_top, fun z ↦ ?_⟩⟩
  rw [quadEval_duality_sub_neg_half_inv hγ x₀ x z]
  rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
  · rw [hz_top]; exact le_top
  · have hle := isMinOn_univ_iff.1 hmin z
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top (hproper.ne_bot z),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top (hproper.ne_bot z),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Variational sufficiency for `quadProximal`: for proper `f`, `γ > 0`, and `f x₀ ≠ ⊤`, existence
of `a₀` with `-1 ≤ 2 * γ * a₀` making `x` minimize `f z + ((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2`
implies `x ∈ quadProximal f γ x₀`. -/
theorem mem_quadProximal_of_exists_isMinOn {f : X → EReal} (hproper : TauCeti.IsProper f) {γ : ℝ}
    (hγ : 0 < γ) {x₀ x : X} (hx₀ : f x₀ ≠ ⊤)
    (hmin : ∃ a₀ : ℝ, -1 ≤ 2 * γ * a₀ ∧
      IsMinOn (fun z : X ↦ f z + ((((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ x) :
    x ∈ quadProximal f γ x₀ :=
  let ⟨_, ha₀, hx_min⟩ := hmin
  mem_quadProximal_of_isMinOn hproper hγ hx₀ ha₀ hx_min

/-- Variational equivalence for `quadProximal`: for proper `f`, `γ > 0`, and `f x₀ ≠ ⊤`,
`x ∈ quadProximal f γ x₀` iff there exists `a₀` with `-1 ≤ 2 * γ * a₀` such that `x` minimizes
`z ↦ f z + ((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2` globally on `X`. -/
theorem mem_quadProximal_iff_exists_isMinOn {f : X → EReal} (hproper : TauCeti.IsProper f)
    {γ : ℝ} (hγ : 0 < γ) {x₀ x : X} (hx₀ : f x₀ ≠ ⊤) :
    x ∈ quadProximal f γ x₀ ↔ ∃ a₀ : ℝ, -1 ≤ 2 * γ * a₀ ∧
      IsMinOn (fun z : X ↦ f z + ((((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2 : ℝ) : EReal))
        Set.univ x := by
  refine ⟨fun hx ↦ ?_, mem_quadProximal_of_exists_isMinOn hproper hγ hx₀⟩
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine ⟨0, by norm_num, isMinOn_univ_iff.2 fun z ↦ ?_⟩
    rw [Subsingleton.elim z x]
  · obtain ⟨φ₀, hφ₀, φ, hφ, hsubdiff⟩ := mem_quadProximal_iff.1 hx
    obtain ⟨hu₀, ha₀⟩ := (mem_quadDualityMap_iff hγ x₀ φ₀).1 hφ₀
    obtain ⟨hu, ha⟩ := (mem_quadDualityMap_iff hγ x φ).1 hφ
    refine ⟨(WithLp.ofLp φ₀).1, ha₀, isMinOn_univ_iff.2 fun z ↦ ?_⟩
    have hcoeff : 0 ≤ (2 * γ)⁻¹ + (WithLp.ofLp φ).1 :=
      (one_add_two_mul_nonneg_iff_add_inv_nonneg hγ).1 ha
    have hquad : ((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * (‖x - x₀‖ ^ 2 - ‖z - x₀‖ ^ 2) ≤
        quadEval (φ₀ - φ) z - quadEval (φ₀ - φ) x := by
      rw [quadEval_duality_sub_eq hu₀ hu]
      linarith [mul_nonneg hcoeff (sq_nonneg ‖z - x‖)]
    have hsub_le := (mem_quadSubdifferential_iff.1 hsubdiff).2.2 z
    have h1 : f x + ((((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) *
        (‖x - x₀‖ ^ 2 - ‖z - x₀‖ ^ 2) : ℝ) : EReal) ≤ f z :=
      le_trans (add_le_add_right (EReal.coe_le_coe_iff.2 hquad) (f x)) hsub_le
    have h2 := add_le_add_left h1 ((((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * ‖z - x₀‖ ^ 2 : ℝ) : EReal)
    rw [add_assoc, ← EReal.coe_add] at h2
    simpa only [show ((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * (‖x - x₀‖ ^ 2 - ‖z - x₀‖ ^ 2) +
        ((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * ‖z - x₀‖ ^ 2 =
        ((2 * γ)⁻¹ + (WithLp.ofLp φ₀).1) * ‖x - x₀‖ ^ 2 by ring] using h2

/-- For proper `f` and `γ > 0`, any proximal point `x ∈ quadProximal f γ x₀` satisfies
`f x ≤ f x₀`. -/
theorem le_of_mem_quadProximal {f : X → EReal} (hproper : TauCeti.IsProper f) {γ : ℝ}
    (hγ : 0 < γ) {x₀ x : X} (hx : x ∈ quadProximal f γ x₀) : f x ≤ f x₀ := by
  rcases eq_or_ne (f x₀) ⊤ with hx₀ | hx₀
  · rw [hx₀]; exact le_top
  obtain ⟨a₀, ha₀, hmin⟩ := (mem_quadProximal_iff_exists_isMinOn hproper hγ hx₀).1 hx
  have hle := isMinOn_univ_iff.1 hmin x₀
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, EReal.coe_zero, add_zero] at hle
  have hnonneg : 0 ≤ ((2 * γ)⁻¹ + a₀) * ‖x - x₀‖ ^ 2 :=
    mul_nonneg ((one_add_two_mul_nonneg_iff_add_inv_nonneg hγ).1 ha₀) (sq_nonneg _)
  have hfx : f x ≤ f x + ((((2 * γ)⁻¹ + a₀) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) := by
    have h := add_le_add_right (EReal.coe_le_coe_iff.2 hnonneg) (f x)
    rwa [EReal.coe_zero, add_zero] at h
  exact hfx.trans hle

/-- For proper `IsQuadConvex` `f` with nonempty quadratic subdifferential on `{y | f y ≠ ⊤}`,
`γ > 0`, and `f x₀ ≠ ⊤`, quadratic-penalized minimization yields the operator intersection
`((quadDualityMap γ x₀ - quadDualityMap γ x) ∩ quadSubdifferential f x).Nonempty`. -/
theorem inter_nonempty_of_isQuadConvex {f : X → EReal} (hproper : TauCeti.IsProper f)
    (hqc : IsQuadConvex f)
    (hdom : ∀ y : X, f y ≠ ⊤ → (quadSubdifferential f y).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {x₀ x : X} (hx₀ : f x₀ ≠ ⊤)
    (hmin : ∃ a₀ : ℝ, -1 ≤ 2 * γ * a₀ ∧
      IsMinOn (fun z : X ↦ f z + ((((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ x) :
    ((quadDualityMap γ x₀ - quadDualityMap γ x) ∩ quadSubdifferential f x).Nonempty := by
  obtain ⟨a₀, ha₀, hx_min⟩ := hmin
  let φ₀ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (a₀, (γ⁻¹ + 2 * a₀) • x₀)
  let φ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (-(2 * γ)⁻¹, (0 : X))
  have hφ₀ : φ₀ ∈ quadDualityMap γ x₀ := mem_quadDualityMap_of_eq hγ rfl ha₀
  have hφ : φ ∈ quadDualityMap γ x := neg_half_inv_mem_quadDualityMap hγ x
  have hx_top : f x ≠ ⊤ := ne_top_of_isMinOn_quad hx₀ hx_min
  obtain ⟨_, hψ⟩ := hdom x hx_top
  have hx_bot : f x ≠ ⊥ := hψ.1
  set r : ℝ := (f x).toReal
  have hr : f x = (r : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hconj_le : quadConjugate f (φ₀ - φ) ≤ ((quadEval (φ₀ - φ) x - r : ℝ) : EReal) := by
    refine quadConjugate_le fun z ↦ ?_
    rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
    · rw [hz_top, EReal.sub_top]; exact bot_le
    · have hz_bot : f z ≠ ⊥ := hproper.ne_bot z
      have heval := quadEval_duality_sub_neg_half_inv (a₀ := a₀) hγ x₀ x z
      have hle := isMinOn_univ_iff.1 hx_min z
      rw [hr, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hconj_eq : quadConjugate f (φ₀ - φ) = ((quadEval (φ₀ - φ) x - r : ℝ) : EReal) := by
    refine le_antisymm hconj_le ?_
    simpa only [hr, EReal.coe_sub] using sub_le_quadConjugate f x (φ₀ - φ)
  have hprimal : x ∈ primalSubdifferential (quadConjugate f) (φ₀ - φ) := by
    refine mem_primalSubdifferential_iff.2 ⟨by rw [hconj_eq]; exact EReal.coe_ne_bot _,
      by rw [hconj_eq]; exact EReal.coe_ne_top _, fun ψ' ↦ ?_⟩
    rw [hconj_eq, ← EReal.coe_add]
    have heq : ((((quadEval (φ₀ - φ) x - r) +
        (quadEval ψ' x - quadEval (φ₀ - φ) x) : ℝ) : EReal)) =
        (quadEval ψ' x : EReal) - f x := by
      rw [hr, ← EReal.coe_sub]; congr 1; ring
    rw [heq]
    exact sub_le_quadConjugate f x ψ'
  exact ⟨φ₀ - φ, ⟨φ₀, hφ₀, φ, hφ, rfl⟩,
    (mem_quadSubdifferential_iff_mem_primalSubdifferential hqc).2 hprimal⟩

/-- Membership form of `inter_nonempty_of_isQuadConvex` for proper `IsQuadConvex` `f` with nonempty
quadratic subdifferential on `{y | f y ≠ ⊤}`, `γ > 0`, and `f x₀ ≠ ⊤`. -/
theorem mem_quadProximal_of_isQuadConvex {f : X → EReal} (hproper : TauCeti.IsProper f)
    (hqc : IsQuadConvex f)
    (hdom : ∀ y : X, f y ≠ ⊤ → (quadSubdifferential f y).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {x₀ x : X} (hx₀ : f x₀ ≠ ⊤)
    (hmin : ∃ a₀ : ℝ, -1 ≤ 2 * γ * a₀ ∧
      IsMinOn (fun z : X ↦ f z + ((((2 * γ)⁻¹ + a₀) * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ x) :
    x ∈ quadProximal f γ x₀ :=
  mem_quadProximal_iff_inter_nonempty.2
    (inter_nonempty_of_isQuadConvex hproper hqc hdom hγ hx₀ hmin)

end ProximalOperator

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on `f(x) = x ^ 2` over `ℝ`: all hypotheses of
the proximal characterization theorems hold jointly, `0` is a proximal fixed point at `0`,
`1 ∈ quadProximal f 1 3`, the operator intersection at `(3, 1)` is nonempty, and
`4 ∉ quadProximal f 1 3`. -/
theorem quadProximal_sq_witness :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    TauCeti.IsProper f ∧ IsQuadConvex f ∧
      (∀ y : ℝ, f y ≠ ⊤ → (quadSubdifferential f y).Nonempty) ∧
      (0 : ℝ) ∈ quadProximal f 1 0 ∧ (1 : ℝ) ∈ quadProximal f 1 3 ∧
      ((quadDualityMap 1 (3 : ℝ) - quadDualityMap 1 (1 : ℝ)) ∩ quadSubdifferential f 1).Nonempty ∧
      (4 : ℝ) ∉ quadProximal f 1 3 := by
  intro f
  have hf_eq : f = fun x : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [f, Real.norm_eq_abs, sq_abs]
  have hproper : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hqc : IsQuadConvex f := by rw [hf_eq]; exact isQuadConvex_norm_sq
  have hdom : ∀ y : ℝ, f y ≠ ⊤ → (quadSubdifferential f y).Nonempty := fun y _ ↦
    ⟨WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)), mem_quadSubdifferential_iff.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ by
        simp only [f, quadEval_toLp, neg_neg, one_mul, Real.norm_eq_abs, sq_abs,
          RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith⟩⟩
  have h0 : (0 : ℝ) ∈ quadProximal f 1 0 :=
    isMinOn_mem_quadProximal hproper one_pos (x₀ := (0 : ℝ))
      (isMinOn_univ_iff.2 fun z ↦ by
        dsimp only [f]; rw [EReal.coe_le_coe_iff, zero_pow two_ne_zero]; exact sq_nonneg z)
  have hmin1 : IsMinOn (fun z : ℝ ↦ f z + ((((2 * (1 : ℝ))⁻¹ + 0) * ‖z - 3‖ ^ 2 : ℝ) : EReal))
      Set.univ (1 : ℝ) := isMinOn_univ_iff.2 fun z ↦ by
    dsimp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (z - 1)]
  have h1 : (1 : ℝ) ∈ quadProximal f 1 3 :=
    mem_quadProximal_of_isQuadConvex hproper hqc hdom one_pos (EReal.coe_ne_top _)
      ⟨0, by norm_num, hmin1⟩
  have hinter : ((quadDualityMap 1 (3 : ℝ) - quadDualityMap 1 (1 : ℝ)) ∩
      quadSubdifferential f 1).Nonempty := mem_quadProximal_iff_inter_nonempty.1 h1
  have h4 : (4 : ℝ) ∉ quadProximal f 1 3 := fun hmem ↦ by
    have hle := le_of_mem_quadProximal hproper one_pos hmem
    simp only [f, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  exact ⟨hproper, hqc, hdom, h0, h1, hinter, h4⟩

end Witnesses

end Papers.arxiv_2601_07076

end
