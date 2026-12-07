module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.Algebra.MvPolynomial
public import Papers.arxiv_2603_15532.NewtonSliding

/-!
# Effective Estimation for the Separation Łojasiewicz Exponent

Formalizes Section 1 (Equation (1) and the separation Łojasiewicz exponent $\mathscr{L}(A, B)$)
and Section 4 (`\label{section4}`) preliminaries of Phi-Dung Hoang and Hong-Duc Nguyen, *On the
separation Łojasiewicz exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Separation Łojasiewicz inequality and exponent**: `HasSeparationLojasiewiczBound`
   (Equation (1), `\label{separation-inequality}`), the canonical separation Łojasiewicz exponent
   `separationLojasiewiczExp` ($\mathscr{L}(A, B)$, lines 104–105) with infimum characterization
   lemmas, `HasClassicalLojasiewiczBound`, monotonicity in the exponent, and the zero-locus
   identity $V_{f^2 + g^2} = V_f \cap V_g$ (`zeroLocus2D_sum_sq_eq_inter`).
2. **Bivariate polynomial zero loci and local Lipschitz bounds**: `polyEval2D`, closedness of
   algebraic curves $V_f \subseteq \mathbb{R}^2$, nearest-point attainment in $V_f$ via properness
   of the Euclidean plane (`exists_nearest_mem_zeroLocus2D_polyEval2D`), and local Lipschitz
   bounds on closed Euclidean balls (`exists_bound_and_lipschitz_polyEval2D_closedBall`).
3. **Subset case and Kurdyka–Spodzieja reduction**:
   - `effective_separation_of_subset`: when $(0, 0) \in V_f \subseteq V_g$ and $1 \le d$,
     $V_f$ and $V_g$ satisfy the separation Łojasiewicz inequality with exponent
     $\frac{(2d - 1)^2 + 1}{2}$.
   - `effective_separation_of_classical_bound`: Kurdyka–Spodzieja reduction from a classical
     Łojasiewicz inequality on $F = f^2 + g^2$ with exponent $(2d - 1)^2 + 1$ to the separation
     Łojasiewicz inequality for $V_f$ and $V_g$ with exponent $\frac{(2d - 1)^2 + 1}{2}$.
   - The full unconditional Theorem 4.1 (`\label{effective-separation}`) for arbitrary polynomials
     $f, g$ of degree at most $d$ is proved under standard Lean axioms in
     `EffectiveSeparationBound.lean` via `PolyShear.lean` and `ResultantOrderBounds.lean`.
4. **Unconditional polynomial instantiations**: `effective_separation_linear_axes`
   ($f(x, y) = x$, $g(x, y) = y$, $d = 1$) and `effective_separation_parabola_line`
   ($f(x, y) = y - x^2$, $g(x, y) = y$, $d = 2$).

## Main declarations

* `Papers.«arxiv-2603.15532».HasSeparationLojasiewiczBound`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp_eq_of_iff`
* `Papers.«arxiv-2603.15532».HasClassicalLojasiewiczBound`
* `Papers.«arxiv-2603.15532».polyEval2D`
* `Papers.«arxiv-2603.15532».zeroLocus2D_sum_sq_eq_inter`
* `Papers.«arxiv-2603.15532».effective_separation_of_subset`
* `Papers.«arxiv-2603.15532».effective_separation_of_classical_bound`
* `Papers.«arxiv-2603.15532».eq_zero_of_totalDegree_le_zero`
* `Papers.«arxiv-2603.15532».effective_separation_linear_axes`
* `Papers.«arxiv-2603.15532».effective_separation_parabola_line`

## Source correspondence

* `Separation_Loj_8.tex`, Section 1 (lines 97–105) and Section 4
  (`\label{section4}`, lines 410–447):
  - Eq. `\label{separation-inequality}` (lines 99–103): `HasSeparationLojasiewiczBound`.
  - Separation Łojasiewicz exponent $\mathscr{L}(A, B)$ (lines 104–105):
    `separationLojasiewiczExp`, `bddBelow_hasSeparationLojasiewiczBound`,
    `separationLojasiewiczExp_le_of_bound`, `le_separationLojasiewiczExp_of_forall_bound`,
    `separationLojasiewiczExp_eq_of_iff`.
  - Classical Łojasiewicz inequality for $F = f^2 + g^2$ and Eq. `\label{sim of d and g}`:
    `HasClassicalLojasiewiczBound`, `zeroLocus2D_sum_sq_eq_inter`,
    `exists_abs_polyEval2D_le_mul_setDist`.
  - Section 4 subset case and reduction: `effective_separation_of_subset`,
    `effective_separation_of_classical_bound`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_15532

/-! ### 1. Separation Łojasiewicz Bound, Exponent, and Classical Bound -/

/-- Two planar sets $A, B \subseteq \mathbb{R}^2$ satisfy the *separation Łojasiewicz inequality*
with exponent $\beta \ge 1$ at $(0, 0)$ if there exist $C > 0$ and $r > 0$ such that
$C \, d(p, A \cap B)^\beta \le d(p, A) + d(p, B)$ whenever $\|p\| \le r$. -/
def HasSeparationLojasiewiczBound (A B : Set (ℝ × ℝ)) (β : ℝ) : Prop :=
  1 ≤ β ∧ ∃ C > 0, ∃ r > 0, ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r →
    C * setDist p (A ∩ B) ^ β ≤ setDist p A + setDist p B

/-- Defining characterization of `HasSeparationLojasiewiczBound`. -/
theorem hasSeparationLojasiewiczBound_def (A B : Set (ℝ × ℝ)) (β : ℝ) :
    HasSeparationLojasiewiczBound A B β ↔
      1 ≤ β ∧ ∃ C > 0, ∃ r > 0, ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r →
        C * setDist p (A ∩ B) ^ β ≤ setDist p A + setDist p B :=
  Iff.rfl

/-- The *separation Łojasiewicz exponent* $\mathscr{L}(A, B)$ of two planar sets
$A, B \subseteq \mathbb{R}^2$ at $(0, 0)$, defined as the infimum of all exponents $\beta \ge 1$
satisfying `HasSeparationLojasiewiczBound A B β`. -/
noncomputable def separationLojasiewiczExp (A B : Set (ℝ × ℝ)) : ℝ :=
  sInf {β : ℝ | HasSeparationLojasiewiczBound A B β}

/-- Defining equation for `separationLojasiewiczExp`. -/
theorem separationLojasiewiczExp_def (A B : Set (ℝ × ℝ)) :
    separationLojasiewiczExp A B = sInf {β : ℝ | HasSeparationLojasiewiczBound A B β} :=
  rfl

/-- The set of valid separation Łojasiewicz exponents of `A` and `B` is bounded below by `1`. -/
theorem bddBelow_hasSeparationLojasiewiczBound (A B : Set (ℝ × ℝ)) :
    BddBelow {β : ℝ | HasSeparationLojasiewiczBound A B β} :=
  ⟨1, fun _ hβ ↦ hβ.1⟩

/-- Every valid separation Łojasiewicz exponent bounds `separationLojasiewiczExp A B` above. -/
theorem separationLojasiewiczExp_le_of_bound {A B : Set (ℝ × ℝ)} {β : ℝ}
    (h : HasSeparationLojasiewiczBound A B β) :
    separationLojasiewiczExp A B ≤ β :=
  csInf_le (bddBelow_hasSeparationLojasiewiczBound A B) h

/-- Lower bound criterion for `separationLojasiewiczExp A B` from a common lower bound on all valid
separation exponents. -/
theorem le_separationLojasiewiczExp_of_forall_bound {A B : Set (ℝ × ℝ)} {L : ℝ}
    (hex : ∃ β, HasSeparationLojasiewiczBound A B β)
    (hge : ∀ β, HasSeparationLojasiewiczBound A B β → L ≤ β) :
    L ≤ separationLojasiewiczExp A B :=
  le_csInf hex hge

/-- Exact characterization of `separationLojasiewiczExp A B` when valid exponents form `[L, ∞)`. -/
theorem separationLojasiewiczExp_eq_of_iff {A B : Set (ℝ × ℝ)} {L : ℝ}
    (hiff : ∀ β : ℝ, HasSeparationLojasiewiczBound A B β ↔ L ≤ β) :
    separationLojasiewiczExp A B = L := by
  apply le_antisymm
  · exact separationLojasiewiczExp_le_of_bound ((hiff L).mpr le_rfl)
  · exact le_separationLojasiewiczExp_of_forall_bound ⟨L, (hiff L).mpr le_rfl⟩
      fun β hβ ↦ (hiff β).mp hβ

/-- A bivariate real function $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies the
*classical Łojasiewicz inequality* with exponent $\alpha$ near $(0, 0)$ if there exist $c > 0$ and
$r > 0$ such that $c \, d(p, V_F)^\alpha \le |F(p)|$ whenever $\|p\| \le r$. -/
def HasClassicalLojasiewiczBound (F : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ c > 0, ∃ r > 0, ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r →
    c * setDist p (zeroLocus2D F) ^ α ≤ |F p.1 p.2|

/-- Defining characterization of `HasClassicalLojasiewiczBound`. -/
theorem hasClassicalLojasiewiczBound_def (F : ℝ → ℝ → ℝ) (α : ℝ) :
    HasClassicalLojasiewiczBound F α ↔
      ∃ c > 0, ∃ r > 0, ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r →
        c * setDist p (zeroLocus2D F) ^ α ≤ |F p.1 p.2| :=
  Iff.rfl

private theorem mem_zeroLocus2D_iff (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ zeroLocus2D f ↔ f p.1 p.2 = 0 :=
  Iff.rfl

/-- The zero locus of $f^2 + g^2$ in $\mathbb{R}^2$ equals $V_f \cap V_g$. -/
@[simp]
theorem zeroLocus2D_sum_sq_eq_inter (f g : ℝ → ℝ → ℝ) :
    zeroLocus2D (fun x y ↦ f x y ^ 2 + g x y ^ 2) = zeroLocus2D f ∩ zeroLocus2D g := by
  ext p
  simp only [mem_zeroLocus2D_iff, mem_inter_iff]
  constructor
  · intro h
    have hf0 : f p.1 p.2 ^ 2 = 0 := by nlinarith [sq_nonneg (f p.1 p.2), sq_nonneg (g p.1 p.2)]
    have hg0 : g p.1 p.2 ^ 2 = 0 := by nlinarith [sq_nonneg (f p.1 p.2), sq_nonneg (g p.1 p.2)]
    exact ⟨sq_eq_zero_iff.mp hf0, sq_eq_zero_iff.mp hg0⟩
  · rintro ⟨hf, hg⟩
    simp [hf, hg]

/-! ### 2. Euclidean Plane Distance and Nearest-Point Helpers -/

private noncomputable def unEuclidPt (z : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (z 0, z 1)

private theorem euclidPt_apply_zero (p : ℝ × ℝ) : euclidPt p 0 = p.1 := rfl
private theorem euclidPt_apply_one (p : ℝ × ℝ) : euclidPt p 1 = p.2 := rfl

private theorem euclidPt_unEuclidPt (z : EuclideanSpace ℝ (Fin 2)) :
    euclidPt (unEuclidPt z) = z := by
  ext i; fin_cases i
  · exact euclidPt_apply_zero (unEuclidPt z)
  · exact euclidPt_apply_one (unEuclidPt z)

private theorem unEuclidPt_euclidPt (p : ℝ × ℝ) : unEuclidPt (euclidPt p) = p :=
  Prod.ext (euclidPt_apply_zero p) (euclidPt_apply_one p)

private theorem continuous_unEuclidPt : Continuous unEuclidPt :=
  (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk (PiLp.continuous_apply 2 _ (1 : Fin 2))

private theorem euclidPt_zero : euclidPt (0, 0) = 0 := by
  ext i; fin_cases i
  · exact euclidPt_apply_zero (0, 0)
  · exact euclidPt_apply_one (0, 0)

private theorem norm_sq_euclidPt (p : ℝ × ℝ) : ‖euclidPt p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, euclidPt_apply_zero, euclidPt_apply_one]
  simp [Real.norm_eq_abs, sq_abs]

private theorem abs_fst_le_norm_euclidPt (p : ℝ × ℝ) : |p.1| ≤ ‖euclidPt p‖ := by
  simpa [euclidPt_apply_zero] using PiLp.norm_apply_le (euclidPt p) 0

private theorem abs_snd_le_norm_euclidPt (p : ℝ × ℝ) : |p.2| ≤ ‖euclidPt p‖ := by
  simpa [euclidPt_apply_one] using PiLp.norm_apply_le (euclidPt p) 1

private theorem setDist_eq_infDist {p : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hX : X.Nonempty) :
    setDist p X = Metric.infDist (euclidPt p) (euclidPt '' X) := by
  classical
  change (if X = ∅ then 1 else Metric.infDist (euclidPt p) (euclidPt '' X)) = _
  simp [hX.ne_empty]

private theorem setDist_nonneg (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) : 0 ≤ setDist p X := by
  classical
  change 0 ≤ if X = ∅ then 1 else Metric.infDist (euclidPt p) (euclidPt '' X)
  split_ifs with h
  · exact zero_le_one
  · exact Metric.infDist_nonneg

private theorem setDist_le_dist {p q : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hq : q ∈ X) :
    setDist p X ≤ dist (euclidPt p) (euclidPt q) := by
  rw [setDist_eq_infDist ⟨q, hq⟩]; exact Metric.infDist_le_dist_of_mem ⟨q, hq, rfl⟩

private theorem setDist_le_norm_of_zero_mem {p : ℝ × ℝ} {X : Set (ℝ × ℝ)} (h0 : (0, 0) ∈ X) :
    setDist p X ≤ ‖euclidPt p‖ := by
  simpa [euclidPt_zero] using setDist_le_dist (p := p) h0

private theorem setDist_triangle {p q : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hX : X.Nonempty) :
    setDist p X ≤ dist (euclidPt p) (euclidPt q) + setDist q X := by
  rw [setDist_eq_infDist hX, setDist_eq_infDist hX, add_comm]
  exact Metric.infDist_le_infDist_add_dist

private theorem isClosed_image_euclidPt {X : Set (ℝ × ℝ)} (hX : IsClosed X) :
    IsClosed (euclidPt '' X) := by
  have himg : euclidPt '' X = unEuclidPt ⁻¹' X := by
    ext z; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨p, hp, hzp⟩ ↦ hzp ▸ (unEuclidPt_euclidPt p).symm ▸ hp,
      fun hz ↦ ⟨unEuclidPt z, hz, euclidPt_unEuclidPt z⟩⟩
  exact himg ▸ hX.preimage continuous_unEuclidPt

private theorem exists_nearest_of_isClosed {X : Set (ℝ × ℝ)}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) (p : ℝ × ℝ) :
    ∃ q ∈ X, dist (euclidPt p) (euclidPt q) = setDist p X := by
  obtain ⟨z, hz_cl, hz_eq⟩ :=
    Metric.exists_mem_closure_infDist_eq_dist (hX_ne.image euclidPt) (euclidPt p)
  rw [(isClosed_image_euclidPt hX_closed).closure_eq] at hz_cl
  obtain ⟨q, hqX, rfl⟩ := hz_cl
  exact ⟨q, hqX, hz_eq.symm.trans (setDist_eq_infDist hX_ne).symm⟩

private theorem rpow_le_rpow_of_le_one {x β₁ β₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hβ1 : 0 < β₁) (hβ : β₁ ≤ β₂) : x ^ β₂ ≤ x ^ β₁ := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hβ1.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hβ

/-- Monotonicity of `HasSeparationLojasiewiczBound` in the exponent when $(0, 0) \in A \cap B$:
any valid exponent $\beta_1$ implies the inequality for every larger exponent $\beta_2 \ge \beta_1$
on a neighborhood of $(0, 0)$ where $d(p, A \cap B) \le 1$. -/
theorem HasSeparationLojasiewiczBound.mono_exp {A B : Set (ℝ × ℝ)} {β₁ β₂ : ℝ}
    (h : HasSeparationLojasiewiczBound A B β₁) (h0A : (0, 0) ∈ A) (h0B : (0, 0) ∈ B)
    (hβ : β₁ ≤ β₂) :
    HasSeparationLojasiewiczBound A B β₂ := by
  rcases h with ⟨h1β₁, C, hC, r, hr, hbound⟩
  refine ⟨h1β₁.trans hβ, C, hC, min r 1, lt_min hr zero_lt_one, fun p hp ↦ ?_⟩
  have hpr : ‖euclidPt p‖ ≤ r := hp.trans (min_le_left r 1)
  have hp1 : ‖euclidPt p‖ ≤ 1 := hp.trans (min_le_right r 1)
  have h0AB : (0, 0) ∈ A ∩ B := ⟨h0A, h0B⟩
  have hd_nonneg : 0 ≤ setDist p (A ∩ B) := setDist_nonneg p (A ∩ B)
  have hd_le1 : setDist p (A ∩ B) ≤ 1 := (setDist_le_norm_of_zero_mem h0AB).trans hp1
  have hrpow : setDist p (A ∩ B) ^ β₂ ≤ setDist p (A ∩ B) ^ β₁ :=
    rpow_le_rpow_of_le_one hd_nonneg hd_le1 (zero_lt_one.trans_le h1β₁) hβ
  calc C * setDist p (A ∩ B) ^ β₂
      ≤ C * setDist p (A ∩ B) ^ β₁ := mul_le_mul_of_nonneg_left hrpow hC.le
    _ ≤ setDist p A + setDist p B := hbound p hpr

/-! ### 3. Bivariate Polynomial Evaluation and Local Lipschitz Bounds -/

/-- Evaluation of a bivariate real polynomial $f \in \mathbb{R}[X_0, X_1]$ at
$(x, y) \in \mathbb{R}^2$. -/
noncomputable def polyEval2D (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y] f

/-- Defining equation for `polyEval2D` as an unapplied function. -/
theorem polyEval2D_def :
    polyEval2D = fun (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) ↦ MvPolynomial.eval ![x, y] f :=
  rfl

/-- Unfolding `polyEval2D` at $(x, y)$. -/
@[simp, grind =]
theorem polyEval2D_apply (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D f x y = MvPolynomial.eval ![x, y] f :=
  rfl

theorem polyEval2D_C (a x y : ℝ) : polyEval2D (MvPolynomial.C a) x y = a := by simp [polyEval2D]

theorem polyEval2D_X_zero (x y : ℝ) : polyEval2D (MvPolynomial.X 0) x y = x := by simp [polyEval2D]

theorem polyEval2D_X_one (x y : ℝ) : polyEval2D (MvPolynomial.X 1) x y = y := by simp [polyEval2D]

theorem polyEval2D_zero (x y : ℝ) : polyEval2D 0 x y = 0 := by simp [polyEval2D]

theorem polyEval2D_one (x y : ℝ) : polyEval2D 1 x y = 1 := by simp [polyEval2D]

theorem polyEval2D_add (f g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D (f + g) x y = polyEval2D f x y + polyEval2D g x y := by simp [polyEval2D]

theorem polyEval2D_sub (f g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D (f - g) x y = polyEval2D f x y - polyEval2D g x y := by simp [polyEval2D]

theorem polyEval2D_mul (f g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D (f * g) x y = polyEval2D f x y * polyEval2D g x y := by simp [polyEval2D]

theorem polyEval2D_pow (f : MvPolynomial (Fin 2) ℝ) (n : ℕ) (x y : ℝ) :
    polyEval2D (f ^ n) x y = polyEval2D f x y ^ n := by simp [polyEval2D]

/-- Evaluation of a bivariate polynomial is continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_polyEval2D (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ polyEval2D f p.1 p.2) := by
  have hvec : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (MvPolynomial.continuous_eval (p := f)).comp hvec

/-- The real algebraic curve $V_f = \{(x, y) \in \mathbb{R}^2 \mid f(x, y) = 0\}$ is closed. -/
theorem isClosed_zeroLocus2D_polyEval2D (f : MvPolynomial (Fin 2) ℝ) :
    IsClosed (zeroLocus2D (polyEval2D f)) :=
  isClosed_eq (continuous_polyEval2D f) continuous_const

/-- For any nonempty polynomial zero locus $V_f \subseteq \mathbb{R}^2$ and any
$p \in \mathbb{R}^2$, there exists a closest point $q \in V_f$ realizing
$d(p, V_f) = \mathrm{dist}(p, q)$. -/
theorem exists_nearest_mem_zeroLocus2D_polyEval2D {f : MvPolynomial (Fin 2) ℝ}
    (hne : (zeroLocus2D (polyEval2D f)).Nonempty) (p : ℝ × ℝ) :
    ∃ q ∈ zeroLocus2D (polyEval2D f),
      dist (euclidPt p) (euclidPt q) = setDist p (zeroLocus2D (polyEval2D f)) :=
  exists_nearest_of_isClosed (isClosed_zeroLocus2D_polyEval2D f) hne p

private theorem bound_and_lipschitz_mul {u v : ℝ → ℝ → ℝ} {R Mu Lu Mv Lv : ℝ}
    (hMu : 0 ≤ Mu) (hLu : 0 ≤ Lu) (hMv : 0 ≤ Mv) (hLv : 0 ≤ Lv)
    (hbu : ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |u p.1 p.2| ≤ Mu)
    (hlu : ∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
      |u p.1 p.2 - u q.1 q.2| ≤ Lu * dist (euclidPt p) (euclidPt q))
    (hbv : ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |v p.1 p.2| ≤ Mv)
    (hlv : ∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
      |v p.1 p.2 - v q.1 q.2| ≤ Lv * dist (euclidPt p) (euclidPt q)) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |u p.1 p.2 * v p.1 p.2| ≤ M) ∧
      (∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
        |u p.1 p.2 * v p.1 p.2 - u q.1 q.2 * v q.1 q.2| ≤
          L * dist (euclidPt p) (euclidPt q)) := by
  refine ⟨Mu * Mv, mul_nonneg hMu hMv, Mu * Lv + Mv * Lu,
    add_nonneg (mul_nonneg hMu hLv) (mul_nonneg hMv hLu), fun p hp ↦ ?_, fun p q hp hq ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hbu p hp) (hbv p hp) (abs_nonneg _) hMu
  · have hid : u p.1 p.2 * v p.1 p.2 - u q.1 q.2 * v q.1 q.2 =
        u p.1 p.2 * (v p.1 p.2 - v q.1 q.2) + v q.1 q.2 * (u p.1 p.2 - u q.1 q.2) := by ring
    rw [hid]
    calc |u p.1 p.2 * (v p.1 p.2 - v q.1 q.2) + v q.1 q.2 * (u p.1 p.2 - u q.1 q.2)|
        ≤ |u p.1 p.2 * (v p.1 p.2 - v q.1 q.2)| +
            |v q.1 q.2 * (u p.1 p.2 - u q.1 q.2)| := abs_add_le _ _
      _ = |u p.1 p.2| * |v p.1 p.2 - v q.1 q.2| +
            |v q.1 q.2| * |u p.1 p.2 - u q.1 q.2| := by rw [abs_mul, abs_mul]
      _ ≤ Mu * (Lv * dist (euclidPt p) (euclidPt q)) +
            Mv * (Lu * dist (euclidPt p) (euclidPt q)) :=
          add_le_add
            (mul_le_mul (hbu p hp) (hlv p q hp hq) (abs_nonneg _) hMu)
            (mul_le_mul (hbv q hq) (hlu p q hp hq) (abs_nonneg _) hMv)
      _ = (Mu * Lv + Mv * Lu) * dist (euclidPt p) (euclidPt q) := by ring

private theorem bound_and_lipschitz_X (i : Fin 2) (R : ℝ) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |polyEval2D (MvPolynomial.X i) p.1 p.2| ≤ M) ∧
      (∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
        |polyEval2D (MvPolynomial.X i) p.1 p.2 - polyEval2D (MvPolynomial.X i) q.1 q.2| ≤
          L * dist (euclidPt p) (euclidPt q)) := by
  refine ⟨max R 0, le_max_right R 0, 1, zero_le_one, fun p hp ↦ ?_, fun p q _ _ ↦ ?_⟩
  · fin_cases i
    · simp only [polyEval2D, MvPolynomial.eval_X]
      exact ((abs_fst_le_norm_euclidPt p).trans hp).trans (le_max_left R 0)
    · simp only [polyEval2D, MvPolynomial.eval_X]
      exact ((abs_snd_le_norm_euclidPt p).trans hp).trans (le_max_left R 0)
  · rw [one_mul, dist_eq_norm]
    fin_cases i
    · simp only [polyEval2D, MvPolynomial.eval_X]
      have hcoord : |(euclidPt p - euclidPt q) 0| ≤ ‖euclidPt p - euclidPt q‖ :=
        PiLp.norm_apply_le (euclidPt p - euclidPt q) 0
      rwa [PiLp.sub_apply, euclidPt_apply_zero, euclidPt_apply_zero] at hcoord
    · simp only [polyEval2D, MvPolynomial.eval_X]
      have hcoord : |(euclidPt p - euclidPt q) 1| ≤ ‖euclidPt p - euclidPt q‖ :=
        PiLp.norm_apply_le (euclidPt p - euclidPt q) 1
      rwa [PiLp.sub_apply, euclidPt_apply_one, euclidPt_apply_one] at hcoord

/-- Every bivariate polynomial is bounded and locally Lipschitz on any closed Euclidean ball
$\overline{B}(0, R) \subseteq \mathbb{R}^2$. -/
theorem exists_bound_and_lipschitz_polyEval2D_closedBall
    (g : MvPolynomial (Fin 2) ℝ) (R : ℝ) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |polyEval2D g p.1 p.2| ≤ M) ∧
      (∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
        |polyEval2D g p.1 p.2 - polyEval2D g q.1 q.2| ≤ L * dist (euclidPt p) (euclidPt q)) := by
  induction g using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, L₁, hL₁, hb₁, hl₁⟩ := ih₁
    obtain ⟨M₂, hM₂, L₂, hL₂, hb₂, hl₂⟩ := ih₂
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, L₁ + L₂, add_nonneg hL₁ hL₂, fun p hp ↦ ?_,
      fun p q hp hq ↦ ?_⟩
    · simp only [polyEval2D_add]
      exact (abs_add_le _ _).trans (add_le_add (hb₁ p hp) (hb₂ p hp))
    · simp only [polyEval2D_add]
      calc |polyEval2D f₁ p.1 p.2 + polyEval2D f₂ p.1 p.2 -
            (polyEval2D f₁ q.1 q.2 + polyEval2D f₂ q.1 q.2)|
          = |(polyEval2D f₁ p.1 p.2 - polyEval2D f₁ q.1 q.2) +
              (polyEval2D f₂ p.1 p.2 - polyEval2D f₂ q.1 q.2)| := by ring_nf
        _ ≤ |polyEval2D f₁ p.1 p.2 - polyEval2D f₁ q.1 q.2| +
              |polyEval2D f₂ p.1 p.2 - polyEval2D f₂ q.1 q.2| := abs_add_le _ _
        _ ≤ L₁ * dist (euclidPt p) (euclidPt q) + L₂ * dist (euclidPt p) (euclidPt q) :=
              add_le_add (hl₁ p q hp hq) (hl₂ p q hp hq)
        _ = (L₁ + L₂) * dist (euclidPt p) (euclidPt q) := by ring
  | monomial s a =>
    revert a
    induction s using Finsupp.induction with
    | zero =>
      intro a
      refine ⟨|a|, abs_nonneg a, 0, le_refl 0, fun p _ ↦ by simp, fun p q _ _ ↦ by simp⟩
    | single_add i k s' _ _ ih =>
      intro a
      obtain ⟨Mx, hMx, Lx, hLx, hbx, hlx⟩ := bound_and_lipschitz_X i R
      have hpow : ∀ n : ℕ, ∃ Mn ≥ 0, ∃ Ln ≥ 0,
          (∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ R → |polyEval2D (MvPolynomial.X i ^ n) p.1 p.2| ≤ Mn) ∧
          (∀ p q : ℝ × ℝ, ‖euclidPt p‖ ≤ R → ‖euclidPt q‖ ≤ R →
            |polyEval2D (MvPolynomial.X i ^ n) p.1 p.2 -
              polyEval2D (MvPolynomial.X i ^ n) q.1 q.2| ≤
              Ln * dist (euclidPt p) (euclidPt q)) := by
        intro n
        induction n with
        | zero =>
          refine ⟨1, zero_le_one, 0, le_refl 0, fun p _ ↦ by simp, fun p q _ _ ↦ by simp⟩
        | succ n ihn =>
          obtain ⟨Mn, hMn, Ln, hLn, hbn, hln⟩ := ihn
          simpa only [pow_succ', polyEval2D_mul] using
            bound_and_lipschitz_mul hMx hLx hMn hLn hbx hlx hbn hln
      obtain ⟨Mk, hMk, Lk, hLk, hbk, hlk⟩ := hpow k
      obtain ⟨Ms, hMs, Ls, hLs, hbs, hls⟩ := ih a
      have hmon : MvPolynomial.monomial (Finsupp.single i k + s') a =
          MvPolynomial.X i ^ k * MvPolynomial.monomial s' a := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      simpa only [hmon, polyEval2D_mul] using
        bound_and_lipschitz_mul hMk hLk hMs hLs hbk hlk hbs hls

/-- Quantitative local Lipschitz bound $|g(q)| \le L \, d(q, V_g)$ near the origin when
$g(0, 0) = 0$. -/
theorem exists_abs_polyEval2D_le_mul_setDist (g : MvPolynomial (Fin 2) ℝ)
    (hg0 : polyEval2D g 0 0 = 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ L > 0, ∀ q : ℝ × ℝ, ‖euclidPt q‖ ≤ r₀ →
      |polyEval2D g q.1 q.2| ≤ L * setDist q (zeroLocus2D (polyEval2D g)) := by
  obtain ⟨_, _, L₀, hL₀, _, hlip⟩ :=
    exists_bound_and_lipschitz_polyEval2D_closedBall g (2 * r₀)
  refine ⟨L₀ + 1, add_pos_of_nonneg_of_pos hL₀ zero_lt_one, fun q hq ↦ ?_⟩
  have h0B : (0, 0) ∈ zeroLocus2D (polyEval2D g) := hg0
  obtain ⟨w, hwB, hw_dist⟩ :=
    exists_nearest_mem_zeroLocus2D_polyEval2D ⟨(0, 0), h0B⟩ q
  have hqw_le : dist (euclidPt q) (euclidPt w) ≤ r₀ := by
    rw [hw_dist]
    exact (setDist_le_norm_of_zero_mem h0B).trans hq
  have hw_norm : ‖euclidPt w‖ ≤ 2 * r₀ := by
    calc ‖euclidPt w‖ = dist (euclidPt w) 0 := (dist_zero_right _).symm
      _ ≤ dist (euclidPt w) (euclidPt q) + dist (euclidPt q) 0 := dist_triangle _ _ _
      _ = dist (euclidPt q) (euclidPt w) + ‖euclidPt q‖ := by rw [dist_comm, dist_zero_right]
      _ ≤ r₀ + r₀ := add_le_add hqw_le hq
      _ = 2 * r₀ := by ring
  have hq2 : ‖euclidPt q‖ ≤ 2 * r₀ := by linarith
  have hgw : polyEval2D g w.1 w.2 = 0 := hwB
  calc |polyEval2D g q.1 q.2|
      = |polyEval2D g q.1 q.2 - polyEval2D g w.1 w.2| := by rw [hgw, sub_zero]
    _ ≤ L₀ * dist (euclidPt q) (euclidPt w) := hlip q w hq2 hw_norm
    _ ≤ (L₀ + 1) * dist (euclidPt q) (euclidPt w) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ = (L₀ + 1) * setDist q (zeroLocus2D (polyEval2D g)) := by rw [hw_dist]

/-! ### 4. Subset Case, Kurdyka–Spodzieja Reduction, and Effective Separation -/

private theorem one_le_effectiveSeparationExp {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) ≤ ((2 * (d : ℝ) - 1) ^ 2 + 1) / 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ (2 * (d : ℝ) - 1) ^ 2 := by nlinarith
  linarith

private theorem rpow_add_le_two_rpow_mul {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 1 ≤ β) :
    (a + b) ^ β ≤ (2 : ℝ) ^ (β - 1) * (a ^ β + b ^ β) := by
  let za : ℝ≥0 := ⟨a, ha⟩
  let zb : ℝ≥0 := ⟨b, hb⟩
  have hnn : (za + zb) ^ β ≤ (2 : ℝ≥0) ^ (β - 1) * (za ^ β + zb ^ β) :=
    NNReal.rpow_add_le_mul_rpow_add_rpow za zb hβ
  exact_mod_cast hnn

/-- If $(0, 0) \in V_f$, $V_f \subseteq V_g$, and $1 \le d$, then $V_f$ and $V_g$ satisfy the
separation Łojasiewicz inequality with exponent $\frac{(2d - 1)^2 + 1}{2}$. -/
theorem effective_separation_of_subset {f g : ℝ → ℝ → ℝ} {d : ℕ}
    (hf0 : (0, 0) ∈ zeroLocus2D f) (hsub : zeroLocus2D f ⊆ zeroLocus2D g) (hd : 1 ≤ d) :
    HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g)
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) := by
  set β : ℝ := ((2 * (d : ℝ) - 1) ^ 2 + 1) / 2
  have hβ : 1 ≤ β := one_le_effectiveSeparationExp hd
  refine ⟨hβ, 1, zero_lt_one, 1, zero_lt_one, fun p hp ↦ ?_⟩
  rw [inter_eq_left.mpr hsub, one_mul]
  have hd_nonneg : 0 ≤ setDist p (zeroLocus2D f) := setDist_nonneg p (zeroLocus2D f)
  have hd_le1 : setDist p (zeroLocus2D f) ≤ 1 :=
    (setDist_le_norm_of_zero_mem hf0).trans hp
  have hrpow : setDist p (zeroLocus2D f) ^ β ≤ setDist p (zeroLocus2D f) := by
    calc setDist p (zeroLocus2D f) ^ β
        ≤ setDist p (zeroLocus2D f) ^ (1 : ℝ) :=
          rpow_le_rpow_of_le_one hd_nonneg hd_le1 zero_lt_one hβ
      _ = setDist p (zeroLocus2D f) := Real.rpow_one _
  exact hrpow.trans (le_add_of_nonneg_right (setDist_nonneg p (zeroLocus2D g)))

/-- **Kurdyka–Spodzieja reduction from classical to separation Łojasiewicz bounds**:
for bivariate polynomials $f, g \in \mathbb{R}[X_0, X_1]$ with $f(0, 0) = g(0, 0) = 0$ and
$1 \le d$, if $F = f^2 + g^2$ satisfies the classical Łojasiewicz inequality near $(0, 0)$ with
exponent $(2d - 1)^2 + 1$, then $V_f$ and $V_g$ satisfy the separation Łojasiewicz inequality with
exponent $\frac{(2d - 1)^2 + 1}{2}$. -/
theorem effective_separation_of_classical_bound
    {f g : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0)
    (hloj : HasClassicalLojasiewiczBound
      (fun x y ↦ polyEval2D f x y ^ 2 + polyEval2D g x y ^ 2)
      ((2 * (d : ℝ) - 1) ^ 2 + 1)) :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g))
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) := by
  set A := zeroLocus2D (polyEval2D f)
  set B := zeroLocus2D (polyEval2D g)
  set F : ℝ → ℝ → ℝ := fun x y ↦ polyEval2D f x y ^ 2 + polyEval2D g x y ^ 2
  set α : ℝ := (2 * (d : ℝ) - 1) ^ 2 + 1
  set β : ℝ := α / 2
  have hβ : 1 ≤ β := one_le_effectiveSeparationExp hd
  have h2β : 2 * β = α := by dsimp only [β]; ring
  rcases hloj with ⟨c, hc, r₀, hr₀, hF_bound⟩
  have hVF : zeroLocus2D F = A ∩ B := zeroLocus2D_sum_sq_eq_inter (polyEval2D f) (polyEval2D g)
  have h0A : (0, 0) ∈ A := hf0
  have h0B : (0, 0) ∈ B := hg0
  have h0AB : (0, 0) ∈ A ∩ B := ⟨h0A, h0B⟩
  obtain ⟨L, hL, hlip_g⟩ := exists_abs_polyEval2D_le_mul_setDist g hg0 hr₀
  set K : ℝ := (2 : ℝ) ^ (β - 1) * (1 + L / Real.sqrt c)
  have hK_pos : 0 < K := by
    have hpow_pos : 0 < (2 : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos two_pos _
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hterm_pos : 0 < 1 + L / Real.sqrt c := by positivity
    exact mul_pos hpow_pos hterm_pos
  refine ⟨hβ, K⁻¹, inv_pos.mpr hK_pos, min (r₀ / 2) (1 / 2),
    lt_min (half_pos hr₀) (by norm_num), fun p hp ↦ ?_⟩
  have hpr₀ : ‖euclidPt p‖ ≤ r₀ / 2 := hp.trans (min_le_left _ _)
  have hp1 : ‖euclidPt p‖ ≤ 1 / 2 := hp.trans (min_le_right _ _)
  obtain ⟨q, hqA, hq_dist⟩ := exists_nearest_mem_zeroLocus2D_polyEval2D ⟨(0, 0), h0A⟩ p
  have hdA_le : setDist p A ≤ ‖euclidPt p‖ := setDist_le_norm_of_zero_mem h0A
  have hdB_le : setDist p B ≤ ‖euclidPt p‖ := setDist_le_norm_of_zero_mem h0B
  have hq_norm : ‖euclidPt q‖ ≤ r₀ := by
    calc ‖euclidPt q‖ = dist (euclidPt q) 0 := (dist_zero_right _).symm
      _ ≤ dist (euclidPt q) (euclidPt p) + dist (euclidPt p) 0 := dist_triangle _ _ _
      _ = dist (euclidPt p) (euclidPt q) + ‖euclidPt p‖ := by rw [dist_comm, dist_zero_right]
      _ = setDist p A + ‖euclidPt p‖ := by rw [hq_dist]
      _ ≤ ‖euclidPt p‖ + ‖euclidPt p‖ := add_le_add_left hdA_le _
      _ ≤ r₀ / 2 + r₀ / 2 := add_le_add hpr₀ hpr₀
      _ = r₀ := add_halves r₀
  set S : ℝ := setDist p A + setDist p B
  have hS_nonneg : 0 ≤ S := add_nonneg (setDist_nonneg p A) (setDist_nonneg p B)
  have hS_le1 : S ≤ 1 := by
    calc S ≤ ‖euclidPt p‖ + ‖euclidPt p‖ := add_le_add hdA_le hdB_le
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hp1 hp1
      _ = 1 := add_halves 1
  have hdqB_le_S : setDist q B ≤ S := by
    calc setDist q B ≤ dist (euclidPt q) (euclidPt p) + setDist p B :=
          setDist_triangle ⟨(0, 0), h0B⟩
      _ = S := by rw [dist_comm, hq_dist]
  have hfq0 : polyEval2D f q.1 q.2 = 0 := hqA
  have hFq_eq : |F q.1 q.2| = |polyEval2D g q.1 q.2| ^ 2 := by
    dsimp only [F]; rw [hfq0]; simp [sq_abs]
  have hq_loj : c * setDist q (A ∩ B) ^ α ≤ |polyEval2D g q.1 q.2| ^ 2 := by
    rw [← hVF, ← hFq_eq]; exact hF_bound q hq_norm
  have hq_lip : |polyEval2D g q.1 q.2| ≤ L * S :=
    (hlip_g q hq_norm).trans (mul_le_mul_of_nonneg_left hdqB_le_S hL.le)
  have hq_sq : c * (setDist q (A ∩ B) ^ β) ^ 2 ≤ (L * S) ^ 2 := by
    have hrpow_sq : (setDist q (A ∩ B) ^ β) ^ 2 = setDist q (A ∩ B) ^ α := by
      rw [← Real.rpow_two, ← Real.rpow_mul (setDist_nonneg q (A ∩ B)), mul_comm, h2β]
    rw [hrpow_sq]
    exact hq_loj.trans (sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hL.le hS_nonneg)]))
  have hq_rpow_le : setDist q (A ∩ B) ^ β ≤ (L / Real.sqrt c) * S := by
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hnonneg_lhs : 0 ≤ Real.sqrt c * setDist q (A ∩ B) ^ β :=
      mul_nonneg hsqrt_pos.le (Real.rpow_nonneg (setDist_nonneg q (A ∩ B)) _)
    have hnonneg_rhs : 0 ≤ L * S := mul_nonneg hL.le hS_nonneg
    have hsq_prod : (Real.sqrt c * setDist q (A ∩ B) ^ β) ^ 2 ≤ (L * S) ^ 2 := by
      calc (Real.sqrt c * setDist q (A ∩ B) ^ β) ^ 2
          = Real.sqrt c ^ 2 * (setDist q (A ∩ B) ^ β) ^ 2 := by ring
        _ = c * (setDist q (A ∩ B) ^ β) ^ 2 := by rw [Real.sq_sqrt hc.le]
        _ ≤ (L * S) ^ 2 := hq_sq
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos, mul_comm]
    nlinarith
  have hp_rpow_le : setDist p A ^ β ≤ S := by
    have hdA_le_S : setDist p A ≤ S := le_add_of_nonneg_right (setDist_nonneg p B)
    calc setDist p A ^ β ≤ S ^ β :=
          Real.rpow_le_rpow (setDist_nonneg p A) hdA_le_S (zero_le_one.trans hβ)
      _ ≤ S ^ (1 : ℝ) := rpow_le_rpow_of_le_one hS_nonneg hS_le1 zero_lt_one hβ
      _ = S := Real.rpow_one S
  have htri_AB : setDist p (A ∩ B) ≤ setDist p A + setDist q (A ∩ B) := by
    simpa [hq_dist] using setDist_triangle (p := p) (q := q) ⟨(0, 0), h0AB⟩
  have hmain_rpow : setDist p (A ∩ B) ^ β ≤ K * S := by
    calc setDist p (A ∩ B) ^ β
        ≤ (setDist p A + setDist q (A ∩ B)) ^ β :=
          Real.rpow_le_rpow (setDist_nonneg p (A ∩ B)) htri_AB (zero_le_one.trans hβ)
      _ ≤ (2 : ℝ) ^ (β - 1) * (setDist p A ^ β + setDist q (A ∩ B) ^ β) :=
          rpow_add_le_two_rpow_mul (setDist_nonneg p A) (setDist_nonneg q (A ∩ B)) hβ
      _ ≤ (2 : ℝ) ^ (β - 1) * (S + (L / Real.sqrt c) * S) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_rpow_le hq_rpow_le)
            (Real.rpow_nonneg two_pos.le _)
      _ = K * S := by dsimp only [K]; ring
  rwa [inv_mul_le_iff₀ hK_pos]

/-- A bivariate polynomial of total degree `≤ 0` vanishing at `(0, 0)` is the zero polynomial. -/
theorem eq_zero_of_totalDegree_le_zero {f : MvPolynomial (Fin 2) ℝ}
    (hdeg : f.totalDegree ≤ 0) (hf0 : polyEval2D f 0 0 = 0) : f = 0 := by
  ext s; by_cases hs : s = 0
  · subst hs
    have h0_vec : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have hev : MvPolynomial.eval ![0, 0] f = 0 := hf0
    rw [h0_vec, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hev
    simpa using hev
  · change f.coeff s = 0
    by_contra hne
    have hsum_le : (s.sum fun _ e ↦ e) ≤ 0 :=
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hdeg
    have hsum_eq : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    apply hs; ext i; fin_cases i
    · change s 0 = 0; omega
    · change s 1 = 0; omega

/-! ### 5. Unconditional Instantiations on Non-Degenerate Polynomial Pairs -/

/-- For $f(x, y) = x$ and $g(x, y) = y$ ($d = 1$), $V_f$ and $V_g$ satisfy the separation
Łojasiewicz inequality with exponent $\frac{(2 \cdot 1 - 1)^2 + 1}{2} = 1$ under standard Lean
axioms. -/
theorem effective_separation_linear_axes :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D (MvPolynomial.X 0)))
      (zeroLocus2D (polyEval2D (MvPolynomial.X 1)))
      (((2 * (1 : ℝ) - 1) ^ 2 + 1) / 2) := by
  have hexp_eq :
      (((2 * ((1 : ℕ) : ℝ) - 1) ^ 2 + 1) / 2) = (((2 * (1 : ℝ) - 1) ^ 2 + 1) / 2) := by norm_num
  rw [← hexp_eq]
  refine effective_separation_of_classical_bound
    (f := MvPolynomial.X 0) (g := MvPolynomial.X 1) (d := 1) (le_refl 1) (by simp) (by simp) ?_
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun p _ ↦ ?_⟩
  have hexp : (2 * ((1 : ℕ) : ℝ) - 1) ^ 2 + 1 = 2 := by norm_num
  rw [hexp, one_mul]
  set Z := zeroLocus2D (fun x y ↦
    polyEval2D (MvPolynomial.X 0) x y ^ 2 + polyEval2D (MvPolynomial.X 1) x y ^ 2)
  have h0_mem : (0, 0) ∈ Z := by rw [mem_zeroLocus2D_iff]; simp
  have hd_le : setDist p Z ≤ ‖euclidPt p‖ := setDist_le_norm_of_zero_mem h0_mem
  have hrpow_le : setDist p Z ^ (2 : ℝ) ≤ ‖euclidPt p‖ ^ 2 := by
    calc setDist p Z ^ (2 : ℝ)
        ≤ ‖euclidPt p‖ ^ (2 : ℝ) := Real.rpow_le_rpow (setDist_nonneg _ _) hd_le (by norm_num)
      _ = ‖euclidPt p‖ ^ 2 := Real.rpow_two _
  calc setDist p Z ^ (2 : ℝ) ≤ ‖euclidPt p‖ ^ 2 := hrpow_le
    _ = p.1 ^ 2 + p.2 ^ 2 := norm_sq_euclidPt p
    _ ≤ |p.1 ^ 2 + p.2 ^ 2| := le_abs_self _
    _ = |polyEval2D (MvPolynomial.X 0) p.1 p.2 ^ 2 +
          polyEval2D (MvPolynomial.X 1) p.1 p.2 ^ 2| := by simp

/-- For $f(x, y) = y - x^2$ and $g(x, y) = y$ ($d = 2$), $V_f$ and $V_g$ satisfy the separation
Łojasiewicz inequality with exponent $\frac{(2 \cdot 2 - 1)^2 + 1}{2} = 5$ under standard Lean
axioms. -/
theorem effective_separation_parabola_line :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)))
      (zeroLocus2D (polyEval2D (MvPolynomial.X 1)))
      (((2 * (2 : ℝ) - 1) ^ 2 + 1) / 2) := by
  refine effective_separation_of_classical_bound
    (f := MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) (g := MvPolynomial.X 1) (d := 2)
    (by norm_num) (by simp) (by simp) ?_
  refine ⟨1 / 6, by norm_num, 1, zero_lt_one, fun p hp ↦ ?_⟩
  have hexp : (2 * ((2 : ℕ) : ℝ) - 1) ^ 2 + 1 = 10 := by norm_num
  rw [hexp]
  set Z := zeroLocus2D (fun x y ↦
    polyEval2D (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) x y ^ 2 +
      polyEval2D (MvPolynomial.X 1) x y ^ 2)
  have h0_mem : (0, 0) ∈ Z := by rw [mem_zeroLocus2D_iff]; simp
  have hd_le : setDist p Z ≤ ‖euclidPt p‖ := setDist_le_norm_of_zero_mem h0_mem
  have hrpow10 : setDist p Z ^ (10 : ℝ) ≤ ‖euclidPt p‖ ^ 4 := by
    calc setDist p Z ^ (10 : ℝ) ≤ setDist p Z ^ (4 : ℝ) :=
          rpow_le_rpow_of_le_one (setDist_nonneg _ _) (hd_le.trans hp) (by norm_num) (by norm_num)
      _ ≤ ‖euclidPt p‖ ^ (4 : ℝ) := Real.rpow_le_rpow (setDist_nonneg _ _) hd_le (by norm_num)
      _ = ‖euclidPt p‖ ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have hnorm_sq_le1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
    rw [← norm_sq_euclidPt p]; nlinarith [norm_nonneg (euclidPt p)]
  have hpoly_bound : (p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ 6 * ((p.2 - p.1 ^ 2) ^ 2 + p.2 ^ 2) := by
    have hx4 : p.1 ^ 4 ≤ 2 * (p.2 - p.1 ^ 2) ^ 2 + 2 * p.2 ^ 2 := by
      nlinarith [sq_nonneg (p.1 ^ 2 - 2 * p.2)]
    nlinarith [sq_nonneg p.2, sq_nonneg (p.1 ^ 2 - p.2 ^ 2)]
  calc (1 / 6 : ℝ) * setDist p Z ^ (10 : ℝ)
      ≤ (1 / 6 : ℝ) * ‖euclidPt p‖ ^ 4 := mul_le_mul_of_nonneg_left hrpow10 (by norm_num)
    _ = (1 / 6 : ℝ) * (‖euclidPt p‖ ^ 2) ^ 2 := by ring
    _ = (1 / 6 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [norm_sq_euclidPt p]
    _ ≤ (p.2 - p.1 ^ 2) ^ 2 + p.2 ^ 2 := by linarith
    _ ≤ |(p.2 - p.1 ^ 2) ^ 2 + p.2 ^ 2| := le_abs_self _
    _ = |polyEval2D (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) p.1 p.2 ^ 2 +
          polyEval2D (MvPolynomial.X 1) p.1 p.2 ^ 2| := by simp

end Papers.arxiv_2603_15532
