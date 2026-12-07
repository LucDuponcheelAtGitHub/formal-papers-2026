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

public import Papers.arxiv_2603_15532.EffectiveSeparation
public import Papers.arxiv_2603_15532.PolyShear
public import Papers.arxiv_2603_15532.ResultantOrderBounds
public import Papers.arxiv_2603_15532.CurveSelection

/-!
# Unconditional Effective Separation Łojasiewicz Bound (Theorem 4.1)

Proves Section 4 Theorem 4.1 (`\label{effective-separation}`) of Phi-Dung Hoang and Hong-Duc
Nguyen, *On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Reflected half-plane bound**: `separationLojasiewiczMinus_polyEval2D_le` transfers the
   resultant-based quadratic bound `separationLojasiewiczPlus_polyEval2D_le`
   (`ResultantOrderBounds`) to the negative-$y$ half-plane via `reflectYPoly`.
2. **Sharp quadratic separation bound**: `effective_separation_quadratic` and
   `separationLojasiewiczExp_polyEval2D_le_sq` combine simultaneous generic shear to mini-regular
   coordinates (`PolyShear.exists_shear_isMiniRegularInX`), Theorem 3.1
   (`CurveSelection.hasSeparationLojasiewiczBound_iff_max`), and bi-Lipschitz shear invariance
   (`PolyShear.hasSeparationLojasiewiczBound_of_shear`) to establish $\mathscr{L}(V_f, V_g) \le d^2$
   for all bivariate real polynomials $f, g$ of degree at most $d \ge 1$ vanishing at $(0, 0)$.
3. **Theorem 4.1 (`\label{effective-separation}`)**: since
   $d^2 \le \frac{(2d - 1)^2 + 1}{2}$ for all $d \ge 1$ (with difference $(d - 1)^2 \ge 0$),
   `effective_separation` and `separationLojasiewiczExp_polyEval2D_le` establish the paper's
   effective separation Łojasiewicz inequality with exponent $\frac{(2d - 1)^2 + 1}{2}$ for all
   $d \in \mathbb{N}$.

## Main declarations

* `Papers.«arxiv-2603.15532».separationLojasiewiczMinus_polyEval2D_le`
* `Papers.«arxiv-2603.15532».effective_separation_quadratic`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp_polyEval2D_le_sq`
* `Papers.«arxiv-2603.15532».effective_separation`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp_polyEval2D_le`

## Source correspondence

* `Separation_Loj_8.tex`, Section 4 (`\label{section4}`,
  lines 410–447):
  - Theorem 4.1 (`\label{effective-separation}`, lines 412–417): `effective_separation`,
    `separationLojasiewiczExp_polyEval2D_le`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2603_15532

private theorem rpow_le_rpow_of_le_one_aux {x α β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hα : 0 < α) (hαβ : α ≤ β) : x ^ β ≤ x ^ α := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (hα.trans_le hαβ).ne', Real.zero_rpow hα.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hαβ

private theorem hasSeparationLojasiewiczBound_of_le {A B : Set (ℝ × ℝ)} {α β : ℝ}
    (h0A : (0, 0) ∈ A) (h0B : (0, 0) ∈ B)
    (hα : HasSeparationLojasiewiczBound A B α) (hαβ : α ≤ β) :
    HasSeparationLojasiewiczBound A B β := by
  rw [hasSeparationLojasiewiczBound_def] at hα ⊢
  rcases hα with ⟨h1α, C, hC, r, hr, hbound⟩
  refine ⟨h1α.trans hαβ, C, hC, min r 1, lt_min hr zero_lt_one, fun p hp ↦ ?_⟩
  have hpr : ‖euclidPt p‖ ≤ r := hp.trans (min_le_left _ _)
  have hp1 : ‖euclidPt p‖ ≤ 1 := hp.trans (min_le_right _ _)
  have hdist_le1 : setDist p (A ∩ B) ≤ 1 := by
    have hle : setDist p (A ∩ B) ≤ dist (euclidPt p) (euclidPt (0, 0)) :=
      setDist_le_dist_of_mem ⟨h0A, h0B⟩
    rw [euclidPt_zero, dist_zero_right] at hle
    exact hle.trans hp1
  have hrpow : setDist p (A ∩ B) ^ β ≤ setDist p (A ∩ B) ^ α :=
    rpow_le_rpow_of_le_one_aux (setDist_nonneg p (A ∩ B)) hdist_le1
      (zero_lt_one.trans_le h1α) hαβ
  exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans (hbound p hpr)

private theorem hasSeparationLojasiewiczBound_of_subset_ge_one {A B : Set (ℝ × ℝ)} {β : ℝ}
    (h0A : (0, 0) ∈ A) (hsub : A ⊆ B) (hβ : 1 ≤ β) :
    HasSeparationLojasiewiczBound A B β := by
  rw [hasSeparationLojasiewiczBound_def]
  refine ⟨hβ, 1, zero_lt_one, 1, zero_lt_one, fun p hp ↦ ?_⟩
  rw [Set.inter_eq_left.mpr hsub, one_mul]
  have hd_le1 : setDist p A ≤ 1 := by
    have hle : setDist p A ≤ dist (euclidPt p) (euclidPt (0, 0)) := setDist_le_dist_of_mem h0A
    rw [euclidPt_zero, dist_zero_right] at hle
    exact hle.trans hp
  have hrpow : setDist p A ^ β ≤ setDist p A := by
    calc setDist p A ^ β
        ≤ setDist p A ^ (1 : ℝ) :=
          rpow_le_rpow_of_le_one_aux (setDist_nonneg p A) hd_le1 zero_lt_one hβ
      _ = setDist p A := Real.rpow_one _
  exact hrpow.trans (le_add_of_nonneg_right (setDist_nonneg p B))

/-- Effective quadratic bound on $\mathscr{L}_-(V_u, V_v)$ for bivariate polynomials
`u, v : MvPolynomial (Fin 2) ℝ` of total degree at most `d ≥ 1` vanishing at `(0, 0)` and
mini-regular in `x`. -/
theorem separationLojasiewiczMinus_polyEval2D_le
    {u v : MvPolynomial (Fin 2) ℝ} {d m_u m_v : ℕ}
    (hd : 1 ≤ d) (hdu : u.totalDegree ≤ d) (hdv : v.totalDegree ≤ d)
    (hu0 : polyEval2D u 0 0 = 0) (hv0 : polyEval2D v 0 0 = 0)
    (hu_mini : IsMiniRegularInX (polyEval2D u) m_u)
    (hv_mini : IsMiniRegularInX (polyEval2D v) m_v) :
    separationLojasiewiczMinus (polyEval2D u) (polyEval2D v) ≤ (d ^ 2 : ℚ) := by
  rw [separationLojasiewiczMinus_def, ← polyEval2D_reflectYPoly u, ← polyEval2D_reflectYPoly v]
  refine separationLojasiewiczPlus_polyEval2D_le (m_u := m_u) (m_v := m_v) hd
    ((totalDegree_reflectYPoly_le u).trans hdu)
    ((totalDegree_reflectYPoly_le v).trans hdv) ?_ ?_ ?_ ?_
  · rw [polyEval2D_reflectYPoly_apply, neg_zero]
    exact hu0
  · rw [polyEval2D_reflectYPoly_apply, neg_zero]
    exact hv0
  · rw [polyEval2D_reflectYPoly]
    exact hu_mini.reflectY
  · rw [polyEval2D_reflectYPoly]
    exact hv_mini.reflectY

private theorem mem_zeroLocus2D_iff (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ zeroLocus2D f ↔ f p.1 p.2 = 0 :=
  Iff.rfl

/-- Sharp quadratic separation Łojasiewicz bound: for bivariate real polynomials
$f, g \in \mathbb{R}[X_0, X_1]$ of total degree at most $d \ge 1$ vanishing at $(0, 0)$, $V_f$
and $V_g$ satisfy the separation Łojasiewicz inequality with exponent $d^2$. -/
theorem effective_separation_quadratic {f g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hdeg_f : f.totalDegree ≤ d) (hdeg_g : g.totalDegree ≤ d)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0) :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g)) ((d : ℝ) ^ 2) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  by_cases hf : f = 0
  · subst hf
    have huniv : zeroLocus2D (polyEval2D 0) = Set.univ := by
      ext ⟨x, y⟩
      simp [mem_zeroLocus2D_iff]
    have hsub : zeroLocus2D (polyEval2D g) ⊆ zeroLocus2D (polyEval2D 0) := by
      rw [huniv]
      exact Set.subset_univ _
    exact (hasSeparationLojasiewiczBound_of_subset_ge_one hg0 hsub hd2_ge1).symm
  · by_cases hg : g = 0
    · subst hg
      have huniv : zeroLocus2D (polyEval2D 0) = Set.univ := by
        ext ⟨x, y⟩
        simp [mem_zeroLocus2D_iff]
      have hsub : zeroLocus2D (polyEval2D f) ⊆ zeroLocus2D (polyEval2D 0) := by
        rw [huniv]
        exact Set.subset_univ _
      exact hasSeparationLojasiewiczBound_of_subset_ge_one hf0 hsub hd2_ge1
    · obtain ⟨a, m_u, m_v, _, _, _, _, hu_mini, hv_mini⟩ :=
        exists_shear_isMiniRegularInX hf hg hf0 hg0
      set u : MvPolynomial (Fin 2) ℝ := shearPoly a f
      set v : MvPolynomial (Fin 2) ℝ := shearPoly a g
      have hdu : u.totalDegree ≤ d := (totalDegree_shearPoly_le a f).trans hdeg_f
      have hdv : v.totalDegree ≤ d := (totalDegree_shearPoly_le a g).trans hdeg_g
      have hu0 : polyEval2D u 0 0 = 0 := by
        dsimp only [u]
        rw [polyEval2D_shearPoly]
        simpa using hf0
      have hv0 : polyEval2D v 0 0 = 0 := by
        dsimp only [v]
        rw [polyEval2D_shearPoly]
        simpa using hg0
      have hplus : separationLojasiewiczPlus (polyEval2D u) (polyEval2D v) ≤ (d ^ 2 : ℚ) :=
        separationLojasiewiczPlus_polyEval2D_le hd hdu hdv hu0 hv0 hu_mini hv_mini
      have hminus : separationLojasiewiczMinus (polyEval2D u) (polyEval2D v) ≤ (d ^ 2 : ℚ) :=
        separationLojasiewiczMinus_polyEval2D_le hd hdu hdv hu0 hv0 hu_mini hv_mini
      have hmax_le :
          ((max (separationLojasiewiczPlus (polyEval2D u) (polyEval2D v))
            (separationLojasiewiczMinus (polyEval2D u) (polyEval2D v)) : ℚ) : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hq : max (separationLojasiewiczPlus (polyEval2D u) (polyEval2D v))
            (separationLojasiewiczMinus (polyEval2D u) (polyEval2D v)) ≤ ((d : ℚ) ^ 2) :=
          max_le hplus hminus
        exact_mod_cast hq
      have hshear_bound :
          HasSeparationLojasiewiczBound
            (zeroLocus2D (polyEval2D u)) (zeroLocus2D (polyEval2D v)) ((d : ℝ) ^ 2) :=
        (hasSeparationLojasiewiczBound_iff_max hu_mini hv_mini hu0 hv0 ((d : ℝ) ^ 2)).mpr hmax_le
      exact hasSeparationLojasiewiczBound_of_shear a hshear_bound

/-- Quadratic upper bound $\mathscr{L}(V_f, V_g) \le d^2$ on the separation Łojasiewicz exponent
of two planar algebraic curves of degree at most $d \ge 1$ passing through the origin. -/
theorem separationLojasiewiczExp_polyEval2D_le_sq {f g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hdeg_f : f.totalDegree ≤ d) (hdeg_g : g.totalDegree ≤ d)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0) :
    separationLojasiewiczExp
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g)) ≤ (d : ℝ) ^ 2 :=
  separationLojasiewiczExp_le_of_bound
    (effective_separation_quadratic hd hdeg_f hdeg_g hf0 hg0)

/-- **Theorem 4.1 (`\label{effective-separation}`, lines 412–417)**:
let $f, g \in \mathbb{R}[X_0, X_1]$ be bivariate real polynomials of total degree at most $d$
satisfying $f(0, 0) = g(0, 0) = 0$. Then $V_f$ and $V_g$ satisfy the separation Łojasiewicz
inequality near the origin with exponent $\frac{(2d - 1)^2 + 1}{2}$, proved unconditionally under
standard Lean axioms. -/
theorem effective_separation {f g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hdeg_f : f.totalDegree ≤ d) (hdeg_g : g.totalDegree ≤ d)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0) :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g))
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain rfl := eq_zero_of_totalDegree_le_zero hdeg_f hf0
    obtain rfl := eq_zero_of_totalDegree_le_zero hdeg_g hg0
    have hexp : ((2 * ((0 : ℕ) : ℝ) - 1) ^ 2 + 1) / 2 = 1 := by norm_num
    rw [hexp]
    exact hasSeparationLojasiewiczBound_of_subset_ge_one hf0 (Set.Subset.refl _) le_rfl
  · have hquad := effective_separation_quadratic hd_pos hdeg_f hdeg_g hf0 hg0
    have hle : (d : ℝ) ^ 2 ≤ ((2 * (d : ℝ) - 1) ^ 2 + 1) / 2 := by
      nlinarith [sq_nonneg ((d : ℝ) - 1)]
    exact hasSeparationLojasiewiczBound_of_le hf0 hg0 hquad hle

/-- Quantitative upper bound $\mathscr{L}(V_f, V_g) \le \frac{(2d - 1)^2 + 1}{2}$ on the separation
Łojasiewicz exponent of two planar algebraic curves of degree at most $d$ passing through the
origin. -/
theorem separationLojasiewiczExp_polyEval2D_le {f g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hdeg_f : f.totalDegree ≤ d) (hdeg_g : g.totalDegree ≤ d)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0) :
    separationLojasiewiczExp
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g)) ≤
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) :=
  separationLojasiewiczExp_le_of_bound (effective_separation hdeg_f hdeg_g hf0 hg0)

end Papers.arxiv_2603_15532
