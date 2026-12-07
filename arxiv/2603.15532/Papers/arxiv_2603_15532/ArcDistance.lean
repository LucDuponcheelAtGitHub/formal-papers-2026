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

public import Papers.arxiv_2603_15532.DistantSliding

/-!
# Arc Distance Asymptotics in the Real Plane

Formalizes Lemma 2.4 (`\label{distance}`) of Phi-Dung Hoang and Hong-Duc Nguyen,
*On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`, `Separation_Loj_8.tex`, lines 209–235), together with the Euclidean metric
API for `euclidPt` and `setDist` and convergent Puiseux order asymptotics:

1. **Euclidean plane embedding and point-to-set distance API**: `euclidPt_injective`,
   `euclidPt_norm_sq`, `euclidPt_dist`, `setDist_nonneg`, `setDist_eq_zero_of_mem`,
   `setDist_le_dist_of_mem`, `le_setDist_of_forall_mem`, and `setDist_triangle`.
2. **Convergent Puiseux order asymptotics**: `HasPuiseuxOrderAsymptotic` characterizing
   two-sided asymptotic decay $|arc(y)| \asymp y^{\mathrm{ord}\,\phi}$ as $y \to 0^+$, and
   `hasPuiseuxOrderAsymptotic_of_analyticAt_comp_rpow` establishing this property for Puiseux
   arcs $y \mapsto g(y^{1/N})$ coming from a real analytic germ $g$ at $0$.
3. **Distance asymptotic along an arc (`\label{distance}`)**: `lemma_distance_no_real_roots`
   (when $V_f$ has no real branches near $(0, 0)$) and `lemma_distance_weierstrass_roots` (when
   $V_f$ is locally given by finitely many Lipschitz real Newton–Puiseux branches).

## Main declarations

* `Papers.«arxiv-2603.15532».euclidPt_injective`
* `Papers.«arxiv-2603.15532».setDist_triangle`
* `Papers.«arxiv-2603.15532».HasPuiseuxOrderAsymptotic`
* `Papers.«arxiv-2603.15532».hasPuiseuxOrderAsymptotic_of_analyticAt_comp_rpow`
* `Papers.«arxiv-2603.15532».lemma_distance_no_real_roots`
* `Papers.«arxiv-2603.15532».lemma_distance_weierstrass_roots`
* `Papers.«arxiv-2603.15532».lemma_distance`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{subsection-key-lemmas}`,
  Lemma `\label{distance}` (lines 209–235).
-/

@[expose] public section

open Filter HahnSeries Metric Set Topology

namespace Papers.arxiv_2603_15532

/-! ### 1. Euclidean Plane Embedding and Point-to-Set Distance API -/

/-- Defining equation of `euclidPt`. -/
theorem euclidPt_def (p : ℝ × ℝ) : euclidPt p = !₂[p.1, p.2] := rfl

/-- First coordinate of `euclidPt p` equals `p.1`. -/
@[simp]
theorem euclidPt_fst (p : ℝ × ℝ) : euclidPt p 0 = p.1 := by
  rw [euclidPt_def]
  simp

/-- Second coordinate of `euclidPt p` equals `p.2`. -/
@[simp]
theorem euclidPt_snd (p : ℝ × ℝ) : euclidPt p 1 = p.2 := by
  rw [euclidPt_def]
  simp

/-- The Euclidean plane embedding `euclidPt : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)` is injective. -/
theorem euclidPt_injective : Function.Injective euclidPt := by
  intro p q hpq
  ext
  · simpa using congrArg (fun v ↦ v 0) hpq
  · simpa using congrArg (fun v ↦ v 1) hpq

/-- Image of `(0, 0)` under `euclidPt` is `0`. -/
@[simp]
theorem euclidPt_zero : euclidPt (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Difference of two embedded planar points corresponds to coordinatewise subtraction. -/
theorem euclidPt_sub (p q : ℝ × ℝ) :
    euclidPt p - euclidPt q = euclidPt (p.1 - q.1, p.2 - q.2) := by
  ext i
  fin_cases i <;> simp

/-- Squared Euclidean norm of `euclidPt p` equals `p.1 ^ 2 + p.2 ^ 2`. -/
theorem euclidPt_norm_sq (p : ℝ × ℝ) : ‖euclidPt p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, euclidPt_fst, euclidPt_snd]

/-- Euclidean distance between `euclidPt p` and `euclidPt q` in coordinates. -/
theorem euclidPt_dist (p q : ℝ × ℝ) :
    dist (euclidPt p) (euclidPt q) = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [dist_eq_norm, euclidPt_sub]
  have hsq : ‖euclidPt (p.1 - q.1, p.2 - q.2)‖ ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    simpa using euclidPt_norm_sq (p.1 - q.1, p.2 - q.2)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Horizontal coordinate difference is bounded by Euclidean distance. -/
theorem abs_sub_le_euclidPt_dist_fst (p q : ℝ × ℝ) :
    |p.1 - q.1| ≤ dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Vertical coordinate difference is bounded by Euclidean distance. -/
theorem abs_sub_le_euclidPt_dist_snd (p q : ℝ × ℝ) :
    |p.2 - q.2| ≤ dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Euclidean distance is bounded above by the $\ell^1$ coordinate distance. -/
theorem euclidPt_dist_le_abs_add_abs (p q : ℝ × ℝ) :
    dist (euclidPt p) (euclidPt q) ≤ |p.1 - q.1| + |p.2 - q.2| := by
  rw [euclidPt_dist]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (p.1 - q.1) ^ 2 = |p.1 - q.1| ^ 2 := (sq_abs _).symm
  have h2 : (p.2 - q.2) ^ 2 = |p.2 - q.2| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]

/-- Defining equation of `setDist`. -/
theorem setDist_def (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist p X =
      by classical exact if X = ∅ then 1 else Metric.infDist (euclidPt p) (euclidPt '' X) := rfl

/-- Distance from any point to the empty set is `1` by convention. -/
@[simp]
theorem setDist_empty (p : ℝ × ℝ) : setDist p ∅ = 1 := by
  rw [setDist_def]
  simp

/-- When `X` is nonempty, `setDist p X` equals `Metric.infDist (euclidPt p) (euclidPt '' X)`. -/
theorem setDist_of_nonempty (p : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Nonempty) :
    setDist p X = Metric.infDist (euclidPt p) (euclidPt '' X) := by
  rw [setDist_def]
  simp [hX.ne_empty]

/-- Point-to-set distance `setDist p X` is always nonnegative. -/
theorem setDist_nonneg (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) : 0 ≤ setDist p X := by
  by_cases hX : X = ∅
  · subst hX
    simp
  · rw [setDist_of_nonempty p (Set.nonempty_iff_ne_empty.mpr hX)]
    exact Metric.infDist_nonneg

/-- If `p ∈ X`, then `setDist p X = 0`. -/
theorem setDist_eq_zero_of_mem {p : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hp : p ∈ X) :
    setDist p X = 0 := by
  have hX : X.Nonempty := ⟨p, hp⟩
  rw [setDist_of_nonempty p hX]
  exact Metric.infDist_zero_of_mem (Set.mem_image_of_mem euclidPt hp)

/-- If `q ∈ X`, then `setDist p X ≤ dist (euclidPt p) (euclidPt q)`. -/
theorem setDist_le_dist_of_mem {p q : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hq : q ∈ X) :
    setDist p X ≤ dist (euclidPt p) (euclidPt q) := by
  have hX : X.Nonempty := ⟨q, hq⟩
  rw [setDist_of_nonempty p hX]
  exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem euclidPt hq)

/-- If `X` is nonempty and every `q ∈ X` satisfies `c ≤ dist (euclidPt p) (euclidPt q)`, then
`c ≤ setDist p X`. -/
theorem le_setDist_of_forall_mem {p : ℝ × ℝ} {X : Set (ℝ × ℝ)} (hX : X.Nonempty) {c : ℝ}
    (hc : ∀ q ∈ X, c ≤ dist (euclidPt p) (euclidPt q)) : c ≤ setDist p X := by
  rw [setDist_of_nonempty p hX, Metric.le_infDist (hX.image euclidPt)]
  rintro _ ⟨q, hq, rfl⟩
  exact hc q hq

/-- Triangle inequality for `setDist` when the target set `X` is nonempty. -/
theorem setDist_triangle (p q : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Nonempty) :
    setDist p X ≤ dist (euclidPt p) (euclidPt q) + setDist q X := by
  rw [setDist_of_nonempty p hX, setDist_of_nonempty q hX, add_comm]
  exact Metric.infDist_le_infDist_add_dist

/-! ### 2. Convergent Puiseux Order Asymptotics -/

/-- A real-valued arc `arc : ℝ → ℝ` has *Puiseux order asymptotic* matching `ϕ : PuiseuxSeries`
as `y → 0⁺` if:
- when `ϕ = 0`, `arc y = 0` for all sufficiently small `y > 0`;
- when `puiseuxOrder ϕ = q` (`q : ℚ`), there exist constants `0 < C₁ ≤ C₂` and `δ > 0` such that
  `C₁ * y ^ (q : ℝ) ≤ |arc y| ≤ C₂ * y ^ (q : ℝ)` for all `y ∈ Set.Ioo 0 δ`. -/
def HasPuiseuxOrderAsymptotic (ϕ : PuiseuxSeries) (arc : ℝ → ℝ) : Prop :=
  (ϕ = 0 → ∀ᶠ y in 𝓝[>] (0 : ℝ), arc y = 0) ∧
    (∀ q : ℚ, puiseuxOrder ϕ = (q : WithTop ℚ) →
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ y ∈ Set.Ioo 0 δ, C₁ * y ^ (q : ℝ) ≤ |arc y| ∧ |arc y| ≤ C₂ * y ^ (q : ℝ))

/-- Defining characterization of `HasPuiseuxOrderAsymptotic`. -/
theorem hasPuiseuxOrderAsymptotic_def (ϕ : PuiseuxSeries) (arc : ℝ → ℝ) :
    HasPuiseuxOrderAsymptotic ϕ arc ↔
      (ϕ = 0 → ∀ᶠ y in 𝓝[>] (0 : ℝ), arc y = 0) ∧
        (∀ q : ℚ, puiseuxOrder ϕ = (q : WithTop ℚ) →
          ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
            ∀ y ∈ Set.Ioo 0 δ, C₁ * y ^ (q : ℝ) ≤ |arc y| ∧ |arc y| ≤ C₂ * y ^ (q : ℝ)) :=
  Iff.rfl

/-- `HasPuiseuxOrderAsymptotic 0 arc` holds iff `arc y = 0` eventually as `y → 0⁺`. -/
@[simp]
theorem hasPuiseuxOrderAsymptotic_zero_iff (arc : ℝ → ℝ) :
    HasPuiseuxOrderAsymptotic 0 arc ↔ ∀ᶠ y in 𝓝[>] (0 : ℝ), arc y = 0 := by
  refine ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun q hq ↦ ?_⟩⟩
  simp at hq

/-- When `puiseuxOrder ϕ = q`, `HasPuiseuxOrderAsymptotic ϕ arc` reduces to the two-sided power
bound `C₁ * y ^ (q : ℝ) ≤ |arc y| ≤ C₂ * y ^ (q : ℝ)` on `Set.Ioo 0 δ`. -/
theorem hasPuiseuxOrderAsymptotic_of_order_eq {ϕ : PuiseuxSeries} {arc : ℝ → ℝ} {q : ℚ}
    (hq : puiseuxOrder ϕ = (q : WithTop ℚ)) :
    HasPuiseuxOrderAsymptotic ϕ arc ↔
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ y ∈ Set.Ioo 0 δ, C₁ * y ^ (q : ℝ) ≤ |arc y| ∧ |arc y| ≤ C₂ * y ^ (q : ℝ) := by
  have hϕ_ne : ϕ ≠ 0 := by
    intro h0
    subst h0
    simp at hq
  refine ⟨fun h ↦ h.2 q hq, fun h ↦ ⟨fun h0 ↦ absurd h0 hϕ_ne, fun q' hq' ↦ ?_⟩⟩
  have hqq' : q = q' := WithTop.coe_inj.mp (hq.symm.trans hq')
  subst hqq'
  exact h

/-- If `(1 : WithTop ℚ) ≤ puiseuxOrder ϕ` and `HasPuiseuxOrderAsymptotic ϕ arc`, then `|arc y|`
is linearly bounded `|arc y| ≤ C * y` on some small interval `Set.Ioo 0 δ`. -/
theorem HasPuiseuxOrderAsymptotic.exists_abs_le_linear {ϕ : PuiseuxSeries} {arc : ℝ → ℝ}
    (hord : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hasymp : HasPuiseuxOrderAsymptotic ϕ arc) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y ∈ Set.Ioo 0 δ, |arc y| ≤ C * y := by
  by_cases hϕ : ϕ = 0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hasymp.1 hϕ))
    refine ⟨1, r, zero_lt_one, hr, fun y hy ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact hy.2
    have hy0 : arc y = 0 := hball hy_ball hy.1
    rw [hy0, abs_zero]
    linarith [hy.1]
  · obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hϕ
    have hq1 : (1 : ℚ) ≤ q := WithTop.coe_le_coe.mp (hq ▸ hord)
    obtain ⟨C₁, C₂, δ₀, hC₁, hC₁₂, hδ₀, hbound⟩ := hasymp.2 q hq
    refine ⟨C₂, min δ₀ 1, hC₁.trans_le hC₁₂, lt_min hδ₀ zero_lt_one, fun y hy ↦ ?_⟩
    have hyδ₀ : y ∈ Set.Ioo 0 δ₀ := ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hy1 : y ≤ 1 := le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))
    have hrpow : y ^ (q : ℝ) ≤ y := by
      have hle := Real.rpow_le_rpow_of_exponent_ge hy.1 hy1 (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)
      simpa using hle
    calc |arc y| ≤ C₂ * y ^ (q : ℝ) := (hbound y hyδ₀).2
      _ ≤ C₂ * y := mul_le_mul_of_nonneg_left hrpow (hC₁.trans_le hC₁₂).le

/-- Two-sided power bound for `y ↦ g (y ^ (1 / N))` near `0⁺` when `g` is analytic at `0` with
finite vanishing order `n`. -/
private theorem analyticAt_rpow_two_sided_bound {N : ℕ+} {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    {n : ℕ} (hord : analyticOrderAt g 0 = (n : ℕ∞)) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
      ∀ y ∈ Set.Ioo 0 δ,
        C₁ * y ^ (((n : ℚ) / (N : ℚ) : ℚ) : ℝ) ≤ |g (y ^ ((1 : ℝ) / (N : ℝ)))| ∧
          |g (y ^ ((1 : ℝ) / (N : ℝ)))| ≤ C₂ * y ^ (((n : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
  have hne_top : analyticOrderAt g 0 ≠ ⊤ := by simp [hord]
  have hnat : analyticOrderNatAt g 0 = n := by
    have hcast : ((analyticOrderNatAt g 0 : ℕ) : ℕ∞) = (n : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt hne_top).trans hord
    exact Nat.cast_injective hcast
  have htheta : g =Θ[𝓝 (0 : ℝ)] fun z ↦ z ^ n := by
    simpa [hnat] using hg.isTheta_pow_sub hne_top
  obtain ⟨c₂, hc₂_ev⟩ := htheta.1.bound
  obtain ⟨c₁', hc₁'_ev⟩ := htheta.2.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hc₂_ev.and hc₁'_ev)
  let B₁ : ℝ := max c₁' 1
  let B₂ : ℝ := max c₂ 1
  have hB₁ : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB₂ : 0 < B₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₁ : ℝ := 1 / B₁
  let C₂ : ℝ := max B₂ C₁
  have hC₁ : 0 < C₁ := one_div_pos.mpr hB₁
  have hC₁₂ : C₁ ≤ C₂ := le_max_right _ _
  refine ⟨C₁, C₂, min (r ^ (N : ℕ)) 1, hC₁, hC₁₂,
    lt_min (pow_pos hr (N : ℕ)) zero_lt_one, fun y hy ↦ ?_⟩
  set z : ℝ := y ^ ((1 : ℝ) / (N : ℝ))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hy.1 _
  have hz_pow_N : z ^ (N : ℕ) = y := by
    calc z ^ (N : ℕ) = y ^ (((1 : ℝ) / (N : ℝ)) * ((N : ℕ) : ℝ)) :=
          (Real.rpow_mul_natCast hy.1.le ((1 : ℝ) / (N : ℝ)) (N : ℕ)).symm
      _ = y ^ (1 : ℝ) := by
          have hN_ne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
          congr 1
          field_simp [hN_ne]
      _ = y := Real.rpow_one y
  have hz_lt_r : z < r := by
    by_contra hge
    push Not at hge
    have hpow_ge : r ^ (N : ℕ) ≤ z ^ (N : ℕ) := pow_le_pow_left₀ hr.le hge (N : ℕ)
    rw [hz_pow_N] at hpow_ge
    linarith [lt_of_lt_of_le hy.2 (min_le_left _ _)]
  have hz_dist : dist z 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact hz_lt_r
  obtain ⟨hup_raw, hlo_raw⟩ := hball hz_dist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hz_pos] at hup_raw hlo_raw
  have hz_pow_n : z ^ n = y ^ (((n : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
    calc z ^ n = y ^ (((1 : ℝ) / (N : ℝ)) * (n : ℝ)) :=
          (Real.rpow_mul_natCast hy.1.le ((1 : ℝ) / (N : ℝ)) n).symm
      _ = y ^ (((n : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
          congr 1
          push_cast
          ring
  rw [← hz_pow_n]
  refine ⟨?_, ?_⟩
  · have h1 : z ^ n ≤ B₁ * |g z| :=
      hlo_raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hB₁]
    exact h1
  · have h2 : |g z| ≤ B₂ * z ^ n :=
      hup_raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hz_pos.le _))
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hz_pos.le _))

/-- If `N : ℕ+`, `g : ℝ → ℝ` is analytic at `0`, and `ϕ` is a nonzero Puiseux series supported on
`{ (k : ℚ) / N | k : ℕ }` whose `(k / N)`-th coefficient equals the `k`-th Taylor coefficient
of `g` at `0`, then `y ↦ g (y ^ (1 / N))` satisfies `HasPuiseuxOrderAsymptotic ϕ`. -/
theorem hasPuiseuxOrderAsymptotic_of_analyticAt_comp_rpow {N : ℕ+} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) {ϕ : PuiseuxSeries} (hϕ_ne : ϕ ≠ 0)
    (hsupp : (ϕ : HahnSeries ℚ ℂ).support ⊆ {(k : ℚ) / (N : ℚ) | k : ℕ})
    (hcoeff : ∀ k : ℕ,
      puiseuxCoeff ϕ ((k : ℚ) / (N : ℚ)) = ((iteratedDeriv k g 0 / k.factorial : ℝ) : ℂ)) :
    HasPuiseuxOrderAsymptotic ϕ (fun y ↦ g (y ^ ((1 : ℝ) / (N : ℝ)))) := by
  obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hϕ_ne
  obtain ⟨hq_ne, hq_lt⟩ := puiseuxOrder_eq_coe_iff.mp hq
  have hq_mem : q ∈ (ϕ : HahnSeries ℚ ℂ).support := by
    rw [HahnSeries.mem_support]
    exact hq_ne
  obtain ⟨n, hn⟩ := hsupp hq_mem
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr N.pos
  have hderiv_lt : ∀ k < n, iteratedDeriv k g 0 = 0 := by
    intro k hk
    have hlt_q : (k : ℚ) / (N : ℚ) < q := by
      rw [← hn]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) hN_pos
    have hc0 : puiseuxCoeff ϕ ((k : ℚ) / (N : ℚ)) = 0 := hq_lt _ hlt_q
    rw [hcoeff k, Complex.ofReal_eq_zero, div_eq_zero_iff] at hc0
    exact hc0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hderiv_n : iteratedDeriv n g 0 ≠ 0 := by
    intro hdn0
    apply hq_ne
    rw [← hn, hcoeff n, hdn0, zero_div, Complex.ofReal_zero]
  have hang_ord : analyticOrderAt g 0 = (n : ℕ∞) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg]
    exact ⟨hderiv_lt, hderiv_n⟩
  rw [hasPuiseuxOrderAsymptotic_of_order_eq hq]
  simpa [hn] using analyticAt_rpow_two_sided_bound (N := N) hg hang_ord

/-! ### 3. Distance Asymptotic Along an Arc (Lemma 2.4) -/

/-- If `f 0 0 = 0`, then `(0, 0) ∈ zeroLocus2D f` and `zeroLocus2D f` is nonempty. -/
theorem zeroLocus2D_nonempty_of_zero {f : ℝ → ℝ → ℝ} (hf0 : f 0 0 = 0) :
    (zeroLocus2D f).Nonempty :=
  ⟨(0, 0), hf0⟩

/-- **Lemma 2.4 (`\label{distance}`, empty real-root locus case)**:
If $\mathrm{ord}\,\phi \ge 1$ and $f(x, y) \ne 0$ for all $(x, y)$ with $0 < y < \delta_0$ and
$|x| < \delta_0$, then $\mathrm{ord}\,d(\phi, \emptyset) = 1$ and
$d((\phi(y), y), V_f) \asymp y^1$ as $y \to 0^+$. -/
theorem lemma_distance_no_real_roots {f : ℝ → ℝ → ℝ} {ϕ : PuiseuxSeries} {ϕ_eval : ℝ → ℝ}
    (hϕ_ord : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_asymp : HasPuiseuxOrderAsymptotic ϕ ϕ_eval)
    (hf0 : f 0 0 = 0)
    (hno_roots : ∃ δ₀ > 0, ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < δ₀ → |p.1| < δ₀ → f p.1 p.2 ≠ 0) :
    orderDist ϕ ∅ = (1 : ℚ) ∧
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ y ∈ Set.Ioo 0 δ,
          C₁ * y ^ (1 : ℝ) ≤ setDist (ϕ_eval y, y) (zeroLocus2D f) ∧
            setDist (ϕ_eval y, y) (zeroLocus2D f) ≤ C₂ * y ^ (1 : ℝ) := by
  refine ⟨orderDist_empty ϕ, ?_⟩
  obtain ⟨δ₀, hδ₀, hno⟩ := hno_roots
  obtain ⟨M, δ₁, hM, hδ₁, hϕ_lin⟩ := hϕ_asymp.exists_abs_le_linear hϕ_ord
  have hV_ne : (zeroLocus2D f).Nonempty := zeroLocus2D_nonempty_of_zero hf0
  let δ : ℝ := min (min (δ₀ / 2) δ₁) (δ₀ / (M + 2))
  have hδ : 0 < δ :=
    lt_min (lt_min (half_pos hδ₀) hδ₁) (div_pos hδ₀ (by linarith))
  refine ⟨1, M + 1, δ, zero_lt_one, by linarith, hδ, fun y hy ↦ ?_⟩
  have hy_half : y < δ₀ / 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_left _ _)
  have hy_δ₁ : y ∈ Set.Ioo 0 δ₁ :=
    ⟨hy.1, lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_right _ _)⟩
  have hy_div : y < δ₀ / (M + 2) := lt_of_lt_of_le hy.2 (min_le_right _ _)
  have hϕ_y : |ϕ_eval y| ≤ M * y := hϕ_lin y hy_δ₁
  have hMy_lt : (M + 2) * y < δ₀ := (lt_div_iff₀' (by linarith : (0 : ℝ) < M + 2)).mp hy_div
  simp only [Real.rpow_one, one_mul]
  refine ⟨?_, ?_⟩
  · refine le_setDist_of_forall_mem hV_ne fun p hp ↦ ?_
    by_cases hp2_le : p.2 ≤ 0
    · calc y ≤ y - p.2 := by linarith
        _ ≤ |y - p.2| := le_abs_self _
        _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
          abs_sub_le_euclidPt_dist_snd (ϕ_eval y, y) p
    · push Not at hp2_le
      by_cases hp2_ge : δ₀ ≤ p.2
      · calc y ≤ δ₀ - y := by linarith
          _ ≤ p.2 - y := by linarith
          _ ≤ |y - p.2| := abs_sub_comm y p.2 ▸ le_abs_self _
          _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
            abs_sub_le_euclidPt_dist_snd (ϕ_eval y, y) p
      · push Not at hp2_ge
        have hp1_ge : δ₀ ≤ |p.1| := by
          by_contra hp1_lt
          push Not at hp1_lt
          exact hno p hp2_le hp2_ge hp1_lt hp
        calc y ≤ δ₀ - M * y := by nlinarith
          _ ≤ |p.1| - |ϕ_eval y| := by linarith
          _ ≤ |ϕ_eval y - p.1| := by
            rw [abs_sub_comm]
            exact abs_sub_abs_le_abs_sub p.1 (ϕ_eval y)
          _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
            abs_sub_le_euclidPt_dist_fst (ϕ_eval y, y) p
  · calc setDist (ϕ_eval y, y) (zeroLocus2D f)
        ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt (0, 0)) := setDist_le_dist_of_mem hf0
      _ ≤ |ϕ_eval y - 0| + |y - 0| := euclidPt_dist_le_abs_add_abs _ _
      _ = |ϕ_eval y| + y := by rw [sub_zero, sub_zero, abs_of_pos hy.1]
      _ ≤ (M + 1) * y := by linarith

/-- **Lemma 2.4 (`\label{distance}`, nonempty Weierstrass real-root locus case)**:
If $\mathrm{ord}\,\phi \ge 1$, $\mathrm{ord}\,d(\phi, V_f) = q \ge 1$ is realized on a nonempty
finite set `realRoots` of real Newton–Puiseux roots whose branches `β_eval β` are uniformly
Lipschitz on $(0, \delta_0)$ and locally cut out $V_f$ in $\{|x| < \delta_0,\, 0 < y < \delta_0\}$,
then $d((\phi(y), y), V_f) \asymp y^q$ as $y \to 0^+$. -/
theorem lemma_distance_weierstrass_roots {f : ℝ → ℝ → ℝ} {ϕ : PuiseuxSeries} {ϕ_eval : ℝ → ℝ}
    {realRoots : Finset PuiseuxSeries} {q : ℚ} {β_eval : PuiseuxSeries → ℝ → ℝ} {L δ₀ : ℝ}
    (hroots : realRoots.Nonempty) (hϕ_ord : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hord : orderDist ϕ realRoots = (q : WithTop ℚ)) (hq1 : (1 : ℚ) ≤ q)
    (hϕ_asymp : HasPuiseuxOrderAsymptotic ϕ ϕ_eval)
    (hβ_ord : ∀ β ∈ realRoots, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    (hβ_asymp : ∀ β ∈ realRoots, HasPuiseuxOrderAsymptotic (ϕ - β) (fun y ↦ ϕ_eval y - β_eval β y))
    (hδ₀ : 0 < δ₀) (hL0 : 0 ≤ L)
    (hβ_lip : ∀ β ∈ realRoots, ∀ y₁ ∈ Set.Ioo 0 δ₀, ∀ y₂ ∈ Set.Ioo 0 δ₀,
      |β_eval β y₁ - β_eval β y₂| ≤ L * |y₁ - y₂|)
    (hf_weierstrass : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (f x y = 0 ↔ ∃ β ∈ realRoots, x = β_eval β y))
    (hf0 : f 0 0 = 0) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
      ∀ y ∈ Set.Ioo 0 δ,
        C₁ * y ^ (q : ℝ) ≤ setDist (ϕ_eval y, y) (zeroLocus2D f) ∧
          setDist (ϕ_eval y, y) (zeroLocus2D f) ≤ C₂ * y ^ (q : ℝ) := by
  have hβ_sub_ord : ∀ β ∈ realRoots,
      ∃ qβ : ℚ, puiseuxOrder (ϕ - β) = (qβ : WithTop ℚ) ∧ (1 : ℚ) ≤ qβ ∧ qβ ≤ q := by
    intro β hβ
    have hle_sup : puiseuxOrder (ϕ - β) ≤ (q : WithTop ℚ) := by
      rw [← hord, orderDist_of_nonempty hroots]
      exact Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hβ
    have hne0 : ϕ - β ≠ 0 := by
      intro h0
      rw [h0, puiseuxOrder_zero] at hle_sup
      simp at hle_sup
    obtain ⟨qβ, hqβ⟩ := exists_puiseuxOrder_eq_coe hne0
    have h1_le : ((1 : ℚ) : WithTop ℚ) ≤ puiseuxOrder (ϕ - β) := by
      rw [coe_le_puiseuxOrder_iff]
      intro r hr
      rw [puiseuxCoeff_sub, coe_le_puiseuxOrder_iff.mp hϕ_ord r hr,
        coe_le_puiseuxOrder_iff.mp (hβ_ord β hβ) r hr, sub_zero]
    refine ⟨qβ, hqβ, WithTop.coe_le_coe.mp (hqβ ▸ h1_le), WithTop.coe_le_coe.mp (hqβ ▸ hle_sup)⟩
  have hβ_data : ∀ β ∈ realRoots, ∃ qβ : ℚ, ∃ c₁ c₂ δβ : ℝ,
      puiseuxOrder (ϕ - β) = (qβ : WithTop ℚ) ∧ (1 : ℚ) ≤ qβ ∧ qβ ≤ q ∧
        0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δβ ∧
        ∀ y ∈ Set.Ioo 0 δβ,
          c₁ * y ^ (qβ : ℝ) ≤ |ϕ_eval y - β_eval β y| ∧
            |ϕ_eval y - β_eval β y| ≤ c₂ * y ^ (qβ : ℝ) := by
    intro β hβ
    obtain ⟨qβ, hqβ, h1qβ, hqβq⟩ := hβ_sub_ord β hβ
    obtain ⟨c₁, c₂, δβ, hc₁, hc₁₂, hδβ, hb⟩ := (hβ_asymp β hβ).2 qβ hqβ
    exact ⟨qβ, c₁, c₂, δβ, hqβ, h1qβ, hqβq, hc₁, hc₁₂, hδβ, hb⟩
  classical
  choose qβ c₁ c₂ δβ hqβ_eq _ hqβ_le hc₁_pos hc₁_le hc₂_pos hβ_bound using hβ_data
  have hβ₀_ex : ∃ β₀ ∈ realRoots, puiseuxOrder (ϕ - β₀) = (q : WithTop ℚ) := by
    obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ :=
      Finset.exists_mem_eq_sup' hroots (fun γ ↦ puiseuxOrder (ϕ - γ))
    exact ⟨β₀, hβ₀_mem, hβ₀_eq.symm.trans ((orderDist_of_nonempty hroots).symm.trans hord)⟩
  obtain ⟨β₀, hβ₀_mem, hβ₀_ord⟩ := hβ₀_ex
  have hqβ₀ : qβ β₀ hβ₀_mem = q :=
    WithTop.coe_inj.mp ((hqβ_eq β₀ hβ₀_mem).symm.trans hβ₀_ord)
  let S : Finset {β // β ∈ realRoots} := realRoots.attach
  have hS : S.Nonempty := hroots.attach
  let c₁_min : ℝ := S.inf' hS fun x ↦ c₁ x.1 x.2
  let c₂_max : ℝ := S.sup' hS fun x ↦ c₂ x.1 x.2
  let δ_min : ℝ := S.inf' hS fun x ↦ δβ x.1 x.2
  have hc₁_min : 0 < c₁_min := (Finset.lt_inf'_iff hS).mpr fun x _ ↦ hc₁_pos x.1 x.2
  have hδ_min : 0 < δ_min := (Finset.lt_inf'_iff hS).mpr fun x _ ↦ hc₂_pos x.1 x.2
  have hc₁_le_c₂_max : c₁_min ≤ c₂_max := by
    have hmem : (⟨β₀, hβ₀_mem⟩ : {β // β ∈ realRoots}) ∈ S := Finset.mem_attach _ _
    calc c₁_min ≤ c₁ β₀ hβ₀_mem := Finset.inf'_le (fun x ↦ c₁ x.1 x.2) hmem
      _ ≤ c₂ β₀ hβ₀_mem := hc₁_le β₀ hβ₀_mem
      _ ≤ c₂_max := Finset.le_sup' (fun x ↦ c₂ x.1 x.2) hmem
  obtain ⟨M, δ₁, hM, hδ₁, hϕ_lin⟩ := hϕ_asymp.exists_abs_le_linear hϕ_ord
  have hV_ne : (zeroLocus2D f).Nonempty := zeroLocus2D_nonempty_of_zero hf0
  let C₁ : ℝ := min 1 (c₁_min / (L + 1))
  let C₂ : ℝ := c₂_max
  have hC₁ : 0 < C₁ := lt_min zero_lt_one (div_pos hc₁_min (by linarith))
  have hC₁₂ : C₁ ≤ C₂ := by
    have hdiv : c₁_min / (L + 1) ≤ c₁_min := div_le_self hc₁_min.le (by linarith)
    exact (min_le_right _ _).trans (hdiv.trans hc₁_le_c₂_max)
  let δ : ℝ := min (min (min (δ₀ / 2) 1) (min δ₁ δ_min)) (δ₀ / (2 * (M + c₂_max + 1)))
  have hδ : 0 < δ :=
    lt_min (lt_min (lt_min (half_pos hδ₀) zero_lt_one) (lt_min hδ₁ hδ_min))
      (div_pos hδ₀ (by linarith))
  refine ⟨C₁, C₂, δ, hC₁, hC₁₂, hδ, fun y hy ↦ ?_⟩
  have hy_half : y < δ₀ / 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_left _ _))
      (min_le_left _ _)
  have hy_one : y < 1 :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_left _ _))
      (min_le_right _ _)
  have hy_δ₁ : y < δ₁ :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_right _ _))
      (min_le_left _ _)
  have hy_δ_min : y < δ_min :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (min_le_right _ _))
      (min_le_right _ _)
  have hy_div : y < δ₀ / (2 * (M + c₂_max + 1)) := lt_of_lt_of_le hy.2 (min_le_right _ _)
  have hyq_le_y : y ^ (q : ℝ) ≤ y := by
    have hle :=
      Real.rpow_le_rpow_of_exponent_ge hy.1 hy_one.le (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)
    simpa using hle
  have hϕ_y : |ϕ_eval y| ≤ M * y := hϕ_lin y ⟨hy.1, hy_δ₁⟩
  have hsum_lt : 2 * (M + c₂_max + 1) * y < δ₀ :=
    (lt_div_iff₀' (by linarith : (0 : ℝ) < 2 * (M + c₂_max + 1))).mp hy_div
  have hβ₀_mem_S : (⟨β₀, hβ₀_mem⟩ : {β // β ∈ realRoots}) ∈ S := Finset.mem_attach _ _
  have hy_β₀ : y ∈ Set.Ioo 0 (δβ β₀ hβ₀_mem) :=
    ⟨hy.1, hy_δ_min.trans_le (Finset.inf'_le _ hβ₀_mem_S)⟩
  have hβ₀_up : |ϕ_eval y - β_eval β₀ y| ≤ c₂_max * y ^ (q : ℝ) := by
    have hb := (hβ_bound β₀ hβ₀_mem y hy_β₀).2
    rw [hqβ₀] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun x ↦ c₂ x.1 x.2) hβ₀_mem_S) (Real.rpow_nonneg hy.1.le _))
  refine ⟨?_, ?_⟩
  · refine le_setDist_of_forall_mem hV_ne fun p hp ↦ ?_
    by_cases hp2_le : p.2 ≤ 0
    · calc C₁ * y ^ (q : ℝ) ≤ 1 * y :=
            mul_le_mul (min_le_left _ _) hyq_le_y (Real.rpow_nonneg hy.1.le _) zero_le_one
        _ ≤ y - p.2 := by linarith
        _ ≤ |y - p.2| := le_abs_self _
        _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
          abs_sub_le_euclidPt_dist_snd (ϕ_eval y, y) p
    · push Not at hp2_le
      by_cases hp2_ge : δ₀ ≤ p.2
      · calc C₁ * y ^ (q : ℝ) ≤ 1 * y :=
              mul_le_mul (min_le_left _ _) hyq_le_y (Real.rpow_nonneg hy.1.le _) zero_le_one
          _ ≤ δ₀ - y := by linarith
          _ ≤ p.2 - y := by linarith
          _ ≤ |y - p.2| := abs_sub_comm y p.2 ▸ le_abs_self _
          _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
            abs_sub_le_euclidPt_dist_snd (ϕ_eval y, y) p
      · push Not at hp2_ge
        by_cases hp1_ge : δ₀ ≤ |p.1|
        · have hMy_half : M * y < δ₀ / 2 := by nlinarith [hc₁_min, hc₁_le_c₂_max, hy.1]
          calc C₁ * y ^ (q : ℝ) ≤ 1 * y :=
                mul_le_mul (min_le_left _ _) hyq_le_y (Real.rpow_nonneg hy.1.le _) zero_le_one
            _ ≤ δ₀ - M * y := by linarith
            _ ≤ |p.1| - |ϕ_eval y| := by linarith
            _ ≤ |ϕ_eval y - p.1| := by
              rw [abs_sub_comm]
              exact abs_sub_abs_le_abs_sub p.1 (ϕ_eval y)
            _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
              abs_sub_le_euclidPt_dist_fst (ϕ_eval y, y) p
        · push Not at hp1_ge
          obtain ⟨β, hβ_mem, hp1_eq⟩ := (hf_weierstrass p.1 p.2 hp1_ge hp2_le hp2_ge).mp hp
          have hβ_mem_S : (⟨β, hβ_mem⟩ : {β // β ∈ realRoots}) ∈ S := Finset.mem_attach _ _
          have hy_β : y ∈ Set.Ioo 0 (δβ β hβ_mem) :=
            ⟨hy.1, hy_δ_min.trans_le (Finset.inf'_le _ hβ_mem_S)⟩
          have hrpow_β : y ^ (q : ℝ) ≤ y ^ (qβ β hβ_mem : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hy.1 hy_one.le
              (by exact_mod_cast hqβ_le β hβ_mem)
          have hβ_lo : c₁_min * y ^ (q : ℝ) ≤ |ϕ_eval y - β_eval β y| := by
            calc c₁_min * y ^ (q : ℝ) ≤ c₁ β hβ_mem * y ^ (qβ β hβ_mem : ℝ) :=
                  mul_le_mul (Finset.inf'_le _ hβ_mem_S) hrpow_β
                    (Real.rpow_nonneg hy.1.le _) (hc₁_pos β hβ_mem).le
              _ ≤ |ϕ_eval y - β_eval β y| := (hβ_bound β hβ_mem y hy_β).1
          have hlip : |β_eval β y - β_eval β p.2| ≤ L * |y - p.2| :=
            hβ_lip β hβ_mem y ⟨hy.1, by linarith⟩ p.2 ⟨hp2_le, hp2_ge⟩
          have htri : |ϕ_eval y - β_eval β y| ≤
              |ϕ_eval y - p.1| + |β_eval β y - β_eval β p.2| := by
            rw [hp1_eq, abs_sub_comm (β_eval β y) (β_eval β p.2)]
            exact abs_sub_le (ϕ_eval y) (β_eval β p.2) (β_eval β y)
          have hd_bound : c₁_min * y ^ (q : ℝ) ≤
              (L + 1) * dist (euclidPt (ϕ_eval y, y)) (euclidPt p) := by
            calc c₁_min * y ^ (q : ℝ) ≤ |ϕ_eval y - β_eval β y| := hβ_lo
              _ ≤ |ϕ_eval y - p.1| + |β_eval β y - β_eval β p.2| := htri
              _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) + L * |y - p.2| :=
                add_le_add (abs_sub_le_euclidPt_dist_fst (ϕ_eval y, y) p) hlip
              _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) +
                    L * dist (euclidPt (ϕ_eval y, y)) (euclidPt p) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (abs_sub_le_euclidPt_dist_snd (ϕ_eval y, y) p) hL0)
              _ = (L + 1) * dist (euclidPt (ϕ_eval y, y)) (euclidPt p) := by ring
          have hL1 : 0 < L + 1 := by linarith
          calc C₁ * y ^ (q : ℝ) ≤ (c₁_min / (L + 1)) * y ^ (q : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.1.le _)
            _ = (c₁_min * y ^ (q : ℝ)) / (L + 1) := div_mul_eq_mul_div _ _ _
            _ ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt p) := (div_le_iff₀' hL1).mpr hd_bound
  · have hβ₀_abs_lt : |β_eval β₀ y| < δ₀ := by
      have hβ₀_lin : |ϕ_eval y - β_eval β₀ y| ≤ c₂_max * y :=
        hβ₀_up.trans (mul_le_mul_of_nonneg_left hyq_le_y (hc₁_min.le.trans hc₁_le_c₂_max))
      have htri : |β_eval β₀ y| ≤ |ϕ_eval y| + |ϕ_eval y - β_eval β₀ y| := by
        calc |β_eval β₀ y| = |ϕ_eval y - (ϕ_eval y - β_eval β₀ y)| := by ring_nf
          _ ≤ |ϕ_eval y| + |ϕ_eval y - β_eval β₀ y| := abs_sub _ _
      nlinarith [hy.1]
    have hmem_V : (β_eval β₀ y, y) ∈ zeroLocus2D f :=
      (hf_weierstrass (β_eval β₀ y) y hβ₀_abs_lt hy.1 (by linarith)).mpr ⟨β₀, hβ₀_mem, rfl⟩
    calc setDist (ϕ_eval y, y) (zeroLocus2D f)
        ≤ dist (euclidPt (ϕ_eval y, y)) (euclidPt (β_eval β₀ y, y)) :=
          setDist_le_dist_of_mem hmem_V
      _ ≤ |ϕ_eval y - β_eval β₀ y| + |y - y| := euclidPt_dist_le_abs_add_abs _ _
      _ = |ϕ_eval y - β_eval β₀ y| := by simp
      _ ≤ c₂_max * y ^ (q : ℝ) := hβ₀_up

/-- **Lemma 2.4 (`\label{distance}`, unified statement)**:
For any finite set `realRoots` of real Newton–Puiseux roots cutting out $V_f$ in the Weierstrass
box $\{|x| < \delta_0,\, 0 < y < \delta_0\}$, if $\mathrm{ord}\,\phi \ge 1$ and
$\mathrm{ord}\,d(\phi, V_f) = q \ge 1$, then $d((\phi(y), y), V_f) \asymp y^q$ as $y \to 0^+$. -/
theorem lemma_distance {f : ℝ → ℝ → ℝ} {ϕ : PuiseuxSeries} {ϕ_eval : ℝ → ℝ}
    {realRoots : Finset PuiseuxSeries} {q : ℚ} {β_eval : PuiseuxSeries → ℝ → ℝ} {L δ₀ : ℝ}
    (hϕ_ord : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hord : orderDist ϕ realRoots = (q : WithTop ℚ)) (hq1 : (1 : ℚ) ≤ q)
    (hϕ_asymp : HasPuiseuxOrderAsymptotic ϕ ϕ_eval)
    (hβ_ord : ∀ β ∈ realRoots, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    (hβ_asymp : ∀ β ∈ realRoots, HasPuiseuxOrderAsymptotic (ϕ - β) (fun y ↦ ϕ_eval y - β_eval β y))
    (hδ₀ : 0 < δ₀) (hL0 : 0 ≤ L)
    (hβ_lip : ∀ β ∈ realRoots, ∀ y₁ ∈ Set.Ioo 0 δ₀, ∀ y₂ ∈ Set.Ioo 0 δ₀,
      |β_eval β y₁ - β_eval β y₂| ≤ L * |y₁ - y₂|)
    (hf_weierstrass : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (f x y = 0 ↔ ∃ β ∈ realRoots, x = β_eval β y))
    (hf0 : f 0 0 = 0) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
      ∀ y ∈ Set.Ioo 0 δ,
        C₁ * y ^ (q : ℝ) ≤ setDist (ϕ_eval y, y) (zeroLocus2D f) ∧
          setDist (ϕ_eval y, y) (zeroLocus2D f) ≤ C₂ * y ^ (q : ℝ) := by
  by_cases hroots : realRoots.Nonempty
  · exact lemma_distance_weierstrass_roots hroots hϕ_ord hord hq1 hϕ_asymp hβ_ord hβ_asymp
      hδ₀ hL0 hβ_lip hf_weierstrass hf0
  · rw [Finset.not_nonempty_iff_eq_empty] at hroots
    subst hroots
    have hq_eq : q = 1 := WithTop.coe_inj.mp (hord.symm.trans (orderDist_empty ϕ))
    subst hq_eq
    simp only [Rat.cast_one]
    refine (lemma_distance_no_real_roots hϕ_ord hϕ_asymp hf0
      ⟨δ₀, hδ₀, fun p hp2_pos hp2_lt hp1 ↦ ?_⟩).2
    intro hfp
    obtain ⟨β, hβ_mem, _⟩ := (hf_weierstrass p.1 p.2 hp1 hp2_pos hp2_lt).mp hfp
    simp at hβ_mem

end Papers.arxiv_2603_15532
