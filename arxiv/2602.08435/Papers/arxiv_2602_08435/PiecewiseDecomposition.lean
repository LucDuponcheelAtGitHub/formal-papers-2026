module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08435.DeadZoneDescribingFunction
public import Papers.arxiv_2602_08435.RelayDescribingFunction

/-!
# Piecewise Nonlinearity Decomposition and Algorithm 1 for Describing Functions

This module formalizes Section III of Davide Tebaldi and Roberto Zanasi, *An Approach for the
Qualitative Graphical Representation of the Describing Function in Nonlinear Systems Stability
Analysis* (`arXiv:2602.08435v1`), under standard Lean axioms.

Any odd piecewise-affine static nonlinearity $y(x)$ with discontinuities at positive thresholds
$0 < X_1 < X_2 < \dots < X_r$ decomposes off the breakpoints into an ideal origin relay
$y_r^0(q_0, x)$, an initial linear term $m_0 x$, and a finite sum of dead-zone nonlinearities
$y_d(\delta m_j, X_j, x)$ and relay-with-threshold nonlinearities $y_r(Y_j, X_j, x)$. By almost
everywhere agreement on $(0, \pi/2)$ and superposition of the quarter-period describing function
integral, the describing function $F(X)$ decomposes into the corresponding sum of closed-form
dead-zone describing functions $F_d(\delta m_j, X_j, X)$ and relay describing functions
$F_r(Y_j, X_j, X)$ (plus $\frac{4 q_0}{\pi X}$ when $q_0 \neq 0$).

## Main declarations

* `Papers.arxiv_2602_08435.piecewiseLowerBound`,
  `Papers.arxiv_2602_08435.IsOddPiecewiseAffine`,
  `Papers.arxiv_2602_08435.piecewiseAffineJump`,
  `Papers.arxiv_2602_08435.piecewiseAffineDecomp`,
  `Papers.arxiv_2602_08435.IsOddPiecewiseAffine.eq_decomp_off_breakpoints`,
  `Papers.arxiv_2602_08435.IsOddPiecewiseAffine.describingFunction_eq`: Non-tautological
  formulation of Property 1 proving that any odd piecewise-affine nonlinearity $y : \mathbb{R} \to
  \mathbb{R}$ agrees off its breakpoints with its canonical origin-relay, linear, dead-zone, and
  relay-with-threshold decomposition, and has the corresponding closed-form describing function.
* `Papers.arxiv_2602_08435.PiecewiseNonlinearity`: Constructive parameterization of an odd
  piecewise-affine static nonlinearity with $r$ strictly increasing positive thresholds
  $0 < X_1 < \dots < X_r$, initial slope $m_0$, slope changes $\delta m_j = m_j - m_{j-1}$, and
  discontinuity jumps $Y_j$, together with `segmentSlope`, `segmentIntercept`,
  `isOddPiecewiseAffine`, `eval`, `exactDF`, `describingFunction_eval`, `continuous_exactDF`, and
  `tendsto_exactDF_atTop`.
* `Papers.arxiv_2602_08435.fig4Nonlinearity`,
  `Papers.arxiv_2602_08435.fig4Nonlinearity_eval_eq`,
  `Papers.arxiv_2602_08435.describingFunction_fig4Nonlinearity`: Concrete 4-threshold
  piecewise nonlinearity from the case study of Fig. 4 ($\mathbf{x} = [2, 5, 5, 9, 9, 13, 19]$,
  $\mathbf{y} = [0, 4, 2, 4, 6, 6, 8]$), its 6-term decomposition into four dead zones and two
  relays, endpoint/limit evaluations, 6-term describing function, and asymptotic limit $1/3$.
* `Papers.arxiv_2602_08435.algo1Step`, `Papers.arxiv_2602_08435.algo1DescribingFunction`,
  `Papers.arxiv_2602_08435.algo1DescribingFunction_eq_exactDF`,
  `Papers.arxiv_2602_08435.algo1DescribingFunction_eq_describingFunction`: Iterative breakpoint
  algorithm computing the describing function vector $\mathbf{F}(\mathbf{X})$ on a grid of input
  amplitudes $\mathbf{X}$ and its exactness theorem.
* `Papers.arxiv_2602_08435.algo1LiteralAux`, `Papers.arxiv_2602_08435.algo1Literal`,
  `Papers.arxiv_2602_08435.algo1Literal_fig4_eq`,
  `Papers.arxiv_2602_08435.tendsto_algo1Literal_fig4_atTop`,
  `Papers.arxiv_2602_08435.algo1Literal_fig4_ne_exactDF`: Formalization of the literal vertex
  deletion order in Algorithm 1 and proof that on the Fig. 4 vertices it converges to $1/2 \neq
  1/3$ and disagrees with `fig4Nonlinearity.exactDF`.
* `Papers.arxiv_2602_08435.algo1VertexListAux`, `Papers.arxiv_2602_08435.algo1VertexList`,
  `Papers.arxiv_2602_08435.algo1VertexList_fig4_eq_exactDF`,
  `Papers.arxiv_2602_08435.algo1VertexList_fig4_eq_describingFunction`: Repaired vertex-list
  algorithm computing pre-jump slopes before advancing past discontinuities, proven exact on the
  Fig. 4 vertices.

## Source correspondence

* Section III:
  - Property 1 -> `IsOddPiecewiseAffine`, `piecewiseAffineDecomp`,
    `IsOddPiecewiseAffine.eq_decomp_off_breakpoints`,
    `IsOddPiecewiseAffine.describingFunction_eq`,
    `IsOddPiecewiseAffine.describingFunction_eq_of_origin_continuous`,
    `IsOddPiecewiseAffine.describingFunction_of_lt_first`, `PiecewiseNonlinearity`,
    `PiecewiseNonlinearity.isOddPiecewiseAffine`, `PiecewiseNonlinearity.eval`,
    `PiecewiseNonlinearity.exactDF`, `PiecewiseNonlinearity.describingFunction_eval`,
    `PiecewiseNonlinearity.describingFunction_eval_of_m₀_eq_zero`.
  - Case study of Fig. 4 -> `fig4X`, `fig4m1`, `fig4m2`, `fig4m3`, `fig4m4`, `fig4m21`,
    `fig4m32`, `fig4m43`, `fig4Y2`, `fig4Y3`, `fig4Nonlinearity`,
    `fig4Nonlinearity_eval_eq`, `describingFunction_fig4Nonlinearity`,
    `tendsto_describingFunction_fig4Nonlinearity_atTop`.
  - Algorithm 1 -> `algo1Step`,
    `algo1Step_apply_eq_add_df`, `algo1DescribingFunction`,
    `algo1DescribingFunction_eq_exactDF`, `algo1DescribingFunction_eq_describingFunction`,
    `algo1Literal`, `algo1Literal_fig4_ne_exactDF`, `algo1VertexList`,
    `algo1VertexList_fig4_eq_exactDF`, `algo1VertexList_fig4_eq_describingFunction`.
-/

public section

namespace Papers.arxiv_2602_08435

open MeasureTheory intervalIntegral Filter Topology

/-! ### Auxiliary Integrability Lemma for Relay Components -/

/-- Interval integrability of the relay describing-function integrand on $[0, \pi/2]$ for any
real amplitude $X \in \mathbb{R}$ when $X_1 > 0$. -/
private theorem intervalIntegrable_relayNonlinearity_any (Y₁ : ℝ) {X₁ : ℝ}
    (hX₁ : 0 < X₁) (X : ℝ) :
    IntervalIntegrable (fun θ ↦ relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2) := by
  rcases lt_trichotomy X 0 with hlt | rfl | hgt
  · have hpos : 0 < -X := neg_pos.mpr hlt
    have hInt := intervalIntegrable_relayNonlinearity Y₁ hX₁ hpos
    have h_eq : (fun θ ↦ relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ) =
        fun θ ↦ -(relayNonlinearity Y₁ X₁ ((-X) * Real.sin θ) * Real.sin θ) := by
      ext θ
      have harg : X * Real.sin θ = -((-X) * Real.sin θ) := by ring
      rw [harg, (relayNonlinearity_odd Y₁ hX₁).neg_apply ((-X) * Real.sin θ)]
      ring
    rw [h_eq]
    exact hInt.neg
  · have h_zero : (fun θ ↦ relayNonlinearity Y₁ X₁ ((0 : ℝ) * Real.sin θ) * Real.sin θ) =
        fun _ ↦ (0 : ℝ) := by
      ext θ
      have habs : |(0 : ℝ)| < X₁ := by simpa using hX₁
      simp [relayNonlinearity_of_abs_lt Y₁ habs]
    rw [h_zero]
    exact IntervalIntegrable.zero
  · exact intervalIntegrable_relayNonlinearity Y₁ hX₁ hgt

private theorem intervalIntegrable_add_mul_sin {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f θ * Real.sin θ) volume a b)
    (hg : IntervalIntegrable (fun θ ↦ g θ * Real.sin θ) volume a b) :
    IntervalIntegrable (fun θ ↦ (f θ + g θ) * Real.sin θ) volume a b := by
  simpa only [add_mul] using hf.add hg

private theorem intervalIntegrable_sum_mul_sin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (fun θ ↦ f i θ * Real.sin θ) volume a b) :
    IntervalIntegrable (fun θ ↦ (∑ i ∈ s, f i θ) * Real.sin θ) volume a b := by
  have h := IntervalIntegrable.sum s hf
  convert h using 1
  ext θ
  simp [Finset.sum_mul]

/-! ### Non-Tautological Decomposition of Arbitrary Odd Piecewise-Affine Nonlinearities -/

/-- Lower endpoint of the $k$-th positive open segment induced by breakpoints
$X : \mathrm{Fin}\, r \to \mathbb{R}$: $0$ for $k = 0$ and $X_{k-1}$ for $k > 0$. -/
def piecewiseLowerBound {r : ℕ} (X : Fin r → ℝ) (k : Fin (r + 1)) : ℝ :=
  if hk : k.1 = 0 then 0 else X ⟨k.1 - 1, by omega⟩

theorem piecewiseLowerBound_def {r : ℕ} (X : Fin r → ℝ) (k : Fin (r + 1)) :
    piecewiseLowerBound X k = if hk : k.1 = 0 then 0 else X ⟨k.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem piecewiseLowerBound_zero {r : ℕ} (X : Fin r → ℝ) :
    piecewiseLowerBound X 0 = 0 := by
  simp [piecewiseLowerBound]

@[simp, grind =]
theorem piecewiseLowerBound_succ {r : ℕ} (X : Fin r → ℝ) (j : Fin r) :
    piecewiseLowerBound X j.succ = X j := by
  simp [piecewiseLowerBound]

/-- Predicate asserting that an odd static nonlinearity $y : \mathbb{R} \to \mathbb{R}$ agrees
with the affine map $x \mapsto m_k x + q_k$ on each open positive segment $(X_{k-1}, X_k)$ (with
$X_0 = 0$ and $X_{r+1} = +\infty$). -/
def IsOddPiecewiseAffine {r : ℕ} (y : ℝ → ℝ) (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) : Prop :=
  IsSymmetricNonlinearity y ∧
    ∀ (k : Fin (r + 1)) (x : ℝ), piecewiseLowerBound X k < x →
      (∀ hk : k.1 < r, x < X ⟨k.1, hk⟩) → y x = m k * x + q k

theorem isOddPiecewiseAffine_def {r : ℕ} (y : ℝ → ℝ) (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) :
    IsOddPiecewiseAffine y X m q =
      (IsSymmetricNonlinearity y ∧
        ∀ (k : Fin (r + 1)) (x : ℝ), piecewiseLowerBound X k < x →
          (∀ hk : k.1 < r, x < X ⟨k.1, hk⟩) → y x = m k * x + q k) := by rfl

@[grind =]
theorem isOddPiecewiseAffine_iff {r : ℕ} (y : ℝ → ℝ) (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) :
    IsOddPiecewiseAffine y X m q ↔
      IsSymmetricNonlinearity y ∧
        ∀ (k : Fin (r + 1)) (x : ℝ), piecewiseLowerBound X k < x →
          (∀ hk : k.1 < r, x < X ⟨k.1, hk⟩) → y x = m k * x + q k :=
  Iff.rfl

/-- Right-minus-left jump discontinuity at threshold $X_j$ between consecutive affine segments
$m_j x + q_j$ and $m_{j+1} x + q_{j+1}$:
$(m_{j+1} X_j + q_{j+1}) - (m_j X_j + q_j)$. -/
def piecewiseAffineJump {r : ℕ} (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) (j : Fin r) : ℝ :=
  (m j.succ * X j + q j.succ) - (m j.castSucc * X j + q j.castSucc)

theorem piecewiseAffineJump_def {r : ℕ} (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) (j : Fin r) :
    piecewiseAffineJump X m q j =
      (m j.succ * X j + q j.succ) - (m j.castSucc * X j + q j.castSucc) := by rfl

/-- Canonical decomposition of an odd piecewise-affine nonlinearity into an ideal origin relay
$y_r^0(q_0, x)$, an initial linear slope $m_0 x$, and $r$ pairs of dead-zone and
relay-with-threshold components at thresholds $X_j$. -/
noncomputable def piecewiseAffineDecomp {r : ℕ} (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ)
    (x : ℝ) : ℝ :=
  originRelayNonlinearity (q 0) x + m 0 * x +
    ∑ j : Fin r,
      (deadZoneNonlinearity (m j.succ - m j.castSucc) (X j) x +
        relayNonlinearity (piecewiseAffineJump X m q j) (X j) x)

theorem piecewiseAffineDecomp_def {r : ℕ} (X : Fin r → ℝ) (m q : Fin (r + 1) → ℝ) (x : ℝ) :
    piecewiseAffineDecomp X m q x =
      originRelayNonlinearity (q 0) x + m 0 * x +
        ∑ j : Fin r,
          (deadZoneNonlinearity (m j.succ - m j.castSucc) (X j) x +
            relayNonlinearity (piecewiseAffineJump X m q j) (X j) x) := by rfl

/-- The canonical decomposition `piecewiseAffineDecomp X m q` is odd whenever all thresholds
$X_j$ are strictly positive. -/
theorem piecewiseAffineDecomp_odd {r : ℕ} {X : Fin r → ℝ} (hX_pos : ∀ j, 0 < X j)
    (m q : Fin (r + 1) → ℝ) :
    IsSymmetricNonlinearity (piecewiseAffineDecomp X m q) := by
  unfold piecewiseAffineDecomp
  have h_lin : IsSymmetricNonlinearity (fun x ↦ m 0 * x) :=
    (isSymmetricNonlinearity_iff _).mpr fun x ↦ by ring
  refine ((originRelayNonlinearity_odd (q 0)).add h_lin).add ?_
  refine IsSymmetricNonlinearity.sum Finset.univ fun j _ ↦ ?_
  exact (deadZoneNonlinearity_odd (m j.succ - m j.castSucc) (hX_pos j).le).add
    (relayNonlinearity_odd (piecewiseAffineJump X m q j) (hX_pos j))

/-- Every point $x$ avoiding a strictly increasing finite sequence $X_0 < \dots < X_{r-1}$ falls
into a unique segment index $k \in \{0, \dots, r\}$ separating thresholds below $x$ from
thresholds above $x$. -/
private theorem exists_segment_of_strictMono {r : ℕ} {X : Fin r → ℝ} (hX_mono : StrictMono X)
    {x : ℝ} (hxX : ∀ j : Fin r, x ≠ X j) :
    ∃ k : Fin (r + 1), (∀ j : Fin r, j.1 < k.1 → X j < x) ∧ (∀ j : Fin r, k.1 ≤ j.1 → x < X j) := by
  induction r with
  | zero =>
    exact ⟨0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ r ih =>
    rcases lt_or_gt_of_ne (hxX (Fin.last r)) with hlt | hgt
    · obtain ⟨k, hlo, hhi⟩ :=
        ih (fun i j hij ↦ hX_mono (Fin.castSucc_lt_castSucc_iff.mpr hij))
          (fun j ↦ hxX j.castSucc)
      refine ⟨k.castSucc, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hjr : j.1 < r := lt_of_lt_of_le hj (Nat.le_of_lt_succ k.2)
        exact hlo ⟨j.1, hjr⟩ hj
      · by_cases hlast : j.1 = r
        · have hj_eq : j = Fin.last r := Fin.ext hlast
          simpa [hj_eq] using hlt
        · have hjr : j.1 < r := by omega
          exact hhi ⟨j.1, hjr⟩ hj
    · refine ⟨Fin.last (r + 1), fun j _ ↦ ?_, fun j hj ↦ ?_⟩
      · exact lt_of_le_of_lt (hX_mono.monotone (Fin.le_last j)) hgt
      · exfalso; exact absurd hj (not_le.mpr j.2)

/-- Telescoping identity on initial segments of `Fin (r + 1)`:
$f(0) + \sum_{j < k} (f(j+1) - f(j)) = f(k)$. -/
private theorem fin_telescope_filter {r : ℕ} (f : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    f 0 + ∑ j : Fin r with j.1 < k.1, (f j.succ - f j.castSucc) = f k := by
  classical
  rcases k with ⟨n, hn⟩
  induction n with
  | zero =>
    have hempty : Finset.filter (fun j : Fin r ↦ j.1 < 0) Finset.univ = ∅ := by
      ext j; simp
    rw [hempty, Finset.sum_empty, add_zero]
    rfl
  | succ n ih =>
    have hn' : n < r + 1 := Nat.lt_of_succ_lt hn
    have hnr : n < r := Nat.lt_of_succ_lt_succ hn
    have hfilter :
        Finset.filter (fun j : Fin r ↦ j.1 < n + 1) Finset.univ =
          insert ⟨n, hnr⟩ (Finset.filter (fun j : Fin r ↦ j.1 < n) Finset.univ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : ⟨n, hnr⟩ ∉ Finset.filter (fun j : Fin r ↦ j.1 < n) Finset.univ := by
      simp
    rw [hfilter, Finset.sum_insert hnotmem]
    have hih := ih hn'
    have hcast : (⟨n, hnr⟩ : Fin r).castSucc = ⟨n, hn'⟩ := rfl
    have hsucc : (⟨n, hnr⟩ : Fin r).succ = ⟨n + 1, hn⟩ := rfl
    rw [hcast, hsucc]
    linarith

/-- Any odd piecewise-affine static nonlinearity $y : \mathbb{R} \to \mathbb{R}$ agrees off the
origin and breakpoints $\pm X_j$ with its canonical decomposition into an origin relay, initial
linear term, dead-zone components, and relay-with-threshold components. -/
theorem IsOddPiecewiseAffine.eq_decomp_off_breakpoints {r : ℕ} {y : ℝ → ℝ} {X : Fin r → ℝ}
    {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) {x : ℝ} (hx0 : x ≠ 0)
    (hxX : ∀ j : Fin r, x ≠ X j ∧ x ≠ -X j) :
    y x = piecewiseAffineDecomp X m q x := by
  have hpos_case : ∀ {u : ℝ}, 0 < u → (∀ j : Fin r, u ≠ X j) →
      y u = piecewiseAffineDecomp X m q u := by
    intro u hu huX
    obtain ⟨k, hlo, hhi⟩ := exists_segment_of_strictMono hX_mono huX
    have hlb : piecewiseLowerBound X k < u := by
      unfold piecewiseLowerBound
      split_ifs with hk0
      · exact hu
      · exact hlo ⟨k.1 - 1, by omega⟩ (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
    have hub : ∀ hk : k.1 < r, u < X ⟨k.1, hk⟩ := fun hk ↦ hhi ⟨k.1, hk⟩ le_rfl
    have hyu : y u = m k * u + q k := hy.2 k u hlb hub
    rw [hyu, piecewiseAffineDecomp_def, originRelayNonlinearity_of_pos (q 0) hu]
    classical
    have hterm :
        (∑ j : Fin r,
          (deadZoneNonlinearity (m j.succ - m j.castSucc) (X j) u +
            relayNonlinearity (piecewiseAffineJump X m q j) (X j) u)) =
        ∑ j : Fin r with j.1 < k.1,
          ((m j.succ * u + q j.succ) - (m j.castSucc * u + q j.castSucc)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < k.1)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬j.1 < k.1),
            (deadZoneNonlinearity (m j.succ - m j.castSucc) (X j) u +
              relayNonlinearity (piecewiseAffineJump X m q j) (X j) u)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hlt : |u| < X j := by
          rw [abs_of_pos hu]
          exact hhi j hj
        rw [deadZoneNonlinearity_of_abs_le _ hlt.le, relayNonlinearity_of_abs_lt _ hlt, add_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hXj_lt : X j < u := hlo j hj
      rw [deadZoneNonlinearity_of_gt _ hXj_lt, relayNonlinearity_of_ge _ hXj_lt.le,
        piecewiseAffineJump_def]
      ring
    rw [hterm]
    have htel := fin_telescope_filter (fun i : Fin (r + 1) ↦ m i * u + q i) k
    linarith
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have hneg_X : ∀ j : Fin r, -x ≠ X j := fun j h ↦ (hxX j).2 (by linarith)
    have h1 := hpos_case hneg_pos hneg_X
    have h2 := hy.1.neg_apply x
    have h3 := (piecewiseAffineDecomp_odd hX_pos m q).neg_apply x
    linarith
  · exact hpos_case hx_pos (fun j ↦ (hxX j).1)

/-- Closed-form describing function of any odd piecewise-affine static nonlinearity $y$ with
strictly increasing positive thresholds $0 < X_1 < \dots < X_r$: for all $X_{\mathrm{amp}} > 0$,
$F(X_{\mathrm{amp}})$ is the sum of the origin-relay describing function
$\frac{4 q_0}{\pi X_{\mathrm{amp}}}$, the initial slope $m_0$, and the $r$ dead-zone and
relay-with-threshold describing functions at thresholds $X_j$. -/
theorem IsOddPiecewiseAffine.describingFunction_eq {r : ℕ} {y : ℝ → ℝ} {X : Fin r → ℝ}
    {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) {X_amp : ℝ} (hX_amp : 0 < X_amp) :
    describingFunction y X_amp =
      4 * q 0 / (Real.pi * X_amp) + m 0 +
        ∑ j : Fin r,
          (deadZoneDF (m j.succ - m j.castSucc) (X j) X_amp +
            relayDF (piecewiseAffineJump X m q j) (X j) X_amp) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_ae : ∀ᵐ θ ∂volume, ∀ j : Fin r, θ ≠ Real.arcsin (X j / X_amp) :=
    ae_all_iff.mpr fun j ↦ by rw [ae_iff]; simp
  have h_df_eq : describingFunction y X_amp =
      describingFunction (piecewiseAffineDecomp X m q) X_amp := by
    rw [describingFunction_def, describingFunction_def]
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine h_ae.mono fun θ hθ hmem ↦ ?_
    rw [Set.uIoc_of_le (by positivity)] at hmem
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2])
    have hx_pos : 0 < X_amp * Real.sin θ := mul_pos hX_amp hsin_pos
    have hxX : ∀ j : Fin r, X_amp * Real.sin θ ≠ X j ∧ X_amp * Real.sin θ ≠ -X j := by
      intro j
      refine ⟨fun heq ↦ ?_, by linarith [hX_pos j]⟩
      have hsin_eq : Real.sin θ = X j / X_amp := by
        rw [eq_div_iff hX_amp.ne']; linarith
      have harcsin : Real.arcsin (X j / X_amp) = θ := by
        rw [← hsin_eq]
        exact Real.arcsin_sin (by linarith [hmem.1]) hmem.2
      exact hθ j harcsin.symm
    rw [hy.eq_decomp_off_breakpoints hX_pos hX_mono hx_pos.ne' hxX]
  rw [h_df_eq]
  unfold piecewiseAffineDecomp
  have hInt_orig := intervalIntegrable_originRelayNonlinearity (q 0) hX_amp
  have hInt_lin :
      IntervalIntegrable (fun θ ↦ (m 0 * (X_amp * Real.sin θ)) * Real.sin θ)
        volume 0 (Real.pi / 2) :=
    ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).mul
      Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)
  have hInt_head := intervalIntegrable_add_mul_sin hInt_orig hInt_lin
  have hInt_term : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      IntervalIntegrable
        (fun θ ↦ (deadZoneNonlinearity (m j.succ - m j.castSucc) (X j) (X_amp * Real.sin θ) +
          relayNonlinearity (piecewiseAffineJump X m q j) (X j) (X_amp * Real.sin θ)) *
          Real.sin θ)
        volume 0 (Real.pi / 2) := fun j _ ↦
    intervalIntegrable_add_mul_sin
      (intervalIntegrable_deadZoneNonlinearity _ (hX_pos j).le X_amp 0 (Real.pi / 2))
      (intervalIntegrable_relayNonlinearity _ (hX_pos j) hX_amp)
  have hInt_sum := intervalIntegrable_sum_mul_sin Finset.univ _ hInt_term
  rw [describingFunction_add X_amp hInt_head hInt_sum,
    describingFunction_add X_amp hInt_orig hInt_lin,
    describingFunction_originRelayNonlinearity (q 0) hX_amp,
    describingFunction_linear (m 0) hX_amp.ne',
    describingFunction_sum Finset.univ _ X_amp hInt_term]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [describingFunction_add X_amp
      (intervalIntegrable_deadZoneNonlinearity _ (hX_pos j).le X_amp 0 (Real.pi / 2))
      (intervalIntegrable_relayNonlinearity _ (hX_pos j) hX_amp),
    describingFunction_deadZoneNonlinearity _ (hX_pos j) hX_amp,
    describingFunction_relayNonlinearity _ (hX_pos j) hX_amp]

/-- When the odd piecewise-affine nonlinearity has zero origin offset ($q_0 = 0$), the ideal
origin-relay term vanishes and $F(X_{\mathrm{amp}})$ reduces to $m_0$ plus the dead-zone and
relay-with-threshold describing functions. -/
theorem IsOddPiecewiseAffine.describingFunction_eq_of_origin_continuous {r : ℕ} {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) (hq0 : q 0 = 0) {X_amp : ℝ} (hX_amp : 0 < X_amp) :
    describingFunction y X_amp =
      m 0 +
        ∑ j : Fin r,
          (deadZoneDF (m j.succ - m j.castSucc) (X j) X_amp +
            relayDF (piecewiseAffineJump X m q j) (X j) X_amp) := by
  rw [hy.describingFunction_eq hX_pos hX_mono hX_amp, hq0]
  ring

/-- For input amplitudes strictly below the first positive threshold ($0 < X_{\mathrm{amp}} < X_1$),
all positive-threshold dead-zone and relay describing functions vanish and
$F(X_{\mathrm{amp}}) = \frac{4 q_0}{\pi X_{\mathrm{amp}}} + m_0$. -/
theorem IsOddPiecewiseAffine.describingFunction_of_lt_first {r : ℕ} [NeZero r] {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) {X_amp : ℝ} (hX_amp : 0 < X_amp)
    (hX_lt : X_amp < X 0) :
    describingFunction y X_amp = 4 * q 0 / (Real.pi * X_amp) + m 0 := by
  rw [hy.describingFunction_eq hX_pos hX_mono hX_amp]
  suffices hsum :
      ∑ j : Fin r,
        (deadZoneDF (m j.succ - m j.castSucc) (X j) X_amp +
          relayDF (piecewiseAffineJump X m q j) (X j) X_amp) = 0 by
    rw [hsum, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hlt : X_amp < X j := lt_of_lt_of_le hX_lt (hX_mono.monotone (Fin.zero_le j))
  rw [deadZoneDF_of_lt _ hlt, relayDF_of_lt _ hlt, add_zero]

/-! ### Section III: General Piecewise Nonlinearity with Discontinuities and Property 1 -/

/-- Odd piecewise-affine static nonlinearity $y(x)$ with discontinuities at $r$ strictly increasing
positive thresholds $0 < X_1 < X_2 < \dots < X_r$ (indexed by `Fin r`), initial slope $m_0$ on
$[0, X_1)$, slope changes $\delta m_j = m_j - m_{j-1}$ at threshold $X_j$, and discontinuity jump
amplitudes $Y_j$ at threshold $X_j$. -/
structure PiecewiseNonlinearity (r : ℕ) where
  /-- Strictly positive breakpoint thresholds $X_1, \dots, X_r$. -/
  X : Fin r → ℝ
  /-- Every breakpoint threshold is strictly positive ($0 < X_j$). -/
  hX_pos : ∀ j : Fin r, 0 < X j
  /-- Breakpoint thresholds are strictly increasing ($X_1 < X_2 < \dots < X_r$). -/
  hX_mono : StrictMono X
  /-- Initial slope $m_0$ on the interval $[0, X_1)$. -/
  m₀ : ℝ
  /-- Slope change $\delta m_j = m_j - m_{j-1}$ at threshold $X_j$. -/
  δm : Fin r → ℝ
  /-- Discontinuity jump amplitude $Y_j$ at threshold $X_j$. -/
  Y : Fin r → ℝ

namespace PiecewiseNonlinearity

variable {r : ℕ} (P : PiecewiseNonlinearity r)

theorem X_pos (j : Fin r) : 0 < P.X j :=
  P.hX_pos j

theorem X_nonneg (j : Fin r) : 0 ≤ P.X j :=
  (P.hX_pos j).le

theorem X_ne_zero (j : Fin r) : P.X j ≠ 0 :=
  (P.hX_pos j).ne'

/-- Cumulative slope $m_k = m_0 + \sum_{j < k} \delta m_j$ on the $k$-th linear segment. -/
noncomputable def segmentSlope (k : ℕ) : ℝ :=
  P.m₀ + ∑ j : Fin r with j.1 < k, P.δm j

theorem segmentSlope_def (k : ℕ) :
    P.segmentSlope k = P.m₀ + ∑ j : Fin r with j.1 < k, P.δm j := by rfl

@[simp, grind =]
theorem segmentSlope_zero : P.segmentSlope 0 = P.m₀ := by
  simp [segmentSlope]

theorem segmentSlope_of_ge {k : ℕ} (hk : r ≤ k) :
    P.segmentSlope k = P.m₀ + ∑ j : Fin r, P.δm j := by
  unfold segmentSlope
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  omega

theorem segmentSlope_self :
    P.segmentSlope r = P.m₀ + ∑ j : Fin r, P.δm j :=
  P.segmentSlope_of_ge le_rfl

/-- The difference between consecutive segment slopes $m_{j+1}$ and $m_j$ is $\delta m_j$. -/
@[simp, grind =]
theorem segmentSlope_succ_sub (j : Fin r) :
    P.segmentSlope (j.1 + 1) - P.segmentSlope j.1 = P.δm j := by
  classical
  unfold segmentSlope
  have hfilter :
      Finset.filter (fun i : Fin r ↦ i.1 < j.1 + 1) Finset.univ =
        insert j (Finset.filter (fun i : Fin r ↦ i.1 < j.1) Finset.univ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : j ∉ Finset.filter (fun i : Fin r ↦ i.1 < j.1) Finset.univ := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem]
  ring

/-- Evaluation of the piecewise nonlinear function $y(x)$ decomposed into its initial linear slope
$m_0 x$, dead-zone components $y_d(\delta m_j, X_j, x)$, and relay-with-threshold components
$y_r(Y_j, X_j, x)$. -/
noncomputable def eval (x : ℝ) : ℝ :=
  P.m₀ * x +
    ∑ j : Fin r, (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x)

theorem eval_def (x : ℝ) :
    P.eval x =
      P.m₀ * x +
        ∑ j : Fin r,
          (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x) := by
  rfl

/-- Evaluation of `P.eval` when the initial slope $m_0$ vanishes. -/
theorem eval_of_m₀_eq_zero (hm₀ : P.m₀ = 0) (x : ℝ) :
    P.eval x =
      ∑ j : Fin r,
        (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x) := by
  simp [eval, hm₀]

/-- Every `PiecewiseNonlinearity` satisfies the odd symmetry condition $y(-x) = -y(x)$. -/
theorem eval_odd : IsSymmetricNonlinearity P.eval := by
  unfold eval
  have h_lin : IsSymmetricNonlinearity (fun x ↦ P.m₀ * x) :=
    (isSymmetricNonlinearity_iff _).mpr fun x ↦ by ring
  refine h_lin.add (IsSymmetricNonlinearity.sum Finset.univ fun j _ ↦ ?_)
  exact (deadZoneNonlinearity_odd (P.δm j) (P.X_nonneg j)).add
    (relayNonlinearity_odd (P.Y j) (P.X_pos j))

@[simp, grind =]
theorem eval_neg (x : ℝ) : P.eval (-x) = -P.eval x :=
  P.eval_odd.neg_apply x

@[simp, grind =]
theorem eval_zero : P.eval 0 = 0 :=
  P.eval_odd.map_zero

/-- On the innermost interval $|x| < X_1$, all dead-zone and relay components are inactive and
$y(x) = m_0 x$. -/
theorem eval_of_abs_lt_first [NeZero r] {x : ℝ} (hx : |x| < P.X 0) :
    P.eval x = P.m₀ * x := by
  unfold eval
  suffices hsum :
      ∑ j : Fin r,
        (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x) = 0 by
    rw [hsum, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hX0_le : P.X 0 ≤ P.X j := P.hX_mono.monotone (Fin.zero_le j)
  have hlt : |x| < P.X j := lt_of_lt_of_le hx hX0_le
  rw [deadZoneNonlinearity_of_abs_le (P.δm j) hlt.le,
    relayNonlinearity_of_abs_lt (P.Y j) hlt, add_zero]

/-- Interval integrability of the quarter-period describing-function integrand of `P.eval` on
$[0, \pi/2]$ for all $X \in \mathbb{R}$. -/
theorem intervalIntegrable (X : ℝ) :
    IntervalIntegrable (fun θ ↦ P.eval (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2) := by
  unfold eval
  have h_lin : IntervalIntegrable (fun θ ↦ (P.m₀ * (X * Real.sin θ)) * Real.sin θ)
      volume 0 (Real.pi / 2) :=
    ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).mul
      Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)
  refine intervalIntegrable_add_mul_sin h_lin ?_
  refine intervalIntegrable_sum_mul_sin Finset.univ _ fun j _ ↦ ?_
  exact intervalIntegrable_add_mul_sin
    (intervalIntegrable_deadZoneNonlinearity (P.δm j) (P.X_nonneg j) X 0 (Real.pi / 2))
    (intervalIntegrable_relayNonlinearity_any (P.Y j) (P.X_pos j) X)

/-- Exact closed-form describing function $F(X)$ of the piecewise nonlinear function `P`,
expressed as the linear combination of the initial slope $m_0$ and the dead-zone and
relay-with-threshold describing functions $F_d(\delta m_j, X_j, X) + F_r(Y_j, X_j, X)$. -/
noncomputable def exactDF (X : ℝ) : ℝ :=
  P.m₀ + ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X)

theorem exactDF_def (X : ℝ) :
    P.exactDF X =
      P.m₀ + ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X) := by
  rfl

/-- Closed-form describing function `P.exactDF` when the initial slope $m_0$ vanishes. -/
theorem exactDF_of_m₀_eq_zero (hm₀ : P.m₀ = 0) (X : ℝ) :
    P.exactDF X =
      ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X) := by
  simp [exactDF, hm₀]

/-- For $X > 0$, the integral describing function `describingFunction P.eval X` of any piecewise
nonlinear function with discontinuities equals the linear combination `P.exactDF X` of dead-zone
describing functions $F_d$ and relay-with-threshold describing functions $F_r$. -/
theorem describingFunction_eval {X : ℝ} (hX : 0 < X) :
    describingFunction P.eval X = P.exactDF X := by
  unfold eval exactDF
  have hInt_lin : IntervalIntegrable (fun θ ↦ (P.m₀ * (X * Real.sin θ)) * Real.sin θ)
      volume 0 (Real.pi / 2) :=
    ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).mul
      Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)
  have hInt_term : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      IntervalIntegrable
        (fun θ ↦ (deadZoneNonlinearity (P.δm j) (P.X j) (X * Real.sin θ) +
          relayNonlinearity (P.Y j) (P.X j) (X * Real.sin θ)) * Real.sin θ)
        volume 0 (Real.pi / 2) := fun j _ ↦
    intervalIntegrable_add_mul_sin
      (intervalIntegrable_deadZoneNonlinearity (P.δm j) (P.X_nonneg j) X 0 (Real.pi / 2))
      (intervalIntegrable_relayNonlinearity (P.Y j) (P.X_pos j) hX)
  have hInt_sum := intervalIntegrable_sum_mul_sin Finset.univ _ hInt_term
  rw [describingFunction_add X hInt_lin hInt_sum,
    describingFunction_linear P.m₀ hX.ne',
    describingFunction_sum Finset.univ _ X hInt_term]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [describingFunction_add X
      (intervalIntegrable_deadZoneNonlinearity (P.δm j) (P.X_nonneg j) X 0 (Real.pi / 2))
      (intervalIntegrable_relayNonlinearity (P.Y j) (P.X_pos j) hX),
    describingFunction_deadZoneNonlinearity (P.δm j) (P.X_pos j) hX,
    describingFunction_relayNonlinearity (P.Y j) (P.X_pos j) hX]

/-- Pure dead-zone and relay decomposition of the describing function when the initial slope $m_0$
vanishes. -/
theorem describingFunction_eval_of_m₀_eq_zero (hm₀ : P.m₀ = 0) {X : ℝ} (hX : 0 < X) :
    describingFunction P.eval X =
      ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X) := by
  rw [P.describingFunction_eval hX, P.exactDF_of_m₀_eq_zero hm₀]

/-- The exact describing function `P.exactDF` is continuous on all of $\mathbb{R}$. -/
theorem continuous_exactDF : Continuous P.exactDF := by
  unfold exactDF
  refine continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact (continuous_deadZoneDF (P.δm j) (P.X_pos j)).add
    (continuous_relayDF (P.Y j) (P.X_pos j))

/-- For $X \le 0$, the exact describing function `P.exactDF X` equals the initial slope $m_0$. -/
theorem exactDF_of_nonpos {X : ℝ} (hX : X ≤ 0) :
    P.exactDF X = P.m₀ := by
  unfold exactDF
  suffices hsum :
      ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X) = 0 by
    rw [hsum, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hle : X ≤ P.X j := le_trans hX (P.X_nonneg j)
  rw [deadZoneDF_of_le (P.δm j) (P.X_ne_zero j) hle, relayDF_of_le (P.Y j) hle, add_zero]

/-- On the initial amplitude range $X \le X_1$, all dead-zone and relay describing functions
vanish and `P.exactDF X = P.m₀`. -/
theorem exactDF_of_le_first [NeZero r] {X : ℝ} (hX : X ≤ P.X 0) :
    P.exactDF X = P.m₀ := by
  unfold exactDF
  suffices hsum :
      ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X) = 0 by
    rw [hsum, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hle : X ≤ P.X j := le_trans hX (P.hX_mono.monotone (Fin.zero_le j))
  rw [deadZoneDF_of_le (P.δm j) (P.X_ne_zero j) hle, relayDF_of_le (P.Y j) hle, add_zero]

/-- As $X \to \infty$, the describing function `P.exactDF X` converges to the terminal segment
slope $m_r = m_0 + \sum_{j=1}^r \delta m_j$. -/
theorem tendsto_exactDF_atTop :
    Tendsto P.exactDF atTop (nhds (P.segmentSlope r)) := by
  unfold exactDF
  rw [P.segmentSlope_self]
  have h_sum :
      Tendsto (fun X ↦ ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X))
        atTop (nhds (∑ j : Fin r, P.δm j)) := by
    have h_sum0 :
        Tendsto
          (fun X ↦ ∑ j : Fin r, (deadZoneDF (P.δm j) (P.X j) X + relayDF (P.Y j) (P.X j) X))
          atTop (nhds (∑ j : Fin r, (P.δm j + 0))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        (tendsto_deadZoneDF_atTop (P.δm j) (P.X_pos j)).add
          (tendsto_relayDF_atTop (P.Y j) (P.X j))
    simpa only [add_zero] using h_sum0
  exact tendsto_const_nhds.add h_sum

/-- As $X \to \infty$, the integral describing function `describingFunction P.eval X` converges to
the terminal segment slope $m_r = m_0 + \sum_{j=1}^r \delta m_j$. -/
theorem tendsto_describingFunction_eval_atTop :
    Tendsto (describingFunction P.eval) atTop (nhds (P.segmentSlope r)) := by
  refine P.tendsto_exactDF_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact (P.describingFunction_eval hX).symm

/-- Cumulative affine intercept $q_k = \sum_{j < k} (Y_j - \delta m_j X_j)$ on the $k$-th
positive linear segment, with $q_0 = 0$. -/
noncomputable def segmentIntercept (k : ℕ) : ℝ :=
  ∑ j : Fin r with j.1 < k, (P.Y j - P.δm j * P.X j)

theorem segmentIntercept_def (k : ℕ) :
    P.segmentIntercept k = ∑ j : Fin r with j.1 < k, (P.Y j - P.δm j * P.X j) := by rfl

@[simp, grind =]
theorem segmentIntercept_zero : P.segmentIntercept 0 = 0 := by
  simp [segmentIntercept]

/-- Every `PiecewiseNonlinearity` satisfies `IsOddPiecewiseAffine` with segment slopes
`fun k ↦ P.segmentSlope k.1` and segment intercepts `fun k ↦ P.segmentIntercept k.1` (having
zero origin offset $q_0 = 0$). -/
theorem isOddPiecewiseAffine :
    IsOddPiecewiseAffine P.eval P.X (fun k ↦ P.segmentSlope k.1)
      (fun k ↦ P.segmentIntercept k.1) := by
  refine ⟨P.eval_odd, fun k x hlo hhi ↦ ?_⟩
  have hx_pos : 0 < x := by
    unfold piecewiseLowerBound at hlo
    split_ifs at hlo with hk0
    · exact hlo
    · exact lt_trans (P.X_pos ⟨k.1 - 1, by omega⟩) hlo
  classical
  unfold eval segmentSlope segmentIntercept
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < k.1)]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬j.1 < k.1),
        (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    have hk_lt : k.1 < r := lt_of_le_of_lt hj j.2
    have hlt : |x| < P.X j := by
      rw [abs_of_pos hx_pos]
      exact lt_of_lt_of_le (hhi hk_lt)
        (P.hX_mono.monotone (show (⟨k.1, hk_lt⟩ : Fin r) ≤ j from hj))
    rw [deadZoneNonlinearity_of_abs_le _ hlt.le, relayNonlinearity_of_abs_lt _ hlt, add_zero]
  have hact :
      (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < k.1),
        (deadZoneNonlinearity (P.δm j) (P.X j) x + relayNonlinearity (P.Y j) (P.X j) x)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < k.1),
        (P.δm j * x + (P.Y j - P.δm j * P.X j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hk0 : k.1 ≠ 0 := by omega
    have hlb : P.X ⟨k.1 - 1, by omega⟩ < x := by
      unfold piecewiseLowerBound at hlo; simp only [hk0, ↓reduceDIte] at hlo; exact hlo
    have hle : j ≤ ⟨k.1 - 1, by omega⟩ := Nat.le_sub_one_of_lt hj
    have hXj_lt : P.X j < x := lt_of_le_of_lt (P.hX_mono.monotone hle) hlb
    rw [deadZoneNonlinearity_of_gt _ hXj_lt, relayNonlinearity_of_ge _ hXj_lt.le]
    ring
  rw [hzero, add_zero, hact, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  ring

end PiecewiseNonlinearity

/-! ### Case Study: Four-Threshold Piecewise Nonlinearity with Two Discontinuities -/

/-- Breakpoint threshold vector $\mathbf{X} = [2, 5, 9, 13]$ for the four-threshold piecewise
nonlinearity case study. -/
def fig4X : Fin 4 → ℝ :=
  ![2, 5, 9, 13]

/-- Outer endpoint $X_5 = 19$ of the fourth linear segment in the four-threshold case study. -/
def fig4X5 : ℝ := 19

/-- Input $x$-coordinate vector $\mathbf{x} = [2, 5, 5, 9, 9, 13, 19]$ of the seven vertices
$p_1, \dots, p_7$ defining the four-threshold piecewise nonlinearity. -/
def fig4VertexX : Fin 7 → ℝ :=
  ![2, 5, 5, 9, 9, 13, 19]

/-- Input $y$-coordinate vector $\mathbf{y} = [0, 4, 2, 4, 6, 6, 8]$ of the seven vertices
$p_1, \dots, p_7$ defining the four-threshold piecewise nonlinearity. -/
def fig4VertexY : Fin 7 → ℝ :=
  ![0, 4, 2, 4, 6, 6, 8]

/-- Slope $m_1 = \frac{4 - 0}{5 - 2} = \frac{4}{3}$ of the first active linear segment
$[(2, 0), (5, 4)]$. -/
noncomputable def fig4m1 : ℝ := (4 - 0) / (5 - 2)

/-- Slope $m_2 = \frac{4 - 2}{9 - 5} = \frac{1}{2}$ of the second active linear segment
$[(5, 2), (9, 4)]$. -/
noncomputable def fig4m2 : ℝ := (4 - 2) / (9 - 5)

/-- Slope $m_3 = \frac{6 - 6}{13 - 9} = 0$ of the third active linear segment
$[(9, 6), (13, 6)]$. -/
noncomputable def fig4m3 : ℝ := (6 - 6) / (13 - 9)

/-- Slope $m_4 = \frac{8 - 6}{19 - 13} = \frac{1}{3}$ of the fourth active linear segment
$[(13, 6), (19, 8)]$. -/
noncomputable def fig4m4 : ℝ := (8 - 6) / (19 - 13)

/-- Slope change $m_{21} = m_2 - m_1 = -\frac{5}{6}$ at threshold $X_2 = 5$. -/
noncomputable def fig4m21 : ℝ := fig4m2 - fig4m1

/-- Slope change $m_{32} = m_3 - m_2 = -m_2 = -\frac{1}{2}$ at threshold $X_3 = 9$. -/
noncomputable def fig4m32 : ℝ := fig4m3 - fig4m2

/-- Slope change $m_{43} = m_4 - m_3 = m_4 = \frac{1}{3}$ at threshold $X_4 = 13$. -/
noncomputable def fig4m43 : ℝ := fig4m4 - fig4m3

/-- Discontinuity jump amplitude $Y_2 = 2 - 4 = -2$ at threshold $X_2 = 5$. -/
def fig4Y2 : ℝ := 2 - 4

/-- Discontinuity jump amplitude $Y_3 = 6 - 4 = 2$ at threshold $X_3 = 9$. -/
def fig4Y3 : ℝ := 6 - 4

theorem fig4m1_eq : fig4m1 = 4 / 3 := by
  unfold fig4m1; norm_num

theorem fig4m2_eq : fig4m2 = 1 / 2 := by
  unfold fig4m2; norm_num

theorem fig4m3_eq : fig4m3 = 0 := by
  unfold fig4m3; norm_num

theorem fig4m4_eq : fig4m4 = 1 / 3 := by
  unfold fig4m4; norm_num

theorem fig4m21_eq : fig4m21 = -5 / 6 := by
  unfold fig4m21 fig4m2 fig4m1; norm_num

theorem fig4m32_eq_neg_fig4m2 : fig4m32 = -fig4m2 := by
  unfold fig4m32; rw [fig4m3_eq, zero_sub]

theorem fig4m32_eq : fig4m32 = -1 / 2 := by
  unfold fig4m32 fig4m3 fig4m2; norm_num

theorem fig4m43_eq_fig4m4 : fig4m43 = fig4m4 := by
  unfold fig4m43; rw [fig4m3_eq, sub_zero]

theorem fig4m43_eq : fig4m43 = 1 / 3 := by
  unfold fig4m43 fig4m4 fig4m3; norm_num

theorem fig4Y2_eq : fig4Y2 = -2 := by
  unfold fig4Y2; norm_num

theorem fig4Y3_eq : fig4Y3 = 2 := by
  unfold fig4Y3; norm_num

theorem fig4X_pos (j : Fin 4) : 0 < fig4X j := by
  fin_cases j <;> simp [fig4X]

theorem fig4X_strictMono : StrictMono fig4X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [fig4X] at hij ⊢ <;> norm_num

/-- Four-threshold piecewise nonlinear function $y(x)$ with thresholds
$\mathbf{X} = [2, 5, 9, 13]$, initial slope $m_0 = 0$, slope changes
$\delta\mathbf{m} = [m_1, m_{21}, m_{32}, m_{43}]$, and discontinuity jumps
$\mathbf{Y} = [0, Y_2, Y_3, 0]$. -/
noncomputable def fig4Nonlinearity : PiecewiseNonlinearity 4 where
  X := fig4X
  hX_pos := fig4X_pos
  hX_mono := fig4X_strictMono
  m₀ := 0
  δm := ![fig4m1, fig4m21, fig4m32, fig4m43]
  Y := ![0, fig4Y2, fig4Y3, 0]

/-- Six-term decomposition of `fig4Nonlinearity.eval` into four dead-zone components and two
relay-with-threshold components:
$y(x) = y_d(m_1, 2, x) + y_d(m_{21}, 5, x) + y_r(Y_2, 5, x)
  + y_d(m_{32}, 9, x) + y_r(Y_3, 9, x) + y_d(m_{43}, 13, x)$. -/
theorem fig4Nonlinearity_eval_eq (x : ℝ) :
    fig4Nonlinearity.eval x =
      deadZoneNonlinearity fig4m1 2 x +
      deadZoneNonlinearity fig4m21 5 x +
      relayNonlinearity fig4Y2 5 x +
      deadZoneNonlinearity fig4m32 9 x +
      relayNonlinearity fig4Y3 9 x +
      deadZoneNonlinearity fig4m43 13 x := by
  unfold PiecewiseNonlinearity.eval fig4Nonlinearity fig4X
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relayNonlinearity_zero_left]
  ring

/-- Cumulative segment slopes of `fig4Nonlinearity` match $m_0 = 0, m_1, m_2, m_3, m_4$. -/
theorem fig4Nonlinearity_segmentSlope_zero :
    fig4Nonlinearity.segmentSlope 0 = 0 := by
  simp [fig4Nonlinearity]

theorem fig4Nonlinearity_segmentSlope_one :
    fig4Nonlinearity.segmentSlope 1 = fig4m1 := by
  have h := fig4Nonlinearity.segmentSlope_succ_sub 0
  simp only [Fin.val_zero, zero_add, fig4Nonlinearity_segmentSlope_zero, sub_zero] at h
  exact h

theorem fig4Nonlinearity_segmentSlope_two :
    fig4Nonlinearity.segmentSlope 2 = fig4m2 := by
  have h := fig4Nonlinearity.segmentSlope_succ_sub 1
  simp only [Fin.val_one, fig4Nonlinearity_segmentSlope_one] at h
  change fig4Nonlinearity.segmentSlope 2 - fig4m1 = fig4m21 at h
  unfold fig4m21 at h
  linarith

theorem fig4Nonlinearity_segmentSlope_three :
    fig4Nonlinearity.segmentSlope 3 = fig4m3 := by
  have h := fig4Nonlinearity.segmentSlope_succ_sub 2
  simp only [Fin.val_two, fig4Nonlinearity_segmentSlope_two] at h
  change fig4Nonlinearity.segmentSlope 3 - fig4m2 = fig4m32 at h
  unfold fig4m32 at h
  linarith

theorem fig4Nonlinearity_segmentSlope_four :
    fig4Nonlinearity.segmentSlope 4 = fig4m4 := by
  have h := fig4Nonlinearity.segmentSlope_succ_sub 3
  change fig4Nonlinearity.segmentSlope 4 - fig4Nonlinearity.segmentSlope 3 = fig4m43 at h
  rw [fig4Nonlinearity_segmentSlope_three] at h
  unfold fig4m43 at h
  linarith

/-- Explicit affine formula for `fig4Nonlinearity.eval` on the first active segment $[2, 5)$. -/
theorem fig4Nonlinearity_eval_of_mem_Ico_two_five {x : ℝ} (hx1 : 2 ≤ x) (hx2 : x < 5) :
    fig4Nonlinearity.eval x = fig4m1 * (x - 2) := by
  rw [fig4Nonlinearity_eval_eq]
  have habs5 : |x| < 5 := abs_lt.mpr ⟨by linarith, hx2⟩
  have habs9 : |x| < 9 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs13 : |x| < 13 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [deadZoneNonlinearity_of_ge fig4m1 (by norm_num) hx1,
    deadZoneNonlinearity_of_abs_le fig4m21 habs5.le,
    relayNonlinearity_of_abs_lt fig4Y2 habs5,
    deadZoneNonlinearity_of_abs_le fig4m32 habs9.le,
    relayNonlinearity_of_abs_lt fig4Y3 habs9,
    deadZoneNonlinearity_of_abs_le fig4m43 habs13.le]
  ring

/-- Explicit affine formula for `fig4Nonlinearity.eval` on the second active segment $[5, 9)$. -/
theorem fig4Nonlinearity_eval_of_mem_Ico_five_nine {x : ℝ} (hx1 : 5 ≤ x) (hx2 : x < 9) :
    fig4Nonlinearity.eval x = 2 + fig4m2 * (x - 5) := by
  rw [fig4Nonlinearity_eval_eq]
  have habs9 : |x| < 9 := abs_lt.mpr ⟨by linarith, hx2⟩
  have habs13 : |x| < 13 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [deadZoneNonlinearity_of_ge fig4m1 (by norm_num) (by linarith),
    deadZoneNonlinearity_of_ge fig4m21 (by norm_num) hx1,
    relayNonlinearity_of_ge fig4Y2 hx1,
    deadZoneNonlinearity_of_abs_le fig4m32 habs9.le,
    relayNonlinearity_of_abs_lt fig4Y3 habs9,
    deadZoneNonlinearity_of_abs_le fig4m43 habs13.le,
    fig4m1_eq, fig4m21_eq, fig4Y2_eq, fig4m2_eq]
  ring

/-- Explicit constant value of `fig4Nonlinearity.eval` on the third active segment $[9, 13]$. -/
theorem fig4Nonlinearity_eval_of_mem_Icc_nine_thirteen {x : ℝ} (hx1 : 9 ≤ x) (hx2 : x ≤ 13) :
    fig4Nonlinearity.eval x = 6 := by
  rw [fig4Nonlinearity_eval_eq]
  have habs13 : |x| ≤ 13 := abs_le.mpr ⟨by linarith, hx2⟩
  rw [deadZoneNonlinearity_of_ge fig4m1 (by norm_num) (by linarith),
    deadZoneNonlinearity_of_ge fig4m21 (by norm_num) (by linarith),
    relayNonlinearity_of_ge fig4Y2 (by linarith),
    deadZoneNonlinearity_of_ge fig4m32 (by norm_num) hx1,
    relayNonlinearity_of_ge fig4Y3 hx1,
    deadZoneNonlinearity_of_abs_le fig4m43 habs13,
    fig4m1_eq, fig4m21_eq, fig4Y2_eq, fig4m32_eq, fig4Y3_eq]
  ring

/-- Explicit affine formula for `fig4Nonlinearity.eval` on the terminal ray $[13, \infty)$. -/
theorem fig4Nonlinearity_eval_of_ge_thirteen {x : ℝ} (hx : 13 ≤ x) :
    fig4Nonlinearity.eval x = 6 + fig4m4 * (x - 13) := by
  rw [fig4Nonlinearity_eval_eq]
  rw [deadZoneNonlinearity_of_ge fig4m1 (by norm_num) (by linarith),
    deadZoneNonlinearity_of_ge fig4m21 (by norm_num) (by linarith),
    relayNonlinearity_of_ge fig4Y2 (by linarith),
    deadZoneNonlinearity_of_ge fig4m32 (by norm_num) (by linarith),
    relayNonlinearity_of_ge fig4Y3 (by linarith),
    deadZoneNonlinearity_of_ge fig4m43 (by norm_num) hx,
    fig4m1_eq, fig4m21_eq, fig4Y2_eq, fig4m32_eq, fig4Y3_eq, fig4m43_eq, fig4m4_eq]
  ring

/-- Vertex evaluation of `fig4Nonlinearity.eval` at $x = 2$, matching $(2, 0)$. -/
@[simp, grind =]
theorem fig4Nonlinearity_eval_two : fig4Nonlinearity.eval 2 = 0 := by
  rw [fig4Nonlinearity_eval_of_mem_Ico_two_five le_rfl (by norm_num)]
  ring

/-- Vertex evaluation of `fig4Nonlinearity.eval` at $x = 5$, matching $(5, 2)$. -/
@[simp, grind =]
theorem fig4Nonlinearity_eval_five : fig4Nonlinearity.eval 5 = 2 := by
  rw [fig4Nonlinearity_eval_of_mem_Ico_five_nine le_rfl (by norm_num)]
  ring

/-- Vertex evaluation of `fig4Nonlinearity.eval` at $x = 9$, matching $(9, 6)$. -/
@[simp, grind =]
theorem fig4Nonlinearity_eval_nine : fig4Nonlinearity.eval 9 = 6 :=
  fig4Nonlinearity_eval_of_mem_Icc_nine_thirteen le_rfl (by norm_num)

/-- Vertex evaluation of `fig4Nonlinearity.eval` at $x = 13$, matching $(13, 6)$. -/
@[simp, grind =]
theorem fig4Nonlinearity_eval_thirteen : fig4Nonlinearity.eval 13 = 6 :=
  fig4Nonlinearity_eval_of_mem_Icc_nine_thirteen (by norm_num) le_rfl

/-- Vertex evaluation of `fig4Nonlinearity.eval` at $x = 19$, matching $(19, 8)$. -/
@[simp, grind =]
theorem fig4Nonlinearity_eval_nineteen : fig4Nonlinearity.eval 19 = 8 := by
  rw [fig4Nonlinearity_eval_of_ge_thirteen (by norm_num), fig4m4_eq]
  norm_num

/-- Left-hand limit $\lim_{x \to 5^-} y(x) = 4$ matching the upper endpoint $(5, 4)$ of the first
segment. -/
theorem tendsto_fig4Nonlinearity_eval_nhdsLT_five :
    Tendsto fig4Nonlinearity.eval (nhdsWithin 5 (Set.Iio 5)) (nhds 4) := by
  have h_aff : Tendsto (fun x : ℝ ↦ fig4m1 * (x - 2)) (nhdsWithin 5 (Set.Iio 5)) (nhds 4) := by
    have h_cont : Continuous (fun x : ℝ ↦ fig4m1 * (x - 2)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have h_val : fig4m1 * ((5 : ℝ) - 2) = 4 := by rw [fig4m1_eq]; norm_num
    rw [← h_val]
    exact (h_cont.tendsto 5).mono_left nhdsWithin_le_nhds
  refine h_aff.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (2 : ℝ) < 5))] with x hx_lt hx_ge
  exact (fig4Nonlinearity_eval_of_mem_Ico_two_five hx_ge hx_lt).symm

/-- Left-hand limit $\lim_{x \to 9^-} y(x) = 4$ matching the upper endpoint $(9, 4)$ of the second
segment. -/
theorem tendsto_fig4Nonlinearity_eval_nhdsLT_nine :
    Tendsto fig4Nonlinearity.eval (nhdsWithin 9 (Set.Iio 9)) (nhds 4) := by
  have h_aff :
      Tendsto (fun x : ℝ ↦ 2 + fig4m2 * (x - 5)) (nhdsWithin 9 (Set.Iio 9)) (nhds 4) := by
    have h_cont : Continuous (fun x : ℝ ↦ 2 + fig4m2 * (x - 5)) :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have h_val : 2 + fig4m2 * ((9 : ℝ) - 5) = 4 := by rw [fig4m2_eq]; norm_num
    rw [← h_val]
    exact (h_cont.tendsto 9).mono_left nhdsWithin_le_nhds
  refine h_aff.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (5 : ℝ) < 9))] with x hx_lt hx_ge
  exact (fig4Nonlinearity_eval_of_mem_Ico_five_nine hx_ge hx_lt).symm

/-- Six-term closed-form describing function of `fig4Nonlinearity`:
$F(X) = F_d(m_1, 2, X) + F_d(m_{21}, 5, X) + F_r(Y_2, 5, X)
  + F_d(m_{32}, 9, X) + F_r(Y_3, 9, X) + F_d(m_{43}, 13, X)$. -/
theorem fig4Nonlinearity_exactDF_eq (X : ℝ) :
    fig4Nonlinearity.exactDF X =
      deadZoneDF fig4m1 2 X +
      deadZoneDF fig4m21 5 X +
      relayDF fig4Y2 5 X +
      deadZoneDF fig4m32 9 X +
      relayDF fig4Y3 9 X +
      deadZoneDF fig4m43 13 X := by
  unfold PiecewiseNonlinearity.exactDF fig4Nonlinearity fig4X
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, relayDF_zero_left]
  ring

/-- For $X > 0$, the integral describing function `describingFunction fig4Nonlinearity.eval X`
equals the 6-term sum of four dead-zone describing functions and two relay describing functions. -/
theorem describingFunction_fig4Nonlinearity {X : ℝ} (hX : 0 < X) :
    describingFunction fig4Nonlinearity.eval X =
      deadZoneDF fig4m1 2 X +
      deadZoneDF fig4m21 5 X +
      relayDF fig4Y2 5 X +
      deadZoneDF fig4m32 9 X +
      relayDF fig4Y3 9 X +
      deadZoneDF fig4m43 13 X := by
  rw [fig4Nonlinearity.describingFunction_eval hX, fig4Nonlinearity_exactDF_eq]

/-- As $X \to \infty$, the describing function of `fig4Nonlinearity` converges to the terminal
slope $m_4 = \frac{1}{3}$. -/
theorem tendsto_describingFunction_fig4Nonlinearity_atTop :
    Tendsto fig4Nonlinearity.exactDF atTop (nhds (1 / 3)) := by
  have h := fig4Nonlinearity.tendsto_exactDF_atTop
  rwa [fig4Nonlinearity_segmentSlope_four, fig4m4_eq] at h

/-! ### Algorithm 1: Iterative Breakpoint Computation of the Describing Function Vector -/

/-- Single breakpoint update step at threshold $x_i$ with previous segment slope
$m_{\mathrm{prev}}$, next segment slope $m_{\mathrm{next}}$, and discontinuity jump $Y_i$,
updating the describing-function sample vector `F_vec` on the active index set
$\mathcal{S} = \{k \mid X_k > x_i\}$ by adding
$Y_i \Psi(x_i, X_k) + (m_{\mathrm{next}} - m_{\mathrm{prev}}) \Phi(X_k / x_i)$. -/
noncomputable def algo1Step {n : ℕ} (x_i m_prev m_next Y_i : ℝ)
    (X_grid F_vec : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ F_vec k +
    if X_grid k > x_i then
      Y_i * psiKernel x_i (X_grid k) + (m_next - m_prev) * phiKernel (X_grid k / x_i)
    else 0

theorem algo1Step_def {n : ℕ} (x_i m_prev m_next Y_i : ℝ)
    (X_grid F_vec : Fin n → ℝ) (k : Fin n) :
    algo1Step x_i m_prev m_next Y_i X_grid F_vec k =
      F_vec k +
        if X_grid k > x_i then
          Y_i * psiKernel x_i (X_grid k) + (m_next - m_prev) * phiKernel (X_grid k / x_i)
        else 0 := by rfl

/-- Because $\Phi(1) = 0$ and $\Psi(x_i, x_i) = 0$ at $X_k = x_i > 0$, updating only on the strict
active set $\mathcal{S} = \{k \mid X_k > x_i\}$ in `algo1Step` adds the exact closed-form
contribution $F_d(m_{\mathrm{next}} - m_{\mathrm{prev}}, x_i, X_k) + F_r(Y_i, x_i, X_k)$ at every
sample amplitude $X_k$. -/
theorem algo1Step_apply_eq_add_df {n : ℕ} {x_i : ℝ} (hx_i : 0 < x_i)
    (m_prev m_next Y_i : ℝ) (X_grid F_vec : Fin n → ℝ) (k : Fin n) :
    algo1Step x_i m_prev m_next Y_i X_grid F_vec k =
      F_vec k +
        (deadZoneDF (m_next - m_prev) x_i (X_grid k) + relayDF Y_i x_i (X_grid k)) := by
  unfold algo1Step
  congr 1
  split_ifs with hgt
  · rw [deadZoneDF_of_ge (m_next - m_prev) hgt.le, relayDF_of_ge Y_i hgt.le, add_comm]
  · have hle : X_grid k ≤ x_i := not_lt.mp hgt
    rw [deadZoneDF_of_le (m_next - m_prev) hx_i.ne' hle, relayDF_of_le Y_i hle, add_zero]

/-- Helper lemma: pointwise evaluation of a `Fin.foldl` that adds a vector term `f j` at each step
equals the initial value plus the sum over `j : Fin r`. -/
private theorem fin_foldl_add_apply {r n : ℕ} (init : Fin n → ℝ) (f : Fin r → Fin n → ℝ)
    (k : Fin n) :
    Fin.foldl r (fun F_vec j ↦ fun i ↦ F_vec i + f j i) init k =
      init k + ∑ j : Fin r, f j k := by
  induction r with
  | zero =>
    simp [Fin.foldl_zero]
  | succ r ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      ih (fun j i ↦ f j.castSucc i), add_assoc]

/-- Iterative breakpoint describing-function vector output $\mathbf{F}(\mathbf{X})$ on a sample
amplitude vector `X_grid : Fin n → ℝ`, obtained by folding `algo1Step` across all $r$ breakpoints
of `P` starting from the initial slope baseline `fun _ ↦ P.m₀` (which is
$(0, \dots, 0) \in \mathbb{R}^n$ when $m_0 = 0$). -/
noncomputable def algo1DescribingFunction {r n : ℕ} (P : PiecewiseNonlinearity r)
    (X_grid : Fin n → ℝ) : Fin n → ℝ :=
  Fin.foldl r
    (fun F_vec j ↦
      algo1Step (P.X j) (P.segmentSlope j.1) (P.segmentSlope (j.1 + 1)) (P.Y j) X_grid F_vec)
    (fun _ ↦ P.m₀)

theorem algo1DescribingFunction_def {r n : ℕ} (P : PiecewiseNonlinearity r)
    (X_grid : Fin n → ℝ) :
    algo1DescribingFunction P X_grid =
      Fin.foldl r
        (fun F_vec j ↦
          algo1Step (P.X j) (P.segmentSlope j.1) (P.segmentSlope (j.1 + 1)) (P.Y j) X_grid F_vec)
        (fun _ ↦ P.m₀) := by rfl

/-- At every grid index $k$, `algo1DescribingFunction` returns the exact closed-form describing
function `P.exactDF (X_grid k)`. -/
@[simp, grind =]
theorem algo1DescribingFunction_eq_exactDF {r n : ℕ} (P : PiecewiseNonlinearity r)
    (X_grid : Fin n → ℝ) (k : Fin n) :
    algo1DescribingFunction P X_grid k = P.exactDF (X_grid k) := by
  unfold algo1DescribingFunction PiecewiseNonlinearity.exactDF
  have h_step :
      (fun (F_vec : Fin n → ℝ) (j : Fin r) ↦
        algo1Step (P.X j) (P.segmentSlope j.1) (P.segmentSlope (j.1 + 1)) (P.Y j) X_grid F_vec) =
      fun F_vec j ↦ fun i ↦ F_vec i +
        (deadZoneDF (P.δm j) (P.X j) (X_grid i) + relayDF (P.Y j) (P.X j) (X_grid i)) := by
    ext F_vec j i
    rw [algo1Step_apply_eq_add_df (P.X_pos j), P.segmentSlope_succ_sub j]
  rw [h_step, fin_foldl_add_apply]

/-- Function-level equality between `algo1DescribingFunction P X_grid` and
`fun k ↦ P.exactDF (X_grid k)`. -/
theorem algo1DescribingFunction_eq_exactDF_fun {r n : ℕ} (P : PiecewiseNonlinearity r)
    (X_grid : Fin n → ℝ) :
    algo1DescribingFunction P X_grid = fun k ↦ P.exactDF (X_grid k) := by
  ext k
  exact algo1DescribingFunction_eq_exactDF P X_grid k

/-- Soundness of the iterative breakpoint evaluation: at every positive sample amplitude
`0 < X_grid k`, `algo1DescribingFunction` computes the exact integral describing function
`describingFunction P.eval (X_grid k)`. -/
theorem algo1DescribingFunction_eq_describingFunction {r n : ℕ} (P : PiecewiseNonlinearity r)
    (X_grid : Fin n → ℝ) (k : Fin n) (hX : 0 < X_grid k) :
    algo1DescribingFunction P X_grid k = describingFunction P.eval (X_grid k) := by
  rw [algo1DescribingFunction_eq_exactDF, P.describingFunction_eval hX]

/-- On `fig4Nonlinearity`, `algo1DescribingFunction` produces the exact 6-term describing function
at every sample amplitude `X_grid k`. -/
theorem algo1DescribingFunction_fig4Nonlinearity {n : ℕ} (X_grid : Fin n → ℝ) (k : Fin n) :
    algo1DescribingFunction fig4Nonlinearity X_grid k =
      deadZoneDF fig4m1 2 (X_grid k) +
      deadZoneDF fig4m21 5 (X_grid k) +
      relayDF fig4Y2 5 (X_grid k) +
      deadZoneDF fig4m32 9 (X_grid k) +
      relayDF fig4Y3 9 (X_grid k) +
      deadZoneDF fig4m43 13 (X_grid k) := by
  rw [algo1DescribingFunction_eq_exactDF, fig4Nonlinearity_exactDF_eq]

/-! ### Vertex-List Algorithm: Literal Deletion-Order Discrepancy and Repair -/

private theorem ite_gt_phiKernel_eq_deadZoneDF (m : ℝ) {a : ℝ} (ha : 0 < a) (X : ℝ) :
    (if X > a then m * phiKernel (X / a) else 0) = deadZoneDF m a X := by
  split_ifs with h
  · exact (deadZoneDF_of_ge m h.le).symm
  · exact (deadZoneDF_of_le m ha.ne' (not_lt.mp h)).symm

private theorem ite_gt_psiKernel_eq_relayDF (Y a X : ℝ) :
    (if X > a then Y * psiKernel a X else 0) = relayDF Y a X := by
  split_ifs with h
  · exact (relayDF_of_ge Y h.le).symm
  · exact (relayDF_of_le Y (not_lt.mp h)).symm

/-- Recursive loop faithfully modeling the literal deletion order of the vertex-list describing
function pseudocode: at a jump $x_i = x_{i+1}$, it adds $Y_k \Psi(x_i, X)$ and deletes
$(x_i, y_i)$ *before* computing the adjacent slopes $m_i, m_{i+1}$ from $(x_{i-1}, y_{i-1})$,
the post-jump vertex $(x_{i+1}, y_{i+1})$, and $(x_{i+2}, y_{i+2})$. -/
noncomputable def algo1LiteralAux (X x_prev y_prev : ℝ) : List ℝ → List ℝ → ℝ
  | x_i :: x_next :: xs_rest, y_i :: y_next :: ys_rest =>
    if x_i = x_next then
      let Y_k := y_next - y_i
      let relayTerm := if X > x_i then Y_k * psiKernel x_i X else 0
      match xs_rest, ys_rest with
      | x_after :: _, y_after :: _ =>
        let m_i := (y_next - y_prev) / (x_next - x_prev)
        let m_next := (y_after - y_next) / (x_after - x_next)
        let dzTerm := if X > x_next then (m_next - m_i) * phiKernel (X / x_next) else 0
        relayTerm + dzTerm + algo1LiteralAux X x_next y_next xs_rest ys_rest
      | _, _ => relayTerm
    else
      let m_i := (y_i - y_prev) / (x_i - x_prev)
      let m_next := (y_next - y_i) / (x_next - x_i)
      let dzTerm := if X > x_i then (m_next - m_i) * phiKernel (X / x_i) else 0
      dzTerm + algo1LiteralAux X x_i y_i (x_next :: xs_rest) (y_next :: ys_rest)
  | _, _ => 0

/-- Literal vertex-list describing-function pseudocode initialized at $F = 0$ and iterating over
interior vertices `(xs, ys)` with premature deletion of pre-jump vertices. -/
noncomputable def algo1Literal (xs ys : List ℝ) (X : ℝ) : ℝ :=
  match xs, ys with
  | x0 :: xs_tail, y0 :: ys_tail => algo1LiteralAux X x0 y0 xs_tail ys_tail
  | _, _ => 0

theorem algo1Literal_def (xs ys : List ℝ) (X : ℝ) :
    algo1Literal xs ys X =
      match xs, ys with
      | x0 :: xs_tail, y0 :: ys_tail => algo1LiteralAux X x0 y0 xs_tail ys_tail
      | _, _ => 0 := by rfl

private theorem fig4_six_terms_rw (X m₁ m₂ Y₂ m₃ Y₃ m₄ : ℝ) :
    (if X > 2 then m₁ * phiKernel (X / 2) else 0) +
      ((if X > 5 then Y₂ * psiKernel 5 X else 0) +
        (if X > 5 then m₂ * phiKernel (X / 5) else 0) +
        ((if X > 9 then Y₃ * psiKernel 9 X else 0) +
          (if X > 9 then m₃ * phiKernel (X / 9) else 0) +
          (if X > 13 then m₄ * phiKernel (X / 13) else 0))) =
      deadZoneDF m₁ 2 X + relayDF Y₂ 5 X + deadZoneDF m₂ 5 X +
        relayDF Y₃ 9 X + deadZoneDF m₃ 9 X + deadZoneDF m₄ 13 X := by
  rw [ite_gt_phiKernel_eq_deadZoneDF _ (by norm_num : (0 : ℝ) < 2), ite_gt_psiKernel_eq_relayDF,
    ite_gt_phiKernel_eq_deadZoneDF _ (by norm_num : (0 : ℝ) < 5), ite_gt_psiKernel_eq_relayDF,
    ite_gt_phiKernel_eq_deadZoneDF _ (by norm_num : (0 : ℝ) < 9),
    ite_gt_phiKernel_eq_deadZoneDF _ (by norm_num : (0 : ℝ) < 13)]
  ring

/-- Explicit closed-form evaluation of `algo1Literal` on the four-threshold case-study vertex
lists `[0, 2, 5, 5, 9, 9, 13, 19]` and `[0, 0, 4, 2, 4, 6, 6, 8]`, exhibiting the corrupted
slope-change coefficients $-1/6$ at $X_2 = 5$ and $-1$ at $X_3 = 9$. -/
theorem algo1Literal_fig4_eq (X : ℝ) :
    algo1Literal [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8] X =
      deadZoneDF (4 / 3) 2 X + relayDF (-2) 5 X + deadZoneDF (-1 / 6) 5 X +
        relayDF 2 9 X + deadZoneDF (-1) 9 X + deadZoneDF (1 / 3) 13 X := by
  unfold algo1Literal; dsimp only
  rw [algo1LiteralAux.eq_def]; dsimp only; simp only [show (2 : ℝ) ≠ 5 by norm_num, ↓reduceIte]
  rw [algo1LiteralAux.eq_def]; dsimp only; simp only [↓reduceIte]
  rw [algo1LiteralAux.eq_def]; dsimp only; simp only [↓reduceIte]
  rw [algo1LiteralAux.eq_def]; dsimp only; simp only [show (13 : ℝ) ≠ 19 by norm_num, ↓reduceIte]
  rw [algo1LiteralAux.eq_def]; dsimp only
  norm_num
  simpa [neg_div, neg_mul] using fig4_six_terms_rw X (4 / 3) (-1 / 6) (-2) (-1) 2 (1 / 3)

/-- As $X \to \infty$, `algo1Literal` on the four-threshold vertex lists converges to $1/2$ rather
than the true terminal slope $m_4 = 1/3$. -/
theorem tendsto_algo1Literal_fig4_atTop :
    Tendsto (algo1Literal [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8])
      atTop (nhds (1 / 2)) := by
  have hfun : algo1Literal [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8] =
      fun X ↦ deadZoneDF (4 / 3) 2 X + relayDF (-2) 5 X + deadZoneDF (-1 / 6) 5 X +
        relayDF 2 9 X + deadZoneDF (-1) 9 X + deadZoneDF (1 / 3) 13 X := funext algo1Literal_fig4_eq
  rw [hfun]
  have hlim :=
    (((((tendsto_deadZoneDF_atTop (4 / 3) (by norm_num : (0 : ℝ) < 2)).add
      (tendsto_relayDF_atTop (-2) 5)).add
      (tendsto_deadZoneDF_atTop (-1 / 6) (by norm_num : (0 : ℝ) < 5))).add
      (tendsto_relayDF_atTop 2 9)).add
      (tendsto_deadZoneDF_atTop (-1) (by norm_num : (0 : ℝ) < 9))).add
      (tendsto_deadZoneDF_atTop (1 / 3) (by norm_num : (0 : ℝ) < 13))
  have hval : (4 / 3 : ℝ) + 0 + (-1 / 6) + 0 + (-1) + 1 / 3 = 1 / 2 := by norm_num
  rwa [hval] at hlim

/-- Counterexample showing that the literal deletion order in `algo1Literal` disagrees with the
exact describing function `fig4Nonlinearity.exactDF` at positive amplitudes $X > 0$. -/
theorem algo1Literal_fig4_ne_exactDF :
    ∃ X > (0 : ℝ),
      algo1Literal [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8] X ≠
        fig4Nonlinearity.exactDF X := by
  have hdiff :=
    tendsto_algo1Literal_fig4_atTop.sub tendsto_describingFunction_fig4Nonlinearity_atTop
  have hpos_ev := hdiff.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 3))
  obtain ⟨X, hX_pos, hX_diff⟩ := ((eventually_gt_atTop (0 : ℝ)).and hpos_ev).exists
  exact ⟨X, hX_pos, sub_ne_zero.mp hX_diff.ne'⟩

/-- Repaired recursive vertex-list loop: at a discontinuity $x_i = x_{i+1}$, the incoming slope
$m_{\mathrm{prev}} = (y_i - y_{\mathrm{prev}}) / (x_i - x_{\mathrm{prev}})$ is computed from
the pre-jump vertex $(x_i, y_i)$ before advancing to $(x_{i+1}, y_{i+1})$, and the outgoing
slope $m_{\mathrm{next}} = (y_{i+2} - y_{i+1}) / (x_{i+2} - x_{i+1})$ is computed from the
post-jump vertex. -/
noncomputable def algo1VertexListAux (X x_prev y_prev : ℝ) : List ℝ → List ℝ → ℝ
  | x_i :: x_next :: xs_rest, y_i :: y_next :: ys_rest =>
    if x_i = x_next then
      let m_prev := (y_i - y_prev) / (x_i - x_prev)
      let Y_k := y_next - y_i
      let relayTerm := if X > x_i then Y_k * psiKernel x_i X else 0
      match xs_rest, ys_rest with
      | x_after :: _, y_after :: _ =>
        let m_next := (y_after - y_next) / (x_after - x_next)
        let dzTerm := if X > x_i then (m_next - m_prev) * phiKernel (X / x_i) else 0
        relayTerm + dzTerm + algo1VertexListAux X x_next y_next xs_rest ys_rest
      | _, _ => relayTerm
    else
      let m_prev := (y_i - y_prev) / (x_i - x_prev)
      let m_next := (y_next - y_i) / (x_next - x_i)
      let dzTerm := if X > x_i then (m_next - m_prev) * phiKernel (X / x_i) else 0
      dzTerm + algo1VertexListAux X x_i y_i (x_next :: xs_rest) (y_next :: ys_rest)
  | _, _ => 0

/-- Repaired vertex-list describing-function algorithm initialized with the first-segment slope
$m_0 = (y_1 - y_0) / (x_1 - x_0)$ and accumulating exact jump and slope-change kernels at each
interior breakpoint. -/
noncomputable def algo1VertexList (xs ys : List ℝ) (X : ℝ) : ℝ :=
  match xs, ys with
  | x0 :: x1 :: xs_rest, y0 :: y1 :: ys_rest =>
    (y1 - y0) / (x1 - x0) + algo1VertexListAux X x0 y0 (x1 :: xs_rest) (y1 :: ys_rest)
  | _, _ => 0

theorem algo1VertexList_def (xs ys : List ℝ) (X : ℝ) :
    algo1VertexList xs ys X =
      match xs, ys with
      | x0 :: x1 :: xs_rest, y0 :: y1 :: ys_rest =>
        (y1 - y0) / (x1 - x0) + algo1VertexListAux X x0 y0 (x1 :: xs_rest) (y1 :: ys_rest)
      | _, _ => 0 := by rfl

/-- Exactness of the repaired vertex-list algorithm `algo1VertexList` on the four-threshold
case-study vertex lists `[0, 2, 5, 5, 9, 9, 13, 19]` and `[0, 0, 4, 2, 4, 6, 6, 8]`. -/
theorem algo1VertexList_fig4_eq_exactDF (X : ℝ) :
    algo1VertexList [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8] X =
      fig4Nonlinearity.exactDF X := by
  rw [fig4Nonlinearity_exactDF_eq, fig4m1_eq, fig4m21_eq, fig4Y2_eq, fig4m32_eq, fig4Y3_eq,
    fig4m43_eq]
  unfold algo1VertexList; dsimp only
  rw [algo1VertexListAux.eq_def]; dsimp only; simp only [show (2 : ℝ) ≠ 5 by norm_num, ↓reduceIte]
  rw [algo1VertexListAux.eq_def]; dsimp only; simp only [↓reduceIte]
  rw [algo1VertexListAux.eq_def]; dsimp only; simp only [↓reduceIte]
  rw [algo1VertexListAux.eq_def]; dsimp only; simp only [show (13 : ℝ) ≠ 19 by norm_num, ↓reduceIte]
  rw [algo1VertexListAux.eq_def]; dsimp only
  norm_num
  calc _ = deadZoneDF (4 / 3) 2 X + relayDF (-2) 5 X + deadZoneDF (-(5 / 6)) 5 X +
      relayDF 2 9 X + deadZoneDF (-(1 / 2)) 9 X + deadZoneDF (1 / 3) 13 X := by
        simpa [neg_div, neg_mul] using fig4_six_terms_rw X (4 / 3) (-5 / 6) (-2) (-1 / 2) 2 (1 / 3)
    _ = _ := by ring

/-- For every positive amplitude $X > 0$, `algo1VertexList` on the four-threshold vertex lists
equals the integral describing function `describingFunction fig4Nonlinearity.eval X`. -/
theorem algo1VertexList_fig4_eq_describingFunction {X : ℝ} (hX : 0 < X) :
    algo1VertexList [0, 2, 5, 5, 9, 9, 13, 19] [0, 0, 4, 2, 4, 6, 6, 8] X =
      describingFunction fig4Nonlinearity.eval X := by
  rw [algo1VertexList_fig4_eq_exactDF, fig4Nonlinearity.describingFunction_eval hX]

end Papers.arxiv_2602_08435
