module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.DouchaConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Retraction Extension Properties on `DouchaSpace` and Doucha's Existence Theorem

This module completes Doucha's construction on `DouchaSpace` and transports the completed
$1$-Lipschitz retraction `douchaR` to `Metric.CompleteUrysohn`, establishing the existence of a
$1$-Lipschitz retraction `U : LipschitzRetraction` satisfying the one-point retraction extension
property $(\mathrm{UR})$ (`HasOnePointRetractionExt U`) with proper unbounded retract, under
standard Lean axioms.

## Main declarations

- `douchaSpace_exists_rat_approx_nonfixed`: approximate rational one-point extension in `DouchaRat`
  for non-fixed points over finite subsets of `DouchaSpace`.
- `douchaSpace_exists_exact_fixed`, `douchaSpace_exists_exact_nonfixed`: exact one-point retraction
  extensions in `DouchaSpace` obtained as limits of Cauchy sequences in `DouchaRat`.
- `douchaSpace_hasFiniteMetricExtension`: verification that `DouchaSpace` satisfies Urysohn's
  finite metric extension property `(U)`, hence is isometric to `Metric.CompleteUrysohn`.
- `douchaSpace_hasOnePointRetractionExt`: verification of the one-point retraction extension
  property on `DouchaSpace`.
- `exists_onePointRetractionExt`: **Doucha's existence theorem**, yielding `U : LipschitzRetraction`
  satisfying `HasOnePointRetractionExt U`, `Set.range U ≠ Set.univ`, and
  `¬ Bornology.IsBounded (Set.range U)`.

## Source correspondence

Background existence pillar cited in Section 1 & Section 2 of
`main.tex` (`arXiv:2604.05813v1`, lines 464–469, 521–529),
formalizing M. Doucha, *Universal and homogeneous structures on the Urysohn and Gurarii spaces*,
Israel J. Math. **218** (2017), no. 1, 299–330, Theorem 2.8 & Lemma 2.10.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### Approximate Rational One-Point Extension (Non-Fixed-Point Case) -/

/-- Approximate one-point retraction extension in `DouchaRat` (non-fixed-point case): given a
finite set `A ⊆ DouchaSpace`, a fixed point `a₀ ∈ A` (`douchaR a₀ = a₀`), `pv > 0`, a Katětov
function `f : A → ℝ` satisfying `|pv - douchaP a| ≤ f a`, `dist a₀ (douchaR a) ≤ f a`, and
`f a₀ ≤ 2 * pv`, and `ε > 0`, there exists `w ∈ DouchaRat` with
`|dist (coeDoucha w) a - f a| < ε`, `dist (douchaR (coeDoucha w)) a₀ < ε`, and
`|douchaP (coeDoucha w) - pv| < ε`. -/
lemma douchaSpace_exists_rat_approx_nonfixed (A : Finset DouchaSpace)
    (a₀ : A) (ha₀_fix : douchaR a₀.1 = a₀.1)
    (pv : ℝ) (hpv : 0 < pv) (f : A → ℝ) (hf : IsOnePointMetricExt f)
    (hp : ∀ a : A, |pv - douchaP a.1| ≤ f a)
    (h2p : f a₀ ≤ 2 * pv)
    (hr : ∀ a : A, dist a₀.1 (douchaR a.1) ≤ f a) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : DouchaRat,
      dist (douchaR (coeDoucha w)) a₀.1 < ε ∧
      |douchaP (coeDoucha w) - pv| < ε ∧
      ∀ a : A, |dist (coeDoucha w) a.1 - f a| < ε := by
  classical
  have hAne : A.attach.Nonempty := ⟨a₀, Finset.mem_attach _ a₀⟩
  let δ : ℝ := ε / 6
  have hδ : 0 < δ := by positivity
  have happrox : ∀ a : A, ∃ u : DouchaRat, dist (coeDoucha u) a.1 < δ / 2 := by
    intro a
    obtain ⟨w, hdist, hw_mem⟩ :=
      Metric.dense_iff.mp denseRange_coeDoucha a.1 (δ / 2) (by positivity)
    rcases hw_mem with ⟨u, rfl⟩
    exact ⟨u, hdist⟩
  choose u hu using happrox
  let u₀ : DouchaRat := douchaR0 (u a₀)
  have hu₀_fix : douchaR0 u₀ = u₀ := douchaR0_idem _
  have hu₀_close : dist (coeDoucha u₀) a₀.1 < δ / 2 := by
    have hlip := douchaR_lipschitz.dist_le_mul (coeDoucha (u a₀)) a₀.1
    rw [NNReal.coe_one, one_mul, douchaR_coe, ha₀_fix] at hlip
    exact lt_of_le_of_lt hlip (hu a₀)
  let B : Finset DouchaRat := insert u₀ (A.attach.image u)
  have hBane : B.attach.Nonempty := ⟨⟨u₀, Finset.mem_insert_self _ _⟩, Finset.mem_attach _ _⟩
  let b₀ : B := ⟨u₀, Finset.mem_insert_self _ _⟩
  let k : B → ℝ := fun b ↦ A.attach.inf' hAne fun a ↦ f a + dist a.1 (coeDoucha b.1)
  have hk_pos : ∀ b : B, 0 < k b := fun b ↦ by
    rw [Finset.lt_inf'_iff]; intro a _
    linarith [hf.1 a, dist_nonneg (x := a.1) (y := coeDoucha b.1)]
  have hk_lip : ∀ b₁ b₂ : B, |k b₁ - k b₂| ≤ dist b₁ b₂ := by
    have hle : ∀ x y : B, k x - k y ≤ dist x y := fun x y ↦ by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hAne
        (fun a : A ↦ f a + dist a.1 (coeDoucha y.1))
      have hkx : k x ≤ f a + dist a.1 (coeDoucha x.1) := Finset.inf'_le _ (Finset.mem_attach _ a)
      have htri := dist_triangle a.1 (coeDoucha y.1) (coeDoucha x.1)
      rw [dist_comm (coeDoucha y.1), isometry_coeDoucha.dist_eq] at htri
      change k x - k y ≤ dist x.1 y.1; linarith
    intro b₁ b₂; rw [abs_le]
    exact ⟨by linarith [hle b₂ b₁, dist_comm b₁ b₂], hle b₁ b₂⟩
  have hk_sum : ∀ b₁ b₂ : B, dist b₁ b₂ ≤ k b₁ + k b₂ := fun b₁ b₂ ↦ by
    obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeDoucha b₁.1))
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeDoucha b₂.1))
    have h12 := (hf.2 a₁ a₂).2
    change dist a₁.1 a₂.1 ≤ f a₁ + f a₂ at h12
    have ht1 := dist_triangle (coeDoucha b₁.1) a₁.1 (coeDoucha b₂.1)
    have ht2 := dist_triangle a₁.1 a₂.1 (coeDoucha b₂.1)
    rw [isometry_coeDoucha.dist_eq, dist_comm (coeDoucha b₁.1) a₁.1] at ht1
    change dist b₁.1 b₂.1 ≤ _; linarith
  have hk_p : ∀ b : B, |pv - douchaP0 b.1| ≤ k b := fun b ↦ by
    rw [Finset.le_inf'_iff]; intro a _
    have hlip := douchaP_lipschitz.dist_le_mul a.1 (coeDoucha b.1)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, douchaP_coe] at hlip
    have hab1 := abs_le.mp (hp a)
    have hab2 := abs_le.mp hlip
    rw [abs_le]; constructor <;> linarith
  have hk_r : ∀ b : B, dist u₀ (douchaR0 b.1) ≤ k b + δ / 2 := fun b ↦ by
    have hle : dist u₀ (douchaR0 b.1) - δ / 2 ≤ k b := by
      rw [Finset.le_inf'_iff]; intro a _
      have ht1 := dist_triangle (coeDoucha u₀) a₀.1 (douchaR (coeDoucha b.1))
      have ht2 := dist_triangle a₀.1 (douchaR a.1) (douchaR (coeDoucha b.1))
      have hrlip := douchaR_lipschitz.dist_le_mul a.1 (coeDoucha b.1)
      rw [NNReal.coe_one, one_mul] at hrlip
      rw [douchaR_coe, isometry_coeDoucha.dist_eq] at ht1
      rw [douchaR_coe] at ht2 hrlip
      linarith [hu₀_close, hr a]
    linarith
  have hk_approx : ∀ a : A,
      |k ⟨u a, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩ - f a| < δ / 2 := fun a ↦ by
    set b : B := ⟨u a, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
    rw [abs_lt]; constructor
    · have hlt : f a - δ / 2 < k b := by
        rw [Finset.lt_inf'_iff]; intro a' _
        have hdiff := (abs_le.mp (hf.2 a a').1).2
        change f a - f a' ≤ dist a.1 a'.1 at hdiff
        have htri := dist_triangle a.1 (coeDoucha (u a)) a'.1
        rw [dist_comm a.1 (coeDoucha (u a)), dist_comm (coeDoucha (u a)) a'.1] at htri
        linarith [hu a]
      linarith
    · have hle : k b ≤ f a + dist a.1 (coeDoucha (u a)) :=
        Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 (coeDoucha b.1))
          (Finset.mem_attach _ a)
      rw [dist_comm a.1 (coeDoucha (u a))] at hle
      linarith [hu a]
  have hk_b₀_le : k b₀ ≤ f a₀ + δ / 2 := by
    have hle : k b₀ ≤ f a₀ + dist a₀.1 (coeDoucha u₀) :=
      Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 (coeDoucha b₀.1))
        (Finset.mem_attach _ a₀)
    rw [dist_comm a₀.1 (coeDoucha u₀)] at hle
    linarith [hu₀_close]
  let M : ℝ := B.attach.sup' hBane k
  have hM_pos : 0 < M := lt_of_lt_of_le (hk_pos hBane.choose) (Finset.le_sup' k hBane.choose_spec)
  have hk_le_M : ∀ b : B, k b ≤ M := fun b ↦ Finset.le_sup' k (Finset.mem_attach _ b)
  let t : ℝ := min (1 / 2) (δ / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have htM_le : t * M ≤ δ / 4 := by
    calc t * M ≤ (δ / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = δ / 4 := by field_simp
  let γ : ℝ := 2 * δ
  let k' : B → ℝ := fun b ↦ (1 - t) * k b + t * M + γ
  let dmin : ℝ :=
    if h2 : ∃ b₁ b₂ : B, b₁ ≠ b₂ then
      (Finset.univ.filter (fun p : B × B ↦ p.1 ≠ p.2)).inf' (by
        rcases h2 with ⟨b₁, b₂, hne⟩
        exact ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
        (fun p ↦ dist p.1 p.2)
    else 1
  have hdmin_pos : 0 < dmin := by
    dsimp only [dmin]; split_ifs with h2
    · rw [Finset.lt_inf'_iff]; intro p hp; exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    · norm_num
  have hdmin_le : ∀ b₁ b₂ : B, b₁ ≠ b₂ → dmin ≤ dist b₁ b₂ := fun b₁ b₂ hne ↦ by
    have h2 : ∃ x y : B, x ≠ y := ⟨b₁, b₂, hne⟩
    dsimp only [dmin]; rw [dite_eq_left_of_eq_true (eq_true h2)]
    exact Finset.inf'_le (f := fun p : B × B ↦ dist p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (b₁, b₂), hne⟩)
  let ρ : ℝ := min (t * dmin / 2) (δ / 4)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨pq, hpq_lo, hpq_hi⟩ := exists_rat_btwn (show pv + 3 * δ / 2 < pv + 2 * δ by linarith)
  have hpq_pos : 0 < pq := by exact_mod_cast (show (0 : ℝ) < (pq : ℝ) by linarith)
  have hq_ex : ∀ b : B, ∃ q : ℚ, k' b < (q : ℝ) ∧ (q : ℝ) < k' b + ρ := fun b ↦
    exists_rat_btwn (by linarith)
  choose q hq_lo hq_hi using hq_ex
  have hk_le_k'_sub : ∀ b : B, k b + 2 * δ ≤ k' b := fun b ↦ by
    dsimp only [k', γ]; nlinarith [hk_le_M b, ht_pos]
  have hq_ext : IsOnePointMetricExt (fun b : B ↦ (q b : ℝ)) := by
    refine ⟨fun b ↦ ?_, fun b₁ b₂ ↦ ?_⟩
    · linarith [hk_pos b, hk_le_k'_sub b, hq_lo b]
    · constructor
      · by_cases hEq : b₁ = b₂
        · subst hEq; simp [dist_self]
        · have hlip : |k' b₁ - k' b₂| ≤ (1 - t) * dist b₁ b₂ := by
            have heq : k' b₁ - k' b₂ = (1 - t) * (k b₁ - k b₂) := by dsimp only [k']; ring
            rw [heq, abs_mul, abs_of_pos (by linarith)]
            exact mul_le_mul_of_nonneg_left (hk_lip b₁ b₂) (by linarith)
          have h1 : |(q b₁ : ℝ) - (q b₂ : ℝ)| ≤ |k' b₁ - k' b₂| + ρ := by
            rw [abs_le]
            have hkb := le_abs_self (k' b₁ - k' b₂)
            have hkb' := neg_le_abs (k' b₁ - k' b₂)
            constructor <;> linarith [hq_lo b₁, hq_hi b₁, hq_lo b₂, hq_hi b₂]
          have htd := mul_le_mul_of_nonneg_left (hdmin_le b₁ b₂ hEq) ht_pos.le
          have hρ_le : ρ ≤ t * dmin / 2 := min_le_left _ _
          have hmul : (1 - t) * dist b₁ b₂ = dist b₁ b₂ - t * dist b₁ b₂ := by ring
          linarith
      · have hdist_le_2M : dist b₁ b₂ ≤ 2 * M := by
          linarith [hk_sum b₁ b₂, hk_le_M b₁, hk_le_M b₂]
        have hsum_k' : dist b₁ b₂ ≤ k' b₁ + k' b₂ := by
          have h1 := mul_le_mul_of_nonneg_left (hk_sum b₁ b₂) (show 0 ≤ 1 - t by linarith)
          have h2 : t * dist b₁ b₂ ≤ 2 * (t * M) := by nlinarith [ht_pos]
          dsimp only [k', γ]; linarith
        linarith [hq_lo b₁, hq_lo b₂]
  have hq_p : ∀ b : B, |(pq : ℝ) - douchaP0 b.1| ≤ (q b : ℝ) := fun b ↦ by
    have hab := abs_le.mp (hk_p b)
    have hkl := hk_le_k'_sub b
    rw [abs_le]; constructor <;> linarith [hq_lo b]
  have hq_2p : q b₀ ≤ 2 * pq := by
    have hρ_le : ρ ≤ δ / 4 := min_le_right _ _
    have hk'b₀ : k' b₀ ≤ k b₀ + δ / 4 + 2 * δ := by
      dsimp only [k', γ]
      have h1 : t * (M - k b₀) ≤ t * M := by nlinarith [hk_pos b₀, ht_pos]
      linarith [htM_le]
    exact_mod_cast (show (q b₀ : ℝ) ≤ 2 * (pq : ℝ) by linarith [hq_hi b₀])
  have hq_r : ∀ b : B, dist u₀ (douchaR0 b.1) ≤ (q b : ℝ) := fun b ↦ by
    linarith [hk_r b, hk_le_k'_sub b, hq_lo b]
  obtain ⟨w, hw_r, hw_p, hw_dist⟩ :=
    douchaRat_exists_nonfixed B b₀ hu₀_fix pq hpq_pos q hq_ext hq_p hq_2p hq_r
  refine ⟨w, ?_, ?_, fun a ↦ ?_⟩
  · rw [douchaR_coe, hw_r]
    have hδ_eq : δ = ε / 6 := rfl
    linarith [hu₀_close]
  · rw [douchaP_coe, hw_p, abs_lt]
    have hδ_eq : δ = ε / 6 := rfl
    constructor <;> linarith
  · set b : B := ⟨u a, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
    have hwb : dist (coeDoucha w) (coeDoucha (u a)) = (q b : ℝ) := by
      rw [isometry_coeDoucha.dist_eq]; exact hw_dist b
    have hk'_close : |k' b - k b| ≤ 9 * δ / 4 := by
      have hdiff : k' b - k b = t * (M - k b) + 2 * δ := by dsimp only [k', γ]; ring
      rw [hdiff, abs_of_nonneg (by nlinarith [hk_le_M b, ht_pos, hδ])]
      have hle : t * (M - k b) ≤ t * M := by nlinarith [hk_pos b, ht_pos]
      linarith [htM_le]
    have hρ_le : ρ ≤ δ / 4 := min_le_right _ _
    have htri1 := dist_triangle (coeDoucha w) (coeDoucha (u a)) a.1
    have htri2 := dist_triangle (coeDoucha w) a.1 (coeDoucha (u a))
    rw [dist_comm a.1 (coeDoucha (u a))] at htri2
    have hka := abs_lt.mp (hk_approx a)
    have hk'a := abs_le.mp hk'_close
    have hδ_eq : δ = ε / 6 := rfl
    rw [abs_lt]
    constructor <;> linarith [hu a, hq_lo b, hq_hi b]

/-! ### Exact One-Point Extensions in `DouchaSpace` -/

/-- Exact one-point retraction extension in `DouchaSpace` (fixed-point case). -/
lemma douchaSpace_exists_exact_fixed (A : Finset DouchaSpace)
    (hA_inv : ∀ a ∈ A, douchaR a ∈ A) (f : A → ℝ) (hf : IsOnePointMetricExt f)
    (hp : ∀ a : A, douchaP a.1 ≤ f a)
    (hr : ∀ a : A, f ⟨douchaR a.1, hA_inv a.1 a.2⟩ ≤ f a) :
    ∃ z : DouchaSpace, douchaR z = z ∧ douchaP z = 0 ∧ ∀ a : A, dist z a.1 = f a := by
  classical
  by_cases hA : A = ∅
  · refine ⟨coeDoucha (douchaR0 ⟨0⟩), by rw [douchaR_coe, douchaR0_idem],
      by rw [douchaP_coe, (douchaP0_zero_iff _).mpr (douchaR0_idem _)],
      fun a ↦ absurd (hA ▸ a.2) (Finset.notMem_empty a.1)⟩
  have hAne : A.attach.Nonempty := by
    rw [Finset.attach_nonempty_iff]; exact Finset.nonempty_iff_ne_empty.mpr hA
  let r₀ : ℝ := min (1 / 2) (A.attach.inf' hAne f / 2)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
    rw [Finset.lt_inf'_iff]; exact fun a _ ↦ hf.1 a
  have hr₀_le : ∀ a : A, r₀ ≤ f a / 2 := fun a ↦
    (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le f (Finset.mem_attach _ a)) (by norm_num))
  let Step (n : ℕ) :=
    {u : DouchaRat // douchaR0 u = u ∧ douchaP0 u = 0 ∧
      ∀ a : A, |dist (coeDoucha u) a.1 - f a| < r₀ / (2 : ℝ) ^ n}
  have h0 : ∃ w : DouchaRat, douchaR0 w = w ∧ douchaP0 w = 0 ∧
      ∀ a : A, |dist (coeDoucha w) a.1 - f a| < r₀ / (2 : ℝ) ^ (0 : ℕ) := by
    simpa using douchaSpace_exists_rat_approx_fixed A hA_inv f hf hp hr hr₀_pos
  have hstep : ∀ (n : ℕ) (x : Step n),
      ∃ y : Step (n + 1), dist (coeDoucha y.1) (coeDoucha x.1) < 2 * (r₀ / (2 : ℝ) ^ n) := by
    intro n x
    have hε : 0 < r₀ / (2 : ℝ) ^ n := div_pos hr₀_pos (by positivity)
    have hε' : 0 < r₀ / (2 : ℝ) ^ (n + 1) := div_pos hr₀_pos (by positivity)
    have hnotmem : coeDoucha x.1 ∉ A := by
      intro hmem
      have hx := x.2.2.2 ⟨coeDoucha x.1, hmem⟩
      rw [dist_self, zero_sub, abs_neg, abs_of_pos (hf.1 _)] at hx
      have hle : r₀ / (2 : ℝ) ^ n ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
      linarith [hr₀_le ⟨coeDoucha x.1, hmem⟩]
    let A' : Finset DouchaSpace := insert (coeDoucha x.1) A
    have hA'_inv : ∀ a ∈ A', douchaR a ∈ A' := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haA
      · rw [douchaR_coe, x.2.1]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hA_inv a haA)
    let f' : A' → ℝ := fun a ↦ if ha : a.1 ∈ A then f ⟨a.1, ha⟩ else r₀ / (2 : ℝ) ^ n
    have hf' : IsOnePointMetricExt f' := by
      refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
      · dsimp only [f']; split_ifs with ha
        · exact hf.1 ⟨a.1, ha⟩
        · exact hε
      · dsimp only [f']; split_ifs with h1 h2 h2
        · exact hf.2 ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩
        · have ha₂ : a₂.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          have hx := abs_lt.mp (x.2.2.2 ⟨a₁.1, h1⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₁.1, h1⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₁.1, h1⟩)
          change |f ⟨a₁.1, h1⟩ - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ f ⟨a₁.1, h1⟩ + r₀ / (2 : ℝ) ^ n
          rw [ha₂, dist_comm a₁.1 (coeDoucha x.1)]
          exact ⟨abs_le.mpr
            ⟨by linarith [dist_nonneg (x := coeDoucha x.1) (y := a₁.1)], by linarith⟩, by linarith⟩
        · have ha₁ : a₁.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have hx := abs_lt.mp (x.2.2.2 ⟨a₂.1, h2⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₂.1, h2⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₂.1, h2⟩)
          change |r₀ / (2 : ℝ) ^ n - f ⟨a₂.1, h2⟩| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + f ⟨a₂.1, h2⟩
          rw [ha₁]
          exact ⟨abs_le.mpr
            ⟨by linarith, by linarith [dist_nonneg (x := coeDoucha x.1) (y := a₂.1)]⟩, by linarith⟩
        · have ha₁ : a₁.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have ha₂ : a₂.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          change |r₀ / (2 : ℝ) ^ n - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + r₀ / (2 : ℝ) ^ n
          rw [ha₁, ha₂, dist_self]; exact ⟨by simp, by linarith⟩
    have hp' : ∀ a : A', douchaP a.1 ≤ f' a := fun a ↦ by
      dsimp only [f']; split_ifs with ha
      · exact hp ⟨a.1, ha⟩
      · have hax : a.1 = coeDoucha x.1 := (Finset.mem_insert.mp a.2).resolve_right ha
        rw [hax, douchaP_coe, x.2.2.1]; exact hε.le
    have hr' : ∀ a : A', f' ⟨douchaR a.1, hA'_inv a.1 a.2⟩ ≤ f' a := fun a ↦ by
      dsimp only [f']; split_ifs with h1 h2 h2
      · exact hr ⟨a.1, h2⟩
      · have hax : a.1 = coeDoucha x.1 := (Finset.mem_insert.mp a.2).resolve_right h2
        rw [hax, douchaR_coe, x.2.1] at h1; exact (hnotmem h1).elim
      · exact (h1 (hA_inv a.1 h2)).elim
      · exact le_rfl
    obtain ⟨w, hw_fix, hw_p, hw_dist⟩ :=
      douchaSpace_exists_rat_approx_fixed A' hA'_inv f' hf' hp' hr' hε'
    have hwA : ∀ a : A, |dist (coeDoucha w) a.1 - f a| < r₀ / (2 : ℝ) ^ (n + 1) := fun a ↦ by
      simpa [f', a.2] using hw_dist ⟨a.1, Finset.mem_insert_of_mem a.2⟩
    have hwx := hw_dist ⟨coeDoucha x.1, Finset.mem_insert_self _ _⟩
    simp only [f', hnotmem, ↓reduceDIte] at hwx
    have hwx' := abs_lt.mp hwx
    have hdiv : r₀ / (2 : ℝ) ^ (n + 1) = (r₀ / (2 : ℝ) ^ n) / 2 := by rw [pow_succ]; ring
    exact ⟨⟨w, hw_fix, hw_p, hwA⟩, by linarith⟩
  let seq : (n : ℕ) → Step n :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ (fun n prev ↦ (hstep n prev).choose)
  have hcauchy : CauchySeq (fun n ↦ coeDoucha (seq n).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * r₀) (by norm_num) (fun n ↦ ?_)
    have hle := ((hstep n (seq n)).choose_spec).le
    rw [dist_comm] at hle
    calc dist (coeDoucha (seq n).1) (coeDoucha (seq (n + 1)).1)
        ≤ 2 * (r₀ / (2 : ℝ) ^ n) := hle
      _ = 2 * r₀ * (1 / 2) ^ n := by rw [one_div, inv_pow]; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, ?_, ?_, fun a ↦ ?_⟩
  · have hlim1 : Tendsto (fun n ↦ douchaR (coeDoucha (seq n).1)) atTop (𝓝 (douchaR z)) :=
      douchaR_lipschitz.continuous.continuousAt.tendsto.comp hz
    have heq : (fun n ↦ douchaR (coeDoucha (seq n).1)) = fun n ↦ coeDoucha (seq n).1 := by
      ext n; rw [douchaR_coe, (seq n).2.1]
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hz
  · have hlim1 : Tendsto (fun n ↦ douchaP (coeDoucha (seq n).1)) atTop (𝓝 (douchaP z)) :=
      douchaP_lipschitz.continuous.continuousAt.tendsto.comp hz
    have heq : (fun n ↦ douchaP (coeDoucha (seq n).1)) = fun _ ↦ (0 : ℝ) := by
      ext n; rw [douchaP_coe, (seq n).2.2.1]
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  · have hlim1 : Tendsto (fun n ↦ dist (coeDoucha (seq n).1) a.1) atTop (𝓝 (dist z a.1)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hz
    have hlim2 : Tendsto (fun n ↦ dist (coeDoucha (seq n).1) a.1) atTop (𝓝 (f a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hzero : Tendsto (fun n : ℕ ↦ r₀ / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ r₀ * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (r₀ * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        simpa [one_div, inv_pow, div_eq_mul_inv] using h1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at h1
      rw [Real.dist_eq]; exact lt_trans ((seq n).2.2.2 a) h1
    exact tendsto_nhds_unique hlim1 hlim2

/-- Exact one-point retraction extension in `DouchaSpace` (non-fixed-point case). -/
lemma douchaSpace_exists_exact_nonfixed (A : Finset DouchaSpace)
    (a₀ : A) (ha₀_fix : douchaR a₀.1 = a₀.1)
    (pv : ℝ) (hpv : 0 < pv) (f : A → ℝ) (hf : IsOnePointMetricExt f)
    (hp : ∀ a : A, |pv - douchaP a.1| ≤ f a)
    (h2p : f a₀ ≤ 2 * pv)
    (hr : ∀ a : A, dist a₀.1 (douchaR a.1) ≤ f a) :
    ∃ z : DouchaSpace, douchaR z = a₀.1 ∧ douchaP z = pv ∧ ∀ a : A, dist z a.1 = f a := by
  classical
  have hAne : A.attach.Nonempty := ⟨a₀, Finset.mem_attach _ a₀⟩
  let r₀ : ℝ := min (1 / 2) (A.attach.inf' hAne f / 2)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
    rw [Finset.lt_inf'_iff]; exact fun a _ ↦ hf.1 a
  have hr₀_le : ∀ a : A, r₀ ≤ f a / 2 := fun a ↦
    (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le f (Finset.mem_attach _ a)) (by norm_num))
  let Step (n : ℕ) :=
    {u : DouchaRat //
      dist (douchaR (coeDoucha u)) a₀.1 < r₀ / (2 : ℝ) ^ n ∧
      |douchaP (coeDoucha u) - pv| < r₀ / (2 : ℝ) ^ n ∧
      ∀ a : A, |dist (coeDoucha u) a.1 - f a| < r₀ / (2 : ℝ) ^ n}
  have h0 : ∃ w : DouchaRat,
      dist (douchaR (coeDoucha w)) a₀.1 < r₀ / (2 : ℝ) ^ (0 : ℕ) ∧
      |douchaP (coeDoucha w) - pv| < r₀ / (2 : ℝ) ^ (0 : ℕ) ∧
      ∀ a : A, |dist (coeDoucha w) a.1 - f a| < r₀ / (2 : ℝ) ^ (0 : ℕ) := by
    simpa using douchaSpace_exists_rat_approx_nonfixed A a₀ ha₀_fix pv hpv f hf hp h2p hr hr₀_pos
  have hstep : ∀ (n : ℕ) (x : Step n),
      ∃ y : Step (n + 1), dist (coeDoucha y.1) (coeDoucha x.1) < 2 * (r₀ / (2 : ℝ) ^ n) := by
    intro n x
    have hε : 0 < r₀ / (2 : ℝ) ^ n := div_pos hr₀_pos (by positivity)
    have hε' : 0 < r₀ / (2 : ℝ) ^ (n + 1) := div_pos hr₀_pos (by positivity)
    have hnotmem : coeDoucha x.1 ∉ A := by
      intro hmem
      have hx := x.2.2.2 ⟨coeDoucha x.1, hmem⟩
      rw [dist_self, zero_sub, abs_neg, abs_of_pos (hf.1 _)] at hx
      have hle : r₀ / (2 : ℝ) ^ n ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
      linarith [hr₀_le ⟨coeDoucha x.1, hmem⟩]
    let A' : Finset DouchaSpace := insert (coeDoucha x.1) A
    let a₀' : A' := ⟨a₀.1, Finset.mem_insert_of_mem a₀.2⟩
    let f' : A' → ℝ := fun a ↦ if ha : a.1 ∈ A then f ⟨a.1, ha⟩ else r₀ / (2 : ℝ) ^ n
    have hf' : IsOnePointMetricExt f' := by
      refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
      · dsimp only [f']; split_ifs with ha
        · exact hf.1 ⟨a.1, ha⟩
        · exact hε
      · dsimp only [f']; split_ifs with h1 h2 h2
        · exact hf.2 ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩
        · have ha₂ : a₂.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          have hx := abs_lt.mp (x.2.2.2 ⟨a₁.1, h1⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₁.1, h1⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₁.1, h1⟩)
          change |f ⟨a₁.1, h1⟩ - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ f ⟨a₁.1, h1⟩ + r₀ / (2 : ℝ) ^ n
          rw [ha₂, dist_comm a₁.1 (coeDoucha x.1)]
          exact ⟨abs_le.mpr
            ⟨by linarith [dist_nonneg (x := coeDoucha x.1) (y := a₁.1)], by linarith⟩, by linarith⟩
        · have ha₁ : a₁.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have hx := abs_lt.mp (x.2.2.2 ⟨a₂.1, h2⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₂.1, h2⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₂.1, h2⟩)
          change |r₀ / (2 : ℝ) ^ n - f ⟨a₂.1, h2⟩| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + f ⟨a₂.1, h2⟩
          rw [ha₁]
          exact ⟨abs_le.mpr
            ⟨by linarith, by linarith [dist_nonneg (x := coeDoucha x.1) (y := a₂.1)]⟩, by linarith⟩
        · have ha₁ : a₁.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have ha₂ : a₂.1 = coeDoucha x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          change |r₀ / (2 : ℝ) ^ n - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + r₀ / (2 : ℝ) ^ n
          rw [ha₁, ha₂, dist_self]; exact ⟨by simp, by linarith⟩
    have hp' : ∀ a : A', |pv - douchaP a.1| ≤ f' a := fun a ↦ by
      dsimp only [f']; split_ifs with ha
      · exact hp ⟨a.1, ha⟩
      · have hax : a.1 = coeDoucha x.1 := (Finset.mem_insert.mp a.2).resolve_right ha
        rw [hax, abs_sub_comm]; exact x.2.2.1.le
    have h2p' : f' a₀' ≤ 2 * pv := by simpa [f', a₀', a₀.2] using h2p
    have hr' : ∀ a : A', dist a₀'.1 (douchaR a.1) ≤ f' a := fun a ↦ by
      dsimp only [f']; split_ifs with ha
      · exact hr ⟨a.1, ha⟩
      · have hax : a.1 = coeDoucha x.1 := (Finset.mem_insert.mp a.2).resolve_right ha
        rw [hax, dist_comm]; exact x.2.1.le
    obtain ⟨w, hw_r, hw_p, hw_dist⟩ :=
      douchaSpace_exists_rat_approx_nonfixed A' a₀' ha₀_fix pv hpv f' hf' hp' h2p' hr' hε'
    have hwA : ∀ a : A, |dist (coeDoucha w) a.1 - f a| < r₀ / (2 : ℝ) ^ (n + 1) := fun a ↦ by
      simpa [f', a.2] using hw_dist ⟨a.1, Finset.mem_insert_of_mem a.2⟩
    have hwx := hw_dist ⟨coeDoucha x.1, Finset.mem_insert_self _ _⟩
    simp only [f', hnotmem, ↓reduceDIte] at hwx
    have hwx' := abs_lt.mp hwx
    have hdiv : r₀ / (2 : ℝ) ^ (n + 1) = (r₀ / (2 : ℝ) ^ n) / 2 := by rw [pow_succ]; ring
    exact ⟨⟨w, hw_r, hw_p, hwA⟩, by linarith⟩
  let seq : (n : ℕ) → Step n :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ (fun n prev ↦ (hstep n prev).choose)
  have hcauchy : CauchySeq (fun n ↦ coeDoucha (seq n).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * r₀) (by norm_num) (fun n ↦ ?_)
    have hle := ((hstep n (seq n)).choose_spec).le
    rw [dist_comm] at hle
    calc dist (coeDoucha (seq n).1) (coeDoucha (seq (n + 1)).1)
        ≤ 2 * (r₀ / (2 : ℝ) ^ n) := hle
      _ = 2 * r₀ * (1 / 2) ^ n := by rw [one_div, inv_pow]; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzero : Tendsto (fun n : ℕ ↦ r₀ / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ r₀ * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (r₀ * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa [one_div, inv_pow, div_eq_mul_inv] using h1
  refine ⟨z, ?_, ?_, fun a ↦ ?_⟩
  · have hlim1 : Tendsto (fun n ↦ douchaR (coeDoucha (seq n).1)) atTop (𝓝 (douchaR z)) :=
      douchaR_lipschitz.continuous.continuousAt.tendsto.comp hz
    have hlim2 : Tendsto (fun n ↦ douchaR (coeDoucha (seq n).1)) atTop (𝓝 a₀.1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at h1
      exact lt_trans (seq n).2.1 h1
    exact tendsto_nhds_unique hlim1 hlim2
  · have hlim1 : Tendsto (fun n ↦ douchaP (coeDoucha (seq n).1)) atTop (𝓝 (douchaP z)) :=
      douchaP_lipschitz.continuous.continuousAt.tendsto.comp hz
    have hlim2 : Tendsto (fun n ↦ douchaP (coeDoucha (seq n).1)) atTop (𝓝 pv) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at h1
      rw [Real.dist_eq]; exact lt_trans (seq n).2.2.1 h1
    exact tendsto_nhds_unique hlim1 hlim2
  · have hlim1 : Tendsto (fun n ↦ dist (coeDoucha (seq n).1) a.1) atTop (𝓝 (dist z a.1)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hz
    have hlim2 : Tendsto (fun n ↦ dist (coeDoucha (seq n).1) a.1) atTop (𝓝 (f a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at h1
      rw [Real.dist_eq]; exact lt_trans ((seq n).2.2.2 a) h1
    exact tendsto_nhds_unique hlim1 hlim2

/-! ### Urysohn Property `(U)`, Retraction Property `(UR)`, and Doucha's Theorem -/

/-- `DouchaSpace` satisfies Urysohn's finite metric extension property `(U)`: any positive Katětov
function `f` on a finite subset `A ⊆ DouchaSpace` extends to the `douchaR`-closure `A'`, after
which a new fixed point `y₀` is adjoined via `douchaSpace_exists_exact_fixed` and a point `z`
retracting onto `y₀` at distance `pv = inf_{x ∈ A'} (f' x + douchaP x)` from the retract is
realized via `douchaSpace_exists_exact_nonfixed`. -/
lemma douchaSpace_hasFiniteMetricExtension : HasFiniteMetricExtension DouchaSpace := by
  classical
  refine hasFiniteMetricExtension_of_onePoint fun A f hf ↦ ?_
  by_cases hA : A = ∅
  · exact ⟨coeDoucha ⟨0⟩, fun a ↦ absurd (hA ▸ a.2) (Finset.notMem_empty a.1)⟩
  have hAne : A.attach.Nonempty := by
    rw [Finset.attach_nonempty_iff]; exact Finset.nonempty_iff_ne_empty.mpr hA
  let A' : Finset DouchaSpace := A ∪ A.image douchaR
  have hA'_inv : ∀ x ∈ A', douchaR x ∈ A' := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxr
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxA)
    · rcases Finset.mem_image.mp hxr with ⟨y, hy, rfl⟩
      rw [douchaR_idem]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  have hA'ne : A'.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr
      ((Finset.nonempty_iff_ne_empty.mpr hA).mono Finset.subset_union_left)
  let f' : A' → ℝ := fun x ↦ A.attach.inf' hAne fun a ↦ f a + dist a.1 x.1
  have hf'_eq : ∀ a : A, f' ⟨a.1, Finset.mem_union_left _ a.2⟩ = f a := fun a ↦ by
    apply le_antisymm
    · have hle := Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 a.1) (Finset.mem_attach _ a)
      simpa [dist_self] using hle
    · rw [Finset.le_inf'_iff]; intro a' _
      have hdiff := (abs_le.mp (hf.2 a a').1).2
      change f a - f a' ≤ dist a.1 a'.1 at hdiff
      rw [dist_comm a'.1 a.1]; linarith
  have hf'_ext : IsOnePointMetricExt f' := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; intro a _; linarith [hf.1 a, dist_nonneg (x := a.1) (y := x.1)]
    · constructor
      · have hle : ∀ u v : A', f' u - f' v ≤ dist u v := fun u v ↦ by
          obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hAne (fun a : A ↦ f a + dist a.1 v.1)
          have hu := Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 u.1) (Finset.mem_attach _ a)
          have htri := dist_triangle a.1 v.1 u.1
          rw [dist_comm v.1 u.1] at htri
          change f' u - f' v ≤ dist u.1 v.1; linarith
        rw [abs_le]; exact ⟨by linarith [hle y x, dist_comm x y], hle x y⟩
      · obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' hAne (fun a : A ↦ f a + dist a.1 x.1)
        obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_inf' hAne (fun a : A ↦ f a + dist a.1 y.1)
        have h12 := (hf.2 a₁ a₂).2
        change dist a₁.1 a₂.1 ≤ f a₁ + f a₂ at h12
        have ht1 := dist_triangle x.1 a₁.1 y.1
        have ht2 := dist_triangle a₁.1 a₂.1 y.1
        rw [dist_comm x.1 a₁.1] at ht1
        change dist x.1 y.1 ≤ _; linarith
  let pv : ℝ := A'.attach.inf' hA'ne fun x ↦ f' x + douchaP x.1
  have hp_nonneg_all : ∀ x : DouchaSpace, 0 ≤ douchaP x := fun x ↦ by
    rw [douchaP_eq_retractDist]; exact retractDist_nonneg _ _
  have hpv_pos : 0 < pv := by
    rw [Finset.lt_inf'_iff]; intro x _; linarith [hf'_ext.1 x, hp_nonneg_all x.1]
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf' hA'ne (fun x : A' ↦ f' x + douchaP x.1)
  have hp_compat : ∀ x : A', |pv - douchaP x.1| ≤ f' x := fun x ↦ by
    rw [abs_le]; constructor
    · have hle : douchaP x.1 - f' x ≤ pv := by
        rw [Finset.le_inf'_iff]; intro y _
        have hlip := douchaP_lipschitz.dist_le_mul x.1 y.1
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have hab := (abs_le.mp hlip).2
        have hsum := (hf'_ext.2 x y).2
        change dist x.1 y.1 ≤ _ at hsum
        linarith
      linarith
    · have hle : pv ≤ f' x + douchaP x.1 :=
        Finset.inf'_le (f := fun y : A' ↦ f' y + douchaP y.1) (Finset.mem_attach _ x)
      linarith
  let F : Finset DouchaSpace := A'.image douchaR
  have hFne : F.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ((Finset.attach_nonempty_iff.mp hA'ne).image douchaR)
  have hF_fix : ∀ w : F, douchaR w.1 = w.1 := fun w ↦ by
    rcases Finset.mem_image.mp w.2 with ⟨x, _, hxw⟩; rw [← hxw, douchaR_idem]
  let d₀ : F → ℝ := fun w ↦ A'.attach.inf' hA'ne fun x ↦ f' x + dist (douchaR x.1) w.1
  have hd₀_pos : ∀ w : F, 0 < d₀ w := fun w ↦ by
    rw [Finset.lt_inf'_iff]; intro x _
    linarith [hf'_ext.1 x, dist_nonneg (x := douchaR x.1) (y := w.1)]
  have hd₀_lip : ∀ w₁ w₂ : F, |d₀ w₁ - d₀ w₂| ≤ dist w₁.1 w₂.1 := by
    have hle : ∀ u v : F, d₀ u - d₀ v ≤ dist u.1 v.1 := fun u v ↦ by
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' hA'ne
        (fun x : A' ↦ f' x + dist (douchaR x.1) v.1)
      have hu := Finset.inf'_le (f := fun x' : A' ↦ f' x' + dist (douchaR x'.1) u.1)
        (Finset.mem_attach _ x)
      have htri := dist_triangle (douchaR x.1) v.1 u.1
      rw [dist_comm v.1 u.1] at htri; linarith
    intro w₁ w₂; rw [abs_le]
    exact ⟨by linarith [hle w₂ w₁, dist_comm w₁.1 w₂.1], hle w₁ w₂⟩
  have hd₀_sum : ∀ w₁ w₂ : F, dist w₁.1 w₂.1 ≤ d₀ w₁ + d₀ w₂ := fun w₁ w₂ ↦ by
    obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_inf' hA'ne
      (fun x : A' ↦ f' x + dist (douchaR x.1) w₁.1)
    obtain ⟨x₂, _, hx₂⟩ := Finset.exists_mem_eq_inf' hA'ne
      (fun x : A' ↦ f' x + dist (douchaR x.1) w₂.1)
    have h12 := (hf'_ext.2 x₁ x₂).2
    change dist x₁.1 x₂.1 ≤ _ at h12
    have hrlip := douchaR_lipschitz.dist_le_mul x₁.1 x₂.1
    rw [NNReal.coe_one, one_mul] at hrlip
    have ht1 := dist_triangle w₁.1 (douchaR x₁.1) w₂.1
    have ht2 := dist_triangle (douchaR x₁.1) (douchaR x₂.1) w₂.1
    rw [dist_comm w₁.1 (douchaR x₁.1)] at ht1
    linarith
  have hd₀_le_f' : ∀ x : A', d₀ ⟨douchaR x.1, Finset.mem_image_of_mem _ x.2⟩ ≤ f' x := fun x ↦ by
    have hle := Finset.inf'_le (f := fun y : A' ↦ f' y + dist (douchaR y.1) (douchaR x.1))
      (Finset.mem_attach _ x)
    simpa [dist_self] using hle
  let g : A' → ℝ := fun x ↦ F.attach.inf' hFne fun w ↦ d₀ w + dist w.1 x.1
  have hg_on_F : ∀ (x : A') (hxF : x.1 ∈ F), g x = d₀ ⟨x.1, hxF⟩ := fun x hxF ↦ by
    apply le_antisymm
    · have hle := Finset.inf'_le (f := fun w : F ↦ d₀ w + dist w.1 x.1)
        (Finset.mem_attach _ ⟨x.1, hxF⟩)
      simpa [dist_self] using hle
    · rw [Finset.le_inf'_iff]; intro w _
      have hdiff := (abs_le.mp (hd₀_lip ⟨x.1, hxF⟩ w)).2
      rw [dist_comm x.1 w.1] at hdiff; linarith
  have hg_ext : IsOnePointMetricExt g := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; intro w _; linarith [hd₀_pos w, dist_nonneg (x := w.1) (y := x.1)]
    · constructor
      · have hle : ∀ u v : A', g u - g v ≤ dist u v := fun u v ↦ by
          obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' hFne (fun w : F ↦ d₀ w + dist w.1 v.1)
          have hu := Finset.inf'_le (f := fun w' : F ↦ d₀ w' + dist w'.1 u.1)
            (Finset.mem_attach _ w)
          have htri := dist_triangle w.1 v.1 u.1
          rw [dist_comm v.1 u.1] at htri
          change g u - g v ≤ dist u.1 v.1; linarith
        rw [abs_le]; exact ⟨by linarith [hle y x, dist_comm x y], hle x y⟩
      · obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_eq_inf' hFne (fun w : F ↦ d₀ w + dist w.1 x.1)
        obtain ⟨w₂, _, hw₂⟩ := Finset.exists_mem_eq_inf' hFne (fun w : F ↦ d₀ w + dist w.1 y.1)
        have h12 := hd₀_sum w₁ w₂
        have ht1 := dist_triangle x.1 w₁.1 y.1
        have ht2 := dist_triangle w₁.1 w₂.1 y.1
        rw [dist_comm x.1 w₁.1] at ht1
        change dist x.1 y.1 ≤ _; linarith
  have hg_p : ∀ x : A', douchaP x.1 ≤ g x := fun x ↦ by
    rw [Finset.le_inf'_iff]; intro w _
    have hmem : w.1 ∈ Set.range douchaR := ⟨w.1, hF_fix w⟩
    have hle : douchaP x.1 ≤ dist x.1 w.1 := by
      rw [douchaP_eq_retractDist, retractDist_def]; exact Metric.infDist_le_dist_of_mem hmem
    rw [dist_comm x.1 w.1] at hle
    linarith [hd₀_pos w]
  have hg_r : ∀ x : A', g ⟨douchaR x.1, hA'_inv x.1 x.2⟩ ≤ g x := fun x ↦ by
    rw [hg_on_F ⟨douchaR x.1, hA'_inv x.1 x.2⟩ (Finset.mem_image_of_mem _ x.2)]
    rw [Finset.le_inf'_iff]; intro w _
    have hdiff := (abs_le.mp (hd₀_lip ⟨douchaR x.1, Finset.mem_image_of_mem _ x.2⟩ w)).2
    have hrlip := douchaR_lipschitz.dist_le_mul x.1 w.1
    rw [NNReal.coe_one, one_mul, hF_fix w, dist_comm x.1 w.1] at hrlip
    linarith
  obtain ⟨y₀, hy₀_fix, hy₀_p, hy₀_dist⟩ :=
    douchaSpace_exists_exact_fixed A' hA'_inv g hg_ext hg_p hg_r
  have hy₀_not : y₀ ∉ A' := fun hmem ↦ by
    have h := hy₀_dist ⟨y₀, hmem⟩
    rw [dist_self] at h
    linarith [hg_ext.1 ⟨y₀, hmem⟩]
  have hg_le_f'_add_2p : ∀ x : A', g x ≤ f' x + 2 * douchaP x.1 := fun x ↦ by
    have hle : g x ≤ d₀ ⟨douchaR x.1, Finset.mem_image_of_mem _ x.2⟩ + dist (douchaR x.1) x.1 :=
      Finset.inf'_le (f := fun w : F ↦ d₀ w + dist w.1 x.1)
        (Finset.mem_attach _ ⟨douchaR x.1, Finset.mem_image_of_mem _ x.2⟩)
    have h2p := dist_r_le_two_mul_retractDist douchaR_lipschitz douchaR_idem x.1
    rw [← douchaP_eq_retractDist, dist_comm x.1 (douchaR x.1)] at h2p
    linarith [hd₀_le_f' x]
  let L_lo : ℝ := max pv (A'.attach.sup' hA'ne fun x ↦ |g x - f' x|)
  let L_hi : ℝ := min (2 * pv) (A'.attach.inf' hA'ne fun x ↦ g x + f' x)
  have hL_le : L_lo ≤ L_hi := by
    refine max_le (le_min (by linarith) ?_) (le_min ?_ ?_)
    · rw [Finset.le_inf'_iff]; intro x _
      have h1 := (abs_le.mp (hp_compat x)).2
      linarith [hg_p x]
    · rw [Finset.sup'_le_iff]; intro x _
      rw [abs_le]; constructor
      · have hab := (abs_le.mp (hf'_ext.2 x aStar).1).2
        have hsum := (hg_ext.2 x aStar).2
        have hga := hg_le_f'_add_2p aStar
        have hpv_eq : pv = f' aStar + douchaP aStar.1 := haStar
        linarith
      · have hab := (abs_le.mp (hg_ext.2 x aStar).1).2
        have hsum := (hf'_ext.2 x aStar).2
        have hga := hg_le_f'_add_2p aStar
        have hpv_eq : pv = f' aStar + douchaP aStar.1 := haStar
        linarith
    · rw [Finset.sup'_le_iff]; intro x _
      rw [Finset.le_inf'_iff]; intro y _
      rw [abs_le]; constructor
      · have h1 := (abs_le.mp (hf'_ext.2 x y).1).2
        have h2 := (hg_ext.2 x y).2
        linarith
      · have h1 := (abs_le.mp (hg_ext.2 x y).1).2
        have h2 := (hf'_ext.2 x y).2
        linarith
  let A'' : Finset DouchaSpace := insert y₀ A'
  let a₀'' : A'' := ⟨y₀, Finset.mem_insert_self _ _⟩
  let f'' : A'' → ℝ := fun x ↦ if hx : x.1 ∈ A' then f' ⟨x.1, hx⟩ else L_lo
  have hL_pos : 0 < L_lo := lt_of_lt_of_le hpv_pos (le_max_left _ _)
  have hf''_ext : IsOnePointMetricExt f'' := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [f'']; split_ifs with hx
      · exact hf'_ext.1 ⟨x.1, hx⟩
      · exact hL_pos
    · dsimp only [f'']; split_ifs with hx hy hy
      · exact hf'_ext.2 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · have hy0 : y.1 = y₀ := (Finset.mem_insert.mp y.2).resolve_right hy
        change |f' ⟨x.1, hx⟩ - L_lo| ≤ dist x.1 y.1 ∧ dist x.1 y.1 ≤ f' ⟨x.1, hx⟩ + L_lo
        rw [hy0, dist_comm x.1 y₀, hy₀_dist ⟨x.1, hx⟩]
        have h1 : |g ⟨x.1, hx⟩ - f' ⟨x.1, hx⟩| ≤ L_lo :=
          (Finset.le_sup' (f := fun u : A' ↦ |g u - f' u|) (Finset.mem_attach _ ⟨x.1, hx⟩)).trans
            (le_max_right _ _)
        have h2 : L_lo ≤ g ⟨x.1, hx⟩ + f' ⟨x.1, hx⟩ :=
          hL_le.trans ((min_le_right _ _).trans
            (Finset.inf'_le (f := fun u : A' ↦ g u + f' u) (Finset.mem_attach _ ⟨x.1, hx⟩)))
        rw [abs_le] at h1 ⊢
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · have hx0 : x.1 = y₀ := (Finset.mem_insert.mp x.2).resolve_right hx
        change |L_lo - f' ⟨y.1, hy⟩| ≤ dist x.1 y.1 ∧ dist x.1 y.1 ≤ L_lo + f' ⟨y.1, hy⟩
        rw [hx0, hy₀_dist ⟨y.1, hy⟩]
        have h1 : |g ⟨y.1, hy⟩ - f' ⟨y.1, hy⟩| ≤ L_lo :=
          (Finset.le_sup' (f := fun u : A' ↦ |g u - f' u|) (Finset.mem_attach _ ⟨y.1, hy⟩)).trans
            (le_max_right _ _)
        have h2 : L_lo ≤ g ⟨y.1, hy⟩ + f' ⟨y.1, hy⟩ :=
          hL_le.trans ((min_le_right _ _).trans
            (Finset.inf'_le (f := fun u : A' ↦ g u + f' u) (Finset.mem_attach _ ⟨y.1, hy⟩)))
        rw [abs_le] at h1 ⊢
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · have hx0 : x.1 = y₀ := (Finset.mem_insert.mp x.2).resolve_right hx
        have hy0 : y.1 = y₀ := (Finset.mem_insert.mp y.2).resolve_right hy
        change |L_lo - L_lo| ≤ dist x.1 y.1 ∧ dist x.1 y.1 ≤ L_lo + L_lo
        rw [hx0, hy0, dist_self]; exact ⟨by simp, by linarith⟩
  have hp'' : ∀ x : A'', |pv - douchaP x.1| ≤ f'' x := fun x ↦ by
    dsimp only [f'']; split_ifs with hx
    · exact hp_compat ⟨x.1, hx⟩
    · have hx0 : x.1 = y₀ := (Finset.mem_insert.mp x.2).resolve_right hx
      rw [hx0, hy₀_p, sub_zero, abs_of_pos hpv_pos]; exact le_max_left _ _
  have h2p'' : f'' a₀'' ≤ 2 * pv := by
    simp only [f'', a₀'', hy₀_not, ↓reduceDIte]
    exact hL_le.trans (min_le_left _ _)
  have hr'' : ∀ x : A'', dist a₀''.1 (douchaR x.1) ≤ f'' x := fun x ↦ by
    dsimp only [f'']; split_ifs with hx
    · change dist y₀ (douchaR x.1) ≤ f' ⟨x.1, hx⟩
      rw [hy₀_dist ⟨douchaR x.1, hA'_inv x.1 hx⟩,
        hg_on_F ⟨douchaR x.1, hA'_inv x.1 hx⟩ (Finset.mem_image_of_mem _ hx)]
      exact hd₀_le_f' ⟨x.1, hx⟩
    · have hx0 : x.1 = y₀ := (Finset.mem_insert.mp x.2).resolve_right hx
      change dist y₀ (douchaR x.1) ≤ L_lo
      rw [hx0, hy₀_fix, dist_self]; exact hL_pos.le
  obtain ⟨z, _, _, hz_dist⟩ :=
    douchaSpace_exists_exact_nonfixed A'' a₀'' hy₀_fix pv hpv_pos f'' hf''_ext hp'' h2p'' hr''
  refine ⟨z, fun a ↦ ?_⟩
  have ha' : a.1 ∈ A' := Finset.mem_union_left _ a.2
  have hza := hz_dist ⟨a.1, Finset.mem_insert_of_mem ha'⟩
  simpa [f'', ha', hf'_eq a] using hza

/-- `douchaR` on `DouchaSpace` satisfies Doucha's one-point retraction extension property. -/
lemma douchaSpace_hasOnePointRetractionExt
    (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B)
    (hb : b ∉ A) (hAb : A ∪ {b} = Set.univ)
    (r : B → B) (p : B → ℝ) (htr : IsRetractionTriple r p)
    (hA_inv : ∀ a ∈ A, r a ∈ A) (i : A → DouchaSpace) (hi : Isometry i)
    (hcomm : ∀ a : A, douchaR (i a) = i ⟨r a.1, hA_inv a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist douchaR (i a) = p a.1) :
    ∃ i' : B → DouchaSpace, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
      (∀ x : B, douchaR (i' x) = i' (r x)) ∧ (∀ x : B, retractDist douchaR (i' x) = p x) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let Afin : Finset B := A.toFinset
  let M : Finset DouchaSpace := Afin.attach.image fun a ↦ i ⟨a.1, Set.mem_toFinset.mp a.2⟩
  have hM_inv : ∀ y ∈ M, douchaR y ∈ M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    have haA : a.1 ∈ A := Set.mem_toFinset.mp a.2
    rw [hcomm ⟨a.1, haA⟩]
    exact Finset.mem_image.mpr
      ⟨⟨r a.1, Set.mem_toFinset.mpr (hA_inv a.1 haA)⟩, Finset.mem_attach _ _, rfl⟩
  let invI : M → A := fun y ↦
    let a := (Finset.mem_image.mp y.2).choose
    ⟨a.1, Set.mem_toFinset.mp a.2⟩
  have hinvI : ∀ y : M, i (invI y) = y.1 := fun y ↦ (Finset.mem_image.mp y.2).choose_spec.2
  have hinvI_i : ∀ a : A,
      invI ⟨i a, Finset.mem_image.mpr
        ⟨⟨a.1, Set.mem_toFinset.mpr a.2⟩, Finset.mem_attach _ _, rfl⟩⟩ = a := fun a ↦
    hi.injective (hinvI _)
  let f : M → ℝ := fun y ↦ dist b (invI y).1
  have hf_ext : IsOnePointMetricExt f := by
    refine ⟨fun y ↦ dist_pos.mpr fun hEq ↦ hb (hEq ▸ (invI y).2), fun y₁ y₂ ↦ ?_⟩
    have hd : dist y₁ y₂ = dist (invI y₁).1 (invI y₂).1 := by
      change dist y₁.1 y₂.1 = _
      rw [← hinvI y₁, ← hinvI y₂, hi.dist_eq]; rfl
    rw [hd]
    exact ⟨by dsimp only [f]; rw [dist_comm b (invI y₁).1, dist_comm b (invI y₂).1]
              exact abs_dist_sub_le (invI y₁).1 (invI y₂).1 b,
      by dsimp only [f]; rw [dist_comm b (invI y₁).1]
         exact dist_triangle (invI y₁).1 b (invI y₂).1⟩
  have h_exists_z : ∃ z : DouchaSpace,
      (∀ a : A, dist z (i a) = dist b a.1) ∧
      (douchaR z = if hr_b : r b = b then z else
        i ⟨r b, by
          have hmem : r b ∈ A ∪ {b} := hAb.symm ▸ Set.mem_univ (r b)
          exact hmem.resolve_right fun hEq ↦ hr_b (Set.mem_singleton_iff.mp hEq)⟩) ∧
      douchaP z = p b := by
    by_cases hrb : r b = b
    · have hpb0 : p b = 0 := (htr.p_eq_zero_iff b).mpr hrb
      have hp_le : ∀ y : M, douchaP y.1 ≤ f y := fun y ↦ by
        rw [← hinvI y, douchaP_eq_retractDist, hdist (invI y)]
        have hlip := htr.p_lipschitz.dist_le_mul (invI y).1 b
        rw [NNReal.coe_one, one_mul, Real.dist_eq, hpb0, sub_zero,
          abs_of_nonneg (htr.p_nonneg _), dist_comm (invI y).1 b] at hlip
        exact hlip
      have hr_le : ∀ y : M, f ⟨douchaR y.1, hM_inv y.1 y.2⟩ ≤ f y := fun y ↦ by
        have hy_r : invI ⟨douchaR y.1, hM_inv y.1 y.2⟩ = ⟨r (invI y).1, hA_inv _ (invI y).2⟩ := by
          apply hi.injective
          rw [hinvI, ← hcomm (invI y), hinvI]
        dsimp only [f]
        rw [hy_r]
        have hlip := htr.r_lipschitz.dist_le_mul b (invI y).1
        rw [NNReal.coe_one, one_mul, hrb] at hlip
        exact hlip
      obtain ⟨z, hz_fix, hz_p, hz_dist⟩ :=
        douchaSpace_exists_exact_fixed M hM_inv f hf_ext hp_le hr_le
      refine ⟨z, fun a ↦ ?_, by simp [hrb, hz_fix], hz_p.trans hpb0.symm⟩
      let y : M := ⟨i a, Finset.mem_image.mpr
        ⟨⟨a.1, Set.mem_toFinset.mpr a.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      simpa [y, f, hinvI_i a] using hz_dist y
    · have hrbA : r b ∈ A := by
        have hmem : r b ∈ A ∪ {b} := hAb.symm ▸ Set.mem_univ (r b)
        exact hmem.resolve_right fun hEq ↦ hrb (Set.mem_singleton_iff.mp hEq)
      have hpb_pos : 0 < p b :=
        lt_of_le_of_ne (htr.p_nonneg b) fun h0 ↦ hrb ((htr.p_eq_zero_iff b).mp h0.symm)
      let a₀ : M := ⟨i ⟨r b, hrbA⟩, Finset.mem_image.mpr
        ⟨⟨r b, Set.mem_toFinset.mpr hrbA⟩, Finset.mem_attach _ _, rfl⟩⟩
      have ha₀_fix : douchaR a₀.1 = a₀.1 := by
        change douchaR (i ⟨r b, hrbA⟩) = i ⟨r b, hrbA⟩
        rw [hcomm ⟨r b, hrbA⟩]
        congr 1; exact Subtype.ext (htr.r_idem b)
      have hp_compat : ∀ y : M, |p b - douchaP y.1| ≤ f y := fun y ↦ by
        rw [← hinvI y, douchaP_eq_retractDist, hdist (invI y)]
        have hlip := htr.p_lipschitz.dist_le_mul b (invI y).1
        simpa [Real.dist_eq, f] using hlip
      have h2p : f a₀ ≤ 2 * p b := by
        dsimp only [f]
        rw [hinvI_i ⟨r b, hrbA⟩]
        exact htr.dist_r_le_two_mul_p b
      have hr_compat : ∀ y : M, dist a₀.1 (douchaR y.1) ≤ f y := fun y ↦ by
        change dist (i ⟨r b, hrbA⟩) (douchaR y.1) ≤ dist b (invI y).1
        rw [← hinvI y, hcomm (invI y), hi.dist_eq, Subtype.dist_eq]
        have hlip := htr.r_lipschitz.dist_le_mul b (invI y).1
        simpa using hlip
      obtain ⟨z, hz_r, hz_p, hz_dist⟩ :=
        douchaSpace_exists_exact_nonfixed M a₀ ha₀_fix (p b) hpb_pos f hf_ext hp_compat h2p
          hr_compat
      refine ⟨z, fun a ↦ ?_, by simp [hrb, hz_r, a₀], hz_p⟩
      let y : M := ⟨i a, Finset.mem_image.mpr
        ⟨⟨a.1, Set.mem_toFinset.mpr a.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      simpa [y, f, hinvI_i a] using hz_dist y
  obtain ⟨z, hz_dist, hz_r, hz_p⟩ := h_exists_z
  let i' : B → DouchaSpace := fun x ↦ if hx : x ∈ A then i ⟨x, hx⟩ else z
  have hx_eq_b : ∀ x : B, x ∉ A → x = b := fun x hx ↦ by
    have hmem : x ∈ A ∪ {b} := hAb.symm ▸ Set.mem_univ x
    exact Set.mem_singleton_iff.mp (hmem.resolve_left hx)
  refine ⟨i', ?_, fun a ↦ by simp [i', a.2], fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [i', hx, hy, ↓reduceDIte]; exact hi.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
    · simp only [i', hx, hy, ↓reduceDIte]
      rw [dist_comm (i ⟨x, hx⟩) z, hz_dist ⟨x, hx⟩, hx_eq_b y hy, dist_comm b x]
    · simp only [i', hx, hy, ↓reduceDIte]
      rw [hz_dist ⟨y, hy⟩, hx_eq_b x hx]
    · simp only [i', hx, hy, ↓reduceDIte, dist_self]
      rw [hx_eq_b x hx, hx_eq_b y hy, dist_self]
  · by_cases hx : x ∈ A
    · simp only [i', hx, hA_inv x hx, ↓reduceDIte]
      exact hcomm ⟨x, hx⟩
    · rw [hx_eq_b x hx]
      simp only [i', hb, ↓reduceDIte]
      rw [hz_r]
      by_cases hrb : r b = b
      · simp [hrb, hb]
      · have hrbA : r b ∈ A := by
          have hmem : r b ∈ A ∪ {b} := hAb.symm ▸ Set.mem_univ (r b)
          exact hmem.resolve_right fun hEq ↦ hrb (Set.mem_singleton_iff.mp hEq)
        simp [hrb, hrbA]
  · by_cases hx : x ∈ A
    · simp only [i', hx, ↓reduceDIte]; exact hdist ⟨x, hx⟩
    · rw [hx_eq_b x hx]
      simp only [i', hb, ↓reduceDIte, ← douchaP_eq_retractDist]
      exact hz_p

/-- **Doucha's existence theorem** (Israel J. Math. 218 (2017), Theorem 2.8 & Lemma 2.10):
there exists a $1$-Lipschitz retraction `U : LipschitzRetraction` on `Metric.CompleteUrysohn`
satisfying the one-point retraction extension property $(\mathrm{UR})$
(`HasOnePointRetractionExt U`), with proper unbounded retract. -/
theorem exists_onePointRetractionExt :
    ∃ U : LipschitzRetraction, HasOnePointRetractionExt U ∧
      Set.range U ≠ Set.univ ∧ ¬ Bornology.IsBounded (Set.range U) := by
  obtain ⟨e⟩ := exists_isometryEquiv_completeUrysohn_of_hasFiniteMetricExtension DouchaSpace
    douchaSpace_hasFiniteMetricExtension
  let U_fun : CompleteUrysohn → CompleteUrysohn := fun x ↦ e (douchaR (e.symm x))
  have hLip : LipschitzWith 1 U_fun := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, U_fun, e.dist_eq]
    have h1 := douchaR_lipschitz.dist_le_mul (e.symm x) (e.symm y)
    simpa [e.symm.dist_eq] using h1
  have hidem : ∀ x, U_fun (U_fun x) = U_fun x := fun x ↦ by
    simp [U_fun, douchaR_idem]
  let U : LipschitzRetraction := ⟨U_fun, hLip, hidem⟩
  have hcomm_e : ∀ z : DouchaSpace, U (e z) = e (douchaR z) := fun z ↦ by
    change U_fun (e z) = e (douchaR z)
    simp [U_fun]
  have hdist_e : ∀ z : DouchaSpace, retractDist U (e z) = retractDist douchaR z :=
    retractDist_isometry_conj e hcomm_e
  have hdist_eq : ∀ x : CompleteUrysohn, retractDist U x = retractDist douchaR (e.symm x) :=
    fun x ↦ by
    simpa using hdist_e (e.symm x)
  have hUR : HasOnePointRetractionExt U := by
    intro B _ _ A b hb hAb r p htr hA_inv i hi hcomm hdist
    let j : A → DouchaSpace := fun a ↦ e.symm (i a)
    have hj : Isometry j := e.symm.isometry.comp hi
    have hj_comm : ∀ a : A, douchaR (j a) = j ⟨r a.1, hA_inv a.1 a.2⟩ := fun a ↦ by
      apply e.injective
      have hc := hcomm a
      simpa [U, U_fun, j] using hc
    have hj_dist : ∀ a : A, retractDist douchaR (j a) = p a.1 := fun a ↦ by
      rw [← hdist_eq (i a)]; exact hdist a
    obtain ⟨j', hj', hj'_ext, hj'_comm, hj'_dist⟩ :=
      douchaSpace_hasOnePointRetractionExt B A b hb hAb r p htr hA_inv j hj hj_comm hj_dist
    refine ⟨fun x ↦ e (j' x), e.isometry.comp hj', fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [hj'_ext a, j]
    · rw [hcomm_e, hj'_comm x]
    · rw [hdist_e]; exact hj'_dist x
  let x₀ : DouchaRat := douchaR0 ⟨0⟩
  have hx₀_fix : douchaR0 x₀ = x₀ := douchaR0_idem ⟨0⟩
  have hx₀_p : douchaP0 x₀ = 0 := (douchaP0_zero_iff x₀).mpr hx₀_fix
  have hproper : Set.range U ≠ Set.univ := by
    intro h_univ
    let S : Finset DouchaRat := {x₀}
    let s₀ : S := ⟨x₀, Finset.mem_singleton_self x₀⟩
    have hf1 : IsOnePointMetricExt (fun _ : S ↦ ((1 : ℚ) : ℝ)) := by
      refine ⟨fun _ ↦ by norm_num, fun a₁ a₂ ↦ ?_⟩
      have hEq : a₁ = a₂ := Subtype.ext
        ((Finset.mem_singleton.mp a₁.2).trans (Finset.mem_singleton.mp a₂.2).symm)
      subst hEq
      simp [dist_self]
    obtain ⟨w, _, hw_p, _⟩ := douchaRat_exists_nonfixed S s₀ hx₀_fix 1 one_pos (fun _ ↦ 1) hf1
      (fun a ↦ by rw [Finset.mem_singleton.mp a.2, hx₀_p]; norm_num)
      (by norm_num)
      (fun a ↦ by rw [Finset.mem_singleton.mp a.2, hx₀_fix, dist_self]; norm_num)
    have hmem : e (coeDoucha w) ∈ Set.range U := h_univ ▸ Set.mem_univ _
    have hzero : retractDist U (e (coeDoucha w)) = 0 := retractDist_eq_zero_of_mem_range hmem
    rw [hdist_e, ← douchaP_eq_retractDist, douchaP_coe, hw_p] at hzero
    norm_num at hzero
  have hunbdd : ¬ Bornology.IsBounded (Set.range U) := by
    intro hbdd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    obtain ⟨q, hq⟩ := exists_rat_gt (max C 0 + 1)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith [le_max_right C 0]
    let S : Finset DouchaRat := {x₀}
    have hS_inv : ∀ a ∈ S, douchaR0 a ∈ S := fun a ha ↦ by
      rw [Finset.mem_singleton.mp ha, hx₀_fix]; exact Finset.mem_singleton_self x₀
    have hf_q : IsOnePointMetricExt (fun _ : S ↦ (q : ℝ)) := by
      refine ⟨fun _ ↦ hq_pos, fun a₁ a₂ ↦ ?_⟩
      have hEq : a₁ = a₂ := Subtype.ext
        ((Finset.mem_singleton.mp a₁.2).trans (Finset.mem_singleton.mp a₂.2).symm)
      subst hEq
      exact ⟨by simp [dist_self], by rw [dist_self]; linarith⟩
    obtain ⟨w, hw_fix, _, hw_dist⟩ := douchaRat_exists_fixed S hS_inv (fun _ ↦ q)
      (Finset.singleton_nonempty x₀) hf_q
      (fun a ↦ by rw [Finset.mem_singleton.mp a.2, hx₀_p]; exact hq_pos.le)
      (fun _ ↦ le_rfl)
    have hw_mem : e (coeDoucha w) ∈ Set.range U :=
      ⟨e (coeDoucha w), by rw [hcomm_e, douchaR_coe, hw_fix]⟩
    have hx₀_mem : e (coeDoucha x₀) ∈ Set.range U :=
      ⟨e (coeDoucha x₀), by rw [hcomm_e, douchaR_coe, hx₀_fix]⟩
    have hle := hC hw_mem hx₀_mem
    rw [e.dist_eq, isometry_coeDoucha.dist_eq,
      hw_dist ⟨x₀, Finset.mem_singleton_self x₀⟩] at hle
    linarith [le_max_left C 0]
  exact ⟨U, hUR, hproper, hunbdd⟩

end Papers.arxiv_2604_05813
