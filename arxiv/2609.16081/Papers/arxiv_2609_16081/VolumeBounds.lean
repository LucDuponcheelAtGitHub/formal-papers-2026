module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16081.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Volume and Blichfeldt Bounds for $n$-Enclosing Spheres in $\mathbb{R}^d$

Establishes the upper and lower volume-radius inequalities for the $d$-LUBOR $R_n^{(d)}$ in
arbitrary dimension $d \ge 2$, proving both the planar bounds $\sqrt{n/\pi} < R_n < \sqrt{2} +
\sqrt{n/\pi}$ and the higher-dimensional bounds
$(n \Gamma(d/2 + 1))^{1/d} / \sqrt{\pi} < R_n^{(d)} < (n \Gamma(d/2 + 1))^{1/d} / \sqrt{\pi}
+ \sqrt{d}$.

## Main declarations

- `IsGenericCenter`, `dense_isGenericCenter`: density of centers in $\mathbb{R}^d$ avoiding
  all integer lattice points and having pairwise distinct distances to all lattice points.
- `exists_isNEnclosing_of_closedBall_card_le`: existence of an $n$-enclosing sphere of larger
  radius from any generic center whose closed ball contains at most $n$ lattice points.
- `exists_center_card_le_at_lubor`: compactness extraction of a limiting sphere of radius
  $R_n^{(d)}$ enclosing at most $n$ interior lattice points.
- `lubor_lt_vol_add_sqrt`, `vol_le_lubor`: upper and lower volume-radius bounds for
  $R_n^{(d)}$ ($d \ge 2$).

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 3, Lemma 8 (`[Zhao2025Aug, Theorem 9]`): planar bounds on $R_n$.
  - Section 7, Theorem 26 (line 657): higher-dimensional bounds on $R_n^{(d)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric MeasureTheory

/-- Integer translation of the center shifts the integer lattice points inside a ball by `-w`. -/
lemma card_interiorLatticePoints_add_latticePoint (d : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℤ) (r : ℝ) :
    (interiorLatticePoints d (c + latticePoint d w) r).card =
      (interiorLatticePoints d c r).card := by
  refine Finset.card_bij (fun z _ ↦ z - w) ?_ ?_ ?_
  · intro z hz
    rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, latticePoint_apply, Pi.sub_apply, Int.cast_sub]
    ring
  · intro z₁ _ z₂ _ h
    exact sub_left_injective h
  · intro z hz
    refine ⟨z + w, ?_, add_sub_cancel_right z w⟩
    rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, latticePoint_apply, Pi.add_apply, Int.cast_add]
    ring

/-- Integer translation of the center preserves the number of decorations on a sphere. -/
lemma card_decorations_add_latticePoint (d : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℤ) (r : ℝ) :
    (decorations d (c + latticePoint d w) r).card = (decorations d c r).card := by
  refine Finset.card_bij (fun z _ ↦ z - w) ?_ ?_ ?_
  · intro z hz
    rw [mem_decorations, mem_sphere, dist_eq_norm] at hz ⊢
    convert hz using 2
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, latticePoint_apply, Pi.sub_apply, Int.cast_sub]
    ring
  · intro z₁ _ z₂ _ h
    exact sub_left_injective h
  · intro z hz
    refine ⟨z + w, ?_, add_sub_cancel_right z w⟩
    rw [mem_decorations, mem_sphere, dist_eq_norm] at hz ⊢
    convert hz using 2
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, latticePoint_apply, Pi.add_apply, Int.cast_add]
    ring

/-- Reducing any center modulo `ℤ^d` produces a center in `[0, 1]^d` with the same interior
lattice point count and decoration count. -/
lemma exists_unitBox_center_eq_counts (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ c' : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, 0 ≤ c' i ∧ c' i ≤ 1) ∧
      (interiorLatticePoints d c' r).card = (interiorLatticePoints d c r).card ∧
      (decorations d c' r).card = (decorations d c r).card := by
  let w : Fin d → ℤ := fun i ↦ -⌊c i⌋
  refine ⟨c + latticePoint d w, fun i ↦ ?_,
    card_interiorLatticePoints_add_latticePoint d c w r,
    card_decorations_add_latticePoint d c w r⟩
  simp only [PiLp.add_apply, latticePoint_apply, Int.cast_neg, w]
  exact ⟨by linarith [Int.floor_le (c i)], by linarith [Int.lt_floor_add_one (c i)]⟩

/-- A center `c ∈ ℝ^d` is generic if it is not a lattice point and its distances to all integer
lattice points are pairwise distinct. -/
@[expose]
def IsGenericCenter (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective (fun z ↦ dist (latticePoint d z) c) ∧ ∀ z : Fin d → ℤ, latticePoint d z ≠ c

/-- For two distinct lattice points `z₁ ≠ z₂`, the set of centers `c` at unequal distances from
`latticePoint d z₁` and `latticePoint d z₂` is open and dense in `ℝ^d`. -/
lemma isOpen_and_dense_dist_ne {d : ℕ} {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    IsOpen {c : EuclideanSpace ℝ (Fin d) |
      dist (latticePoint d z₁) c ≠ dist (latticePoint d z₂) c} ∧
    Dense {c : EuclideanSpace ℝ (Fin d) |
      dist (latticePoint d z₁) c ≠ dist (latticePoint d z₂) c} := by
  have hpne : latticePoint d z₁ ≠ latticePoint d z₂ := fun h ↦ hne (latticePoint_injective d h)
  refine ⟨isOpen_ne_fun (continuous_const.dist continuous_id)
    (continuous_const.dist continuous_id), ?_⟩
  rw [Metric.dense_iff]
  intro c r hr
  by_cases hdist : dist (latticePoint d z₁) c ≠ dist (latticePoint d z₂) c
  · exact ⟨c, Metric.mem_ball_self hr, hdist⟩
  · push Not at hdist
    let u : EuclideanSpace ℝ (Fin d) := latticePoint d z₁ - latticePoint d z₂
    have hu : u ≠ 0 := sub_ne_zero.mpr hpne
    let t : ℝ := r / (2 * ‖u‖)
    have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hu))
    refine ⟨c + t • u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      calc t * ‖u‖ = r / 2 := by dsimp [t]; field_simp
        _ < r := half_lt_self hr
    · intro heq
      have hsq : dist (latticePoint d z₁) (c + t • u) ^ 2 =
          dist (latticePoint d z₂) (c + t • u) ^ 2 := by rw [heq]
      have hsq0 : dist (latticePoint d z₁) c ^ 2 = dist (latticePoint d z₂) c ^ 2 := by rw [hdist]
      simp only [dist_eq_norm, norm_sub_sq_real] at hsq hsq0
      have hlin : inner ℝ (latticePoint d z₁ - latticePoint d z₂) (t • u) = 0 := by
        have h1 : inner ℝ (latticePoint d z₁) (c + t • u) =
            inner ℝ (latticePoint d z₁) c + inner ℝ (latticePoint d z₁) (t • u) :=
          inner_add_right _ _ _
        have h2 : inner ℝ (latticePoint d z₂) (c + t • u) =
            inner ℝ (latticePoint d z₂) c + inner ℝ (latticePoint d z₂) (t • u) :=
          inner_add_right _ _ _
        rw [inner_sub_left]
        linarith
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at hlin
      exact mul_ne_zero ht.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) hlin

/-- Generic centers form a dense subset of `ℝ^d` for every `d ≥ 1`. -/
theorem dense_isGenericCenter {d : ℕ} (hd : 1 ≤ d) :
    Dense {c : EuclideanSpace ℝ (Fin d) | IsGenericCenter d c} := by
  let U : (Fin d → ℤ) × (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦
    if p.1 = p.2 then
      {c | latticePoint d p.1 ≠ c}
    else
      {c | dist (latticePoint d p.1) c ≠ dist (latticePoint d p.2) c}
  have hrew : {c : EuclideanSpace ℝ (Fin d) | IsGenericCenter d c} = ⋂ p, U p := by
    ext c
    simp only [IsGenericCenter, Function.Injective, Set.mem_ofPred_eq, Set.mem_iInter, U]
    constructor
    · rintro ⟨hinj, hne⟩ ⟨z₁, z₂⟩
      split_ifs with h
      · exact hne z₁
      · exact fun heq ↦ h (hinj heq)
    · intro h
      refine ⟨fun {z₁ z₂} heq ↦ ?_, fun z ↦ ?_⟩
      · by_contra hne
        have hp := h (z₁, z₂)
        simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hp
        exact hp heq
      · have hp := h (z, z)
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hp
        exact hp
  rw [hrew]
  refine dense_iInter_of_isOpen (fun p ↦ ?_) (fun p ↦ ?_)
  · dsimp [U]
    split_ifs with h
    · exact isOpen_ne_fun (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ latticePoint d p.1)
        (g := id) continuous_const continuous_id
    · exact (isOpen_and_dense_dist_ne h).1
  · dsimp [U]
    split_ifs with h
    · rw [Metric.dense_iff]
      intro c r hr
      by_cases hne : latticePoint d p.1 ≠ c
      · exact ⟨c, Metric.mem_ball_self hr, hne⟩
      · push Not at hne
        let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
        let t : ℝ := r / (2 * (‖u‖ + 1))
        have ht : 0 < t := div_pos hr (mul_pos two_pos (by positivity))
        refine ⟨c + t • u, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          calc t * ‖u‖ ≤ t * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
            _ = r / 2 := by dsimp [t]; field_simp
            _ < r := half_lt_self hr
        · intro heq
          have hzero : t • u = 0 := add_eq_left.mp (heq.symm.trans hne)
          have hu0 : u = 0 := (smul_eq_zero.mp hzero).resolve_left ht.ne'
          have h1 : (1 : ℝ) = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hu0
          norm_num at h1
    · exact (isOpen_and_dense_dist_ne h).2

/-- Given a generic center `c` and radius `r₀ ≥ 0` whose closed ball contains at most `n`
lattice points, there exists `r > r₀` enclosing precisely `n` interior lattice points. -/
theorem exists_isNEnclosing_of_closedBall_card_le {d n : ℕ} (hd : 1 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsGenericCenter d c) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hcard : (interiorLatticePoints d c r₀ ∪ decorations d c r₀).card ≤ n) :
    ∃ r : ℝ, r₀ < r ∧ IsNEnclosing d n c r := by
  let i₀ : Fin d := ⟨0, hd⟩
  let R : ℝ := r₀ + ‖c‖ + (n + 2 : ℝ)
  let S : Finset (Fin d → ℤ) := interiorLatticePoints d c R
  have hS_ge : n + 1 ≤ S.card := by
    let f : Fin (n + 1) → (Fin d → ℤ) := fun k ↦ fun i ↦ if i = i₀ then (k : ℤ) else 0
    have hsub : Finset.univ.image f ⊆ S := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [mem_interiorLatticePoints, mem_ball]
      calc dist (latticePoint d (f k)) c
          ≤ dist (latticePoint d (f k)) 0 + dist 0 c := dist_triangle _ _ _
        _ = ‖latticePoint d (f k)‖ + ‖c‖ := by simp [dist_zero_left]
        _ ≤ (k : ℝ) + ‖c‖ := by
          gcongr
          rw [EuclideanSpace.norm_eq]
          have hsum : ∑ i : Fin d, ‖latticePoint d (f k) i‖ ^ 2 = (k : ℝ) ^ 2 := by
            rw [Finset.sum_eq_single i₀]
            · simp [f, latticePoint_apply]
            · intro i _ hi; simp [f, hi, latticePoint_apply]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hsum, Real.sqrt_sq (Nat.cast_nonneg k)]
        _ < R := by
          have hk : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast k.isLt
          dsimp [R]; linarith
    have hfinj : Function.Injective f := by
      intro k₁ k₂ hk
      have := congr_fun hk i₀
      simp only [f, ↓reduceIte] at this
      exact Fin.ext (by exact_mod_cast this)
    calc n + 1 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hfinj]; simp
      _ ≤ S.card := Finset.card_le_card hsub
  let g : (Fin d → ℤ) ↪ ℝ := ⟨fun z ↦ dist (latticePoint d z) c, hc.1⟩
  let D : Finset ℝ := S.map g
  have hD_card : D.card = S.card := Finset.card_map g
  let ord : Fin D.card ↪o ℝ := D.orderEmbOfFin rfl
  have hn_lt_D : n < D.card := by omega
  have hord_lt_R : ∀ m (hm : m < D.card), ord ⟨m, hm⟩ < R := by
    intro m hm
    rcases Finset.mem_map.mp (Finset.orderEmbOfFin_mem D rfl ⟨m, hm⟩) with ⟨z, hz, hgz⟩
    rw [← hgz]
    exact mem_ball.mp (mem_interiorLatticePoints.mp hz)
  have hord_pos : ∀ m (hm : m < D.card), 0 < ord ⟨m, hm⟩ := by
    intro m hm
    rcases Finset.mem_map.mp (Finset.orderEmbOfFin_mem D rfl ⟨m, hm⟩) with ⟨z, _, hgz⟩
    rw [← hgz]
    exact dist_pos.mpr (hc.2 z)
  have hr₀_lt_ord_n : r₀ < ord ⟨n, hn_lt_D⟩ := by
    by_contra hle
    push Not at hle
    have hsub : (Finset.Iic (⟨n, hn_lt_D⟩ : Fin D.card)).map ord.toEmbedding ⊆
        (interiorLatticePoints d c r₀ ∪ decorations d c r₀).map g := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨idx, hidx, rfl⟩
      simp only [Finset.mem_Iic] at hidx
      have hxD : ord idx ∈ D := Finset.orderEmbOfFin_mem D rfl idx
      rcases Finset.mem_map.mp hxD with ⟨z, _, hgz⟩
      refine Finset.mem_map.mpr ⟨z, ?_, hgz⟩
      rw [interiorLatticePoints_union_decorations, mem_closedBall]
      change g z ≤ r₀
      rw [hgz]
      exact le_trans (ord.monotone hidx) hle
    have hle_card := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iic] at hle_card
    omega
  have hcard_eq : ∀ r : ℝ, 0 < r → r ≤ R →
      (interiorLatticePoints d c r).card =
        (Finset.univ.filter (fun idx : Fin D.card ↦ ord idx < r)).card := by
    intro r _ hrR
    refine Finset.card_bij (fun z hz ↦
      (D.orderIsoOfFin rfl).symm ⟨g z, Finset.mem_map.mpr ⟨z, ?_, rfl⟩⟩) ?_ ?_ ?_
    · rw [mem_interiorLatticePoints, mem_ball] at hz ⊢
      exact lt_of_lt_of_le hz hrR
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hord_apply : ord ((D.orderIsoOfFin rfl).symm ⟨g z,
          Finset.mem_map.mpr ⟨z, by
            rw [mem_interiorLatticePoints, mem_ball] at hz ⊢
            exact lt_of_lt_of_le hz hrR, rfl⟩⟩) = g z := by
        change ((D.orderIsoOfFin rfl) ((D.orderIsoOfFin rfl).symm _)).1 = g z
        simp
      rw [hord_apply]
      exact mem_ball.mp (mem_interiorLatticePoints.mp hz)
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 : (D.orderIsoOfFin rfl) ((D.orderIsoOfFin rfl).symm ⟨g z₁,
          Finset.mem_map.mpr ⟨z₁, by
            rw [mem_interiorLatticePoints, mem_ball] at hz₁ ⊢
            exact lt_of_lt_of_le hz₁ hrR, rfl⟩⟩) =
          (D.orderIsoOfFin rfl) ((D.orderIsoOfFin rfl).symm ⟨g z₂,
          Finset.mem_map.mpr ⟨z₂, by
            rw [mem_interiorLatticePoints, mem_ball] at hz₂ ⊢
            exact lt_of_lt_of_le hz₂ hrR, rfl⟩⟩) :=
        congr_arg (D.orderIsoOfFin rfl) h
      simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
      exact hc.1 h1
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rcases Finset.mem_map.mp (Finset.orderEmbOfFin_mem D rfl idx) with ⟨z, _, hgz⟩
      have hdist : dist (latticePoint d z) c < r := by
        change g z < r
        rw [hgz]
        exact hidx
      refine ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hdist), ?_⟩
      apply (D.orderIsoOfFin rfl).injective
      ext
      simp only [OrderIso.apply_symm_apply]
      exact hgz
  by_cases hn0 : n = 0
  · subst hn0
    let r : ℝ := (r₀ + ord ⟨0, hn_lt_D⟩) / 2
    have hord0 : r₀ < ord ⟨0, hn_lt_D⟩ := hr₀_lt_ord_n
    have hr_gt_r₀ : r₀ < r := by dsimp [r]; linarith
    have hr_lt_ord0 : r < ord ⟨0, hn_lt_D⟩ := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt hr₀ hr_gt_r₀
    have hr_lt_R : r ≤ R := le_trans hr_lt_ord0.le (hord_lt_R 0 hn_lt_D).le
    have : NeZero D.card := ⟨by omega⟩
    refine ⟨r, hr_gt_r₀, hr_pos, ?_⟩
    rw [hcard_eq r hr_pos hr_lt_R, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _ hlt
    have h0le : ord ⟨0, hn_lt_D⟩ ≤ ord idx := ord.monotone (Fin.zero_le idx)
    linarith
  · have hn1_lt : n - 1 < D.card := by omega
    let low : ℝ := max r₀ (ord ⟨n - 1, hn1_lt⟩)
    have hlow_lt : low < ord ⟨n, hn_lt_D⟩ :=
      max_lt hr₀_lt_ord_n (ord.strictMono
        (by exact Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one))
    let r : ℝ := (low + ord ⟨n, hn_lt_D⟩) / 2
    have hr_gt_low : low < r := by dsimp [r]; linarith
    have hr_lt_ordn : r < ord ⟨n, hn_lt_D⟩ := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_of_le_left hr₀) hr_gt_low
    have hr_lt_R : r ≤ R := le_trans hr_lt_ordn.le (hord_lt_R n hn_lt_D).le
    refine ⟨r, lt_of_le_of_lt (le_max_left _ _) hr_gt_low, hr_pos, ?_⟩
    rw [hcard_eq r hr_pos hr_lt_R]
    have hfilt : Finset.univ.filter (fun idx : Fin D.card ↦ ord idx < r) =
        Finset.Iic (⟨n - 1, hn1_lt⟩ : Fin D.card) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      constructor
      · intro hlt
        by_contra hgt
        have hlt_idx : (⟨n - 1, hn1_lt⟩ : Fin D.card) < idx := lt_of_not_ge hgt
        have hn_le : (⟨n, hn_lt_D⟩ : Fin D.card) ≤ idx := by
          rw [Fin.le_def]
          rw [Fin.lt_def] at hlt_idx
          dsimp at hlt_idx ⊢
          omega
        have := ord.monotone hn_le
        linarith
      · intro hle
        have : ord idx ≤ ord ⟨n - 1, hn1_lt⟩ := ord.monotone hle
        have : ord ⟨n - 1, hn1_lt⟩ ≤ low := le_max_right _ _
        linarith
    rw [hfilt, Fin.card_Iic]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)

/-- For every `d ≥ 1` and `n ≥ 0`, the set of radii of `n`-enclosing spheres is nonempty. -/
theorem enclosingRadii_nonempty {d n : ℕ} (hd : 1 ≤ d) : (enclosingRadii d n).Nonempty := by
  rcases Metric.dense_iff.mp (dense_isGenericCenter hd) 0 1 zero_lt_one with ⟨c, _, hc⟩
  have hempty : (interiorLatticePoints d c 0 ∪ decorations d c 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [interiorLatticePoints_union_decorations, mem_closedBall, dist_le_zero] at hz
    exact hc.2 z hz
  rcases exists_isNEnclosing_of_closedBall_card_le hd hc le_rfl (by omega) with ⟨r, _, hr⟩
  exact ⟨r, c, hr⟩

/-- Half-open unit cube `z + [0, 1)^d` in `ℝ^d`. -/
def unitCube (d : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1}

lemma mem_unitCube_floor (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCube d (fun i ↦ ⌊x i⌋) :=
  fun i ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩

lemma pairwise_disjoint_unitCube (d : ℕ) :
    Pairwise (fun z₁ z₂ ↦ Disjoint (unitCube d z₁) (unitCube d z₂)) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hex : ∃ i, z₁ i ≠ z₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 := hx1 i
  have h2 := hx2 i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith
  · have : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith

lemma measurableSet_unitCube (d : ℕ) (z : Fin d → ℤ) : MeasurableSet (unitCube d z) := by
  have heq : unitCube d z =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1} := by
    ext x; simp [unitCube]
  rw [heq]
  refine MeasurableSet.iInter (fun i ↦ ?_)
  exact MeasurableSet.inter
    (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable)
    (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)

lemma volume_unitCube (d : ℕ) (z : Fin d → ℤ) : volume (unitCube d z) = 1 := by
  have hpre : WithLp.toLp 2 ⁻¹' unitCube d z =
      Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (z i : ℝ) ((z i : ℝ) + 1)) := by
    ext c; simp [unitCube, Set.mem_Ico]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_unitCube d z).nullMeasurableSet, hpre, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

lemma dist_lt_sqrt_dim_of_mem_unitCube {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d z) :
    dist x (latticePoint d z) < √(d : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [dist_eq_norm]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hlt : ∑ i : Fin d, ‖(x - latticePoint d z) i‖ ^ 2 < ∑ _i : Fin d, (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ ?_)
    have h1 := (hx i).1
    have h2 := (hx i).2
    simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  simpa using hlt

/-- The closed ball `closedBall c (r - √d)` is covered by the unit cubes of the interior lattice
points of `ball c r`. -/
lemma closedBall_sub_sqrt_subset_iUnion_unitCube {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    closedBall c (r - √(d : ℝ)) ⊆ ⋃ z ∈ interiorLatticePoints d c r, unitCube d z := by
  intro x hx
  rw [mem_closedBall] at hx
  let z : Fin d → ℤ := fun i ↦ ⌊x i⌋
  refine Set.mem_iUnion₂.mpr ⟨z, ?_, mem_unitCube_floor d x⟩
  rw [mem_interiorLatticePoints, mem_ball]
  have hd1 := dist_lt_sqrt_dim_of_mem_unitCube hd (mem_unitCube_floor d x)
  calc dist (latticePoint d z) c
      ≤ dist (latticePoint d z) x + dist x c := dist_triangle _ _ _
    _ = dist x (latticePoint d z) + dist x c := by rw [dist_comm]
    _ < √(d : ℝ) + (r - √(d : ℝ)) := by linarith
    _ = r := by ring

/-- Strict volume-packing bound: for `1 ≤ d` and `√d < r`, the volume of `ball c (r - √d)` is
strictly smaller than the number of interior lattice points of `ball c r`. -/
theorem volume_ball_sub_sqrt_lt_card {d : ℕ} (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : √(d : ℝ) < r) :
    (volume (ball c (r - √(d : ℝ)))).toReal < ((interiorLatticePoints d c r).card : ℝ) := by
  let S := interiorLatticePoints d c r
  have hcov := closedBall_sub_sqrt_subset_iUnion_unitCube hd c r
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hc : c ∈ closedBall c (r - √(d : ℝ)) := mem_closedBall_self (by linarith)
    have hmem := hcov hc
    simp [S, hempty] at hmem
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨z₀, hz₀S, hz₀max⟩ := S.exists_max_image (fun z ↦ z i₀) hS_ne
  let z₁ : Fin d → ℤ := Function.update z₀ i₀ (z₀ i₀ + 1)
  have hz₁_not_S : z₁ ∉ S := by
    intro hmem
    have hle := hz₀max z₁ hmem
    simp [z₁] at hle
  let p : EuclideanSpace ℝ (Fin d) := latticePoint d z₁
  have hp_not_cb : p ∉ closedBall c (r - √(d : ℝ)) := by
    intro hmem
    rcases Set.mem_iUnion₂.mp (hcov hmem) with ⟨w, hwS, hpw⟩
    have hp_cube : p ∈ unitCube d z₁ := fun i ↦ ⟨le_rfl, by simp [p]⟩
    have hw_eq : w = z₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_unitCube d hne) hpw hp_cube
    exact hz₁_not_S (hw_eq ▸ hwS)
  rcases Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl p hp_not_cb with
    ⟨δ, hδ, hball_sub⟩
  let η : ℝ := min (1 / 2) (δ / (2 * √(d : ℝ)))
  have hd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hd_pos))
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_δ : η ≤ δ / (2 * √(d : ℝ)) := min_le_right _ _
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, if i = i₀ then p i - η < x i ∧ x i < p i else p i < x i ∧ x i < p i + η}
  have hB_sub_cube : B ⊆ unitCube d z₀ := by
    intro x hx i
    have hxi := hx i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, p, latticePoint_apply, z₁, Function.update_self, Int.cast_add,
        Int.cast_one] at hxi
      exact ⟨by linarith, hxi.2⟩
    · simp only [hi, ↓reduceIte, p, latticePoint_apply, z₁, Function.update_of_ne hi] at hxi
      exact ⟨hxi.1.le, by linarith⟩
  have hB_disj_cb : Disjoint B (closedBall c (r - √(d : ℝ))) := by
    rw [Set.disjoint_left]
    intro x hxB hxcb
    refine hball_sub ?_ hxcb
    rw [mem_ball, dist_eq_norm, ← Real.sqrt_sq hδ.le]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(x - p) i‖ ^ 2 < (δ / (2 * √(d : ℝ))) ^ 2 := by
      intro i
      have hxi := hxB i
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have habs : |x i - p i| < η := by
        split_ifs at hxi with hi <;> rw [abs_lt] <;> constructor <;> linarith
      have habs' : |x i - p i| < δ / (2 * √(d : ℝ)) := lt_of_lt_of_le habs hη_le_δ
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (div_pos hδ (mul_pos two_pos hd_pos))]
        exact habs')
    calc ∑ i : Fin d, ‖(x - p) i‖ ^ 2
        ≤ ∑ _i : Fin d, (δ / (2 * √(d : ℝ))) ^ 2 :=
          Finset.sum_le_sum (fun i _ ↦ (hterm i).le)
      _ = (d : ℝ) * (δ / (2 * √(d : ℝ))) ^ 2 := by simp
      _ = δ ^ 2 / 4 := by
          have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
          field_simp; linarith
      _ < δ ^ 2 := by nlinarith
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋂ i : Fin d,
        {x : EuclideanSpace ℝ (Fin d) |
          if i = i₀ then p i - η < x i ∧ x i < p i else p i < x i ∧ x i < p i + η} := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iInter (fun i ↦ ?_)
    split_ifs
    · exact MeasurableSet.inter
        (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable)
        (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
    · exact MeasurableSet.inter
        (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable)
        (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
  have hB_pos : 0 < volume B := by
    let I : Fin d → Set ℝ := fun i ↦
      if i = i₀ then Set.Ioo (p i - η) (p i) else Set.Ioo (p i) (p i + η)
    have hpre : WithLp.toLp 2 ⁻¹' B = Set.pi Set.univ I := by
      ext x
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      refine forall_congr' (fun i ↦ ?_)
      by_cases hi : i = i₀ <;> simp [I, hi]
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hB_meas.nullMeasurableSet,
      hpre, volume_pi, Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ?_))
    dsimp [I]
    split_ifs
    · simp only [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_eq_zero, not_le]
      exact hη_pos
    · simp only [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_eq_zero, not_le]
      exact hη_pos
  have hU_meas : MeasurableSet (⋃ z ∈ S, unitCube d z) :=
    Finset.measurableSet_biUnion S (fun z _ ↦ measurableSet_unitCube d z)
  have hU_lt_top : volume (⋃ z ∈ S, unitCube d z) < ⊤ := by
    refine lt_of_le_of_lt (measure_biUnion_finset_le S (unitCube d)) ?_
    simp [volume_unitCube]
  have hcb_lt_U : volume (closedBall c (r - √(d : ℝ))) < volume (⋃ z ∈ S, unitCube d z) := by
    have hsub : closedBall c (r - √(d : ℝ)) ∪ B ⊆ ⋃ z ∈ S, unitCube d z :=
      Set.union_subset hcov (hB_sub_cube.trans (Set.subset_biUnion_of_mem hz₀S))
    calc volume (closedBall c (r - √(d : ℝ)))
        < volume (closedBall c (r - √(d : ℝ))) + volume B :=
          ENNReal.lt_add_right
            (ne_of_lt (lt_of_le_of_lt (measure_mono hcov) hU_lt_top)) hB_pos.ne'
      _ = volume (closedBall c (r - √(d : ℝ)) ∪ B) :=
          (measure_union hB_disj_cb.symm hB_meas).symm
      _ ≤ volume (⋃ z ∈ S, unitCube d z) := measure_mono hsub
  have hU_le_card : (volume (⋃ z ∈ S, unitCube d z)).toReal ≤ (S.card : ℝ) := by
    have hle : volume (⋃ z ∈ S, unitCube d z) ≤ ∑ z ∈ S, volume (unitCube d z) :=
      measure_biUnion_finset_le S (unitCube d)
    simp only [volume_unitCube, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    exact (ENNReal.toReal_le_toReal (ne_of_lt hU_lt_top) (ENNReal.natCast_ne_top S.card)).mpr hle
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hball_eq_cb : volume (ball c (r - √(d : ℝ))) = volume (closedBall c (r - √(d : ℝ))) :=
    (Measure.addHaar_closedBall_eq_addHaar_ball (μ := volume) c (r - √(d : ℝ))).symm
  rw [hball_eq_cb]
  have hlt_real : (volume (closedBall c (r - √(d : ℝ)))).toReal <
      (volume (⋃ z ∈ S, unitCube d z)).toReal :=
    (ENNReal.toReal_lt_toReal
      (ne_of_lt (lt_of_le_of_lt (measure_mono hcov) hU_lt_top)) hU_lt_top.ne).mpr hcb_lt_U
  exact lt_of_lt_of_le hlt_real hU_le_card

/-- Helper formula for the Lebesgue volume of an open ball in `ℝ^d` (`2 ≤ d`). -/
lemma volume_ball_eq_ofReal {d : ℕ} (hd : 2 ≤ d) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    (volume (ball c r)).toReal =
      r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  have hd_pos : 0 < d := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd_pos)
  rw [InnerProductSpace.volume_ball c r, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- For `2 ≤ d`, `enclosingRadii d n` is bounded above. -/
theorem enclosingRadii_bddAbove {d n : ℕ} (hd : 2 ≤ d) : BddAbove (enclosingRadii d n) := by
  have hd1 : 1 ≤ d := by omega
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hconst_pos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  let B : ℝ := √(d : ℝ) + ((n + 1 : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d) ^
    ((1 : ℝ) / d) + 1
  refine ⟨B, fun r hr ↦ ?_⟩
  rcases hr with ⟨c, _, hcard⟩
  by_contra hgt
  push Not at hgt
  have hsub_gt : ((n + 1 : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d) ^ ((1 : ℝ) / d) <
      r - √(d : ℝ) := by dsimp [B] at hgt; linarith
  have hsub_pos : 0 < r - √(d : ℝ) := lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hsub_gt
  have hr_gt_sqrt : √(d : ℝ) < r := by linarith
  have hvol_lt := volume_ball_sub_sqrt_lt_card hd1 c hr_gt_sqrt
  rw [volume_ball_eq_ofReal hd c hsub_pos.le, hcard] at hvol_lt
  have hpow : (n + 1 : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d < (r - √(d : ℝ)) ^ d := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hsub_gt
      (Nat.cast_pos.mpr (by omega : 0 < d))
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at h1
    exact h1
  have hmul : (n + 1 : ℝ) <
      (r - √(d : ℝ)) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [div_lt_iff₀ (by positivity)] at hpow
    rw [← mul_div_assoc, lt_div_iff₀ hgamma_pos]
    linarith
  linarith

/-- For `2 ≤ d`, `0 < lubor d n`. -/
theorem lubor_pos {d n : ℕ} (hd : 2 ≤ d) : 0 < lubor d n := by
  rcases enclosingRadii_nonempty (by omega : 1 ≤ d) (n := n) with ⟨r, c, hr, hcard⟩
  exact lt_of_lt_of_le hr (le_csSup (enclosingRadii_bddAbove hd) ⟨c, hr, hcard⟩)

/-- Compactness extraction: for every `d ≥ 2` and `n ≥ 0`, there exists a center `c* ∈ [0, 1]^d`
whose open ball of radius `lubor d n` encloses at most `n` interior lattice points. -/
theorem exists_center_card_le_at_lubor {d n : ℕ} (hd : 2 ≤ d) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, 0 ≤ c i ∧ c i ≤ 1) ∧
      (interiorLatticePoints d c (lubor d n)).card ≤ n := by
  have hd1 : 1 ≤ d := by omega
  have hne := enclosingRadii_nonempty hd1 (n := n)
  have hbdd := enclosingRadii_bddAbove (n := n) hd
  have hseq : ∀ k : ℕ, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (∀ i : Fin d, 0 ≤ c i ∧ c i ≤ 1) ∧
      lubor d n - 1 / ((k : ℝ) + 1) < r ∧ r ≤ lubor d n ∧
      IsNEnclosing d n c r := by
    intro k
    have hlt : lubor d n - 1 / ((k : ℝ) + 1) < lubor d n :=
      sub_lt_self _ (one_div_pos.mpr (by positivity))
    rcases exists_lt_of_lt_csSup hne hlt with ⟨r, ⟨c₀, hr₀, hcard₀⟩, hrl⟩
    obtain ⟨c, hcbox, hcard_eq, _⟩ := exists_unitBox_center_eq_counts d c₀ r
    exact ⟨c, r, hcbox, hrl, le_csSup hbdd ⟨c₀, hr₀, hcard₀⟩, hr₀, hcard_eq.trans hcard₀⟩
  choose c r hcbox hr_lo hr_hi hnencl using hseq
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1}
  have hbox_compact : IsCompact box := by
    have heq : box = WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left]
      refine ⟨fun hx ↦ ⟨fun i ↦ x i, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hy
    rw [heq]
    exact (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  rcases hbox_compact.tendsto_subseq (fun k ↦ hcbox k) with
    ⟨c_star, hc_star_box, φ, hφ_mono, hφ_lim⟩
  refine ⟨c_star, hc_star_box, ?_⟩
  let S_star := interiorLatticePoints d c_star (lubor d n)
  have hr_lim : Filter.Tendsto (fun k ↦ r (φ k)) Filter.atTop (nhds (lubor d n)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ lubor d n - 1 / ((φ k : ℝ) + 1)) (h := fun _ ↦ lubor d n)
      ?_ tendsto_const_nhds (fun k ↦ (hr_lo (φ k)).le) (fun k ↦ hr_hi (φ k))
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub h0
  have h_ev : ∀ z ∈ S_star, ∀ᶠ k in Filter.atTop,
      z ∈ interiorLatticePoints d (c (φ k)) (r (φ k)) := by
    intro z hz
    rw [mem_interiorLatticePoints, mem_ball] at hz
    have hcont : Filter.Tendsto (fun k ↦ dist (latticePoint d z) (c (φ k)) - r (φ k))
        Filter.atTop (nhds (dist (latticePoint d z) c_star - lubor d n)) :=
      (continuous_const.dist continuous_id |>.tendsto c_star |>.comp hφ_lim).sub hr_lim
    have hneg : dist (latticePoint d z) c_star - lubor d n < 0 := sub_neg.mpr hz
    filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with k hk
    rw [mem_interiorLatticePoints, mem_ball]
    linarith
  have hall_ev : ∀ᶠ k in Filter.atTop,
      S_star ⊆ interiorLatticePoints d (c (φ k)) (r (φ k)) := by
    rw [← Filter.eventually_all_finset S_star] at h_ev
    exact h_ev
  rcases hall_ev.exists with ⟨k, hsub⟩
  calc S_star.card ≤ (interiorLatticePoints d (c (φ k)) (r (φ k))).card := Finset.card_le_card hsub
    _ = n := (hnencl (φ k)).2

/-- Strict upper bound on `lubor d n`:
`R_n^{(d)} < (n * Γ(d/2 + 1))^{1/d} / √π + √d` for all `d ≥ 2` and `n ≥ 0`. -/
theorem lubor_lt_vol_add_sqrt {d n : ℕ} (hd : 2 ≤ d) :
    lubor d n <
      ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi + √(d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  by_cases hle_sqrt : lubor d n ≤ √(d : ℝ)
  · have hnonneg : 0 ≤ ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi :=
      div_nonneg (Real.rpow_nonneg (by positivity) _) hpi_pos.le
    rcases eq_or_lt_of_le hle_sqrt with heq | hlt
    · by_cases hn0 : n = 0
      · subst hn0
        obtain ⟨c_star, _, hcard_star⟩ := exists_center_card_le_at_lubor hd (n := 0)
        rw [Nat.le_zero, Finset.card_eq_zero] at hcard_star
        let z : Fin d → ℤ := fun i ↦ ⌊c_star i⌋
        have hdist := dist_lt_sqrt_dim_of_mem_unitCube hd1 (mem_unitCube_floor d c_star)
        have hz_mem : z ∈ interiorLatticePoints d c_star (lubor d 0) := by
          rw [mem_interiorLatticePoints, mem_ball, dist_comm, heq]
          exact hdist
        rw [hcard_star] at hz_mem
        simp at hz_mem
      · have hpos :
            0 < ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi :=
          div_pos (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
            hgamma_pos) _) hpi_pos
        linarith
    · linarith
  · push Not at hle_sqrt
    obtain ⟨c_star, _, hcard_star⟩ := exists_center_card_le_at_lubor hd (n := n)
    have hvol_lt := volume_ball_sub_sqrt_lt_card hd1 c_star hle_sqrt
    have hsub_pos : 0 < lubor d n - √(d : ℝ) := sub_pos.mpr hle_sqrt
    rw [volume_ball_eq_ofReal hd c_star hsub_pos.le] at hvol_lt
    have hcard_le : ((interiorLatticePoints d c_star (lubor d n)).card : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hcard_star
    have hprod_lt : (lubor d n - √(d : ℝ)) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) <
        (n : ℝ) := lt_of_lt_of_le hvol_lt hcard_le
    have hpow_lt : (lubor d n - √(d : ℝ)) ^ d * √Real.pi ^ d <
        (n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) := by
      rw [← mul_div_assoc, div_lt_iff₀ hgamma_pos] at hprod_lt
      exact hprod_lt
    have hmul_pow : ((lubor d n - √(d : ℝ)) * √Real.pi) ^ d <
        (n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) := by
      rwa [mul_pow]
    have hrpow_lt := Real.rpow_lt_rpow (pow_nonneg (mul_nonneg hsub_pos.le hpi_pos.le) d)
      hmul_pow (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d)))
    rw [← Real.rpow_natCast ((lubor d n - √(d : ℝ)) * √Real.pi) d,
      ← Real.rpow_mul (mul_nonneg hsub_pos.le hpi_pos.le),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hrpow_lt
    have hdiv : lubor d n - √(d : ℝ) <
        ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi :=
      (lt_div_iff₀ hpi_pos).mpr hrpow_lt
    linarith

/-- Blichfeldt shift upper bound: if `r > 0` satisfies `(volume (ball 0 r)).toReal < n`, then
there exists a center `c₀` whose closed ball `closedBall c₀ r` contains at most `n - 1`
integer lattice points. -/
lemma exists_closedBall_card_lt_of_volume_lt {d n : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 < r)
    (hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal < (n : ℝ)) :
    ∃ c₀ : EuclideanSpace ℝ (Fin d),
      (interiorLatticePoints d c₀ r ∪ decorations d c₀ r).card ≤ n - 1 := by
  classical
  let M : ℕ := ⌈r⌉₊ + 2
  have hr_lt_M : r < (M : ℝ) := by
    have : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    dsimp [M]; push_cast; linarith
  let B_M : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, -(M : ℝ) < x i ∧ x i < (M : ℝ)}
  have hcb_sub_BM : closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ B_M := by
    intro x hx i
    rw [mem_closedBall, dist_zero_right] at hx
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x i
    rw [abs_le] at hcoord
    exact ⟨by linarith, by linarith⟩
  have hBM_meas : MeasurableSet B_M := by
    have heq : B_M = ⋂ i : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | -(M : ℝ) < x i ∧ x i < (M : ℝ)} := by
      ext x; simp [B_M]
    rw [heq]
    exact MeasurableSet.iInter (fun i ↦ MeasurableSet.inter
      (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable)
      (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const))
  have hBM_vol : volume B_M = ENNReal.ofReal ((2 * (M : ℝ)) ^ d) := by
    have hpre : WithLp.toLp 2 ⁻¹' B_M =
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-(M : ℝ)) (M : ℝ)) := by
      ext x; simp [B_M]
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hBM_meas.nullMeasurableSet,
      hpre, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := B_M \ closedBall 0 r
  have hΩ_meas : MeasurableSet Ω := hBM_meas.diff isClosed_closedBall.measurableSet
  have hΩ_fin : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset)
    (by rw [hBM_vol]; exact ENNReal.ofReal_lt_top)
  let v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hv_dom : volume.real (ZSpan.fundamentalDomain v) = 1 := by
    have hpre : WithLp.toLp 2 ⁻¹' ZSpan.fundamentalDomain v =
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d)) := by
      ext c
      simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, v, EuclideanSpace.basisFun_toBasis]
      rfl
    have h1 : volume (ZSpan.fundamentalDomain v) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (ZSpan.fundamentalDomain_measurableSet v).nullMeasurableSet, hpre,
        ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
      simp [Real.volume_Ico]
    simp [measureReal_def, h1]
  have hspan_eq : (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (latticePoint d) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range, v]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext i
      simp [EuclideanSpace.basisFun_toBasis, Pi.single_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i
      simp [EuclideanSpace.basisFun_toBasis, Pi.single_apply]
  obtain ⟨b, hb_dom, _, hncard⟩ := EuclideanGeometry.exists_zspan_shift_ncard_ge v hΩ_meas hΩ_fin
  rw [hv_dom, div_one, hspan_eq] at hncard
  have hb_coords : ∀ i : Fin d, 0 ≤ b i ∧ b i < 1 := by
    intro i
    have hmem := hb_dom
    simp only [ZSpan.mem_fundamentalDomain, v, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, Set.mem_Ico] at hmem
    exact hmem i
  have hΩ_vol : volume.real Ω =
      (2 * (M : ℝ)) ^ d - (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hcb_lt_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hcb_sub_BM)
        (by rw [hBM_vol]; exact ENNReal.ofReal_lt_top))
    rw [measureReal_def, measure_sdiff hcb_sub_BM isClosed_closedBall.nullMeasurableSet hcb_lt_top,
      ENNReal.toReal_sub_of_le (measure_mono hcb_sub_BM)
        (by rw [hBM_vol]; exact ENNReal.ofReal_ne_top),
      hBM_vol, ENNReal.toReal_ofReal (by positivity),
      Measure.addHaar_closedBall_eq_addHaar_ball]
  rw [hΩ_vol] at hncard
  let boxZ : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1))
  have hboxZ_card : boxZ.card = (2 * M) ^ d := by
    simp only [boxZ, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  let S_cb : Finset (Fin d → ℤ) := interiorLatticePoints d (-b) r ∪ decorations d (-b) r
  let S_Ω : Finset (Fin d → ℤ) := boxZ.filter (fun z ↦ latticePoint d z + b ∈ Ω)
  have hdisj : Disjoint S_cb S_Ω := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [interiorLatticePoints_union_decorations, mem_closedBall, dist_eq_norm,
      sub_neg_eq_add] at hz1
    have hz2' := (Finset.mem_filter.mp hz2).2
    rw [Set.mem_sdiff, mem_closedBall, dist_zero_right] at hz2'
    exact hz2'.2 hz1
  have hunion_sub : S_cb ∪ S_Ω ⊆ boxZ := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · rw [interiorLatticePoints_union_decorations, mem_closedBall, dist_eq_norm,
        sub_neg_eq_add] at hz1
      have hBM : latticePoint d z + b ∈ B_M :=
        hcb_sub_BM (mem_closedBall.mpr (by simpa [dist_zero_right] using hz1))
      simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 := (hBM i).1
      have h2 := (hBM i).2
      have hb1 := (hb_coords i).1
      have hb2 := (hb_coords i).2
      simp only [PiLp.add_apply, latticePoint_apply] at h1 h2
      have hlo : (-(M : ℤ) : ℝ) - 1 < (z i : ℝ) := by push_cast; linarith
      have hhi : (z i : ℝ) < ((M : ℤ) - 1 : ℝ) + 1 := by push_cast; linarith
      exact ⟨by exact_mod_cast hlo, Int.lt_add_one_iff.mp (by exact_mod_cast hhi)⟩
    · exact (Finset.mem_filter.mp hz2).1
  have hncard_le_SΩ : (Ω ∩ ((· + b) '' Set.range (latticePoint d))).ncard ≤ S_Ω.card := by
    have hsub_set : Ω ∩ ((· + b) '' Set.range (latticePoint d)) ⊆
        (fun z ↦ latticePoint d z + b) '' (S_Ω : Set (Fin d → ℤ)) := by
      rintro x ⟨hxΩ, _, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, hxΩ⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have h1 := (hxΩ.1 i).1
      have h2 := (hxΩ.1 i).2
      have hb1 := (hb_coords i).1
      have hb2 := (hb_coords i).2
      simp only [PiLp.add_apply, latticePoint_apply] at h1 h2
      have hlo : (-(M : ℤ) : ℝ) - 1 < (z i : ℝ) := by push_cast; linarith
      have hhi : (z i : ℝ) < ((M : ℤ) - 1 : ℝ) + 1 := by push_cast; linarith
      exact ⟨by exact_mod_cast hlo, Int.lt_add_one_iff.mp (by exact_mod_cast hhi)⟩
    calc (Ω ∩ ((· + b) '' Set.range (latticePoint d))).ncard
        ≤ ((fun z ↦ latticePoint d z + b) '' (S_Ω : Set (Fin d → ℤ))).ncard :=
          Set.ncard_le_ncard hsub_set (Set.toFinite _)
      _ ≤ (S_Ω : Set (Fin d → ℤ)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = S_Ω.card := Set.ncard_coe_finset S_Ω
  have hcard_sum : (S_cb.card : ℝ) + (S_Ω.card : ℝ) ≤ (2 * (M : ℝ)) ^ d := by
    have hle : S_cb.card + S_Ω.card ≤ boxZ.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    rw [hboxZ_card] at hle
    exact_mod_cast hle
  have hS_Ω_ge : (2 * (M : ℝ)) ^ d -
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤ (S_Ω.card : ℝ) := by
    have h1 : ((Ω ∩ ((· + b) '' Set.range (latticePoint d))).ncard : ℝ) ≤ (S_Ω.card : ℝ) :=
      Nat.cast_le.mpr hncard_le_SΩ
    linarith
  have hScb_lt : (S_cb.card : ℝ) < (n : ℝ) := by linarith
  have hScb_nat : S_cb.card < n := by exact_mod_cast hScb_lt
  exact ⟨-b, Nat.le_sub_one_of_lt hScb_nat⟩

/-- Lower bound on `lubor d n`:
`(n * Γ(d/2 + 1))^{1/d} / √π ≤ R_n^{(d)}` for all `d ≥ 2` and `n ≥ 0`. -/
theorem vol_le_lubor {d n : ℕ} (hd : 2 ≤ d) :
    ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi ≤ lubor d n := by
  have hd1 : 1 ≤ d := by omega
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ((0 : ℕ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi = 0 := by
      rw [Nat.cast_zero, zero_mul,
        Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))), zero_div]
    rw [h0]
    exact (lubor_pos hd).le
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    let r₀ : ℝ := ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi
    have hr₀_pos : 0 < r₀ := div_pos (Real.rpow_pos_of_pos (mul_pos
      (Nat.cast_pos.mpr hn1) hgamma_pos) _) hpi_pos
    have hvol_eq : (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal = (n : ℝ) := by
      rw [volume_ball_eq_ofReal hd 0 hr₀_pos.le]
      dsimp [r₀]
      rw [div_pow, ← Real.rpow_natCast (((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d)) d,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one, div_mul_div_cancel₀ (pow_ne_zero d hpi_pos.ne'),
        mul_div_cancel_right₀ _ hgamma_pos.ne']
    refine le_of_forall_pos_lt_add (fun ε hε ↦ ?_)
    let r₁ : ℝ := max (r₀ / 2) (r₀ - ε / 2)
    have hr₁_pos : 0 < r₁ := lt_max_of_lt_left (half_pos hr₀_pos)
    have hr₁_lt : r₁ < r₀ := max_lt (half_lt_self hr₀_pos) (by linarith)
    have hvol₁ : (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r₁)).toReal < (n : ℝ) := by
      rw [volume_ball_eq_ofReal hd 0 hr₁_pos.le, ← hvol_eq,
        volume_ball_eq_ofReal hd 0 hr₀_pos.le]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hr₁_lt hr₁_pos.le (by omega))
        (by positivity)
    obtain ⟨c₀, hcard₀⟩ := exists_closedBall_card_lt_of_volume_lt hd hr₁_pos hvol₁
    let outerBox : Finset (Fin d → ℤ) := latticeBox d c₀ (r₁ + 1)
    let outside : Finset (Fin d → ℤ) :=
      outerBox.filter (fun z ↦ r₁ < dist (latticePoint d z) c₀)
    let δ : ℝ := if hne : outside.Nonempty then
      min (1 / 2) ((outside.inf' hne (fun z ↦ dist (latticePoint d z) c₀ - r₁)) / 2)
    else 1 / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hne
      · refine lt_min (by norm_num) (half_pos ?_)
        rw [Finset.lt_inf'_iff]
        intro z hz
        exact sub_pos.mpr (Finset.mem_filter.mp hz).2
      · norm_num
    rcases Metric.dense_iff.mp (dense_isGenericCenter hd1) c₀ δ hδ_pos with ⟨c, hc_ball, hc_gen⟩
    have hcb_sub : interiorLatticePoints d c r₁ ∪ decorations d c r₁ ⊆
        interiorLatticePoints d c₀ r₁ ∪ decorations d c₀ r₁ := by
      intro z hz
      rw [interiorLatticePoints_union_decorations, mem_closedBall] at hz ⊢
      have hc_dist : dist c c₀ < δ := mem_ball.mp hc_ball
      have hδ_le_half : δ ≤ 1 / 2 := by
        dsimp [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      have hz_box : z ∈ outerBox := by
        dsimp [outerBox]
        rw [mem_latticeBox_iff]
        intro i
        rw [Finset.mem_Icc]
        have hcoord : |(z i : ℝ) - c₀ i| ≤ dist (latticePoint d z) c₀ := by
          rw [dist_eq_norm]
          simpa [latticePoint_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (p := 2) (latticePoint d z - c₀) i
        have htri : dist (latticePoint d z) c₀ ≤ dist (latticePoint d z) c + dist c c₀ :=
          dist_triangle _ _ _
        have habs : |(z i : ℝ) - c₀ i| ≤ r₁ + 1 := by linarith
        rw [abs_le] at habs
        exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
      by_contra hgt
      push Not at hgt
      have hz_out : z ∈ outside := Finset.mem_filter.mpr ⟨hz_box, hgt⟩
      have hne : outside.Nonempty := ⟨z, hz_out⟩
      have hδ_le : δ ≤ (outside.inf' hne (fun w ↦ dist (latticePoint d w) c₀ - r₁)) / 2 := by
        dsimp [δ]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
      have hinf_le : outside.inf' hne (fun w ↦ dist (latticePoint d w) c₀ - r₁) ≤
          dist (latticePoint d z) c₀ - r₁ := Finset.inf'_le _ hz_out
      have htri : dist (latticePoint d z) c₀ ≤ dist (latticePoint d z) c + dist c c₀ :=
        dist_triangle _ _ _
      linarith
    have hcard_c : (interiorLatticePoints d c r₁ ∪ decorations d c r₁).card ≤ n :=
      le_trans (Finset.card_le_card hcb_sub) (le_trans hcard₀ (Nat.sub_le n 1))
    rcases exists_isNEnclosing_of_closedBall_card_le hd1 hc_gen hr₁_pos.le hcard_c with
      ⟨r₂, hr₁_lt_r₂, hr₂⟩
    have hr₂_le : r₂ ≤ lubor d n := le_csSup (enclosingRadii_bddAbove hd) ⟨c, hr₂⟩
    have : r₀ - ε / 2 ≤ r₁ := le_max_right _ _
    linarith

end Papers.arxiv_2609_16081
