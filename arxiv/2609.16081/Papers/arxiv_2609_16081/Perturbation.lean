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

public import Papers.arxiv_2609_16081.VolumeBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Perturbation Lemmas, Lattice Spheres, and Monotonicity of $R_n^{(d)}$

Formalizes the perturbation arguments in $\mathbb{R}^d$ (`d ≥ 2`):

- Every $d$-MAC sphere must be a lattice sphere, i.e., must carry at least $d + 1$ decorations
  (Lemma 20 and planar Lemma 1).
- Perturbing the center and radius of a sphere with $m$ decorations allows enclosing any
  $n + j$ ($0 \le j \le m$) interior lattice points with radius arbitrarily close to $r$,
  establishing monotonicity $R_n^{(d)} \le R_{n+1}^{(d)}$ (Lemma 21(a)).
- For any non-$d$-MAC integer $n$, compactness extracts a limiting lattice sphere of radius
  $R_n^{(d)}$ and proves $\rho_n^{(d)} < R_n^{(d)}$.

## Main declarations

- `isLatticeSphere_of_isDMAC`, `isLatticeCircle_of_isMAC`: every largest $n$-enclosing sphere has
  at least $d + 1$ decorations.
- `exists_perturbed_sphere_with_exact_count`: controlled perturbation of center and radius to
  realize $n + j$ interior lattice points for any
  $0 \le j \le (\text{decorations } d\ c\ r).\text{card}$.
- `lubor_monotone`: monotonicity $R_n^{(d)} \le R_m^{(d)}$ for $n \le m$.
- `exists_limit_lattice_sphere_of_not_isDMAC`: limiting lattice sphere at $R_n^{(d)}$ when $n$ is
  non-$d$-MAC.
- `finite_latticeEnclosingRadii_two`, `isMAC_iff_maxLatticeRadius_eq_lubor`,
  `maxLatticeRadius_two_lt_lubor_of_not_isMAC`.

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 1, Lemma 1 (`[Zhao2025Aug, Theorem 4]`).
  - Section 3, Lemma 6(a) and proof of Theorem 7.
  - Section 7, Lemmas 20 and 21(a).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-- If a sphere `(c, r)` has no decorations on its boundary, its radius can be strictly
increased without changing its interior lattice points. -/
lemma exists_radius_expand_of_decorations_empty {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hempty : (decorations d c r).card = 0) :
    ∃ r' : ℝ, r < r' ∧ interiorLatticePoints d c r' = interiorLatticePoints d c r := by
  classical
  let outer : Finset (Fin d → ℤ) :=
    (latticeBox d c (r + 1)).filter (fun z ↦ r < dist (latticePoint d z) c)
  let δ : ℝ := if hne : outer.Nonempty then
    min (1 / 2) ((outer.inf' hne (fun z ↦ dist (latticePoint d z) c - r)) / 2)
  else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨r + δ, by linarith, ?_⟩
  ext z
  simp only [mem_interiorLatticePoints, mem_ball]
  constructor
  · intro hlt
    have hlt1 : dist (latticePoint d z) c < r + 1 := by linarith
    have hz_box : z ∈ latticeBox d c (r + 1) := by
      rw [mem_latticeBox_iff]
      intro i
      exact latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt1) i
    have hne_r : dist (latticePoint d z) c ≠ r := by
      intro heq
      have hmem : z ∈ decorations d c r := mem_decorations.mpr (mem_sphere.mpr heq)
      rw [Finset.card_eq_zero.mp hempty] at hmem
      simp at hmem
    by_contra hge
    push Not at hge
    have hgt : r < dist (latticePoint d z) c := lt_of_le_of_ne hge hne_r.symm
    have hz_out : z ∈ outer := Finset.mem_filter.mpr ⟨hz_box, hgt⟩
    have hne : outer.Nonempty := ⟨z, hz_out⟩
    have hδ_le : δ ≤ (outer.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 2 := by
      dsimp [δ]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
    have hinf_le : outer.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
        dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
    linarith
  · intro hlt
    linarith

/-- Any finite set of fewer than `d` vectors in `ℝ^d` admits a nonzero orthogonal unit vector. -/
lemma exists_unit_orthogonal_of_card_lt {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : S.card < d) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∀ s ∈ S, inner ℝ s u = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    calc Module.finrank ℝ W ≤ (S : Set (EuclideanSpace ℝ (Fin d))).ncard :=
          finrank_span_le_ncard (S : Set (EuclideanSpace ℝ (Fin d))) (Set.toFinite _)
      _ = S.card := Set.ncard_coe_finset S
      _ < d := hcard
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfin_lt
    exact lt_irrefl _ hfin_lt
  have horth_ne_bot : Wᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    exact hW_ne_top
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  · intro s hs
    rw [inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hs) hw_mem, mul_zero]

/-- Given any finite set `D` of lattice points on `sphere c r`, there is a unit vector `v` whose
inner products `inner ℝ (latticePoint d z - c) v` for `z ∈ D` are pairwise distinct. -/
lemma exists_unit_vec_inj_on_decorations {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      Set.InjOn (fun z ↦ inner ℝ (latticePoint d z - c) v) (decorations d c r) := by
  classical
  let D := decorations d c r
  let U : (Fin d → ℤ) × (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦
    if h : p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ≠ p.2 then
      {w | inner ℝ (latticePoint d p.1 - latticePoint d p.2) w ≠ 0}
    else
      Set.univ
  have hopen : ∀ p, IsOpen (U p) := by
    intro p
    dsimp [U]
    split_ifs with h
    · exact isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
    · exact isOpen_univ
  have hdense : ∀ p, Dense (U p) := by
    intro p
    dsimp [U]
    split_ifs with h
    · rw [Metric.dense_iff]
      intro w ε hε
      let a : EuclideanSpace ℝ (Fin d) := latticePoint d p.1 - latticePoint d p.2
      have ha : a ≠ 0 := sub_ne_zero.mpr (fun heq ↦ h.2.2 (latticePoint_injective d heq))
      by_cases h0 : inner ℝ a w ≠ 0
      · exact ⟨w, Metric.mem_ball_self hε, h0⟩
      · push Not at h0
        let t : ℝ := ε / (2 * ‖a‖)
        have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr ha))
        refine ⟨w + t • a, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          calc t * ‖a‖ = ε / 2 := by dsimp [t]; field_simp
            _ < ε := half_lt_self hε
        · intro heq
          rw [inner_add_right, h0, zero_add, inner_smul_right,
            real_inner_self_eq_norm_sq] at heq
          exact mul_ne_zero ht.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) heq
    · exact dense_univ
  have hne_zero_open : IsOpen {w : EuclideanSpace ℝ (Fin d) | w ≠ 0} := isOpen_ne
  have hne_zero_dense : Dense {w : EuclideanSpace ℝ (Fin d) | w ≠ 0} := by
    rw [Metric.dense_iff]
    intro w ε hε
    by_cases hw : w ≠ 0
    · exact ⟨w, Metric.mem_ball_self hε, hw⟩
    · push Not at hw
      let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let t : ℝ := ε / (2 * (‖e₀‖ + 1))
      have ht : 0 < t := div_pos hε (mul_pos two_pos (by positivity))
      refine ⟨w + t • e₀, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        calc t * ‖e₀‖ ≤ t * (‖e₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
          _ = ε / 2 := by dsimp [t]; field_simp
          _ < ε := half_lt_self hε
      · intro h0
        rw [hw, zero_add, smul_eq_zero] at h0
        rcases h0 with ht0 | he0
        · exact ht.ne' ht0
        · have h1 : (1 : ℝ) = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) he0
          norm_num at h1
  have hinter_dense : Dense ({w : EuclideanSpace ℝ (Fin d) | w ≠ 0} ∩ ⋂ p, U p) :=
    Dense.inter_of_isOpen_left hne_zero_dense (dense_iInter_of_isOpen hopen hdense) hne_zero_open
  obtain ⟨w, hw_ne, hw_all⟩ := hinter_dense.nonempty
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    by_contra hne
    have hz₁' : z₁ ∈ D := Finset.mem_coe.mp hz₁
    have hz₂' : z₂ ∈ D := Finset.mem_coe.mp hz₂
    have hp : inner ℝ (latticePoint d z₁ - latticePoint d z₂) w ≠ 0 := by
      have h := Set.mem_iInter.mp hw_all (z₁, z₂)
      dsimp only [U] at h
      split_ifs at h with hcond
      · exact h
      · exact absurd ⟨hz₁', hz₂', hne⟩ hcond
    have hdiff : inner ℝ (latticePoint d z₁ - latticePoint d z₂) w = 0 := by
      have h1 : inner ℝ (latticePoint d z₁ - c) (‖w‖⁻¹ • w) =
          ‖w‖⁻¹ * inner ℝ (latticePoint d z₁ - c) w := inner_smul_right _ _ _
      have h2 : inner ℝ (latticePoint d z₂ - c) (‖w‖⁻¹ • w) =
          ‖w‖⁻¹ * inner ℝ (latticePoint d z₂ - c) w := inner_smul_right _ _ _
      rw [h1, h2] at heq
      have hcancel := mul_left_cancel₀ (inv_ne_zero hnorm_pos.ne') heq
      have hsub : latticePoint d z₁ - latticePoint d z₂ =
          (latticePoint d z₁ - c) - (latticePoint d z₂ - c) := by abel
      rw [hsub, inner_sub_left, hcancel, sub_self]
    exact hp hdiff

/-- Lemma: every `d`-MAC sphere (`d ≥ 2`) must be a lattice sphere,
i.e., must have at least `d + 1` decorations on its boundary. -/
theorem isLatticeSphere_of_isDMAC {d n : ℕ} (hd : 2 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsNEnclosing d n c (lubor d n)) :
    IsLatticeSphere d c (lubor d n) := by
  classical
  let r := lubor d n
  have hr : 0 < r := hc.1
  refine ⟨hr, ?_⟩
  by_contra hle
  push Not at hle
  let D := decorations d c r
  have hD_card : D.card ≤ d := by dsimp [D, r] at hle ⊢; omega
  by_cases hD_empty : D = ∅
  · have hempty : (decorations d c r).card = 0 := Finset.card_eq_zero.mpr hD_empty
    obtain ⟨r', hr_lt, hsame⟩ := exists_radius_expand_of_decorations_empty c hempty
    have hr'_mem : r' ∈ enclosingRadii d n :=
      ⟨c, lt_trans hr hr_lt, hsame ▸ hc.2⟩
    have hr'_le : r' ≤ r := le_csSup (enclosingRadii_bddAbove hd) hr'_mem
    linarith
  · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hD_empty
    let p₀ : EuclideanSpace ℝ (Fin d) := latticePoint d z₀
    have hp₀_sphere : dist p₀ c = r := mem_sphere.mp (mem_decorations.mp hz₀)
    let S : Finset (EuclideanSpace ℝ (Fin d)) :=
      (D.erase z₀).image (fun z ↦ latticePoint d z - p₀)
    have hS_card : S.card < d := by
      have h1 : (D.erase z₀).card = D.card - 1 := Finset.card_erase_of_mem hz₀
      have h2 : S.card ≤ (D.erase z₀).card := Finset.card_image_le
      omega
    obtain ⟨u₀, hu₀_norm, hu₀_orth⟩ := exists_unit_orthogonal_of_card_lt S hS_card
    let u : EuclideanSpace ℝ (Fin d) := if 0 < inner ℝ (p₀ - c) u₀ then -u₀ else u₀
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; split_ifs <;> [rw [norm_neg]; skip] <;> exact hu₀_norm
    have hu_le : inner ℝ (p₀ - c) u ≤ 0 := by
      dsimp [u]
      split_ifs with hpos
      · rw [inner_neg_right]; linarith
      · push Not at hpos; exact hpos
    have hu_const : ∀ z ∈ D, inner ℝ (latticePoint d z - c) u = inner ℝ (p₀ - c) u := by
      intro z hz
      have horth : inner ℝ (latticePoint d z - p₀) u = 0 := by
        by_cases hzz₀ : z = z₀
        · subst hzz₀; simp [p₀]
        · have hz_er : z ∈ D.erase z₀ := Finset.mem_erase.mpr ⟨hzz₀, hz⟩
          have hs_mem : latticePoint d z - p₀ ∈ S := Finset.mem_image_of_mem _ hz_er
          dsimp [u]
          split_ifs
          · rw [inner_neg_right, hu₀_orth _ hs_mem, neg_zero]
          · exact hu₀_orth _ hs_mem
      have hdecomp : latticePoint d z - c = (latticePoint d z - p₀) + (p₀ - c) := by abel
      rw [hdecomp, inner_add_left, horth, zero_add]
    let InSet := interiorLatticePoints d c r
    let OutSet := (latticeBox d c (r + 2)).filter (fun z ↦ r < dist (latticePoint d z) c)
    let δ₁ : ℝ := if hne : InSet.Nonempty then
      min (1 / 2) ((InSet.inf' hne (fun z ↦ r - dist (latticePoint d z) c)) / 2)
    else 1 / 2
    let δ₂ : ℝ := if hne : OutSet.Nonempty then
      min (1 / 2) ((OutSet.inf' hne (fun z ↦ dist (latticePoint d z) c - r)) / 3)
    else 1 / 2
    have hδ₁_pos : 0 < δ₁ := by
      dsimp [δ₁]
      split_ifs with hne
      · refine lt_min (by norm_num) (half_pos ?_)
        rw [Finset.lt_inf'_iff]
        intro z hz
        exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
      · norm_num
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]
      split_ifs with hne
      · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
        rw [Finset.lt_inf'_iff]
        intro z hz
        exact sub_pos.mpr (Finset.mem_filter.mp hz).2
      · norm_num
    let t : ℝ := min δ₁ δ₂
    have ht_pos : 0 < t := lt_min hδ₁_pos hδ₂_pos
    have ht_le_half : t ≤ 1 / 2 := le_trans (min_le_left _ _) (by
      dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
    let c' : EuclideanSpace ℝ (Fin d) := c + t • u
    let r'_sq : ℝ := r ^ 2 - 2 * t * inner ℝ (p₀ - c) u + t ^ 2
    have hr'_sq_gt : r ^ 2 < r'_sq := by
      have hterm : 0 ≤ -2 * t * inner ℝ (p₀ - c) u := by nlinarith
      dsimp [r'_sq]; nlinarith
    have hr'_sq_pos : 0 < r'_sq := lt_trans (sq_pos_of_pos hr) hr'_sq_gt
    let r' : ℝ := √r'_sq
    have hr_lt_r' : r < r' := by
      rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) hr'_sq_gt
    have hr'_le_add : r' ≤ r + t := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have hcs : |inner ℝ (p₀ - c) u| ≤ r := by
        calc |inner ℝ (p₀ - c) u| ≤ ‖p₀ - c‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = r * 1 := by rw [← dist_eq_norm, hp₀_sphere, hu_norm]
          _ = r := mul_one r
      have hneg_le : -inner ℝ (p₀ - c) u ≤ r := by linarith [(abs_le.mp hcs).1]
      dsimp [r'_sq]
      nlinarith
    have hsame : interiorLatticePoints d c' r' = InSet := by
      ext z
      simp only [mem_interiorLatticePoints, mem_ball, InSet]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        by_cases hmemD : z ∈ D
        · have hdist_z : dist (latticePoint d z) c = r := mem_sphere.mp (mem_decorations.mp hmemD)
          have hnorm_sq : dist (latticePoint d z) c' ^ 2 = r' ^ 2 := by
            rw [dist_eq_norm, Real.sq_sqrt hr'_sq_pos.le]
            have hsub : latticePoint d z - c' = (latticePoint d z - c) - t • u := by
              dsimp [c']; abel
            rw [hsub, norm_sub_sq_real, norm_smul, hu_norm, mul_one,
              Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, hdist_z,
              inner_smul_right, hu_const z hmemD]
            dsimp [r'_sq]; ring
          have hlt_sq : dist (latticePoint d z) c' ^ 2 < r' ^ 2 :=
            sq_lt_sq.mpr (by
              rw [abs_of_nonneg (dist_nonneg (x := latticePoint d z) (y := c')),
                abs_of_pos (lt_trans hr hr_lt_r')]
              exact hlt)
          linarith
        · have hne_r : dist (latticePoint d z) c ≠ r := fun heq ↦
            hmemD (mem_decorations.mpr (mem_sphere.mpr heq))
          have hgt_r : r < dist (latticePoint d z) c := lt_of_le_of_ne hge hne_r.symm
          have htri : dist (latticePoint d z) c ≤ dist (latticePoint d z) c' + dist c' c :=
            dist_triangle _ _ _
          have hcc' : dist c' c = t := by
            dsimp [c']
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
              Real.norm_of_nonneg ht_pos.le]
          by_cases hz_box : z ∈ latticeBox d c (r + 2)
          · have hz_out : z ∈ OutSet := Finset.mem_filter.mpr ⟨hz_box, hgt_r⟩
            have hne : OutSet.Nonempty := ⟨z, hz_out⟩
            have hδ₂_le : δ₂ ≤ (OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 3 := by
              dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
            have hinf_le : OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
                dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
            have ht_le_δ₂ : t ≤ δ₂ := min_le_right _ _
            linarith
          · have hgt_r2 : r + 2 ≤ dist (latticePoint d z) c := by
              by_contra hlt2
              push Not at hlt2
              exact hz_box (mem_latticeBox_iff.mpr (fun i ↦
                latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
            linarith
      · intro hlt
        have hne : InSet.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
        have hδ₁_le : δ₁ ≤ (InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c)) / 2 := by
          dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c) ≤
            r - dist (latticePoint d z) c :=
          Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
        have ht_le_δ₁ : t ≤ δ₁ := min_le_left _ _
        have htri : dist (latticePoint d z) c' ≤ dist (latticePoint d z) c + dist c c' :=
          dist_triangle _ _ _
        have hcc' : dist c c' = t := by
          dsimp [c']
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht_pos.le]
        linarith
    have hr'_mem : r' ∈ enclosingRadii d n :=
      ⟨c', lt_trans hr hr_lt_r', by rw [hsame]; exact hc.2⟩
    have hr'_le : r' ≤ r := le_csSup (enclosingRadii_bddAbove hd) hr'_mem
    linarith

/-- Lemma: every largest `n`-circle in `ℝ^2` must be a lattice
circle (containing at least 3 lattice points on its circumference). -/
theorem isLatticeCircle_of_isMAC {n : ℕ}
    {c : EuclideanSpace ℝ (Fin 2)} (hc : IsNEnclosing 2 n c (lubor 2 n)) :
    IsLatticeSphere 2 c (lubor 2 n) :=
  isLatticeSphere_of_isDMAC le_rfl hc

/-- Controlled perturbation along a fixed unit vector `v`: given a threshold `τ` not equal to
`inner ℝ (latticePoint d z - c) v` for any `z ∈ decorations d c r`, for sufficiently small
`s > 0`, the sphere centered at `c + s • v` of radius `r' = √(r^2 - 2 * s * τ + s^2)` satisfies
`|r' - r| < ε` and encloses precisely
`interiorLatticePoints d c r ∪
  (decorations d c r).filter (fun z ↦ τ < inner ℝ (latticePoint d z - c) v)`. -/
lemma exists_perturbed_sphere_with_threshold {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    {τ : ℝ} (hτ_ne : ∀ z ∈ decorations d c r, inner ℝ (latticePoint d z - c) v ≠ τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
      0 < r' ∧ |r' - r| < ε ∧
      (τ < 0 → r < r') ∧
      (τ = 0 → r < r') ∧
      interiorLatticePoints d c' r' =
        interiorLatticePoints d c r ∪
          (decorations d c r).filter (fun z ↦ τ < inner ℝ (latticePoint d z - c) v) := by
  classical
  let D := decorations d c r
  let InSet := interiorLatticePoints d c r
  let OutSet := (latticeBox d c (r + 2)).filter (fun z ↦ r < dist (latticePoint d z) c)
  let δ₁ : ℝ := if hne : InSet.Nonempty then
    min (1 / 2) ((InSet.inf' hne (fun z ↦ r - dist (latticePoint d z) c)) / 3)
  else 1 / 2
  let δ₂ : ℝ := if hne : OutSet.Nonempty then
    min (1 / 2) ((OutSet.inf' hne (fun z ↦ dist (latticePoint d z) c - r)) / 3)
  else 1 / 2
  let δ₃ : ℝ := if hne : D.Nonempty then
    min (1 / 2) ((D.inf' hne (fun z ↦ |inner ℝ (latticePoint d z - c) v - τ|)) / 2)
  else 1 / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  have hδ₃_pos : 0 < δ₃ := by
    dsimp [δ₃]; split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact abs_pos.mpr (sub_ne_zero.mpr (hτ_ne z hz))
    · norm_num
  let bound : ℝ := (2 * |τ| + 1) / r + 1
  have hbound_pos : 0 < bound := by dsimp [bound]; positivity
  let δ_min : ℝ := min δ₁ δ₂
  have hδ_min_pos : 0 < δ_min := lt_min hδ₁_pos hδ₂_pos
  let s : ℝ := min (min (1 / 2) (min δ₁ (min δ₂ δ₃)))
    (min (r ^ 2 / (2 * (2 * |τ| + 1))) (min (ε / (2 * bound)) (δ_min / (2 * bound))))
  have hs_pos : 0 < s := by
    refine lt_min (lt_min (by norm_num) (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)))
      (lt_min (div_pos (sq_pos_of_pos hr) (by positivity))
        (lt_min (div_pos hε (by positivity)) (div_pos hδ_min_pos (by positivity))))
  have hs_le_one : s ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by norm_num))
  have hs_le_δ₁ : s ≤ δ₁ := le_trans (min_le_left _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_le_δ₂ : s ≤ δ₂ := le_trans (min_le_left _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hs_le_ε_bound : s ≤ ε / (2 * bound) := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_le_δmin_bound : s ≤ δ_min / (2 * bound) := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hs_le_r_tau : s ≤ r ^ 2 / (2 * (2 * |τ| + 1)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  let r'_sq : ℝ := r ^ 2 - 2 * s * τ + s ^ 2
  have htau_abs : -|τ| ≤ τ ∧ τ ≤ |τ| := ⟨neg_abs_le τ, le_abs_self τ⟩
  have h2st : |2 * s * τ| ≤ r ^ 2 / 2 := by
    have h1 : |2 * s * τ| = 2 * s * |τ| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hs_pos]
    have h2 : s * (2 * (2 * |τ| + 1)) ≤ r ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hs_le_r_tau
    rw [h1]
    nlinarith [abs_nonneg τ]
  have hr'_sq_pos : 0 < r'_sq := by
    have hlo : 2 * s * τ ≤ r ^ 2 / 2 := le_trans (le_abs_self _) h2st
    dsimp [r'_sq]; nlinarith [sq_pos_of_pos hr]
  let r' : ℝ := √r'_sq
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hr'_sq_pos
  have hr'_diff_le : |r' - r| ≤ s * bound := by
    have hsq_diff : |r' ^ 2 - r ^ 2| ≤ s * (2 * |τ| + 1) := by
      rw [Real.sq_sqrt hr'_sq_pos.le]
      have heq : r'_sq - r ^ 2 = s * (s - 2 * τ) := by dsimp [r'_sq]; ring
      rw [heq, abs_mul, abs_of_pos hs_pos]
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      calc |s - 2 * τ| ≤ |s| + |2 * τ| := abs_sub _ _
        _ = s + 2 * |τ| := by rw [abs_of_pos hs_pos, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |τ| + 1 := by linarith
    have hprod : |r' - r| * (r' + r) = |r' ^ 2 - r ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < r' + r), ← abs_mul]
      congr 1; ring
    have hle1 : |r' - r| * r ≤ s * (2 * |τ| + 1) := by
      nlinarith [abs_nonneg (r' - r)]
    have hle2 : |r' - r| ≤ s * ((2 * |τ| + 1) / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr]
      exact hle1
    dsimp [bound]
    nlinarith [abs_nonneg (r' - r)]
  have hr'_diff_lt_δmin : |r' - r| < δ_min := by
    calc |r' - r| ≤ s * bound := hr'_diff_le
      _ ≤ (δ_min / (2 * bound)) * bound :=
          mul_le_mul_of_nonneg_right hs_le_δmin_bound hbound_pos.le
      _ = δ_min / 2 := by field_simp
      _ < δ_min := half_lt_self hδ_min_pos
  have hr'_diff_lt_δ₁ : |r' - r| < δ₁ := lt_of_lt_of_le hr'_diff_lt_δmin (min_le_left _ _)
  have hr'_diff_lt_δ₂ : |r' - r| < δ₂ := lt_of_lt_of_le hr'_diff_lt_δmin (min_le_right _ _)
  have hr'_diff_lt_ε : |r' - r| < ε := by
    calc |r' - r| ≤ s * bound := hr'_diff_le
      _ ≤ (ε / (2 * bound)) * bound := mul_le_mul_of_nonneg_right hs_le_ε_bound hbound_pos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨c + s • v, r', hr'_pos, hr'_diff_lt_ε, ?_, ?_, ?_⟩
  · intro htau
    rw [← Real.sqrt_sq hr.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg r) ?_
    dsimp [r'_sq]; nlinarith
  · intro htau
    rw [← Real.sqrt_sq hr.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg r) ?_
    dsimp [r'_sq]; subst htau; nlinarith
  · ext z
    simp only [mem_interiorLatticePoints, mem_ball, Finset.mem_union, Finset.mem_filter,
      mem_decorations, mem_sphere]
    by_cases hdist_eq : dist (latticePoint d z) c = r
    · simp only [hdist_eq, lt_irrefl, true_and, false_or]
      have hsq_iff : dist (latticePoint d z) (c + s • v) < r' ↔
          dist (latticePoint d z) (c + s • v) ^ 2 < r' ^ 2 := by
        constructor
        · intro hlt
          exact sq_lt_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hr'_pos]; exact hlt)
        · intro hsq
          nlinarith [dist_nonneg (x := latticePoint d z) (y := c + s • v)]
      rw [hsq_iff, dist_eq_norm, Real.sq_sqrt hr'_sq_pos.le]
      have hsub : latticePoint d z - (c + s • v) = (latticePoint d z - c) - s • v := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_of_nonneg hs_pos.le,
        ← dist_eq_norm, hdist_eq, inner_smul_right]
      dsimp [r'_sq]
      constructor
      · intro hlt; nlinarith
      · intro hlt; nlinarith
    · simp only [hdist_eq, false_and, or_false]
      have hcc' : dist c (c + s • v) = s := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hs_pos.le]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hgt : r < dist (latticePoint d z) c := lt_of_le_of_ne hge (Ne.symm hdist_eq)
        have htri : dist (latticePoint d z) c ≤
            dist (latticePoint d z) (c + s • v) + dist (c + s • v) c := dist_triangle _ _ _
        rw [dist_comm (c + s • v) c, hcc'] at htri
        have hr'_le : r' ≤ r + δ₂ := by linarith [(abs_lt.mp hr'_diff_lt_δ₂).2]
        by_cases hz_box : z ∈ latticeBox d c (r + 2)
        · have hz_out : z ∈ OutSet := Finset.mem_filter.mpr ⟨hz_box, hgt⟩
          have hne : OutSet.Nonempty := ⟨z, hz_out⟩
          have hδ₂_le : δ₂ ≤ (OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 3 := by
            dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
          have hinf_le : OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
              dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
          linarith
        · have hgt_r2 : r + 2 ≤ dist (latticePoint d z) c := by
            by_contra hlt2
            push Not at hlt2
            exact hz_box (mem_latticeBox_iff.mpr (fun i ↦
              latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
          have hδ₂_le_half : δ₂ ≤ 1 / 2 := by
            dsimp [δ₂]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
          linarith
      · intro hlt
        have hne : InSet.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
        have hδ₁_le : δ₁ ≤ (InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c)) / 3 := by
          dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c) ≤
            r - dist (latticePoint d z) c :=
          Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
        have htri : dist (latticePoint d z) (c + s • v) ≤
            dist (latticePoint d z) c + dist c (c + s • v) := dist_triangle _ _ _
        have hr'_ge : r - δ₁ ≤ r' := by linarith [(abs_lt.mp hr'_diff_lt_δ₁).1]
        linarith

/-- Given any sphere `(c, r)` (`r > 0`) in `ℝ^d` (`d ≥ 1`) and any `m ≤ (decorations d c r).card`,
for every `ε > 0` there exists a perturbed sphere `(c', r')` with `|r' - r| < ε` enclosing
precisely `(interiorLatticePoints d c r).card + m` interior lattice points. -/
theorem exists_perturbed_sphere_with_exact_count {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hm : m ≤ (decorations d c r).card) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
      |r' - r| < ε ∧ IsNEnclosing d ((interiorLatticePoints d c r).card + m) c' r' := by
  classical
  let D := decorations d c r
  have hm_D : m ≤ D.card := hm
  obtain ⟨v, hv_norm, hv_inj⟩ := exists_unit_vec_inj_on_decorations hd c r
  let g : (Fin d → ℤ) → ℝ := fun z ↦ inner ℝ (latticePoint d z - c) v
  let V : Finset ℝ := D.image g
  have hV_card : V.card = D.card := Finset.card_image_of_injOn hv_inj
  let ord : Fin V.card ↪o ℝ := V.orderEmbOfFin rfl
  have hex_tau : ∃ τ : ℝ, (∀ z ∈ D, g z ≠ τ) ∧ (D.filter (fun z ↦ τ < g z)).card = m := by
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hV_empty : V = ∅
      · have hD_empty : D = ∅ := Finset.image_eq_empty.mp hV_empty
        refine ⟨0, fun z hz ↦ ?_, by simp [hD_empty]⟩
        have : g z ∈ V := Finset.mem_image_of_mem g hz
        rw [hV_empty] at this
        simp at this
      · have hV_ne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV_empty
        let M := V.max' hV_ne
        refine ⟨M + 1, fun z hz ↦ ?_, ?_⟩
        · have hle := Finset.le_max' V (g z) (Finset.mem_image_of_mem g hz)
          linarith
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          have hle := Finset.le_max' V (g z) (Finset.mem_image_of_mem g hz)
          linarith
    · by_cases hm_eq : m = D.card
      · subst hm_eq
        have hV_ne : V.Nonempty := by
          rw [← Finset.card_pos, hV_card]; exact Nat.pos_of_ne_zero hm0
        let L := V.min' hV_ne
        refine ⟨L - 1, fun z hz ↦ ?_, ?_⟩
        · have hge := Finset.min'_le V (g z) (Finset.mem_image_of_mem g hz)
          linarith
        · have hfilt : D.filter (fun z ↦ L - 1 < g z) = D := by
            ext z
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hz
            have hge := Finset.min'_le V (g z) (Finset.mem_image_of_mem g hz)
            linarith
          rw [hfilt]
      · have hm_lt : m < V.card := by omega
        have hidx_lo : V.card - m - 1 < V.card := by omega
        have hidx_hi : V.card - m < V.card := by omega
        let a := ord ⟨V.card - m - 1, hidx_lo⟩
        let b := ord ⟨V.card - m, hidx_hi⟩
        have hab : a < b := ord.strictMono (by rw [Fin.lt_def]; dsimp; omega)
        let τ : ℝ := (a + b) / 2
        have ha_lt_τ : a < τ := by dsimp [τ]; linarith
        have hτ_lt_b : τ < b := by dsimp [τ]; linarith
        refine ⟨τ, fun z hz heq ↦ ?_, ?_⟩
        · have hmemV : g z ∈ V := Finset.mem_image_of_mem g hz
          let idx := (V.orderIsoOfFin rfl).symm ⟨g z, hmemV⟩
          have hord_idx : ord idx = g z := by
            change ((V.orderIsoOfFin rfl) idx).1 = g z
            simp [idx]
          by_cases hle_idx : idx ≤ ⟨V.card - m - 1, hidx_lo⟩
          · have := ord.monotone hle_idx
            linarith
          · push Not at hle_idx
            have hge_idx : ⟨V.card - m, hidx_hi⟩ ≤ idx := by
              rw [Fin.le_def]; rw [Fin.lt_def] at hle_idx; dsimp at hle_idx ⊢; omega
            have := ord.monotone hge_idx
            linarith
        · have hbij : (D.filter (fun z ↦ τ < g z)).card =
              (Finset.Ici (⟨V.card - m, hidx_hi⟩ : Fin V.card)).card := by
            refine Finset.card_bij (fun z hz ↦
              (V.orderIsoOfFin rfl).symm ⟨g z, Finset.mem_image_of_mem g
                (Finset.mem_filter.mp hz).1⟩) ?_ ?_ ?_
            · intro z hz
              simp only [Finset.mem_filter] at hz
              simp only [Finset.mem_Ici]
              by_contra hlt
              push Not at hlt
              have hle_lo : (V.orderIsoOfFin rfl).symm ⟨g z, Finset.mem_image_of_mem g hz.1⟩ ≤
                  ⟨V.card - m - 1, hidx_lo⟩ := by
                rw [Fin.le_def]; rw [Fin.lt_def] at hlt; dsimp at hlt ⊢; omega
              have hord_le : g z ≤ a := by
                have := ord.monotone hle_lo
                have hord_eq : ord ((V.orderIsoOfFin rfl).symm
                    ⟨g z, Finset.mem_image_of_mem g hz.1⟩) = g z := by
                  change ((V.orderIsoOfFin rfl) _).1 = g z; simp
                linarith
              linarith [hz.2]
            · intro z₁ hz₁ z₂ hz₂ h
              have h1 : (V.orderIsoOfFin rfl) ((V.orderIsoOfFin rfl).symm
                  ⟨g z₁, Finset.mem_image_of_mem g (Finset.mem_filter.mp hz₁).1⟩) =
                  (V.orderIsoOfFin rfl) ((V.orderIsoOfFin rfl).symm
                  ⟨g z₂, Finset.mem_image_of_mem g (Finset.mem_filter.mp hz₂).1⟩) :=
                congr_arg (V.orderIsoOfFin rfl) h
              simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
              exact hv_inj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h1
            · intro idx hidx
              simp only [Finset.mem_Ici] at hidx
              have hmemV : ord idx ∈ V := Finset.orderEmbOfFin_mem V rfl idx
              rcases Finset.mem_image.mp hmemV with ⟨z, hzD, hgz⟩
              have hgt_τ : τ < g z := by
                have := ord.monotone hidx
                linarith
              refine ⟨z, Finset.mem_filter.mpr ⟨hzD, hgt_τ⟩, ?_⟩
              apply (V.orderIsoOfFin rfl).injective
              ext
              simp only [OrderIso.apply_symm_apply]
              exact hgz
          rw [hbij, Fin.card_Ici]
          dsimp
          omega
  obtain ⟨τ, hτ_ne, hfilt_card⟩ := hex_tau
  obtain ⟨c', r', hr'_pos, hr'_diff, _, _, hsame⟩ :=
    exists_perturbed_sphere_with_threshold c hr v hv_norm hτ_ne hε
  refine ⟨c', r', hr'_diff, hr'_pos, ?_⟩
  rw [hsame, Finset.card_union_of_disjoint, hfilt_card]
  exact Disjoint.mono_right (Finset.filter_subset _ _)
    (disjoint_interiorLatticePoints_decorations d c r)

/-- Lemma 21(a) and Lemma 6(a): the sequence `{R_n^{(d)} : n ≥ 0}`
is non-decreasing for every `d ≥ 2`. -/
theorem lubor_monotone {d : ℕ} (hd : 2 ≤ d) : Monotone (lubor d) := by
  have hd1 : 1 ≤ d := by omega
  refine monotone_nat_of_le_succ (fun n ↦ ?_)
  refine le_of_forall_pos_lt_add (fun ε hε ↦ ?_)
  have hlt : lubor d n - ε / 2 < lubor d n := sub_lt_self _ (half_pos hε)
  rcases exists_lt_of_lt_csSup (enclosingRadii_nonempty hd1) hlt with
    ⟨r, ⟨c, hr_pos, hcard_n⟩, hr_gt⟩
  by_cases hD_empty : (decorations d c r).card = 0
  · obtain ⟨r₁, hr_lt_r₁, hsame⟩ := exists_radius_expand_of_decorations_empty c hD_empty
    rcases Metric.dense_iff.mp (dense_isGenericCenter hd1) c ((r₁ - r) / 2)
      (half_pos (sub_pos.mpr hr_lt_r₁)) with ⟨c_gen, hc_ball, hc_gen⟩
    let r₀ : ℝ := (r + r₁) / 2
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hcb_sub : interiorLatticePoints d c_gen r₀ ∪ decorations d c_gen r₀ ⊆
        interiorLatticePoints d c r₁ := by
      intro z hz
      rw [interiorLatticePoints_union_decorations, mem_closedBall] at hz
      rw [mem_interiorLatticePoints, mem_ball]
      have hdist : dist c_gen c < (r₁ - r) / 2 := mem_ball.mp hc_ball
      have htri : dist (latticePoint d z) c ≤ dist (latticePoint d z) c_gen + dist c_gen c :=
        dist_triangle _ _ _
      dsimp [r₀] at hz
      linarith
    have hcard_le : (interiorLatticePoints d c_gen r₀ ∪ decorations d c_gen r₀).card ≤ n + 1 := by
      calc (interiorLatticePoints d c_gen r₀ ∪ decorations d c_gen r₀).card
          ≤ (interiorLatticePoints d c r₁).card := Finset.card_le_card hcb_sub
        _ = (interiorLatticePoints d c r).card := by rw [hsame]
        _ = n := hcard_n
        _ ≤ n + 1 := Nat.le_succ n
    rcases exists_isNEnclosing_of_closedBall_card_le hd1 hc_gen hr₀_pos.le hcard_le with
      ⟨r₂, hr₀_lt_r₂, hr₂_encl⟩
    have hr₂_le : r₂ ≤ lubor d (n + 1) := le_csSup (enclosingRadii_bddAbove hd) ⟨c_gen, hr₂_encl⟩
    dsimp [r₀] at hr₀_lt_r₂
    linarith
  · have hm : 1 ≤ (decorations d c r).card := Nat.one_le_iff_ne_zero.mpr hD_empty
    obtain ⟨c', r', hr'_diff, hr'_encl⟩ :=
      exists_perturbed_sphere_with_exact_count hd1 c hr_pos hm (half_pos hε)
    rw [hcard_n] at hr'_encl
    have hr'_le : r' ≤ lubor d (n + 1) := le_csSup (enclosingRadii_bddAbove hd) ⟨c', hr'_encl⟩
    have hr'_gt : r - ε / 2 < r' := by linarith [(abs_lt.mp hr'_diff).1]
    linarith

/-- Compactness extraction for non-`d`-MAC numbers: if `¬ IsDMAC d n` (`d ≥ 2`), there exists
a center `c* ∈ [0, 1]^d` such that `(c*, lubor d n)` is a lattice sphere enclosing strictly
fewer than `n` interior lattice points, with `n ≤ interior.card + decorations.card`. -/
theorem exists_limit_lattice_sphere_of_not_isDMAC {d n : ℕ} (hd : 2 ≤ d)
    (hnot : ¬ IsDMAC d n) :
    ∃ c_star : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, 0 ≤ c_star i ∧ c_star i ≤ 1) ∧
      (interiorLatticePoints d c_star (lubor d n)).card < n ∧
      n ≤ (interiorLatticePoints d c_star (lubor d n)).card +
        (decorations d c_star (lubor d n)).card ∧
      IsLatticeSphere d c_star (lubor d n) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let R := lubor d n
  have hR_pos : 0 < R := lubor_pos hd
  have hne := enclosingRadii_nonempty hd1 (n := n)
  have hbdd := enclosingRadii_bddAbove (n := n) hd
  have hseq : ∀ k : ℕ, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (∀ i : Fin d, 0 ≤ c i ∧ c i ≤ 1) ∧
      R - 1 / ((k : ℝ) + 1) < r ∧ r < R ∧
      IsNEnclosing d n c r := by
    intro k
    have hlt : R - 1 / ((k : ℝ) + 1) < R := sub_lt_self _ (one_div_pos.mpr (by positivity))
    rcases exists_lt_of_lt_csSup hne hlt with ⟨r, ⟨c₀, hr₀, hcard₀⟩, hrl⟩
    obtain ⟨c, hcbox, hcard_eq, _⟩ := exists_unitBox_center_eq_counts d c₀ r
    have hr_le : r ≤ R := le_csSup hbdd ⟨c₀, hr₀, hcard₀⟩
    have hr_ne : r ≠ R := by
      intro heq
      dsimp [R] at heq
      exact hnot ⟨c, by rw [← heq]; exact ⟨hr₀, hcard_eq.trans hcard₀⟩⟩
    exact ⟨c, r, hcbox, hrl, lt_of_le_of_ne hr_le hr_ne, hr₀, hcard_eq.trans hcard₀⟩
  choose c r hcbox hr_lo hr_hi hnencl using hseq
  let box : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1}
  have hbox_compact : IsCompact box := by
    have heq : box = WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left]
      exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    rw [heq]
    exact (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  rcases hbox_compact.tendsto_subseq (fun k ↦ hcbox k) with
    ⟨c_star, hc_star_box, φ, hφ_mono, hφ_lim⟩
  have hr_lim : Filter.Tendsto (fun k ↦ r (φ k)) Filter.atTop (nhds R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ R - 1 / ((φ k : ℝ) + 1)) (h := fun _ ↦ R)
      ?_ tendsto_const_nhds (fun k ↦ (hr_lo (φ k)).le) (fun k ↦ (hr_hi (φ k)).le)
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub h0
  let S_in := interiorLatticePoints d c_star R
  let S_dec := decorations d c_star R
  have h_in_ev : ∀ z ∈ S_in, ∀ᶠ k in Filter.atTop,
      z ∈ interiorLatticePoints d (c (φ k)) (r (φ k)) := by
    intro z hz
    rw [mem_interiorLatticePoints, mem_ball] at hz
    have hcont : Filter.Tendsto (fun k ↦ dist (latticePoint d z) (c (φ k)) - r (φ k))
        Filter.atTop (nhds (dist (latticePoint d z) c_star - R)) :=
      (continuous_const.dist continuous_id |>.tendsto c_star |>.comp hφ_lim).sub hr_lim
    filter_upwards [hcont.eventually (gt_mem_nhds (sub_neg.mpr hz))] with k hk
    rw [mem_interiorLatticePoints, mem_ball]; linarith
  have hall_in : ∀ᶠ k in Filter.atTop, S_in ⊆ interiorLatticePoints d (c (φ k)) (r (φ k)) := by
    rw [← Filter.eventually_all_finset S_in] at h_in_ev
    exact h_in_ev
  have hm₀_le : S_in.card ≤ n := by
    rcases hall_in.exists with ⟨k, hsub⟩
    calc S_in.card ≤ (interiorLatticePoints d (c (φ k)) (r (φ k))).card := Finset.card_le_card hsub
      _ = n := (hnencl (φ k)).2
  have hm₀_lt : S_in.card < n := by
    refine lt_of_le_of_ne hm₀_le (fun heq ↦ hnot ⟨c_star, hR_pos, heq⟩)
  let outer := (latticeBox d c_star (R + 3)).filter (fun z ↦ R < dist (latticePoint d z) c_star)
  let δ : ℝ := if hne : outer.Nonempty then
    min (1 / 2) ((outer.inf' hne (fun z ↦ dist (latticePoint d z) c_star - R)) / 3)
  else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  have hδ_le_half : δ ≤ 1 / 2 := by dsimp [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hdist_ev : ∀ᶠ k in Filter.atTop, dist (c (φ k)) c_star < δ :=
    Metric.tendsto_nhds.mp hφ_lim δ hδ_pos
  rcases hdist_ev.exists with ⟨k, hk_dist⟩
  have hsub_cb : interiorLatticePoints d (c (φ k)) (r (φ k)) ⊆ S_in ∪ S_dec := by
    intro z hz
    rw [mem_interiorLatticePoints, mem_ball] at hz
    rw [interiorLatticePoints_union_decorations, mem_closedBall]
    have htri : dist (latticePoint d z) c_star ≤
        dist (latticePoint d z) (c (φ k)) + dist (c (φ k)) c_star := dist_triangle _ _ _
    have hrk_lt : r (φ k) < R := hr_hi (φ k)
    have hlt3 : dist (latticePoint d z) c_star < R + 3 := by linarith
    have hz_box : z ∈ latticeBox d c_star (R + 3) := mem_latticeBox_iff.mpr (fun i ↦
      latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt3) i)
    by_contra hgt
    push Not at hgt
    have hz_out : z ∈ outer := Finset.mem_filter.mpr ⟨hz_box, hgt⟩
    have hne : outer.Nonempty := ⟨z, hz_out⟩
    have hδ_le : δ ≤ (outer.inf' hne (fun w ↦ dist (latticePoint d w) c_star - R)) / 3 := by
      dsimp [δ]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
    have hinf_le : outer.inf' hne (fun w ↦ dist (latticePoint d w) c_star - R) ≤
        dist (latticePoint d z) c_star - R := Finset.inf'_le _ hz_out
    linarith
  have hn_le_sum : n ≤ S_in.card + S_dec.card := by
    calc n = (interiorLatticePoints d (c (φ k)) (r (φ k))).card := ((hnencl (φ k)).2).symm
      _ ≤ (S_in ∪ S_dec).card := Finset.card_le_card hsub_cb
      _ ≤ S_in.card + S_dec.card := Finset.card_union_le _ _
  refine ⟨c_star, hc_star_box, hm₀_lt, hn_le_sum, hR_pos, ?_⟩
  by_contra hnot_lat
  push Not at hnot_lat
  have hSdec_card : S_dec.card ≤ d := by dsimp [S_dec, R] at hnot_lat ⊢; omega
  have hSdec_ne : S_dec.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨z₀, hz₀⟩ := hSdec_ne
  let p₀ := latticePoint d z₀
  have hp₀_sphere : dist p₀ c_star = R := mem_sphere.mp (mem_decorations.mp hz₀)
  let S_vec : Finset (EuclideanSpace ℝ (Fin d)) :=
    (S_dec.erase z₀).image (fun z ↦ latticePoint d z - p₀)
  have hSvec_card : S_vec.card < d := by
    have h1 : (S_dec.erase z₀).card = S_dec.card - 1 := Finset.card_erase_of_mem hz₀
    have h2 : S_vec.card ≤ (S_dec.erase z₀).card := Finset.card_image_le
    omega
  obtain ⟨u₀, hu₀_norm, hu₀_orth⟩ := exists_unit_orthogonal_of_card_lt S_vec hSvec_card
  let u : EuclideanSpace ℝ (Fin d) := if 0 < inner ℝ (p₀ - c_star) u₀ then -u₀ else u₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; split_ifs <;> [rw [norm_neg]; skip] <;> exact hu₀_norm
  have hu_le : inner ℝ (p₀ - c_star) u ≤ 0 := by
    dsimp [u]; split_ifs with hpos
    · rw [inner_neg_right]; linarith
    · push Not at hpos; exact hpos
  have hu_const : ∀ z ∈ S_dec, inner ℝ (latticePoint d z - c_star) u = inner ℝ (p₀ - c_star) u := by
    intro z hz
    have horth : inner ℝ (latticePoint d z - p₀) u = 0 := by
      by_cases hzz₀ : z = z₀
      · subst hzz₀; simp [p₀]
      · have hz_er : z ∈ S_dec.erase z₀ := Finset.mem_erase.mpr ⟨hzz₀, hz⟩
        have hs_mem : latticePoint d z - p₀ ∈ S_vec := Finset.mem_image_of_mem _ hz_er
        dsimp [u]; split_ifs
        · rw [inner_neg_right, hu₀_orth _ hs_mem, neg_zero]
        · exact hu₀_orth _ hs_mem
    have hdecomp : latticePoint d z - c_star = (latticePoint d z - p₀) + (p₀ - c_star) := by abel
    rw [hdecomp, inner_add_left, horth, zero_add]
  let OutStar := (latticeBox d c_star (R + 2)).filter (fun z ↦ R < dist (latticePoint d z) c_star)
  let δ₁ : ℝ := if hne : S_in.Nonempty then
    min (1 / 2) ((S_in.inf' hne (fun z ↦ R - dist (latticePoint d z) c_star)) / 2)
  else 1 / 2
  let δ₂ : ℝ := if hne : OutStar.Nonempty then
    min (1 / 2) ((OutStar.inf' hne (fun z ↦ dist (latticePoint d z) c_star - R)) / 3)
  else 1 / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  let t : ℝ := min δ₁ δ₂
  have ht_pos : 0 < t := lt_min hδ₁_pos hδ₂_pos
  have ht_le_half : t ≤ 1 / 2 := le_trans (min_le_left _ _) (by
    dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
  let c' : EuclideanSpace ℝ (Fin d) := c_star + t • u
  let r'_sq : ℝ := R ^ 2 - 2 * t * inner ℝ (p₀ - c_star) u + t ^ 2
  have hr'_sq_gt : R ^ 2 < r'_sq := by
    have hterm : 0 ≤ -2 * t * inner ℝ (p₀ - c_star) u := by nlinarith
    dsimp [r'_sq]; nlinarith
  have hr'_sq_pos : 0 < r'_sq := lt_trans (sq_pos_of_pos hR_pos) hr'_sq_gt
  let r' : ℝ := √r'_sq
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hr'_sq_pos
  have hR_lt_r' : R < r' := by
    rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) hr'_sq_gt
  have hr'_le_add : r' ≤ R + t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hcs : |inner ℝ (p₀ - c_star) u| ≤ R := by
      calc |inner ℝ (p₀ - c_star) u| ≤ ‖p₀ - c_star‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = R * 1 := by rw [← dist_eq_norm, hp₀_sphere, hu_norm]
        _ = R := mul_one R
    have hneg_le : -inner ℝ (p₀ - c_star) u ≤ R := by linarith [(abs_le.mp hcs).1]
    dsimp [r'_sq]; nlinarith
  have hsame_in : interiorLatticePoints d c' r' = S_in := by
    ext z
    simp only [mem_interiorLatticePoints, mem_ball, S_in]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      by_cases hmemD : z ∈ S_dec
      · have hdist_z : dist (latticePoint d z) c_star = R :=
          mem_sphere.mp (mem_decorations.mp hmemD)
        have hnorm_sq : dist (latticePoint d z) c' ^ 2 = r' ^ 2 := by
          rw [dist_eq_norm, Real.sq_sqrt hr'_sq_pos.le]
          have hsub : latticePoint d z - c' = (latticePoint d z - c_star) - t • u := by
            dsimp [c']; abel
          rw [hsub, norm_sub_sq_real, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, hdist_z,
            inner_smul_right, hu_const z hmemD]
          dsimp [r'_sq]; ring
        have hlt_sq : dist (latticePoint d z) c' ^ 2 < r' ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_nonneg (dist_nonneg (x := latticePoint d z) (y := c')),
              abs_of_pos hr'_pos]
            exact hlt)
        linarith
      · have hne_r : dist (latticePoint d z) c_star ≠ R := fun heq ↦
          hmemD (mem_decorations.mpr (mem_sphere.mpr heq))
        have hgt_r : R < dist (latticePoint d z) c_star := lt_of_le_of_ne hge hne_r.symm
        have htri : dist (latticePoint d z) c_star ≤
            dist (latticePoint d z) c' + dist c' c_star := dist_triangle _ _ _
        have hcc' : dist c' c_star = t := by
          dsimp [c']
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht_pos.le]
        by_cases hz_box : z ∈ latticeBox d c_star (R + 2)
        · have hz_out : z ∈ OutStar := Finset.mem_filter.mpr ⟨hz_box, hgt_r⟩
          have hne : OutStar.Nonempty := ⟨z, hz_out⟩
          have hδ₂_le :
              δ₂ ≤ (OutStar.inf' hne (fun w ↦ dist (latticePoint d w) c_star - R)) / 3 := by
            dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
          have hinf_le : OutStar.inf' hne (fun w ↦ dist (latticePoint d w) c_star - R) ≤
              dist (latticePoint d z) c_star - R := Finset.inf'_le _ hz_out
          have ht_le_δ₂ : t ≤ δ₂ := min_le_right _ _
          linarith
        · have hgt_r2 : R + 2 ≤ dist (latticePoint d z) c_star := by
            by_contra hlt2
            push Not at hlt2
            exact hz_box (mem_latticeBox_iff.mpr (fun i ↦
              latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
          linarith
    · intro hlt
      have hne : S_in.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
      have hδ₁_le : δ₁ ≤ (S_in.inf' hne (fun w ↦ R - dist (latticePoint d w) c_star)) / 2 := by
        dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
      have hinf_le : S_in.inf' hne (fun w ↦ R - dist (latticePoint d w) c_star) ≤
          R - dist (latticePoint d z) c_star :=
        Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
      have ht_le_δ₁ : t ≤ δ₁ := min_le_left _ _
      have htri : dist (latticePoint d z) c' ≤ dist (latticePoint d z) c_star + dist c_star c' :=
        dist_triangle _ _ _
      have hcc' : dist c_star c' = t := by
        dsimp [c']
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg ht_pos.le]
      linarith
  have hsub_dec : S_dec ⊆ decorations d c' r' := by
    intro z hz
    have hz_dist : dist (latticePoint d z) c_star = R := mem_sphere.mp (mem_decorations.mp hz)
    rw [mem_decorations, mem_sphere]
    have hnorm_sq : dist (latticePoint d z) c' ^ 2 = r' ^ 2 := by
      rw [dist_eq_norm, Real.sq_sqrt hr'_sq_pos.le]
      have hsub : latticePoint d z - c' = (latticePoint d z - c_star) - t • u := by
        dsimp [c']; abel
      rw [hsub, norm_sub_sq_real, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, hz_dist,
        inner_smul_right, hu_const z hz]
      dsimp [r'_sq]; ring
    exact sq_eq_sq₀ dist_nonneg hr'_pos.le |>.mp hnorm_sq
  have hm_le : n - S_in.card ≤ (decorations d c' r').card := by
    have h1 := Finset.card_le_card hsub_dec
    omega
  obtain ⟨c'', r'', hr''_diff, hr''_encl⟩ :=
    exists_perturbed_sphere_with_exact_count hd1 c' hr'_pos hm_le (half_pos (sub_pos.mpr hR_lt_r'))
  rw [hsame_in, Nat.add_sub_of_le hm₀_le] at hr''_encl
  have hr''_le : r'' ≤ R := le_csSup hbdd ⟨c'', hr''_encl⟩
  have hr''_gt : r' - (r' - R) / 2 < r'' := by linarith [(abs_lt.mp hr''_diff).1]
  linarith

/-- Two distinct circles in `ℝ^2` intersect in at most two points: any three distinct points
lying on both `sphere c₁ r₁` and `sphere c₂ r₂` force `c₁ = c₂` and `r₁ = r₂`. -/
lemma eq_center_radius_of_three_mem_sphere_two
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp₁₁ : p₁ ∈ sphere c₁ r₁) (hp₂₁ : p₂ ∈ sphere c₁ r₁) (hp₃₁ : p₃ ∈ sphere c₁ r₁)
    (hp₁₂ : p₁ ∈ sphere c₂ r₂) (hp₂₂ : p₂ ∈ sphere c₂ r₂) (hp₃₂ : p₃ ∈ sphere c₂ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    rw [mem_sphere] at hp₁₁ hp₁₂
    exact ⟨rfl, hp₁₁.symm.trans hp₁₂⟩
  · exfalso
    let w : EuclideanSpace ℝ (Fin 2) := c₂ - c₁
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have horth : ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ sphere c₁ r₁ → p ∈ sphere c₂ r₂ →
        2 * inner ℝ p w = (r₁ ^ 2 - r₂ ^ 2) - (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2) := by
      intro p hp1 hp2
      rw [mem_sphere, dist_eq_norm] at hp1 hp2
      have h1 : ‖p - c₁‖ ^ 2 = r₁ ^ 2 := by rw [hp1]
      have h2 : ‖p - c₂‖ ^ 2 = r₂ ^ 2 := by rw [hp2]
      rw [norm_sub_sq_real] at h1 h2
      have hd : inner ℝ p w = inner ℝ p c₂ - inner ℝ p c₁ := inner_sub_right _ _ _
      linarith
    have h12_orth : inner ℝ (p₂ - p₁) w = 0 := by
      rw [inner_sub_left]
      have e1 := horth p₁ hp₁₁ hp₁₂
      have e2 := horth p₂ hp₂₁ hp₂₂
      linarith
    have h13_orth : inner ℝ (p₃ - p₁) w = 0 := by
      rw [inner_sub_left]
      have e1 := horth p₁ hp₁₁ hp₁₂
      have e3 := horth p₃ hp₃₁ hp₃₂
      linarith
    let u₁ := p₂ - p₁
    let u₂ := p₃ - p₁
    have hu₁ : u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
      have eq1 : u₁ 0 * w 0 + u₁ 1 * w 1 = 0 := by
        have h1 : inner ℝ u₁ w = 0 := h12_orth
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, mul_comm] using h1
      have eq2 : u₂ 0 * w 0 + u₂ 1 * w 1 = 0 := by
        have h2 : inner ℝ u₂ w = 0 := h13_orth
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, mul_comm] using h2
      have hw_or : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hw
        ext i; fin_cases i <;> simp [hboth]
      rcases hw_or with hw0 | hw1
      · have hmul : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * w 0 =
            u₂ 1 * (u₁ 0 * w 0 + u₁ 1 * w 1) - u₁ 1 * (u₂ 0 * w 0 + u₂ 1 * w 1) := by ring
        rw [eq1, eq2, mul_zero, mul_zero, sub_self, mul_eq_zero] at hmul
        exact hmul.resolve_right hw0
      · have hmul : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * w 1 =
            u₁ 0 * (u₂ 0 * w 0 + u₂ 1 * w 1) - u₂ 0 * (u₁ 0 * w 0 + u₁ 1 * w 1) := by ring
        rw [eq1, eq2, mul_zero, mul_zero, sub_self, mul_eq_zero] at hmul
        exact hmul.resolve_right hw1
    have hcol : ∃ t : ℝ, u₂ = t • u₁ := by
      have hu₁_or : u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hu₁
        ext i; fin_cases i <;> simp [hboth]
      rcases hu₁_or with h0 | h1
      · refine ⟨u₂ 0 / u₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have : u₂ 0 * u₁ 1 = u₁ 0 * u₂ 1 := by linarith
          calc u₂ 1 = (u₁ 0 * u₂ 1) / u₁ 0 := (mul_div_cancel_left₀ _ h0).symm
            _ = (u₂ 0 * u₁ 1) / u₁ 0 := by rw [this]
            _ = u₂ 0 / u₁ 0 * u₁ 1 := by ring
      · refine ⟨u₂ 1 / u₁ 1, ?_⟩
        ext i; fin_cases i
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have : u₁ 0 * u₂ 1 = u₂ 0 * u₁ 1 := by linarith
          calc u₂ 0 = (u₂ 0 * u₁ 1) / u₁ 1 := (mul_div_cancel_right₀ _ h1).symm
            _ = (u₁ 0 * u₂ 1) / u₁ 1 := by rw [this]
            _ = u₂ 1 / u₁ 1 * u₁ 0 := by ring
        · simp [div_mul_cancel₀ _ h1]
    rcases hcol with ⟨t, ht⟩
    have hsq1 : ‖p₁ - c₁‖ ^ 2 = r₁ ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hp₁₁]
    have hsq2 : ‖p₂ - c₁‖ ^ 2 = r₁ ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hp₂₁]
    have hsq3 : ‖p₃ - c₁‖ ^ 2 = r₁ ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hp₃₁]
    have hd2 : p₂ - c₁ = (p₁ - c₁) + u₁ := by dsimp [u₁]; abel
    have hd3 : p₃ - c₁ = (p₁ - c₁) + t • u₁ := by rw [← ht]; dsimp [u₂]; abel
    rw [hd2, norm_add_sq_real] at hsq2
    rw [hd3, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right] at hsq3
    have hlin : 2 * inner ℝ (p₁ - c₁) u₁ + ‖u₁‖ ^ 2 = 0 := by linarith
    have hquad : t * (t - 1) * ‖u₁‖ ^ 2 = 0 := by
      calc t * (t - 1) * ‖u₁‖ ^ 2
          = (‖p₁ - c₁‖ ^ 2 + 2 * (t * inner ℝ (p₁ - c₁) u₁) + t ^ 2 * ‖u₁‖ ^ 2) -
              ‖p₁ - c₁‖ ^ 2 - t * (2 * inner ℝ (p₁ - c₁) u₁ + ‖u₁‖ ^ 2) := by ring
        _ = r₁ ^ 2 - r₁ ^ 2 - t * 0 := by rw [hsq3, hsq1, hlin]
        _ = 0 := by ring
    have hu₁_sq : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁)
    have ht01 : t = 0 ∨ t = 1 := by
      rcases mul_eq_zero.mp hquad with h1 | h2
      · rcases mul_eq_zero.mp h1 with ht0 | ht1
        · exact Or.inl ht0
        · exact Or.inr (sub_eq_zero.mp ht1)
      · exact absurd h2 hu₁_sq
    rcases ht01 with rfl | rfl
    · apply h13
      have : u₂ = 0 := by rw [ht, zero_smul]
      exact (sub_eq_zero.mp this).symm
    · apply h23
      have hp32 : p₃ - p₁ = p₂ - p₁ := by rw [← show u₂ = p₃ - p₁ from rfl,
        ← show u₁ = p₂ - p₁ from rfl, ht, one_smul]
      exact (sub_left_injective hp32).symm

/-- In `ℝ^2`, the set of radii of lattice `n`-circles is finite for every `n ≥ 0`. -/
theorem finite_latticeEnclosingRadii_two (n : ℕ) : (latticeEnclosingRadii 2 n).Finite := by
  classical
  let R := lubor 2 n
  let BoxR : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc ⌊-R - 3⌋ ⌈R + 3⌉)
  have hsub_all : ∀ r ∈ latticeEnclosingRadii 2 n,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (D : Finset (Fin 2 → ℤ)),
        D ⊆ BoxR ∧ 3 ≤ D.card ∧
        (∀ z ∈ D, latticePoint 2 z ∈ sphere c r) ∧
        IsNEnclosing 2 n c r := by
    rintro r ⟨c₀, hc₀_encl, hc₀_lat⟩
    obtain ⟨c, hcbox, hcard_in, _⟩ := exists_unitBox_center_eq_counts 2 c₀ r
    have hr_le : r ≤ R := le_csSup (enclosingRadii_bddAbove le_rfl) ⟨c₀, hc₀_encl⟩
    refine ⟨c, decorations 2 c r, ?_, by linarith [hc₀_lat.2],
      fun z hz ↦ mem_decorations.mp hz, hc₀_encl.1, hcard_in.trans hc₀_encl.2⟩
    intro z hz
    rw [mem_decorations, mem_sphere, dist_eq_norm] at hz
    simp only [BoxR, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hcoord : |(z i : ℝ) - c i| ≤ ‖latticePoint 2 z - c‖ := by
      simpa [latticePoint_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := 2) (latticePoint 2 z - c) i
    have hc0 := (hcbox i).1
    have hc1 := (hcbox i).2
    have habs : |(z i : ℝ)| ≤ R + 2 := by
      rw [abs_le] at hcoord ⊢; constructor <;> linarith
    rw [abs_le] at habs
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  let hasCircle : Finset (Fin 2 → ℤ) → Prop := fun D ↦
    3 ≤ D.card ∧ ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      0 < r ∧ ∀ z ∈ D, latticePoint 2 z ∈ sphere c r
  let validSubsets : Finset (Finset (Fin 2 → ℤ)) := BoxR.powerset.filter hasCircle
  have hex_cr : ∀ D : Finset (Fin 2 → ℤ), D ∈ validSubsets →
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        0 < r ∧ ∀ z ∈ D, latticePoint 2 z ∈ sphere c r :=
    fun D hD ↦ (Finset.mem_filter.mp hD).2.2
  choose cOf rOf hrOf_pos hrOf_mem using hex_cr
  have hsub_img : latticeEnclosingRadii 2 n ⊆
      (validSubsets.attach.image (fun D ↦ rOf D.1 D.2) : Set ℝ) := by
    intro r hr
    obtain ⟨c, D, hDBox, hD3, hDsph, hr_pos, _⟩ := hsub_all r hr
    have hD_valid : D ∈ validSubsets := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hDBox, hD3, c, r, hr_pos, hDsph⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨D, hD_valid⟩, Finset.mem_attach _ _, ?_⟩
    obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hD3
    have hp12 : latticePoint 2 z₁ ≠ latticePoint 2 z₂ := fun h ↦ h12 (latticePoint_injective 2 h)
    have hp13 : latticePoint 2 z₁ ≠ latticePoint 2 z₃ := fun h ↦ h13 (latticePoint_injective 2 h)
    have hp23 : latticePoint 2 z₂ ≠ latticePoint 2 z₃ := fun h ↦ h23 (latticePoint_injective 2 h)
    exact (eq_center_radius_of_three_mem_sphere_two hp12 hp13 hp23
      (hrOf_mem D hD_valid z₁ hz₁) (hrOf_mem D hD_valid z₂ hz₂) (hrOf_mem D hD_valid z₃ hz₃)
      (hDsph z₁ hz₁) (hDsph z₂ hz₂) (hDsph z₃ hz₃)).2
  exact (Finset.finite_toSet _).subset hsub_img

/-- In `ℝ^2`, `n` is MAC iff `ρ_n = R_n`. -/
theorem isMAC_iff_maxLatticeRadius_eq_lubor (n : ℕ) :
    IsMAC n ↔ maxLatticeRadius 2 n = lubor 2 n := by
  constructor
  · rintro ⟨c, hc⟩
    have hlat : IsLatticeSphere 2 c (lubor 2 n) := isLatticeCircle_of_isMAC hc
    have hrlat : lubor 2 n ∈ latticeEnclosingRadii 2 n := ⟨c, hc, hlat⟩
    have hmem : lubor 2 n ∈ insert (0 : ℝ) (latticeEnclosingRadii 2 n) :=
      Set.mem_insert_of_mem _ hrlat
    have hbdd : BddAbove (insert (0 : ℝ) (latticeEnclosingRadii 2 n)) :=
      ((enclosingRadii_bddAbove le_rfl).mono
        (fun _ (hr : _ ∈ latticeEnclosingRadii 2 n) ↦ by
          rcases hr with ⟨c', hc', _⟩; exact ⟨c', hc'⟩)).insert 0
    refine le_antisymm ?_ (le_csSup hbdd hmem)
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro r (rfl | ⟨c', hc', _⟩)
    · exact (lubor_pos le_rfl).le
    · exact le_csSup (enclosingRadii_bddAbove le_rfl) ⟨c', hc'⟩
  · intro heq
    have hfin : (insert (0 : ℝ) (latticeEnclosingRadii 2 n)).Finite :=
      (finite_latticeEnclosingRadii_two n).insert 0
    let F : Finset ℝ := hfin.toFinset
    have hF_ne : F.Nonempty := ⟨0, hfin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
    have hbdd : BddAbove (insert (0 : ℝ) (latticeEnclosingRadii 2 n)) := hfin.bddAbove
    have hsSup_eq : sSup (insert (0 : ℝ) (latticeEnclosingRadii 2 n)) = F.max' hF_ne := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.insert_nonempty _ _) ?_
        intro x hx
        exact Finset.le_max' F x (hfin.mem_toFinset.mpr hx)
      · exact le_csSup hbdd (hfin.mem_toFinset.mp (Finset.max'_mem F hF_ne))
    have hmem : maxLatticeRadius 2 n ∈ insert (0 : ℝ) (latticeEnclosingRadii 2 n) := by
      change sSup (insert (0 : ℝ) (latticeEnclosingRadii 2 n)) ∈ _
      rw [hsSup_eq]
      exact hfin.mem_toFinset.mp (Finset.max'_mem F hF_ne)
    rw [heq] at hmem
    rcases hmem with h0 | ⟨c, hc, _⟩
    · linarith [lubor_pos (n := n) le_rfl]
    · exact ⟨c, hc⟩

/-- In `ℝ^2`, if `n` is non-MAC then `ρ_n < R_n`. -/
theorem maxLatticeRadius_two_lt_lubor_of_not_isMAC {n : ℕ} (hnot : ¬ IsMAC n) :
    maxLatticeRadius 2 n < lubor 2 n := by
  have hle : maxLatticeRadius 2 n ≤ lubor 2 n := by
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro r (rfl | ⟨c', hc', _⟩)
    · exact (lubor_pos le_rfl).le
    · exact le_csSup (enclosingRadii_bddAbove le_rfl) ⟨c', hc'⟩
  exact lt_of_le_of_ne hle (fun heq ↦ hnot ((isMAC_iff_maxLatticeRadius_eq_lubor n).mpr heq))

end Papers.arxiv_2609_16081

