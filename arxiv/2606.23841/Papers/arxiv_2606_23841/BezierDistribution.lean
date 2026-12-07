module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23841.BezierCurve
public import Papers.arxiv_2606_23841.IsotonicProjection

/-!
# Feasible and Monotone Bézier Control-Point Sets, Inverse Parameter Map, and Strictness

Formalization of the valid Bézier CDF parameter set $\mathcal{S}_n$, the monotone restriction
$\mathcal{C}_n = \mathcal{C}_{n, x} \times \mathcal{C}_{n, z}$, the unique inverse parameter map
$P_x^{-1}(u)$, the inner inclusion $\mathcal{C}_n \subseteq \mathcal{S}_n$, and the strictness
counterexample at degree $3$ from Sections 2 and 3.1 of Leiva, Medaglia, and Zuluaga
(`arXiv:2606.23841v1`).

## Main declarations

- `bezierValidSet`, `bezierMonotoneZ`, `bezierMonotoneSet`, `one_le_of_mem_bezierValidSet`,
  `lt_of_mem_bezierValidSet`, `strictMonoOn_bezierCoord_fst`, `monotoneOn_bezierCoord_snd`,
  `strictMonoOn_bezierCoord_snd`, `bezierCoord_fst_mem_Icc`, `bezierCoord_snd_mem_Icc`,
  `image_bezierCoord_fst_Icc`, `existsUnique_param_of_mem_bezierValidSet`.
- `bezierParamInv`, `bezierParamInv_mem_Icc`, `bezierCoord_bezierParamInv`,
  `bezierParamInv_bezierCoord`, `bezierParamInv_left`, `bezierParamInv_right`,
  `strictMonoOn_bezierParamInv`, `continuousOn_bezierParamInv`, `bezierParamInv_snd_mem_Icc`,
  `bezierCoord_snd_bezierParamInv`, `bezierParamInv_snd_bezierCoord`,
  `strictMonoOn_bezierParamInv_snd`, `continuousOn_bezierParamInv_snd`.
- `bezierMonotoneSet_subset_bezierValidSet`, `counterexampleX`, `counterexampleZ`,
  `deriv_bezierCoord_counterexampleZ`, `deriv_bezierCoord_counterexampleX`,
  `counterexample_mem_bezierValidSet_diff_bezierMonotoneSet`,
  `counterexample_unique_control_points`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Sections 2–3.1):
- Section 3.1 (`main.tex:234-264`, Lemma 1, Example 1):
  `bezierValidSet`, `bezierMonotoneZ`, `bezierMonotoneSet`, `bezierParamInv`,
  `bezierMonotoneSet_subset_bezierValidSet`, `counterexampleX`, `counterexampleZ`,
  `counterexample_mem_bezierValidSet_diff_bezierMonotoneSet`,
  `counterexample_unique_control_points`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Polynomial Set

/-! ### Feasible and monotone control-point sets, parameter inverse, and strictness -/

section FeasibleAndMonotoneSets

/-- The set $\mathcal{S}_n$ of control-point pairs
$(\mathbf{x}, \mathbf{z}) \in \mathbb{R}^{n+1} \times \mathbb{R}^{n+1}$ whose degree-$n$ Bézier
curve defines a valid cumulative distribution function on $[a, b]$. -/
@[expose]
def bezierValidSet (n : ℕ) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | p.1 0 = a ∧ p.1 (Fin.last n) = b ∧ p.2 0 = 0 ∧ p.2 (Fin.last n) = 1 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (bezierCoord n p.1) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (bezierCoord n p.2) t)}

/-- Definitional unfolding of `bezierValidSet`. -/
lemma bezierValidSet_def (n : ℕ) (a b : ℝ) :
    bezierValidSet n a b =
      {p | p.1 0 = a ∧ p.1 (Fin.last n) = b ∧ p.2 0 = 0 ∧ p.2 (Fin.last n) = 1 ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (bezierCoord n p.1) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (bezierCoord n p.2) t)} := rfl

@[simp, grind =]
theorem mem_bezierValidSet_iff {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ bezierValidSet n a b ↔
      p.1 0 = a ∧ p.1 (Fin.last n) = b ∧ p.2 0 = 0 ∧ p.2 (Fin.last n) = 1 ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (bezierCoord n p.1) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (bezierCoord n p.2) t) := Iff.rfl

/-- Ordered $z$-control-point set $\mathcal{C}_{n, z}$ on $[0, 1]$, defined as
`monotoneEndpointSet n 0 1`. -/
@[expose]
def bezierMonotoneZ (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  monotoneEndpointSet n 0 1

/-- Definitional unfolding of `bezierMonotoneZ`. -/
theorem bezierMonotoneZ_def (n : ℕ) :
    bezierMonotoneZ n = monotoneEndpointSet n 0 1 := rfl

@[simp, grind =]
theorem mem_bezierMonotoneZ_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ bezierMonotoneZ n ↔
      z 0 = 0 ∧ z (Fin.last n) = 1 ∧ ∀ i : Fin n, z i.castSucc ≤ z i.succ := by
  rw [bezierMonotoneZ_def, mem_monotoneEndpointSet_iff]

/-- Monotone control-point restriction
$\mathcal{C}_n = \mathcal{C}_{n, x} \times \mathcal{C}_{n, z}$ on support $[a, b]$. -/
@[expose]
def bezierMonotoneSet (n : ℕ) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
  monotoneEndpointSet n a b ×ˢ bezierMonotoneZ n

/-- Definitional unfolding of `bezierMonotoneSet`. -/
theorem bezierMonotoneSet_def (n : ℕ) (a b : ℝ) :
    bezierMonotoneSet n a b = monotoneEndpointSet n a b ×ˢ bezierMonotoneZ n := rfl

@[simp, grind =]
theorem mem_bezierMonotoneSet_iff {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ bezierMonotoneSet n a b ↔
      p.1 ∈ monotoneEndpointSet n a b ∧ p.2 ∈ bezierMonotoneZ n :=
  Iff.rfl

/-- Every valid Bézier CDF has degree $n \ge 1$. -/
theorem one_le_of_mem_bezierValidSet {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) : 1 ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : p.2 0 = 0 := hp.2.2.1
    have h1 : p.2 (Fin.last 0) = 1 := hp.2.2.2.1
    have heq : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
    linarith [heq ▸ h0]
  · omega

/-- For any $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, the first coordinate curve $P_x$ is
strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_bezierCoord_fst {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    StrictMonoOn (bezierCoord n p.1) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_bezierCoord.continuousOn ?_
  rw [interior_Icc]
  exact hp.2.2.2.2.1

/-- For any $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, the support endpoints satisfy $a < b$. -/
theorem lt_of_mem_bezierValidSet {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) : a < b := by
  have hlt := strictMonoOn_bezierCoord_fst hp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one
  rwa [bezierCoord_zero, bezierCoord_one, hp.1, hp.2.1] at hlt

/-- For any $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, the second coordinate curve $P_z$ is
monotone non-decreasing on $[0, 1]$. -/
theorem monotoneOn_bezierCoord_snd {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    MonotoneOn (bezierCoord n p.2) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_bezierCoord.continuousOn
    differentiable_bezierCoord.differentiableOn fun t ht ↦ ?_
  exact hp.2.2.2.2.2 t (interior_subset ht)

/-- For any $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, the second coordinate curve $P_z$ is
strictly increasing on $[0, 1]$, because it is a monotone polynomial satisfying $P_z(0) = 0$ and
$P_z(1) = 1$, so it cannot be constant on any nondegenerate subinterval. -/
theorem strictMonoOn_bezierCoord_snd {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    StrictMonoOn (bezierCoord n p.2) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hle := monotoneOn_bezierCoord_snd hp ht₁ ht₂ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hconst : Set.Icc t₁ t₂ ⊆
      {t : ℝ | (bezierPoly n p.2 - Polynomial.C (bezierCoord n p.2 t₁)).IsRoot t} := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
    have h1 : bezierCoord n p.2 t₁ ≤ bezierCoord n p.2 t :=
      monotoneOn_bezierCoord_snd hp ht₁ ht_Icc ht.1
    have h2 : bezierCoord n p.2 t ≤ bezierCoord n p.2 t₂ :=
      monotoneOn_bezierCoord_snd hp ht_Icc ht₂ ht.2
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_eq_zero]
    rw [← bezierCoord_def]
    linarith
  have hinf :
      {t : ℝ | (bezierPoly n p.2 - Polynomial.C (bezierCoord n p.2 t₁)).IsRoot t}.Infinite :=
    (Set.Icc_infinite hlt).mono hconst
  have hpoly : bezierPoly n p.2 - Polynomial.C (bezierCoord n p.2 t₁) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ hinf
  have h0 : bezierCoord n p.2 0 = bezierCoord n p.2 t₁ := by
    have := congrArg (Polynomial.eval 0) (sub_eq_zero.mp hpoly)
    simpa [bezierCoord_def] using this
  have h1 : bezierCoord n p.2 1 = bezierCoord n p.2 t₁ := by
    have := congrArg (Polynomial.eval 1) (sub_eq_zero.mp hpoly)
    simpa [bezierCoord_def] using this
  rw [bezierCoord_zero, hp.2.2.1] at h0
  rw [bezierCoord_one, hp.2.2.2.1] at h1
  linarith

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $t \in [0, 1]$, $P_x(t) \in [a, b]$. -/
theorem bezierCoord_fst_mem_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierCoord n p.1 t ∈ Set.Icc a b := by
  have hmono := (strictMonoOn_bezierCoord_fst hp).monotoneOn
  refine ⟨?_, ?_⟩
  · have h0 := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    rwa [bezierCoord_zero, hp.1] at h0
  · have h1 := hmono ht ⟨zero_le_one, le_rfl⟩ ht.2
    rwa [bezierCoord_one, hp.2.1] at h1

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $t \in [0, 1]$, $P_z(t) \in [0, 1]$. -/
theorem bezierCoord_snd_mem_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierCoord n p.2 t ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := monotoneOn_bezierCoord_snd hp
  refine ⟨?_, ?_⟩
  · have h0 := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    rwa [bezierCoord_zero, hp.2.2.1] at h0
  · have h1 := hmono ht ⟨zero_le_one, le_rfl⟩ ht.2
    rwa [bezierCoord_one, hp.2.2.2.1] at h1

private lemma image_bezierCoord_Icc_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ} {L U : ℝ}
    (hc0 : c 0 = L) (hc1 : c (Fin.last n) = U)
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1)) :
    bezierCoord n c '' Set.Icc 0 1 = Set.Icc L U := by
  have himg := continuous_bezierCoord.continuousOn.image_Icc_of_monotoneOn zero_le_one
    hmono.monotoneOn
  rwa [bezierCoord_zero, bezierCoord_one, hc0, hc1] at himg

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, the image of $[0, 1]$ under $P_x$ is
$[a, b]$. -/
theorem image_bezierCoord_fst_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    bezierCoord n p.1 '' Set.Icc 0 1 = Set.Icc a b :=
  image_bezierCoord_Icc_of_strictMonoOn hp.1 hp.2.1 (strictMonoOn_bezierCoord_fst hp)

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and every $u \in [a, b]$, there exists a
unique parameter $t \in [0, 1]$ with $P_x(t; n, \mathbf{x}) = u$. -/
theorem existsUnique_param_of_mem_bezierValidSet {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    ∀ u ∈ Set.Icc a b, ∃! t, t ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n p.1 t = u := by
  intro u hu
  rw [← image_bezierCoord_fst_Icc hp] at hu
  rcases hu with ⟨t, ht, rfl⟩
  refine ⟨t, ⟨ht, rfl⟩, fun s hs ↦ ?_⟩
  exact (strictMonoOn_bezierCoord_fst hp).injOn hs.1 ht hs.2

/-- Inverse parameter map $P_x^{-1}(u)$ defined as
$\inf \{t \in [0, 1] \mid u \le P_x(t; n, \mathbf{x})\}$. -/
@[expose]
noncomputable def bezierParamInv (n : ℕ) (x : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | u ≤ bezierCoord n x t}

/-- Definitional unfolding of `bezierParamInv`. -/
lemma bezierParamInv_def (n : ℕ) (x : Fin (n + 1) → ℝ) (u : ℝ) :
    bezierParamInv n x u = sInf {t ∈ Set.Icc (0 : ℝ) 1 | u ≤ bezierCoord n x t} := rfl

private lemma bezierParamInv_bezierCoord_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierParamInv n c (bezierCoord n c t) = t := by
  rw [bezierParamInv_def]
  have hset : {s ∈ Set.Icc (0 : ℝ) 1 | bezierCoord n c t ≤ bezierCoord n c s} =
      Set.Icc t 1 := by
    ext s
    simp only [Set.mem_Icc]
    refine ⟨fun hs ↦ ⟨?_, hs.1.2⟩, fun hs ↦ ⟨⟨ht.1.trans hs.1, hs.2⟩, ?_⟩⟩
    · by_contra hlt
      exact absurd (hmono hs.1 ht (lt_of_not_ge hlt)) (not_lt.mpr hs.2)
    · exact hmono.monotoneOn ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1
  rw [hset, csInf_Icc ht.2]

private lemma bezierParamInv_mem_Icc_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ} {L U : ℝ}
    (hc0 : c 0 = L) (hc1 : c (Fin.last n) = U)
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1))
    {u : ℝ} (hu : u ∈ Set.Icc L U) :
    bezierParamInv n c u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← image_bezierCoord_Icc_of_strictMonoOn hc0 hc1 hmono] at hu
  rcases hu with ⟨t, ht, rfl⟩
  rwa [bezierParamInv_bezierCoord_of_strictMonoOn hmono ht]

private lemma bezierCoord_bezierParamInv_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ} {L U : ℝ}
    (hc0 : c 0 = L) (hc1 : c (Fin.last n) = U)
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1))
    {u : ℝ} (hu : u ∈ Set.Icc L U) :
    bezierCoord n c (bezierParamInv n c u) = u := by
  rw [← image_bezierCoord_Icc_of_strictMonoOn hc0 hc1 hmono] at hu
  rcases hu with ⟨t, ht, rfl⟩
  rw [bezierParamInv_bezierCoord_of_strictMonoOn hmono ht]

private lemma strictMonoOn_bezierParamInv_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ} {L U : ℝ}
    (hc0 : c 0 = L) (hc1 : c (Fin.last n) = U)
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1)) :
    StrictMonoOn (bezierParamInv n c) (Set.Icc L U) := by
  intro u hu v hv huv
  by_contra hge
  have hle : bezierParamInv n c v ≤ bezierParamInv n c u := le_of_not_gt hge
  have hle' := hmono.monotoneOn
    (bezierParamInv_mem_Icc_of_strictMonoOn hc0 hc1 hmono hv)
    (bezierParamInv_mem_Icc_of_strictMonoOn hc0 hc1 hmono hu) hle
  rw [bezierCoord_bezierParamInv_of_strictMonoOn hc0 hc1 hmono hv,
    bezierCoord_bezierParamInv_of_strictMonoOn hc0 hc1 hmono hu] at hle'
  exact not_lt_of_ge hle' huv

private lemma continuousOn_bezierParamInv_of_strictMonoOn {n : ℕ} {c : Fin (n + 1) → ℝ} {L U : ℝ}
    (hc0 : c 0 = L) (hc1 : c (Fin.last n) = U)
    (hmono : StrictMonoOn (bezierCoord n c) (Set.Icc 0 1)) :
    ContinuousOn (bezierParamInv n c) (Set.Icc L U) := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨bezierCoord n c '' (s ∩ Set.Icc (0 : ℝ) 1), ?_, ?_⟩
  · exact ((isCompact_Icc.of_isClosed_subset (hs.inter isClosed_Icc)
      Set.inter_subset_right).image continuous_bezierCoord).isClosed
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨hu_s, hu_LU⟩ ↦
      ⟨⟨bezierParamInv n c u, ⟨hu_s, bezierParamInv_mem_Icc_of_strictMonoOn hc0 hc1 hmono hu_LU⟩,
        bezierCoord_bezierParamInv_of_strictMonoOn hc0 hc1 hmono hu_LU⟩, hu_LU⟩, ?_⟩
    rintro ⟨⟨t, ⟨ht_s, ht_Icc⟩, rfl⟩, hu_LU⟩
    rw [bezierParamInv_bezierCoord_of_strictMonoOn hmono ht_Icc]
    exact ⟨ht_s, hu_LU⟩

/-- Left inverse identity $P_x^{-1}(P_x(t)) = t$ for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$
and $t \in [0, 1]$. -/
theorem bezierParamInv_bezierCoord {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierParamInv n p.1 (bezierCoord n p.1 t) = t :=
  bezierParamInv_bezierCoord_of_strictMonoOn (strictMonoOn_bezierCoord_fst hp) ht

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $u \in [a, b]$,
`bezierParamInv n p.1 u ∈ [0, 1]`. -/
theorem bezierParamInv_mem_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    bezierParamInv n p.1 u ∈ Set.Icc (0 : ℝ) 1 :=
  bezierParamInv_mem_Icc_of_strictMonoOn hp.1 hp.2.1 (strictMonoOn_bezierCoord_fst hp) hu

/-- Right inverse identity $P_x(P_x^{-1}(u)) = u$ for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$
and $u \in [a, b]$. -/
theorem bezierCoord_bezierParamInv {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    bezierCoord n p.1 (bezierParamInv n p.1 u) = u :=
  bezierCoord_bezierParamInv_of_strictMonoOn hp.1 hp.2.1 (strictMonoOn_bezierCoord_fst hp) hu

/-- Left-endpoint evaluation $P_x^{-1}(x_0) = 0$ when $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$.
-/
@[simp]
theorem bezierParamInv_left {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    bezierParamInv n p.1 a = 0 := by
  have h := bezierParamInv_bezierCoord hp (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  rwa [bezierCoord_zero, hp.1] at h

/-- Right-endpoint evaluation $P_x^{-1}(x_n) = 1$ when
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
@[simp]
theorem bezierParamInv_right {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    bezierParamInv n p.1 b = 1 := by
  have h := bezierParamInv_bezierCoord hp (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  rwa [bezierCoord_one, hp.2.1] at h

/-- Strict monotonicity of `bezierParamInv n p.1` on $[a, b]$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem strictMonoOn_bezierParamInv {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    StrictMonoOn (bezierParamInv n p.1) (Set.Icc a b) :=
  strictMonoOn_bezierParamInv_of_strictMonoOn hp.1 hp.2.1 (strictMonoOn_bezierCoord_fst hp)

/-- Continuity of the inverse parameter map `bezierParamInv n p.1` on $[a, b]$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem continuousOn_bezierParamInv {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    ContinuousOn (bezierParamInv n p.1) (Set.Icc a b) :=
  continuousOn_bezierParamInv_of_strictMonoOn hp.1 hp.2.1 (strictMonoOn_bezierCoord_fst hp)

/-- Left inverse identity $P_z^{-1}(P_z(t)) = t$ for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$
and $t \in [0, 1]$. -/
theorem bezierParamInv_snd_bezierCoord {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierParamInv n p.2 (bezierCoord n p.2 t) = t :=
  bezierParamInv_bezierCoord_of_strictMonoOn (strictMonoOn_bezierCoord_snd hp) ht

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $q \in [0, 1]$,
`bezierParamInv n p.2 q ∈ [0, 1]`. -/
theorem bezierParamInv_snd_mem_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bezierParamInv n p.2 q ∈ Set.Icc (0 : ℝ) 1 :=
  bezierParamInv_mem_Icc_of_strictMonoOn hp.2.2.1 hp.2.2.2.1 (strictMonoOn_bezierCoord_snd hp) hq

/-- Right inverse identity $P_z(P_z^{-1}(q)) = q$ for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$
and $q \in [0, 1]$. -/
theorem bezierCoord_snd_bezierParamInv {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bezierCoord n p.2 (bezierParamInv n p.2 q) = q :=
  bezierCoord_bezierParamInv_of_strictMonoOn hp.2.2.1 hp.2.2.2.1
    (strictMonoOn_bezierCoord_snd hp) hq

/-- Strict monotonicity of `bezierParamInv n p.2` on $[0, 1]$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem strictMonoOn_bezierParamInv_snd {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    StrictMonoOn (bezierParamInv n p.2) (Set.Icc 0 1) :=
  strictMonoOn_bezierParamInv_of_strictMonoOn hp.2.2.1 hp.2.2.2.1 (strictMonoOn_bezierCoord_snd hp)

/-- Continuity of the inverse parameter map `bezierParamInv n p.2` on $[0, 1]$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem continuousOn_bezierParamInv_snd {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    ContinuousOn (bezierParamInv n p.2) (Set.Icc 0 1) :=
  continuousOn_bezierParamInv_of_strictMonoOn hp.2.2.1 hp.2.2.2.1 (strictMonoOn_bezierCoord_snd hp)

/-- Every ordered control-point pair in $\mathcal{C}_n$ defines a valid Bézier CDF in
$\mathcal{S}_n$ whenever $a < b$. -/
theorem bezierMonotoneSet_subset_bezierValidSet {n : ℕ} {a b : ℝ} (hab : a < b) :
    bezierMonotoneSet n a b ⊆ bezierValidSet n a b := by
  rintro ⟨x, z⟩ hp
  rw [mem_bezierMonotoneSet_iff, mem_monotoneEndpointSet_iff,
    mem_bezierMonotoneZ_iff] at hp
  rcases hp with ⟨hx, hz⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : z 0 = 0 := hz.1
    have h1 : z (Fin.last 0) = 1 := hz.2.1
    have heq : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
    linarith [heq ▸ h0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    refine ⟨hx.1, hx.2.1, hz.1, hz.2.1, ?_, ?_⟩
    · intro t ht
      rw [deriv_bezierCoord]
      have hsum_pos : 0 < ∑ i : Fin n, controlDiff x i := by
        rw [sum_controlDiff, hx.1, hx.2.1]
        exact sub_pos.mpr hab
      obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, 0 < controlDiff x j := by
        by_contra! hall
        have hle : ∑ i : Fin n, controlDiff x i ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ hall i (Finset.mem_univ i)
        linarith
      have hterm_pos : 0 < (bernsteinPolynomial ℝ (n - 1) j).eval t * controlDiff x j :=
        mul_pos (Polynomial.bernsteinPolynomial_eval_pos (by omega : (j : ℕ) ≤ n - 1) ht.1 ht.2) hj
      have hsum_ge : (bernsteinPolynomial ℝ (n - 1) j).eval t * controlDiff x j ≤
          ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval t * controlDiff x i :=
        Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (Polynomial.bernsteinPolynomial_eval_nonneg ht.1.le ht.2.le)
            (sub_nonneg.mpr (hx.2.2 i)))
          (Finset.mem_univ j)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      exact mul_pos hn_pos (lt_of_lt_of_le hterm_pos hsum_ge)
    · intro t ht
      rw [deriv_bezierCoord]
      exact mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Polynomial.bernsteinPolynomial_eval_nonneg ht.1 ht.2)
          (sub_nonneg.mpr (hz.2.2 i)))

/-- Degree-$3$ $x$-control coordinates $(0, 3/5, 2/5, 1)$ witnessing $\mathcal{C}_3 \subsetneq
\mathcal{S}_3$. -/
@[expose]
noncomputable def counterexampleX : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, (3 / 5 : ℝ), (2 / 5 : ℝ), 1]

/-- Degree-$3$ $z$-control coordinates $(0, 1, 0, 1)$ witnessing $\mathcal{C}_3 \subsetneq
\mathcal{S}_3$. -/
@[expose]
noncomputable def counterexampleZ : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 1, 0, 1]

/-- Closed-form derivative $P_z'(t; 3, \mathbf{z}) = 3(2t - 1)^2$ for `counterexampleZ`. -/
theorem deriv_bezierCoord_counterexampleZ (t : ℝ) :
    deriv (bezierCoord 3 counterexampleZ) t = 3 * (2 * t - 1) ^ 2 := by
  rw [deriv_bezierCoord, Fin.sum_univ_three]
  simp only [counterexampleZ, controlDiff_apply, bernsteinPolynomial,
    Fin.val_zero, Fin.val_one, Fin.val_two, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one,
    eval_X, WithLp.ofLp_toLp]
  norm_num [Nat.choose]
  ring

/-- Closed-form derivative
$P_x'(t; 3, \mathbf{x}) = 3(\frac{8}{5} t^2 - \frac{8}{5} t + \frac{3}{5})$ for `counterexampleX`.
-/
theorem deriv_bezierCoord_counterexampleX (t : ℝ) :
    deriv (bezierCoord 3 counterexampleX) t =
      3 * ((8 / 5 : ℝ) * t ^ 2 - (8 / 5 : ℝ) * t + (3 / 5 : ℝ)) := by
  rw [deriv_bezierCoord, Fin.sum_univ_three]
  simp only [counterexampleX, controlDiff_apply, bernsteinPolynomial,
    Fin.val_zero, Fin.val_one, Fin.val_two, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one,
    eval_X, WithLp.ofLp_toLp]
  norm_num [Nat.choose]
  ring

/-- The degree-$3$ control-point pair `(counterexampleX, counterexampleZ)` lies in
`bezierValidSet 3 0 1 \ bezierMonotoneSet 3 0 1`, showing $\mathcal{C}_3 \subsetneq \mathcal{S}_3$.
-/
theorem counterexample_mem_bezierValidSet_diff_bezierMonotoneSet :
    (counterexampleX, counterexampleZ) ∈ bezierValidSet 3 0 1 \ bezierMonotoneSet 3 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_bezierValidSet_iff]
    refine ⟨by simp [counterexampleX], by simp [counterexampleX, Fin.last],
      by simp [counterexampleZ], by simp [counterexampleZ, Fin.last], ?_, ?_⟩
    · intro t _
      rw [deriv_bezierCoord_counterexampleX]
      have hpos : 0 < (8 / 5 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 5 := by positivity
      linarith [show (8 / 5 : ℝ) * t ^ 2 - (8 / 5 : ℝ) * t + (3 / 5 : ℝ) =
        (8 / 5 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 5 by ring]
    · intro t _
      rw [deriv_bezierCoord_counterexampleZ]
      positivity
  · intro hmem
    rw [mem_bezierMonotoneSet_iff, mem_monotoneEndpointSet_iff] at hmem
    have hx := hmem.1.2.2 1
    have h1 : (counterexampleX : Fin 4 → ℝ) ((1 : Fin 3).castSucc) = 3 / 5 := rfl
    have h2 : (counterexampleX : Fin 4 → ℝ) ((1 : Fin 3).succ) = 2 / 5 := rfl
    linarith

/-- Uniqueness of the degree-$3$ control points generating the curve of
`(counterexampleX, counterexampleZ)` on $[0, 1]$. -/
theorem counterexample_unique_control_points {x z : EuclideanSpace ℝ (Fin 4)} :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      bezierCurve 3 x z t = bezierCurve 3 counterexampleX counterexampleZ t) ↔
      (x, z) = (counterexampleX, counterexampleZ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro _ _; rfl⟩
  have hx : (x : Fin 4 → ℝ) = (counterexampleX : Fin 4 → ℝ) :=
    bezierCoord_eq_on_Icc_iff.mp fun t ht ↦ congrArg Prod.fst (h t ht)
  have hz : (z : Fin 4 → ℝ) = (counterexampleZ : Fin 4 → ℝ) :=
    bezierCoord_eq_on_Icc_iff.mp fun t ht ↦ congrArg Prod.snd (h t ht)
  ext i
  · exact congrFun hx i
  · exact congrFun hz i

end FeasibleAndMonotoneSets

end Papers.arxiv_2606_23841
