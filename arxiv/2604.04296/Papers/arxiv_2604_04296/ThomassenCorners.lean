module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
public import Papers.arxiv_2604_04296.Basic
public import Papers.arxiv_2604_04296.ThomassenPL

/-!
# Corner Orientations and One-Sided PL Velocities

Formalization of the algebraic corner-orientation and one-sided PL velocity geometry used in
Claim 1 and Claim 2 of Martin Klazar's *"Thomassen's proof and Filippov's proof of the Weak Jordan
Theorem"* (`arXiv:2604.04296v4`, Section 2, lines 623–721), under standard Lean axioms:

- 2D cross product `det2` (bridged to `TauCeti.cross2` via `det2_eq_cross2`), quarter-turn `rot90`,
  and algebraic angular-sector predicates `OnLeftAtVertex` and `OnRightAtVertex` with 3-ray
  cyclic-order transfer lemmas `onLeftAtVertex_of_onRightAtVertex` and
  `onRightAtVertex_of_onLeftAtVertex`.
- One-sided PL velocity predicates `IsRightVel`, `IsLeftVel`, and circuit direction predicate
  `IsCircuitDirsAt` (subdivision-independent, compatible with `concat`, `reparam`, and
  `reverseCurve`).

## Main declarations

- `Papers.arxiv_2604_04296.det2`, `Papers.arxiv_2604_04296.det2_eq_cross2`,
  `Papers.arxiv_2604_04296.rot90`
- `Papers.arxiv_2604_04296.OnLeftAtVertex`, `Papers.arxiv_2604_04296.OnRightAtVertex`
- `Papers.arxiv_2604_04296.onLeftAtVertex_of_onRightAtVertex`,
  `Papers.arxiv_2604_04296.onRightAtVertex_of_onLeftAtVertex`
- `Papers.arxiv_2604_04296.IsRightVel`, `Papers.arxiv_2604_04296.IsLeftVel`,
  `Papers.arxiv_2604_04296.IsCircuitDirsAt`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, lines 623–721):
  incoming/outgoing edge directions, left/right corner angular sectors, and reparametrization,
  concatenation, and reversal identities.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Set

/-! ### 2D Determinant, Quarter-Turn, and Vertex Angular Sectors -/

/-- Two-dimensional determinant (oriented cross product) of two vectors in `Plane`. -/
def det2 (u v : Plane) : ℝ :=
  coordX u * coordY v - coordY u * coordX v

/-- Definitional expansion of `det2`. -/
theorem det2_def (u v : Plane) :
    det2 u v = coordX u * coordY v - coordY u * coordX v := by rfl

/-- Counterclockwise 90-degree rotation in `Plane`. -/
def rot90 (v : Plane) : Plane :=
  planePt (-coordY v) (coordX v)

/-- Definitional expansion of `rot90`. -/
theorem rot90_def (v : Plane) :
    rot90 v = planePt (-coordY v) (coordX v) := by rfl

@[simp]
theorem coordX_rot90 (v : Plane) : coordX (rot90 v) = -coordY v := by
  rw [rot90_def, coordX_planePt]

@[simp]
theorem coordY_rot90 (v : Plane) : coordY (rot90 v) = coordX v := by
  rw [rot90_def, coordY_planePt]

@[simp]
theorem rot90_zero : rot90 0 = 0 := by apply plane_ext <;> simp [rot90_def]

@[simp]
theorem rot90_add (u v : Plane) : rot90 (u + v) = rot90 u + rot90 v := by
  apply plane_ext <;> simp [rot90_def]; ring

@[simp]
theorem rot90_sub (u v : Plane) : rot90 (u - v) = rot90 u - rot90 v := by
  apply plane_ext <;> simp [rot90_def]; ring

@[simp]
theorem rot90_neg (v : Plane) : rot90 (-v) = -rot90 v := by apply plane_ext <;> simp [rot90_def]

@[simp]
theorem rot90_smul (c : ℝ) (v : Plane) : rot90 (c • v) = c • rot90 v := by
  apply plane_ext <;> simp [rot90_def]

@[simp]
theorem rot90_rot90 (v : Plane) : rot90 (rot90 v) = -v := by apply plane_ext <;> simp [rot90_def]

@[simp]
theorem det2_self (u : Plane) : det2 u u = 0 := by rw [det2_def]; ring

@[simp]
theorem det2_zero_left (v : Plane) : det2 0 v = 0 := by rw [det2_def]; simp

@[simp]
theorem det2_zero_right (u : Plane) : det2 u 0 = 0 := by rw [det2_def]; simp

@[simp]
theorem det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  rw [det2_def, det2_def]; simp; ring

@[simp]
theorem det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  rw [det2_def, det2_def]; simp; ring

@[simp]
theorem det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  rw [det2_def, det2_def]; simp; ring

@[simp]
theorem det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  rw [det2_def, det2_def]; simp; ring

@[simp]
theorem det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  rw [det2_def, det2_def, det2_def]; simp; ring

@[simp]
theorem det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  rw [det2_def, det2_def, det2_def]; simp; ring

@[simp]
theorem det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  rw [det2_def, det2_def, det2_def]; simp; ring

@[simp]
theorem det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  rw [det2_def, det2_def, det2_def]; simp; ring

theorem det2_antisymm (u v : Plane) : det2 u v = -det2 v u := by rw [det2_def, det2_def]; ring

/-- Bridge relating `det2` on `Plane` to `TauCeti.cross2` on `ℂ` via `planeHomeoComplex`. -/
theorem det2_eq_cross2 (u v : Plane) :
    det2 u v = TauCeti.cross2 (planeHomeoComplex u) (planeHomeoComplex v) := by
  rw [det2_def, TauCeti.cross2_apply, planeHomeoComplex_apply_re, planeHomeoComplex_apply_re,
    planeHomeoComplex_apply_im, planeHomeoComplex_apply_im]

theorem det2_rot90_right (u v : Plane) :
    det2 u (rot90 v) = coordX u * coordX v + coordY u * coordY v := by
  rw [det2_def, coordX_rot90, coordY_rot90]; ring

theorem det2_self_rot90 (v : Plane) :
    det2 v (rot90 v) = coordX v ^ 2 + coordY v ^ 2 := by
  rw [det2_rot90_right]; ring

theorem norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = coordX v ^ 2 + coordY v ^ 2 := by
  rw [← dist_zero_right v, dist_plane_eq]
  simp only [coordX_zero, coordY_zero, sub_zero]
  exact Real.sq_sqrt (by positivity)

private lemma norm_rot90 (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  have h1 : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane, coordX_rot90, coordY_rot90]; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

theorem det2_smul_eq (u v w : Plane) :
    det2 u v • w = det2 w v • u + det2 u w • v := by
  apply plane_ext <;>
    simp only [coordX_smul, coordX_add, coordY_smul, coordY_add, det2_def] <;> ring

theorem det2_eq_zero_iff {v w : Plane} (hv : v ≠ 0) :
    det2 v w = 0 ↔ ∃ t : ℝ, w = t • v := by
  constructor
  · intro h
    have hnorm : coordX v ^ 2 + coordY v ^ 2 ≠ 0 := by
      rw [← norm_sq_plane]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    refine ⟨(coordX v * coordX w + coordY v * coordY w) / (coordX v ^ 2 + coordY v ^ 2), ?_⟩
    rw [det2_def] at h
    apply plane_ext
    · simp only [coordX_smul]; field_simp [hnorm]; linear_combination -coordY v * h
    · simp only [coordY_smul]; field_simp [hnorm]; linear_combination coordX v * h
  · rintro ⟨t, rfl⟩; simp

/-- Algebraic characterization of a vector `w` pointing strictly into the left angular sector of
a corner with incoming velocity `v_in` and outgoing velocity `v_out`. -/
def OnLeftAtVertex (v_in v_out w : Plane) : Prop :=
  (0 < det2 v_in v_out ∧ 0 < det2 v_in w ∧ 0 < det2 v_out w) ∨
    (det2 v_in v_out < 0 ∧ (0 < det2 v_in w ∨ 0 < det2 v_out w)) ∨
    (det2 v_in v_out = 0 ∧ 0 < det2 v_out w)

/-- Definitional expansion of `OnLeftAtVertex`. -/
theorem onLeftAtVertex_def (v_in v_out w : Plane) :
    OnLeftAtVertex v_in v_out w =
      ((0 < det2 v_in v_out ∧ 0 < det2 v_in w ∧ 0 < det2 v_out w) ∨
        (det2 v_in v_out < 0 ∧ (0 < det2 v_in w ∨ 0 < det2 v_out w)) ∨
        (det2 v_in v_out = 0 ∧ 0 < det2 v_out w)) := by rfl

/-- Algebraic characterization of a vector `w` pointing strictly into the right angular sector of
a corner with incoming velocity `v_in` and outgoing velocity `v_out`. -/
def OnRightAtVertex (v_in v_out w : Plane) : Prop :=
  OnLeftAtVertex (-v_out) (-v_in) w

/-- Definitional expansion of `OnRightAtVertex`. -/
theorem onRightAtVertex_def (v_in v_out w : Plane) :
    OnRightAtVertex v_in v_out w = OnLeftAtVertex (-v_out) (-v_in) w := by rfl

@[simp]
theorem onLeftAtVertex_reverse_iff (v_in v_out w : Plane) :
    OnLeftAtVertex (-v_out) (-v_in) w ↔ OnRightAtVertex v_in v_out w := by
  rw [onRightAtVertex_def]

@[simp]
theorem onRightAtVertex_reverse_iff (v_in v_out w : Plane) :
    OnRightAtVertex (-v_out) (-v_in) w ↔ OnLeftAtVertex v_in v_out w := by
  rw [onRightAtVertex_def, neg_neg, neg_neg]

@[simp]
theorem onLeftAtVertex_self (v w : Plane) :
    OnLeftAtVertex v v w ↔ 0 < det2 v w := by
  simp [onLeftAtVertex_def]

@[simp]
theorem onRightAtVertex_self (v w : Plane) :
    OnRightAtVertex v v w ↔ det2 v w < 0 := by
  simp [onRightAtVertex_def]

private lemma onRightAtVertex_expand (v_in v_out w : Plane) :
    OnRightAtVertex v_in v_out w ↔
      (0 < det2 v_in v_out ∧ (det2 v_out w < 0 ∨ det2 v_in w < 0)) ∨
        (det2 v_in v_out < 0 ∧ det2 v_out w < 0 ∧ det2 v_in w < 0) ∨
        (det2 v_in v_out = 0 ∧ det2 v_in w < 0) := by
  rw [onRightAtVertex_def, onLeftAtVertex_def]
  have hdet : det2 (-v_out) (-v_in) = -det2 v_in v_out := by
    rw [det2_neg_left, det2_neg_right, neg_neg, det2_antisymm]
  rw [hdet, det2_neg_left, det2_neg_left]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inl ⟨by linarith, Or.inr (by linarith)⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by linarith, Or.inl (by linarith)⟩)
    · exact Or.inr (Or.inl ⟨by linarith, Or.inr (by linarith)⟩)
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem onLeftAtVertex_smul_iff {v_in v_out w : Plane} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    OnLeftAtVertex (a • v_in) (b • v_out) (c • w) ↔ OnLeftAtVertex v_in v_out w := by
  rw [onLeftAtVertex_def, onLeftAtVertex_def]
  have hab : 0 < a * b := mul_pos ha hb
  have hac : 0 < a * c := mul_pos ha hc
  have hbc : 0 < b * c := mul_pos hb hc
  have h1 : det2 (a • v_in) (b • v_out) = (a * b) * det2 v_in v_out := by simp; ring
  have h2 : det2 (a • v_in) (c • w) = (a * c) * det2 v_in w := by simp; ring
  have h3 : det2 (b • v_out) (c • w) = (b * c) * det2 v_out w := by simp; ring
  have hneg : (a * b) * det2 v_in v_out < 0 ↔ det2 v_in v_out < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [h1, h2, h3, mul_pos_iff_of_pos_left hab, hneg,
    mul_eq_zero, or_iff_right hab.ne', mul_pos_iff_of_pos_left hac, mul_pos_iff_of_pos_left hbc]

theorem onRightAtVertex_smul_iff {v_in v_out w : Plane} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    OnRightAtVertex (a • v_in) (b • v_out) (c • w) ↔ OnRightAtVertex v_in v_out w := by
  rw [onRightAtVertex_def, onRightAtVertex_def, ← smul_neg, ← smul_neg]
  exact onLeftAtVertex_smul_iff hb ha hc

theorem exists_pos_smul_of_det2_zero {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdet : det2 u v = 0) (hnb : ¬ ∃ t > (0 : ℝ), v = (-t) • u) :
    ∃ t > (0 : ℝ), v = t • u := by
  obtain ⟨t, rfl⟩ := (det2_eq_zero_iff hu).mp hdet
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact absurd ⟨-t, neg_pos.mpr ht, by simp⟩ hnb
  · exact absurd (zero_smul ℝ u) hv
  · exact ⟨t, ht, rfl⟩

/-- `OnLeftAtVertex` and `OnRightAtVertex` are mutually exclusive when `v_in` and `v_out` do not
backtrack onto each other. -/
theorem not_onLeftAtVertex_and_onRightAtVertex {v_in v_out w : Plane}
    (h_in : v_in ≠ 0) (h_out : v_out ≠ 0)
    (h_no_back : ¬ ∃ t > (0 : ℝ), v_out = (-t) • v_in) :
    ¬ (OnLeftAtVertex v_in v_out w ∧ OnRightAtVertex v_in v_out w) := by
  rintro ⟨hL, hR⟩
  rw [onLeftAtVertex_def] at hL
  rw [onRightAtVertex_expand] at hR
  rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hR with ⟨r1, r2⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2⟩
  · rcases r2 with r2 | r2 <;> linarith
  · linarith
  · linarith
  · linarith
  · rcases h2 with h2 | h2 <;> linarith
  · linarith
  · linarith
  · linarith
  · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h1 h_no_back
    rw [det2_smul_left] at h2
    nlinarith

/-- Any nonzero vector `w` not lying on the incoming ray $\mathbb{R}_{>0}(-v_{\mathrm{in}})$ or
the outgoing ray $\mathbb{R}_{>0} v_{\mathrm{out}}$ lies strictly on either the left or right side
of the corner `(v_in, v_out)`. -/
theorem onLeftAtVertex_or_onRightAtVertex {v_in v_out w : Plane}
    (h_in : v_in ≠ 0) (h_out : v_out ≠ 0) (hw : w ≠ 0)
    (h_no_back : ¬ ∃ t > (0 : ℝ), v_out = (-t) • v_in)
    (h_not_in : ¬ ∃ t > (0 : ℝ), w = (-t) • v_in)
    (h_not_out : ¬ ∃ t > (0 : ℝ), w = t • v_out) :
    OnLeftAtVertex v_in v_out w ∨ OnRightAtVertex v_in v_out w := by
  rw [onLeftAtVertex_def, onRightAtVertex_expand]
  rcases lt_trichotomy (det2 v_in v_out) 0 with h | h | h
  · rcases lt_trichotomy (det2 v_in w) 0 with h1 | h1 | h1
    · rcases lt_trichotomy (det2 v_out w) 0 with h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨h, h2, h1⟩))
      · exfalso
        obtain ⟨t, rfl⟩ := (det2_eq_zero_iff h_out).mp h2
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [det2_smul_right] at h1; nlinarith
        · exact hw (zero_smul ℝ v_out)
        · exact h_not_out ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inr (Or.inl ⟨h, Or.inr h2⟩))
    · obtain ⟨t, rfl⟩ := (det2_eq_zero_iff h_in).mp h1
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact absurd ⟨-t, neg_pos.mpr ht, by simp⟩ h_not_in
      · exact absurd (zero_smul ℝ v_in) hw
      · exact Or.inl (Or.inr (Or.inl ⟨h, Or.inr (by
          rw [det2_smul_right, det2_antisymm]; nlinarith)⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨h, Or.inl h1⟩))
  · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h h_no_back
    rcases lt_trichotomy (det2 v_in w) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
    · exfalso
      obtain ⟨s, rfl⟩ := (det2_eq_zero_iff h_in).mp h1
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact h_not_in ⟨-s, neg_pos.mpr hs, by simp⟩
      · exact hw (zero_smul ℝ v_in)
      · exact h_not_out ⟨s / t, div_pos hs ht, by rw [smul_smul, div_mul_cancel₀ _ ht.ne']⟩
    · exact Or.inl (Or.inr (Or.inr ⟨h, by rw [det2_smul_left]; exact mul_pos ht h1⟩))
  · rcases lt_trichotomy (det2 v_in w) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inl ⟨h, Or.inr h1⟩)
    · obtain ⟨t, rfl⟩ := (det2_eq_zero_iff h_in).mp h1
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact absurd ⟨-t, neg_pos.mpr ht, by simp⟩ h_not_in
      · exact absurd (zero_smul ℝ v_in) hw
      · exact Or.inr (Or.inl ⟨h, Or.inl (by rw [det2_smul_right, det2_antisymm]; nlinarith)⟩)
    · rcases lt_trichotomy (det2 v_out w) 0 with h2 | h2 | h2
      · exact Or.inr (Or.inl ⟨h, Or.inl h2⟩)
      · exfalso
        obtain ⟨t, rfl⟩ := (det2_eq_zero_iff h_out).mp h2
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [det2_smul_right] at h1; nlinarith
        · exact hw (zero_smul ℝ v_out)
        · exact h_not_out ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inl ⟨h, h1, h2⟩)

/-- Three-ray cyclic-order transfer: if `w` lies on the right of `(v_in, v_out)`, then `v_out`
lies on the left of `(v_in, w)`. -/
theorem onLeftAtVertex_of_onRightAtVertex {v_in v_out w : Plane}
    (h_in : v_in ≠ 0) (h_out : v_out ≠ 0) (hw : w ≠ 0)
    (h_no_back₁ : ¬ ∃ t > (0 : ℝ), v_out = (-t) • v_in)
    (h_no_back₂ : ¬ ∃ t > (0 : ℝ), w = (-t) • v_in)
    (hR : OnRightAtVertex v_in v_out w) :
    OnLeftAtVertex v_in w v_out := by
  rw [onRightAtVertex_expand] at hR
  rw [onLeftAtVertex_def]
  rcases lt_trichotomy (det2 v_in w) 0 with hiw | hiw | hiw
  · refine Or.inr (Or.inl ⟨hiw, ?_⟩)
    rcases hR with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (by rw [det2_antisymm]; linarith)
    · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h1 h_no_back₁
      exact Or.inr (by rw [det2_antisymm, det2_smul_left]; nlinarith)
  · refine Or.inr (Or.inr ⟨hiw, ?_⟩)
    obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in hw hiw h_no_back₂
    rcases hR with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2⟩
    · rw [det2_smul_left]; exact mul_pos ht h1
    · linarith
    · linarith
  · rcases hR with ⟨h1, h2 | h2⟩ | ⟨_, _, h3⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨hiw, h1, by rw [det2_antisymm]; linarith⟩
    · linarith
    · linarith
    · linarith

/-- Three-ray cyclic-order transfer: if `w` lies on the left of `(v_in, v_out)`, then `v_out`
lies on the right of `(v_in, w)`. -/
theorem onRightAtVertex_of_onLeftAtVertex {v_in v_out w : Plane}
    (h_in : v_in ≠ 0) (h_out : v_out ≠ 0)
    (h_no_back₁ : ¬ ∃ t > (0 : ℝ), v_out = (-t) • v_in)
    (hL : OnLeftAtVertex v_in v_out w) :
    OnRightAtVertex v_in w v_out := by
  rw [onLeftAtVertex_def] at hL
  rw [onRightAtVertex_expand]
  rcases lt_trichotomy (det2 v_in w) 0 with hiw | hiw | hiw
  · rcases hL with ⟨_, h2, _⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
    · exact Or.inr (Or.inl ⟨hiw, by rw [det2_antisymm]; linarith, h1⟩)
    · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h1 h_no_back₁
      rw [det2_smul_left] at h2
      nlinarith
  · refine Or.inr (Or.inr ⟨hiw, ?_⟩)
    rcases hL with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · linarith
    · exact h1
    · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h1 h_no_back₁
      rw [det2_smul_left] at h2
      nlinarith
  · refine Or.inl ⟨hiw, ?_⟩
    rcases hL with ⟨_, _, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (by rw [det2_antisymm]; linarith)
    · exact Or.inr h1
    · obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_zero h_in h_out h1 h_no_back₁
      exact Or.inl (by rw [det2_antisymm, det2_smul_left]; nlinarith)

/-! ### One-Sided PL Velocities and Circuit Directions -/

/-- Right-hand linear velocity `v ≠ 0` of a curve `f` at `t` inside `[·, b]`. -/
def IsRightVel (f : ℝ → Plane) (b t : ℝ) (v : Plane) : Prop :=
  v ≠ 0 ∧ ∃ ε > 0, t + ε ≤ b ∧ ∀ s ∈ Icc t (t + ε), f s = f t + (s - t) • v

/-- Definitional expansion of `IsRightVel`. -/
theorem isRightVel_def (f : ℝ → Plane) (b t : ℝ) (v : Plane) :
    IsRightVel f b t v =
      (v ≠ 0 ∧ ∃ ε > 0, t + ε ≤ b ∧ ∀ s ∈ Icc t (t + ε), f s = f t + (s - t) • v) := by rfl

/-- Left-hand linear velocity `v ≠ 0` of a curve `f` at `t` inside `[a, ·]`. -/
def IsLeftVel (f : ℝ → Plane) (a t : ℝ) (v : Plane) : Prop :=
  v ≠ 0 ∧ ∃ ε > 0, a ≤ t - ε ∧ ∀ s ∈ Icc (t - ε) t, f s = f t + (s - t) • v

/-- Definitional expansion of `IsLeftVel`. -/
theorem isLeftVel_def (f : ℝ → Plane) (a t : ℝ) (v : Plane) :
    IsLeftVel f a t v =
      (v ≠ 0 ∧ ∃ ε > 0, a ≤ t - ε ∧ ∀ s ∈ Icc (t - ε) t, f s = f t + (s - t) • v) := by rfl

/-- Incoming and outgoing velocities `(v_in, v_out)` of a PL circuit `f` on `[a, b]` at parameter
`t ∈ [a, b)`. At the seam `t = a`, incoming velocity is taken at `b`. -/
def IsCircuitDirsAt (f : ℝ → Plane) (a b t : ℝ) (v_in v_out : Plane) : Prop :=
  t ∈ Ico a b ∧ IsRightVel f b t v_out ∧
    (if t = a then IsLeftVel f a b v_in else IsLeftVel f a t v_in)

/-- Definitional expansion of `IsCircuitDirsAt`. -/
theorem isCircuitDirsAt_def (f : ℝ → Plane) (a b t : ℝ) (v_in v_out : Plane) :
    IsCircuitDirsAt f a b t v_in v_out =
      (t ∈ Ico a b ∧ IsRightVel f b t v_out ∧
        (if t = a then IsLeftVel f a b v_in else IsLeftVel f a t v_in)) := by rfl

theorem IsRightVel.unique {f : ℝ → Plane} {b t : ℝ} {v₁ v₂ : Plane}
    (h₁ : IsRightVel f b t v₁) (h₂ : IsRightVel f b t v₂) : v₁ = v₂ := by
  obtain ⟨_, ε₁, hε₁, _, hf₁⟩ := h₁
  obtain ⟨_, ε₂, hε₂, _, hf₂⟩ := h₂
  set δ : ℝ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  have h1 := hf₁ (t + δ) ⟨by linarith, by linarith [min_le_left ε₁ ε₂]⟩
  have h2 := hf₂ (t + δ) ⟨by linarith, by linarith [min_le_right ε₁ ε₂]⟩
  have heq : δ • v₁ = δ • v₂ := by
    have h := add_left_cancel (h1.symm.trans h2)
    simpa [add_sub_cancel_left] using h
  exact smul_right_injective Plane hδ.ne' heq

theorem IsLeftVel.unique {f : ℝ → Plane} {a t : ℝ} {v₁ v₂ : Plane}
    (h₁ : IsLeftVel f a t v₁) (h₂ : IsLeftVel f a t v₂) : v₁ = v₂ := by
  obtain ⟨_, ε₁, hε₁, _, hf₁⟩ := h₁
  obtain ⟨_, ε₂, hε₂, _, hf₂⟩ := h₂
  set δ : ℝ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  have h1 := hf₁ (t - δ) ⟨by linarith [min_le_left ε₁ ε₂], by linarith⟩
  have h2 := hf₂ (t - δ) ⟨by linarith [min_le_right ε₁ ε₂], by linarith⟩
  have heq : (-δ) • v₁ = (-δ) • v₂ := by
    have h := add_left_cancel (h1.symm.trans h2)
    simpa [sub_sub_cancel_left] using h
  exact smul_right_injective Plane (neg_ne_zero.mpr hδ.ne') heq

theorem IsCircuitDirsAt.unique {f : ℝ → Plane} {a b t : ℝ} {v_in₁ v_out₁ v_in₂ v_out₂ : Plane}
    (h₁ : IsCircuitDirsAt f a b t v_in₁ v_out₁) (h₂ : IsCircuitDirsAt f a b t v_in₂ v_out₂) :
    v_in₁ = v_in₂ ∧ v_out₁ = v_out₂ := by
  refine ⟨?_, h₁.2.1.unique h₂.2.1⟩
  by_cases hta : t = a
  · exact (by simpa [hta] using h₁.2.2 : IsLeftVel f a b v_in₁).unique
      (by simpa [hta] using h₂.2.2 : IsLeftVel f a b v_in₂)
  · exact (by simpa [hta] using h₁.2.2 : IsLeftVel f a t v_in₁).unique
      (by simpa [hta] using h₂.2.2 : IsLeftVel f a t v_in₂)

theorem IsPLSubdiv.exists_isRightVel {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ v, IsRightVel f b t v := by
  obtain ⟨i, hi, -⟩ := hp.1.isIntervalSubdivision.existsUnique_mem_Ico ht
  obtain ⟨u, v, hv, hft⟩ := hp.2 i
  refine ⟨v, hv, p i.succ - t, sub_pos.mpr hi.2, ?_, fun s hs ↦ ?_⟩
  · have := (hp.1.isIntervalSubdivision.mem_Icc i.succ).2; linarith
  · have hs' : s ∈ Icc (p i.castSucc) (p i.succ) := ⟨hi.1.trans hs.1, by linarith [hs.2]⟩
    rw [hft s hs', hft t ⟨hi.1, hi.2.le⟩]; module

theorem IsPLSubdiv.exists_isLeftVel {f : ℝ → Plane} {a b : ℝ} {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : IsPLSubdiv f a b p) {t : ℝ} (ht : t ∈ Ioc a b) :
    ∃ v, IsLeftVel f a t v := by
  obtain ⟨i, hi, -⟩ := hp.1.isIntervalSubdivision.existsUnique_mem_Ioc ht
  obtain ⟨u, v, hv, hft⟩ := hp.2 i
  refine ⟨v, hv, t - p i.castSucc, sub_pos.mpr hi.1, ?_, fun s hs ↦ ?_⟩
  · have := (hp.1.isIntervalSubdivision.mem_Icc i.castSucc).1; linarith
  · have hs' : s ∈ Icc (p i.castSucc) (p i.succ) := ⟨by linarith [hs.1], hs.2.trans hi.2⟩
    rw [hft s hs', hft t ⟨hi.1.le, hi.2⟩]; module

theorem IsPLMap.exists_isRightVel {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {t : ℝ} (ht : t ∈ Ico a b) : ∃ v, IsRightVel f b t v := by
  obtain ⟨_, _, hp⟩ := hf.exists_isPLSubdiv
  exact hp.exists_isRightVel ht

theorem IsPLMap.exists_isLeftVel {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {t : ℝ} (ht : t ∈ Ioc a b) : ∃ v, IsLeftVel f a t v := by
  obtain ⟨_, _, hp⟩ := hf.exists_isPLSubdiv
  exact hp.exists_isLeftVel ht

theorem IsPLMap.exists_isCircuitDirsAt {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b)
    {t : ℝ} (ht : t ∈ Ico a b) : ∃ v_in v_out, IsCircuitDirsAt f a b t v_in v_out := by
  obtain ⟨v_out, hout⟩ := hf.exists_isRightVel ht
  by_cases hta : t = a
  · obtain ⟨v_in, hin⟩ := hf.exists_isLeftVel ⟨hf.lt, le_rfl⟩
    exact ⟨v_in, v_out, ht, hout, by simpa [hta] using hin⟩
  · obtain ⟨v_in, hin⟩ := hf.exists_isLeftVel ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2.le⟩
    exact ⟨v_in, v_out, ht, hout, by simpa [hta] using hin⟩

theorem IsCircuitDirsAt.v_in_ne_zero {f : ℝ → Plane} {a b t : ℝ} {v_in v_out : Plane}
    (h : IsCircuitDirsAt f a b t v_in v_out) : v_in ≠ 0 := by
  by_cases hta : t = a
  · exact (by simpa [hta] using h.2.2 : IsLeftVel f a b v_in).1
  · exact (by simpa [hta] using h.2.2 : IsLeftVel f a t v_in).1

theorem IsCircuitDirsAt.v_out_ne_zero {f : ℝ → Plane} {a b t : ℝ} {v_in v_out : Plane}
    (h : IsCircuitDirsAt f a b t v_in v_out) : v_out ≠ 0 :=
  h.2.1.1

theorem IsCircuitDirsAt.no_backtrack {f : ℝ → Plane} {a b t : ℝ} {v_in v_out : Plane}
    (hf : IsCircuit f a b) (h : IsCircuitDirsAt f a b t v_in v_out) :
    ¬ ∃ c > (0 : ℝ), v_out = (-c) • v_in := by
  rintro ⟨c, hc, hveq⟩
  obtain ⟨ht, ⟨_, ε₂, hε₂, hε₂b, hf₂⟩, hleft⟩ := h
  by_cases hta : t = a
  · subst hta; simp only [↓reduceIte] at hleft
    obtain ⟨_, ε₁, hε₁, hε₁a, hf₁⟩ := hleft
    set δ : ℝ := min (min (ε₂ / 2) ((ε₁ / 2) / c)) ((b - t) / (2 * (1 + c)))
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
      (div_pos (sub_pos.mpr hf.lt) (by positivity))
    have hcδ : 0 < c * δ := mul_pos hc hδ
    have hδ2 : δ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ1 : c * δ ≤ ε₁ / 2 := by
      have h1 : δ ≤ (ε₁ / 2) / c := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h2
    have hδab : (1 + c) * δ < b - t := by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ (b - t) / (2 * (1 + c)))
        (by positivity : (0 : ℝ) ≤ 2 * (1 + c))
      rw [mul_div_cancel₀ _ (by positivity)] at h2; nlinarith
    have hval1 := hf₂ (t + δ) ⟨by linarith, by linarith⟩
    have hval2 := hf₁ (b - c * δ) ⟨by linarith, by linarith⟩
    have hfeq : f (t + δ) = f (b - c * δ) := by
      rw [hval1, hval2, hf.isClosedCurve, hveq]
      rw [show t + δ - t = δ by ring, show b - c * δ - b = -(c * δ) by ring]; module
    have heq := hf.injOn_Ico ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hfeq
    linarith
  · simp only [hta, ↓reduceIte] at hleft
    obtain ⟨_, ε₁, hε₁, hε₁a, hf₁⟩ := hleft
    set δ : ℝ := min (ε₂ / 2) ((ε₁ / 2) / c)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hcδ : 0 < c * δ := mul_pos hc hδ
    have hδ2 : δ ≤ ε₂ / 2 := min_le_left _ _
    have hδ1 : c * δ ≤ ε₁ / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ (ε₁ / 2) / c) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hval1 := hf₂ (t + δ) ⟨by linarith, by linarith⟩
    have hval2 := hf₁ (t - c * δ) ⟨by linarith, by linarith⟩
    have hfeq : f (t + δ) = f (t - c * δ) := by
      rw [hval1, hval2, hveq]
      rw [show t + δ - t = δ by ring, show t - c * δ - t = -(c * δ) by ring]; module
    have heq := hf.injOn_Ico ⟨by linarith [ht.1], by linarith⟩
      ⟨by linarith, by linarith [ht.2]⟩ hfeq
    linarith

theorem IsRightVel.of_reverseCurve {f : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (h : IsRightVel f b t v) :
    IsLeftVel (reverseCurve f a b) a (a + b - t) (-v) := by
  obtain ⟨hv, ε, hε, hεb, hf⟩ := h
  refine ⟨neg_ne_zero.mpr hv, ε, hε, by linarith, fun s hs ↦ ?_⟩
  rw [reverseCurve_apply, reverseCurve_apply,
    hf (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  rw [show a + b - (a + b - t) = t by ring, show a + b - s - t = -(s - (a + b - t)) by ring]
  module

theorem IsLeftVel.of_reverseCurve {f : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (h : IsLeftVel f a t v) :
    IsRightVel (reverseCurve f a b) b (a + b - t) (-v) := by
  obtain ⟨hv, ε, hε, hεa, hf⟩ := h
  refine ⟨neg_ne_zero.mpr hv, ε, hε, by linarith, fun s hs ↦ ?_⟩
  rw [reverseCurve_apply, reverseCurve_apply,
    hf (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  rw [show a + b - (a + b - t) = t by ring, show a + b - s - t = -(s - (a + b - t)) by ring]
  module

theorem IsCircuitDirsAt.of_reverseCurve {f : ℝ → Plane} {a b t : ℝ} {v_in v_out : Plane}
    (hclosed : f a = f b) (h : IsCircuitDirsAt f a b t v_in v_out) :
    ∃ t' ∈ Ico a b, reverseCurve f a b t' = f t ∧
      IsCircuitDirsAt (reverseCurve f a b) a b t' (-v_out) (-v_in) := by
  obtain ⟨ht, hout, hleft⟩ := h
  by_cases hta : t = a
  · subst hta; simp only [↓reduceIte] at hleft
    refine ⟨t, ht, by rw [reverseCurve_left, hclosed], ht,
      by simpa using hleft.of_reverseCurve (b := b),
      by simp only [↓reduceIte]; simpa using hout.of_reverseCurve (a := t)⟩
  · simp only [hta, ↓reduceIte] at hleft
    have hta_lt : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
    refine ⟨a + b - t, ⟨by linarith [ht.2], by linarith⟩, by simp,
      ⟨by linarith [ht.2], by linarith⟩, hleft.of_reverseCurve, ?_⟩
    have hne : a + b - t ≠ a := by linarith [ht.2]
    simpa [hne] using hout.of_reverseCurve (a := a)

theorem IsRightVel.of_concat_left {f g : ℝ → Plane} {a b : ℝ} {v : Plane}
    (hab : a < b) (h : IsRightVel f b a v) :
    IsRightVel (concat f g a b) b a ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεb, hf⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_le f g (by linarith [hs.2, hεb]), concat_left f g hab.le,
    hf (2 * s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - a - a = 2 * (s - a) by ring]; module

theorem IsLeftVel.of_concat_right {f g : ℝ → Plane} {a b : ℝ} {v : Plane}
    (hab : a < b) (hfg : f b = g a) (h : IsLeftVel g a b v) :
    IsLeftVel (concat f g a b) a b ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεa, hg⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_ge f g hfg (by linarith [hs.1, hεa]), concat_right f g hab,
    hg (2 * s - b) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - b - b = 2 * (s - b) by ring]; module

theorem IsLeftVel.of_concat_mid {f g : ℝ → Plane} {a b : ℝ} {v : Plane}
    (h : IsLeftVel f a b v) :
    IsLeftVel (concat f g a b) a ((a + b) / 2) ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεa, hf⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_le f g hs.2, concat_apply_le f g le_rfl,
    show 2 * ((a + b) / 2) - a = b by ring,
    hf (2 * s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - a - b = 2 * (s - (a + b) / 2) by ring]; module

theorem IsRightVel.of_concat_mid {f g : ℝ → Plane} {a b : ℝ} {v : Plane}
    (hfg : f b = g a) (h : IsRightVel g b a v) :
    IsRightVel (concat f g a b) b ((a + b) / 2) ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεb, hg⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_ge f g hfg hs.1, concat_apply_ge f g hfg le_rfl,
    show 2 * ((a + b) / 2) - b = a by ring,
    hg (2 * s - b) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - b - a = 2 * (s - (a + b) / 2) by ring]; module

theorem IsRightVel.of_concat_lt_mid {f g : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (hab : a < b) (ht : t < (a + b) / 2) (h : IsRightVel f b (2 * t - a) v) :
    IsRightVel (concat f g a b) b t ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, _, hf⟩ := h
  set δ : ℝ := min (ε / 2) ((a + b) / 2 - t)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr ht)
  refine ⟨smul_ne_zero two_ne_zero hv, δ, hδ,
    by linarith [min_le_right (ε / 2) ((a + b) / 2 - t)], fun s hs ↦ ?_⟩
  rw [concat_apply_le f g (by linarith [hs.2, min_le_right (ε / 2) ((a + b) / 2 - t)]),
    concat_apply_le f g ht.le,
    hf (2 * s - a) ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (ε / 2) ((a + b) / 2 - t)]⟩]
  rw [show 2 * s - a - (2 * t - a) = 2 * (s - t) by ring]; module

theorem IsLeftVel.of_concat_le_mid {f g : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (ht : t ≤ (a + b) / 2) (h : IsLeftVel f a (2 * t - a) v) :
    IsLeftVel (concat f g a b) a t ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεa, hf⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_le f g (hs.2.trans ht), concat_apply_le f g ht,
    hf (2 * s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - a - (2 * t - a) = 2 * (s - t) by ring]; module

theorem IsRightVel.of_concat_mid_le {f g : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (hfg : f b = g a) (ht : (a + b) / 2 ≤ t) (h : IsRightVel g b (2 * t - b) v) :
    IsRightVel (concat f g a b) b t ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, hεb, hg⟩ := h
  refine ⟨smul_ne_zero two_ne_zero hv, ε / 2, half_pos hε, by linarith, fun s hs ↦ ?_⟩
  rw [concat_apply_ge f g hfg (ht.trans hs.1), concat_apply_ge f g hfg ht,
    hg (2 * s - b) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [show 2 * s - b - (2 * t - b) = 2 * (s - t) by ring]; module

theorem IsLeftVel.of_concat_mid_lt {f g : ℝ → Plane} {a b t : ℝ} {v : Plane}
    (hab : a < b) (hfg : f b = g a) (ht : (a + b) / 2 < t) (h : IsLeftVel g a (2 * t - b) v) :
    IsLeftVel (concat f g a b) a t ((2 : ℝ) • v) := by
  obtain ⟨hv, ε, hε, _, hg⟩ := h
  set δ : ℝ := min (ε / 2) (t - (a + b) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr ht)
  refine ⟨smul_ne_zero two_ne_zero hv, δ, hδ,
    by linarith [min_le_right (ε / 2) (t - (a + b) / 2)], fun s hs ↦ ?_⟩
  rw [concat_apply_ge f g hfg (by linarith [hs.1, min_le_right (ε / 2) (t - (a + b) / 2)]),
    concat_apply_ge f g hfg ht.le,
    hg (2 * s - b) ⟨by linarith [hs.1, min_le_left (ε / 2) (t - (a + b) / 2)], by linarith [hs.2]⟩]
  rw [show 2 * s - b - (2 * t - b) = 2 * (s - t) by ring]; module

theorem IsRightVel.reparam {f : ℝ → Plane} {a b c d : ℝ} {v : Plane}
    (hab : a < b) (hcd : c < d) (h : IsRightVel f b a v) :
    IsRightVel (reparam f a b c d) d c (((b - a) / (d - c)) • v) := by
  obtain ⟨hv, ε, hε, hεb, hf⟩ := h
  set α : ℝ := (b - a) / (d - c)
  have hα : 0 < α := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  refine ⟨smul_ne_zero hα.ne' hv, ε / α, div_pos hε hα, ?_, fun s hs ↦ ?_⟩
  · have : ε / α ≤ d - c := (div_le_iff₀ hα).mpr (by
      dsimp [α]; field_simp [(sub_pos.mpr hcd).ne']; linarith)
    linarith
  · have hs_le : (b - a) / (d - c) * (s - c) ≤ ε := by
      have h1 : s - c ≤ ε / α := by linarith [hs.2]
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at h2; exact h2
    have hmem : (b - a) / (d - c) * (s - c) + a ∈ Icc a (a + ε) :=
      ⟨by nlinarith [hs.1, hα], by linarith⟩
    rw [reparam_apply, reparam_left, hf _ hmem]
    rw [show (b - a) / (d - c) * (s - c) + a - a = (s - c) * ((b - a) / (d - c)) by ring,
      smul_smul]

theorem IsLeftVel.reparam {f : ℝ → Plane} {a b c d : ℝ} {v : Plane}
    (hab : a < b) (hcd : c < d) (h : IsLeftVel f a b v) :
    IsLeftVel (reparam f a b c d) c d (((b - a) / (d - c)) • v) := by
  obtain ⟨hv, ε, hε, hεa, hf⟩ := h
  set α : ℝ := (b - a) / (d - c)
  have hα : 0 < α := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  refine ⟨smul_ne_zero hα.ne' hv, ε / α, div_pos hε hα, ?_, fun s hs ↦ ?_⟩
  · have : ε / α ≤ d - c := (div_le_iff₀ hα).mpr (by
      dsimp [α]; field_simp [(sub_pos.mpr hcd).ne']; linarith)
    linarith
  · have hs_ge : b - ε ≤ (b - a) / (d - c) * (s - c) + a := by
      have h1 : d - s ≤ ε / α := by linarith [hs.1]
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at h2
      have hid : α * (d - c) = b - a := by dsimp [α]; field_simp [(sub_pos.mpr hcd).ne']
      nlinarith
    have hs_le : (b - a) / (d - c) * (s - c) + a ≤ b := by
      have h1 : s - c ≤ d - c := by linarith [hs.2]
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      have hid : α * (d - c) = b - a := by dsimp [α]; field_simp [(sub_pos.mpr hcd).ne']
      linarith
    rw [reparam_apply, reparam_right f a b c hcd, hf _ ⟨hs_ge, hs_le⟩]
    have hdiff : ((b - a) / (d - c) * (s - c) + a) - b = (s - d) * α := by
      dsimp [α]; field_simp [(sub_pos.mpr hcd).ne']; ring
    rw [hdiff, smul_smul]

end Papers.arxiv_2604_04296
