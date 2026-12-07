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

public import Papers.arxiv_2604_04296.Basic

import Papers.arxiv_2604_04296.Auxiliary
import Papers.arxiv_2604_04296.ThomassenK33

/-!
# Thomassen's Proof of the Weak Jordan Theorem (Claim 4)

Formalization of Claim 4 (Thomassen's Weak Jordan Theorem) from Section 2 of Martin Klazar's
*"Thomassen's proof and Filippov's proof of the Weak Jordan Theorem"* (`arXiv:2604.04296v4`),
under standard Lean axioms:

- Given any circuit $f$ on $[a, b]$ whose complement $D = \mathbb{R}^2 \setminus f[[a, b]]$ is
  connected, take highest and lowest points $p_{\mathrm{top}}, p_{\mathrm{bot}} \in f[[a, b]]$
  and split $f$ into two interior-disjoint arcs $f_0, f_1$ joining $p_{\mathrm{top}}$ to
  $p_{\mathrm{bot}}$.
- Construct a five-segment piecewise-linear outer arc $f_2$ joining $p_{\mathrm{top}}$ to
  $p_{\mathrm{bot}}$ with $f_2^0 \subseteq D$.
- Cut across $D$ by a horizontal bridging segment $T$ at height
  $y_0 = ((p_{\mathrm{bot}})_y + (p_{\mathrm{top}})_y) / 2$ with endpoints $c \in f_0^0$,
  $d \in f_1^0$, open segment $T^0 \subseteq D$, and $T \cap f_2[[0, 1]] = \emptyset$.
- Connect $T^0$ to $f_2^0$ by a PL arc $f_{e,g}$ in $D$ whose open interior avoids
  $T \cup f_2[[0, 1]]$.
- Assemble $U = \{p_{\mathrm{top}}, p_{\mathrm{bot}}, e\}$, $V = \{c, d, g\}$, and the nine
  connecting arcs to obtain a $K_{3,3}$-configuration on $[0, 1]$
  (`exists_k33Config_of_isConnected_compl_circuit`), yielding `weak_jordan_theorem_thomassen`
  via `not_isK33Config` and its cuts formulation `exists_cuts_compl_circuit_thomassen`.

## Main declarations

- `Papers.arxiv_2604_04296.exists_k33Config_of_isConnected_compl_circuit`
- `Papers.arxiv_2604_04296.weak_jordan_theorem_thomassen`
- `Papers.arxiv_2604_04296.exists_cuts_compl_circuit_thomassen`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, Claim 4, lines
  780–811; `\label{thmWJT}`):
  - Construction of a $K_{3,3}$-configuration from a circuit with connected complement:
    `exists_k33Config_of_isConnected_compl_circuit`.
  - Weak Jordan Theorem via Thomassen's proof: `weak_jordan_theorem_thomassen`,
    `exists_cuts_compl_circuit_thomassen`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Set

/-! ### Segment and Arc-Splitting Helpers -/

private def segArc (u v : Plane) (t : ℝ) : Plane :=
  (1 - t) • u + t • v

private lemma segArc_zero (u v : Plane) : segArc u v 0 = u := by
  simp [segArc]

private lemma segArc_one (u v : Plane) : segArc u v 1 = v := by
  simp [segArc]

private lemma coordX_segArc (u v : Plane) (t : ℝ) :
    coordX (segArc u v t) = (1 - t) * coordX u + t * coordX v := by
  simp [segArc]

private lemma coordY_segArc (u v : Plane) (t : ℝ) :
    coordY (segArc u v t) = (1 - t) * coordY u + t * coordY v := by
  simp [segArc]

private lemma isArc_restrict_Icc {f : ℝ → Plane} {a b c d : ℝ}
    (hf : IsArc f a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsArc f c d :=
  ⟨hcd, hf.continuousOn.mono (Icc_subset_Icc hac hdb), hf.injOn.mono (Icc_subset_Icc hac hdb)⟩

private lemma mem_openImage_of_mem_intervalImage_ne {f : ℝ → Plane} {z : Plane}
    (hz : z ∈ intervalImage f 0 1) (h0 : z ≠ f 0) (h1 : z ≠ f 1) :
    z ∈ openImage f 0 1 := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  refine ⟨t, ⟨lt_of_le_of_ne ht0 fun h ↦ h0 (by rw [h]),
    lt_of_le_of_ne ht1 fun h ↦ h1 (by rw [h])⟩, rfl⟩

private lemma exists_splitArc_at {φ : ℝ → Plane} (hφ : IsArc φ 0 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ φL φR : ℝ → Plane,
      (IsArc φL 0 1 ∧ φL 0 = φ 0 ∧ φL 1 = φ t₀) ∧
      (IsArc φR 0 1 ∧ φR 0 = φ 1 ∧ φR 1 = φ t₀) ∧
      openImage φL 0 1 ⊆ openImage φ 0 1 ∧
      openImage φR 0 1 ⊆ openImage φ 0 1 ∧
      φ t₀ ∉ openImage φL 0 1 ∧
      φ t₀ ∉ openImage φR 0 1 ∧
      Disjoint (openImage φL 0 1) (openImage φR 0 1) := by
  let φL : ℝ → Plane := reparam φ 0 t₀ 0 1
  let φR : ℝ → Plane := reverseCurve (reparam φ t₀ 1 0 1) 0 1
  have hφL_arc : IsArc φL 0 1 :=
    (isArc_restrict_Icc hφ le_rfl ht₀.1 ht₀.2.le).reparam zero_lt_one
  have hφR_arc : IsArc φR 0 1 :=
    ((isArc_restrict_Icc hφ ht₀.1.le ht₀.2 le_rfl).reparam zero_lt_one).reverseCurve
  have hφL_open : openImage φL 0 1 = φ '' Ioo 0 t₀ :=
    openImage_reparam φ ht₀.1 zero_lt_one
  have hφR_open : openImage φR 0 1 = φ '' Ioo t₀ 1 := by
    change openImage (reverseCurve (reparam φ t₀ 1 0 1) 0 1) 0 1 = φ '' Ioo t₀ 1
    rw [openImage_reverseCurve, openImage_reparam φ ht₀.2 zero_lt_one, openImage_def]
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  refine ⟨φL, φR, ⟨hφL_arc, reparam_left φ 0 t₀ 0 1, reparam_right φ 0 t₀ 0 zero_lt_one⟩,
    ⟨hφR_arc, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change reverseCurve (reparam φ t₀ 1 0 1) 0 1 0 = φ 1
    rw [reverseCurve_left, reparam_right φ t₀ 1 0 zero_lt_one]
  · change reverseCurve (reparam φ t₀ 1 0 1) 0 1 1 = φ t₀
    rw [reverseCurve_right, reparam_left]
  · rw [hφL_open, openImage_def]
    exact image_mono (Ioo_subset_Ioo_right ht₀.2.le)
  · rw [hφR_open, openImage_def]
    exact image_mono (Ioo_subset_Ioo_left ht₀.1.le)
  · rw [hφL_open]
    rintro ⟨s, hs, hEq⟩
    have hs_eq : s = t₀ := hφ.injOn ⟨hs.1.le, (hs.2.trans ht₀.2).le⟩ ht₀_Icc hEq
    linarith [hs.2]
  · rw [hφR_open]
    rintro ⟨s, hs, hEq⟩
    have hs_eq : s = t₀ := hφ.injOn ⟨(ht₀.1.trans hs.1).le, hs.2.le⟩ ht₀_Icc hEq
    linarith [hs.1]
  · rw [hφL_open, hφR_open, disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    have hEq' : s₁ = s₂ :=
      hφ.injOn ⟨hs₁.1.le, (hs₁.2.trans ht₀.2).le⟩ ⟨(ht₀.1.trans hs₂.1).le, hs₂.2.le⟩ hEq.symm
    linarith [hs₁.2, hs₂.1]

/-! ### Outer Five-Segment PL Arc -/

private lemma exists_outerPLArc {p_top p_bot : Plane} {M : ℝ}
    (hy : coordY p_bot < coordY p_top) (hM_top : coordX p_top ≤ M) (hM_bot : coordX p_bot ≤ M) :
    ∃ f₂ : ℝ → Plane, IsPLArc f₂ 0 1 ∧ f₂ 0 = p_top ∧ f₂ 1 = p_bot ∧
      ∀ z ∈ openImage f₂ 0 1,
        coordY p_top < coordY z ∨ M < coordX z ∨ coordY z < coordY p_bot := by
  let x_top : ℝ := coordX p_top
  let y_top : ℝ := coordY p_top
  let x_bot : ℝ := coordX p_bot
  let y_bot : ℝ := coordY p_bot
  let y_hi : ℝ := y_top + 1
  let y_lo : ℝ := y_bot - 1
  let x_R : ℝ := M + 1
  let P₁ : Plane := planePt x_top y_hi
  let P₂ : Plane := planePt x_R y_hi
  let P₃ : Plane := planePt x_R y_lo
  let P₄ : Plane := planePt x_bot y_lo
  have hP01 : p_top ≠ P₁ := fun h ↦ by
    have := congrArg coordY h
    simp only [P₁, coordY_planePt, y_hi, y_top] at this
    linarith
  have hP12 : P₁ ≠ P₂ := fun h ↦ by
    have := congrArg coordX h
    simp only [P₁, P₂, coordX_planePt, x_top, x_R] at this
    linarith
  have hP23 : P₂ ≠ P₃ := fun h ↦ by
    have := congrArg coordY h
    simp only [P₂, P₃, coordY_planePt, y_hi, y_lo, y_top, y_bot] at this
    linarith
  have hP34 : P₃ ≠ P₄ := fun h ↦ by
    have := congrArg coordX h
    simp only [P₃, P₄, coordX_planePt, x_R, x_bot] at this
    linarith
  have hP45 : P₄ ≠ p_bot := fun h ↦ by
    have := congrArg coordY h
    simp only [P₄, coordY_planePt, y_lo, y_bot] at this
    linarith
  let s₁ : ℝ → Plane := segArc p_top P₁
  let s₂ : ℝ → Plane := segArc P₁ P₂
  let s₃ : ℝ → Plane := segArc P₂ P₃
  let s₄ : ℝ → Plane := segArc P₃ P₄
  let s₅ : ℝ → Plane := segArc P₄ p_bot
  have hs₁ : IsPLArc s₁ 0 1 := isPLArc_lineMap hP01
  have hs₂ : IsPLArc s₂ 0 1 := isPLArc_lineMap hP12
  have hs₃ : IsPLArc s₃ 0 1 := isPLArc_lineMap hP23
  have hs₄ : IsPLArc s₄ 0 1 := isPLArc_lineMap hP34
  have hs₅ : IsPLArc s₅ 0 1 := isPLArc_lineMap hP45
  have hs₁_x : ∀ t, coordX (s₁ t) = x_top := fun t ↦ by
    rw [coordX_segArc]
    simp only [P₁, coordX_planePt, x_top]
    ring
  have hs₁_y : ∀ t, coordY (s₁ t) = y_top + t := fun t ↦ by
    rw [coordY_segArc]
    simp only [P₁, coordY_planePt, y_hi, y_top]
    ring
  have hs₂_x : ∀ t, coordX (s₂ t) = (1 - t) * x_top + t * x_R := fun t ↦ by
    rw [coordX_segArc]
    simp only [P₁, P₂, coordX_planePt]
  have hs₂_y : ∀ t, coordY (s₂ t) = y_hi := fun t ↦ by
    rw [coordY_segArc]
    simp only [P₁, P₂, coordY_planePt]
    ring
  have hs₃_x : ∀ t, coordX (s₃ t) = x_R := fun t ↦ by
    rw [coordX_segArc]
    simp only [P₂, P₃, coordX_planePt]
    ring
  have hs₃_y : ∀ t, coordY (s₃ t) = (1 - t) * y_hi + t * y_lo := fun t ↦ by
    rw [coordY_segArc]
    simp only [P₂, P₃, coordY_planePt]
  have hs₄_x : ∀ t, coordX (s₄ t) = (1 - t) * x_R + t * x_bot := fun t ↦ by
    rw [coordX_segArc]
    simp only [P₃, P₄, coordX_planePt]
  have hs₄_y : ∀ t, coordY (s₄ t) = y_lo := fun t ↦ by
    rw [coordY_segArc]
    simp only [P₃, P₄, coordY_planePt]
    ring
  have hs₅_x : ∀ t, coordX (s₅ t) = x_bot := fun t ↦ by
    rw [coordX_segArc]
    simp only [P₄, coordX_planePt, x_bot]
    ring
  have hs₅_y : ∀ t, coordY (s₅ t) = y_lo + t := fun t ↦ by
    rw [coordY_segArc]
    simp only [P₄, coordY_planePt, y_lo, y_bot]
    ring
  have hj₁₂ : s₁ 1 = s₂ 0 := (segArc_one p_top P₁).trans (segArc_zero P₁ P₂).symm
  let c₁₂ : ℝ → Plane := concat s₁ s₂ 0 1
  have hc₁₂_arc : IsPLArc c₁₂ 0 1 := by
    refine ⟨hs₁.1.concat hs₂.1 hj₁₂, hs₁.2.concat hs₂.2 hj₁₂ ?_⟩
    rw [disjoint_left]
    rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have hx := congrArg coordX hEq
    rw [hs₂_x t₂, hs₁_x t₁] at hx
    nlinarith [ht₂.1, hM_top]
  have hc₁₂_img : intervalImage c₁₂ 0 1 = intervalImage s₁ 0 1 ∪ intervalImage s₂ 0 1 :=
    intervalImage_concat s₁ s₂ zero_lt_one hj₁₂
  have hj₂₃ : c₁₂ 1 = s₃ 0 := by
    change concat s₁ s₂ 0 1 1 = s₃ 0
    rw [concat_right s₁ s₂ zero_lt_one]
    dsimp [s₂, s₃]
    rw [segArc_one, segArc_zero]
  let c₁₂₃ : ℝ → Plane := concat c₁₂ s₃ 0 1
  have hc₁₂₃_arc : IsPLArc c₁₂₃ 0 1 := by
    refine ⟨hc₁₂_arc.1.concat hs₃.1 hj₂₃, hc₁₂_arc.2.concat hs₃.2 hj₂₃ ?_⟩
    rw [hc₁₂_img, disjoint_left]
    rintro _ (⟨t₁, _, rfl⟩ | ⟨t₂, _, rfl⟩) ⟨t₃, ht₃, hEq⟩
    · have hx := congrArg coordX hEq
      rw [hs₃_x t₃, hs₁_x t₁] at hx
      linarith
    · have hy' := congrArg coordY hEq
      rw [hs₃_y t₃, hs₂_y t₂] at hy'
      nlinarith [ht₃.1, hy]
  have hc₁₂₃_img : intervalImage c₁₂₃ 0 1 =
      (intervalImage s₁ 0 1 ∪ intervalImage s₂ 0 1) ∪ intervalImage s₃ 0 1 := by
    rw [intervalImage_concat c₁₂ s₃ zero_lt_one hj₂₃, hc₁₂_img]
  have hj₃₄ : c₁₂₃ 1 = s₄ 0 := by
    change concat c₁₂ s₃ 0 1 1 = s₄ 0
    rw [concat_right c₁₂ s₃ zero_lt_one]
    dsimp [s₃, s₄]
    rw [segArc_one, segArc_zero]
  let c₁₂₃₄ : ℝ → Plane := concat c₁₂₃ s₄ 0 1
  have hc₁₂₃₄_arc : IsPLArc c₁₂₃₄ 0 1 := by
    refine ⟨hc₁₂₃_arc.1.concat hs₄.1 hj₃₄, hc₁₂₃_arc.2.concat hs₄.2 hj₃₄ ?_⟩
    rw [hc₁₂₃_img, disjoint_left]
    rintro _ ((⟨t₁, ht₁, rfl⟩ | ⟨t₂, _, rfl⟩) | ⟨t₃, _, rfl⟩) ⟨t₄, ht₄, hEq⟩
    · have hy' := congrArg coordY hEq
      rw [hs₄_y t₄, hs₁_y t₁] at hy'
      linarith [ht₁.1, hy]
    · have hy' := congrArg coordY hEq
      rw [hs₄_y t₄, hs₂_y t₂] at hy'
      linarith [hy]
    · have hx := congrArg coordX hEq
      rw [hs₄_x t₄, hs₃_x t₃] at hx
      nlinarith [ht₄.1, hM_bot]
  have hc₁₂₃₄_img : intervalImage c₁₂₃₄ 0 1 =
      ((intervalImage s₁ 0 1 ∪ intervalImage s₂ 0 1) ∪ intervalImage s₃ 0 1) ∪
        intervalImage s₄ 0 1 := by
    rw [intervalImage_concat c₁₂₃ s₄ zero_lt_one hj₃₄, hc₁₂₃_img]
  have hj₄₅ : c₁₂₃₄ 1 = s₅ 0 := by
    change concat c₁₂₃ s₄ 0 1 1 = s₅ 0
    rw [concat_right c₁₂₃ s₄ zero_lt_one]
    dsimp [s₄, s₅]
    rw [segArc_one, segArc_zero]
  let f₂ : ℝ → Plane := concat c₁₂₃₄ s₅ 0 1
  have hf₂_arc : IsPLArc f₂ 0 1 := by
    refine ⟨hc₁₂₃₄_arc.1.concat hs₅.1 hj₄₅, hc₁₂₃₄_arc.2.concat hs₅.2 hj₄₅ ?_⟩
    rw [hc₁₂₃₄_img, disjoint_left]
    rintro _ (((⟨t₁, ht₁, rfl⟩ | ⟨t₂, _, rfl⟩) | ⟨t₃, _, rfl⟩) | ⟨t₄, _, rfl⟩) ⟨t₅, ht₅, hEq⟩
    · have hy' := congrArg coordY hEq
      rw [hs₅_y t₅, hs₁_y t₁] at hy'
      linarith [ht₁.1, ht₅.2, hy]
    · have hy' := congrArg coordY hEq
      rw [hs₅_y t₅, hs₂_y t₂] at hy'
      linarith [ht₅.2, hy]
    · have hx := congrArg coordX hEq
      rw [hs₅_x t₅, hs₃_x t₃] at hx
      linarith
    · have hy' := congrArg coordY hEq
      rw [hs₅_y t₅, hs₄_y t₄] at hy'
      linarith [ht₅.1]
  have hf₂_0 : f₂ 0 = p_top := by
    change concat c₁₂₃₄ s₅ 0 1 0 = p_top
    rw [concat_left c₁₂₃₄ s₅ zero_le_one]
    change concat c₁₂₃ s₄ 0 1 0 = p_top
    rw [concat_left c₁₂₃ s₄ zero_le_one]
    change concat c₁₂ s₃ 0 1 0 = p_top
    rw [concat_left c₁₂ s₃ zero_le_one]
    change concat s₁ s₂ 0 1 0 = p_top
    rw [concat_left s₁ s₂ zero_le_one]
    dsimp [s₁]
    rw [segArc_zero]
  have hf₂_1 : f₂ 1 = p_bot := by
    change concat c₁₂₃₄ s₅ 0 1 1 = p_bot
    rw [concat_right c₁₂₃₄ s₅ zero_lt_one]
    dsimp [s₅]
    rw [segArc_one]
  refine ⟨f₂, hf₂_arc, hf₂_0, hf₂_1, fun z hz ↦ ?_⟩
  have hopen : openImage f₂ 0 1 =
      ((((openImage s₁ 0 1 ∪ {s₁ 1} ∪ openImage s₂ 0 1) ∪ {c₁₂ 1} ∪ openImage s₃ 0 1) ∪
        {c₁₂₃ 1} ∪ openImage s₄ 0 1) ∪ {c₁₂₃₄ 1} ∪ openImage s₅ 0 1) := by
    change openImage (concat c₁₂₃₄ s₅ 0 1) 0 1 = _
    rw [openImage_concat c₁₂₃₄ s₅ zero_lt_one]
    change openImage (concat c₁₂₃ s₄ 0 1) 0 1 ∪ _ ∪ _ = _
    rw [openImage_concat c₁₂₃ s₄ zero_lt_one]
    change (openImage (concat c₁₂ s₃ 0 1) 0 1 ∪ _ ∪ _) ∪ _ ∪ _ = _
    rw [openImage_concat c₁₂ s₃ zero_lt_one]
    change ((openImage (concat s₁ s₂ 0 1) 0 1 ∪ _ ∪ _) ∪ _ ∪ _) ∪ _ ∪ _ = _
    rw [openImage_concat s₁ s₂ zero_lt_one]
  rw [hopen] at hz
  rcases hz with ((((((((⟨t, ht, rfl⟩ | rfl) | ⟨t, _, rfl⟩) | rfl) | ⟨t, _, rfl⟩) | rfl) |
      ⟨t, _, rfl⟩) | rfl) | ⟨t, ht, rfl⟩)
  · left; rw [hs₁_y t]; linarith [ht.1]
  · left; dsimp [s₁]; rw [segArc_one]; simp only [P₁, coordY_planePt, y_hi, y_top]; linarith
  · left; rw [hs₂_y t]; linarith
  · left; rw [hj₂₃]; dsimp [s₃]; rw [segArc_zero]
    simp only [P₂, coordY_planePt, y_hi, y_top]; linarith
  · right; left; rw [hs₃_x t]; linarith
  · right; left; rw [hj₃₄]; dsimp [s₄]; rw [segArc_zero]
    simp only [P₃, coordX_planePt, x_R]; linarith
  · right; right; rw [hs₄_y t]; linarith
  · right; right; rw [hj₄₅]; dsimp [s₅]; rw [segArc_zero]
    simp only [P₄, coordY_planePt, y_lo, y_bot]; linarith
  · right; right; rw [hs₅_y t]; linarith [ht.2]

/-! ### Horizontal Bridging Segment -/

private lemma continuous_planePt_y (y₀ : ℝ) : Continuous (fun x : ℝ ↦ planePt x y₀) := by
  have h : (fun x : ℝ ↦ planePt x y₀) = fun x : ℝ ↦ x • planePt 1 0 + y₀ • planePt 0 1 := by
    funext x
    exact planePt_eq_smul x y₀
  rw [h]
  fun_prop

private lemma exists_mem_horizontal_of_arc {g : ℝ → Plane} {p_top p_bot : Plane} {y₀ : ℝ}
    (hg : IsArc g 0 1) (hg0 : g 0 = p_top) (hg1 : g 1 = p_bot)
    (hy₀ : y₀ ∈ Ioo (coordY p_bot) (coordY p_top)) :
    ∃ x : ℝ, planePt x y₀ ∈ intervalImage g 0 1 := by
  let gRev : ℝ → Plane := reverseCurve g 0 1
  have hgRev0 : gRev 0 = p_bot := by
    change reverseCurve g 0 1 0 = p_bot
    rw [reverseCurve_left, hg1]
  have hgRev1 : gRev 1 = p_top := by
    change reverseCurve g 0 1 1 = p_top
    rw [reverseCurve_right, hg0]
  have hy_lt : coordY (gRev 0) < coordY (gRev 1) := by
    rw [hgRev0, hgRev1]
    exact hy₀.1.trans hy₀.2
  obtain ⟨t, ht, hyt⟩ := exists_mem_horizontalLine_intervalImage (f := gRev) zero_le_one
    (continuousOn_reverseCurve hg.continuousOn) hy_lt (y₀ := y₀)
    (by rw [hgRev0, hgRev1]; exact hy₀)
  refine ⟨coordX (gRev t), ?_⟩
  rw [← hyt, planePt_coordX_coordY, ← intervalImage_reverseCurve g 0 1]
  exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

private lemma exists_horizontal_bridge {K : Set Plane} {f₀ f₁ : ℝ → Plane}
    {p_top p_bot : Plane} {x_min x_max : ℝ}
    (hf₀ : IsArc f₀ 0 1) (hf₁ : IsArc f₁ 0 1)
    (hf₀_0 : f₀ 0 = p_top) (hf₀_1 : f₀ 1 = p_bot)
    (hf₁_0 : f₁ 0 = p_top) (hf₁_1 : f₁ 1 = p_bot)
    (hdisj : Disjoint (openImage f₀ 0 1) (openImage f₁ 0 1))
    (hcov : intervalImage f₀ 0 1 ∪ intervalImage f₁ 0 1 = K)
    (hx_bounds : ∀ z ∈ K, x_min ≤ coordX z ∧ coordX z ≤ x_max)
    (hy_lt : coordY p_bot < coordY p_top) :
    ∃ c d : Plane, c ≠ d ∧ c ∈ openImage f₀ 0 1 ∧ d ∈ openImage f₁ 0 1 ∧
      openImage (segArc c d) 0 1 ⊆ Kᶜ ∧
      ∀ z ∈ intervalImage (segArc c d) 0 1,
        coordY p_bot < coordY z ∧ coordY z < coordY p_top ∧ coordX z ≤ x_max := by
  let y₀ : ℝ := (coordY p_bot + coordY p_top) / 2
  have hy₀_mem : y₀ ∈ Ioo (coordY p_bot) (coordY p_top) :=
    ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  let A₀ : Set ℝ := {x : ℝ | planePt x y₀ ∈ intervalImage f₀ 0 1}
  let A₁ : Set ℝ := {x : ℝ | planePt x y₀ ∈ intervalImage f₁ 0 1}
  have hA₀_sub : A₀ ⊆ Icc x_min x_max := fun x hx ↦ by
    have hz := hx_bounds (planePt x y₀) (hcov ▸ Or.inl hx)
    simpa using hz
  have hA₁_sub : A₁ ⊆ Icc x_min x_max := fun x hx ↦ by
    have hz := hx_bounds (planePt x y₀) (hcov ▸ Or.inr hx)
    simpa using hz
  have hA₀_cl : IsClosed A₀ :=
    (isCompact_intervalImage hf₀.continuousOn).isClosed.preimage (continuous_planePt_y y₀)
  have hA₁_cl : IsClosed A₁ :=
    (isCompact_intervalImage hf₁.continuousOn).isClosed.preimage (continuous_planePt_y y₀)
  have hA₀_ne : A₀.Nonempty := exists_mem_horizontal_of_arc hf₀ hf₀_0 hf₀_1 hy₀_mem
  have hA₁_ne : A₁.Nonempty := exists_mem_horizontal_of_arc hf₁ hf₁_0 hf₁_1 hy₀_mem
  have hne_top : ∀ x : ℝ, planePt x y₀ ≠ p_top := fun x h ↦ by
    have := congrArg coordY h
    simp only [coordY_planePt] at this
    linarith [hy₀_mem.2]
  have hne_bot : ∀ x : ℝ, planePt x y₀ ≠ p_bot := fun x h ↦ by
    have := congrArg coordY h
    simp only [coordY_planePt] at this
    linarith [hy₀_mem.1]
  have hA_disj : Disjoint A₀ A₁ := by
    rw [disjoint_left]
    intro x hx₀ hx₁
    have h0 : planePt x y₀ ∈ openImage f₀ 0 1 :=
      mem_openImage_of_mem_intervalImage_ne hx₀ (hf₀_0.symm ▸ hne_top x) (hf₀_1.symm ▸ hne_bot x)
    have h1 : planePt x y₀ ∈ openImage f₁ 0 1 :=
      mem_openImage_of_mem_intervalImage_ne hx₁ (hf₁_0.symm ▸ hne_top x) (hf₁_1.symm ▸ hne_bot x)
    exact Set.disjoint_left.mp hdisj h0 h1
  obtain ⟨x₁, x₂, hx₁₂, hsub_x, hcases, hdisj_ioo⟩ :=
    exists_subinterval_disjoint_open_of_isClosed hA₀_sub hA₁_sub hA₀_cl hA₁_cl hA₀_ne hA₁_ne hA_disj
  have hpair : ∃ x_c x_d : ℝ, x_c ≠ x_d ∧ x_c ∈ A₀ ∧ x_d ∈ A₁ ∧
      x_c ≤ x_max ∧ x_d ≤ x_max ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * x_c + t * x_d ∈ Ioo x₁ x₂ := by
    rcases hcases with ⟨hx₁A₀, hx₂A₁⟩ | ⟨hx₁A₁, hx₂A₀⟩
    · refine ⟨x₁, x₂, hx₁₂.ne, hx₁A₀, hx₂A₁, (hA₀_sub hx₁A₀).2, (hA₁_sub hx₂A₁).2, fun t ht ↦ ?_⟩
      exact ⟨by nlinarith [ht.1, hx₁₂], by nlinarith [ht.2, hx₁₂]⟩
    · refine ⟨x₂, x₁, hx₁₂.ne', hx₂A₀, hx₁A₁, (hA₀_sub hx₂A₀).2, (hA₁_sub hx₁A₁).2, fun t ht ↦ ?_⟩
      exact ⟨by nlinarith [ht.2, hx₁₂], by nlinarith [ht.1, hx₁₂]⟩
  obtain ⟨x_c, x_d, hne_x, hxcA₀, hxdA₁, hxc_le, hxd_le, hcomb_ioo⟩ := hpair
  let c : Plane := planePt x_c y₀
  let d : Plane := planePt x_d y₀
  have hcd : c ≠ d := fun h ↦ hne_x (by simpa [c, d] using congrArg coordX h)
  have hc_open : c ∈ openImage f₀ 0 1 :=
    mem_openImage_of_mem_intervalImage_ne hxcA₀
      (hf₀_0.symm ▸ hne_top x_c) (hf₀_1.symm ▸ hne_bot x_c)
  have hd_open : d ∈ openImage f₁ 0 1 :=
    mem_openImage_of_mem_intervalImage_ne hxdA₁
      (hf₁_0.symm ▸ hne_top x_d) (hf₁_1.symm ▸ hne_bot x_d)
  have hseg_eq : ∀ t : ℝ, segArc c d t = planePt ((1 - t) * x_c + t * x_d) y₀ := fun t ↦ by
    apply plane_ext
    · rw [coordX_segArc]; simp [c, d]
    · rw [coordY_segArc]; simp [c, d]; ring
  refine ⟨c, d, hcd, hc_open, hd_open, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ hzK
    rw [hseg_eq t] at hzK
    have hxt : (1 - t) * x_c + t * x_d ∈ Ioo x₁ x₂ := hcomb_ioo t ht
    rw [← hcov] at hzK
    rcases hzK with h0 | h1
    · exact Set.disjoint_left.mp hdisj_ioo hxt (Or.inl h0)
    · exact Set.disjoint_left.mp hdisj_ioo hxt (Or.inr h1)
  · rintro _ ⟨t, ht, rfl⟩
    rw [hseg_eq t, coordY_planePt, coordX_planePt]
    exact ⟨hy₀_mem.1, hy₀_mem.2, by nlinarith [ht.1, ht.2, hxc_le, hxd_le]⟩

/-! ### Connecting Arc in the Complement -/

private lemma exists_complement_bridge {D : Set Plane} {c d : Plane} {f₂ : ℝ → Plane}
    (hD_open : IsOpen D) (hconn : IsConnected D)
    (hcd : c ≠ d) (hc_notD : c ∉ D) (hd_notD : d ∉ D)
    (hT_open : openImage (segArc c d) 0 1 ⊆ D)
    (hf₂ : IsArc f₂ 0 1) (hf₂_0_notD : f₂ 0 ∉ D) (hf₂_1_notD : f₂ 1 ∉ D)
    (hf₂_open : openImage f₂ 0 1 ⊆ D)
    (hdisj_TK₂ : Disjoint (intervalImage (segArc c d) 0 1) (intervalImage f₂ 0 1)) :
    ∃ e g : Plane, ∃ f_eg : ℝ → Plane,
      e ∈ openImage (segArc c d) 0 1 ∧ g ∈ openImage f₂ 0 1 ∧
      IsArc f_eg 0 1 ∧ f_eg 0 = e ∧ f_eg 1 = g ∧
      openImage f_eg 0 1 ⊆ D ∧
      Disjoint (openImage f_eg 0 1) (intervalImage (segArc c d) 0 1) ∧
      Disjoint (openImage f_eg 0 1) (intervalImage f₂ 0 1) := by
  let T : Set Plane := intervalImage (segArc c d) 0 1
  let K₂ : Set Plane := intervalImage f₂ 0 1
  let e₀ : Plane := segArc c d (1 / 2)
  let g₀ : Plane := f₂ (1 / 2)
  have he₀_open : e₀ ∈ openImage (segArc c d) 0 1 := ⟨1 / 2, by norm_num, rfl⟩
  have hg₀_open : g₀ ∈ openImage f₂ 0 1 := ⟨1 / 2, by norm_num, rfl⟩
  have he₀_T : e₀ ∈ T := openImage_subset_intervalImage _ 0 1 he₀_open
  have hg₀_K₂ : g₀ ∈ K₂ := openImage_subset_intervalImage _ 0 1 hg₀_open
  have he₀g₀ : e₀ ≠ g₀ := fun h ↦ Set.disjoint_left.mp hdisj_TK₂ he₀_T (h ▸ hg₀_K₂)
  obtain ⟨h, hh, hh_join⟩ := exists_plArc_joinsIn_of_isOpen_isConnected hD_open hconn
    (hT_open he₀_open) (hf₂_open hg₀_open) he₀g₀
  have hT_cl : IsClosed T :=
    (isCompact_intervalImage (isPLArc_lineMap hcd).2.continuousOn).isClosed
  have hK₂_cl : IsClosed K₂ := (isCompact_intervalImage hf₂.continuousOn).isClosed
  have hne_T : (intervalImage h 0 1 ∩ T).Nonempty :=
    ⟨e₀, ⟨0, left_mem_Icc.mpr zero_le_one, hh_join.2.1⟩, he₀_T⟩
  let t_exit : ℝ := lastExitTime h 0 1 T
  have ht_exit : t_exit ∈ Icc 0 1 ∩ h ⁻¹' T :=
    lastExitTime_mem hT_cl hh.2.continuousOn hne_T
  have ht_exit_lt1 : t_exit < 1 := by
    refine lt_of_le_of_ne ht_exit.1.2 fun h1 ↦ ?_
    have hg₀_T : g₀ ∈ T := by
      rw [← hh_join.2.2.1, ← h1]
      exact ht_exit.2
    exact Set.disjoint_left.mp hdisj_TK₂ hg₀_T hg₀_K₂
  let e : Plane := h t_exit
  have he_D : e ∈ D := hh_join.2.2.2 ⟨t_exit, ht_exit.1, rfl⟩
  have he_open : e ∈ openImage (segArc c d) 0 1 :=
    mem_openImage_of_mem_intervalImage_ne ht_exit.2
      (fun hEc ↦ hc_notD (by rw [← segArc_zero c d, ← hEc]; exact he_D))
      (fun hEd ↦ hd_notD (by rw [← segArc_one c d, ← hEd]; exact he_D))
  have hne_K₂ : (intervalImage h t_exit 1 ∩ K₂).Nonempty :=
    ⟨g₀, ⟨1, right_mem_Icc.mpr ht_exit_lt1.le, hh_join.2.2.1⟩, hg₀_K₂⟩
  let t_enter : ℝ := firstEnterTime h t_exit 1 K₂
  have ht_enter : t_enter ∈ Icc t_exit 1 ∩ h ⁻¹' K₂ :=
    firstEnterTime_mem hK₂_cl (hh.2.continuousOn.mono (Icc_subset_Icc_left ht_exit.1.1)) hne_K₂
  have ht_lt : t_exit < t_enter := by
    refine lt_of_le_of_ne ht_enter.1.1 fun hEq ↦ ?_
    exact Set.disjoint_left.mp hdisj_TK₂ ht_exit.2 (hEq ▸ ht_enter.2)
  let g : Plane := h t_enter
  have hg_D : g ∈ D := hh_join.2.2.2 ⟨t_enter, ⟨ht_exit.1.1.trans ht_enter.1.1, ht_enter.1.2⟩, rfl⟩
  have hg_open : g ∈ openImage f₂ 0 1 :=
    mem_openImage_of_mem_intervalImage_ne ht_enter.2
      (fun h0 ↦ hf₂_0_notD (h0 ▸ hg_D))
      (fun h1 ↦ hf₂_1_notD (h1 ▸ hg_D))
  let f_eg : ℝ → Plane := reparam h t_exit t_enter 0 1
  have hf_eg_arc : IsArc f_eg 0 1 :=
    (isArc_restrict_Icc hh.2 ht_exit.1.1 ht_lt ht_enter.1.2).reparam zero_lt_one
  have hf_eg_open : openImage f_eg 0 1 = openImage h t_exit t_enter :=
    openImage_reparam h ht_lt zero_lt_one
  refine ⟨e, g, f_eg, he_open, hg_open, hf_eg_arc,
    reparam_left h t_exit t_enter 0 1, reparam_right h t_exit t_enter 0 zero_lt_one, ?_, ?_, ?_⟩
  · rw [hf_eg_open]
    rintro _ ⟨t, ht, rfl⟩
    exact hh_join.2.2.2 ⟨t, ⟨ht_exit.1.1.trans ht.1.le, ht.2.le.trans ht_enter.1.2⟩, rfl⟩
  · rw [hf_eg_open, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htT
    exact notMem_of_lastExitTime_lt ht.1
      ⟨⟨ht_exit.1.1.trans ht.1.le, ht.2.le.trans ht_enter.1.2⟩, htT⟩
  · rw [hf_eg_open, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htK₂
    exact notMem_of_lt_firstEnterTime ht.2 ⟨⟨ht.1.le, ht.2.le.trans ht_enter.1.2⟩, htK₂⟩

/-! ### Assembly of the $K_{3,3}$-Configuration (Claim 4) -/

private lemma isK33Config_of_fin3 {uVec vVec : Fin 3 → Plane}
    {arcMat : Fin 3 → Fin 3 → ℝ → Plane} {F : Plane → Plane → ℝ → Plane}
    (hu_inj : Function.Injective uVec) (hv_inj : Function.Injective vVec)
    (huv_disj : ∀ i j, uVec i ≠ vVec j)
    (hF : ∀ i j, F (uVec i) (vVec j) = arcMat i j)
    (harcs : ∀ i j, IsArc (arcMat i j) 0 1 ∧ arcMat i j 0 = uVec i ∧ arcMat i j 1 = vVec j)
    (hdisj_uv : ∀ i j k,
      uVec k ∉ openImage (arcMat i j) 0 1 ∧ vVec k ∉ openImage (arcMat i j) 0 1)
    (hdisj_pair : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (openImage (arcMat i j) 0 1) (openImage (arcMat i' j') 0 1)) :
    IsK33Config (range uVec) (range vVec) F 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
  · rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
    exact huv_disj i j hEq.symm
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hF i j]
    exact harcs i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hF i j, disjoint_left]
    rintro z hz (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact (hdisj_uv i j k).1 hz
    · exact (hdisj_uv i j k).2 hz
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨i', rfl⟩ _ ⟨j', rfl⟩ hne
    rw [hF i j, hF i' j']
    exact hdisj_pair i j i' j' fun h ↦ hne (by cases h; rfl)

private def k33Bucket (i j : Fin 3) : Fin 5 :=
  match i, j with
  | 0, 0 | 1, 0 => 0
  | 0, 1 | 1, 1 => 1
  | 0, 2 | 1, 2 => 2
  | 2, 0 | 2, 1 => 3
  | 2, 2 => 4

private lemma k33Bucket_eq_zero {i j : Fin 3} (h : k33Bucket i j = 0) :
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp_all [k33Bucket]

private lemma k33Bucket_eq_one {i j : Fin 3} (h : k33Bucket i j = 1) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp_all [k33Bucket]

private lemma k33Bucket_eq_two {i j : Fin 3} (h : k33Bucket i j = 2) :
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp_all [k33Bucket]

private lemma k33Bucket_eq_three {i j : Fin 3} (h : k33Bucket i j = 3) :
    (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp_all [k33Bucket]

private lemma k33Bucket_eq_four {i j : Fin 3} (h : k33Bucket i j = 4) :
    i = 2 ∧ j = 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [k33Bucket]

/-- From any circuit `f` on `[a, b]` whose complement is connected, Thomassen's Claim 4
construction produces a `K_{3,3}`-configuration on `[0, 1]`. -/
theorem exists_k33Config_of_isConnected_compl_circuit {f : ℝ → Plane} {a b : ℝ}
    (hf : IsCircuit f a b) (hconn : IsConnected (intervalImage f a b)ᶜ) :
    ∃ U V : Set Plane, ∃ F : Plane → Plane → ℝ → Plane, IsK33Config U V F 0 1 := by
  classical
  let K : Set Plane := intervalImage f a b
  let D : Set Plane := Kᶜ
  have hK_cpt : IsCompact K := isCompact_intervalImage hf.continuousOn
  have hK_ne : K.Nonempty := ⟨f a, a, left_mem_Icc.mpr hf.lt.le, rfl⟩
  obtain ⟨p_right, p_left, p_top, p_bot, _, _, hp_top, hp_bot,
    hmax_x, hmin_x, hmax_y, hmin_y⟩ := exists_extremal_coords_of_isCompact hK_cpt hK_ne
  obtain ⟨_, _, r_lo, r_hi, _, _, hr_lo, hr_hi, _, hrs⟩ :=
    exists_strict_coords_intervalImage_circuit hf
  have hy_lt : coordY p_bot < coordY p_top :=
    lt_of_le_of_lt (hmin_y r_lo hr_lo) (lt_of_lt_of_le hrs (hmax_y r_hi hr_hi))
  have hp_ne : p_top ≠ p_bot := fun h ↦ hy_lt.ne' (congrArg coordY h)
  -- Step 1: Split the circuit at `p_top` and `p_bot` into two arcs on `[0, 1]`.
  obtain ⟨g₀, g₁, hg₀, hg₁, hdisj_g, hcov_g, hJg₀, hJg₁⟩ :=
    exists_arcs_join_circuit hf hp_top hp_bot hp_ne
  let f₀ : ℝ → Plane := reparam g₀ a b 0 1
  let f₁ : ℝ → Plane := reparam g₁ a b 0 1
  have hf₀ : IsArc f₀ 0 1 := hg₀.reparam zero_lt_one
  have hf₁ : IsArc f₁ 0 1 := hg₁.reparam zero_lt_one
  have hf₀_0 : f₀ 0 = p_top := (reparam_left g₀ a b 0 1).trans hJg₀.2.1
  have hf₀_1 : f₀ 1 = p_bot := (reparam_right g₀ a b 0 zero_lt_one).trans hJg₀.2.2.1
  have hf₁_0 : f₁ 0 = p_top := (reparam_left g₁ a b 0 1).trans hJg₁.2.1
  have hf₁_1 : f₁ 1 = p_bot := (reparam_right g₁ a b 0 zero_lt_one).trans hJg₁.2.2.1
  have hcov_f : intervalImage f₀ 0 1 ∪ intervalImage f₁ 0 1 = K := by
    rw [intervalImage_reparam g₀ hf.lt zero_lt_one, intervalImage_reparam g₁ hf.lt zero_lt_one]
    exact hcov_g
  have hdisj_f01 : Disjoint (openImage f₀ 0 1) (openImage f₁ 0 1) := by
    rw [openImage_reparam g₀ hf.lt zero_lt_one, openImage_reparam g₁ hf.lt zero_lt_one]
    exact hdisj_g
  -- Step 2: Construct the 5-segment outer PL arc `f₂` in `D`.
  let x_max : ℝ := coordX p_right
  let x_min : ℝ := coordX p_left
  obtain ⟨f₂, hf₂_pl, hf₂_0, hf₂_1, hf₂_out⟩ :=
    exists_outerPLArc hy_lt (hmax_x p_top hp_top) (hmax_x p_bot hp_bot)
  have hf₂ : IsArc f₂ 0 1 := hf₂_pl.2
  have hf₂_open_D : openImage f₂ 0 1 ⊆ D := by
    intro z hz hzK
    rcases hf₂_out z hz with h1 | h2 | h3
    · linarith [hmax_y z hzK]
    · linarith [hmax_x z hzK]
    · linarith [hmin_y z hzK]
  -- Step 3: Construct the horizontal bridging segment `T` joining `c ∈ f₀^0` to `d ∈ f₁^0`.
  obtain ⟨c, d, hcd, hc_open, hd_open, hT_open_D, hT_bounds⟩ :=
    exists_horizontal_bridge hf₀ hf₁ hf₀_0 hf₀_1 hf₁_0 hf₁_1 hdisj_f01 hcov_f
      (fun z hz ↦ ⟨hmin_x z hz, hmax_x z hz⟩) hy_lt
  have hdisj_TK₂ : Disjoint (intervalImage (segArc c d) 0 1) (intervalImage f₂ 0 1) := by
    rw [disjoint_left]
    intro z hzT hzK₂
    have hb := hT_bounds z hzT
    have hz_ne_top : z ≠ p_top := fun h ↦ by linarith [hb.2.1, congrArg coordY h]
    have hz_ne_bot : z ≠ p_bot := fun h ↦ by linarith [hb.1, congrArg coordY h]
    have hz_open : z ∈ openImage f₂ 0 1 :=
      mem_openImage_of_mem_intervalImage_ne hzK₂ (hf₂_0.symm ▸ hz_ne_top) (hf₂_1.symm ▸ hz_ne_bot)
    rcases hf₂_out z hz_open with h1 | h2 | h3 <;> linarith [hb.1, hb.2.1, hb.2.2]
  -- Step 4: Construct the connecting arc `f_eg` in `D` from `e ∈ T^0` to `g ∈ f₂^0`.
  have hc_K : c ∈ K := hcov_f ▸ Or.inl (openImage_subset_intervalImage f₀ 0 1 hc_open)
  have hd_K : d ∈ K := hcov_f ▸ Or.inr (openImage_subset_intervalImage f₁ 0 1 hd_open)
  obtain ⟨e, g, f_eg, he_open, hg_open, hf_eg_arc, hf_eg_0, hf_eg_1,
    hf_eg_D, hdisj_eg_T, hdisj_eg_K₂⟩ :=
    exists_complement_bridge (isOpen_compl_intervalImage hf.continuousOn) hconn hcd
      (fun h ↦ h hc_K) (fun h ↦ h hd_K) hT_open_D hf₂
      (fun h ↦ h (hf₂_0.symm ▸ hp_top)) (fun h ↦ h (hf₂_1.symm ▸ hp_bot))
      hf₂_open_D hdisj_TK₂
  -- Step 5: Split `f₀`, `f₁`, `f₂`, and `segArc c d` and assemble the 9 arcs.
  obtain ⟨t_c, ht_c, hf₀_tc⟩ := hc_open
  obtain ⟨t_d, ht_d, hf₁_td⟩ := hd_open
  obtain ⟨t_g, ht_g, hf₂_tg⟩ := hg_open
  obtain ⟨s_e, hs_e, hseg_se⟩ := he_open
  obtain ⟨f_ac, f_bc, hf_ac, hf_bc, hf_ac_sub, hf_bc_sub, hc_not_ac, hc_not_bc, hdisj_0⟩ :=
    exists_splitArc_at hf₀ ht_c
  obtain ⟨f_ad, f_bd, hf_ad, hf_bd, hf_ad_sub, hf_bd_sub, hd_not_ad, hd_not_bd, hdisj_1⟩ :=
    exists_splitArc_at hf₁ ht_d
  obtain ⟨f_ag, f_bg, hf_ag, hf_bg, hf_ag_sub, hf_bg_sub, hg_not_ag, hg_not_bg, hdisj_2⟩ :=
    exists_splitArc_at hf₂ ht_g
  obtain ⟨f_ce, f_de, hf_ce, hf_de, hf_ce_sub, hf_de_sub, he_not_ce, he_not_de, hdisj_3⟩ :=
    exists_splitArc_at (isPLArc_lineMap hcd).2 hs_e
  let f_ec : ℝ → Plane := reverseCurve f_ce 0 1
  let f_ed : ℝ → Plane := reverseCurve f_de 0 1
  have hf_ec_open : openImage f_ec 0 1 = openImage f_ce 0 1 := openImage_reverseCurve f_ce 0 1
  have hf_ed_open : openImage f_ed 0 1 = openImage f_de 0 1 := openImage_reverseCurve f_de 0 1
  -- Five pairwise disjoint buckets covering the nine open arc interiors.
  let B : Fin 5 → Set Plane :=
    ![openImage f₀ 0 1, openImage f₁ 0 1, openImage f₂ 0 1,
      openImage (segArc c d) 0 1, openImage f_eg 0 1]
  have hB0_K : B 0 ⊆ K :=
    (openImage_subset_intervalImage f₀ 0 1).trans (hcov_f ▸ subset_union_left)
  have hB1_K : B 1 ⊆ K :=
    (openImage_subset_intervalImage f₁ 0 1).trans (hcov_f ▸ subset_union_right)
  have hB_disj_sym : ∀ {m n : Fin 5}, m < n → Disjoint (B m) (B n) := by
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp_all only [Fin.lt_def, Fin.isValue]
    all_goals try omega
    · exact hdisj_f01
    · exact disjoint_compl_right.mono hB0_K hf₂_open_D
    · exact disjoint_compl_right.mono hB0_K hT_open_D
    · exact disjoint_compl_right.mono hB0_K hf_eg_D
    · exact disjoint_compl_right.mono hB1_K hf₂_open_D
    · exact disjoint_compl_right.mono hB1_K hT_open_D
    · exact disjoint_compl_right.mono hB1_K hf_eg_D
    · exact hdisj_TK₂.symm.mono
        (openImage_subset_intervalImage f₂ 0 1) (openImage_subset_intervalImage _ 0 1)
    · exact hdisj_eg_K₂.symm.mono (openImage_subset_intervalImage f₂ 0 1) subset_rfl
    · exact hdisj_eg_T.symm.mono (openImage_subset_intervalImage _ 0 1) subset_rfl
  have hB_disj : ∀ m n : Fin 5, m ≠ n → Disjoint (B m) (B n) := fun m n hne ↦
    (lt_or_gt_of_ne hne).elim hB_disj_sym fun hgt ↦ (hB_disj_sym hgt).symm
  have htop_notB : ∀ m : Fin 5, p_top ∉ B m := by
    intro m
    fin_cases m
    · exact fun h ↦ Set.disjoint_left.mp hf₀.disjoint_openImage_endpoints h (Or.inl hf₀_0.symm)
    · exact fun h ↦ Set.disjoint_left.mp hf₁.disjoint_openImage_endpoints h (Or.inl hf₁_0.symm)
    · exact fun h ↦ hf₂_open_D h hp_top
    · exact fun h ↦ hT_open_D h hp_top
    · exact fun h ↦ hf_eg_D h hp_top
  have hbot_notB : ∀ m : Fin 5, p_bot ∉ B m := by
    intro m
    fin_cases m
    · exact fun h ↦ Set.disjoint_left.mp hf₀.disjoint_openImage_endpoints h (Or.inr hf₀_1.symm)
    · exact fun h ↦ Set.disjoint_left.mp hf₁.disjoint_openImage_endpoints h (Or.inr hf₁_1.symm)
    · exact fun h ↦ hf₂_open_D h hp_bot
    · exact fun h ↦ hT_open_D h hp_bot
    · exact fun h ↦ hf_eg_D h hp_bot
  have hc_B0 : c ∈ B 0 := ⟨t_c, ht_c, hf₀_tc⟩
  have hd_B1 : d ∈ B 1 := ⟨t_d, ht_d, hf₁_td⟩
  have hg_B2 : g ∈ B 2 := ⟨t_g, ht_g, hf₂_tg⟩
  have he_B3 : e ∈ B 3 := ⟨s_e, hs_e, hseg_se⟩
  have hne_B : ∀ {m n : Fin 5} {x y : Plane}, m ≠ n → x ∈ B m → y ∈ B n → x ≠ y :=
    fun hmn hx hy hEq ↦ Set.disjoint_left.mp (hB_disj _ _ hmn) hx (hEq ▸ hy)
  let uVec : Fin 3 → Plane := ![p_top, p_bot, e]
  let vVec : Fin 3 → Plane := ![c, d, g]
  have hne_pt_e : p_top ≠ e := fun h ↦ htop_notB 3 (h ▸ he_B3)
  have hne_pb_e : p_bot ≠ e := fun h ↦ hbot_notB 3 (h ▸ he_B3)
  have hu_inj : Function.Injective uVec := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> dsimp [uVec] at hEq
    all_goals first
      | rfl
      | exact absurd hEq hp_ne
      | exact absurd hEq.symm hp_ne
      | exact absurd hEq hne_pt_e
      | exact absurd hEq.symm hne_pt_e
      | exact absurd hEq hne_pb_e
      | exact absurd hEq.symm hne_pb_e
  have hv_inj : Function.Injective vVec := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> dsimp [vVec] at hEq
    all_goals first
      | rfl
      | exact absurd hEq (hne_B (by decide) hc_B0 hd_B1)
      | exact absurd hEq (hne_B (by decide) hc_B0 hg_B2)
      | exact absurd hEq (hne_B (by decide) hd_B1 hc_B0)
      | exact absurd hEq (hne_B (by decide) hd_B1 hg_B2)
      | exact absurd hEq (hne_B (by decide) hg_B2 hc_B0)
      | exact absurd hEq (hne_B (by decide) hg_B2 hd_B1)
  have huv_disj : ∀ i j : Fin 3, uVec i ≠ vVec j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [uVec, vVec]
    · exact fun h ↦ htop_notB 0 (h ▸ hc_B0)
    · exact fun h ↦ htop_notB 1 (h ▸ hd_B1)
    · exact fun h ↦ htop_notB 2 (h ▸ hg_B2)
    · exact fun h ↦ hbot_notB 0 (h ▸ hc_B0)
    · exact fun h ↦ hbot_notB 1 (h ▸ hd_B1)
    · exact fun h ↦ hbot_notB 2 (h ▸ hg_B2)
    · exact hne_B (by decide) he_B3 hc_B0
    · exact hne_B (by decide) he_B3 hd_B1
    · exact hne_B (by decide) he_B3 hg_B2
  let arcMat : Fin 3 → Fin 3 → ℝ → Plane := fun i j ↦
    match i, j with
    | 0, 0 => f_ac | 0, 1 => f_ad | 0, 2 => f_ag
    | 1, 0 => f_bc | 1, 1 => f_bd | 1, 2 => f_bg
    | 2, 0 => f_ec | 2, 1 => f_ed | 2, 2 => f_eg
  let F : Plane → Plane → ℝ → Plane := fun u v ↦
    if u = p_top then
      if v = c then f_ac else if v = d then f_ad else f_ag
    else if u = p_bot then
      if v = c then f_bc else if v = d then f_bd else f_bg
    else
      if v = c then f_ec else if v = d then f_ed else f_eg
  have hF : ∀ i j : Fin 3, F (uVec i) (vVec j) = arcMat i j := by
    have hne_pt_pb : p_bot ≠ p_top := hp_ne.symm
    have hne_e_pt : e ≠ p_top := fun h ↦ htop_notB 3 (h ▸ he_B3)
    have hne_e_pb : e ≠ p_bot := fun h ↦ hbot_notB 3 (h ▸ he_B3)
    have hne_dc : d ≠ c := hne_B (by decide) hd_B1 hc_B0
    have hne_gc : g ≠ c := hne_B (by decide) hg_B2 hc_B0
    have hne_gd : g ≠ d := hne_B (by decide) hg_B2 hd_B1
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [F, uVec, vVec, arcMat, hne_pt_pb, hne_e_pt, hne_e_pb, hne_dc, hne_gc, hne_gd]
  have harcs : ∀ i j : Fin 3,
      IsArc (arcMat i j) 0 1 ∧ arcMat i j 0 = uVec i ∧ arcMat i j 1 = vVec j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [arcMat, uVec, vVec]
    · exact ⟨hf_ac.1, hf_ac.2.1.trans hf₀_0, hf_ac.2.2.trans hf₀_tc⟩
    · exact ⟨hf_ad.1, hf_ad.2.1.trans hf₁_0, hf_ad.2.2.trans hf₁_td⟩
    · exact ⟨hf_ag.1, hf_ag.2.1.trans hf₂_0, hf_ag.2.2.trans hf₂_tg⟩
    · exact ⟨hf_bc.1, hf_bc.2.1.trans hf₀_1, hf_bc.2.2.trans hf₀_tc⟩
    · exact ⟨hf_bd.1, hf_bd.2.1.trans hf₁_1, hf_bd.2.2.trans hf₁_td⟩
    · exact ⟨hf_bg.1, hf_bg.2.1.trans hf₂_1, hf_bg.2.2.trans hf₂_tg⟩
    · exact ⟨hf_ce.1.reverseCurve,
        (reverseCurve_left f_ce 0 1).trans (hf_ce.2.2.trans hseg_se),
        (reverseCurve_right f_ce 0 1).trans (hf_ce.2.1.trans (segArc_zero c d))⟩
    · exact ⟨hf_de.1.reverseCurve,
        (reverseCurve_left f_de 0 1).trans (hf_de.2.2.trans hseg_se),
        (reverseCurve_right f_de 0 1).trans (hf_de.2.1.trans (segArc_one c d))⟩
    · exact ⟨hf_eg_arc, hf_eg_0, hf_eg_1⟩
  have hsub_B : ∀ i j : Fin 3, openImage (arcMat i j) 0 1 ⊆ B (k33Bucket i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [arcMat, k33Bucket, B]
    · exact hf_ac_sub
    · exact hf_ad_sub
    · exact hf_ag_sub
    · exact hf_bc_sub
    · exact hf_bd_sub
    · exact hf_bg_sub
    · rw [hf_ec_open]; exact hf_ce_sub
    · rw [hf_ed_open]; exact hf_de_sub
    · exact subset_rfl
  have hnot_in_arc_of_B : ∀ {w : Plane} {m₀ : Fin 5}, w ∈ B m₀ →
      (∀ i j : Fin 3, k33Bucket i j = m₀ → w ∉ openImage (arcMat i j) 0 1) →
      ∀ i j : Fin 3, w ∉ openImage (arcMat i j) 0 1 := by
    intro w m₀ hwB hnot i j hw_in
    by_cases hbm : k33Bucket i j = m₀
    · exact hnot i j hbm hw_in
    · exact Set.disjoint_left.mp (hB_disj _ _ hbm) (hsub_B i j hw_in) hwB
  have hdisj_uv : ∀ i j k : Fin 3,
      uVec k ∉ openImage (arcMat i j) 0 1 ∧ vVec k ∉ openImage (arcMat i j) 0 1 := by
    intro i j k
    constructor
    · fin_cases k
      · exact fun h ↦ htop_notB (k33Bucket i j) (hsub_B i j h)
      · exact fun h ↦ hbot_notB (k33Bucket i j) (hsub_B i j h)
      · exact hnot_in_arc_of_B he_B3 (fun i' j' hb ↦ by
          rcases k33Bucket_eq_three hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show arcMat 2 0 = f_ec from rfl, hf_ec_open, ← hseg_se]; exact he_not_ce
          · rw [show arcMat 2 1 = f_ed from rfl, hf_ed_open, ← hseg_se]; exact he_not_de) i j
    · fin_cases k
      · exact hnot_in_arc_of_B hc_B0 (fun i' j' hb ↦ by
          rcases k33Bucket_eq_zero hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show arcMat 0 0 = f_ac from rfl, ← hf₀_tc]; exact hc_not_ac
          · rw [show arcMat 1 0 = f_bc from rfl, ← hf₀_tc]; exact hc_not_bc) i j
      · exact hnot_in_arc_of_B hd_B1 (fun i' j' hb ↦ by
          rcases k33Bucket_eq_one hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show arcMat 0 1 = f_ad from rfl, ← hf₁_td]; exact hd_not_ad
          · rw [show arcMat 1 1 = f_bd from rfl, ← hf₁_td]; exact hd_not_bd) i j
      · exact hnot_in_arc_of_B hg_B2 (fun i' j' hb ↦ by
          rcases k33Bucket_eq_two hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show arcMat 0 2 = f_ag from rfl, ← hf₂_tg]; exact hg_not_ag
          · rw [show arcMat 1 2 = f_bg from rfl, ← hf₂_tg]; exact hg_not_bg) i j
  have hdisj_pair : ∀ i j i' j' : Fin 3, (i, j) ≠ (i', j') →
      Disjoint (openImage (arcMat i j) 0 1) (openImage (arcMat i' j') 0 1) := by
    intro i j i' j' hne
    by_cases hb : k33Bucket i j = k33Bucket i' j'
    · generalize hm : k33Bucket i j = m
      have hm' : k33Bucket i' j' = m := hb.symm.trans hm
      fin_cases m
      · rcases k33Bucket_eq_zero hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases k33Bucket_eq_zero hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact hdisj_0
        · exact hdisj_0.symm
        · exact absurd rfl hne
      · rcases k33Bucket_eq_one hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases k33Bucket_eq_one hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact hdisj_1
        · exact hdisj_1.symm
        · exact absurd rfl hne
      · rcases k33Bucket_eq_two hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases k33Bucket_eq_two hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact hdisj_2
        · exact hdisj_2.symm
        · exact absurd rfl hne
      · rcases k33Bucket_eq_three hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases k33Bucket_eq_three hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · simpa [arcMat, hf_ec_open, hf_ed_open] using hdisj_3
        · simpa [arcMat, hf_ec_open, hf_ed_open] using hdisj_3.symm
        · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := k33Bucket_eq_four hm
        obtain ⟨rfl, rfl⟩ := k33Bucket_eq_four hm'
        exact absurd rfl hne
    · exact (hB_disj _ _ hb).mono (hsub_B i j) (hsub_B i' j')
  exact ⟨range uVec, range vVec, F,
    isK33Config_of_fin3 hu_inj hv_inj huv_disj hF harcs hdisj_uv hdisj_pair⟩

/-- **Weak Jordan Theorem** (Thomassen's proof, Claim 4): the complement `(intervalImage f a b)ᶜ`
of any circuit `f` on `[a, b]` in `Plane` is disconnected. -/
theorem weak_jordan_theorem_thomassen {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ¬ IsConnected (intervalImage f a b)ᶜ := fun hconn ↦ by
  obtain ⟨U, V, F, hK33⟩ := exists_k33Config_of_isConnected_compl_circuit hf hconn
  exact not_isK33Config hK33

/-- **Weak Jordan Theorem (cuts form, Thomassen's proof)**: for any circuit `f` on `[a, b]`
in `Plane`, there exist two open sets `A, B` cutting `(intervalImage f a b)ᶜ`. -/
theorem exists_cuts_compl_circuit_thomassen {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ∃ A B : Set Plane, Cuts A B (intervalImage f a b)ᶜ := by
  rw [exists_cuts_iff_not_isPreconnected]
  intro hpre
  have hK_cpt : IsCompact (intervalImage f a b) := isCompact_intervalImage hf.continuousOn
  have hK_ne : (intervalImage f a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hf.lt.le, rfl⟩
  obtain ⟨p_right, _, _, _, _, _, _, _, hmax_x, _, _, _⟩ :=
    exists_extremal_coords_of_isCompact hK_cpt hK_ne
  have hne : ((intervalImage f a b)ᶜ).Nonempty :=
    ⟨planePt (coordX p_right + 1) 0, fun hmem ↦ by
      have := hmax_x _ hmem
      simp only [coordX_planePt] at this
      linarith⟩
  exact weak_jordan_theorem_thomassen hf ⟨hne, hpre⟩

end Papers.arxiv_2604_04296
