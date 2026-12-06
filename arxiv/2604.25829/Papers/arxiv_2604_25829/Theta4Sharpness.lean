module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Theta4SharpnessGraph
public import Papers.arxiv_2604_25829.Theta4Bound

import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planarity and Sharpness of $G_k$ for $\mathrm{ex}_{\mathcal{P}}(n, \Theta_4^{\mathrm{ind}})$

Completes **Theorem 1.1 (`\label{theta4}`)** (`main.tex:268-270, 411-538, 567-569`) by proving
topological planarity of the recursive family `thetaFourExtremalGraph k` (`G_k`, `36 * k + 20`
vertices, `96 * k + 48` edges) via an explicit straight-line planar drawing inside `[-100, 100]^2`,
yielding sharpness of the $\frac{8}{3}(n - 2)$ bound for every `n ≥ 20` with `n % 36 = 20`.

* `shell40Pos`: explicit integer grid coordinates in `[-100, 100]^2` for `shell40Graph`
  (matching Figure `\ref{figrTheta4}`), with outer 4-cycle `{A, B, C, D}` at `(±100, ±100)` and
  inner 4-cycle `{xx, yy, zz, ww}` at `(0, ±20), (±20, 0)`.
* `thetaFourPlanarVert`: recursive straight-line complex vertex placement for `G_k`, shrinking
  `G_{k-1}` via `z ↦ ((1 - I) / 10) * z` into `{z | |z.re| + |z.im| ≤ 20}` inside the inner
  4-cycle of `shell40Graph` while every shell $K_4$ open edge stays strictly outside
  `{z | |z.re| + |z.im| ≤ 20}`.
* `isPlanarDrawing_thetaFourExtremalGraph`, `isTopologicallyPlanar_thetaFourExtremalGraph`:
  straight-line `IsPlanarDrawing` and `IsTopologicallyPlanar` for every `k : ℕ`.
* `inducedPlanarExtremalNumber_thetaFour_sharp`, `inducedPlanarExtremalNumber_thetaFour_mod_36`:
  exact sharpness `ex_P(n, Theta_4^ind) = (8 / 3) * (n - 2)` for all `n ≡ 20 (mod 36)`.

## Main declarations

* `shell40Pos`, `thetaFourPlanarVert`.
* `isPlanarDrawing_thetaFourExtremalGraph`, `isTopologicallyPlanar_thetaFourExtremalGraph`.
* `le_inducedPlanarExtremalNumber_thetaFour_sharp`,
  `inducedPlanarExtremalNumber_thetaFour_sharp`, `inducedPlanarExtremalNumber_thetaFour_sharp_real`,
  `inducedPlanarExtremalNumber_thetaFour_mod_36`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 268–270, 411–538 (`Figure \ref{figrTheta4}`), 567–569 (`Theorem \ref{theta4}` sharpness):
  `shell40Pos`, `thetaFourPlanarVert`, `isPlanarDrawing_thetaFourExtremalGraph`,
  `isTopologicallyPlanar_thetaFourExtremalGraph`, `inducedPlanarExtremalNumber_thetaFour_sharp`,
  `inducedPlanarExtremalNumber_thetaFour_mod_36`.

## Formalization notes

None.
-/

public section

open Complex Equiv SimpleGraph
open Computability (intPointToComplex intPointToComplex_injective intPointToComplex_re
  intPointToComplex_im vertexAvoidsOpenEdge not_mem_segment_Ioo_of_vertexAvoidsOpenEdge
  edgesDisjointOpenInteriors disjoint_segment_Ioo_of_edgesDisjointOpenInteriors
  segment_image_Ioo_symm)

namespace Papers.arxiv_2604_25829

section ShellGeometry

/-- Explicit integer coordinates in `[-100, 100]^2` for the 40-vertex shell `shell40Graph`
(`main.tex:411-530`). Outer corners `{A,B,C,D}` sit at `(±100, ±100)` and inner corners
`{xx,yy,zz,ww}` sit at `(0, 20), (20, 0), (0, -20), (-20, 0)`. -/
def shell40Pos : Shell40Vert → ℤ × ℤ
  | .inl u => match u.1 with
    | 0 => (-100, 100) | 1 => (100, 100) | 2 => (100, -100) | 3 => (-100, -100)
    | 4 => (-60, 60) | 5 => (60, 60) | 6 => (60, -60) | 7 => (-60, -60)
    | 8 => (0, 92) | 9 => (0, 80) | 10 => (0, 68)
    | 11 => (68, 0) | 12 => (80, 0) | 13 => (92, 0)
    | 14 => (0, -68) | 15 => (0, -80) | 16 => (0, -92)
    | 17 => (-92, 0) | 18 => (-80, 0) | 19 => (-68, 0)
    | 20 => (-12, 36) | 21 => (-36, 12) | 22 => (-36, 36)
    | 23 => (12, 36) | 24 => (36, 12) | 25 => (36, 36)
    | 26 => (12, -36) | 27 => (36, -12) | 28 => (36, -36)
    | 29 => (-12, -36) | 30 => (-36, -12) | 31 => (-36, -36)
    | 32 => (0, 30) | 33 => (30, 0) | 34 => (0, -30) | 35 => (-30, 0)
    | _ => (0, 0)
  | .inr j => match j.1 with
    | 0 => (0, 20) | 1 => (20, 0) | 2 => (0, -20) | _ => (-20, 0)

private def allShell40Verts : List Shell40Vert :=
  (List.finRange 36).map Sum.inl ++ (List.finRange 4).map Sum.inr

private lemma mem_allShell40Verts (u : Shell40Vert) : u ∈ allShell40Verts := by
  rcases u with u | j
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private lemma shell40Pos_inj_check :
    (allShell40Verts.all fun u ↦ allShell40Verts.all fun v ↦
      !(shell40Pos u == shell40Pos v && u != v)) = true := by
  decide

private lemma shell40Pos_injective : Function.Injective shell40Pos := by
  intro u v huv
  by_contra hne
  have h1 := (List.all_eq_true.mp shell40Pos_inj_check) u (mem_allShell40Verts u)
  have h2 := (List.all_eq_true.mp h1) v (mem_allShell40Verts v)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq] at h2
  rcases h2 with h | h
  · exact h huv
  · exact hne h

private def vertCode : Shell40Vert → ℕ
  | .inl u => u.1
  | .inr j => 36 + j.1

private lemma vertCode_injective : Function.Injective vertCode := by
  rintro (u | i) (v | j) h
  · exact congrArg Sum.inl (Fin.ext h)
  · simp [vertCode] at h; omega
  · simp [vertCode] at h; omega
  · simp [vertCode] at h; exact congrArg Sum.inr (Fin.ext (by omega))

private def canonEdge (u v : Shell40Vert) : ℕ × ℕ :=
  if vertCode u ≤ vertCode v then (vertCode u, vertCode v) else (vertCode v, vertCode u)

private lemma sym2_eq_iff_canonEdge_eq (u₁ v₁ u₂ v₂ : Shell40Vert) :
    s(u₁, v₁) = s(u₂, v₂) ↔ canonEdge u₁ v₁ = canonEdge u₂ v₂ := by
  have hmap : s(u₁, v₁) = s(u₂, v₂) ↔
      s(vertCode u₁, vertCode v₁) = s(vertCode u₂, vertCode v₂) := by
    have hinj := Sym2.map.injective vertCode_injective
    exact ⟨fun h ↦ by simpa only [Sym2.map_mk] using congrArg (Sym2.map vertCode) h,
      fun h ↦ hinj (by simpa only [Sym2.map_mk] using h)⟩
  rw [hmap]
  simp only [Sym2.eq_iff, canonEdge]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private def canonLt (c₁ c₂ : ℕ × ℕ) : Bool :=
  decide (c₁.1 < c₂.1) || (c₁.1 == c₂.1 && decide (c₁.2 < c₂.2))

private lemma canonLt_or_symm {c₁ c₂ : ℕ × ℕ} (hne : c₁ ≠ c₂) :
    canonLt c₁ c₂ = true ∨ canonLt c₂ c₁ = true := by
  rcases c₁ with ⟨a₁, b₁⟩; rcases c₂ with ⟨a₂, b₂⟩
  simp only [canonLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  omega

private def shell40Pts : List (ℤ × ℤ) := allShell40Verts.map shell40Pos

private def shell40Segs : List ((ℕ × ℕ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  shell40DirEdges.map fun (u, v) ↦ (canonEdge u v, shell40Pos u, shell40Pos v)

private def segChunk (i : Fin 5) : List ((ℕ × ℕ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (shell40Segs.drop (20 * i.1)).take 20

private lemma shell40Segs_mem_chunk {s : (ℕ × ℕ) × (ℤ × ℤ) × (ℤ × ℤ)}
    (hs : s ∈ shell40Segs) : ∃ i : Fin 5, s ∈ segChunk i := by
  have heq : shell40Segs =
      segChunk 0 ++ segChunk 1 ++ segChunk 2 ++ segChunk 3 ++ segChunk 4 := by
    decide
  rw [heq] at hs
  simp only [List.mem_append] at hs
  rcases hs with (((h | h) | h) | h) | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]

private lemma shell40_vertex_avoids_chunk :
    ∀ i : Fin 5, ((segChunk i).all fun s ↦
      shell40Pts.all fun w ↦ vertexAvoidsOpenEdge s.2.1 s.2.2 w) = true := by
  decide

private lemma shell40_vertex_notMem_Ioo {u v w : Shell40Vert} (h : shell40Graph.Adj u v) :
    intPointToComplex (shell40Pos w) ∉
      _root_.Path.segment (intPointToComplex (shell40Pos u))
          (intPointToComplex (shell40Pos v)) ''
        Set.Ioo (0 : unitInterval) 1 := by
  have haux : ∀ {a b : Shell40Vert}, (a, b) ∈ shell40DirEdges → a ≠ b →
      intPointToComplex (shell40Pos w) ∉
        _root_.Path.segment (intPointToComplex (shell40Pos a))
            (intPointToComplex (shell40Pos b)) ''
          Set.Ioo (0 : unitInterval) 1 := by
    intro a b hab hne'
    have hne : shell40Pos a ≠ shell40Pos b := shell40Pos_injective.ne hne'
    have hs_mem : (canonEdge a b, shell40Pos a, shell40Pos b) ∈ shell40Segs :=
      List.mem_map_of_mem hab
    obtain ⟨i, hi⟩ := shell40Segs_mem_chunk hs_mem
    have h1 := List.all_eq_true.mp (shell40_vertex_avoids_chunk i) _ hi
    have hcert := List.all_eq_true.mp h1 (shell40Pos w)
      (List.mem_map_of_mem (mem_allShell40Verts w))
    exact not_mem_segment_Ioo_of_vertexAvoidsOpenEdge hne hcert
  have hne := h.ne
  rw [shell40Graph_adj_iff_mem_dirEdges] at h
  rcases h with huv | hvu
  · exact haux huv hne
  · rw [← segment_image_Ioo_symm]
    exact haux hvu hne.symm

private lemma shell40_edges_disjoint_chunk :
    ∀ i : Fin 5, ((segChunk i).all fun s₁ ↦ shell40Segs.all fun s₂ ↦
      !(canonLt s₁.1 s₂.1) || edgesDisjointOpenInteriors s₁.2.1 s₁.2.2 s₂.2.1 s₂.2.2) = true := by
  decide

private lemma shell40_edges_disjoint_Ioo {u₁ v₁ u₂ v₂ : Shell40Vert}
    (h₁ : shell40Graph.Adj u₁ v₁) (h₂ : shell40Graph.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (shell40Pos u₁))
          (intPointToComplex (shell40Pos v₁)) ''
        Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (shell40Pos u₂))
          (intPointToComplex (shell40Pos v₂)) ''
        Set.Ioo (0 : unitInterval) 1) := by
  have hlt_aux : ∀ {a₁ b₁ a₂ b₂ : Shell40Vert},
      (a₁, b₁) ∈ shell40DirEdges → (a₂, b₂) ∈ shell40DirEdges → a₁ ≠ b₁ →
      canonLt (canonEdge a₁ b₁) (canonEdge a₂ b₂) = true →
      Disjoint
        (_root_.Path.segment (intPointToComplex (shell40Pos a₁))
            (intPointToComplex (shell40Pos b₁)) ''
          Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (shell40Pos a₂))
            (intPointToComplex (shell40Pos b₂)) ''
          Set.Ioo (0 : unitInterval) 1) := by
    intro a₁ b₁ a₂ b₂ ha1 ha2 hne1 hlt
    have hs1 : (canonEdge a₁ b₁, shell40Pos a₁, shell40Pos b₁) ∈ shell40Segs :=
      List.mem_map_of_mem ha1
    have hs2 : (canonEdge a₂ b₂, shell40Pos a₂, shell40Pos b₂) ∈ shell40Segs :=
      List.mem_map_of_mem ha2
    obtain ⟨i, hi⟩ := shell40Segs_mem_chunk hs1
    have hdis := List.all_eq_true.mp
      (List.all_eq_true.mp (shell40_edges_disjoint_chunk i) _ hi) _ hs2
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hdis
    have hcert : edgesDisjointOpenInteriors
        (shell40Pos a₁) (shell40Pos b₁) (shell40Pos a₂) (shell40Pos b₂) = true :=
      hdis.resolve_left (by simp [hlt])
    exact disjoint_segment_Ioo_of_edgesDisjointOpenInteriors (shell40Pos_injective.ne hne1) hcert
  have haux : ∀ {a₁ b₁ a₂ b₂ : Shell40Vert},
      (a₁, b₁) ∈ shell40DirEdges → (a₂, b₂) ∈ shell40DirEdges →
      a₁ ≠ b₁ → a₂ ≠ b₂ → s(a₁, b₁) ≠ s(a₂, b₂) →
      Disjoint
        (_root_.Path.segment (intPointToComplex (shell40Pos a₁))
            (intPointToComplex (shell40Pos b₁)) ''
          Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (shell40Pos a₂))
            (intPointToComplex (shell40Pos b₂)) ''
          Set.Ioo (0 : unitInterval) 1) := by
    intro a₁ b₁ a₂ b₂ ha1 ha2 hne1 hne2 hne'
    have hcne : canonEdge a₁ b₁ ≠ canonEdge a₂ b₂ :=
      mt (sym2_eq_iff_canonEdge_eq a₁ b₁ a₂ b₂).mpr hne'
    rcases canonLt_or_symm hcne with hlt | hlt
    · exact hlt_aux ha1 ha2 hne1 hlt
    · exact (hlt_aux ha2 ha1 hne2 hlt).symm
  have hne1 := h₁.ne
  have hne2 := h₂.ne
  rw [shell40Graph_adj_iff_mem_dirEdges] at h₁ h₂
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
  · exact haux h1 h2 hne1 hne2 hne
  · rw [← segment_image_Ioo_symm (intPointToComplex (shell40Pos u₂))
      (intPointToComplex (shell40Pos v₂))]
    exact haux h1 h2 hne1 hne2.symm (by rwa [Sym2.eq_swap (a := v₂)])
  · rw [← segment_image_Ioo_symm (intPointToComplex (shell40Pos u₁))
      (intPointToComplex (shell40Pos v₁))]
    exact haux h1 h2 hne1.symm hne2 (by rwa [Sym2.eq_swap (a := v₁)])
  · rw [← segment_image_Ioo_symm (intPointToComplex (shell40Pos u₁))
        (intPointToComplex (shell40Pos v₁)),
      ← segment_image_Ioo_symm (intPointToComplex (shell40Pos u₂))
        (intPointToComplex (shell40Pos v₂))]
    exact haux h1 h2 hne1.symm hne2.symm (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)])

private def shellK4DirEdges : List (Shell40Vert × Shell40Vert) :=
  shellK4Blocks.flatMap fun (a, b, c, d) ↦ k4Pairs a b c d

private def sepDirs : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

private lemma shell36_pos_norm_check :
    ((List.finRange 36).all fun u ↦
      let p := shell40Pos (.inl u)
      decide (20 < |p.1| + |p.2| ∧ |p.1| ≤ 100 ∧ |p.2| ≤ 100)) = true := by
  decide

private lemma shell36_pos_l1_gt_20 (u : Fin 36) :
    (20 : ℝ) < |((shell40Pos (.inl u)).1 : ℝ)| + |((shell40Pos (.inl u)).2 : ℝ)| ∧
      |((shell40Pos (.inl u)).1 : ℝ)| ≤ 100 ∧ |((shell40Pos (.inl u)).2 : ℝ)| ≤ 100 := by
  have h := (List.all_eq_true.mp shell36_pos_norm_check) u (List.mem_finRange u)
  simp only [decide_eq_true_eq] at h
  exact_mod_cast h

private lemma shellK4DirEdges_sep_check :
    (shellK4DirEdges.all fun (u, v) ↦
      sepDirs.any fun (sx, sy) ↦
        decide (20 ≤ sx * (shell40Pos u).1 + sy * (shell40Pos u).2) &&
        decide (20 ≤ sx * (shell40Pos v).1 + sy * (shell40Pos v).2) &&
        decide (40 < (sx * (shell40Pos u).1 + sy * (shell40Pos u).2) +
          (sx * (shell40Pos v).1 + sy * (shell40Pos v).2))) = true := by
  decide

private lemma mem_shellK4DirEdges_of_adj_inl {u v : Shell40Vert}
    (h : shell40Graph.Adj u v) (hor : (∃ a, u = .inl a) ∨ (∃ b, v = .inl b)) :
    (u, v) ∈ shellK4DirEdges ∨ (v, u) ∈ shellK4DirEdges := by
  rw [shell40Graph_adj_iff_mem_dirEdges] at h
  have hnot : ∀ x y : Shell40Vert, (x, y) ∈ inner4Pairs →
      (∃ a, x = .inl a) → False := by
    intro x y hmem ⟨a, ha⟩
    rw [inner4Pairs_def] at hmem
    simp [ha] at hmem
  have hnot2 : ∀ x y : Shell40Vert, (x, y) ∈ inner4Pairs →
      (∃ b, y = .inl b) → False := by
    intro x y hmem ⟨b, hb⟩
    rw [inner4Pairs_def] at hmem
    simp [hb] at hmem
  rw [shell40DirEdges_def] at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | (h | h)
  · exact Or.inl h
  · exfalso; rcases hor with h1 | h2
    · exact hnot u v h h1
    · exact hnot2 u v h h2
  · exact Or.inr h
  · exfalso; rcases hor with h1 | h2
    · exact hnot2 v u h h1
    · exact hnot v u h h2

private lemma shellK4_segment_Ioo_l1_gt_20 {u v : Shell40Vert}
    (hmem : (u, v) ∈ shellK4DirEdges ∨ (v, u) ∈ shellK4DirEdges)
    {z : ℂ} (hz : z ∈ _root_.Path.segment (intPointToComplex (shell40Pos u))
      (intPointToComplex (shell40Pos v)) '' Set.Ioo (0 : unitInterval) 1) :
    20 < |z.re| + |z.im| := by
  have haux : ∀ {a b : Shell40Vert} {z' : ℂ}, (a, b) ∈ shellK4DirEdges →
      z' ∈ _root_.Path.segment (intPointToComplex (shell40Pos a))
        (intPointToComplex (shell40Pos b)) '' Set.Ioo (0 : unitInterval) 1 →
      20 < |z'.re| + |z'.im| := by
    intro a b z' hab ⟨t, ⟨ht0, ht1⟩, htz⟩
    have hchk := (List.all_eq_true.mp shellK4DirEdges_sep_check) (a, b) hab
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.exists] at hchk
    rcases hchk with ⟨sx, sy, hsdir, ⟨ha20, hb20⟩, hsum40⟩
    have ⟨hsx, hsy⟩ : |sx| ≤ 1 ∧ |sy| ≤ 1 := by
      simp only [sepDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsdir
      rcases hsdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hsxR : |(sx : ℝ)| ≤ 1 := by exact_mod_cast hsx
    have hsyR : |(sy : ℝ)| ≤ 1 := by exact_mod_cast hsy
    have haR : (20 : ℝ) ≤ (sx : ℝ) * ((shell40Pos a).1 : ℝ) +
        (sy : ℝ) * ((shell40Pos a).2 : ℝ) := by exact_mod_cast ha20
    have hbR : (20 : ℝ) ≤ (sx : ℝ) * ((shell40Pos b).1 : ℝ) +
        (sy : ℝ) * ((shell40Pos b).2 : ℝ) := by exact_mod_cast hb20
    have hsumR : (40 : ℝ) <
        ((sx : ℝ) * ((shell40Pos a).1 : ℝ) + (sy : ℝ) * ((shell40Pos a).2 : ℝ)) +
        ((sx : ℝ) * ((shell40Pos b).1 : ℝ) + (sy : ℝ) * ((shell40Pos b).2 : ℝ)) := by
      exact_mod_cast hsum40
    have hre : z'.re = (1 - (t : ℝ)) * ((shell40Pos a).1 : ℝ) +
        (t : ℝ) * ((shell40Pos b).1 : ℝ) := by
      rw [← htz, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, intPointToComplex_re, sub_zero, zero_mul]
    have him : z'.im = (1 - (t : ℝ)) * ((shell40Pos a).2 : ℝ) +
        (t : ℝ) * ((shell40Pos b).2 : ℝ) := by
      rw [← htz, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, intPointToComplex_im, zero_mul, add_zero]
    have hdot : (sx : ℝ) * z'.re + (sy : ℝ) * z'.im =
        (1 - (t : ℝ)) * ((sx : ℝ) * ((shell40Pos a).1 : ℝ) + (sy : ℝ) * ((shell40Pos a).2 : ℝ)) +
        (t : ℝ) * ((sx : ℝ) * ((shell40Pos b).1 : ℝ) + (sy : ℝ) * ((shell40Pos b).2 : ℝ)) := by
      rw [hre, him]; ring
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (0 : ℝ) < 1 - (t : ℝ) := sub_pos.mpr ht1
    have hdot_gt : 20 < (sx : ℝ) * z'.re + (sy : ℝ) * z'.im := by
      rw [hdot]
      by_cases hA : 20 < (sx : ℝ) * ((shell40Pos a).1 : ℝ) + (sy : ℝ) * ((shell40Pos a).2 : ℝ)
      · nlinarith
      · nlinarith
    have hmul : ∀ s x : ℝ, |s| ≤ 1 → s * x ≤ |x| := fun s x hs ↦
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    have h1 := hmul _ z'.re hsxR
    have h2 := hmul _ z'.im hsyR
    linarith
  rcases hmem with h | h
  · exact haux h hz
  · rw [← segment_image_Ioo_symm] at hz
    exact haux h hz

end ShellGeometry

section PlanarDrawing

private noncomputable def shrinkMap (z : ℂ) : ℂ := ((1 - Complex.I) / 10 : ℂ) * z

private lemma shrinkMap_re_im (z : ℂ) :
    (shrinkMap z).re = (z.re + z.im) / 10 ∧ (shrinkMap z).im = (z.im - z.re) / 10 := by
  simp only [shrinkMap, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma shrinkMap_injective : Function.Injective shrinkMap := by
  have hne : ((1 - Complex.I) / 10 : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      sub_zero, Complex.zero_re] at hre
    norm_num at hre
  exact mul_right_injective₀ hne

private lemma shrinkMap_segment (a b : ℂ) (t : unitInterval) :
    _root_.Path.segment (shrinkMap a) (shrinkMap b) t =
      shrinkMap (_root_.Path.segment a b t) := by
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  simp only [shrinkMap, Complex.real_smul]
  ring

private lemma shrinkMap_l1_le_20 {z : ℂ} (hre : |z.re| ≤ 100) (him : |z.im| ≤ 100) :
    |(shrinkMap z).re| + |(shrinkMap z).im| ≤ 20 := by
  obtain ⟨hr, hi⟩ := shrinkMap_re_im z
  rw [hr, hi]
  have hrx := abs_le.mp hre
  have hiy := abs_le.mp him
  rw [abs_div, abs_div, show |(10 : ℝ)| = 10 by norm_num]
  have h1 : |z.re + z.im| + |z.im - z.re| ≤ 200 := by
    rcases abs_cases (z.re + z.im) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
    rcases abs_cases (z.im - z.re) with ⟨hB, _⟩ | ⟨hB, _⟩ <;>
    linarith
  linarith

private lemma segment_l1_le_20 {a b : ℂ} (ha : |a.re| + |a.im| ≤ 20)
    (hb : |b.re| + |b.im| ≤ 20) (t : unitInterval) :
    |(_root_.Path.segment a b t).re| + |(_root_.Path.segment a b t).im| ≤ 20 := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have hre : ((1 - (t : ℝ)) • a + (t : ℝ) • b).re =
      (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by simp
  have him : ((1 - (t : ℝ)) • a + (t : ℝ) • b).im =
      (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by simp
  rw [hre, him]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h1 : |(1 - (t : ℝ)) * a.re + (t : ℝ) * b.re| ≤
      (1 - (t : ℝ)) * |a.re| + (t : ℝ) * |b.re| := by
    calc |(1 - (t : ℝ)) * a.re + (t : ℝ) * b.re|
        ≤ |(1 - (t : ℝ)) * a.re| + |(t : ℝ) * b.re| := abs_add_le _ _
      _ = (1 - (t : ℝ)) * |a.re| + (t : ℝ) * |b.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
  have h2 : |(1 - (t : ℝ)) * a.im + (t : ℝ) * b.im| ≤
      (1 - (t : ℝ)) * |a.im| + (t : ℝ) * |b.im| := by
    calc |(1 - (t : ℝ)) * a.im + (t : ℝ) * b.im|
        ≤ |(1 - (t : ℝ)) * a.im| + |(t : ℝ) * b.im| := abs_add_le _ _
      _ = (1 - (t : ℝ)) * |a.im| + (t : ℝ) * |b.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
  nlinarith

private lemma shrinkMap_corner (j : Fin 4) :
    shrinkMap (intPointToComplex (shell40Pos (.inl (Fin.castLE (by decide) j)))) =
      intPointToComplex (shell40Pos (.inr j)) := by
  fin_cases j <;>
  · apply Complex.ext
    · rw [(shrinkMap_re_im _).1, intPointToComplex_re, intPointToComplex_im,
        intPointToComplex_re]
      dsimp only [shell40Pos, Fin.castLE]; norm_num
    · rw [(shrinkMap_re_im _).2, intPointToComplex_re, intPointToComplex_im,
        intPointToComplex_im]
      dsimp only [shell40Pos, Fin.castLE]; norm_num

/-- Explicit recursive straight-line complex vertex placement for `thetaFourExtremalGraph k`. -/
noncomputable def thetaFourPlanarVert : (k : ℕ) → ThetaFourVert k → ℂ
  | 0, u => intPointToComplex (shell40Pos (.inl (Fin.castLE (by decide) u)))
  | _ + 1, .inl u => intPointToComplex (shell40Pos (.inl u))
  | k + 1, .inr x => shrinkMap (thetaFourPlanarVert k x)

private lemma thetaFourPlanarVert_box (k : ℕ) (u : ThetaFourVert k) :
    |(thetaFourPlanarVert k u).re| ≤ 100 ∧ |(thetaFourPlanarVert k u).im| ≤ 100 := by
  induction k with
  | zero =>
    have hb := (shell36_pos_l1_gt_20 (Fin.castLE (by decide) u)).2
    simpa [thetaFourPlanarVert, intPointToComplex_re, intPointToComplex_im] using hb
  | succ k ih =>
    rcases u with u' | x
    · have hb := (shell36_pos_l1_gt_20 u').2
      simpa [thetaFourPlanarVert, intPointToComplex_re, intPointToComplex_im] using hb
    · obtain ⟨hx1, hx2⟩ := ih x
      have hl1 := shrinkMap_l1_le_20 hx1 hx2
      have ha1 : 0 ≤ |(shrinkMap (thetaFourPlanarVert k x)).re| := abs_nonneg _
      have ha2 : 0 ≤ |(shrinkMap (thetaFourPlanarVert k x)).im| := abs_nonneg _
      change |(shrinkMap (thetaFourPlanarVert k x)).re| ≤ 100 ∧
        |(shrinkMap (thetaFourPlanarVert k x)).im| ≤ 100
      constructor <;> linarith

private lemma thetaFourPlanarVert_l1_inr (k : ℕ) (x : ThetaFourVert k) :
    |(thetaFourPlanarVert (k + 1) (.inr x)).re| +
      |(thetaFourPlanarVert (k + 1) (.inr x)).im| ≤ 20 := by
  obtain ⟨h1, h2⟩ := thetaFourPlanarVert_box k x
  exact shrinkMap_l1_le_20 h1 h2

private lemma thetaFourPlanarVert_inl_l1_gt_20 (k : ℕ) (u : Fin 36) :
    20 < |(thetaFourPlanarVert (k + 1) (.inl u)).re| +
      |(thetaFourPlanarVert (k + 1) (.inl u)).im| := by
  have h := (shell36_pos_l1_gt_20 u).1
  simpa [thetaFourPlanarVert, intPointToComplex_re, intPointToComplex_im] using h

private lemma thetaFourPlanarVert_outerCorner (k : ℕ) (j : Fin 4) :
    thetaFourPlanarVert k (thetaFourOuterCorner k j) =
      intPointToComplex (shell40Pos (.inl (Fin.castLE (by decide) j))) := by
  cases k <;> rfl

private lemma thetaFourPlanarVert_shell40Embedding (k : ℕ) (z : Shell40Vert) :
    thetaFourPlanarVert (k + 1) (shell40Embedding k z) = intPointToComplex (shell40Pos z) := by
  rcases z with u | j
  · simp [shell40Embedding_inl, thetaFourPlanarVert]
  · simp only [shell40Embedding_inr, thetaFourPlanarVert]
    rw [thetaFourPlanarVert_outerCorner, shrinkMap_corner]

private lemma shell40Embedding_adj_to_shell40 {k : ℕ}
    {u v : Fin 36 ⊕ ThetaFourVert k} (h : (thetaFourExtremalGraph (k + 1)).Adj u v)
    (hor : (∃ a, u = .inl a) ∨ (∃ b, v = .inl b)) :
    ∃ (u₀ v₀ : Shell40Vert),
      shell40Embedding k u₀ = u ∧ shell40Embedding k v₀ = v ∧
      shell40Graph.Adj u₀ v₀ ∧ ((u₀, v₀) ∈ shellK4DirEdges ∨ (v₀, u₀) ∈ shellK4DirEdges) := by
  rcases u with a | x <;> rcases v with b | y
  · refine ⟨.inl a, .inl b, shell40Embedding_inl k a, shell40Embedding_inl k b, h, ?_⟩
    exact mem_shellK4DirEdges_of_adj_inl h (Or.inl ⟨a, rfl⟩)
  · simp only [thetaFourExtremalGraph_succ_adj_inl_inr] at h
    rcases h with ⟨j, rfl, hadj⟩
    refine ⟨.inl a, .inr j, shell40Embedding_inl k a, shell40Embedding_inr k j, hadj, ?_⟩
    exact mem_shellK4DirEdges_of_adj_inl hadj (Or.inl ⟨a, rfl⟩)
  · simp only [thetaFourExtremalGraph_succ_adj_inr_inl] at h
    rcases h with ⟨j, rfl, hadj⟩
    refine ⟨.inr j, .inl b, shell40Embedding_inr k j, shell40Embedding_inl k b, hadj, ?_⟩
    exact mem_shellK4DirEdges_of_adj_inl hadj (Or.inr ⟨b, rfl⟩)
  · exfalso
    rcases hor with ⟨_, h1⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2

private lemma isPlanarDrawing_thetaFour_zero :
    (thetaFourExtremalGraph 0).IsPlanarDrawing (thetaFourPlanarVert 0)
      (fun u v _ ↦ _root_.Path.segment (thetaFourPlanarVert 0 u) (thetaFourPlanarVert 0 v)) := by
  let f : g0Graph ↪g shell40Graph :=
    { toFun := fun u ↦ .inl (Fin.castLE (by decide) u)
      inj' := fun _ _ h ↦ Fin.castLE_injective (by decide) (Sum.inl_injective h)
      map_rel_iff' := Iff.rfl }
  have hν : Function.Injective (thetaFourPlanarVert 0) := fun u v huv ↦
    f.injective (shell40Pos_injective (intPointToComplex_injective huv))
  refine isPlanarDrawing_iff.mpr ⟨hν,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
    fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w
    exact shell40_vertex_notMem_Ioo (f.map_rel_iff.mpr h)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine shell40_edges_disjoint_Ioo (f.map_rel_iff.mpr h₁) (f.map_rel_iff.mpr h₂) ?_
    intro heq; apply hne
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [f.injective h1, f.injective h2]
    · rw [f.injective h1, f.injective h2, Sym2.eq_swap]

private lemma isPlanarDrawing_thetaFour_succ (k : ℕ)
    (ih : (thetaFourExtremalGraph k).IsPlanarDrawing (thetaFourPlanarVert k)
      (fun u v _ ↦ _root_.Path.segment (thetaFourPlanarVert k u) (thetaFourPlanarVert k v))) :
    (thetaFourExtremalGraph (k + 1)).IsPlanarDrawing (thetaFourPlanarVert (k + 1))
      (fun u v _ ↦ _root_.Path.segment
        (thetaFourPlanarVert (k + 1) u) (thetaFourPlanarVert (k + 1) v)) := by
  let ν : Fin 36 ⊕ ThetaFourVert k → ℂ := thetaFourPlanarVert (k + 1)
  have hν : Function.Injective ν := by
    rintro (u | x) (v | y) huv
    · exact congrArg Sum.inl (Sum.inl_injective
        (shell40Pos_injective (intPointToComplex_injective huv)))
    · exfalso
      have hu := thetaFourPlanarVert_inl_l1_gt_20 k u
      have hy := thetaFourPlanarVert_l1_inr k y
      have huv' : thetaFourPlanarVert (k + 1) (.inl u) = thetaFourPlanarVert (k + 1) (.inr y) := huv
      rw [huv'] at hu
      linarith
    · exfalso
      have hv := thetaFourPlanarVert_inl_l1_gt_20 k v
      have hx := thetaFourPlanarVert_l1_inr k x
      have huv' : thetaFourPlanarVert (k + 1) (.inr x) = thetaFourPlanarVert (k + 1) (.inl v) := huv
      rw [← huv'] at hv
      linarith
    · exact congrArg Sum.inr (ih.injective_vertex (shrinkMap_injective huv))
  refine isPlanarDrawing_iff.mpr ⟨hν,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
    fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w
    have hcase_shell_vert :
        ∀ {a b : Fin 36 ⊕ ThetaFourVert k},
          (thetaFourExtremalGraph (k + 1)).Adj a b →
          ((∃ u', a = .inl u') ∨ (∃ v', b = .inl v')) →
          thetaFourPlanarVert (k + 1) w ∉
            _root_.Path.segment (thetaFourPlanarVert (k + 1) a)
              (thetaFourPlanarVert (k + 1) b) '' Set.Ioo (0 : unitInterval) 1 := by
      intro a b hab hor
      obtain ⟨u₀, v₀, hu₀, hv₀, hadj, hk4⟩ := shell40Embedding_adj_to_shell40 hab hor
      rcases w with c | z
      · have hw0 : shell40Embedding k (.inl c) = .inl c := shell40Embedding_inl k c
        rw [← hu₀, ← hv₀, ← hw0, thetaFourPlanarVert_shell40Embedding,
          thetaFourPlanarVert_shell40Embedding, thetaFourPlanarVert_shell40Embedding]
        exact shell40_vertex_notMem_Ioo hadj
      · intro hmem
        rw [← hu₀, ← hv₀, thetaFourPlanarVert_shell40Embedding,
          thetaFourPlanarVert_shell40Embedding] at hmem
        have hgt := shellK4_segment_Ioo_l1_gt_20 hk4 hmem
        have hle := thetaFourPlanarVert_l1_inr k z
        linarith
    rcases u with a | x <;> rcases v with b | y
    · exact hcase_shell_vert h (Or.inl ⟨a, rfl⟩)
    · exact hcase_shell_vert h (Or.inl ⟨a, rfl⟩)
    · exact hcase_shell_vert h (Or.inr ⟨b, rfl⟩)
    · rcases w with c | z
      · rintro ⟨t, _, htz⟩
        have hle := segment_l1_le_20 (thetaFourPlanarVert_l1_inr k x)
          (thetaFourPlanarVert_l1_inr k y) t
        have hgt := thetaFourPlanarVert_inl_l1_gt_20 k c
        rw [← htz] at hgt
        linarith
      · rintro ⟨t, ht, htz⟩
        change _root_.Path.segment (shrinkMap (thetaFourPlanarVert k x))
          (shrinkMap (thetaFourPlanarVert k y)) t = shrinkMap (thetaFourPlanarVert k z) at htz
        rw [shrinkMap_segment] at htz
        exact ih.vertex_notMem_image_Ioo h z ⟨t, ht, shrinkMap_injective htz⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hcase_shell_shell :
        ∀ {a₁ b₁ a₂ b₂ : Fin 36 ⊕ ThetaFourVert k},
          (thetaFourExtremalGraph (k + 1)).Adj a₁ b₁ →
          (thetaFourExtremalGraph (k + 1)).Adj a₂ b₂ →
          s(a₁, b₁) ≠ s(a₂, b₂) →
          ((∃ u, a₁ = .inl u) ∨ (∃ v, b₁ = .inl v)) →
          ((∃ u, a₂ = .inl u) ∨ (∃ v, b₂ = .inl v)) →
          Disjoint
            (_root_.Path.segment (thetaFourPlanarVert (k + 1) a₁)
                (thetaFourPlanarVert (k + 1) b₁) '' Set.Ioo (0 : unitInterval) 1)
            (_root_.Path.segment (thetaFourPlanarVert (k + 1) a₂)
                (thetaFourPlanarVert (k + 1) b₂) '' Set.Ioo (0 : unitInterval) 1) := by
      intro a₁ b₁ a₂ b₂ ha1 ha2 hne' hor1 hor2
      obtain ⟨u₀, v₀, hu₀, hv₀, hadj1, _⟩ := shell40Embedding_adj_to_shell40 ha1 hor1
      obtain ⟨u₀', v₀', hu₀', hv₀', hadj2, _⟩ := shell40Embedding_adj_to_shell40 ha2 hor2
      have hne0 : s(u₀, v₀) ≠ s(u₀', v₀') := by
        intro heq; apply hne'
        rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : a₁ = a₂ := hu₀.symm.trans ((congrArg (shell40Embedding k) hA).trans hu₀')
          have hB' : b₁ = b₂ := hv₀.symm.trans ((congrArg (shell40Embedding k) hB).trans hv₀')
          rw [hA', hB']
        · have hA' : a₁ = b₂ := hu₀.symm.trans ((congrArg (shell40Embedding k) hA).trans hv₀')
          have hB' : b₁ = a₂ := hv₀.symm.trans ((congrArg (shell40Embedding k) hB).trans hu₀')
          rw [hA', hB', Sym2.eq_swap]
      rw [← hu₀, ← hv₀, ← hu₀', ← hv₀', thetaFourPlanarVert_shell40Embedding,
        thetaFourPlanarVert_shell40Embedding, thetaFourPlanarVert_shell40Embedding,
        thetaFourPlanarVert_shell40Embedding]
      exact shell40_edges_disjoint_Ioo hadj1 hadj2 hne0
    have hcase_shell_inr :
        ∀ {a₁ b₁ : Fin 36 ⊕ ThetaFourVert k} {x₂ y₂ : ThetaFourVert k},
          (thetaFourExtremalGraph (k + 1)).Adj a₁ b₁ →
          ((∃ u, a₁ = .inl u) ∨ (∃ v, b₁ = .inl v)) →
          Disjoint
            (_root_.Path.segment (thetaFourPlanarVert (k + 1) a₁)
                (thetaFourPlanarVert (k + 1) b₁) '' Set.Ioo (0 : unitInterval) 1)
            (_root_.Path.segment (thetaFourPlanarVert (k + 1) (.inr x₂))
                (thetaFourPlanarVert (k + 1) (.inr y₂)) '' Set.Ioo (0 : unitInterval) 1) := by
      intro a₁ b₁ x₂ y₂ ha1 hor1
      obtain ⟨u₀, v₀, hu₀, hv₀, _, hk4⟩ := shell40Embedding_adj_to_shell40 ha1 hor1
      refine Set.disjoint_left.mpr fun z hz1 ⟨t₂, _, htz2⟩ ↦ ?_
      rw [← hu₀, ← hv₀, thetaFourPlanarVert_shell40Embedding,
        thetaFourPlanarVert_shell40Embedding] at hz1
      have hgt := shellK4_segment_Ioo_l1_gt_20 hk4 hz1
      have hle := segment_l1_le_20 (thetaFourPlanarVert_l1_inr k x₂)
        (thetaFourPlanarVert_l1_inr k y₂) t₂
      rw [htz2] at hle
      linarith
    have hsplit : ∀ a b : Fin 36 ⊕ ThetaFourVert k,
        ((∃ u, a = .inl u) ∨ (∃ v, b = .inl v)) ∨ ∃ x y, a = .inr x ∧ b = .inr y := by
      rintro (a | x) (b | y)
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inl (Or.inr ⟨b, rfl⟩)
      · exact Or.inr ⟨x, y, rfl, rfl⟩
    rcases hsplit u₁ v₁ with hor1 | ⟨x₁, y₁, rfl, rfl⟩ <;>
    rcases hsplit u₂ v₂ with hor2 | ⟨x₂, y₂, rfl, rfl⟩
    · exact hcase_shell_shell h₁ h₂ hne hor1 hor2
    · exact hcase_shell_inr h₁ hor1
    · exact (hcase_shell_inr h₂ hor2).symm
    · refine Set.disjoint_left.mpr ?_
      rintro z ⟨t₁, ht₁, htz1⟩ ⟨t₂, ht₂, htz2⟩
      change _root_.Path.segment (shrinkMap (thetaFourPlanarVert k x₁))
        (shrinkMap (thetaFourPlanarVert k y₁)) t₁ = z at htz1
      change _root_.Path.segment (shrinkMap (thetaFourPlanarVert k x₂))
        (shrinkMap (thetaFourPlanarVert k y₂)) t₂ = z at htz2
      rw [shrinkMap_segment] at htz1 htz2
      have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := fun heq ↦ hne (by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap)
      exact Set.disjoint_left.mp (ih.disjoint_image_Ioo h₁ h₂ hne') ⟨t₁, ht₁, rfl⟩
        ⟨t₂, ht₂, shrinkMap_injective (htz2.trans htz1.symm)⟩

/-- Explicit straight-line planar drawing in `ℂ` for every graph `thetaFourExtremalGraph k` in
the family $G_k$ (`main.tex:411-538, 567-569`). -/
theorem isPlanarDrawing_thetaFourExtremalGraph (k : ℕ) :
    (thetaFourExtremalGraph k).IsPlanarDrawing (thetaFourPlanarVert k)
      (fun u v _ ↦ _root_.Path.segment (thetaFourPlanarVert k u) (thetaFourPlanarVert k v)) := by
  induction k with
  | zero => exact isPlanarDrawing_thetaFour_zero
  | succ k ih => exact isPlanarDrawing_thetaFour_succ k ih

/-- Every graph `thetaFourExtremalGraph k` in the extremal family $G_k$ is topologically planar
(`main.tex:567-569`). -/
theorem isTopologicallyPlanar_thetaFourExtremalGraph (k : ℕ) :
    (thetaFourExtremalGraph k).IsTopologicallyPlanar :=
  (isPlanarDrawing_thetaFourExtremalGraph k).isTopologicallyPlanar

end PlanarDrawing

section Sharpness

/-- Lower bound for **Theorem 1.1 (`\label{theta4}`)** sharpness (`main.tex:269, 567-569`):
`96 * k + 48 ≤ inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph`. -/
theorem le_inducedPlanarExtremalNumber_thetaFour_sharp (k : ℕ) :
    96 * k + 48 ≤ inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph :=
  le_inducedPlanarExtremalNumber_of_exists (natCard_thetaFourVert k)
    (isTopologicallyPlanar_thetaFourExtremalGraph k)
    (isInducedSubgraphFree_thetaFour_thetaFourExtremalGraph k)
    (thetaFourExtremalGraph_ncard_edgeSet k).ge

/-- Exact integer equality for **Theorem 1.1 (`\label{theta4}`)** sharpness:
`3 * inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph = 8 * ((36 * k + 20) - 2)`. -/
theorem inducedPlanarExtremalNumber_thetaFour_sharp (k : ℕ) :
    3 * inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph = 8 * ((36 * k + 20) - 2) := by
  have hlo := le_inducedPlanarExtremalNumber_thetaFour_sharp k
  have hhi := inducedPlanarExtremalNumber_thetaFour_le (by omega : 5 ≤ 36 * k + 20)
  omega

/-- Real-division equality for **Theorem 1.1 (`\label{theta4}`)** sharpness:
`(inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph : ℝ) =
(8 : ℝ) / 3 * (((36 * k + 20 : ℕ) : ℝ) - 2)`. -/
theorem inducedPlanarExtremalNumber_thetaFour_sharp_real (k : ℕ) :
    (inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph : ℝ) =
      (8 : ℝ) / 3 * (((36 * k + 20 : ℕ) : ℝ) - 2) := by
  have h := inducedPlanarExtremalNumber_thetaFour_sharp k
  have hr : (3 : ℝ) * (inducedPlanarExtremalNumber (36 * k + 20) thetaFourGraph : ℝ) =
      8 * (((36 * k + 20) - 2 : ℕ) : ℝ) := by exact_mod_cast h
  have hcast : (((36 * k + 20) - 2 : ℕ) : ℝ) = ((36 * k + 20 : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast] at hr
  linarith

/-- Residue-class formulation of **Theorem 1.1 (`\label{theta4}`)** sharpness matching
`main.tex:268-270`: for every `n` with `n % 36 = 20` (hence `20 ≤ n`),
`ex_P(n, Theta_4^ind) = (8 / 3) * (n - 2)`. -/
theorem inducedPlanarExtremalNumber_thetaFour_mod_36 {n : ℕ} (hmod : n % 36 = 20) :
    3 * inducedPlanarExtremalNumber n thetaFourGraph = 8 * (n - 2) ∧
      (inducedPlanarExtremalNumber n thetaFourGraph : ℝ) = (8 : ℝ) / 3 * ((n : ℝ) - 2) := by
  have hn_eq : n = 36 * (n / 36) + 20 := by
    have := Nat.div_add_mod n 36
    omega
  rw [hn_eq]
  exact ⟨inducedPlanarExtremalNumber_thetaFour_sharp (n / 36),
    inducedPlanarExtremalNumber_thetaFour_sharp_real (n / 36)⟩

end Sharpness

end Papers.arxiv_2604_25829
