module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.Defs
import Mathlib.Tactic

/-!
# Geometry of the Canonical Regular Icosahedron

Face normals, opposite face involution, edge-length verification, Galois conjugates of normals,
linear face forms, face intervals, and the separation predicate for real `3 × 3` matrices.

## Main declarations

- `Papers.arxiv_2611_11577.conjCode`, `evConj`: conjugation on `ℤ[φ]` coordinates.
- `Papers.arxiv_2611_11577.normalCode`, `normal`, `normalConjCode`, `normalConj`:
  outward-oriented face normals `n₀, ..., n₉` and their Galois conjugates `n₀', ..., n₉'`.
- `Papers.arxiv_2611_11577.oppFace`, `face_neg_eq`: opposite-face involution
  `F_{10+i} = -F_i`.
- `Papers.arxiv_2611_11577.normal_dot_vertex`, `normal_dot_mem_face`: plane equations
  `n_i · x = φ ^ 2` for `F_i`.
- `Papers.arxiv_2611_11577.face_is_pairwise_adjacent`: all edges of every face have
  length `2`.
- `Papers.arxiv_2611_11577.faceForm`, `faceInterval`, `Separates`: linear forms
  `n_i'ᵀ A v_{ik}`, face intervals `J_i(A)`, and the separation predicate
  `(⋂ i, J_i(A)) = ∅`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 2
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- Ring conjugation on `ℤ × ℤ` representing `a + b φ ↦ (a + b) - b φ`. -/
def conjCode (x : ℤ × ℤ) : ℤ × ℤ := (x.1 + x.2, -x.2)

theorem conjCode_def : conjCode = fun x ↦ (x.1 + x.2, -x.2) := by
  unfold conjCode; rfl

@[simp]
theorem conjCode_apply (x : ℤ × ℤ) : conjCode x = (x.1 + x.2, -x.2) := by
  unfold conjCode; rfl

/-- Conjugate evaluation `a + b φ'` in `ℝ`, where `φ' = Real.goldenConj = (1 - √5) / 2`. -/
noncomputable def evConj (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.goldenConj

theorem evConj_def : evConj = fun x ↦ (x.1 : ℝ) + (x.2 : ℝ) * Real.goldenConj := by
  unfold evConj; rfl

@[simp]
theorem evConj_apply (x : ℤ × ℤ) :
    evConj x = (x.1 : ℝ) + (x.2 : ℝ) * Real.goldenConj := by
  unfold evConj; rfl

/-- Conjugate evaluation coincides with `ev` composed with `conjCode`. -/
theorem evConj_eq_ev_conjCode (x : ℤ × ℤ) : evConj x = ev (conjCode x) := by
  have hsum : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have hconj : Real.goldenConj = 1 - φ := by
    rw [φ_def]
    linarith
  simp only [evConj_apply, conjCode_apply, ev_apply, Int.cast_add, Int.cast_neg, hconj]
  ring

private theorem ev_neg (x : ℤ × ℤ) : -ev x = ev (-x.1, -x.2) := by
  simp only [ev_apply, Int.cast_neg]
  ring

private theorem ev_add (x y : ℤ × ℤ) : ev x + ev y = ev (x.1 + y.1, x.2 + y.2) := by
  simp only [ev_apply, Int.cast_add]
  ring

private theorem ev_sub (x y : ℤ × ℤ) : ev x - ev y = ev (x.1 - y.1, x.2 - y.2) := by
  simp only [ev_apply, Int.cast_sub]
  ring

private theorem ev_mul (x y : ℤ × ℤ) :
    ev x * ev y = ev (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2) := by
  simp only [ev_apply, Int.cast_add, Int.cast_mul]
  calc
    ((x.1 : ℝ) + (x.2 : ℝ) * φ) * ((y.1 : ℝ) + (y.2 : ℝ) * φ)
        = (x.1 : ℝ) * (y.1 : ℝ) + ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * φ
          + (x.2 : ℝ) * (y.2 : ℝ) * φ ^ 2 := by ring
    _ = (x.1 : ℝ) * (y.1 : ℝ) + ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * φ
          + (x.2 : ℝ) * (y.2 : ℝ) * (φ + 1) := by rw [φ_sq]
    _ = (x.1 : ℝ) * (y.1 : ℝ) + (x.2 : ℝ) * (y.2 : ℝ)
          + ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)
            + (x.2 : ℝ) * (y.2 : ℝ)) * φ := by
      ring

private def zphiAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

private def zphiSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)

private def zphiMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private theorem ev_zphiAdd (x y : ℤ × ℤ) : ev x + ev y = ev (zphiAdd x y) := by
  unfold zphiAdd; exact ev_add x y

private theorem ev_zphiSub (x y : ℤ × ℤ) : ev x - ev y = ev (zphiSub x y) := by
  unfold zphiSub; exact ev_sub x y

private theorem ev_zphiMul (x y : ℤ × ℤ) : ev x * ev y = ev (zphiMul x y) := by
  unfold zphiMul; exact ev_mul x y

/-- Integer-golden-ratio coordinates for the 10 representative face normals `n₀, ..., n₉`
corresponding to `faceIdx 0, ..., 9`. -/
def normalCode : Fin 10 → Fin 3 → ℤ × ℤ :=
  ![ ![(-1, 1), (0, 0),  (0, 1)],
     ![(1, -1), (0, 0),  (0, 1)],
     ![(1, 0),  (1, 0),  (1, 0)],
     ![(-1, 0), (1, 0),  (1, 0)],
     ![(0, 0),  (0, 1),  (-1, 1)],
     ![(1, 0),  (1, 0),  (-1, 0)],
     ![(-1, 0), (1, 0),  (-1, 0)],
     ![(0, 0),  (0, 1),  (1, -1)],
     ![(0, 1),  (-1, 1), (0, 0)],
     ![(0, 1),  (1, -1), (0, 0)] ]

theorem normalCode_def (i : Fin 10) :
    normalCode i = (![ ![(-1, 1), (0, 0),  (0, 1)],
                       ![(1, -1), (0, 0),  (0, 1)],
                       ![(1, 0),  (1, 0),  (1, 0)],
                       ![(-1, 0), (1, 0),  (1, 0)],
                       ![(0, 0),  (0, 1),  (-1, 1)],
                       ![(1, 0),  (1, 0),  (-1, 0)],
                       ![(-1, 0), (1, 0),  (-1, 0)],
                       ![(0, 0),  (0, 1),  (1, -1)],
                       ![(0, 1),  (-1, 1), (0, 0)],
                       ![(0, 1),  (1, -1), (0, 0)] ] : Fin 10 → Fin 3 → ℤ × ℤ) i := by
  unfold normalCode; rfl

/-- The 10 representative face normals `n₀, ..., n₉` in `ℝ^3`. -/
noncomputable def normal (i : Fin 10) : Fin 3 → ℝ := fun c ↦ ev (normalCode i c)

@[simp]
theorem normal_apply (i : Fin 10) (c : Fin 3) : normal i c = ev (normalCode i c) := by
  unfold normal; rfl

/-- Integer-golden-ratio coordinates for the Galois-conjugate normals `n₀', ..., n₉'`. -/
def normalConjCode (i : Fin 10) (c : Fin 3) : ℤ × ℤ := conjCode (normalCode i c)

@[simp]
theorem normalConjCode_apply (i : Fin 10) (c : Fin 3) :
    normalConjCode i c = conjCode (normalCode i c) := by
  unfold normalConjCode; rfl

/-- The Galois-conjugate normals `n₀', ..., n₉'` in `ℝ^3`. -/
noncomputable def normalConj (i : Fin 10) : Fin 3 → ℝ := fun c ↦ ev (normalConjCode i c)

@[simp]
theorem normalConj_apply (i : Fin 10) (c : Fin 3) :
    normalConj i c = ev (normalConjCode i c) := by
  unfold normalConj; rfl

theorem normalConj_eq_evConj (i : Fin 10) (c : Fin 3) :
    normalConj i c = evConj (normalCode i c) := by
  rw [normalConj_apply, normalConjCode_apply, evConj_eq_ev_conjCode]

/-- Involution pairing each face `j` with its opposite face (`i ↔ 10 + i`). -/
def oppFace (j : Fin 20) : Fin 20 :=
  if h : j.val < 10 then ⟨j.val + 10, by omega⟩ else ⟨j.val - 10, by omega⟩

@[simp]
theorem oppFace_castAdd (i : Fin 10) : oppFace (Fin.castAdd 10 i) = Fin.natAdd 10 i := by
  unfold oppFace
  ext
  simp [Fin.castAdd, Fin.natAdd, i.isLt]
  omega

theorem oppFace_natAdd (i : Fin 10) : oppFace (Fin.natAdd 10 i) = Fin.castAdd 10 i := by
  unfold oppFace
  ext
  simp [Fin.castAdd, Fin.natAdd]

@[simp]
theorem oppFace_involutive (j : Fin 20) : oppFace (oppFace j) = j := by
  unfold oppFace
  ext
  by_cases h : j.val < 10
  · have hnot : ¬ (j.val + 10 < 10) := by omega
    simp [h, hnot]
  · have hlt : j.val - 10 < 10 := by omega
    simp [h, hlt]
    omega

/-- Vertices of `F_{10+i}` are the negatives of the corresponding vertices of `F_i`. -/
theorem vertex_faceIdx_opp (i : Fin 10) (k : Fin 3) :
    vertex (faceIdx (Fin.natAdd 10 i) k) = -vertex (faceIdx (Fin.castAdd 10 i) k) := by
  ext c
  simp only [Pi.neg_apply, vertex_apply, ev_neg]
  have hcode : ∀ (i : Fin 10) (k : Fin 3) (c : Fin 3),
      vtxCode (faceIdx (Fin.natAdd 10 i) k) c =
        (-(vtxCode (faceIdx (Fin.castAdd 10 i) k) c).1,
         -(vtxCode (faceIdx (Fin.castAdd 10 i) k) c).2) := by
    simp only [vtxCode_def, faceIdx_def]
    decide
  rw [hcode i k c]

/-- Opposite faces satisfy `F_{10+i} = -F_i`. -/
theorem face_neg_eq (i : Fin 10) :
    face (Fin.natAdd 10 i) = Neg.neg '' face (Fin.castAdd 10 i) := by
  rw [face_def, face_def]
  have hneg :
      Neg.neg '' convexHull ℝ (Set.range fun k ↦ vertex (faceIdx (Fin.castAdd 10 i) k)) =
      convexHull ℝ (Neg.neg '' Set.range fun k ↦ vertex (faceIdx (Fin.castAdd 10 i) k)) := by
    simpa using ((-LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).image_convexHull
      (Set.range fun k ↦ vertex (faceIdx (Fin.castAdd 10 i) k)))
  rw [hneg]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨vertex (faceIdx (Fin.castAdd 10 i) k), ⟨k, rfl⟩, (vertex_faceIdx_opp i k).symm⟩
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, vertex_faceIdx_opp i k⟩

/-- Each vertex of `F_i` satisfies `n_i · v_{ik} = φ^2`. -/
theorem normal_dot_vertex (i : Fin 10) (k : Fin 3) :
    dotProduct (normal i) (vertex (faceIdx (Fin.castAdd 10 i) k)) = φ ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, normal_apply, vertex_apply, ev_zphiMul, ev_zphiAdd]
  have hcode : ∀ (i : Fin 10) (k : Fin 3),
      zphiAdd
        (zphiAdd
          (zphiMul (normalCode i 0) (vtxCode (faceIdx (Fin.castAdd 10 i) k) 0))
          (zphiMul (normalCode i 1) (vtxCode (faceIdx (Fin.castAdd 10 i) k) 1)))
        (zphiMul (normalCode i 2) (vtxCode (faceIdx (Fin.castAdd 10 i) k) 2)) = (1, 1) := by
    simp only [normalCode_def, vtxCode_def, faceIdx_def, zphiAdd, zphiMul]
    decide
  rw [hcode i k]
  simp [ev_apply, φ_sq, add_comm]

/-- Every point of the closed face `F_i` lies on the plane `n_i · x = φ^2`. -/
theorem normal_dot_mem_face {i : Fin 10} {x : Fin 3 → ℝ}
    (hx : x ∈ face (Fin.castAdd 10 i)) :
    dotProduct (normal i) x = φ ^ 2 := by
  rw [face_def] at hx
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ dotProduct (normal i) y
      map_add' := fun y z ↦ dotProduct_add (normal i) y z
      map_smul' := fun c y ↦ dotProduct_smul c (normal i) y }
  have hconv : Convex ℝ {y : Fin 3 → ℝ | dotProduct (normal i) y = φ ^ 2} :=
    (convex_singleton (φ ^ 2)).linear_preimage L
  have hsub : (Set.range fun k ↦ vertex (faceIdx (Fin.castAdd 10 i) k)) ⊆
      {y : Fin 3 → ℝ | dotProduct (normal i) y = φ ^ 2} := by
    rintro _ ⟨k, rfl⟩
    exact normal_dot_vertex i k
  exact convexHull_min hsub hconv hx

/-- Distinct vertices of every face `F_j` have squared Euclidean distance `4`
(edge length `2`). -/
theorem face_is_pairwise_adjacent (j : Fin 20) {k₁ k₂ : Fin 3} (h : k₁ ≠ k₂) :
    ∑ c : Fin 3, (vertex (faceIdx j k₁) c - vertex (faceIdx j k₂) c) ^ 2 = 4 := by
  simp only [Fin.sum_univ_three, vertex_apply, ev_zphiSub, sq, ev_zphiMul, ev_zphiAdd]
  have hcode : ∀ (j : Fin 20) (k₁ k₂ : Fin 3), k₁ ≠ k₂ →
      zphiAdd
        (zphiAdd
          (zphiMul (zphiSub (vtxCode (faceIdx j k₁) 0) (vtxCode (faceIdx j k₂) 0))
                   (zphiSub (vtxCode (faceIdx j k₁) 0) (vtxCode (faceIdx j k₂) 0)))
          (zphiMul (zphiSub (vtxCode (faceIdx j k₁) 1) (vtxCode (faceIdx j k₂) 1))
                   (zphiSub (vtxCode (faceIdx j k₁) 1) (vtxCode (faceIdx j k₂) 1))))
        (zphiMul (zphiSub (vtxCode (faceIdx j k₁) 2) (vtxCode (faceIdx j k₂) 2))
                 (zphiSub (vtxCode (faceIdx j k₁) 2)
                          (vtxCode (faceIdx j k₂) 2))) = (4, 0) := by
    simp only [vtxCode_def, faceIdx_def, zphiAdd, zphiSub, zphiMul]
    decide
  rw [hcode j k₁ k₂ h]
  simp [ev_apply]

/-- The linear face form `f_{ik}(A) = n_i'ᵀ A v_{ik}` for `i : Fin 10` and `k : Fin 3`. -/
noncomputable def faceForm (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) : ℝ :=
  dotProduct (normalConj i) (A *ᵥ vertex (faceIdx (Fin.castAdd 10 i) k))

@[simp]
theorem faceForm_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) :
    faceForm A i k =
      dotProduct (normalConj i) (A *ᵥ vertex (faceIdx (Fin.castAdd 10 i) k)) := by
  unfold faceForm; rfl

/-- The closed interval `J_i(A) = [min_k f_{ik}(A), max_k f_{ik}(A)]`. -/
noncomputable def faceInterval (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) : Set ℝ :=
  Set.Icc (Finset.univ.inf' Finset.univ_nonempty (faceForm A i))
          (Finset.univ.sup' Finset.univ_nonempty (faceForm A i))

theorem faceInterval_def (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) :
    faceInterval A i =
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty (faceForm A i))
              (Finset.univ.sup' Finset.univ_nonempty (faceForm A i)) := by
  unfold faceInterval; rfl

theorem faceForm_mem_faceInterval (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) :
    faceForm A i k ∈ faceInterval A i := by
  rw [faceInterval_def, Set.mem_Icc]
  exact ⟨Finset.inf'_le _ (Finset.mem_univ k), Finset.le_sup' _ (Finset.mem_univ k)⟩

/-- For every `m ∈ F_i`, `n_i'ᵀ A m` lies in `J_i(A)`. -/
theorem dotProduct_mem_faceInterval (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10)
    {m : Fin 3 → ℝ} (hm : m ∈ face (Fin.castAdd 10 i)) :
    dotProduct (normalConj i) (A *ᵥ m) ∈ faceInterval A i := by
  rw [face_def] at hm
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ dotProduct (normalConj i) (A *ᵥ y)
      map_add' := fun y z ↦ by
        simp only [mulVec_add, dotProduct_add]
      map_smul' := fun c y ↦ by
        simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  have hconv : Convex ℝ
      {y : Fin 3 → ℝ | dotProduct (normalConj i) (A *ᵥ y) ∈ faceInterval A i} :=
    (convex_Icc _ _).linear_preimage L
  have hsub : (Set.range fun k ↦ vertex (faceIdx (Fin.castAdd 10 i) k)) ⊆
      {y : Fin 3 → ℝ | dotProduct (normalConj i) (A *ᵥ y) ∈ faceInterval A i} := by
    rintro _ ⟨k, rfl⟩
    exact faceForm_mem_faceInterval A i k
  exact convexHull_min hsub hconv hm

/-- A real matrix `A` separates the ten face intervals if `⋂ i, J_i(A) = ∅`. -/
def Separates (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (⋂ i : Fin 10, faceInterval A i) = ∅

@[simp]
theorem separates_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Separates A ↔ (⋂ i : Fin 10, faceInterval A i) = ∅ := by
  unfold Separates; rfl

/-- Positive scalar multiples preserve separation. -/
theorem separates_smul {c : ℝ} (hc : 0 < c) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Separates A) :
    Separates (c • A) := by
  rw [separates_iff, Set.eq_empty_iff_forall_notMem] at hA ⊢
  intro r hr
  apply hA (c⁻¹ * r)
  rw [Set.mem_iInter] at hr ⊢
  intro i
  have hri := hr i
  rw [faceInterval_def, Set.mem_Icc] at hri ⊢
  have hform : ∀ k : Fin 3, faceForm (c • A) i k = c * faceForm A i k := by
    intro k
    simp only [faceForm_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hinf : c * Finset.univ.inf' Finset.univ_nonempty (faceForm A i) ≤
      Finset.univ.inf' Finset.univ_nonempty (faceForm (c • A) i) := by
    apply Finset.le_inf'
    intro k _
    rw [hform k]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) hc.le
  have hsup : Finset.univ.sup' Finset.univ_nonempty (faceForm (c • A) i) ≤
      c * Finset.univ.sup' Finset.univ_nonempty (faceForm A i) := by
    apply Finset.sup'_le
    intro k _
    rw [hform k]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ k)) hc.le
  constructor
  · have h1 : c * Finset.univ.inf' Finset.univ_nonempty (faceForm A i) ≤ r := hinf.trans hri.1
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact h1
  · have h2 : r ≤ c * Finset.univ.sup' Finset.univ_nonempty (faceForm A i) := hri.2.trans hsup
    rw [inv_mul_eq_div, div_le_iff₀' hc]
    exact h2

/-- If every vertex value of `F_{i₁}` strictly exceeds every vertex value of `F_{i₂}`,
then `A` separates. -/
theorem separates_of_pair {A : Matrix (Fin 3) (Fin 3) ℝ} {i₁ i₂ : Fin 10}
    (h : ∀ k₁ k₂ : Fin 3, faceForm A i₂ k₂ < faceForm A i₁ k₁) : Separates A := by
  rw [separates_iff, Set.eq_empty_iff_forall_notMem]
  intro r hr
  rw [Set.mem_iInter] at hr
  have hr1 := hr i₁
  have hr2 := hr i₂
  rw [faceInterval_def, Set.mem_Icc] at hr1 hr2
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (faceForm A i₁)
  obtain ⟨k₂, _, hk₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (faceForm A i₂)
  have hlt := h k₁ k₂
  linarith [hr1.1, hr2.2, hk₁, hk₂]

end Papers.arxiv_2611_11577
