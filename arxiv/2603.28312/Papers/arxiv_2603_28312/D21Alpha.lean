module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Shen, Zhiyang Tan, "Coxeter Graphs
   for Super Weyl Groups of Exceptional Classical Lie Superalgebras", arXiv:2603.28312,
   https://arxiv.org/abs/2603.28312v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.SuperWeylGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.GroupTheory.Coxeter.Graph

/-!
# Root System and Coxeter Graph of the Super Weyl Group for $D(2,1;\alpha)$

Formalization of Section 2 of Yuhui Shen and Zhiyang Tan,
*Coxeter Graphs for Super Weyl Groups of Exceptional Classical Lie Superalgebras*,
`arXiv:2603.28312v2`.

## Main declarations

- `Papers.arxiv_2603_28312.δD21`, `ε₁D21`, `ε₂D21`, `bilinFormD21`: weight space `Fin 3 → K`
  and invariant symmetric bilinear form with `(\delta, \delta) = -(1 + \alpha)`,
  `(\varepsilon_1, \varepsilon_1) = 1`, and `(\varepsilon_2, \varepsilon_2) = \alpha`.
- `Papers.arxiv_2603_28312.evenRootsD21`, `oddRootsD21`, `rootsD21`: the 6 even roots, 8 isotropic
  odd roots, and 14 roots.
- `Papers.arxiv_2603_28312.stdPiD21`, `extStdPiD21`, `fundamentalSystemsD21`: standard and
  extended fundamental systems and the 32 fundamental systems in 4 families.
- `Papers.arxiv_2603_28312.genD21`, `superWeylGroupD21`: the 4 involutive generators of the
  super Weyl group `\widehat{\mathscr{C}}` and their pairwise product orders.
- `Papers.arxiv_2603_28312.coxeterMatrixD21`, `coxeterGraphD21`, `thm_excep_d`,
  `coxeterQuotientD21_surjective`: Theorem 2.1, identifying the star
  Coxeter graph with center `2` and edge labels `12`, and surjectivity of the quotient map.

## Source correspondence

- `Exceptional.tex` (lines 228–521, `arXiv:2603.28312v2`):
  Section 2.1 (root system and 4 families of fundamental systems) and Section 2.2
  (Theorem 2.1 and orbit-order computations).
-/

public section

namespace Papers.arxiv_2603_28312

/-! ### Weight space and invariant symmetric bilinear form -/

section WeightSpace

/-- The weight `\delta` in `\mathfrak{h}^* \cong K^3` of `D(2,1;\alpha)`. -/
def δD21 (K : Type*) [Zero K] [One K] : Fin 3 → K := ![1, 0, 0]

/-- The weight `\varepsilon_1` in `\mathfrak{h}^* \cong K^3` of `D(2,1;\alpha)`. -/
def ε₁D21 (K : Type*) [Zero K] [One K] : Fin 3 → K := ![0, 1, 0]

/-- The weight `\varepsilon_2` in `\mathfrak{h}^* \cong K^3` of `D(2,1;\alpha)`. -/
def ε₂D21 (K : Type*) [Zero K] [One K] : Fin 3 → K := ![0, 0, 1]

/-- The invariant symmetric bilinear form on `\mathfrak{h}^* \cong K^3` for `D(2,1;\alpha)` with
`(\delta, \delta) = -(1 + \alpha)`, `(\varepsilon_1, \varepsilon_1) = 1`, and
`(\varepsilon_2, \varepsilon_2) = \alpha`. -/
noncomputable def bilinFormD21 (K : Type*) [Field K] (α : K) :
    LinearMap.BilinForm K (Fin 3 → K) :=
  Matrix.toBilin' (Matrix.diagonal ![-(1 + α), 1, α])

theorem bilinFormD21_apply {K : Type*} [Field K] (α : K) (x y : Fin 3 → K) :
    bilinFormD21 K α x y = x 0 * (-(1 + α)) * y 0 + x 1 * y 1 + x 2 * α * y 2 := by
  simp [bilinFormD21, Matrix.toBilin'_apply, Fin.sum_univ_three]

theorem bilinFormD21_isSymm {K : Type*} [Field K] (α : K) : (bilinFormD21 K α).IsSymm := by
  rw [bilinFormD21, Matrix.isSymm_toBilin'_iff_isSymm]
  exact Matrix.isSymm_diagonal _

@[simp] theorem bilinFormD21_δ_δ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (δD21 K) (δD21 K) = -(1 + α) := by simp [bilinFormD21_apply, δD21]
@[simp] theorem bilinFormD21_ε₁_ε₁ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₁D21 K) (ε₁D21 K) = 1 := by simp [bilinFormD21_apply, ε₁D21]
@[simp] theorem bilinFormD21_ε₂_ε₂ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₂D21 K) (ε₂D21 K) = α := by simp [bilinFormD21_apply, ε₂D21]
@[simp] theorem bilinFormD21_δ_ε₁ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (δD21 K) (ε₁D21 K) = 0 := by simp [bilinFormD21_apply, δD21, ε₁D21]
@[simp] theorem bilinFormD21_ε₁_δ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₁D21 K) (δD21 K) = 0 := by simp [bilinFormD21_apply, δD21, ε₁D21]
@[simp] theorem bilinFormD21_δ_ε₂ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (δD21 K) (ε₂D21 K) = 0 := by simp [bilinFormD21_apply, δD21, ε₂D21]
@[simp] theorem bilinFormD21_ε₂_δ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₂D21 K) (δD21 K) = 0 := by simp [bilinFormD21_apply, δD21, ε₂D21]
@[simp] theorem bilinFormD21_ε₁_ε₂ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₁D21 K) (ε₂D21 K) = 0 := by simp [bilinFormD21_apply, ε₁D21, ε₂D21]
@[simp] theorem bilinFormD21_ε₂_ε₁ {K : Type*} [Field K] (α : K) :
    bilinFormD21 K α (ε₂D21 K) (ε₁D21 K) = 0 := by simp [bilinFormD21_apply, ε₁D21, ε₂D21]

end WeightSpace

/-! ### Private vector arithmetic helpers -/

section Vec3Helpers

private lemma vec3_eq {K : Type*} {a₀ a₁ a₂ b₀ b₁ b₂ : K}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    (![a₀, a₁, a₂] : Fin 3 → K) = ![b₀, b₁, b₂] := by subst h₀ h₁ h₂; rfl

private lemma vec3_ext_iff {K : Type*} (a₀ a₁ a₂ b₀ b₁ b₂ : K) :
    (![a₀, a₁, a₂] : Fin 3 → K) = ![b₀, b₁, b₂] ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h₀, h₁, h₂⟩ ↦ vec3_eq h₀ h₁ h₂⟩

private lemma smul_vec3 {K : Type*} [Ring K] (c a₀ a₁ a₂ : K) :
    c • (![a₀, a₁, a₂] : Fin 3 → K) = ![c * a₀, c * a₁, c * a₂] := by ext i; fin_cases i <;> rfl

private lemma add_vec3 {K : Type*} [Add K] (a₀ a₁ a₂ b₀ b₁ b₂ : K) :
    (![a₀, a₁, a₂] : Fin 3 → K) + ![b₀, b₁, b₂] = ![a₀ + b₀, a₁ + b₁, a₂ + b₂] := by
  ext i; fin_cases i <;> rfl

private lemma sub_vec3 {K : Type*} [Sub K] (a₀ a₁ a₂ b₀ b₁ b₂ : K) :
    (![a₀, a₁, a₂] : Fin 3 → K) - ![b₀, b₁, b₂] = ![a₀ - b₀, a₁ - b₁, a₂ - b₂] := by
  ext i; fin_cases i <;> rfl

private lemma neg_vec3 {K : Type*} [Neg K] (a₀ a₁ a₂ : K) :
    -(![a₀, a₁, a₂] : Fin 3 → K) = ![-a₀, -a₁, -a₂] := by ext i; fin_cases i <;> rfl

private def sgnD21 (K : Type*) [Ring K] (b : Bool) : K := if b then 1 else -1

private lemma sgnD21_mem {K : Type*} [Field K] [DecidableEq K] (b : Bool) :
    sgnD21 K b ∈ ({1, -1} : Finset K) := by cases b <;> simp [sgnD21]

private lemma mem_signSet_iff_sgnD21 {K : Type*} [Field K] [DecidableEq K] (x : K) :
    x ∈ ({1, -1} : Finset K) ↔ ∃ b : Bool, sgnD21 K b = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨true, h1.symm⟩) (fun h2 ↦ ⟨false, h2.symm⟩),
    fun ⟨b, hb⟩ ↦ by subst hb; cases b <;> simp [sgnD21]⟩

private lemma sum_three_vec3 {K : Type*} [AddCommMonoid K] [DecidableEq K]
    (u v w : Fin 3 → K) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset (Fin 3 → K)).sum id = u + v + w := by
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton, id_eq, id_eq, id_eq, add_assoc]

end Vec3Helpers

section RootSystem

/-- The 6 even roots `\{\pm 2\delta, \pm 2\varepsilon_1, \pm 2\varepsilon_2\}` of
`D(2,1;\alpha)`. -/
def evenRootsD21 (K : Type*) [Field K] [DecidableEq K] : Finset (Fin 3 → K) :=
  { (2 : K) • δD21 K, -(2 : K) • δD21 K,
    (2 : K) • ε₁D21 K, -(2 : K) • ε₁D21 K,
    (2 : K) • ε₂D21 K, -(2 : K) • ε₂D21 K }

/-- The 8 odd roots `\{\pm \delta \pm \varepsilon_1 \pm \varepsilon_2\}` of `D(2,1;\alpha)`. -/
def oddRootsD21 (K : Type*) [Field K] [DecidableEq K] : Finset (Fin 3 → K) :=
  let sgn (b : Bool) : K := if b then 1 else -1
  (Finset.univ : Finset (Bool × Bool × Bool)).image fun p ↦
    sgn p.1 • δD21 K + sgn p.2.1 • ε₁D21 K + sgn p.2.2 • ε₂D21 K

/-- The full root system `\Phi = \Phi_{\bar{0}} \cup \Phi_{\bar{1}}` of `D(2,1;\alpha)`. -/
def rootsD21 (K : Type*) [Field K] [DecidableEq K] : Finset (Fin 3 → K) :=
  evenRootsD21 K ∪ oddRootsD21 K

theorem evenRootsD21_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (evenRootsD21 K).card = 6 := by
  simp only [evenRootsD21, δD21, ε₁D21, ε₂D21, smul_vec3, mul_one, mul_zero]
  repeat' rw [Finset.card_insert_of_notMem]
  · simp
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff]; norm_num

theorem oddRootsD21_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (oddRootsD21 K).card = 8 := by
  rw [oddRootsD21, Finset.card_image_of_injective]
  · simp
  · rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [δD21, ε₁D21, ε₂D21, smul_vec3, add_vec3, mul_one, mul_zero, add_zero, zero_add,
      vec3_ext_iff] at h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      first | rfl | norm_num at h

theorem oddRootsD21_isotropic {K : Type*} [Field K] [DecidableEq K] (α : K) :
    ∀ β ∈ oddRootsD21 K, bilinFormD21 K α β β = 0 := by
  rintro β hβ
  rcases Finset.mem_image.mp hβ with ⟨⟨a, b, c⟩, _, rfl⟩
  cases a <;> cases b <;> cases c <;> simp [δD21, ε₁D21, ε₂D21, bilinFormD21_apply]

theorem disjoint_evenRootsD21_oddRootsD21 (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Disjoint (evenRootsD21 K) (oddRootsD21 K) := by
  rw [Finset.disjoint_left]
  rintro x hxE hxO
  rcases Finset.mem_image.mp hxO with ⟨⟨a, b, c⟩, _, rfl⟩
  simp only [evenRootsD21, δD21, ε₁D21, ε₂D21, smul_vec3, add_vec3, mul_one, mul_zero,
    add_zero, zero_add, Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff] at hxE
  cases a <;> cases b <;> cases c <;> norm_num at hxE

theorem rootsD21_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (rootsD21 K).card = 14 := by
  rw [rootsD21, Finset.card_union_of_disjoint (disjoint_evenRootsD21_oddRootsD21 K),
    evenRootsD21_card K, oddRootsD21_card K]

end RootSystem

/-! ### Standard, extended, and 32 fundamental systems of `D(2,1;\alpha)` -/

section FundamentalSystems

/-- The standard fundamental system `\Pi = \{\delta + \varepsilon_1 + \varepsilon_2,
-2\varepsilon_1, -2\varepsilon_2\}` of `D(2,1;\alpha)`. -/
def stdPiD21 (K : Type*) [Field K] [DecidableEq K] : Finset (Fin 3 → K) :=
  { δD21 K + ε₁D21 K + ε₂D21 K, -(2 : K) • ε₁D21 K, -(2 : K) • ε₂D21 K }

/-- The extended standard fundamental system `\widetilde{\Pi}` indexed by `Fin 4`:
`0 ↦ -2\varepsilon_2`, `1 ↦ -2\delta`, `2 ↦ \delta + \varepsilon_1 + \varepsilon_2`,
`3 ↦ -2\varepsilon_1` (matching vertices `r_1, r_2, r_3, r_4` of Theorem 2.1). -/
def extStdPiD21 (K : Type*) [Field K] : Fin 4 → (Fin 3 → K)
  | 0 => -(2 : K) • ε₂D21 K
  | 1 => -(2 : K) • δD21 K
  | 2 => δD21 K + ε₁D21 K + ε₂D21 K
  | 3 => -(2 : K) • ε₁D21 K

/-- Case 1 family: `\{s\delta + t_1\varepsilon_1 + t_2\varepsilon_2, -2t_1\varepsilon_1,
-2t_2\varepsilon_2\}`. -/
def fundamentalSystemCase1D21 (K : Type*) [Field K] [DecidableEq K] (s t₁ t₂ : K) :
    Finset (Fin 3 → K) :=
  { s • δD21 K + t₁ • ε₁D21 K + t₂ • ε₂D21 K, (-2 * t₁) • ε₁D21 K, (-2 * t₂) • ε₂D21 K }

/-- Case 2 family: `\{s\delta + t_1\varepsilon_1 + t_2\varepsilon_2,
-s\delta + t_1\varepsilon_1 - t_2\varepsilon_2,
-s\delta - t_1\varepsilon_1 + t_2\varepsilon_2\}`. -/
def fundamentalSystemCase2D21 (K : Type*) [Field K] [DecidableEq K] (s t₁ t₂ : K) :
    Finset (Fin 3 → K) :=
  { s • δD21 K + t₁ • ε₁D21 K + t₂ • ε₂D21 K,
    (-s) • δD21 K + t₁ • ε₁D21 K - t₂ • ε₂D21 K,
    (-s) • δD21 K - t₁ • ε₁D21 K + t₂ • ε₂D21 K }

/-- Case 3 family: `\{2t_1\varepsilon_1, s\delta - t_1\varepsilon_1 + t_2\varepsilon_2,
-2s\delta\}`. -/
def fundamentalSystemCase3D21 (K : Type*) [Field K] [DecidableEq K] (s t₁ t₂ : K) :
    Finset (Fin 3 → K) :=
  { (2 * t₁) • ε₁D21 K, s • δD21 K - t₁ • ε₁D21 K + t₂ • ε₂D21 K, (-2 * s) • δD21 K }

/-- Case 4 family: `\{2t_2\varepsilon_2, -s\delta + t_1\varepsilon_1 - t_2\varepsilon_2,
2s\delta\}`. -/
def fundamentalSystemCase4D21 (K : Type*) [Field K] [DecidableEq K] (s t₁ t₂ : K) :
    Finset (Fin 3 → K) :=
  { (2 * t₂) • ε₂D21 K, (-s) • δD21 K + t₁ • ε₁D21 K - t₂ • ε₂D21 K, (2 * s) • δD21 K }

/-- The finite set of all 32 fundamental systems of `D(2,1;\alpha)`. -/
def fundamentalSystemsD21 (K : Type*) [Field K] [DecidableEq K] (_α : K) :
    Finset (Finset (Fin 3 → K)) :=
  let sgn (b : Bool) : K := if b then 1 else -1
  (Finset.univ : Finset (Fin 4 × Bool × Bool × Bool)).image fun
    | (0, b₀, b₁, b₂) => fundamentalSystemCase1D21 K (sgn b₀) (sgn b₁) (sgn b₂)
    | (1, b₀, b₁, b₂) => fundamentalSystemCase2D21 K (sgn b₀) (sgn b₁) (sgn b₂)
    | (2, b₀, b₁, b₂) => fundamentalSystemCase3D21 K (sgn b₀) (sgn b₁) (sgn b₂)
    | (3, b₀, b₁, b₂) => fundamentalSystemCase4D21 K (sgn b₀) (sgn b₁) (sgn b₂)

private abbrev IdxD21 := Fin 4 × Bool × Bool × Bool

private def famElemD21 (K : Type*) [Field K] [DecidableEq K] :
    IdxD21 → Finset (Fin 3 → K)
  | (0, b₀, b₁, b₂) => fundamentalSystemCase1D21 K (sgnD21 K b₀) (sgnD21 K b₁) (sgnD21 K b₂)
  | (1, b₀, b₁, b₂) => fundamentalSystemCase2D21 K (sgnD21 K b₀) (sgnD21 K b₁) (sgnD21 K b₂)
  | (2, b₀, b₁, b₂) => fundamentalSystemCase3D21 K (sgnD21 K b₀) (sgnD21 K b₁) (sgnD21 K b₂)
  | (3, b₀, b₁, b₂) => fundamentalSystemCase4D21 K (sgnD21 K b₀) (sgnD21 K b₁) (sgnD21 K b₂)

private lemma fundamentalSystemsD21_eq_image (K : Type*) [Field K] [DecidableEq K] (α : K) :
    fundamentalSystemsD21 K α = Finset.univ.image (famElemD21 K) := rfl

private def decodeFamD21 (K : Type*) [Field K] [DecidableEq K] (F : Finset (Fin 3 → K)) :
    IdxD21 :=
  let has0 := (![2, 0, 0] : Fin 3 → K) ∈ F ∨ (![-2, 0, 0] : Fin 3 → K) ∈ F
  let has1 := (![0, 2, 0] : Fin 3 → K) ∈ F ∨ (![0, -2, 0] : Fin 3 → K) ∈ F
  let s := F.sum id
  if !has0 && has1 then (0, decide (s 0 = 1), decide (s 1 = -1), decide (s 2 = -1))
  else if !has0 && !has1 then (1, decide (s 0 = -1), decide (s 1 = 1), decide (s 2 = 1))
  else if has0 && has1 then (2, decide (s 0 = -1), decide (s 1 = 1), decide (s 2 = 1))
  else (3, decide (s 0 = 1), decide (s 1 = 1), decide (s 2 = 1))

private lemma decodeFamD21_leftInverse (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Function.LeftInverse (decodeFamD21 K) (famElemD21 K) := by
  rintro ⟨c, b₀, b₁, b₂⟩
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
    (simp only [decodeFamD21, famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
       fundamentalSystemCase3D21, fundamentalSystemCase4D21, sgnD21, δD21, ε₁D21, ε₂D21,
       smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
       Bool.false_eq_true, ↓reduceIte];
     rw [sum_three_vec3 _ _ _ (by simp only [ne_eq, vec3_ext_iff]; norm_num)
       (by simp only [ne_eq, vec3_ext_iff]; norm_num)
       (by simp only [ne_eq, vec3_ext_iff]; norm_num)];
     simp only [add_vec3, Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff];
     norm_num)

private lemma famElemD21_injective (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Function.Injective (famElemD21 K) :=
  (decodeFamD21_leftInverse K).injective

theorem fundamentalSystemsD21_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] (α : K) :
    (fundamentalSystemsD21 K α).card = 32 := by
  rw [fundamentalSystemsD21_eq_image, Finset.card_image_of_injective _ (famElemD21_injective K)]
  decide

theorem stdPiD21_mem_fundamentalSystemsD21 (K : Type*) [Field K] [DecidableEq K] (α : K) :
    stdPiD21 K ∈ fundamentalSystemsD21 K α := by
  rw [fundamentalSystemsD21_eq_image]
  refine Finset.mem_image.mpr ⟨(0, true, true, true), Finset.mem_univ _, ?_⟩
  simp [stdPiD21, famElemD21, fundamentalSystemCase1D21, sgnD21]

theorem mem_fundamentalSystemsD21_iff (K : Type*) [Field K] [DecidableEq K] (α : K)
    (F : Finset (Fin 3 → K)) :
    F ∈ fundamentalSystemsD21 K α ↔
      ∃ s ∈ ({1, -1} : Finset K), ∃ t₁ ∈ ({1, -1} : Finset K), ∃ t₂ ∈ ({1, -1} : Finset K),
        F = fundamentalSystemCase1D21 K s t₁ t₂ ∨
        F = fundamentalSystemCase2D21 K s t₁ t₂ ∨
        F = fundamentalSystemCase3D21 K s t₁ t₂ ∨
        F = fundamentalSystemCase4D21 K s t₁ t₂ := by
  simp only [fundamentalSystemsD21_eq_image, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨c, b₀, b₁, b₂⟩, rfl⟩
    refine ⟨sgnD21 K b₀, sgnD21_mem b₀, sgnD21 K b₁, sgnD21_mem b₁,
      sgnD21 K b₂, sgnD21_mem b₂, ?_⟩
    fin_cases c <;> simp [famElemD21]
  · rintro ⟨s, hs, t₁, ht₁, t₂, ht₂, hF⟩
    rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b₀, rfl⟩
    rcases (mem_signSet_iff_sgnD21 t₁).mp ht₁ with ⟨b₁, rfl⟩
    rcases (mem_signSet_iff_sgnD21 t₂).mp ht₂ with ⟨b₂, rfl⟩
    rcases hF with rfl | rfl | rfl | rfl
    · exact ⟨(0, b₀, b₁, b₂), rfl⟩
    · exact ⟨(1, b₀, b₁, b₂), rfl⟩
    · exact ⟨(2, b₀, b₁, b₂), rfl⟩
    · exact ⟨(3, b₀, b₁, b₂), rfl⟩

private lemma mem_oddRootsD21_of_pm1 {K : Type*} [Field K] [DecidableEq K]
    {s t₁ t₂ : K} (hs : s = 1 ∨ s = -1) (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) :
    (![s, t₁, t₂] : Fin 3 → K) ∈ oddRootsD21 K := by
  rcases (mem_signSet_iff_sgnD21 s).mp (by simp [hs]) with ⟨b₀, rfl⟩
  rcases (mem_signSet_iff_sgnD21 t₁).mp (by simp [ht₁]) with ⟨b₁, rfl⟩
  rcases (mem_signSet_iff_sgnD21 t₂).mp (by simp [ht₂]) with ⟨b₂, rfl⟩
  refine Finset.mem_image.mpr ⟨(b₀, b₁, b₂), Finset.mem_univ _, ?_⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [sgnD21, δD21, ε₁D21, ε₂D21]

theorem fundamentalSystemsD21_subset_roots (K : Type*) [Field K] [DecidableEq K] (α : K) :
    ∀ F ∈ fundamentalSystemsD21 K α, F ⊆ rootsD21 K := by
  intro F hF
  rw [mem_fundamentalSystemsD21_iff] at hF
  rcases hF with ⟨s, hs, t₁, ht₁, t₂, ht₂, hF⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht₁ ht₂
  rcases hs with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
  all_goals
    intro x hx
    rw [rootsD21, Finset.mem_union]
    rcases hF with rfl | rfl | rfl | rfl <;>
      (simp only [fundamentalSystemCase1D21, fundamentalSystemCase2D21, fundamentalSystemCase3D21,
        fundamentalSystemCase4D21, δD21, ε₁D21, ε₂D21, smul_vec3, add_vec3, sub_vec3, mul_one,
        mul_zero, add_zero, zero_add, sub_zero, zero_sub, Finset.mem_insert,
        Finset.mem_singleton] at hx;
       rcases hx with rfl | rfl | rfl)
    all_goals
      first
      | (right; refine mem_oddRootsD21_of_pm1 ?_ ?_ ?_ <;> (simp; done))
      | (left
         simp only [evenRootsD21, δD21, ε₁D21, ε₂D21, smul_vec3, mul_one, mul_zero,
           Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff]
         norm_num)

theorem fundamentalSystemsD21_card_three
    (K : Type*) [Field K] [DecidableEq K] [CharZero K] (α : K) :
    ∀ F ∈ fundamentalSystemsD21 K α, F.card = 3 := by
  intro F hF
  rw [fundamentalSystemsD21_eq_image, Finset.mem_image] at hF
  rcases hF with ⟨⟨c, b₀, b₁, b₂⟩, _, rfl⟩
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
    (simp only [famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
      fundamentalSystemCase3D21, fundamentalSystemCase4D21, sgnD21, δD21, ε₁D21, ε₂D21,
      smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub];
     repeat' rw [Finset.card_insert_of_notMem]
     · simp
     all_goals simp only [Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff]; norm_num)

theorem fundamentalSystemsD21_no_opposite
    (K : Type*) [Field K] [DecidableEq K] [CharZero K] (α : K) :
    ∀ F ∈ fundamentalSystemsD21 K α, ∀ x ∈ F, -x ∉ F := by
  intro F hF
  rw [fundamentalSystemsD21_eq_image, Finset.mem_image] at hF
  rcases hF with ⟨⟨c, b₀, b₁, b₂⟩, _, rfl⟩
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
    (intro x hx hnx;
     simp only [famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
       fundamentalSystemCase3D21, fundamentalSystemCase4D21, sgnD21, δD21, ε₁D21, ε₂D21,
       smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add,
       sub_zero, zero_sub, Finset.mem_insert, Finset.mem_singleton] at hx hnx;
     rcases hx with rfl | rfl | rfl <;>
       simp only [neg_vec3, vec3_ext_iff] at hnx <;> norm_num at hnx)

end FundamentalSystems

/-! ### Action of the 4 simple reflections and the super Weyl group -/

section Reflections

/-- The action of the 4 simple reflections of `extStdPiD21 K` on a finite root set `F`:
`0 ↦ r_{-2\varepsilon_2}`, `1 ↦ r_{-2\delta}`,
`2 ↦ r_{\delta + \varepsilon_1 + \varepsilon_2}`, `3 ↦ r_{-2\varepsilon_1}`. -/
noncomputable def reflectionD21 (K : Type*) [Field K] [DecidableEq K] (α : K) :
    Fin 4 → Finset (Fin 3 → K) → Finset (Fin 3 → K)
  | 0 => LieSuperalgebra.evenRootReflectionFinset (bilinFormD21 K α) (extStdPiD21 K 0)
  | 1 => LieSuperalgebra.evenRootReflectionFinset (bilinFormD21 K α) (extStdPiD21 K 1)
  | 2 => LieSuperalgebra.oddRootReflectionFinset (bilinFormD21 K α) (extStdPiD21 K 2)
  | 3 => LieSuperalgebra.evenRootReflectionFinset (bilinFormD21 K α) (extStdPiD21 K 3)

/-- At `\alpha = 0`, `bilinFormD21` is degenerate along `\varepsilon_2`, the root `-2\varepsilon_2`
is isotropic, and `reflectionD21 K 0 0` collapses to the identity. -/
theorem reflectionD21_degenerate_zero {K : Type*} [Field K] [DecidableEq K] :
    (∀ v : Fin 3 → K, bilinFormD21 K 0 (ε₂D21 K) v = 0) ∧
    bilinFormD21 K 0 (extStdPiD21 K 0) (extStdPiD21 K 0) = 0 ∧
    (∀ F : Finset (Fin 3 → K), reflectionD21 K 0 0 F = F) := by
  have h1 : ∀ v : Fin 3 → K, bilinFormD21 K 0 (ε₂D21 K) v = 0 := fun v ↦ by
    simp [bilinFormD21_apply, ε₂D21]
  have h2 : bilinFormD21 K 0 (extStdPiD21 K 0) (extStdPiD21 K 0) = 0 := by
    simp [bilinFormD21_apply, extStdPiD21, ε₂D21]
  have hrefl : LieSuperalgebra.evenRootReflection (bilinFormD21 K 0) (extStdPiD21 K 0) = id :=
    funext fun v ↦ by simp [LieSuperalgebra.evenRootReflection_def, h2]
  refine ⟨h1, h2, fun F ↦ ?_⟩
  rw [reflectionD21, LieSuperalgebra.evenRootReflectionFinset_def, hrefl, Finset.image_id]

/-- At `\alpha + 1 = 0`, `bilinFormD21` is degenerate along `\delta`, the root `-2\delta` is
isotropic, and `reflectionD21 K α 1` collapses to the identity. -/
theorem reflectionD21_degenerate_add_one_zero {K : Type*} [Field K] [DecidableEq K]
    {α : K} (hα : α + 1 = 0) :
    (∀ v : Fin 3 → K, bilinFormD21 K α (δD21 K) v = 0) ∧
    bilinFormD21 K α (extStdPiD21 K 1) (extStdPiD21 K 1) = 0 ∧
    (∀ F : Finset (Fin 3 → K), reflectionD21 K α 1 F = F) := by
  have h1 : ∀ v : Fin 3 → K, bilinFormD21 K α (δD21 K) v = 0 := fun v ↦ by
    simp [bilinFormD21_apply, δD21, add_comm 1 α, hα]
  have h2 : bilinFormD21 K α (extStdPiD21 K 1) (extStdPiD21 K 1) = 0 := by
    simp [bilinFormD21_apply, extStdPiD21, δD21, add_comm 1 α, hα]
  have hrefl : LieSuperalgebra.evenRootReflection (bilinFormD21 K α) (extStdPiD21 K 1) = id :=
    funext fun v ↦ by simp [LieSuperalgebra.evenRootReflection_def, h2]
  refine ⟨h1, h2, fun F ↦ ?_⟩
  rw [reflectionD21, LieSuperalgebra.evenRootReflectionFinset_def, hrefl, Finset.image_id]

private lemma evenRefl_zero_vec3 {K : Type*} [Field K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (x₀ x₁ x₂ : K) :
    LieSuperalgebra.evenRootReflection (bilinFormD21 K α) (extStdPiD21 K 0) ![x₀, x₁, x₂] =
      ![x₀, x₁, -x₂] := by
  rw [LieSuperalgebra.evenRootReflection_def]
  simp only [extStdPiD21, ε₂D21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_vec3]
  have hden : (0 + 0 + -2 * α * -2 : K) = 4 * α := by ring
  have hne : (0 + 0 + -2 * α * -2 : K) ≠ 0 := by rw [hden]; exact mul_ne_zero (by norm_num) hα₀
  apply vec3_eq
  · ring
  · ring
  · calc x₂ - 2 * (0 + 0 + x₂ * α * -2) / (0 + 0 + -2 * α * -2) * -2
        = x₂ - 2 * x₂ * ((0 + 0 + -2 * α * -2) / (0 + 0 + -2 * α * -2)) := by ring
      _ = x₂ - 2 * x₂ * 1 := by rw [div_self hne]
      _ = -x₂ := by ring

private lemma evenRefl_one_vec3 {K : Type*} [Field K] [CharZero K]
    (α : K) (hα₁ : α + 1 ≠ 0) (x₀ x₁ x₂ : K) :
    LieSuperalgebra.evenRootReflection (bilinFormD21 K α) (extStdPiD21 K 1) ![x₀, x₁, x₂] =
      ![-x₀, x₁, x₂] := by
  rw [LieSuperalgebra.evenRootReflection_def]
  simp only [extStdPiD21, δD21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_vec3]
  have hden : (-2 * -(1 + α) * -2 + 0 + 0 : K) = -4 * (α + 1) := by ring
  have hne : (-2 * -(1 + α) * -2 + 0 + 0 : K) ≠ 0 := by
    rw [hden]; exact mul_ne_zero (by norm_num) hα₁
  apply vec3_eq
  · calc x₀ - 2 * (x₀ * -(1 + α) * -2 + 0 + 0) / (-2 * -(1 + α) * -2 + 0 + 0) * -2
        = x₀ - 2 * x₀ * ((-2 * -(1 + α) * -2 + 0 + 0) / (-2 * -(1 + α) * -2 + 0 + 0)) := by
            ring
      _ = x₀ - 2 * x₀ * 1 := by rw [div_self hne]
      _ = -x₀ := by ring
  · ring
  · ring

private lemma evenRefl_three_vec3 {K : Type*} [Field K] [CharZero K]
    (α : K) (x₀ x₁ x₂ : K) :
    LieSuperalgebra.evenRootReflection (bilinFormD21 K α) (extStdPiD21 K 3) ![x₀, x₁, x₂] =
      ![x₀, -x₁, x₂] := by
  rw [LieSuperalgebra.evenRootReflection_def]
  simp only [extStdPiD21, ε₁D21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_vec3]
  apply vec3_eq <;> ring

private lemma eq_zero_contradiction_D21 {K : Type*} [Field K] [CharZero K]
    {α x : K} (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (hx : x = 0)
    (h : x = 2 ∨ x = -2 ∨ x = 2 * α ∨ x = -2 * α ∨
      x = α + 1 ∨ x = -(α + 1) ∨ x = 2 * (α + 1) ∨ x = -2 * (α + 1)) :
    False := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hx
  · norm_num at hx
  · simp [hα₀] at hx
  · simp [hα₀] at hx
  · exact hα₁ hx
  · apply hα₁
    calc α + 1 = -(-(α + 1)) := by ring
      _ = 0 := by simp [hx]
  · simp [hα₁] at hx
  · simp [hα₁] at hx

private lemma bilin_root_stdOdd_eq_zero_iff {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {v : Fin 3 → K} (hv : v ∈ rootsD21 K) :
    bilinFormD21 K α v (extStdPiD21 K 2) = 0 ↔
      v = extStdPiD21 K 2 ∨ v = -extStdPiD21 K 2 := by
  have hβ : extStdPiD21 K 2 = (![1, 1, 1] : Fin 3 → K) := by
    simp [extStdPiD21, δD21, ε₁D21, ε₂D21]
  rw [hβ]
  simp only [rootsD21, evenRootsD21, oddRootsD21, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨a, b, c⟩, rfl⟩
  · simp only [δD21, bilinFormD21_apply, smul_vec3, neg_vec3, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, vec3_ext_iff]
    refine ⟨fun h => False.elim ?_, fun h => by norm_num at h⟩
    refine eq_zero_contradiction_D21 hα₀ hα₁ h ?_
    right; right; right; right; right; right; right; ring
  · simp only [δD21, bilinFormD21_apply, smul_vec3, neg_vec3, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, vec3_ext_iff]
    refine ⟨fun h => False.elim ?_, fun h => by norm_num at h⟩
    refine eq_zero_contradiction_D21 hα₀ hα₁ h ?_
    right; right; right; right; right; right; left; ring
  · simp [ε₁D21, bilinFormD21_apply]
  · simp [ε₁D21, bilinFormD21_apply]
  · simp [ε₂D21, bilinFormD21_apply, hα₀]
  · simp [ε₂D21, bilinFormD21_apply, hα₀]
  · cases a <;> cases b <;> cases c <;>
      simp only [δD21, ε₁D21, ε₂D21, smul_vec3, add_vec3, neg_vec3, mul_one, mul_zero,
        add_zero, zero_add, bilinFormD21_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec3_ext_iff,
        Bool.false_eq_true, ↓reduceIte]
    all_goals
      (constructor
       · intro h
         first
         | (left; simp; done)
         | (right; simp; done)
         | (exfalso
            refine eq_zero_contradiction_D21 hα₀ hα₁ h ?_
            first
            | (left; ring; done)
            | (right; left; ring; done)
            | (right; right; left; ring; done)
            | (right; right; right; left; ring; done)
            | (right; right; right; right; left; ring; done)
            | (right; right; right; right; right; left; ring; done)
            | (right; right; right; right; right; right; left; ring; done)
            | (right; right; right; right; right; right; right; ring))
       · rintro (h | h) <;> first | (simp at h; norm_num at h) | ring)

private lemma oddReflElem_two_of_mem_roots {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (F : Finset (Fin 3 → K))
    {v : Fin 3 → K} (hv : v ∈ rootsD21 K) :
    LieSuperalgebra.oddRootReflectionElem (bilinFormD21 K α) (extStdPiD21 K 2) F v =
      if extStdPiD21 K 2 ∈ F then
        if v = extStdPiD21 K 2 then -extStdPiD21 K 2
        else if v = -extStdPiD21 K 2 then v
        else v + extStdPiD21 K 2
      else if -extStdPiD21 K 2 ∈ F then
        if v = -extStdPiD21 K 2 then extStdPiD21 K 2
        else if v = extStdPiD21 K 2 then v
        else v - extStdPiD21 K 2
      else v := by
  have hB1 := bilin_root_stdOdd_eq_zero_iff α hα₀ hα₁ hv
  have hB2 : bilinFormD21 K α v (-extStdPiD21 K 2) = 0 ↔
      v = extStdPiD21 K 2 ∨ v = -extStdPiD21 K 2 := by rw [map_neg, neg_eq_zero]; exact hB1
  rw [LieSuperalgebra.oddRootReflectionElem_def]
  split_ifs with hFpos hvpos hBpos hFneg hvneg hBneg
  all_goals simp_all [sub_eq_add_neg]

private def stepIdxD21 : Fin 4 → IdxD21 → IdxD21
  | 0, (c, b₀, b₁, b₂) => (c, b₀, b₁, !b₂)
  | 1, (c, b₀, b₁, b₂) => (c, !b₀, b₁, b₂)
  | 2, (0, b₀, b₁, b₂) =>
    if b₀ = b₁ ∧ b₁ = b₂ then (1, !b₀, !b₁, !b₂) else (0, b₀, b₁, b₂)
  | 2, (1, b₀, b₁, b₂) =>
    if b₀ = b₁ ∧ b₁ = b₂ then (0, !b₀, !b₁, !b₂)
    else if b₀ = !b₁ ∧ b₀ = b₂ then (2, b₀, !b₀, b₀)
    else if b₀ = b₁ ∧ b₀ = !b₂ then (3, !b₀, b₀, !b₀)
    else (1, b₀, b₁, b₂)
  | 2, (2, b₀, b₁, b₂) =>
    if b₀ = !b₁ ∧ b₀ = b₂ then (1, b₀, !b₀, b₀) else (2, b₀, b₁, b₂)
  | 2, (3, b₀, b₁, b₂) =>
    if !b₀ = b₁ ∧ b₁ = !b₂ then (1, b₁, b₁, !b₁) else (3, b₀, b₁, b₂)
  | 3, (c, b₀, b₁, b₂) => (c, b₀, !b₁, b₂)

private lemma stepIdxD21_involutive (i : Fin 4) (x : IdxD21) :
    stepIdxD21 i (stepIdxD21 i x) = x := by
  rcases x with ⟨c, b₀, b₁, b₂⟩
  fin_cases i <;> fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

private def idxGenD21 (i : Fin 4) : Equiv.Perm IdxD21 where
  toFun := stepIdxD21 i
  invFun := stepIdxD21 i
  left_inv := stepIdxD21_involutive i
  right_inv := stepIdxD21_involutive i

private lemma reflectionD21_famElemD21_even {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {i : Fin 4} (hi : i ≠ 2) (x : IdxD21) :
    reflectionD21 K α i (famElemD21 K x) = famElemD21 K (idxGenD21 i x) := by
  rcases x with ⟨c, b₀, b₁, b₂⟩
  fin_cases i
  · fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      (simp only [reflectionD21, LieSuperalgebra.evenRootReflectionFinset_def, famElemD21,
        fundamentalSystemCase1D21, fundamentalSystemCase2D21, fundamentalSystemCase3D21,
        fundamentalSystemCase4D21, idxGenD21, Equiv.coe_fn_mk, stepIdxD21, sgnD21, δD21,
        ε₁D21, ε₂D21, smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, zero_sub, Finset.image_insert, Finset.image_singleton,
        evenRefl_zero_vec3 α hα₀]; norm_num)
  · fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      (simp only [reflectionD21, LieSuperalgebra.evenRootReflectionFinset_def, famElemD21,
        fundamentalSystemCase1D21, fundamentalSystemCase2D21, fundamentalSystemCase3D21,
        fundamentalSystemCase4D21, idxGenD21, Equiv.coe_fn_mk, stepIdxD21, sgnD21, δD21,
        ε₁D21, ε₂D21, smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, zero_sub, Finset.image_insert, Finset.image_singleton,
        evenRefl_one_vec3 α hα₁]; norm_num)
  · exact absurd rfl hi
  · fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      (simp only [reflectionD21, LieSuperalgebra.evenRootReflectionFinset_def, famElemD21,
        fundamentalSystemCase1D21, fundamentalSystemCase2D21, fundamentalSystemCase3D21,
        fundamentalSystemCase4D21, idxGenD21, Equiv.coe_fn_mk, stepIdxD21, sgnD21, δD21,
        ε₁D21, ε₂D21, smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, zero_sub, Finset.image_insert, Finset.image_singleton,
        evenRefl_three_vec3 α]; norm_num)

private lemma reflectionD21_famElemD21_two {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (x : IdxD21) :
    reflectionD21 K α 2 (famElemD21 K x) = famElemD21 K (idxGenD21 2 x) := by
  have hsub : famElemD21 K x ⊆ rootsD21 K :=
    fundamentalSystemsD21_subset_roots K α _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hβ : extStdPiD21 K 2 = (![1, 1, 1] : Fin 3 → K) := by
    simp [extStdPiD21, δD21, ε₁D21, ε₂D21]
  rw [reflectionD21, LieSuperalgebra.oddRootReflectionFinset_def,
    Finset.image_congr fun v hv ↦ by
      rw [oddReflElem_two_of_mem_roots α hα₀ hα₁ _ (hsub hv), hβ, neg_vec3]]
  rcases x with ⟨c, b₀, b₁, b₂⟩
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
    (simp only [famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
      fundamentalSystemCase3D21, fundamentalSystemCase4D21, idxGenD21, Equiv.coe_fn_mk,
      stepIdxD21, sgnD21, δD21, ε₁D21, ε₂D21, smul_vec3, add_vec3, sub_vec3, mul_one, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff];
     norm_num)
  all_goals exact congrArg (insert _) (Finset.pair_comm _ _)

private lemma reflectionD21_famElemD21 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i : Fin 4) (x : IdxD21) :
    reflectionD21 K α i (famElemD21 K x) = famElemD21 K (idxGenD21 i x) := by
  by_cases hi : i = 2
  · subst hi; exact reflectionD21_famElemD21_two α hα₀ hα₁ x
  · exact reflectionD21_famElemD21_even α hα₀ hα₁ hi x

/-- The set of 32 fundamental systems is closed under all 4 simple reflections. -/
theorem reflectionD21_mem_fundamentalSystems {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i : Fin 4)
    {F : Finset (Fin 3 → K)} (hF : F ∈ fundamentalSystemsD21 K α) :
    reflectionD21 K α i F ∈ fundamentalSystemsD21 K α := by
  rw [fundamentalSystemsD21_eq_image, Finset.mem_image] at hF ⊢
  rcases hF with ⟨x, _, rfl⟩
  exact ⟨idxGenD21 i x, Finset.mem_univ _, (reflectionD21_famElemD21 α hα₀ hα₁ i x).symm⟩

/-- Each of the 4 simple reflections acts involutively on every fundamental system. -/
theorem reflectionD21_involutive {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i : Fin 4)
    {F : Finset (Fin 3 → K)} (hF : F ∈ fundamentalSystemsD21 K α) :
    reflectionD21 K α i (reflectionD21 K α i F) = F := by
  have hB : (bilinFormD21 K α).IsSymm := bilinFormD21_isSymm α
  fin_cases i
  · apply LieSuperalgebra.evenRootReflectionFinset_involutive hB
    simp only [extStdPiD21, ε₂D21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    intro h
    have h' : α * 4 = 0 := by
      calc α * 4 = 0 + 0 + -2 * α * -2 := by ring
        _ = 0 := h
    simp [hα₀] at h'
  · apply LieSuperalgebra.evenRootReflectionFinset_involutive hB
    simp only [extStdPiD21, δD21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    intro h
    have h' : (α + 1) * 4 = 0 := by
      calc (α + 1) * 4 = -(-2 * -(1 + α) * -2 + 0 + 0) := by ring
        _ = 0 := by rw [h, neg_zero]
    simp [hα₁] at h'
  · apply LieSuperalgebra.oddRootReflectionFinset_involutive
    · simp [extStdPiD21, δD21, ε₁D21, ε₂D21, bilinFormD21_apply]
    · exact fundamentalSystemsD21_no_opposite K α F hF
  · apply LieSuperalgebra.evenRootReflectionFinset_involutive hB
    simp only [extStdPiD21, ε₁D21, smul_vec3, mul_zero, mul_one, bilinFormD21_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- The 4 involutive generators of the super Weyl group `\widehat{\mathscr{C}}` acting on
the 32 fundamental systems of `D(2,1;\alpha)`. -/
noncomputable def genD21 (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i : Fin 4) :
    Equiv.Perm (fundamentalSystemsD21 K α) where
  toFun F := ⟨reflectionD21 K α i F.1, reflectionD21_mem_fundamentalSystems α hα₀ hα₁ i F.2⟩
  invFun F := ⟨reflectionD21 K α i F.1, reflectionD21_mem_fundamentalSystems α hα₀ hα₁ i F.2⟩
  left_inv F := Subtype.ext (reflectionD21_involutive α hα₀ hα₁ i F.2)
  right_inv F := Subtype.ext (reflectionD21_involutive α hα₀ hα₁ i F.2)

theorem genD21_inv {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i : Fin 4) :
    genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ i = 1 := by
  ext F; simp [genD21, reflectionD21_involutive α hα₀ hα₁ i F.2]

theorem genD21_injective {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    Function.Injective (genD21 K α hα₀ hα₁) := by
  intro i j hij
  let F₀ : fundamentalSystemsD21 K α :=
    ⟨famElemD21 K (0, true, true, true),
     fundamentalSystemsD21_eq_image K α ▸
       Finset.mem_image_of_mem (famElemD21 K) (Finset.mem_univ _)⟩
  have h0 := congrArg (fun g ↦ (g F₀).1) hij
  simp only [genD21, Equiv.coe_fn_mk, reflectionD21_famElemD21 α hα₀ hα₁, F₀] at h0
  have hidx := famElemD21_injective K h0
  fin_cases i <;> fin_cases j <;> simp_all [idxGenD21, stepIdxD21]

/-- The super Weyl group `\widehat{\mathscr{C}}` of `D(2,1;\alpha)` generated by the 4 simple
even and odd reflections on `fundamentalSystemsD21 K α`. -/
noncomputable def superWeylGroupD21 (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    Subgroup (Equiv.Perm (fundamentalSystemsD21 K α)) :=
  LieSuperalgebra.superWeylGroup (genD21 K α hα₀ hα₁)

end Reflections

/-! ### Orbit-order calculations (Section 2.2) and Theorem 2.1 -/

section OrbitOrders

private noncomputable def idxEquivD21 (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (α : K) : IdxD21 ≃ fundamentalSystemsD21 K α :=
  Equiv.ofBijective
    (fun x ↦ ⟨famElemD21 K x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ famElemD21_injective K (congrArg Subtype.val h),
     fun ⟨_, hF⟩ ↦ by
       rcases Finset.mem_image.mp hF with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩

private lemma idxEquivD21_apply {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (x : IdxD21) :
    (idxEquivD21 K α x).1 = famElemD21 K x := rfl

private lemma prod_iterate_stepIdxD21 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) (i j : Fin 4) (n : ℕ) (x : IdxD21) :
    ((genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j)^[n]) (idxEquivD21 K α x) =
      idxEquivD21 K α (((stepIdxD21 i ∘ stepIdxD21 j)^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    apply Subtype.ext
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, genD21, Equiv.coe_fn_mk,
      idxEquivD21_apply]
    rw [reflectionD21_famElemD21 α hα₀ hα₁ j, reflectionD21_famElemD21 α hα₀ hα₁ i]
    rfl

private lemma orbit_eq_of_step {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {i j : Fin 4} {n : ℕ} {x : IdxD21}
    (hn : ((stepIdxD21 i ∘ stepIdxD21 j)^[n]) x = x) :
    ((genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j)^[n]) (idxEquivD21 K α x) =
      idxEquivD21 K α x := by rw [prod_iterate_stepIdxD21, hn]

private lemma orbit_ne_of_step {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {i j : Fin 4} {n : ℕ} {x : IdxD21}
    (hn : ((stepIdxD21 i ∘ stepIdxD21 j)^[n]) x ≠ x) :
    ((genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j)^[n]) (idxEquivD21 K α x) ≠
      idxEquivD21 K α x := fun h ↦
  hn ((idxEquivD21 K α).injective (prod_iterate_stepIdxD21 α hα₀ hα₁ i j n x ▸ h))

private lemma orderOf_prod_eq_twelve {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {i j : Fin 4} (x₂ x₃ : IdxD21)
    (h12 : ∀ x : IdxD21, ((stepIdxD21 i ∘ stepIdxD21 j)^[12]) x = x)
    (h6 : ((stepIdxD21 i ∘ stepIdxD21 j)^[6]) x₂ ≠ x₂)
    (h4 : ((stepIdxD21 i ∘ stepIdxD21 j)^[4]) x₃ ≠ x₃) :
    orderOf (genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j) = 12 := by
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses _ (by decide) ?_ ?_
  · intro F
    obtain ⟨x, rfl⟩ := (idxEquivD21 K α).surjective F
    exact orbit_eq_of_step α hα₀ hα₁ (h12 x)
  · intro p hp hdvd
    have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    all_goals first
      | exact absurd hp (by decide)
      | exact absurd hdvd (by decide)
      | exact ⟨idxEquivD21 K α x₂, orbit_ne_of_step α hα₀ hα₁ h6⟩
      | exact ⟨idxEquivD21 K α x₃, orbit_ne_of_step α hα₀ hα₁ h4⟩

/-- Section 2.2 Case (i) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\delta}`: fundamental systems containing `\pm(-\delta+\varepsilon_1+\varepsilon_2)`
and `\pm(\delta+\varepsilon_1+\varepsilon_2)` have orbit period `6`. -/
theorem orbit_two_mul_one_case1 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {s : K} (hs : s ∈ ({1, -1} : Finset K))
    {F : fundamentalSystemsD21 K α}
    (hF : F.1 = fundamentalSystemCase2D21 K s s (-s) ∨
          F.1 = fundamentalSystemCase2D21 K s (-s) s) :
    let g := genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 1
    (g^[6]) F = F ∧ (g^[2]) F ≠ F ∧ (g^[3]) F ≠ F := by
  rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b, rfl⟩
  have hneg : -sgnD21 K b = sgnD21 K (!b) := by cases b <;> simp [sgnD21]
  rcases hF with hF | hF <;>
    (first
     | have hEq : F = idxEquivD21 K α (1, b, b, !b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (1, b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl);
     subst hEq;
     exact ⟨orbit_eq_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide)⟩)

/-- Section 2.2 Cases (ii)–(iii) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\delta}`: fundamental systems containing `\pm(\pm\delta+\varepsilon_1+\varepsilon_2)`
and `\pm 2\delta` have orbit period `6`. -/
theorem orbit_two_mul_one_case2_case3 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {s : K} (hs : s ∈ ({1, -1} : Finset K))
    {F : fundamentalSystemsD21 K α}
    (hF : F.1 = fundamentalSystemCase3D21 K s (-s) s ∨
          F.1 = fundamentalSystemCase4D21 K (-s) s (-s) ∨
          F.1 = fundamentalSystemCase3D21 K (-s) (-s) s ∨
          F.1 = fundamentalSystemCase4D21 K s s (-s)) :
    let g := genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 1
    (g^[6]) F = F ∧ (g^[2]) F ≠ F ∧ (g^[3]) F ≠ F := by
  rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b, rfl⟩
  have hneg : -sgnD21 K b = sgnD21 K (!b) := by cases b <;> simp [sgnD21]
  rcases hF with hF | hF | hF | hF <;>
    (first
     | have hEq : F = idxEquivD21 K α (2, b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (3, !b, b, !b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (2, !b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (3, b, b, !b) := Subtype.ext (by rw [hF, hneg]; rfl);
     subst hEq;
     exact ⟨orbit_eq_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide)⟩)

/-- Section 2.2 Cases (iv)–(v) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\delta}`: the remaining fundamental systems containing
`\pm(\pm\delta+\varepsilon_1+\varepsilon_2)` have orbit period `4`. -/
theorem orbit_two_mul_one_case4_case5 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {s : K} (hs : s ∈ ({1, -1} : Finset K))
    {F : fundamentalSystemsD21 K α}
    (hF : F.1 = fundamentalSystemCase1D21 K s s s ∨
          F.1 = fundamentalSystemCase2D21 K s s s ∨
          F.1 = fundamentalSystemCase1D21 K (-s) s s ∨
          F.1 = fundamentalSystemCase2D21 K (-s) s s) :
    let g := genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 1
    (g^[4]) F = F ∧ (g^[2]) F ≠ F := by
  rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b, rfl⟩
  have hneg : -sgnD21 K b = sgnD21 K (!b) := by cases b <;> simp [sgnD21]
  rcases hF with hF | hF | hF | hF <;>
    (first
     | have hEq : F = idxEquivD21 K α (0, b, b, b) := Subtype.ext (by rw [hF]; rfl)
     | have hEq : F = idxEquivD21 K α (1, b, b, b) := Subtype.ext (by rw [hF]; rfl)
     | have hEq : F = idxEquivD21 K α (0, !b, b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (1, !b, b, b) := Subtype.ext (by rw [hF, hneg]; rfl);
     subst hEq;
     exact ⟨orbit_eq_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide)⟩)

private lemma orbit_step2_of_not_mem {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {j : Fin 4} {F : fundamentalSystemsD21 K α}
    {v₁ v₂ : Fin 3 → K} (h1 : v₁ ∉ F.1) (h2 : -v₁ ∉ F.1) (h3 : v₂ ∉ F.1) (h4 : -v₂ ∉ F.1)
    (hstep : ∀ x : IdxD21,
      v₁ ∉ famElemD21 K x → -v₁ ∉ famElemD21 K x →
      v₂ ∉ famElemD21 K x → -v₂ ∉ famElemD21 K x →
      ((stepIdxD21 2 ∘ stepIdxD21 j)^[2]) x = x) :
    ((genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ j)^[2]) F = F := by
  obtain ⟨x, rfl⟩ := (idxEquivD21 K α).surjective F
  exact orbit_eq_of_step α hα₀ hα₁ (hstep x h1 h2 h3 h4)

/-- Section 2.2 Case (vi) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\delta}`: fundamental systems containing no
`\pm(\pm\delta+\varepsilon_1+\varepsilon_2)` have orbit period `2`. -/
theorem orbit_two_mul_one_case6 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {F : fundamentalSystemsD21 K α}
    (h1 : δD21 K + ε₁D21 K + ε₂D21 K ∉ F.1)
    (h2 : -(δD21 K + ε₁D21 K + ε₂D21 K) ∉ F.1)
    (h3 : -δD21 K + ε₁D21 K + ε₂D21 K ∉ F.1)
    (h4 : -(-δD21 K + ε₁D21 K + ε₂D21 K) ∉ F.1) :
    ((genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 1)^[2]) F = F := by
  refine orbit_step2_of_not_mem α hα₀ hα₁ h1 h2 h3 h4 fun ⟨c, b₀, b₁, b₂⟩ h1 h2 h3 h4 ↦ ?_
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂
  all_goals first
    | decide
    | (exfalso; simp only [famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
         fundamentalSystemCase3D21, fundamentalSystemCase4D21, sgnD21, δD21, ε₁D21, ε₂D21,
         smul_vec3, add_vec3, sub_vec3, neg_vec3, mul_one, mul_zero, add_zero, zero_add,
         sub_zero, zero_sub, Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff,
         Bool.false_eq_true, ↓reduceIte, or_true, true_or, and_true, true_and,
         not_true_eq_false] at h1 h2 h3 h4)
  all_goals norm_num at *

/-- The order of `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\delta}`
in the super Weyl group of `D(2,1;\alpha)` is `12`. -/
theorem orderOf_genD21_two_mul_one {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 1) = 12 :=
  orderOf_prod_eq_twelve α hα₀ hα₁ (0, true, true, true) (1, true, true, false)
    (fun ⟨c, b₀, b₁, b₂⟩ ↦ by fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide)
    (by decide) (by decide)

/-- Section 2.2 Cases (i)–(ii) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\varepsilon_1}`: fundamental systems containing either
`\pm(\delta\pm\varepsilon_1+\varepsilon_2)` with `\pm 2\varepsilon_1`, or both
`\pm(\delta+\varepsilon_1+\varepsilon_2)` and `\pm(\delta-\varepsilon_1+\varepsilon_2)`,
have orbit period `6`. -/
theorem orbit_two_mul_three_case1_case2 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {s : K} (hs : s ∈ ({1, -1} : Finset K))
    {F : fundamentalSystemsD21 K α}
    (hF : F.1 = fundamentalSystemCase1D21 K s s s ∨
          F.1 = fundamentalSystemCase3D21 K s (-s) s ∨
          F.1 = fundamentalSystemCase1D21 K s (-s) s ∨
          F.1 = fundamentalSystemCase3D21 K s s s ∨
          F.1 = fundamentalSystemCase2D21 K s s s ∨
          F.1 = fundamentalSystemCase2D21 K s (-s) s) :
    let g := genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 3
    (g^[6]) F = F ∧ (g^[2]) F ≠ F ∧ (g^[3]) F ≠ F := by
  rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b, rfl⟩
  have hneg : -sgnD21 K b = sgnD21 K (!b) := by cases b <;> simp [sgnD21]
  rcases hF with hF | hF | hF | hF | hF | hF <;>
    (first
     | have hEq : F = idxEquivD21 K α (0, b, b, b) := Subtype.ext (by rw [hF]; rfl)
     | have hEq : F = idxEquivD21 K α (2, b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (0, b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (2, b, b, b) := Subtype.ext (by rw [hF]; rfl)
     | have hEq : F = idxEquivD21 K α (1, b, b, b) := Subtype.ext (by rw [hF]; rfl)
     | have hEq : F = idxEquivD21 K α (1, b, !b, b) := Subtype.ext (by rw [hF, hneg]; rfl);
     subst hEq;
     exact ⟨orbit_eq_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide)⟩)

/-- Section 2.2 Cases (iii)–(iv) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\varepsilon_1}`: fundamental systems containing
`\pm(\delta\pm\varepsilon_1+\varepsilon_2)` with neither `\pm 2\varepsilon_1` nor
`\pm(\delta\mp\varepsilon_1+\varepsilon_2)` have orbit period `4`. -/
theorem orbit_two_mul_three_case3_case4 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {s : K} (hs : s ∈ ({1, -1} : Finset K))
    {F : fundamentalSystemsD21 K α}
    (hF : F.1 = fundamentalSystemCase2D21 K s s (-s) ∨
          F.1 = fundamentalSystemCase4D21 K (-s) s (-s) ∨
          F.1 = fundamentalSystemCase2D21 K (-s) s s ∨
          F.1 = fundamentalSystemCase4D21 K s s s) :
    let g := genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 3
    (g^[4]) F = F ∧ (g^[2]) F ≠ F := by
  rcases (mem_signSet_iff_sgnD21 s).mp hs with ⟨b, rfl⟩
  have hneg : -sgnD21 K b = sgnD21 K (!b) := by cases b <;> simp [sgnD21]
  rcases hF with hF | hF | hF | hF <;>
    (first
     | have hEq : F = idxEquivD21 K α (1, b, b, !b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (3, !b, b, !b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (1, !b, b, b) := Subtype.ext (by rw [hF, hneg]; rfl)
     | have hEq : F = idxEquivD21 K α (3, b, b, b) := Subtype.ext (by rw [hF]; rfl);
     subst hEq;
     exact ⟨orbit_eq_of_step α hα₀ hα₁ (by cases b <;> decide),
       orbit_ne_of_step α hα₀ hα₁ (by cases b <;> decide)⟩)

/-- Section 2.2 Case (v) for `\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot
\widehat{r}_{2\varepsilon_1}`: fundamental systems containing no
`\pm(\delta\pm\varepsilon_1+\varepsilon_2)` have orbit period `2`. -/
theorem orbit_two_mul_three_case5 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {F : fundamentalSystemsD21 K α}
    (h1 : δD21 K + ε₁D21 K + ε₂D21 K ∉ F.1)
    (h2 : -(δD21 K + ε₁D21 K + ε₂D21 K) ∉ F.1)
    (h3 : δD21 K - ε₁D21 K + ε₂D21 K ∉ F.1)
    (h4 : -(δD21 K - ε₁D21 K + ε₂D21 K) ∉ F.1) :
    ((genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 3)^[2]) F = F := by
  refine orbit_step2_of_not_mem α hα₀ hα₁ h1 h2 h3 h4 fun ⟨c, b₀, b₁, b₂⟩ h1 h2 h3 h4 ↦ ?_
  fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂
  all_goals first
    | decide
    | (exfalso; simp only [famElemD21, fundamentalSystemCase1D21, fundamentalSystemCase2D21,
         fundamentalSystemCase3D21, fundamentalSystemCase4D21, sgnD21, δD21, ε₁D21, ε₂D21,
         smul_vec3, add_vec3, sub_vec3, neg_vec3, mul_one, mul_zero, add_zero, zero_add,
         sub_zero, zero_sub, Finset.mem_insert, Finset.mem_singleton, vec3_ext_iff,
         Bool.false_eq_true, ↓reduceIte, or_true, true_or, and_true, true_and,
         not_true_eq_false] at h1 h2 h3 h4)
  all_goals norm_num at *

/-- The order of
`\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\varepsilon_1}`
in the super Weyl group of `D(2,1;\alpha)` is `12`. -/
theorem orderOf_genD21_two_mul_three {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 3) = 12 :=
  orderOf_prod_eq_twelve α hα₀ hα₁ (1, true, false, false) (0, true, true, true)
    (fun ⟨c, b₀, b₁, b₂⟩ ↦ by fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide)
    (by decide) (by decide)

/-- By `\varepsilon_1 \leftrightarrow \varepsilon_2` symmetry, the order of
`\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\varepsilon_2}` is `12`. -/
theorem orderOf_genD21_two_mul_zero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 2 * genD21 K α hα₀ hα₁ 0) = 12 :=
  orderOf_prod_eq_twelve α hα₀ hα₁ (1, true, false, true) (0, true, true, true)
    (fun ⟨c, b₀, b₁, b₂⟩ ↦ by fin_cases c <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide)
    (by decide) (by decide)

private lemma orderOf_even_comm_pair {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) {i j : Fin 4}
    (hij : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2) :
    orderOf (genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j) = 2 := by
  have hcomm : genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j =
      genD21 K α hα₀ hα₁ j * genD21 K α hα₀ hα₁ i := by
    ext F : 1
    apply Subtype.ext
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, genD21, reflectionD21]
    fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hi | exact absurd rfl hj
      | (refine LieSuperalgebra.evenRootReflectionFinset_comm (bilinFormD21_isSymm α) ?_ F.1
         simp [extStdPiD21, δD21, ε₁D21, ε₂D21, bilinFormD21_apply])
  have hsq : (genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j) ^ 2 = 1 := by
    rw [sq, mul_assoc (genD21 K α hα₀ hα₁ i), ← mul_assoc (genD21 K α hα₀ hα₁ j),
      ← hcomm, ← mul_assoc, ← mul_assoc, genD21_inv, one_mul, genD21_inv]
  exact @orderOf_eq_prime _ _ _ 2 ⟨by decide⟩ hsq fun h1 ↦
    hij (genD21_injective α hα₀ hα₁
      (by simpa [mul_assoc, genD21_inv] using congrArg (· * genD21 K α hα₀ hα₁ j) h1))

theorem orderOf_genD21_zero_mul_one {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 0 * genD21 K α hα₀ hα₁ 1) = 2 :=
  orderOf_even_comm_pair α hα₀ hα₁ (by decide) (by decide) (by decide)

theorem orderOf_genD21_zero_mul_three {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 0 * genD21 K α hα₀ hα₁ 3) = 2 :=
  orderOf_even_comm_pair α hα₀ hα₁ (by decide) (by decide) (by decide)

theorem orderOf_genD21_one_mul_three {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    orderOf (genD21 K α hα₀ hα₁ 1 * genD21 K α hα₀ hα₁ 3) = 2 :=
  orderOf_even_comm_pair α hα₀ hα₁ (by decide) (by decide) (by decide)

/-- The Coxeter matrix of the super Weyl group of `D(2,1;\alpha)` (Theorem 2.1 of
`arXiv:2603.28312`), with star center `2` (`\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2}`)
connected to `0, 1, 3` with edge label `12` and entries `2` between distinct even vertices. -/
@[expose] def coxeterMatrixD21 : CoxeterMatrix (Fin 4) where
  M := Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else if i = 2 ∨ j = 2 then 12 else 2
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm, or_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- The star Coxeter graph of the super Weyl group of `D(2,1;\alpha)` on `Fin 4` with edges
`{2, 0}`, `{2, 1}`, and `{2, 3}`. -/
@[expose] def coxeterGraphD21 : SimpleGraph (Fin 4) where
  Adj i j := (i = 2 ∧ j ≠ 2) ∨ (j = 2 ∧ i ≠ 2)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h2 ↦ h2.2 h2.1)⟩

theorem coxeterMatrixD21_graph : coxeterMatrixD21.graph = coxeterGraphD21 := by
  ext i j
  rw [CoxeterMatrix.graph_adj]
  fin_cases i <;> fin_cases j <;> simp [coxeterMatrixD21, coxeterGraphD21]

/-- **Theorem 2.1** (`arXiv:2603.28312v2`, Section 2.2):
Under the standard simplicity/non-degeneracy conditions `\alpha \ne 0` and `\alpha + 1 \ne 0`
(implicitly assumed in `Exceptional.tex`, lines 234–240, 266; see `reflectionD21_degenerate_zero`
and `reflectionD21_degenerate_add_one_zero`), the Coxeter matrix associated to the generating
reflections `(r_{2\varepsilon_2}, r_{2\delta}, r_{\delta+\varepsilon_1+\varepsilon_2},
r_{2\varepsilon_1})` of the super Weyl group `\widehat{\mathscr{C}}` of `D(2,1;\alpha)` is
`coxeterMatrixD21`, and its Coxeter graph is the star graph `coxeterGraphD21` with center `2`
and edge labels `12`. -/
theorem thm_excep_d {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    LieSuperalgebra.coxeterMatrixOfInvolutions
        (genD21 K α hα₀ hα₁) (genD21_inv α hα₀ hα₁) (genD21_injective α hα₀ hα₁) =
      coxeterMatrixD21 ∧
    (LieSuperalgebra.coxeterMatrixOfInvolutions
        (genD21 K α hα₀ hα₁) (genD21_inv α hα₀ hα₁) (genD21_injective α hα₀ hα₁)).graph =
      coxeterGraphD21 := by
  have hM : LieSuperalgebra.coxeterMatrixOfInvolutions
      (genD21 K α hα₀ hα₁) (genD21_inv α hα₀ hα₁) (genD21_injective α hα₀ hα₁) =
      coxeterMatrixD21 := by
    ext i j; rw [LieSuperalgebra.coxeterMatrixOfInvolutions_apply]
    have hdiag (k : Fin 4) :
        orderOf (genD21 K α hα₀ hα₁ k * genD21 K α hα₀ hα₁ k) = 1 := by simp [genD21_inv]
    have hsymm : orderOf (genD21 K α hα₀ hα₁ i * genD21 K α hα₀ hα₁ j) =
        orderOf (genD21 K α hα₀ hα₁ j * genD21 K α hα₀ hα₁ i) :=
      (LieSuperalgebra.coxeterMatrixOfInvolutions
        (genD21 K α hα₀ hα₁) (genD21_inv α hα₀ hα₁) (genD21_injective α hα₀ hα₁)).symmetric i j
    fin_cases i <;> fin_cases j <;>
      (dsimp at *;
       simp only [coxeterMatrixD21, Matrix.of_apply, Fin.reduceEq, or_self, ↓reduceIte])
    · exact hdiag 0
    · exact orderOf_genD21_zero_mul_one α hα₀ hα₁
    · rw [hsymm]; exact orderOf_genD21_two_mul_zero α hα₀ hα₁
    · exact orderOf_genD21_zero_mul_three α hα₀ hα₁
    · rw [hsymm]; exact orderOf_genD21_zero_mul_one α hα₀ hα₁
    · exact hdiag 1
    · rw [hsymm]; exact orderOf_genD21_two_mul_one α hα₀ hα₁
    · exact orderOf_genD21_one_mul_three α hα₀ hα₁
    · exact orderOf_genD21_two_mul_zero α hα₀ hα₁
    · exact orderOf_genD21_two_mul_one α hα₀ hα₁
    · exact hdiag 2
    · exact orderOf_genD21_two_mul_three α hα₀ hα₁
    · rw [hsymm]; exact orderOf_genD21_zero_mul_three α hα₀ hα₁
    · rw [hsymm]; exact orderOf_genD21_one_mul_three α hα₀ hα₁
    · rw [hsymm]; exact orderOf_genD21_two_mul_three α hα₀ hα₁
    · exact hdiag 3
  exact ⟨hM, hM ▸ coxeterMatrixD21_graph⟩

/-- The canonical group homomorphism from the Coxeter group of `coxeterMatrixD21` onto the
super Weyl group `superWeylGroupD21 K α hα₀ hα₁`. -/
noncomputable def coxeterQuotientD21 {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    coxeterMatrixD21.Group →* superWeylGroupD21 K α hα₀ hα₁ :=
  coxeterMatrixD21.toCoxeterSystem.lift
    ⟨fun i ↦ ⟨genD21 K α hα₀ hα₁ i, Subgroup.subset_closure ⟨i, rfl⟩⟩, fun i j ↦ by
      apply Subtype.ext; rw [← (thm_excep_d α hα₀ hα₁).1]
      exact LieSuperalgebra.isLiftable_of_involutions
        (genD21 K α hα₀ hα₁) (genD21_inv α hα₀ hα₁) (genD21_injective α hα₀ hα₁) i j⟩

/-- The canonical homomorphism from the Coxeter group of `coxeterMatrixD21` onto the super Weyl
group `superWeylGroupD21 K α hα₀ hα₁` is surjective. -/
theorem coxeterQuotientD21_surjective {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (α : K) (hα₀ : α ≠ 0) (hα₁ : α + 1 ≠ 0) :
    Function.Surjective (coxeterQuotientD21 α hα₀ hα₁) := by
  rintro ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨i, rfl⟩; dsimp only [coxeterQuotientD21]
    exact ⟨coxeterMatrixD21.simple i, CoxeterSystem.lift_apply_simple _ _ i⟩
  | one => exact ⟨1, map_one _⟩
  | mul _ _ _ _ iha ihb =>
    rcases iha with ⟨ga, hga⟩; rcases ihb with ⟨gb, hgb⟩
    exact ⟨ga * gb, by rw [map_mul, hga, hgb]; rfl⟩
  | inv _ _ iha => rcases iha with ⟨ga, hga⟩; exact ⟨ga⁻¹, by rw [map_inv, hga]; rfl⟩

end OrbitOrders

end Papers.arxiv_2603_28312
