module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# A--B--C Coordinates and Integer Conversion

Formalization of the A--B--C coordinate lattice, canonical normalization, integer forward and
reverse conversions, C truncating integer-division comparison, cube-coordinate isomorphism, and
translation invariance of the normalized inverse map for hexagonal grid boundary extraction.

## Main declarations

- `AbcTriple`: integer triples `(a, b, c)` with `AddCommGroup` and `Module ℤ` structure.
- `abcShift`, `abcRel`, `AbcClass`, `mkABC`: common shift action by `(k, k, k)`, the resulting
  equivalence relation, and the quotient lattice $\mathbb{Z}^3 / \langle (1, 1, 1) \rangle$.
- `abcDiagSubmodule`, `abcClassLinearEquivQuotient`: explicit submodule
  $\langle (1, 1, 1) \rangle \subseteq \mathbb{Z}^3$ and linear isomorphism
  `AbcClass ≃ₗ[ℤ] (AbcTriple ⧸ abcDiagSubmodule)`.
- `normalizeMin`, `normalizeABC`, `existsUnique_canonical_normalize`: canonical normalization
  $N(a, b, c) = (a - m, b - m, c - m)$ with $m = \min(a, b, c)$, and existence and uniqueness of
  the representative with minimum coordinate zero.
- `forwardABC`, `reverseABC`, `decodeABC`, `decodeABCClass`, `forwardReverseEquiv`: forward
  conversion $(x, y) \mapsto (A, B, 0)$ and normalized inverse map $D$, matching mathematical floor
  expressions and inducing a bijection `(ℤ × ℤ) ≃ AbcClass`.
- `forwardABCTdiv`, `reverseABCTdiv`, `forwardABCTdiv_eq_forwardABC_of_neg_one_le`,
  `forwardABCTdiv_ne_forwardABC_at_neg_two`, `reverseABCTdiv_normalizeABC_eq_decodeABC`: comparison
  between floor division and C truncating integer division (`Int.tdiv`), proving agreement for
  $y \ge -1$ on forward conversion, separation at $y = -2$, and unconditional agreement on
  normalized triples.
- `cubePlaneSubmodule`, `abcToCubeLinearEquiv`, `abcClassLinearEquivPlane`: linear isomorphisms
  from `AbcClass` to standard cube coordinates $\{ (q, r, s) \in \mathbb{Z}^3 \mid q + r + s = 0 \}$
  and $\mathbb{Z}^2$.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`):
  - Section "A--B--C coordinates and integer conversion":
    - Equivalence modulo $(1, 1, 1)$ and lattice quotient: `AbcTriple`, `abcShift`, `abcRel`,
      `AbcClass`, `mkABC`, `abcDiagSubmodule`, `abcClassLinearEquivQuotient`,
      `abcClassLinearEquivPlane`.
    - Normalization (Eq. (1), `hexagones_boundary.tex:47`) and Proposition 3.1 (Canonical
      normalization):
      `normalizeMin`, `normalizeABC`, `canonical_normalize_eq`,
      `existsUnique_canonical_normalize`.
    - Forward conversion (Eq. (2), `hexagones_boundary.tex:58`) and reverse conversion
      (Eq. (3), `hexagones_boundary.tex:62`):
      `forwardABC`, `forwardABC_eq_floor`, `reverseABC`, `reverseABC_eq_floor`, `decodeABC`,
      `decodeABCClass`, `reverseABC_forwardABC`, `decodeABC_forwardABC`,
      `abcRel_forwardABC_decodeABC`, `forwardReverseEquiv`.
    - Truncating integer-division comparison: `forwardABCTdiv`, `reverseABCTdiv`,
      `forwardABCTdiv_eq_forwardABC_of_neg_one_le`, `forwardABCTdiv_ne_forwardABC_at_neg_two`,
      `reverseABCTdiv_normalizeABC_eq_decodeABC`.
    - Cube-coordinate lattice isomorphism: `cubePlaneSubmodule`, `abcToCubeLinearEquiv`.
  - Appendix A ("Derivation of all six local formulas", `hexagones_boundary.tex:381`), Subsection
    "Complete five-triple evaluation":
    - Translation invariance $D(a + t, b + t, c + t) = D(a, b, c)$ and unnormalized
      representative evaluation: `decodeABC_abcShift`, `decodeABC_eq_reverseABC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section AbcTripleAlgebra

/-- An unnormalized integer A--B--C coordinate triple $(a, b, c) \in \mathbb{Z}^3$. -/
@[ext]
structure AbcTriple where
  /-- First A--B--C coordinate. -/
  a : ℤ
  /-- Second A--B--C coordinate. -/
  b : ℤ
  /-- Third A--B--C coordinate. -/
  c : ℤ
  deriving DecidableEq, Repr, Hashable

/-- Componentwise additive commutative group (and $\mathbb{Z}$-module via
`AddCommGroup.toIntModule`) on `AbcTriple`. -/
instance instAddCommGroupAbcTriple : AddCommGroup AbcTriple where
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  add_assoc x y z := by ext <;> exact Int.add_assoc _ _ _
  zero := ⟨0, 0, 0⟩
  zero_add x := by ext <;> exact Int.zero_add _
  add_zero x := by ext <;> exact Int.add_zero _
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  sub_eq_add_neg x y := by ext <;> exact Int.sub_eq_add_neg
  neg_add_cancel x := by ext <;> exact Int.add_left_neg _
  add_comm x y := by ext <;> exact Int.add_comm _ _
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b, (n : ℤ) * x.c⟩
  nsmul_zero x := by ext <;> exact Int.zero_mul _
  nsmul_succ n x := by
    ext <;> change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul k x := ⟨k * x.a, k * x.b, k * x.c⟩
  zsmul_zero' x := by ext <;> exact Int.zero_mul _
  zsmul_succ' n x := by
    ext <;> change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul_neg' n x := by
    ext <;> change Int.negSucc n * _ = -(((n + 1 : ℕ) : ℤ) * _) <;>
      rw [Int.negSucc_eq, neg_mul] <;> rfl

/-- `AbcTriple` is nontrivial. -/
instance instNontrivialAbcTriple : Nontrivial AbcTriple :=
  ⟨⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, fun h ↦ by cases h⟩⟩

@[simp] theorem zero_a : (0 : AbcTriple).a = 0 := rfl
@[simp] theorem zero_b : (0 : AbcTriple).b = 0 := rfl
@[simp] theorem zero_c : (0 : AbcTriple).c = 0 := rfl

@[simp] theorem add_a (x y : AbcTriple) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : AbcTriple) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : AbcTriple) : (x + y).c = x.c + y.c := rfl

@[simp] theorem neg_a (x : AbcTriple) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : AbcTriple) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : AbcTriple) : (-x).c = -x.c := rfl

@[simp] theorem sub_a (x y : AbcTriple) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : AbcTriple) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : AbcTriple) : (x - y).c = x.c - y.c := rfl

@[simp] theorem smul_a (k : ℤ) (x : AbcTriple) : (k • x).a = k * x.a := rfl
@[simp] theorem smul_b (k : ℤ) (x : AbcTriple) : (k • x).b = k * x.b := rfl
@[simp] theorem smul_c (k : ℤ) (x : AbcTriple) : (k • x).c = k * x.c := rfl

end AbcTripleAlgebra

section ShiftAndQuotient

/-- Shift all three coordinates of an `AbcTriple` simultaneously by $k \in \mathbb{Z}$. -/
@[expose]
def abcShift (k : ℤ) (t : AbcTriple) : AbcTriple :=
  ⟨t.a + k, t.b + k, t.c + k⟩

/-- Definitional unfolding of `abcShift`. -/
theorem abcShift_def (k : ℤ) (t : AbcTriple) :
    abcShift k t = ⟨t.a + k, t.b + k, t.c + k⟩ := rfl

@[simp] theorem abcShift_a (k : ℤ) (t : AbcTriple) : (abcShift k t).a = t.a + k := rfl
@[simp] theorem abcShift_b (k : ℤ) (t : AbcTriple) : (abcShift k t).b = t.b + k := rfl
@[simp] theorem abcShift_c (k : ℤ) (t : AbcTriple) : (abcShift k t).c = t.c + k := rfl

@[simp] theorem abcShift_zero (t : AbcTriple) : abcShift 0 t = t := by
  ext <;> simp

@[simp] theorem abcShift_add (k₁ k₂ : ℤ) (t : AbcTriple) :
    abcShift k₁ (abcShift k₂ t) = abcShift (k₁ + k₂) t := by
  ext <;> simp <;> ring

/-- Equivalence relation on `AbcTriple` modulo simultaneous integer translations $(k, k, k)$. -/
def abcRel (t₁ t₂ : AbcTriple) : Prop :=
  ∃ k : ℤ, t₂ = abcShift k t₁

/-- Definitional equality for `abcRel`. -/
theorem abcRel_def (t₁ t₂ : AbcTriple) :
    abcRel t₁ t₂ = ∃ k : ℤ, t₂ = abcShift k t₁ := by rfl

theorem abcRel_iff (t₁ t₂ : AbcTriple) :
    abcRel t₁ t₂ ↔ ∃ k : ℤ, t₂ = abcShift k t₁ := Iff.rfl

/-- Reflexivity of `abcRel`. -/
theorem abcRel_refl (t : AbcTriple) : abcRel t t :=
  ⟨0, by simp⟩

/-- Symmetry of `abcRel`. -/
theorem abcRel_symm {t₁ t₂ : AbcTriple} (h : abcRel t₁ t₂) : abcRel t₂ t₁ := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

/-- Transitivity of `abcRel`. -/
theorem abcRel_trans {t₁ t₂ t₃ : AbcTriple} (h₁ : abcRel t₁ t₂) (h₂ : abcRel t₂ t₃) :
    abcRel t₁ t₃ := by
  obtain ⟨k₁, rfl⟩ := h₁
  obtain ⟨k₂, rfl⟩ := h₂
  exact ⟨k₂ + k₁, by simp⟩

/-- `Setoid` instance on `AbcTriple` given by `abcRel`. -/
instance instSetoidAbcTriple : Setoid AbcTriple where
  r := abcRel
  iseqv := ⟨abcRel_refl, abcRel_symm, abcRel_trans⟩

@[simp] theorem abcTriple_equiv_iff (t₁ t₂ : AbcTriple) :
    t₁ ≈ t₂ ↔ abcRel t₁ t₂ := Iff.rfl

/-- Equivalence classes of A--B--C triples modulo $(1, 1, 1)$. -/
abbrev AbcClass : Type := Quotient instSetoidAbcTriple

/-- Quotient projection from `AbcTriple` to `AbcClass`. -/
@[expose]
def mkABC (t : AbcTriple) : AbcClass :=
  Quotient.mk instSetoidAbcTriple t

/-- Definitional unfolding of `mkABC`. -/
theorem mkABC_def (t : AbcTriple) : mkABC t = Quotient.mk instSetoidAbcTriple t := rfl

theorem mkABC_eq_iff (t₁ t₂ : AbcTriple) : mkABC t₁ = mkABC t₂ ↔ abcRel t₁ t₂ :=
  Quotient.eq

@[simp] theorem mkABC_abcShift (k : ℤ) (t : AbcTriple) : mkABC (abcShift k t) = mkABC t :=
  (mkABC_eq_iff _ _).mpr (abcRel_symm ⟨k, rfl⟩)

/-- Addition respects `abcRel`. -/
theorem abcRel_add {x₁ x₂ y₁ y₂ : AbcTriple}
    (hx : abcRel x₁ x₂) (hy : abcRel y₁ y₂) : abcRel (x₁ + y₁) (x₂ + y₂) := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  exact ⟨kx + ky, by ext <;> simp <;> ring⟩

/-- Negation respects `abcRel`. -/
theorem abcRel_neg {x₁ x₂ : AbcTriple} (hx : abcRel x₁ x₂) : abcRel (-x₁) (-x₂) := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨-k, by ext <;> simp <;> ring⟩

/-- Subtraction respects `abcRel`. -/
theorem abcRel_sub {x₁ x₂ y₁ y₂ : AbcTriple}
    (hx : abcRel x₁ x₂) (hy : abcRel y₁ y₂) : abcRel (x₁ - y₁) (x₂ - y₂) := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  exact ⟨kx - ky, by ext <;> simp <;> ring⟩

/-- Integer scalar multiplication respects `abcRel`. -/
theorem abcRel_smul (k : ℤ) {x₁ x₂ : AbcTriple} (hx : abcRel x₁ x₂) :
    abcRel (k • x₁) (k • x₂) := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨k * m, by ext <;> simp <;> ring⟩

/-- Natural-number scalar multiplication respects `abcRel`. -/
theorem abcRel_nsmul (n : ℕ) {x₁ x₂ : AbcTriple} (hx : abcRel x₁ x₂) :
    abcRel (n • x₁) (n • x₂) := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ]
  exact abcRel_smul (n : ℤ) hx

/-- Additive commutative group (and $\mathbb{Z}$-module via `AddCommGroup.toIntModule`) on
`AbcClass`. -/
instance instAddCommGroupAbcClass : AddCommGroup AbcClass where
  add := Quotient.lift₂ (fun x y ↦ mkABC (x + y)) fun _ _ _ _ hx hy ↦
    (mkABC_eq_iff _ _).mpr (abcRel_add hx hy)
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦ congrArg mkABC (add_assoc a b c)
  zero := mkABC 0
  zero_add := Quotient.ind fun x ↦ congrArg mkABC (zero_add x)
  add_zero := Quotient.ind fun x ↦ congrArg mkABC (add_zero x)
  neg := Quotient.lift (fun x ↦ mkABC (-x)) fun _ _ hx ↦
    (mkABC_eq_iff _ _).mpr (abcRel_neg hx)
  sub := Quotient.lift₂ (fun x y ↦ mkABC (x - y)) fun _ _ _ _ hx hy ↦
    (mkABC_eq_iff _ _).mpr (abcRel_sub hx hy)
  sub_eq_add_neg := Quotient.ind₂ fun x y ↦ congrArg mkABC (sub_eq_add_neg x y)
  neg_add_cancel := Quotient.ind fun x ↦ congrArg mkABC (neg_add_cancel x)
  add_comm := Quotient.ind₂ fun x y ↦ congrArg mkABC (add_comm x y)
  nsmul n := Quotient.lift (fun x ↦ mkABC (n • x)) fun _ _ hx ↦
    (mkABC_eq_iff _ _).mpr (abcRel_nsmul n hx)
  nsmul_zero := Quotient.ind fun x ↦ congrArg mkABC (zero_nsmul x)
  nsmul_succ n := Quotient.ind fun x ↦ congrArg mkABC (succ_nsmul x n)
  zsmul k := Quotient.lift (fun x ↦ mkABC (k • x)) fun _ _ hx ↦
    (mkABC_eq_iff _ _).mpr (abcRel_smul k hx)
  zsmul_zero' := Quotient.ind fun x ↦ congrArg mkABC (zero_zsmul x)
  zsmul_succ' n x := Quotient.inductionOn x fun _ ↦ congrArg mkABC (by
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n x := Quotient.inductionOn x fun _ ↦ congrArg mkABC (by
    push_cast; rw [Int.negSucc_eq, neg_smul])

@[simp] theorem mkABC_zero : mkABC 0 = 0 := rfl
@[simp] theorem mkABC_add (x y : AbcTriple) : mkABC (x + y) = mkABC x + mkABC y := rfl
@[simp] theorem mkABC_neg (x : AbcTriple) : mkABC (-x) = -mkABC x := rfl
@[simp] theorem mkABC_sub (x y : AbcTriple) : mkABC (x - y) = mkABC x - mkABC y := rfl
@[simp] theorem mkABC_smul (k : ℤ) (x : AbcTriple) : mkABC (k • x) = k • mkABC x := rfl

/-- The diagonal $\mathbb{Z}$-submodule $\langle (1, 1, 1) \rangle \subseteq \mathrm{AbcTriple}$. -/
def abcDiagSubmodule : Submodule ℤ AbcTriple :=
  Submodule.span ℤ {⟨1, 1, 1⟩}

/-- Definitional unfolding of `abcDiagSubmodule`. -/
theorem abcDiagSubmodule_def :
    abcDiagSubmodule = Submodule.span ℤ {⟨1, 1, 1⟩} := by rfl

@[simp] theorem mem_abcDiagSubmodule_iff (t : AbcTriple) :
    t ∈ abcDiagSubmodule ↔ ∃ k : ℤ, t = ⟨k, k, k⟩ := by
  rw [abcDiagSubmodule_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ext <;> simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ext <;> simp⟩

/-- Equivalence modulo $(1, 1, 1)$ holds if and only if the difference lies in
`abcDiagSubmodule`. -/
theorem abcRel_iff_sub_mem_abcDiagSubmodule (t₁ t₂ : AbcTriple) :
    abcRel t₁ t₂ ↔ t₂ - t₁ ∈ abcDiagSubmodule := by
  rw [abcRel_iff, mem_abcDiagSubmodule_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ext <;> simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by
      ext
      · have := congrArg AbcTriple.a hk; simp at this ⊢; omega
      · have := congrArg AbcTriple.b hk; simp at this ⊢; omega
      · have := congrArg AbcTriple.c hk; simp at this ⊢; omega⟩

/-- Two `abcRel`-equivalent triples have the same image in `AbcTriple ⧸ abcDiagSubmodule`. -/
theorem quotientMk_eq_of_abcRel (t₁ t₂ : AbcTriple) (h : abcRel t₁ t₂) :
    (Submodule.Quotient.mk t₁ : AbcTriple ⧸ abcDiagSubmodule) = Submodule.Quotient.mk t₂ := by
  rw [Submodule.Quotient.eq, ← neg_mem_iff, neg_sub]
  exact (abcRel_iff_sub_mem_abcDiagSubmodule t₁ t₂).mp h

/-- Two triples equivalent modulo `abcDiagSubmodule` have the same `mkABC` class. -/
theorem mkABC_eq_of_quotientRel (t₁ t₂ : AbcTriple)
    (h : abcDiagSubmodule.quotientRel t₁ t₂) : mkABC t₁ = mkABC t₂ := by
  rw [mkABC_eq_iff, abcRel_iff_sub_mem_abcDiagSubmodule, ← neg_mem_iff, neg_sub]
  exact abcDiagSubmodule.quotientRel_def.mp h

/-- Canonical $\mathbb{Z}$-linear isomorphism identifying `AbcClass` with the quotient module
`AbcTriple ⧸ abcDiagSubmodule`. -/
@[expose]
def abcClassLinearEquivQuotient : AbcClass ≃ₗ[ℤ] (AbcTriple ⧸ abcDiagSubmodule) where
  toFun := Quotient.lift Submodule.Quotient.mk quotientMk_eq_of_abcRel
  invFun q := Quotient.liftOn' q mkABC mkABC_eq_of_quotientRel
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv q := Submodule.Quotient.induction_on _ q fun _ ↦ rfl
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  map_smul' _ x := Quotient.inductionOn x fun _ ↦ rfl

/-- Definitional unfolding of `abcClassLinearEquivQuotient`. -/
theorem abcClassLinearEquivQuotient_def :
    ⇑abcClassLinearEquivQuotient =
      Quotient.lift (Submodule.Quotient.mk : AbcTriple → AbcTriple ⧸ abcDiagSubmodule)
        quotientMk_eq_of_abcRel := rfl

@[simp] theorem abcClassLinearEquivQuotient_apply (t : AbcTriple) :
    abcClassLinearEquivQuotient (mkABC t) = Submodule.Quotient.mk t := rfl

@[simp] theorem abcClassLinearEquivQuotient_symm_apply (t : AbcTriple) :
    abcClassLinearEquivQuotient.symm (Submodule.Quotient.mk t) = mkABC t := rfl

end ShiftAndQuotient

section Normalization

/-- Minimum coordinate $\min(a, b, c)$ of an `AbcTriple`. -/
@[expose]
def normalizeMin (t : AbcTriple) : ℤ :=
  min (min t.a t.b) t.c

/-- Definitional unfolding of `normalizeMin`. -/
theorem normalizeMin_def (t : AbcTriple) : normalizeMin t = min (min t.a t.b) t.c := by rfl

@[simp] theorem normalizeMin_mk (a b c : ℤ) :
    normalizeMin ⟨a, b, c⟩ = min a (min b c) :=
  Int.min_assoc a b c

/-- Translating a triple by $(k, k, k)$ translates its minimum coordinate by $k$. -/
theorem normalizeMin_abcShift (k : ℤ) (t : AbcTriple) :
    normalizeMin (abcShift k t) = normalizeMin t + k := by
  simp only [normalizeMin_def, abcShift_a, abcShift_b, abcShift_c]
  omega

/-- Canonical representative $N(a, b, c) = (a - m, b - m, c - m)$ obtained by subtracting
$m = \min(a, b, c)$. -/
@[expose]
def normalizeABC (t : AbcTriple) : AbcTriple :=
  abcShift (-normalizeMin t) t

/-- Definitional unfolding of `normalizeABC`. -/
theorem normalizeABC_def (t : AbcTriple) :
    normalizeABC t = abcShift (-normalizeMin t) t := by rfl

@[simp] theorem normalizeABC_mk (a b c : ℤ) :
    normalizeABC ⟨a, b, c⟩ =
      ⟨a - min a (min b c), b - min a (min b c), c - min a (min b c)⟩ := by
  ext <;> simp [normalizeABC_def, sub_eq_add_neg]

@[simp] theorem normalizeMin_normalizeABC (t : AbcTriple) :
    normalizeMin (normalizeABC t) = 0 := by
  rw [normalizeABC_def, normalizeMin_abcShift, add_neg_cancel]

/-- Normalization stays within the same `abcRel` equivalence class. -/
theorem abcRel_normalizeABC (t : AbcTriple) : abcRel t (normalizeABC t) :=
  ⟨-normalizeMin t, normalizeABC_def t⟩

@[simp] theorem normalizeABC_abcShift (k : ℤ) (t : AbcTriple) :
    normalizeABC (abcShift k t) = normalizeABC t := by
  simp only [normalizeABC_def, normalizeMin_abcShift, abcShift_add]
  congr 1
  omega

@[simp] theorem normalizeABC_idem (t : AbcTriple) :
    normalizeABC (normalizeABC t) = normalizeABC t := by
  rw [normalizeABC_def, normalizeMin_normalizeABC, neg_zero, abcShift_zero]

/-- Two triples are `abcRel`-equivalent if and only if their normalizations agree. -/
theorem abcRel_iff_normalizeABC_eq (t₁ t₂ : AbcTriple) :
    abcRel t₁ t₂ ↔ normalizeABC t₁ = normalizeABC t₂ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (normalizeABC_abcShift k t₁).symm
  · intro h
    refine abcRel_trans (abcRel_normalizeABC t₁) ?_
    rw [h]
    exact abcRel_symm (abcRel_normalizeABC t₂)

/-- The first coordinate of `normalizeABC t` is nonnegative. -/
theorem nonneg_normalizeABC_a (t : AbcTriple) : 0 ≤ (normalizeABC t).a := by
  rw [normalizeABC_def, abcShift_a, normalizeMin_def]
  omega

/-- The second coordinate of `normalizeABC t` is nonnegative. -/
theorem nonneg_normalizeABC_b (t : AbcTriple) : 0 ≤ (normalizeABC t).b := by
  rw [normalizeABC_def, abcShift_b, normalizeMin_def]
  omega

/-- The third coordinate of `normalizeABC t` is nonnegative. -/
theorem nonneg_normalizeABC_c (t : AbcTriple) : 0 ≤ (normalizeABC t).c := by
  rw [normalizeABC_def, abcShift_c, normalizeMin_def]
  omega

/-- Any `abcRel`-equivalent representative whose minimum coordinate is zero coincides with
`normalizeABC t`. -/
theorem canonical_normalize_eq {t r : AbcTriple}
    (htr : abcRel t r) (hr : normalizeMin r = 0) : r = normalizeABC t := by
  obtain ⟨k, rfl⟩ := htr
  have hm : normalizeMin t + k = 0 := by
    rw [← normalizeMin_abcShift k t, hr]
  have hk : k = -normalizeMin t := by omega
  rw [hk, ← normalizeABC_def]

/-- Canonical normalization: every equivalence class modulo $(1, 1, 1)$ contains a unique triple
whose minimum coordinate is zero. -/
theorem existsUnique_canonical_normalize (t : AbcTriple) :
    ∃! r : AbcTriple, abcRel t r ∧ normalizeMin r = 0 :=
  ⟨normalizeABC t, ⟨abcRel_normalizeABC t, normalizeMin_normalizeABC t⟩,
    fun _ ⟨htr, hr⟩ ↦ canonical_normalize_eq htr hr⟩

end Normalization

section Conversions

/-- Forward coordinate conversion from primal integer indices $(x, y) \in \mathbb{Z}^2$ to
A--B--C coordinates $(x + 1 + \lfloor (y + 1)/2 \rfloor, y + 1, 0)$. -/
@[expose]
def forwardABC (x y : ℤ) : AbcTriple :=
  ⟨x + 1 + (y + 1) / 2, y + 1, 0⟩

/-- Definitional unfolding of `forwardABC`. -/
theorem forwardABC_def (x y : ℤ) :
    forwardABC x y = ⟨x + 1 + (y + 1) / 2, y + 1, 0⟩ := rfl

@[simp] theorem forwardABC_a (x y : ℤ) : (forwardABC x y).a = x + 1 + (y + 1) / 2 := rfl
@[simp] theorem forwardABC_b (x y : ℤ) : (forwardABC x y).b = y + 1 := rfl
@[simp] theorem forwardABC_c (x y : ℤ) : (forwardABC x y).c = 0 := rfl

private lemma int_ediv_two_eq_floor (n : ℤ) : n / 2 = Int.floor ((n : ℝ) / 2) := by
  have h : (n : ℝ) / 2 = (n : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  rw [h, Int.floor_div_natCast, Int.floor_intCast]
  norm_cast

/-- `forwardABC` agrees with the real-valued floor formula
$(x + 1 + \lfloor ((y : \mathbb{R}) + 1)/2 \rfloor, y + 1, 0)$. -/
theorem forwardABC_eq_floor (x y : ℤ) :
    forwardABC x y = ⟨x + 1 + Int.floor (((y : ℝ) + 1) / 2), y + 1, 0⟩ := by
  rw [forwardABC_def, int_ediv_two_eq_floor (y + 1)]
  push_cast
  rfl

/-- Reverse coordinate conversion
$(a, b, c) \mapsto (a - \lfloor (b + c)/2 \rfloor - 1, b - c - 1)$. -/
@[expose]
def reverseABC (t : AbcTriple) : ℤ × ℤ :=
  (t.a - (t.b + t.c) / 2 - 1, t.b - t.c - 1)

/-- Definitional unfolding of `reverseABC`. -/
theorem reverseABC_def (t : AbcTriple) :
    reverseABC t = (t.a - (t.b + t.c) / 2 - 1, t.b - t.c - 1) := rfl

/-- Normalized reverse coordinate conversion $D(a, b, c) = \mathrm{reverseABC}(N(a, b, c))$. -/
@[expose]
def decodeABC (t : AbcTriple) : ℤ × ℤ :=
  reverseABC (normalizeABC t)

/-- Definitional unfolding of `decodeABC`. -/
theorem decodeABC_def (t : AbcTriple) : decodeABC t = reverseABC (normalizeABC t) := rfl

/-- `reverseABC` agrees with the real-valued floor formula
$(a - \lfloor (b + c)/2 \rfloor - 1, b - c - 1)$. -/
theorem reverseABC_eq_floor (t : AbcTriple) :
    reverseABC t = (t.a - Int.floor (((t.b : ℝ) + t.c) / 2) - 1, t.b - t.c - 1) := by
  rw [reverseABC_def, int_ediv_two_eq_floor (t.b + t.c)]
  push_cast
  rfl

@[simp] theorem reverseABC_mk (a b c : ℤ) :
    reverseABC ⟨a, b, c⟩ = (a - (b + c) / 2 - 1, b - c - 1) := rfl

@[simp] theorem reverseABC_abcShift (k : ℤ) (t : AbcTriple) :
    reverseABC (abcShift k t) = reverseABC t := by
  simp only [reverseABC_def, abcShift_a, abcShift_b, abcShift_c]
  have hdiv : (t.b + k + (t.c + k)) / 2 = (t.b + t.c) / 2 + k := by
    rw [show t.b + k + (t.c + k) = (t.b + t.c) + 2 * k by ring,
      Int.add_mul_ediv_left _ _ (by norm_num)]
  ext <;> dsimp <;> omega

/-- Translation invariance of the normalized inverse map: $D(a + k, b + k, c + k) = D(a, b, c)$. -/
@[simp] theorem decodeABC_abcShift (k : ℤ) (t : AbcTriple) :
    decodeABC (abcShift k t) = decodeABC t := by
  rw [decodeABC_def, normalizeABC_abcShift, ← decodeABC_def]

/-- Because `reverseABC` is translation-invariant, `decodeABC t` equals `reverseABC t` for every
(not necessarily normalized) triple `t`. -/
theorem decodeABC_eq_reverseABC (t : AbcTriple) : decodeABC t = reverseABC t := by
  rw [decodeABC_def, normalizeABC_def, reverseABC_abcShift]

/-- Two `abcRel`-equivalent triples decode to the same planar pair. -/
theorem decodeABC_eq_of_abcRel (t₁ t₂ : AbcTriple) (h : abcRel t₁ t₂) :
    decodeABC t₁ = decodeABC t₂ := by
  obtain ⟨k, rfl⟩ := h
  exact (decodeABC_abcShift k t₁).symm

/-- Normalized reverse coordinate conversion descended to the quotient `AbcClass`. -/
@[expose]
def decodeABCClass : AbcClass → ℤ × ℤ :=
  Quotient.lift decodeABC decodeABC_eq_of_abcRel

/-- Definitional unfolding of `decodeABCClass`. -/
theorem decodeABCClass_def :
    decodeABCClass = Quotient.lift decodeABC decodeABC_eq_of_abcRel := rfl

@[simp] theorem decodeABCClass_mkABC (t : AbcTriple) :
    decodeABCClass (mkABC t) = decodeABC t := rfl

/-- `reverseABC` is a left inverse to `forwardABC`. -/
@[simp] theorem reverseABC_forwardABC (x y : ℤ) :
    reverseABC (forwardABC x y) = (x, y) := by
  rw [reverseABC_def, forwardABC_a, forwardABC_b, forwardABC_c]
  ext <;> dsimp <;> omega

/-- `decodeABC` is a left inverse to `forwardABC`. -/
@[simp] theorem decodeABC_forwardABC (x y : ℤ) :
    decodeABC (forwardABC x y) = (x, y) := by
  rw [decodeABC_eq_reverseABC, reverseABC_forwardABC]

/-- Applying `forwardABC` to `decodeABC t` recovers a triple `abcRel`-equivalent to `t`. -/
theorem abcRel_forwardABC_decodeABC (t : AbcTriple) :
    abcRel (forwardABC (decodeABC t).1 (decodeABC t).2) t := by
  rw [decodeABC_eq_reverseABC]
  refine ⟨t.c, ?_⟩
  simp only [reverseABC_def, forwardABC_def, abcShift_def]
  have hdiv : (t.b + t.c) / 2 = (t.b - t.c) / 2 + t.c := by
    rw [show t.b + t.c = (t.b - t.c) + 2 * t.c by ring,
      Int.add_mul_ediv_left _ _ (by norm_num)]
  ext <;> dsimp <;> omega

/-- Equivalence between primal lattice indices $\mathbb{Z} \times \mathbb{Z}$ and `AbcClass`. -/
@[expose]
def forwardReverseEquiv : (ℤ × ℤ) ≃ AbcClass where
  toFun p := mkABC (forwardABC p.1 p.2)
  invFun := decodeABCClass
  left_inv p := by
    change decodeABCClass (mkABC (forwardABC p.1 p.2)) = p
    simp
  right_inv c := Quotient.inductionOn c fun t ↦ by
    change mkABC (forwardABC (decodeABC t).1 (decodeABC t).2) = mkABC t
    exact (mkABC_eq_iff _ _).mpr (abcRel_forwardABC_decodeABC t)

/-- Definitional unfolding of `forwardReverseEquiv`. -/
theorem forwardReverseEquiv_def :
    ⇑forwardReverseEquiv = fun p : ℤ × ℤ ↦ mkABC (forwardABC p.1 p.2) := rfl

@[simp] theorem forwardReverseEquiv_apply (p : ℤ × ℤ) :
    forwardReverseEquiv p = mkABC (forwardABC p.1 p.2) := rfl

@[simp] theorem forwardReverseEquiv_symm_apply (c : AbcClass) :
    forwardReverseEquiv.symm c = decodeABCClass c := rfl

end Conversions

section TruncatingDivision

/-- C-style forward coordinate conversion using truncating integer division `Int.tdiv`. -/
@[expose]
def forwardABCTdiv (x y : ℤ) : AbcTriple :=
  ⟨x + 1 + Int.tdiv (y + 1) 2, y + 1, 0⟩

/-- Definitional unfolding of `forwardABCTdiv`. -/
theorem forwardABCTdiv_def (x y : ℤ) :
    forwardABCTdiv x y = ⟨x + 1 + Int.tdiv (y + 1) 2, y + 1, 0⟩ := by rfl

@[simp] theorem forwardABCTdiv_a (x y : ℤ) :
    (forwardABCTdiv x y).a = x + 1 + Int.tdiv (y + 1) 2 := by rfl
@[simp] theorem forwardABCTdiv_b (x y : ℤ) : (forwardABCTdiv x y).b = y + 1 := by rfl
@[simp] theorem forwardABCTdiv_c (x y : ℤ) : (forwardABCTdiv x y).c = 0 := by rfl

/-- C-style reverse coordinate conversion using truncating integer division `Int.tdiv`. -/
@[expose]
def reverseABCTdiv (t : AbcTriple) : ℤ × ℤ :=
  (t.a - Int.tdiv (t.b + t.c) 2 - 1, t.b - t.c - 1)

/-- Definitional unfolding of `reverseABCTdiv`. -/
theorem reverseABCTdiv_def (t : AbcTriple) :
    reverseABCTdiv t = (t.a - Int.tdiv (t.b + t.c) 2 - 1, t.b - t.c - 1) := by rfl

@[simp] theorem reverseABCTdiv_mk (a b c : ℤ) :
    reverseABCTdiv ⟨a, b, c⟩ = (a - Int.tdiv (b + c) 2 - 1, b - c - 1) := by rfl

/-- On the domain $y \ge -1$, C truncating integer division agrees with floor division in the
forward conversion. -/
theorem forwardABCTdiv_eq_forwardABC_of_neg_one_le {x y : ℤ} (hy : -1 ≤ y) :
    forwardABCTdiv x y = forwardABC x y := by
  rw [forwardABCTdiv_def, forwardABC_def, Int.tdiv_eq_ediv_of_nonneg (by omega)]

/-- At $y = -2$, truncating integer division disagrees with floor division in `forwardABC`. -/
theorem forwardABCTdiv_ne_forwardABC_at_neg_two (x : ℤ) :
    forwardABCTdiv x (-2) ≠ forwardABC x (-2) := by
  rw [forwardABCTdiv_def, forwardABC_def]
  intro h
  have ha := congrArg AbcTriple.a h
  dsimp at ha
  norm_num at ha

/-- After normalization, $b + c \ge 0$, so `reverseABCTdiv` agrees unconditionally with
`decodeABC`. -/
theorem reverseABCTdiv_normalizeABC_eq_decodeABC (t : AbcTriple) :
    reverseABCTdiv (normalizeABC t) = decodeABC t := by
  rw [reverseABCTdiv_def, decodeABC_def, reverseABC_def,
    Int.tdiv_eq_ediv_of_nonneg (add_nonneg (nonneg_normalizeABC_b t) (nonneg_normalizeABC_c t))]

end TruncatingDivision

section CubeCoordinates

/-- The cube-coordinate $\mathbb{Z}$-submodule
$\{ (q, r, s) \in \mathbb{Z}^3 \mid q + r + s = 0 \}$. -/
@[expose]
def cubePlaneSubmodule : Submodule ℤ (ℤ × ℤ × ℤ) where
  carrier := {q : ℤ × ℤ × ℤ | q.1 + q.2.1 + q.2.2 = 0}
  add_mem' := by
    intro x y hx hy
    change (x + y).1 + (x + y).2.1 + (x + y).2.2 = 0
    change x.1 + x.2.1 + x.2.2 = 0 at hx
    change y.1 + y.2.1 + y.2.2 = 0 at hy
    dsimp
    omega
  zero_mem' := rfl
  smul_mem' := by
    intro k x hx
    change (k • x).1 + (k • x).2.1 + (k • x).2.2 = 0
    change x.1 + x.2.1 + x.2.2 = 0 at hx
    change k * x.1 + k * x.2.1 + k * x.2.2 = 0
    calc k * x.1 + k * x.2.1 + k * x.2.2
        = k * (x.1 + x.2.1 + x.2.2) := by ring
      _ = 0 := by rw [hx, mul_zero]

/-- Definitional carrier equality for `cubePlaneSubmodule`. -/
theorem cubePlaneSubmodule_def :
    (cubePlaneSubmodule : Set (ℤ × ℤ × ℤ)) =
      {q : ℤ × ℤ × ℤ | q.1 + q.2.1 + q.2.2 = 0} := rfl

@[simp] theorem mem_cubePlaneSubmodule_iff (q : ℤ × ℤ × ℤ) :
    q ∈ cubePlaneSubmodule ↔ q.1 + q.2.1 + q.2.2 = 0 := Iff.rfl

/-- The difference triple $(a - c, b - a, c - b)$ belongs to `cubePlaneSubmodule`. -/
theorem abcToCube_mem (t : AbcTriple) :
    (t.a - t.c, t.b - t.a, t.c - t.b) ∈ cubePlaneSubmodule := by
  rw [mem_cubePlaneSubmodule_iff]
  ring

/-- The cube-coordinate image $(a - c, b - a, c - b)$ is invariant under `abcRel`. -/
theorem abcToCube_eq_of_abcRel (t₁ t₂ : AbcTriple) (h : abcRel t₁ t₂) :
    (⟨(t₁.a - t₁.c, t₁.b - t₁.a, t₁.c - t₁.b), abcToCube_mem t₁⟩ : cubePlaneSubmodule) =
      ⟨(t₂.a - t₂.c, t₂.b - t₂.a, t₂.c - t₂.b), abcToCube_mem t₂⟩ := by
  obtain ⟨k, rfl⟩ := h
  ext <;> dsimp <;> ring

/-- Linear isomorphism sending `mkABC ⟨a, b, c⟩` to the standard cube coordinate
$(a - c, b - a, c - b)$ in `cubePlaneSubmodule`. -/
@[expose]
def abcToCubeLinearEquiv : AbcClass ≃ₗ[ℤ] cubePlaneSubmodule where
  toFun := Quotient.lift
    (fun t ↦ ⟨(t.a - t.c, t.b - t.a, t.c - t.b), abcToCube_mem t⟩)
    abcToCube_eq_of_abcRel
  invFun q := mkABC ⟨q.1.1, -q.1.2.2, 0⟩
  left_inv x := Quotient.inductionOn x fun t ↦ by
    change mkABC ⟨t.a - t.c, -(t.c - t.b), 0⟩ = mkABC t
    rw [mkABC_eq_iff]
    exact ⟨t.c, by ext <;> simp⟩
  right_inv q := by
    have hq := (mem_cubePlaneSubmodule_iff q.1).mp q.2
    change (⟨((q.1.1 - 0 : ℤ), (-q.1.2.2 - q.1.1 : ℤ), (0 - (-q.1.2.2) : ℤ)), _⟩ :
      cubePlaneSubmodule) = q
    ext <;> dsimp <;> omega
  map_add' x y := Quotient.inductionOn₂ x y fun a b ↦ by
    change (⟨((a + b).a - (a + b).c, (a + b).b - (a + b).a, (a + b).c - (a + b).b), _⟩ :
      cubePlaneSubmodule) =
      ⟨(a.a - a.c, a.b - a.a, a.c - a.b), abcToCube_mem a⟩ +
        ⟨(b.a - b.c, b.b - b.a, b.c - b.b), abcToCube_mem b⟩
    ext <;> dsimp <;> ring
  map_smul' k x := Quotient.inductionOn x fun t ↦ by
    change (⟨((k • t).a - (k • t).c, (k • t).b - (k • t).a, (k • t).c - (k • t).b), _⟩ :
      cubePlaneSubmodule) = k • ⟨(t.a - t.c, t.b - t.a, t.c - t.b), abcToCube_mem t⟩
    ext <;> change _ = k * _ <;> simp <;> ring

/-- Definitional unfolding of `abcToCubeLinearEquiv`. -/
theorem abcToCubeLinearEquiv_def :
    ⇑abcToCubeLinearEquiv =
      Quotient.lift
        (fun t ↦ (⟨(t.a - t.c, t.b - t.a, t.c - t.b), abcToCube_mem t⟩ : cubePlaneSubmodule))
        abcToCube_eq_of_abcRel := rfl

@[simp] theorem abcToCubeLinearEquiv_mkABC (t : AbcTriple) :
    abcToCubeLinearEquiv (mkABC t) =
      ⟨(t.a - t.c, t.b - t.a, t.c - t.b), abcToCube_mem t⟩ := rfl

@[simp] theorem abcToCubeLinearEquiv_symm_apply (q : cubePlaneSubmodule) :
    abcToCubeLinearEquiv.symm q = mkABC ⟨q.1.1, -q.1.2.2, 0⟩ := rfl

/-- The difference pair $(a - c, b - c)$ is invariant under `abcRel`. -/
theorem abcToPlane_eq_of_abcRel (t₁ t₂ : AbcTriple) (h : abcRel t₁ t₂) :
    (t₁.a - t₁.c, t₁.b - t₁.c) = (t₂.a - t₂.c, t₂.b - t₂.c) := by
  obtain ⟨k, rfl⟩ := h
  ext <;> dsimp <;> ring

/-- Direct $\mathbb{Z}$-linear isomorphism `AbcClass ≃ₗ[ℤ] (ℤ × ℤ)`, witnessing that `AbcClass` is
a rank-two free $\mathbb{Z}$-lattice. -/
@[expose]
def abcClassLinearEquivPlane : AbcClass ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun := Quotient.lift (fun t ↦ (t.a - t.c, t.b - t.c)) abcToPlane_eq_of_abcRel
  invFun p := mkABC ⟨p.1, p.2, 0⟩
  left_inv x := Quotient.inductionOn x fun t ↦ by
    change mkABC ⟨t.a - t.c, t.b - t.c, 0⟩ = mkABC t
    rw [mkABC_eq_iff]
    exact ⟨t.c, by ext <;> simp⟩
  right_inv p := by
    change (p.1 - 0, p.2 - 0) = p
    ext <;> dsimp <;> ring
  map_add' x y := Quotient.inductionOn₂ x y fun a b ↦ by
    change ((a + b).a - (a + b).c, (a + b).b - (a + b).c) =
      (a.a - a.c, a.b - a.c) + (b.a - b.c, b.b - b.c)
    ext <;> dsimp <;> ring
  map_smul' k x := Quotient.inductionOn x fun t ↦ by
    change ((k • t).a - (k • t).c, (k • t).b - (k • t).c) =
      k • (t.a - t.c, t.b - t.c)
    ext <;> change _ = k * _ <;> simp <;> ring

/-- Definitional unfolding of `abcClassLinearEquivPlane`. -/
theorem abcClassLinearEquivPlane_def :
    ⇑abcClassLinearEquivPlane =
      Quotient.lift (fun t : AbcTriple ↦ (t.a - t.c, t.b - t.c)) abcToPlane_eq_of_abcRel :=
  rfl

@[simp] theorem abcClassLinearEquivPlane_mkABC (t : AbcTriple) :
    abcClassLinearEquivPlane (mkABC t) = (t.a - t.c, t.b - t.c) := rfl

@[simp] theorem abcClassLinearEquivPlane_symm_apply (p : ℤ × ℤ) :
    abcClassLinearEquivPlane.symm p = mkABC ⟨p.1, p.2, 0⟩ := rfl

/-- `AbcClass` is nontrivial. -/
instance instNontrivialAbcClass : Nontrivial AbcClass :=
  ⟨⟨mkABC 0, mkABC ⟨1, 0, 0⟩, fun h ↦ by
    have h' := congrArg (fun x ↦ (abcClassLinearEquivPlane x).1) h
    simp at h'⟩⟩

end CubeCoordinates

end Papers.arxiv_2610_25451
