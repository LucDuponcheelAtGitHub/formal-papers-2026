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

/-!
# Kernel Checker for the Separation Certificates

Purely natural-number arithmetic over `ℤ[φ]`, polynomial bounds over `[-1, 1]` and `[-1, 1]^2`,
and kernel-reducible certificate tree checkers `checkTreeR` and `checkTreeC` for the real and
complex cases of the separation theorem.

## Main declarations

- `Papers.arxiv_2611_11577.ZPhi`: representation `(a⁺ - a⁻) + (b⁺ - b⁻) φ` of `ℤ[φ]`.
- `Papers.arxiv_2611_11577.FTerm`: separated `(s, t)`/`(s', t')` bound term for `a · w`.
- `Papers.arxiv_2611_11577.CertTreeR`, `checkTreeR`: real-case certificate trees.
- `Papers.arxiv_2611_11577.CertTreeC`, `checkTreeC`: complex-case certificate trees.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 4 and Table 1
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_11577

/-- Element `(ap - am) + (bp - bm) φ` of `ℤ[φ]`, stored as four natural numbers so that
Lean's kernel can evaluate arithmetic and exact sign checks natively via GMP `Nat` operations. -/
structure ZPhi where
  /-- Positive integer part. -/
  ap : Nat
  /-- Negative integer part. -/
  am : Nat
  /-- Positive `φ`-coefficient. -/
  bp : Nat
  /-- Negative `φ`-coefficient. -/
  bm : Nat

/-- Normalize a `ZPhi` value by cancelling common parts of `ap, am` and `bp, bm`. -/
@[inline] def ZPhi.norm (x : ZPhi) : ZPhi :=
  ⟨x.ap - x.am, x.am - x.ap, x.bp - x.bm, x.bm - x.bp⟩

/-- Addition in `ℤ[φ]`. -/
@[inline] def ZPhi.add (x y : ZPhi) : ZPhi :=
  ⟨x.ap + y.ap, x.am + y.am, x.bp + y.bp, x.bm + y.bm⟩

/-- Subtraction in `ℤ[φ]`. -/
@[inline] def ZPhi.sub (x y : ZPhi) : ZPhi :=
  ⟨x.ap + y.am, x.am + y.ap, x.bp + y.bm, x.bm + y.bp⟩

/-- Negation in `ℤ[φ]`. -/
@[inline] def ZPhi.neg (x : ZPhi) : ZPhi :=
  ⟨x.am, x.ap, x.bm, x.bp⟩

/-- Multiplication in `ℤ[φ]` using `φ^2 = φ + 1`. -/
@[inline] def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.ap * y.ap + x.am * y.am + x.bp * y.bp + x.bm * y.bm,
   x.ap * y.am + x.am * y.ap + x.bp * y.bm + x.bm * y.bp,
   x.ap * y.bp + x.am * y.bm + x.bp * y.ap + x.bm * y.am + x.bp * y.bp + x.bm * y.bm,
   x.ap * y.bm + x.am * y.bp + x.bp * y.am + x.bm * y.ap + x.bp * y.bm + x.bm * y.bp⟩

/-- Scalar multiplication by a natural number. -/
@[inline] def ZPhi.smulNat (k : Nat) (x : ZPhi) : ZPhi :=
  ⟨k * x.ap, k * x.am, k * x.bp, k * x.bm⟩

/-- Scalar multiplication by `(sp - sm) : ℤ`. -/
@[inline] def ZPhi.smulDiff (sp sm : Nat) (x : ZPhi) : ZPhi :=
  ⟨sp * x.ap + sm * x.am, sp * x.am + sm * x.ap,
   sp * x.bp + sm * x.bm, sp * x.bm + sm * x.bp⟩

/-- Square of a natural number, avoiding duplicate kernel expression reduction. -/
@[inline] def sqNat (n : Nat) : Nat := n * n

/-- Exact strict positivity test on four components `ap - am + (bp - bm) φ > 0`. -/
def ZPhi.posAux (ap am bp bm : Nat) : Bool :=
  let wp := 2 * ap + bp
  let wm := 2 * am + bm
  cond (Nat.ble wp wm)
    (cond (Nat.ble bp bm) false (Nat.ble (sqNat (wm - wp) + 1) (5 * sqNat (bp - bm))))
    (cond (Nat.ble bm bp) true (Nat.ble (5 * sqNat (bm - bp) + 1) (sqNat (wp - wm))))

/-- Exact strict positivity test `a + b φ > 0`. -/
def ZPhi.pos (x : ZPhi) : Bool :=
  ZPhi.posAux x.ap x.am x.bp x.bm

/-- Exact nonnegativity test on four components `ap - am + (bp - bm) φ ≥ 0`. -/
def ZPhi.nonnegAux (ap am bp bm : Nat) : Bool :=
  let wp := 2 * ap + bp
  let wm := 2 * am + bm
  cond (Nat.ble wp wm)
    (cond (Nat.ble bp bm) (cond (Nat.beq wp wm) (Nat.beq bp bm) false)
      (Nat.ble (sqNat (wm - wp)) (5 * sqNat (bp - bm))))
    (cond (Nat.ble bm bp) true
      (Nat.ble (5 * sqNat (bm - bp)) (sqNat (wp - wm))))

/-- Exact nonnegativity test `a + b φ ≥ 0`. -/
def ZPhi.nonneg (x : ZPhi) : Bool :=
  ZPhi.nonnegAux x.ap x.am x.bp x.bm

/-- Exact absolute value in `ℤ[φ]`. -/
@[inline] def ZPhi.abs (x : ZPhi) : ZPhi :=
  let ap := x.ap - x.am
  let am := x.am - x.ap
  let bp := x.bp - x.bm
  let bm := x.bm - x.bp
  cond (ZPhi.nonnegAux ap am bp bm) ⟨ap, am, bp, bm⟩ ⟨am, ap, bm, bp⟩

/-- Exact `min x 0` in `ℤ[φ]`. -/
@[inline] def ZPhi.minZero (x : ZPhi) : ZPhi :=
  let ap := x.ap - x.am
  let am := x.am - x.ap
  let bp := x.bp - x.bm
  let bm := x.bm - x.bp
  cond (ZPhi.nonnegAux ap am bp bm) ⟨0, 0, 0, 0⟩ ⟨ap, am, bp, bm⟩

/-- Three-component vector over `ℤ[φ]`. -/
structure Vec3 where
  /-- First coordinate. -/
  x : ZPhi
  /-- Second coordinate. -/
  y : ZPhi
  /-- Third coordinate. -/
  z : ZPhi

/-- Univariate quadratic polynomial `c0 + c1 τ + c2 τ^2` over `ℤ[φ]`. -/
structure Poly1 where
  /-- Constant coefficient. -/
  c0 : ZPhi
  /-- Linear coefficient in `τ`. -/
  c1 : ZPhi
  /-- Quadratic coefficient in `τ^2`. -/
  c2 : ZPhi

/-- Three-vector of univariate quadratic polynomials. -/
structure Poly1Vec where
  /-- First coordinate polynomial. -/
  x : Poly1
  /-- Second coordinate polynomial. -/
  y : Poly1
  /-- Third coordinate polynomial. -/
  z : Poly1

/-- Lower bound on `c1 τ + c2 τ^2` for `τ ∈ [-1, 1]`. -/
def Poly1.minRest (p : Poly1) : ZPhi :=
  ZPhi.sub (ZPhi.minZero p.c2) (ZPhi.abs p.c1)

/-- `ℓ^1`-norm `|c1| + |c2|` of the non-constant part of a `Poly1`. -/
def Poly1.l1Rest (p : Poly1) : ZPhi :=
  ZPhi.add (ZPhi.abs p.c1) (ZPhi.abs p.c2)

/-- Bivariate quadratic polynomial `c0 + cs s + ct t + css s^2 + cst s t + ctt t^2`
over `ℤ[φ]`. -/
structure Poly2 where
  /-- Constant coefficient. -/
  c0 : ZPhi
  /-- Linear `s` coefficient. -/
  cs : ZPhi
  /-- Linear `t` coefficient. -/
  ct : ZPhi
  /-- Quadratic `s^2` coefficient. -/
  css : ZPhi
  /-- Cross `s t` coefficient. -/
  cst : ZPhi
  /-- Quadratic `t^2` coefficient. -/
  ctt : ZPhi

/-- Lower bound on `cs s + ct t + css s^2 + cst s t + ctt t^2` over `(s, t) ∈ [-1, 1]^2`. -/
def Poly2.minRest (p : Poly2) : ZPhi :=
  ZPhi.sub (ZPhi.add (ZPhi.minZero p.css) (ZPhi.minZero p.ctt))
    (ZPhi.add (ZPhi.abs p.cs) (ZPhi.add (ZPhi.abs p.ct) (ZPhi.abs p.cst)))

/-- `ℓ^1`-norm of the non-constant part of a `Poly2`. -/
def Poly2.l1Rest (p : Poly2) : ZPhi :=
  ZPhi.add (ZPhi.abs p.cs) (ZPhi.add (ZPhi.abs p.ct)
    (ZPhi.add (ZPhi.abs p.css) (ZPhi.add (ZPhi.abs p.cst) (ZPhi.abs p.ctt))))

/-- Three-vector of bivariate quadratic polynomials. -/
structure PolyVec where
  /-- First coordinate polynomial. -/
  x : Poly2
  /-- Second coordinate polynomial. -/
  y : Poly2
  /-- Third coordinate polynomial. -/
  z : Poly2

/-- Apply `P_cᵀ` to a 3-vector `v` over `ℤ[φ]`, for chart index `c ∈ {0,...,5}`. -/
def applyChartT (c : Nat) (v : Vec3) : Vec3 :=
  match c with
  | 0 => v
  | 1 => ⟨v.x, ZPhi.neg v.y, ZPhi.neg v.z⟩
  | 2 => ⟨v.y, v.z, v.x⟩
  | 3 => ⟨v.y, ZPhi.neg v.z, ZPhi.neg v.x⟩
  | 4 => ⟨v.z, v.x, v.y⟩
  | _ => ⟨v.z, ZPhi.neg v.x, ZPhi.neg v.y⟩

/-- Compute `N^2 Q(u, v)ᵀ v` as a `PolyVec` in local cell coordinates `(s, t) ∈ [-1, 1]^2`
for cell `(m, j, k)`, where `N = 2^(m + 1)`. -/
def qPolyVecFast (m j k : Nat) (v : Vec3) : PolyVec :=
  let twoM := Nat.pow 2 m
  let n := 2 * twoM
  let n2 := n * n
  let up := 2 * j + 1
  let vp := 2 * k + 1
  let u2p := up * up + twoM * twoM
  let u2m := 2 * up * twoM
  let v2p := vp * vp + twoM * twoM
  let v2m := 2 * vp * twoM
  let uvp := up * vp + twoM * twoM
  let uvm := up * twoM + twoM * vp
  let q00p := n2 + u2p + v2m
  let q00m := u2m + v2p
  let q11p := n2 + v2p + u2m
  let q11m := v2m + u2p
  let q22p := n2 + u2m + v2m
  let q22m := u2p + v2p
  let q01p := 2 * uvp
  let q01m := 2 * uvm
  let twoN := 2 * n
  let q02p := twoN * vp
  let q02m := twoN * twoM
  let q12p := twoN * up
  let q12m := twoN * twoM
  let twoup := 2 * up
  let twoum := 2 * twoM
  let twovp := 2 * vp
  let twovm := 2 * twoM
  let x0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q00p q00m v.x)
    (ZPhi.sub (ZPhi.smulDiff q01p q01m v.y) (ZPhi.smulDiff q02p q02m v.z)))
  let xs := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twoup twoum v.x)
    (ZPhi.smulDiff twovp twovm v.y))
  let xt := ZPhi.norm (ZPhi.sub (ZPhi.smulDiff twoup twoum v.y)
    (ZPhi.add (ZPhi.smulDiff twovp twovm v.x) (ZPhi.smulNat twoN v.z)))
  let px : Poly2 := ⟨x0, xs, xt, v.x, ZPhi.smulNat 2 v.y, ZPhi.neg v.x⟩
  let y0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q01p q01m v.x)
    (ZPhi.add (ZPhi.smulDiff q11p q11m v.y) (ZPhi.smulDiff q12p q12m v.z)))
  let ys := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twovp twovm v.x)
    (ZPhi.sub (ZPhi.smulNat twoN v.z) (ZPhi.smulDiff twoup twoum v.y)))
  let yt := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twoup twoum v.x)
    (ZPhi.smulDiff twovp twovm v.y))
  let py : Poly2 := ⟨y0, ys, yt, ZPhi.neg v.y, ZPhi.smulNat 2 v.x, v.y⟩
  let z0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q02p q02m v.x)
    (ZPhi.sub (ZPhi.smulDiff q22p q22m v.z) (ZPhi.smulDiff q12p q12m v.y)))
  let zs := ZPhi.norm (ZPhi.neg (ZPhi.add (ZPhi.smulNat twoN v.y)
    (ZPhi.smulDiff twoup twoum v.z)))
  let zt := ZPhi.norm (ZPhi.sub (ZPhi.smulNat twoN v.x)
    (ZPhi.smulDiff twovp twovm v.z))
  let pz : Poly2 := ⟨z0, zs, zt, ZPhi.neg v.z, ⟨0, 0, 0, 0⟩, ZPhi.neg v.z⟩
  ⟨px, py, pz⟩

/-- Conjugate normals `nᵢ'` for `i ∈ {0,...,9}`. -/
def normConj (i : Nat) : Vec3 :=
  match i with
  | 0 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩
  | 2 => ⟨⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 3 => ⟨⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 4 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩⟩
  | 5 => ⟨⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 7 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩⟩
  | 8 => ⟨⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩
  | _ => ⟨⟨1, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- Vertices `v_{i,k}` of the 10 representative faces `F₀,...,F₉`. -/
def faceVert (i k : Nat) : Vec3 :=
  match i, k with
  | 0, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 0, 1 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 0, 2 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 1, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 1, 1 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 1, 2 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 2, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 2, 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 2, 2 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 3, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 3, 1 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 3, 2 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 4, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 4, 1 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 4, 2 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 5, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩
  | 5, 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 5, 2 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 6, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩
  | 6, 1 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 6, 2 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 7, 0 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩
  | 7, 1 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 7, 2 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 8, 0 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 8, 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 8, 2 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 9, 0 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 9, 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | _, _ => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩

/-- The 16 Pythagorean phase triples `(X⁺, X⁻, Y, D)` from Table 1. -/
def phaseXYZ (p : Nat) : Nat × Nat × Nat × Nat :=
  match p with
  | 0  => (1, 0, 0, 1)
  | 1  => (99, 0, 20, 101)
  | 2  => (12, 0, 5, 13)
  | 3  => (91, 0, 60, 109)
  | 4  => (119, 0, 120, 169)
  | 5  => (161, 0, 240, 289)
  | 6  => (5, 0, 12, 13)
  | 7  => (20, 0, 99, 101)
  | 8  => (0, 0, 1, 1)
  | 9  => (0, 99, 20, 101)
  | 10 => (0, 12, 5, 13)
  | 11 => (0, 91, 60, 109)
  | 12 => (0, 119, 120, 169)
  | 13 => (0, 161, 240, 289)
  | 14 => (0, 5, 12, 13)
  | _  => (0, 20, 99, 101)

/-- Scale a `Poly2` by `(sp - sm) : ℤ`. -/
@[inline] def polyScaleDiff (sp sm : Nat) (p : Poly2) : Poly2 :=
  ⟨ZPhi.smulDiff sp sm p.c0, ZPhi.smulDiff sp sm p.cs, ZPhi.smulDiff sp sm p.ct,
   ZPhi.smulDiff sp sm p.css, ZPhi.smulDiff sp sm p.cst, ZPhi.smulDiff sp sm p.ctt⟩

/-- Subtract two `Poly2` values. -/
@[inline] def polySub (a b : Poly2) : Poly2 :=
  ⟨ZPhi.sub a.c0 b.c0, ZPhi.sub a.cs b.cs, ZPhi.sub a.ct b.ct,
   ZPhi.sub a.css b.css, ZPhi.sub a.cst b.cst, ZPhi.sub a.ctt b.ctt⟩

/-- Add two `Poly2` values. -/
@[inline] def polyAdd (a b : Poly2) : Poly2 :=
  ⟨ZPhi.add a.c0 b.c0, ZPhi.add a.cs b.cs, ZPhi.add a.ct b.ct,
   ZPhi.add a.css b.css, ZPhi.add a.cst b.cst, ZPhi.add a.ctt b.ctt⟩

/-- Normalize all coefficients of a `Poly2`. -/
@[inline] def polyNorm (p : Poly2) : Poly2 :=
  ⟨ZPhi.norm p.c0, ZPhi.norm p.cs, ZPhi.norm p.ct,
   ZPhi.norm p.css, ZPhi.norm p.cst, ZPhi.norm p.ctt⟩

/-- Precompute the `ℓ^1`-norms of the non-constant parts of a `PolyVec`. -/
@[inline] def l1Vec (v : PolyVec) : ZPhi × ZPhi × ZPhi :=
  (Poly2.l1Rest v.x, Poly2.l1Rest v.y, Poly2.l1Rest v.z)

/-- Separated `(s, t)`/`(s', t')` form for `a · w`, splitting constant, `s,t`-polynomial,
`s',t'`-polynomial, and cross `ℓ^1` error bound. -/
structure FTerm where
  /-- Constant coefficient `a⁰ · w⁰`. -/
  const : ZPhi
  /-- Pure `(s, t)` quadratic part `ã(s, t) · w⁰`. -/
  pst : Poly2
  /-- Pure `(s', t')` quadratic part `a⁰ · w̃(s', t')`. -/
  pstp : Poly2
  /-- Cross `ℓ^1` bound `∑ ‖ã_l‖₁ ‖w̃_l‖₁`. -/
  cross : ZPhi

/-- Compute the `(x, y)`-contribution to `FTerm` (independent of `z`). -/
def mkFTermXY (a : PolyVec) (l1x l1y : ZPhi) (xp xm y : Nat) (r : PolyVec) : FTerm :=
  let wx := polyNorm (polySub (polyScaleDiff xp xm r.x) (polyScaleDiff y 0 r.y))
  let wy := polyNorm (polyAdd (polyScaleDiff y 0 r.x) (polyScaleDiff xp xm r.y))
  let const := ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.c0) (ZPhi.mul a.y.c0 wy.c0))
  let pst : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cs wx.c0) (ZPhi.mul a.y.cs wy.c0)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ct wx.c0) (ZPhi.mul a.y.ct wy.c0)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.css wx.c0) (ZPhi.mul a.y.css wy.c0)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.cst wx.c0) (ZPhi.mul a.y.cst wy.c0)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.ctt wx.c0) (ZPhi.mul a.y.ctt wy.c0))⟩
  let pstp : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cs) (ZPhi.mul a.y.c0 wy.cs)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ct) (ZPhi.mul a.y.c0 wy.ct)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.css) (ZPhi.mul a.y.c0 wy.css)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.cst) (ZPhi.mul a.y.c0 wy.cst)),
     ZPhi.norm (ZPhi.add (ZPhi.mul a.x.c0 wx.ctt) (ZPhi.mul a.y.c0 wy.ctt))⟩
  let cross := ZPhi.norm
    (ZPhi.add (ZPhi.mul l1x (Poly2.l1Rest wx)) (ZPhi.mul l1y (Poly2.l1Rest wy)))
  ⟨const, pst, pstp, cross⟩

/-- Compute the `+d · z` contribution to `FTerm` from the third coordinate `rz`. -/
def mkFTermZ (a : PolyVec) (l1z : ZPhi) (d : Nat) (rz : Poly2) : FTerm :=
  let wz := polyNorm (polyScaleDiff d 0 rz)
  let const := ZPhi.norm (ZPhi.mul a.z.c0 wz.c0)
  let pst : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.norm (ZPhi.mul a.z.cs wz.c0),
     ZPhi.norm (ZPhi.mul a.z.ct wz.c0),
     ZPhi.norm (ZPhi.mul a.z.css wz.c0),
     ZPhi.norm (ZPhi.mul a.z.cst wz.c0),
     ZPhi.norm (ZPhi.mul a.z.ctt wz.c0)⟩
  let pstp : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.norm (ZPhi.mul a.z.c0 wz.cs),
     ZPhi.norm (ZPhi.mul a.z.c0 wz.ct),
     ZPhi.norm (ZPhi.mul a.z.c0 wz.css),
     ZPhi.norm (ZPhi.mul a.z.c0 wz.cst),
     ZPhi.norm (ZPhi.mul a.z.c0 wz.ctt)⟩
  let cross := ZPhi.norm (ZPhi.mul l1z (Poly2.l1Rest wz))
  ⟨const, pst, pstp, cross⟩

/-- Combine `xy` and `+d` parts into an `FTerm` at `z = +d`. -/
@[inline] def addFTerm (xy z : FTerm) : FTerm :=
  ⟨ZPhi.add xy.const z.const, polyAdd xy.pst z.pst, polyAdd xy.pstp z.pstp,
   ZPhi.add xy.cross z.cross⟩

/-- Combine `xy` and `-d` parts into an `FTerm` at `z = -d`. -/
@[inline] def subFTerm (xy z : FTerm) : FTerm :=
  ⟨ZPhi.sub xy.const z.const, polySub xy.pst z.pst, polySub xy.pstp z.pstp,
   ZPhi.add xy.cross z.cross⟩

/-- Check positivity of `t1 - t2` over `[-1, 1]^4` using separated quadratic bounds. -/
def checkFTermPair (t1 t2 : FTerm) : Bool :=
  let const := ZPhi.sub t1.const t2.const
  let pst := polySub t1.pst t2.pst
  let pstp := polySub t1.pstp t2.pstp
  let cross := ZPhi.add t1.cross t2.cross
  let lb := ZPhi.sub (ZPhi.add const (ZPhi.add (Poly2.minRest pst) (Poly2.minRest pstp))) cross
  ZPhi.pos (ZPhi.norm lb)

/-- Check all 9 vertex pairs `(k, k')` for separation between `t1*` and `t2*`. -/
def check9 (t10 t11 t12 t20 t21 t22 : FTerm) : Bool :=
  cond (checkFTermPair t10 t20)
  (cond (checkFTermPair t10 t21)
  (cond (checkFTermPair t10 t22)
  (cond (checkFTermPair t11 t20)
  (cond (checkFTermPair t11 t21)
  (cond (checkFTermPair t11 t22)
  (cond (checkFTermPair t12 t20)
  (cond (checkFTermPair t12 t21)
        (checkFTermPair t12 t22)
  false) false) false) false) false) false) false) false

/-- Check a complex-case leaf `(p, i₁, i₂)` at both `z = -D` and `z = +D`. -/
def checkL1 (c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 : Nat) : Bool :=
  let (xp, xm, y, d) := phaseXYZ p
  let a1 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i1))
  let a2 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i2))
  let l1a1 := l1Vec a1
  let l1a2 := l1Vec a2
  let r10 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 0))
  let r11 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 1))
  let r12 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 2))
  let r20 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 0))
  let r21 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 1))
  let r22 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 2))
  let xy10 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r10
  let xy11 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r11
  let xy12 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r12
  let xy20 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r20
  let xy21 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r21
  let xy22 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r22
  let z10 := mkFTermZ a1 l1a1.2.2 d r10.z
  let z11 := mkFTermZ a1 l1a1.2.2 d r11.z
  let z12 := mkFTermZ a1 l1a1.2.2 d r12.z
  let z20 := mkFTermZ a2 l1a2.2.2 d r20.z
  let z21 := mkFTermZ a2 l1a2.2.2 d r21.z
  let z22 := mkFTermZ a2 l1a2.2.2 d r22.z
  cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10)
  (cond (Bool.not (Nat.beq i1 i2)) (cond (Nat.ble (p + 1) 16)
  (cond (check9 (subFTerm xy10 z10) (subFTerm xy11 z11) (subFTerm xy12 z12)
                (subFTerm xy20 z20) (subFTerm xy21 z21) (subFTerm xy22 z22))
        (check9 (addFTerm xy10 z10) (addFTerm xy11 z11) (addFTerm xy12 z12)
                (addFTerm xy20 z20) (addFTerm xy21 z21) (addFTerm xy22 z22))
  false) false) false) false) false

/-- Check a half-interval `[0, D]` (if `isPos = true`) or `[-D, 0]` (if `isPos = false`)
for pair `(i₁, i₂)` under phase `p`. -/
def checkL1Half (c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 : Nat) (isPos : Bool) : Bool :=
  let (xp, xm, y, d) := phaseXYZ p
  let a1 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i1))
  let a2 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i2))
  let l1a1 := l1Vec a1
  let l1a2 := l1Vec a2
  let r10 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 0))
  let r11 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 1))
  let r12 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 2))
  let r20 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 0))
  let r21 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 1))
  let r22 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 2))
  let xy10 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r10
  let xy11 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r11
  let xy12 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r12
  let xy20 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r20
  let xy21 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r21
  let xy22 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r22
  let z10 := mkFTermZ a1 l1a1.2.2 d r10.z
  let z11 := mkFTermZ a1 l1a1.2.2 d r11.z
  let z12 := mkFTermZ a1 l1a1.2.2 d r12.z
  let z20 := mkFTermZ a2 l1a2.2.2 d r20.z
  let z21 := mkFTermZ a2 l1a2.2.2 d r21.z
  let z22 := mkFTermZ a2 l1a2.2.2 d r22.z
  cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10)
  (cond (Bool.not (Nat.beq i1 i2)) (cond (Nat.ble (p + 1) 16)
  (cond (check9 xy10 xy11 xy12 xy20 xy21 xy22)
    (cond isPos
      (check9 (addFTerm xy10 z10) (addFTerm xy11 z11) (addFTerm xy12 z12)
              (addFTerm xy20 z20) (addFTerm xy21 z21) (addFTerm xy22 z22))
      (check9 (subFTerm xy10 z10) (subFTerm xy11 z11) (subFTerm xy12 z12)
              (subFTerm xy20 z20) (subFTerm xy21 z21) (subFTerm xy22 z22)))
  false) false) false) false) false

/-- Certificate tree for the complex case `(C)`. -/
inductive CertTreeC
  /-- Single separating face pair `(i₁, i₂)` on `z ∈ [-1, 1]` under phase `p`. -/
  | l1 (p i1 i2 : Nat)
  /-- Split `z` at `0`: `(i₁, i₂)` on `[-1, 0]` and `(j₁, j₂)` on `[0, 1]` under phase `p`. -/
  | l2 (p i1 i2 j1 j2 : Nat)
  /-- Subdivide the first chart cell `(u, v)` into four sub-cells. -/
  | s1 (c0 c1 c2 c3 : CertTreeC)
  /-- Subdivide the second chart cell `(u', v')` into four sub-cells. -/
  | s2 (c0 c1 c2 c3 : CertTreeC)

/-- Verify a complex-case certificate tree on chart pair `(c₁, c₂)` and cell
`(m₁, j₁, k₁, m₂, j₂, k₂)`. -/
def checkTreeC (c1 c2 m1 j1 k1 m2 j2 k2 : Nat) : CertTreeC → Bool
  | .l1 p i1 i2 => checkL1 c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2
  | .l2 p i1 i2 j1_ j2_ =>
    cond (checkL1Half c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 false)
         (checkL1Half c1 c2 m1 j1 k1 m2 j2 k2 p j1_ j2_ true)
         false
  | .s1 t0 t1 t2 t3 =>
    cond (checkTreeC c1 c2 (m1 + 1) (2 * j1) (2 * k1) m2 j2 k2 t0)
    (cond (checkTreeC c1 c2 (m1 + 1) (2 * j1) (2 * k1 + 1) m2 j2 k2 t1)
    (cond (checkTreeC c1 c2 (m1 + 1) (2 * j1 + 1) (2 * k1) m2 j2 k2 t2)
          (checkTreeC c1 c2 (m1 + 1) (2 * j1 + 1) (2 * k1 + 1) m2 j2 k2 t3)
    false) false) false
  | .s2 t0 t1 t2 t3 =>
    cond (checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2) t0)
    (cond (checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2 + 1) t1)
    (cond (checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2) t2)
          (checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2 + 1) t3)
    false) false) false

/-- Compute `2^(2*mt) M_r(sig, t) v` as a `Poly1Vec` in `τ ∈ [-1, 1]` for interval
`(mt, jt)`. Here `sig = true` represents `+1` and `sig = false` represents `-1`. -/
def mrPolyVec (sig : Bool) (mt jt : Nat) (v : Vec3) : Poly1Vec :=
  let nt := Nat.pow 2 mt
  let nt2 := nt * nt
  let t0p := 2 * jt + 1
  let pmp := nt2 + 2 * t0p * nt
  let pmm := t0p * t0p + nt2
  let pm1p := 2 * nt
  let pm1m := 2 * t0p
  let pcp := 2 * nt * t0p
  let pcm := 2 * nt2
  let pc1 := 2 * nt
  let ppp := nt2 + t0p * t0p + nt2
  let ppm := 2 * t0p * nt
  let pp1p := 2 * t0p
  let pp1m := 2 * nt
  let s (x : ZPhi) : ZPhi := cond sig x (ZPhi.neg x)
  let r0c0 := s (ZPhi.sub (ZPhi.smulDiff pmp pmm v.x) (ZPhi.smulDiff pcp pcm v.y))
  let r0c1 := s (ZPhi.sub (ZPhi.smulDiff pm1p pm1m v.x) (ZPhi.smulNat pc1 v.y))
  let r0c2 := s (ZPhi.neg v.x)
  let r1c0 := s (ZPhi.add (ZPhi.smulDiff pcp pcm v.x) (ZPhi.smulDiff pmp pmm v.y))
  let r1c1 := s (ZPhi.add (ZPhi.smulNat pc1 v.x) (ZPhi.smulDiff pm1p pm1m v.y))
  let r1c2 := s (ZPhi.neg v.y)
  let r2c0 := ZPhi.smulDiff ppp ppm v.z
  let r2c1 := ZPhi.smulDiff pp1p pp1m v.z
  let r2c2 := v.z
  ⟨⟨ZPhi.norm r0c0, ZPhi.norm r0c1, ZPhi.norm r0c2⟩,
   ⟨ZPhi.norm r1c0, ZPhi.norm r1c1, ZPhi.norm r1c2⟩,
   ⟨ZPhi.norm r2c0, ZPhi.norm r2c1, ZPhi.norm r2c2⟩⟩

/-- Check positivity of `a₁ · w₁ - a₂ · w₂` for real case `(R)` over `[-1, 1]^3`. -/
def checkPairR (a1 a2 : PolyVec) (l1a1 l1a2 : ZPhi × ZPhi × ZPhi)
    (w1 w2 : Poly1Vec) : Bool :=
  let const := ZPhi.sub
    (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c0)
      (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c0) (ZPhi.mul a1.z.c0 w1.z.c0)))
    (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c0)
      (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c0) (ZPhi.mul a2.z.c0 w2.z.c0)))
  let pst : Poly2 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.cs w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.cs w1.y.c0) (ZPhi.mul a1.z.cs w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.cs w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.cs w2.y.c0) (ZPhi.mul a2.z.cs w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.ct w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.ct w1.y.c0) (ZPhi.mul a1.z.ct w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.ct w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.ct w2.y.c0) (ZPhi.mul a2.z.ct w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.css w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.css w1.y.c0) (ZPhi.mul a1.z.css w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.css w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.css w2.y.c0) (ZPhi.mul a2.z.css w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.cst w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.cst w1.y.c0) (ZPhi.mul a1.z.cst w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.cst w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.cst w2.y.c0) (ZPhi.mul a2.z.cst w2.z.c0))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.ctt w1.x.c0)
         (ZPhi.add (ZPhi.mul a1.y.ctt w1.y.c0) (ZPhi.mul a1.z.ctt w1.z.c0)))
       (ZPhi.add (ZPhi.mul a2.x.ctt w2.x.c0)
         (ZPhi.add (ZPhi.mul a2.y.ctt w2.y.c0) (ZPhi.mul a2.z.ctt w2.z.c0)))⟩
  let ptau : Poly1 :=
    ⟨⟨0, 0, 0, 0⟩,
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c1)
         (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c1) (ZPhi.mul a1.z.c0 w1.z.c1)))
       (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c1)
         (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c1) (ZPhi.mul a2.z.c0 w2.z.c1))),
     ZPhi.sub
       (ZPhi.add (ZPhi.mul a1.x.c0 w1.x.c2)
         (ZPhi.add (ZPhi.mul a1.y.c0 w1.y.c2) (ZPhi.mul a1.z.c0 w1.z.c2)))
       (ZPhi.add (ZPhi.mul a2.x.c0 w2.x.c2)
         (ZPhi.add (ZPhi.mul a2.y.c0 w2.y.c2) (ZPhi.mul a2.z.c0 w2.z.c2)))⟩
  let cross :=
    ZPhi.add (ZPhi.mul l1a1.1 (Poly1.l1Rest w1.x))
    (ZPhi.add (ZPhi.mul l1a1.2.1 (Poly1.l1Rest w1.y))
    (ZPhi.add (ZPhi.mul l1a1.2.2 (Poly1.l1Rest w1.z))
    (ZPhi.add (ZPhi.mul l1a2.1 (Poly1.l1Rest w2.x))
    (ZPhi.add (ZPhi.mul l1a2.2.1 (Poly1.l1Rest w2.y))
              (ZPhi.mul l1a2.2.2 (Poly1.l1Rest w2.z))))))
  let lb := ZPhi.sub (ZPhi.add const (ZPhi.add (Poly2.minRest pst) (Poly1.minRest ptau))) cross
  ZPhi.pos (ZPhi.norm lb)

/-- Certificate tree for the real case `(R)`. -/
inductive CertTreeR
  /-- Separating face pair `(i₁, i₂)` on the current `(u, v, t)` cell. -/
  | leaf (i1 i2 : Nat)
  /-- Subdivide `(u, v)` square into four sub-squares. -/
  | splitUV (c0 c1 c2 c3 : CertTreeR)
  /-- Subdivide `t` interval into two halves. -/
  | splitT (c0 c1 : CertTreeR)

/-- Verify a real-case certificate tree on `(c, sig)` and cell `(m, ju, jv, mt, jt)`. -/
def checkTreeR (c : Nat) (sig : Bool) (m ju jv mt jt : Nat) : CertTreeR → Bool
  | .leaf i1 i2 =>
    let a1 := qPolyVecFast m ju jv (applyChartT c (normConj i1))
    let a2 := qPolyVecFast m ju jv (applyChartT c (normConj i2))
    let l1a1 := l1Vec a1
    let l1a2 := l1Vec a2
    let w10 := mrPolyVec sig mt jt (faceVert i1 0)
    let w11 := mrPolyVec sig mt jt (faceVert i1 1)
    let w12 := mrPolyVec sig mt jt (faceVert i1 2)
    let w20 := mrPolyVec sig mt jt (faceVert i2 0)
    let w21 := mrPolyVec sig mt jt (faceVert i2 1)
    let w22 := mrPolyVec sig mt jt (faceVert i2 2)
    cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10) (cond (Bool.not (Nat.beq i1 i2))
    (cond (checkPairR a1 a2 l1a1 l1a2 w10 w20)
    (cond (checkPairR a1 a2 l1a1 l1a2 w10 w21)
    (cond (checkPairR a1 a2 l1a1 l1a2 w10 w22)
    (cond (checkPairR a1 a2 l1a1 l1a2 w11 w20)
    (cond (checkPairR a1 a2 l1a1 l1a2 w11 w21)
    (cond (checkPairR a1 a2 l1a1 l1a2 w11 w22)
    (cond (checkPairR a1 a2 l1a1 l1a2 w12 w20)
    (cond (checkPairR a1 a2 l1a1 l1a2 w12 w21)
          (checkPairR a1 a2 l1a1 l1a2 w12 w22)
    false) false) false) false) false) false) false) false) false) false) false
  | .splitUV t0 t1 t2 t3 =>
    cond (checkTreeR c sig (m + 1) (2 * ju) (2 * jv) mt jt t0)
    (cond (checkTreeR c sig (m + 1) (2 * ju) (2 * jv + 1) mt jt t1)
    (cond (checkTreeR c sig (m + 1) (2 * ju + 1) (2 * jv) mt jt t2)
          (checkTreeR c sig (m + 1) (2 * ju + 1) (2 * jv + 1) mt jt t3)
    false) false) false
  | .splitT t0 t1 =>
    cond (checkTreeR c sig m ju jv (mt + 1) (2 * jt) t0)
         (checkTreeR c sig m ju jv (mt + 1) (2 * jt + 1) t1)
         false

/-- Structural lemma combining four `.s1` subtrees for `checkTreeC`. -/
theorem checkTreeC_s1 {c1 c2 m1 j1 k1 m2 j2 k2 : Nat} {t0 t1 t2 t3 : CertTreeC}
    (h0 : checkTreeC c1 c2 (m1 + 1) (2 * j1) (2 * k1) m2 j2 k2 t0 = true)
    (h1 : checkTreeC c1 c2 (m1 + 1) (2 * j1) (2 * k1 + 1) m2 j2 k2 t1 = true)
    (h2 : checkTreeC c1 c2 (m1 + 1) (2 * j1 + 1) (2 * k1) m2 j2 k2 t2 = true)
    (h3 : checkTreeC c1 c2 (m1 + 1) (2 * j1 + 1) (2 * k1 + 1) m2 j2 k2 t3 = true) :
    checkTreeC c1 c2 m1 j1 k1 m2 j2 k2 (.s1 t0 t1 t2 t3) = true := by
  unfold checkTreeC
  rw [h0, h1, h2, h3]
  rfl

/-- Structural lemma combining four `.s2` subtrees for `checkTreeC`. -/
theorem checkTreeC_s2 {c1 c2 m1 j1 k1 m2 j2 k2 : Nat} {t0 t1 t2 t3 : CertTreeC}
    (h0 : checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2) t0 = true)
    (h1 : checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2 + 1) t1 = true)
    (h2 : checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2) t2 = true)
    (h3 : checkTreeC c1 c2 m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2 + 1) t3 = true) :
    checkTreeC c1 c2 m1 j1 k1 m2 j2 k2 (.s2 t0 t1 t2 t3) = true := by
  unfold checkTreeC
  rw [h0, h1, h2, h3]
  rfl

/-- Structural lemma combining four `.splitUV` subtrees for `checkTreeR`. -/
theorem checkTreeR_splitUV {c : Nat} {sig : Bool} {m ju jv mt jt : Nat}
    {t0 t1 t2 t3 : CertTreeR}
    (h0 : checkTreeR c sig (m + 1) (2 * ju) (2 * jv) mt jt t0 = true)
    (h1 : checkTreeR c sig (m + 1) (2 * ju) (2 * jv + 1) mt jt t1 = true)
    (h2 : checkTreeR c sig (m + 1) (2 * ju + 1) (2 * jv) mt jt t2 = true)
    (h3 : checkTreeR c sig (m + 1) (2 * ju + 1) (2 * jv + 1) mt jt t3 = true) :
    checkTreeR c sig m ju jv mt jt (.splitUV t0 t1 t2 t3) = true := by
  unfold checkTreeR
  rw [h0, h1, h2, h3]
  rfl

/-- Structural lemma combining two `.splitT` subtrees for `checkTreeR`. -/
theorem checkTreeR_splitT {c : Nat} {sig : Bool} {m ju jv mt jt : Nat} {t0 t1 : CertTreeR}
    (h0 : checkTreeR c sig m ju jv (mt + 1) (2 * jt) t0 = true)
    (h1 : checkTreeR c sig m ju jv (mt + 1) (2 * jt + 1) t1 = true) :
    checkTreeR c sig m ju jv mt jt (.splitT t0 t1) = true := by
  unfold checkTreeR
  rw [h0, h1]
  rfl

end Papers.arxiv_2611_11577
