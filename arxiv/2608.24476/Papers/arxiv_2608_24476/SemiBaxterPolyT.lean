module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs

import Mathlib.Tactic.Ring

/-!
# Three-Variable Sparse Polynomial Division Reflection for Semi-Baxter Elimination

Depth-bounded nested sparse representation `PolyT` of $\mathbb{Z}[t, v, w]$ (grouped
outer-to-inner by $t$, $v$, and $w$), ring evaluators, formal $v$- and $w$-differentiation,
$v \mapsto w$ specialization, and exact polynomial division by
$Q(t, v, w) = t v (v - 1) w (w - 1) - (v w - v - w)$ supporting the Section 5 semi-Baxter
D-finite recurrence derivation in `arXiv:2608.24476v2`.

## Main declarations

- `Papers.arxiv_2608_24476.SemiBaxter.PolyW`,
  `Papers.arxiv_2608_24476.SemiBaxter.PolyVW`,
  `Papers.arxiv_2608_24476.SemiBaxter.PolyT`: nested sparse polynomial representations and
  ring evaluators `pwEval`, `pvwEval`, `ptEval`.
- `Papers.arxiv_2608_24476.SemiBaxter.isDivByQ_T`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptEval_eq_zero_of_isDivByQ`: decidable exact division
  by $Q(t, v, w)$ and soundness over any commutative ring.
- `Papers.arxiv_2608_24476.SemiBaxter.ptOfList`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptDerivV`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptDerivW`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptVtoW`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptIsVOnly`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptEval_vOnly_toW`: list construction, formal partial
  differentiation, $v$-only check, and $v \mapsto w$ specialization.

## Source correspondence

- Supporting reflection machinery for `v1.tex`, Section 5: D-finite recurrence corollary for
  $|I_{n,1}|$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476.SemiBaxter

/-- Sparse univariate polynomial in $w$ over $\mathbb{Z}$ as `(deg, coeff)` pairs. -/
abbrev PolyW := List (ℕ × ℤ)
/-- Sparse bivariate polynomial in $(v, w)$ over $\mathbb{Z}$. -/
abbrev PolyVW := List (ℕ × PolyW)
/-- Sparse trivariate polynomial in $(t, v, w)$ over $\mathbb{Z}$. -/
abbrev PolyT := List (ℕ × PolyVW)

/-- Insert a term `k * w^c` into a `PolyW`. -/
@[expose] def pwInsert (c : ℕ) (k : ℤ) : PolyW → PolyW
  | [] => if k == 0 then [] else [(c, k)]
  | (c', k') :: rest =>
    if c == c' then
      let s := k + k'
      if s == 0 then rest else (c', s) :: rest
    else if c' < c then
      if k == 0 then (c', k') :: rest else (c, k) :: (c', k') :: rest
    else
      (c', k') :: pwInsert c k rest

/-- Sum of two `PolyW` polynomials. -/
@[expose] def pwAdd (p q : PolyW) : PolyW :=
  p.foldr (fun x acc ↦ pwInsert x.1 x.2 acc) q

/-- Negation of a `PolyW` polynomial. -/
@[expose] def pwNeg : PolyW → PolyW
  | [] => []
  | (c, k) :: p => (c, -k) :: pwNeg p

/-- Multiply a `PolyW` polynomial by `k * w^c`. -/
@[expose] def pwMulTerm (c : ℕ) (k : ℤ) : PolyW → PolyW
  | [] => []
  | (c', k') :: p =>
    if k == 0 then []
    else
      let kk := k * k'
      if kk == 0 then pwMulTerm c k p else (c + c', kk) :: pwMulTerm c k p

/-- Product of two `PolyW` polynomials. -/
@[expose] def pwMul : PolyW → PolyW → PolyW
  | [], _ => []
  | (c, k) :: p, q => pwAdd (pwMulTerm c k q) (pwMul p q)

/-- Evaluate a `PolyW` at `w` in any commutative ring `R`. -/
@[expose] def pwEval {R : Type*} [CommRing R] (w : R) : PolyW → R
  | [] => 0
  | (c, k) :: p => (k : R) * w ^ c + pwEval w p

@[simp] theorem pwEval_nil {R : Type*} [CommRing R] (w : R) : pwEval w [] = 0 := rfl

@[simp] theorem pwEval_cons {R : Type*} [CommRing R] (w : R) (c : ℕ) (k : ℤ) (p : PolyW) :
    pwEval w ((c, k) :: p) = (k : R) * w ^ c + pwEval w p := rfl

theorem pwEval_insert {R : Type*} [CommRing R] (w : R) (c : ℕ) (k : ℤ) (q : PolyW) :
    pwEval w (pwInsert c k q) = (k : R) * w ^ c + pwEval w q := by
  induction q with
  | nil =>
    simp only [pwInsert]
    by_cases hk : k = 0 <;> simp [hk, pwEval]
  | cons hd tl ih =>
    rcases hd with ⟨c', k'⟩
    simp only [pwInsert]
    split_ifs with heq hs hlt hk
    · have hc : c = c' := by simpa using heq
      have hs0 : k + k' = 0 := by simpa using hs
      have hcast : (k : R) + (k' : R) = 0 := by
        rw [← Int.cast_add, hs0, Int.cast_zero]
      subst hc
      simp only [pwEval]
      calc
        pwEval w tl = ((k : R) + k') * w ^ c + pwEval w tl := by rw [hcast]; ring
        _ = _ := by ring
    · have hc : c = c' := by simpa using heq
      subst hc
      rw [pwEval, pwEval, Int.cast_add]
      ring
    · have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [pwEval]
    · rw [pwEval, pwEval]
    · rw [pwEval, pwEval, ih]; ring

theorem pwEval_add {R : Type*} [CommRing R] (w : R) (p q : PolyW) :
    pwEval w (pwAdd p q) = pwEval w p + pwEval w q := by
  induction p with
  | nil => simp [pwAdd, pwEval]
  | cons hd tl ih =>
    simp only [pwAdd, List.foldr_cons] at ih ⊢
    rw [pwEval_insert, ih, pwEval]
    ring

theorem pwEval_neg {R : Type*} [CommRing R] (w : R) (p : PolyW) :
    pwEval w (pwNeg p) = -pwEval w p := by
  induction p with
  | nil => simp [pwNeg, pwEval]
  | cons hd tl ih =>
    simp only [pwNeg, pwEval, ih, Int.cast_neg]
    ring

theorem pwEval_mulTerm {R : Type*} [CommRing R] (w : R) (c : ℕ) (k : ℤ) (p : PolyW) :
    pwEval w (pwMulTerm c k p) = (k : R) * w ^ c * pwEval w p := by
  induction p with
  | nil => simp [pwMulTerm, pwEval]
  | cons hd tl ih =>
    rcases hd with ⟨c', k'⟩
    simp only [pwMulTerm]
    split_ifs with hk hkk
    · have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [pwEval]
    · have hkk0 : k * k' = 0 := by simpa using hkk
      have h0 : (k : R) * (k' : R) = 0 := by
        rw [← Int.cast_mul, hkk0, Int.cast_zero]
      simp only [pwEval, ih]
      calc
        (k : R) * w ^ c * pwEval w tl
          = (k : R) * k' * (w ^ c * w ^ c') + (k : R) * w ^ c * pwEval w tl := by rw [h0]; ring
        _ = _ := by ring
    · simp only [pwEval, ih, pow_add, Int.cast_mul]
      ring

theorem pwEval_mul {R : Type*} [CommRing R] (w : R) (p q : PolyW) :
    pwEval w (pwMul p q) = pwEval w p * pwEval w q := by
  induction p with
  | nil => simp [pwMul, pwEval]
  | cons hd tl ih =>
    simp only [pwMul, pwEval, pwEval_add, pwEval_mulTerm, ih]
    ring

/-- Insert a term `pw * v^b` into a `PolyVW`. -/
@[expose] def pvwInsert (b : ℕ) (pw : PolyW) : PolyVW → PolyVW
  | [] => if pw.isEmpty then [] else [(b, pw)]
  | (b', pw') :: rest =>
    if b == b' then
      let s := pwAdd pw pw'
      if s.isEmpty then rest else (b', s) :: rest
    else if b' < b then
      if pw.isEmpty then (b', pw') :: rest else (b, pw) :: (b', pw') :: rest
    else
      (b', pw') :: pvwInsert b pw rest

/-- Sum of two `PolyVW` polynomials. -/
@[expose] def pvwAdd (p q : PolyVW) : PolyVW :=
  p.foldr (fun x acc ↦ pvwInsert x.1 x.2 acc) q

/-- Negation of a `PolyVW` polynomial. -/
@[expose] def pvwNeg : PolyVW → PolyVW
  | [] => []
  | (b, pw) :: p => (b, pwNeg pw) :: pvwNeg p

/-- Multiply a `PolyVW` polynomial by `pw * v^b`. -/
@[expose] def pvwMulTerm (b : ℕ) (pw : PolyW) : PolyVW → PolyVW
  | [] => []
  | (b', pw') :: p =>
    if pw.isEmpty then []
    else
      let prod := pwMul pw pw'
      if prod.isEmpty then pvwMulTerm b pw p else (b + b', prod) :: pvwMulTerm b pw p

/-- Product of two `PolyVW` polynomials. -/
@[expose] def pvwMul : PolyVW → PolyVW → PolyVW
  | [], _ => []
  | (b, pw) :: p, q => pvwAdd (pvwMulTerm b pw q) (pvwMul p q)

/-- Evaluate a `PolyVW` at `(v, w)` in any commutative ring `R`. -/
@[expose] def pvwEval {R : Type*} [CommRing R] (v w : R) : PolyVW → R
  | [] => 0
  | (b, pw) :: p => pwEval w pw * v ^ b + pvwEval v w p

@[simp] theorem pvwEval_nil {R : Type*} [CommRing R] (v w : R) : pvwEval v w [] = 0 := rfl

@[simp] theorem pvwEval_cons {R : Type*} [CommRing R] (v w : R) (b : ℕ) (pw : PolyW)
    (p : PolyVW) :
    pvwEval v w ((b, pw) :: p) = pwEval w pw * v ^ b + pvwEval v w p := rfl

private lemma pwEval_of_isEmpty {R : Type*} [CommRing R] (w : R) {pw : PolyW}
    (h : pw.isEmpty = true) : pwEval w pw = 0 := by
  cases pw <;> simp_all [pwEval]

theorem pvwEval_insert {R : Type*} [CommRing R] (v w : R) (b : ℕ) (pw : PolyW) (q : PolyVW) :
    pvwEval v w (pvwInsert b pw q) = pwEval w pw * v ^ b + pvwEval v w q := by
  induction q with
  | nil =>
    simp only [pvwInsert]
    split_ifs with he
    · rw [pwEval_of_isEmpty w he]; simp [pvwEval]
    · simp [pvwEval]
  | cons hd tl ih =>
    rcases hd with ⟨b', pw'⟩
    simp only [pvwInsert]
    split_ifs with heq hs hlt hpe
    · have hb : b = b' := by simpa using heq
      subst hb
      have h0 : pwEval w pw + pwEval w pw' = 0 := by
        rw [← pwEval_add, pwEval_of_isEmpty w hs]
      simp only [pvwEval]
      calc
        pvwEval v w tl = (pwEval w pw + pwEval w pw') * v ^ b + pvwEval v w tl := by
          rw [h0]; ring
        _ = _ := by ring
    · have hb : b = b' := by simpa using heq
      subst hb
      rw [pvwEval, pvwEval, pwEval_add]; ring
    · rw [pwEval_of_isEmpty w hpe]; simp [pvwEval]
    · rw [pvwEval, pvwEval]
    · rw [pvwEval, pvwEval, ih]; ring

theorem pvwEval_add {R : Type*} [CommRing R] (v w : R) (p q : PolyVW) :
    pvwEval v w (pvwAdd p q) = pvwEval v w p + pvwEval v w q := by
  induction p with
  | nil => simp [pvwAdd, pvwEval]
  | cons hd tl ih =>
    simp only [pvwAdd, List.foldr_cons] at ih ⊢
    rw [pvwEval_insert, ih, pvwEval]
    ring

theorem pvwEval_neg {R : Type*} [CommRing R] (v w : R) (p : PolyVW) :
    pvwEval v w (pvwNeg p) = -pvwEval v w p := by
  induction p with
  | nil => simp [pvwNeg, pvwEval]
  | cons hd tl ih =>
    simp only [pvwNeg, pvwEval, ih, pwEval_neg]
    ring

theorem pvwEval_mulTerm {R : Type*} [CommRing R] (v w : R) (b : ℕ) (pw : PolyW) (p : PolyVW) :
    pvwEval v w (pvwMulTerm b pw p) = pwEval w pw * v ^ b * pvwEval v w p := by
  induction p with
  | nil => simp [pvwMulTerm, pvwEval]
  | cons hd tl ih =>
    rcases hd with ⟨b', pw'⟩
    simp only [pvwMulTerm]
    split_ifs with hpe hprod
    · rw [pwEval_of_isEmpty w hpe]; simp [pvwEval]
    · have h0 : pwEval w pw * pwEval w pw' = 0 := by
        rw [← pwEval_mul, pwEval_of_isEmpty w hprod]
      simp only [pvwEval, ih]
      calc
        pwEval w pw * v ^ b * pvwEval v w tl
          = pwEval w pw * pwEval w pw' * (v ^ b * v ^ b') +
              pwEval w pw * v ^ b * pvwEval v w tl := by rw [h0]; ring
        _ = _ := by ring
    · simp only [pvwEval, ih, pwEval_mul, pow_add]
      ring

theorem pvwEval_mul {R : Type*} [CommRing R] (v w : R) (p q : PolyVW) :
    pvwEval v w (pvwMul p q) = pvwEval v w p * pvwEval v w q := by
  induction p with
  | nil => simp [pvwMul, pvwEval]
  | cons hd tl ih =>
    simp only [pvwMul, pvwEval, pvwEval_add, pvwEval_mulTerm, ih]
    ring

/-- Insert a term `pvw * t^a` into a `PolyT`. -/
@[expose] def ptInsert (a : ℕ) (pvw : PolyVW) : PolyT → PolyT
  | [] => if pvw.isEmpty then [] else [(a, pvw)]
  | (a', pvw') :: rest =>
    if a == a' then
      let s := pvwAdd pvw pvw'
      if s.isEmpty then rest else (a', s) :: rest
    else if a' < a then
      if pvw.isEmpty then (a', pvw') :: rest else (a, pvw) :: (a', pvw') :: rest
    else
      (a', pvw') :: ptInsert a pvw rest

/-- Sum of two `PolyT` polynomials. -/
@[expose] def ptAdd (p q : PolyT) : PolyT :=
  p.foldr (fun x acc ↦ ptInsert x.1 x.2 acc) q

/-- Negation of a `PolyT` polynomial. -/
@[expose] def ptNeg : PolyT → PolyT
  | [] => []
  | (a, pvw) :: p => (a, pvwNeg pvw) :: ptNeg p

/-- Difference of two `PolyT` polynomials. -/
@[expose] def ptSub (p q : PolyT) : PolyT := ptAdd p (ptNeg q)

/-- Multiply a `PolyT` polynomial by `pvw * t^a`. -/
@[expose] def ptMulTerm (a : ℕ) (pvw : PolyVW) : PolyT → PolyT
  | [] => []
  | (a', pvw') :: p =>
    if pvw.isEmpty then []
    else
      let prod := pvwMul pvw pvw'
      if prod.isEmpty then ptMulTerm a pvw p else (a + a', prod) :: ptMulTerm a pvw p

/-- Product of two `PolyT` polynomials. -/
@[expose] def ptMul : PolyT → PolyT → PolyT
  | [], _ => []
  | (a, pvw) :: p, q => ptAdd (ptMulTerm a pvw q) (ptMul p q)

/-- Evaluate a `PolyT` at `(t, v, w)` in any commutative ring `R`. -/
@[expose] def ptEval {R : Type*} [CommRing R] (t v w : R) : PolyT → R
  | [] => 0
  | (a, pvw) :: p => pvwEval v w pvw * t ^ a + ptEval t v w p

@[simp] theorem ptEval_nil {R : Type*} [CommRing R] (t v w : R) : ptEval t v w [] = 0 := rfl

@[simp] theorem ptEval_cons {R : Type*} [CommRing R] (t v w : R) (a : ℕ) (pvw : PolyVW)
    (p : PolyT) :
    ptEval t v w ((a, pvw) :: p) = pvwEval v w pvw * t ^ a + ptEval t v w p := rfl

private lemma pvwEval_of_isEmpty {R : Type*} [CommRing R] (v w : R) {pvw : PolyVW}
    (h : pvw.isEmpty = true) : pvwEval v w pvw = 0 := by
  cases pvw <;> simp_all [pvwEval]

theorem ptEval_insert {R : Type*} [CommRing R] (t v w : R) (a : ℕ) (pvw : PolyVW) (q : PolyT) :
    ptEval t v w (ptInsert a pvw q) = pvwEval v w pvw * t ^ a + ptEval t v w q := by
  induction q with
  | nil =>
    simp only [ptInsert]
    split_ifs with he
    · rw [pvwEval_of_isEmpty v w he]; simp [ptEval]
    · simp [ptEval]
  | cons hd tl ih =>
    rcases hd with ⟨a', pvw'⟩
    simp only [ptInsert]
    split_ifs with heq hs hlt hpe
    · have ha : a = a' := by simpa using heq
      subst ha
      have h0 : pvwEval v w pvw + pvwEval v w pvw' = 0 := by
        rw [← pvwEval_add, pvwEval_of_isEmpty v w hs]
      simp only [ptEval]
      calc
        ptEval t v w tl = (pvwEval v w pvw + pvwEval v w pvw') * t ^ a + ptEval t v w tl := by
          rw [h0]; ring
        _ = _ := by ring
    · have ha : a = a' := by simpa using heq
      subst ha
      rw [ptEval, ptEval, pvwEval_add]; ring
    · rw [pvwEval_of_isEmpty v w hpe]; simp [ptEval]
    · rw [ptEval, ptEval]
    · rw [ptEval, ptEval, ih]; ring

theorem ptEval_add {R : Type*} [CommRing R] (t v w : R) (p q : PolyT) :
    ptEval t v w (ptAdd p q) = ptEval t v w p + ptEval t v w q := by
  induction p with
  | nil => simp [ptAdd, ptEval]
  | cons hd tl ih =>
    simp only [ptAdd, List.foldr_cons] at ih ⊢
    rw [ptEval_insert, ih, ptEval]
    ring

theorem ptEval_neg {R : Type*} [CommRing R] (t v w : R) (p : PolyT) :
    ptEval t v w (ptNeg p) = -ptEval t v w p := by
  induction p with
  | nil => simp [ptNeg, ptEval]
  | cons hd tl ih =>
    simp only [ptNeg, ptEval, ih, pvwEval_neg]
    ring

theorem ptEval_sub {R : Type*} [CommRing R] (t v w : R) (p q : PolyT) :
    ptEval t v w (ptSub p q) = ptEval t v w p - ptEval t v w q := by
  rw [ptSub, ptEval_add, ptEval_neg, sub_eq_add_neg]

theorem ptEval_mulTerm {R : Type*} [CommRing R] (t v w : R) (a : ℕ) (pvw : PolyVW) (p : PolyT) :
    ptEval t v w (ptMulTerm a pvw p) = pvwEval v w pvw * t ^ a * ptEval t v w p := by
  induction p with
  | nil => simp [ptMulTerm, ptEval]
  | cons hd tl ih =>
    rcases hd with ⟨a', pvw'⟩
    simp only [ptMulTerm]
    split_ifs with hpe hprod
    · rw [pvwEval_of_isEmpty v w hpe]; simp [ptEval]
    · have h0 : pvwEval v w pvw * pvwEval v w pvw' = 0 := by
        rw [← pvwEval_mul, pvwEval_of_isEmpty v w hprod]
      simp only [ptEval, ih]
      calc
        pvwEval v w pvw * t ^ a * ptEval t v w tl
          = pvwEval v w pvw * pvwEval v w pvw' * (t ^ a * t ^ a') +
              pvwEval v w pvw * t ^ a * ptEval t v w tl := by rw [h0]; ring
        _ = _ := by ring
    · simp only [ptEval, ih, pvwEval_mul, pow_add]
      ring

theorem ptEval_mul {R : Type*} [CommRing R] (t v w : R) (p q : PolyT) :
    ptEval t v w (ptMul p q) = ptEval t v w p * ptEval t v w q := by
  induction p with
  | nil => simp [ptMul, ptEval]
  | cons hd tl ih =>
    simp only [ptMul, ptEval, ptEval_add, ptEval_mulTerm, ih]
    ring

/-- Divide a `PolyW` polynomial by `w(w - 1)` with fuel budget. -/
@[expose] def divW2mW : ℕ → PolyW → Option PolyW
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, (c, k) :: rest =>
    if c < 2 then none
    else
      match divW2mW fuel (pwInsert (c - 1) k rest) with
      | none => none
      | some q => some (pwInsert (c - 2) k q)

private lemma pwEval_divW2mW {R : Type*} [CommRing R] (w : R) :
    ∀ (fuel : ℕ) (p q : PolyW),
      divW2mW fuel p = some q → pwEval w p = w * (w - 1) * pwEval w q := by
  intro fuel
  induction fuel with
  | zero =>
    intro p q hp
    cases p with
    | nil => simp only [divW2mW, Option.some.injEq] at hp; subst hp; simp [pwEval]
    | cons _ _ => simp [divW2mW] at hp
  | succ fuel ih =>
    intro p q hp
    cases p with
    | nil => simp only [divW2mW, Option.some.injEq] at hp; subst hp; simp [pwEval]
    | cons hd tl =>
      rcases hd with ⟨c, k⟩
      simp only [divW2mW] at hp
      split_ifs at hp with hc
      cases hrec : divW2mW fuel (pwInsert (c - 1) k tl) with
      | none => simp [hrec] at hp
      | some q' =>
        simp only [hrec, Option.some.injEq] at hp
        subst hp
        have hsub := ih _ _ hrec
        rw [pwEval_insert] at hsub
        rw [pwEval, pwEval_insert]
        have hc2 : w ^ c = w ^ (c - 2) * w ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hc1 : w ^ (c - 2) * w ^ 1 = w ^ (c - 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (k : R) * w ^ c + pwEval w tl
            = (k : R) * (w ^ (c - 2) * w ^ 2) + pwEval w tl := by rw [hc2]
          _ = w * (w - 1) * ((k : R) * w ^ (c - 2)) +
                ((k : R) * (w ^ (c - 2) * w ^ 1) + pwEval w tl) := by ring
          _ = w * (w - 1) * ((k : R) * w ^ (c - 2)) +
                ((k : R) * w ^ (c - 1) + pwEval w tl) := by rw [hc1]
          _ = w * (w - 1) * ((k : R) * w ^ (c - 2) + pwEval w q') := by rw [hsub]; ring

/-- Divide a `PolyVW` polynomial by `v(v - 1)` with fuel budget. -/
@[expose] def divV2mV : ℕ → PolyVW → Option PolyVW
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, (b, pw) :: rest =>
    if b < 2 then none
    else
      match divV2mV fuel (pvwInsert (b - 1) pw rest) with
      | none => none
      | some q => some (pvwInsert (b - 2) pw q)

private lemma pvwEval_divV2mV {R : Type*} [CommRing R] (v w : R) :
    ∀ (fuel : ℕ) (p q : PolyVW),
      divV2mV fuel p = some q → pvwEval v w p = v * (v - 1) * pvwEval v w q := by
  intro fuel
  induction fuel with
  | zero =>
    intro p q hp
    cases p with
    | nil => simp only [divV2mV, Option.some.injEq] at hp; subst hp; simp [pvwEval]
    | cons _ _ => simp [divV2mV] at hp
  | succ fuel ih =>
    intro p q hp
    cases p with
    | nil => simp only [divV2mV, Option.some.injEq] at hp; subst hp; simp [pvwEval]
    | cons hd tl =>
      rcases hd with ⟨b, pw⟩
      simp only [divV2mV] at hp
      split_ifs at hp with hb
      cases hrec : divV2mV fuel (pvwInsert (b - 1) pw tl) with
      | none => simp [hrec] at hp
      | some q' =>
        simp only [hrec, Option.some.injEq] at hp
        subst hp
        have hsub := ih _ _ hrec
        rw [pvwEval_insert] at hsub
        rw [pvwEval, pvwEval_insert]
        have hb2 : v ^ b = v ^ (b - 2) * v ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hb1 : v ^ (b - 2) * v ^ 1 = v ^ (b - 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          pwEval w pw * v ^ b + pvwEval v w tl
            = pwEval w pw * (v ^ (b - 2) * v ^ 2) + pvwEval v w tl := by rw [hb2]
          _ = v * (v - 1) * (pwEval w pw * v ^ (b - 2)) +
                (pwEval w pw * (v ^ (b - 2) * v ^ 1) + pvwEval v w tl) := by ring
          _ = v * (v - 1) * (pwEval w pw * v ^ (b - 2)) +
                (pwEval w pw * v ^ (b - 1) + pvwEval v w tl) := by rw [hb1]
          _ = v * (v - 1) * (pwEval w pw * v ^ (b - 2) + pvwEval v w q') := by rw [hsub]; ring

/-- Divide every inner `w`-coefficient of a `PolyVW` by `w(w - 1)`. -/
@[expose] def divVWMapW : PolyVW → Option PolyVW
  | [] => some []
  | (b, pw) :: rest =>
    match divW2mW 18 pw, divVWMapW rest with
    | some pw', some rest' => some ((b, pw') :: rest')
    | _, _ => none

private lemma pvwEval_divVWMapW {R : Type*} [CommRing R] (v w : R) :
    ∀ (p q : PolyVW), divVWMapW p = some q → pvwEval v w p = w * (w - 1) * pvwEval v w q := by
  intro p
  induction p with
  | nil =>
    intro q hp
    simp only [divVWMapW, Option.some.injEq] at hp
    subst hp
    simp [pvwEval]
  | cons hd tl ih =>
    intro q hp
    rcases hd with ⟨b, pw⟩
    simp only [divVWMapW] at hp
    cases h1 : divW2mW 18 pw with
    | none => simp [h1] at hp
    | some pw' =>
      cases h2 : divVWMapW tl with
      | none => simp [h1, h2] at hp
      | some rest' =>
        simp only [h1, h2, Option.some.injEq] at hp
        subst hp
        rw [pvwEval, pvwEval, pwEval_divW2mW w 18 pw pw' h1, ih rest' h2]
        ring

/-- Exact division of a `PolyVW` polynomial by `v(v - 1)w(w - 1)`. -/
@[expose] def divVW1 (p : PolyVW) : Option PolyVW :=
  match divV2mV 14 p with
  | none => none
  | some q => divVWMapW q

private lemma pvwEval_divVW1 {R : Type*} [CommRing R] (v w : R) (p q : PolyVW)
    (hp : divVW1 p = some q) :
    pvwEval v w p = v * (v - 1) * w * (w - 1) * pvwEval v w q := by
  simp only [divVW1] at hp
  cases h1 : divV2mV 14 p with
  | none => simp [h1] at hp
  | some q1 =>
    simp only [h1] at hp
    rw [pvwEval_divV2mV v w 14 p q1 h1, pvwEval_divVWMapW v w q1 q hp]
    ring

/-- Constant-in-$t$ term $v w - v - w$ of $-Q(t, v, w)$. -/
@[expose] def pvwQ0 : PolyVW :=
  [(1, [(1, 1), (0, -1)]), (0, [(1, -1)])]

private lemma pvwQ0_eval {R : Type*} [CommRing R] (v w : R) :
    pvwEval v w pvwQ0 = v * w - v - w := by
  simp only [pvwQ0, pvwEval, pwEval]
  push_cast
  ring

/-- Decide exact divisibility of a `PolyT` by $Q(t, v, w) = t v(v - 1)w(w - 1) - (v w - v - w)$
with recursion budget `fuel`. -/
@[expose] def isDivByQ_T : ℕ → PolyT → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (a, pvw) :: rest =>
    if a == 0 then false
    else
      match divVW1 pvw with
      | none => false
      | some qvw => isDivByQ_T fuel (ptInsert (a - 1) (pvwMul qvw pvwQ0) rest)

theorem ptEval_eq_zero_of_isDivByQ {R : Type*} [CommRing R] (t v w : R)
    (hq : t * v * (v - 1) * w * (w - 1) - (v * w - v - w) = 0) :
    ∀ (fuel : ℕ) (p : PolyT), isDivByQ_T fuel p = true → ptEval t v w p = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp
    cases p with
    | nil => simp [ptEval]
    | cons _ _ => simp [isDivByQ_T] at hp
  | succ fuel ih =>
    intro p hp
    cases p with
    | nil => simp [ptEval]
    | cons hd tl =>
      rcases hd with ⟨a, pvw⟩
      simp only [isDivByQ_T] at hp
      split_ifs at hp with ha0
      cases hdiv : divVW1 pvw with
      | none => simp [hdiv] at hp
      | some qvw =>
        simp only [hdiv] at hp
        have hsub := ih _ hp
        rw [ptEval_insert, pvwEval_mul, pvwQ0_eval] at hsub
        rw [ptEval, pvwEval_divVW1 v w pvw qvw hdiv]
        have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (by simpa using ha0)
        have ha1 : t ^ a = t ^ (a - 1) * t := by
          rw [← pow_succ]; congr 1; omega
        rw [ha1]
        have hmain :
            (v * (v - 1) * w * (w - 1) * pvwEval v w qvw) * (t ^ (a - 1) * t) + ptEval t v w tl =
              pvwEval v w qvw * t ^ (a - 1) *
                  (t * v * (v - 1) * w * (w - 1) - (v * w - v - w)) +
                (pvwEval v w qvw * (v * w - v - w) * t ^ (a - 1) + ptEval t v w tl) := by
          ring
        rw [hmain, hq, mul_zero, zero_add, hsub]

/-- Construct a `PolyT` from a list of `(deg_t, deg_v, deg_w, coeff)` tuples. -/
@[expose] def ptOfList (l : List (ℕ × ℕ × ℕ × ℤ)) : PolyT :=
  l.foldr (fun x acc ↦ ptInsert x.1 [(x.2.1, [(x.2.2.1, x.2.2.2)])] acc) []

theorem ptEval_ptOfList {R : Type*} [CommRing R] (t v w : R) (l : List (ℕ × ℕ × ℕ × ℤ)) :
    ptEval t v w (ptOfList l) =
      (l.map fun x ↦ (x.2.2.2 : R) * t ^ x.1 * v ^ x.2.1 * w ^ x.2.2.1).sum := by
  induction l with
  | nil => simp [ptOfList]
  | cons hd tl ih =>
    simp only [ptOfList, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ptEval_insert, ih]
    simp only [pvwEval, pwEval]
    ring

/-- Formal differentiation of `PolyW` with respect to $w$. -/
@[expose] def pwDeriv : PolyW → PolyW
  | [] => []
  | (c, k) :: p =>
    match c with
    | 0 => pwDeriv p
    | c' + 1 => pwInsert c' (k * (c' + 1 : ℤ)) (pwDeriv p)

/-- Formal differentiation of `PolyVW` with respect to $v$. -/
@[expose] def pvwDerivV : PolyVW → PolyVW
  | [] => []
  | (b, pw) :: p =>
    match b with
    | 0 => pvwDerivV p
    | b' + 1 => pvwInsert b' (pwMul [(0, (b' + 1 : ℤ))] pw) (pvwDerivV p)

/-- Formal differentiation of `PolyVW` with respect to $w$. -/
@[expose] def pvwDerivW : PolyVW → PolyVW
  | [] => []
  | (b, pw) :: p => pvwInsert b (pwDeriv pw) (pvwDerivW p)

/-- Formal differentiation of `PolyT` with respect to $v$. -/
@[expose] def ptDerivV : PolyT → PolyT
  | [] => []
  | (a, pvw) :: p => ptInsert a (pvwDerivV pvw) (ptDerivV p)

/-- Formal differentiation of `PolyT` with respect to $w$. -/
@[expose] def ptDerivW : PolyT → PolyT
  | [] => []
  | (a, pvw) :: p => ptInsert a (pvwDerivW pvw) (ptDerivW p)

/-- Map a `v`-only `PolyVW` polynomial into `PolyW` ($v \mapsto w$). -/
@[expose] def ptVtoW_pw : PolyVW → PolyW
  | [] => []
  | (b, pw) :: rest =>
    match pw with
    | [(0, k)] => pwInsert b k (ptVtoW_pw rest)
    | _ => ptVtoW_pw rest

/-- Map a `v`-only `PolyT` polynomial into a `w`-only `PolyT` ($v \mapsto w$). -/
@[expose] def ptVtoW : PolyT → PolyT
  | [] => []
  | (a, pvw) :: rest => ptInsert a [(0, ptVtoW_pw pvw)] (ptVtoW rest)

/-- Check that a `PolyW` has only $w^0$ terms. -/
@[expose] def pwHasZeroDeg : PolyW → Bool
  | [] => true
  | (0, _) :: rest => pwHasZeroDeg rest
  | _ :: _ => false

/-- Check that a `PolyVW` has no positive $w$-powers. -/
@[expose] def pvwIsVOnly : PolyVW → Bool
  | [] => true
  | (_, pw) :: rest => pwHasZeroDeg pw && pvwIsVOnly rest

/-- Check that a `PolyT` has no positive $w$-powers. -/
@[expose] def ptIsVOnly : PolyT → Bool
  | [] => true
  | (_, pvw) :: rest => pvwIsVOnly pvw && ptIsVOnly rest

theorem pwEval_hasZeroDeg {R : Type*} [CommRing R] (w₁ w₂ : R) :
    ∀ pw : PolyW, pwHasZeroDeg pw = true → pwEval w₁ pw = pwEval w₂ pw := by
  intro pw hp
  induction pw with
  | nil => simp [pwEval]
  | cons hd tl ih =>
    rcases hd with ⟨c, k⟩
    cases c with
    | zero => simp [pwHasZeroDeg] at hp; simp [pwEval, ih hp]
    | succ => simp [pwHasZeroDeg] at hp

theorem pvwEval_vOnly {R : Type*} [CommRing R] (v w₁ w₂ : R) :
    ∀ pvw : PolyVW, pvwIsVOnly pvw = true → pvwEval v w₁ pvw = pvwEval v w₂ pvw := by
  intro pvw hp
  induction pvw with
  | nil => simp [pvwEval]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp only [pvwIsVOnly, Bool.and_eq_true] at hp
    simp only [pvwEval, pwEval_hasZeroDeg w₁ w₂ pw hp.1, ih hp.2]

theorem ptEval_vOnly {R : Type*} [CommRing R] (t v w₁ w₂ : R) :
    ∀ p : PolyT, ptIsVOnly p = true → ptEval t v w₁ p = ptEval t v w₂ p := by
  intro p hp
  induction p with
  | nil => simp [ptEval]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptIsVOnly, Bool.and_eq_true] at hp
    simp only [ptEval, pvwEval_vOnly v w₁ w₂ pvw hp.1, ih hp.2]

theorem pvwEval_vOnly_toW {R : Type*} [CommRing R] (w : R) :
    ∀ pvw : PolyVW, pvwIsVOnly pvw = true →
      (∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) →
      pvwEval w 0 pvw = pwEval w (ptVtoW_pw pvw) := by
  intro pvw hp hlen
  induction pvw with
  | nil => simp [ptVtoW_pw]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp only [pvwIsVOnly, Bool.and_eq_true] at hp
    have htl := ih hp.2 fun b' pw' hm ↦ hlen b' pw' (List.mem_cons_of_mem _ hm)
    have hlen_hd := hlen b pw List.mem_cons_self
    cases pw with
    | nil =>
      simp [ptVtoW_pw, pvwEval, pwEval, htl]
    | cons x xs =>
      rcases x with ⟨c, k⟩
      cases xs with
      | nil =>
        cases c with
        | zero =>
          simp only [ptVtoW_pw, pwEval_insert, pvwEval, pwEval, pow_zero, mul_one, add_zero, htl]
        | succ => simp [pwHasZeroDeg] at hp
      | cons _ _ => simp at hlen_hd

theorem ptEval_vOnly_toW {R : Type*} [CommRing R] (t v w : R) (p : PolyT)
    (hp : ptIsVOnly p = true)
    (hlen : ∀ a pvw, (a, pvw) ∈ p → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) :
    ptEval t w 0 p = ptEval t v w (ptVtoW p) := by
  induction p with
  | nil => simp [ptVtoW, ptEval]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptIsVOnly, Bool.and_eq_true] at hp
    have htl := ih hp.2 fun a' pvw' hm ↦ hlen a' pvw' (List.mem_cons_of_mem _ hm)
    simp only [ptVtoW, ptEval, ptEval_insert, htl, pvwEval, pow_zero, mul_one, add_zero]
    rw [pvwEval_vOnly_toW w pvw hp.1 (hlen a pvw List.mem_cons_self)]

end Papers.arxiv_2608_24476.SemiBaxter
