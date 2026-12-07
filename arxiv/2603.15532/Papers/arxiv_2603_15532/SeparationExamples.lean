module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.CurveSelection
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Concrete Separation Examples and Definition 2.6 Note

Provides explicit verified instantiations of the Puiseux root machinery, Definition 2.6, and
Theorem 3.1 (`separation_theorem`) from Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation
Łojasiewicz exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`), proved
entirely under standard Lean axioms:

1. **Definition 2.6 (`\label{approximation}`, line 264) counterexample
   (`errata_realApprox_subset_realPairApprox_counterexample`)**:
   For the mini-regular reduced polynomial $f(x, y) = x(x - y)$, the real Newton–Puiseux roots
   $0$ and $y$ lie in $\mathcal{V}_{\mathbb{R}}(f) = \{0, y\}$, while
   $\mathcal{V}_a(f)(g) = \{g y\}$, so $\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$
   fails for every parameter $g \in \mathbb{R}$ (repairing the remark at line 264 to non-real
   roots, already proved in `realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux`).
2. **Coprime cusp-parabola example (`example_cusp_parabola_separationExp`)**:
   For $f(x, y) = x^2 - y^3$ and $g(x, y) = x - y^2$, $\mathscr{L}_+(V_f, V_g) = 3/2$ and
   $\mathscr{L}_-(V_f, V_g) = 1$, hence $\mathscr{L}(V_f, V_g) = 3/2$.
3. **Non-coprime tangent example (`example_noncoprime_tangent_separationExp`)**:
   For $f(x, y) = x(x - y^2)$ and $g(x, y) = x(x - y^2 - y^5)$ (sharing the non-isolated axis
   $\{x = 0\}$), $\mathscr{L}_+(V_f, V_g) = \mathscr{L}_-(V_f, V_g) = 5/2$, hence
   $\mathscr{L}(V_f, V_g) = 5/2$.

## Main declarations

* `Papers.«arxiv-2603.15532».errata_realApprox_subset_realPairApprox_counterexample`
* `Papers.«arxiv-2603.15532».example_cusp_parabola_separationExp`
* `Papers.«arxiv-2603.15532».example_noncoprime_tangent_separationExp`

## Source correspondence

* `Separation_Loj_8.tex`, Definition `\label{approximation}` (line
  264) and Theorem `\label{separation-theorem}` (lines 297–300).

## Formalization notes

See `README.md#formalization-notes` §2 for the Definition 2.7
$\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$ counterexample
(`errata_realApprox_subset_realPairApprox_counterexample`).
-/

public section

open Filter HahnSeries Metric Set
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Monomial Taylor Coefficient and Puiseux Substitution Helpers -/

private theorem iteratedDeriv_id_pow_zero (n k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ n) 0 = if k = n then (n.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_pow]
  split_ifs with h
  · subst h; simp [Nat.descFactorial_self]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

private theorem taylorCoeff2D_monomial (c : ℝ) (a b i j : ℕ) :
    taylorCoeff2D (fun x y ↦ c * x ^ a * y ^ b) i j = if i = a ∧ j = b then c else 0 := by
  have hinner : ∀ x : ℝ, iteratedDeriv j (fun y ↦ c * x ^ a * y ^ b) 0 =
      (c * if j = b then (b.factorial : ℝ) else 0) * x ^ a := by
    intro x
    rw [show (fun y ↦ c * x ^ a * y ^ b) = fun y ↦ (c * x ^ a) * y ^ b from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_id_pow_zero]
    ring
  rw [taylorCoeff2D_def, funext hinner, iteratedDeriv_const_mul_field, iteratedDeriv_id_pow_zero]
  by_cases hia : i = a <;> by_cases hjb : j = b
  · subst hia hjb; simp only [↓reduceIte, and_self]
    have hi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hi, hj]
  · simp [hia, hjb]
  · simp [hia, hjb]
  · simp [hia, hjb]

private theorem taylorCoeff2D_neg {f : ℝ → ℝ → ℝ}
    (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0)) (i j : ℕ) :
    taylorCoeff2D (fun x y ↦ -f x y) i j = -taylorCoeff2D f i j := by
  have hf_neg : AnalyticAt ℝ (Function.uncurry fun x y ↦ -f x y) (0, 0) := hf.neg
  have h := taylorCoeff2D_add hf hf_neg i j
  have h0 : taylorCoeff2D (fun x y ↦ f x y + -f x y) i j = 0 := by
    simp [taylorCoeff2D_def]
  linarith

private theorem taylorCoeff2D_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : AnalyticAt ℝ (Function.uncurry f₁) (0, 0))
    (hf₂ : AnalyticAt ℝ (Function.uncurry f₂) (0, 0)) (i j : ℕ) :
    taylorCoeff2D (fun x y ↦ f₁ x y - f₂ x y) i j =
      taylorCoeff2D f₁ i j - taylorCoeff2D f₂ i j := by
  have hf₂_neg : AnalyticAt ℝ (Function.uncurry fun x y ↦ -f₂ x y) (0, 0) := hf₂.neg
  have hfun : (fun x y ↦ f₁ x y - f₂ x y) = fun x y ↦ f₁ x y + -f₂ x y := by
    ext x y; exact sub_eq_add_neg _ _
  rw [hfun, taylorCoeff2D_add hf₁ hf₂_neg i j, taylorCoeff2D_neg hf₂ i j, sub_eq_add_neg]

private theorem analyticAt_monomial2D (c : ℝ) (a b : ℕ) :
    AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ c * x ^ a * y ^ b) (0, 0) :=
  (analyticAt_const.mul (analyticAt_fst.pow a)).mul (analyticAt_snd.pow b)

private theorem substPuiseux_neg {f : ℝ → ℝ → ℝ}
    (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0)) (ϕ : PuiseuxSeries) :
    substPuiseux (fun x y ↦ -f x y) ϕ = -substPuiseux f ϕ := by
  have hf_neg : AnalyticAt ℝ (Function.uncurry fun x y ↦ -f x y) (0, 0) := hf.neg
  have h := substPuiseux_add hf hf_neg ϕ
  have h0 : substPuiseux (fun x y ↦ f x y + -f x y) ϕ = 0 := by
    rw [show (fun x y ↦ f x y + -f x y) = (fun _ _ ↦ 0) by ext; ring, substPuiseux_const]
    ext q; simp
  exact eq_neg_of_add_eq_zero_right (h.symm.trans h0)

private theorem substPuiseux_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : AnalyticAt ℝ (Function.uncurry f₁) (0, 0))
    (hf₂ : AnalyticAt ℝ (Function.uncurry f₂) (0, 0)) (ϕ : PuiseuxSeries) :
    substPuiseux (fun x y ↦ f₁ x y - f₂ x y) ϕ =
      substPuiseux f₁ ϕ - substPuiseux f₂ ϕ := by
  have hf₂_neg : AnalyticAt ℝ (Function.uncurry fun x y ↦ -f₂ x y) (0, 0) := hf₂.neg
  have hfun : (fun x y ↦ f₁ x y - f₂ x y) = fun x y ↦ f₁ x y + -f₂ x y := by
    ext x y; exact sub_eq_add_neg _ _
  rw [hfun, substPuiseux_add hf₁ hf₂_neg ϕ, substPuiseux_neg hf₂ ϕ, sub_eq_add_neg]

private theorem substPuiseux_fst_pow_of_pos {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k : ℕ) :
    substPuiseux (fun x _ ↦ x ^ k) ϕ = ϕ ^ k := by
  induction k with
  | zero =>
    have h1 : (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
      ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
    simpa [h1] using substPuiseux_const 1 ϕ
  | succ k ih =>
    have hfn : (fun x _ : ℝ ↦ x ^ (k + 1)) = fun x y ↦ x ^ k * x := by
      ext x _; exact pow_succ x k
    rw [hfn, substPuiseux_mul _ _ (analyticAt_fst.pow k) analyticAt_fst hϕ,
      ih, substPuiseux_fst hϕ, pow_succ]

private theorem puiseuxY_eq_single : puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 := rfl

private theorem puiseuxCoeff_puiseuxY (q : ℚ) :
    puiseuxCoeff puiseuxY q = if (1 : ℚ) = q then 1 else 0 := by
  rw [puiseuxY_eq_single, puiseuxCoeff_single]

private theorem substPuiseux_snd_pow (k : ℕ) (ϕ : PuiseuxSeries) :
    substPuiseux (fun _ y ↦ y ^ k) ϕ = puiseuxY ^ k := by
  induction k with
  | zero =>
    have h1 : (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
      ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
    simpa [h1] using substPuiseux_const 1 ϕ
  | succ k ih =>
    have hfn : (fun _ y : ℝ ↦ y ^ (k + 1)) = fun x y ↦ y ^ k * y := by
      ext _ y; exact pow_succ y k
    have hpos : (0 : WithTop ℚ) < puiseuxOrder puiseuxY := by
      rw [puiseuxY_eq_single, puiseuxOrder_single 1 one_ne_zero]
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    rw [substPuiseux_snd_indep, hfn,
      substPuiseux_mul _ _ (analyticAt_snd.pow k) analyticAt_snd hpos,
      ← substPuiseux_snd_indep _ ϕ, ih]
    have hY : substPuiseux (fun _ y ↦ y) puiseuxY = puiseuxY := by
      have htay_y : ∀ i j : ℕ, taylorCoeff2D (fun _ y ↦ y) i j =
          if i = 0 ∧ j = 1 then 1 else 0 := fun i j ↦ by
        rw [show (fun _ y : ℝ ↦ y) = fun x y ↦ 1 * x ^ 0 * y ^ 1 by ext; ring,
          taylorCoeff2D_monomial]
      ext q; rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
      by_cases hq1 : q = 1
      · subst hq1
        have hB : 1 ≤ substTruncationBound puiseuxY 1 := by
          rw [substTruncationBound_def]
          have hN : (1 : ℚ) ≤ ((puiseuxCommonDen puiseuxY : ℕ) : ℚ) := by
            exact_mod_cast (puiseuxCommonDen puiseuxY).pos
          have hceil : (1 : ℤ) ≤ ⌈1 * ((puiseuxCommonDen puiseuxY : ℕ) : ℚ)⌉ :=
            Int.one_le_ceil_iff.mpr (by linarith)
          omega
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · simp [htay_y, puiseuxCoeff_puiseuxY]
          · intro j _ hj1
            simp [htay_y, hj1]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro i _ hi0
          exact Finset.sum_eq_zero fun j _ ↦ by simp [htay_y, hi0]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) hnot
      · have hzero : ∀ i j : ℕ, ((taylorCoeff2D (fun _ y ↦ y) i j : ℝ) : ℂ) *
            puiseuxCoeff (puiseuxY ^ (i - 0) * puiseuxY ^ j) q = 0 := by
          intro i j
          by_cases hij : i = 0 ∧ j = 1
          · rcases hij with ⟨rfl, rfl⟩
            simp [htay_y, puiseuxCoeff_puiseuxY, Ne.symm hq1]
          · simp [htay_y, hij]
        have hsum0 : (∑ i ∈ Finset.Icc 0 (0 + substTruncationBound puiseuxY q),
            ∑ j ∈ Finset.range (substTruncationBound puiseuxY q + 1),
              ((Nat.choose i 0 : ℂ) * (taylorCoeff2D (fun _ y ↦ y) i j : ℂ)) *
                puiseuxCoeff (puiseuxY ^ (i - 0) * puiseuxY ^ j) q) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have h := hzero i j
          have hc : ((taylorCoeff2D (fun _ y ↦ y) i j : ℝ) : ℂ) *
              puiseuxCoeff (puiseuxY ^ (i - 0) * puiseuxY ^ j) q = 0 := by
            by_cases ht : ((taylorCoeff2D (fun _ y ↦ y) i j : ℝ) : ℂ) = 0
            · rw [ht, zero_mul]
            · rw [(mul_eq_zero.mp h).resolve_left ht, mul_zero]
          calc ((Nat.choose i 0 : ℂ) * (taylorCoeff2D (fun _ y ↦ y) i j : ℂ)) *
                puiseuxCoeff (puiseuxY ^ (i - 0) * puiseuxY ^ j) q
              = (Nat.choose i 0 : ℂ) * ((taylorCoeff2D (fun _ y ↦ y) i j : ℂ) *
                  puiseuxCoeff (puiseuxY ^ (i - 0) * puiseuxY ^ j) q) := by ring
            _ = 0 := by rw [hc, mul_zero]
        rw [hsum0]; symm; simp [puiseuxCoeff_puiseuxY, Ne.symm hq1]
    rw [hY, pow_succ]

private theorem puiseuxY_pow_eq_single (j : ℕ) :
    puiseuxY ^ j = TauCeti.puiseuxField.single ℂ (j : ℚ) 1 := by
  induction j with
  | zero =>
    ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
  | succ j ih =>
    rw [pow_succ, ih, puiseuxY_eq_single]; ext q
    rw [puiseuxCoeff_def, Subalgebra.coe_mul, TauCeti.puiseuxField.coe_single,
      TauCeti.puiseuxField.coe_single, HahnSeries.coeff_mul_single, HahnSeries.coeff_single,
      puiseuxCoeff_single]
    push_cast; split_ifs with h1 h2 h2
    · simp
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · simp

private theorem single_mul_single (p q : ℚ) (a b : ℂ) :
    TauCeti.puiseuxField.single ℂ p a * TauCeti.puiseuxField.single ℂ q b =
      TauCeti.puiseuxField.single ℂ (p + q) (a * b) := by
  ext r
  rw [puiseuxCoeff_def, Subalgebra.coe_mul, TauCeti.puiseuxField.coe_single,
    TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_mul, HahnSeries.coeff_single,
    puiseuxCoeff_single]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; linarith
  · exfalso; apply h1; linarith
  · simp

private theorem substPuiseux_const_mul {c : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0))
    {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) :
    substPuiseux (fun x y ↦ c * f x y) ϕ =
      TauCeti.puiseuxField.single ℂ 0 (c : ℂ) * substPuiseux f ϕ := by
  rw [substPuiseux_mul (fun _ _ ↦ c) f analyticAt_const hf hϕ, substPuiseux_const]

private theorem substPuiseux_eval_zero_left {a : ℕ} (ha : 1 ≤ a) (c : ℝ) (b : ℕ) :
    substPuiseux (fun x y ↦ c * x ^ a * y ^ b) 0 = 0 := by
  ext q; rw [puiseuxCoeff_zero, substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [taylorCoeff2D_monomial]
  by_cases hij : i = a ∧ j = b
  · rcases hij with ⟨rfl, rfl⟩
    simp [zero_pow (by omega : i ≠ 0)]
  · simp [hij]

private theorem fold_max_le_of_forall {S : Finset ℚ} {q : ℚ} (hq1 : 1 ≤ q)
    (hle : ∀ x ∈ S, x ≤ q) : S.fold max 1 id ≤ q := by
  induction S using Finset.induction_on with
  | empty => simpa using hq1
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hle a (Finset.mem_insert_self a s))
      (ih fun y hy ↦ hle y (Finset.mem_insert_of_mem hy))

private theorem le_fold_max_of_mem_set {S : Finset ℚ} {q : ℚ} (hmem : q ∈ S) :
    q ≤ S.fold max 1 id := by
  induction S using Finset.induction_on with
  | empty => simp at hmem
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hmem with rfl | hms
    · exact le_max_left _ _
    · exact (ih hms).trans (le_max_right _ _)

private theorem fold_max_eq_of_le_of_mem {S : Finset ℚ} {q : ℚ} (hq1 : 1 ≤ q)
    (hle : ∀ x ∈ S, x ≤ q) (hmem : q ∈ S) : S.fold max 1 id = q :=
  le_antisymm (fold_max_le_of_forall hq1 hle) (le_fold_max_of_mem_set hmem)

private theorem fold_max_eq_one_of_forall {S : Finset ℚ} (hle : ∀ x ∈ S, x ≤ 1) :
    S.fold max 1 id = 1 := by
  apply le_antisymm (fold_max_le_of_forall le_rfl hle)
  clear hle
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private theorem realApprox_mem_realApproxFinset {roots : Finset PuiseuxSeries}
    {γ : PuiseuxSeries} (hγ : γ ∈ roots) (g : ℝ) :
    realApprox γ g ∈ realApproxFinset roots g := by
  classical exact Finset.mem_image_of_mem (fun δ ↦ realApprox δ g) hγ

private theorem isMiniRegularInX_monomial_sub {f r : ℝ → ℝ → ℝ} (m : ℕ)
    (hf_eq : f = fun x y ↦ 1 * x ^ m * y ^ 0 - r x y)
    (hr_an : AnalyticAt ℝ (Function.uncurry r) (0, 0))
    (hr_vanish : ∀ i j : ℕ, i + j < m → taylorCoeff2D r i j = 0)
    (hr_m0 : taylorCoeff2D r m 0 = 0) :
    IsMiniRegularInX f m := by
  refine ⟨hf_eq ▸ (analyticAt_monomial2D 1 m 0).sub hr_an, fun i j hij ↦ ?_, ?_⟩
  · rw [hf_eq, taylorCoeff2D_sub (analyticAt_monomial2D 1 m 0) hr_an,
      taylorCoeff2D_monomial, hr_vanish i j hij, sub_zero]
    split_ifs with h
    · omega
    · rfl
  · rw [hf_eq, taylorCoeff2D_sub (analyticAt_monomial2D 1 m 0) hr_an,
      taylorCoeff2D_monomial, hr_m0, sub_zero]
    norm_num

private theorem isMiniRegularInX_monomial_sub_monomial {f : ℝ → ℝ → ℝ} (m : ℕ)
    (c : ℝ) (a b : ℕ)
    (hf_eq : f = fun x y ↦ 1 * x ^ m * y ^ 0 - c * x ^ a * y ^ b)
    (hdeg : m < a + b ∨ (a + b = m ∧ b ≠ 0)) :
    IsMiniRegularInX f m := by
  refine isMiniRegularInX_monomial_sub m hf_eq (analyticAt_monomial2D c a b) ?_ ?_
  · intro i j hij
    rw [taylorCoeff2D_monomial]
    split_ifs with h
    · omega
    · rfl
  · rw [taylorCoeff2D_monomial]
    split_ifs with h
    · omega
    · rfl

/-! ### 2. Definition 2.7 Counterexample (`Separation_Loj_8.tex`, Line 264) -/

/-- **Erratum Counterexample to Definition 2.7 (`\label{approximation}`, line 264)**:
for the reduced polynomial $f(x, y) = x(x - y)$ (mini-regular in $x$ of order $2$ with real
Newton–Puiseux roots $0$ and $y$), we have $\mathcal{V}_{\mathbb{R}}(f) = \{0, y\}$, whereas
$\mathcal{V}_a(f)(g) = \{g y\}$ for any parameter $g \in \mathbb{R}$. Hence:
- $0 \in \mathcal{V}_{\mathbb{R}}(f)(g)$ and $y \in \mathcal{V}_{\mathbb{R}}(f)(g)$,
- $g \ne 0 \implies 0 \notin \mathcal{V}_a(f)(g)$,
- $g \ne 1 \implies y \notin \mathcal{V}_a(f)(g)$,
- for every $g \in \mathbb{R}$,
  $\neg(\mathcal{V}_{\mathbb{R}}(f)(g) \subseteq \mathcal{V}_a(f)(g))$. -/
theorem errata_realApprox_subset_realPairApprox_counterexample :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * (x - y)
    IsMiniRegularInX f 2 ∧ f 0 0 = 0 ∧
      puiseuxRoots f = (by classical exact {(0 : PuiseuxSeries), puiseuxY}) ∧
      ∀ g : ℝ,
        (0 : PuiseuxSeries) ∈ realApproxFinset (puiseuxRoots f) g ∧
        puiseuxY ∈ realApproxFinset (puiseuxRoots f) g ∧
        (g ≠ 0 → (0 : PuiseuxSeries) ∉ realPairApproxFinset (puiseuxRoots f) g) ∧
        (g ≠ 1 → puiseuxY ∉ realPairApproxFinset (puiseuxRoots f) g) ∧
        ¬ (realApproxFinset (puiseuxRoots f) g ⊆ realPairApproxFinset (puiseuxRoots f) g) := by
  classical
  intro f
  have hf_eq : f = fun x y ↦ 1 * x ^ 2 * y ^ 0 - 1 * x ^ 1 * y ^ 1 := by
    ext x y; dsimp only [f]; ring
  have hf_mini : IsMiniRegularInX f 2 :=
    isMiniRegularInX_monomial_sub_monomial 2 1 1 1 hf_eq (Or.inr ⟨rfl, Nat.one_ne_zero⟩)
  have hroots : puiseuxRoots f = {(0 : PuiseuxSeries), puiseuxY} := by
    ext γ
    rw [mem_puiseuxRoots_iff hf_mini, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpos, hsub⟩
      have heq_f : f = fun x y ↦ x ^ 2 * y ^ 0 - x ^ 1 * y ^ 1 := by
        ext x y; dsimp only [f]; ring
      rw [heq_f, substPuiseux_sub ((analyticAt_fst.pow 2).mul (analyticAt_snd.pow 0))
        ((analyticAt_fst.pow 1).mul (analyticAt_snd.pow 1)),
        substPuiseux_mul _ _ (analyticAt_fst.pow 2) (analyticAt_snd.pow 0) hpos,
        substPuiseux_mul _ _ (analyticAt_fst.pow 1) (analyticAt_snd.pow 1) hpos,
        substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_fst_pow_of_pos hpos 1,
        substPuiseux_snd_pow 0, substPuiseux_snd_pow 1] at hsub
      simp only [pow_zero, pow_one, mul_one] at hsub
      rw [show γ ^ 2 - γ * puiseuxY = γ * (γ - puiseuxY) by ring,
        mul_eq_zero, sub_eq_zero] at hsub
      exact hsub
    · rintro (rfl | rfl)
      · refine ⟨by simp, ?_⟩
        rw [hf_eq, substPuiseux_sub (analyticAt_monomial2D 1 2 0) (analyticAt_monomial2D 1 1 1),
          substPuiseux_eval_zero_left (by norm_num) 1 0,
          substPuiseux_eval_zero_left (by norm_num) 1 1, sub_self]
      · have hpos : (0 : WithTop ℚ) < puiseuxOrder puiseuxY := by
          rw [puiseuxY_eq_single, puiseuxOrder_single 1 one_ne_zero]
          exact WithTop.coe_lt_coe.mpr zero_lt_one
        refine ⟨hpos, ?_⟩
        have heq_f : f = fun x y ↦ x ^ 2 * y ^ 0 - x ^ 1 * y ^ 1 := by
          ext x y; dsimp only [f]; ring
        rw [heq_f, substPuiseux_sub ((analyticAt_fst.pow 2).mul (analyticAt_snd.pow 0))
          ((analyticAt_fst.pow 1).mul (analyticAt_snd.pow 1)),
          substPuiseux_mul _ _ (analyticAt_fst.pow 2) (analyticAt_snd.pow 0) hpos,
          substPuiseux_mul _ _ (analyticAt_fst.pow 1) (analyticAt_snd.pow 1) hpos,
          substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_fst_pow_of_pos hpos 1,
          substPuiseux_snd_pow 0, substPuiseux_snd_pow 1]
        simp only [pow_zero, pow_one, mul_one]; ring
  refine ⟨hf_mini, by simp [f], hroots, fun g ↦ ?_⟩
  have hmem0 : (0 : PuiseuxSeries) ∈ realApproxFinset (puiseuxRoots f) g :=
    realApprox_of_isRealPuiseux isRealPuiseux_zero g ▸
      realApprox_mem_realApproxFinset (hroots ▸ Finset.mem_insert_self _ _) g
  have hmemY : puiseuxY ∈ realApproxFinset (puiseuxRoots f) g :=
    realApprox_of_isRealPuiseux isRealPuiseux_puiseuxY g ▸
      realApprox_mem_realApproxFinset
        (hroots ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) g
  have hpair_eq : realPairApproxFinset (puiseuxRoots f) g =
      {TauCeti.puiseuxField.single ℂ 1 (g : ℂ)} := by
    rw [realPairApproxFinset_def, hroots]
    ext ψ
    rw [Finset.mem_image, Finset.mem_singleton]
    have hY0 : (puiseuxY : PuiseuxSeries) ≠ 0 := by
      intro h; have := congrArg (fun z ↦ puiseuxCoeff z 1) h
      simp [puiseuxCoeff_puiseuxY] at this
    have hord_0Y : puiseuxOrder ((0 : PuiseuxSeries) - puiseuxY) = (1 : ℚ) := by
      rw [zero_sub, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def,
        puiseuxY_eq_single, puiseuxOrder_single 1 one_ne_zero]
    have hord_Y0 : puiseuxOrder (puiseuxY - (0 : PuiseuxSeries)) = (1 : ℚ) := by
      rw [sub_zero, puiseuxY_eq_single, puiseuxOrder_single 1 one_ne_zero]
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp.1 with ⟨ha, hb⟩
      have hne : a ≠ b := hp.2.1
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · simp only [pairApprox_def, hord_0Y, rhoApprox_def]
        ext q; simp [puiseuxCoeff_truncLt]
      · simp only [pairApprox_def, hord_Y0, rhoApprox_def]
        ext q
        by_cases hq : q < 1
        · simp [puiseuxCoeff_truncLt, puiseuxCoeff_puiseuxY, hq, hq.ne']
        · simp [puiseuxCoeff_truncLt, hq]
      · exact absurd rfl hne
    · rintro rfl
      refine ⟨(0, puiseuxY), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
        hY0.symm, fun q _ ↦ by simp⟩, ?_⟩
      simp only [pairApprox_def, hord_0Y, rhoApprox_def]
      ext q; simp [puiseuxCoeff_truncLt]
  have hnot0 : g ≠ 0 → (0 : PuiseuxSeries) ∉ realPairApproxFinset (puiseuxRoots f) g := by
    intro hg0 hmem
    rw [hpair_eq, Finset.mem_singleton] at hmem
    have hre : (0 : ℝ) = g := by
      simpa using congrArg (fun z ↦ (puiseuxCoeff z 1).re) hmem
    exact hg0 hre.symm
  have hnotY : g ≠ 1 → puiseuxY ∉ realPairApproxFinset (puiseuxRoots f) g := by
    intro hg1 hmem
    rw [hpair_eq, Finset.mem_singleton] at hmem
    have hre : (1 : ℝ) = g := by
      simpa [puiseuxCoeff_puiseuxY] using congrArg (fun z ↦ (puiseuxCoeff z 1).re) hmem
    exact hg1 hre.symm
  refine ⟨hmem0, hmemY, hnot0, hnotY, fun hsub ↦ ?_⟩
  by_cases hg0 : g = 0
  · subst hg0; exact hnotY one_ne_zero.symm (hsub hmemY)
  · exact hnot0 hg0 (hsub hmem0)

/-! ### 3. Exact Computations of Theorem 3.1 on Coprime and Non-Coprime Pairs -/

/-- **Coprime cusp–parabola separation exponent (Theorem 3.1)**:
for $f(x, y) = x^2 - y^3$ and $g(x, y) = x - y^2$, $f$ and $g$ are mini-regular of orders $2$
and $1$ vanishing at $(0, 0)$, with asymmetric half-plane exponents
$\mathscr{L}_+(V_f, V_g) = 3/2$ and $\mathscr{L}_-(V_f, V_g) = 1$, hence
$\mathscr{L}(V_f, V_g) = 3/2$. -/
theorem example_cusp_parabola_separationExp :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 - y ^ 3
    let g : ℝ → ℝ → ℝ := fun x y ↦ x - y ^ 2
    IsMiniRegularInX f 2 ∧ IsMiniRegularInX g 1 ∧ f 0 0 = 0 ∧ g 0 0 = 0 ∧
      separationLojasiewiczPlus f g = 3 / 2 ∧
      separationLojasiewiczMinus f g = 1 ∧
      separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = 3 / 2 := by
  classical
  intro f g
  have hf_eq : f = fun x y ↦ 1 * x ^ 2 * y ^ 0 - 1 * x ^ 0 * y ^ 3 := by
    ext x y; dsimp only [f]; ring
  have hg_eq : g = fun x y ↦ 1 * x ^ 1 * y ^ 0 - 1 * x ^ 0 * y ^ 2 := by
    ext x y; dsimp only [g]; ring
  have hf_mini : IsMiniRegularInX f 2 :=
    isMiniRegularInX_monomial_sub_monomial 2 1 0 3 hf_eq (Or.inl (by norm_num))
  have hg_mini : IsMiniRegularInX g 1 :=
    isMiniRegularInX_monomial_sub_monomial 1 1 0 2 hg_eq (Or.inl (by norm_num))
  let r₁ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ (3 / 2) 1
  let r₂ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ (3 / 2) (-1)
  let r_g : PuiseuxSeries := TauCeti.puiseuxField.single ℂ 2 1
  have hr₂_neg : r₂ = -r₁ := by ext q; simp [r₁, r₂]; split_ifs <;> simp
  have hr₁_sq : r₁ ^ 2 = puiseuxY ^ 3 := by
    rw [sq, show r₁ = TauCeti.puiseuxField.single ℂ (3 / 2) 1 from rfl, single_mul_single,
      puiseuxY_pow_eq_single]
    norm_num
  have hroots_f : puiseuxRoots f = {r₁, r₂} := by
    ext γ
    rw [mem_puiseuxRoots_iff hf_mini, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpos, hsub⟩
      have heq : f = fun x y ↦ x ^ 2 - y ^ 3 := rfl
      rw [heq, substPuiseux_sub (analyticAt_fst.pow 2) (analyticAt_snd.pow 3),
        substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_snd_pow 3, ← hr₁_sq,
        show γ ^ 2 - r₁ ^ 2 = (γ - r₁) * (γ + r₁) by ring, mul_eq_zero,
        sub_eq_zero, add_eq_zero_iff_eq_neg, ← hr₂_neg] at hsub
      exact hsub
    · rintro (rfl | rfl)
      · have hpos : (0 : WithTop ℚ) < puiseuxOrder r₁ := by
          rw [puiseuxOrder_single _ one_ne_zero]; exact WithTop.coe_lt_coe.mpr (by norm_num)
        refine ⟨hpos, ?_⟩
        rw [show f = fun x y ↦ x ^ 2 - y ^ 3 from rfl,
          substPuiseux_sub (analyticAt_fst.pow 2) (analyticAt_snd.pow 3),
          substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_snd_pow 3, hr₁_sq, sub_self]
      · have hpos : (0 : WithTop ℚ) < puiseuxOrder r₂ := by
          rw [puiseuxOrder_single _ (by norm_num)]; exact WithTop.coe_lt_coe.mpr (by norm_num)
        refine ⟨hpos, ?_⟩
        rw [show f = fun x y ↦ x ^ 2 - y ^ 3 from rfl,
          substPuiseux_sub (analyticAt_fst.pow 2) (analyticAt_snd.pow 3),
          substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_snd_pow 3, hr₂_neg, neg_sq, hr₁_sq,
          sub_self]
  have hr_g_eq : r_g = puiseuxY ^ 2 := by simpa [r_g] using (puiseuxY_pow_eq_single 2).symm
  have hroots_g : puiseuxRoots g = {r_g} := by
    ext γ
    rw [mem_puiseuxRoots_iff hg_mini, Finset.mem_singleton]
    constructor
    · rintro ⟨hpos, hsub⟩
      rw [show g = fun x y ↦ x - y ^ 2 from rfl,
        substPuiseux_sub analyticAt_fst (analyticAt_snd.pow 2),
        substPuiseux_fst hpos, substPuiseux_snd_pow 2, sub_eq_zero, ← hr_g_eq] at hsub
      exact hsub
    · rintro rfl
      have hpos : (0 : WithTop ℚ) < puiseuxOrder r_g := by
        rw [puiseuxOrder_single _ one_ne_zero]; exact WithTop.coe_lt_coe.mpr (by norm_num)
      refine ⟨hpos, ?_⟩
      rw [show g = fun x y ↦ x - y ^ 2 from rfl,
        substPuiseux_sub analyticAt_fst (analyticAt_snd.pow 2),
        substPuiseux_fst hpos, substPuiseux_snd_pow 2, hr_g_eq, sub_self]
  have hreal_f : realPuiseuxRoots f = {r₁, r₂} := by
    ext γ
    simp only [mem_realPuiseuxRoots_iff_mem_and, hroots_f, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact isRealPuiseux_single_ofReal (3 / 2) 1
    · simpa [r₂] using isRealPuiseux_single_ofReal (3 / 2) (-1)
  have hreal_g : realPuiseuxRoots g = {r_g} := by
    ext γ
    simp only [mem_realPuiseuxRoots_iff_mem_and, hroots_g, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isRealPuiseux_single_ofReal 2 1⟩⟩
  have hr₁_ne_rg : r₁ ≠ r_g := by
    intro h; have := congrArg (fun z ↦ puiseuxCoeff z (3 / 2)) h
    simp [r₁, r_g] at this; norm_num at this
  have hinter_empty : realPuiseuxRoots f ∩ realPuiseuxRoots g = ∅ := by
    have hr₂_ne_rg : r₂ ≠ r_g := by
      intro h; have := congrArg (fun z ↦ puiseuxCoeff z (3 / 2)) h
      simp [r₂, r_g] at this; norm_num at this
    rw [hreal_f, hreal_g, Finset.eq_empty_iff_forall_notMem]
    intro γ hmem
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton] at hmem
    rcases hmem with ⟨rfl | rfl, h2⟩
    · exact hr₁_ne_rg h2
    · exact hr₂_ne_rg h2
  have hL_plus : separationLojasiewiczPlus f g = 3 / 2 := by
    let c := genericSeparationParam f g
    obtain ⟨hc0, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
    have hroots_fg : puiseuxRoots (fun x y ↦ f x y * g x y) = {r₁, r₂, r_g} := by
      rw [puiseuxRoots_mul hf_mini hg_mini, hroots_f, hroots_g]; ext z; simp
    have hord_pair : ∀ a b : PuiseuxSeries, a ∈ ({r₁, r₂, r_g} : Finset PuiseuxSeries) →
        b ∈ ({r₁, r₂, r_g} : Finset PuiseuxSeries) → a ≠ b →
        puiseuxOrder (a - b) = (3 / 2 : ℚ) ∧ truncLt a (3 / 2) = 0 := by
      intro a b ha hb hab
      have htrunc : ∀ u ∈ ({r₁, r₂, r_g} : Finset PuiseuxSeries), truncLt u (3 / 2) = 0 := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
        ext q; rw [puiseuxCoeff_truncLt, puiseuxCoeff_zero]
        split_ifs with hq
        · rcases hu with rfl | rfl | rfl <;>
            simp [r₁, r₂, r_g, hq.ne', (hq.trans (by norm_num : (3 / 2 : ℚ) < 2)).ne']
        · rfl
      refine ⟨?_, htrunc a ha⟩
      rw [puiseuxOrder_eq_coe_iff]
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · simp [r₁, r₂]
        · simp [r₁, r_g]; norm_num
        · simp [r₁, r₂]; norm_num
        · exact absurd rfl hab
        · simp [r₂, r_g]; norm_num
        · simp [r₁, r_g]; norm_num
        · simp [r₂, r_g]; norm_num
        · exact absurd rfl hab
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp [r₁, r₂, r_g, hq.ne', (hq.trans (by norm_num : (3 / 2 : ℚ) < 2)).ne']
    have hc1 : (c : ℂ) ≠ 1 := by
      have h1 := hgen (by rw [hroots_fg]; simp) (by rw [hroots_fg]; simp) hr₁_ne_rg
        (hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).1 r₁ (Or.inl (by rw [hreal_f]; simp))
      simpa [(hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).2, r₁] using h1
    have hcm1 : (c : ℂ) ≠ -1 := by
      have h1 := hgen (by rw [hroots_fg]; simp) (by rw [hroots_fg]; simp) hr₁_ne_rg
        (hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).1 r₂ (Or.inl (by rw [hreal_f]; simp))
      simpa [(hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).2, r₂] using h1
    let ψ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ (3 / 2) (c : ℂ)
    have hψ_mem : ψ ∈ realPairApproxFinset (puiseuxRoots fun x y ↦ f x y * g x y) c := by
      rw [realPairApproxFinset_def, Finset.mem_image, hroots_fg]
      refine ⟨(r₁, r_g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩,
        hr₁_ne_rg, fun q hq ↦ ?_⟩, ?_⟩
      · rw [(hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).1, WithTop.coe_lt_coe] at hq
        simp [r₁, hq.ne']
      · simp [pairApprox_def, (hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).1,
          rhoApprox_def, (hord_pair r₁ r_g (by simp) (by simp) hr₁_ne_rg).2, ψ]
    have h_ell_ψ : arcSeparationExp ψ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (realPuiseuxRoots f ∩ realPuiseuxRoots g) = 3 / 2 := by
      have hord_ψ_r1 : puiseuxOrder (ψ - r₁) = ((3 / 2 : ℚ) : WithTop ℚ) := by
        rw [puiseuxOrder_eq_coe_iff]
        refine ⟨by simp [ψ, r₁, sub_ne_zero.mpr hc1], fun q hq ↦ by simp [ψ, r₁, hq.ne']⟩
      have hord_ψ_r2 : puiseuxOrder (ψ - r₂) = ((3 / 2 : ℚ) : WithTop ℚ) := by
        rw [puiseuxOrder_eq_coe_iff]
        have hcoeff : puiseuxCoeff (ψ - r₂) (3 / 2) = (c : ℂ) + 1 := by simp [ψ, r₂]
        refine ⟨by rw [hcoeff]; exact fun h ↦ hcm1 (eq_neg_of_add_eq_zero_left h),
          fun q hq ↦ by simp [ψ, r₂, hq.ne']⟩
      have hord_ψ_rg : puiseuxOrder (ψ - r_g) = ((3 / 2 : ℚ) : WithTop ℚ) := by
        rw [puiseuxOrder_eq_coe_iff]
        have hcoeff : puiseuxCoeff (ψ - r_g) (3 / 2) = (c : ℂ) := by
          simp [ψ, r_g, (by norm_num : (2 : ℚ) ≠ 3 / 2)]
        refine ⟨by rw [hcoeff]; exact Complex.ofReal_ne_zero.mpr hc0, fun q hq ↦ by
          simp [ψ, r_g, hq.ne', (hq.trans (by norm_num : (3 / 2 : ℚ) < 2)).ne']⟩
      have hdf : orderDist ψ (realPuiseuxRoots f) = ((3 / 2 : ℚ) : WithTop ℚ) := by
        rw [hreal_f, orderDist_of_nonempty (Finset.insert_nonempty _ _),
          Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
          hord_ψ_r1, hord_ψ_r2, max_self]
      have hdg : orderDist ψ (realPuiseuxRoots g) = ((3 / 2 : ℚ) : WithTop ℚ) := by
        rw [hreal_g, orderDist_of_nonempty (Finset.singleton_nonempty _), Finset.sup'_singleton,
          hord_ψ_rg]
      have hdh : orderDist ψ (realPuiseuxRoots f ∩ realPuiseuxRoots g) = ((1 : ℚ) : WithTop ℚ) := by
        rw [hinter_empty, orderDist_empty]
      rw [arcSeparationExp_eq_div hdf hdg hdh one_ne_zero, min_self, div_one]
    rw [separationLojasiewiczPlus_def, separationExpPlus_def]
    change ((realPairApproxFinset (puiseuxRoots fun x y ↦ f x y * g x y) c).image
      fun γ ↦ arcSeparationExp γ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (realPuiseuxRoots f ∩ realPuiseuxRoots g)).fold max 1 id = 3 / 2
    refine fold_max_eq_of_le_of_mem (by norm_num) ?_
      (h_ell_ψ ▸ Finset.mem_image_of_mem _ hψ_mem)
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨γ, hγ_mem, rfl⟩ := hq
    rw [realPairApproxFinset_def, Finset.mem_image, hroots_fg] at hγ_mem
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hγ_mem
    rw [Finset.mem_filter, Finset.mem_product] at hab
    have hpair := hord_pair a b hab.1.1 hab.1.2 hab.2.1
    have hγ_eq : pairApprox a b c = ψ := by
      simp [pairApprox_def, hpair.1, rhoApprox_def, hpair.2, ψ]
    rw [hγ_eq, h_ell_ψ]
  have hL_minus : separationLojasiewiczMinus f g = 1 := by
    let f' := reflectY f
    let g' := reflectY g
    have hf'_mini : IsMiniRegularInX f' 2 := hf_mini.reflectY
    let i₁ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ (3 / 2) Complex.I
    let i₂ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ (3 / 2) (-Complex.I)
    have hi₂_neg : i₂ = -i₁ := by ext q; simp [i₁, i₂]; split_ifs <;> simp
    have hi₁_sq : i₁ ^ 2 = -(puiseuxY ^ 3) := by
      rw [sq, show i₁ = TauCeti.puiseuxField.single ℂ (3 / 2) Complex.I from rfl,
        single_mul_single, Complex.I_mul_I, puiseuxY_pow_eq_single]
      ext q; simp; split_ifs <;> simp
    have hreal_f' : realPuiseuxRoots f' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro γ hmem
      rw [mem_realPuiseuxRoots_iff hf'_mini] at hmem
      obtain ⟨⟨hpos, hsub⟩, hreal⟩ := hmem
      have heq : f' = fun x y ↦ x ^ 2 + y ^ 3 := by
        ext x y; simp only [f', reflectY_apply, f]; ring
      rw [heq, substPuiseux_add (analyticAt_fst.pow 2) (analyticAt_snd.pow 3),
        substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_snd_pow 3,
        show γ ^ 2 + puiseuxY ^ 3 = γ ^ 2 - -(puiseuxY ^ 3) by ring, ← hi₁_sq,
        show γ ^ 2 - i₁ ^ 2 = (γ - i₁) * (γ + i₁) by ring, mul_eq_zero,
        sub_eq_zero, add_eq_zero_iff_eq_neg, ← hi₂_neg] at hsub
      rcases hsub with rfl | rfl
      · have h := hreal (3 / 2); simp [i₁] at h
      · have h := hreal (3 / 2); simp [i₂] at h
    rw [separationLojasiewiczMinus_def, separationLojasiewiczPlus_def, separationExpPlus_def]
    change ((realPairApproxFinset (puiseuxRoots fun x y ↦ f' x y * g' x y)
      (genericSeparationParam f' g')).image
      fun γ ↦ arcSeparationExp γ (realPuiseuxRoots f') (realPuiseuxRoots g')
        (realPuiseuxRoots f' ∩ realPuiseuxRoots g')).fold max 1 id = 1
    refine fold_max_eq_one_of_forall fun q hq ↦ ?_
    rw [Finset.mem_image] at hq
    obtain ⟨γ, _, rfl⟩ := hq
    rw [hreal_f', Finset.empty_inter, arcSeparationExp_def, orderDist_empty]
    cases hdg : orderDist γ (realPuiseuxRoots g') with
    | top => simp
    | coe dg =>
      have hmin : min ((1 : ℚ) : WithTop ℚ) (dg : WithTop ℚ) = ((min 1 dg : ℚ) : WithTop ℚ) := by
        rw [WithTop.coe_min]
      simp only [hmin, one_ne_zero, ↓reduceIte, div_one]
      exact min_le_left 1 dg
  have hexp : separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = 3 / 2 := by
    rw [separation_theorem hf_mini hg_mini (by simp [f]) (by simp [g]), hL_plus, hL_minus]
    norm_num
  exact ⟨hf_mini, hg_mini, by simp [f], by simp [g], hL_plus, hL_minus, hexp⟩

private theorem separationLojasiewiczPlus_tangent_quintic (ε : ℝ) (hε : ε ≠ 0) :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * (x - y ^ 2)
    let g : ℝ → ℝ → ℝ := fun x y ↦ x * (x - y ^ 2 - ε * y ^ 5)
    IsMiniRegularInX f 2 ∧ IsMiniRegularInX g 2 ∧
      separationLojasiewiczPlus f g = 5 / 2 := by
  classical
  intro f g
  have hf_eq : f = fun x y ↦ 1 * x ^ 2 * y ^ 0 - 1 * x ^ 1 * y ^ 2 := by
    ext x y; dsimp only [f]; ring
  have hg_eq : g = fun x y ↦
      1 * x ^ 2 * y ^ 0 - (1 * x ^ 1 * y ^ 2 + ε * x ^ 1 * y ^ 5) := by
    ext x y; dsimp only [g]; ring
  have hr_an : AnalyticAt ℝ (Function.uncurry fun x y ↦ 1 * x ^ 1 * y ^ 2 + ε * x ^ 1 * y ^ 5)
      (0, 0) :=
    ((analyticAt_const.mul (analyticAt_fst.pow 1)).mul (analyticAt_snd.pow 2)).add
      ((analyticAt_const.mul (analyticAt_fst.pow 1)).mul (analyticAt_snd.pow 5))
  have hf_mini : IsMiniRegularInX f 2 :=
    isMiniRegularInX_monomial_sub_monomial 2 1 1 2 hf_eq (Or.inl (by norm_num))
  have hg_mini : IsMiniRegularInX g 2 := by
    refine isMiniRegularInX_monomial_sub 2 hg_eq hr_an ?_ ?_
    · intro i j hij
      rw [taylorCoeff2D_add (analyticAt_monomial2D 1 1 2) (analyticAt_monomial2D ε 1 5),
        taylorCoeff2D_monomial, taylorCoeff2D_monomial]
      split_ifs <;> try omega
      norm_num
    · rw [taylorCoeff2D_add (analyticAt_monomial2D 1 1 2) (analyticAt_monomial2D ε 1 5),
        taylorCoeff2D_monomial, taylorCoeff2D_monomial]
      norm_num
  let r₀ : PuiseuxSeries := 0
  let r₂ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ 2 1
  let r₅ : PuiseuxSeries := r₂ + TauCeti.puiseuxField.single ℂ 5 (ε : ℂ)
  have hr₂_eq : r₂ = puiseuxY ^ 2 := by simpa [r₂] using (puiseuxY_pow_eq_single 2).symm
  have hr₅_eq : r₅ = puiseuxY ^ 2 + TauCeti.puiseuxField.single ℂ 0 (ε : ℂ) * puiseuxY ^ 5 := by
    rw [show r₅ = r₂ + TauCeti.puiseuxField.single ℂ 5 (ε : ℂ) from rfl, hr₂_eq,
      puiseuxY_pow_eq_single 5, single_mul_single, zero_add, mul_one]
    norm_cast
  have hroots_f : puiseuxRoots f = {r₀, r₂} := by
    ext γ
    rw [mem_puiseuxRoots_iff hf_mini, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpos, hsub⟩
      rw [show f = fun x y ↦ x ^ 2 * y ^ 0 - x ^ 1 * y ^ 2 from by ext x y; simp [f]; ring,
        substPuiseux_sub ((analyticAt_fst.pow 2).mul (analyticAt_snd.pow 0))
          ((analyticAt_fst.pow 1).mul (analyticAt_snd.pow 2)),
        substPuiseux_mul _ _ (analyticAt_fst.pow 2) (analyticAt_snd.pow 0) hpos,
        substPuiseux_mul _ _ (analyticAt_fst.pow 1) (analyticAt_snd.pow 2) hpos,
        substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_fst_pow_of_pos hpos 1,
        substPuiseux_snd_pow 0, substPuiseux_snd_pow 2, pow_zero, pow_one, mul_one, ← hr₂_eq,
        show γ ^ 2 - γ * r₂ = γ * (γ - r₂) by ring, mul_eq_zero, sub_eq_zero] at hsub
      exact hsub
    · rintro (rfl | rfl)
      · refine ⟨by rw [show r₀ = 0 from rfl, puiseuxOrder_zero]; exact WithTop.coe_lt_top 0, ?_⟩
        rw [hf_eq, substPuiseux_sub (analyticAt_monomial2D 1 2 0) (analyticAt_monomial2D 1 1 2),
          substPuiseux_eval_zero_left (by norm_num) 1 0,
          substPuiseux_eval_zero_left (by norm_num) 1 2, sub_self]
      · have hpos : (0 : WithTop ℚ) < puiseuxOrder r₂ := by
          rw [puiseuxOrder_single 2 one_ne_zero]; exact WithTop.coe_lt_coe.mpr (by norm_num)
        refine ⟨hpos, ?_⟩
        rw [show f = fun x y ↦ x ^ 2 * y ^ 0 - x ^ 1 * y ^ 2 from by ext x y; simp [f]; ring,
          substPuiseux_sub ((analyticAt_fst.pow 2).mul (analyticAt_snd.pow 0))
            ((analyticAt_fst.pow 1).mul (analyticAt_snd.pow 2)),
          substPuiseux_mul _ _ (analyticAt_fst.pow 2) (analyticAt_snd.pow 0) hpos,
          substPuiseux_mul _ _ (analyticAt_fst.pow 1) (analyticAt_snd.pow 2) hpos,
          substPuiseux_fst_pow_of_pos hpos 2, substPuiseux_fst_pow_of_pos hpos 1,
          substPuiseux_snd_pow 0, substPuiseux_snd_pow 2, pow_zero, pow_one, mul_one, ← hr₂_eq]
        ring
  have hroots_g : puiseuxRoots g = {r₀, r₅} := by
    ext γ
    rw [mem_puiseuxRoots_iff hg_mini, Finset.mem_insert, Finset.mem_singleton]
    have hg_simp : g = fun x y ↦ (x ^ 2 - x * y ^ 2) - x * (ε * y ^ 5) := by
      ext x y; dsimp only [g]; ring
    have hg_subst : ∀ ϕ : PuiseuxSeries, (0 : WithTop ℚ) < puiseuxOrder ϕ →
        substPuiseux g ϕ = ϕ * (ϕ - r₅) := by
      intro ϕ hϕ
      have h1a : AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ x ^ 2) (0, 0) :=
        analyticAt_fst.pow 2
      have h1b : AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ x * y ^ 2) (0, 0) :=
        analyticAt_fst.mul (analyticAt_snd.pow 2)
      have h1 : AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ x ^ 2 - x * y ^ 2) (0, 0) :=
        h1a.sub h1b
      have h2a : AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ ε * y ^ 5) (0, 0) :=
        analyticAt_const.mul (analyticAt_snd.pow 5)
      have h2 : AnalyticAt ℝ (Function.uncurry fun x y : ℝ ↦ x * (ε * y ^ 5)) (0, 0) :=
        analyticAt_fst.mul h2a
      rw [hg_simp, substPuiseux_sub h1 h2, substPuiseux_sub h1a h1b,
        substPuiseux_mul _ _ analyticAt_fst (analyticAt_snd.pow 2) hϕ,
        substPuiseux_mul _ _ analyticAt_fst h2a hϕ,
        substPuiseux_const_mul (analyticAt_snd.pow 5) hϕ,
        substPuiseux_fst_pow_of_pos hϕ 2, substPuiseux_fst hϕ,
        substPuiseux_snd_pow 2, substPuiseux_snd_pow 5, ← hr₂_eq,
        show ϕ ^ 2 - ϕ * r₂ - ϕ * (TauCeti.puiseuxField.single ℂ 0 (ε : ℂ) * puiseuxY ^ 5) =
          ϕ * (ϕ - (r₂ + TauCeti.puiseuxField.single ℂ 0 (ε : ℂ) * puiseuxY ^ 5)) by ring,
        hr₂_eq, ← hr₅_eq]
    constructor
    · rintro ⟨hpos, hsub⟩
      rw [hg_subst γ hpos, mul_eq_zero, sub_eq_zero] at hsub
      exact hsub
    · rintro (rfl | rfl)
      · refine ⟨by rw [show r₀ = 0 from rfl, puiseuxOrder_zero]; exact WithTop.coe_lt_top 0, ?_⟩
        rw [hg_eq, substPuiseux_sub (analyticAt_monomial2D 1 2 0) hr_an,
          substPuiseux_add (analyticAt_monomial2D 1 1 2) (analyticAt_monomial2D ε 1 5),
          substPuiseux_eval_zero_left (by norm_num) 1 0,
          substPuiseux_eval_zero_left (by norm_num) 1 2,
          substPuiseux_eval_zero_left (by norm_num) ε 5]
        simp
      · have hpos : (0 : WithTop ℚ) < puiseuxOrder r₅ := by
          rw [show r₅ = r₂ + TauCeti.puiseuxField.single ℂ 5 (ε : ℂ) from rfl]
          refine lt_of_lt_of_le (lt_min ?_ ?_) (min_le_puiseuxOrder_add _ _)
          · rw [puiseuxOrder_single 2 one_ne_zero]; exact WithTop.coe_lt_coe.mpr (by norm_num)
          · rw [puiseuxOrder_single 5 (Complex.ofReal_ne_zero.mpr hε)]
            exact WithTop.coe_lt_coe.mpr (by norm_num)
        refine ⟨hpos, ?_⟩
        rw [hg_subst r₅ hpos, sub_self, mul_zero]
  have hreal_f : realPuiseuxRoots f = {r₀, r₂} := by
    ext γ
    simp only [mem_realPuiseuxRoots_iff_mem_and, hroots_f, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact isRealPuiseux_zero
    · exact isRealPuiseux_single_ofReal 2 1
  have hreal_g : realPuiseuxRoots g = {r₀, r₅} := by
    ext γ
    simp only [mem_realPuiseuxRoots_iff_mem_and, hroots_g, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact isRealPuiseux_zero
    · exact (isRealPuiseux_single_ofReal 2 1).add (isRealPuiseux_single_ofReal 5 ε)
  have hr₀_ne_r₂ : r₀ ≠ r₂ := by
    intro h; have := congrArg (fun z ↦ puiseuxCoeff z 2) h; simp [r₀, r₂] at this
  have hr₀_ne_r₅ : r₀ ≠ r₅ := by
    intro h; have := congrArg (fun z ↦ puiseuxCoeff z 2) h; simp [r₀, r₅, r₂] at this
  have hr₂_ne_r₅ : r₂ ≠ r₅ := by
    intro h; have := congrArg (fun z ↦ puiseuxCoeff z 5) h
    simp [r₂, r₅] at this
    exact hε (Complex.ofReal_eq_zero.mp this.symm)
  have hinter : realPuiseuxRoots f ∩ realPuiseuxRoots g = {r₀} := by
    rw [hreal_f, hreal_g]
    ext γ; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h1.symm.trans h2) hr₂_ne_r₅
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  let c := genericSeparationParam f g
  obtain ⟨hc0, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
  have hroots_fg : puiseuxRoots (fun x y ↦ f x y * g x y) = {r₀, r₂, r₅} := by
    rw [puiseuxRoots_mul hf_mini hg_mini, hroots_f, hroots_g]; ext z; simp
  have hord_02 : puiseuxOrder (r₀ - r₂) = (2 : ℚ) := by
    rw [zero_sub, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
    exact puiseuxOrder_single 2 one_ne_zero
  have hord_20 : puiseuxOrder (r₂ - r₀) = (2 : ℚ) := by
    rw [sub_zero]; exact puiseuxOrder_single 2 one_ne_zero
  have hord_05 : puiseuxOrder (r₀ - r₅) = (2 : ℚ) := by
    rw [zero_sub, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def,
      puiseuxOrder_eq_coe_iff]
    refine ⟨by simp [r₅, r₂], fun q hq ↦ by
      simp [r₅, r₂, hq.ne', (hq.trans (by norm_num : (2 : ℚ) < 5)).ne']⟩
  have hord_50 : puiseuxOrder (r₅ - r₀) = (2 : ℚ) := by
    rw [sub_zero, puiseuxOrder_eq_coe_iff]
    refine ⟨by simp [r₅, r₂], fun q hq ↦ by
      simp [r₅, r₂, hq.ne', (hq.trans (by norm_num : (2 : ℚ) < 5)).ne']⟩
  have hord_25 : puiseuxOrder (r₂ - r₅) = (5 : ℚ) := by
    rw [show r₂ - r₅ = -TauCeti.puiseuxField.single ℂ 5 (ε : ℂ) by dsimp only [r₅]; ring,
      puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
    exact puiseuxOrder_single 5 (Complex.ofReal_ne_zero.mpr hε)
  have hord_52 : puiseuxOrder (r₅ - r₂) = (5 : ℚ) := by
    rw [show r₅ - r₂ = TauCeti.puiseuxField.single ℂ 5 (ε : ℂ) by dsimp only [r₅]; ring]
    exact puiseuxOrder_single 5 (Complex.ofReal_ne_zero.mpr hε)
  have htrunc_r0_2 : truncLt r₀ 2 = 0 := by ext q; simp [r₀, puiseuxCoeff_truncLt]
  have htrunc_r2_2 : truncLt r₂ 2 = 0 := by
    ext q; rw [puiseuxCoeff_truncLt, puiseuxCoeff_zero]
    by_cases hq : q < 2
    · simp [hq, r₂, hq.ne']
    · simp [hq]
  have htrunc_r5_2 : truncLt r₅ 2 = 0 := by
    ext q; rw [puiseuxCoeff_truncLt, puiseuxCoeff_zero]
    by_cases hq : q < 2
    · simp [hq, r₅, r₂, hq.ne', (hq.trans (by norm_num : (2 : ℚ) < 5)).ne']
    · simp [hq]
  have htrunc_r2_5 : truncLt r₂ 5 = r₂ := by
    ext q; rw [puiseuxCoeff_truncLt]
    by_cases hq : q < 5
    · simp [hq]
    · simp only [hq, ↓reduceIte, r₂, puiseuxCoeff_single]
      symm; rw [ite_eq_right_iff]; intro h2; subst h2; norm_num at hq
  have htrunc_r5_5 : truncLt r₅ 5 = r₂ := by
    ext q; rw [puiseuxCoeff_truncLt]
    by_cases hq : q < 5
    · simp [hq, r₅, r₂, hq.ne']
    · simp only [hq, ↓reduceIte, r₂, puiseuxCoeff_single]
      symm; rw [ite_eq_right_iff]; intro h2; subst h2; norm_num at hq
  have hc1 : (c : ℂ) ≠ 1 := by
    have h1 := hgen (by rw [hroots_fg]; simp) (by rw [hroots_fg]; simp) hr₀_ne_r₂
      hord_02 r₂ (Or.inl (by rw [hreal_f]; simp))
    simpa [htrunc_r0_2, r₂] using h1
  have hceps : (c : ℂ) ≠ (ε : ℂ) := by
    have h1 := hgen (by rw [hroots_fg]; simp) (by rw [hroots_fg]; simp) hr₂_ne_r₅
      hord_25 r₅ (Or.inr (Or.inl (by rw [hreal_g]; simp)))
    simpa [htrunc_r2_5, r₅] using h1
  let ψ₂ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ 2 (c : ℂ)
  let ψ₅ : PuiseuxSeries := r₂ + TauCeti.puiseuxField.single ℂ 5 (c : ℂ)
  have hψ₅_mem : ψ₅ ∈ realPairApproxFinset (puiseuxRoots fun x y ↦ f x y * g x y) c := by
    rw [realPairApproxFinset_def, Finset.mem_image, hroots_fg]
    refine ⟨(r₂, r₅), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩,
      hr₂_ne_r₅, fun q hq ↦ ?_⟩, ?_⟩
    · rw [hord_25, WithTop.coe_lt_coe] at hq
      simp only [r₂, puiseuxCoeff_single]; split_ifs <;> simp
    · simp [pairApprox_def, hord_25, rhoApprox_def, htrunc_r2_5, ψ₅]
  have hell_ψ₂ : arcSeparationExp ψ₂ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (realPuiseuxRoots f ∩ realPuiseuxRoots g) = 1 := by
    have ho0 : puiseuxOrder (ψ₂ - r₀) = (2 : ℚ) := by
      rw [sub_zero]; exact puiseuxOrder_single 2 (Complex.ofReal_ne_zero.mpr hc0)
    have ho2 : puiseuxOrder (ψ₂ - r₂) = (2 : ℚ) := by
      rw [puiseuxOrder_eq_coe_iff]
      refine ⟨by simp [ψ₂, r₂, sub_ne_zero.mpr hc1], fun q hq ↦ by simp [ψ₂, r₂, hq.ne']⟩
    have ho5 : puiseuxOrder (ψ₂ - r₅) = (2 : ℚ) := by
      rw [puiseuxOrder_eq_coe_iff]
      refine ⟨by simp [ψ₂, r₅, r₂, sub_ne_zero.mpr hc1], fun q hq ↦ by
        simp [ψ₂, r₅, r₂, hq.ne', (hq.trans (by norm_num : (2 : ℚ) < 5)).ne']⟩
    have hdf : orderDist ψ₂ (realPuiseuxRoots f) = ((2 : ℚ) : WithTop ℚ) := by
      rw [hreal_f, orderDist_of_nonempty (Finset.insert_nonempty _ _),
        Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
        ho0, ho2, max_self]
    have hdg : orderDist ψ₂ (realPuiseuxRoots g) = ((2 : ℚ) : WithTop ℚ) := by
      rw [hreal_g, orderDist_of_nonempty (Finset.insert_nonempty _ _),
        Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
        ho0, ho5, max_self]
    have hdh : orderDist ψ₂ (realPuiseuxRoots f ∩ realPuiseuxRoots g) = ((2 : ℚ) : WithTop ℚ) := by
      rw [hinter, orderDist_of_nonempty (Finset.singleton_nonempty _), Finset.sup'_singleton, ho0]
    rw [arcSeparationExp_eq_div hdf hdg hdh (by norm_num), min_self, div_self (by norm_num)]
  have hell_ψ₅ : arcSeparationExp ψ₅ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (realPuiseuxRoots f ∩ realPuiseuxRoots g) = 5 / 2 := by
    have ho0 : puiseuxOrder (ψ₅ - r₀) = (2 : ℚ) := by
      rw [sub_zero, puiseuxOrder_eq_coe_iff]
      refine ⟨by simp [ψ₅, r₂], fun q hq ↦ by
        simp [ψ₅, r₂, hq.ne', (hq.trans (by norm_num : (2 : ℚ) < 5)).ne']⟩
    have ho2 : puiseuxOrder (ψ₅ - r₂) = (5 : ℚ) := by
      rw [show ψ₅ - r₂ = TauCeti.puiseuxField.single ℂ 5 (c : ℂ) by dsimp only [ψ₅]; ring]
      exact puiseuxOrder_single 5 (Complex.ofReal_ne_zero.mpr hc0)
    have ho5 : puiseuxOrder (ψ₅ - r₅) = (5 : ℚ) := by
      rw [show ψ₅ - r₅ = TauCeti.puiseuxField.single ℂ 5 ((c : ℂ) - (ε : ℂ)) by
          ext q; simp [ψ₅, r₅, r₂]; split_ifs <;> ring]
      exact puiseuxOrder_single 5 (sub_ne_zero.mpr hceps)
    have hdf : orderDist ψ₅ (realPuiseuxRoots f) = ((5 : ℚ) : WithTop ℚ) := by
      rw [hreal_f, orderDist_of_nonempty (Finset.insert_nonempty _ _),
        Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, ho0, ho2]
      exact max_eq_right (WithTop.coe_le_coe.mpr (by norm_num))
    have hdg : orderDist ψ₅ (realPuiseuxRoots g) = ((5 : ℚ) : WithTop ℚ) := by
      rw [hreal_g, orderDist_of_nonempty (Finset.insert_nonempty _ _),
        Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, ho0, ho5]
      exact max_eq_right (WithTop.coe_le_coe.mpr (by norm_num))
    have hdh : orderDist ψ₅ (realPuiseuxRoots f ∩ realPuiseuxRoots g) = ((2 : ℚ) : WithTop ℚ) := by
      rw [hinter, orderDist_of_nonempty (Finset.singleton_nonempty _), Finset.sup'_singleton, ho0]
    rw [arcSeparationExp_eq_div hdf hdg hdh (by norm_num), min_self]
  refine ⟨hf_mini, hg_mini, ?_⟩
  rw [separationLojasiewiczPlus_def, separationExpPlus_def]
  change ((realPairApproxFinset (puiseuxRoots fun x y ↦ f x y * g x y) c).image
    fun γ ↦ arcSeparationExp γ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (realPuiseuxRoots f ∩ realPuiseuxRoots g)).fold max 1 id = 5 / 2
  refine fold_max_eq_of_le_of_mem (by norm_num) ?_
    (hell_ψ₅ ▸ Finset.mem_image_of_mem _ hψ₅_mem)
  intro q hq
  rw [Finset.mem_image] at hq
  obtain ⟨γ, hγ_mem, rfl⟩ := hq
  rw [realPairApproxFinset_def, Finset.mem_image, hroots_fg] at hγ_mem
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hγ_mem
  rw [Finset.mem_filter, Finset.mem_product] at hab
  rcases hab.1 with ⟨ha, hb⟩
  have hne : a ≠ b := hab.2.1
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [show pairApprox r₀ r₂ c = ψ₂ by
      simp [pairApprox_def, hord_02, rhoApprox_def, htrunc_r0_2, ψ₂], hell_ψ₂]; norm_num
  · rw [show pairApprox r₀ r₅ c = ψ₂ by
      simp [pairApprox_def, hord_05, rhoApprox_def, htrunc_r0_2, ψ₂], hell_ψ₂]; norm_num
  · rw [show pairApprox r₂ r₀ c = ψ₂ by
      simp [pairApprox_def, hord_20, rhoApprox_def, htrunc_r2_2, ψ₂], hell_ψ₂]; norm_num
  · exact absurd rfl hne
  · rw [show pairApprox r₂ r₅ c = ψ₅ by
      simp [pairApprox_def, hord_25, rhoApprox_def, htrunc_r2_5, ψ₅], hell_ψ₅]
  · rw [show pairApprox r₅ r₀ c = ψ₂ by
      simp [pairApprox_def, hord_50, rhoApprox_def, htrunc_r5_2, ψ₂], hell_ψ₂]; norm_num
  · rw [show pairApprox r₅ r₂ c = ψ₅ by
      simp [pairApprox_def, hord_52, rhoApprox_def, htrunc_r5_5, ψ₅], hell_ψ₅]
  · exact absurd rfl hne

/-- **Non-coprime tangent parabola separation exponent (Theorem 3.1)**:
for $f(x, y) = x(x - y^2)$ and $g(x, y) = x(x - y^2 - y^5)$ (sharing the non-isolated axis
$\{x = 0\}$), we have $\mathscr{L}_+(V_f, V_g) = \mathscr{L}_-(V_f, V_g) = 5/2$, hence
$\mathscr{L}(V_f, V_g) = 5/2$. -/
theorem example_noncoprime_tangent_separationExp :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * (x - y ^ 2)
    let g : ℝ → ℝ → ℝ := fun x y ↦ x * (x - y ^ 2 - y ^ 5)
    IsMiniRegularInX f 2 ∧ IsMiniRegularInX g 2 ∧ f 0 0 = 0 ∧ g 0 0 = 0 ∧
      separationLojasiewiczPlus f g = 5 / 2 ∧
      separationLojasiewiczMinus f g = 5 / 2 ∧
      separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = 5 / 2 := by
  intro f g
  obtain ⟨hf_mini, _, hL_plus⟩ := separationLojasiewiczPlus_tangent_quintic 1 one_ne_zero
  obtain ⟨_, hg_mini, _⟩ := separationLojasiewiczPlus_tangent_quintic 1 one_ne_zero
  obtain ⟨_, _, hL_neg⟩ :=
    separationLojasiewiczPlus_tangent_quintic (-1) (neg_ne_zero.mpr one_ne_zero)
  have hg_eq : g = fun x y ↦ x * (x - y ^ 2 - 1 * y ^ 5) := by ext x y; simp [g]
  change IsMiniRegularInX f 2 at hf_mini
  rw [← hg_eq] at hg_mini hL_plus
  have hrefl_f : reflectY f = f := by
    ext x y; rw [reflectY_apply]; dsimp only [f]; ring
  have hrefl_g : reflectY g = fun x y ↦ x * (x - y ^ 2 - (-1) * y ^ 5) := by
    ext x y; rw [reflectY_apply]; dsimp only [g]; ring
  have hL_minus : separationLojasiewiczMinus f g = 5 / 2 := by
    rw [separationLojasiewiczMinus_def, hrefl_f, hrefl_g]
    exact hL_neg
  have hexp : separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = 5 / 2 := by
    rw [separation_theorem hf_mini hg_mini (by simp [f]) (by simp [g]), hL_plus, hL_minus]
    norm_num
  exact ⟨hf_mini, hg_mini, by simp [f], by simp [g], hL_plus, hL_minus, hexp⟩

end Papers.arxiv_2603_15532
