module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Jialuo Wang, Zixiang Xu,
   "Improvement on the Erdős-Kleitman conjecture via the KKL theorem", arXiv:2603.18948v1,
   https://arxiv.org/abs/2603.18948v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18948.Basic
public import PaperLib.Analysis.BooleanFunction.InfluenceSq

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower Bound on $s$-Saturated Families via the Kahn–Kalai–Linial Theorem

Formalization of Section 3 (and Lemma 2.6) of Ge, Wang, and Xu (`arXiv:2603.18948v1`),
establishing an improved lower bound on the cardinality of $s$-saturated set families via the
Kahn–Kalai–Linial (KKL) influence theorem.

## Main declarations

- `Papers.arxiv_2603_18948.setFamilyBoolSign`: representation of $\mathcal{A} \subseteq 2^V$
  as a $\{\pm 1\}$-valued function $1 - 2\mathbf{1}_{\mathcal{A}}$ on $V \to \mathrm{Bool}$.
- `Papers.arxiv_2603_18948.coordInf_bool_eq_prob_flip`: coordinate influence formula
  $I_f(x_i) = \Pr[f(x) \ne f(x^{\oplus i})]$ for Boolean functions $f : (V \to \mathrm{Bool}) \to
  \mathrm{Bool}$.
- `Papers.arxiv_2603_18948.kkl_bool_setFamily_bound`,
  `Papers.arxiv_2603_18948.exists_coordInf_setFamily_ge_kkl`,
  `Papers.arxiv_2603_18948.kkl_bool_function_bound`: KKL squared-influence and max-influence
  lower bounds for set families $\mathcal{A} \subseteq 2^V$ with $|\mathcal{A}| \le 2^{|V| - 1}$
  and Boolean functions $f : (V \to \mathrm{Bool}) \to \mathrm{Bool}$ with
  $\Pr[f = \mathrm{true}] \le 1/2$, proved from
  `BooleanFunction.IsBoolValued.sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg` and
  `BooleanFunction.IsBoolValued.exists_coordInf_ge_kkl_of_cubeExpect_nonneg`.
- `Papers.arxiv_2603_18948.card_pair_liftSubtype_inter_eq_one_iff`,
  `Papers.arxiv_2603_18948.exists_coord_boundary_ge_kkl`,
  `Papers.arxiv_2603_18948.exists_coord_boundary_eq_one_ge_kkl`: KKL edge-boundary lower
  bounds for set families $\mathcal{A} \subseteq 2^V$ with $|\mathcal{A}| \le 2^{|V| - 1}$,
  proved from `Papers.arxiv_2603_18948.exists_coordInf_setFamily_ge_kkl` with exact constant
  $\frac{1}{2\sqrt{5}}$.
- `Papers.arxiv_2603_18948.exists_coord_sectionOut_le_kkl`: upper bound on the minimum lower
  section $\min_{x \in V} |\mathcal{A}(\overline{x})|$ for increasing families with
  $|\mathcal{A}| \le 2^{|V| - 1}$.
- `Papers.arxiv_2603_18948.iterDisjointOcc_sectionOut_subset_compls`: containment
  $\mathcal{F}(\overline{x})^{\Box (s - 1 - t)} \subseteq
  \overline{(\mathcal{F}(x) \Box \mathcal{F}(\overline{x})^{\Box t})^c}$ for $s \ge 2$.
- `Papers.arxiv_2603_18948.card_iterDisjointOcc_diversity_bound`: telescoping diversity
  inequality $(s - 1)|\mathcal{F}^{\Box (s - 1)}| \le
  (s - 2)|\mathcal{F}(\overline{x})^{\Box (s - 1)}| + 2^{|V| - 1}$ for $s \ge 2$.
- `Papers.arxiv_2603_18948.card_ge_via_kkl_of_section_const`,
  `Papers.arxiv_2603_18948.card_ge_via_kkl`: lower bound on $|\mathcal{F}|$ for $s$-saturated
  families ($2 \le s \le |V| + 1$) via the KKL theorem with exact constant $\frac{1}{2\sqrt{5}}$.
- `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_one_three`,
  `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_two_four`: explicit counterexamples at
  $n = 1, s = 3$ and $n = 2, s = 4$ ($s = 2^n = n + 2$) demonstrating the necessity of
  $s \le |V| + 1$ in `card_ge_via_kkl`.
- `Papers.arxiv_2603_18948.exists_via_kkl_witness`: non-vacuity witness on `Fin 5` with
  $s = 3$.

## Source correspondence

- `Improved_bound_on_s-saturated_families.tex`
  (`arXiv:2603.18948v1`):
  - Theorem 2.5 (`Improved_bound_on_s-saturated_families.tex:236-247`):
    `Papers.arxiv_2603_18948.coordInf_bool_eq_prob_flip`,
    `Papers.arxiv_2603_18948.kkl_bool_setFamily_bound`,
    `Papers.arxiv_2603_18948.exists_coordInf_setFamily_ge_kkl`, and
    `Papers.arxiv_2603_18948.kkl_bool_function_bound`.
  - Lemma 2.6 (`Improved_bound_on_s-saturated_families.tex:288-297`):
    `Papers.arxiv_2603_18948.card_pair_liftSubtype_inter_eq_one_iff`,
    `Papers.arxiv_2603_18948.exists_coord_boundary_ge_kkl`, and
    `Papers.arxiv_2603_18948.exists_coord_boundary_eq_one_ge_kkl` (proved from
    `Papers.arxiv_2603_18948.exists_coordInf_setFamily_ge_kkl` with exact constant
    $\frac{1}{2\sqrt{5}}$).
  - Equation (3) (`Improved_bound_on_s-saturated_families.tex:548`):
    `Papers.arxiv_2603_18948.exists_coord_sectionOut_le_kkl`.
  - Claim 3.1 (`Improved_bound_on_s-saturated_families.tex:329-336`):
    `Papers.arxiv_2603_18948.iterDisjointOcc_sectionOut_subset_compls`.
  - Claim 3.2 (`Improved_bound_on_s-saturated_families.tex:405-413`):
    `Papers.arxiv_2603_18948.card_iterDisjointOcc_diversity_bound`.
  - Theorem 1.2 (`Improved_bound_on_s-saturated_families.tex:151-160`):
    `Papers.arxiv_2603_18948.card_ge_via_kkl_of_section_const` and
    `Papers.arxiv_2603_18948.card_ge_via_kkl`.

## Formalization notes

- Theorem 1.2 (`Improved_bound_on_s-saturated_families.tex:151-160`) requires $s \le n + 1$
  (implicit in the standing regime $2 \le s \le n + 1$ of Section 4);
  `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_one_three` verifies that at
  $n = 1, s = 3$, $\mathcal{F} = \{\{0\}\}$ is $3$-saturated of size
  $1 < \frac{4}{3} = (1 - \frac{1}{3}) \cdot 2^1$, and
  `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_two_four` verifies that at
  $n = 2, s = 4$ ($s = 2^n = n + 2$), $\mathcal{F} = 2^{\mathrm{Fin}\,2} \setminus \{\emptyset\}$
  is $4$-saturated and strictly violates the `card_ge_via_kkl` bound.
-/

public section

namespace Papers.arxiv_2603_18948

open scoped FinsetFamily

/-! ### Boolean-Cube Indicator and KKL Boundary Inequality (Lemma 2.6) -/

section KKLSetFamily

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Signed Boolean indicator $1 - 2\mathbf{1}_{\mathcal{A}} : (V \to \mathrm{Bool}) \to
\{\pm 1\}$ of a set family $\mathcal{A} \subseteq 2^V$, taking value $-1$ on configurations whose
support lies in $\mathcal{A}$ and $+1$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def setFamilyBoolSign (𝒜 : Finset (Finset α)) (x : α → Bool) : ℝ :=
  if BooleanFunction.boolSupport x ∈ 𝒜 then -1 else 1

lemma setFamilyBoolSign_def (𝒜 : Finset (Finset α)) :
    setFamilyBoolSign 𝒜 = fun x ↦ if BooleanFunction.boolSupport x ∈ 𝒜 then -1 else 1 := by
  rfl

@[simp]
lemma setFamilyBoolSign_apply (𝒜 : Finset (Finset α)) (x : α → Bool) :
    setFamilyBoolSign 𝒜 x = if BooleanFunction.boolSupport x ∈ 𝒜 then -1 else 1 := by
  rfl

lemma isBoolValued_setFamilyBoolSign (𝒜 : Finset (Finset α)) :
    BooleanFunction.IsBoolValued (setFamilyBoolSign 𝒜) := by
  intro x
  rw [setFamilyBoolSign_apply]
  split_ifs <;> simp

lemma cubeExpect_setFamilyBoolSign (𝒜 : Finset (Finset α)) :
    BooleanFunction.cubeExpect (setFamilyBoolSign 𝒜) =
      1 - 2 * ((𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α) := by
  let e : (α → Bool) ≃ Finset α := (BooleanFunction.boolSupportOrderIso α).toEquiv
  have hsum : (∑ x : α → Bool, setFamilyBoolSign 𝒜 x) =
      (2 : ℝ) ^ Fintype.card α - 2 * (𝒜.card : ℝ) := by
    have hcomp : (∑ x : α → Bool, setFamilyBoolSign 𝒜 x) =
        ∑ S : Finset α, (if S ∈ 𝒜 then (-1 : ℝ) else 1) :=
      Finset.sum_equiv e (fun _ ↦ by simp) (fun x _ ↦ by
        rw [setFamilyBoolSign_apply]
        rfl)
    rw [hcomp, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hfilt1 : (Finset.univ.filter fun S : Finset α ↦ S ∈ 𝒜) = 𝒜 := by
      ext S; simp
    have hfilt2 : (Finset.univ.filter fun S : Finset α ↦ S ∉ 𝒜) = Finset.univ \ 𝒜 := by
      ext S; simp
    rw [hfilt1, hfilt2, Finset.card_sdiff_of_subset (Finset.subset_univ 𝒜), Finset.card_univ,
      Fintype.card_finset, Nat.cast_sub (by simpa using 𝒜.card_le_univ), Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  rw [BooleanFunction.cubeExpect_def]
  have hdiv : (∑ x : α → Bool, setFamilyBoolSign 𝒜 x) / (2 : ℝ) ^ Fintype.card α =
      ((2 : ℝ) ^ Fintype.card α - 2 * (𝒜.card : ℝ)) / (2 : ℝ) ^ Fintype.card α := by
    convert congrArg (· / (2 : ℝ) ^ Fintype.card α) hsum using 2
  convert hdiv.trans (by rw [sub_div, div_self (by positivity), mul_div_assoc])

lemma one_sub_cubeExpect_setFamilyBoolSign_div_two (𝒜 : Finset (Finset α)) :
    (1 - BooleanFunction.cubeExpect (setFamilyBoolSign 𝒜)) / 2 =
      (𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α := by
  rw [cubeExpect_setFamilyBoolSign]
  ring

lemma cubeExpect_setFamilyBoolSign_nonneg {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    0 ≤ BooleanFunction.cubeExpect (setFamilyBoolSign 𝒜) := by
  rw [cubeExpect_setFamilyBoolSign]
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h𝒜r : (𝒜.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α - 1) := by exact_mod_cast h𝒜
  have hp : 2 * ((𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α) ≤ 1 := by
    rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
    exact (div_le_one (by positivity)).mpr h𝒜r
  linarith

lemma two_mul_prob_le_cubeVar_setFamilyBoolSign {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    2 * ((𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α) ≤
      BooleanFunction.cubeVar (setFamilyBoolSign 𝒜) := by
  let p : ℝ := (𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α
  have hp0 : 0 ≤ p := by positivity
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hp_half : p ≤ 1 / 2 := by
    dsimp [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h𝒜r : (𝒜.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α - 1) := by exact_mod_cast h𝒜
    linarith
  have hvar : BooleanFunction.cubeVar (setFamilyBoolSign 𝒜) = 4 * p * (1 - p) := by
    rw [(isBoolValued_setFamilyBoolSign 𝒜).cubeVar_eq, cubeExpect_setFamilyBoolSign]
    dsimp [p]
    ring
  rw [hvar]
  nlinarith

/-- Equivalence splitting `α → Bool` at coordinate `i` into `(Finset {y // y ≠ i}) × Bool`. -/
private def boolCubeSplitEquiv (i : α) : (α → Bool) ≃ Finset {y : α // y ≠ i} × Bool where
  toFun x := ((BooleanFunction.boolSupport x).subtype (· ≠ i), x i)
  invFun p j := if h : j = i then p.2 else decide (⟨j, h⟩ ∈ p.1)
  left_inv x := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    rcases p with ⟨A, b⟩
    refine Prod.ext (Finset.ext fun y ↦ ?_) ?_
    · simp [y.2]
    · simp

private lemma boolSupport_boolCubeSplitEquiv_symm (i : α)
    (A : Finset {y : α // y ≠ i}) (b : Bool) :
    BooleanFunction.boolSupport ((boolCubeSplitEquiv i).symm (A, b)) =
      if b then insert i (liftSubtype i A) else liftSubtype i A := by
  ext j
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [boolCubeSplitEquiv]
  · cases b <;> simp [boolCubeSplitEquiv, mem_liftSubtype, hj]

private lemma boolSupport_flipCoord_boolCubeSplitEquiv_symm (i : α)
    (A : Finset {y : α // y ≠ i}) (b : Bool) :
    BooleanFunction.boolSupport
        (BooleanFunction.flipCoord i ((boolCubeSplitEquiv i).symm (A, b))) =
      if b then liftSubtype i A else insert i (liftSubtype i A) := by
  ext j
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [boolCubeSplitEquiv]
  · cases b <;> simp [boolCubeSplitEquiv, BooleanFunction.flipCoord_apply, mem_liftSubtype, hj]

/-- Coordinate influence of `setFamilyBoolSign 𝒜` equals the normalized boundary size
$|\{A \subseteq V \setminus \{i\} : |\{A, A \cup \{i\}\} \cap \mathcal{A}| = 1\}| / 2^{|V| - 1}$. -/
lemma coordInf_setFamilyBoolSign (𝒜 : Finset (Finset α)) (i : α) (hn : 1 ≤ Fintype.card α) :
    BooleanFunction.coordInf i (setFamilyBoolSign 𝒜) =
      (((Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
        (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card α - 1)) := by
  rw [(isBoolValued_setFamilyBoolSign 𝒜).coordInf_eq_prob_ne_flipCoord i]
  let P : Finset {y : α // y ≠ i} → Prop := fun A ↦ (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)
  have hbij : (Finset.univ.filter fun x : α → Bool ↦
      setFamilyBoolSign 𝒜 x ≠ setFamilyBoolSign 𝒜 (BooleanFunction.flipCoord i x)).card =
      2 * (Finset.univ.filter P).card := by
    have hcard_eq : (Finset.univ.filter fun x : α → Bool ↦
        setFamilyBoolSign 𝒜 x ≠ setFamilyBoolSign 𝒜 (BooleanFunction.flipCoord i x)).card =
        (Finset.univ.filter fun p : Finset {y : α // y ≠ i} × Bool ↦
          setFamilyBoolSign 𝒜 ((boolCubeSplitEquiv i).symm p) ≠
            setFamilyBoolSign 𝒜
              (BooleanFunction.flipCoord i ((boolCubeSplitEquiv i).symm p))).card := by
      refine Finset.card_bij (fun x _ ↦ boolCubeSplitEquiv i x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [Equiv.symm_apply_apply] using hx.2
      · intro x₁ _ x₂ _ hEq
        exact (boolCubeSplitEquiv i).injective hEq
      · intro p hp
        refine ⟨(boolCubeSplitEquiv i).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        exact (Finset.mem_filter.mp hp).2
    have hprod : (Finset.univ.filter fun p : Finset {y : α // y ≠ i} × Bool ↦
        setFamilyBoolSign 𝒜 ((boolCubeSplitEquiv i).symm p) ≠
          setFamilyBoolSign 𝒜
            (BooleanFunction.flipCoord i ((boolCubeSplitEquiv i).symm p))) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨A, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, P]
      simp only [setFamilyBoolSign_apply]
      rw [boolSupport_boolCubeSplitEquiv_symm, boolSupport_flipCoord_boolCubeSplitEquiv_symm,
        mem_sectionIn, mem_sectionOut]
      cases b <;> simp <;> split_ifs <;> simp_all <;> norm_num
    rw [hcard_eq, hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [hbij, Nat.cast_mul, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow, mul_div_mul_left _ _ (by norm_num)]

/-- **KKL Squared-Influence Bound for Set Families**: for any set family
$\mathcal{A} \subseteq 2^V$ ($|V| = n \ge 1$) with $|\mathcal{A}| \le 2^{n - 1}$,
$$\sum_{i \in V} \mathrm{Inf}_i(f_{\mathcal{A}})^2 \ge
  \frac{(|\mathcal{A}| / 2^n)^2 (\log n)^2}{5n}.$$ -/
theorem kkl_bool_setFamily_bound {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    (((𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α) ^ 2 * Real.log (Fintype.card α : ℝ) ^ 2) /
        (5 * (Fintype.card α : ℝ)) ≤
      ∑ i : α, BooleanFunction.coordInf i (setFamilyBoolSign 𝒜) ^ 2 := by
  have h := (isBoolValued_setFamilyBoolSign 𝒜).sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg
    (cubeExpect_setFamilyBoolSign_nonneg h𝒜 hn)
  dsimp only at h
  rwa [one_sub_cubeExpect_setFamilyBoolSign_div_two] at h

/-- **KKL Max-Influence Bound for Set Families**: for any set family
$\mathcal{A} \subseteq 2^V$ ($|V| = n \ge 1$) with $|\mathcal{A}| \le 2^{n - 1}$, there exists
$i \in V$ such that
$$\mathrm{Inf}_i(f_{\mathcal{A}}) \ge
  \frac{(|\mathcal{A}| / 2^n)\,\log n}{\sqrt{5}\,n}.$$ -/
theorem exists_coordInf_setFamily_ge_kkl {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    ∃ i : α,
      (((𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α) * Real.log (Fintype.card α : ℝ)) /
          (Real.sqrt 5 * (Fintype.card α : ℝ)) ≤
        BooleanFunction.coordInf i (setFamilyBoolSign 𝒜) := by
  have h := (isBoolValued_setFamilyBoolSign 𝒜).exists_coordInf_ge_kkl_of_cubeExpect_nonneg
    hn (cubeExpect_setFamilyBoolSign_nonneg h𝒜 hn)
  dsimp only at h
  rwa [one_sub_cubeExpect_setFamilyBoolSign_div_two] at h

/-- For any Boolean function $f : (V \to \mathrm{Bool}) \to \mathrm{Bool}$ with signed
representation $g(x) = (-1)^{f(x)}$, the coordinate influence $\mathrm{Inf}_i(g)$ equals
$I_f(x_i) = \Pr[f(x) \ne f(x^{\oplus i})]$. -/
lemma coordInf_bool_eq_prob_flip (f : (α → Bool) → Bool) (i : α) :
    let g : (α → Bool) → ℝ := fun x ↦ if f x then -1 else 1
    BooleanFunction.coordInf i g =
      ((Finset.univ.filter fun x : α → Bool ↦
        f x ≠ f (BooleanFunction.flipCoord i x)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card α := by
  intro g
  have hg : BooleanFunction.IsBoolValued g := fun x ↦ by
    dsimp [g]
    split_ifs <;> simp
  rw [hg.coordInf_eq_prob_ne_flipCoord i]
  have hfilt : (Finset.univ.filter fun x : α → Bool ↦
      g x ≠ g (BooleanFunction.flipCoord i x)) =
      (Finset.univ.filter fun x : α → Bool ↦
        f x ≠ f (BooleanFunction.flipCoord i x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    cases f x <;> cases f (BooleanFunction.flipCoord i x) <;> norm_num
  rw [hfilt]

/-- **KKL Theorem for Boolean Functions**: for any Boolean function
$f : (V \to \mathrm{Bool}) \to \mathrm{Bool}$ with $p = \Pr[f = \mathrm{true}] \le 1/2$ and
signed representation $g(x) = (-1)^{f(x)}$,
$$\sum_{i \in V} \mathrm{Inf}_i(g)^2 \ge \frac{p^2 (\log n)^2}{5n},$$
and if $n = |V| \ge 1$, there exists $i \in V$ with
$$\mathrm{Inf}_i(g) \ge \frac{p \log n}{\sqrt{5}\,n}.$$ -/
theorem kkl_bool_function_bound (f : (α → Bool) → Bool)
    (hp : ((Finset.univ.filter fun x : α → Bool ↦ f x = true).card : ℝ) /
        (2 : ℝ) ^ Fintype.card α ≤ 1 / 2) :
    let p : ℝ := ((Finset.univ.filter fun x : α → Bool ↦ f x = true).card : ℝ) /
      (2 : ℝ) ^ Fintype.card α
    let g : (α → Bool) → ℝ := fun x ↦ if f x then -1 else 1
    (p ^ 2 * Real.log (Fintype.card α : ℝ) ^ 2) / (5 * (Fintype.card α : ℝ)) ≤
        ∑ i : α, BooleanFunction.coordInf i g ^ 2 ∧
      (1 ≤ Fintype.card α →
        ∃ i : α, (p * Real.log (Fintype.card α : ℝ)) / (Real.sqrt 5 * (Fintype.card α : ℝ)) ≤
          BooleanFunction.coordInf i g) := by
  intro p g
  have hg_bool : BooleanFunction.IsBoolValued g := by
    intro x
    dsimp [g]
    split_ifs <;> simp
  have hexp : BooleanFunction.cubeExpect g = 1 - 2 * p := by
    have hsum : (∑ x : α → Bool, g x) =
        (2 : ℝ) ^ Fintype.card α -
          2 * ((Finset.univ.filter fun x : α → Bool ↦ f x = true).card : ℝ) := by
      simp only [g, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun x : α → Bool ↦ ¬f x = true) =
          Finset.univ \ (Finset.univ.filter fun x : α → Bool ↦ f x = true) := by
        ext x; simp
      have hle : (Finset.univ.filter fun x : α → Bool ↦ f x = true).card ≤ 2 ^ Fintype.card α := by
        simpa [Fintype.card_fun, Fintype.card_bool] using
          (Finset.univ.filter fun x : α → Bool ↦ f x = true).card_le_univ
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [BooleanFunction.cubeExpect_def]
    have hdiv : (∑ x : α → Bool, g x) / (2 : ℝ) ^ Fintype.card α =
        ((2 : ℝ) ^ Fintype.card α -
          2 * ((Finset.univ.filter fun x : α → Bool ↦ f x = true).card : ℝ)) /
          (2 : ℝ) ^ Fintype.card α := by
      convert congrArg (· / (2 : ℝ) ^ Fintype.card α) hsum using 2
    convert hdiv.trans (by rw [sub_div, div_self (by positivity), mul_div_assoc])
  have hexp_nn : 0 ≤ BooleanFunction.cubeExpect g := by
    rw [hexp]
    dsimp [p] at hp ⊢
    linarith
  have hhalf : (1 - BooleanFunction.cubeExpect g) / 2 = p := by
    rw [hexp]
    ring
  refine ⟨?_, fun hn ↦ ?_⟩
  · have h1 := hg_bool.sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg hexp_nn
    dsimp only at h1
    rwa [hhalf] at h1
  · have h2 := hg_bool.exists_coordInf_ge_kkl_of_cubeExpect_nonneg hn hexp_nn
    dsimp only at h2
    rwa [hhalf] at h2

omit [Fintype α] in
/-- A subset $A \subseteq V \setminus \{i\}$ lies on the $i$-edge boundary of $\mathcal{A}$,
i.e. $|\{A, A \cup \{i\}\} \cap \mathcal{A}| = 1$, if and only if
$A \in \mathcal{A}(i) \iff A \notin \mathcal{A}(\overline{i})$. -/
lemma card_pair_liftSubtype_inter_eq_one_iff (𝒜 : Finset (Finset α)) (i : α)
    (A : Finset {y : α // y ≠ i}) :
    ({liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜).card = 1 ↔
      ((A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)) := by
  have hne : liftSubtype i A ≠ insert i (liftSubtype i A) := by
    intro h
    have hi : i ∈ liftSubtype i A := h ▸ Finset.mem_insert_self i _
    exact notMem_liftSubtype i A hi
  rw [mem_sectionIn, mem_sectionOut]
  by_cases hA : liftSubtype i A ∈ 𝒜 <;> by_cases hAi : insert i (liftSubtype i A) ∈ 𝒜
  · have hinter : {liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜 =
        {liftSubtype i A, insert i (liftSubtype i A)} := by
      ext X
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [hinter, Finset.card_pair hne]
    simp [hA, hAi]
  · have hinter : {liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜 = {liftSubtype i A} := by
      ext X
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hinter, Finset.card_singleton]
    simp [hA, hAi]
  · have hinter : {liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜 =
        {insert i (liftSubtype i A)} := by
      ext X
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hinter, Finset.card_singleton]
    simp [hA, hAi]
  · have hinter : {liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜 = ∅ := by
      ext X
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hinter, Finset.card_empty]
    simp [hA, hAi]

/-- **KKL Set-Family Edge-Boundary Inequality**: for any set family
$\mathcal{A} \subseteq 2^V$ ($|V| = n \ge 1$) with $|\mathcal{A}| \le 2^{n - 1}$, there exists
$i \in V$ such that
$$|\{A \subseteq V \setminus \{i\} : |\{A, A \cup \{i\}\} \cap \mathcal{A}| = 1\}|
  \ge \frac{\log n}{2\sqrt{5}\,n}\,|\mathcal{A}|.$$ -/
theorem exists_coord_boundary_ge_kkl {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    ∃ i : α,
      (Real.log (Fintype.card α : ℝ) / (2 * Real.sqrt 5 * (Fintype.card α : ℝ))) *
        (𝒜.card : ℝ) ≤
        ((Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
          (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)).card : ℝ) := by
  obtain ⟨i, hi⟩ := exists_coordInf_setFamily_ge_kkl h𝒜 hn
  rw [coordInf_setFamilyBoolSign 𝒜 i hn] at hi
  refine ⟨i, ?_⟩
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hstep : ((Real.log (Fintype.card α : ℝ) /
      (2 * Real.sqrt 5 * (Fintype.card α : ℝ))) * (𝒜.card : ℝ)) /
      (2 : ℝ) ^ (Fintype.card α - 1) ≤
      ((Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
        (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card α - 1) := by
    refine le_trans (le_of_eq ?_) hi
    rw [hpow]
    ring
  exact (div_le_div_iff_of_pos_right (by positivity)).mp hstep

/-- **KKL Set-Family Edge-Boundary Inequality (Pair Form)**: for any set
family $\mathcal{A} \subseteq 2^V$ ($|V| = n \ge 1$) with $|\mathcal{A}| \le 2^{n - 1}$, there
exists $i \in V$ such that
$$|\{A \subseteq V \setminus \{i\} : |\{A, A \cup \{i\}\} \cap \mathcal{A}| = 1\}|
  \ge \frac{\log n}{2\sqrt{5}\,n}\,|\mathcal{A}|.$$ -/
theorem exists_coord_boundary_eq_one_ge_kkl {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    ∃ i : α,
      (Real.log (Fintype.card α : ℝ) / (2 * Real.sqrt 5 * (Fintype.card α : ℝ))) *
        (𝒜.card : ℝ) ≤
        ((Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
          ({liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜).card = 1).card : ℝ) := by
  obtain ⟨i, hi⟩ := exists_coord_boundary_ge_kkl h𝒜 hn
  refine ⟨i, ?_⟩
  have hfilt : (Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
      ({liftSubtype i A, insert i (liftSubtype i A)} ∩ 𝒜).card = 1) =
      (Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
        (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact card_pair_liftSubtype_inter_eq_one_iff 𝒜 i A
  rwa [hfilt]

/-- **KKL Upper Bound on Minimum Lower Section** (Equation (3),
`Improved_bound_on_s-saturated_families.tex:548`): for any increasing family
$\mathcal{A} \subseteq 2^V$ ($|V| = n \ge 1$) with $|\mathcal{A}| \le 2^{n - 1}$, there exists
$i \in V$ such that
$2\,|\mathcal{A}(\overline{i})| \le
  \bigl(1 - \frac{\log n}{2\sqrt{5}\,n}\bigr)\,|\mathcal{A}|$. -/
theorem exists_coord_sectionOut_le_kkl {𝒜 : Finset (Finset α)}
    (hinc : IsUpperSet (𝒜 : Set (Finset α)))
    (h𝒜 : 𝒜.card ≤ 2 ^ (Fintype.card α - 1)) (hn : 1 ≤ Fintype.card α) :
    ∃ i : α,
      2 * ((sectionOut i 𝒜).card : ℝ) ≤
        (1 - Real.log (Fintype.card α : ℝ) / (2 * Real.sqrt 5 * (Fintype.card α : ℝ))) *
          (𝒜.card : ℝ) := by
  obtain ⟨i, hi⟩ := exists_coord_boundary_ge_kkl h𝒜 hn
  refine ⟨i, ?_⟩
  have hsub := sectionOut_subset_sectionIn_of_isUpperSet (x := i) hinc
  have hfilt_eq : (Finset.univ.filter fun A : Finset {y : α // y ≠ i} ↦
      (A ∈ sectionIn i 𝒜) ↔ (A ∉ sectionOut i 𝒜)) =
      sectionIn i 𝒜 \ sectionOut i 𝒜 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · intro hiff
      by_cases hout : A ∈ sectionOut i 𝒜
      · exact absurd (hiff.mp (hsub hout)) (not_not.mpr hout)
      · exact ⟨hiff.mpr hout, hout⟩
    · rintro ⟨hin, hout⟩
      exact ⟨fun _ ↦ hout, fun _ ↦ hin⟩
  rw [hfilt_eq, Finset.card_sdiff_of_subset hsub] at hi
  have hsplit := card_eq_card_sectionIn_add_card_sectionOut i 𝒜
  have hle : (sectionOut i 𝒜).card ≤ (sectionIn i 𝒜).card := Finset.card_le_card hsub
  have hdiff : (((sectionIn i 𝒜).card - (sectionOut i 𝒜).card : ℕ) : ℝ) =
      (𝒜.card : ℝ) - 2 * ((sectionOut i 𝒜).card : ℝ) := by
    rw [Nat.cast_sub hle, hsplit]
    push_cast
    ring
  rw [hdiff] at hi
  linarith

end KKLSetFamily

/-! ### Section Containment and Telescoping Diversity Bound (Section 3) -/

section Section3

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Claim 3.1**: for every $s$-saturated family
$\mathcal{F} \subseteq 2^V$ ($s \ge 2$), $x \in V$, and $0 \le t \le s - 1$,
$$\mathcal{F}(\overline{x})^{\Box (s - 1 - t)} \subseteq
  \overline{\bigl(\mathcal{F}(x) \Box \mathcal{F}(\overline{x})^{\Box t}\bigr)^c}.$$ -/
theorem iterDisjointOcc_sectionOut_subset_compls {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) (x : α) {t : ℕ} (ht : t ≤ s - 1) :
    iterDisjointOcc (sectionOut x ℱ) (s - 1 - t) ⊆
      (Finset.univ \ (sectionIn x ℱ ○ iterDisjointOcc (sectionOut x ℱ) t))ᶜˢ := by
  intro B hB
  simp only [compls_sdiff_univ, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compls]
  intro hBc
  obtain ⟨C₀, hC₀, D, hD, hdisjCD, hUCD⟩ := Finset.mem_disjSups.mp hBc
  have hF₀ : insert x (liftSubtype x C₀) ∈ ℱ := mem_sectionIn.mp hC₀
  have hcomp_eq : (liftSubtype x B)ᶜ = insert x (liftSubtype x C₀) ∪ liftSubtype x D := by
    rw [compl_liftSubtype, ← hUCD, liftSubtype_union, Finset.insert_union]
  have hdisj_F₀D : Disjoint (insert x (liftSubtype x C₀)) (liftSubtype x D) :=
    Finset.disjoint_insert_left.mpr
      ⟨notMem_liftSubtype x D, liftSubtype_disjoint_iff.mpr hdisjCD⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.sub_zero] at hB
    rw [← sectionOut_iterDisjointOcc, mem_sectionOut,
      mem_iterDisjointOcc_iff (by omega : 1 ≤ s - 1)] at hB
    obtain ⟨f, hf, hfdisj, hfunion⟩ := hB
    let F₀ : Finset α := insert x (liftSubtype x C₀)
    have hF₀_sub : F₀ ⊆ (liftSubtype x B)ᶜ := hcomp_eq ▸ Finset.subset_union_left
    have hF₀_disj : ∀ i : Fin (s - 1), Disjoint F₀ (f i) := fun i ↦
      Disjoint.mono hF₀_sub (hfunion ▸ Finset.subset_biUnion_of_mem f (Finset.mem_univ i))
        disjoint_compl_left
    let g₀ : Fin ((s - 1) + 1) → Finset α := Fin.cons F₀ f
    have hcons_mem : ∀ k : Fin ((s - 1) + 1), g₀ k ∈ ℱ :=
      Fin.cases (by simpa [g₀] using hF₀) (fun j ↦ by simpa [g₀] using hf j)
    have hcons_disj : Pairwise (Function.onFun Disjoint g₀) := by
      intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro h
        exact (h rfl).elim
      · intro j' _
        simpa [Function.onFun, g₀] using hF₀_disj j'
      · intro i' _
        simpa [Function.onFun, g₀] using (hF₀_disj i').symm
      · intro i' j' h
        simp only [Function.onFun, g₀, Fin.cons_succ]
        exact hfdisj (fun heq ↦ h (congrArg Fin.succ heq))
    have hs_eq : s = (s - 1) + 1 := by omega
    refine (isMatchingSaturated_iff_no_disjointTuple.mp hℱ).1
      ⟨fun i ↦ g₀ (Fin.cast hs_eq i), fun i ↦ hcons_mem _, fun i j hij ↦
        hcons_disj (fun h ↦ hij (Fin.cast_injective hs_eq h))⟩
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hD_lift : liftSubtype x D ∈ iterDisjointOcc ℱ t := by
      rw [← mem_sectionOut, sectionOut_iterDisjointOcc]
      exact hD
    have hU_mem : (liftSubtype x B)ᶜ ∈ iterDisjointOcc ℱ (t + 1) := by
      rw [hcomp_eq, iterDisjointOcc_succ_of_isUpperSet (hℱ.isUpperSet hs) t]
      exact Finset.mem_disjSups.mpr ⟨liftSubtype x D, hD_lift, insert x (liftSubtype x C₀), hF₀,
        hdisj_F₀D.symm, Finset.union_comm _ _⟩
    by_cases htop : t = s - 1
    · subst htop
      rw [show s - 1 + 1 = s by omega, mem_iterDisjointOcc_iff (by omega : 1 ≤ s)] at hU_mem
      obtain ⟨f, hf, hfdisj, _⟩ := hU_mem
      exact (isMatchingSaturated_iff_no_disjointTuple.mp hℱ).1 ⟨f, hf, hfdisj⟩
    · have hst1 : 1 ≤ s - 1 - t := by omega
      have hB_lift : liftSubtype x B ∈ iterDisjointOcc ℱ (s - 1 - t) := by
        rw [← mem_sectionOut, sectionOut_iterDisjointOcc]
        exact hB
      have huniv_mem : (Finset.univ : Finset α) ∈ iterDisjointOcc ℱ s := by
        have hsum_eq : (s - 1 - t) + (t + 1) = s := by omega
        rw [← hsum_eq, ← disjSups_iterDisjointOcc_of_isUpperSet (hℱ.isUpperSet hs)]
        exact Finset.mem_disjSups.mpr ⟨liftSubtype x B, hB_lift, (liftSubtype x B)ᶜ, hU_mem,
          disjoint_compl_right, Finset.union_compl _⟩
      rw [mem_iterDisjointOcc_iff (by omega : 1 ≤ s)] at huniv_mem
      obtain ⟨f, hf, hfdisj, _⟩ := huniv_mem
      exact (isMatchingSaturated_iff_no_disjointTuple.mp hℱ).1 ⟨f, hf, hfdisj⟩

/-- **Claim 3.2**: for every $s$-saturated family
$\mathcal{F} \subseteq 2^V$ ($s \ge 2$) and every $x \in V$,
$$(s - 1)\,|\mathcal{F}^{\Box (s - 1)}| \le
  (s - 2)\,|\mathcal{F}(\overline{x})^{\Box (s - 1)}| + 2^{|V| - 1}.$$ -/
theorem card_iterDisjointOcc_diversity_bound {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (x : α) :
    (s - 1) * (iterDisjointOcc ℱ (s - 1)).card ≤
      (s - 2) * (iterDisjointOcc (sectionOut x ℱ) (s - 1)).card +
        2 ^ (Fintype.card α - 1) := by
  have hinc := hℱ.isUpperSet hs
  have hincIn := isUpperSet_sectionIn (x := x) hinc
  have hincOut := isUpperSet_sectionOut (x := x) hinc
  have hsplit : (iterDisjointOcc ℱ (s - 1)).card =
      (iterDisjointOcc (sectionOut x ℱ) (s - 1)).card +
        (sectionIn x ℱ ○ iterDisjointOcc (sectionOut x ℱ) (s - 2)).card := by
    have hs1 : s - 1 = (s - 2) + 1 := by omega
    rw [card_eq_card_sectionIn_add_card_sectionOut x (iterDisjointOcc ℱ (s - 1)),
      sectionOut_iterDisjointOcc, add_comm]
    congr 1
    rw [hs1, sectionIn_iterDisjointOcc_succ hinc (s - 2)]
  have hstep : ∀ t ∈ Finset.range (s - 1),
      (iterDisjointOcc ℱ (s - 1)).card +
        (iterDisjointOcc (sectionOut x ℱ) (s - 1 - t)).card ≤
      (iterDisjointOcc (sectionOut x ℱ) (s - 1)).card +
        (iterDisjointOcc (sectionOut x ℱ) (s - 2 - t)).card := by
    intro t ht
    have ht_lt : t < s - 1 := Finset.mem_range.mp ht
    let 𝒜t := sectionIn x ℱ ○ iterDisjointOcc (sectionOut x ℱ) t
    let ℬt := iterDisjointOcc (sectionOut x ℱ) (s - 2 - t)
    have hassoc : sectionIn x ℱ ○ iterDisjointOcc (sectionOut x ℱ) (s - 2) = 𝒜t ○ ℬt := by
      dsimp [𝒜t, ℬt]
      rw [Finset.disjSups_assoc, disjSups_iterDisjointOcc_of_isUpperSet hincOut]
      congr 2
      omega
    have h𝒜t_inc : IsUpperSet (𝒜t : Set (Finset {y : α // y ≠ x})) :=
      isUpperSet_disjSups hincIn
    have hℬt_inc : IsUpperSet (ℬt : Set (Finset {y : α // y ≠ x})) :=
      isUpperSet_iterDisjointOcc hincOut (s - 2 - t)
    have hbk := card_disjSups_le_card_compls_inter h𝒜t_inc hℬt_inc
    have hcomp := card_compls_inter_add 𝒜t ℬt
    have hsub1 : iterDisjointOcc (sectionOut x ℱ) (s - 1 - t) ⊆ (Finset.univ \ 𝒜t)ᶜˢ :=
      iterDisjointOcc_sectionOut_subset_compls hℱ hs x (by omega)
    have hsub2 : iterDisjointOcc (sectionOut x ℱ) (s - 1 - t) ⊆ ℬt :=
      iterDisjointOcc_subset_of_isUpperSet hincOut (by omega)
    have hinter_le : (iterDisjointOcc (sectionOut x ℱ) (s - 1 - t)).card ≤
        ((Finset.univ \ 𝒜t)ᶜˢ ∩ ℬt).card :=
      Finset.card_le_card (Finset.subset_inter hsub1 hsub2)
    have hcard_assoc := congrArg Finset.card hassoc
    dsimp [𝒜t, ℬt] at hcard_assoc hbk hcomp hinter_le
    omega
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, smul_eq_mul, smul_eq_mul] at hsum
  let f : ℕ → ℕ := fun k ↦ (iterDisjointOcc (sectionOut x ℱ) k).card
  have hsum1 : ∑ t ∈ Finset.range (s - 1), f (s - 2 - t) = ∑ j ∈ Finset.range (s - 1), f j := by
    refine Finset.sum_bij (fun t _ ↦ s - 2 - t)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ by
        have := Finset.mem_range.mp ht₁
        have := Finset.mem_range.mp ht₂
        omega)
      (fun j hj ↦ ⟨s - 2 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ ↦ rfl)
  have hsum2 : ∑ t ∈ Finset.range (s - 1), f (s - 1 - t) =
      ∑ j ∈ Finset.range (s - 1), f (j + 1) := by
    refine Finset.sum_bij (fun t _ ↦ s - 2 - t)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ by
        have := Finset.mem_range.mp ht₁
        have := Finset.mem_range.mp ht₂
        omega)
      (fun j hj ↦ ⟨s - 2 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun t ht ↦ by have := Finset.mem_range.mp ht; congr 1; omega)
  change (s - 1) * (iterDisjointOcc ℱ (s - 1)).card + ∑ t ∈ Finset.range (s - 1), f (s - 1 - t) ≤
    (s - 1) * f (s - 1) + ∑ t ∈ Finset.range (s - 1), f (s - 2 - t) at hsum
  rw [hsum1, hsum2] at hsum
  have htel : ∑ j ∈ Finset.range (s - 1), f (j + 1) + f 0 =
      ∑ j ∈ Finset.range (s - 1), f j + f (s - 1) := by
    have h0 := Finset.sum_range_succ' f (s - 1)
    have h1 := Finset.sum_range_succ f (s - 1)
    omega
  have hf0 : f 0 = 2 ^ (Fintype.card α - 1) := by
    simp [f, Fintype.card_finset, Fintype.card_subtype_compl]
  have hmul_s : (s - 1) * f (s - 1) = (s - 2) * f (s - 1) + f (s - 1) := by
    cases s with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m => simp [Nat.add_mul]
  change (s - 1) * (iterDisjointOcc ℱ (s - 1)).card ≤
    (s - 2) * f (s - 1) + 2 ^ (Fintype.card α - 1)
  omega

/-- **Theorem 1.2 (Parametric KKL Form)**: given any constant $c \ge 0$
such that every increasing family $\mathcal{A} \subseteq 2^V$ with $|\mathcal{A}| \le 2^{|V| - 1}$
admits a coordinate $x \in V$ satisfying
$2\,|\mathcal{A}(\overline{x})| \le
  \bigl(1 - c \frac{\log |V|}{|V|}\bigr)\,|\mathcal{A}|$,
every $s$-saturated family $\mathcal{F} \subseteq 2^V$ ($2 \le s \le |V| + 1$, $|V| \ge 1$)
satisfies
$$|\mathcal{F}| \ge
  \left(1 - \frac{1}{s + (s - 2)\,c\,\frac{\log |V|}{|V|}}\right) \cdot 2^{|V|}.$$ -/
theorem card_ge_via_kkl_of_section_const {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (hsn : s ≤ Fintype.card α + 1)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hsec : ∀ 𝒜 : Finset (Finset α), IsUpperSet (𝒜 : Set (Finset α)) →
      𝒜.card ≤ 2 ^ (Fintype.card α - 1) →
      ∃ x : α, 2 * ((sectionOut x 𝒜).card : ℝ) ≤
        (1 - c * (Real.log (Fintype.card α : ℝ) / (Fintype.card α : ℝ))) * (𝒜.card : ℝ)) :
    (1 - 1 / ((s : ℝ) + ((s : ℝ) - 2) *
      (c * (Real.log (Fintype.card α : ℝ) / (Fintype.card α : ℝ))))) *
      (2 : ℝ) ^ Fintype.card α ≤ (ℱ.card : ℝ) := by
  have hn : 1 ≤ Fintype.card α := by omega
  let n : ℕ := Fintype.card α
  let 𝒢 : Finset (Finset α) := iterDisjointOcc ℱ (s - 1)
  have h𝒢_inc : IsUpperSet (𝒢 : Set (Finset α)) :=
    isUpperSet_iterDisjointOcc (hℱ.isUpperSet hs) (s - 1)
  have h𝒢_le : 𝒢.card ≤ 2 ^ (n - 1) := hℱ.card_iterDisjointOcc_le hs hn
  obtain ⟨x, hx⟩ := hsec 𝒢 h𝒢_inc h𝒢_le
  have hdiv : (((s - 1) * 𝒢.card : ℕ) : ℝ) ≤
      (((s - 2) * (sectionOut x 𝒢).card + 2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa only [𝒢, sectionOut_iterDisjointOcc] using
        card_iterDisjointOcc_diversity_bound hℱ hs x)
  push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 ≤ s)] at hdiv
  let L : ℝ := c * (Real.log (n : ℝ) / (n : ℝ))
  have hL_nn : 0 ≤ L := by
    dsimp [L, n]
    rcases eq_or_lt_of_le hn with hn1 | hn2
    · rw [← hn1, Nat.cast_one, Real.log_one, zero_div, mul_zero]
    · have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hn2
      exact mul_nonneg hc0 (div_nonneg (Real.log_pos h1).le (by positivity))
  have hs2 : (0 : ℝ) ≤ (s : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => dsimp [n]; rw [← Nat.sub_add_cancel hn, pow_succ']
  have hcomb : ((s : ℝ) + ((s : ℝ) - 2) * L) * (𝒢.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hmul : ((s : ℝ) - 2) * (2 * ((sectionOut x 𝒢).card : ℝ)) ≤
        ((s : ℝ) - 2) * ((1 - L) * (𝒢.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hx hs2
    nlinarith
  have hden_pos : 0 < (s : ℝ) + ((s : ℝ) - 2) * L := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    nlinarith
  have h𝒢_upper : (𝒢.card : ℝ) ≤ (2 : ℝ) ^ n / ((s : ℝ) + ((s : ℝ) - 2) * L) :=
    (le_div_iff₀ hden_pos).mpr (by linarith [mul_comm ((s : ℝ) + ((s : ℝ) - 2) * L) (𝒢.card : ℝ)])
  have hF_add_𝒢 : (ℱ.card : ℝ) + (𝒢.card : ℝ) = (2 : ℝ) ^ n := by
    have hnat : ℱ.card + 𝒢.card = 2 ^ n := by
      dsimp [𝒢, n]
      rw [← hℱ.compls_compl_eq hs hsn, Finset.card_compls, Finset.card_compl,
        Fintype.card_finset, add_comm, Nat.sub_add_cancel (by simpa using ℱ.card_le_univ)]
    exact_mod_cast hnat
  have hgoal : (1 - 1 / ((s : ℝ) + ((s : ℝ) - 2) * L)) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ n - (2 : ℝ) ^ n / ((s : ℝ) + ((s : ℝ) - 2) * L) := by ring
  rw [hgoal]
  linarith

/-- **Theorem 1.2**: for every $s$-saturated set family
$\mathcal{F} \subseteq 2^V$ ($2 \le s \le |V| + 1$, $|V| = n$),
$$|\mathcal{F}| \ge
  \left(1 - \frac{1}{s + (s - 2)\,\frac{\log n}{2\sqrt{5}\,n}}\right) \cdot 2^n.$$ -/
theorem card_ge_via_kkl {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (hsn : s ≤ Fintype.card α + 1) :
    (1 - 1 / ((s : ℝ) + ((s : ℝ) - 2) *
      (Real.log (Fintype.card α : ℝ) / (2 * Real.sqrt 5 * (Fintype.card α : ℝ))))) *
      (2 : ℝ) ^ Fintype.card α ≤ (ℱ.card : ℝ) := by
  have hn : 1 ≤ Fintype.card α := by omega
  have h1 := card_ge_via_kkl_of_section_const hℱ hs hsn
    (c := 1 / (2 * Real.sqrt 5)) (by positivity) (fun 𝒜 hinc h𝒜 ↦ by
      obtain ⟨x, hx⟩ := exists_coord_sectionOut_le_kkl hinc h𝒜 hn
      refine ⟨x, ?_⟩
      convert hx using 3
      ring)
  convert h1 using 4
  ring

end Section3

/-- Explicit small counterexample at $n = 1, s = 3$ ($s = n + 2$) showing that the KKL lower
bound (`card_ge_via_kkl`) requires $s \le |V| + 1$: on `Fin 1`, the $3$-saturated family
$\mathcal{F} = \{\{0\}\}$ has cardinality $1 < \frac{4}{3} =
\bigl(1 - \frac{1}{3 + (3 - 2)\frac{\log 1}{2\sqrt{5}\cdot 1}}\bigr)\cdot 2^1$. -/
theorem counterexample_via_kkl_fin_one_three :
    let ℱ : Finset (Finset (Fin 1)) := Finset.univ.erase ∅
    IsMatchingSaturated 3 ℱ ∧
      (ℱ.card : ℝ) <
        (1 - 1 / ((3 : ℝ) + ((3 : ℝ) - 2) *
          (Real.log (Fintype.card (Fin 1) : ℝ) /
            (2 * Real.sqrt 5 * (Fintype.card (Fin 1) : ℝ))))) *
          (2 : ℝ) ^ Fintype.card (Fin 1) := by
  intro ℱ
  have hcard : ℱ.card = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [isMatchingSaturated_iff]
    refine ⟨Finset.notMem_erase ∅ _, ?_, ?_⟩
    · obtain ⟨ℳ, hℳmatch, hℳcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum ℱ
      have hle : ℳ.card ≤ ℱ.card :=
        Finset.card_le_card (Finset.isSetMatching_iff.mp hℳmatch).1
      omega
    · intro A hAne hAnot
      exact absurd (Finset.mem_erase.mpr ⟨hAne, Finset.mem_univ A⟩) hAnot
  · rw [hcard, Fintype.card_fin, Nat.cast_one, Real.log_one, zero_div, mul_zero,
      add_zero, pow_one]
    norm_num

/-- Explicit counterexample at $n = 2, s = 4$ ($s = 2^n = n + 2$) showing that Theorem 1.2 fails
even when $s = 2^n$ (unlike Theorem 1.1): on `Fin 2`, $\mathcal{F} = 2^{\mathrm{Fin}\,2}
\setminus \{\emptyset\}$ is $4$-saturated of cardinality $3$, whereas the KKL lower bound exceeds
$3$. -/
theorem counterexample_via_kkl_fin_two_four :
    let ℱ : Finset (Finset (Fin 2)) := Finset.univ.erase ∅
    IsMatchingSaturated 4 ℱ ∧
      (ℱ.card : ℝ) <
        (1 - 1 / ((4 : ℝ) + ((4 : ℝ) - 2) *
          (Real.log (Fintype.card (Fin 2) : ℝ) /
            (2 * Real.sqrt 5 * (Fintype.card (Fin 2) : ℝ))))) *
          (2 : ℝ) ^ Fintype.card (Fin 2) := by
  intro ℱ
  have hcard : ℱ.card = 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [isMatchingSaturated_iff]
    refine ⟨Finset.notMem_erase ∅ _, ?_, ?_⟩
    · obtain ⟨ℳ, hℳmatch, hℳcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum ℱ
      have hle : ℳ.card ≤ ℱ.card :=
        Finset.card_le_card (Finset.isSetMatching_iff.mp hℳmatch).1
      omega
    · intro A hAne hAnot
      exact absurd (Finset.mem_erase.mpr ⟨hAne, Finset.mem_univ A⟩) hAnot
  · rw [hcard, Fintype.card_fin]
    have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt 5 := by positivity
    have hden_gt : (4 : ℝ) < 4 + (4 - 2) * (Real.log (2 : ℝ) / (2 * Real.sqrt 5 * 2)) := by
      have : 0 < (4 - 2 : ℝ) * (Real.log (2 : ℝ) / (2 * Real.sqrt 5 * 2)) := by positivity
      linarith
    have hinv_lt :
        1 / ((4 : ℝ) + (4 - 2) * (Real.log (2 : ℝ) / (2 * Real.sqrt 5 * 2))) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) hden_gt
    norm_num at hinv_lt ⊢
    linarith

/-- Non-vacuity witness for `card_ge_via_kkl`: on `Fin 5` with $s = 3$, the family
$\mathcal{F} = \{A \subseteq \mathrm{Fin}\,5 : 0 \in A \lor 1 \in A\}$ is $3$-saturated,
$2 \le 3 \le |\mathrm{Fin}\,5| + 1$, and the KKL improvement term is strictly positive. -/
theorem exists_via_kkl_witness :
    ∃ ℱ : Finset (Finset (Fin 5)),
      IsMatchingSaturated 3 ℱ ∧ 2 ≤ 3 ∧ 3 ≤ Fintype.card (Fin 5) + 1 ∧
        0 < ((3 : ℝ) - 2) *
          (Real.log (Fintype.card (Fin 5) : ℝ) /
            (2 * Real.sqrt 5 * (Fintype.card (Fin 5) : ℝ))) := by
  let ℱ : Finset (Finset (Fin 5)) :=
    Finset.univ.filter fun A ↦ (0 : Fin 5) ∈ A ∨ (1 : Fin 5) ∈ A
  refine ⟨ℱ, ?_, by decide, by decide, ?_⟩
  · rw [isMatchingSaturated_iff]
    refine ⟨by simp [ℱ], ?_, ?_⟩
    · suffices ℱ.setMatchingNum ≤ 2 by omega
      rw [Finset.setMatchingNum_le_iff]
      intro M hM
      have hsub : M ⊆ M.filter (fun A ↦ (0 : Fin 5) ∈ A) ∪
          M.filter (fun A ↦ (1 : Fin 5) ∈ A) := by
        intro A hA
        rcases (Finset.mem_filter.mp (hM.1 hA)).2 with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h1⟩)
      have hcard0 : (M.filter (fun A ↦ (0 : Fin 5) ∈ A)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro A hA B hB
        by_contra hAB
        rw [Finset.mem_filter] at hA hB
        exact Finset.disjoint_left.mp (hM.2 hA.1 hB.1 hAB) hA.2 hB.2
      have hcard1 : (M.filter (fun A ↦ (1 : Fin 5) ∈ A)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro A hA B hB
        by_contra hAB
        rw [Finset.mem_filter] at hA hB
        exact Finset.disjoint_left.mp (hM.2 hA.1 hB.1 hAB) hA.2 hB.2
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (by omega))
    · intro A hAne hAnot
      have h01 : (0 : Fin 5) ∉ A ∧ (1 : Fin 5) ∉ A := by
        simpa [ℱ] using hAnot
      have h0mem : ({0} : Finset (Fin 5)) ∈ ℱ := by simp [ℱ]
      have h1mem : ({1} : Finset (Fin 5)) ∈ ℱ := by simp [ℱ]
      have hne0 : A ≠ ({0} : Finset (Fin 5)) := fun h ↦ h01.1 (h ▸ Finset.mem_singleton_self 0)
      have hne1 : A ≠ ({1} : Finset (Fin 5)) := fun h ↦ h01.2 (h ▸ Finset.mem_singleton_self 1)
      have h01ne : ({0} : Finset (Fin 5)) ≠ ({1} : Finset (Fin 5)) := by decide
      let M : Finset (Finset (Fin 5)) := {A, ({0} : Finset (Fin 5)), ({1} : Finset (Fin 5))}
      have hM : Finset.IsSetMatching M (insert A ℱ) := by
        rw [Finset.isSetMatching_iff]
        refine ⟨?_, ?_⟩
        · intro X hX
          simp only [M, Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with hXA | rfl | rfl
          · rw [hXA]; exact Finset.mem_insert_self A ℱ
          · exact Finset.mem_insert_of_mem h0mem
          · exact Finset.mem_insert_of_mem h1mem
        · intro X hX Y hY hXY
          simp only [M, Finset.mem_insert, Finset.mem_singleton] at hX hY
          rcases hX with hXA | rfl | rfl <;> rcases hY with hYA | rfl | rfl
          · exact (hXY (hXA.trans hYA.symm)).elim
          · rw [hXA]; exact Finset.disjoint_singleton_right.mpr h01.1
          · rw [hXA]; exact Finset.disjoint_singleton_right.mpr h01.2
          · rw [hYA]; exact Finset.disjoint_singleton_left.mpr h01.1
          · exact (hXY rfl).elim
          · exact Finset.disjoint_singleton.mpr (by decide)
          · rw [hYA]; exact Finset.disjoint_singleton_left.mpr h01.2
          · exact Finset.disjoint_singleton.mpr (by decide)
          · exact (hXY rfl).elim
      have hMcard : M.card = 3 := by
        dsimp [M]
        rw [Finset.card_insert_of_notMem, Finset.card_pair h01ne]
        simp [hne0, hne1]
      have hle := Finset.le_setMatchingNum_of_isSetMatching hM
      rwa [hMcard] at hle
  · rw [Fintype.card_fin]
    have hlog : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    positivity

end Papers.arxiv_2603_18948
