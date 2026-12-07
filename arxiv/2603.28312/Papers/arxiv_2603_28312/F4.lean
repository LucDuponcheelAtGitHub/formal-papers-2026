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

public import Papers.arxiv_2603_28312.F4Action

/-!
# Coxeter Group Presentation and Coxeter Graph of the Super Weyl Group for $F(4)$

Formalization of Section 3.2 of Yuhui Shen and Zhiyang Tan, *Coxeter Graphs for Super Weyl Groups
of Exceptional Classical Lie Superalgebras* (`arXiv:2603.28312v2`), computing the pairwise
generator orders for $\widehat{\mathscr{C}}(F(4))$ (constructed in
`Papers.arxiv_2603_28312.F4Action`) and establishing Theorem 3.1 (the path Coxeter
graph `3 - 4 - 12 - 12` and surjective Coxeter quotient).

## Main declarations

- `Papers.arxiv_2603_28312.orderOf_genF4_zero_mul_one`,
  `Papers.arxiv_2603_28312.orderOf_genF4_one_mul_two`,
  `Papers.arxiv_2603_28312.orderOf_genF4_two_mul_three`,
  `Papers.arxiv_2603_28312.orderOf_genF4_four_mul_three`: pairwise reflection generator orders.
- `Papers.arxiv_2603_28312.coxeterMatrixF4`, `Papers.arxiv_2603_28312.coxeterGraphF4`,
  `Papers.arxiv_2603_28312.coxeterQuotientF4_surjective`,
  `Papers.arxiv_2603_28312.thm_excep_f`: Theorem 3.1 establishing the path Coxeter
  graph `3 - 4 - 12 - 12` for $F(4)$.

## Source correspondence

- `Exceptional.tex` (`arXiv:2603.28312v2`, Section 3.2, lines
  538–718): Theorem 3.1.

## Formalization Notes

- `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iii_counterexample`,
  `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iv_counterexample`: counterexamples showing
  that in Section 3.2 Cases (iii) and (iv) (`Exceptional.tex`, lines 687–711), excluding $\pm\delta$
  from $\widetilde{\Pi}'$ alone does not prevent $\widehat{r}_\gamma(\widetilde{\Pi}')$ from
  containing $\pm\delta$ (which occurs for Family 4 systems containing both $\pm\gamma$ and
  $\pm(\gamma - \delta)$, giving orbit period $6$ rather than $4$).
-/

public section

namespace Papers.arxiv_2603_28312

/-! ### Orbit-order calculations of Section 3.2 -/

section OrbitOrders

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
private lemma perm_iterate_param (g : Equiv.Perm (fundamentalSystemsF4 K))
    (sg : FundSysParamF4 → FundSysParamF4)
    (hstep : ∀ p, (g ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 = paramToFundSysF4 K (sg p))
    (n : ℕ) (p : FundSysParamF4) :
    ((g^[n]) ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 =
    paramToFundSysF4 K ((sg^[n]) p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    have h1 : g ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ =
        ⟨paramToFundSysF4 K (sg p), paramToFundSysF4_mem_fundamentalSystemsF4 K (sg p)⟩ :=
      Subtype.ext (hstep p)
    rw [h1, ih (sg p)]

private abbrev RedParamF4 := Fin 6 × Bool × Bool × Bool × Bool

private def get3 (u₁ u₂ u₃ : Bool) : Fin 3 → Bool
  | 0 => u₁ | 1 => u₂ | 2 => u₃

private lemma vec3_eq_get3 (u₁ u₂ u₃ : Bool) (i : Fin 3) :
    ![u₁, u₂, u₃] i = get3 u₁ u₂ u₃ i := by
  fin_cases i <;> rfl

private def toRedParamF4 (p : FundSysParamF4) : RedParamF4 :=
  let ⟨c, u₀, u₁, u₂, u₃, τ⟩ := p
  (c, u₀, ![u₁, u₂, u₃] (τ 0), ![u₁, u₂, u₃] (τ 1), ![u₁, u₂, u₃] (τ 2))

private def isToggle3 (r : RedParamF4) : Bool :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  (decide (c = 0) && (a₀ == a₁ && a₁ == a₂ && a₂ == a₃)) ||
    (decide (c = 1) && (a₀ != a₁ && a₁ == a₂ && a₂ == a₃))

private def redStep3 (r : RedParamF4) : RedParamF4 :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  if decide (c = 0) && (a₀ == a₁ && a₁ == a₂ && a₂ == a₃) then (1, a₀, !a₃, !a₂, !a₁)
  else if decide (c = 1) && (a₀ != a₁ && a₁ == a₂ && a₂ == a₃) then (0, a₀, !a₃, !a₂, !a₁)
  else if decide (c = 1) && (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then (2, a₀, a₁, a₂, a₃)
  else if decide (c = 2) && (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then (1, a₀, a₁, a₂, a₃)
  else if decide (c = 2) && (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then (3, a₀, a₁, a₂, a₃)
  else if decide (c = 3) && (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then (2, a₀, a₁, a₂, a₃)
  else if decide (c = 3) && (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then (5, a₀, a₁, a₂, a₃)
  else if decide (c = 5) && (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then (3, a₀, a₁, a₂, a₃)
  else if decide (c = 3) && (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then (4, a₀, a₁, a₂, a₃)
  else if decide (c = 4) && (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then (3, a₀, a₁, a₂, a₃)
  else r

private def redStep4 (r : RedParamF4) : RedParamF4 :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  (c, !a₀, a₁, a₂, a₃)

private def redStep43 (r : RedParamF4) : RedParamF4 := redStep4 (redStep3 r)

private def toggleEps (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    Bool × Bool × Bool × Equiv.Perm (Fin 3) :=
  (!u₁, !u₂, !u₃, τ * Equiv.swap 0 2)

private lemma toggleEps_involutive (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let q := toggleEps u₁ u₂ u₃ τ
    toggleEps q.1 q.2.1 q.2.2.1 q.2.2.2 = (u₁, u₂, u₃, τ) := by
  simp only [toggleEps, Bool.not_not, mul_assoc, Equiv.swap_mul_self, mul_one]

private def toggleCount43 : ℕ → RedParamF4 → Bool
  | 0, _ => false
  | n + 1, r => Bool.xor (isToggle3 r) (toggleCount43 n (redStep43 r))

private lemma get3_not (u₁ u₂ u₃ : Bool) (idx : Fin 3) :
    get3 (!u₁) (!u₂) (!u₃) idx = !(get3 u₁ u₂ u₃ idx) := by
  fin_cases idx <;> rfl

private lemma stepParam43_one_012 (c : Fin 6) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let p : FundSysParamF4 := ⟨c, u₀, u₁, u₂, u₃, τ⟩
    let p' := stepParamF4 4 (stepParamF4 3 p)
    toRedParamF4 p' = redStep43 (toRedParamF4 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      else p.2.2 := by
  have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
  simp only [toRedParamF4, redStep43, redStep4, redStep3, isToggle3, toggleEps,
    stepParamF4_apply_three, stepParamF4_apply_four, vec3_eq_get3]
  rcases hc with rfl | rfl | rfl <;> cases u₀ <;> cases ha₁ : get3 u₁ u₂ u₃ (τ 0) <;>
    cases ha₂ : get3 u₁ u₂ u₃ (τ 1) <;> cases ha₃ : get3 u₁ u₂ u₃ (τ 2) <;>
    simp [ha₁, ha₂, ha₃, get3_not, hsw1]

private lemma stepParam43_one_345 (c : Fin 6) (hc : c = 3 ∨ c = 4 ∨ c = 5)
    (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let p : FundSysParamF4 := ⟨c, u₀, u₁, u₂, u₃, τ⟩
    let p' := stepParamF4 4 (stepParamF4 3 p)
    toRedParamF4 p' = redStep43 (toRedParamF4 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      else p.2.2 := by
  simp only [toRedParamF4, redStep43, redStep4, redStep3, isToggle3, toggleEps,
    stepParamF4_apply_three, stepParamF4_apply_four, vec3_eq_get3]
  rcases hc with rfl | rfl | rfl <;> cases u₀ <;> cases ha₁ : get3 u₁ u₂ u₃ (τ 0) <;>
    cases ha₂ : get3 u₁ u₂ u₃ (τ 1) <;> cases ha₃ : get3 u₁ u₂ u₃ (τ 2) <;>
    simp [ha₁, ha₂, ha₃]

private lemma stepParam43_one (p : FundSysParamF4) :
    let p' := stepParamF4 4 (stepParamF4 3 p)
    toRedParamF4 p' = redStep43 (toRedParamF4 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      else p.2.2 := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  fin_cases c <;> first
    | exact stepParam43_one_012 _ (by decide) u₀ u₁ u₂ u₃ τ
    | exact stepParam43_one_345 _ (by decide) u₀ u₁ u₂ u₃ τ

private lemma stepParam43_iterate (n : ℕ) (p : FundSysParamF4) :
    let pn := ((stepParamF4 4 ∘ stepParamF4 3)^[n]) p
    toRedParamF4 pn = (redStep43^[n]) (toRedParamF4 p) ∧
    pn.2.2 = if toggleCount43 n (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      else p.2.2 := by
  induction n generalizing p with
  | zero => simp [toggleCount43]
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    obtain ⟨hr1, he1⟩ := stepParam43_one p
    obtain ⟨hrn, hen⟩ := ih (stepParamF4 4 (stepParamF4 3 p))
    rw [hr1] at hrn hen
    refine ⟨hrn, ?_⟩
    rw [hen, he1]
    clear hr1 he1
    rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
    simp only [toggleCount43]
    by_cases h1 : isToggle3 (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩) = true <;>
      by_cases h2 : toggleCount43 n (redStep43 (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩)) = true <;>
      simp [h1, h2, toggleEps_involutive]

private lemma genF4_four_mul_three_iterate (n : ℕ) (p : FundSysParamF4) :
    (((genF4 K 4 * genF4 K 3)^[n]) ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 =
    paramToFundSysF4 K (((stepParamF4 4 ∘ stepParamF4 3)^[n]) p) := by
  refine perm_iterate_param K (genF4 K 4 * genF4 K 3)
    (stepParamF4 4 ∘ stepParamF4 3) (fun q ↦ ?_) n p
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [show (genF4 K 3 ⟨paramToFundSysF4 K q, _⟩) =
        ⟨paramToFundSysF4 K (stepParamF4 3 q), paramToFundSysF4_mem_fundamentalSystemsF4 K _⟩
      from Subtype.ext (reflectionFinsetF4_paramToFundSysF4 K 3 q)]
  exact reflectionFinsetF4_paramToFundSysF4 K 4 (stepParamF4 3 q)

private lemma genF4_four_mul_three_fix_of_red {n : ℕ} {p : FundSysParamF4}
    (hr : (redStep43^[n]) (toRedParamF4 p) = toRedParamF4 p)
    (ht : toggleCount43 n (toRedParamF4 p) = false) :
    ((genF4 K 4 * genF4 K 3)^[n]) ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ =
    ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ := by
  apply Subtype.ext
  rw [genF4_four_mul_three_iterate]
  congr 1
  obtain ⟨hrn, hen⟩ := stepParam43_iterate n p
  rw [hr] at hrn
  rw [ht] at hen
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  rcases hpn : ((stepParamF4 4 ∘ stepParamF4 3)^[n]) ⟨c, u₀, u₁, u₂, u₃, τ⟩ with
    ⟨c', u'₀, u'₁, u'₂, u'₃, τ'⟩
  rw [hpn] at hrn hen
  simp only [toRedParamF4, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at hrn hen
  rcases hrn with ⟨rfl, rfl, _⟩
  rcases hen with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private def hasGammaRed (r : RedParamF4) : Bool :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  match c with
  | 0 => (a₀ == a₁ && a₁ == a₂ && a₂ == a₃)
  | 1 => (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) || (a₀ != a₁ && a₁ == a₂ && a₂ == a₃)
  | 2 => (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) || (a₀ != a₁ && a₁ == a₂ && a₂ != a₃)
  | 3 => (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) || (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) ||
         (a₀ != a₁ && a₁ != a₂ && a₂ == a₃)
  | 4 => (a₀ != a₁ && a₁ != a₂ && a₂ == a₃)
  | 5 => (a₀ == a₁ && a₁ != a₂ && a₂ == a₃)

private def hasDeltaRed (r : RedParamF4) : Bool := decide (r.1 = 4 ∨ r.1 = 5)

private def hasGammaSubDeltaRed (r : RedParamF4) : Bool :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  hasGammaRed (c, !a₀, a₁, a₂, a₃)

private lemma mem_paramToFundSys_γ (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    (γF4 K ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ ∨
      -γF4 K ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) ↔
    hasGammaRed (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩) = true := by
  have hγ := γF4_eq_linComb K u₀ u₁ u₂ u₃ τ
  dsimp only at hγ
  obtain ⟨a₁, ha₁⟩ : ∃ b, ![u₁, u₂, u₃] (τ 0) = b := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ b, ![u₁, u₂, u₃] (τ 1) = b := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ b, ![u₁, u₂, u₃] (τ 2) = b := ⟨_, rfl⟩
  dsimp only [toRedParamF4, hasGammaRed]
  simp only [paramToFundSysF4_apply]
  rw [hγ, caseSetF4_eq_linComb, ha₁, ha₂, ha₃]
  cases u₀
  · have heq := linCombF4_eq_iff K false u₁ u₂ u₃ τ
    fin_cases c <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, linCombF4_neg, heq] <;>
      simp only [boolSignF4_false] <;> norm_num
  · have heq := linCombF4_eq_iff K true u₁ u₂ u₃ τ
    fin_cases c <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, linCombF4_neg, heq] <;>
      simp only [boolSignF4_true] <;> norm_num

private lemma mem_paramToFundSys_δ (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    (δF4 K ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ ∨
      -δF4 K ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) ↔
    hasDeltaRed (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩) = true := by
  have hd_lc : δF4 K = linCombF4 K (boolSignF4 K u₀ • δF4 K)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      (boolSignF4 K u₀) 0 0 0 := by
    ext i; cases u₀ <;> simp [linCombF4_def]
  have heq := linCombF4_eq_iff K u₀ u₁ u₂ u₃ τ
  dsimp only [toRedParamF4, hasDeltaRed] at *
  simp only [paramToFundSysF4_apply]
  conv_lhs => arg 1; arg 2; rw [hd_lc]
  conv_lhs => arg 2; arg 2; rw [hd_lc]
  simp only [caseSetF4_eq_linComb]
  fin_cases c <;> cases u₀ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, linCombF4_neg, heq] <;>
    simp only [boolSignF4_true, boolSignF4_false] <;> norm_num

private lemma mem_paramToFundSys_γδ (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    (γF4 K - δF4 K ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ ∨
      -(γF4 K - δF4 K) ∈ paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) ↔
    hasGammaSubDeltaRed (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩) = true := by
  have hγ := γF4_eq_linComb K u₀ u₁ u₂ u₃ τ
  have hd_lc : δF4 K = linCombF4 K (boolSignF4 K u₀ • δF4 K)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      (boolSignF4 K u₀) 0 0 0 := by
    ext i; cases u₀ <;> simp [linCombF4_def]
  dsimp only at hγ
  have hgd_lc : γF4 K - δF4 K = linCombF4 K (boolSignF4 K u₀ • δF4 K)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      (-(boolSignF4 K u₀ / 2))
      (boolSignF4 K (![u₁, u₂, u₃] (τ 0)) / 2)
      (boolSignF4 K (![u₁, u₂, u₃] (τ 1)) / 2)
      (boolSignF4 K (![u₁, u₂, u₃] (τ 2)) / 2) := by
    conv_lhs => arg 2; rw [hd_lc]
    conv_lhs => arg 1; rw [hγ]
    rw [linCombF4_sub]; congr 4 <;> ring
  obtain ⟨a₁, ha₁⟩ : ∃ b, ![u₁, u₂, u₃] (τ 0) = b := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ b, ![u₁, u₂, u₃] (τ 1) = b := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ b, ![u₁, u₂, u₃] (τ 2) = b := ⟨_, rfl⟩
  dsimp only [toRedParamF4, hasGammaSubDeltaRed, hasGammaRed]
  simp only [paramToFundSysF4_apply]
  rw [hgd_lc, caseSetF4_eq_linComb, ha₁, ha₂, ha₃]
  cases u₀
  · have heq := linCombF4_eq_iff K false u₁ u₂ u₃ τ
    fin_cases c <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, linCombF4_neg, heq] <;>
      simp only [boolSignF4_false] <;> norm_num
  · have heq := linCombF4_eq_iff K true u₁ u₂ u₃ τ
    fin_cases c <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, linCombF4_neg, heq] <;>
      simp only [boolSignF4_true] <;> norm_num

private lemma mem_paramToFundSys_classify (p : FundSysParamF4) :
    let F := paramToFundSysF4 K p
    let r := toRedParamF4 p
    ((γF4 K ∈ F ∨ -γF4 K ∈ F) ↔ hasGammaRed r = true) ∧
    ((δF4 K ∈ F ∨ -δF4 K ∈ F) ↔ hasDeltaRed r = true) ∧
    ((γF4 K - δF4 K ∈ F ∨ -(γF4 K - δF4 K) ∈ F) ↔ hasGammaSubDeltaRed r = true) := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  exact ⟨mem_paramToFundSys_γ K c u₀ u₁ u₂ u₃ τ,
    mem_paramToFundSys_δ K c u₀ u₁ u₂ u₃ τ,
    mem_paramToFundSys_γδ K c u₀ u₁ u₂ u₃ τ⟩

private lemma toRedParamF4_step3 (p : FundSysParamF4) :
    toRedParamF4 (stepParamF4 3 p) = redStep3 (toRedParamF4 p) := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  have hsw : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := rfl
  simp only [toRedParamF4, redStep3, stepParamF4_apply_three, vec3_eq_get3]
  fin_cases c <;>
    cases u₀ <;> cases ha₁ : get3 u₁ u₂ u₃ (τ 0) <;>
    cases ha₂ : get3 u₁ u₂ u₃ (τ 1) <;> cases ha₃ : get3 u₁ u₂ u₃ (τ 2) <;>
    simp [get3_not, hsw, ha₁, ha₂, ha₃]

/-- Section 3.2 Case (i): if $\widetilde{\Pi}'$ contains $\pm(\gamma - \delta)$ and $\pm\delta$,
then $(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^6(\widetilde{\Pi}') = \widetilde{\Pi}'$ with
exact period $6$. -/
theorem orbit_four_mul_three_case_i (F : fundamentalSystemsF4 K)
    (hgd : γF4 K - δF4 K ∈ F.1 ∨ -(γF4 K - δF4 K) ∈ F.1)
    (hd : δF4 K ∈ F.1 ∨ -δF4 K ∈ F.1) :
    ((genF4 K 4 * genF4 K 3)^[6]) F = F ∧
    ((genF4 K 4 * genF4 K 3)^[2]) F ≠ F ∧
    ((genF4 K 4 * genF4 K 3)^[3]) F ≠ F := by
  rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨p, hp⟩
  have hF : F = ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ :=
    Subtype.ext hp.symm
  subst hF
  obtain ⟨_, h1, h2⟩ := mem_paramToFundSys_classify K p
  have hcond : hasGammaSubDeltaRed (toRedParamF4 p) && hasDeltaRed (toRedParamF4 p) = true := by
    simp [h1.mp hd, h2.mp hgd]
  have hdec : ∀ r : RedParamF4, hasGammaSubDeltaRed r && hasDeltaRed r = true →
      (redStep43^[6]) r = r ∧ toggleCount43 6 r = false ∧
      (redStep43^[2]) r ≠ r ∧ (redStep43^[3]) r ≠ r := by decide
  obtain ⟨h6, ht6, h2ne, h3ne⟩ := hdec (toRedParamF4 p) hcond
  refine ⟨genF4_four_mul_three_fix_of_red K h6 ht6, fun h ↦ h2ne ?_, fun h ↦ h3ne ?_⟩
  · have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    rw [← (stepParam43_iterate 2 p).1, paramToFundSysF4_injective K h']
  · have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    rw [← (stepParam43_iterate 3 p).1, paramToFundSysF4_injective K h']

/-- Section 3.2 Case (ii): if $\widetilde{\Pi}'$ contains $\pm\gamma$ and $\pm\delta$, then
$(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^6(\widetilde{\Pi}') = \widetilde{\Pi}'$ with exact
period $6$. -/
theorem orbit_four_mul_three_case_ii (F : fundamentalSystemsF4 K)
    (hγ : γF4 K ∈ F.1 ∨ -γF4 K ∈ F.1)
    (hd : δF4 K ∈ F.1 ∨ -δF4 K ∈ F.1) :
    ((genF4 K 4 * genF4 K 3)^[6]) F = F ∧
    ((genF4 K 4 * genF4 K 3)^[2]) F ≠ F ∧
    ((genF4 K 4 * genF4 K 3)^[3]) F ≠ F := by
  rcases Finset.mem_image.mp F.2 with ⟨p, _, hp⟩
  have hF : F = ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ :=
    Subtype.ext hp.symm
  subst hF
  obtain ⟨h0, h1, _⟩ := mem_paramToFundSys_classify K p
  have hcond : hasGammaRed (toRedParamF4 p) && hasDeltaRed (toRedParamF4 p) = true := by
    simp [h0.mp hγ, h1.mp hd]
  have hdec : ∀ r : RedParamF4, hasGammaRed r && hasDeltaRed r = true →
      (redStep43^[6]) r = r ∧ toggleCount43 6 r = false ∧
      (redStep43^[2]) r ≠ r ∧ (redStep43^[3]) r ≠ r := by decide
  obtain ⟨h6, ht6, h2ne, h3ne⟩ := hdec (toRedParamF4 p) hcond
  refine ⟨genF4_four_mul_three_fix_of_red K h6 ht6, fun h ↦ h2ne ?_, fun h ↦ h3ne ?_⟩
  · have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    rw [← (stepParam43_iterate 2 p).1, paramToFundSysF4_injective K h']
  · have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    rw [← (stepParam43_iterate 3 p).1, paramToFundSysF4_injective K h']

/-- Section 3.2 Case (iii): if $\widetilde{\Pi}'$ contains $\pm\gamma$ and neither
$\widetilde{\Pi}'$ nor $\widehat{r}_\gamma(\widetilde{\Pi}')$ contains $\pm\delta$, then
$(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^4(\widetilde{\Pi}') = \widetilde{\Pi}'$ with exact
period $4$. -/
theorem orbit_four_mul_three_case_iii (F : fundamentalSystemsF4 K)
    (hγ : γF4 K ∈ F.1 ∨ -γF4 K ∈ F.1)
    (hnd : δF4 K ∉ F.1 ∧ -δF4 K ∉ F.1)
    (hnd3 : δF4 K ∉ reflectionFinsetF4 K 3 F.1 ∧ -δF4 K ∉ reflectionFinsetF4 K 3 F.1) :
    ((genF4 K 4 * genF4 K 3)^[4]) F = F ∧
    ((genF4 K 4 * genF4 K 3)^[2]) F ≠ F := by
  rcases Finset.mem_image.mp F.2 with ⟨p, _, hp⟩
  have hF : F = ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ :=
    Subtype.ext hp.symm
  subst hF
  obtain ⟨h0, h1, _⟩ := mem_paramToFundSys_classify K p
  have hnd' : hasDeltaRed (toRedParamF4 p) = false := by
    cases h : hasDeltaRed (toRedParamF4 p)
    · rfl
    · rcases h1.mpr h with h' | h' <;> [exact absurd h' hnd.1; exact absurd h' hnd.2]
  rw [reflectionFinsetF4_paramToFundSysF4] at hnd3
  obtain ⟨_, h1_3, _⟩ := mem_paramToFundSys_classify K (stepParamF4 3 p)
  have hnd3' : hasDeltaRed (redStep3 (toRedParamF4 p)) = false := by
    rw [← toRedParamF4_step3]
    cases h : hasDeltaRed (toRedParamF4 (stepParamF4 3 p))
    · rfl
    · rcases h1_3.mpr h with h' | h' <;> [exact absurd h' hnd3.1; exact absurd h' hnd3.2]
  have hcond : hasGammaRed (toRedParamF4 p) && !hasDeltaRed (toRedParamF4 p) &&
      !hasDeltaRed (redStep3 (toRedParamF4 p)) = true := by
    simp [h0.mp hγ, hnd', hnd3']
  have hdec : ∀ r : RedParamF4,
      hasGammaRed r && !hasDeltaRed r && !hasDeltaRed (redStep3 r) = true →
      (redStep43^[4]) r = r ∧ toggleCount43 4 r = false ∧ (redStep43^[2]) r ≠ r := by decide
  obtain ⟨h4, ht4, h2ne⟩ := hdec (toRedParamF4 p) hcond
  refine ⟨genF4_four_mul_three_fix_of_red K h4 ht4, fun h ↦ h2ne ?_⟩
  have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
  rw [genF4_four_mul_three_iterate] at h'
  rw [← (stepParam43_iterate 2 p).1, paramToFundSysF4_injective K h']

/-- Section 3.2 Case (iv): if $\widetilde{\Pi}'$ contains $\pm(\gamma - \delta)$ and neither
$\widetilde{\Pi}'$ nor $\widehat{r}_\gamma(\widetilde{\Pi}')$ contains $\pm\delta$, then
$(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^4(\widetilde{\Pi}') = \widetilde{\Pi}'$ with exact
period $4$. -/
theorem orbit_four_mul_three_case_iv (F : fundamentalSystemsF4 K)
    (hgd : γF4 K - δF4 K ∈ F.1 ∨ -(γF4 K - δF4 K) ∈ F.1)
    (hnd : δF4 K ∉ F.1 ∧ -δF4 K ∉ F.1)
    (hnd3 : δF4 K ∉ reflectionFinsetF4 K 3 F.1 ∧ -δF4 K ∉ reflectionFinsetF4 K 3 F.1) :
    ((genF4 K 4 * genF4 K 3)^[4]) F = F ∧
    ((genF4 K 4 * genF4 K 3)^[2]) F ≠ F := by
  rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨p, hp⟩
  have hF : F = ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ :=
    Subtype.ext hp.symm
  subst hF
  obtain ⟨_, h1, h2⟩ := mem_paramToFundSys_classify K p
  have hnd' : hasDeltaRed (toRedParamF4 p) = false := by
    cases h : hasDeltaRed (toRedParamF4 p)
    · rfl
    · rcases h1.mpr h with h' | h' <;> [exact absurd h' hnd.1; exact absurd h' hnd.2]
  rw [reflectionFinsetF4_paramToFundSysF4] at hnd3
  obtain ⟨_, h1_3, _⟩ := mem_paramToFundSys_classify K (stepParamF4 3 p)
  have hnd3' : hasDeltaRed (redStep3 (toRedParamF4 p)) = false := by
    rw [← toRedParamF4_step3]
    cases h : hasDeltaRed (toRedParamF4 (stepParamF4 3 p))
    · rfl
    · rcases h1_3.mpr h with h' | h' <;> [exact absurd h' hnd3.1; exact absurd h' hnd3.2]
  have hcond : hasGammaSubDeltaRed (toRedParamF4 p) && !hasDeltaRed (toRedParamF4 p) &&
      !hasDeltaRed (redStep3 (toRedParamF4 p)) = true := by
    simp [h2.mp hgd, hnd', hnd3']
  have hdec : ∀ r : RedParamF4,
      hasGammaSubDeltaRed r && !hasDeltaRed r && !hasDeltaRed (redStep3 r) = true →
      (redStep43^[4]) r = r ∧ toggleCount43 4 r = false ∧ (redStep43^[2]) r ≠ r := by decide
  obtain ⟨h4, ht4, h2ne⟩ := hdec (toRedParamF4 p) hcond
  refine ⟨genF4_four_mul_three_fix_of_red K h4 ht4, fun h ↦ h2ne ?_⟩
  have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
  rw [genF4_four_mul_three_iterate] at h'
  rw [← (stepParam43_iterate 2 p).1, paramToFundSysF4_injective K h']

/-- Counterexample showing that without the hypothesis $\pm\delta \notin \widehat{r}_\gamma(F)$,
a fundamental system $F$ in Family 4 can contain $\gamma$ and exclude $\pm\delta$, yet have
$\delta \in \widehat{r}_\gamma(F)$ and orbit period $6 \ne 4$ under
$\widehat{r}_\delta \cdot \widehat{r}_\gamma$ (`Exceptional.tex`, Section 3.2 Case (iii),
line 687). -/
theorem orbit_four_mul_three_case_iii_counterexample :
    let p : FundSysParamF4 := ⟨3, true, false, true, true, 1⟩
    let F : fundamentalSystemsF4 K :=
      ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩
    γF4 K ∈ F.1 ∧ δF4 K ∉ F.1 ∧ -δF4 K ∉ F.1 ∧
    δF4 K ∈ reflectionFinsetF4 K 3 F.1 ∧
    ((genF4 K 4 * genF4 K 3)^[4]) F ≠ F ∧
    ((genF4 K 4 * genF4 K 3)^[6]) F = F := by
  let p : FundSysParamF4 := ⟨3, true, false, true, true, 1⟩
  let F : fundamentalSystemsF4 K :=
    ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩
  have hγ_only : γF4 K ∈ F.1 := by
    change γF4 K ∈ paramToFundSysF4 K p
    dsimp only [p]
    simp only [paramToFundSysF4_apply, caseSetF4_three, Finset.mem_insert, Finset.mem_singleton]
    right; right; right
    rw [γF4_eq]
    simp only [signedEpsF4_def, boolSignF4_true, boolSignF4_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Equiv.Perm.coe_one, id_eq,
      εVecF4_zero, εVecF4_one, εVecF4_two]
    module
  obtain ⟨_, hδ_mem, _⟩ := mem_paramToFundSys_classify K p
  have hnd_or : ¬ (δF4 K ∈ F.1 ∨ -δF4 K ∈ F.1) := by
    rw [hδ_mem]; decide
  rw [not_or] at hnd_or
  have hδ3 : δF4 K ∈ reflectionFinsetF4 K 3 F.1 := by
    change δF4 K ∈ reflectionFinsetF4 K 3 (paramToFundSysF4 K p)
    rw [reflectionFinsetF4_paramToFundSysF4]
    have hstep3 : stepParamF4 3 p = ⟨4, true, false, true, true, 1⟩ := by decide
    rw [hstep3]
    simp [paramToFundSysF4_apply, caseSetF4_four]
  have hne4 : ((genF4 K 4 * genF4 K 3)^[4]) F ≠ F := by
    intro h
    have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    change paramToFundSysF4 K _ = paramToFundSysF4 K p at h'
    have hred := congrArg toRedParamF4 (paramToFundSysF4_injective K h')
    rw [(stepParam43_iterate 4 p).1] at hred
    dsimp only [p, toRedParamF4, Equiv.Perm.one_apply] at hred
    revert hred; decide
  have heq6 : ((genF4 K 4 * genF4 K 3)^[6]) F = F := by
    have hdec : (redStep43^[6]) (toRedParamF4 p) = toRedParamF4 p ∧
        toggleCount43 6 (toRedParamF4 p) = false := by decide
    exact genF4_four_mul_three_fix_of_red K hdec.1 hdec.2
  exact ⟨hγ_only, hnd_or.1, hnd_or.2, hδ3, hne4, heq6⟩

/-- Counterexample showing that without the hypothesis $\pm\delta \notin \widehat{r}_\gamma(F)$,
a fundamental system $F$ in Family 4 can contain $\gamma - \delta$ and exclude $\pm\delta$, yet
have $-\delta \in \widehat{r}_\gamma(F)$ and orbit period $6 \ne 4$ under
$\widehat{r}_\delta \cdot \widehat{r}_\gamma$ (`Exceptional.tex`, Section 3.2 Case (iv),
line 710). -/
theorem orbit_four_mul_three_case_iv_counterexample :
    let p : FundSysParamF4 := ⟨3, false, true, false, false, 1⟩
    let F : fundamentalSystemsF4 K :=
      ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩
    γF4 K - δF4 K ∈ F.1 ∧ δF4 K ∉ F.1 ∧ -δF4 K ∉ F.1 ∧
    -δF4 K ∈ reflectionFinsetF4 K 3 F.1 ∧
    ((genF4 K 4 * genF4 K 3)^[4]) F ≠ F ∧
    ((genF4 K 4 * genF4 K 3)^[6]) F = F := by
  let p : FundSysParamF4 := ⟨3, false, true, false, false, 1⟩
  let F : fundamentalSystemsF4 K :=
    ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩
  obtain ⟨_, hδ_mem, _⟩ := mem_paramToFundSys_classify K p
  have hgd : γF4 K - δF4 K ∈ F.1 := by
    change γF4 K - δF4 K ∈ paramToFundSysF4 K p
    dsimp only [p]
    simp only [paramToFundSysF4_apply, caseSetF4_three, Finset.mem_insert, Finset.mem_singleton]
    left
    rw [γF4_eq]
    simp only [signedEpsF4_def, boolSignF4_true, boolSignF4_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Equiv.Perm.coe_one, id_eq,
      εVecF4_zero, εVecF4_one, εVecF4_two]
    module
  have hnd_or : ¬ (δF4 K ∈ F.1 ∨ -δF4 K ∈ F.1) := by
    rw [hδ_mem]; decide
  rw [not_or] at hnd_or
  have hnδ3 : -δF4 K ∈ reflectionFinsetF4 K 3 F.1 := by
    change -δF4 K ∈ reflectionFinsetF4 K 3 (paramToFundSysF4 K p)
    rw [reflectionFinsetF4_paramToFundSysF4]
    have hstep3 : stepParamF4 3 p = ⟨4, false, true, false, false, 1⟩ := by decide
    rw [hstep3]
    simp [paramToFundSysF4_apply, caseSetF4_four]
  have hne4 : ((genF4 K 4 * genF4 K 3)^[4]) F ≠ F := by
    intro h
    have h' := congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h
    rw [genF4_four_mul_three_iterate] at h'
    change paramToFundSysF4 K _ = paramToFundSysF4 K p at h'
    have hred := congrArg toRedParamF4 (paramToFundSysF4_injective K h')
    rw [(stepParam43_iterate 4 p).1] at hred
    dsimp only [p, toRedParamF4, Equiv.Perm.one_apply] at hred
    revert hred; decide
  have heq6 : ((genF4 K 4 * genF4 K 3)^[6]) F = F := by
    have hdec : (redStep43^[6]) (toRedParamF4 p) = toRedParamF4 p ∧
        toggleCount43 6 (toRedParamF4 p) = false := by decide
    exact genF4_four_mul_three_fix_of_red K hdec.1 hdec.2
  exact ⟨hgd, hnd_or.1, hnd_or.2, hnδ3, hne4, heq6⟩

/-- Section 3.2 Case (v): if $\widetilde{\Pi}'$ contains none of $\pm\gamma, \pm\delta, \pm(\gamma
- \delta)$, then $\widehat{r}_\gamma(\widetilde{\Pi}') = \widetilde{\Pi}'$ and
$(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^2(\widetilde{\Pi}') = \widetilde{\Pi}'$. -/
theorem orbit_four_mul_three_case_v (F : fundamentalSystemsF4 K)
    (hnγ : γF4 K ∉ F.1 ∧ -γF4 K ∉ F.1)
    (hnd : δF4 K ∉ F.1 ∧ -δF4 K ∉ F.1)
    (hngd : γF4 K - δF4 K ∉ F.1 ∧ -(γF4 K - δF4 K) ∉ F.1) :
    reflectionFinsetF4 K 3 F.1 = F.1 ∧
    ((genF4 K 4 * genF4 K 3)^[2]) F = F := by
  refine ⟨LieSuperalgebra.oddRootReflectionFinset_of_not_mem (bilinFormF4 K) hnγ.1 hnγ.2, ?_⟩
  rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨p, hp⟩
  have hF : F = ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ :=
    Subtype.ext hp.symm
  subst hF
  obtain ⟨h0, h1, h2⟩ := mem_paramToFundSys_classify K p
  have hnγ' : hasGammaRed (toRedParamF4 p) = false := by
    cases h : hasGammaRed (toRedParamF4 p)
    · rfl
    · rcases h0.mpr h with h' | h' <;> [exact absurd h' hnγ.1; exact absurd h' hnγ.2]
  have hnd' : hasDeltaRed (toRedParamF4 p) = false := by
    cases h : hasDeltaRed (toRedParamF4 p)
    · rfl
    · rcases h1.mpr h with h' | h' <;> [exact absurd h' hnd.1; exact absurd h' hnd.2]
  have hngd' : hasGammaSubDeltaRed (toRedParamF4 p) = false := by
    cases h : hasGammaSubDeltaRed (toRedParamF4 p)
    · rfl
    · rcases h2.mpr h with h' | h' <;> [exact absurd h' hngd.1; exact absurd h' hngd.2]
  have hcond : !hasGammaRed (toRedParamF4 p) && !hasDeltaRed (toRedParamF4 p) &&
      !hasGammaSubDeltaRed (toRedParamF4 p) = true := by
    simp [hnγ', hnd', hngd']
  have hdec : ∀ r : RedParamF4,
      !hasGammaRed r && !hasDeltaRed r && !hasGammaSubDeltaRed r = true →
      (redStep43^[2]) r = r ∧ toggleCount43 2 r = false := by decide
  obtain ⟨h2_red, ht2_red⟩ := hdec (toRedParamF4 p) hcond
  exact genF4_four_mul_three_fix_of_red K h2_red ht2_red

omit [CharZero K] in
private lemma exists_ne_of_param_ne
    (g : Equiv.Perm (fundamentalSystemsF4 K)) (n : ℕ) (q₀ : FundSysParamF4)
    (hne : ((g^[n]) ⟨paramToFundSysF4 K q₀,
      paramToFundSysF4_mem_fundamentalSystemsF4 K q₀⟩).1 ≠ paramToFundSysF4 K q₀) :
    ∃ F : fundamentalSystemsF4 K, (g^[n]) F ≠ F :=
  ⟨⟨paramToFundSysF4 K q₀, paramToFundSysF4_mem_fundamentalSystemsF4 K q₀⟩,
    fun h ↦ hne (congrArg (fun x : fundamentalSystemsF4 K ↦ x.1) h)⟩

/-- The product $\widehat{r}_\delta \cdot \widehat{r}_\gamma$ (`genF4 K 4 * genF4 K 3`) has
order `12` in the super Weyl group of $F(4)$ (`\mathrm{lcm}(6, 4, 2) = 12`). -/
theorem orderOf_genF4_four_mul_three :
    orderOf (genF4 K 4 * genF4 K 3) = 12 := by
  have hall : ∀ r : RedParamF4, (redStep43^[12]) r = r ∧ toggleCount43 12 r = false := by
    rintro ⟨c, a₀, a₁, a₂, a₃⟩
    fin_cases c <;> cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      exact ⟨by decide, by decide⟩
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genF4 K 4 * genF4 K 3) (by decide)
    (fun F ↦ ?_) (fun p hp hp_dvd ↦ ?_)
  · rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨q, hq⟩
    have hF : F = ⟨paramToFundSysF4 K q, paramToFundSysF4_mem_fundamentalSystemsF4 K q⟩ :=
      Subtype.ext hq.symm
    subst hF
    obtain ⟨h12, ht12⟩ := hall (toRedParamF4 q)
    exact genF4_four_mul_three_fix_of_red K h12 ht12
  · have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hp_dvd
    interval_cases p <;> try (exfalso; revert hp hp_dvd; decide)
    · refine exists_ne_of_param_ne K _ 6 ⟨0, true, true, true, true, 1⟩ fun h' ↦ ?_
      rw [genF4_four_mul_three_iterate] at h'
      have hred := congrArg toRedParamF4 (paramToFundSysF4_injective K h')
      rw [(stepParam43_iterate 6 _).1] at hred
      dsimp only [toRedParamF4, Equiv.Perm.one_apply] at hred
      revert hred; decide
    · refine exists_ne_of_param_ne K _ 4 ⟨4, true, false, true, true, 1⟩ fun h' ↦ ?_
      rw [genF4_four_mul_three_iterate] at h'
      have hred := congrArg toRedParamF4 (paramToFundSysF4_injective K h')
      rw [(stepParam43_iterate 4 _).1] at hred
      dsimp only [toRedParamF4, Equiv.Perm.one_apply] at hred
      revert hred; decide

/-- Sign-exchange symmetry between $\widehat{r}_\delta$ (`genF4 K 4`) and
$\widehat{r}_{\varepsilon_3}$ (`genF4 K 2`): on weight vectors they negate the $\delta$ and
$\varepsilon_3$ coordinates respectively, and on fundamental-system parameters they negate the
$\delta$-sign $u_0$ and $\varepsilon_3$-sign $u_3$ respectively. -/
theorem r_delta_r_eps3_sign_exchange (v : Fin 4 → K) (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool)
    (τ : Equiv.Perm (Fin 3)) :
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 4) v = ![v 0, v 1, v 2, -v 3] ∧
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 2) v = ![v 0, v 1, -v 2, v 3] ∧
    reflectionFinsetF4 K 4 (paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) =
      paramToFundSysF4 K ⟨c, !u₀, u₁, u₂, u₃, τ⟩ ∧
    reflectionFinsetF4 K 2 (paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) =
      paramToFundSysF4 K ⟨c, u₀, u₁, u₂, !u₃, τ⟩ := by
  refine ⟨r4F4_apply K v, r2F4_apply K v, ?_, ?_⟩
  · exact reflectionFinsetF4_paramToFundSysF4 K 4 ⟨c, u₀, u₁, u₂, u₃, τ⟩
  · exact reflectionFinsetF4_paramToFundSysF4 K 2 ⟨c, u₀, u₁, u₂, u₃, τ⟩

private def swap02Fin3 : Fin 3 → Fin 3
  | 0 => 2 | 1 => 1 | 2 => 0

private def redStep2 (k₂ : Fin 3) (r : RedParamF4) : RedParamF4 :=
  let ⟨c, a₀, a₁, a₂, a₃⟩ := r
  match k₂ with
  | 0 => (c, a₀, !a₁, a₂, a₃)
  | 1 => (c, a₀, a₁, !a₂, a₃)
  | 2 => (c, a₀, a₁, a₂, !a₃)

private def redStep23 (s : Fin 3 × RedParamF4) : Fin 3 × RedParamF4 :=
  let r' := redStep3 s.2
  let k₂' := if isToggle3 s.2 then swap02Fin3 s.1 else s.1
  (k₂', redStep2 k₂' r')

private def toggleCount23 : ℕ → Fin 3 × RedParamF4 → Bool
  | 0, _ => false
  | n + 1, s => Bool.xor (isToggle3 s.2) (toggleCount23 n (redStep23 s))

private def toRedParam23 (p : FundSysParamF4) : Fin 3 × RedParamF4 :=
  (p.2.2.2.2.2.symm 2, toRedParamF4 p)

private lemma stepParamF4_two_red (p : FundSysParamF4) :
    toRedParam23 (stepParamF4 2 p) =
      (p.2.2.2.2.2.symm 2, redStep2 (p.2.2.2.2.2.symm 2) (toRedParamF4 p)) := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  have hflp : ∀ r : Fin 3, ![u₁, u₂, !u₃] (τ r) =
      if τ.symm 2 = r then !(![u₁, u₂, u₃] (τ r)) else ![u₁, u₂, u₃] (τ r) := by
    intro r
    by_cases hr : τ.symm 2 = r
    · subst hr; simp
    · have hne : τ r ≠ 2 := fun h2 ↦ hr (τ.symm_apply_eq.mpr h2.symm)
      simp only [hr, ↓reduceIte]
      generalize τ r = idx at hne ⊢
      fin_cases idx <;> simp at hne ⊢
  dsimp only [toRedParam23, toRedParamF4, redStep2]
  simp only [stepParamF4_apply_two, hflp]
  generalize τ.symm 2 = k₂
  fin_cases k₂ <;> rfl

private lemma swap02_eq_swap02Fin3 (k : Fin 3) :
    Equiv.swap (0 : Fin 3) 2 k = swap02Fin3 k := by
  fin_cases k <;> rfl

private lemma mul_swap02_symm_two (τ : Equiv.Perm (Fin 3)) :
    (τ * Equiv.swap 0 2).symm 2 = swap02Fin3 (τ.symm 2) := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, ← swap02_eq_swap02Fin3,
    Equiv.swap_apply_self, Equiv.apply_symm_apply]

private lemma stepParam23_one_012 (c : Fin 6) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let p : FundSysParamF4 := ⟨c, u₀, u₁, u₂, u₃, τ⟩
    let p' := stepParamF4 2 (stepParamF4 3 p)
    toRedParam23 p' = redStep23 (toRedParam23 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 (!p.2.2.2.2.1) p.2.2.2.2.2
      else (p.2.2.1, p.2.2.2.1, !p.2.2.2.2.1, p.2.2.2.2.2) := by
  dsimp only
  rw [stepParamF4_two_red, toRedParamF4_step3]
  simp only [toRedParam23, toRedParamF4, redStep23, redStep3, isToggle3, toggleEps,
    stepParamF4_apply_three, stepParamF4_apply_two, vec3_eq_get3]
  rcases hc with rfl | rfl | rfl <;> cases u₀ <;> cases ha₁ : get3 u₁ u₂ u₃ (τ 0) <;>
    cases ha₂ : get3 u₁ u₂ u₃ (τ 1) <;> cases ha₃ : get3 u₁ u₂ u₃ (τ 2) <;>
    simp [mul_swap02_symm_two]

private lemma stepParam23_one_345 (c : Fin 6) (hc : c = 3 ∨ c = 4 ∨ c = 5)
    (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let p : FundSysParamF4 := ⟨c, u₀, u₁, u₂, u₃, τ⟩
    let p' := stepParamF4 2 (stepParamF4 3 p)
    toRedParam23 p' = redStep23 (toRedParam23 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 (!p.2.2.2.2.1) p.2.2.2.2.2
      else (p.2.2.1, p.2.2.2.1, !p.2.2.2.2.1, p.2.2.2.2.2) := by
  dsimp only
  rw [stepParamF4_two_red, toRedParamF4_step3]
  simp only [toRedParam23, toRedParamF4, redStep23, redStep3, isToggle3, toggleEps,
    stepParamF4_apply_three, stepParamF4_apply_two, vec3_eq_get3]
  rcases hc with rfl | rfl | rfl <;> cases u₀ <;> cases ha₁ : get3 u₁ u₂ u₃ (τ 0) <;>
    cases ha₂ : get3 u₁ u₂ u₃ (τ 1) <;> cases ha₃ : get3 u₁ u₂ u₃ (τ 2) <;>
    simp

private lemma stepParam23_one (p : FundSysParamF4) :
    let p' := stepParamF4 2 (stepParamF4 3 p)
    toRedParam23 p' = redStep23 (toRedParam23 p) ∧
    p'.2.2 = if isToggle3 (toRedParamF4 p)
      then toggleEps p.2.2.1 p.2.2.2.1 (!p.2.2.2.2.1) p.2.2.2.2.2
      else (p.2.2.1, p.2.2.2.1, !p.2.2.2.2.1, p.2.2.2.2.2) := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  fin_cases c <;> first
    | exact stepParam23_one_012 _ (by decide) u₀ u₁ u₂ u₃ τ
    | exact stepParam23_one_345 _ (by decide) u₀ u₁ u₂ u₃ τ

private lemma stepParam23_iterate (n : ℕ) (p : FundSysParamF4) :
    let pn := ((stepParamF4 2 ∘ stepParamF4 3)^[n]) p
    let u₃n := if n % 2 == 1 then !p.2.2.2.2.1 else p.2.2.2.2.1
    toRedParam23 pn = (redStep23^[n]) (toRedParam23 p) ∧
    pn.2.2 = if toggleCount23 n (toRedParam23 p)
      then toggleEps p.2.2.1 p.2.2.2.1 u₃n p.2.2.2.2.2
      else (p.2.2.1, p.2.2.2.1, u₃n, p.2.2.2.2.2) := by
  induction n generalizing p with
  | zero => simp [toggleCount23]
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    obtain ⟨hr1, he1⟩ := stepParam23_one p
    obtain ⟨hrn, hen⟩ := ih (stepParamF4 2 (stepParamF4 3 p))
    rw [hr1] at hrn hen
    refine ⟨hrn, ?_⟩
    rw [hen, he1]
    clear hr1 he1
    have hmod : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
      cases Nat.mod_two_eq_zero_or_one n with
      | inl h => simp [Nat.add_mod, h]
      | inr h => simp [Nat.add_mod, h]
    rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
    dsimp only [toRedParam23] at hrn hen ⊢
    simp only [toggleCount23, hmod]
    clear hmod
    by_cases h1 : isToggle3 (toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩) = true <;>
      by_cases h2 :
        toggleCount23 n (redStep23 (τ.symm 2, toRedParamF4 ⟨c, u₀, u₁, u₂, u₃, τ⟩)) = true <;>
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [h1, h2, h, toggleEps, Bool.not_not, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma genF4_two_mul_three_iterate (n : ℕ) (p : FundSysParamF4) :
    (((genF4 K 2 * genF4 K 3)^[n]) ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 =
    paramToFundSysF4 K (((stepParamF4 2 ∘ stepParamF4 3)^[n]) p) := by
  refine perm_iterate_param K (genF4 K 2 * genF4 K 3)
    (stepParamF4 2 ∘ stepParamF4 3) (fun q ↦ ?_) n p
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [show (genF4 K 3 ⟨paramToFundSysF4 K q, _⟩) =
        ⟨paramToFundSysF4 K (stepParamF4 3 q), paramToFundSysF4_mem_fundamentalSystemsF4 K _⟩
      from Subtype.ext (reflectionFinsetF4_paramToFundSysF4 K 3 q)]
  exact reflectionFinsetF4_paramToFundSysF4 K 2 (stepParamF4 3 q)

private lemma genF4_two_mul_three_fix_of_red {n : ℕ} {p : FundSysParamF4}
    (hr : (redStep23^[n]) (toRedParam23 p) = toRedParam23 p)
    (ht : toggleCount23 n (toRedParam23 p) = false)
    (heven : (n % 2 == 1) = false) :
    ((genF4 K 2 * genF4 K 3)^[n]) ⟨paramToFundSysF4 K p,
      paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ =
    ⟨paramToFundSysF4 K p, paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩ := by
  apply Subtype.ext
  rw [genF4_two_mul_three_iterate]
  congr 1
  obtain ⟨hrn, hen⟩ := stepParam23_iterate n p
  rw [hr] at hrn
  rw [ht, heven] at hen
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  rcases hpn : ((stepParamF4 2 ∘ stepParamF4 3)^[n]) ⟨c, u₀, u₁, u₂, u₃, τ⟩ with
    ⟨c', u'₀, u'₁, u'₂, u'₃, τ'⟩
  rw [hpn] at hrn hen
  simp only [Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at hen
  rcases hen with ⟨rfl, rfl, rfl, rfl⟩
  simp only [toRedParam23, toRedParamF4, Prod.mk.injEq] at hrn
  rcases hrn with ⟨_, rfl, rfl, _⟩
  rfl

private lemma redStep23_iterate12 (k₂ : Fin 3) (r : RedParamF4) :
    (redStep23^[12]) (k₂, r) = (k₂, r) ∧ toggleCount23 12 (k₂, r) = false := by
  rcases r with ⟨c, a₀, a₁, a₂, a₃⟩
  fin_cases k₂ <;> fin_cases c <;> cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
    exact ⟨by decide, by decide⟩

/-- The product $\widehat{r}_{\varepsilon_3} \cdot \widehat{r}_\gamma$ (`genF4 K 2 * genF4 K 3`)
has order `12` in the super Weyl group of $F(4)$ by the sign-exchange symmetry with
$\widehat{r}_\delta \cdot \widehat{r}_\gamma$. -/
theorem orderOf_genF4_two_mul_three :
    orderOf (genF4 K 2 * genF4 K 3) = 12 := by
  have hsym1 : (1 : Equiv.Perm (Fin 3)).symm 2 = 2 := rfl
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genF4 K 2 * genF4 K 3) (by decide)
    (fun F ↦ ?_) (fun p hp hp_dvd ↦ ?_)
  · rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨q, hq⟩
    have hF : F = ⟨paramToFundSysF4 K q, paramToFundSysF4_mem_fundamentalSystemsF4 K q⟩ :=
      Subtype.ext hq.symm
    subst hF
    obtain ⟨h12, ht12⟩ := redStep23_iterate12 (q.2.2.2.2.2.symm 2) (toRedParamF4 q)
    exact genF4_two_mul_three_fix_of_red K h12 ht12 rfl
  · have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hp_dvd
    interval_cases p <;> try (exfalso; revert hp hp_dvd; decide)
    · refine exists_ne_of_param_ne K _ 6 ⟨0, true, true, true, true, 1⟩ fun h' ↦ ?_
      rw [genF4_two_mul_three_iterate] at h'
      have hred := congrArg toRedParam23 (paramToFundSysF4_injective K h')
      rw [(stepParam23_iterate 6 _).1] at hred
      dsimp only [toRedParam23, toRedParamF4, Equiv.Perm.one_apply] at hred
      rw [hsym1] at hred
      revert hred; decide
    · refine exists_ne_of_param_ne K _ 4 ⟨1, true, false, false, true, 1⟩ fun h' ↦ ?_
      rw [genF4_two_mul_three_iterate] at h'
      have hred := congrArg toRedParam23 (paramToFundSysF4_injective K h')
      rw [(stepParam23_iterate 4 _).1] at hred
      dsimp only [toRedParam23, toRedParamF4, Equiv.Perm.one_apply] at hred
      rw [hsym1] at hred
      revert hred; decide

/-- The product $\widehat{r}_{\varepsilon_1 - \varepsilon_2} \cdot
\widehat{r}_{\varepsilon_3 - \varepsilon_1}$ (`genF4 K 0 * genF4 K 1`) has order `3`. -/
theorem orderOf_genF4_zero_mul_one :
    orderOf (genF4 K 0 * genF4 K 1) = 3 := by
  have hstep : ∀ p : FundSysParamF4,
      ((genF4 K 0 * genF4 K 1) ⟨paramToFundSysF4 K p,
        paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 =
      paramToFundSysF4 K (stepParamF4 0 (stepParamF4 1 p)) := by
    intro p
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show (genF4 K 1 ⟨paramToFundSysF4 K p, _⟩) =
          ⟨paramToFundSysF4 K (stepParamF4 1 p), paramToFundSysF4_mem_fundamentalSystemsF4 K _⟩
        from Subtype.ext (reflectionFinsetF4_paramToFundSysF4 K 1 p)]
    exact reflectionFinsetF4_paramToFundSysF4 K 0 (stepParamF4 1 p)
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genF4 K 0 * genF4 K 1) (by decide)
    (fun F ↦ ?_) (fun p hp hp_dvd ↦ ?_)
  · rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨q, hq⟩
    have hF : F = ⟨paramToFundSysF4 K q, paramToFundSysF4_mem_fundamentalSystemsF4 K q⟩ :=
      Subtype.ext hq.symm
    subst hF
    apply Subtype.ext
    rw [perm_iterate_param K (genF4 K 0 * genF4 K 1) (stepParamF4 0 ∘ stepParamF4 1) hstep 3 q]
    congr 1
    rcases q with ⟨c, u₀, u₁, u₂, u₃, τ⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      stepParamF4_apply_zero, stepParamF4_apply_one, Prod.mk.injEq, true_and]
    ext x
    fin_cases x <;> dsimp [Equiv.Perm.coe_mul] <;> generalize τ _ = y <;> fin_cases y <;> rfl
  · have hp_le : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd
    interval_cases p <;> try (exfalso; revert hp hp_dvd; decide)
    refine exists_ne_of_param_ne K _ 1 ⟨0, true, true, true, true, 1⟩ fun h' ↦ ?_
    rw [perm_iterate_param K (genF4 K 0 * genF4 K 1)
      (stepParamF4 0 ∘ stepParamF4 1) hstep 1 _] at h'
    have hq := paramToFundSysF4_injective K h'
    revert hq; decide

/-- The product $\widehat{r}_{\varepsilon_3 - \varepsilon_1} \cdot \widehat{r}_{\varepsilon_3}$
(`genF4 K 1 * genF4 K 2`) has order `4`. -/
theorem orderOf_genF4_one_mul_two :
    orderOf (genF4 K 1 * genF4 K 2) = 4 := by
  have hstep : ∀ p : FundSysParamF4,
      ((genF4 K 1 * genF4 K 2) ⟨paramToFundSysF4 K p,
        paramToFundSysF4_mem_fundamentalSystemsF4 K p⟩).1 =
      paramToFundSysF4 K (stepParamF4 1 (stepParamF4 2 p)) := by
    intro p
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show (genF4 K 2 ⟨paramToFundSysF4 K p, _⟩) =
          ⟨paramToFundSysF4 K (stepParamF4 2 p), paramToFundSysF4_mem_fundamentalSystemsF4 K _⟩
        from Subtype.ext (reflectionFinsetF4_paramToFundSysF4 K 2 p)]
    exact reflectionFinsetF4_paramToFundSysF4 K 1 (stepParamF4 2 p)
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genF4 K 1 * genF4 K 2) (by decide)
    (fun F ↦ ?_) (fun p hp hp_dvd ↦ ?_)
  · rcases (mem_fundamentalSystemsF4 K).mp F.2 with ⟨q, hq⟩
    have hF : F = ⟨paramToFundSysF4 K q, paramToFundSysF4_mem_fundamentalSystemsF4 K q⟩ :=
      Subtype.ext hq.symm
    subst hF
    apply Subtype.ext
    rw [perm_iterate_param K (genF4 K 1 * genF4 K 2) (stepParamF4 1 ∘ stepParamF4 2) hstep 4 q]
    congr 1
    rcases q with ⟨c, u₀, u₁, u₂, u₃, τ⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      stepParamF4_apply_one, stepParamF4_apply_two, Bool.not_not, Prod.mk.injEq, true_and]
    ext x
    fin_cases x <;> dsimp [Equiv.Perm.coe_mul] <;> generalize τ _ = y <;> fin_cases y <;> rfl
  · have hp_le : p ≤ 4 := Nat.le_of_dvd (by decide) hp_dvd
    interval_cases p <;> try (exfalso; revert hp hp_dvd; decide)
    refine exists_ne_of_param_ne K _ 2 ⟨0, true, true, true, true, 1⟩ fun h' ↦ ?_
    rw [perm_iterate_param K (genF4 K 1 * genF4 K 2)
      (stepParamF4 1 ∘ stepParamF4 2) hstep 2 _] at h'
    have hq := paramToFundSysF4_injective K h'
    revert hq; decide

private lemma orderOf_genF4_comm {i j : Fin 5} (hij : i ≠ j)
    (hcomm : ∀ F : Finset (Fin 4 → K),
      reflectionFinsetF4 K i (reflectionFinsetF4 K j F) =
        reflectionFinsetF4 K j (reflectionFinsetF4 K i F)) :
    orderOf (genF4 K i * genF4 K j) = 2 := by
  have hmul_comm : genF4 K i * genF4 K j = genF4 K j * genF4 K i := by
    ext F : 1; exact Subtype.ext (hcomm F.1)
  have hsq : (genF4 K i * genF4 K j) ^ 2 = 1 := by
    calc (genF4 K i * genF4 K j) ^ 2
        = (genF4 K i * genF4 K j) * (genF4 K i * genF4 K j) := sq _
      _ = genF4 K i * (genF4 K j * genF4 K i) * genF4 K j := by simp only [mul_assoc]
      _ = genF4 K i * (genF4 K i * genF4 K j) * genF4 K j := by rw [← hmul_comm]
      _ = (genF4 K i * genF4 K i) * (genF4 K j * genF4 K j) := by simp only [mul_assoc]
      _ = 1 := by rw [genF4_inv, genF4_inv, mul_one]
  have hdvd : orderOf (genF4 K i * genF4 K j) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf (genF4 K i * genF4 K j) ≠ 1 := by
    intro h1
    have hmul1 : genF4 K i * genF4 K j = 1 := orderOf_eq_one_iff.mp h1
    have heq : genF4 K i = genF4 K j := by
      calc genF4 K i = genF4 K i * (genF4 K j * genF4 K j) := by rw [genF4_inv, mul_one]
        _ = (genF4 K i * genF4 K j) * genF4 K j := (mul_assoc _ _ _).symm
        _ = genF4 K j := by rw [hmul1, one_mul]
    exact hij (genF4_injective K heq)
  have hle : orderOf (genF4 K i * genF4 K j) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (genF4 K i * genF4 K j) <;> simp_all

theorem orderOf_genF4_zero_mul_two : orderOf (genF4 K 0 * genF4 K 2) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) F

theorem orderOf_genF4_zero_mul_three : orderOf (genF4 K 0 * genF4 K 3) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm_odd
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) (by simp [bilinFormF4_apply]) F

theorem orderOf_genF4_zero_mul_four : orderOf (genF4 K 0 * genF4 K 4) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) F

theorem orderOf_genF4_one_mul_three : orderOf (genF4 K 1 * genF4 K 3) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm_odd
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) (by simp [bilinFormF4_apply]) F

theorem orderOf_genF4_one_mul_four : orderOf (genF4 K 1 * genF4 K 4) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) F

theorem orderOf_genF4_two_mul_four : orderOf (genF4 K 2 * genF4 K 4) = 2 :=
  orderOf_genF4_comm K (by decide) fun F ↦
    LieSuperalgebra.evenRootReflectionFinset_comm
      (bilinFormF4_isSymm K) (by simp [bilinFormF4_apply]) F

end OrbitOrders

/-! ### Coxeter matrix and Coxeter graph of $\widehat{\mathscr{C}}(F(4))$ -/

section CoxeterGraph

/-- The $5 \times 5$ Coxeter matrix of the super Weyl group of $F(4)$, corresponding to the
linear path graph $r_1 - r_2 \overset{4}{-} r_3 \overset{12}{-} r_4 \overset{12}{-} r_5$. -/
@[expose] def coxeterMatrixF4 : CoxeterMatrix (Fin 5) where
  M := ![
    ![1, 3, 2, 2, 2],
    ![3, 1, 4, 2, 2],
    ![2, 4, 1, 12, 2],
    ![2, 2, 12, 1, 12],
    ![2, 2, 2, 12, 1]]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The Coxeter graph of $F(4)$ as a `SimpleGraph (Fin 5)` (the 5-vertex path graph
`0 - 1 - 2 - 3 - 4`). -/
@[expose] def coxeterGraphF4 : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨fun i j h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- The `CoxeterMatrix.graph` of `coxeterMatrixF4` is `coxeterGraphF4`. -/
theorem coxeterMatrixF4_graph : coxeterMatrixF4.graph = coxeterGraphF4 := by
  ext i j; rw [CoxeterMatrix.graph_adj]
  fin_cases i <;> fin_cases j <;> simp [coxeterMatrixF4, coxeterGraphF4]

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

private lemma orderOf_genF4_symm (i j : Fin 5) :
    orderOf (genF4 K j * genF4 K i) = orderOf (genF4 K i * genF4 K j) := by
  have hinv : (genF4 K j * genF4 K i)⁻¹ = genF4 K i * genF4 K j := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (genF4_inv K i),
      inv_eq_of_mul_eq_one_right (genF4_inv K j)]
  rw [← orderOf_inv, hinv]

/-- The Coxeter matrix `coxeterMatrixOfInvolutions (genF4 K)` of the super Weyl group of $F(4)$
equals `coxeterMatrixF4`. -/
theorem coxeterMatrixOfInvolutions_genF4_eq :
    LieSuperalgebra.coxeterMatrixOfInvolutions (genF4 K) (genF4_inv K) (genF4_injective K) =
      coxeterMatrixF4 := by
  ext i j; rw [LieSuperalgebra.coxeterMatrixOfInvolutions_apply]
  fin_cases i <;> fin_cases j
  · simp [genF4_inv, coxeterMatrixF4]
  · exact orderOf_genF4_zero_mul_one K
  · exact orderOf_genF4_zero_mul_two K
  · exact orderOf_genF4_zero_mul_three K
  · exact orderOf_genF4_zero_mul_four K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_zero_mul_one K
  · simp [genF4_inv, coxeterMatrixF4]
  · exact orderOf_genF4_one_mul_two K
  · exact orderOf_genF4_one_mul_three K
  · exact orderOf_genF4_one_mul_four K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_zero_mul_two K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_one_mul_two K
  · simp [genF4_inv, coxeterMatrixF4]
  · exact orderOf_genF4_two_mul_three K
  · exact orderOf_genF4_two_mul_four K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_zero_mul_three K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_one_mul_three K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_two_mul_three K
  · simp [genF4_inv, coxeterMatrixF4]
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_four_mul_three K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_zero_mul_four K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_one_mul_four K
  · rw [orderOf_genF4_symm]; exact orderOf_genF4_two_mul_four K
  · exact orderOf_genF4_four_mul_three K
  · simp [genF4_inv, coxeterMatrixF4]

/-- The Coxeter graph of the super Weyl group $\widehat{\mathscr{C}}(F(4))$ equals
`coxeterGraphF4`. -/
theorem coxeterGraphF4_eq :
    (LieSuperalgebra.coxeterMatrixOfInvolutions (genF4 K) (genF4_inv K)
      (genF4_injective K)).graph = coxeterGraphF4 := by
  rw [coxeterMatrixOfInvolutions_genF4_eq K, coxeterMatrixF4_graph]

/-- The canonical surjective group homomorphism from the Coxeter group of `coxeterMatrixF4` onto
the super Weyl group `superWeylGroupF4 K`. -/
noncomputable def coxeterQuotientF4 :
    coxeterMatrixF4.Group →* superWeylGroupF4 K :=
  coxeterMatrixF4.toCoxeterSystem.lift
    ⟨fun i ↦ ⟨genF4 K i, Subgroup.subset_closure ⟨i, rfl⟩⟩, fun i j ↦ by
      have hlift := LieSuperalgebra.isLiftable_of_involutions (genF4 K) (genF4_inv K)
        (genF4_injective K) i j
      rw [coxeterMatrixOfInvolutions_genF4_eq K] at hlift
      exact Subtype.ext hlift⟩

/-- The Coxeter group quotient homomorphism `coxeterQuotientF4 K` onto `superWeylGroupF4 K` is
surjective. -/
theorem coxeterQuotientF4_surjective : Function.Surjective (coxeterQuotientF4 K) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro ⟨x, hx⟩ _
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    exact ⟨coxeterMatrixF4.simple i,
      CoxeterSystem.lift_apply_simple (G := superWeylGroupF4 K)
        coxeterMatrixF4.toCoxeterSystem _ i⟩
  | one => exact ⟨1, map_one _⟩
  | mul a b ha hb iha ihb =>
    rcases iha trivial with ⟨ga, hga⟩
    rcases ihb trivial with ⟨gb, hgb⟩
    exact ⟨ga * gb, by rw [map_mul, hga, hgb]; rfl⟩
  | inv a ha iha =>
    rcases iha trivial with ⟨ga, hga⟩
    exact ⟨ga⁻¹, by rw [map_inv, hga]; rfl⟩

/-- **Theorem 3.1** (Shen–Tan, `arXiv:2603.28312v2`, Section 3.2):
The super Weyl group $\widehat{\mathscr{C}}(F(4))$ generated by
$\widehat{r}_{\varepsilon_1-\varepsilon_2}, \widehat{r}_{\varepsilon_3-\varepsilon_1},
\widehat{r}_{\varepsilon_3}$,
$\widehat{r}_{\frac{1}{2}(\delta+\varepsilon_1+\varepsilon_2+\varepsilon_3)}$,
and $\widehat{r}_\delta$ has Coxeter matrix `coxeterMatrixF4` with path Coxeter graph
`coxeterGraphF4` (`0 - 1 - 2 - 3 - 4` and edge labels `3, 4, 12, 12`), and receives a canonical
surjective Coxeter group quotient homomorphism `coxeterQuotientF4 K`. -/
theorem thm_excep_f :
    LieSuperalgebra.coxeterMatrixOfInvolutions (genF4 K) (genF4_inv K) (genF4_injective K) =
      coxeterMatrixF4 ∧
    (LieSuperalgebra.coxeterMatrixOfInvolutions (genF4 K) (genF4_inv K)
      (genF4_injective K)).graph = coxeterGraphF4 ∧
    coxeterMatrixF4 0 1 = 3 ∧
    coxeterMatrixF4 1 2 = 4 ∧
    coxeterMatrixF4 2 3 = 12 ∧
    coxeterMatrixF4 3 4 = 12 ∧
    Function.Surjective (coxeterQuotientF4 K) :=
  ⟨coxeterMatrixOfInvolutions_genF4_eq K, coxeterGraphF4_eq K, rfl, rfl, rfl, rfl,
    coxeterQuotientF4_surjective K⟩

end CoxeterGraph

end Papers.arxiv_2603_28312
