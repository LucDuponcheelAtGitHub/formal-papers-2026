module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.ConservativeExtension

/-!
# Henkin Witness Tower and Finite-Stage Pullbacks

This module defines the `ℕ`-indexed witness tower (`PrefixW`, `StepW`, `HenkinWitness`),
language embeddings (`embStep`, `embLe`, `toInfHom`), conservative pullback lemmas for finite
stages, and finite nonempty disjunctions (`foldOr`) supporting **Lemma 4.16**.

## Main declarations

- `PrefixW`, `StepW`, `HenkinWitness`: witness hierarchy over an arbitrary first-order language `L`.
- `prefixToWitness`, `prefixOfLt`, `prefixMono`, `embStep`, `embLe`, `toInfHom`: canonical maps.
- `ndqf_of_mapLang_toInfHom`, `ndqf_of_mapLang_embStep`: conservative pullback along stage maps.
- `foldOr`: right-associated nonempty finite disjunctions with derivability subset monotonicity.

## Source correspondence

`QLETF+.tex`:
- **Section 4.4**, **Lemma 4.16** (lines 2814–3029): witness-language tower
  generalized to arbitrary-cardinality languages.
-/

universe u v w w' u' v'

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section WitnessTower
variable {L : Language.{u, v}}

private local instance instInfiniteWithConstsWitnessTower (L₀ : Language.{u', v'})
    [Infinite L₀.Constants] (W : Type w) : Infinite (L₀[[W]]).Constants :=
  Infinite.of_injective Sum.inl Sum.inl_injective

/-- Stage-`n` prefix of witnesses added in the Lindenbaum construction for `L`. -/
@[expose] def PrefixW (L : Language.{u, v}) : ℕ → Type (max u v)
  | 0 => PEmpty
  | n + 1 => PrefixW L n ⊕ Option (Bool × ℕ × QFormula (L[[PrefixW L n]]))

/-- Fresh witness type added at stage `n`. -/
abbrev StepW (L : Language.{u, v}) (n : ℕ) : Type (max u v) :=
  Option (Bool × ℕ × QFormula (L[[PrefixW L n]]))

/-- Total witness type `Σ n : ℕ, StepW L n` for the arbitrary-cardinality Lindenbaum extension. -/
abbrev HenkinWitness (L : Language.{u, v}) : Type (max u v) := Σ n : ℕ, StepW L n

instance instInfiniteHenkinWitness (L : Language.{u, v}) : Infinite (HenkinWitness L) :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨n, none⟩) fun _ _ h ↦ congrArg Sigma.fst h

/-- Canonical injection from stage-`n` prefix witnesses to `HenkinWitness L`. -/
@[expose] def prefixToWitness : ∀ {n : ℕ}, PrefixW L n → HenkinWitness L
  | 0, p => PEmpty.elim p
  | _ + 1, .inl p => prefixToWitness p
  | n + 1, .inr w => ⟨n, w⟩

private lemma prefixToWitness_fst_lt : ∀ {n : ℕ} (p : PrefixW L n), (prefixToWitness p).1 < n
  | 0, p => PEmpty.elim p
  | _ + 1, .inl p => Nat.lt_succ_of_lt (prefixToWitness_fst_lt p)
  | n + 1, .inr _ => Nat.lt_succ_self n

/-- Injectivity of `prefixToWitness` at every finite stage `n`. -/
theorem prefixToWitness_injective :
    ∀ {n : ℕ}, Function.Injective (prefixToWitness (L := L) (n := n))
  | 0, p, _, _ => PEmpty.elim p
  | _ + 1, .inl _, .inl _, h => congrArg Sum.inl (prefixToWitness_injective h)
  | _ + 1, .inl p₁, .inr _, h =>
    absurd (congrArg Sigma.fst h) (Nat.ne_of_lt (prefixToWitness_fst_lt p₁))
  | _ + 1, .inr _, .inl p₂, h =>
    absurd (congrArg Sigma.fst h).symm (Nat.ne_of_lt (prefixToWitness_fst_lt p₂))
  | _ + 1, .inr _, .inr _, h => congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- Embed a stage-`m` witness (`m < n`) into `PrefixW L n`. -/
@[expose] def prefixOfLt : ∀ {n m : ℕ}, m < n → StepW L m → PrefixW L n
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h, w => if heq : m = n then .inr (heq ▸ w) else
    .inl (prefixOfLt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) heq) w)

private lemma prefixToWitness_prefixOfLt :
    ∀ {n m : ℕ} (h : m < n) (w : StepW L m), prefixToWitness (prefixOfLt h w) = ⟨m, w⟩
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h, w => by
    by_cases heq : m = n
    · subst heq; simp [prefixOfLt, prefixToWitness]
    · simp [prefixOfLt, heq, prefixToWitness, prefixToWitness_prefixOfLt]

/-- Monotone embedding `PrefixW L n → PrefixW L m` for `n ≤ m`. -/
@[expose] def prefixMono {n : ℕ} : ∀ {m : ℕ}, n ≤ m → PrefixW L n → PrefixW L m
  | 0, h, p => (Nat.le_zero.mp h) ▸ p
  | m + 1, h, p => if heq : n = m + 1 then heq ▸ p else
    .inl (prefixMono (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h heq)) p)

private lemma prefixToWitness_prefixMono {n : ℕ} :
    ∀ {m : ℕ} (h : n ≤ m) (p : PrefixW L n), prefixToWitness (prefixMono h p) = prefixToWitness p
  | 0, h, p => by obtain rfl : n = 0 := Nat.le_zero.mp h; rfl
  | m + 1, h, p => by
    by_cases heq : n = m + 1
    · subst heq; simp [prefixMono]
    · simp [prefixMono, heq, prefixToWitness, prefixToWitness_prefixMono]

/-- Stage-`n` to stage-`(n + 1)` language inclusion. -/
@[expose] def embStep (n : ℕ) : L[[PrefixW L n]] →ᴸ L[[PrefixW L (n + 1)]] :=
  L.lhomWithConstantsMap Sum.inl

/-- Stage-`n` to stage-`m` (`n ≤ m`) language inclusion. -/
@[expose] def embLe {n m : ℕ} (h : n ≤ m) : L[[PrefixW L n]] →ᴸ L[[PrefixW L m]] :=
  L.lhomWithConstantsMap (prefixMono h)

/-- Stage-`n` to full witness language inclusion `L[[PrefixW L n]] →ᴸ L[[HenkinWitness L]]`. -/
@[expose] def toInfHom (n : ℕ) : L[[PrefixW L n]] →ᴸ L[[HenkinWitness L]] :=
  L.lhomWithConstantsMap prefixToWitness

/-- Compatibility of `toInfHom` with one-step embedding `embStep n`. -/
theorem toInfHom_comp_embStep (n : ℕ) :
    (toInfHom (L := L) (n + 1)).comp (embStep n) = toInfHom n := by
  ext m s
  · cases m with
    | zero => rcases s with c | p <;> rfl
    | succ => rcases s with f | e <;> [rfl; exact PEmpty.elim e]
  · rcases s with R | e <;> [rfl; exact Empty.elim e]

/-- Compatibility of `toInfHom` with monotone embedding `embLe h`. -/
theorem toInfHom_comp_embLe {n m : ℕ} (h : n ≤ m) :
    (toInfHom (L := L) m).comp (embLe h) = toInfHom n := by
  ext k s
  · cases k with
    | zero =>
      rcases s with c | p
      · rfl
      · exact congrArg (L.con : HenkinWitness L → (L[[HenkinWitness L]]).Constants)
          (prefixToWitness_prefixMono h p)
    | succ => rcases s with f | e <;> [rfl; exact PEmpty.elim e]
  · rcases s with R | e <;> [rfl; exact Empty.elim e]

private lemma lhomWithConstantsMap_onFunction_injective {L₀ : Language.{u', v'}}
    {W₁ : Type w} {W₂ : Type w'} {f : W₁ → W₂} (hf : Function.Injective f) :
    Function.Injective (@(L₀.lhomWithConstantsMap f).onFunction 0) := by
  intro x y h; rcases x with c₁ | w₁ <;> rcases y with c₂ | w₂
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (hf (Sum.inr.inj h))

/-- Formula translation along `toInfHom n` is injective. -/
theorem mapLang_toInfHom_injective (n : ℕ) :
    Function.Injective (QFormula.mapLang (toInfHom (L := L) n)) := by
  have hf := lhomWithConstantsMap_onFunction_injective (L₀ := L)
    (prefixToWitness_injective (L := L) (n := n))
  intro A B hAB
  induction A generalizing B with
  | pred P₁ ts₁ =>
    cases B with
    | pred P₂ ts₂ =>
      simp only [QFormula.mapLang_pred, QFormula.pred.injEq] at hAB
      rcases hAB with ⟨rfl, hP, hts⟩
      rcases P₁ with P₁ | e₁ <;> rcases P₂ with P₂ | e₂
      · obtain rfl : P₁ = P₂ := Sum.inl.inj (eq_of_heq hP)
        congr 1; funext i; exact QTerm.mapConst_injective hf (congrFun (eq_of_heq hts) i)
      · exact Empty.elim e₂
      · exact Empty.elim e₁
      · exact Empty.elim e₁
    | _ => cases hAB
  | neg _ ih => cases B <;> first | cases hAB |
    exact congrArg QFormula.neg (ih (QFormula.neg.inj (by simpa using hAB)))
  | con _ ih => cases B <;> first | cases hAB |
    exact congrArg QFormula.con (ih (QFormula.con.inj (by simpa using hAB)))
  | and _ _ i1 i2 => cases B <;> first | cases hAB |
    exact congrArg₂ QFormula.and (i1 (QFormula.and.inj (by simpa using hAB)).1)
      (i2 (QFormula.and.inj (by simpa using hAB)).2)
  | or _ _ i1 i2 => cases B <;> first | cases hAB |
    exact congrArg₂ QFormula.or (i1 (QFormula.or.inj (by simpa using hAB)).1)
      (i2 (QFormula.or.inj (by simpa using hAB)).2)
  | all x _ ih => cases B <;> first | cases hAB |
    exact (by obtain ⟨rfl, hB⟩ := QFormula.all.inj (by simpa using hAB); exact congrArg _ (ih hB))
  | ex x _ ih => cases B <;> first | cases hAB |
    exact (by obtain ⟨rfl, hB⟩ := QFormula.ex.inj (by simpa using hAB); exact congrArg _ (ih hB))

private lemma exists_stage_qterm (t : QTerm (L[[HenkinWitness L]])) :
    ∃ k : ℕ, ∃ t₀ : QTerm (L[[PrefixW L k]]), t₀.mapConst (@(toInfHom k).onFunction 0) = t := by
  cases t with
  | var x => exact ⟨0, .var x, rfl⟩
  | const c =>
    rcases c with c₀ | ⟨m, w⟩
    · exact ⟨0, .const (Sum.inl c₀), rfl⟩
    · refine ⟨m + 1, .const (Sum.inr (prefixOfLt (Nat.lt_succ_self m) w)), ?_⟩
      change QTerm.const (L.con (prefixToWitness (prefixOfLt (Nat.lt_succ_self m) w))) =
        QTerm.const (L.con (⟨m, w⟩ : HenkinWitness L))
      rw [prefixToWitness_prefixOfLt]

/-- Every formula over `L[[HenkinWitness L]]` originates at some finite stage `k`. -/
theorem exists_stage_qformula (B : QFormula (L[[HenkinWitness L]])) :
    ∃ k : ℕ, ∃ B₀ : QFormula (L[[PrefixW L k]]), B₀.mapLang (toInfHom k) = B := by
  induction B with
  | pred P ts =>
    rcases P with P₀ | e
    · choose kf tf htf using fun i ↦ exists_stage_qterm (ts i)
      refine ⟨Finset.univ.sup kf,
        QFormula.pred ((L.lhomWithConstants (PrefixW L _)).onRelation P₀) fun i ↦
          (tf i).mapConst (@(embLe (Finset.le_sup (Finset.mem_univ i))).onFunction 0), ?_⟩
      rw [QFormula.mapLang_pred]; congr 1; funext i; rw [QTerm.mapConst_comp]
      have hc : @(toInfHom (L := L) _).onFunction 0 ∘
          @(embLe (Finset.le_sup (Finset.mem_univ i))).onFunction 0 =
          @(toInfHom (L := L) (kf i)).onFunction 0 :=
        funext fun c ↦ congrFun (congrArg (fun ϕ : L[[PrefixW L (kf i)]] →ᴸ _ ↦ @ϕ.onFunction 0)
          (toInfHom_comp_embLe _)) c
      rw [hc, htf i]
    · exact Empty.elim e
  | neg _ ih => rcases ih with ⟨k, B₀, rfl⟩; exact ⟨k, B₀.neg, rfl⟩
  | con _ ih => rcases ih with ⟨k, B₀, rfl⟩; exact ⟨k, B₀.con, rfl⟩
  | and _ _ i1 i2 =>
    rcases i1 with ⟨k₁, A₀, rfl⟩; rcases i2 with ⟨k₂, B₀, rfl⟩
    exact ⟨max k₁ k₂,
      (A₀.mapLang (embLe (le_max_left k₁ k₂))).and (B₀.mapLang (embLe (le_max_right k₁ k₂))),
      by simp only [QFormula.mapLang_and, QFormula.mapLang_comp, toInfHom_comp_embLe]⟩
  | or _ _ i1 i2 =>
    rcases i1 with ⟨k₁, A₀, rfl⟩; rcases i2 with ⟨k₂, B₀, rfl⟩
    exact ⟨max k₁ k₂,
      (A₀.mapLang (embLe (le_max_left k₁ k₂))).or (B₀.mapLang (embLe (le_max_right k₁ k₂))),
      by simp only [QFormula.mapLang_or, QFormula.mapLang_comp, toInfHom_comp_embLe]⟩
  | all x _ ih => rcases ih with ⟨k, B₀, rfl⟩; exact ⟨k, B₀.all x, rfl⟩
  | ex x _ ih => rcases ih with ⟨k, B₀, rfl⟩; exact ⟨k, B₀.ex x, rfl⟩

/-- Every finite set of formulas over `L[[HenkinWitness L]]` originates at a common stage `k`. -/
theorem exists_stage_finite {S : Set (QFormula (L[[HenkinWitness L]]))} (hS : S.Finite) :
    ∃ k : ℕ, ∀ B ∈ S, ∃ B₀ : QFormula (L[[PrefixW L k]]), B₀.mapLang (toInfHom k) = B := by
  refine Set.Finite.induction_on (motive := fun T _ ↦
    ∃ k : ℕ, ∀ B ∈ T, ∃ B₀ : QFormula (L[[PrefixW L k]]), B₀.mapLang (toInfHom k) = B) S hS
    ⟨0, by simp⟩ fun {B T} _ _ ih ↦ ?_
  rcases exists_stage_qformula B with ⟨k₁, B₀, rfl⟩; rcases ih with ⟨k₂, hT⟩
  refine ⟨max k₁ k₂, fun C hC ↦ (Set.mem_insert_iff.mp hC).elim
    (fun e ↦ ⟨B₀.mapLang (embLe (le_max_left _ _)),
      by rw [e, QFormula.mapLang_comp, toInfHom_comp_embLe]⟩)
    fun hCT ↦ let ⟨C₀, hCe⟩ := hT C hCT
      ⟨C₀.mapLang (embLe (le_max_right _ _)),
        by rw [QFormula.mapLang_comp, toInfHom_comp_embLe, hCe]⟩⟩

private def splitWitness (k : ℕ) (x : HenkinWitness L) :
    PrefixW L k ⊕ { y : HenkinWitness L // k ≤ y.1 } :=
  if h : x.1 < k then .inl (prefixOfLt h x.2) else .inr ⟨x, Nat.le_of_not_lt h⟩

private lemma splitWitness_prefixToWitness (k : ℕ) (p : PrefixW L k) :
    splitWitness k (prefixToWitness p) = .inl p := by
  have hlt := prefixToWitness_fst_lt p
  dsimp only [splitWitness]; simp only [hlt, ↓reduceDIte]
  exact congrArg Sum.inl (prefixToWitness_injective (by
    change prefixToWitness (prefixOfLt hlt (prefixToWitness p).2) = prefixToWitness p
    rw [prefixToWitness_prefixOfLt]))

private lemma splitWitness_injective (k : ℕ) : Function.Injective (splitWitness (L := L) k) := by
  intro x y hxy; dsimp only [splitWitness] at hxy; split_ifs at hxy
  · have h := congrArg prefixToWitness (Sum.inl.inj hxy)
    rw [prefixToWitness_prefixOfLt, prefixToWitness_prefixOfLt] at h
    exact (Sigma.eta x).symm.trans (h.trans (Sigma.eta y))
  · exact congrArg Subtype.val (Sum.inr.inj hxy)

private def infToSplitHom (k : ℕ) :
    L[[HenkinWitness L]] →ᴸ (L[[PrefixW L k]])[[{ y : HenkinWitness L // k ≤ y.1 }]] where
  onFunction {n} g := match n, g with
    | 0, .inl c => .inl (.inl c)
    | 0, .inr x => match splitWitness k x with | .inl p => .inl (.inr p) | .inr y => .inr y
    | _ + 1, .inl f => .inl (.inl f)
    | _ + 1, .inr e => PEmpty.elim e
  onRelation {_} R := match R with | .inl R₀ => .inl (.inl R₀) | .inr e => Empty.elim e

private lemma infToSplitHom_comp_toInfHom (k : ℕ) :
    (infToSplitHom (L := L) k).comp (toInfHom k) =
      (L[[PrefixW L k]]).lhomWithConstants { y : HenkinWitness L // k ≤ y.1 } := by
  ext m s
  · cases m with
    | zero =>
      rcases s with c | p
      · rfl
      · let q : PrefixW L k := p
        have hp := splitWitness_prefixToWitness k q
        change (match splitWitness k (prefixToWitness q) with
          | .inl r => Sum.inl (Sum.inr r) | .inr y => Sum.inr y) = Sum.inl (Sum.inr q)
        rw [hp]
    | succ => rcases s with f | e <;> [rfl; exact PEmpty.elim e]
  · rcases s with R | e <;> [rfl; exact Empty.elim e]

private lemma infToSplitHom_onFunction_injective (k : ℕ) :
    Function.Injective (@(infToSplitHom (L := L) k).onFunction 0) := by
  intro x y h; rcases x with c₁ | x₁ <;> rcases y with c₂ | x₂
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · change Sum.inl (Sum.inl c₁) = (match splitWitness k x₂ with
      | .inl p => Sum.inl (Sum.inr p) | .inr y => Sum.inr y) at h
    cases hs : splitWitness k x₂ <;> rw [hs] at h <;> cases h
  · change (match splitWitness k x₁ with
      | .inl p => Sum.inl (Sum.inr p) | .inr y => Sum.inr y) = Sum.inl (Sum.inl c₂) at h
    cases hs : splitWitness k x₁ <;> rw [hs] at h <;> cases h
  · change (match splitWitness k x₁ with
      | .inl p => Sum.inl (Sum.inr p) | .inr y => Sum.inr y) =
      (match splitWitness k x₂ with
      | .inl p => Sum.inl (Sum.inr p) | .inr y => Sum.inr y) at h
    cases h₁ : splitWitness k x₁ <;> cases h₂ : splitWitness k x₂ <;> rw [h₁, h₂] at h
    · exact congrArg Sum.inr (splitWitness_injective k
        (h₁.trans ((congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))).trans h₂.symm)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (splitWitness_injective k
        (h₁.trans ((congrArg Sum.inr (Sum.inr.inj h)).trans h₂.symm)))

/-- Conservative pullback of `NDQF` along `toInfHom k`. -/
theorem ndqf_of_mapLang_toInfHom [Infinite L.Constants] {k : ℕ}
    {Γ : Set (QFormula (L[[PrefixW L k]]))} {A : QFormula (L[[PrefixW L k]])}
    (h : NDQF (QFormula.mapLang (toInfHom k) '' Γ) (A.mapLang (toInfHom k))) : NDQF Γ A := by
  have h1 := NDQF.mapLang (infToSplitHom k) (infToSplitHom_onFunction_injective k) h
  rw [QFormula.mapLang_comp, infToSplitHom_comp_toInfHom] at h1
  have himg : QFormula.mapLang (infToSplitHom k) '' (QFormula.mapLang (toInfHom k) '' Γ) =
      QFormula.mapLang ((L[[PrefixW L k]]).lhomWithConstants
        { y : HenkinWitness L // k ≤ y.1 }) '' Γ := by
    ext B; simp [QFormula.mapLang_comp, infToSplitHom_comp_toInfHom]
  exact ndqf_of_mapLang_lhomWithConstants (himg ▸ h1)

/-- Conservative pullback of `NDQF` along `embStep n`. -/
theorem ndqf_of_mapLang_embStep [Infinite L.Constants] {n : ℕ}
    {Γ : Set (QFormula (L[[PrefixW L n]]))} {A : QFormula (L[[PrefixW L n]])}
    (h : NDQF (QFormula.mapLang (embStep n) '' Γ) (A.mapLang (embStep n))) : NDQF Γ A := by
  have h1 := NDQF.mapLang (toInfHom (n + 1))
    (lhomWithConstantsMap_onFunction_injective prefixToWitness_injective) h
  rw [QFormula.mapLang_comp, toInfHom_comp_embStep] at h1
  have himg : QFormula.mapLang (toInfHom (n + 1)) '' (QFormula.mapLang (embStep n) '' Γ) =
      QFormula.mapLang (toInfHom n) '' Γ := by
    ext B; simp [QFormula.mapLang_comp, toInfHom_comp_embStep]
  exact ndqf_of_mapLang_toInfHom (himg ▸ h1)

/-- Right-associated nonempty finite disjunction `X ∨ (Y₁ ∨ ... ∨ Yₖ)`. -/
@[expose] def foldOr {L₀ : Language.{u', v'}} : QFormula L₀ → List (QFormula L₀) → QFormula L₀
  | X, [] => X
  | X, Y :: ys => X.or (foldOr Y ys)

@[simp] theorem foldOr_nil {L₀ : Language.{u', v'}} (X : QFormula L₀) : foldOr X [] = X := rfl
@[simp] theorem foldOr_cons {L₀ : Language.{u', v'}} (X Y : QFormula L₀)
    (ys : List (QFormula L₀)) : foldOr X (Y :: ys) = X.or (foldOr Y ys) := rfl

/-- Sentence well-formedness of `foldOr X xs`. -/
theorem isSent_foldOr {L₀ : Language.{u', v'}} {X : QFormula L₀} {xs : List (QFormula L₀)}
    (hX : X.IsSent) (hxs : ∀ Y ∈ xs, Y.IsSent) : (foldOr X xs).IsSent := by
  induction xs generalizing X with
  | nil => exact hX
  | cons Y ys ih =>
    rw [foldOr_cons, QFormula.isSent_or]
    exact ⟨hX, ih (hxs Y List.mem_cons_self) fun Z hZ ↦ hxs Z (List.mem_cons_of_mem _ hZ)⟩

/-- Commutation of `QFormula.mapLang` with `foldOr`. -/
theorem mapLang_foldOr {L₁ : Language.{u', v'}} {L₂ : Language.{w, w'}} (ϕ : L₁ →ᴸ L₂)
    (X : QFormula L₁) (xs : List (QFormula L₁)) :
    (foldOr X xs).mapLang ϕ = foldOr (X.mapLang ϕ) (xs.map (QFormula.mapLang ϕ)) := by
  induction xs generalizing X with
  | nil => rfl | cons Y ys ih => simp only [foldOr_cons, QFormula.mapLang_or, List.map_cons, ih]

/-- Constant avoidance for `foldOr X xs`. -/
theorem consts_foldOr_subset {L₀ : Language.{u', v'}} {X : QFormula L₀}
    {xs : List (QFormula L₀)} {c : L₀.Constants}
    (hcX : c ∉ X.consts) (hcxs : ∀ Y ∈ xs, c ∉ Y.consts) : c ∉ (foldOr X xs).consts := by
  induction xs generalizing X with
  | nil => exact hcX
  | cons Y ys ih =>
    rw [foldOr_cons, QFormula.consts_or]
    exact fun h ↦ h.elim hcX
      (ih (hcxs Y List.mem_cons_self) fun Z hZ ↦ hcxs Z (List.mem_cons_of_mem _ hZ))

private lemma ndqf_mem_foldOr {L₀ : Language.{u', v'}} {Γ : Set (QFormula L₀)}
    {Z W : QFormula L₀} {ws : List (QFormula L₀)} (hmem : Z ∈ W :: ws)
    (hW : ∀ A ∈ W :: ws, A.IsSent) (hZ : NDQF Γ Z) : NDQF Γ (foldOr W ws) := by
  induction ws generalizing W with
  | nil => exact (List.mem_singleton.mp hmem) ▸ hZ
  | cons U us ih =>
    rw [foldOr_cons]; rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact .orIntroLeft (isSent_foldOr (hW U (List.mem_cons_of_mem _ List.mem_cons_self))
        fun A hA ↦ hW A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA))) hZ
    · exact .orIntroRight (hW W List.mem_cons_self)
        (ih hmem' (fun A hA ↦ hW A (List.mem_cons_of_mem _ hA)))

/-- Subset monotonicity of `foldOr` derivability in `NDQF`. -/
theorem ndqf_foldOr_subset {L₀ : Language.{u', v'}} {Γ : Set (QFormula L₀)}
    {X W : QFormula L₀} {xs ws : List (QFormula L₀)}
    (hsub : ∀ Z ∈ X :: xs, Z ∈ W :: ws) (hW : ∀ A ∈ W :: ws, A.IsSent)
    (h : NDQF Γ (foldOr X xs)) : NDQF Γ (foldOr W ws) := by
  induction xs generalizing X Γ with
  | nil => exact ndqf_mem_foldOr (hsub X List.mem_cons_self) hW h
  | cons Y ys ih =>
    rw [foldOr_cons] at h
    refine .orElim h (ndqf_mem_foldOr (hsub X List.mem_cons_self) hW
      (.ax (Set.mem_insert _ _) (hW X (hsub X List.mem_cons_self)))) ?_
    exact ih (fun Z hZ ↦ hsub Z (List.mem_cons_of_mem _ hZ)) (.ax (Set.mem_insert _ _)
      (isSent_foldOr (hW Y (hsub Y (List.mem_cons_of_mem _ List.mem_cons_self)))
        fun Z hZ ↦ hW Z (hsub Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hZ)))))

end WitnessTower
end
end Papers.arxiv_2604_18526
