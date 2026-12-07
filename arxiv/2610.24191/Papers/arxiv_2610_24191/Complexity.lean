module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.MaxCut
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import Papers.arxiv_2610_24191.Basic
public import Papers.arxiv_2610_24191.IncidenceMaxCut

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Computational Hardness of Sign-Invariant Fréchet Means

This file formalizes the computational complexity of computing Fréchet means in the sign-invariant
orbit space $\mathbb{R}^d / \pm$ when the dimension $d$ is part of the input, from Section 2.3
(`CurrentState.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), building on the
oriented incidence matrix and MaxCut recovery theorems in
`Papers.arxiv_2610_24191.IncidenceMaxCut` under standard Lean axioms:

* Decision problem `SignFrechetInstance` with prefix-free unary token encoding
  `encodeSignFrechet`, injectivity `encodeSignFrechet_injective`, language
  `signFrechetMeanLanguage`, quotient Fréchet-mean characterization, and exact combinatorial
  sign-assignment characterization.
* Polynomial-time Karp reduction `maxCutToSignFrechet` from `Computability.maxCutLanguage` to
  `signFrechetMeanLanguage`, establishing unconditional `Computability.IsNPHard`,
  `Computability.InNP`, and `Computability.IsNPComplete`.

## Source correspondence

* `CurrentState.tex`, Section 2.3 (`\label{prop.np hard}`, lines 161–213):
  `intToNatZigzag`, `SignFrechetInstance`, `signFrechetPoint`, `signFrechetTokens`,
  `encodeSignFrechet`, `encodeSignFrechet_injective`, `signFrechetMeanLanguage`,
  `mem_signFrechetMeanLanguage_iff_frechetMeanMetric`,
  `mem_signFrechetMeanLanguage_iff_exists_sign`, `yesWitnessSignFrechet`, `noWitnessSignFrechet`,
  `exists_mem_and_not_mem_signFrechetMeanLanguage`, `maxCutToSignFrechet`,
  `maxCutToSignFrechet_mem_iff`, `computableInPolyTime_maxCutToSignFrechet`,
  `polyTimeManyOneReducible_maxCut_signFrechet`, `signFrechetMeanLanguage_isNPHard`,
  `signFrechetMeanLanguage_inNP`, `signFrechetMeanLanguage_isNPComplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24191

open Computability

/-! ## Polynomial-Time Reduction from MaxCut and NP-Completeness of Sign Fréchet Means -/

section SignFrechetComplexity

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pnth {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_eq_true_iff (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false = true ↔ G.2.Adj i j := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ x : Fin n, f x = g x.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr, List.flatMap_map]
  exact List.flatMap_congr fun x _ ↦ h x

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ x : Fin n, f x = g x.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr, List.map_map]
  exact List.map_congr_left fun x _ ↦ h x

/-- Zigzag bijection `ℤ → ℕ` for prefix-free unary token encoding of integer matrix entries. -/
def intToNatZigzag (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem intToNatZigzag_def :
    intToNatZigzag = fun z : ℤ ↦ if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1 := by
  unfold intToNatZigzag; rfl

@[simp, grind =]
theorem intToNatZigzag_apply (z : ℤ) :
    intToNatZigzag z = if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1 := by
  unfold intToNatZigzag; rfl

theorem intToNatZigzag_injective : Function.Injective intToNatZigzag := by
  intro a b h
  simp only [intToNatZigzag_apply] at h
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp only [ha, hb, ↓reduceIte] at h <;> omega

/-- Decision instance for the variable-dimension sign-invariant Fréchet mean problem in
$\mathbb{R}^d / \pm$: sample size `n`, ambient dimension `d`, integer sample matrix
$X \in \mathbb{Z}^{d \times n}$, and integer upper bound `B` on $n^2 F(m)$. -/
structure SignFrechetInstance where
  /-- Number of sample points $n$. -/
  numPoints : ℕ
  /-- Ambient dimension $d$. -/
  dim : ℕ
  /-- Integer matrix whose $i$-th column is the $i$-th sample point $x_i \in \mathbb{Z}^d$. -/
  mat : Fin dim → Fin numPoints → ℤ
  /-- Scaled threshold $B \in \mathbb{N}$ for $n^2 F(m) \le B$. -/
  bound : ℕ

/-- The $i$-th sample point $x_i \in \mathbb{R}^d$ of a `SignFrechetInstance`. -/
noncomputable def signFrechetPoint (I : SignFrechetInstance) (i : Fin I.numPoints) :
    EuclideanSpace ℝ (Fin I.dim) :=
  WithLp.toLp 2 fun r ↦ (I.mat r i : ℝ)

theorem signFrechetPoint_def (I : SignFrechetInstance) :
    signFrechetPoint I = fun i ↦ WithLp.toLp 2 fun r ↦ (I.mat r i : ℝ) := by
  unfold signFrechetPoint; rfl

@[simp, grind =]
theorem signFrechetPoint_apply_ofLp (I : SignFrechetInstance) (i : Fin I.numPoints)
    (r : Fin I.dim) :
    (signFrechetPoint I i).ofLp r = (I.mat r i : ℝ) := by
  unfold signFrechetPoint; rfl

/-- Token list `[numPoints, dim, bound, ...]` representing a `SignFrechetInstance`. -/
def signFrechetTokens (I : SignFrechetInstance) : List ℕ :=
  [I.numPoints, I.dim, I.bound] ++
    (List.finRange I.dim).flatMap fun r ↦
      (List.finRange I.numPoints).map fun i ↦ intToNatZigzag (I.mat r i)

/-- Prefix-free unary Boolean-list encoding of `SignFrechetInstance`. -/
def encodeSignFrechet (I : SignFrechetInstance) : List Bool :=
  (signFrechetTokens I).flatMap encodeUnaryNat

theorem encodeSignFrechet_def :
    encodeSignFrechet = fun I ↦ (signFrechetTokens I).flatMap encodeUnaryNat := by
  unfold encodeSignFrechet; rfl

@[simp, grind =]
theorem encodeSignFrechet_apply (I : SignFrechetInstance) :
    encodeSignFrechet I = (signFrechetTokens I).flatMap encodeUnaryNat := by
  unfold encodeSignFrechet; rfl

theorem encodeSignFrechet_injective : Function.Injective encodeSignFrechet := by
  intro I₁ I₂ h
  have htok : ∀ k : ℕ, (signFrechetTokens I₁).getD k 0 = (signFrechetTokens I₂).getD k 0 := by
    intro k
    have := congrArg (fun L ↦ nthUnaryToken L k) h
    simpa [encodeSignFrechet_apply] using this
  have hn : I₁.numPoints = I₂.numPoints := by simpa [signFrechetTokens] using htok 0
  have hd : I₁.dim = I₂.dim := by simpa [signFrechetTokens] using htok 1
  have hB : I₁.bound = I₂.bound := by simpa [signFrechetTokens] using htok 2
  rcases I₁ with ⟨n₁, d₁, M₁, B₁⟩
  rcases I₂ with ⟨n₂, d₂, M₂, B₂⟩
  dsimp only at hn hd hB
  subst hn; subst hd; subst hB
  congr 1
  funext r i
  have hidx := htok (3 + (r.1 * n₁ + i.1))
  have hget : ∀ (M : Fin d₁ → Fin n₁ → ℤ),
      (signFrechetTokens ⟨n₁, d₁, M, B₁⟩).getD (3 + (r.1 * n₁ + i.1)) 0 =
        intToNatZigzag (M r i) := by
    intro M
    rw [signFrechetTokens, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]
    rw [getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ r.1 i.1 i.2]
    simp [r.2, i.2]
  rw [hget M₁, hget M₂] at hidx
  exact intToNatZigzag_injective hidx

/-- Decision language for the variable-dimension sign-invariant Fréchet mean problem in
$\mathbb{R}^d / \pm$: instances with $n > 0$ admitting $m \in \mathbb{R}^d$ such that
$n^2 F(m) \le B$. -/
def signFrechetMeanLanguage : Set SignFrechetInstance :=
  {I | 0 < I.numPoints ∧
    ∃ m : EuclideanSpace ℝ (Fin I.dim),
      (I.numPoints : ℝ) ^ 2 *
        frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m ≤
        (I.bound : ℝ)}

theorem signFrechetMeanLanguage_def :
    signFrechetMeanLanguage =
      {I | 0 < I.numPoints ∧
        ∃ m : EuclideanSpace ℝ (Fin I.dim),
          (I.numPoints : ℝ) ^ 2 *
            frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m ≤
            (I.bound : ℝ)} := by
  unfold signFrechetMeanLanguage; rfl

@[simp, grind =]
theorem mem_signFrechetMeanLanguage_iff {I : SignFrechetInstance} :
    I ∈ signFrechetMeanLanguage ↔
      0 < I.numPoints ∧
        ∃ m : EuclideanSpace ℝ (Fin I.dim),
          (I.numPoints : ℝ) ^ 2 *
            frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m ≤
            (I.bound : ℝ) := by
  unfold signFrechetMeanLanguage; rfl

/-- Quotient-space characterization of `signFrechetMeanLanguage`: membership is equivalent to the
existence of a Fréchet mean $\mu \in \mathbb{R}^d / \pm$ whose scaled Fréchet functional satisfies
$n^2 F(\mu) \le B$. -/
theorem mem_signFrechetMeanLanguage_iff_frechetMeanMetric (I : SignFrechetInstance) :
    I ∈ signFrechetMeanLanguage ↔
      0 < I.numPoints ∧
        ∃ μ : OrbitSpace (signGroup (EuclideanSpace ℝ (Fin I.dim)))
            (EuclideanSpace ℝ (Fin I.dim)),
          IsFrechetMeanMetric
            (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I i))
            μ ∧
          (I.numPoints : ℝ) ^ 2 *
            frechetFunctionalMetric
              (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin I.dim)))
                (signFrechetPoint I i)) μ ≤
            (I.bound : ℝ) := by
  rw [mem_signFrechetMeanLanguage_iff]
  refine and_congr_right fun hn ↦ ?_
  let G := signGroup (EuclideanSpace ℝ (Fin I.dim))
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨μ, hμ⟩ := exists_isFrechetMeanMetric G hn (signFrechetPoint I)
    refine ⟨μ, hμ, ?_⟩
    have hle := (isFrechetMeanMetric_iff _ _).mp hμ (orbitMk G m)
    rw [frechetFunctionalMetric_orbitMk] at hle
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans hm
  · rintro ⟨μ, _, hle⟩
    obtain ⟨m, rfl⟩ := orbitMk_surjective G μ
    rw [frechetFunctionalMetric_orbitMk] at hle
    exact ⟨m, hle⟩

/-- Exact combinatorial characterization of `signFrechetMeanLanguage` in terms of integer sign
assignments $\varepsilon : \mathrm{Fin}\, n \to \mathrm{Bool}$:
$n \sum_{r, i} M_{r,i}^2 \le B + \sum_r \bigl(\sum_i \varepsilon_i M_{r,i}\bigr)^2$. -/
theorem mem_signFrechetMeanLanguage_iff_exists_sign (I : SignFrechetInstance) :
    I ∈ signFrechetMeanLanguage ↔
      0 < I.numPoints ∧
        ∃ ε : Fin I.numPoints → Bool,
          (I.numPoints : ℤ) * (∑ r : Fin I.dim, ∑ i : Fin I.numPoints, I.mat r i ^ 2) ≤
            (I.bound : ℤ) +
              ∑ r : Fin I.dim,
                (∑ i : Fin I.numPoints, (if ε i then (1 : ℤ) else -1) * I.mat r i) ^ 2 := by
  rw [mem_signFrechetMeanLanguage_iff]
  refine and_congr_right fun hn ↦ ?_
  have hn_ne : (I.numPoints : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnorm_sum : ∑ i : Fin I.numPoints, ‖signFrechetPoint I i‖ ^ 2 =
      ((∑ r : Fin I.dim, ∑ i : Fin I.numPoints, I.mat r i ^ 2 : ℤ) : ℝ) := by
    simp only [EuclideanSpace.norm_sq_eq, signFrechetPoint_apply_ofLp, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]; push_cast; rfl
  have hsign_norm : ∀ ε : Fin I.numPoints → Bool,
      ‖∑ i : Fin I.numPoints, pmVec ε i • signFrechetPoint I i‖ ^ 2 =
        ((∑ r : Fin I.dim,
            (∑ i : Fin I.numPoints, (if ε i then (1 : ℤ) else -1) * I.mat r i) ^ 2 : ℤ) : ℝ) := by
    intro ε
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      signFrechetPoint_apply_ofLp, pmVec_apply]
  have hinf := ciInf_frechetFunctional_signGroup hn (signFrechetPoint I)
  obtain ⟨μ, hμ⟩ := exists_isFrechetMeanMetric
    (signGroup (EuclideanSpace ℝ (Fin I.dim))) hn (signFrechetPoint I)
  obtain ⟨m₀, rfl⟩ := orbitMk_surjective (signGroup (EuclideanSpace ℝ (Fin I.dim))) μ
  have hmin := (isFrechetMeanMetric_orbitMk_iff _ _ _).mp hμ
  have hbdd : BddBelow (Set.range
      (frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I))) :=
    ⟨frechetFunctional _ _ m₀, by rintro _ ⟨m, rfl⟩; exact hmin m⟩
  have hm₀ :
      frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m₀ =
      ⨅ m : EuclideanSpace ℝ (Fin I.dim),
        frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m :=
    le_antisymm (le_ciInf hmin) (ciInf_le hbdd m₀)
  have hiff_inf : (∃ m : EuclideanSpace ℝ (Fin I.dim),
        (I.numPoints : ℝ) ^ 2 *
          frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m ≤
          (I.bound : ℝ)) ↔
      (I.numPoints : ℝ) ^ 2 *
        (⨅ m : EuclideanSpace ℝ (Fin I.dim),
          frechetFunctional (signGroup (EuclideanSpace ℝ (Fin I.dim))) (signFrechetPoint I) m) ≤
        (I.bound : ℝ) :=
    ⟨fun ⟨m, hm⟩ ↦ (mul_le_mul_of_nonneg_left (ciInf_le hbdd m) (sq_nonneg _)).trans hm,
     fun hle ↦ ⟨m₀, by rwa [hm₀]⟩⟩
  rw [hiff_inf, hinf]
  have hmul_sub : (I.numPoints : ℝ) ^ 2 *
      ((I.numPoints : ℝ)⁻¹ * (∑ i : Fin I.numPoints, ‖signFrechetPoint I i‖ ^ 2) -
        ((I.numPoints : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty
          fun ε : Fin I.numPoints → Bool ↦
            ‖∑ i : Fin I.numPoints, pmVec ε i • signFrechetPoint I i‖ ^ 2)) =
      (I.numPoints : ℝ) * (∑ i : Fin I.numPoints, ‖signFrechetPoint I i‖ ^ 2) -
        (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin I.numPoints → Bool ↦
          ‖∑ i : Fin I.numPoints, pmVec ε i • signFrechetPoint I i‖ ^ 2) := by
    field_simp
  rw [hmul_sub, sub_le_iff_le_add]
  constructor
  · intro hle
    obtain ⟨ε₀, -, hε₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ε : Fin I.numPoints → Bool ↦
        ‖∑ i : Fin I.numPoints, pmVec ε i • signFrechetPoint I i‖ ^ 2)
    rw [hε₀, hnorm_sum, hsign_norm ε₀] at hle
    exact ⟨ε₀, by exact_mod_cast hle⟩
  · rintro ⟨ε, hε⟩
    have hεR : (I.numPoints : ℝ) * (∑ i : Fin I.numPoints, ‖signFrechetPoint I i‖ ^ 2) ≤
        (I.bound : ℝ) + ‖∑ i : Fin I.numPoints, pmVec ε i • signFrechetPoint I i‖ ^ 2 := by
      rw [hnorm_sum, hsign_norm ε]; exact_mod_cast hε
    have hsup := Finset.le_sup' (f := fun ε' : Fin I.numPoints → Bool ↦
      ‖∑ i : Fin I.numPoints, pmVec ε' i • signFrechetPoint I i‖ ^ 2) (Finset.mem_univ ε)
    linarith

private noncomputable def maxCutEdgeCount (G : SimpleGraph.FinGraph) : ℕ :=
  let _ := Classical.decRel G.2.Adj
  G.2.edgeFinset.card

private lemma maxCutEdgeCount_eq_filter (G : SimpleGraph.FinGraph) :
    maxCutEdgeCount G =
      ((List.range (G.1 * G.1)).filter fun q ↦
        decide (q / G.1 < q % G.1) && (SimpleGraph.encodeFinGraph G).getD q false).length := by
  rcases G with ⟨n, G⟩
  let _ := Classical.decRel G.Adj
  dsimp only [maxCutEdgeCount]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [SimpleGraph.edgeFinset]
  · set m := n * n
    have hnodup : ((List.range m).filter fun q ↦
        decide (q / n < q % n) && (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD q false).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij
      (fun (e : Sym2 (Fin n)) (_ : e ∈ G.edgeFinset) ↦
        Sym2.lift ⟨fun u v ↦ min u.1 v.1 * n + max u.1 v.1,
          fun u v ↦ by dsimp only; rw [min_comm, max_comm]⟩ e) ?_ ?_ ?_
    · intro e he
      have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := G.ne_of_adj he'
      have hmin_lt : min u.1 v.1 < max u.1 v.1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
        · simpa [min_eq_left h.le, max_eq_right h.le] using h
        · simpa [min_eq_right h.le, max_eq_left h.le] using h
      have hmax_lt : max u.1 v.1 < n := max_lt u.2 v.2
      have hmin_lt_n : min u.1 v.1 < n := hmin_lt.trans hmax_lt
      have hlt_m : min u.1 v.1 * n + max u.1 v.1 < m :=
        calc min u.1 v.1 * n + max u.1 v.1 < min u.1 v.1 * n + n := Nat.add_lt_add_left hmax_lt _
          _ = (min u.1 v.1 + 1) * n := by rw [Nat.add_one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n hmin_lt_n
      have hdiv : (min u.1 v.1 * n + max u.1 v.1) / n = min u.1 v.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax_lt, zero_add]
      have hmod : (min u.1 v.1 * n + max u.1 v.1) % n = max u.1 v.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax_lt]
      have hadj_mm : G.Adj ⟨min u.1 v.1, hmin_lt_n⟩ ⟨max u.1 v.1, hmax_lt⟩ := by
        rcases le_total u.1 v.1 with h | h
        · simpa [min_eq_left h, max_eq_right h] using he'
        · simpa [min_eq_right h, max_eq_left h] using he'.symm
      simp only [Sym2.lift_mk, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, hdiv, hmod]
      exact ⟨hlt_m, hmin_lt,
        (encodeFinGraph_getD_eq_true_iff ⟨n, G⟩ ⟨min u.1 v.1, hmin_lt_n⟩
          ⟨max u.1 v.1, hmax_lt⟩).mpr hadj_mm⟩
    · intro e₁ _ e₂ _ heq
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      simp only [Sym2.lift_mk] at heq
      have hmax₁ : max u₁.1 v₁.1 < n := max_lt u₁.2 v₁.2
      have hmax₂ : max u₂.1 v₂.1 < n := max_lt u₂.2 v₂.2
      have hmin_eq : min u₁.1 v₁.1 = min u₂.1 v₂.1 := by
        have h1 := congrArg (· / n) heq
        rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax₁, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax₂, zero_add] at h1
      have hmax_eq : max u₁.1 v₁.1 = max u₂.1 v₂.1 := by
        have h2 := congrArg (· % n) heq
        rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax₁,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax₂] at h2
      rw [Sym2.eq_iff]
      rcases min_choice u₁.1 v₁.1 with h1 | h1 <;> rcases min_choice u₂.1 v₂.1 with h2 | h2 <;>
        simp [Fin.ext_iff] <;> omega
    · intro q hq
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hq
      let u : Fin n := ⟨q / n, (Nat.div_lt_iff_lt_mul hn).mpr hq.1⟩
      let v : Fin n := ⟨q % n, Nat.mod_lt q hn⟩
      have huv_lt : u.1 < v.1 := hq.2.1
      have hdivmod : u.1 * n + v.1 = q := by
        dsimp only [u, v]; rw [Nat.mul_comm, Nat.div_add_mod]
      have hadj : G.Adj u v :=
        (encodeFinGraph_getD_eq_true_iff ⟨n, G⟩ u v).mp (by simpa [hdivmod] using hq.2.2)
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      simp only [Sym2.lift_mk, min_eq_left huv_lt.le, max_eq_right huv_lt.le]
      exact hdivmod

/-- Fixed positive `SignFrechetInstance`: single zero point in $\mathbb{R}^1$ with bound `0`. -/
def yesWitnessSignFrechet : SignFrechetInstance where
  numPoints := 1
  dim := 1
  mat := fun _ _ ↦ 0
  bound := 0

/-- Fixed negative `SignFrechetInstance`: orthogonal points $(1, 1)$ and $(1, -1)$ in
$\mathbb{R}^2$ with bound `0` (so $n^2 \min_m F(m) = 4 > 0$). -/
def noWitnessSignFrechet : SignFrechetInstance where
  numPoints := 2
  dim := 2
  mat := fun r i ↦ if r.1 = 1 ∧ i.1 = 1 then -1 else 1
  bound := 0

theorem yesWitnessSignFrechet_mem : yesWitnessSignFrechet ∈ signFrechetMeanLanguage := by
  rw [mem_signFrechetMeanLanguage_iff_exists_sign]
  exact ⟨Nat.zero_lt_one, fun _ ↦ true, by simp [yesWitnessSignFrechet]⟩

theorem noWitnessSignFrechet_not_mem : noWitnessSignFrechet ∉ signFrechetMeanLanguage := by
  rw [mem_signFrechetMeanLanguage_iff_exists_sign]
  rintro ⟨_, ε, hε⟩
  let f : Fin 2 → Bool := fun i ↦ ε i
  have hε' : (2 : ℤ) *
      (∑ r : Fin 2, ∑ i : Fin 2, (if r.1 = 1 ∧ i.1 = 1 then (-1 : ℤ) else 1) ^ 2) ≤
    (0 : ℤ) + ∑ r : Fin 2,
      (∑ i : Fin 2, (if f i then (1 : ℤ) else -1) *
        (if r.1 = 1 ∧ i.1 = 1 then -1 else 1)) ^ 2 := hε
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hε'
  cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1] at hε'

theorem exists_mem_and_not_mem_signFrechetMeanLanguage :
    ∃ I₁ I₂ : SignFrechetInstance,
      I₁ ∈ signFrechetMeanLanguage ∧ I₂ ∉ signFrechetMeanLanguage :=
  ⟨yesWitnessSignFrechet, noWitnessSignFrechet,
    yesWitnessSignFrechet_mem, noWitnessSignFrechet_not_mem⟩

/-- Polynomial-time Karp reduction from `Computability.maxCutLanguage` to
`signFrechetMeanLanguage`, embedding the oriented incidence matrix into
$\mathbb{Z}^{n^2 \times n}$ with zero padding on non-edge pairs $(u, v)$ so every entry is
directly computable in polynomial time from the adjacency bit-string. -/
noncomputable def maxCutToSignFrechet (I : MaxCutInstance) : SignFrechetInstance :=
  let n := I.1.1
  let k := I.2
  let e := maxCutEdgeCount I.1
  if n = 0 then
    if k = 0 then yesWitnessSignFrechet else noWitnessSignFrechet
  else if 4 * k ≤ 2 * n * e then
    { numPoints := n
      dim := n * n
      mat := fun r i ↦
        let _ := Classical.decRel I.1.2.Adj
        let u := r.1 / n
        let v := r.1 % n
        if u < v ∧ (SimpleGraph.encodeFinGraph I.1).getD r.1 false = true then
          if i.1 = u then 1 else if i.1 = v then -1 else 0
        else 0
      bound := 2 * n * e - 4 * k }
  else noWitnessSignFrechet

/-- Correctness of the MaxCut-to-SignFrechet reduction: `maxCutToSignFrechet I` is a YES-instance
of `signFrechetMeanLanguage` if and only if `I ∈ maxCutLanguage`. -/
theorem maxCutToSignFrechet_mem_iff (I : MaxCutInstance) :
    maxCutToSignFrechet I ∈ signFrechetMeanLanguage ↔ I ∈ maxCutLanguage := by
  rcases I with ⟨⟨n, H⟩, k⟩
  let _ := Classical.decRel H.Adj
  rw [Computability.mem_maxCutLanguage_iff]
  dsimp only [maxCutToSignFrechet]
  by_cases hn0 : n = 0
  · subst hn0
    have hH : H = ⊥ := by ext u; exact isEmptyElim u
    have hmc0 : H.maxCutSize = 0 :=
      Nat.eq_zero_of_le_zero (H.maxCutSize_le_card_edgeFinset.trans_eq (by simp [hH]))
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ yesWitnessSignFrechet_mem⟩
    · simp only [↓reduceIte, hk0, hmc0]
      exact ⟨fun h ↦ False.elim (noWitnessSignFrechet_not_mem h), fun h ↦ absurd h (by omega)⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have he_eq : maxCutEdgeCount ⟨n, H⟩ = H.edgeFinset.card := by
      dsimp only [maxCutEdgeCount]
    by_cases hbound : 4 * k ≤ 2 * n * maxCutEdgeCount ⟨n, H⟩
    · simp only [hn0, ↓reduceIte, hbound]
      rw [mem_signFrechetMeanLanguage_iff_exists_sign]
      simp only [hn, true_and]
      set M : Fin (n * n) → Fin n → ℤ := fun r i ↦
        if r.1 / n < r.1 % n ∧ (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true then
          if i.1 = r.1 / n then 1 else if i.1 = r.1 % n then -1 else 0
        else 0
      have hrow_sq : ∀ r : Fin (n * n),
          (∑ i : Fin n, M r i ^ 2) =
            if r.1 / n < r.1 % n ∧ (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true
            then 2 else 0 := by
        intro r
        by_cases hr : r.1 / n < r.1 % n ∧
            (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true
        · have hu : r.1 / n < n := (Nat.div_lt_iff_lt_mul hn).mpr r.2
          have hv : r.1 % n < n := Nat.mod_lt r.1 hn
          have huv : (⟨r.1 / n, hu⟩ : Fin n) ≠ ⟨r.1 % n, hv⟩ :=
            fun h ↦ ne_of_lt hr.1 (congrArg Fin.val h)
          simp only [M, hr, and_self, ↓reduceIte]
          have hterm : ∀ i : Fin n,
              (if i.1 = r.1 / n then (1 : ℤ) else if i.1 = r.1 % n then -1 else 0) ^ 2 =
                (if i = ⟨r.1 / n, hu⟩ then (1 : ℤ) else 0) +
                (if i = ⟨r.1 % n, hv⟩ then (1 : ℤ) else 0) := by
            intro i
            by_cases hi1 : i = ⟨r.1 / n, hu⟩
            · subst hi1; simp [huv]
            · by_cases hi2 : i = ⟨r.1 % n, hv⟩
              · subst hi2; simp [huv.symm]
              · simp [hi1, hi2, Fin.ext_iff.not.mp hi1, Fin.ext_iff.not.mp hi2]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp only [↓reduceIte]
          norm_num
        · simp only [M, hr, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]
      have htot_sq : (∑ r : Fin (n * n), ∑ i : Fin n, M r i ^ 2) =
          2 * (maxCutEdgeCount ⟨n, H⟩ : ℤ) := by
        simp_rw [hrow_sq]
        rw [maxCutEdgeCount_eq_filter]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
        congr 1; norm_cast
        have hnodup : ((List.range (n * n)).filter fun q ↦
            decide (q / n < q % n) && (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD q false).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        refine Finset.card_bij (fun r _ ↦ r.1)
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨r.2, hr.1, hr.2⟩)
          (fun _ _ _ _ heq ↦ Fin.ext heq)
          (fun q hq ↦ ?_)
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hq
        exact ⟨⟨q, hq.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1, hq.2.2⟩, rfl⟩
      have hsign_eq : ∀ ε : Fin n → Bool,
          (∑ r : Fin (n * n), (∑ i : Fin n, (if ε i then (1 : ℤ) else -1) * M r i) ^ 2) =
            4 * (H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = true)
              (Finset.univ.filter fun i ↦ ε i = false) : ℤ) := by
        intro ε
        have hrow : ∀ r : Fin (n * n),
            (∑ i : Fin n, (if ε i then (1 : ℤ) else -1) * M r i) ^ 2 =
              if r.1 / n < r.1 % n ∧
                  (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true then
                ((if ε ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩ then (1 : ℤ) else -1) -
                 (if ε ⟨r.1 % n, Nat.mod_lt r.1 hn⟩ then (1 : ℤ) else -1)) ^ 2
              else 0 := by
          intro r
          by_cases hr : r.1 / n < r.1 % n ∧
              (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true
          · have hu : r.1 / n < n := (Nat.div_lt_iff_lt_mul hn).mpr r.2
            have hv : r.1 % n < n := Nat.mod_lt r.1 hn
            have huv : (⟨r.1 / n, hu⟩ : Fin n) ≠ ⟨r.1 % n, hv⟩ :=
              fun h ↦ ne_of_lt hr.1 (congrArg Fin.val h)
            simp only [M, hr, and_self, ↓reduceIte]
            congr 1
            have hterm : ∀ i : Fin n,
                (if ε i then (1 : ℤ) else -1) *
                  (if i.1 = r.1 / n then (1 : ℤ) else if i.1 = r.1 % n then -1 else 0) =
                (if i = ⟨r.1 / n, hu⟩ then (if ε i then (1 : ℤ) else -1) else 0) +
                (if i = ⟨r.1 % n, hv⟩ then -(if ε i then (1 : ℤ) else -1) else 0) := by
              intro i
              by_cases hi1 : i = ⟨r.1 / n, hu⟩
              · subst hi1; simp [huv]
              · by_cases hi2 : i = ⟨r.1 % n, hv⟩
                · subst hi2; simp [hr.1.ne']
                · simp [hi1, hi2, Fin.ext_iff.not.mp hi1, Fin.ext_iff.not.mp hi2]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
            simp only [↓reduceIte]
            ring
          · simp only [M, hr, ↓reduceIte, mul_zero, Finset.sum_const_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        simp_rw [hrow]
        have hcast : ((∑ r : Fin (n * n),
            if r.1 / n < r.1 % n ∧
                (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true then
              ((if ε ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩ then (1 : ℤ) else -1) -
               (if ε ⟨r.1 % n, Nat.mod_lt r.1 hn⟩ then (1 : ℤ) else -1)) ^ 2
            else 0 : ℤ) : ℝ) =
            4 * (H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = true)
              (Finset.univ.filter fun i ↦ ε i = false) : ℝ) := by
          have hq := quarter_norm_sq_orientedIncMatrix_mulVec_pmVec H ε
          rw [norm_toLp_orientedIncMatrix_mulVec_sq] at hq
          have hdouble : (∑ i : Fin n, ∑ j : Fin n,
              if H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else (0 : ℝ)) =
              2 * ∑ i : Fin n, ∑ j : Fin n,
                if i.1 < j.1 ∧ H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else (0 : ℝ) := by
            have hsplit : ∀ i j : Fin n,
                (if H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else (0 : ℝ)) =
                  (if i.1 < j.1 ∧ H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else 0) +
                  (if j.1 < i.1 ∧ H.Adj j i then (pmVec ε j - pmVec ε i) ^ 2 else 0) := by
              intro i j
              by_cases hadj : H.Adj i j
              · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne (H.ne_of_adj hadj)
                have hsym : H.Adj j i := hadj.symm
                rcases lt_or_gt_of_ne hne with h | h
                · simp [hadj, h, not_lt.mpr h.le]
                · simp [hadj, hsym, h, not_lt.mpr h.le]; ring
              · have hji : ¬ H.Adj j i := fun h ↦ hadj h.symm
                simp [hadj, hji]
            simp_rw [hsplit, Finset.sum_add_distrib]
            rw [Finset.sum_comm (f := fun i j : Fin n ↦
              if j.1 < i.1 ∧ H.Adj j i then (pmVec ε j - pmVec ε i) ^ 2 else (0 : ℝ)), two_mul]
          have hbij : ((∑ r : Fin (n * n),
              if r.1 / n < r.1 % n ∧
                  (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true then
                ((if ε ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩ then (1 : ℤ) else -1) -
                 (if ε ⟨r.1 % n, Nat.mod_lt r.1 hn⟩ then (1 : ℤ) else -1)) ^ 2
              else 0 : ℤ) : ℝ) =
              ∑ i : Fin n, ∑ j : Fin n,
                if i.1 < j.1 ∧ H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else (0 : ℝ) := by
            push_cast
            rw [← Fintype.sum_prod_type']
            let eFin : Fin (n * n) ≃ Fin n × Fin n :=
              { toFun := fun r ↦
                  (⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩,
                   ⟨r.1 % n, Nat.mod_lt r.1 hn⟩)
                invFun := fun ⟨u, v⟩ ↦
                  ⟨u.1 * n + v.1,
                    calc u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left v.2 _
                      _ = (u.1 + 1) * n := by rw [Nat.add_one_mul]
                      _ ≤ n * n := Nat.mul_le_mul_right n u.2⟩
                left_inv := fun r ↦ Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod])
                right_inv := fun ⟨u, v⟩ ↦ Prod.ext
                  (Fin.ext (by
                    dsimp only
                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.2,
                      zero_add]))
                  (Fin.ext (by
                    dsimp only
                    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2])) }
            refine Fintype.sum_equiv eFin _ _ fun r ↦ ?_
            have hr : eFin r = (⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩,
                ⟨r.1 % n, Nat.mod_lt r.1 hn⟩) := rfl
            rw [hr]
            dsimp only
            have hdivmod : (r.1 / n) * n + r.1 % n = r.1 := by
              rw [Nat.mul_comm, Nat.div_add_mod]
            have hadj_iff : (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true ↔
                H.Adj ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩
                  ⟨r.1 % n, Nat.mod_lt r.1 hn⟩ := by
              simpa [hdivmod] using encodeFinGraph_getD_eq_true_iff ⟨n, H⟩
                ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩ ⟨r.1 % n, Nat.mod_lt r.1 hn⟩
            by_cases hcond : r.1 / n < r.1 % n ∧
                (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD r.1 false = true
            · have hcond' : r.1 / n < r.1 % n ∧
                  H.Adj ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩
                    ⟨r.1 % n, Nat.mod_lt r.1 hn⟩ := ⟨hcond.1, hadj_iff.mp hcond.2⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
                ite_eq_left_iff.mpr fun h ↦ absurd hcond' h]
              simp only [pmVec_apply]
            · have hcond' : ¬ (r.1 / n < r.1 % n ∧
                  H.Adj ⟨r.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr r.2⟩
                    ⟨r.1 % n, Nat.mod_lt r.1 hn⟩) := fun h ↦ hcond ⟨h.1, hadj_iff.mpr h.2⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
                ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
          rw [hbij]; linarith
        exact_mod_cast hcast
      dsimp only [M] at htot_sq hsign_eq
      simp_rw [htot_sq, hsign_eq]
      have hcast_sub : ((2 * n * maxCutEdgeCount ⟨n, H⟩ - 4 * k : ℕ) : ℤ) =
          2 * (n : ℤ) * (maxCutEdgeCount ⟨n, H⟩ : ℤ) - 4 * (k : ℤ) := by
        rw [Int.ofNat_sub hbound]; push_cast; ring
      have hmul : (n : ℤ) * (2 * (maxCutEdgeCount ⟨n, H⟩ : ℤ)) =
          2 * (n : ℤ) * (maxCutEdgeCount ⟨n, H⟩ : ℤ) := by ring
      simp_rw [hcast_sub, hmul]
      have hcompl : ∀ ε : Fin n → Bool,
          (Finset.univ.filter fun i ↦ ε i = false) =
            (Finset.univ.filter fun i ↦ ε i = true)ᶜ := by
        intro ε; ext i; simp
      constructor
      · rintro ⟨ε, hε⟩
        have hkle : k ≤ H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = true)
            (Finset.univ.filter fun i ↦ ε i = true)ᶜ := by rw [← hcompl]; omega
        exact hkle.trans (H.cutEdgeCount_compl_le_maxCutSize _)
      · intro hkle
        obtain ⟨X, Y, hmax⟩ := H.exists_isMaxCut
        rw [SimpleGraph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize] at hmax
        let ε : Fin n → Bool := fun i ↦ decide (i ∈ X)
        refine ⟨ε, ?_⟩
        have hS : (Finset.univ.filter fun i ↦ ε i = true) = X := by ext i; simp [ε]
        have hT : (Finset.univ.filter fun i ↦ ε i = false) = Y := by
          rw [hcompl, hS, hmax.1.compl_eq]
        rw [hS, hT, hmax.2]; omega
    · simp only [hn0, ↓reduceIte, hbound, noWitnessSignFrechet_not_mem, false_iff]
      intro hkle
      have hmc_le : H.maxCutSize ≤ H.edgeFinset.card := H.maxCutSize_le_card_edgeFinset
      have hcard_pos : 0 < H.edgeFinset.card := by omega
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        have h0 : H.edgeFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          rcases e with ⟨u, v⟩
          exact H.ne_of_adj he' (Subsingleton.elim u v)
        omega
      rw [he_eq] at hbound
      have : 4 * k ≤ 4 * H.edgeFinset.card := by omega
      have : 4 * H.edgeFinset.card ≤ 2 * n * H.edgeFinset.card := by nlinarith
      omega

/-- Polynomial-time computability of the Karp reduction `maxCutToSignFrechet`. -/
theorem computableInPolyTime_maxCutToSignFrechet :
    ComputableInPolyTime encodeMaxCut encodeSignFrechet maxCutToSignFrechet := by
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeMaxCut (id : List Bool → List Bool)
      (fun I : MaxCutInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_maxCut.comp hbits0
  have hn : ComputableInPolyTime encodeMaxCut unaryUnit (fun I : MaxCutInstance ↦ I.1.1) :=
    computableInPolyTime_numVertices_maxCut
  have hk : ComputableInPolyTime encodeMaxCut unaryUnit (fun I : MaxCutInstance ↦ I.2) :=
    computableInPolyTime_target_maxCut
  let encQ := encodeProdList encodeMaxCut unaryUnit
  have hbitsQ : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun p : MaxCutInstance × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1) := pfst.comp hbits
  have hnQ : ComputableInPolyTime encQ unaryUnit (fun p : MaxCutInstance × ℕ ↦ p.1.1.1) :=
    pfst.comp hn
  have hqQ : ComputableInPolyTime encQ unaryUnit (fun p : MaxCutInstance × ℕ ↦ p.2) := psnd
  have he_cnt : ComputableInPolyTime encodeMaxCut unaryUnit
      (fun I : MaxCutInstance ↦ maxCutEdgeCount I.1) :=
    ((pmul hn hn).count_lt ((plt (pdiv hqQ hnQ) (pmod hqQ hnQ)).and (pgetD hbitsQ hqQ))).of_eq
      fun I ↦ (maxCutEdgeCount_eq_filter I.1).symm
  have hcond_n0 := peq hn (pconst 0)
  have hcond_k0 := peq hk (pconst 0)
  have hcond_bd := ple (pmul (pconst 4) hk) (pmul (pmul (pconst 2) hn) he_cnt)
  let encR := encodeProdList encodeMaxCut unaryUnit
  let encRI := encodeProdList encR unaryUnit
  have hbitsRI : ComputableInPolyTime encRI (id : List Bool → List Bool)
      (fun p : (MaxCutInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1.1) :=
    pfst.comp (pfst.comp hbits)
  have hnRI : ComputableInPolyTime encRI unaryUnit
      (fun p : (MaxCutInstance × ℕ) × ℕ ↦ p.1.1.1.1) := pfst.comp (pfst.comp hn)
  have hrRI : ComputableInPolyTime encRI unaryUnit
      (fun p : (MaxCutInstance × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
  have hiRI : ComputableInPolyTime encRI unaryUnit
      (fun p : (MaxCutInstance × ℕ) × ℕ ↦ p.2) := psnd
  have huRI := pdiv hrRI hnRI
  have hvRI := pmod hrRI hnRI
  have hedgeRI := (plt huRI hvRI).and (pgetD hbitsRI hrRI)
  have hentryTok : ComputableInPolyTime encRI unaryUnit
      (fun p : (MaxCutInstance × ℕ) × ℕ ↦
        if decide (p.1.2 / p.1.1.1.1 < p.1.2 % p.1.1.1.1) &&
            (SimpleGraph.encodeFinGraph p.1.1.1).getD p.1.2 false then
          if decide (p.2 = p.1.2 / p.1.1.1.1) then 2
          else if decide (p.2 = p.1.2 % p.1.1.1.1) then 1 else 0
        else 0) :=
    ComputableInPolyTime.ite hedgeRI
      (ComputableInPolyTime.ite (peq hiRI huRI) (pconst 2)
        (ComputableInPolyTime.ite (peq hiRI hvRI) (pconst 1) (pconst 0)))
      (pconst 0)
  have hentryBits := hentryTok.comp computableInPolyTime_encodeUnaryNat
  have hrowBits := (pfst.comp hn).build_flatMap_bool hentryBits
  have hmatBits := (pmul hn hn).build_flatMap_bool hrowBits
  have hhdrBits :=
    papp (papp (hn.comp computableInPolyTime_encodeUnaryNat)
      ((pmul hn hn).comp computableInPolyTime_encodeUnaryNat))
      ((psub (pmul (pmul (pconst 2) hn) he_cnt) (pmul (pconst 4) hk)).comp
        computableInPolyTime_encodeUnaryNat)
  have hmainBits := papp hhdrBits hmatBits
  have hallBits :=
    ComputableInPolyTime.ite hcond_n0
      (ComputableInPolyTime.ite hcond_k0
        (pconst (encodeSignFrechet yesWitnessSignFrechet))
        (pconst (encodeSignFrechet noWitnessSignFrechet)))
      (ComputableInPolyTime.ite hcond_bd hmainBits
        (pconst (encodeSignFrechet noWitnessSignFrechet)))
  refine hallBits.of_encode_eq fun I ↦ ?_
  dsimp only [maxCutToSignFrechet]
  by_cases hn0 : I.1.1 = 0
  · by_cases hk0 : I.2 = 0 <;> simp [hn0, hk0]
  · by_cases hbd : 4 * I.2 ≤ 2 * I.1.1 * maxCutEdgeCount I.1
    · simp only [hn0, hbd, decide_false, decide_true, ↓reduceIte, Bool.false_eq_true]
      rw [encodeSignFrechet_apply, signFrechetTokens, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 3
      rw [List.flatMap_assoc]
      refine flatMap_finRange_eq_range (I.1.1 * I.1.1) _ _ fun r ↦ ?_
      rw [List.flatMap_map]
      refine flatMap_finRange_eq_range I.1.1 _ _ fun i ↦ ?_
      dsimp only [Function.comp_def]
      congr 1
      by_cases hcond : r.1 / I.1.1 < r.1 % I.1.1 ∧
          (SimpleGraph.encodeFinGraph I.1).getD r.1 false = true
      · simp only [hcond, decide_true, Bool.and_self, ↓reduceIte]
        by_cases h1 : i.1 = r.1 / I.1.1
        · simp [h1, intToNatZigzag_apply]
        · by_cases h2 : i.1 = r.1 % I.1.1
          · simp [h2, hcond.1.ne', intToNatZigzag_apply]
          · simp [h1, h2, intToNatZigzag_apply]
      · have hbool : (decide (r.1 / I.1.1 < r.1 % I.1.1) &&
            (SimpleGraph.encodeFinGraph I.1).getD r.1 false) = false := by
          by_cases h1 : r.1 / I.1.1 < r.1 % I.1.1
          · have h2 : (SimpleGraph.encodeFinGraph I.1).getD r.1 false = false :=
              Bool.eq_false_iff.mpr fun ht ↦ hcond ⟨h1, ht⟩
            simp only [h1, h2, decide_true, Bool.true_and]
          · simp only [h1, decide_false, Bool.false_and]
        simp only [hcond, hbool, intToNatZigzag_apply, ↓reduceIte, Bool.false_eq_true]
        norm_num
    · simp [hn0, hbd]

/-- Polynomial-time many-one reduction from `Computability.maxCutLanguage` to
`signFrechetMeanLanguage`. -/
theorem polyTimeManyOneReducible_maxCut_signFrechet :
    PolyTimeManyOneReducible encodeMaxCut encodeSignFrechet
      maxCutLanguage signFrechetMeanLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨maxCutToSignFrechet, computableInPolyTime_maxCutToSignFrechet,
      fun I ↦ (maxCutToSignFrechet_mem_iff I).symm⟩

/-- Unconditional $\mathsf{NP}$-hardness of the variable-dimension sign-invariant Fréchet mean
decision problem under `encodeSignFrechet`. -/
theorem signFrechetMeanLanguage_isNPHard :
    IsNPHard encodeSignFrechet signFrechetMeanLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_maxCut.trans polyTimeManyOneReducible_maxCut_signFrechet)

private lemma sum_nat_eq_iter {α : Type} (_ : α → ℕ) (f : α × ℕ → ℕ) (x : α) (k : ℕ) :
    (iterUnary (fun p : (α × ℕ) × List Bool ↦ p.2 ++ List.replicate (f p.1) true)
      (fun _ ↦ []) x k).length = ((List.range k).map fun i ↦ f (x, i)).sum := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, List.length_append, List.length_replicate, ih, List.range_succ,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private lemma computableInPolyTime_sum_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).map fun i ↦ f (x, i)).sum) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ List.replicate (f p.1) true
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    papp psnd (((pfst.comp hf).prodMk (pconst true)).comp computableInPolyTime_list_replicate)
  have hiter := hbound.iterate_unary (pconst []) hstep (Bb * C) fun x j hj ↦ by
    rw [sum_nat_eq_iter bound]
    have hjb : j ≤ Bb.eval (ea x).length :=
      hj.trans (by simpa [length_unaryUnit] using hBb x)
    have hterm : ∀ i ∈ List.range j, f (x, i) ≤ C.eval (ea x).length := by
      intro i hi
      have hij : i < j := List.mem_range.mp hi
      have hlen : (encodeProdList ea unaryUnit (x, i)).length ≤
          (ea x).length + Bb.eval (ea x).length := by
        simp only [encodeProdList_apply, List.length_append, List.length_map, length_unaryUnit]
        omega
      have hfi := hBf (x, i)
      simp only [length_unaryUnit] at hfi
      exact hfi.trans <| by
        simpa [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
          Bf.monotone_eval_nat hlen
    have hsum_le : ((List.range j).map fun i ↦ f (x, i)).sum ≤
        (List.range j).length * C.eval (ea x).length := by
      have := List.sum_le_length_nsmul ((List.range j).map fun i ↦ f (x, i))
        (C.eval (ea x).length) (by
          intro a ha
          rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
          exact hterm i hi)
      simpa [nsmul_eq_mul] using this
    rw [List.length_range] at hsum_le
    simpa [Polynomial.eval_mul] using hsum_le.trans (Nat.mul_le_mul_right _ hjb)
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ sum_nat_eq_iter bound f x (bound x)

private lemma natAbs_intToNatZigzag (z : ℤ) :
    z.natAbs = (intToNatZigzag z + 1) / 2 := by
  simp only [intToNatZigzag_apply]
  by_cases hz : 0 ≤ z <;> simp only [hz, ↓reduceIte] <;> omega

private lemma isNonneg_intToNatZigzag (z : ℤ) :
    decide (0 ≤ z) = decide (intToNatZigzag z % 2 = 0) := by
  simp only [intToNatZigzag_apply]
  by_cases hz : 0 ≤ z
  · simp [hz]
  · simp only [hz, ↓reduceIte, decide_false]
    symm; rw [decide_eq_false_iff_not]; omega

private lemma signed_sum_sq_nat (n : ℕ) (a : Fin n → ℤ) (ε : Fin n → Bool) :
    (∑ i : Fin n, (if ε i then (1 : ℤ) else -1) * a i) ^ 2 =
      ((((∑ i : Fin n, if (ε i == decide (0 ≤ a i)) then (a i).natAbs else 0) -
         (∑ i : Fin n, if !(ε i == decide (0 ≤ a i)) then (a i).natAbs else 0)) +
        ((∑ i : Fin n, if !(ε i == decide (0 ≤ a i)) then (a i).natAbs else 0) -
         (∑ i : Fin n, if (ε i == decide (0 ≤ a i)) then (a i).natAbs else 0))) ^ 2 : ℕ) := by
  set P : ℕ := ∑ i : Fin n, if (ε i == decide (0 ≤ a i)) then (a i).natAbs else 0
  set Q : ℕ := ∑ i : Fin n, if !(ε i == decide (0 ≤ a i)) then (a i).natAbs else 0
  have hPQ : (∑ i : Fin n, (if ε i then (1 : ℤ) else -1) * a i) = (P : ℤ) - (Q : ℤ) := by
    simp only [P, Q, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ε i <;> by_cases ha : 0 ≤ a i
    · simp [ha, abs_of_nonneg ha]
    · simp [ha, abs_of_neg (lt_of_not_ge ha)]
    · simp [ha, abs_of_nonneg ha]
    · simp [ha, abs_of_neg (lt_of_not_ge ha)]
  rw [hPQ]
  by_cases hle : Q ≤ P
  · rw [Nat.sub_eq_zero_of_le hle, add_zero]
    push_cast; rw [Nat.cast_sub hle]
  · have hle' : P ≤ Q := Nat.le_of_not_ge hle
    rw [Nat.sub_eq_zero_of_le hle', zero_add]
    push_cast; rw [Nat.cast_sub hle']; ring

private lemma sum_range_eq_fin_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M)
    (g : ℕ → M) (h : ∀ i : Fin n, g i.1 = f i) :
    ((List.range n).map g).sum = ∑ i : Fin n, f i := by
  rw [← map_finRange_eq_range n f g (fun i ↦ (h i).symm)]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← htoFinset, List.sum_toFinset _ hnodup]

/-- Membership of `signFrechetMeanLanguage` in `Computability.InNP encodeSignFrechet`: a witness
bit-string $w \in \{0, 1\}^n$ encodes the sign assignment $\varepsilon \in \{\pm 1\}^n$ and the
integer inequality $n \sum_{r, i} M_{r,i}^2 \le B + \sum_r (\sum_i \varepsilon_i M_{r,i})^2$ is
verified in polynomial time. -/
theorem signFrechetMeanLanguage_inNP :
    InNP encodeSignFrechet signFrechetMeanLanguage := by
  let enc := encodeProdList encodeSignFrechet (id : List Bool → List Bool)
  let encR := encodeProdList enc unaryUnit
  let encRI := encodeProdList encR unaryUnit
  have henc0 : ComputableInPolyTime encodeSignFrechet (id : List Bool → List Bool)
      encodeSignFrechet :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SignFrechetInstance × List Bool ↦ encodeSignFrechet p.1) := pfst.comp henc0
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SignFrechetInstance × List Bool ↦ p.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : SignFrechetInstance × List Bool ↦ p.1.numPoints) :=
    (pnth hL (pconst 0)).of_eq fun p ↦ by
      rw [encodeSignFrechet_apply, nthUnaryToken_flatMap_encodeUnaryNat, signFrechetTokens]; rfl
  have hd : ComputableInPolyTime enc unaryUnit
      (fun p : SignFrechetInstance × List Bool ↦ p.1.dim) :=
    (pnth hL (pconst 1)).of_eq fun p ↦ by
      rw [encodeSignFrechet_apply, nthUnaryToken_flatMap_encodeUnaryNat, signFrechetTokens]; rfl
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p : SignFrechetInstance × List Bool ↦ p.1.bound) :=
    (pnth hL (pconst 2)).of_eq fun p ↦ by
      rw [encodeSignFrechet_apply, nthUnaryToken_flatMap_encodeUnaryNat, signFrechetTokens]; rfl
  have hLRI : ComputableInPolyTime encRI (id : List Bool → List Bool)
      (fun q : ((SignFrechetInstance × List Bool) × ℕ) × ℕ ↦ encodeSignFrechet q.1.1.1) :=
    pfst.comp (pfst.comp hL)
  have hwRI : ComputableInPolyTime encRI (id : List Bool → List Bool)
      (fun q : ((SignFrechetInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp hw)
  have hnRI : ComputableInPolyTime encRI unaryUnit
      (fun q : ((SignFrechetInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.1.numPoints) :=
    pfst.comp (pfst.comp hn)
  have hrRI : ComputableInPolyTime encRI unaryUnit
      (fun q : ((SignFrechetInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hiRI : ComputableInPolyTime encRI unaryUnit
      (fun q : ((SignFrechetInstance × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have htokRI := pnth hLRI (padd (pconst 3) (padd (pmul hrRI hnRI) hiRI))
  have habsRI := pdiv (padd htokRI (pconst 1)) (pconst 2)
  have hsqRI := pmul habsRI habsRI
  have hsignMatchRI := (pgetD hwRI hiRI).beq_bool (peq (pmod htokRI (pconst 2)) (pconst 0))
  have hposTermRI := ComputableInPolyTime.ite hsignMatchRI habsRI (pconst 0)
  have hnegTermRI := ComputableInPolyTime.ite hsignMatchRI.not habsRI (pconst 0)
  have hrowSqSum := computableInPolyTime_sum_lt (pfst.comp hn) hsqRI
  have hrowPos := computableInPolyTime_sum_lt (pfst.comp hn) hposTermRI
  have hrowNeg := computableInPolyTime_sum_lt (pfst.comp hn) hnegTermRI
  have hrowDiff := padd (psub hrowPos hrowNeg) (psub hrowNeg hrowPos)
  have hrowDiffSq := pmul hrowDiff hrowDiff
  have htotSqSum := computableInPolyTime_sum_lt hd hrowSqSum
  have htotSignSq := computableInPolyTime_sum_lt hd hrowDiffSq
  have hver := (plt (pconst 0) hn).and (ple (pmul hn htotSqSum) (padd hB htotSignSq))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hver, fun I ↦ ?_⟩
  rw [mem_signFrechetMeanLanguage_iff_exists_sign]
  simp only [Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  have htok_eq : ∀ (r : Fin I.dim) (i : Fin I.numPoints),
      nthUnaryToken (encodeSignFrechet I) (3 + (r.1 * I.numPoints + i.1)) =
        intToNatZigzag (I.mat r i) := by
    intro r i
    rw [encodeSignFrechet_apply, nthUnaryToken_flatMap_encodeUnaryNat, signFrechetTokens,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]
    rw [getElem?_flatMap_const (m := I.numPoints) (fun _ ↦ by simp) _ r.1 i.1 i.2]
    simp [r.2, i.2]
  have htot_eq : ((List.range I.dim).map fun r ↦
      ((List.range I.numPoints).map fun i ↦
        ((nthUnaryToken (encodeSignFrechet I) (3 + (r * I.numPoints + i)) + 1) / 2) *
        ((nthUnaryToken (encodeSignFrechet I) (3 + (r * I.numPoints + i)) + 1) / 2)).sum).sum =
      ∑ r : Fin I.dim, ∑ i : Fin I.numPoints, (I.mat r i).natAbs ^ 2 :=
    sum_range_eq_fin_sum I.dim _ _ fun r ↦
      sum_range_eq_fin_sum I.numPoints _ _ fun i ↦ by
        rw [htok_eq r i, ← natAbs_intToNatZigzag, sq]
  let tokPart (w : List Bool) (pol : Bool) (r : ℕ) : ℕ :=
    ((List.range I.numPoints).map fun i ↦
      let t := nthUnaryToken (encodeSignFrechet I) (3 + (r * I.numPoints + i))
      if (if pol then w.getD i false == decide (t % 2 = 0)
          else !(w.getD i false == decide (t % 2 = 0)))
      then (t + 1) / 2 else 0).sum
  have hsign_eq : ∀ w : List Bool,
      (((List.range I.dim).map fun r ↦
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r)) *
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r))).sum :
        ℤ) =
      ∑ r : Fin I.dim,
        (∑ i : Fin I.numPoints, (if w.getD i.1 false then (1 : ℤ) else -1) * I.mat r i) ^ 2 := by
    intro w
    have hnat : ((List.range I.dim).map fun r ↦
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r)) *
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r))).sum =
        ∑ r : Fin I.dim,
          let P := ∑ i : Fin I.numPoints,
            if (w.getD i.1 false == decide (0 ≤ I.mat r i)) then (I.mat r i).natAbs else 0
          let Q := ∑ i : Fin I.numPoints,
            if !(w.getD i.1 false == decide (0 ≤ I.mat r i)) then (I.mat r i).natAbs else 0
          ((P - Q) + (Q - P)) ^ 2 := by
      refine sum_range_eq_fin_sum I.dim _ _ fun r ↦ ?_
      have hP : tokPart w true r.1 = ∑ i : Fin I.numPoints,
          if (w.getD i.1 false == decide (0 ≤ I.mat r i)) then (I.mat r i).natAbs else 0 :=
        sum_range_eq_fin_sum I.numPoints _ _ fun i ↦ by
          dsimp only
          rw [htok_eq r i, ← natAbs_intToNatZigzag, ← isNonneg_intToNatZigzag]
          simp only [↓reduceIte]
      have hQ : tokPart w false r.1 = ∑ i : Fin I.numPoints,
          if !(w.getD i.1 false == decide (0 ≤ I.mat r i)) then (I.mat r i).natAbs else 0 :=
        sum_range_eq_fin_sum I.numPoints _ _ fun i ↦ by
          dsimp only
          rw [htok_eq r i, ← natAbs_intToNatZigzag, ← isNonneg_intToNatZigzag]
          simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only
      rw [hP, hQ, sq]
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (signed_sum_sq_nat I.numPoints (fun i ↦ I.mat r i)
      (fun i ↦ w.getD i.1 false)).symm
  have hsq_int : ((∑ r : Fin I.dim, ∑ i : Fin I.numPoints, (I.mat r i).natAbs ^ 2 : ℕ) : ℤ) =
      ∑ r : Fin I.dim, ∑ i : Fin I.numPoints, I.mat r i ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact sq_abs (I.mat r i)
  constructor
  · rintro ⟨hn_pos, ε, hε⟩
    let w : List Bool := (List.finRange I.numPoints).map ε
    have hlen : w.length ≤ (encodeSignFrechet I).length := by
      simp only [w, List.length_map, List.length_finRange, encodeSignFrechet_apply,
        signFrechetTokens, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, length_encodeUnaryNat]
      omega
    refine ⟨w, hlen, hn_pos, ?_⟩
    dsimp only [Function.comp_def]
    rw [htot_eq]
    have hget : ∀ i : Fin I.numPoints, w.getD i.1 false = ε i := fun i ↦ by
      simp [w, List.getD_eq_getElem?_getD]
    have hsw := hsign_eq w
    simp_rw [hget] at hsw
    rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_mul, hsq_int]
    change _ ≤ (I.bound : ℤ) +
      (((List.range I.dim).map fun r ↦
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r)) *
        ((tokPart w true r - tokPart w false r) + (tokPart w false r - tokPart w true r))).sum :
        ℤ)
    rw [hsw]
    exact hε
  · rintro ⟨w, _, hn_pos, hle⟩
    dsimp only [Function.comp_def] at hle
    rw [htot_eq] at hle
    refine ⟨hn_pos, fun i ↦ w.getD i.1 false, ?_⟩
    have hleZ : (I.numPoints : ℤ) *
        ((∑ r : Fin I.dim, ∑ i : Fin I.numPoints, (I.mat r i).natAbs ^ 2 : ℕ) : ℤ) ≤
        (I.bound : ℤ) +
          (((List.range I.dim).map fun r ↦
            ((tokPart w true r - tokPart w false r) +
              (tokPart w false r - tokPart w true r)) *
            ((tokPart w true r - tokPart w false r) +
              (tokPart w false r - tokPart w true r))).sum : ℤ) := by
      exact_mod_cast hle
    rw [hsq_int, hsign_eq w] at hleZ
    exact hleZ

/-- Unconditional $\mathsf{NP}$-completeness of the variable-dimension sign-invariant Fréchet mean
decision problem under `encodeSignFrechet`. -/
theorem signFrechetMeanLanguage_isNPComplete :
    IsNPComplete encodeSignFrechet signFrechetMeanLanguage :=
  isNPComplete_iff.mpr ⟨signFrechetMeanLanguage_inNP, signFrechetMeanLanguage_isNPHard⟩

end SignFrechetComplexity

end Papers.arxiv_2610_24191
